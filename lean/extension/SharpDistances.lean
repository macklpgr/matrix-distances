import ParityBlocks

/-! Proposition 3. Start with one forward scalar 1 and one reverse
scalar equal to the pair label. Translate an old point to zero at
each step, then attach a new point to the two parity blocks. -/
noncomputable section
namespace ParityBlocks
open LinearMap Module
universe u
variable {ι : Type*}

private theorem build (K : Type u) [Field K] (b : ι → ι → Bool)
    (sym : ∀ i j, b i j = b j i) (s : Finset ι) (hs : 2 ≤ s.card) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E)
      (A B : ι → E →ₗ[K] E), finrank K E = 2 ^ (s.card - 2) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Pair (A i - A j) (B i - B j) (b i j) ∧
        (3 ≤ s.card → 2 * rk (A i - A j) = (if b i j then 2 else 1) * finrank K E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs ⊢
    by_cases small : s.card = 1
    · obtain ⟨o,rfl⟩ := Finset.card_eq_one.mp small
      let A : ι → K →ₗ[K] K := fun i => if i = a then LinearMap.id else 0
      let B : ι → K →ₗ[K] K := fun i => if i = a then bit K (b a o) • LinearMap.id else 0
      have ne : o ≠ a := by rintro rfl; simp at ha
      have p : Pair (A a - A o) (B a - B o) (b a o) := by
        simp only [A,B,ite_eq_left rfl,ite_eq_right ne,sub_zero]
        refine ⟨?_,?_,?_⟩
        · intro x; cases b a o <;> simp [bit]
        · intro x; cases b a o <;> simp [bit]
        · rw [rk,range_id,finrank_top]; exact Nat.le_add_right _ _
      refine ⟨K,inferInstance,inferInstance,inferInstance,A,B,by simp,?_⟩
      intro i hi j hj hij
      refine ⟨?_,by simp⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · exact p
      · rw [sym]; exact p.flip
      · exact (hij rfl).elim
    obtain ⟨E,eg,em,ef,A,B,dim,ok⟩ := ih (by omega)
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    -- Translation makes the two maps at o vanish. The new vertex uses
    -- cross 0. Subtract its required label from the old product scalar
    -- to obtain the upper-right block at each old vertex.
    let z := fun i => if i = o then false else b i o
    let t := fun i => 0 + bit K (z i) - bit K (b a i)
    let F := fun (X Y : ι → E →ₗ[K] E) i => if i = a then cross E (0 : K)
      else upper (X i - X o) (Y i - Y o) (t i)
    have prev (X Y : ι → E →ₗ[K] E) (i) (hi : i ∈ s) :
        F X Y i = upper (X i - X o) (Y i - Y o) (t i) :=
      ite_eq_right (by rintro rfl; exact ha hi)
    have newPair (i) (hi : i ∈ s) :
        Pair (F A B a - F A B i) (F B A a - F B A i) (b a i) ∧
        2 * rk (F A B a - F A B i) = (if b a i then 2 else 1) * finrank K (E × E) := by
      rw [prev A B i hi,prev B A i hi]
      simp only [F,ite_eq_left rfl]
      apply attach (A i - A o) (B i - B o) (z i) (b a i) _ _ 0
      · by_cases h : i = o
        · simp [z,h]
        · rw [show z i = b i o from ite_eq_right h]; exact (ok i hi o ho h).1.ab
      · by_cases h : i = o
        · simp [z,h]
        · rw [show z i = b i o from ite_eq_right h]; exact (ok i hi o ho h).1.ba
    refine ⟨E × E,inferInstance,inferInstance,inferInstance,F A B,F B A,?_,?_⟩
    · rw [finrank_prod,dim,show s.card + 1 - 2 = s.card - 2 + 1 by omega,
        pow_succ,Nat.mul_two]
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with hia | hi <;>
      rcases Finset.mem_insert.mp hj with hja | hj
    · exact (hij (hia.trans hja.symm)).elim
    · subst i; exact ⟨(newPair j hj).1,fun _ => (newPair j hj).2⟩
    · subst j
      rw [sym i]
      refine ⟨(newPair i hi).1.flip, fun _ => ?_⟩
      rw [rk, ← range_neg, neg_sub]
      exact (newPair i hi).2
    · rw [prev A B i hi,prev A B j hj,prev B A i hi,prev B A j hj,
        upper_sub,upper_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      have p := (ok i hi j hj hij).1.lift (t i - t j)
      exact ⟨p.1,fun _ => p.2⟩

/-- True means long. Diagonal entries are ignored. -/
theorem realize (K : Type u) [Field K] [Fintype ι] (b : ι → ι → Bool)
    (sym : ∀ i j, b i j = b j i) (hn : 3 ≤ Fintype.card ι) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E)
      (A : ι → E →ₗ[K] E), finrank K E = 2 ^ (Fintype.card ι - 2) ∧
      ∀ i j, i ≠ j → finrank K (A i - A j).range =
        (if b i j then 2 else 1) * 2 ^ (Fintype.card ι - 3) := by
  obtain ⟨E,eg,em,ef,A,_,dim,ok⟩ := build K b sym Finset.univ (by rw [Finset.card_univ]; omega)
  rw [Finset.card_univ] at dim
  refine ⟨E,eg,em,ef,A,dim,?_⟩
  intro i j ne
  have h := (ok i (Finset.mem_univ _) j (Finset.mem_univ _) ne).2 hn
  rw [rk,dim,show Fintype.card ι - 2 = Fintype.card ι - 3 + 1 by omega, pow_succ] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [h, ← Nat.mul_assoc, Nat.mul_comm _ 2]

#print axioms realize
end ParityBlocks
