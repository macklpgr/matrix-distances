import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! A recursive proof of the diameter-two assertion.
The construction doubles the dimension once per point. -/
noncomputable section
namespace TwoDistances
open LinearMap Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
local notation "Op" => V →ₗ[K] V

def Good (f : Op) (b : Bool) : Prop :=
  (∀ x, f (f x) = if b then x else 0) ∧ (∀ x, f x = 0 → ∃ y, f y = x)

theorem swap {A B : Op} {b : Bool} (h : Good (A-B) b) : Good (B-A) b := by
  rw [← neg_sub]
  refine ⟨fun x => by simpa only [LinearMap.neg_apply,map_neg,neg_neg] using h.1 x,?_⟩
  intro x hx
  obtain ⟨y,e⟩ := h.2 x (by simpa only [LinearMap.neg_apply,neg_eq_zero] using hx)
  exact ⟨-y,by rw [LinearMap.neg_apply,map_neg,neg_neg,e]⟩

def lift (A : Op) (t : K) : (V × V) →ₗ[K] V × V :=
  { toFun := fun x => (A x.1 + t • x.2, -A x.2)
    map_add' := by intro x y; ext <;> simp <;> abel
    map_smul' := by intro c x; ext <;> simp [smul_add,smul_comm t c] }

def fresh (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    (V × V) →ₗ[K] V × V :=
  { toFun := fun x => (0,x.1)
    map_add' := by intros; simp
    map_smul' := by intros; simp }

theorem old {A B : Op} {b : Bool} (h : Good (A-B) b) (t u : K) :
    Good (lift A t - lift B u) b := by
  let f := A - B
  have act (x y : V) :
      (lift A t - lift B u) (x,y) = (f x + (t-u) • y,- f y) := by
    ext <;> simp [lift,f,sub_smul] <;> abel
  constructor
  · rintro ⟨x,y⟩
    rw [act,act,map_add,map_smul,smul_neg, map_neg,neg_neg,add_neg_cancel_right]
    rw [show f (f x) = _ from h.1 x,show f (f y) = _ from h.1 y]
    cases b <;> rfl
  · rintro ⟨x,y⟩ hx
    rw [act] at hx
    have a : f x + (t-u) • y = 0 := congrArg Prod.fst hx
    have k : - f y = 0 := congrArg Prod.snd hx
    obtain ⟨z,hz⟩ := h.2 y (neg_eq_zero.mp k)
    have ez : f z = y := hz
    obtain ⟨w,hw⟩ := h.2 (x + (t-u) • z) (by change f _ = 0; rw [map_add,map_smul,ez,a])
    refine ⟨(w,-z),?_⟩
    rw [act,show f w = _ from hw,map_neg,ez,neg_neg,smul_neg,add_neg_cancel_right]

theorem newest {A : Op} (sq : ∀ x, A (A x) = 0) (b : Bool) :
    Good (fresh K V - lift A (if b then -1 else 0)) b := by
  have act (x y : V) : (fresh K V - lift A (if b then -1 else 0)) (x,y) =
      (-A x + (if b then y else 0),x+A y) := by
    cases b <;> ext <;> simp [fresh,lift]; abel
  constructor
  · rintro ⟨x,y⟩
    rw [act,act]
    cases b <;> ext <;> simp [sq]
  · rintro ⟨x,y⟩ hx
    rw [act] at hx
    have e : x + A y = 0 := congrArg Prod.snd hx
    refine ⟨(y,0),?_⟩
    rw [act,← neg_eq_iff_add_eq_zero.mpr (show A y + x = 0 by rw [add_comm,e])]
    simp

theorem ranks [FiniteDimensional K V] {A : Op} {b : Bool} (h : Good A b) :
    2 * finrank K A.range = (if b then 2 else 1) * finrank K V := by
  have rk := A.finrank_range_add_finrank_ker
  cases b
  · have eq : A.range = A.ker := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact h.1 x
      · exact fun x hx => h.2 x hx
    rw [← eq] at rk
    simp [← rk,two_mul]
  · have eq : A.range = ⊤ := by
      apply top_unique
      exact fun x _ => ⟨A x,h.1 x⟩
    rw [eq, finrank_top]
    rfl

variable {ι : Type*}
theorem family (K : Type) [Field K] (b : ι → ι → Bool) (sym : ∀ i j, b i j = b j i)
    (s : Finset ι) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E)
      (A : ι → E →ₗ[K] E), finrank K E = 2 ^ s.card ∧
      (∀ i ∈ s, ∀ x, A i (A i x) = 0) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Good (A i - A j) (b i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K,inferInstance,inferInstance,inferInstance,fun _ => 0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨E,eg,em,ef,A,dim,sq,ok⟩ := ih
    let B : ι → (E × E) →ₗ[K] E × E :=
      fun i => if i = a then fresh K E else lift (A i) (if b a i then -1 else 0)
    have prev (i) (hi : i ∈ s) :
        B i = lift (A i) (if b a i then -1 else 0) :=
      ite_eq_right (by intro h; exact ha (h ▸ hi))
    have at_a : B a = fresh K E := ite_eq_left rfl
    refine ⟨E × E,inferInstance,inferInstance,inferInstance,B,?_,?_,?_⟩
    · rw [Module.finrank_prod,dim,Finset.card_insert_of_notMem ha,pow_succ,Nat.mul_two]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [at_a]; intro x; rfl
      · rw [prev i hi]
        rintro ⟨x,y⟩
        cases b a i <;> ext <;> simp [lift,sq i hi]
    · intro i hi j hj ne
      rcases Finset.mem_insert.mp hi with hia | hi1 <;>
        rcases Finset.mem_insert.mp hj with hja | hj1
      · exact (ne (hia.trans hja.symm)).elim
      · rw [hia,at_a,prev j hj1]; exact newest (sq j hj1) _
      · rw [hja,at_a,prev i hi1,sym i]; exact swap (newest (sq i hi1) _)
      · rw [prev i hi1,prev j hj1]; exact old (ok i hi1 j hj1 ne) _ _

/-- All two-distance patterns, with true denoting the long pairs. -/
theorem realize (K : Type) [Field K] [Fintype ι] (b : ι → ι → Bool)
    (sym : ∀ i j, b i j = b j i) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E)
      (A : ι → E →ₗ[K] E), finrank K E = 2 ^ Fintype.card ι ∧
      ∀ i j, i ≠ j → 2 * finrank K (A i - A j).range =
        (if b i j then 2 else 1) * finrank K E := by
  obtain ⟨E,eg,em,ef,A,dim,_,ok⟩ := family K b sym Finset.univ
  exact ⟨E,eg,em,ef,A,dim,fun i j ne =>
    ranks (ok i (Finset.mem_univ _) j (Finset.mem_univ _) ne)⟩
#print axioms realize

end TwoDistances
