import DiameterTwo

/-! The common-grid construction at the end of Section 2.
A new block contributes the long distance precisely at the entries
which still need one more long block. -/
noncomputable section
namespace ParityBlocks
open LinearMap Module Submodule
universe u
variable {K : Type u} [Field K] {ι V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem prod_rank [FiniteDimensional K V] [FiniteDimensional K W]
    (A B : V →ₗ[K] V) (F G : W →ₗ[K] W) :
    finrank K (A.prodMap F - B.prodMap G).range =
      finrank K (A-B).range + finrank K (F-G).range := by
  let U := (A-B).range
  let S := (F-G).range
  let f := U.subtype.prodMap S.subtype
  have inj : Function.Injective f := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have eq : A.prodMap F - B.prodMap G = (A-B).prodMap (F-G) := by
    apply LinearMap.ext; intro x; rfl
  have r : range f = U.prod S := by
    unfold f
    rw [range_prodMap,range_subtype,range_subtype]
  rw [eq,range_prodMap,← r,finrank_range_of_inj inj,Module.finrank_prod]

variable [Fintype ι]

private theorem grid_maps (K : Type u) [Field K] (hn : 3 ≤ Fintype.card ι)
    (k : ℕ) (b : ι → ι → ℕ) (sym : ∀ i j, b i j = b j i)
    (le : ∀ i j, i ≠ j → b i j ≤ k) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E)
      (A : ι → E →ₗ[K] E), finrank K E = k * 2 ^ (Fintype.card ι - 2) ∧
      ∀ i j, i ≠ j → finrank K (A i - A j).range =
        (k + b i j) * 2 ^ (Fintype.card ι - 3) := by
  induction k generalizing b with
  | zero =>
    refine ⟨Fin 0 → K,inferInstance,inferInstance,inferInstance,fun _ => 0,by simp,?_⟩
    intro i j ne
    simp [Nat.eq_zero_of_le_zero (le i j ne)]
  | succ k ih =>
    obtain ⟨V,vg,vm,vf,A,dim,a⟩ := ih (fun i j => min (b i j) k)
      (by intro i j; rw [sym i]) (fun _ _ _ => min_le_right _ _)
    obtain ⟨W,wg,wm,wf,F,dim',f⟩ := realize K (fun i j => decide (k < b i j))
      (by intro i j; rw [sym i]) hn
    refine ⟨V × W,inferInstance,inferInstance,inferInstance,
      fun i => (A i).prodMap (F i),?_,?_⟩
    · rw [finrank_prod,dim,dim',Nat.succ_mul]
    intro i j ne
    rw [prod_rank,a i j ne,f i j ne,← Nat.add_mul]
    congr 1
    have := le i j ne
    simp only [decide_eq_true_eq]
    split <;> omega

/-- The normalized target is 1 + b(i,j)/k. The exact scale is k times
the short rank in a single block. -/
theorem grid (K : Type u) [Field K] (hn : 3 ≤ Fintype.card ι)
    (k : ℕ) (b : ι → ι → ℕ) (sym : ∀ i j, b i j = b j i)
    (le : ∀ i j, i ≠ j → b i j ≤ k) :
    ∃ A : ι → Square K (k * 2 ^ (Fintype.card ι - 2)),
      ∀ i j, i ≠ j → (A i - A j).rank = (k + b i j) * 2 ^ (Fintype.card ι - 3) := by
  obtain ⟨E,eg,em,ef,A,dim,h⟩ := grid_maps K hn k b sym le
  let v := Module.finBasisOfFinrankEq K E dim
  refine ⟨fun i => LinearMap.toMatrix v v (A i),?_⟩
  intro i j ne
  rw [← map_sub,Matrix.rank_eq_finrank_range_toLin _ v v,Matrix.toLin_toMatrix]
  exact h i j ne

#print axioms grid
end ParityBlocks
