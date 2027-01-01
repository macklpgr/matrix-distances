import ProjectionRanks
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A finite extension supplies enough coefficients even over a small field.
Return to the original field with the same multiplier for ranks and order. -/
noncomputable section
namespace RankDistance
open Module LinearMap Submodule
open scoped TensorProduct
universe u v
variable {K : Type u} {V : Type v} {ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem large_extension (K : Type u) [Field K] (n : ℕ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (pool : Finset L), n < pool.card := by
  classical
  let f := Infinite.natEmbedding (AlgebraicClosure K)
  let s := (Finset.range (n+1)).map f
  let L := IntermediateField.adjoin K (s : Set (AlgebraicClosure K))
  let g : s ↪ L := ⟨fun x => ⟨x.val,IntermediateField.subset_adjoin K _ x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun y : L => y.val) h)⟩
  exact ⟨L,inferInstance,inferInstance,inferInstance,Finset.univ.map g,by simp [s]⟩

theorem extended_dim (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K V]
    (U : Submodule K V) : finrank L (U.baseChange L) = finrank K U := by
  have inj : Function.Injective (U.subtype.baseChange L) :=
    (LinearMap.baseChange_injective_iff K U).mpr U.subtype_injective
  rw [Submodule.baseChange, finrank_range_of_inj inj, Module.finrank_baseChange]

theorem restrict_rank (K : Type*) [Field K] {L W : Type*} [Field L] [Algebra K L]
    [AddCommGroup W] [Module L W] [Module K W] [IsScalarTower K L W]
    (A : W →ₗ[L] W) :
    finrank K (A.restrictScalars K).range = finrank K L * finrank L A.range := by
  rw [range_restrictScalars]
  exact (Module.finrank_mul_finrank K L A.range).symm

variable [FiniteDimensional K V] [Fintype ι]

/-- Section 2, Lemma 2 with restriction of scalars included. -/
theorem subspace_models (U : ι → Submodule K V) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (e : ℕ) (P : ι → W →ₗ[K] W), 0 < e ∧ finrank K W = e * finrank K V ∧
      (∀ i, IsIdempotentElem (P i)) ∧
      (∀ i, finrank K (P i).range = e * finrank K (U i)) ∧
      ∀ i j, dist (P i) (P j) + e * finrank K (U i) + e * finrank K (U j) =
        e * (2 * finrank K (U i ⊔ U j : Submodule K V)) := by
  obtain ⟨L,lf,la,ld,pool,hp⟩ := large_extension K ((Fintype.card ι + 1) * finrank K V)
  let W := L ⊗[K] V
  have d : finrank L W = finrank K V := Module.finrank_baseChange
  obtain ⟨P,idm,ran,eq⟩ := projections (fun i => (U i).baseChange L) pool (by rw [d]; exact hp)
  have fin : FiniteDimensional K W := Module.Finite.trans L W
  refine ⟨W,inferInstance,inferInstance,fin,finrank K L,fun i => (P i).restrictScalars K,
    Module.finrank_pos,?_,?_,?_,?_⟩
  · rw [← Module.finrank_mul_finrank K L W,d]
  · intro i
    change (P i).restrictScalars K * (P i).restrictScalars K = _
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (idm i) x
  · intro i
    rw [restrict_rank,ran,extended_dim]
  · intro i j
    have r := eq i j
    rw [← Submodule.baseChange_sup, extended_dim,extended_dim,extended_dim] at r
    change finrank K ((P i - P j).restrictScalars K).range + _ + _ = _
    rw [restrict_rank,← Nat.mul_add,← Nat.mul_add,← r]
    rfl

#print axioms subspace_models
end RankDistance
