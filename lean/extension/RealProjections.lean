import GraphIdempotents
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-! Real orthogonal projections and trace-zero reflections in explicit
matrix coordinates. The graph construction doubles order and distances. -/
noncomputable section
namespace RankDistance
open Module LinearMap Submodule ParityBlocks
open scoped Matrix
variable {n : ℕ}

/-- Symmetric, idempotent, of rank half the order. -/
def HalfProjection (P : Square ℝ n) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ 2 * P.rank = n

def Reflection (Q : Square ℝ n) : Prop :=
  Qᵀ = Q ∧ Qᵀ * Q = 1 ∧ Q.trace = 0

def reflect (P : Square ℝ n) := (2 : ℝ) • P - 1

theorem reflect_rank (P Q : Square ℝ n) :
    (reflect P - reflect Q).rank = (P - Q).rank := by
  rw [reflect,reflect,sub_sub_sub_cancel_right,← smul_sub]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero two_ne_zero)

theorem reflection {P : Square ℝ n} (hp : HalfProjection P)
    (ht : P.trace = (P.rank : ℝ)) : Reflection (reflect P) := by
  obtain ⟨sym,idm,rk⟩ := hp
  have a : (reflect P)ᵀ = reflect P := by
    rw [reflect,Matrix.transpose_sub,Matrix.transpose_smul,sym,Matrix.transpose_one]
  refine ⟨a,?_,?_⟩
  · rw [a,reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,idm,
      Matrix.mul_one,Matrix.one_mul,two_smul]
    abel
  · rw [reflect,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
      smul_eq_mul,ht,sub_eq_zero]
    exact_mod_cast rk

private theorem symmetric_matrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin n) ℝ E) (f : E →ₗ[ℝ] E) (h : f.IsSymmetric) :
    (toMatrix b.toBasis b.toBasis f)ᵀ = toMatrix b.toBasis b.toBasis f := by
  ext i j
  rw [Matrix.transpose_apply,toMatrix_apply,toMatrix_apply,
    b.coe_toBasis_repr_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply,b.repr_apply_apply,
    b.coe_toBasis,← h (b j) (b i),real_inner_comm]

private theorem projection_matrix (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (dim : 2 * finrank ℝ U = n) :
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let f := U.projection _ U.isCompl_orthogonal
    let P := toMatrix b b f
    HalfProjection P ∧ P.trace = (P.rank : ℝ) := by
  intro b f P
  have idm : IsIdempotentElem f := isIdempotentElem_projection U.isCompl_orthogonal
  have rank : P.rank = finrank ℝ f.range := by
    rw [show P = toMatrix b b f from rfl, Matrix.rank_eq_finrank_range_toLin _ b b,
      Matrix.toLin_toMatrix]
  refine ⟨⟨symmetric_matrix (EuclideanSpace.basisFun (Fin n) ℝ) f U.starProjection_isSymmetric,
    ?_,?_⟩,?_⟩
  · change toMatrix b b f * toMatrix b b f = _
    rw [← LinearMap.toMatrix_comp, show f.comp f = f from idm]
  · rw [rank,show f.range = U from range_projection U.isCompl_orthogonal]
    exact dim
  · rw [rank,← idm.isProj_range.trace,trace_eq_matrix_trace ℝ b]

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Any collection of real endomorphisms, with no finiteness requirement
on the label set, gives both restricted matrix models at twice the order. -/
theorem real_models (A : ι → V →ₗ[ℝ] V) :
    ∃ P : ι → Square ℝ (2 * finrank ℝ V),
      (∀ i, HalfProjection (P i) ∧ Reflection (reflect (P i))) ∧
      ∀ i j, (P i - P j).rank = 2 * RankDistance.dist (A i) (A j) ∧
        (reflect (P i) - reflect (P j)).rank = 2 * RankDistance.dist (A i) (A j) := by
  let m := 2 * finrank ℝ V
  let E := EuclideanSpace ℝ (Fin m)
  let e := LinearEquiv.ofFinrankEq (V × V) E (R := ℝ)
    (by rw [finrank_prod,finrank_euclideanSpace_fin]; exact (two_mul _).symm)
  let U := fun i => (A i).graph.map e.toLinearMap
  have dim (i) : finrank ℝ (U i) = finrank ℝ V := by
    unfold U
    rw [e.finrank_map_eq,graph_dim]
  have join (i j) : finrank ℝ (U i ⊔ U j : Submodule ℝ E) =
      finrank ℝ V + RankDistance.dist (A i) (A j) := by
    unfold U
    rw [← Submodule.map_sup,e.finrank_map_eq,graph_join]
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let f := fun i => (U i).projection _ (U i).isCompl_orthogonal
  let P := fun i => toMatrix b b (f i)
  refine ⟨P,?_,?_⟩
  · intro i
    have p := projection_matrix (U i) (by rw [dim])
    exact ⟨p.1,reflection p.1 p.2⟩
  · intro i j
    rw [reflect_rank,and_self]
    have h := projection_rank (U i).isCompl_orthogonal (U j).isCompl_orthogonal
      (by rw [inf_orthogonal,finrank_add_finrank_orthogonal])
    rw [dim,dim,join] at h
    have eq : (P i - P j).rank = RankDistance.dist (f i) (f j) := by
      unfold P
      rw [← map_sub,Matrix.rank_eq_finrank_range_toLin _ b b,Matrix.toLin_toMatrix]
      rfl
    rw [eq]
    change RankDistance.dist (f i) (f j) + _ + _ = _ at h
    omega

#print axioms real_models
end RankDistance
