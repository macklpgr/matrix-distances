import DistanceGrid
import ScalarDescent

/-! The direct sum with a complementary projection applies in twice
the original dimension over the original field to every idempotent,
irrespective of its rank. -/
noncomputable section
namespace RankDistance
open Module LinearMap
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

def balance (P : V →ₗ[K] V) := P.prodMap (1-P)

theorem balance_idem {P : V →ₗ[K] V} (h : IsIdempotentElem P) :
    IsIdempotentElem (balance P) := by
  change (balance P).comp (balance P) = balance P
  rw [balance,prodMap_comp,show P.comp P = P from h,
    show (1-P).comp (1-P) = 1-P from h.one_sub]

theorem balance_dist (P Q : V →ₗ[K] V) [FiniteDimensional K V] :
    dist (balance P) (balance Q) = 2 * dist P Q := by
  rw [dist,balance,balance,ParityBlocks.prod_rank,sub_sub_sub_cancel_left,
    ← neg_sub P Q,range_neg,two_mul]
  rfl

variable [FiniteDimensional K V]

theorem balance_rank {P : V →ₗ[K] V} (h : IsIdempotentElem P) :
    2 * finrank K (balance P).range = finrank K (V × V) := by
  have e := ParityBlocks.prod_rank P 0 (1-P) 0
  rw [prodMap_zero,sub_zero,sub_zero,sub_zero,← h.ker_eq_range_one_sub,
    finrank_range_add_finrank_ker] at e
  rw [balance,e,two_mul,finrank_prod]

/-- Over an infinite field the common form works in the original space. -/
theorem infinite_projections [Infinite K] [Fintype ι] (U : ι → Submodule K V) :
    ∃ P : ι → V →ₗ[K] V, (∀ i, IsIdempotentElem (P i)) ∧ (∀ i, range (P i) = U i) ∧
      ∀ i j, dist (P i) (P j) + finrank K (U i) + finrank K (U j) =
        2 * finrank K (U i ⊔ U j : Submodule K V) := by
  let n := (Fintype.card ι + 1) * finrank K V
  exact projections U ((Finset.range (n+1)).map (Infinite.natEmbedding K)) (by simp [n])

#print axioms balance_idem
#print axioms balance_dist
#print axioms balance_rank
#print axioms infinite_projections
end RankDistance
