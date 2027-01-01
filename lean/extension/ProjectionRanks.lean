import CommonForm
import Mathlib.LinearAlgebra.Projection

/-! Section 2, the common-kernel calculation and the large-field construction. -/
noncomputable section
namespace RankDistance
open Module LinearMap Submodule
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem projection_kernel {U W S T : Submodule K V} (a : IsCompl U S) (b : IsCompl W T) :
    ker (U.projection S a - W.projection T b) = (U ⊓ W) ⊔ (S ⊓ T) := by
  ext x
  rw [mem_ker,LinearMap.sub_apply,sub_eq_zero,mem_sup]
  constructor
  · intro h
    refine ⟨_,⟨projection_apply_mem a x,h.symm ▸ projection_apply_mem b x⟩,
      x - U.projection S a x,⟨sub_projection_mem a x,?_⟩,add_sub_cancel _ _⟩
    rw [h]
    exact sub_projection_mem b x
  · rintro ⟨y,⟨h₁,h₂⟩,z,⟨h₃,h₄⟩,rfl⟩
    rw [map_add,map_add,projection_apply_of_mem_left a h₁,projection_apply_of_mem_left b h₂,
      (projection_apply_eq_zero_iff a).mpr h₃,(projection_apply_eq_zero_iff b).mpr h₄]

variable [FiniteDimensional K V]

theorem projection_rank {U W S T : Submodule K V} (a : IsCompl U S) (b : IsCompl W T)
    (h : finrank K (U ⊔ W : Submodule K V) + finrank K (S ⊓ T : Submodule K V) =
      finrank K V) :
    dist (U.projection S a) (W.projection T b) + finrank K U + finrank K W =
      2 * finrank K (U ⊔ W : Submodule K V) := by
  have dj : Disjoint (U ⊓ W) (S ⊓ T) := a.disjoint.mono inf_le_left inf_le_left
  have dim := finrank_sup_add_finrank_inf_eq (U ⊓ W) (S ⊓ T)
  rw [dj.eq_bot,finrank_bot] at dim
  have rn := finrank_range_add_finrank_ker (U.projection S a - W.projection T b)
  rw [projection_kernel] at rn
  have := finrank_sup_add_finrank_inf_eq U W
  unfold dist
  omega

omit [FiniteDimensional K V] in
private theorem top_inj (H : V →ₗ[K] Dual K V) (h : Function.Injective (block ⊤ H)) :
    Function.Injective H := by
  intro x y eq
  have z : (⟨x,trivial⟩ : (⊤ : Submodule K V)) = ⟨y,trivial⟩ := by
    apply h
    change (⊤ : Submodule K V).subtype.dualMap (H x) = (⊤ : Submodule K V).subtype.dualMap (H y)
    rw [eq]
  exact congrArg Subtype.val z

def perp (H : V →ₗ[K] Dual K V) (W : Submodule K V) := W.dualAnnihilator.comap H

private theorem perp_dim (H : V →ₗ[K] Dual K V) (inj : Function.Injective H)
    (W : Submodule K V) : finrank K W + finrank K (perp H W) = finrank K V := by
  have sur : Function.Surjective H :=
    (injective_iff_surjective_of_finrank_eq_finrank (f := H)
      (Subspace.dual_finrank_eq (K := K) (V := V)).symm).mp inj
  let e := LinearEquiv.ofBijective H ⟨inj,sur⟩
  change finrank K W + finrank K (W.dualAnnihilator.comap e.toLinearMap) = _
  rw [comap_equiv_eq_map_symm,e.symm.finrank_map_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq W

private theorem perp_compl (H : V →ₗ[K] Dual K V) (inj : Function.Injective H)
    (W : Submodule K V) (good : Function.Injective (block W H)) : IsCompl W (perp H W) := by
  apply (Submodule.isCompl_iff_disjoint _ _ (perp_dim H inj W).ge).mpr
  apply disjoint_def.mpr
  intro x hx hz
  have z : block W H ⟨x,hx⟩ = 0 := by
    ext y
    exact (W.mem_dualAnnihilator (H x)).mp hz y y.property
  rw [← map_zero (block W H)] at z
  exact congrArg (fun y : W => (y : V)) (good z)

theorem projections [Fintype ι] (U : ι → Submodule K V) (pool : Finset K)
    (large : (Fintype.card ι + 1) * finrank K V < pool.card) :
    ∃ P : ι → V →ₗ[K] V, (∀ i, IsIdempotentElem (P i)) ∧ (∀ i, range (P i) = U i) ∧
      ∀ i j, dist (P i) (P j) + finrank K (U i) + finrank K (U j) =
        2 * finrank K (U i ⊔ U j : Submodule K V) := by
  classical
  let s := insert (⊤ : Submodule K V) (Finset.univ.image U)
  have sz : s.card ≤ Fintype.card ι + 1 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  obtain ⟨H,hH⟩ := common_form s pool ((Nat.mul_le_mul_right _ sz).trans_lt large)
  have inj := top_inj H (hH ⊤ (Finset.mem_insert_self _ _))
  have comp (i : ι) : IsCompl (U i) (perp H (U i)) :=
    perp_compl H inj (U i) (hH (U i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem U (Finset.mem_univ i))))
  refine ⟨fun i => (U i).projection _ (comp i),fun i => isIdempotentElem_projection (comp i),
    fun i => range_projection (comp i),fun i j => projection_rank (comp i) (comp j) ?_⟩
  have d := perp_dim H inj (U i ⊔ U j)
  unfold perp at d ⊢
  rw [dualAnnihilator_sup_eq,comap_inf] at d
  exact d

#print axioms projections
end RankDistance
