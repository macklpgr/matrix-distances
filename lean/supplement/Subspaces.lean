import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dimension lost under restriction, and the two directed terms of ρ. -/

namespace RankDistance

open Module LinearMap Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V]

theorem restricted_nullity (f : V →ₗ[K] W) (U : Submodule K V) :
    finrank K (U.map f) + finrank K (U ⊓ ker f : Submodule K V) = finrank K U := by
  have h := finrank_range_add_finrank_ker (f.domRestrict U)
  rw [range_domRestrict, ker_domRestrict] at h
  have e := finrank_range_of_inj
    (f := U.subtype.domRestrict ((ker f).comap U.subtype))
    (U.subtype_injective.comp (Submodule.subtype_injective _))
  rw [range_domRestrict, map_comap_eq, range_subtype] at e
  rw [e, h]

noncomputable def loss (U V' : Submodule K V) := finrank K (U ⊔ V' : Submodule K V) - finrank K V'

noncomputable def rho (U V' : Submodule K V) := loss U V' + loss V' U

variable (U S T : Submodule K V)

theorem loss_add : loss U S + finrank K S = finrank K (U ⊔ S : Submodule K V) :=
  Nat.sub_add_cancel (finrank_mono le_sup_right)

theorem loss_inf : loss U S + finrank K (U ⊓ S : Submodule K V) = finrank K U := by
  have := finrank_sup_add_finrank_inf_eq U S
  have := loss_add U S
  omega

theorem loss_mono {U S : Submodule K V} (h : U ≤ S) : loss U T ≤ loss S T :=
  Nat.sub_le_sub_right (finrank_mono (sup_le_sup h (le_refl T))) _

theorem loss_anti {S T : Submodule K V} (h : S ≤ T) : loss U T ≤ loss U S := by
  have hm := finrank_mono (show U ⊓ S ≤ U ⊓ T from inf_le_inf le_rfl h)
  have := loss_inf U S
  have := loss_inf U T
  omega

theorem loss_triangle : loss U T ≤ loss U S + loss S T := by
  have hm := finrank_mono (show U ⊔ T ≤ U ⊔ (S ⊔ T) from sup_le_sup le_rfl le_sup_right)
  have := loss_anti U (show S ≤ S ⊔ T from le_sup_left)
  have := loss_add U (S ⊔ T)
  have := loss_add S T
  have := loss_add U T
  omega

theorem loss_sup : loss (U ⊔ S) T ≤ loss U T + loss S T := by
  have := loss_anti U (show T ≤ S ⊔ T from le_sup_right)
  have e := loss_add (U ⊔ S) T
  rw [sup_assoc] at e
  have := loss_add U (S ⊔ T)
  have := loss_add S T
  omega

theorem loss_contract : loss (U ⊔ T) (S ⊔ T) ≤ loss U S := by
  have h := loss_sup U T (S ⊔ T)
  have z : loss T (S ⊔ T) = 0 := by
    unfold loss
    rw [sup_eq_right.mpr le_sup_right, Nat.sub_self]
  rw [z, Nat.add_zero] at h
  exact h.trans (loss_anti U le_sup_left)

theorem rho_triangle : rho U T ≤ rho U S + rho S T := by
  unfold rho
  have := loss_triangle U S T
  have := loss_triangle T S U
  omega

theorem rho_contract : rho (U ⊔ T) (S ⊔ T) ≤ rho U S :=
  Nat.add_le_add (loss_contract U S T) (loss_contract S U T)

theorem dim_le : finrank K U ≤ finrank K S + loss U S := by
  rw [Nat.add_comm, loss_add]
  exact finrank_mono le_sup_left

end RankDistance
