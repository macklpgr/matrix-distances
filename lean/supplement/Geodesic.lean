import Subspaces
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Section 3. Image loss on the dual side is the dimension reached
by the middle map on the common kernel of the endpoints. -/

namespace RankDistance

open Module LinearMap Submodule
noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def dist (A B : V →ₗ[K] W) := finrank K (range (A - B))

def slack (A B C : V →ₗ[K] W) := dist A B + dist B C - dist A C

def q (A B C : V →ₗ[K] W) := loss (range B) (range A ⊔ range C)

variable (A B C : V →ₗ[K] W)

theorem dist_symm : dist A B = dist B A := by
  unfold dist
  rw [← range_neg, neg_sub]

theorem sub_range : range (A - B) ≤ range A ⊔ range B := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.sub_apply]
  exact sub_mem (show A x ∈ range A ⊔ range B from
    (le_sup_left : range A ≤ range A ⊔ range B) (mem_range_self A x))
    ((le_sup_right : range B ≤ range A ⊔ range B) (mem_range_self B x))

variable [FiniteDimensional K V]

theorem dual_loss :
    q A.dualMap B.dualMap C.dualMap =
      finrank K ((ker A ⊓ ker C : Submodule K V).map B) := by
  unfold q loss
  rw [range_dualMap_eq_dualAnnihilator_ker, range_dualMap_eq_dualAnnihilator_ker,
    range_dualMap_eq_dualAnnihilator_ker, ← Subspace.dualAnnihilator_inf_eq,
    ← Subspace.dualAnnihilator_inf_eq, inf_comm (ker B)]
  have := restricted_nullity B (ker A ⊓ ker C)
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker A ⊓ ker C)
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq ((ker A ⊓ ker C) ⊓ ker B)
  omega

variable [FiniteDimensional K W]

theorem join_dual :
    q A B C + q A.dualMap B.dualMap C.dualMap + dist A C ≤ dist A B + dist B C := by
  let E := range (B - A)
  let F := range (B - C)
  let S := range A ⊔ range C
  have hd : (ker A ⊓ ker C : Submodule K V).map B ≤ E ⊓ F := by
    rintro _ ⟨x, ⟨ha,hc⟩, rfl⟩
    change A x = 0 at ha
    change C x = 0 at hc
    exact ⟨⟨x, by rw [LinearMap.sub_apply, ha, sub_zero]⟩,
      ⟨x, by rw [LinearMap.sub_apply, hc, sub_zero]⟩⟩
  have hc : range (A - C) ≤ (E ⊔ F) ⊓ S := by
    refine le_inf ?_ (sub_range A C)
    rw [show A - C = (B - C) - (B - A) by abel, sup_comm E F]
    exact sub_range _ _
  have hb : range B ≤ (E ⊔ F) ⊔ S := by
    rintro _ ⟨x, rfl⟩
    have e : B x - A x ∈ E := ⟨x, rfl⟩
    have a : A x ∈ range A := mem_range_self A x
    exact mem_sup.mpr ⟨_, mem_sup_left e, _, mem_sup_left a, sub_add_cancel _ _⟩
  have hq : q A B C ≤ loss (E ⊔ F) S := by
    exact Nat.sub_le_sub_right (finrank_mono (sup_le hb le_sup_right)) _
  rw [dual_loss, dist_symm A B]
  change q A B C + _ + _ ≤ finrank K E + finrank K F
  unfold dist
  have := finrank_mono hd
  have := finrank_mono hc
  have := loss_inf (E ⊔ F) S
  have := finrank_sup_add_finrank_inf_eq E F
  omega

theorem q_le_slack : q A B C ≤ slack A B C := by
  have := join_dual A B C
  unfold slack
  omega

theorem join_bound :
    rho (range B) (range A ⊔ range C) ≤
      slack A B C + slack 0 A B + slack 0 C B := by
  have h := q_le_slack A B C
  have ha := q_le_slack 0 A B
  have hc := q_le_slack 0 C B
  rw [q, range_zero, bot_sup_eq] at ha hc
  unfold q at h
  have := loss_sup (range A) (range C) (range B)
  unfold rho
  omega

#print axioms join_dual
#print axioms join_bound

end
end RankDistance
