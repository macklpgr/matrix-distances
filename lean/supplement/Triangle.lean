import Subspaces
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Section 5. The three oriented edge spaces live in separate pairs of
coordinates. No invertibility is needed for the rank identity. -/

namespace RankDistance

open LinearMap Module Submodule
noncomputable section

variable {K E W : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W]

abbrev Triple (E : Type*) := E × E × E

def edge12 (A : E →ₗ[K] E) : E →ₗ[K] Triple E :=
  LinearMap.id.prod ((-A).prod 0)

def edge23 (B : E →ₗ[K] E) : E →ₗ[K] Triple E :=
  (0 : E →ₗ[K] E).prod (LinearMap.id.prod (-B))

def edge31 (C : E →ₗ[K] E) : E →ₗ[K] Triple E :=
  (-C).prod ((0 : E →ₗ[K] E).prod LinearMap.id)

variable (A B C : E →ₗ[K] E)

def boundary := (edge12 A).coprod ((edge23 B).coprod (edge31 C))

def around := C.comp (B.comp A) - LinearMap.id

theorem boundary_zero (x y z : E) :
    (x,y,z) ∈ ker (boundary A B C) ↔ x = C z ∧ y = A x ∧ z = B y := by
  simp [mem_ker, boundary, edge12, edge23, edge31, Prod.ext_iff, neg_add_eq_zero,
    ← sub_eq_add_neg, sub_eq_zero]
  intro _; exact and_congr eq_comm eq_comm

/-- Every dependence is uniquely parametrized by its first coordinate. -/
def dependence : ker (around A B C) ≃ₗ[K] ker (boundary A B C) where
  toFun x := ⟨(x, A x, B (A x)), by
    refine (boundary_zero A B C _ _ _).mpr ⟨?_, rfl, rfl⟩
    exact (sub_eq_zero.mp (show C (B (A x)) - x.val = 0 from x.property)).symm⟩
  invFun v := ⟨v.val.1, by
    obtain ⟨h, e, g⟩ := (boundary_zero A B C _ _ _).mp v.property
    change C (B (A v.val.1)) - v.val.1 = 0
    rw [← e, ← g, ← h, sub_self]⟩
  left_inv x := rfl
  right_inv v := by
    obtain ⟨_, e, g⟩ := (boundary_zero A B C _ _ _).mp v.property
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext e.symm (by rw [g, e]))
  map_add' x y := by apply Subtype.ext; simp
  map_smul' t x := by apply Subtype.ext; simp

variable [FiniteDimensional K E]

theorem triangle_rank :
    finrank K (range (edge12 A) ⊔ (range (edge23 B) ⊔ range (edge31 C)) :
      Submodule K (Triple E)) = 2 * finrank K E + finrank K (range (around A B C)) := by
  have h := finrank_range_add_finrank_ker (boundary A B C)
  rw [← (dependence A B C).finrank_eq, boundary, range_coprod, range_coprod,
    finrank_prod, finrank_prod] at h
  have := finrank_range_add_finrank_ker (around A B C)
  omega

variable [FiniteDimensional K W]

private theorem replace_three (X Y Z U V T : Submodule K W) :
    finrank K (X ⊔ (Y ⊔ Z) : Submodule K W) ≤
      finrank K (U ⊔ (V ⊔ T) : Submodule K W) + loss X U + loss Y V + loss Z T := by
  let S := U ⊔ (V ⊔ T)
  have := dim_le (X ⊔ (Y ⊔ Z)) S
  have := loss_sup X (Y ⊔ Z) S
  have := loss_sup Y Z S
  have := loss_anti X (show U ≤ S from le_sup_left)
  have := loss_anti Y (show V ≤ S from le_sup_left.trans le_sup_right)
  have := loss_anti Z (show T ≤ S from le_sup_right.trans le_sup_right)
  change _ ≤ finrank K S + _ + _ + _
  omega

/-- After mapping the formal axes into the ambient space, compare their
edge images with arbitrary replacement spaces. The kernel penalty occurs
only on the upper bound for the formal rank. -/
theorem triangle_error (P : Triple E →ₗ[K] W) (X Y Z : Submodule K W) :
    let U := (range (edge12 A)).map P
    let V := (range (edge23 B)).map P
    let T := (range (edge31 C)).map P
    let n := finrank K (X ⊔ (Y ⊔ Z) : Submodule K W)
    let r := 2 * finrank K E + finrank K (range (around A B C))
    r ≤ n + loss U X + loss V Y + loss T Z + finrank K (ker P) ∧
    n ≤ r + loss X U + loss Y V + loss Z T := by
  intro U V T n r
  let D := range (edge12 A) ⊔ (range (edge23 B) ⊔ range (edge31 C))
  have eq : finrank K D = r := triangle_rank A B C
  have h := restricted_nullity P D
  have m : D.map P = U ⊔ (V ⊔ T) := by unfold D; rw [Submodule.map_sup, Submodule.map_sup]
  rw [m, eq] at h
  have := finrank_mono (show D ⊓ ker P ≤ ker P from inf_le_right)
  have := replace_three U V T X Y Z
  have := replace_three X Y Z U V T
  unfold n
  omega

#print axioms triangle_rank
#print axioms triangle_error
end
end RankDistance
