import Penalty
import Mathlib.Tactic.Linarith

/-! Quantitative recovery in Section 3, with each subset labelled by
the map at its closure. Only the target distance formula is needed. -/

namespace RankDistance

open Module LinearMap

variable {K V W ι R : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Field R]

theorem slack_cast [FiniteDimensional K V] [FiniteDimensional K W] (A B C : V →ₗ[K] W) :
    (slack A B C : R) = (dist A B : R) + dist B C - dist A C := by
  have h := join_dual A B C
  have h' : dist A C ≤ dist A B + dist B C := by omega
  rw [slack, Nat.cast_sub h', Nat.cast_add]

variable [LinearOrder R] [DecidableEq ι] (M : Finset ι → V →ₗ[K] W) (h : Finset ι → R) (μ : R)

def fits : Prop :=
  ∀ s t, |(dist (M s) (M t) : R) - (2 * h (s ∪ t) - h s - h t)| ≤ μ

theorem origin_error (zero : h ∅ = 0) (err : fits M h μ) (s : Finset ι) :
    |(dist (M ∅) (M s) : R) - h s| ≤ μ := by
  have e := err ∅ s
  rw [Finset.empty_union, zero, sub_zero, two_mul, add_sub_cancel_right] at e
  exact e

variable [FiniteDimensional K V] [FiniteDimensional K W] [IsStrictOrderedRing R]

theorem charge_le (zero : h ∅ = 0) (err : fits M h μ) (s t : Finset ι) :
    (charge M s t : R) ≤ 9 * μ := by
  have es := (abs_le.mp (err s (s ∪ t))).2
  have et := (abs_le.mp (err (s ∪ t) t)).2
  have et' := (abs_le.mp (err t (s ∪ t))).2
  rw [Finset.union_eq_right.mpr Finset.subset_union_left] at es
  rw [Finset.union_eq_left.mpr Finset.subset_union_right] at et
  rw [Finset.union_eq_right.mpr Finset.subset_union_right] at et'
  have st := (abs_le.mp (err s t)).1
  have os := (abs_le.mp (origin_error M h μ zero err s)).2
  have ot := (abs_le.mp (origin_error M h μ zero err t)).2
  have oj := (abs_le.mp (origin_error M h μ zero err (s ∪ t))).1
  rw [charge, Nat.cast_add, Nat.cast_add, slack_cast, slack_cast, slack_cast]
  linarith

/-- Starting with the singleton itself saves one join on every nonempty set. -/
theorem prefix_bound (zero : h ∅ = 0) (err : fits M h μ) (s : Finset ι)
    (hs : s.Nonempty) :
    (rho (imageAt M s) (s.sup (atoms M)) : R) + 9 * μ ≤ (s.card : R) * (9 * μ) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    by_cases ne : s.Nonempty
    · have join := charge_bound M s {i}
      rw [Finset.union_singleton] at join
      have step := (rho_triangle _ _ _).trans (Nat.add_le_add join
        (rho_contract (imageAt M s) (s.sup (atoms M)) (atoms M i)))
      have realStep := (Nat.cast_le (α := R)).mpr step
      rw [Nat.cast_add] at realStep
      rw [Finset.sup_insert, sup_comm (atoms M i), Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one]
      linarith only [realStep, ih ne, charge_le M h μ zero err s {i}]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.insert_empty,
        Finset.sup_singleton, atoms, rho, loss, sup_idem, Nat.sub_self, Nat.add_zero,
        Nat.cast_zero, zero_add, Finset.card_singleton, Nat.cast_one, one_mul]

theorem transfer (zero : h ∅ = 0) (err : fits M h μ) (s : Finset ι) (hs : s.Nonempty) :
    |(finrank K (s.sup (atoms M) : Submodule K W) : R) - h s| ≤
      (1 + 9 * ((s.card : R) - 1)) * μ := by
  have e := abs_le.mp (origin_error M h μ zero err s)
  rw [dist_symm] at e
  change -μ ≤ (finrank K (imageAt M s) : R) - h s ∧
    (finrank K (imageAt M s) : R) - h s ≤ μ at e
  have r := prefix_bound M h μ zero err s hs
  rw [rho, Nat.cast_add] at r
  have x := (Nat.cast_le (α := R)).mpr (dim_le (imageAt M s) (s.sup (atoms M)))
  have y := (Nat.cast_le (α := R)).mpr (dim_le (s.sup (atoms M)) (imageAt M s))
  rw [Nat.cast_add] at x y
  have nx := Nat.cast_nonneg (α := R) (loss (imageAt M s) (s.sup (atoms M)))
  have ny := Nat.cast_nonneg (α := R) (loss (s.sup (atoms M)) (imageAt M s))
  rw [abs_le]
  constructor <;> linarith

#print axioms transfer
end RankDistance
