import Geodesic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The finite configuration estimate behind the exposed face in Section 9.
The empty label may be any map. -/

namespace RankDistance

open Module LinearMap
noncomputable section

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [DecidableEq ι]
  (M : Finset ι → V →ₗ[K] W)

def imageAt (s : Finset ι) := range (M s - M ∅)

def charge (s t : Finset ι) :=
  slack (M s) (M (s ∪ t)) (M t) + slack (M ∅) (M s) (M (s ∪ t)) +
    slack (M ∅) (M t) (M (s ∪ t))

def atoms (i : ι) := imageAt M {i}

theorem translated (A B C D : V →ₗ[K] W) :
    slack (A - D) (B - D) (C - D) = slack A B C := by
  unfold slack dist
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem charge_bound (s t : Finset ι) :
    rho (imageAt M (s ∪ t)) (imageAt M s ⊔ imageAt M t) ≤ charge M s t := by
  have h := join_bound (M s - M ∅) (M (s ∪ t) - M ∅) (M t - M ∅)
  rw [translated, ← sub_self (M ∅), translated, translated] at h
  exact h

/-- Each new singleton is used once. Any bound per singleton, valid
for all preceding sets, therefore gives an additive error bound. -/
theorem accumulate (cost : ι → ℕ)
    (hc : ∀ s i, i ∉ s → charge M s {i} ≤ cost i) (s : Finset ι) :
    rho (imageAt M s) (s.sup (atoms M)) ≤ ∑ i ∈ s, cost i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [imageAt, sub_self, range_zero, Finset.sup_empty, Finset.sum_empty]
    unfold rho loss
    rw [sup_idem, Nat.sub_self, Nat.add_zero]
  | @insert i s hi ih =>
    have step := (charge_bound M s {i}).trans (hc s i hi)
    rw [Finset.union_singleton] at step
    have contract := (rho_contract (imageAt M s) (s.sup (atoms M)) (atoms M i)).trans ih
    rw [Finset.sup_insert, sup_comm (atoms M i), Finset.sum_insert hi]
    exact (rho_triangle _ _ _).trans (Nat.add_le_add step contract)

variable [Fintype ι]

def delta := ∑ t : Finset ι, ∑ s : Finset ι, charge M s t

theorem reconstruction (s : Finset ι) :
    rho (imageAt M s) (s.sup (atoms M)) ≤ delta M := by
  let c := fun t => ∑ u : Finset ι, charge M u t
  have h (u : Finset ι) (i : ι) (_ : i ∉ u) : charge M u {i} ≤ c {i} :=
    Finset.single_le_sum (f := fun v => charge M v {i}) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)
  have bound : ∑ t ∈ s.image (fun i => ({i} : Finset ι)), c t ≤ delta M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image Finset.singleton_injective.injOn] at bound
  exact (accumulate M (fun i => c {i}) h s).trans bound

def recovered (s : Finset ι) := finrank K (s.sup (atoms M) : Submodule K W)

theorem origin_gap (s : Finset ι) :
    recovered M s ≤ dist (M ∅) (M s) + delta M ∧
    dist (M ∅) (M s) ≤ recovered M s + delta M := by
  rw [dist_symm]
  change recovered M s ≤ finrank K (imageAt M s) + delta M ∧
    finrank K (imageAt M s) ≤ recovered M s + delta M
  have bound := reconstruction M s
  unfold rho at bound
  have lo := dim_le (imageAt M s) (s.sup (atoms M))
  have hi := dim_le (s.sup (atoms M)) (imageAt M s)
  unfold recovered
  omega

/-- Quantitative version of the inverse at zero penalty. Express both
directions additively to avoid truncated subtraction of natural ranks. -/
theorem distance_gap (s t : Finset ι) :
    let a := dist (M s) (M t) + recovered M s + recovered M t
    let b := 2 * recovered M (s ∪ t)
    a ≤ b + 5 * delta M ∧ b ≤ a + 5 * delta M := by
  have pair : charge M s t ≤ delta M := by
    have row : charge M s t ≤ ∑ u : Finset ι, charge M u t :=
      Finset.single_le_sum (f := fun u => charge M u t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s)
    exact row.trans (Finset.single_le_sum
      (f := fun v => ∑ u : Finset ι, charge M u v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t))
  have path (A B C : V →ₗ[K] W) :
      slack A B C + dist A C = dist A B + dist B C := by
    have := join_dual A B C
    exact Nat.sub_add_cancel (by omega)
  have st := path (M s) (M (s ∪ t)) (M t)
  have os := path (M ∅) (M s) (M (s ∪ t))
  have ot := path (M ∅) (M t) (M (s ∪ t))
  rw [dist_symm (M (s ∪ t)) (M t)] at st
  unfold charge at pair
  have := origin_gap M s
  have := origin_gap M t
  have := origin_gap M (s ∪ t)
  dsimp only
  omega

theorem tight_inverse (tight : delta M = 0) (s t : Finset ι) :
    recovered M s = dist (M ∅) (M s) ∧
    dist (M s) (M t) + recovered M s + recovered M t = 2 * recovered M (s ∪ t) := by
  have := origin_gap M s
  have := distance_gap M s t
  omega

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem rank_error (s : Finset ι) :
    |(finrank K (s.sup (atoms M) : Submodule K W) : R) - (dist (M ∅) (M s) : R)| ≤ (delta M : R) := by
  have gap := origin_gap M s
  unfold recovered at gap
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le] <;> omega

/-- Transfer a linear rank inequality to rank distances with the paper's
coefficient on Δ. The hypothesis only needs the given ambient space. -/
theorem penalty (a : Finset ι → R)
    (valid : ∀ U : ι → Submodule K W,
      0 ≤ ∑ s : Finset ι, a s * (finrank K (s.sup U : Submodule K W) : R)) :
    0 ≤ (∑ s : Finset ι, a s * (dist (M ∅) (M s) : R)) +
      (∑ s : Finset ι, |a s|) * (delta M : R) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (valid (atoms M)).trans (Finset.sum_le_sum ?_)
  intro s _
  rw [← sub_le_iff_le_add', ← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (rank_error M s) (abs_nonneg _)

#print axioms reconstruction
#print axioms distance_gap
#print axioms tight_inverse
#print axioms penalty
end
end RankDistance
