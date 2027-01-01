import Mathlib.GroupTheory.OrderOfElement

/-! The finite quotient obstruction in Section 8. Only the element a
needs to have finite order. -/

namespace JoinedCycle

variable {G : Type*} [Group G]

private theorem conjugate_pow (s a : G) (n : ℕ) :
    (s * a * s⁻¹) ^ n = s * a ^ n * s⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- If a² and a³ are conjugate then any exponent killing a² kills a.
Hence a finite order must be odd, and the conjugate of a is a power of a. -/
theorem conjugate_is_power (a s : G) (ha : IsOfFinOrder a)
    (h : s * a ^ 2 * s⁻¹ = a ^ 3) : ∃ t : ℕ, s * a * s⁻¹ = a ^ t := by
  have odd : 2 * ((orderOf a + 1) / 2) = orderOf a + 1 := by
    by_contra hn
    let m := orderOf a / 2
    have pos := ha.orderOf_pos
    have even : 2 * m = orderOf a := by dsimp [m]; omega
    have two : (a ^ 2) ^ m = 1 := by rw [← pow_mul, even, pow_orderOf_eq_one]
    have three : (a ^ 3) ^ m = 1 := by
      rw [← h, conjugate_pow, two, mul_one, mul_inv_cancel]
    have small : a ^ m = 1 := by
      rw [← pow_mul, show 3*m = 2*m + m by omega, pow_add, pow_mul, two, one_mul] at three
      exact three
    have le := Nat.le_of_dvd (show 0 < m by omega) (orderOf_dvd_iff_pow_eq_one.mpr small)
    omega
  refine ⟨3 * ((orderOf a + 1) / 2), ?_⟩
  rw [pow_mul, ← h, conjugate_pow, ← pow_mul, odd, pow_succ, pow_orderOf_eq_one, one_mul]

theorem finite_obstruction [Finite G] (a s : G) (h : s * a ^ 2 * s⁻¹ = a ^ 3) :
    a * (s * a * s⁻¹) * a⁻¹ * (s * a * s⁻¹)⁻¹ = 1 := by
  obtain ⟨t, ht⟩ := conjugate_is_power a s (isOfFinOrder_of_finite a) h
  rw [ht, ← pow_succ', pow_succ, mul_assoc (a ^ t), mul_inv_cancel, mul_one, mul_inv_cancel]

#print axioms finite_obstruction
end JoinedCycle
