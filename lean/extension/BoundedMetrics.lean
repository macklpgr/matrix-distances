import DistanceGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 2, normalized arrays of aspect ratio at most two.
Nearest-grid rounding gives the uniform relative error 1/(2k). -/
noncomputable section
namespace ParityBlocks
variable {ι : Type*} [Fintype ι]

private theorem rounding {k : ℕ} (hk : 0 < k) {s d : ℝ} (hs : 0 < s)
    (hd : 1 ≤ d) :
    |(((k : ℝ) + ↑⌊(k : ℝ) * (d - 1) + 1/2⌋₊) * s) / (k * s * d) - 1| ≤
      1 / (2 * (k : ℝ)) := by
  have p : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have q : 0 < d := zero_lt_one.trans_le hd
  have t := mul_pos (mul_pos p hs) q
  have a := Nat.floor_le (show 0 ≤ (k : ℝ) * (d - 1) + 1/2 from
    add_nonneg (mul_nonneg p.le (sub_nonneg.mpr hd)) (half_pos zero_lt_one).le)
  have b := Nat.lt_floor_add_one ((k : ℝ) * (d - 1) + 1/2)
  rw [div_sub_one t.ne',abs_div,abs_of_pos t]
  apply le_trans (div_le_div_of_nonneg_right (b := s / 2) ?_ t.le)
  · rw [div_le_div_iff₀ t (mul_pos two_pos p)]
    linarith only [mul_le_mul_of_nonneg_left hd (mul_pos p hs).le]
  · rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right a hs.le,
      mul_lt_mul_of_pos_right b hs]

/-- A uniform bound for every positive grid size, with explicit scale and order. -/
theorem bounded_real (K : Type*) [Field K] (hn : 3 ≤ Fintype.card ι)
    (d : ι → ι → ℝ) (sym : ∀ i j, d i j = d j i)
    (bounds : ∀ i j, i ≠ j → 1 ≤ d i j ∧ d i j ≤ 2) (k : ℕ) (hk : 0 < k) :
    ∃ A : ι → Square K (k * 2 ^ (Fintype.card ι - 2)),
      ∀ i j, i ≠ j → |((A i - A j).rank : ℝ) /
        (k * (2 : ℝ) ^ (Fintype.card ι - 3) * d i j) - 1| ≤ 1 / (2 * (k : ℝ)) := by
  let b := fun i j => ⌊(k : ℝ) * (d i j - 1) + 1/2⌋₊
  have le (i j) (ne : i ≠ j) : b i j ≤ k := by
    have h := bounds i j ne
    have kp : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (add_nonneg (mul_nonneg kp (sub_nonneg.mpr h.1))
      (half_pos zero_lt_one).le)).mpr
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left h.2 kp]
  obtain ⟨A,ok⟩ := grid K hn k b (by intro i j; unfold b; rw [sym i]) le
  refine ⟨A,fun i j ne => ?_⟩
  rw [ok i j ne,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  exact rounding hk (pow_pos two_pos _) (bounds i j ne).1

private theorem clear_den (q : ℚ) (hq : 0 ≤ q) (k : ℕ) (h : q.den ∣ k) :
    (⌊(k : ℚ) * q⌋₊ : ℚ) = k * q := by
  obtain ⟨m,rfl⟩ := h
  have hp : 0 ≤ q.num := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) q.den) hq
    rw [Rat.den_mul_eq_num] at this
    exact_mod_cast this
  rw [Nat.cast_mul,mul_comm _ (m : ℚ),mul_assoc,Rat.den_mul_eq_num,
    ← Int.toNat_of_nonneg hp,Int.cast_natCast,← Nat.cast_mul,Nat.floor_natCast]

/-- Exact realization of normalized rational distances. -/
theorem bounded_rational (K : Type*) [Field K] (hn : 3 ≤ Fintype.card ι)
    (d : ι → ι → ℚ) (sym : ∀ i j, d i j = d j i)
    (bounds : ∀ i j, i ≠ j → 1 ≤ d i j ∧ d i j ≤ 2) :
    ∃ (k : ℕ) (A : ι → Square K (k * 2 ^ (Fintype.card ι - 2))), 0 < k ∧
      ∀ i j, i ≠ j → ((A i - A j).rank : ℚ) =
        k * (2 : ℚ) ^ (Fintype.card ι - 3) * d i j := by
  let k := ∏ i, ∏ j, (d i j - 1).den
  have hk : 0 < k := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _
  let b := fun i j => ⌊(k : ℚ) * (d i j - 1)⌋₊
  have le (i j) (ne : i ≠ j) : b i j ≤ k := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [(bounds i j ne).2])
  obtain ⟨A,ok⟩ := grid K hn k b (by intro i j; unfold b; rw [sym i]) le
  refine ⟨k,A,hk,fun i j ne => ?_⟩
  have dvd : (d i j - 1).den ∣ k :=
    (Finset.dvd_prod_of_mem (fun t => (d i t - 1).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun s => ∏ t, (d s t - 1).den) (Finset.mem_univ i))
  have h : (b i j : ℚ) = k * (d i j - 1) :=
    clear_den _ (sub_nonneg.mpr (bounds i j ne).1) k dvd
  rw [ok i j ne,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,h]
  ring

#print axioms bounded_real
#print axioms bounded_rational
end ParityBlocks
