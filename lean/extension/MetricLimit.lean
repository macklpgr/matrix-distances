import BoundedMetrics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Sum

/-! Uniform limiting realization of any finite symmetric distance
table whose off-diagonal entries lie in [a, 2a] for some a > 0.
Pad the label set to three points only when necessary. -/
noncomputable section
namespace ParityBlocks
open Filter Topology
variable {ι : Type*} [Fintype ι]

theorem limiting (K : Type*) [Field K] (d : ι → ι → ℝ) (sym : ∀ i j, d i j = d j i)
    (a : ℝ) (ha : 0 < a) (bounds : ∀ i j, i ≠ j → a ≤ d i j ∧ d i j ≤ 2 * a) :
    ∃ (N : ℕ → ℕ) (c : ℕ → ℝ) (A : ∀ k, ι → Square K (N k)),
      (∀ k, 0 < N k ∧ 0 < c k) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i j, i ≠ j →
        |((A k i - A k j).rank : ℝ) / (c k * d i j) - 1| < ε := by
  let J := ι ⊕ Fin (3 - Fintype.card ι)
  let x : J → J → ℝ := fun i j => match i, j with
    | .inl u, .inl v => d u v / a
    | _, _ => 1
  have hn : 3 ≤ Fintype.card J := by
    unfold J
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  have sx : ∀ i j, x i j = x j i := by
    rintro (i|i) (j|j) <;> try rfl
    change d i j / a = d j i / a
    rw [sym]
  have bx : ∀ i j, i ≠ j → 1 ≤ x i j ∧ x i j ≤ 2 := by
    rintro (i|i) (j|j) ne
    · have b := bounds i j (fun h => ne (congrArg Sum.inl h))
      exact ⟨(one_le_div ha).mpr b.1,(div_le_iff₀ ha).mpr b.2⟩
    · exact ⟨le_rfl,one_le_two⟩
    · exact ⟨le_rfl,one_le_two⟩
    · exact ⟨le_rfl,one_le_two⟩
  choose A h using fun k : ℕ => bounded_real K hn x sx bx (k+1) (Nat.succ_pos k)
  let s := (2 : ℝ) ^ (Fintype.card J - 3)
  refine ⟨fun k => (k+1) * 2 ^ (Fintype.card J - 2),
    fun k => ((k+1 : ℕ) : ℝ) * s / a,fun k i => A k (.inl i),?_,?_⟩
  · intro k
    exact ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)),
      div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (pow_pos two_pos _)) ha⟩
  · intro ε he
    have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds he)
    filter_upwards [small] with k hk
    intro i j ne
    have pair := h k (.inl i) (.inl j) (fun eq => ne (Sum.inl.inj eq))
    dsimp only [x] at pair
    rw [div_mul_eq_mul_div,mul_div_assoc]
    refine pair.trans_lt (lt_of_le_of_lt ?_ hk)
    rw [Nat.cast_add,Nat.cast_one]
    apply one_div_le_one_div_of_le
    · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    · linarith [Nat.cast_nonneg (α := ℝ) k]

#print axioms limiting
end ParityBlocks
