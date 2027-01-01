import Cycles
import Defect

/-! Exact ranks for the two words of the Section 8 example. -/

namespace JoinedCycle

open Equiv Module

variable (K : Type*) [Field K] {k : ℕ}

private def up (j : Fin 3) : Fin 3 := ⟨(j.val+1)%3, by omega⟩
private def down (j : Fin 3) : Fin 3 := ⟨(j.val+2)%3, by omega⟩

private theorem residues (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega

/-- Two disjoint exceptional cycles on blocks X and Y,Z. Keep just
(X,0) and (Y,0) on those cycles, and all the fixed symbols. -/
private theorem two_cycles (p : Perm (Symbol k)) (X Y Z : Fin (2*k))
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (hx : ∀ j, p (X,j) = (X,up j))
    (hy : ∀ j, p (Y,j) = (Z,j))
    (hz : ∀ j, p (Z,j) = (Y,down j))
    (ho : ∀ i j, i ≠ X → i ≠ Y → i ≠ Z → p (i,j) = (i,j)) :
    defect K (action K p) = 7 := by
  let D : Finset (Symbol k) := {(X,1), (X,2), (Y,1), (Y,2), (Z,0), (Z,1), (Z,2)}
  have card : D.card = 7 := by
    simp [D, Finset.card_insert_of_notMem, xy, xz, yz]
  let r : Symbol k → Symbol k := fun (i,j) =>
    if i = X then (X,0) else if i = Y ∨ i = Z then (Y,0) else (i,j)
  rw [← card]
  apply rank_by_representatives K p D r
  · rintro ⟨i,j⟩
    dsimp [r]
    split_ifs with h e
    · simp [D, xz]
    · simp [D, yz]
    · simp [D, h, not_or.mp e]
  · rintro ⟨i,j⟩ h
    rcases residues j with rfl | rfl | rfl <;> simp [D] at h <;> simp [r, h]
    split_ifs <;> simp_all
  · rintro ⟨i,j⟩
    by_cases h : i = X
    · subst i; simp [hx, r]
    by_cases e : i = Y
    · subst i; simp [hy, r, xy.symm, xz.symm]
    by_cases g : i = Z
    · subst i; simp [hz, r, xy.symm, xz.symm]
    rw [ho i j h e g]
  · intro f hf
    have fx (j) : f (X,up j) = f (X,j) := by rw [← hx, hf]
    have fy (j) : f (Z,j) = f (Y,j) := by rw [← hy, hf]
    have fz (j) : f (Y,down j) = f (Y,j) := by rw [← hz, hf, fy]
    have cx (j) : f (X,0) = f (X,j) := by
      rcases residues j with rfl | rfl | rfl
      · rfl
      · exact (fx 0).symm
      · exact (fx 2)
    have cy (j) : f (Y,0) = f (Y,j) := by
      rcases residues j with rfl | rfl | rfl
      · rfl
      · exact fz 1
      · exact (fz 0).symm
    rintro ⟨i,j⟩
    dsimp [r]
    split_ifs with h e
    · subst i; exact cx j
    · rcases e with rfl | rfl
      · exact cy j
      · exact (cy j).trans (fy j).symm
    · rfl

theorem relator_large (hk : 1 < k) : defect K (action K (rel k)) = 7 := by
  let X : Fin (2*k) := ⟨0, by omega⟩
  let Y : Fin (2*k) := ⟨k-1, by omega⟩
  let Z : Fin (2*k) := ⟨2*k-1, by omega⟩
  apply two_cycles K (rel k) X Y Z
  all_goals
    intros
    simp only [rel_apply, move, up, down, Prod.ext_iff, ne_eq, Fin.ext_iff, ite_true, X, Y, Z] at *
    repeat' first | trivial | omega | split

/-- When k = 1 the two block ends account for all six symbols.
Each second-block symbol is paired with a first-block symbol. -/
theorem relator_one : defect K (action K (rel 1)) = 3 := by
  let D : Finset (Symbol 1) := {(1,0), (1,1), (1,2)}
  let r : Symbol 1 → Symbol 1 := fun (i,j) => (0, if i = 0 then j else down j)
  have card : D.card = 3 := by decide
  rw [← card]
  apply rank_by_representatives K (rel 1) D r
  · intro x; simp [r, D]
  · rintro ⟨i,j⟩ h
    have e : i = 0 ∨ i = 1 := (show ∀ x : Fin (2*1), x = 0 ∨ x = 1 by decide) i
    rcases e with rfl | rfl
    · simp [r]
    · rcases residues j with rfl | rfl | rfl <;> simp [D] at h
  · intro x
    rw [rel_apply]
    exact (show ∀ y : Symbol 1, r (move y) = r y by decide) x
  · intro f hf
    rintro ⟨i,j⟩
    have e : i = 0 ∨ i = 1 := (show ∀ x : Fin (2*1), x = 0 ∨ x = 1 by decide) i
    rcases e with rfl | rfl
    · rfl
    · rw [← hf (1,j), rel_apply]
      rfl

theorem relator_rank (hk : 0 < k) :
    defect K (action K (rel k)) = if k = 1 then 3 else 7 := by
  split
  · subst k; exact relator_one K
  · exact relator_large K (by omega)

theorem conjugate_action :
    action K (s k) * action K (a k) * (action K (s k))⁻¹ = action K (b k) := by
  ext f i
  change f ((s k).symm (a k (s k i))) = f (b k i)
  rw [← conjugacy, Equiv.symm_apply_apply]

/-- Simultaneous witnesses for the two words, over fields with at least
three distinct units. The rank calculation for the relator alone is
independent of this size hypothesis. -/
theorem witnesses (hk : 0 < k) (colours : Fin 3 ↪ Kˣ) :
    ∃ A S T : (Symbol k → K) ≃ₗ[K] (Symbol k → K),
      defect K (S * A ^ 2 * S⁻¹ * (A ^ 3)⁻¹) = (if k = 1 then 3 else 7) ∧
      defect K (comm (comm A (S * A * S⁻¹)) T) = 6*k := by
  obtain ⟨c, hc⟩ := three_colours (word k) word_moves
  let d := fun i => colours (c i)
  refine ⟨action K (a k), action K (s k), diagonal K d, ?_, ?_⟩
  · have square (S A : (Symbol k → K) ≃ₗ[K] (Symbol k → K)) :
        S * A ^ 2 * S⁻¹ = (S * A * S⁻¹) ^ 2 := by
      simp only [pow_two, mul_assoc, inv_mul_cancel_left]
    rw [square, conjugate_action]
    exact relator_rank K hk
  · rw [conjugate_action, ← size]
    exact diagonal_full K (word k) d (fun i h => hc i (colours.injective h))

#print axioms relator_rank
#print axioms witnesses
end JoinedCycle
