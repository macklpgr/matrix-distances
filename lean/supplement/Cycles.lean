import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The 6k-symbol construction in Section 8. Positions number the single
joined cycle. Functions on symbols carry the pullback action, so the first
letter in a product acts first on the coordinate index. -/

namespace JoinedCycle

open Equiv Module LinearMap

abbrev Symbol (k : ℕ) := Fin (2*k) × Fin 3

variable {k : ℕ}

theorem size (k : ℕ) : Fintype.card (Symbol k) = 6*k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

def stepA (x : Symbol k) : Symbol k :=
  (⟨if x.2.val < 2 then x.1.val else if x.1.val+1 < 2*k then x.1.val+1 else 0,
    by split <;> first | omega | split <;> omega⟩,
   ⟨(x.2.val+1)%3, by omega⟩)

def stepB (x : Symbol k) : Symbol k :=
  (⟨if x.1.val < k then x.1.val+k else if x.1.val+1 < 2*k then x.1.val+1-k else 0,
    by split <;> first | omega | split <;> omega⟩,
   ⟨if x.1.val = 0 then (5-x.2.val)%3 else (6-x.2.val)%3, by split <;> omega⟩)

abbrev index (x : Symbol k) : Fin (6*k) :=
  ⟨3*x.1.val+x.2.val, by omega⟩

/-- The offset of a lap of length 2k, written without variable products. -/
def lap (k p : ℕ) := if p = 0 then 0 else if p = 1 then 2*k else 4*k

def place (x : Symbol k) : Fin (6*k) :=
  let i := x.1.val
  let j := x.2.val
  ⟨if i = 0 then lap k j
   else if i < k then 2*i + lap k ((j+2)%3)
   else 2*(i-k)+1 + lap k ((5-j)%3), by
    dsimp [lap, i, j]
    repeat' first | omega | split⟩

def advance (n : Fin (6*k)) : Fin (6*k) :=
  ⟨if n.val+1 < 6*k then n.val+1 else 0, by split <;> omega⟩

theorem index_step (x : Symbol k) : index (stepA x) = advance (index x) := by
  simp only [stepA, index, advance, Fin.ext_iff]
  split_ifs <;> omega

theorem place_step (x : Symbol k) : place (stepB x) = advance (place x) := by
  simp only [stepB, place, advance, Fin.ext_iff, lap]
  repeat' first | omega | split

theorem index_inj : Function.Injective (index (k := k)) := by
  intro x y h
  simp only [index, Fin.ext_iff] at h
  simp only [Prod.ext_iff, Fin.ext_iff]
  omega

theorem place_inj : Function.Injective (place (k := k)) := by
  intro x y h
  simp only [place, lap, Fin.ext_iff] at h
  simp only [Prod.ext_iff, Fin.ext_iff]
  repeat' first | omega | split at h

theorem advance_inj : Function.Injective (advance (k := k)) := by
  intro x y h
  simp only [advance, Fin.ext_iff] at h
  repeat' first | omega | split at h

theorem disagree (x : Symbol k) : stepA (stepB x) ≠ stepB (stepA x) := by
  simp only [stepA, stepB, ne_eq, Prod.ext_iff, Fin.ext_iff]
  repeat' first | omega | split

noncomputable section

def a (k : ℕ) : Perm (Symbol k) :=
  Equiv.ofBijective stepA ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y h => index_inj (advance_inj (by rw [← index_step, ← index_step, h])), rfl⟩)

def b (k : ℕ) : Perm (Symbol k) :=
  Equiv.ofBijective stepB ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y h => place_inj (advance_inj (by rw [← place_step, ← place_step, h])), rfl⟩)

def numbering (f : Symbol k → Fin (6*k)) (hf : Function.Injective f) : Symbol k ≃ Fin (6*k) :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hf, by rw [size, Fintype.card_fin]⟩)

def s (k : ℕ) : Perm (Symbol k) :=
  (numbering place place_inj).trans (numbering index index_inj).symm

theorem index_s (x : Symbol k) : index (s k x) = place x :=
  (numbering index index_inj).apply_symm_apply (place x)

theorem conjugacy (x : Symbol k) : s k (b k x) = a k (s k x) := by
  apply index_inj
  change index (s k (stepB x)) = index (stepA (s k x))
  rw [index_s, index_step, index_s, place_step]

def rel (k : ℕ) : Perm (Symbol k) := (a k ^ 3)⁻¹ * b k ^ 2

def word (k : ℕ) : Perm (Symbol k) := (a k * b k)⁻¹ * (b k * a k)

theorem word_moves (x : Symbol k) : word k x ≠ x := by
  intro h
  have he := congrArg (a k * b k) h
  rw [word, ← Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul] at he
  exact disagree x he.symm

theorem cube (x : Symbol k) : (a k ^ 3) x =
    (⟨if x.1.val+1 < 2*k then x.1.val+1 else 0, by split <;> omega⟩, x.2) := by
  change stepA (stepA (stepA x)) = _
  rcases x with ⟨i,j⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;> simp [stepA]

/-- At the two block ends exchange the blocks. At the two ends of the
full interval rotate the residues in opposite directions. -/
def move (x : Symbol k) : Symbol k :=
  (⟨if x.1.val = k-1 then 2*k-1 else if x.1.val = 2*k-1 then k-1 else x.1.val,
     by split <;> first | omega | split <;> omega⟩,
   ⟨if x.1.val = 0 then (x.2.val+1)%3
     else if x.1.val = 2*k-1 then (x.2.val+2)%3 else x.2.val,
     by split <;> first | omega | split <;> omega⟩)

theorem rel_apply (x : Symbol k) : rel k x = move x := by
  apply (a k ^ 3).injective
  rw [rel, ← Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul, cube]
  change stepB (stepB x) = _
  simp only [stepB, move, Prod.ext_iff, Fin.ext_iff]
  constructor <;> repeat' first | omega | split

#print axioms conjugacy
#print axioms word_moves
#print axioms rel_apply
end
end JoinedCycle
