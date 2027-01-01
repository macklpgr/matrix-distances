import Std

/-! The joined permutation of Section 8.
A symbol (i,j) denotes 3*i+j with i=k*h+u.  A cycle position (t,p)
denotes t+2*k*p with t=2*u+h.  All results hold for arbitrary k > 0. -/
namespace Shift

abbrev Pair := Nat × Nat
def valid (k : Nat) (x : Pair) := x.1 < 2*k ∧ x.2 < 3

def a (k : Nat) (x : Pair) : Pair :=
  if x.2 < 2 then (x.1, x.2 + 1)
  else (if x.1+1 < 2*k then x.1+1 else 0, 0)

-- At i=0 cycle through the three original successors in order 1,2,0.
def b (k : Nat) (x : Pair) : Pair :=
  if x.1 = 0 then (k, (5-x.2)%3)
  else if x.1 < k then (x.1+k, (6-x.2)%3)
  else (if x.1+1 < 2*k then x.1+1-k else 0, (6-x.2)%3)

def position (k : Nat) (x : Pair) : Pair :=
  if x.1 = 0 then (0,x.2)
  else if x.1 < k then (2*x.1, (x.2+2)%3)
  else (2*(x.1-k)+1, (5-x.2)%3)

def symbol (k : Nat) (y : Pair) : Pair :=
  if y.1 = 0 then (0,y.2)
  else if y.1%2 = 0 then (y.1/2, (y.2+1)%3)
  else (y.1/2+k, (5-y.2)%3)

def nextPos (k : Nat) (y : Pair) : Pair :=
  if y.1+1 < 2*k then (y.1+1,y.2) else (0,(y.2+1)%3)

variable {k : Nat} {x : Pair}

set_option maxHeartbeats 4000000

theorem inverseLeft (h : valid k x) :
    valid k (position k x) ∧ symbol k (position k x) = x := by
  rcases x with ⟨i,j⟩
  simp only [valid, position, symbol] at *
  repeat' first | omega | split
  all_goals simp <;> try omega

theorem inverseRight (h : valid k x) :
    valid k (symbol k x) ∧ position k (symbol k x) = x := by
  rcases x with ⟨i,j⟩
  simp only [valid, position, symbol] at *
  repeat' first | omega | split
  all_goals simp <;> try omega

theorem conjugacy (h : valid k x) :
    valid k (b k x) ∧ position k (b k x) = nextPos k (position k x) := by
  rcases x with ⟨i,j⟩
  simp only [valid, b, nextPos, position] at *
  repeat' first | omega | split
  all_goals simp <;> try omega

theorem neverCommute (h : valid k x) :
    a k (b k x) ≠ b k (a k x) := by
  rcases x with ⟨i,j⟩
  simp only [valid, b, a] at *
  repeat' first | omega | split
  all_goals simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem shiftByThree (h : valid k x) :
    a k (a k (a k x)) = (if x.1+1 < 2*k then x.1+1 else 0, x.2) := by
  rcases x with ⟨i,j⟩
  simp only [valid, a] at *
  repeat' first | omega | split
  all_goals simp <;> try omega

theorem relator (h : valid k x) (bad : b k (b k x) ≠ a k (a k (a k x))) :
    x.1 = 0 ∨ x.1 = k-1 ∨ x.1 = 2*k-1 := by
  rw [shiftByThree h] at bad
  rcases x with ⟨i,j⟩
  simp only [valid, b] at *
  repeat' first | omega | split at bad
  all_goals simp only [ne_eq, Prod.mk.injEq] at bad <;> omega

#print axioms inverseLeft
#print axioms inverseRight
#print axioms conjugacy
#print axioms neverCommute
#print axioms relator
end Shift
