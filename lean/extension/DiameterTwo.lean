import SharpDistances
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Diam

/-! The sharp construction in matrix coordinates and the normalized
positive part of Theorem 1 for unrestricted matrices. -/
noncomputable section
namespace ParityBlocks
open Module SimpleGraph
variable {ι : Type*} [Fintype ι]

abbrev Square (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

theorem matrices (K : Type*) [Field K] (b : ι → ι → Bool)
    (sym : ∀ i j, b i j = b j i) (hn : 3 ≤ Fintype.card ι) :
    ∃ A : ι → Square K (2 ^ (Fintype.card ι - 2)),
      ∀ i j, i ≠ j → (A i - A j).rank =
        (if b i j then 2 else 1) * 2 ^ (Fintype.card ι - 3) := by
  obtain ⟨E,eg,em,ef,A,dim,ok⟩ := realize K b sym hn
  let v := Module.finBasisOfFinrankEq K E dim
  refine ⟨fun i => LinearMap.toMatrix v v (A i),?_⟩
  intro i j ne
  rw [← map_sub, Matrix.rank_eq_finrank_range_toLin _ v v, Matrix.toLin_toMatrix]
  exact ok i j ne

/-- For positive diameter the order equals the scale times the diameter. -/
theorem graph (K : Type*) [Field K] (G : SimpleGraph ι) (conn : G.Connected)
    (hd : G.diam ≤ 2) :
    ∃ (c : ℕ) (A : ι → Square K (2 ^ (Fintype.card ι - 2))),
      0 < c ∧ (0 < G.diam → c * G.diam = 2 ^ (Fintype.card ι - 2)) ∧
      ∀ i j, (A i - A j).rank = c * G.dist i j := by
  have : Nonempty ι := conn.nonempty
  have bound (i j : ι) : G.dist i j ≤ G.diam :=
    dist_le_diam (connected_iff_ediam_ne_top.mp conn)
  by_cases hn : 3 ≤ Fintype.card ι
  · let b := fun i j => decide (G.diam = 1 ∨ G.dist i j = 2)
    have sym (i j : ι) : b i j = b j i := by unfold b; rw [dist_comm]
    obtain ⟨A,h⟩ := matrices K b sym hn
    let k := 2 ^ (Fintype.card ι - 3)
    have dim : 2 ^ (Fintype.card ι - 2) = k * 2 := by
      rw [show Fintype.card ι - 2 = Fintype.card ι - 3 + 1 by omega,pow_succ]
    refine ⟨if G.diam = 1 then k * 2 else k,A,?_,?_,?_⟩
    · have hk : 0 < k := Nat.pow_pos (by decide)
      split <;> omega
    · intro hp
      rw [dim]
      split
      · rename_i e; rw [e,Nat.mul_one]
      · rw [show G.diam = 2 by omega]
    · intro i j
      by_cases ne : i = j
      · subst i; simp
      rw [h i j ne]
      have hi := conn.pos_dist_of_ne ne
      have hj := bound i j
      rcases (show G.diam = 1 ∨ G.diam = 2 by omega) with d | d
      · simp [b,d,show G.dist i j = 1 by omega,k,Nat.mul_comm]
      · rcases (show G.dist i j = 1 ∨ G.dist i j = 2 by omega) with e | e <;>
          simp [b,d,e,k,Nat.mul_comm]
  · obtain ⟨x,y,h⟩ := exists_dist_eq_diam (G := G)
    obtain ⟨p,hp,he⟩ := conn.exists_path_of_dist x y
    have lt := hp.length_lt_natCard
    rw [he,h,Nat.card_eq_fintype_card] at lt
    rw [show Fintype.card ι - 2 = 0 by omega,pow_zero]
    let f := Fintype.equivFin ι
    refine ⟨1,fun i => if (f i).val = 0 then 0 else 1,by decide,by intro; omega,?_⟩
    intro i j
    by_cases e : i = j
    · subst i; simp
    have ne : (f i).val ≠ (f j).val := fun eq => e (f.injective (Fin.ext eq))
    have hi := conn.pos_dist_of_ne e
    have hj := bound i j
    rw [show G.dist i j = 1 by omega,Nat.mul_one]
    dsimp only
    split <;> split
    · omega
    · rw [zero_sub,Matrix.rank_of_isUnit (-1 : Square K 1) isUnit_one.neg,Fintype.card_fin]
    · rw [sub_zero,Matrix.rank_one,Fintype.card_fin]
    · omega

#print axioms matrices
#print axioms graph
end ParityBlocks
