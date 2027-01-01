import RealProjections

/-! Theorem 1(i), both real restrictions at the prescribed scale. -/
noncomputable section
namespace RankDistance
open Module ParityBlocks
variable {ι : Type*} [Fintype ι]

theorem real_graph (G : SimpleGraph ι) (conn : G.Connected) (hd : G.diam ≤ 2) :
    ∃ (N c : ℕ) (P Q : ι → Square ℝ N),
      N = 2 * 2 ^ (Fintype.card ι - 2) ∧ 0 < c ∧
      (0 < G.diam → c * G.diam = N) ∧
      (∀ i, HalfProjection (P i) ∧ Reflection (Q i)) ∧
      ∀ i j, (P i - P j).rank = c * G.dist i j ∧
        (Q i - Q j).rank = c * G.dist i j := by
  obtain ⟨c,A,pos,norm,ok⟩ := ParityBlocks.graph ℝ G conn hd
  obtain ⟨P,prop,h⟩ := real_models (fun i => (A i).mulVecLin)
  refine ⟨_,2*c,P,fun i => reflect (P i),?_,by omega,?_,prop,?_⟩
  · rw [Module.finrank_pi,Fintype.card_fin]
  · intro hp
    rw [Nat.mul_assoc,norm hp,Module.finrank_pi,Fintype.card_fin]
  · intro i j
    have e := h i j
    unfold RankDistance.dist at e
    rw [← map_sub,Matrix.finrank_range_mulVecLin,ok,← Nat.mul_assoc] at e
    exact e

#print axioms real_graph
end RankDistance
