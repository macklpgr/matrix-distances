import ScalarDescent
import DiameterTwo

/-! Graphs of maps convert any finite configuration to half-rank
idempotents. The order and every rank distance grow by the same factor. -/
noncomputable section
namespace RankDistance
open Module LinearMap Submodule
universe u v
variable {K : Type u} {V : Type v} {ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem graph_dim (A : V →ₗ[K] V) : finrank K A.graph = finrank K V := by
  rw [graph_eq_range_prod]
  exact finrank_range_of_inj (fun _ _ h => congrArg Prod.fst h)

variable [FiniteDimensional K V]

theorem graph_join (A B : V →ₗ[K] V) :
    finrank K (A.graph ⊔ B.graph : Submodule K (V × V)) = finrank K V + dist A B := by
  let f := (LinearMap.id.prod A).domRestrict (ker (A-B))
  have eq : f.range = A.graph ⊓ B.graph := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨rfl,sub_eq_zero.mp (show A x - B x = 0 from x.property)⟩
    · rintro ⟨h,g⟩
      refine ⟨⟨p.1,sub_eq_zero.mpr ((mem_graph_iff A p).mp h |>.symm.trans
        ((mem_graph_iff B p).mp g))⟩,Prod.ext rfl ((mem_graph_iff A p).mp h).symm⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have d := finrank_sup_add_finrank_inf_eq A.graph B.graph
  rw [← eq,finrank_range_of_inj inj,graph_dim,graph_dim] at d
  have := finrank_range_add_finrank_ker (A-B)
  unfold dist
  omega

variable [Fintype ι]

theorem half_rank (A : ι → V →ₗ[K] V) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (k : ℕ) (P : ι → W →ₗ[K] W), 0 < k ∧ finrank K W = k * finrank K V ∧
      (∀ i, IsIdempotentElem (P i) ∧ 2 * finrank K (P i).range = finrank K W) ∧
      ∀ i j, dist (P i) (P j) = k * dist (A i) (A j) := by
  obtain ⟨W,wg,wm,wf,e,P,he,dim,idm,rk,eq⟩ := subspace_models (fun i => (A i).graph)
  rw [finrank_prod, Nat.mul_add] at dim
  refine ⟨W,wg,wm,wf,2*e,P,by omega,by rw [dim,Nat.mul_assoc,two_mul],?_,?_⟩
  · intro i
    exact ⟨idm i, by rw [rk,graph_dim,two_mul,dim]⟩
  · intro i j
    have h := eq i j
    rw [graph_dim,graph_dim,graph_join, two_mul,Nat.mul_add,Nat.mul_add] at h
    rw [Nat.mul_assoc,two_mul]
    omega

/-- Normalized Theorem 1(i) in matrix coordinates, with half-rank idempotents. -/
theorem idempotent_graph (K : Type u) [Field K] (G : SimpleGraph ι) (conn : G.Connected)
    (hd : G.diam ≤ 2) :
    ∃ (N c : ℕ) (P : ι → Matrix (Fin N) (Fin N) K), 0 < N ∧ 0 < c ∧
      (0 < G.diam → c * G.diam = N) ∧
      (∀ i, P i * P i = P i ∧ 2 * (P i).rank = N) ∧
      ∀ i j, (P i - P j).rank = c * G.dist i j := by
  obtain ⟨c,A,hc,norm,eq⟩ := ParityBlocks.graph K G conn hd
  obtain ⟨W,wg,wm,wf,k,P,hk,dim,prop,h⟩ := half_rank (fun i => (A i).mulVecLin)
  rw [Module.finrank_pi,Fintype.card_fin] at dim
  let b := Module.finBasis K W
  refine ⟨finrank K W,k*c,fun i => LinearMap.toMatrix b b (P i),
    by rw [dim]; exact Nat.mul_pos hk (Nat.pow_pos (by decide)),Nat.mul_pos hk hc,?_,?_,?_⟩
  · intro hp
    rw [Nat.mul_assoc,norm hp,dim]
  · intro i
    constructor
    · rw [← LinearMap.toMatrix_comp]
      exact congrArg (LinearMap.toMatrix b b) (show (P i).comp (P i) = P i from (prop i).1)
    · rw [Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix]
      exact (prop i).2
  · intro i j
    rw [← map_sub,Matrix.rank_eq_finrank_range_toLin _ b b,Matrix.toLin_toMatrix]
    have e := h i j
    unfold dist at e
    rw [e, ← map_sub, Matrix.finrank_range_mulVecLin,eq,Nat.mul_assoc]

#print axioms graph_join
#print axioms half_rank
#print axioms idempotent_graph
end RankDistance
