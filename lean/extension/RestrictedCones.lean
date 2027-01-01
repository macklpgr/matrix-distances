import ExposedFace
import RealProjections

/-! Changing the permitted matrix class does not change the cone in
Section 9. In fact the equalities already hold before closure. -/
noncomputable section
namespace RankFace
open RankDistance Module ParityBlocks
universe u
variable {K : Type u} [Field K] {ι : Type*}

variable (K ι) in
def halfGen : Set (Dists ι) :=
  {d | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
    (P : Finset ι → V →ₗ[K] V),
    (∀ i, IsIdempotentElem (P i) ∧ 2 * finrank K (P i).range = finrank K V) ∧
    d = distances P}

variable (ι) in
def realGen (C : ∀ {n : ℕ}, Square ℝ n → Prop) : Set (Dists ι) :=
  {d | ∃ (n : ℕ) (P : Finset ι → Square ℝ n), (∀ i, C (P i)) ∧
    d = fun s t => ((P s - P t).rank : ℝ)}

private theorem same_hull {S : Set (Dists ι)} (sub : S ⊆ distGen K ι)
    (rescale : ∀ d ∈ distGen K ι, ∃ c : ℝ, 0 < c ∧ c • d ∈ S) :
    PointedCone.hull ℝ S = PointedCone.hull ℝ (distGen K ι) := by
  apply le_antisymm (Submodule.span_mono sub)
  apply Submodule.span_le.mpr
  intro d hd
  obtain ⟨c,hc,h⟩ := rescale d hd
  exact (PointedCone.smul_mem_iff _ hc).mp (PointedCone.subset_hull h)

variable (K ι) in
theorem half_hull [Fintype ι] :
    PointedCone.hull ℝ (halfGen K ι) = PointedCone.hull ℝ (distGen K ι) := by
  apply same_hull
  · rintro _ ⟨V,vg,vm,vf,P,_,rfl⟩
    exact ⟨V,vg,vm,vf,P,rfl⟩
  · rintro _ ⟨V,vg,vm,vf,M,rfl⟩
    obtain ⟨W,wg,wm,wf,k,P,hk,_,prop,eq⟩ := half_rank M
    refine ⟨k,by exact_mod_cast hk,W,wg,wm,wf,P,prop,?_⟩
    funext s t
    simp only [Pi.smul_apply,smul_eq_mul,distances,eq,Nat.cast_mul]

private theorem real_sub (C : ∀ {n : ℕ}, Square ℝ n → Prop) : realGen ι C ⊆ distGen ℝ ι := by
  rintro _ ⟨n,P,_,rfl⟩
  refine ⟨Fin n → ℝ,inferInstance,inferInstance,inferInstance,fun i => (P i).mulVecLin,?_⟩
  funext s t
  simp only [distances,RankDistance.dist]
  rw [← map_sub,Matrix.finrank_range_mulVecLin]

variable (ι) in
theorem real_hulls :
    PointedCone.hull ℝ (realGen ι HalfProjection) = PointedCone.hull ℝ (distGen ℝ ι) ∧
    PointedCone.hull ℝ (realGen ι Reflection) = PointedCone.hull ℝ (distGen ℝ ι) := by
  constructor
  · apply same_hull (real_sub HalfProjection)
    rintro _ ⟨V,vg,vm,vf,M,rfl⟩
    obtain ⟨P,h,e⟩ := real_models M
    refine ⟨2,two_pos,_,P,fun i => (h i).1,?_⟩
    funext s t
    simp only [Pi.smul_apply,smul_eq_mul,distances,(e s t).1,Nat.cast_mul,Nat.cast_ofNat]
  · apply same_hull (real_sub Reflection)
    rintro _ ⟨V,vg,vm,vf,M,rfl⟩
    obtain ⟨P,h,e⟩ := real_models M
    refine ⟨2,two_pos,_,fun i => reflect (P i),fun i => (h i).2,?_⟩
    funext s t
    simp only [Pi.smul_apply,smul_eq_mul,distances,(e s t).2,Nat.cast_mul,Nat.cast_ofNat]

variable (K ι) in
theorem half_cone [Fintype ι] :
    (PointedCone.hull ℝ (halfGen K ι)).closure = distCone K ι :=
  congrArg PointedCone.closure (half_hull K ι)

variable (ι) in
theorem real_cones :
    (PointedCone.hull ℝ (realGen ι HalfProjection)).closure = distCone ℝ ι ∧
    (PointedCone.hull ℝ (realGen ι Reflection)).closure = distCone ℝ ι :=
  ⟨congrArg PointedCone.closure (real_hulls ι).1,
    congrArg PointedCone.closure (real_hulls ι).2⟩

#print axioms half_cone
#print axioms real_cones
end RankFace
