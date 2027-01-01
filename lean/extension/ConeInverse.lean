import ConeCoordinates

/-! Pass the two finite error estimates to arbitrary conic combinations.
When the penalty tends to zero they pin down both limiting coordinates. -/
noncomputable section
namespace RankFace
open RankDistance Filter Topology
variable {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι]

private def Fits (d : Dists ι) (r : Ranks ι) : Prop :=
  (∀ s, |r s - R d s| ≤ Δ d) ∧
  (∀ s t, |d s t - L r s t| ≤ 5 * Δ d)

private theorem add_error {x y a b u v : ℝ} (h : |x-a| ≤ u) (g : |y-b| ≤ v) :
    |x+y-(a+b)| ≤ u+v := by
  rw [show x+y-(a+b) = (x-a)+(y-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add h g)

private theorem scale_error {x a u c : ℝ} (hc : 0 ≤ c) (h : |x-a| ≤ u) :
    |c*x-c*a| ≤ c*u := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h hc

private theorem Fits.add {d e : Dists ι} {r q : Ranks ι} (h : Fits d r) (g : Fits e q) :
    Fits (d+e) (r+q) := by
  unfold Fits
  rw [map_add,map_add,map_add,mul_add]
  exact ⟨fun s => add_error (h.1 s) (g.1 s), fun s t => add_error (h.2 s t) (g.2 s t)⟩

private theorem Fits.scale {d : Dists ι} {r : Ranks ι} {c : ℝ} (hc : 0 ≤ c)
    (h : Fits d r) : Fits (c • d) (c • r) := by
  unfold Fits
  rw [map_smul,map_smul,map_smul,smul_eq_mul,mul_left_comm]
  exact ⟨fun s => scale_error hc (h.1 s), fun s t => scale_error hc (h.2 s t)⟩

private theorem fits_atoms {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : Finset ι → V →ₗ[K] V) : Fits (distances M) (ranks (atoms M)) := by
  unfold Fits
  rw [Δ_dist]
  refine ⟨fun s => rank_error M s,?_⟩
  intro s t
  have n := distance_gap M s t
  dsimp only at n
  have a := (Nat.cast_le (α := ℝ)).mpr n.1
  have b := (Nat.cast_le (α := ℝ)).mpr n.2
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,recovered] at a b
  rw [L_apply,abs_le]
  unfold distances ranks
  constructor <;> linarith only [a,b]

theorem approximate {d : Dists ι} (hd : d ∈ PointedCone.hull ℝ (distGen K ι)) :
    ∃ r ∈ PointedCone.hull ℝ (rankGen K ι), (∀ s, |r s - R d s| ≤ Δ d) ∧
      ∀ s t, |d s t - L r s t| ≤ 5 * Δ d := by
  let C := PointedCone.hull ℝ (rankGen K ι)
  refine hull_ind (p := fun x => ∃ r ∈ C, Fits x r) ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨V,vg,vm,vf,M,rfl⟩
    exact ⟨_,PointedCone.subset_hull ⟨V,vg,vm,vf,atoms M,rfl⟩,fits_atoms M⟩
  · exact ⟨0,C.zero_mem,by simp [Fits]⟩
  · rintro d e ⟨r,hr,h⟩ ⟨q,hq,g⟩
    exact ⟨_,C.add_mem hr hq,h.add g⟩
  · rintro c hc d ⟨r,hr,h⟩
    exact ⟨_,PointedCone.smul_mem C hc hr,h.scale hc⟩

private theorem squeeze {x y z : ℕ → ℝ} {a : ℝ} (hy : Tendsto y atTop (𝓝 a))
    (hz : Tendsto z atTop (𝓝 0)) (h : ∀ i, |x i - y i| ≤ z i) :
    Tendsto x atTop (𝓝 a) := by
  have lo := hy.sub hz
  have hi := hy.add hz
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro i
    change y i - z i ≤ x i
    linarith only [(abs_le.mp (h i)).1]
  · intro i
    change x i ≤ y i + z i
    linarith only [(abs_le.mp (h i)).2]

theorem inverse {d : Dists ι} (hd : d ∈ distCone K ι) (tight : Δ d = 0) :
    R d ∈ rankCone K ι ∧ L (R d) = d := by
  obtain ⟨f,hf,lim⟩ := mem_closure_iff_seq_limit.mp
    (show d ∈ closure (PointedCone.hull ℝ (distGen K ι) : Set (Dists ι)) from hd)
  choose g hg err using fun n => approximate (K := K) (hf n)
  have de : Tendsto (fun n => Δ (f n)) atTop (𝓝 0) :=
    tight ▸ (Δ.continuous.tendsto d).comp lim
  have rg : Tendsto g atTop (𝓝 (R d)) := by
    have rf : Tendsto (fun n => R (f n)) atTop (𝓝 (R d)) := (R.continuous.tendsto d).comp lim
    exact tendsto_pi_nhds.mpr fun s =>
      squeeze (tendsto_pi_nhds.mp rf s) de (fun n => (err n).1 s)
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨g,hg,rg⟩,?_⟩
  have de' : Tendsto (fun n => 5 * Δ (f n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using de.const_mul 5
  have lg : Tendsto (fun n => L (g n)) atTop (𝓝 (L (R d))) := (L.continuous.tendsto _).comp rg
  refine tendsto_nhds_unique ?_ lim
  refine tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun t => ?_
  exact squeeze (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lg s) t) de' (fun n => (err n).2 s t)

#print axioms approximate
#print axioms inverse
end RankFace
