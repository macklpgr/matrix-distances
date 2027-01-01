import Transfer
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Ring

/-! Section 9. Both closed cones use ordinary real coordinates, the
nonnegative real span of all finite-dimensional configurations, and
topological closure. No bound on the ambient dimension is imposed. -/
noncomputable section
namespace RankFace
open Module RankDistance
universe u
variable {K : Type u} [Field K] {ι : Type*}

abbrev Ranks (ι : Type*) := Finset ι → ℝ
abbrev Dists (ι : Type*) := Finset ι → Finset ι → ℝ

def ranks {V : Type*} [AddCommGroup V] [Module K V] (U : ι → Submodule K V) : Ranks ι :=
  fun s => finrank K (s.sup U : Submodule K V)

def distances {V : Type*} [AddCommGroup V] [Module K V]
    (M : Finset ι → V →ₗ[K] V) : Dists ι := fun s t => RankDistance.dist (M s) (M t)

variable (K ι) in
def rankGen : Set (Ranks ι) :=
  {r | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
    (U : ι → Submodule K V), r = ranks U}

variable (K ι) in
def distGen : Set (Dists ι) :=
  {d | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
    (M : Finset ι → V →ₗ[K] V), d = distances M}

variable (K ι) in
def rankCone := (PointedCone.hull ℝ (rankGen K ι)).closure
variable (K ι) in
def distCone := (PointedCone.hull ℝ (distGen K ι)).closure

def R : Dists ι →L[ℝ] Ranks ι := ContinuousLinearMap.proj ∅

variable [DecidableEq ι]

def L : Ranks ι →L[ℝ] Dists ι where
  toFun r s t := 2 * r (s ∪ t) - r s - r t
  map_add' r q := by ext s t; simp; ring
  map_smul' c r := by ext s t; simp; ring
  cont := by fun_prop

theorem L_apply (r : Ranks ι) (s t : Finset ι) :
    L r s t = 2 * r (s ∪ t) - r s - r t := rfl

theorem read_back (r : Ranks ι) (h : r ∅ = 0) : R (L r) = r := by
  funext s
  change L r ∅ s = r s
  rw [L_apply,Finset.empty_union,h]
  ring

def defect (d : Dists ι) (s t w : Finset ι) := d s t + d t w - d s w

def cost (d : Dists ι) (s t : Finset ι) :=
  defect d s (s ∪ t) t + defect d ∅ s (s ∪ t) + defect d ∅ t (s ∪ t)

theorem cost_L (r : Ranks ι) (s t : Finset ι) : cost (L r) s t = 0 := by
  simp only [cost,defect,L_apply,Finset.empty_union,
    Finset.union_eq_left.mpr Finset.subset_union_right,
    Finset.union_eq_right.mpr Finset.subset_union_left,
    Finset.union_eq_right.mpr Finset.subset_union_right]
  ring

variable [Fintype ι]

def Δ : Dists ι →L[ℝ] ℝ where
  toFun d := ∑ t, ∑ s, cost d s t
  map_add' d e := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [cost,defect,Pi.add_apply]
    ring
  map_smul' a d := by
    simp only [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro s _
    simp only [cost,defect,Pi.smul_apply,smul_eq_mul]
    ring
  cont := by unfold cost defect; fun_prop

theorem Δ_L (r : Ranks ι) : Δ (L r) = 0 := by
  change ∑ t, ∑ s, cost (L r) s t = 0
  simp [cost_L]

theorem Δ_dist {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : Finset ι → V →ₗ[K] V) : Δ (distances M) = (delta M : ℝ) := by
  change ∑ t, ∑ s, cost (distances M) s t = _
  simp only [delta, Nat.cast_sum, charge, Nat.cast_add,slack_cast,cost,defect,distances]

section Hull
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousConstSMul ℝ E] {s : Set E}

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
theorem hull_ind {p : E → Prop} (gen : ∀ x ∈ s, p x) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y)) (scale : ∀ a : ℝ, 0 ≤ a → ∀ x, p x → p (a • x))
    {x} (hx : x ∈ PointedCone.hull ℝ s) : p x := by
  induction hx using Submodule.span_induction with
  | mem x h => exact gen x h
  | zero => exact zero
  | add x y _ _ a b => exact add x y a b
  | smul a x _ h => exact scale a.val a.val_nonneg x h

theorem closed_nonneg (f : E →L[ℝ] ℝ) (gen : ∀ x ∈ s, 0 ≤ f x)
    {x} (hx : x ∈ (PointedCone.hull ℝ s).closure) : 0 ≤ f x := by
  refine closure_minimal (t := {y | 0 ≤ f y}) ?_
    (isClosed_le continuous_const f.continuous) hx
  intro y hy
  exact hull_ind (p := fun z => 0 ≤ f z) gen (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_nonneg ha hb)
    (fun c hc a ha => by rw [map_smul,smul_eq_mul]; exact mul_nonneg hc ha) hy

theorem closed_zero (f : E →L[ℝ] ℝ) (gen : ∀ x ∈ s, f x = 0)
    {x} (hx : x ∈ (PointedCone.hull ℝ s).closure) : f x = 0 := by
  exact le_antisymm (neg_nonneg.mp (closed_nonneg (-f) (by
    intro y h; simp [gen y h]) hx)) (closed_nonneg f (fun y h => (gen y h).ge) hx)
end Hull

theorem exposing {d : Dists ι} (hd : d ∈ distCone K ι) : 0 ≤ Δ d := by
  refine closed_nonneg Δ ?_ hd
  rintro _ ⟨V,vg,vm,vf,M,rfl⟩
  rw [Δ_dist]
  exact Nat.cast_nonneg _

end RankFace
