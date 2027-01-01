import ConeInverse
import ScalarDescent

/-! The exposed face and the exact coefficient in the penalty equivalence.
The forward map uses a common finite extension for all subset sums. -/
noncomputable section
namespace RankFace
open RankDistance Module
variable {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι]

private theorem forward_gen {r : Ranks ι} (h : r ∈ rankGen K ι) :
    L r ∈ PointedCone.hull ℝ (distGen K ι) := by
  obtain ⟨V,vg,vm,vf,U,rfl⟩ := h
  obtain ⟨W,wg,wm,wf,e,P,pos,_,_,_,eq⟩ :=
    subspace_models (fun s : Finset ι => s.sup U)
  have scale : (e : ℝ) • L (ranks U) = distances P := by
    funext s t
    have a := congrArg Nat.cast (α := ℕ) (β := ℝ) (eq s t)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a
    simp only [Pi.smul_apply,smul_eq_mul,L_apply,ranks,distances]
    rw [← Finset.sup_union] at a
    linarith only [a]
  apply (PointedCone.smul_mem_iff _ (show 0 < (e : ℝ) by exact_mod_cast pos)).mp
  rw [scale]
  exact PointedCone.subset_hull ⟨W,wg,wm,wf,P,rfl⟩

theorem forward {r : Ranks ι} (h : r ∈ rankCone K ι) :
    L r ∈ distCone K ι ∧ Δ (L r) = 0 ∧ R (L r) = r := by
  refine ⟨?_,Δ_L r,read_back r ?_⟩
  · refine map_mem_closure L.continuous h ?_
    intro x hx
    let C := PointedCone.hull ℝ (distGen K ι)
    exact hull_ind (p := fun y => L y ∈ C) (fun _ => forward_gen) (by rw [map_zero]; exact C.zero_mem)
      (fun a b ha hb => by rw [map_add]; exact C.add_mem ha hb)
      (fun c hc a ha => by rw [map_smul]; exact PointedCone.smul_mem C hc ha) hx
  · refine closed_zero (ContinuousLinearMap.proj (∅ : Finset ι) : Ranks ι →L[ℝ] ℝ) ?_ h
    rintro _ ⟨V,vg,vm,vf,U,rfl⟩
    change ranks U ∅ = 0
    simp [ranks]

variable (K ι) in
/-- The exposing functional, the full image equality and both inverse identities. -/
theorem exposed_face :
    (∀ d ∈ distCone K ι, 0 ≤ Δ d) ∧
    L '' (rankCone K ι : Set (Ranks ι)) = {d ∈ distCone K ι | Δ d = 0} ∧
    (∀ r ∈ rankCone K ι, R (L r) = r) ∧
    ∀ d ∈ distCone K ι, Δ d = 0 → R d ∈ rankCone K ι ∧ L (R d) = d := by
  refine ⟨fun _ h => exposing h,Set.ext fun d => ⟨?_,?_⟩,
    fun _ h => (forward h).2.2,fun _ h => inverse h⟩
  · rintro ⟨r,h,rfl⟩
    exact ⟨(forward h).1,Δ_L r⟩
  · rintro ⟨hd,z⟩
    exact ⟨R d,inverse hd z⟩

def weight (a : Ranks ι) : Ranks ι →L[ℝ] ℝ where
  toFun r := ∑ s, a s * r s
  map_add' r q := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c r := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  cont := by fun_prop

variable (K) in
theorem penalty_iff (a : Ranks ι) :
    (∀ r ∈ rankCone K ι, 0 ≤ ∑ s, a s * r s) ↔
      ∀ d ∈ distCone K ι, 0 ≤ (∑ s, a s * d ∅ s) + (∑ s, |a s|) * Δ d := by
  constructor
  · intro valid d hd
    let f := (weight a).comp R + (∑ s, |a s|) • Δ
    refine closed_nonneg f ?_ hd
    rintro _ ⟨V,vg,vm,vf,M,rfl⟩
    change 0 ≤ (∑ s, a s * distances M ∅ s) + (∑ s, |a s|) * Δ (distances M)
    rw [Δ_dist]
    apply RankDistance.penalty M a
    intro U
    exact valid (ranks U) (subset_closure
      (PointedCone.subset_hull (R := ℝ) (s := rankGen K ι) ⟨V,vg,vm,vf,U,rfl⟩))
  · intro valid r h
    have b := valid (L r) (forward h).1
    change 0 ≤ (∑ s, a s * R (L r) s) + (∑ s, |a s|) * Δ (L r) at b
    rwa [(forward h).2.2,Δ_L,mul_zero,add_zero] at b

#print axioms exposed_face
#print axioms penalty_iff
end RankFace
