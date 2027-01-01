import ExposedFace

/-! At most one ground element makes the face improper. Two distinct
elements already give a witness of strictness in matrix order one. -/
noncomputable section
namespace RankFace
open RankDistance LinearMap
variable (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem whole [Subsingleton ι] : L '' (rankCone K ι : Set (Ranks ι)) = distCone K ι := by
  rw [(exposed_face K ι).2.1]
  ext d
  refine ⟨fun h => h.1,fun hd => ⟨hd,?_⟩⟩
  refine closed_zero Δ ?_ hd
  rintro _ ⟨V,vg,vm,vf,M,rfl⟩
  have zero (s : Finset ι) : distances M s s = 0 := by
    simp [distances,RankDistance.dist]
  change ∑ t, ∑ s, cost (distances M) s t = 0
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro s _
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [cost,defect,zero]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [cost,defect,zero]
  have e : s = t := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := ht
    exact Finset.ext fun x => iff_of_true (Subsingleton.elim i x ▸ hi) (Subsingleton.elim j x ▸ hj)
  subst t
  simp [cost,defect,zero]

theorem strict [Nontrivial ι] : L '' (rankCone K ι : Set (Ranks ι)) ⊂ distCone K ι := by
  rw [(exposed_face K ι).2.1]
  refine ⟨fun _ h => h.1,?_⟩
  obtain ⟨i,j,ne⟩ := exists_pair_ne ι
  let M : Finset ι → K →ₗ[K] K := fun s =>
    if i ∈ s ∧ j ∈ s then LinearMap.id else 0
  have mem : distances M ∈ distCone K ι :=
    subset_closure (PointedCone.subset_hull (R := ℝ) (s := distGen K ι)
      ⟨K,inferInstance,inferInstance,inferInstance,M,rfl⟩)
  have positive : 0 < delta M := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨{j},Finset.mem_univ _,?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨{i},Finset.mem_univ _,?_⟩
    have h : 0 < slack (M {i}) (M ({i} ∪ {j})) (M {j}) := by
      rw [show M {i} = 0 by simp [M,Ne.symm ne],
        show M {j} = 0 by simp [M,ne],
        show M ({i} ∪ {j}) = LinearMap.id by simp [M]]
      rw [slack,RankDistance.dist_symm 0 LinearMap.id,RankDistance.dist,RankDistance.dist,
        sub_zero,sub_zero,range_id,range_zero]
      simp
    unfold charge
    omega
  intro h
  have z : Δ (distances M) = 0 := (h mem).2
  rw [Δ_dist] at z
  exact (Nat.cast_ne_zero.mpr positive.ne') z

#print axioms whole
#print axioms strict
end RankFace
