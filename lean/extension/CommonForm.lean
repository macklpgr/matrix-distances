import Geodesic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! A finite-field version of the common bilinear form argument.
In a pencil of forms with one good endpoint, bad parameters on a
given subspace yield independent eigenvectors. -/
noncomputable section
namespace RankDistance
open Module LinearMap Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def block (U : Submodule K V) (H : V →ₗ[K] Dual K V) : U →ₗ[K] Dual K U :=
  U.subtype.dualMap.comp (H.comp U.subtype)

variable [FiniteDimensional K V]

private theorem one_form (U : Submodule K V) :
    ∃ H : V →ₗ[K] Dual K V, Function.Injective (block U H) := by
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let e := LinearEquiv.ofFinrankEq U (Dual K U) Subspace.dual_finrank_eq.symm
  refine ⟨p.dualMap.comp (e.toLinearMap.comp p),?_⟩
  have h (x : U) : p (U.subtype x) = x := DFunLike.congr_fun hp x
  have eq : block U (p.dualMap.comp (e.toLinearMap.comp p)) = e.toLinearMap := by
    ext x y
    change e (p (U.subtype x)) (p (U.subtype y)) = e x y
    rw [h,h]
  rw [eq]
  exact e.injective

private theorem exceptions {ι : Type*} [Fintype ι] (t : ι → K) (ht : Function.Injective t)
    (F G : V →ₗ[K] Dual K V) (good : Function.Injective F ∨ Function.Injective G)
    (bad : ∀ i, ¬Function.Injective (G - t i • F)) :
    Fintype.card ι ≤ finrank K V := by
  have witness (i : ι) : ∃ x : V, G x = t i • F x ∧ x ≠ 0 := by
    have b := bad i
    unfold Function.Injective at b
    push Not at b
    obtain ⟨x,y,h,ne⟩ := b
    refine ⟨x-y,?_,sub_ne_zero.mpr ne⟩
    have z : (G - t i • F) (x-y) = 0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp z
  choose v hv nz using witness
  suffices LinearIndependent K v from this.fintype_card_le_finrank
  rcases good with hf | hg
  · obtain ⟨p,hp⟩ := F.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
    apply Module.End.eigenvectors_linearIndependent' (p.comp G) t ht
    intro i
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz i⟩
    rw [comp_apply,hv,map_smul,show p (F (v i)) = v i from DFunLike.congr_fun hp _]
  · obtain ⟨p,hp⟩ := G.exists_leftInverse_of_injective (ker_eq_bot.mpr hg)
    apply Module.End.eigenvectors_linearIndependent' (p.comp F) (fun i => (t i)⁻¹) (inv_injective.comp ht)
    intro i
    have ne : t i ≠ 0 := by
      intro h
      exact nz i (hg (by rw [hv,h,zero_smul,map_zero]))
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz i⟩
    have eq : v i = t i • p (F (v i)) := by
      conv => lhs; rw [← show p (G (v i)) = v i from DFunLike.congr_fun hp _,hv,map_smul]
    exact ((inv_smul_eq_iff₀ ne).mpr eq).symm

theorem common_form (s : Finset (Submodule K V)) (pool : Finset K)
    (large : s.card * finrank K V < pool.card) :
    ∃ H : V →ₗ[K] Dual K V, ∀ U ∈ s, Function.Injective (block U H) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert U s hu ih =>
    obtain ⟨H,hH⟩ := ih (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.subset_insert U s))) large)
    obtain ⟨G,hG⟩ := one_form U
    let bad (W : Submodule K V) :=
      pool.filter fun t => ¬Function.Injective (block W (G - t • H))
    let S := insert U s
    have cost (W) (hw : W ∈ S) : (bad W).card ≤ finrank K V := by
      have good : Function.Injective (block W H) ∨ Function.Injective (block W G) := by
        rcases Finset.mem_insert.mp hw with rfl | h
        · exact Or.inr hG
        · exact Or.inl (hH W h)
      rw [← Fintype.card_coe]
      apply le_trans (exceptions (fun t : bad W => (t : K)) Subtype.val_injective _ _ good ?_)
        (Submodule.finrank_le _)
      exact fun t => (Finset.mem_filter.mp t.property).2
    have size : (S.biUnion bad).card < pool.card := by
      refine lt_of_le_of_lt (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum cost).trans ?_)) large
      simp [S]
    obtain ⟨t,ht,ok⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    refine ⟨G - t • H,fun W hw => by
      by_contra fail
      exact ok (Finset.mem_biUnion.mpr ⟨W,hw,Finset.mem_filter.mpr ⟨ht,fail⟩⟩)⟩

#print axioms common_form
end RankDistance
