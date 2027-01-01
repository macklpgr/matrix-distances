import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Rank defects on coordinate spaces and the diagonal commutator in Section 7. -/

namespace JoinedCycle

open Equiv Module LinearMap

noncomputable section

variable {ι : Type*} (K : Type*) [Field K]

def action (p : Perm ι) : (ι → K) ≃ₗ[K] (ι → K) :=
  LinearEquiv.funCongrLeft K K p

def defect {V : Type*} [AddCommGroup V] [Module K V] (T : V ≃ₗ[K] V) :=
  finrank K (range (T.toLinearMap - LinearMap.id))

/-- A permutation-invariant function is determined freely by its values
outside D, if r chooses one such representative per cycle. -/
theorem rank_by_representatives [Fintype ι] [DecidableEq ι]
    (p : Perm ι) (D : Finset ι) (r : ι → ι)
    (out : ∀ i, r i ∉ D) (keep : ∀ i, i ∉ D → r i = i)
    (step : ∀ i, r (p i) = r i)
    (reach : ∀ f : ι → K, (∀ i, f (p i) = f i) → ∀ i, f (r i) = f i) :
    defect K (action K p) = D.card := by
  let L := (action K p).toLinearMap - LinearMap.id
  let E : ({i // i ∉ D} → K) →ₗ[K] (ι → K) :=
    { toFun := fun g i => g ⟨r i, out i⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective E := by
    intro f g h
    funext i
    have e : (⟨r i, out i⟩ : {j // j ∉ D}) = i := Subtype.ext (keep i i.property)
    exact e ▸ (show f ⟨r i, out i⟩ = g ⟨r i, out i⟩ from congrFun h i)
  have fixed (f : ι → K) : f ∈ ker L ↔ ∀ i, f (p i) = f i := by
    rw [mem_ker]
    change (fun i => f (p i)) - f = 0 ↔ _
    rw [sub_eq_zero, funext_iff]
  have eq : ker L = range E := by
    ext f
    rw [fixed]
    constructor
    · intro h
      exact ⟨fun i => f i, funext (reach f h)⟩
    · rintro ⟨g, rfl⟩ i
      exact congrArg g (Subtype.ext (step i))
  have h := finrank_range_add_finrank_ker L
  rw [eq, finrank_range_of_inj inj, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, Fintype.card_subtype_compl (fun i => i ∈ D),
    Fintype.card_coe] at h
  change finrank K (range L) = D.card
  have := D.card_le_univ
  omega

/-- Insert one vertex at a time. Only its successor and predecessor
can forbid colours. -/
theorem three_colours [Fintype ι] (p : Perm ι) (moves : ∀ i, p i ≠ i) :
    ∃ c : ι → Fin 3, ∀ i, c (p i) ≠ c i := by
  classical
  suffices h : ∀ S : Finset ι, ∃ c : ι → Fin 3, ∀ i ∈ S, p i ∈ S → c (p i) ≠ c i by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨c, hc⟩ := ih
    have lt : ({c (p x), c (p.symm x)} : Finset (Fin 3)).card <
        (Finset.univ : Finset (Fin 3)).card := by
      exact lt_of_le_of_lt Finset.card_le_two (by simp)
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    refine ⟨fun i => if i = x then t else c i, ?_⟩
    intro i hi hp
    by_cases h : i = x
    · subst i
      simpa [moves x] using Ne.symm ht.1
    by_cases e : p i = x
    · have he : p.symm x = i := by rw [← e, p.symm_apply_apply]
      simpa [e, h, he] using ht.2
    simpa [h, e] using hc i ((Finset.mem_insert.mp hi).resolve_left h)
      ((Finset.mem_insert.mp hp).resolve_left e)

def diagonal (d : ι → Kˣ) : (ι → K) ≃ₗ[K] (ι → K) where
  toFun f i := (d i : K) * f i
  invFun f i := (↑((d i)⁻¹) : K) * f i
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp [mul_add]
  map_smul' t f := by funext i; simp [mul_left_comm]

def comm {G : Type*} [Group G] (x y : G) := x * y * x⁻¹ * y⁻¹

theorem diagonal_full [Fintype ι] (p : Perm ι) (d : ι → Kˣ)
    (sep : ∀ i, d (p i) ≠ d i) :
    defect K (comm (action K p) (diagonal K d)) = Fintype.card ι := by
  let L := (comm (action K p) (diagonal K d)).toLinearMap - LinearMap.id
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f h
    change comm (action K p) (diagonal K d) f - f = 0 at h
    funext i
    have hi := congrFun (sub_eq_zero.mp h) i
    change (↑(d (p i)) : K) * (↑((d (p.symm (p i)))⁻¹) * f (p.symm (p i))) = f i at hi
    rw [p.symm_apply_apply, ← mul_assoc] at hi
    by_contra hn
    have he := mul_right_cancel₀ hn (hi.trans (one_mul (f i)).symm)
    apply sep i
    apply mul_right_cancel (b := (d i)⁻¹)
    rw [mul_inv_cancel]
    exact Units.ext he
  exact (finrank_range_of_inj inj).trans (finrank_fintype_fun_eq_card K)

#print axioms rank_by_representatives
#print axioms diagonal_full
end
end JoinedCycle
