import Subspaces
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/-! Two parity blocks of a difference. The base pair may have unequal
ranks. Each doubling balances them, including in characteristic two. -/
noncomputable section
namespace ParityBlocks
open LinearMap Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def upper (A B : V →ₗ[K] V) (t : K) : (V × V) →ₗ[K] V × V where
  toFun p := (A p.1 + t • p.2, -B p.2)
  map_add' x y := by ext <;> simp <;> abel
  map_smul' c x := by ext <;> simp [smul_add, smul_comm t c]

def cross (V : Type*) [AddCommGroup V] [Module K V] (t : K) :
    (V × V) →ₗ[K] V × V where
  toFun p := (t • p.2, p.1)
  map_add' x y := by simp
  map_smul' c x := by simp [smul_comm t c]

theorem upper_sub (A B C D : V →ₗ[K] V) (t u : K) :
    upper A B t - upper C D u = upper (A-C) (B-D) (t-u) := by
  ext <;> simp [upper, sub_smul]; abel

variable [FiniteDimensional K V]
def rk (A : V →ₗ[K] V) := finrank K A.range

/-- Projection of the image onto the second coordinate sees the range
of B. Its kernel contains a copy of the range of A. -/
theorem upper_rank (A B : V →ₗ[K] V) (t : K) :
    rk A + rk B ≤ rk (upper A B t) := by
  let f := upper A B t
  let p := LinearMap.snd K V V
  let e := LinearMap.inl K V V
  have h₁ : range B ≤ f.range.map p := by
    rintro _ ⟨x,rfl⟩
    refine ⟨_,mem_range_self f (0,-x),?_⟩
    change -B (-x) = _
    rw [map_neg,neg_neg]
  have h₂ : range (e.comp A) ≤ f.range ⊓ ker p := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨(x,0),?_⟩,rfl⟩
    change (A x + t • (0 : V), -B 0) = (A x,0)
    simp
  have he : finrank K (range (e.comp A)) = rk A := by
    rw [range_comp, ← range_domRestrict]
    exact finrank_range_of_inj (LinearMap.inl_injective.comp
      (Submodule.subtype_injective _))
  rw [← he, add_comm]
  exact (Nat.add_le_add (finrank_mono h₁) (finrank_mono h₂)).trans_eq
    (RankDistance.restricted_nullity p f.range)

theorem cross_rank (A B : V →ₗ[K] V) (t u : K) :
    finrank K V ≤ rk (cross V t - upper A B u) := by
  let f := cross V t - upper A B u
  have h : f.range.map (LinearMap.snd K V V) = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨_,mem_range_self f (x,0),?_⟩
    change x - -B 0 = x
    simp
  have m := Submodule.finrank_map_le (LinearMap.snd K V V) f.range
  rw [h, finrank_top] at m
  exact m

/-- For a short pair each range lies in the opposite kernel, so the
rank-sum bound forces equality. For a long pair the maps are inverses. -/
structure Pair (A B : V →ₗ[K] V) (b : Bool) : Prop where
  ab : ∀ x, A (B x) = if b then x else 0
  ba : ∀ x, B (A x) = if b then x else 0
  bound : finrank K V ≤ rk A + rk B

omit [FiniteDimensional K V] in
theorem Pair.flip {A B C D : V →ₗ[K] V} {b : Bool}
    (h : Pair (A-C) (B-D) b) : Pair (C-A) (D-B) b := by
  rw [← neg_sub, ← neg_sub B D]
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg, h.ab]
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg, h.ba]
  · unfold rk
    rw [range_neg,range_neg]
    exact h.bound

theorem Pair.balance {A B : V →ₗ[K] V} {b : Bool}
    (h : Pair A B b) (ha : finrank K V ≤ 2 * rk A) (hb : finrank K V ≤ 2 * rk B) :
    2 * rk A = (if b then 2 else 1) * finrank K V := by
  cases b
  · have z : range B ≤ ker A := by rintro _ ⟨x,rfl⟩; exact h.ab x
    have := finrank_mono z
    have := A.finrank_range_add_finrank_ker
    unfold rk at *
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    omega
  · have r : A.range = ⊤ := top_unique fun x _ => ⟨B x,h.ab x⟩
    rw [rk,r,finrank_top]
    rfl

theorem Pair.lift {A B : V →ₗ[K] V} {b : Bool} (h : Pair A B b) (t : K) :
    Pair (upper A B t) (upper B A t) b ∧
    2 * rk (upper A B t) = (if b then 2 else 1) * finrank K (V × V) := by
  have a := upper_rank A B t
  have c := upper_rank B A t
  have d := h.bound
  have e := Module.finrank_prod (R := K) (M := V) (M' := V)
  have p : Pair (upper A B t) (upper B A t) b := by
    refine ⟨?_,?_,by omega⟩
    · rintro ⟨x,y⟩
      cases b <;> ext <;> simp [upper,h.ab,h.ba]
    · rintro ⟨x,y⟩
      cases b <;> ext <;> simp [upper,h.ab,h.ba]
  exact ⟨p,p.balance (by omega) (by omega)⟩

def bit (K : Type*) [Field K] (b : Bool) : K := if b then 1 else 0

omit [FiniteDimensional K V] in
theorem step (A B : V →ₗ[K] V) (b c : Bool)
    (ab : ∀ x, A (B x) = if b then x else 0)
    (ba : ∀ x, B (A x) = if b then x else 0) (t : K) :
    ∀ x, (cross V t - upper A B (t + bit K b - bit K c))
      ((cross V t - upper B A (t + bit K b - bit K c)) x) = if c then x else 0 := by
  rintro ⟨x,y⟩
  have act (F G : V →ₗ[K] V) (v w : V) :
      (cross V t - upper F G (t + bit K b - bit K c)) (v,w) =
        (-F v + (bit K c - bit K b) • w,v + G w) := by
    ext <;> simp [upper,cross,sub_smul,add_smul]; abel
  rw [act,act,map_add,map_add,map_smul,map_neg,ab,ba]
  cases b <;> cases c <;> ext <;> simp [bit]; abel

theorem attach (A B : V →ₗ[K] V) (b c : Bool)
    (ab : ∀ x, A (B x) = if b then x else 0)
    (ba : ∀ x, B (A x) = if b then x else 0) (t : K) :
    let F := cross V t - upper A B (t + bit K b - bit K c)
    let G := cross V t - upper B A (t + bit K b - bit K c)
    Pair F G c ∧ 2 * rk F = (if c then 2 else 1) * finrank K (V × V) := by
  intro F G
  have hf : finrank K V ≤ rk F := cross_rank _ _ _ _
  have hg : finrank K V ≤ rk G := cross_rank _ _ _ _
  have e := Module.finrank_prod (R := K) (M := V) (M' := V)
  have p : Pair F G c := ⟨step _ _ _ _ ab ba t, step _ _ _ _ ba ab t, by omega⟩
  exact ⟨p,p.balance (by omega) (by omega)⟩

end ParityBlocks
