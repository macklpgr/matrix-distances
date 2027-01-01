import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Basic.Real.Basic
noncomputable section
namespace Desargues
open Submodule LinearMap Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
local notation "Space" => Submodule K V

/-- The witness relation records a pair of decompositions, with their
first summands differing by an element of W. No section is chosen. -/
def relation (A B C D W : Space) : Submodule K (V × V) where
  carrier := {p | p.2 ∈ W ∧ ∃ a ∈ A, ∃ b ∈ C,
    p.1 - a ∈ B ∧ p.1 - b ∈ D ∧ p.2 = a - b}
  zero_mem' := ⟨W.zero_mem, 0, A.zero_mem, 0, C.zero_mem, by simp⟩
  add_mem' := by
    rintro ⟨x,u⟩ ⟨y,v⟩ ⟨hu,a,ha,b,hb,hx,hx',eu⟩ ⟨hv,c,hc,d,hd,hy,hy',ev⟩
    refine ⟨W.add_mem hu hv, a+c, A.add_mem ha hc, b+d, C.add_mem hb hd, ?_, ?_, ?_⟩
    · change (x+y)-(a+c) ∈ B
      rw [add_sub_add_comm]
      exact B.add_mem hx hy
    · change (x+y)-(b+d) ∈ D
      rw [add_sub_add_comm]
      exact D.add_mem hx' hy'
    · change u+v = _
      rw [show u = a-b from eu, show v = c-d from ev]
      abel
  smul_mem' := by
    rintro t ⟨x,u⟩ ⟨hu,a,ha,b,hb,hx,hx',eu⟩
    refine ⟨W.smul_mem t hu, t • a, A.smul_mem t ha, t • b, C.smul_mem t hb, ?_, ?_, ?_⟩
    · change t • x - t • a ∈ B
      rw [← smul_sub]
      exact B.smul_mem t hx
    · change t • x - t • b ∈ D
      rw [← smul_sub]
      exact D.smul_mem t hx'
    · change t • u = _
      rw [show u = a-b from eu, smul_sub]

def dim (S : Space) : ℝ := finrank K S

theorem relation_bound (A B C D W : Space) :
    dim ((relation A B C D W).map (LinearMap.fst K V V)) ≤
    dim W + dim ((A ⊓ C) ⊔ (B ⊓ D)) := by
  let R := relation A B C D W
  let g : R →ₗ[K] V := (LinearMap.snd K V V).comp R.subtype
  have rg : g.range ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact x.property.1
  let f : g.ker →ₗ[K] V :=
    ((LinearMap.fst K V V).comp R.subtype).comp g.ker.subtype
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext he ((show x.val.val.2 = 0 from x.property).trans
      (show y.val.val.2 = 0 from y.property).symm)
  have rf : f.range ≤ (A ⊓ C) ⊔ (B ⊓ D) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨_, a, ha, b, hb, h1, h2, eq⟩ := x.val.property
    have e : a = b := sub_eq_zero.mp (eq.symm.trans (show x.val.val.2 = 0 from x.property))
    subst b
    exact Submodule.mem_sup.mpr ⟨a, ⟨ha,hb⟩, x.val.val.1 - a, ⟨h1,h2⟩,
      add_sub_cancel ..⟩
  have h := finrank_mono rf
  rw [LinearMap.finrank_range_of_inj inj] at h
  unfold dim
  exact_mod_cast (finrank_map_le (LinearMap.fst K V V) R).trans
    ((le_of_eq g.finrank_range_add_finrank_ker.symm).trans (Nat.add_le_add (finrank_mono rg) h))

theorem mono {A B : Space} (h : A ≤ B) : dim A ≤ dim B := by
  unfold dim
  exact_mod_cast finrank_mono h

theorem modlaw (A B : Space) :
    dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  unfold dim
  exact_mod_cast A.finrank_sup_add_finrank_inf_eq B

theorem subadd (A B : Space) : dim (A ⊔ B) ≤ dim A + dim B := by
  have p : 0 ≤ dim (A ⊓ B) := Nat.cast_nonneg _
  linarith [modlaw A B]

theorem loss_mono {A B : Space} (h : A ≤ B) (J : Space) :
    dim A - dim (A ⊓ J) ≤ dim B - dim (B ⊓ J) := by
  linarith [modlaw A J, modlaw B J, mono (sup_le_sup h (le_refl J))]

def meet (A B C D : Space) := (A ⊔ C) ⊓ (B ⊔ D)

omit [FiniteDimensional K V] in
theorem diff_mem {A B C D : Space} {a b c d : V} (ha : a ∈ A)
    (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D) (e : a+b = c+d) :
    a - c ∈ meet A B C D := by
  have z : a - c = d - b := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm d c]
    exact e
  constructor
  · exact sub_mem (mem_sup_left ha) (mem_sup_right hc)
  · rw [z]
    exact sub_mem (mem_sup_right hd) (mem_sup_left hb)

/-- A quantitative Desargues inequality. The common centre X is projected
through three pairs of subspaces. Only one difference variable is needed. -/
theorem desargues (X A B C D E F S T U : Space)
    (hs : meet A B C D ≤ S) (ht : meet C D E F ≤ T) (hu : meet A B E F ≤ U) :
    dim X ≤
      (dim X - dim (X ⊓ (A ⊔ B))) + (dim X - dim (X ⊓ (C ⊔ D))) +
      (dim X - dim (X ⊓ (E ⊔ F))) + dim (A ⊓ C) + dim (B ⊓ D) +
      (dim S + dim T + dim U - dim (S ⊔ (T ⊔ U))) := by
  let L := X ⊓ (A ⊔ B)
  let M := L ⊓ (C ⊔ D)
  let N := M ⊓ (E ⊔ F)
  let W := S ⊓ (T ⊔ U)
  have incl : N ≤ (relation A B C D W).map (LinearMap.fst K V V) := by
    intro x hx
    obtain ⟨a,ha,b,hb,e1⟩ := Submodule.mem_sup.mp hx.1.1.2
    obtain ⟨c,hc,d,hd,e2⟩ := Submodule.mem_sup.mp hx.1.2
    obtain ⟨e,he,f,hf,e3⟩ := Submodule.mem_sup.mp hx.2
    have h1 := hs (diff_mem ha hb hc hd (e1.trans e2.symm))
    have h2 := ht (diff_mem hc hd he hf (e2.trans e3.symm))
    have h3 := hu (diff_mem ha hb he hf (e1.trans e3.symm))
    have h : a-c ∈ T ⊔ U := by
      rw [show a-c = (a-e)-(c-e) by abel]
      exact sub_mem (mem_sup_right h3) (mem_sup_left h2)
    refine Submodule.mem_map.mpr ⟨(x,a-c), ⟨⟨h1,h⟩,a,ha,c,hc,?_,?_,rfl⟩, rfl⟩
    · change x - a ∈ B
      rwa [← e1, add_sub_cancel_left]
    · change x - c ∈ D
      rwa [← e2, add_sub_cancel_left]
  have low := (mono incl).trans (relation_bound A B C D W)
  have l : L ≤ X := inf_le_left
  have m : M ≤ X := inf_le_left.trans l
  have i := loss_mono l (C ⊔ D)
  have j := loss_mono m (E ⊔ F)
  change dim L - dim M ≤ _ at i
  change dim M - dim N ≤ _ at j
  have w : dim (S ⊔ (T ⊔ U)) + dim W = dim S + dim (T ⊔ U) := modlaw _ _
  change dim X ≤ (dim X - dim L) + _ + _ + _ + _ + _
  linarith only [low, i, j, w, subadd T U, subadd (A ⊓ C) (B ⊓ D)]

/-- Image-space data for a retained line after transpose symmetrization.
The scale s and the absolute per-edge tolerance e are in rank units. -/
def OnLine (s e : ℝ) (P L : Space) :=
  2 * (dim P - dim (P ⊓ L)) ≤ 2*s + 2*e - dim L

def Triple (s e : ℝ) (X Y Z : Space) := ∃ L : Space,
  2*s-2*e ≤ dim L ∧ OnLine s e X L ∧ OnLine s e Y L ∧ OnLine s e Z L ∧
  dim L - dim (L ⊓ (X ⊔ Y)) ≤ 2*e

def Apart (s e : ℝ) (X Y Z : Space) := ∃ L : Space,
  dim L - dim (L ⊓ (X ⊔ Y)) ≤ 2*e ∧ 3*s-3*e ≤ dim (L ⊔ Z)

def Pair (s e : ℝ) (X Y : Space) :=
  dim X ≤ s+e ∧ dim Y ≤ s+e ∧ 2*s-2*e ≤ dim (X ⊔ Y)

variable {s e : ℝ}

theorem apart {X Y Z : Space} : Apart s e X Y Z → 3*s-5*e ≤ dim ((X ⊔ Y) ⊔ Z) := by
  rintro ⟨L,h1,h2⟩
  have a := loss_mono (show Z ≤ (X ⊔ Y) ⊔ Z from le_sup_right) L
  have b := mono (inf_le_inf (le_refl L) (show X ⊔ Y ≤ (X ⊔ Y) ⊔ Z from le_sup_left))
  rw [inf_comm Z, inf_comm _ L] at a
  linarith only [a,b,h1,h2,modlaw L Z]

theorem pair {X Y : Space} : Pair s e X Y → dim (X ⊓ Y) ≤ 4*e := by
  rintro ⟨a,b,c⟩
  linarith only [a,b,c,modlaw X Y]

theorem triple {X Y Z : Space} : Triple s e X Y Z →
    dim (X ⊔ Y ⊔ Z) ≤ 2*s+4*e ∧ dim Z - dim (Z ⊓ (X ⊔ Y)) ≤ 4*e := by
  rintro ⟨L,lo,a,b,c,k⟩
  unfold OnLine at a b c
  have inc (A B : Space) (l : L ≤ A) :
      dim (A ⊔ B) ≤ dim A + dim B - dim (B ⊓ L) := by
    have le := mono (inf_le_inf (le_refl B) l)
    rw [inf_comm B A] at le
    linarith only [le, modlaw A B]
  constructor
  · have step := inc (L ⊔ X) Y le_sup_left
    have step' := inc (L ⊔ X ⊔ Y) Z (le_sup_left.trans le_sup_left)
    have cmp := mono (sup_le_sup (sup_le_sup (show X ≤ L ⊔ X from le_sup_right)
      (le_refl Y)) (le_refl Z))
    linarith only [a,b,c,lo,inc L X le_rfl,step,step',cmp]
  · have step := inc (L ⊔ (X ⊔ Y)) Z le_sup_left
    have cmp := mono (sup_le_sup (show X ⊔ Y ≤ L ⊔ (X ⊔ Y) from le_sup_right)
      (le_refl Z))
    linarith only [lo,c,k,step,cmp,modlaw L (X ⊔ Y),modlaw Z (X ⊔ Y),
      show dim (Z ⊔ (X ⊔ Y)) = dim (X ⊔ Y ⊔ Z) by rw [sup_comm Z]]

def envelope (A B C D P : Space) := meet A B C D ⊔ P

theorem envelope_bound {A B C D P : Space} (ha : Triple s e A C P)
    (hb : Triple s e B D P) (hh : Apart s e A C B) :
    dim (envelope A B C D P) ≤ s+13*e := by
  let L := A ⊔ C ⊔ P
  let R := B ⊔ D ⊔ P
  have one : envelope A B C D P ≤ L ⊓ R :=
    sup_le (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
      (le_inf le_sup_right le_sup_right)
  have two : A ⊔ C ⊔ B ≤ L ⊔ R :=
    sup_le (le_sup_left.trans le_sup_left)
      ((le_sup_left.trans le_sup_left).trans le_sup_right)
  have l : dim L ≤ 2*s+4*e := (triple ha).1
  have r : dim R ≤ 2*s+4*e := (triple hb).1
  linarith only [mono one,mono two,apart hh,l,r,modlaw L R]

/-- The non-Desargues configuration in the graph on 22 vertices.
The three sides correspond to indices 12, 23 and 13, respectively. -/
theorem obstruction (O A B C D E F P Q R : Space)
    (center : s-e ≤ dim O)
    (oa : Triple s e A B O) (oc : Triple s e C D O) (oe : Triple s e E F O)
    (ac : Pair s e A C) (bd : Pair s e B D)
    (pa : Triple s e A C P) (pb : Triple s e B D P) (pc : Apart s e A C B)
    (qa : Triple s e C E Q) (qb : Triple s e D F Q) (qc : Apart s e C E D)
    (ra : Triple s e A E R) (rb : Triple s e B F R) (rc : Apart s e A E B)
    (exceptional : Apart s e Q R P) :
    s ≤ 65*e := by
  let I := envelope A B C D P
  let J := envelope C D E F Q
  let L := envelope A B E F R
  have i : dim I ≤ s+13*e := envelope_bound pa pb pc
  have j : dim J ≤ s+13*e := envelope_bound qa qb qc
  have l : dim L ≤ s+13*e := envelope_bound ra rb rc
  have lower : 3*s-5*e ≤ dim (I ⊔ (J ⊔ L)) := by
    refine (apart exceptional).trans (mono ?_)
    rw [sup_comm (Q ⊔ R)]
    exact sup_le_sup (show P ≤ I from le_sup_right)
      (sup_le_sup (show Q ≤ J from le_sup_right) (show R ≤ L from le_sup_right))
  have key := desargues O A B C D E F I J L le_sup_left le_sup_left le_sup_left
  linarith only [center, (triple oa).2, (triple oc).2, (triple oe).2,
    pair ac, pair bd, i, j, l, lower, key]

#print axioms relation_bound
#print axioms desargues
#print axioms obstruction


section Matrices
local notation "Op" => V →ₗ[K] V
local notation "DualSpace" => Module.Dual K V

def embed (A : Op) := A.range.prod A.ker.dualAnnihilator

theorem prod_dim (S : Space) (T : Submodule K DualSpace) :
    dim (S.prod T) = dim S + dim T := by
  let f : (S × T) ≃ₗ[K] (S.prod T) :=
    { toFun := fun x => ⟨(x.1.val,x.2.val), x.1.property,x.2.property⟩
      invFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let _ : Module.Free K T := Module.Free.of_basis (Module.Basis.ofVectorSpace K T)
  unfold dim
  rw [← f.finrank_eq, Module.finrank_prod (R:=K) (M:=↥S) (M':=↥T), Nat.cast_add]

omit [FiniteDimensional K V] in
theorem prod_sup (S T : Space) (U W : Submodule K DualSpace) :
    S.prod U ⊔ T.prod W = (S ⊔ T).prod (U ⊔ W) := by
  refine le_antisymm (sup_le (prod_mono le_sup_left le_sup_left)
    (prod_mono le_sup_right le_sup_right)) ?_
  rintro ⟨x,y⟩ h
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h.1
  obtain ⟨c,hc,d,hd,g⟩ := Submodule.mem_sup.mp h.2
  exact Submodule.mem_sup.mpr ⟨(a,c),⟨ha,hc⟩,(b,d),⟨hb,hd⟩,Prod.ext e g⟩

theorem annih (S : Space) : dim S.dualAnnihilator = (finrank K V : ℝ) - dim S := by
  rw [eq_sub_iff_add_eq, add_comm]
  unfold dim
  exact_mod_cast Subspace.finrank_add_finrank_dualAnnihilator_eq S

theorem rn (A : Op) :
    dim A.range + dim A.ker = (finrank K V : ℝ) := by
  unfold dim
  exact_mod_cast A.finrank_range_add_finrank_ker

theorem embed_dim (A : Op) : dim (embed A) = 2*dim A.range := by
  rw [embed, prod_dim, annih]
  linarith [rn A]

omit [FiniteDimensional K V] in
theorem joins (A B : Op) :
    embed A ⊔ embed B = (A.range ⊔ B.range).prod (A.ker ⊓ B.ker).dualAnnihilator := by
  rw [Subspace.dualAnnihilator_inf_eq, embed, embed, prod_sup]

theorem dist_le (A B : Op) :
    2 * dim (A-B).range ≤ dim (embed A ⊔ embed B) := by
  have one : (A-B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x,rfl⟩
    exact sub_mem (mem_sup_left (LinearMap.mem_range_self A x))
      (mem_sup_right (LinearMap.mem_range_self B x))
  have two : A.ker ⊓ B.ker ≤ (A-B).ker := by
    intro x h
    change A x - B x = 0
    rw [show A x = 0 from h.1, show B x = 0 from h.2, sub_zero]
  rw [joins, prod_dim, annih]
  linarith only [mono one,mono two,rn (A-B)]

/-- The extra contribution of the annihilator of the kernel is bounded by
the overlap of the two error images. -/
theorem dual_loss (A B C : Op) :
    dim (A.ker ⊓ C.ker) - dim ((A.ker ⊓ C.ker) ⊓ B.ker) ≤
    dim ((B-A).range ⊓ (B-C).range) := by
  let L := A.ker ⊓ C.ker
  let f := B.comp L.subtype
  have rg : f.range ≤ (B-A).range ⊓ (B-C).range := by
    rintro _ ⟨x,rfl⟩
    constructor
    · exact ⟨x.val, by rw [LinearMap.sub_apply, show A x.val = 0 from x.property.1, sub_zero]; rfl⟩
    · exact ⟨x.val, by rw [LinearMap.sub_apply, show C x.val = 0 from x.property.2, sub_zero]; rfl⟩
  let g := L.subtype.comp f.ker.subtype
  have inj : Function.Injective g := fun _ _ he => Subtype.ext (Subtype.ext he)
  have rg' : g.range ≤ L ⊓ B.ker := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val.property,x.property⟩
  have k := finrank_mono rg'
  rw [LinearMap.finrank_range_of_inj inj] at k
  have rr := (le_of_eq f.finrank_range_add_finrank_ker.symm).trans
    (Nat.add_le_add (finrank_mono rg) k)
  rw [sub_le_iff_le_add]
  unfold dim
  exact_mod_cast rr

theorem triangle (A B C : Op) :
    dim (embed B) - dim (embed B ⊓ (embed A ⊔ embed C)) ≤
      dim (B-A).range + dim (B-C).range - dim (A-C).range := by
  let G := A.range ⊔ C.range
  let H := (B-A).range ⊔ (B-C).range
  have sub : (A-C).range ≤ G ⊓ H := by
    rintro _ ⟨x,rfl⟩
    constructor
    · exact sub_mem (mem_sup_left (LinearMap.mem_range_self A x))
        (mem_sup_right (LinearMap.mem_range_self C x))
    · rw [show (A-C) x = (B-C) x - (B-A) x by simp only [LinearMap.sub_apply]; abel]
      exact sub_mem (mem_sup_right (LinearMap.mem_range_self (B-C) x))
        (mem_sup_left (LinearMap.mem_range_self (B-A) x))
  have sub' : G ⊔ B.range ≤ G ⊔ H := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨A x,mem_sup_left (LinearMap.mem_range_self A x),
      (B-A) x,mem_sup_left (LinearMap.mem_range_self (B-A) x),by rw [LinearMap.sub_apply,add_sub_cancel]⟩
  have h := modlaw (embed A ⊔ embed C) (embed B)
  rw [inf_comm (embed A ⊔ embed C), joins, embed, prod_sup,
      ← Subspace.dualAnnihilator_inf_eq, prod_dim, prod_dim, annih, annih] at h
  have u := mono sub'
  have v := mono sub
  have w := modlaw G H
  dsimp only [G,H] at u v w
  rw [joins]
  unfold embed
  linarith only [h,u,v,w,modlaw (B-A).range (B-C).range,dual_loss A B C]

/-- Local constraints on rank distances, with the bottom translated to zero.
Only the indicated directions of the two-sided approximation are used. -/
def Incident (c ε : ℝ) (X L : Op) :=
  dim X.range ≤ c+ε ∧ dim (X-L).range ≤ c+ε

def Side (c ε : ℝ) (X Y Z : Op) := ∃ L : Op,
  2*c - 2*ε ≤ dim L.range ∧ Incident c ε X L ∧ Incident c ε Y L ∧
  Incident c ε Z L ∧ 2*c - 2*ε ≤ dim (X-Y).range

def Off (c ε : ℝ) (X Y Z : Op) := ∃ L : Op,
  Incident c ε X L ∧ Incident c ε Y L ∧ 2*c - 2*ε ≤ dim (X-Y).range ∧
  3*c - 3*ε ≤ dim (L-Z).range

omit [FiniteDimensional K V] in
theorem rev (X Y : Op) : dim (X-Y).range = dim (Y-X).range := by
  have swap (U W : Op) : (U-W).range ≤ (W-U).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x, by simp only [LinearMap.sub_apply,map_neg]; abel⟩
  rw [le_antisymm (swap X Y) (swap Y X)]

theorem incident {X L : Op} : Incident s e X L → OnLine (2*s) (2*e) (embed X) (embed L) := by
  rintro ⟨h,k⟩
  have g := triangle 0 X L
  rw [sub_zero, zero_sub, LinearMap.range_neg] at g
  have ze : embed (0 : Op) = ⊥ := by simp [embed]
  rw [ze, bot_sup_eq] at g
  unfold OnLine
  linarith only [g,h,k,embed_dim L]

theorem line_loss {A B L : Op} : Incident s e A L → Incident s e B L →
    2*s-2*e ≤ dim (A-B).range →
    dim (embed L) - dim (embed L ⊓ (embed A ⊔ embed B)) ≤ 2*(2*e) := by
  rintro ⟨_,h⟩ ⟨_,k⟩ d
  linarith only [triangle A L B, rev L A, rev L B, h,k,d]

theorem side {A B C : Op} : Side s e A B C →
    Triple (2*s) (2*e) (embed A) (embed B) (embed C) := by
  rintro ⟨L,lo,a,b,c,d⟩
  exact ⟨embed L, by linarith only [lo,embed_dim L],incident a,incident b,incident c,
    line_loss a b d⟩

theorem off {A B C : Op} : Off s e A B C →
    Apart (2*s) (2*e) (embed A) (embed B) (embed C) := by
  rintro ⟨L,a,b,d,r⟩
  exact ⟨embed L, line_loss a b d,by linarith only [dist_le L C,r]⟩

theorem metric_pair {A B C : Op} : Side s e A B C →
    Pair (2*s) (2*e) (embed A) (embed B) := by
  rintro ⟨_,_,⟨a,_⟩,⟨b,_⟩,_,d⟩
  unfold Pair
  refine ⟨?_,?_,?_⟩
  · linarith only [a,embed_dim A]
  · linarith only [b,embed_dim B]
  · linarith only [d,dist_le A B]

/-- A rank-distance obstruction over an arbitrary field. Inputs are
translated so the bottom is zero. Only a subset of distances is used. -/
theorem metric_obstruction (O A B C D E F P Q R : Op)
    (center : s-e ≤ dim O.range)
    (oa : Side s e A B O) (oc : Side s e C D O) (oe : Side s e E F O)
    (pa : Side s e A C P) (pb : Side s e B D P) (pc : Off s e A C B)
    (qa : Side s e C E Q) (qb : Side s e D F Q) (qc : Off s e C E D)
    (ra : Side s e A E R) (rb : Side s e B F R) (rc : Off s e A E B)
    (exceptional : Off s e Q R P) :
    s ≤ 65*e := by
  have lower : 2*s-2*e ≤ dim (embed O) := by linarith only [center,embed_dim O]
  have result := obstruction _ _ _ _ _ _ _ _ _ _ lower
    (side oa) (side oc) (side oe) (metric_pair pa) (metric_pair pb)
    (side pa) (side pb) (off pc) (side qa) (side qb) (off qc)
    (side ra) (side rb) (off rc) (off exceptional)
  linarith only [result]

#print axioms triangle
#print axioms metric_obstruction

namespace Graph

inductive Left | d | a1 | b1 | a2 | b2 | a3 | b3 | c3 | c1 | c2 | top
  deriving DecidableEq
inductive Right | base | l1 | l2 | l3 | pA | pB | qA | qB | rA | rB | extra
  deriving DecidableEq
open Desargues.Graph.Left Desargues.Graph.Right
abbrev Vertex := Left ⊕ Right

def inc : Right → List Left
  | base => [d,a1,b1,a2,b2,a3,b3,c1,c2,c3]
  | l1 => [d,a1,b1,top]
  | l2 => [d,a2,b2,top]
  | l3 => [d,a3,b3,top]
  | pA => [a1,a2,c3,top]
  | pB => [b1,b2,c3,top]
  | qA => [a2,a3,c1,top]
  | qB => [b2,b3,c1,top]
  | rA => [a1,a3,c2,top]
  | rB => [b1,b3,c2,top]
  | extra => [c1,c2,top]

def edge : Vertex → Vertex → Prop
  | Sum.inl x, Sum.inr l => x ∈ inc l
  | Sum.inr l, Sum.inl x => x ∈ inc l
  | _, _ => False

inductive Walk : Vertex → Vertex → ℕ → Prop
  | nil (x) : Walk x x 0
  | step {x y z n} : edge x y → Walk y z n → Walk x z (n+1)

def Shortest (x y : Vertex) (n : ℕ) :=
  Walk x y n ∧ ∀ m, Walk x y m → n ≤ m

theorem one {x : Left} {l : Right} (h : x ∈ inc l) :
    Shortest (.inl x) (.inr l) 1 := by
  refine ⟨.step (y:=.inr l) h (.nil _),?_⟩
  rintro (_|m) w
  · cases w
  · exact Nat.succ_pos _

theorem two {x y z : Vertex} (hx : edge x y) (hy : edge y z)
    (diff : x ≠ z) (ne : ¬ edge x z) : Shortest x z 2 := by
  refine ⟨.step hx (.step hy (.nil _)),?_⟩
  rintro (_|_|m) w
  · cases w; exact (diff rfl).elim
  · cases w with | step a b => cases b; exact (ne a).elim
  · exact Nat.succ_le_succ (Nat.succ_pos _)

theorem three {l : Right} {x z : Left} (hx : x ∈ inc l) (bx : x ∈ inc base)
    (bz : z ∈ inc base) (ne : z ∉ inc l) : Shortest (.inr l) (.inl z) 3 := by
  refine ⟨.step (y:=Sum.inl x) hx (.step (y:=Sum.inr base) bx (.step (y:=.inl z) bz (.nil _))),?_⟩
  rintro (_|_|_|m) w
  · cases w
  · cases w with | step a b => cases b; exact (ne a).elim
  · cases w with
    | @step _ y _ _ a b =>
      cases b with
      | step c e =>
        cases e
        cases y
        · exact False.elim c
        · exact False.elim a
  · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos _))

def Fits (M : Vertex → Op) (c η : ℝ) :=
  ∀ x y n, 0 < n → Shortest x y n → |dim (M x - M y).range / (c * n) - 1| ≤ η

variable {M : Vertex → V →ₗ[K] V} {c η : ℝ}
def shifted (M : Vertex → Op) (x : Vertex) := M x - M (.inr base)

omit [FiniteDimensional K V] in
theorem bounds (hc : 0 < c) (h : Fits (K:=K) (V:=V) M c η) {x y : Vertex} {n : ℕ}
    (hn : 0 < n) (p : Shortest x y n) :
    c*n - (η*c)*n ≤ dim (shifted M x - shifted M y).range ∧
    dim (shifted M x - shifted M y).range ≤ c*n + (η*c)*n := by
  have pos : 0 < c * (n : ℝ) := mul_pos hc (by exact_mod_cast hn)
  have f := abs_le.mp (h x y n hn p)
  unfold shifted
  rw [sub_sub_sub_cancel_right]
  have low := (le_div_iff₀ pos).mp (show 1-η ≤ dim (M x-M y).range/(c*n) by
    linarith only [f.1])
  have hi := (div_le_iff₀ pos).mp (show dim (M x-M y).range/(c*n) ≤ 1+η by
    linarith only [f.2])
  constructor <;> linarith only [low,hi]

omit [FiniteDimensional K V] in
theorem point (hc : 0 < c) (h : Fits M c η) {x : Left} (hx : x ∈ inc base) :
    c-η*c ≤ dim (shifted M (.inl x)).range ∧ dim (shifted M (.inl x)).range ≤ c+η*c := by
  simpa [shifted] using bounds hc h (by decide : 0 < 1) (one hx)

omit [FiniteDimensional K V] in
theorem hit (hc : 0 < c) (h : Fits M c η) {x : Left} {l : Right}
    (bx : x ∈ inc base) (hx : x ∈ inc l) :
    Incident c (η*c) (shifted M (.inl x)) (shifted M (.inr l)) := by
  exact ⟨(point hc h bx).2,by simpa using (bounds hc h (by decide : 0 < 1) (one hx)).2⟩

omit [FiniteDimensional K V] in
theorem apart (hc : 0 < c) (h : Fits M c η) {x y : Left} (bx : x ∈ inc base)
    (by' : y ∈ inc base) (hne : x ≠ y) :
    2*c - 2*(η*c) ≤ dim (shifted M (.inl x) - shifted M (.inl y)).range := by
  have p := two (x:=.inl x) (y:=.inr base) (z:=.inl y) bx by'
    (fun e => hne (Sum.inl.inj e)) (fun e => e)
  have f := (bounds hc h (by decide : 0 < 2) p).1
  simp only [Nat.cast_ofNat] at f
  linarith only [f]

omit [FiniteDimensional K V] in
theorem sideLine (hc : 0 < c) (h : Fits M c η) (l : Right) {x y z : Left}
    (hl : l ≠ base) (bx : x ∈ inc base) (by' : y ∈ inc base) (bz : z ∈ inc base)
    (hx : x ∈ inc l) (hy : y ∈ inc l) (hz : z ∈ inc l) (hne : x ≠ y) :
    Side c (η*c) (shifted M (.inl x)) (shifted M (.inl y)) (shifted M (.inl z)) := by
  refine ⟨shifted M (.inr l),?_,hit hc h bx hx,hit hc h by' hy,hit hc h bz hz,
    apart hc h bx by' hne⟩
  have p := two (x:=.inr l) (y:=.inl x) (z:=.inr base) hx bx
    (fun e => hl (Sum.inr.inj e)) (fun e => e)
  have f := (bounds hc h (by decide : 0 < 2) p).1
  simp [shifted] at f ⊢
  linarith only [f]

omit [FiniteDimensional K V] in
theorem offLine (hc : 0 < c) (h : Fits M c η) (l : Right) {x y z : Left}
    (bx : x ∈ inc base) (by' : y ∈ inc base) (bz : z ∈ inc base)
    (hx : x ∈ inc l) (hy : y ∈ inc l) (hz : z ∉ inc l) (hne : x ≠ y) :
    Off c (η*c) (shifted M (.inl x)) (shifted M (.inl y)) (shifted M (.inl z)) := by
  refine ⟨shifted M (.inr l),hit hc h bx hx,hit hc h by' hy,apart hc h bx by' hne,?_⟩
  have f := (bounds hc h (by decide : 0 < 3) (three hx bx bz hz)).1
  simp only [Nat.cast_ofNat] at f
  linarith only [f]

/-- Every rank-distance placement of the specified 22-vertex graph has
relative error at least 1/65, for every positive scale. -/
theorem error_floor (hc : 0 < c) (h : Fits M c η) : 1/65 ≤ η := by
  have claim : c ≤ 65*(η*c) := by
    apply metric_obstruction (shifted M (.inl d))
      (shifted M (.inl a1))
      (shifted M (.inl b1))
      (shifted M (.inl a2))
      (shifted M (.inl b2))
      (shifted M (.inl a3))
      (shifted M (.inl b3))
      (shifted M (.inl c3))
      (shifted M (.inl c1))
      (shifted M (.inl c2))
    · exact (point hc h (x:=d) (by decide)).1
    · apply sideLine hc h l1 <;> decide
    · apply sideLine hc h l2 <;> decide
    · apply sideLine hc h l3 <;> decide
    · apply sideLine hc h pA <;> decide
    · apply sideLine hc h pB <;> decide
    · apply offLine hc h pA <;> decide
    · apply sideLine hc h qA <;> decide
    · apply sideLine hc h qB <;> decide
    · apply offLine hc h qA <;> decide
    · apply sideLine hc h rA <;> decide
    · apply sideLine hc h rB <;> decide
    · apply offLine hc h rA <;> decide
    · apply offLine hc h extra <;> decide
  apply le_of_mul_le_mul_right _ hc
  linarith only [claim]

#print axioms error_floor

end Graph
end Matrices
end Desargues

