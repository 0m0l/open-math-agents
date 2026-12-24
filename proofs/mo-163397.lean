import OMAStatements.S_mo_163397
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

open CategoryTheory OMA.S_mo_163397

namespace SquareTest

abbrev V := Bool × Bool
abbrev Pair := V × V
def Target (_ : Finset Pair) := V

variable {s : Finset Pair}

-- Each pair admits an unmarked arrow. Pairs in s also admit a marked one.
def Label (s : Finset Pair) (x y : V) := {b : Bool // b = true → (x,y) ∈ s}

instance (x y : Target s) : Category.{0,0} (Label s x y) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (s : Finset Pair) : Bicategory.{0,0} (Target s) where
  Hom := Label s
  id _ := ⟨false, by simp⟩
  comp _ _ := ⟨false, by simp⟩
  homCategory := fun _ _ => inferInstance
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  leftUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }
  rightUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }

variable {T : Type} [Bicategory.{0,0} T]

def build (f : T → Target s) (g : ∀ {x y : T}, (x ⟶ y) → (f x ⟶ f y)) :
    Pseudofunctor T (Target s) where
  obj := f
  map := g
  map₂ _ := PUnit.unit
  mapId _ := { hom := PUnit.unit, inv := PUnit.unit }
  mapComp _ _ := { hom := PUnit.unit, inv := PUnit.unit }

lemma uniqueF {F G : Pseudofunctor T (Target s)} (h : F.obj = G.obj)
    (k : ∀ {x y : T} (a : x ⟶ y), (F.map a).val = (G.map a).val) : F = G := by
  rcases F with ⟨⟨⟨⟨f,g⟩,m⟩,_⟩,i,c,_⟩
  rcases G with ⟨⟨⟨⟨f',g'⟩,m'⟩,_⟩,i',c',_⟩
  change f = f' at h
  subst f'
  have hg : @g = @g' := by
    funext x y a
    exact Subtype.ext (k a)
  subst g'
  have hm : @m = @m' := by
    funext a b u v e
    exact Subsingleton.elim (α := PUnit) _ _
  subst m'
  have hi : i = i' := by
    funext a
    apply Iso.ext
    exact Subsingleton.elim (α := PUnit) _ _
  subst i'
  have hc : @c = @c' := by
    funext a b d u v
    apply Iso.ext
    exact Subsingleton.elim (α := PUnit) _ _
  subst c'
  rfl

abbrev Two (s : Finset Pair) := TwoVarPseudofunctor ArrowBicat ArrowBicat (Target s)

def mkTwo (f : V → Target s)
    (h : ∀ a : ArrowBicat, ∀ {b d : ArrowBicat}, (b ⟶ d) → (f (a,b) ⟶ f (a,d)))
    (v : ∀ b : ArrowBicat, ∀ {a c : ArrowBicat}, (a ⟶ c) → (f (a,b) ⟶ f (c,b))) :
    Two s where
  obj a b := f (a,b)
  hor a := build (fun b => f (a,b)) (h a)
  ver b := build (fun a => f (a,b)) (v b)
  hor_obj _ _ := rfl
  ver_obj _ _ := rfl
  swap _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  swap_natural_left := by intros; rfl
  swap_natural_right := by intros; rfl
  swap_comp_left := by intros; rfl
  swap_comp_right := by intros; rfl

lemma uniqueTwo {F G : Two s} (h : F.obj = G.obj) (p : F.hor = G.hor)
    (q : F.ver = G.ver) : F = G := by
  rcases F with ⟨f,u,v,_,_,w,_⟩
  rcases G with ⟨f',u',v',_,_,w',_⟩
  change f = f' at h
  change u = u' at p
  change v = v' at q
  subst f' u' v'
  have hw : @w = @w' := by
    funext a b c d r t
    apply Iso.ext
    exact Subsingleton.elim (α := PUnit) _ _
  subst w'
  rfl

abbrev Edges (X : Type) [Bicategory.{0,0} X] := Σ a b : X, a ⟶ b
abbrev SE := Bool × ArrowBicat × Edges ArrowBicat

def ends (e : Edges T) := (e.1, e.2.1)

def side : SE → V × V
  | ⟨false, a, b, d, _⟩ => ((a,b),(a,d))
  | ⟨true, b, a, c, _⟩ => ((a,b),(c,b))

variable {X E : Type}

abbrev Raw (X E : Type) := (X → V) × (E → Bool)

def colors (d : E → X × X) (f : X → V) (e : E) : Pair :=
  (f (d e).1, f (d e).2)

abbrev Allowed (d : E → X × X) (s : Finset Pair) :=
  {r : Raw X E // ∀ e, r.2 e = true → colors d r.1 e ∈ s}

def single (T : Type) [Bicategory.{0,0} T] (s : Finset Pair) :
    Pseudofunctor T (Target s) ≃ Allowed (ends (T := T)) s where
  toFun F := ⟨(F.obj, fun e => (F.map e.2.2).val), fun e => (F.map e.2.2).property⟩
  invFun r := build r.val.1 fun {a b} u => ⟨r.val.2 ⟨a,b,u⟩, r.property ⟨a,b,u⟩⟩
  left_inv _ := uniqueF rfl (by intros; rfl)
  right_inv _ := rfl

def encode (F : Two s) : Allowed side s := by
  refine ⟨(fun p => F.obj p.1 p.2, fun e =>
    match e with
    | ⟨false, a, _, _, u⟩ => ((F.hor a).map u).val
    | ⟨true, b, _, _, u⟩ => ((F.ver b).map u).val), ?_⟩
  rintro ⟨t,a,b,c,u⟩
  cases t
  · have h := ((F.hor a).map u).property
    intro he
    have hh := h he
    rw [F.hor_obj, F.hor_obj] at hh
    exact hh
  · have h := ((F.ver a).map u).property
    intro he
    have hh := h he
    rw [F.ver_obj, F.ver_obj] at hh
    exact hh

def decode (r : Allowed side s) : Two s :=
  mkTwo r.val.1
    (fun a {b d} u => ⟨r.val.2 ⟨false,a,b,d,u⟩, r.property ⟨false,a,b,d,u⟩⟩)
    (fun b {a c} u => ⟨r.val.2 ⟨true,b,a,c,u⟩, r.property ⟨true,b,a,c,u⟩⟩)

def double (s : Finset Pair) : Two s ≃ Allowed side s where
  toFun := encode
  invFun := decode
  left_inv F := by
    refine uniqueTwo rfl ?_ ?_
    · funext a
      refine uniqueF (funext fun b => (F.hor_obj a b).symm) ?_
      intros
      rfl
    · funext b
      refine uniqueF (funext fun a => (F.ver_obj a b).symm) ?_
      intros
      rfl
  right_inv r := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext e
    rcases e with ⟨t,a,b,c,u⟩
    cases t <;> rfl

def plain (d : E → X × X) : Allowed d ∅ ≃ (X → V) where
  toFun r := r.val.1
  invFun f := ⟨(f,fun _ => false), by simp⟩
  left_inv r := by
    refine Subtype.ext (Prod.ext rfl ?_)
    funext e
    have h := r.property e
    simp at h
    exact h.symm
  right_inv _ := rfl

def full (d : E → X × X) : Allowed d Finset.univ ≃ Raw X E where
  toFun := Subtype.val
  invFun r := ⟨r, fun _ _ => Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma separate (e : (X → V) ≃ (V → V)) {f : X → V} (hf : Function.Surjective f) :
    Function.Injective f := by
  classical
  let _ : Fintype (X → V) := Fintype.ofEquiv _ e.symm
  have hb : Function.Bijective (fun g : V → V => g ∘ f) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hf.injective_comp_right, Fintype.card_congr e.symm⟩
  intro x y h
  obtain ⟨g, hg⟩ := hb.2 (fun z => (decide (z = x), false))
  have eq := congrArg g h
  change (g ∘ f) x = (g ∘ f) y at eq
  dsimp only at hg
  rw [hg] at eq
  simpa [eq_comm] using eq

noncomputable instance squareFinite : Fintype (Raw V SE) := by
  classical
  letI : Fintype ArrowBicat := inferInstanceAs (Fintype Bool)
  letI : ∀ a b : ArrowBicat, Fintype (a ⟶ b) := by
    intro a b
    change Fintype (ArrowHom a b)
    cases a <;> cases b <;> simp only [ArrowHom] <;> infer_instance
  infer_instance

open Finset

noncomputable def marks (d : E → X × X) (r : Raw X E) : Finset Pair := by
  classical
  exact univ.filter fun p => ∃ e, r.2 e = true ∧ colors d r.1 e = p

lemma mem_marks {d : E → X × X} {r : Raw X E} {p : Pair} :
    p ∈ marks d r ↔ ∃ e, r.2 e = true ∧ colors d r.1 e = p := by
  classical
  simp [marks]

noncomputable def count [Fintype (Raw X E)] (d : E → X × X) (s : Finset Pair) :=
  (univ.filter fun r => marks d r = s).card

lemma totals [Fintype (Raw X E)] (d : E → X × X) (s : Finset Pair)
    [Fintype (Allowed d s)] :
    ∑ t ∈ s.powerset, count d t = Fintype.card (Allowed d s) := by
  unfold count
  rw [sum_card_fiberwise_eq_card_filter]
  symm
  apply Fintype.card_of_subtype
  intro r
  rw [mem_filter, mem_powerset, and_iff_right (mem_univ _)]
  constructor
  · intro h e he
    exact h (mem_marks.mpr ⟨e,he,rfl⟩)
  · intro h p hp
    obtain ⟨e,he,rfl⟩ := mem_marks.mp hp
    exact h e he

-- Counts for all permitted sets determine the counts for exact sets of marks.
lemma recover {a b : Finset Pair → ℕ}
    (h : ∀ s : Finset Pair, ∑ t ∈ s.powerset, a t = ∑ t ∈ s.powerset, b t)
    (s : Finset Pair) : a s = b s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.rfl)
    have he : ∑ t ∈ s.powerset.erase s, a t = ∑ t ∈ s.powerset.erase s, b t := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      exact ih t ⟨mem_powerset.mp ht, fun h' => hne (Subset.antisymm (mem_powerset.mp ht) h')⟩
    have hh := h s
    rw [← sum_erase_add _ _ hs, ← sum_erase_add _ b hs, he] at hh
    exact Nat.add_left_cancel hh

def Realizes (d : E → X × X) (s : Finset Pair) :=
  ∃ f : X → V, ∀ p ∈ s, ∃ e, colors d f e = p

lemma positive [Fintype (Raw X E)] (d : E → X × X) (s : Finset Pair) :
    0 < count d s ↔ Realizes d s := by
  rw [count, Finset.card_pos]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.1, fun p hp => ?_⟩
    rw [← (mem_filter.mp hr).2] at hp
    obtain ⟨e,_,he⟩ := mem_marks.mp hp
    exact ⟨e,he⟩
  · rintro ⟨f,h⟩
    refine ⟨(f,fun e => decide (colors d f e ∈ s)), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    ext p
    rw [mem_marks]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact of_decide_eq_true he
    · intro hp
      obtain ⟨e,he⟩ := h p hp
      exact ⟨e,decide_eq_true (he.symm ▸ hp),he⟩

lemma transfer {d : E → X × X} (eqv : ∀ s, Allowed d s ≃ Allowed side s)
    (s : Finset Pair) : Realizes d s ↔ Realizes side s := by
  classical
  let e := (full d).symm.trans ((eqv univ).trans (full side))
  let _ : Fintype (Raw X E) := Fintype.ofEquiv _ e.symm
  have hc : count d s = count side s := by
    apply recover
    intro t
    rw [totals, totals]
    exact Fintype.card_congr (eqv t)
  rw [← positive, ← positive, hc]

abbrev A : V := (false,false)
abbrev B : V := (false,true)
abbrev C : V := (true,false)
abbrev D : V := (true,true)
def square : Finset Pair := {(A,B), (B,D), (A,C), (C,D)}
def extra : Finset Pair := insert (A,D) square

lemma four : Realizes side square := by
  refine ⟨id, fun p hp => ?_⟩
  simp only [square, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨false,false,false,true,PUnit.unit⟩, rfl⟩
  · exact ⟨⟨true,true,false,true,PUnit.unit⟩, rfl⟩
  · exact ⟨⟨true,false,false,true,PUnit.unit⟩, rfl⟩
  · exact ⟨⟨false,true,false,true,PUnit.unit⟩, rfl⟩

lemma side_cases (e : SE) : (side e).1 = (side e).2 ∨ side e ∈ square := by
  rcases e with ⟨t,a,b,c,u⟩
  change ArrowHom b c at u
  cases t <;> cases a <;> cases b <;> cases c <;> cases u <;> decide

lemma no_five : ¬ Realizes side extra := by
  rintro ⟨f,h⟩
  have hn : ∀ p ∈ extra, p.1 ≠ p.2 := by decide
  have sub : extra ⊆ square.image (fun p => (f p.1, f p.2)) := by
    intro p hp
    obtain ⟨e, rfl⟩ := h p hp
    rcases side_cases e with he | he
    · exact (hn _ hp (congrArg f he)).elim
    · exact mem_image.mpr ⟨side e, he, rfl⟩
  exact (by decide : ¬ extra.card ≤ square.card)
    ((card_le_card sub).trans card_image_le)

lemma diagonal (eqv : ∀ s, Allowed (ends (T := T)) s ≃ Allowed side s) : False := by
  obtain ⟨f, h⟩ := (transfer eqv square).mpr four
  obtain ⟨⟨x,y,u⟩, h₁⟩ := h (A,B) (by decide)
  obtain ⟨⟨z,w,v⟩, h₂⟩ := h (B,D) (by decide)
  obtain ⟨⟨p,q,_⟩, h₃⟩ := h (A,C) (by decide)
  change (f x, f y) = (A,B) at h₁
  change (f z, f w) = (B,D) at h₂
  change (f p, f q) = (A,C) at h₃
  obtain ⟨hx,hy⟩ := Prod.mk.inj h₁
  obtain ⟨hz,hw⟩ := Prod.mk.inj h₂
  have hf : Function.Surjective f := by
    rintro ⟨a,b⟩
    cases a <;> cases b
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
    · exact ⟨q,(Prod.mk.inj h₃).2⟩
    · exact ⟨w,hw⟩
  have hi := separate ((plain ends).symm.trans ((eqv ∅).trans (plain side))) hf
  have eq := hi (hy.trans hz.symm)
  subst z
  apply no_five
  apply (transfer eqv extra).mp
  refine ⟨f, fun r hr => ?_⟩
  rcases mem_insert.mp hr with rfl | hr
  · exact ⟨⟨x,w,u ≫ v⟩, Prod.ext hx hw⟩
  · exact h r hr

end SquareTest

open SquareTest

theorem OMA.solution : type_of% @OMA.S_mo_163397.main := by
  rintro ⟨T, inst, h⟩
  apply SquareTest.diagonal (T := T)
  intro s
  exact (SquareTest.single T s).symm.trans ((Classical.choice (h (Target s))).trans (SquareTest.double s))
