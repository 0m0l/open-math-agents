import Mathlib

/-!
Source: https://mathoverflow.net/questions/153957

Are the ordinary categories of small dg categories and of small A-infinity
categories both complete and cocomplete, with dg functors and A-infinity
functors as their respective morphisms?

The base field here is `𝔽₂`. The A-infinity side uses uncurved, non-unital
categories and general A-infinity functors, the convention in the
Lefèvre-Hasegawa discussion linked by the author. The dg side has identities
and uses strict identity-preserving functors. The four properties are expressed
using small products, equalizers, small coproducts, and coequalizers.
-/

namespace OMA.S_mo_153957

abbrev K := ZMod 2
abbrev HomFamily (O : Type) := O → O → ModuleCat.{0} K

inductive Word {O : Type} (M : HomFamily O) : O → O → Type
  | nil (X : O) : Word M X X
  | cons {X Y Z : O} (x : M X Y) (xs : Word M Y Z) : Word M X Z

variable {O P Q : Type} {M : HomFamily O} {N : HomFamily P} {L : HomFamily Q}

def Word.length {X Y : O} : Word M X Y → ℕ
  | .nil _ => 0
  | .cons _ xs => xs.length + 1

def Word.append {X Y Z : O} : Word M X Y → Word M Y Z → Word M X Z
  | .nil _, ys => ys
  | .cons x xs, ys => .cons x (xs.append ys)

def Word.splits {X Y : O} : Word M X Y → List (Σ Z, Word M X Z × Word M Z Y)
  | .nil X => [⟨X, .nil X, .nil X⟩]
  | .cons (X := X) x xs =>
    ⟨X, .nil X, .cons x xs⟩ :: xs.splits.map (fun ⟨Z, p, q⟩ => ⟨Z, .cons x p, q⟩)

def Word.hasZero {X Y : O} : Word M X Y → Prop
  | .nil _ => False
  | .cons x xs => x = 0 ∨ xs.hasZero

def Word.map {f : O → P} (m : ∀ {X Y}, M X Y → N (f X) (f Y))
    {X Y : O} : Word M X Y → Word N (f X) (f Y)
  | .nil X => .nil (f X)
  | .cons x xs => .cons (m x) (xs.map m)

abbrev Grading (M : HomFamily O) := ∀ X Y : O, ℤ → Submodule K (M X Y)

inductive Word.Graded (V : Grading M) : {X Y : O} → Word M X Y → ℤ → Prop
  | nil (X : O) : Graded V (.nil X) 0
  | cons {X Y Z : O} {d e : ℤ} {x : M X Y} {xs : Word M Y Z}
      (hx : x ∈ V X Y d) (hs : Graded V xs e) : Graded V (.cons x xs) (d + e)

abbrev Taylor (M : HomFamily O) (N : HomFamily P) (f : O → P) :=
  ∀ {X Y}, Word M X Y → N (f X) (f Y)

def Taylor.linear {f : O → P} (F : Taylor M N f) : Prop :=
  (∀ {X Y} (w : Word M X Y), w.hasZero → F w = 0) ∧
  ∀ {A X Y B} (p : Word M A X) (q : Word M Y B) (x y : M X Y) (c : K),
    F (p.append (.cons (x + y) q)) =
      F (p.append (.cons x q)) + F (p.append (.cons y q)) ∧
    F (p.append (.cons (c • x) q)) = c • F (p.append (.cons x q))

def Taylor.uncurved {f : O → P} (F : Taylor M N f) : Prop :=
  ∀ X, F (.nil X) = 0

def Taylor.degree {f : O → P} (V : Grading M) (W : Grading N)
    (F : Taylor M N f) (shift : ℤ) : Prop :=
  ∀ {X Y} (w : Word M X Y) (d : ℤ), w.Graded V d →
    F w ∈ W (f X) (f Y) (d + shift - (w.length : ℤ))

def Word.insertTerms (b : Taylor M M id) {X Y : O} :
    Word M X Y → List (Word M X Y)
  | .nil _ => []
  | .cons x xs =>
    (xs.splits.map fun ⟨_, p, q⟩ => .cons (b (.cons x p)) q) ++
      (xs.insertTerms b).map (Word.cons x)

def Word.expand {f : O → P} (F : Taylor M N f) (fuel : ℕ)
    {X Y : O} (w : Word M X Y) : List (Word N (f X) (f Y)) :=
  match fuel, w with
  | _, .nil X => [.nil (f X)]
  | 0, .cons _ _ => []
  | r + 1, .cons x xs =>
    xs.splits.flatMap fun ⟨_, p, q⟩ =>
      (q.expand F r).map fun tail => .cons (F (.cons x p)) tail

def Taylor.convolve {f : O → P} {g : P → Q}
    (G : Taylor N L g) (F : Taylor M N f) : Taylor M L (g ∘ f) :=
  fun w => ((w.expand F w.length).map (fun v => G v)).sum

def Taylor.insert {f : O → P} (F : Taylor M N f) (b : Taylor M M id) :
    Taylor M N f :=
  fun w => ((w.insertTerms b).map (fun v => F v)).sum

structure AInfCat where
  Obj : Type
  hom : HomFamily Obj
  grade : Grading hom
  internal : ∀ X Y, DirectSum.IsInternal (grade X Y)
  m : Taylor hom hom id
  linear : m.linear
  uncurved : m.uncurved
  degree : m.degree grade grade 2
  stasheff : ∀ {X Y} (w : Word hom X Y), Taylor.insert m m w = 0

structure TaylorData (A B : AInfCat) where
  obj : A.Obj → B.Obj
  map : Taylor A.hom B.hom obj

def TaylorData.comp {A B C : AInfCat} (G : TaylorData B C) (F : TaylorData A B) :
    TaylorData A C :=
  ⟨G.obj ∘ F.obj, Taylor.convolve G.map F.map⟩

structure AInfFunctor (A B : AInfCat) extends TaylorData A B where
  linear : map.linear
  uncurved : map.uncurved
  degree : map.degree A.grade B.grade 1
  commutes : ∀ {X Y} (w : Word A.hom X Y), Taylor.convolve B.m map w = Taylor.insert map A.m w

structure DGCat where
  cat : AInfCat
  unit : ∀ X, cat.hom X X
  unitDeg : ∀ X, unit X ∈ cat.grade X X 0
  unitClosed : ∀ X, cat.m (.cons (unit X) (.nil X)) = 0
  unitLeft : ∀ {X Y} (x : cat.hom X Y),
    cat.m (.cons (unit X) (.cons x (.nil Y))) = x
  unitRight : ∀ {X Y} (x : cat.hom X Y),
    cat.m (.cons x (.cons (unit Y) (.nil Y))) = x
  strict : ∀ {X Y} (w : Word cat.hom X Y), 3 ≤ w.length → cat.m w = 0

structure DGFunctor (A B : DGCat) extends AInfFunctor A.cat B.cat where
  strict : ∀ {X Y} (w : Word A.cat.hom X Y), 2 ≤ w.length → map w = 0
  unit : ∀ X, map (.cons (A.unit X) (.nil X)) = B.unit (obj X)

structure CompositionData where
  Obj : Type 1
  Hom : Obj → Obj → Type
  Comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C → Prop
  SameComp : ∀ {A B C}, Hom B C → Hom A B → Hom B C → Hom A B → Prop

def aInfData : CompositionData where
  Obj := AInfCat
  Hom := AInfFunctor
  Comp g f h := g.toTaylorData.comp f.toTaylorData = h.toTaylorData
  SameComp g f g' f' := g.toTaylorData.comp f.toTaylorData =
    g'.toTaylorData.comp f'.toTaylorData

def dgData : CompositionData where
  Obj := DGCat
  Hom := DGFunctor
  Comp g f h := g.toAInfFunctor.toTaylorData.comp f.toAInfFunctor.toTaylorData =
    h.toAInfFunctor.toTaylorData
  SameComp g f g' f' := g.toAInfFunctor.toTaylorData.comp f.toAInfFunctor.toTaylorData =
    g'.toAInfFunctor.toTaylorData.comp f'.toAInfFunctor.toTaylorData

def HasEqualizer (D : CompositionData) {A B : D.Obj} (f g : D.Hom A B) : Prop :=
  ∃ (E : D.Obj) (i : D.Hom E A), D.SameComp f i g i ∧
    ∀ (T : D.Obj) (j : D.Hom T A), D.SameComp f j g j →
      ∃! k : D.Hom T E, D.Comp i k j

def HasCoequalizer (D : CompositionData) {A B : D.Obj} (f g : D.Hom A B) : Prop :=
  ∃ (E : D.Obj) (q : D.Hom B E), D.SameComp q f q g ∧
    ∀ (T : D.Obj) (j : D.Hom B T), D.SameComp j f j g →
      ∃! k : D.Hom E T, D.Comp k q j

def Complete (D : CompositionData) : Prop :=
  (∀ (I : Type) (X : I → D.Obj), ∃ (E : D.Obj) (p : ∀ i, D.Hom E (X i)),
    ∀ (T : D.Obj) (j : ∀ i, D.Hom T (X i)), ∃! k : D.Hom T E, ∀ i, D.Comp (p i) k (j i)) ∧
  ∀ {A B : D.Obj} (f g : D.Hom A B), HasEqualizer D f g

def Cocomplete (D : CompositionData) : Prop :=
  (∀ (I : Type) (X : I → D.Obj), ∃ (E : D.Obj) (p : ∀ i, D.Hom (X i) E),
    ∀ (T : D.Obj) (j : ∀ i, D.Hom (X i) T), ∃! k : D.Hom E T, ∀ i, D.Comp k (p i) (j i)) ∧
  ∀ {A B : D.Obj} (f g : D.Hom A B), HasCoequalizer D f g

theorem main : Complete dgData ∧ Cocomplete dgData ∧ Complete aInfData ∧ Cocomplete aInfData := by
  sorry

end OMA.S_mo_153957
