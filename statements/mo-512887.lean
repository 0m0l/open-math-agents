import Mathlib

namespace OMA.S_mo_512887

namespace Grig

inductive Gen where
  | a | b | c | d
  deriving DecidableEq

/-- At depth n after n leading ones, b,c,d cycle through the states
(b,c,d), (c,d,b), (d,b,c). Only state d acts trivially below zero. -/
def active : Gen → ℕ → Prop
  | .a, _ => False
  | .b, n => n % 3 ≠ 2
  | .c, n => n % 3 ≠ 1
  | .d, n => n % 3 ≠ 0

def flipBit (x : Set ℕ) (k : ℕ) : Set ℕ := {i | ¬ (i ∈ x ↔ i = k)}

/-- A boundary ray of the rooted binary tree is encoded by the set of
positions carrying zero, starting at position zero. These are the standard
involutions a = (1,1)σ, b = (a,c), c = (a,d), d = (1,b). -/
noncomputable def base (g : Gen) (x : Set ℕ) : Set ℕ := by
  classical
  exact if g = .a then flipBit x 0 else
    if x.Nonempty ∧ active g (sInf x) then flipBit x (sInf x + 1) else x

def act {X : Type} (f : Gen → X → X) (w : List Gen) (x : X) :=
  w.foldl (fun y g => f g y) x

/-- All four generators are involutions. Thus positive words already
represent every group element, and equality on the full boundary gives
precisely the relations in the first Grigorchuk group. -/
def Valid {X : Type} (f : Gen → X → X) : Prop :=
  (∀ u v : List Gen, act base u = act base v → act f u = act f v) ∧
  (∀ x y : X, ∃ w, act f w x = y)

end Grig


open Filter

/-- Stone model of ends. Restrict free ultrafilters to finite-boundary sets.
Each cut gives a finite partition, and each finite-boundary set is constant
on components off the endpoints of its boundary. Thus this records precisely
coherent choices of an infinite component after each finite cut. -/
def Ends {X : Type} (B : Set X → Prop) :=
  {p : Subtype B → Prop // ∃ u : Ultrafilter X, (u : Filter X) ≤ cofinite ∧
    ∀ s : Subtype B, p s ↔ s.val ∈ u}

def Grig.Few : Prop :=
  ∀ (X : Type) (f : Grig.Gen → X → X), Grig.Valid f →
    ¬ Nonempty (Fin 3 ↪ Ends (fun s => ∀ g, {x | ¬ (x ∈ s ↔ f g x ∈ s)}.Finite))

namespace Lamp

def Listed (E : Type) : Prop :=
  (Countable E ∧ Infinite E) ∨
  (Finite E ∧ (Nat.card E = 0 ∨ ∃ n : ℕ, Nat.card E = 2^n ∨ Nat.card E = 2^n + 1))

/-- Right actions of the restricted wreath product by its standard
presentation. S n acts by t^n, L i by t^i a t^(-i). The lamps are
commuting involutions and shift conjugacy moves their indices. A word
can be written as a finite list of lamps followed by a shift. -/
def Valid {X : Type} (S L : ℤ → X → X) : Prop :=
  (∀ x, S 0 x = x) ∧
  (∀ i j x, S j (S i x) = S (i+j) x) ∧
  (∀ i x, L i (L i x) = x) ∧
  (∀ i j x, L i (L j x) = L j (L i x)) ∧
  (∀ i j x, L i (S j x) = S j (L (j+i) x)) ∧
  (∀ x y, ∃ (l : List ℤ) (n : ℤ), S n (l.foldl (fun z i => L i z) x) = y)

def Cuts {X : Type} (S L : ℤ → X → X) (s : Set X) : Prop :=
  {x | ¬ (x ∈ s ↔ S 1 x ∈ s)}.Finite ∧ {x | ¬ (x ∈ s ↔ L 0 x ∈ s)}.Finite

def Few : Prop :=
  ∀ (X : Type) (S L : ℤ → X → X), Valid S L → Listed (Ends (Cuts S L))

end Lamp

/-- A nonempty transitive right G-set. -/
structure Action (G : Type) [Group G] where
  X : Type
  point : X
  move : G → X → X
  unit : ∀ x, move 1 x = x
  mul : ∀ g h x, move (g*h) x = move h (move g x)
  trans : ∀ x y, ∃ g, move g x = y

/-- Commensurated subsets. With finite generators these are exactly
finite-boundary sets: discrepancies for products are contained in the
union of the first discrepancy and a translate of the second. -/
def Action.cut {G : Type} [Group G] (a : Action G) (s : Set a.X) :=
  ∀ g, {x | ¬ (x ∈ s ↔ a.move g x ∈ s)}.Finite

/-- A family of infinite commensurated sets in which splitting
into two disjoint infinite members can continue indefinitely. -/
def Splits {G : Type} [Group G] (a : Action G) : Prop :=
  ∃ F : Set (Subtype a.cut), F.Nonempty ∧ ∀ s ∈ F, s.val.Infinite ∧
    ∃ t ∈ F, ∃ u ∈ F, t.val ⊆ s.val ∧ u.val ⊆ s.val ∧ Disjoint t.val u.val

def CountableLaw : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (a : Action G),
    (Countable (Ends a.cut) ↔ ¬ Splits a) ∧
    (¬ Countable (Ends a.cut) → Cardinal.mk (Ends a.cut) = Cardinal.mk (Set ℕ))

/-- With any finite generating set S the predicate used throughout is
exactly finite edge boundary in the Schreier graph. -/
def GeneratorLaw : Prop :=
  ∀ (G : Type) [Group G] (a : Action G) (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ → ∀ s : Set a.X,
      a.cut s ↔ ∀ g ∈ S, {x | ¬ (x ∈ s ↔ a.move g x ∈ s)}.Finite

/-- Finiteness is tested separately for each action. Its commensurated
subsets must have a finite list of representatives modulo finite changes. -/
def FiniteLaw : Prop :=
  ∀ (G : Type) [Group G] (a : Action G), Finite (Ends a.cut) ↔
    ∃ F : Set (Subtype a.cut), F.Finite ∧ ∀ s : Subtype a.cut, ∃ t ∈ F,
      ∀ᶠ x in cofinite, x ∈ s.val ↔ x ∈ t.val


/-- The spectrum for one fixed group as the transitive action varies. -/
def Spectrum (G : Type) [Group G] : Set Cardinal.{0} :=
  {κ | ∃ a : Action G, Cardinal.mk (Ends a.cut) = κ}

/-- Zero is compulsory, and occurs alone exactly for finite groups.
Every number realized by a quotient is realized by the original group. -/
def SpectrumLaw : Prop :=
  ∀ (G : Type) [Group G], 0 ∈ Spectrum G ∧
    (Finite G → Spectrum G = {0}) ∧
    (Infinite G → ∃ κ ∈ Spectrum G, κ ≠ 0) ∧
    ∀ (H : Type) [Group H] (π : G →* H), Function.Surjective π →
      Spectrum H ⊆ Spectrum G


theorem main : GeneratorLaw ∧ FiniteLaw ∧ CountableLaw ∧ SpectrumLaw ∧ ¬ Grig.Few ∧ ¬ Lamp.Few := by sorry

end OMA.S_mo_512887
