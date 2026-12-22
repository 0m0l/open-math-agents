import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.WellFounded
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Ordinal.Family

/-!
# An atomicity criterion for HOD of a forcing extension
Source: https://mathoverflow.net/questions/219101/when-does-hodvg-subseteq-v
Credit: @Cameron-Lyons

Take B to be the Boolean completion of the poset. The criterion works
even without the assumption P ∈ HOD. Form the smallest complete
subalgebra containing the truth values, over ranks of the extension,
of first-order sentences with check ordinal parameters. The answer is
exactly that this subalgebra be atomic. Equivalently, densely many
conditions each decide all such sentences at once. Only set many tests
are needed and there is a single ordinal bound for the test. All
these values are fixed under every automorphism. This also recovers
the usual sufficient condition of weak homogeneity.

We use ground-model Boolean semantics, so no generic filters over the
entire Lean universe are needed. Names are well-founded trees of
small arity with Boolean weights. Every element of a new V_α has a
name of height below α, locally by the usual name hierarchy induction.
A Test records a rank α, a finite membership formula and a list of
ordinal parameters below α. Quantifiers range over names of height
below α. Indices use innermost variable first, defaulting to ∅.

oldAt θ is the forcing value that the truth set of tests of rank
below θ equals a ground subset. The meet of these values is exactly
the forcing formulation of HOD of the extension being contained in
the ground model. Indeed each bounded truth set has a canonical code
by ordinals which is itself in the extension's HOD. Conversely any
HOD set has an ordinal-definable code by ordinals, and one sufficiently
high rank computes that definition correctly by reflection. The proof
header spells out this coding step and the interpretation, including
the stronger containment in ground HOD when P ∈ HOD.
-/

namespace OMA.S_mo_219101

open Set Function Order
open scoped Classical

noncomputable section

abbrev O := Ordinal.{0}

inductive Name (B : Type) : Type 1 where
  | node (I : Type) (child : I → Name B) (weight : I → B)

inductive Formula where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (f : Formula)
  | conj (f g : Formula)
  | ex (f : Formula)

structure Test where
  level : O
  formula : Formula
  params : List level.ToType

abbrev Below (θ : O) := {t : Test // t.level < θ}

variable {B : Type} [CompleteBooleanAlgebra B]

def height : Name B → O
  | .node _ f _ => ⨆ i, succ (height (f i))

def eqVal : Name B → Name B → B
  | .node _ f p, .node _ g q =>
    (⨅ i, (p i)ᶜ ⊔ ⨆ j, q j ⊓ eqVal (f i) (g j)) ⊓
    (⨅ j, (q j)ᶜ ⊔ ⨆ i, p i ⊓ eqVal (f i) (g j))

def memVal (x : Name B) : Name B → B
  | .node _ g q => ⨆ j, q j ⊓ eqVal x (g j)

def numeral (B : Type) [CompleteBooleanAlgebra B] : O → Name B :=
  wellFounded_lt.fix (C := fun _ : O => Name B) (fun α rec =>
    Name.node α.ToType (fun i => rec _ (Ordinal.typein_lt_self i)) (fun _ => ⊤))

def lookup (v : List (Name B)) (i : ℕ) : Name B := v[i]?.getD (numeral B 0)

def value (α : O) : Formula → List (Name B) → B
  | .eq i j, v => eqVal (lookup v i) (lookup v j)
  | .mem i j, v => memVal (lookup v i) (lookup v j)
  | .neg f, v => (value α f v)ᶜ
  | .conj f g, v => value α f v ⊓ value α g v
  | .ex f, v => ⨆ x : {x : Name B // height x < α}, value α f (x.val :: v)

def truth (B : Type) [CompleteBooleanAlgebra B] (t : Test) : B :=
  value t.level t.formula
    (t.params.map fun i => numeral B (Ordinal.typein (· < ·) i))

def oldAt (B : Type) [CompleteBooleanAlgebra B] (θ : O) : B :=
  ⨆ s : Set (Below θ), ⨅ t : Below θ, if t ∈ s then truth B t.val else (truth B t.val)ᶜ

def hodInGround (B : Type) [CompleteBooleanAlgebra B] : B := ⨅ θ : O, oldAt B θ

def generated (B : Type) [CompleteBooleanAlgebra B] : Set B :=
  {b | ∀ C : Set B, (∀ t, truth B t ∈ C) → (∀ x ∈ C, xᶜ ∈ C) →
    (∀ A : Set B, A ⊆ C → sSup A ∈ C) → b ∈ C}

def atom (b : B) :=
  b ∈ generated B ∧ b ≠ ⊥ ∧ ∀ c ∈ generated B, c ≤ b → c ≠ ⊥ → c = b

def atomic (B : Type) [CompleteBooleanAlgebra B] :=
  ∀ c ∈ generated B, c ≠ ⊥ → ∃ b ≤ c, atom b

def decidesAll (p : B) := ∀ t, p ≤ truth B t ∨ p ≤ (truth B t)ᶜ

theorem main : ∀ (B : Type) [CompleteBooleanAlgebra B],
    hodInGround B = sSup {b : B | atom b} ∧
    (hodInGround B = ⊤ ↔ atomic B) ∧
    (∀ p : B, p ≤ hodInGround B ↔
      ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ decidesAll r) ∧
    (∀ (e : B ≃o B) (b : B), b ∈ generated B → e b = b) ∧
    ((∀ p q : B, p ≠ ⊥ → q ≠ ⊥ → ∃ e : B ≃o B, e p ⊓ q ≠ ⊥) →
      hodInGround B = ⊤) ∧
    ∃ θ : O, ∀ η ≥ θ, oldAt B η = hodInGround B ∧
      ∀ p : B, decidesAll p ↔
        ∀ t : Below η, p ≤ truth B t.val ∨ p ≤ (truth B t.val)ᶜ := by
  sorry

end

end OMA.S_mo_219101
