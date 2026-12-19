import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Master conditions and pullback genericity

Source: https://mathoverflow.net/questions/491631

The order is oriented with stronger conditions below weaker ones. The two
families of dense sets represent the dense sets in the two ground models.
The claim in Cummings, *Iterated Forcing and Elementary Embeddings*, immediately
after Definition 12.1 fails for the collapse by finite partial functions
from the natural numbers to a moved cardinal. If the embedding has critical
point `κ`, its map on this collapse fixes the natural numbers and includes
`κ` into `j(κ)`. The singleton assigning `κ` at coordinate zero prevents the
pullback from meeting the dense set of conditions deciding that coordinate.

A sufficient repair uses predensity below every extension of the candidate
master condition, with the associated dense tests available in the target
model. Cohen forcing on `κ × ℕ` gives a positive application. Its image in
the forcing on `j(κ) × ℕ` has empty support on the new coordinates. Splitting
by old and new coordinates gives the product used below. The first-coordinate
projection gives a generic pullback, although finite conditions cannot be
strong masters. For an ultrapower of the universe by a normal measure, the
target is an inner model, and any source dense set `D` is recovered in it as
`j(D) ∩ Add(ω, κ)`: the source forcing is definable from `κ` and each of its
finite conditions is fixed. The pullback therefore supplies the hypothesis
of the lifting criterion. The last clause proves the passage from the
forcing truth lemma and elementarity on forcing statements to the lift on
evaluated names, as in Cummings, Proposition 9.1.
-/

namespace OMA.S_mo_491631

def Compatible {P : Type*} [Preorder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

def Dense {P : Type*} [Preorder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ r ∈ D, r ≤ p

def Generic {P : Type*} [Preorder P] (Γ : Set (Set P)) (G : Set P) : Prop :=
  G.Nonempty ∧
  (∀ ⦃p q⦄, p ∈ G → p ≤ q → q ∈ G) ∧
  (∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧
  (∀ D ∈ Γ, (D ∩ G).Nonempty)

def WeakMaster {P Q : Type*} [Preorder Q]
    (j : P → Q) (Γ : Set (Set P)) (q : Q) : Prop :=
  ∀ D ∈ Γ, ∃ p ∈ D, Compatible q (j p)

def StrongMaster {P Q : Type*} [Preorder Q]
    (j : P → Q) (Γ : Set (Set P)) (q : Q) : Prop :=
  ∀ D ∈ Γ, ∃ p ∈ D, q ≤ j p

def HereditaryMaster {P Q : Type*} [Preorder Q]
    (j : P → Q) (Γ : Set (Set P)) (q : Q) : Prop :=
  ∀ r ≤ q, WeakMaster j Γ r

def DirectednessTest {P : Type*} [Preorder P] (a b : P) : Set P :=
  {p | ¬ Compatible p a ∨ ¬ Compatible p b ∨ (p ≤ a ∧ p ≤ b)}

def TransferTest {P Q : Type*} [Preorder Q]
    (j : P → Q) (q : Q) (D : Set P) : Set Q :=
  {r | ¬ Compatible r q ∨ ∃ p ∈ D, r ≤ j p}

structure Condition (I V : Type) where
  value : I → Option V
  finite : {i | value i ≠ none}.Finite

instance {I V : Type} : Preorder (Condition I V) where
  le p q := ∀ i v, q.value i = some v → p.value i = some v
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ i v h := h₁ i v (h₂ i v h)

def empty {I V : Type} : Condition I V :=
  ⟨fun _ ↦ none, by simp⟩

def includeValues {I A B : Type} (ι : A ↪ B) (p : Condition I A) : Condition I B where
  value i := (p.value i).map ι
  finite := p.finite.subset (by
    intro i hi hp
    exact hi (by simp [hp]))

def Decides {I V : Type} (i : I) : Set (Condition I V) :=
  {p | p.value i ≠ none}

def cohenMap {I J : Type} (p : Condition I Bool) :
    Condition I Bool × Condition J Bool :=
  (p, empty)

def CollapseClaim : Prop :=
  ∀ {A B : Type} [Infinite A] (ι : A ↪ B) (b : B),
    (∀ a, ι a ≠ b) →
    ∀ Γ : Set (Set (Condition ℕ A)),
      (∀ D ∈ Γ, Dense D) → Decides 0 ∈ Γ →
      ∃ t : Condition ℕ B,
        t.value 0 = some b ∧ t ≤ empty ∧
        WeakMaster (includeValues ι) Γ empty ∧
        ¬ WeakMaster (includeValues ι) Γ t ∧
        (∀ Δ H, Generic Δ H → t ∈ H →
          ¬ Generic Γ ((includeValues ι) ⁻¹' H) ∧
          ¬ ∃ G, Generic Γ G ∧ Set.MapsTo (includeValues ι) G H) ∧
        (∀ E : ℕ → Set (Condition ℕ B), (∀ n, Dense (E n)) →
          ∃ H, Generic (Set.range E) H ∧ t ∈ H)

def RepairedClaim : Prop :=
  ∀ {P Q : Type} [Preorder P] [Preorder Q] [Nonempty P] (j : P → Q)
    (Γ : Set (Set P)) (Δ : Set (Set Q)) (q : Q) (H : Set Q),
    Monotone j →
    (∀ a b, Compatible (j a) (j b) → Compatible a b) →
    (∀ a b, DirectednessTest a b ∈ Γ) →
    HereditaryMaster j Γ q →
    (∀ D ∈ Γ, TransferTest j q D ∈ Δ) →
    Generic Δ H → q ∈ H →
    (∀ D ∈ Γ, Dense (TransferTest j q D)) ∧ Generic Γ (j ⁻¹' H)

def CohenClaim : Prop :=
  ∀ {I J : Type} [Infinite I] [Nonempty J]
    (Γ : Set (Set (Condition I Bool)))
    (Δ : Set (Set (Condition I Bool × Condition J Bool))),
    (∀ D ∈ Γ, Dense D) →
    (∀ i, Decides i ∈ Γ) →
    (∀ D ∈ Γ, Prod.fst ⁻¹' D ∈ Δ) →
    (∀ q, HereditaryMaster (cohenMap (J := J)) Γ q ∧
      ¬ StrongMaster (cohenMap (J := J)) Γ q) ∧
    (∀ H, Generic Δ H →
      Generic Γ (cohenMap (J := J) ⁻¹' H) ∧
      Set.MapsTo (cohenMap (J := J)) (cohenMap (J := J) ⁻¹' H) H)

structure ForcingInterpretation (P Name Extension : Type) (Formula : ℕ → Type) where
  eval : Name → Extension
  onto : Function.Surjective eval
  forces : (n : ℕ) → Formula n → (Fin n → Name) → P → Prop
  holds : (n : ℕ) → Formula n → (Fin n → Extension) → Prop

def TruthLemma {P Name Extension : Type} {Formula : ℕ → Type}
    (M : ForcingInterpretation P Name Extension Formula) (G : Set P) : Prop :=
  ∀ n φ v, M.holds n φ (M.eval ∘ v) ↔ ∃ p ∈ G, M.forces n φ v p

def LiftingClaim : Prop :=
  ∀ {P Q NameM NameN Mext Next : Type} {Formula : ℕ → Type}
    (M : ForcingInterpretation P NameM Mext Formula)
    (N : ForcingInterpretation Q NameN Next Formula)
    (j : P → Q) (jName : NameM → NameN) (G : Set P) (H : Set Q)
    (eqFormula : Formula 2) (negFormula : ∀ n, Formula n → Formula n)
    (genericM : NameM) (genericN : NameN),
    (∀ v, M.holds 2 eqFormula v ↔ v 0 = v 1) →
    (∀ v, N.holds 2 eqFormula v ↔ v 0 = v 1) →
    (∀ n φ v, M.holds n (negFormula n φ) v ↔ ¬ M.holds n φ v) →
    (∀ n φ v, N.holds n (negFormula n φ) v ↔ ¬ N.holds n φ v) →
    TruthLemma M G → TruthLemma N H →
    (∀ n φ v p, M.forces n φ v p ↔ N.forces n φ (jName ∘ v) (j p)) →
    Set.MapsTo j G H → jName genericM = genericN →
    ∃ k : Mext → Next,
      (∀ σ, k (M.eval σ) = N.eval (jName σ)) ∧
      k (M.eval genericM) = N.eval genericN ∧
      (∀ n φ v, M.holds n φ v ↔ N.holds n φ (k ∘ v))

theorem main : CollapseClaim ∧ RepairedClaim ∧ CohenClaim ∧ LiftingClaim := by sorry

end OMA.S_mo_491631
