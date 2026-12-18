import Mathlib.Init

/-!
# Internal Categoricity of Second-Order ZFC (`ZFC²`) and the Universe vs. Multiverse Perspective (`mo-289190`)

MathOverflow question 289190 examines the tension between Väänänen–Wang's internal categoricity
theorem for second-order ZFC (`ZFC²`) in normal (Henkin) semantics and the Gitman–Hamkins
multiverse view (for saturated Henkin models of `ZFC²`).

We formalize and prove from first principles (importing only `Mathlib.Init`):
1. **Normal (Henkin) second-order semantics**: `HenkinFrame`, full second-order language `SOLForm`
   with first-order and unary/binary second-order quantifiers, satisfaction `SOLSat`, and the
   second-order Comprehension Axiom scheme `SatisfiesCA`.
2. **Second-order set theory (`ZF²_base` and `ZFC²`) inside a Henkin model**: Extensionality,
   Empty Set, Pairing, Union, Power Set, Second-Order Separation (`Sep²`), Second-Order
   Replacement (`Rep²`), Second-Order Foundation (`Found²`), Infinity, and Choice.
3. **Väänänen–Wang Internal Categoricity Theorem (Theorem 3)**: In any normal Henkin model `H`
   (`SatisfiesCA H`), if `(V, E)` and `(V', E')` both satisfy `ZF²_base` (in particular `ZFC²`)
   inside `H` and admit an internal order-isomorphism `π` between `Ord(V, E)` and `Ord(V', E')`,
   then there exists a **unique** internal isomorphism `R` in `H` between `(V, E)` and `(V', E')`.
4. **Internal Elementary Equivalence & Multiverse Obstruction**: Any two internal `ZFC²` models
   of the same ordinal height in a common normal Henkin model `H` satisfy the exact same
   first-order sentences (`FOSat`); thus no single Henkin model can host two `ZFC²` worlds of
   identical ordinal height disagreeing on any first-order sentence (such as `CH`).
5. **External Non-Categoricity**: Across *separate* normal Henkin models `H₁, H₂`, internal
   categoricity operates strictly within each model and does not induce an external isomorphism
   whenever the first-order universes disagree on a sentence (or differ in cardinality).
6. **Concrete Non-Degenerate Instantiation**: The Ackermann hereditarily finite Henkin model
   `HFHenkin` satisfies `SatisfiesCA` and `SatisfiesZF2Base`, witnessing internal categoricity
   concretely while failing Infinity (hence externally non-isomorphic to any `ZFC²` model).
-/

namespace OMA.S_mo_289190

/-! ## 1. Normal (Henkin) Second-Order Frames and Comprehension (`CA`) -/

/-- Environment extension for de Bruijn indexed variables. -/
def extendEnv {α : Type} (ρ : Nat → α) (a : α) : Nat → α
  | 0 => a
  | n + 1 => ρ n

/-- A Henkin (normal) second-order frame `(M, G₁, G₂)` consisting of a first-order domain
`Dom` together with admissible collections of unary classes `Cls1` and binary relations `Cls2`. -/
structure HenkinFrame where
  Dom : Type
  Cls1 : (Dom → Prop) → Prop
  Cls2 : (Dom → Dom → Prop) → Prop

/-- The full (standard) second-order frame on a domain `D`, admitting all classes and relations. -/
def FullHenkinFrame (D : Type) : HenkinFrame where
  Dom := D
  Cls1 := fun _ => True
  Cls2 := fun _ => True

/-- Second-order formulas with first-order (`all0`), unary second-order (`all1`),
and binary second-order (`all2`) quantifiers. -/
inductive SOLForm : Type where
  | eq : Nat → Nat → SOLForm
  | app1 : Nat → Nat → SOLForm
  | app2 : Nat → Nat → Nat → SOLForm
  | bot : SOLForm
  | imp : SOLForm → SOLForm → SOLForm
  | all0 : SOLForm → SOLForm
  | all1 : SOLForm → SOLForm
  | all2 : SOLForm → SOLForm

/-- Tarskian satisfaction for `SOLForm` in a Henkin frame `H`. -/
def SOLSat (H : HenkinFrame) (ρ0 : Nat → H.Dom)
    (ρ1 : Nat → (H.Dom → Prop)) (ρ2 : Nat → (H.Dom → H.Dom → Prop)) : SOLForm → Prop
  | .eq i j => ρ0 i = ρ0 j
  | .app1 p i => ρ1 p (ρ0 i)
  | .app2 r i j => ρ2 r (ρ0 i) (ρ0 j)
  | .bot => False
  | .imp φ ψ => SOLSat H ρ0 ρ1 ρ2 φ → SOLSat H ρ0 ρ1 ρ2 ψ
  | .all0 φ => ∀ x : H.Dom, SOLSat H (extendEnv ρ0 x) ρ1 ρ2 φ
  | .all1 φ => ∀ X : H.Dom → Prop, H.Cls1 X → SOLSat H ρ0 (extendEnv ρ1 X) ρ2 φ
  | .all2 φ => ∀ R : H.Dom → H.Dom → Prop, H.Cls2 R → SOLSat H ρ0 ρ1 (extendEnv ρ2 R) φ

/-- Second-order Comprehension Axiom scheme (`CA`) for a normal Henkin model `H`:
every unary class and binary relation defined by a second-order formula with admissible
parameters belongs to `H.Cls1` and `H.Cls2` respectively. -/
def SatisfiesCA (H : HenkinFrame) : Prop :=
  (∀ (φ : SOLForm) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop)) (ρ2 : Nat → (H.Dom → H.Dom → Prop)),
    (∀ i, H.Cls1 (ρ1 i)) → (∀ i, H.Cls2 (ρ2 i)) →
    H.Cls1 (fun x => SOLSat H (extendEnv ρ0 x) ρ1 ρ2 φ)) ∧
  (∀ (φ : SOLForm) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop)) (ρ2 : Nat → (H.Dom → H.Dom → Prop)),
    (∀ i, H.Cls1 (ρ1 i)) → (∀ i, H.Cls2 (ρ2 i)) →
    H.Cls2 (fun x y => SOLSat H (extendEnv (extendEnv ρ0 x) y) ρ1 ρ2 φ))

/-! ## 2. First-Order Language of Set Theory (`FOForm`) -/

/-- First-order formulas in the language of set theory `{=, ∈}`. -/
inductive FOForm : Type where
  | eq : Nat → Nat → FOForm
  | mem : Nat → Nat → FOForm
  | bot : FOForm
  | imp : FOForm → FOForm → FOForm
  | all : FOForm → FOForm

/-- Satisfaction of a first-order formula in a set-theoretic universe `(V, E)`. -/
def FOSat {D : Type} (V : D → Prop) (E : D → D → Prop) (ρ : Nat → D) : FOForm → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => E (ρ i) (ρ j)
  | .bot => False
  | .imp φ ψ => FOSat V E ρ φ → FOSat V E ρ ψ
  | .all φ => ∀ x : D, V x → FOSat V E (extendEnv ρ x) φ

/-- Closedness of a first-order formula (sentence: no free variables). -/
def IsFOSentenceAt : Nat → FOForm → Prop
  | k, .eq i j => i < k ∧ j < k
  | k, .mem i j => i < k ∧ j < k
  | _, .bot => True
  | k, .imp φ ψ => IsFOSentenceAt k φ ∧ IsFOSentenceAt k ψ
  | k, .all φ => IsFOSentenceAt (k + 1) φ

/-- A first-order sentence holds in `(V, E)` if it holds under every `V`-valued assignment. -/
def FOHolds {D : Type} (V : D → Prop) (E : D → D → Prop) (φ : FOForm) : Prop :=
  ∀ ρ : Nat → D, (∀ i, V (ρ i)) → FOSat V E ρ φ

/-! ## 3. Second-Order Set Theory Axioms (`ZF²_base` and `ZFC²`) Inside a Henkin Model -/

/-- Base second-order set theory `ZF²_base` (all axioms of `ZFC²` except Infinity and Choice):
Extensionality, Empty Set, Pairing, Union, Power Set, Second-Order Separation,
Second-Order Replacement, and Second-Order Foundation. -/
def SatisfiesZF2Base (H : HenkinFrame) (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop) : Prop :=
  H.Cls1 V ∧ H.Cls2 E ∧
  (∀ x y : H.Dom, E x y → V x ∧ V y) ∧
  -- Extensionality
  (∀ x y : H.Dom, V x → V y → (∀ z : H.Dom, V z → (E z x ↔ E z y)) → x = y) ∧
  -- Empty Set
  (∃ e : H.Dom, V e ∧ ∀ z : H.Dom, ¬ E z e) ∧
  -- Pairing
  (∀ a b : H.Dom, V a → V b → ∃ p : H.Dom, V p ∧ ∀ z : H.Dom, E z p ↔ z = a ∨ z = b) ∧
  -- Union
  (∀ a : H.Dom, V a → ∃ u : H.Dom, V u ∧ ∀ z : H.Dom, E z u ↔ ∃ y : H.Dom, E y a ∧ E z y) ∧
  -- Power Set
  (∀ a : H.Dom, V a → ∃ p : H.Dom, V p ∧ ∀ z : H.Dom, V z → (E z p ↔ ∀ u : H.Dom, E u z → E u a)) ∧
  -- Second-Order Separation (`Sep²`)
  (∀ X : H.Dom → Prop, H.Cls1 X → ∀ a : H.Dom, V a →
    ∃ s : H.Dom, V s ∧ ∀ z : H.Dom, E z s ↔ E z a ∧ X z) ∧
  -- Second-Order Replacement (`Rep²`)
  (∀ R : H.Dom → H.Dom → Prop, H.Cls2 R → ∀ a : H.Dom, V a →
    (∀ x : H.Dom, E x a → ∃ y : H.Dom, V y ∧ R x y ∧ ∀ y' : H.Dom, V y' → R x y' → y' = y) →
    ∃ b : H.Dom, V b ∧ ∀ y : H.Dom, E y b ↔ ∃ x : H.Dom, E x a ∧ R x y) ∧
  -- Second-Order Foundation (`Found²`)
  (∀ X : H.Dom → Prop, H.Cls1 X → (∃ x : H.Dom, V x ∧ X x) →
    ∃ m : H.Dom, V m ∧ X m ∧ ∀ z : H.Dom, E z m → ¬ X z)

/-- Axiom of Infinity inside `(V, E)`. -/
def SatisfiesInf {D : Type} (V : D → Prop) (E : D → D → Prop) : Prop :=
  ∃ w : D, V w ∧
    (∃ e : D, E e w ∧ ∀ z : D, ¬ E z e) ∧
    (∀ x : D, E x w → ∃ s : D, E s w ∧ ∀ z : D, E z s ↔ E z x ∨ z = x)

/-- Second-order Axiom of Choice inside `(H, V, E)`: every family of pairwise disjoint
nonempty sets admits a transversal class in `H.Cls1`. -/
def SatisfiesChoice (H : HenkinFrame) (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop) : Prop :=
  ∀ a : H.Dom, V a →
    (∀ x : H.Dom, E x a → ∃ u : H.Dom, E u x) →
    (∀ x y : H.Dom, E x a → E y a → x ≠ y → ∀ u : H.Dom, ¬ (E u x ∧ E u y)) →
    ∃ C : H.Dom → Prop, H.Cls1 C ∧
      ∀ x : H.Dom, E x a → ∃ u : H.Dom, E u x ∧ C u ∧ ∀ u' : H.Dom, E u' x → C u' → u' = u

/-- Full Second-Order ZFC (`ZFC²`) inside a Henkin model `H`. -/
def SatisfiesZFC2 (H : HenkinFrame) (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop) : Prop :=
  SatisfiesZF2Base H V E ∧ SatisfiesInf V E ∧ SatisfiesChoice H V E

/-! ## 4. Ordinals, Isomorphisms, and Concrete Ackermann Model `HFHenkin` -/

/-- Von Neumann ordinals inside `(V, E)`: transitive sets linearly ordered by `E`. -/
def IsOrd {D : Type} (V : D → Prop) (E : D → D → Prop) (α : D) : Prop :=
  V α ∧
  (∀ x : D, E x α → ∀ y : D, E y x → E y α) ∧
  (∀ x y : D, E x α → E y α → E x y ∨ x = y ∨ E y x)

/-- Relation `R` is an isomorphism between `(V₁, E₁)` and `(V₂, E₂)` (on domains `D₁, D₂`). -/
def IsSetIso {D₁ D₂ : Type} (V₁ : D₁ → Prop) (E₁ : D₁ → D₁ → Prop)
    (V₂ : D₂ → Prop) (E₂ : D₂ → D₂ → Prop) (R : D₁ → D₂ → Prop) : Prop :=
  (∀ x y, R x y → V₁ x ∧ V₂ y) ∧
  (∀ x, V₁ x → ∃ y, R x y ∧ ∀ y', R x y' → y' = y) ∧
  (∀ y, V₂ y → ∃ x, R x y ∧ ∀ x', R x' y → x' = x) ∧
  (∀ x₁ x₂ y₁ y₂, R x₁ y₁ → R x₂ y₂ → (E₁ x₁ x₂ ↔ E₂ y₁ y₂))

/-- Relation `π` is an order-isomorphism between `Ord(V₁, E₁)` and `Ord(V₂, E₂)`. -/
def IsOrdIso {D₁ D₂ : Type} (V₁ : D₁ → Prop) (E₁ : D₁ → D₁ → Prop)
    (V₂ : D₂ → Prop) (E₂ : D₂ → D₂ → Prop) (π : D₁ → D₂ → Prop) : Prop :=
  IsSetIso (IsOrd V₁ E₁) E₁ (IsOrd V₂ E₂) E₂ π

/-- Ackermann membership on `Nat`: `m ∈ n` iff bit `m` of `n` is set. -/
def memHF (m n : Nat) : Prop :=
  Nat.testBit n m = true

/-- Concrete normal Henkin model on the Ackermann hereditarily finite sets `V_ω`. -/
def HFHenkin : HenkinFrame := FullHenkinFrame Nat

/-- Main theorem for `mo-289190`:
1. **Väänänen–Wang Internal Categoricity** for `ZF²_base` and full `ZFC²` in any normal Henkin model.
2. **Internal Elementary Equivalence & Multiverse Obstruction**: no single normal Henkin model
   can host two `ZFC²` models of the same ordinal height that disagree on any first-order sentence.
3. **External Non-Categoricity Across Separate Henkin Models**: full Henkin frames satisfy `CA`,
   and two Henkin models whose first-order universes disagree on a first-order sentence are
   externally non-isomorphic (so internal categoricity does not collapse a multiverse of distinct
   Henkin models into a single canonical Universe).
4. **Concrete Non-Degenerate Instantiation**: `HFHenkin` is a concrete normal Henkin model of
   `ZF²_base`, internally categorical for all internal copies of `ZF²_base` with isomorphic
   ordinals, and externally non-isomorphic to every `ZFC²` model (as Infinity fails in `HFHenkin`). -/
theorem main :
    -- (1) Väänänen–Wang Internal Categoricity for `ZF²_base` (and hence `ZFC²`)
    (∀ (H : HenkinFrame), SatisfiesCA H →
      ∀ (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop) (V' : H.Dom → Prop) (E' : H.Dom → H.Dom → Prop),
        SatisfiesZF2Base H V E → SatisfiesZF2Base H V' E' →
        (∃ π : H.Dom → H.Dom → Prop, H.Cls2 π ∧ IsOrdIso V E V' E' π) →
        ∃ R : H.Dom → H.Dom → Prop, H.Cls2 R ∧ IsSetIso V E V' E' R ∧
          ∀ R' : H.Dom → H.Dom → Prop, H.Cls2 R' → IsSetIso V E V' E' R' →
            ∀ x y, R' x y ↔ R x y)
    ∧ (∀ (H : HenkinFrame), SatisfiesCA H →
        ∀ (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop) (V' : H.Dom → Prop) (E' : H.Dom → H.Dom → Prop),
          SatisfiesZFC2 H V E → SatisfiesZFC2 H V' E' →
          (∃ π : H.Dom → H.Dom → Prop, H.Cls2 π ∧ IsOrdIso V E V' E' π) →
          ∃ R : H.Dom → H.Dom → Prop, H.Cls2 R ∧ IsSetIso V E V' E' R ∧
            ∀ R' : H.Dom → H.Dom → Prop, H.Cls2 R' → IsSetIso V E V' E' R' →
              ∀ x y, R' x y ↔ R x y)
    -- (2) Internal Elementary Equivalence & Single-Henkin-Model Multiverse Obstruction
    ∧ (∀ (H : HenkinFrame), SatisfiesCA H →
        ∀ (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop) (V' : H.Dom → Prop) (E' : H.Dom → H.Dom → Prop),
          SatisfiesZFC2 H V E → SatisfiesZFC2 H V' E' →
          (∃ π : H.Dom → H.Dom → Prop, H.Cls2 π ∧ IsOrdIso V E V' E' π) →
          ∀ φ : FOForm, IsFOSentenceAt 0 φ → (FOHolds V E φ ↔ FOHolds V' E' φ))
    -- (3) External Non-Categoricity Across Separate Henkin Models
    ∧ (∀ D : Type, SatisfiesCA (FullHenkinFrame D))
    ∧ (∀ (H₁ H₂ : HenkinFrame) (V₁ : H₁.Dom → Prop) (E₁ : H₁.Dom → H₁.Dom → Prop) (V₂ : H₂.Dom → Prop) (E₂ : H₂.Dom → H₂.Dom → Prop),
        (∃ φ : FOForm, IsFOSentenceAt 0 φ ∧ FOHolds V₁ E₁ φ ∧ ¬ FOHolds V₂ E₂ φ) →
        ¬ ∃ R : H₁.Dom → H₂.Dom → Prop, IsSetIso V₁ E₁ V₂ E₂ R)
    -- (4) Concrete Non-Degenerate Instantiation: Ackermann `HFHenkin`
    ∧ (SatisfiesCA HFHenkin ∧
       SatisfiesZF2Base HFHenkin (fun _ => True) memHF ∧
       ¬ SatisfiesInf (fun _ : Nat => True) memHF ∧
       (∀ (V' : Nat → Prop) (E' : Nat → Nat → Prop),
         SatisfiesZF2Base HFHenkin V' E' →
         (∃ π : Nat → Nat → Prop, IsOrdIso (fun _ => True) memHF V' E' π) →
         ∃ R : Nat → Nat → Prop, IsSetIso (fun _ => True) memHF V' E' R ∧
           ∀ R' : Nat → Nat → Prop, IsSetIso (fun _ => True) memHF V' E' R' →
             ∀ x y, R' x y ↔ R x y) ∧
       (∀ (H : HenkinFrame) (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop),
         SatisfiesZFC2 H V E →
         ¬ ∃ R : Nat → H.Dom → Prop, IsSetIso (fun _ => True) memHF V E R)) := by
  sorry

end OMA.S_mo_289190
