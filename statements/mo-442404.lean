import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Algebra.Group.Basic

/-!
# MO 442404: countable companions of locally compact Polish groups

Primary source: S. Jackson, A. S. Kechris, A. Louveau, *Countable Borel equivalence
relations*, J. Math. Log. 2 (2002), DOI 10.1142/S0219061302000138
(https://doi.org/10.1142/S0219061302000138). The countable-companion problem is stated
immediately after Theorem 1.11.

Public source: MathOverflow question 442404, https://mathoverflow.net/questions/442404

Definition (primary source). Let `G` be a locally compact Polish group. A *countable
companion* of `G` is a countable group `H` with the following property: the orbit
equivalence relations `E_G^X` of Borel actions of `G` on standard Borel spaces `X`, and the
orbit equivalence relations `E_H^Y` of Borel actions of `H` on standard Borel spaces `Y`,
are the same up to Borel bireducibility.

Question: does every locally compact Polish group have a countable companion?
`main` states the affirmative answer. This file is a statement only, with no proof.

Formalization notes.
* Both inclusions, one `H`. `IsCountableCompanion G H` requires two things for the same `H`:
  every `E_G^X` is Borel bireducible with some `E_H^Y`, and every `E_H^Y` is Borel
  bireducible with some `E_G^X`. The MathOverflow paraphrase states only the first
  inclusion. That inclusion always holds for a free group on countably many generators
  (Kechris's essential-countability theorem plus Feldman–Moore). So the two-way definition
  from the primary source is the one formalized.
* Borel action of `Γ` on a standard Borel space `X`: a `MulAction Γ X` whose map
  `(g, x) ↦ g • x` is measurable for the product σ-algebra on `Γ × X`.
  - `G` carries its Borel σ-algebra (`BorelSpace G`). Since `G` is second countable, this
    product σ-algebra equals the Borel σ-algebra of `G × X`, for any Polish topology
    inducing the structure of `X`.
  - The countable group `H` is discrete and carries `⊤`, so joint measurability means that
    each `y ↦ h • y` is measurable.
* A Borel reduction is any measurable map `f` with `E x x' ↔ F (f x) (f x')`.
* `Countable` includes finite groups.
* `G` ranges over all universes, while `H` and all standard Borel spaces live in `Type`.
  Every standard Borel space has a Borel-isomorphic copy in `Type`, and every notion here
  is invariant under such transport, so this loses no generality.
-/

namespace OMA.S_mo_442404

/-- Borel reducibility `E ≤_B F`: some measurable `f : X → Y` satisfies
`E x x' ↔ F (f x) (f x')` for all `x x' : X`. -/
def BorelReducible {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x x' : X, (E x x' ↔ F (f x) (f x'))

/-- The orbit equivalence relation `E_Γ^X` of an action of `Γ` on `X`. -/
def OrbitRel (Γ : Type*) (X : Type) [SMul Γ X] (x x' : X) : Prop :=
  ∃ g : Γ, g • x = x'

/-- Every orbit equivalence relation of a Borel action of `Γ` on a standard Borel space is
Borel bireducible with the orbit equivalence relation of some Borel action of `Δ` on a
standard Borel space. A Borel action is a `MulAction` whose action map on the product is
measurable for the product σ-algebra (joint measurability). -/
def OrbitRelsRealizedBy (Γ Δ : Type*) [Group Γ] [Group Δ]
    [mΓ : MeasurableSpace Γ] [mΔ : MeasurableSpace Δ] : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X],
    Measurable (fun p : Γ × X => (p.1 • p.2 : X)) →
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (_ : MulAction Δ Y),
        Measurable (fun p : Δ × Y => (p.1 • p.2 : Y)) ∧
          BorelReducible (OrbitRel Γ X) (OrbitRel Δ Y) ∧
          BorelReducible (OrbitRel Δ Y) (OrbitRel Γ X)

/-- `H` is a *countable companion* of `G` (Jackson–Kechris–Louveau). This means `H` is
countable and, with `H` discrete (σ-algebra `⊤`), the Borel-bireducibility classes of orbit
equivalence relations of Borel `G`-actions and of Borel `H`-actions on standard Borel spaces
coincide. -/
def IsCountableCompanion (G : Type*) (H : Type) [Group G] [MeasurableSpace G] [Group H] :
    Prop :=
  Countable H ∧
    OrbitRelsRealizedBy G H (mΔ := ⊤) ∧ OrbitRelsRealizedBy H G (mΓ := ⊤)

/-- The Jackson–Kechris–Louveau countable-companion problem (MO 442404), affirmative form:
every locally compact Polish group, with its Borel σ-algebra, has a countable companion. -/
theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [PolishSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ∃ (H : Type) (_ : Group H), IsCountableCompanion G H := by
  sorry

end OMA.S_mo_442404
