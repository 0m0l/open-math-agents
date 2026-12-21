import Mathlib

/-!
# A nodal counterexample to restriction equivalence (MathOverflow 500513)

Use the constructible-sheaf question. Write ν(t)=(t(t-1),t²(t-1)).
Its image N is the affine nodal cubic, obtained by gluing 0 to 1 on the
normalizing line. Take X=N × A¹ with additive translation on the last
coordinate. The orbit section is the graph (ν(t),t), t ≠ 1, hence locally
closed. Its Zariski closed subsets are finite or the whole section.
Their saturations are finite unions of vertical lines or all of X.

For the product translation action equivariant sheaves are pulled up from
N. Consider rank-one complex local systems on N glued by scalar ε = ±1.
On a saturated analytic open of the normalization their sections are
locally constant functions with g(1)=εg(0) whenever the node is present.
These local gluing rules define the sheaf, with pointwise linear operations.
Global sections distinguish the two systems. Inverse image along the orbit
section takes germs on the chosen branch: a section locally lifts to such
a g. We prove the pulled-back sheaves coincide on *every* open of the
section. Thus restriction does not even reflect isomorphism classes of
degree-zero constructible complexes. This concerns the natural restriction
functor, not abstract equivalences unrelated to the section.
-/

namespace OMA.S_mo_500513

open Topology

abbrev Y := {t : ℂ // t ≠ 1}

noncomputable def nu (t : ℂ) : ℂ × ℂ := (t * (t - 1), t * (t * (t - 1)))
abbrev Ambient := (ℂ × ℂ) × ℂ

noncomputable def graph (t : Y) : Ambient := (nu t, t)

noncomputable def shift (a : ℂ) (p : Ambient) : Ambient := (p.1, p.2 + a)

def saturation (Z : Set Y) : Set Ambient :=
  {p | ∃ t ∈ Z, ∃ a : ℂ, shift a (graph t) = p}

def sections (ε : ℂ) (U : Set ℂ) (g : ℂ → ℂ) : Prop :=
  (∀ t ∈ U, ∀ᶠ s in 𝓝 t, g s = g t) ∧ (0 ∈ U → g 1 = ε * g 0)

def along (ε : ℂ) (W : Set Y) (f : Y → ℂ) : Prop :=
  ∀ t ∈ W, ∃ U : Set ℂ, IsOpen U ∧ (0 ∈ U ↔ 1 ∈ U) ∧ (t : ℂ) ∈ U ∧
    ∃ g, sections ε U g ∧ ∀ᶠ s in 𝓝 t, f s = g s

theorem main :
    (∀ (p : Ambient) (a : ℂ), shift a p = p → a = 0) ∧
    (∀ p : Ambient, p.1 ∈ Set.range nu → ∃! t : Y, ∃ a, shift a (graph t) = p) ∧
    (∀ Z : Set Y, Z.Finite ∨ Z = Set.univ →
      (∃ T : Set (ℂ × ℂ), T.Finite ∧ saturation Z = {p | p.1 ∈ T}) ∨
      saturation Z = {p | p.1 ∈ Set.range nu}) ∧
    (∃ g, sections 1 Set.univ g ∧ g ≠ 0) ∧
    (∀ g, sections (-1) Set.univ g → g = 0) ∧
    (∀ W : Set Y, IsOpen W → ∀ f, along 1 W f ↔ along (-1) W f) := by
  sorry

end OMA.S_mo_500513
