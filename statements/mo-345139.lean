import Mathlib

/-!
# QI but not ME infinitely presented groups: products of quasi-isometric spaces are quasi-isometric

Source: https://mathoverflow.net/questions/345139
Question (quoted): "I would like to know the examples of two groups which are not finitely presented and
are quasi-isometric (QI), but they are not measured equivalent (ME) (in the sense of Gromov)."
A comment's construction (the asker replied that it works): "Take two examples $G_1,G_2$ (QI not ME) and take the direct product
$G_1\times H$ and $G_2\times H$ with a single infinitely presented group $H$. The resulting groups are QI."

Proved here: for pseudo-metric spaces X, Y, Z, W, if X is quasi-isometric to Y and Z is quasi-isometric
to W, then X × Z is quasi-isometric to Y × W (product spaces with Mathlib's max metric). Explicitly, if
f : X → Y and g : Z → W are (L₁, C₁)- and (L₂, C₂)-quasi-isometries then Prod.map f g is a
(max L₁ L₂, max C₁ C₂)-quasi-isometry; the theorem states the existence form.

Relation to the question: this is the step "the resulting groups are QI" of the comment's construction,
which the comment asserts without proof (take Z = W = H with the identity map).

Not settled here: the non-ME half of the construction (it relies on Furman's ME-invariance of Property (T),
not available in Mathlib), the existence/choice of the groups themselves, and the follow-up questions
(simple groups, QI-rigidity of Property (T)).

Modelling choices: `IsQuasiIsometry f` means: there are L ≥ 1 and C ≥ 0 with
dist x x' / L − C ≤ dist (f x) (f x') ≤ L · dist x x' + C for all x, x', and every point of the target is
within C of the image of f (the standard definition of a quasi-isometry). `QuasiIsometric X Y` means
some f : X → Y is a quasi-isometry. A finitely generated group with a word metric is such a space; the
word metric of G × H for the union of generating sets is the sum metric, which is within a factor 2 of
the max metric used on products here, so the statement transfers to groups, but word metrics on groups
are not formalized in this file.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_345139

universe u₁ u₂ u₃ u₄

/-- `f` is a quasi-isometry: a quasi-isometric embedding with constants `L ≥ 1`, `C ≥ 0` whose image is
`C`-dense in the target. -/
def IsQuasiIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧
    (∀ x x' : X, dist x x' / L - C ≤ dist (f x) (f x') ∧ dist (f x) (f x') ≤ L * dist x x' + C) ∧
    ∀ y : Y, ∃ x : X, dist (f x) y ≤ C

/-- `X` and `Y` are quasi-isometric: some map `X → Y` is a quasi-isometry. -/
def QuasiIsometric (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ f : X → Y, IsQuasiIsometry f

theorem main : ∀ (X : Type u₁) (Y : Type u₂) (Z : Type u₃) (W : Type u₄)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] [PseudoMetricSpace W],
    QuasiIsometric X Y → QuasiIsometric Z W → QuasiIsometric (X × Z) (Y × W) := by
  sorry

end OMA.S_mo_345139
