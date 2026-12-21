import Mathlib

/-!
# Proof that any hyperbolic group has Rapid Decay property

Source: https://mathoverflow.net/questions/395845
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

The question asks for a proof of the classical theorem (de la Harpe, after Jolissaint):
every hyperbolic group in the sense of Gromov has the Rapid Decay property in the sense of
Jolissaint.

* Hyperbolic group (Gromov, Hyperbolic groups, 1987): a group `G` with a finite generating set `S`
  such that `G` with the word metric `d_S(x, y) = |x⁻¹ y|_S` is `δ`-hyperbolic for some `δ`, i.e.
  `(x | y)_w ≥ min ((x | z)_w, (y | z)_w) - δ` for all `x y z w`, where
  `(x | y)_w = (d(x, w) + d(y, w) - d(x, y)) / 2` is the Gromov product.
* Property RD (Jolissaint) with respect to a length function `L`: there are `C` and `s` with
  `‖λ(f)‖ ≤ C ‖f‖_{2,s}` for all `f ∈ ℂG`, where `λ(f)` is left convolution by `f` on `ℓ²(G)`
  and `‖f‖_{2,s} = (Σ_x |f(x)|² (1 + L(x))^(2s))^(1/2)`. Since the operator norm of `λ(f)` is the
  supremum of `‖f * ξ‖₂` over finitely supported `ξ` with `‖ξ‖₂ ≤ 1` (they are dense in `ℓ²(G)`),
  this is the inequality `‖f * ξ‖₂ ≤ C ‖f‖_{2,s} ‖ξ‖₂` for all `f, ξ ∈ ℂG`.
  The group algebra `ℂG` is `MonoidAlgebra ℂ G`, whose product is convolution.
* For a finitely generated group, RD means RD with respect to a word length; we prove it for the
  word length of every finite generating set.
-/

namespace OMA.S_mo_395845

universe u

/-- Word length of `g` with respect to a set `S` of generators: the least length of a list of
elements of `S ∪ S⁻¹` whose product is `g`. -/
noncomputable def wordLength {G : Type u} [Group G] (S : Set G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = g}

/-- The word metric `d_S(x, y) = |x⁻¹ y|_S` (the path metric of the Cayley graph on vertices). -/
noncomputable def wordDist {G : Type u} [Group G] (S : Set G) (x y : G) : ℝ :=
  (wordLength S (x⁻¹ * y) : ℝ)

/-- Gromov product `(x | y)_w = (d(x, w) + d(y, w) - d(x, y)) / 2` for the word metric. -/
noncomputable def gromovProduct {G : Type u} [Group G] (S : Set G) (w x y : G) : ℝ :=
  (wordDist S x w + wordDist S y w - wordDist S x y) / 2

/-- `G` is a hyperbolic group in the sense of Gromov: for some finite generating set `S` and some
`δ`, the word metric of `S` satisfies Gromov's four-point condition
`(x | y)_w ≥ min ((x | z)_w, (y | z)_w) - δ`. -/
def IsHyperbolicGroup (G : Type u) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℝ, ∀ x y z w : G,
    min (gromovProduct (S : Set G) w x z) (gromovProduct (S : Set G) w y z) - δ ≤
      gromovProduct (S : Set G) w x y

/-- The `ℓ²` norm of an element of the group algebra `ℂG`. -/
noncomputable def l2Norm {G : Type u} [Group G] (f : MonoidAlgebra ℂ G) : ℝ :=
  Real.sqrt (∑ x ∈ f.coeff.support, ‖f.coeff x‖ ^ 2)

/-- The weighted `ℓ²` norm `‖f‖_{2,s} = (Σ_x |f(x)|² (1 + L(x))^(2s))^(1/2)`. -/
noncomputable def sobolevNorm {G : Type u} [Group G] (L : G → ℝ) (s : ℝ)
    (f : MonoidAlgebra ℂ G) : ℝ :=
  Real.sqrt (∑ x ∈ f.coeff.support, ‖f.coeff x‖ ^ 2 * (1 + L x) ^ (2 * s))

/-- Jolissaint's property RD with respect to the length function `L`:
`‖λ(f)‖ ≤ C ‖f‖_{2,s}`, i.e. `‖f * ξ‖₂ ≤ C ‖f‖_{2,s} ‖ξ‖₂` for all `f, ξ ∈ ℂG`. -/
def HasRapidDecay (G : Type u) [Group G] (L : G → ℝ) : Prop :=
  ∃ C s : ℝ, ∀ f ξ : MonoidAlgebra ℂ G, l2Norm (f * ξ) ≤ C * sobolevNorm L s f * l2Norm ξ

/-- Every hyperbolic group has property RD (with respect to the word length of any finite
generating set). -/
theorem main : ∀ (G : Type u) [Group G], IsHyperbolicGroup G →
    ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
      HasRapidDecay G (fun g => (wordLength (S : Set G) g : ℝ)) := by
  sorry

end OMA.S_mo_395845
