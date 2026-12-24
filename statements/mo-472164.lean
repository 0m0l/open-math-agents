import Mathlib

/-!
# Are these contact structures on the open solid torus diffeomorphic?

Source: https://mathoverflow.net/questions/472164/are-these-contact-structures-on-the-open-solid-torus-diffeomorphic
Author: Matthew Kvalheim (CC BY-SA 4.0)

Question: Let `M = S¹ × ℝ²` and let `α₁, α₂` be a pair of smooth contact 1-forms on `M` such that
their restrictions `α₁|_{S¹ × {0}}`, `α₂|_{S¹ × {0}}` coincide and satisfy
`T(S¹ × {0}) ⊂ ker αᵢ`. Let `ξᵢ := ker αᵢ ⊂ TM` be the associated contact structures. Does there
necessarily exist a diffeomorphism `f : M → M` whose tangent map satisfies `Tf(ξ₁) = ξ₂`?

Conventions:
* `M = S¹ × ℝ²` is identified with `(ℝ / ℤ) × ℝ²` (diffeomorphic to `S¹ × ℝ²` by rescaling the
  circle factor by `2π`), so smooth 1-forms on `M` are smooth maps `α : E3 → Fin 3 → ℝ`
  (representing `α p 0 dx₀ + α p 1 dx₁ + α p 2 dx₂` on `E3 = EuclideanSpace ℝ (Fin 3)`) that are
  `1`-periodic in the `0`-th coordinate.
* The contact condition `α ∧ dα ≠ 0` everywhere is expressed via the exact coordinate formula for
  the `dx₀ ∧ dx₁ ∧ dx₂` coefficient of `α ∧ dα`, namely `α₀(∂₁α₂ - ∂₂α₁) + α₁(∂₂α₀ - ∂₀α₂) +
  α₂(∂₀α₁ - ∂₁α₀) ≠ 0` at every point `p ∈ E3`. This also forces `α p ≠ 0` everywhere.
* A diffeomorphism `f : M → M` lifts to a smooth diffeomorphism `F : E3 → E3` (with smooth inverse
  `G`) satisfying `F(p + e₀) = F(p) + k • e₀` and `G(p + e₀) = G(p) + m • e₀` for integers `k, m`
  (which automatically forces `k = m = ±1`, allowing both orientation-preserving and
  orientation-reversing maps on the `S¹` factor).
* Since both `α₁` and `α₂` are nowhere vanishing, `Tf(ker α₁) = ker α₂` is equivalent to
  `F^* α₂ = s • α₁` for a nowhere-vanishing scalar function `s : E3 → ℝ` (allowing either sign,
  so `f` need not preserve co-orientation).
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_472164

open scoped BigOperators ContDiff

/-- Coordinate space `ℝ³`, serving as the universal cover of `M = (ℝ / ℤ) × ℝ²`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Unit generator of the deck transformation along `S¹ = ℝ / ℤ`. -/
noncomputable def e0 : E3 := EuclideanSpace.single 0 1

/-- Point `(x, 0, 0)` on the lift of the core circle `S¹ × {0}`. -/
noncomputable def corePt (x : ℝ) : E3 := EuclideanSpace.single 0 x

/-- A 1-form `α p 0 dx₀ + α p 1 dx₁ + α p 2 dx₂` on `E3`. -/
abbrev Form1 := E3 → Fin 3 → ℝ

/-- Coordinate partial derivative `∂_j f(p)`. -/
noncomputable def pderiv (j : Fin 3) (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single j 1)

/-- Coefficient of `dx₀ ∧ dx₁ ∧ dx₂` in `α ∧ dα`. -/
noncomputable def contactVolume (α : Form1) (p : E3) : ℝ :=
  α p 0 * (pderiv 1 (fun q => α q 2) p - pderiv 2 (fun q => α q 1) p) +
  α p 1 * (pderiv 2 (fun q => α q 0) p - pderiv 0 (fun q => α q 2) p) +
  α p 2 * (pderiv 0 (fun q => α q 1) p - pderiv 1 (fun q => α q 0) p)

/-- Smooth 1-form on `M = (ℝ / ℤ) × ℝ²` that satisfies the contact condition `α ∧ dα ≠ 0`. -/
def IsContactForm (α : Form1) : Prop :=
  (∀ i : Fin 3, ContDiff ℝ ∞ (fun p : E3 => α p i)) ∧
  (∀ p : E3, ∀ i : Fin 3, α (p + e0) i = α p i) ∧
  (∀ p : E3, contactVolume α p ≠ 0)

/-- Evaluation of a 1-form `α` at `p` on a tangent vector `v`. -/
noncomputable def evalForm (α : Form1) (p v : E3) : ℝ :=
  ∑ i : Fin 3, α p i * v i

/-- `α₁` and `α₂` coincide as covectors along `S¹ × {0}` and vanish on `T(S¹ × {0})`. -/
def AgreeOnCore (α₁ α₂ : Form1) : Prop :=
  (∀ x : ℝ, ∀ i : Fin 3, α₁ (corePt x) i = α₂ (corePt x) i) ∧
  (∀ x : ℝ, α₁ (corePt x) 0 = 0)

/-- There exists a smooth diffeomorphism `f : M → M` with `Tf(ker α₁) = ker α₂`. -/
def AreContactomorphic (α₁ α₂ : Form1) : Prop :=
  ∃ (F G : E3 → E3) (k m : ℤ) (s : E3 → ℝ),
    ContDiff ℝ ∞ F ∧
    ContDiff ℝ ∞ G ∧
    (∀ p : E3, G (F p) = p) ∧
    (∀ p : E3, F (G p) = p) ∧
    (∀ p : E3, F (p + e0) = F p + (k : ℝ) • e0) ∧
    (∀ p : E3, G (p + e0) = G p + (m : ℝ) • e0) ∧
    (∀ p : E3, s p ≠ 0) ∧
    (∀ p v : E3, evalForm α₂ (F p) (fderiv ℝ F p v) = s p * evalForm α₁ p v)

theorem main :
    ∀ α₁ α₂ : Form1,
      IsContactForm α₁ →
      IsContactForm α₂ →
      AgreeOnCore α₁ α₂ →
      AreContactomorphic α₁ α₂ := by
  sorry

end OMA.S_mo_472164
