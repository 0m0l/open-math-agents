import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Legendrian curves in $\mathbb{P}^3_{\mathbb C}$ with high genus relative to degree

Source: https://mathoverflow.net/questions/506075
Author: Timofey

Let `C ⊂ ℙ^3_ℂ` be a smooth complex Legendrian curve of genus `g` and degree `d` (with respect to
the standard holomorphic contact structure on `ℙ^3_ℂ`, which is unique up to projective
automorphism). Question 1 asks whether there exists such a curve with `g / d ≥ 2`.
-/

namespace OMA.S_mo_506075

/-- Complex projective `(n - 1)`-space `ℙ^{n-1}_ℂ`, defined as the quotient of `ℂ^n \ {0}` by
nonzero complex scalar multiplication and equipped with its canonical quotient topology. -/
abbrev ComplexProj (n : ℕ) : Type :=
  Quotient (projectivizationSetoid ℂ (Fin n → ℂ))

/-- Homogeneous-coordinate projection `(ℂ^n \ {0}) → ℙ^{n-1}_ℂ`. -/
noncomputable def projMk {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : ComplexProj n :=
  Quotient.mk (projectivizationSetoid ℂ (Fin n → ℂ)) ⟨v, hv⟩

/-- A subset of `ℙ^{n-1}_ℂ` is projective algebraic (Zariski-closed) if it is the common zero
locus of a family of homogeneous complex polynomials in `n` variables. -/
def IsProjectiveAlgebraic {n : ℕ} (C : Set (ComplexProj n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ),
    (∀ P ∈ S, ∃ k : ℕ, P.IsHomogeneous k) ∧
    C = {p : ComplexProj n | ∀ (v : Fin n → ℂ) (hv : v ≠ 0),
      projMk v hv = p → ∀ P ∈ S, MvPolynomial.eval v P = 0}

/-- A local holomorphic curve chart of `C ⊆ ℙ^{n-1}_ℂ` centered at `p` is a nowhere-vanishing
holomorphic map `γ : V → ℂ^n` on an open neighborhood `V` of `0 ∈ ℂ` that induces a projective
immersion and maps `V` homeomorphically onto a relative open neighborhood `C ∩ U` of `p`. -/
def IsHolomorphicCurveChart {n : ℕ} (C : Set (ComplexProj n)) (p : ComplexProj n)
    (V : Set ℂ) (γ : ℂ → Fin n → ℂ) : Prop :=
  IsOpen V ∧ DifferentiableOn ℂ γ V ∧
    ∃ (h0 : (0 : ℂ) ∈ V) (hγ : ∀ z ∈ V, γ z ≠ 0),
      projMk (γ 0) (hγ 0 h0) = p ∧
      (∀ z ∈ V, ¬ ∃ c : ℂ, deriv γ z = c • γ z) ∧
      ∃ U : Set (ComplexProj n), IsOpen U ∧
        Set.InjOn (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) Set.univ ∧
        Set.range (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) = C ∩ U ∧
        ∀ W : Set ℂ, IsOpen W → W ⊆ V →
          ∃ U' : Set (ComplexProj n), IsOpen U' ∧
            (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) '' {z : V | z.1 ∈ W} = C ∩ U'

/-- A smooth (connected) complex projective curve in `ℙ^3_ℂ`: a compact, connected, projective
algebraic subset admitting a local holomorphic curve chart at every point. -/
def IsSmoothComplexProjectiveCurve (C : Set (ComplexProj 4)) : Prop :=
  IsProjectiveAlgebraic C ∧ IsConnected C ∧ IsCompact C ∧
    ∀ p ∈ C, ∃ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ

/-- The standard holomorphic contact `1`-form `z₀ dz₁ - z₁ dz₀ + z₂ dz₃ - z₃ dz₂` on `ℙ^3_ℂ`. -/
def standardContactForm (z w : Fin 4 → ℂ) : ℂ :=
  z 0 * w 1 - z 1 * w 0 + z 2 * w 3 - z 3 * w 2

/-- A smooth complex projective curve `C ⊆ ℙ^3_ℂ` is Legendrian if its tangent line lies in the
kernel of `standardContactForm` at every point. -/
def IsLegendrianCurve (C : Set (ComplexProj 4)) : Prop :=
  IsSmoothComplexProjectiveCurve C ∧
    ∀ p ∈ C, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ),
      IsHolomorphicCurveChart C p V γ → standardContactForm (γ 0) (deriv γ 0) = 0

/-- The projective hyperplane `{[v] ∈ ℙ^3_ℂ | ∑ᵢ aᵢ vᵢ = 0}` associated to `a : Fin 4 → ℂ`. -/
def projHyperplane (a : Fin 4 → ℂ) : Set (ComplexProj 4) :=
  {p : ComplexProj 4 | ∀ (v : Fin 4 → ℂ) (hv : v ≠ 0),
    projMk v hv = p → ∑ i : Fin 4, a i * v i = 0}

/-- A hyperplane `projHyperplane a` (`a ≠ 0`) intersects `C` transversally if `∑ᵢ aᵢ γ'(0)ᵢ ≠ 0`
in every local holomorphic curve chart at every intersection point `p ∈ C ∩ projHyperplane a`. -/
def IsTransverseHyperplane (C : Set (ComplexProj 4)) (a : Fin 4 → ℂ) : Prop :=
  a ≠ 0 ∧ ∀ p ∈ C ∩ projHyperplane a, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ),
    IsHolomorphicCurveChart C p V γ → ∑ i : Fin 4, a i * deriv γ 0 i ≠ 0

/-- A smooth complex projective curve `C ⊆ ℙ^3_ℂ` has degree `d` if it admits a transverse
hyperplane and every transverse hyperplane intersects `C` in exactly `d` points. -/
def HasCurveDegree (C : Set (ComplexProj 4)) (d : ℕ) : Prop :=
  (∃ a : Fin 4 → ℂ, IsTransverseHyperplane C a) ∧
    ∀ a : Fin 4 → ℂ, IsTransverseHyperplane C a →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = C ∩ projHyperplane a ∧ F.card = d

/-- A map `f : ComplexProj 4 → ComplexProj 2` is holomorphic along `C` if it lifts locally in
every holomorphic curve chart of `C` to a nowhere-vanishing holomorphic map into `ℂ^2`. -/
def IsHolomorphicMapToP1 (C : Set (ComplexProj 4))
    (f : ComplexProj 4 → ComplexProj 2) : Prop :=
  ∀ p ∈ C, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ →
    ∃ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ),
      IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V ∧ DifferentiableOn ℂ φ W ∧
      ∃ (hγ : ∀ z ∈ W, γ z ≠ 0) (hφ : ∀ z ∈ W, φ z ≠ 0),
        ∀ (z : ℂ) (hz : z ∈ W),
          f (projMk (γ z) (hγ z hz)) = projMk (φ z) (hφ z hz)

/-- A non-constant holomorphic map `f : C → ℙ^1_ℂ` has local multiplicity (ramification index)
`e ≥ 1` at `p ∈ C` if `z ↦ φ(0)₀ φ(z)₁ - φ(0)₁ φ(z)₀` vanishes to order `e` at `0` for every
local holomorphic lift `φ` of `f` in a chart centered at `p`. -/
def HasLocalMultiplicity (C : Set (ComplexProj 4)) (f : ComplexProj 4 → ComplexProj 2)
    (p : ComplexProj 4) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ →
    ∀ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ),
      IsOpen W → (0 : ℂ) ∈ W → W ⊆ V → DifferentiableOn ℂ φ W →
      ∀ (hγ : ∀ z ∈ W, γ z ≠ 0) (hφ : ∀ z ∈ W, φ z ≠ 0),
        (∀ (z : ℂ) (hz : z ∈ W),
          f (projMk (γ z) (hγ z hz)) = projMk (φ z) (hφ z hz)) →
        analyticOrderAt (fun z : ℂ => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) 0 = (e : ℕ∞)

/-- A non-constant holomorphic map `f : C → ℙ^1_ℂ` has degree `m` if every fiber of `f` on `C`
is finite and has multiplicity-counted cardinality `m`. -/
def HasMapDegreeToP1 (C : Set (ComplexProj 4)) (f : ComplexProj 4 → ComplexProj 2)
    (m : ℕ) : Prop :=
  IsHolomorphicMapToP1 C f ∧
    (∃ e : ComplexProj 4 → ℕ, ∀ p ∈ C, HasLocalMultiplicity C f p (e p)) ∧
    ∀ (q : ComplexProj 2) (e : ComplexProj 4 → ℕ),
      (∀ p ∈ C, HasLocalMultiplicity C f p (e p)) →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = {p ∈ C | f p = q} ∧ (∑ p ∈ F, e p) = m

/-- A smooth complex projective curve `C ⊆ ℙ^3_ℂ` has genus `g` if it admits a non-constant
holomorphic map to `ℙ^1_ℂ` and every non-constant holomorphic map `f : C → ℙ^1_ℂ` of degree
`m ≥ 1` has finite ramification locus of total Riemann-Hurwitz degree `2 g - 2 + 2 m`. -/
def HasCurveGenus (C : Set (ComplexProj 4)) (g : ℕ) : Prop :=
  (∃ (f : ComplexProj 4 → ComplexProj 2) (m : ℕ), 1 ≤ m ∧ HasMapDegreeToP1 C f m) ∧
    ∀ (f : ComplexProj 4 → ComplexProj 2) (m : ℕ) (e : ComplexProj 4 → ℕ),
      1 ≤ m → HasMapDegreeToP1 C f m →
      (∀ p ∈ C, HasLocalMultiplicity C f p (e p)) →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = {p ∈ C | 1 < e p} ∧
        (∑ p ∈ F, ((e p : ℤ) - 1)) = 2 * (g : ℤ) - 2 + 2 * (m : ℤ)

/-- `C ⊆ ℙ^3_ℂ` is a smooth complex Legendrian curve of genus `g` and degree `d`. -/
def IsSmoothLegendrianCurve (C : Set (ComplexProj 4)) (g d : ℕ) : Prop :=
  IsLegendrianCurve C ∧ HasCurveGenus C g ∧ HasCurveDegree C d

theorem main :
    ∃ (C : Set (ComplexProj 4)) (g d : ℕ),
      IsSmoothLegendrianCurve C g d ∧ 0 < d ∧ (2 : ℝ) ≤ (g : ℝ) / (d : ℝ) := by
  sorry

end OMA.S_mo_506075
