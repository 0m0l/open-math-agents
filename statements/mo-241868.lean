import Mathlib

/-!
# Generalized singular numbers and the Haagerup L¹ norm

Source: https://mathoverflow.net/questions/241868 (question and discussion).

Let M be a von Neumann algebra with a faithful normal semifinite weight, let R be its
modular crossed product, and let τ be the canonical trace of R. For a Haagerup L¹(M)
element a, does integrating its τ-singular numbers recover its Haagerup norm?
It recovers τ(|a|) instead. That value is infinite for every nonzero a, and zero
for a = 0. The Haagerup functional Tr acts on Haagerup L¹(M). The spectral projections
needed to define the τ-singular numbers are projections of R, outside that domain
in general.

The first part formalizes the calculation for arbitrary a from the two results
cited in the question. Here c is the finite Haagerup norm, μ gives the τ-singular
numbers, and T is τ(|a|). The equalities supplied are μ(t) = c/t for t > 0
(Fack–Kosaki, Lemma 4.8, at p = 1) and T = ∫ μ(t) dt (Corollary 2.8).
Reference: https://msp.org/pjm/1986/123-2/pjm-v123-n2-p03-s.pdf
For a positive density of a normal positive functional φ, c is φ(1).

For the semifinite case raised in the final comment, choose a faithful normal
semifinite trace τ_M as the reference weight. The modular action is trivial. In
Fourier coordinates the core is the von Neumann tensor product of M and L∞(ℝ),
and its trace on positive simple tensors is τ_M(b) ∫ f(u)e⁻ᵘ du for b ⊗ f.
In particular, for nonzero positive b embedded as b ⊗ 1 this trace is infinite.

The second part verifies the distinction directly for M = ℂ. For the normalized
scalar reference weight, the modular action is trivial. In Fourier coordinates u
the core is L∞(ℝ), the dual weight is integration against du, and the canonical
trace is integration against e⁻ᵘ du. In the coordinate x = exp(-u) this is the
multiplication algebra over (0, ∞) with Lebesgue measure. The density of the scalar
functional z ↦ cz is c/x. Its homogeneity under x ↦ rx is the Haagerup L¹ condition.
Spectral projections of this positive multiplication operator are indicators of
strict superlevel sets. We compute their traces and the resulting singular numbers
from their definitions. For c > 0 the crossed-product trace of c/x is infinite,
although Tr(c/x) = c. The nonzero spectral projections fail L¹ homogeneity even modulo null sets.
-/

namespace OMA.S_mo_241868

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The extended integral over positive singular-number indices. -/
noncomputable def singularIntegral (μ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), μ t

/-- The scalar Haagerup density, restricted to x > 0 in every application. -/
noncomputable def scalarDensity (c : ℝ≥0) (x : ℝ) : ℝ :=
  (c : ℝ) / x

/-- The trace of a positive multiplication operator on the scalar core. -/
noncomputable def scalarCoreTrace (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x)

/-- The trace of the spectral projection for the open upper ray above s. -/
noncomputable def scalarTail (f : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  volume {x : ℝ | 0 < x ∧ s < f x}

/-- Generalized singular numbers of a positive multiplication operator. -/
noncomputable def scalarSingular (f : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  sInf {b : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ b = ENNReal.ofReal s ∧
    scalarTail f s ≤ ENNReal.ofReal t}

/-- The L¹ homogeneity rule in the scalar core. -/
def scalarHomogeneous (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), f (r * x) = r⁻¹ * f x

/-- The scalar multiplier for the spectral projection above s on x > 0. -/
noncomputable def scalarProjection (f : ℝ → ℝ) (s x : ℝ) : ℝ :=
  if s < f x then 1 else 0

theorem main :
    (∀ (c : ℝ≥0) (μ : ℝ → ℝ≥0∞) (T : ℝ≥0∞),
      (∀ t : ℝ, 0 < t → μ t = ENNReal.ofReal ((c : ℝ) / t)) →
      T = singularIntegral μ →
      T = (if c = 0 then 0 else ⊤) ∧ (T = (c : ℝ≥0∞) ↔ c = 0)) ∧
    (∀ c : ℝ≥0, 0 < c →
      scalarHomogeneous (scalarDensity c) ∧
      (∀ s : ℝ, 0 < s → scalarTail (scalarDensity c) s =
        ENNReal.ofReal ((c : ℝ) / s)) ∧
      (∀ t : ℝ, 0 < t → scalarSingular (scalarDensity c) t =
        ENNReal.ofReal ((c : ℝ) / t)) ∧
      scalarCoreTrace (scalarDensity c) = singularIntegral (scalarSingular (scalarDensity c)) ∧
      scalarCoreTrace (scalarDensity c) = ⊤ ∧
      (∀ s : ℝ, 0 < s → ¬ scalarHomogeneous (scalarProjection (scalarDensity c) s))) := by
  sorry

end OMA.S_mo_241868
