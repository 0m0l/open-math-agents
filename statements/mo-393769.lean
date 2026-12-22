import Mathlib

/-!
# Predicting the base locus of fiberwise hypersurfaces on a split projective bundle

Source: https://mathoverflow.net/questions/393769

Scope: the base-locus question explicitly asked in the post, including the
rank-four example and the systematic prediction for arbitrary rank. We use
the quotient convention for the projectivization of a split bundle
`E = ⊕ᵢ O(dᵢ)` on the projective line. The other question, the local
singularity type of the generic hypersurface, is a separate issue.

On the two standard charts of the base, use parameters `x = V/U`
and `y = U/V` and the frames of the direct sum of the `O(dᵢ)`.
For each fiber monomial `X^a` of degree `m`, the coefficient polynomials
`Lₐ(x)` and `Rₐ(y)` glue when `Lₐ(x) = x^(∑ᵢ dᵢ aᵢ) Rₐ(1/x)`
as Laurent polynomials. `sectionsGlue` expresses this identity by comparing
every integer exponent. The substitution `n ↦ ∑ᵢ dᵢ aᵢ - n` exchanges
the charts, so the chart coefficient formula applies in either frame.
The gluing criterion shows that the global section
system has homogeneous basis `U^s V^t X^a` with `∑ aᵢ = m` and
`s + t = ∑ᵢ dᵢ aᵢ`. We compute the resulting homogeneous ideal on each
fiber. Restricting its zero locus to nonzero fiber coordinates gives the
projective base locus, which is the projectivization of the negative
summands in the quotient convention.
-/

namespace OMA.S_mo_393769

open scoped BigOperators

variable {ι K : Type*} [Fintype ι] [Field K]

def weight (d : ι → ℤ) (a : ι → ℕ) : ℤ :=
  ∑ i, d i * (a i : ℤ)

abbrev FiberExponent (ι : Type*) [Fintype ι] (m : ℕ) :=
  {a : ι → ℕ // (∑ i, a i) = m}

def coeffAt (P : Polynomial K) (n : ℤ) : K :=
  if 0 ≤ n then P.coeff n.toNat else 0

def sectionsGlue (d : ι → ℤ) (m : ℕ)
    (left right : FiberExponent ι m → Polynomial K) : Prop :=
  ∀ a n, coeffAt (left a) n = coeffAt (right a) (weight d a.val - n)

def chartCoefficients (d : ι → ℤ) (m : ℕ) (x : K) : Set (FiberExponent ι m → K) :=
  {c | ∃ left right, sectionsGlue d m left right ∧ ∀ a, (left a).eval x = c a}

noncomputable def fiberMonomial (a : ι → ℕ) : MvPolynomial ι K :=
  ∏ i, MvPolynomial.X i ^ a i

def chartSectionGenerators (d : ι → ℤ) (m : ℕ) (x : K) : Set (MvPolynomial ι K) :=
  {f | ∃ c : FiberExponent ι m →₀ K, (⇑c) ∈ chartCoefficients d m x ∧
    f = c.sum fun a k => MvPolynomial.C k * fiberMonomial a.val}

def sectionIndex (d : ι → ℤ) (m : ℕ) (a : ι → ℕ) (s t : ℕ) : Prop :=
  (∑ i, a i) = m ∧ (s : ℤ) + (t : ℤ) = weight d a

noncomputable def sectionAt (p q : K) (a : ι → ℕ) (s t : ℕ) : MvPolynomial ι K :=
  MvPolynomial.C (p ^ s * q ^ t) * fiberMonomial a

def fiberSectionGenerators (d : ι → ℤ) (m : ℕ) (p q : K) :
    Set (MvPolynomial ι K) :=
  {f | ∃ a s t, sectionIndex d m a s t ∧ f = sectionAt p q a s t}

def weightGenerators (d : ι → ℤ) (m : ℕ) : Set (MvPolynomial ι K) :=
  {f | ∃ a : ι → ℕ, (∑ i, a i) = m ∧ 0 ≤ weight d a ∧ f = fiberMonomial a}

def inBaseLocus (d : ι → ℤ) (m : ℕ) (p q : K) (z : ι → K) : Prop :=
  ∀ f ∈ fiberSectionGenerators d m p q, MvPolynomial.eval z f = 0

def exampleDegree : Fin 4 → ℤ := ![0, 0, -1, 1]

/-- The homogeneous base ideal on every fiber, its projective zero locus,
and the identification of the base section in the original example. -/
theorem main :
    (∀ (d : ι → ℤ) (m : ℕ) (x : K) (c : FiberExponent ι m → K),
      c ∈ chartCoefficients d m x ↔ ∀ a, weight d a.val < 0 → c a = 0) ∧
    (∀ (d : ι → ℤ) (m : ℕ) (x : K),
      Ideal.span (chartSectionGenerators d m x) =
        Ideal.span (weightGenerators d m : Set (MvPolynomial ι K))) ∧
    (∀ (d : ι → ℤ) (m : ℕ) (p q : K), p ≠ 0 ∨ q ≠ 0 →
      Ideal.span (fiberSectionGenerators d m p q) =
        Ideal.span (weightGenerators d m : Set (MvPolynomial ι K))) ∧
    (∀ (d : ι → ℤ) (m : ℕ), 0 < m → ∀ (p q : K), p ≠ 0 ∨ q ≠ 0 → ∀ z : ι → K,
      inBaseLocus d m p q z ↔ ∀ i, 0 ≤ d i → z i = 0) ∧
    (∀ (p q : K), p ≠ 0 ∨ q ≠ 0 → ∀ z : Fin 4 → K,
      inBaseLocus exampleDegree 4 p q z ↔ z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0) := by
  sorry

end OMA.S_mo_393769
