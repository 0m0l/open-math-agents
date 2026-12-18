import Mathlib

/-!
# Archimedean epsilon factors of a rank-two Hodge structure

Source: https://mathoverflow.net/questions/181183

Let `K` be ℝ or ℂ and let `p,q` be integers with `p ≤ -1`, `0 ≤ q`, and
`p + q = -1`. For the real-coefficient Hodge structure `M(p,q)` in the question,
compute the central epsilon factor and compare Deligne's and Fontaine–Perrin-Riou's
formulas. Both give `(-1)^p` over ℝ and `-1` over ℂ. Thus this symplectic
self-dual example has a sign at either place.

Both references use the character `x ↦ exp(2πix)` and Haar measure `dx` over ℝ.
They use the character `z ↦ exp(2πi Tr_{ℂ/ℝ}(z))` and measure `2 dx dy` over ℂ.
The archimedean constants for these choices already give the central values.

Deligne, *Valeurs de fonctions L et périodes d'intégrales*, §§5.2–5.3,
https://publications.ias.edu/sites/default/files/33_Valeursde.pdf, pp. 328–329.
The two Hodge lines, of types `(p,q)` and `(q,p)`, contribute individually
over ℂ and form one pair interchanged by Frobenius over ℝ.

Fontaine–Perrin-Riou, *Autour des conjectures de Bloch et Kato*,
https://doi.org/10.1090/pspum/055.1/1265546, III.1.1.10 and III.1.2.4–7,
pp. 675, 677–679. Their exponents use the Hodge graded ranks `h_k`, the
gamma graded ranks `n_k`, and the two Frobenius eigenspace ranks `n_k^±`.
Both signed gamma ranks at `p` contribute over ℝ, and both Hodge lines
contribute to Deligne's product over ℂ.

In the Betti basis of the question the complexified space is ℂ × ℂ.
The middle Hodge filtration is the line through `(1,i)`. Its conjugate
is the line through `(1,-i)`. Over ℝ this is the complexification of the
stated de Rham filtration, so its complex ranks give the real de Rham ranks.
The gamma filtration pulls back the Hodge filtration along ℝ × ℝ ↪ ℂ × ℂ.
The theorem evaluates the two recipes for this specific Hodge structure.
-/

namespace OMA.S_mo_181183

open scoped BigOperators

/-- Deligne's epsilon factor for a single complex Hodge line of type `(a,b)`. -/
noncomputable def deligneComplexLine (a b : ℤ) : ℂ :=
  Complex.I ^ (max a b - min a b)

/-- Deligne's real factor for the paired types `(p,q)` and `(q,p)`, with `p < q`. -/
noncomputable def deligneReal (p q : ℤ) : ℂ :=
  Complex.I ^ (q - p + 1)

/-- Deligne's product over the two Hodge lines at a complex place. -/
noncomputable def deligneComplex (p q : ℤ) : ℂ :=
  deligneComplexLine p q * deligneComplexLine q p

/-- Hodge filtration on the complexification, in Betti coordinates. -/
noncomputable def hodgeFil (p q k : ℤ) : Submodule ℂ (ℂ × ℂ) :=
  if k ≤ p then ⊤
  else if k ≤ q then ℂ ∙ ((1 : ℂ), Complex.I)
  else ⊥

/-- The real Betti plane embedded in its complexification. -/
noncomputable def bettiInclusion : (ℝ × ℝ) →ₗ[ℝ] (ℂ × ℂ) :=
  (Complex.ofRealCLM.toLinearMap.comp (LinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.toLinearMap.comp (LinearMap.snd ℝ ℝ ℝ))

/-- The gamma filtration, the real part of the Hodge filtration. -/
noncomputable def gammaFil (p q k : ℤ) : Submodule ℝ (ℝ × ℝ) :=
  ((hodgeFil p q k).restrictScalars ℝ).comap bettiInclusion

/-- The two real Frobenius eigenspaces, in the prescribed Betti basis. -/
noncomputable def frobeniusLine (positive : Bool) : Submodule ℝ (ℝ × ℝ) :=
  ℝ ∙ (if positive then ((1 : ℝ), 0) else (0, 1))

/-- Hodge graded rank `h_k`, the dimension drop from step `k` to step `k+1`. -/
noncomputable def hodgeGrade (p q k : ℤ) : ℤ :=
  (Module.finrank ℂ (hodgeFil p q k) : ℤ) - (Module.finrank ℂ (hodgeFil p q (k + 1)) : ℤ)

/-- Gamma graded rank `n_k`. -/
noncomputable def gammaGrade (p q k : ℤ) : ℤ :=
  (Module.finrank ℝ (gammaFil p q k) : ℤ) - (Module.finrank ℝ (gammaFil p q (k + 1)) : ℤ)

/-- Gamma graded Frobenius eigenspace rank `n_k^+` or `n_k^-`. -/
noncomputable def signedGammaGrade (p q k : ℤ) (positive : Bool) : ℤ :=
  (Module.finrank ℝ ↥(gammaFil p q k ⊓ frobeniusLine positive) : ℤ) -
    (Module.finrank ℝ ↥(gammaFil p q (k + 1) ⊓ frobeniusLine positive) : ℤ)

/-- The summand `k(h_k - n_k)` common to the two Fontaine–Perrin-Riou exponents. -/
noncomputable def filtrationTerm (p q k : ℤ) : ℤ :=
  k * (hodgeGrade p q k - gammaGrade p q k)

/-- The Fontaine–Perrin-Riou real factor, with the parity representative `k % 2`.
All graded ranks vanish off the two possible jumps `p,q`. -/
noncomputable def fontainePerrinRiouReal (p q : ℤ) : ℂ :=
  Complex.I ^ (∑ k ∈ ({p, q} : Finset ℤ),
    (filtrationTerm p q k + (k % 2) * signedGammaGrade p q k true +
      (1 - k % 2) * signedGammaGrade p q k false))

/-- The Fontaine–Perrin-Riou complex factor. All graded ranks vanish off `p,q`. -/
noncomputable def fontainePerrinRiouComplex (p q : ℤ) : ℂ :=
  (-1 : ℂ) ^ (∑ k ∈ ({p, q} : Finset ℤ), filtrationTerm p q k)

theorem main :
    ∀ p q : ℤ, p ≤ -1 → 0 ≤ q → p + q = -1 →
      deligneReal p q = (-1 : ℂ) ^ p ∧
      deligneComplex p q = -1 ∧
      fontainePerrinRiouReal p q = (-1 : ℂ) ^ p ∧
      fontainePerrinRiouComplex p q = -1 := by
  sorry

end OMA.S_mo_181183
