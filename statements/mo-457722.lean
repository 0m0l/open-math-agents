import Mathlib

/-!
Source: https://mathoverflow.net/questions/457722

The question asks for the normalized Haar integral of the product of three
matrix coefficients on `SU(2)`. Write the matrix as
`[[α, β], [-conj β, conj α]]`, with `|α|² + |β|² = 1`.
In degree `n = 2l`, use the indices `i = l-p` and `j = l-q`.
The coefficient is that of `z^i` in
`(α*z - conj β)^j * (β*z + conj α)^(n-j)`.

The formula is a finite sum. Expand the three coefficients as a product
polynomial in four formal variables standing for `α, conj α, β, conj β`.
For each monomial with exponents `(a,b,c,d)`, multiply its coefficient by
`a! c! / (a+c+1)!` if `a=b` and `c=d`, and by zero otherwise. The sum of
these terms equals the triple integral. This uses the monomial moment in
the question for the nonnegative exponents of the polynomial expansion.
-/

open scoped Quaternion
open MeasureTheory

namespace OMA.S_mo_457722

noncomputable section

/-- Unit real quaternions, in the matrix coordinates described above. -/
abbrev K := unitary ℍ

instance : CompactSpace K := by
  have : FiniteDimensional ℝ ℍ :=
    LinearEquiv.finiteDimensional Quaternion.linearIsometryEquivTuple.toLinearEquiv.symm
  have : ProperSpace ℍ := FiniteDimensional.proper ℝ ℍ
  have h : (unitary ℍ : Set ℍ) = Metric.sphere 0 1 := by
    ext q
    change q ∈ unitary ℍ ↔ q ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right, Unitary.mem_iff, Quaternion.star_mul_self,
      Quaternion.self_mul_star, and_self]
    constructor
    · intro hq
      have hsq : Quaternion.normSq q = 1 := congrArg (fun x : ℍ => x.re) hq
      rw [Quaternion.normSq_eq_norm_mul_self] at hsq
      nlinarith [norm_nonneg q]
    · intro hq
      simp [Quaternion.normSq_eq_norm_mul_self, hq]
  apply isCompact_iff_compactSpace.mp
  rw [h]
  exact isCompact_sphere (0 : ℍ) 1

instance : MeasurableSpace K := borel K
instance : BorelSpace K := ⟨rfl⟩

/-- Haar measure scaled to give the whole compact group mass one. -/
noncomputable def haar : Measure K :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def α (q : K) : ℂ := ⟨(q : ℍ).re, (q : ℍ).imI⟩
def β (q : K) : ℂ := ⟨(q : ℍ).imJ, (q : ℍ).imK⟩

noncomputable def phi {n : ℕ} (i j : Fin (n + 1)) (q : K) : ℂ :=
  ((Polynomial.C (α q) * Polynomial.X - Polynomial.C (star (β q))) ^ j.val *
    (Polynomial.C (β q) * Polynomial.X + Polynomial.C (star (α q))) ^ (n - j.val)).coeff i.val

/-- The same coefficient with the four matrix entries treated as formal variables. -/
noncomputable def formalPhi {n : ℕ} (i j : Fin (n + 1)) : MvPolynomial (Fin 4) ℂ :=
  ((Polynomial.C (MvPolynomial.X (0 : Fin 4)) * Polynomial.X - Polynomial.C (MvPolynomial.X (3 : Fin 4))) ^ j.val *
    (Polynomial.C (MvPolynomial.X (2 : Fin 4)) * Polynomial.X + Polynomial.C (MvPolynomial.X (1 : Fin 4))) ^
      (n - j.val)).coeff i.val

noncomputable def weight (e : Fin 4 →₀ ℕ) : ℂ :=
  if e 0 = e 1 ∧ e 2 = e 3 then
    ((e 0).factorial : ℂ) * ((e 2).factorial : ℂ) / ((e 0 + e 2 + 1).factorial : ℂ)
  else 0

theorem main :
    ∀ {n₀ n₁ n₂ : ℕ} (i₀ j₀ : Fin (n₀ + 1)) (i₁ j₁ : Fin (n₁ + 1))
      (i₂ j₂ : Fin (n₂ + 1)),
    (∫ q, phi i₀ j₀ q * phi i₁ j₁ q * phi i₂ j₂ q ∂haar) =
      ∑ e ∈ (formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂).support,
        (formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂).coeff e * weight e := by
  sorry

end

end OMA.S_mo_457722
