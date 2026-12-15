import Mathlib

/-!
# Local zeta function over F_{p^r} versus F_p
Source: https://mathoverflow.net/questions/224035
For a variety X over F_p (given as the common zero locus of polynomials), the local zeta
function over F_q is exp(sum_{m>=1} |X(F_{q^m})|/m * q^(-s m)). The asker takes q = p^r with r
fixed and asks for a nice identity relating these to the usual zeta functions. Answer proved
here (Re s > k so that all series converge, X inside affine k-space):
the local zeta function over F_{p^r} at s equals the product over the r-th roots of unity,
i.e. over j = 0..r-1, of the local zeta functions over F_p at the shifted points
s + 2 pi i j / (r log p). Points are counted exactly: |X(F_{p^n})| is the number of common
zeros in GaloisField p n.
-/

namespace OMA.S_mo_224035

/-- number of points of the zero locus of `f` over the finite field with `p^n` elements -/
noncomputable def ptCount (p : ℕ) [Fact p.Prime] {k : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin k) (ZMod p))
    (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → GaloisField p n // ∀ i, MvPolynomial.aeval x (f i) = 0}

theorem main : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 0 < r → ∀ (k : ℕ) (ι : Type) (f : ι → MvPolynomial (Fin k) (ZMod p)),
    ∀ s : ℂ, (k : ℝ) < s.re →
    Complex.exp (∑' m : ℕ, (ptCount p f (r * (m + 1)) : ℂ) / (m + 1) *
        (((p ^ r : ℕ) : ℂ) ^ (-(s * (m + 1))))) =
    ∏ j ∈ Finset.range r, Complex.exp (∑' n : ℕ, (ptCount p f (n + 1) : ℂ) / (n + 1) *
        ((p : ℂ) ^ (-((s + 2 * Real.pi * Complex.I * j / (r * Real.log p)) * (n + 1))))) := by
  sorry

end OMA.S_mo_224035
