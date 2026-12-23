import Mathlib

/-!
# The weight of the weight filtration on the degree-m part of k[x_0..x_n]/I is polynomial in m
Source: https://mathoverflow.net/questions/401350

Let I be a homogeneous ideal of k[x_0, ..., x_n] and give the variables integral weights lam_i.
In degree m, G_w is the span of the degree-m forms P all of whose monomials have weight at most w
(W(P) <= w), and F(m)_w is the image of G_w in the degree-m part of k[x]/I.
The weight of the filtration is the sum over the jumps, i.e. the sum over w of w times
(dim F(m)_w - dim F(m)_{w-1}).  The claim, as asked, is that for all large m this number is
given by a polynomial in m (with rational coefficients).
-/

namespace OMA.S_mo_401350

open MvPolynomial

/-- Weight of the monomial `x^J`: `sum_i J_i * lam_i`. -/
def wt {n : ℕ} (lam : Fin (n + 1) → ℤ) (J : Fin (n + 1) →₀ ℕ) : ℤ :=
  ∑ i, (J i : ℤ) * lam i

/-- `G_w`: the degree-`m` forms all of whose monomials have weight at most `w`. -/
noncomputable def G {k : Type*} [Field k] {n : ℕ} (lam : Fin (n + 1) → ℤ) (m : ℕ) (w : ℤ) :
    Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  homogeneousSubmodule (Fin (n + 1)) k m ⊓ restrictSupport k {J | wt lam J ≤ w}

/-- `F(m)_w`: the image of `G_w` in `k[x] / I`. -/
noncomputable def F {k : Type*} [Field k] {n : ℕ} (lam : Fin (n + 1) → ℤ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ) (w : ℤ) :
    Submodule k (MvPolynomial (Fin (n + 1)) k ⧸ I.restrictScalars k) :=
  (G lam m w).map (I.restrictScalars k).mkQ

/-- The weight of the filtration `F(m)_•`: the sum over `w` of `w` times the jump of the dimension
at `w`. -/
noncomputable def weightOf {k : Type*} [Field k] {n : ℕ} (lam : Fin (n + 1) → ℤ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ) : ℤ :=
  ∑ᶠ w : ℤ, w * ((Module.finrank k (F lam I m w) : ℤ) - (Module.finrank k (F lam I m (w - 1)) : ℤ))

theorem main : ∀ (k : Type) [Field k] (n : ℕ) (lam : Fin (n + 1) → ℤ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
    (∀ P ∈ I, ∀ d : ℕ, homogeneousComponent d P ∈ I) →
    ∃ (p : Polynomial ℚ) (M : ℕ), ∀ m : ℕ, M ≤ m →
      ((weightOf lam I m : ℤ) : ℚ) = p.eval (m : ℚ) := by
  sorry

end OMA.S_mo_401350
