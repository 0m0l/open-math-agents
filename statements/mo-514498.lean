import Mathlib

namespace OMA.S_mo_514498

/-!
# SL(2, C) lifts and spin-structure torsor for a loxodromic solid torus

Source: https://mathoverflow.net/q/514498 (question body studies W = H^3 / <g> where g in PSL(2, C)
is loxodromic and lifts from an integer matrix M0 with det(M0) = -1; feature (a) notes that the
SL(2, C) lifts of M0 are exactly +-i * M0 with purely imaginary trace +-i * tr(M0), forming a
Z/2-torsor corresponding to the two spin structures on the solid torus).

Formalized here are the exact algebraic and eigenvalue/multiplier identities of feature (a):
(1) for any M0 in Mat_2(C) with det(M0) = -1, a scalar multiple lam * M0 lies in SL(2, C) if and
    only if lam = I or lam = -I;
(2) for any real matrix M0 in Mat_2(R) with det(M0) = -1, both lifts L+ = I * M0 and L- = -I * M0
    have det = 1, purely imaginary trace (Re(tr L) = 0, tr L+ = I * tr M0, tr L- = -I * tr M0),
    satisfy L+ != L-, and are swapped freely by multiplication by -1 (exact Z/2-torsor);
(3) for any loxodromic eigenvalue pair (mu, mu^(-1)) in C* with |mu| != 1, the trace tr = mu + mu^(-1)
    satisfies the characteristic equation mu^2 - tr * mu + 1 = 0, and if mu is real with mu != +-1
    then |tr| > 2 (strict hyperbolic/loxodromic gap);
(4) for the concrete matrix M0 = ![![2, 1], ![1, 0]] with det(M0) = -1, the lifts +-I * M0 lie in
    SL(2, C) with trace +-2I, and the loxodromic eigenvalue mu = I * (1 + sqrt 2) satisfies
    mu^2 - 2I * mu + 1 = 0 and |mu| = 1 + sqrt 2 > 1.

Not formalized: integration cycles for analytically continued SL(2, C) Chern-Simons theory at
non-integral level on W (the open research question in the post).

Credit: @yhay81
-/

def matM0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 0]]

theorem main : (∀ (M0 : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ), M0.det = -1 → ((lam • M0).det = 1 ↔ lam = Complex.I ∨ lam = -Complex.I)) ∧ (∀ (M0 : Matrix (Fin 2) (Fin 2) ℝ), M0.det = -1 → let MC : Matrix (Fin 2) (Fin 2) ℂ := M0.map (fun x : ℝ => (x : ℂ)); let Lp := Complex.I • MC; let Lm := (-Complex.I) • MC; Lp.det = 1 ∧ Lm.det = 1 ∧ Lp.trace = Complex.I * (M0.trace : ℂ) ∧ Lm.trace = -Complex.I * (M0.trace : ℂ) ∧ Lp.trace.re = 0 ∧ Lm.trace.re = 0 ∧ (-1 : ℂ) • Lp = Lm ∧ (-1 : ℂ) • Lm = Lp ∧ Lp ≠ Lm) ∧ (∀ μ : ℂ, μ ≠ 0 → μ ^ 2 - (μ + μ⁻¹) * μ + 1 = 0 ∧ (∀ r : ℝ, r ≠ 0 → r ≠ 1 → r ≠ -1 → 2 < |r + r⁻¹|)) ∧ (matM0.det = -1 ∧ (Complex.I • matM0).det = 1 ∧ ((-Complex.I) • matM0).det = 1 ∧ (Complex.I • matM0).trace = 2 * Complex.I ∧ ((-Complex.I) • matM0).trace = -2 * Complex.I ∧ let μ : ℂ := Complex.I * ((1 + Real.sqrt 2 : ℝ) : ℂ); μ ^ 2 - (2 * Complex.I) * μ + 1 = 0 ∧ 1 < ‖μ‖) := by sorry

end OMA.S_mo_514498
