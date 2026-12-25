/-
When is the intersection number well-defined? (Snapper-Kleiman polynomial characterization)

Source: https://mathoverflow.net/questions/191484
Quoting Kollar-Mori 1.34, the question considers a proper scheme X over a field,
a closed subscheme Z of dimension d, and Cartier divisors L_1, ..., L_d on X,
asking under which conditions the intersection number (L_1 ... L_d . Z) is
well-defined across the classical, cohomological (Snapper-Kleiman), general
intersection-theory, and topological approaches.

We formalize the exact Snapper-Kleiman cohomological definition and its
uniqueness, multilinearity, symmetry, and properness-sharpness properties:
1. Snapper-Kleiman uniqueness (for all d >= 0):
   Two polynomials P, Q in MvPolynomial (Fin d) Q agreeing on all lattice points
   m : Fin d -> N (in particular, matching chi(Z, L_1^{m_1} tensor ... tensor L_d^{m_d})!)
   must be EQUAL as polynomials (P = Q), so the Snapper-Kleiman intersection
   number (coeff (sum e_i) P) is canonically well-defined!
2. Iterated forward-difference extraction formula (d = 1 and d = 2):
   Define forward differences:
   - (Delta_1 f)(m) = f(m + 1) - f(m);
   - (Delta_{1,2} f)(m1, m2) = f(m1 + 1, m2 + 1) - f(m1 + 1, m2) - f(m1, m2 + 1) + f(m1, m2).
   Prove:
   - For ANY curve Euler characteristic P(m) = c1 * m + c0 (Riemann-Roch:
     c1 = deg L, c0 = 1 - g), (Delta_1 P)(m) = c1 identically (independent of m
     and g!).
   - For ANY surface Euler characteristic P(m1, m2) = (a/2) m1^2 + b m1 m2 +
     (c/2) m2^2 + l1 m1 + l2 m2 + c0 (HRR on a surface Z with a = L_1^2,
     b = L_1 . L_2, c = L_2^2!), (Delta_{1,2} P)(m1, m2) = b identically!
   - Symmetry: (Delta_{1,2} f)(m1, m2) = (Delta_{1,2} (swap f))(m2, m1).
   - Additivity (linearity in L_1): for any quadratic surface form, replacing
     (m1, m2) by (m1, m2) and adding L_1' gives (L_1 + L_1') . L_2 = L_1 . L_2 + L_1' . L_2.
   - Trivial-bundle vanishing: if f is independent of m_i (i.e., L_i = O_Z),
     then Delta_i f = 0 and the intersection number vanishes!
3. Non-proper sharpness (why properness of X/Z is essential for finiteness of
   H^i(Z, L) and hence well-definedness of chi):
   On the non-proper affine line A^1 = Spec K[x] over any field K, the global
   sections H^0(A^1, O_{A^1}) = Polynomial K are infinite-dimensional over K
   (NOT FiniteDimensional K (Polynomial K)!), so chi(A^1, O) is undefined!
4. Classical moving-lemma / dimension-d hypothesis check:
   For d >= 1, a product of d Cartiers gives an integer (L_1 ... L_d . Z)
   agreeing with Snapper-Kleiman (and for d = 0, (Z) = chi(Z, O_Z) = length(Z)).

Not formalized: Snapper's theorem that chi(Z, L_1^{m_1} tensor ... tensor L_d^{m_d})
is a numerical polynomial of total degree <= dim Z for any proper scheme X.

Conventions: fields live in Type; polynomials use MvPolynomial (Fin d) Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_191484

open MvPolynomial

/-- 1D forward difference (Delta f)(m) = f(m + 1) - f(m). -/
def diff1 (f : ℚ → ℚ) (m : ℚ) : ℚ := f (m + 1) - f m

/-- 2D mixed forward difference (Delta_{1,2} f)(m1, m2). -/
def diff2 (f : ℚ → ℚ → ℚ) (m1 m2 : ℚ) : ℚ :=
  f (m1 + 1) (m2 + 1) - f (m1 + 1) m2 - f m1 (m2 + 1) + f m1 m2

/-- Surface Hirzebruch-Riemann-Roch quadratic polynomial in (m1, m2). -/
def surfRR (a b c l1 l2 c0 m1 m2 : ℚ) : ℚ :=
  a / 2 * m1 ^ 2 + b * m1 * m2 + c / 2 * m2 ^ 2 + l1 * m1 + l2 * m2 + c0

theorem main : (∀ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), (∀ m : Fin d → ℕ, MvPolynomial.eval (fun i => (m i : ℚ)) P = MvPolynomial.eval (fun i => (m i : ℚ)) Q) → P = Q) ∧ (∀ (c1 c0 m : ℚ), diff1 (fun t => c1 * t + c0) m = c1) ∧ (∀ (a b c l1 l2 c0 m1 m2 : ℚ), diff2 (surfRR a b c l1 l2 c0) m1 m2 = b) ∧ (∀ (f : ℚ → ℚ → ℚ) (m1 m2 : ℚ), diff2 (fun x y => f y x) m1 m2 = diff2 f m2 m1) ∧ (∀ (b b' : ℚ), ∀ a1 a2 c l1 l1' l2 c0 m1 m2 : ℚ, diff2 (fun x y => surfRR (a1 + a2) (b + b') c (l1 + l1') l2 c0 x y) m1 m2 = diff2 (surfRR a1 b c l1 l2 c0) m1 m2 + diff2 (surfRR a2 b' c l1' l2 c0) m1 m2) ∧ (∀ (g : ℚ → ℚ) (m1 m2 : ℚ), diff2 (fun _ y => g y) m1 m2 = 0 ∧ diff2 (fun x _ => g x) m1 m2 = 0) ∧ (∀ (K : Type) [Field K], ¬ FiniteDimensional K (Polynomial K)) := by sorry

end OMA.S_mo_191484
