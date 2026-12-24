import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Algebraic lifting from linear lifting on the monomials

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1`, the
univariate lifting of algebraic relations at a regular rational point. We follow the
standard deduction of the algebraic lifting theorem from the linear one
(B. Adamczewski and C. Faverjon, Methode de Mahler: relations lineaires, transcendance et
applications aux nombres automatiques, Proc. London Math. Soc. 115 (2017), Theorem 1.3;
P. Philippon, Groupes de Galois et nombres automatiques, J. London Math. Soc. 92 (2015)).
1. `H1` (linear lifting at a regular point, AF 2017 Theorem 1.3 with Galois descent to the
   rationals): for a family of power series with natural coefficients of polynomial growth
   that satisfies a polynomial `q`-Mahler system, regular along the orbit of `β`, every
   rational linear relation among the values at `β` is the value at `β` of a polynomial
   linear relation among the functions. The family may be linearly dependent.
2. `H2` (monomial systems): every rational polynomial `U` in the basis series is a rational
   combination of finitely many products of basis series. These products have natural
   coefficients of polynomial growth and satisfy a polynomial `q`-Mahler system
   (symmetric powers of the original one), regular along the same orbit.

`main` applies `H1` to the value relation that `U` gives among the products. It then
reassembles the lifted linear relation into the polynomial `T (x, Y)`.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- Linear lifting at a regular rational point (Adamczewski and Faverjon 2017, Theorem 1.3),
for a possibly dependent family of series with natural coefficients of polynomial growth. -/
def H1 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    ∀ (N B d : ℕ) (β : ℚ) (a : Fin N → ℕ → ℕ) (D : Polynomial ℚ)
      (M : Matrix (Fin N) (Fin N) (Polynomial ℚ)),
      0 < β → β < 1 →
      (∀ j l, a j l ≤ B * (l + 1) ^ d) →
      (∀ (j : Fin N) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z D) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) =
          ∑ k : Fin N, (Polynomial.aeval z (M j k)) * (∑' l : ℕ, (a k l : ℝ) * (z ^ q) ^ l)) →
      (∀ l : ℕ,
        Polynomial.eval (β ^ (q ^ l)) D ≠ 0 ∧
        Polynomial.eval (β ^ (q ^ l)) M.det ≠ 0) →
      ∀ lam : Fin N → ℚ,
        ∑ j : Fin N, (lam j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0 →
        ∃ L : Fin N → Polynomial ℚ,
          (∀ z : ℝ, |z| < 1 →
            ∑ j : Fin N, (Polynomial.aeval z (L j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) ∧
          ∀ j, Polynomial.eval β (L j) = lam j

/-- Monomial systems: a rational polynomial in the basis series is a rational combination
of products of basis series, and these products form a regular polynomial Mahler system
with natural coefficients of polynomial growth. -/
def H2 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    ∀ (n B' : ℕ) (β : ℚ) (c : Fin n → ℕ → ℕ) (Q : Polynomial ℚ)
      (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)),
      0 < β → β < 1 →
      (∀ t l, c t l ≤ B') →
      (∀ (t : Fin n) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z Q) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) =
          ∑ u : Fin n, (Polynomial.aeval z (A t u)) * (∑' l : ℕ, (c u l : ℝ) * (z ^ q) ^ l)) →
      (∀ l : ℕ,
        Polynomial.eval (β ^ (q ^ l)) Q ≠ 0 ∧
        Polynomial.eval (β ^ (q ^ l)) A.det ≠ 0) →
      ∀ U : MvPolynomial (Fin n) ℚ,
        ∃ (N B d : ℕ) (lam : Fin N → ℚ) (mono : Fin N → MvPolynomial (Fin n) ℚ)
          (a : Fin N → ℕ → ℕ) (D : Polynomial ℚ)
          (M : Matrix (Fin N) (Fin N) (Polynomial ℚ)),
          U = ∑ j : Fin N, MvPolynomial.C (lam j) * mono j ∧
          (∀ j l, a j l ≤ B * (l + 1) ^ d) ∧
          (∀ (j : Fin N) (z : ℝ), |z| < 1 →
            MvPolynomial.aeval (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * z ^ l) (mono j) =
              ∑' l : ℕ, (a j l : ℝ) * z ^ l) ∧
          (∀ (j : Fin N) (z : ℝ), |z| < 1 →
            (Polynomial.aeval z D) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) =
              ∑ k : Fin N, (Polynomial.aeval z (M j k)) *
                (∑' l : ℕ, (a k l : ℝ) * (z ^ q) ^ l)) ∧
          (∀ l : ℕ,
            Polynomial.eval (β ^ (q ^ l)) D ≠ 0 ∧
            Polynomial.eval (β ^ (q ^ l)) M.det ≠ 0)

theorem main : H1 → H2 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q hq n B' β c Q A hβ0 hβ1 hbd _hind hmah hreg U hU
  obtain ⟨N, B, d, lam, mono, a, D, M, hUeq, ha_bd, ha_eval, hsys, hregM⟩ :=
    h2 q hq n B' β c Q A hβ0 hβ1 hbd hmah hreg U
  have hβabs : |(β : ℝ)| < 1 := by
    have h0 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
    have h1' : (β : ℝ) < 1 := by exact_mod_cast hβ1
    rw [abs_lt]
    constructor <;> linarith
  have hlam : ∑ j : Fin N, (lam j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l) = 0 := by
    rw [← hU, hUeq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, ha_eval j _ hβabs]
    rfl
  obtain ⟨L, hL, hLβ⟩ := h1 q hq N B d β a D M hβ0 hβ1 ha_bd hsys hregM lam hlam
  let x0 : MvPolynomial (Unit ⊕ Fin n) ℚ := MvPolynomial.X (Sum.inl ())
  refine ⟨∑ j : Fin N, Polynomial.aeval x0 (L j) * MvPolynomial.rename Sum.inr (mono j),
    fun x hx => ?_, ?_⟩
  · rw [map_sum, ← hL x hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.aeval_rename, ← ha_eval j x hx,
      ← Polynomial.aeval_algHom_apply]
    have hx0 : MvPolynomial.aeval
        (Sum.elim (fun _ : Unit => x) (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * x ^ l)) x0 = x := by
      simp [x0]
    rw [hx0]
    rfl
  · rw [map_sum]
    conv_rhs => rw [hUeq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.bind₁_rename, ← Polynomial.aeval_algHom_apply]
    have hx0 : MvPolynomial.bind₁
        (Sum.elim (fun _ : Unit => MvPolynomial.C β) MvPolynomial.X : Unit ⊕ Fin n →
          MvPolynomial (Fin n) ℚ) x0 = MvPolynomial.C β := by
      simp [x0]
    have hcomp : ((Sum.elim (fun _ : Unit => MvPolynomial.C β) MvPolynomial.X : Unit ⊕ Fin n →
          MvPolynomial (Fin n) ℚ) ∘ Sum.inr) = MvPolynomial.X := Sum.elim_comp_inr _ _
    rw [hx0, hcomp, MvPolynomial.bind₁_X_left, AlgHom.id_apply, ← MvPolynomial.algebraMap_eq,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hLβ j]

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1
