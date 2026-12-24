import Mathlib

/-!
# Integrable Deformations of Topological Type: Virasoro Commutation Relations and Evenness

Source: https://arxiv.org/abs/2511.06984
("On a class of integrable deformations of the integrable hierarchy of topological type
associated to a semisimple Frobenius manifold": Section 1 Virasoro commutation relations
`[L_i, L_j] = (i - j) L_{i+j}` for `i, j ≥ -1`, Section 1 divergence-form homogeneity
degree shift of `∂/∂x = ∑ w_{α,k+1} ∂/∂w_{α,k}`, and Section 5 Remark equation `G1-2`
showing that `l_i(ν)` is an even polynomial of degree at most `i + 1` in `ν`.)

Conventions mapped to Mathlib:
- The Virasoro operators `L_i` (`i ≥ -1`) are realized concretely on `Polynomial ℂ` by
  `viraOp i f = - Polynomial.X ^ (i + 1) * Polynomial.derivative f` (with index shifted by
  `n = i + 1 : ℕ`), proving the exact commutation relation
  `viraOp m (viraOp n f) - viraOp n (viraOp m f) = ((m : ℂ) - (n : ℂ)) • viraOp (m + n - 1) f`
  for all `m, n : ℕ` (with `1 ≤ m + n`, matching `i, j ≥ -1`).
- In any `ℚ`-algebra `R` (not necessarily commutative, matching differential operators
  `z ∘ ∂_z ∘ z + R` and `z`), `evenPolyOp R A B m` represents
  `½ ((A - ν B)^m + (A + ν B)^m) ∈ Polynomial R`, proved even (`ν ↦ -ν` leaves it invariant),
  with value `A^m` at `ν = 0`, vanishing odd coefficients, and exact expansion over
  `j ∈ Finset.range (m / 2 + 1)`.
- For `m` variables `Fin n × ℕ`, the jet derivation `jetDeriv f = ∑ w_{α,k+1} ∂_{w_{α,k}} f`
  raises weighted degree (`deg w_{α,k} = k`) of every monomial by `+1`.

Not stated:
- Frobenius manifolds, Givental quantization, tau-structures, genus expansion (Theorem `H`),
  integrability of the `L`-deformed and Virasoro-like hierarchies (Theorems `ab`, `B-o`, and
  Corollary), and the universality conjecture for the Riemann-Hopf hierarchy.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2511_06984

noncomputable def viraOp (n : ℕ) (f : Polynomial ℂ) : Polynomial ℂ :=
  -(Polynomial.X ^ n * Polynomial.derivative f)

noncomputable def evenPolyOp {R : Type} [Ring R] [Algebra ℚ R] (A B : R) (m : ℕ) : Polynomial R :=
  ((1 / 2 : ℚ) • ((Polynomial.C A - Polynomial.C B * Polynomial.X) ^ m +
                  (Polynomial.C A + Polynomial.C B * Polynomial.X) ^ m))

def monoWeight {n : ℕ} (d : (Fin n × ℕ) →₀ ℕ) : ℕ :=
  d.sum (fun v e => v.2 * e)

noncomputable def jetDeriv (n : ℕ) (R : Type) [CommRing R] :
    Derivation R (MvPolynomial (Fin n × ℕ) R) (MvPolynomial (Fin n × ℕ) R) :=
  MvPolynomial.mkDerivation R (fun v : Fin n × ℕ => MvPolynomial.X (v.1, v.2 + 1))

def MainClaim : Prop :=
  (∀ (m n : ℕ) (f : Polynomial ℂ),
    1 ≤ m + n →
    viraOp m (viraOp n f) - viraOp n (viraOp m f) =
      ((m : ℂ) - (n : ℂ)) • viraOp (m + n - 1) f) ∧
  (∀ (R : Type) [Ring R] [Algebra ℚ R] (A B : R) (m : ℕ),
    (evenPolyOp A B m).comp (-Polynomial.X) = evenPolyOp A B m ∧
    (evenPolyOp A B m).eval 0 = A ^ m ∧
    (∀ k : ℕ, Odd k → (evenPolyOp A B m).coeff k = 0) ∧
    (evenPolyOp A B m).natDegree ≤ m ∧
    evenPolyOp A B m =
      ∑ j ∈ Finset.range (m / 2 + 1),
        Polynomial.C ((evenPolyOp A B m).coeff (2 * j)) * Polynomial.X ^ (2 * j)) ∧
  (∀ (n : ℕ) (R : Type) [CommRing R] (w : ℕ) (f : MvPolynomial (Fin n × ℕ) R),
    (∀ d ∈ f.support, monoWeight d = w) →
    ∀ e ∈ (jetDeriv n R f).support, monoWeight e = w + 1)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2511_06984
