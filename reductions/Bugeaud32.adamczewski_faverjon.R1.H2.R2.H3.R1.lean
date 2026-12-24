import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Lifting and separated variables for common-order regular Mahler purity

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3`, the common-order
purity step of B. Adamczewski and C. Faverjon, Mahler's method in several
variables and finite automata, arXiv:2012.08283, Theorems 1.5 and 2.1.

For each coordinate `i`, write `G i z = ∑ t, w i t * ∑' l, c i t l * z ^ l`, a rational
linear combination of the regular first-order `q`-Mahler basis series. The values
are `G i (β i)`.
1. `H1` (lifting at regular points): every nonzero algebraic relation over the
   rationals among the values `G i (β i)` lifts to a polynomial relation
   `R (z, X)` over the rationals that holds identically on the open unit polydisc
   along `X i = G i (z i)`, and whose specialization `R (β, X)` at the point is a
   nonzero polynomial. This is the multivariate lifting theorem at a regular point
   with multiplicatively independent coordinates.
2. `H2` (function transcendence): such a combination with transcendental value at
   a rational point of `(0, 1)` satisfies no nonzero rational polynomial relation
   with `z` on `(-1, 1)`.
3. `H3` (separated variables): if each `G i` is transcendental over `ℚ(z)`, the
   functions `G i (z i)` in separate variables satisfy no nonzero polynomial relation
   over `ℚ[z]` on the polydisc.

`main` assembles these: the lifted relation vanishes by `H2` and `H3`, so its
specialization vanishes, a contradiction.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- Lifting of algebraic relations among the regular values to functional relations
on the polydisc whose specialization at the point is nonzero. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ), 2 ≤ q →
    ∀ (n B' : ι → ℕ) (β : ι → ℚ)
      (c : ∀ i : ι, Fin (n i) → ℕ → ℕ)
      (w : ∀ i : ι, Fin (n i) → ℚ)
      (Q : ι → Polynomial ℚ)
      (A : ∀ i : ι, Matrix (Fin (n i)) (Fin (n i)) (Polynomial ℚ)),
      (∀ i, 0 < β i ∧ β i < 1) →
      LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) →
      (∀ (coeff : (ι → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
        Summable (fun e : ι → ℕ => ‖coeff e‖ * (∏ i : ι, (β i : ℝ) ^ e i) ^ L) →
        ∀ᶠ l : ℕ in Filter.atTop,
          (∑' e : ι → ℕ, (∏ i : ι, (β i : ℝ) ^ e i) ^ (q ^ l) • coeff e) ≠ 0) →
      (∀ i t l, c i t l ≤ B' i) →
      (∀ i (P : Fin (n i) → Polynomial ℚ),
        (∀ z : ℝ, |z| < 1 →
          ∑ t : Fin (n i), (Polynomial.aeval z (P t)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) = 0) →
        ∀ t : Fin (n i), P t = 0) →
      (∀ i (t : Fin (n i)) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z (Q i)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) =
          ∑ u : Fin (n i), (Polynomial.aeval z (A i t u)) * (∑' l : ℕ, (c i u l : ℝ) * (z ^ q) ^ l)) →
      (∀ i (l : ℕ),
        Polynomial.eval ((β i) ^ (q ^ l)) (Q i) ≠ 0 ∧
        Polynomial.eval ((β i) ^ (q ^ l)) (A i).det ≠ 0) →
      (∀ i, Transcendental ℚ
        (∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (β i : ℝ) ^ l)) →
      ∀ P : MvPolynomial ι ℚ, P ≠ 0 →
        MvPolynomial.aeval
          (fun i : ι => ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (β i : ℝ) ^ l) P = 0 →
        ∃ R : MvPolynomial (ι ⊕ ι) ℚ,
          (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
            MvPolynomial.aeval (Sum.elim z
              (fun i => ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (z i) ^ l)) R = 0) ∧
          MvPolynomial.aeval
            (Sum.elim (fun i => MvPolynomial.C (β i)) MvPolynomial.X) R ≠ 0

/-- A rational combination of bounded natural power series with a transcendental
value at a rational point of `(0, 1)` is transcendental over `ℚ(z)` on `(-1, 1)`. -/
def H2 : Prop :=
  ∀ (m B : ℕ) (c : Fin m → ℕ → ℕ) (w : Fin m → ℚ) (β : ℚ),
    (∀ t l, c t l ≤ B) → 0 < β → β < 1 →
    Transcendental ℚ (∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * (β : ℝ) ^ l) →
    ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.aeval ![z, ∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l] R = 0) →
      R = 0

/-- Rational combinations of bounded natural power series that are each transcendental
over `ℚ(z)` are algebraically independent over `ℚ[z]` when evaluated in separate variables. -/
def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (n B' : ι → ℕ)
    (c : ∀ i : ι, Fin (n i) → ℕ → ℕ) (w : ∀ i : ι, Fin (n i) → ℚ),
    (∀ i t l, c i t l ≤ B' i) →
    (∀ i, ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.aeval ![z, ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * z ^ l] R = 0) →
      R = 0) →
    ∀ R : MvPolynomial (ι ⊕ ι) ℚ,
      (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
        MvPolynomial.aeval (Sum.elim z
          (fun i => ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (z i) ^ l)) R = 0) →
      R = 0

theorem main : H1 → H2 → H3 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2.H3 := by
  intro h1 h2 h3 ι _ q hq n B' β c w Q A hβ hlog horbit hbd hind hmah hreg htr
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  obtain ⟨R, hR, hspec⟩ :=
    h1 ι q hq n B' β c w Q A hβ hlog horbit hbd hind hmah hreg htr P hne hP
  have hft : ∀ i, ∀ R' : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.aeval ![z, ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * z ^ l] R' = 0) →
      R' = 0 :=
    fun i => h2 (n i) (B' i) (c i) (w i) (β i) (hbd i) (hβ i).1 (hβ i).2 (htr i)
  have hR0 : R = 0 := h3 ι n B' c w hbd hft R hR
  apply hspec
  rw [hR0, map_zero]

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1
