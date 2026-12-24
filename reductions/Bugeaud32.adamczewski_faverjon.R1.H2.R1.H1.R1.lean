import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Lifting and separated variables for common-order Mahler purity

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1`, the common-order
case of the first purity theorem of B. Adamczewski and C. Faverjon,
Mahler's method in several variables and finite automata, arXiv:2012.08283,
Sections 2 and 10.

The proof of purity in that paper has the following shape.
1. `H1` (lifting): every algebraic relation over the rationals among the values
   `F i (α i)` lifts to a polynomial relation `Q (z, X)` over the rationals that
   holds identically on the open unit polydisc along `X i = F i (z i)`, and whose
   specialization `Q (α, X)` at the point is a nonzero polynomial.
   This is the multivariate lifting theorem behind Theorem 1.1(i), applied on the
   diagonal orbit of `α` with the admissibility hypothesis of the parent step.
2. `H2` (function transcendence): a power series with bounded natural coefficients
   whose value at a rational point of `(0, 1)` is transcendental satisfies no
   nonzero polynomial relation with rational coefficients on `(-1, 1)`.
3. `H3` (separated variables): if each `F i` is transcendental over `ℚ(z)`, the
   functions `F i (z i)` in separate variables `z i` satisfy no nonzero polynomial
   relation over `ℚ[z]` on the polydisc.

`main` assembles these three facts: the lifted relation must vanish by `H2` and
`H3`, so its specialization vanishes, a contradiction.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- Lifting of algebraic relations among the values to functional relations
on the polydisc whose specialization at the point is nonzero. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ) (α : ι → ℚ) (a : ι → ℕ → ℕ),
    let F := fun i (z : ℝ) => ∑' n : ℕ, (a i n : ℝ) * z ^ n
    2 ≤ q → (∀ i, 0 < α i ∧ α i < 1) →
    (∀ (c : (ι → ℕ) → ℂ), (∃ m, c m ≠ 0) → ∀ L : ℕ,
      Summable (fun m => ‖c m‖ * (∏ i, (α i : ℝ) ^ m i) ^ L) →
      ∀ᶠ n : ℕ in atTop, (∑' m, (∏ i, (α i : ℝ) ^ m i) ^ (q ^ n) • c m) ≠ 0) →
    (∀ i, ∃ B : ℕ, ∀ n, a i n ≤ B) →
    (∀ i, ∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), (∃ j, P j ≠ 0) ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F i (z ^ (q ^ j.val)) = 0) →
    (∀ i, Transcendental ℚ (F i (α i))) →
    ∀ P : MvPolynomial ι ℚ, P ≠ 0 → MvPolynomial.aeval (fun i => F i (α i)) P = 0 →
      ∃ Q : MvPolynomial (ι ⊕ ι) ℚ,
        (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
          MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) ∧
        MvPolynomial.aeval
          (Sum.elim (fun i => MvPolynomial.C (α i)) MvPolynomial.X) Q ≠ 0

/-- A bounded natural power series with a transcendental value at a rational
point of `(0, 1)` is transcendental over `ℚ(z)` as a function on `(-1, 1)`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (α : ℚ), (∃ B : ℕ, ∀ n, a n ≤ B) → 0 < α → α < 1 →
    Transcendental ℚ (∑' n : ℕ, (a n : ℝ) * (α : ℝ) ^ n) →
    ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.aeval ![z, ∑' n : ℕ, (a n : ℝ) * z ^ n] R = 0) → R = 0

/-- Bounded natural power series that are each transcendental over `ℚ(z)` are
algebraically independent over `ℚ[z]` when evaluated in separate variables. -/
def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (a : ι → ℕ → ℕ),
    let F := fun i (z : ℝ) => ∑' n : ℕ, (a i n : ℝ) * z ^ n
    (∀ i, ∃ B : ℕ, ∀ n, a i n ≤ B) →
    (∀ i, ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.aeval ![z, F i z] R = 0) → R = 0) →
    ∀ Q : MvPolynomial (ι ⊕ ι) ℚ,
      (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
        MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) →
      Q = 0

theorem main : H1 → H2 → H3 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1.H1 := by
  intro h1 h2 h3 ι _ q α a F hq hα horbit hbdd hscalar htrans
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  obtain ⟨Q, hQ, hspec⟩ := h1 ι q α a hq hα horbit hbdd hscalar htrans P hne hP
  have hft : ∀ i, ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.aeval ![z, F i z] R = 0) → R = 0 :=
    fun i => h2 (a i) (α i) (hbdd i) (hα i).1 (hα i).2 (htrans i)
  have hQ0 : Q = 0 := h3 ι a hbdd hft Q hQ
  apply hspec
  rw [hQ0, map_zero]

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1
