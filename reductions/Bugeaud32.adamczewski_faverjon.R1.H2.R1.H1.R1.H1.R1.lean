import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Lifting at regular orbit points and descent along the orbit

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1`, the lifting step of
the common-order purity theorem of B. Adamczewski and C. Faverjon, Mahler's method in
several variables and finite automata, arXiv:2012.08283, Sections 2 and 10.

The proof in that paper lifts algebraic relations in two stages.
1. `H1` (lifting at regular points): the scalar Mahler equations have only finitely many
   singular points on the diagonal orbit of the point `α`. At every point `α ^ (q ^ N)`
   with `N` large, the orbit is regular and admissible, and the lifting theorem of
   Philippon and Adamczewski-Faverjon applies: each algebraic relation among the values
   `F i (α i ^ (q ^ N))` is the specialization of a polynomial relation `Q (z, X)` that
   holds identically along `X i = F i (z i)` on the open unit polydisc.
2. `H2` (descent along the orbit, Lemma 10.1): lifting at one point `α ^ (q ^ N)` of the
   orbit gives lifting at `α` itself, by iteration of the Mahler equations.

`main` takes a large regular index `N` from `H1` and transports it with `H2`.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- Lifting of algebraic relations at the points `α ^ (q ^ N)` of the diagonal orbit,
for all sufficiently large `N`. -/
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
    ∀ᶠ N : ℕ in atTop,
      ∀ P : MvPolynomial ι ℚ, P ≠ 0 →
        MvPolynomial.aeval (fun i => F i ((α i ^ (q ^ N) : ℚ) : ℝ)) P = 0 →
        ∃ Q : MvPolynomial (ι ⊕ ι) ℚ,
          (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
            MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) ∧
          MvPolynomial.aeval
            (Sum.elim (fun i => MvPolynomial.C (α i ^ (q ^ N))) MvPolynomial.X) Q ≠ 0

/-- Descent along the diagonal orbit: lifting at one point `α ^ (q ^ N)` gives lifting
at `α`. -/
def H2 : Prop :=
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
    ∀ N : ℕ,
      (∀ P : MvPolynomial ι ℚ, P ≠ 0 →
        MvPolynomial.aeval (fun i => F i ((α i ^ (q ^ N) : ℚ) : ℝ)) P = 0 →
        ∃ Q : MvPolynomial (ι ⊕ ι) ℚ,
          (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
            MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) ∧
          MvPolynomial.aeval
            (Sum.elim (fun i => MvPolynomial.C (α i ^ (q ^ N))) MvPolynomial.X) Q ≠ 0) →
      ∀ P : MvPolynomial ι ℚ, P ≠ 0 → MvPolynomial.aeval (fun i => F i (α i)) P = 0 →
        ∃ Q : MvPolynomial (ι ⊕ ι) ℚ,
          (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
            MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) ∧
          MvPolynomial.aeval
            (Sum.elim (fun i => MvPolynomial.C (α i)) MvPolynomial.X) Q ≠ 0

theorem main : H1 → H2 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 ι _ q α a F hq hα horbit hbdd hscalar htrans
  obtain ⟨N, hN⟩ := (h1 ι q α a hq hα horbit hbdd hscalar htrans).exists
  exact h2 ι q α a hq hα horbit hbdd hscalar htrans N hN

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1
