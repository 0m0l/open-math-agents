import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Descent along the diagonal orbit: from lifting to algebraic independence

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1.R1.H2`, the descent step
(Lemma 10.1) in the common-order purity theorem of B. Adamczewski and C. Faverjon,
Mahler's method in several variables and finite automata, arXiv:2012.08283, Section 10.

The target asks: lifting of algebraic relations at the orbit point `β = α ^ (q ^ N)` gives
lifting at `α`. A lift `Q` is a functional relation in separated variables whose
specialization at the point is nonzero. Because each `F i` is a transcendental function,
no such nonzero `Q` exists. So lifting at a point is the same as algebraic independence of
the values at that point, and the target is a statement about algebraic independence only.
1. `H1` (function transcendence): a power series with bounded natural coefficients whose
   value at a rational point of `(0, 1)` is transcendental satisfies no nonzero rational
   polynomial relation with `z` on `(-1, 1)`.
2. `H2` (separated variables): if each `F i` is transcendental over `ℚ(z)`, the functions
   `F i (z i)` in separate variables satisfy no nonzero polynomial relation over `ℚ[z]`
   on the polydisc.
3. `H3` (transfer of algebraic independence along the orbit): for Mahler data with an
   admissible orbit and transcendental values at `α`, algebraic independence of the values
   at `α ^ (q ^ N)` gives algebraic independence of the values at `α`.

`main` proves in this file that the lifting hypothesis at `β` gives algebraic independence
at `β` (by `H1` and `H2`, every lift is zero, so no nonzero relation exists at `β`). Then
`H3` gives algebraic independence at `α`, so the target premise `P (F (α)) = 0` with
`P ≠ 0` never occurs.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- A bounded natural power series with a transcendental value at a rational
point of `(0, 1)` is transcendental over `ℚ(z)` as a function on `(-1, 1)`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (α : ℚ), (∃ B : ℕ, ∀ n, a n ≤ B) → 0 < α → α < 1 →
    Transcendental ℚ (∑' n : ℕ, (a n : ℝ) * (α : ℝ) ^ n) →
    ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.aeval ![z, ∑' n : ℕ, (a n : ℝ) * z ^ n] R = 0) → R = 0

/-- Bounded natural power series that are each transcendental over `ℚ(z)` are
algebraically independent over `ℚ[z]` when evaluated in separate variables. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (a : ι → ℕ → ℕ),
    let F := fun i (z : ℝ) => ∑' n : ℕ, (a i n : ℝ) * z ^ n
    (∀ i, ∃ B : ℕ, ∀ n, a i n ≤ B) →
    (∀ i, ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.aeval ![z, F i z] R = 0) → R = 0) →
    ∀ Q : MvPolynomial (ι ⊕ ι) ℚ,
      (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
        MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) →
      Q = 0

/-- Transfer of algebraic independence along the diagonal orbit: algebraic independence
of the values at `α ^ (q ^ N)` gives algebraic independence of the values at `α`. -/
def H3 : Prop :=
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
      AlgebraicIndependent ℚ (fun i => F i ((α i ^ (q ^ N) : ℚ) : ℝ)) →
      AlgebraicIndependent ℚ (fun i => F i (α i))

theorem main : H1 → H2 → H3 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 ι _ q α a F hq hα horbit hbdd hscalar htrans N hlift P hP hPeval
  -- Each `F i` is a transcendental function.
  have hft : ∀ i, ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.aeval ![z, F i z] R = 0) → R = 0 :=
    fun i => h1 (a i) (α i) (hbdd i) (hα i).1 (hα i).2 (htrans i)
  -- Lifting at `β = α ^ (q ^ N)` gives algebraic independence at `β`.
  have hindβ : AlgebraicIndependent ℚ (fun i => F i ((α i ^ (q ^ N) : ℚ) : ℝ)) := by
    rw [algebraicIndependent_iff]
    intro P' hP'
    by_contra hne
    obtain ⟨Q, hQ, hspec⟩ := hlift P' hne hP'
    have hQ0 : Q = 0 := h2 ι a hbdd hft Q hQ
    apply hspec
    rw [hQ0, map_zero]
  -- Transfer to `α`.
  have hindα : AlgebraicIndependent ℚ (fun i => F i (α i)) :=
    h3 ι q α a hq hα horbit hbdd hscalar htrans N hindβ
  exact absurd ((algebraicIndependent_iff.mp hindα) P hPeval) hP

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1
