import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Normalized Mahler equations and regular orbit points

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1.R1.H1`, the lifting
step at large points of the diagonal orbit in the common-order purity theorem of
B. Adamczewski and C. Faverjon, Mahler's method in several variables and finite automata,
arXiv:2012.08283, Sections 2 and 10.

The lifting theorem of Philippon and Adamczewski-Faverjon applies at regular points of a
Mahler system. For a scalar equation `sum_j P_j(z) F(z ^ (q ^ j)) = 0` with `P_0 ≠ 0`, a
point `β` is regular when no nonzero coefficient polynomial vanishes at any `β ^ (q ^ n)`.
1. `H1` (lifting at regular points): for normalized equations (`P_0 ≠ 0`), every algebraic
   relation among the values at a regular orbit point `α ^ (q ^ N)` lifts to a functional
   relation on the polydisc with nonzero specialization.
2. `H2` (normalization): a bounded natural power series that satisfies a nontrivial scalar
   `q`-Mahler equation satisfies one with nonzero constant-shift coefficient `P_0`
   (split each coefficient by residues of exponents modulo `q` and shift down).

`main` proves inside the file that every point `α ^ (q ^ N)` with `N` large is regular:
a nonzero rational polynomial has finitely many roots, and `k ↦ α ^ (q ^ k)` is injective.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- Lifting of algebraic relations at regular points `α ^ (q ^ N)` of the diagonal orbit,
for normalized scalar Mahler equations. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ) (α : ι → ℚ) (a : ι → ℕ → ℕ),
    let F := fun i (z : ℝ) => ∑' n : ℕ, (a i n : ℝ) * z ^ n
    2 ≤ q → (∀ i, 0 < α i ∧ α i < 1) →
    (∀ (c : (ι → ℕ) → ℂ), (∃ m, c m ≠ 0) → ∀ L : ℕ,
      Summable (fun m => ‖c m‖ * (∏ i, (α i : ℝ) ^ m i) ^ L) →
      ∀ᶠ n : ℕ in atTop, (∑' m, (∏ i, (α i : ℝ) ^ m i) ^ (q ^ n) • c m) ≠ 0) →
    (∀ i, ∃ B : ℕ, ∀ n, a i n ≤ B) →
    ∀ (m : ι → ℕ) (P : ∀ i, Fin (m i + 1) → Polynomial ℚ),
    (∀ i, P i 0 ≠ 0) →
    (∀ i, ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P i j) * F i (z ^ (q ^ j.val)) = 0) →
    (∀ i, Transcendental ℚ (F i (α i))) →
    ∀ N : ℕ,
      (∀ i j (n : ℕ), P i j ≠ 0 → (P i j).eval (α i ^ (q ^ (N + n))) ≠ 0) →
      ∀ P' : MvPolynomial ι ℚ, P' ≠ 0 →
        MvPolynomial.aeval (fun i => F i ((α i ^ (q ^ N) : ℚ) : ℝ)) P' = 0 →
        ∃ Q : MvPolynomial (ι ⊕ ι) ℚ,
          (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
            MvPolynomial.aeval (Sum.elim z (fun i => F i (z i))) Q = 0) ∧
          MvPolynomial.aeval
            (Sum.elim (fun i => MvPolynomial.C (α i ^ (q ^ N))) MvPolynomial.X) Q ≠ 0

/-- Normalization of a nontrivial scalar Mahler equation to one with `P_0 ≠ 0`. -/
def H2 : Prop :=
  ∀ (q : ℕ) (a : ℕ → ℕ),
    let F := fun (z : ℝ) => ∑' n : ℕ, (a n : ℝ) * z ^ n
    2 ≤ q → (∃ B : ℕ, ∀ n, a n ≤ B) →
    (∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), (∃ j, P j ≠ 0) ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0) →
    ∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), P 0 ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0

/-- A nonzero rational polynomial vanishes at only finitely many points of the orbit
`α ^ (q ^ k)`, so the tail of the orbit avoids its roots. -/
private lemma eventually_avoid {q : ℕ} (hq : 2 ≤ q) {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1)
    {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, p.eval (x ^ (q ^ (N + n))) ≠ 0 := by
  have hmono : StrictMono (fun k : ℕ => q ^ k) := fun k l hkl =>
    Nat.pow_lt_pow_right (by omega) hkl
  have hanti : StrictAnti (fun k : ℕ => x ^ (q ^ k)) := fun k l hkl =>
    pow_lt_pow_right_of_lt_one₀ hx0 hx1 (hmono hkl)
  have hev : ∀ᶠ k : ℕ in atTop, ¬ p.IsRoot (x ^ (q ^ k)) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hanti.injective.tendsto_cofinite.eventually (Polynomial.eventually_cofinite_not_isRoot hp)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  exact eventually_atTop.2 ⟨K, fun N hN n => hK (N + n) (by omega)⟩

theorem main : H1 → H2 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 ι _ q α a F hq hα horbit hbdd hscalar htrans
  have hnorm : ∀ i, ∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), P 0 ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F i (z ^ (q ^ j.val)) = 0 :=
    fun i => h2 q (a i) hq (hbdd i) (hscalar i)
  choose m P hP0 hPeq using hnorm
  have hreg : ∀ᶠ N : ℕ in atTop,
      ∀ i j (n : ℕ), P i j ≠ 0 → (P i j).eval (α i ^ (q ^ (N + n))) ≠ 0 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hz : P i j = 0
    · exact Eventually.of_forall fun N n h => absurd hz h
    · filter_upwards [eventually_avoid hq (hα i).1 (hα i).2 hz] with N hN n _
      exact hN n
  filter_upwards [hreg] with N hN
  exact h1 ι q α a hq hα horbit hbdd m P hP0 hPeq htrans N hN

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H1_R1
