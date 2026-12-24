import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Orbit transfer: one-variable descent and freeness of the tail fields

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3`, the transfer
of algebraic independence along the diagonal orbit (B. Adamczewski and C. Faverjon,
Mahler's method in several variables and finite automata, arXiv:2012.08283, Sections 2, 10).

The point `α` can be singular for the scalar Mahler equations, and the value `F i (α i)` is
in general not a function of the single value `F i (α i ^ (q ^ N))`: it involves the values
at several consecutive orbit points. The reduction therefore separates two facts.
1. `H1` (one-variable descent, no regularity assumed at `α`): for all large `N`, the value
   `F (α)` is a rational linear combination of finitely many tail values
   `F (α ^ (q ^ (N + j)))`, `j < M`.
2. `H2` (freeness of the tails, the first purity theorem at regular points): for all large
   `N`, elements taken from the rational spans of the tail values of the separate
   coordinates are algebraically independent as soon as each of them is transcendental.

`main` chooses one index `N` that serves all coordinates and applies `H2` to `F i (α i)`.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- One-variable descent: a Mahler value at a point of `(0, 1)`, singular or not, is a
rational linear combination of finitely many values on any far tail of its orbit. -/
def H1 : Prop :=
  ∀ (q : ℕ) (α : ℚ) (a : ℕ → ℕ),
    let F := fun (z : ℝ) => ∑' n : ℕ, (a n : ℝ) * z ^ n
    2 ≤ q → 0 < α → α < 1 →
    (∃ B : ℕ, ∀ n, a n ≤ B) →
    (∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), (∃ j, P j ≠ 0) ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ j.val)) = 0) →
    ∀ᶠ N : ℕ in atTop, ∃ (M : ℕ) (c : Fin M → ℚ),
      F (α : ℝ) = ∑ j, (c j : ℝ) * F ((α : ℝ) ^ (q ^ (N + j.val)))

/-- Freeness of the tails: far on an admissible orbit, transcendental rational combinations
of the tail values of the separate coordinates are algebraically independent. -/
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
    ∀ᶠ N : ℕ in atTop, ∀ (M : ι → ℕ) (c : ∀ i, Fin (M i) → ℚ),
      (∀ i, Transcendental ℚ
        (∑ j, (c i j : ℝ) * F i ((α i : ℝ) ^ (q ^ (N + j.val))))) →
      AlgebraicIndependent ℚ
        (fun i => ∑ j, (c i j : ℝ) * F i ((α i : ℝ) ^ (q ^ (N + j.val))))

theorem main : H1 → H2 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 ι _ q α a F hq hα horbit hbdd hscalar htrans _ _
  have e1 : ∀ᶠ N : ℕ in atTop, ∀ i, ∃ (M : ℕ) (c : Fin M → ℚ),
      F i (α i) = ∑ j, (c j : ℝ) * F i ((α i : ℝ) ^ (q ^ (N + j.val))) :=
    eventually_all.2 fun i =>
      h1 q (α i) (a i) hq (hα i).1 (hα i).2 (hbdd i) (hscalar i)
  obtain ⟨N, hN1, hN2⟩ := (e1.and (h2 ι q α a hq hα horbit hbdd hscalar)).exists
  choose M c hc using hN1
  have key := hN2 M c (fun i => (hc i) ▸ htrans i)
  have hfun : (fun i => F i (α i)) =
      fun i => ∑ j, (c i j : ℝ) * F i ((α i : ℝ) ^ (q ^ (N + j.val))) := funext hc
  rw [hfun]
  exact key

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
