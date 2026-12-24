import Mathlib

/-!
# Galois Orbit Polyannulus Estimate (`lem:orbit-polyannulus`)

Source: https://arxiv.org/abs/2104.05842
Gal Binyamini, Harry Schmidt, and Andrei Yafaev, *Lower bounds for Galois orbits of special
points on Shimura varieties: a point-counting approach* (`main.tex`), Section 3,
Lemma `lem:orbit-polyannulus` (and the Weil-height inversion identity used in its proof).

What is stated:
1. (Chart pigeonhole and Markov-union-bound estimate on a single Galois orbit,
   Lemma `lem:orbit-polyannulus`.)
   Let `X : Type` be a type (representing points of `S(f, h)`), `O : Finset X` a nonempty finite
   set (representing a Galois orbit `𝒪_s`), `N ≥ 1` a number of charts, `B : Fin N → Set X`
   covering `O`, `k : ℕ`, `C h : ℝ` with `0 ≤ C`, `0 ≤ h`, and for each chart `α : Fin N`
   coordinate functions `x α : Fin k → X → ℂ` satisfying on `O_α := O.filter (· ∈ B α)`:
   - `∀ s ∈ O_α, ∀ i : Fin k, 0 < ‖x α i s‖ ∧ ‖x α i s‖ < 1`, and
   - `∀ i : Fin k, ∑ s ∈ O_α, (-Real.log ‖x α i s‖) ≤ C * (O.card : ℝ) * h`.
   Setting `ε := Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h))`, there exists a chart `α : Fin N`
   such that at least `O.card / (2 * N)` points (exact integer form:
   `O.card ≤ 2 * N * good.card`) of `O_α` satisfy `∀ i : Fin k, ε < ‖x α i s‖ ∧ ‖x α i s‖ < 1`.
   (Note: in the proof, `O` nonempty and `k ≥ 1` with the strict bound `‖x‖ < 1` automatically
   ensure `0 < C * h`.)
2. (Symmetric local-height bound for `h(x) = h(1/x)`.)
   For any nonzero `z : ℂ`, `max 0 (Real.log ‖z⁻¹‖) = max 0 (-Real.log ‖z‖)`, and for any finite
   subset `A ⊆ O` and `f : X → ℂ` with `∀ s ∈ A, f s ≠ 0` and `∀ s ∈ A, ‖f s‖ ≤ 1`,
   `∑ s ∈ A, (-Real.log ‖f s‖) ≤ ∑ s ∈ O, max 0 (Real.log ‖(f s)⁻¹‖)`.
3. (Global `S(f, h)` partition corollary.)
   If a finite set `S : Finset X` is partitioned into disjoint nonempty orbits `O j` (`j : ι`),
   each satisfying the hypothesis of (1) with a common `ε := Real.exp (-(2 * k * N * C * h))`,
   then:
   - at least `|S| / (2 * N)` points of `S` lie in the union over charts `α : Fin N` of the
     polyannuli `A_{ε, α}`, and
   - there exists a single chart `α : Fin N` whose polyannulus contains at least
     `|S| / (2 * N²)` points of `S` (`S.card ≤ 2 * N * N * (S.filter (· ∈ goodSet α)).card`).
   (Honest note: the paper states a single-chart fraction `1 / (2N)` for `S(f, h)` after proving
   it for each individual Galois orbit `𝒪_s`; summing per-orbit estimates directly yields
   `1 / (2N)` in the union of charts and `1 / (2N²)` in a single chart.)

Not stated:
- Shimura varieties, Galois actions, Weil heights on projective space, o-minimal point counting
  (`thm:point-counting`), the André-Oort conjecture (`thm:AO-S`), and the construction of
  analytic leaves (`lem:leaf-growth`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2104_05842

open scoped BigOperators Classical

def MainClaim : Prop :=
  (∀ (X : Type) (O : Finset X) (N k : ℕ) (hN : 1 ≤ N)
      (B : Fin N → Set X)
      (x : Fin N → Fin k → X → ℂ) (C h : ℝ),
      O.Nonempty →
      0 ≤ C → 0 ≤ h →
      (∀ s ∈ O, ∃ α : Fin N, s ∈ B α) →
      (∀ α : Fin N, ∀ s ∈ O.filter (· ∈ B α), ∀ i : Fin k,
        0 < ‖x α i s‖ ∧ ‖x α i s‖ < 1) →
      (∀ α : Fin N, ∀ i : Fin k,
        ∑ s ∈ O.filter (· ∈ B α), (-Real.log ‖x α i s‖) ≤ C * (O.card : ℝ) * h) →
      let ε : ℝ := Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h))
      ∃ α : Fin N,
        let good := (O.filter (· ∈ B α)).filter (fun s => ∀ i : Fin k, ε < ‖x α i s‖ ∧ ‖x α i s‖ < 1)
        O.card ≤ 2 * N * good.card) ∧
  (∀ (X : Type) (O A : Finset X) (f : X → ℂ),
      A ⊆ O →
      (∀ s ∈ A, f s ≠ 0 ∧ ‖f s‖ ≤ 1) →
      (∀ z : ℂ, max 0 (Real.log ‖z⁻¹‖) = max 0 (-Real.log ‖z‖)) ∧
      ∑ s ∈ A, (-Real.log ‖f s‖) ≤ ∑ s ∈ O, max 0 (Real.log ‖(f s)⁻¹‖)) ∧
  (∀ (X ι : Type) [Fintype ι] (S : Finset X) (O : ι → Finset X)
      (N k : ℕ) (hN : 1 ≤ N)
      (B : Fin N → Set X)
      (x : Fin N → Fin k → X → ℂ) (C h : ℝ),
      0 ≤ C → 0 ≤ h →
      (Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) O) →
      Finset.univ.biUnion O = S →
      (∀ j : ι, (O j).Nonempty) →
      (∀ s ∈ S, ∃ α : Fin N, s ∈ B α) →
      (∀ α : Fin N, ∀ s ∈ S.filter (· ∈ B α), ∀ i : Fin k,
        0 < ‖x α i s‖ ∧ ‖x α i s‖ < 1) →
      (∀ j : ι, ∀ α : Fin N, ∀ i : Fin k,
        ∑ s ∈ (O j).filter (· ∈ B α), (-Real.log ‖x α i s‖) ≤ C * ((O j).card : ℝ) * h) →
      let ε : ℝ := Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h))
      let inPoly (α : Fin N) (s : X) : Prop := s ∈ B α ∧ ∀ i : Fin k, ε < ‖x α i s‖ ∧ ‖x α i s‖ < 1
      S.card ≤ 2 * N * (S.filter (fun s => ∃ α : Fin N, inPoly α s)).card ∧
      ∃ α : Fin N, S.card ≤ 2 * N * N * (S.filter (fun s => inPoly α s)).card)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2104_05842
