import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2
import Mathlib

/-!
H1 is the exact natural-ceiling criterion for a real lower bound on a
natural number. H2 uses the resulting integer threshold for the input
scale condition. Main applies H1 inside the original quantifiers and rules.
All other assumptions, constants, patch data, progression conditions and
gain conclusions are preserved. The polynomial-patch core remains open.
Original ceiling proof of weed1231 from PR 104909 reused with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2_H2_R1
open Finset Real MvPolynomial
open scoped BigOperators NNReal

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 0 < n → ∃ C : ℕ, 2 ≤ C ∧ ∃ ξ : ℝ, 0 < ξ ∧ ∀ p a : ℝ, 2 ≤ p → exp (-p) ≤ a →
  ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
  (∀ i, ⌈exp ((p + 2) ^ (C + 1))⌉₊ ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
  (∀ x ∈ Fintype.piFinset fun i => Ico (0 : ℤ) (N i), f x ∈ Set.Icc 0 1) →
  (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) →
  a * ((∏ i, N i : ℕ) : ℝ) ≤ ∑ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x →
  let c := (p + 2) ^ (C + 1)
  ∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ)
    (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ ∧
    d ≤ ⌊(p + 2) ^ C⌋₊ ∧ d + log (1 + L) ≤ c ∧
    exp (-c) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (1 + ξ) * a) *
      ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim (fun j => (x j : ℝ))
        fun j => (b (j.castLE i.2.le) : ℝ)) (P i)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2.H2 := by
  intro rounding core
  unfold H1 at rounding
  unfold H2 at core
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2.H2
  simpa only [← rounding] using core

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2_H2_R1
