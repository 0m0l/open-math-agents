import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card

/-! # Spatial Maxwell equilibria and reflection-symmetric unit-slope sums

A polynomial count for regular critical points on the reflection-fixed hyperplane of
the five-dimensional unit ball suffices, using a finite-sample lift of spatial equilibria.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3

open Arxiv.«2607.27197» InnerProductSpace
open scoped BigOperators ENat

/-- A polynomial count for regular critical points on the fixed hyperplane of a reflected
pair sum of inverse square roots of positive unit-slope affine profiles. -/
def H1 : Prop :=
  let B₄ := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
  let B₅ := WithLp 2 (B₄ × ℝ)
  ∃ D d : ℕ, ∀ (k : ℕ) (w : Fin k → ℝ) (c : Fin k → B₄), (∀ i, ‖c i‖ < 1) →
    let U (y : B₅) : ℝ := ∑ i : Fin k × Bool,
      (w i.1 / 2) * (1 - inner ℝ (WithLp.toLp 2 (c i.1,
        if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2) else -Real.sqrt (1 - ‖c i.1‖ ^ 2))) y) ^ (-(1 / 2) : ℝ)
    {y : B₅ | ‖y‖ < 1 ∧ y.snd = 0 ∧ fderiv ℝ U y = 0 ∧
      (fderiv ℝ (fderiv ℝ U) y).IsInvertible}.encard ≤ (D * k ^ d : ℕ)

/-- Any finite regular sample of spatial equilibria lifts to distinct regular critical
points on the fixed hyperplane of a reflected sum with at most `n + 231` pairs. -/
def H2 : Prop :=
  let X := EuclideanSpace ℝ (Fin 3)
  let B₄ := WithLp 2 (ℝ × X)
  let B₅ := WithLp 2 (B₄ × ℝ)
  ∀ (n : ℕ) {κ : Type} [Fintype κ] (q : Fin n → ℝ) (a : Fin n → X) (x : κ ↪ X),
    (∀ j, x j ∈ equilibria q a) → (∀ j, HasNondegenerateHessianAt (potential q a) (x j)) →
    ∃ (w : Fin (n + 231) → ℝ) (c : Fin (n + 231) → B₄) (b : κ ↪ B₅), (∀ i, ‖c i‖ < 1) ∧
      let U (y : B₅) : ℝ := ∑ i : Fin (n + 231) × Bool,
        (w i.1 / 2) * (1 - inner ℝ (WithLp.toLp 2 (c i.1,
          if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2) else -Real.sqrt (1 - ‖c i.1‖ ^ 2))) y) ^ (-(1 / 2) : ℝ)
      ∀ j, ‖b j‖ < 1 ∧ (b j).snd = 0 ∧ fderiv ℝ U (b j) = 0 ∧
        (fderiv ℝ (fderiv ℝ U) (b j)).IsInvertible

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1.H3 := by
  classical
  intro hPoly hLift
  obtain ⟨D, d, hCount⟩ := hPoly
  refine ⟨D * 232 ^ d, d, ?_⟩
  intro n hn q a _ _ hNondegenerate _
  let K := D * 232 ^ d * n ^ d
  let E := equilibria q a
  change E.encard ≤ (K : ℕ∞)
  by_contra! hTooMany
  have hSucc : ((K + 1 : ℕ) : ℕ∞) ≤ E.encard := by
    rw [Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff]
    exact hTooMany
  obtain ⟨s, hs, hCard⟩ := Set.exists_subset_encard_eq hSucc
  let _ : Fintype s := (Set.finite_of_encard_eq_coe hCard).fintype
  let x : s ↪ EuclideanSpace ℝ (Fin 3) := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨w, c, b, hSlope, hMarks⟩ := hLift n q a x (fun j => hs j.property)
    (fun j => hNondegenerate (x j) (hs j.property))
  let B₄ := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
  let B₅ := WithLp 2 (B₄ × ℝ)
  let U (y : B₅) : ℝ := ∑ i : Fin (n + 231) × Bool,
    (w i.1 / 2) * (1 - inner ℝ (WithLp.toLp 2 (c i.1,
      if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2) else -Real.sqrt (1 - ‖c i.1‖ ^ 2))) y) ^ (-(1 / 2) : ℝ)
  let fixedCriticals : Set B₅ := {y | ‖y‖ < 1 ∧ y.snd = 0 ∧ fderiv ℝ U y = 0 ∧
    (fderiv ℝ (fderiv ℝ U) y).IsInvertible}
  let emb : s ↪ fixedCriticals :=
    ⟨fun i => ⟨b i, hMarks i⟩, fun _ _ heq => b.injective (congrArg Subtype.val heq)⟩
  have hCardBound : fixedCriticals.encard ≤ (D * (n + 231) ^ d : ℕ) := hCount (n + 231) w c hSlope
  have hNat : D * (n + 231) ^ d ≤ K := by
    calc
      D * (n + 231) ^ d ≤ D * (232 * n) ^ d := by
        gcongr
        omega
      _ = K := by simp [K, mul_pow, mul_assoc]
  have hBound : ((K + 1 : ℕ) : ℕ∞) ≤ (K : ℕ∞) := by
    rw [← hCard]
    exact emb.encard_le.trans (hCardBound.trans (by exact_mod_cast hNat))
  exact (by omega : ¬ K + 1 ≤ K) (by exact_mod_cast hBound)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3
