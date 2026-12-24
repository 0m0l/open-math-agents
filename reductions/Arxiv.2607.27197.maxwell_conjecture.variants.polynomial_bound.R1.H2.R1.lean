import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1

/-! Reduction of balanced off-plane equilibria by sign count and affine balance. -/

open scoped BigOperators Classical
open Arxiv.«2607.27197»

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3))),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ¬ Collinear ℝ (Set.range a) → affineSpan ℝ (Set.range a) ≠ ⊤ →
    ((Finset.univ.filter (fun j => 0 < q j)).card ≤ 1 ∨
      (Finset.univ.filter (fun j => q j < 0)).card ≤ 1) →
    ({x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
      (∑ j, q j / ‖x - a j‖^3) = 0 ∧
      (∑ j, (q j / ‖x - a j‖^3) • a j) = 0}).encard ≤ 2

def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3))),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ¬ Collinear ℝ (Set.range a) → affineSpan ℝ (Set.range a) ≠ ⊤ →
    2 ≤ (Finset.univ.filter (fun j => 0 < q j)).card →
    2 ≤ (Finset.univ.filter (fun j => q j < 0)).card →
    (∃ w : Fin n → ℝ, (∀ j, 0 < w j * q j) ∧
      (∑ j, w j) = 0 ∧ (∑ j, w j • a j) = 0) →
    ({x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
      (∑ j, q j / ‖x - a j‖^3) = 0 ∧
      (∑ j, (q j / ‖x - a j‖^3) • a j) = 0}).encard ≤ (C * n ^ d : ℕ)

lemma signedBalance_of_mem {n : ℕ} (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3)))
    (hq : ∀ j, q j ≠ 0) {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ {x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
      (∑ j, q j / ‖x - a j‖^3) = 0 ∧
      (∑ j, (q j / ‖x - a j‖^3) • a j) = 0}) :
    (∃ w : Fin n → ℝ, (∀ j, 0 < w j * q j) ∧
      (∑ j, w j) = 0 ∧ (∑ j, w j • a j) = 0) := by
  refine ⟨fun j => q j / ‖x - a j‖^3, ?_, hx.2.2.1, hx.2.2.2⟩
  intro j
  have hxa : x ≠ a j := fun h => hx.1.1 ⟨j, h.symm⟩
  have hd : 0 < ‖x - a j‖^3 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxa)) _
  have hnum : 0 < q j * q j := mul_self_pos.mpr (hq j)
  have hp := div_pos hnum hd
  simpa only [div_mul_eq_mul_div] using hp

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨C, d, h2⟩ := h2
  refine ⟨2 + C, d, ?_⟩
  intro n hn q a hi hq hnd hcol hspan
  by_cases hsmall : (Finset.univ.filter (fun j => 0 < q j)).card ≤ 1 ∨
      (Finset.univ.filter (fun j => q j < 0)).card ≤ 1
  · have hbound := h1 n hn q a hi hq hnd hcol hspan hsmall
    refine hbound.trans ?_
    have hp : 1 ≤ n ^ d := Nat.one_le_pow d n hn
    have hle : 2 ≤ (2 + C) * n ^ d := by nlinarith
    exact_mod_cast hle
  · have hp : 2 ≤ (Finset.univ.filter (fun j => 0 < q j)).card := by omega
    have hm : 2 ≤ (Finset.univ.filter (fun j => q j < 0)).card := by omega
    by_cases he : ({x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
      (∑ j, q j / ‖x - a j‖^3) = 0 ∧
      (∑ j, (q j / ‖x - a j‖^3) • a j) = 0}).Nonempty
    · obtain ⟨x, hx⟩ := he
      have hb := signedBalance_of_mem q a hq hx
      refine (h2 n hn q a hi hq hnd hcol hspan hp hm hb).trans ?_
      exact_mod_cast Nat.mul_le_mul_right (n ^ d) (show C ≤ 2 + C by omega)
    · have hzero : ({x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
      (∑ j, q j / ‖x - a j‖^3) = 0 ∧
      (∑ j, (q j / ‖x - a j‖^3) • a j) = 0} : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      simp [hzero]

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R1
