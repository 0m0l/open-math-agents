import OMAReductions.R_oeis_a095689_R2_H1_R1
import Mathlib

-- Credit: @Zihanbubu
-- The reflection support and rectangle criterion are due to @theopavlove.
namespace OMA.R_oeis_a095689_R2_H1_R1_H2_R1

open Finset
open OMA.S_oeis_a095689 (A094870)
open scoped Classical

/-- No column of the upper off-diagonal support covers more than half the rows. -/
def H1 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
  let A := fun (n t : ℕ) => if n + N/K < t ∧
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i) = t + A094870 (n-2*i)
    then (1 : ℝ) else 0
  ∀ t ∈ Icc 1 (2*N), 2 * (∑ n ∈ Icc 1 N, A n t) ≤ (N : ℝ)

/-- The total positive part of the pair correlations of centered columns,
including the diagonal, is small. The entries are scaled by N. -/
def H2 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
  let A := fun (n t : ℕ) => if n + N/K < t ∧
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i) = t + A094870 (n-2*i)
    then (1 : ℝ) else 0
  let B := fun n t => (N : ℝ) * A n t - ∑ m ∈ Icc 1 N, A m t
  4 * (∑ t ∈ Icc 1 (2*N), ∑ u ∈ Icc 1 (2*N),
      max (∑ n ∈ Icc 1 N, B n t * B n u) 0) ≤ (N : ℝ)^2 * ((N/K : ℕ) : ℝ)^3

lemma energy (B : ℕ → ℕ → ℝ) (S T X Y : Finset ℕ) (hx : X ⊆ S) (hy : Y ⊆ T) :
    (∑ n ∈ X, (∑ t ∈ Y, B n t)^2) ≤
      ∑ t ∈ T, ∑ u ∈ T, max (∑ n ∈ S, B n t * B n u) 0 := by
  calc
    _ ≤ ∑ n ∈ S, (∑ t ∈ Y, B n t)^2 :=
      sum_le_sum_of_subset_of_nonneg hx (by intros; positivity)
    _ = ∑ t ∈ Y, ∑ u ∈ Y, ∑ n ∈ S, B n t * B n u := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun t _ => sum_comm)
    _ ≤ ∑ t ∈ Y, ∑ u ∈ Y, max (∑ n ∈ S, B n t * B n u) 0 :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ t ∈ Y, ∑ u ∈ T, max (∑ n ∈ S, B n t * B n u) 0 :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hy (by intros; exact le_max_right _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hy (by
      intros
      exact sum_nonneg fun _ _ => le_max_right _ _)

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2_H1_R1.H2 := by
  intro h₁ h₂ K hk
  obtain ⟨m, hm⟩ := h₁ K hk
  obtain ⟨l, hl⟩ := h₂ K hk
  refine ⟨max K (max m l), ?_⟩
  intro N hN X Y hx hy hX rect
  by_contra! hY
  let A  : ℕ → ℕ → ℝ := fun (n t : ℕ) => if n + N/K < t ∧
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i) = t + A094870 (n-2*i)
    then (1 : ℝ) else 0
  let B := fun n t => (N : ℝ) * A n t - ∑ m ∈ Icc 1 N, A m t
  have col : ∀ t ∈ Icc 1 (2*N), 2 * (∑ n ∈ Icc 1 N, A n t) ≤ (N : ℝ) :=
    hm N (by omega)
  have row (n : ℕ) (hn : n ∈ X) :
      (Y.card : ℝ) * (N / 2 : ℝ) ≤ ∑ t ∈ Y, B n t := by
    calc
      _ = ∑ _t ∈ Y, (N / 2 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro t ht
        have ha : A n t = 1 := if_pos (rect n hn t ht)
        unfold B
        rw [ha]
        linarith [col t (hy ht)]
  have he := energy B _ _ X Y hx hy
  have hb : (X.card : ℝ) * ((Y.card : ℝ) * (N / 2 : ℝ))^2 ≤
      ∑ n ∈ X, (∑ t ∈ Y, B n t)^2 := by
    simpa using (sum_le_sum (s := X) (fun n hn =>
      pow_le_pow_left₀ (by positivity) (row n hn) 2))
  have hp := (mul_le_mul_of_nonneg_left (hb.trans he) (by norm_num : (0 : ℝ) ≤ 4)).trans
    (hl N (by omega))
  let q : ℝ := ((N/K : ℕ) : ℝ)
  have xx : q < (X.card : ℝ) := by unfold q; exact_mod_cast hX
  have yy : q < (Y.card : ℝ) := by unfold q; exact_mod_cast hY
  have nq : 0 < N := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have big : q^3 < (X.card : ℝ) * Y.card^2 := by
    rw [show q^3 = q*q^2 by ring]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos xx.le
      (pow_lt_pow_left₀ yy hq (by decide : (2 : ℕ) ≠ 0)) (by positivity) (hq.trans_lt xx)
  apply (not_lt_of_ge hp)
  change (N : ℝ)^2 * q^3 < _
  calc
    _ < (N : ℝ)^2 * ((X.card : ℝ) * Y.card^2) :=
      mul_lt_mul_of_pos_left big (by positivity)
    _ = 4 * ((X.card : ℝ) * ((Y.card : ℝ) * (N / 2 : ℝ))^2) := by ring

end OMA.R_oeis_a095689_R2_H1_R1_H2_R1
