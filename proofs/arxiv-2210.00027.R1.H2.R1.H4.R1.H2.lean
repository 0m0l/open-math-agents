import OMAReductions.R_arxiv_2210_00027_R1_H2_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private theorem parity_sum (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*2), f i =
    (∑ i ∈ range m, f (i*2)) + ∑ i ∈ range m, f (i*2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,show m*2+2 = m*2+1+1 from rfl,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ]
    ring

private theorem avg_sum {p : ℝ} (hp : 2 < p) (m : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ range m, |(f i + g i)/2| ^ p) ≤
      ((∑ i ∈ range m, |f i| ^ p) + ∑ i ∈ range m, |g i| ^ p)/2 := by
  rw [← sum_add_distrib,sum_div]
  apply sum_le_sum
  intro i _
  have h := (convexOn_rpow (show 1 ≤ p by linarith)).2 (x := |f i|) (y := |g i|)
    (abs_nonneg (f i)) (abs_nonneg (g i)) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (show 0 ≤ p by linarith))
    (h.trans_eq (by ring))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le (f i) (g i)]

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1.H2 := by
  intro p hp C hC hs r
  induction r with
  | zero =>
    intro x
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
    positivity
  | succ r ih =>
    intro x
    rw [pow_succ,parity_sum,parity_sum (2^r) (fun j => |x j| ^ p)]
    let m : ℕ := 2^r
    let a (j : ℕ) := x (j*2)
    let b (j : ℕ) := x (j*2+1)
    let H (y : ℕ → ℝ) (i : ℕ) :=
      1 / Real.pi * ∑ j ∈ range m, y j / ((i:ℝ) - (j:ℝ))
    let P (y : ℕ → ℝ) (k : ℤ) (i : ℕ) :=
      1 / Real.pi * ∑ j ∈ range m, y j / (((i:ℝ) + (k:ℝ) - (j:ℝ)) + 1/2)
    let L (i : ℕ) := 1 / Real.pi * ∑ j ∈ range (m*2), x j / ((i:ℝ) - (j:ℝ))
    have ev (i) : L (i*2) = (H a i + P b (-1) i)/2 := by
      unfold L H P a b
      rw [parity_sum]
      push_cast
      simp_rw [show ∀ j : ℕ, (i:ℝ)*2 - j*2 = 2 * (i-j:ℝ) from fun j => by ring,
        show ∀ j : ℕ, (i:ℝ)*2 - (j*2+1) = 2 * ((i:ℝ) + -1 - j + 1/2) from fun j => by ring,
        div_mul_eq_div_div_swap,← sum_div]
      ring
    have od (i) : L (i*2+1) = (H b i + P a 0 i)/2 := by
      unfold L H P a b
      rw [parity_sum]
      push_cast
      simp_rw [show ∀ j : ℕ, (i:ℝ)*2+1 - j*2 = 2 * ((i:ℝ) + 0 - j + 1/2) from fun j => by ring,
        show ∀ j : ℕ, (i:ℝ)*2+1 - (j*2+1) = 2 * (i-j:ℝ) from fun j => by ring,
        div_mul_eq_div_div_swap,← sum_div]
      ring
    let B (y : ℕ → ℝ) := C^p * ∑ j ∈ range m, |y j|^p
    change (∑ i ∈ range m, |L (i*2)| ^ p) + (∑ i ∈ range m, |L (i*2+1)| ^ p) ≤ _
    simp_rw [ev,od]
    rw [mul_add]
    refine le_trans (add_le_add (avg_sum hp m (H a) (P b (-1)))
      (avg_sum hp m (H b) (P a 0))) ?_
    have h₁ : (∑ i ∈ range m, |H a i| ^ p) ≤ B a := ih a
    have h₂ : (∑ i ∈ range m, |H b i| ^ p) ≤ B b := ih b
    have h₃ : (∑ i ∈ range m, |P b (-1) i| ^ p) ≤ B b := hs m b (-1)
    have h₄ : (∑ i ∈ range m, |P a 0 i| ^ p) ≤ B a := hs m a 0
    change _ ≤ B a + B b
    linarith
