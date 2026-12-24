import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

open Finset

private theorem prefix_step (N L : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ range (L + 1), f k * ((N + 1).choose k : ℤ) =
      (∑ j ∈ range L, (f j + f (j + 1)) * (N.choose j : ℤ)) +
        f L * (N.choose L : ℤ) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [sum_range_succ _ (L + 1), ih, Nat.choose_succ_succ N L, Nat.cast_add, sum_range_succ _ L]
    ring

private theorem odd_halfrow_to_even (m : ℕ) (hm : 6 ≤ m) (V : ℕ → ℤ) :
    (∑ r ∈ range (m - 1), V r * ((2 * m - 3).choose r : ℤ)) =
      ∑ j ∈ range (m - 1),
        (V j + if j + 1 = m - 1 then 0 else V (j + 1)) *
          ((2 * m - 4).choose j : ℤ) := by
  let N : ℕ := 2 * m - 4
  let L : ℕ := m - 2
  have hN_eq : 2 * m - 4 = N := rfl
  have hN1 : 2 * m - 3 = N + 1 := by dsimp [N]; omega
  have hL1 : m - 1 = L + 1 := by dsimp [L]; omega
  rw [hN_eq, hN1, hL1, prefix_step N L V]
  conv_rhs => rw [sum_range_succ _ L]
  have hprefix :
      (∑ j ∈ range L, (V j + V (j + 1)) * (N.choose j : ℤ)) =
        ∑ j ∈ range L,
          (V j + if j + 1 = L + 1 then 0 else V (j + 1)) * (N.choose j : ℤ) := by
    apply sum_congr rfl
    intro j hj
    have hj_lt : j < L := mem_range.mp hj
    rw [if_neg (by omega : j + 1 ≠ L + 1)]
  rw [hprefix, if_pos rfl, add_zero]

private theorem v_adj_w (M : ℕ) (W : ℕ → ℤ) :
    let V := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * W j
    ∀ j < M, V j + (if j + 1 = M then 0 else V (j + 1)) = W j := by
  intro V j hj
  by_cases hjm : j + 1 = M
  · have hsing : Ico j M = {j} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hVj : V j = W j := by
      dsimp only [V]
      rw [hsing, sum_singleton]
      simp
    rw [if_pos hjm, hVj, add_zero]
  · have hsplit : V j = W j + ∑ i ∈ Ico (j + 1) M, (-1 : ℤ) ^ (i - j) * W i := by
      dsimp only [V]
      rw [Finset.sum_eq_sum_Ico_succ_bot hj]
      simp only [Nat.sub_self, pow_zero, one_mul]
    have htail :
        (∑ i ∈ Ico (j + 1) M, (-1 : ℤ) ^ (i - j) * W i) =
          - (∑ i ∈ Ico (j + 1) M, (-1 : ℤ) ^ (i - (j + 1)) * W i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hij : j + 1 ≤ i := (mem_Ico.mp hi).1
      rw [show i - j = (i - (j + 1)) + 1 by omega, pow_succ]
      ring
    rw [if_neg hjm, hsplit, htail]
    dsimp only [V]
    ring

private theorem reconstruct_v (M : ℕ) (hM : 1 ≤ M) (V₀ : ℕ → ℤ) :
    let W := fun j : ℕ => V₀ j + if j + 1 = M then 0 else V₀ (j + 1)
    let V := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * W j
    ∀ d ≤ M - 1, V (M - 1 - d) = V₀ (M - 1 - d) := by
  intro W V d
  induction d with
  | zero =>
    intro _
    have hadj := v_adj_w M W (M - 1) (by omega)
    change V (M - 1) + (if M - 1 + 1 = M then 0 else V (M - 1 + 1)) = W (M - 1) at hadj
    have hW0 : W (M - 1) = V₀ (M - 1) := by
      dsimp only [W]
      rw [if_pos (by omega : M - 1 + 1 = M), add_zero]
    rw [if_pos (by omega : M - 1 + 1 = M), add_zero, hW0] at hadj
    simpa only [Nat.sub_zero] using hadj
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let r : ℕ := M - 1 - (d + 1)
    have hr_lt : r < M := by dsimp [r]; omega
    have hr_ne : r + 1 ≠ M := by dsimp [r]; omega
    have hr1 : r + 1 = M - 1 - d := by dsimp [r]; omega
    have hadj := v_adj_w M W r hr_lt
    change V r + (if r + 1 = M then 0 else V (r + 1)) = W r at hadj
    have hWr : W r = V₀ r + V₀ (r + 1) := by
      dsimp only [W]
      rw [if_neg hr_ne]
    rw [if_neg hr_ne, hWr, hr1, hprev] at hadj
    change V r = V₀ r
    linarith

theorem prove_h2 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro m hm
  let M : ℕ := m - 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro V
    exact odd_halfrow_to_even m hm V
  · intro W
    exact v_adj_w M W
  · intro V₀
    dsimp only
    intro r hr
    have hrec := reconstruct_v M hM1 V₀ (M - 1 - r) (by omega)
    dsimp only at hrec
    simpa only [show M - 1 - (M - 1 - r) = r by omega] using hrec

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.prove_h2
