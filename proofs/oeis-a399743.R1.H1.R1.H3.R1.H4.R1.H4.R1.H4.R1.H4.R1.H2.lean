import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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

private theorem even_halfrow_to_odd (M : ℕ) (hM : 1 ≤ M) (W : ℕ → ℤ) :
    (∑ j ∈ range (M + 1), W j * ((2 * M).choose j : ℤ)) =
      ∑ r ∈ range M,
        (W r + if r + 1 = M then 2 * W M else W (r + 1)) * ((2 * M - 1).choose r : ℤ) := by
  let N : ℕ := 2 * M - 1
  have hN_eq : 2 * M - 1 = N := rfl
  have hN1 : 2 * M = N + 1 := by dsimp [N]; omega
  rw [hN_eq, hN1, prefix_step N M W]
  have hsymm : N.choose M = N.choose (M - 1) := by
    have hle : M ≤ N := by dsimp [N]; omega
    have hsub : N - M = M - 1 := by dsimp [N]; omega
    rw [← hsub]
    exact (Nat.choose_symm hle).symm
  rw [hsymm]
  let L : ℕ := M - 1
  have hML : M = L + 1 := by dsimp [L]; omega
  have hL_eq : M - 1 = L := rfl
  rw [hL_eq]
  conv_lhs => rw [hML, sum_range_succ _ L]
  conv_rhs => rw [hML, sum_range_succ _ L]
  have hprefix :
      (∑ r ∈ range L, (W r + W (r + 1)) * (N.choose r : ℤ)) =
        ∑ r ∈ range L,
          (W r + if r + 1 = L + 1 then 2 * W (L + 1) else W (r + 1)) * (N.choose r : ℤ) := by
    apply sum_congr rfl
    intro r hr
    have hr_lt : r < L := mem_range.mp hr
    rw [if_neg (by omega : r + 1 ≠ L + 1)]
  rw [hprefix, if_pos rfl, ← hML]
  ring

private theorem w_adj_x (M : ℕ) (X : ℕ → ℤ) (w_top : ℤ) :
    let W := fun j : ℕ =>
      if j < M then (∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (M - j) * (2 * w_top)
      else if j = M then w_top else 0
    ∀ r < M, W r + (if r + 1 = M then 2 * w_top else W (r + 1)) = X r := by
  intro W r hr
  by_cases hrm : r + 1 = M
  · have hsing : Ico r M = {r} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hWr : W r = X r - 2 * w_top := by
      dsimp only [W]
      rw [if_pos hr, hsing, sum_singleton, show M - r = 1 by omega]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
      ring
    rw [if_pos hrm, hWr]
    ring
  · have hr1 : r + 1 < M := by omega
    have htail : (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - r) * X i) =
        - (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - (r + 1)) * X i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hir : r + 1 ≤ i := (mem_Ico.mp hi).1
      rw [show i - r = (i - (r + 1)) + 1 by omega, pow_succ]
      ring
    have hWr : W r = X r + (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - r) * X i) +
        (-1 : ℤ) ^ (M - r) * (2 * w_top) := by
      dsimp only [W]
      rw [if_pos hr, Finset.sum_eq_sum_Ico_succ_bot hr]
      simp only [Nat.sub_self, pow_zero, one_mul]
    have hWr1 : W (r + 1) = (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - (r + 1)) * X i) +
        (-1 : ℤ) ^ (M - (r + 1)) * (2 * w_top) := by
      dsimp only [W]
      rw [if_pos hr1]
    have hpow : (-1 : ℤ) ^ (M - r) * (2 * w_top) =
        - ((-1 : ℤ) ^ (M - (r + 1)) * (2 * w_top)) := by
      rw [show M - r = (M - (r + 1)) + 1 by omega, pow_succ]
      ring
    rw [if_neg hrm, hWr, htail, hpow, hWr1]
    ring

private theorem reconstruct_w (M : ℕ) (W₀ : ℕ → ℤ) :
    let w_top := W₀ M
    let X := fun r : ℕ => W₀ r + if r + 1 = M then 2 * W₀ M else W₀ (r + 1)
    let W := fun j : ℕ =>
      if j < M then (∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (M - j) * (2 * w_top)
      else if j = M then w_top else 0
    ∀ d ≤ M, W (M - d) = W₀ (M - d) := by
  intro w_top X W d
  induction d with
  | zero =>
    intro _
    dsimp only [W, w_top]
    simp
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let j : ℕ := M - (d + 1)
    have hj_lt : j < M := by dsimp [j]; omega
    have hj1 : j + 1 = M - d := by dsimp [j]; omega
    have hadj := w_adj_x M X w_top j hj_lt
    change W j + (if j + 1 = M then 2 * w_top else W (j + 1)) = X j at hadj
    change W j = W₀ j
    by_cases hjm : j + 1 = M
    · dsimp only [X, w_top] at hadj
      rw [if_pos hjm, if_pos hjm] at hadj
      linarith
    · dsimp only [X] at hadj
      rw [if_neg hjm, if_neg hjm, hj1, hprev] at hadj
      linarith

theorem prove_h2 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro m hm
  let M : ℕ := m - 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hm1_eq : m - 1 = M + 1 := by dsimp [M]; omega
  have h2m4 : 2 * m - 4 = 2 * M := by dsimp [M]; omega
  have h2m5 : 2 * m - 5 = 2 * M - 1 := by dsimp [M]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro W
    have h := even_halfrow_to_odd M hM1 W
    have hM_def : M = m - 2 := rfl
    rw [← h2m5, ← h2m4, ← hm1_eq, hM_def] at h
    exact h
  · intro X w_top
    refine ⟨?_, ?_⟩
    · simp
    · exact w_adj_x M X w_top
  · intro W₀
    dsimp only
    intro j hj
    have hrec := reconstruct_w M W₀ (M - j) (by omega)
    dsimp only at hrec
    simpa only [show M - (M - j) = j by omega] using hrec

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.prove_h2
