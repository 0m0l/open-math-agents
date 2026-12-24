import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2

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

private theorem even_halfrow_to_odd (M : ℕ) (hM : 1 ≤ M) (Q : ℕ → ℤ) :
    (∑ j ∈ range (M + 1), Q j * ((2 * M).choose j : ℤ)) =
      ∑ r ∈ range M,
        (Q r + if r + 1 = M then 2 * Q M else Q (r + 1)) * ((2 * M - 1).choose r : ℤ) := by
  let N : ℕ := 2 * M - 1
  have hN_eq : 2 * M - 1 = N := rfl
  have hN1 : 2 * M = N + 1 := by dsimp [N]; omega
  rw [hN_eq, hN1, prefix_step N M Q]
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
      (∑ r ∈ range L, (Q r + Q (r + 1)) * (N.choose r : ℤ)) =
        ∑ r ∈ range L,
          (Q r + if r + 1 = L + 1 then 2 * Q (L + 1) else Q (r + 1)) * (N.choose r : ℤ) := by
    apply sum_congr rfl
    intro r hr
    have hr_lt : r < L := mem_range.mp hr
    rw [if_neg (by omega : r + 1 ≠ L + 1)]
  rw [hprefix, if_pos rfl, ← hML]
  ring

private theorem q_adj_v (M : ℕ) (V : ℕ → ℤ) (q_top : ℤ) :
    let Q := fun j : ℕ =>
      if j < M then (∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (M - j) * (2 * q_top)
      else if j = M then q_top else 0
    ∀ r < M, Q r + (if r + 1 = M then 2 * q_top else Q (r + 1)) = V r := by
  intro Q r hr
  by_cases hrm : r + 1 = M
  · have hsing : Ico r M = {r} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hQr : Q r = V r - 2 * q_top := by
      dsimp only [Q]
      rw [if_pos hr, hsing, sum_singleton, show M - r = 1 by omega]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
      ring
    rw [if_pos hrm, hQr]
    ring
  · have hr1 : r + 1 < M := by omega
    have htail : (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - r) * V i) =
        - (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - (r + 1)) * V i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hir : r + 1 ≤ i := (mem_Ico.mp hi).1
      rw [show i - r = (i - (r + 1)) + 1 by omega, pow_succ]
      ring
    have hQr : Q r = V r + (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - r) * V i) +
        (-1 : ℤ) ^ (M - r) * (2 * q_top) := by
      dsimp only [Q]
      rw [if_pos hr, Finset.sum_eq_sum_Ico_succ_bot hr]
      simp only [Nat.sub_self, pow_zero, one_mul]
    have hQr1 : Q (r + 1) = (∑ i ∈ Ico (r + 1) M, (-1 : ℤ) ^ (i - (r + 1)) * V i) +
        (-1 : ℤ) ^ (M - (r + 1)) * (2 * q_top) := by
      dsimp only [Q]
      rw [if_pos hr1]
    have hpow : (-1 : ℤ) ^ (M - r) * (2 * q_top) =
        - ((-1 : ℤ) ^ (M - (r + 1)) * (2 * q_top)) := by
      rw [show M - r = (M - (r + 1)) + 1 by omega, pow_succ]
      ring
    rw [if_neg hrm, hQr, htail, hpow, hQr1]
    ring

private theorem reconstruct_q (M : ℕ) (Q₀ : ℕ → ℤ) :
    let q_top := Q₀ M
    let V := fun r : ℕ => Q₀ r + if r + 1 = M then 2 * Q₀ M else Q₀ (r + 1)
    let Q := fun j : ℕ =>
      if j < M then (∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (M - j) * (2 * q_top)
      else if j = M then q_top else 0
    ∀ d ≤ M, Q (M - d) = Q₀ (M - d) := by
  intro q_top V Q d
  induction d with
  | zero =>
    intro _
    dsimp only [Q, q_top]
    simp
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let j : ℕ := M - (d + 1)
    have hj_lt : j < M := by dsimp [j]; omega
    have hj1 : j + 1 = M - d := by dsimp [j]; omega
    have hadj := q_adj_v M V q_top j hj_lt
    change Q j + (if j + 1 = M then 2 * q_top else Q (j + 1)) = V j at hadj
    change Q j = Q₀ j
    by_cases hjm : j + 1 = M
    · dsimp only [V, q_top] at hadj
      rw [if_pos hjm, if_pos hjm] at hadj
      linarith
    · dsimp only [V] at hadj
      rw [if_neg hjm, if_neg hjm, hj1, hprev] at hadj
      linarith

theorem prove_h2 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro m hm
  let M : ℕ := m - 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hm_eq : m = M + 1 := by dsimp [M]; omega
  have h2m2 : 2 * m - 2 = 2 * M := by dsimp [M]; omega
  have h2m3 : 2 * m - 3 = 2 * M - 1 := by dsimp [M]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro Q
    have h := even_halfrow_to_odd M hM1 Q
    have hM_def : M = m - 1 := rfl
    rw [← h2m3, ← h2m2, ← hm_eq, hM_def] at h
    exact h
  · intro V q_top
    refine ⟨?_, ?_⟩
    · simp
    · exact q_adj_v M V q_top
  · intro Q₀
    dsimp only
    intro j hj
    have hrec := reconstruct_q M Q₀ (M - j) (by omega)
    dsimp only at hrec
    simpa only [show M - (M - j) = j by omega] using hrec

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2.prove_h2
