import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3

open Finset

private theorem tri_diff (t : ℕ) :
    (((t + 2) * (t + 3) / 2 : ℕ) : ℤ) - (((t + 1) * (t + 2) / 2 : ℕ) : ℤ) =
      ((t + 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd t with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have h1 : (a + a + 2) * (a + a + 3) = 2 * ((a + 1) * (a + a + 3)) := by ring
    have h2 : (a + a + 1) * (a + a + 2) = 2 * ((a + a + 1) * (a + 1)) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]
    push_cast
    ring
  · have h1 : (2 * a + 1 + 2) * (2 * a + 1 + 3) = 2 * ((2 * a + 3) * (a + 2)) := by ring
    have h2 : (2 * a + 1 + 1) * (2 * a + 1 + 2) = 2 * ((a + 1) * (2 * a + 3)) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]
    push_cast
    ring

private theorem sg_add_succ (k m : ℕ) (hk : k < m) (Q : ℕ → ℤ) :
    let sg := fun i : ℕ => ∑ j ∈ Ico i m, (-1 : ℤ) ^ (j - i) * (((j - i + 1 : ℕ) : ℤ) * Q j)
    sg k + sg (k + 1) = ∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * Q j := by
  intro sg
  have hsplit_sg : sg k = Q k +
      ∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j) := by
    dsimp only [sg]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  have hsplit_u : (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * Q j) =
      Q k + ∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - k) * Q j := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hsplit_sg, hsplit_u]
  dsimp only [sg]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjk : k + 1 ≤ j := (mem_Ico.mp hj).1
  let t : ℕ := j - (k + 1)
  have he1 : j - (k + 1) = t := rfl
  have he0 : j - k = t + 1 := by omega
  rw [he0, he1, pow_succ]
  push_cast
  ring

private theorem su_add_succ (k M : ℕ) (hk : k < M) (V : ℕ → ℤ) :
    let su := fun i : ℕ => ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * V r
    su k + su (k + 1) = V k := by
  intro su
  have hsplit : su k = V k + ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * V r := by
    dsimp only [su]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hsplit]
  dsimp only [su]
  rw [add_assoc]
  suffices hcancel : (∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * V r) +
      (∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - (k + 1)) * V r) = 0 by
    linarith
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro r hr
  have hrk : k + 1 ≤ r := (mem_Ico.mp hr).1
  rw [show r - k = (r - (k + 1)) + 1 by omega, pow_succ]
  ring

private theorem double_alt_eq_lin (M : ℕ) (V : ℕ → ℤ) :
    let u := fun j : ℕ => ∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * V r
    let su := fun k : ℕ => ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * u j
    let sg := fun k : ℕ => ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r)
    ∀ d ≤ M, su (M - d) = sg (M - d) := by
  intro u su sg d
  induction d with
  | zero =>
    intro _
    simp [su, sg]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let k : ℕ := M - (d + 1)
    have hk_lt : k < M := by dsimp [k]; omega
    have hk1_eq : k + 1 = M - d := by dsimp [k]; omega
    have hu_step := su_add_succ k M hk_lt u
    have hg_step := sg_add_succ k M hk_lt V
    change su k + su (k + 1) = u k at hu_step
    change sg k + sg (k + 1) = u k at hg_step
    rw [hk1_eq] at hu_step hg_step
    change su k = sg k
    linarith

private theorem tri_sum_add_succ (k M : ℕ) (hk : k < M) (V : ℕ → ℤ) :
    let st := fun i : ℕ =>
      ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * ((((r - i + 1) * (r - i + 2) / 2 : ℕ) : ℤ) * V r)
    st k + st (k + 1) =
      ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r) := by
  intro st
  have hsplit_st : st k = V k +
      ∑ r ∈ Ico (k + 1) M,
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r) := by
    dsimp only [st]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  have hsplit_sg :
      (∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r)) =
        V k + ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  rw [hsplit_st, hsplit_sg]
  dsimp only [st]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hrk : k + 1 ≤ r := (mem_Ico.mp hr).1
  let t : ℕ := r - (k + 1)
  have he1 : r - (k + 1) = t := rfl
  have he0 : r - k = t + 1 := by omega
  have htd := tri_diff t
  rw [he0, he1, show t + 1 + 1 = t + 2 by omega, show t + 1 + 2 = t + 3 by omega, pow_succ]
  calc
    (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) * V r) +
        (-1 : ℤ) ^ t * ((((t + 1) * (t + 2) / 2 : ℕ) : ℤ) * V r)
      = (-1 : ℤ) ^ t * (-1) *
          (((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) - (((t + 1) * (t + 2) / 2 : ℕ) : ℤ)) * V r) := by ring
    _ = (-1 : ℤ) ^ t * (-1) * (((t + 2 : ℕ) : ℤ) * V r) := by rw [htd]

private theorem lhs_add_succ_eq_rhs_add_succ (m : ℕ) (hm : 4 ≤ m) (V : ℕ → ℤ) (q_top : ℤ) :
    let Q := fun j : ℕ =>
      if j < m - 1 then
        (∑ r ∈ Ico j (m - 1), (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (m - 1 - j) * (2 * q_top)
      else if j = m - 1 then q_top else 0
    let lhs := fun k : ℕ =>
      ∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)
    let rhs := fun k : ℕ =>
      (∑ r ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top)
    ∀ d ≤ m - 1, lhs (m - 1 - d) = rhs (m - 1 - d) := by
  intro Q lhs rhs d
  let M : ℕ := m - 1
  induction d with
  | zero =>
    intro _
    have hsing : Ico (m - 1) m = {m - 1} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hl : lhs (m - 1) = q_top := by
      dsimp only [lhs, Q]
      rw [hsing, sum_singleton]
      simp [show ¬ (m - 1 < m - 1) by omega]
    have hr : rhs (m - 1) = q_top := by
      dsimp only [rhs]
      simp [show m - (m - 1) = 1 by omega]
    simpa only [Nat.sub_zero] using hl.trans hr.symm
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let k : ℕ := m - 1 - (d + 1)
    have hk_lt_M : k < M := by dsimp [k, M]; omega
    have hk_lt_m : k < m := by dsimp [k]; omega
    have hk1 : k + 1 = m - 1 - d := by dsimp [k]; omega
    have hl_step := sg_add_succ k m hk_lt_m Q
    change lhs k + lhs (k + 1) = ∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * Q j at hl_step
    have hsplit_top :
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * Q j) =
          (∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * Q j) + (-1 : ℤ) ^ (M - k) * Q M := by
      have hmM : m = M + 1 := by dsimp [M]; omega
      rw [hmM, Finset.sum_Ico_succ_top (by omega : k ≤ M)]
    have hQM : Q M = q_top := by
      dsimp only [Q, M]
      rw [if_neg (by omega), if_pos rfl]
    have hQ_inner :
        (∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * Q j) =
          (∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * (∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * V r)) +
            (∑ j ∈ Ico k M, (-1 : ℤ) ^ (M - k) * (2 * q_top)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hjM : j < M := (mem_Ico.mp hj).2
      have hjk : k ≤ j := (mem_Ico.mp hj).1
      dsimp only [Q]
      have hM_eq : m - 1 = M := rfl
      rw [hM_eq, if_pos hjM]
      have hpow : (-1 : ℤ) ^ (j - k) * ((-1 : ℤ) ^ (M - j) * (2 * q_top)) =
          (-1 : ℤ) ^ (M - k) * (2 * q_top) := by
        rw [← mul_assoc, ← pow_add, show (j - k) + (M - j) = M - k by omega]
      rw [mul_add, hpow]
    have hconst_sum :
        (∑ j ∈ Ico k M, (-1 : ℤ) ^ (M - k) * (2 * q_top)) =
          (((M - k : ℕ) : ℤ) * ((-1 : ℤ) ^ (M - k) * (2 * q_top))) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp
    have hdbl := double_alt_eq_lin M V (M - k) (by omega)
    dsimp only at hdbl
    rw [show M - (M - k) = k by omega] at hdbl
    have htri := tri_sum_add_succ k M hk_lt_M V
    dsimp only at htri
    have hr_step :
        rhs k + rhs (k + 1) =
          (∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r)) +
            (-1 : ℤ) ^ (M - k) * ((2 * ((M - k : ℕ) : ℤ) + 1) * q_top) := by
      dsimp only [rhs]
      have hM_eq : m - 1 = M := rfl
      rw [hM_eq]
      let L : ℕ := M - (k + 1)
      have hMk : M - k = L + 1 := by dsimp [L]; omega
      have hmk0 : m - k = L + 2 := by dsimp [L, M]; omega
      have hmk1 : m - (k + 1) = L + 1 := by dsimp [L, M]; omega
      have hMk1 : M - (k + 1) = L := rfl
      have hq_part :
          (-1 : ℤ) ^ (M - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
              (-1 : ℤ) ^ (M - (k + 1)) * (((m - (k + 1) : ℕ) : ℤ) ^ 2 * q_top) =
            (-1 : ℤ) ^ (M - k) * ((2 * ((M - k : ℕ) : ℤ) + 1) * q_top) := by
        rw [hMk, hmk0, hmk1, hMk1, pow_succ]
        push_cast
        ring
      linarith [htri, hq_part]
    have hl_comb :
        lhs k + lhs (k + 1) =
          (∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r)) +
            (-1 : ℤ) ^ (M - k) * ((2 * ((M - k : ℕ) : ℤ) + 1) * q_top) := by
      rw [hl_step, hsplit_top, hQM, hQ_inner, hdbl, hconst_sum]
      ring
    have hboth : lhs k + lhs (k + 1) = rhs k + rhs (k + 1) := hl_comb.trans hr_step.symm
    rw [hk1, hprev] at hboth
    change lhs k = rhs k
    linarith

theorem prove_h3 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro m hm V q_top c₀
  dsimp only
  intro k hk
  have hmain := lhs_add_succ_eq_rhs_add_succ m hm V q_top (m - 1 - k) (by omega)
  dsimp only at hmain
  rw [show m - 1 - (m - 1 - k) = k by omega] at hmain
  linarith

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3.prove_h3
