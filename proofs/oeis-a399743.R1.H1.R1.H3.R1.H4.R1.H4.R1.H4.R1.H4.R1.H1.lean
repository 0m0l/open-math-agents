import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

open Finset

private theorem dvd_two_consec (a : ℕ) : 2 ∣ a * (a + 1) := by
  have hmod : (a * (a + 1)) % 2 = ((a % 2) * ((a % 2) + 1)) % 2 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
  apply Nat.dvd_of_mod_eq_zero
  rw [hmod]
  interval_cases (a % 2) <;> decide

private theorem dvd_six_consec (a : ℕ) : 6 ∣ a * (a + 1) * (a + 2) := by
  have hmod : (a * (a + 1) * (a + 2)) % 6 =
      ((a % 6) * ((a % 6) + 1) * ((a % 6) + 2)) % 6 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hlt : a % 6 < 6 := Nat.mod_lt a (by decide)
  apply Nat.dvd_of_mod_eq_zero
  rw [hmod]
  interval_cases (a % 6) <;> decide

private theorem tri_diff (t : ℕ) :
    (((t + 2) * (t + 3) / 2 : ℕ) : ℤ) - (((t + 1) * (t + 2) / 2 : ℕ) : ℤ) =
      ((t + 2 : ℕ) : ℤ) := by
  have hd1 : 2 ∣ (t + 2) * (t + 3) := by
    simpa only [show t + 2 + 1 = t + 3 by omega] using dvd_two_consec (t + 2)
  have hd2 : 2 ∣ (t + 1) * (t + 2) := by
    simpa only [show t + 1 + 1 = t + 2 by omega] using dvd_two_consec (t + 1)
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd1)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd2)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 h2
  have h2mul :
      ((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) - (((t + 1) * (t + 2) / 2 : ℕ) : ℤ)) * 2 =
        ((t : ℤ) + 2) * 2 := by
    linear_combination h1 - h2
  simp only [Nat.cast_add, Nat.cast_ofNat]
  linarith

private theorem tet_diff (t : ℕ) :
    (((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) -
      (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ) =
      (((t + 2) * (t + 3) / 2 : ℕ) : ℤ) := by
  have hd1 : 6 ∣ (t + 2) * (t + 3) * (t + 4) := by
    simpa only [show t + 2 + 1 = t + 3 by omega, show t + 2 + 2 = t + 4 by omega] using
      dvd_six_consec (t + 2)
  have hd2 : 6 ∣ (t + 1) * (t + 2) * (t + 3) := by
    simpa only [show t + 1 + 1 = t + 2 by omega, show t + 1 + 2 = t + 3 by omega] using
      dvd_six_consec (t + 1)
  have hd3 : 2 ∣ (t + 2) * (t + 3) := by
    simpa only [show t + 2 + 1 = t + 3 by omega] using dvd_two_consec (t + 2)
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd1)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd2)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd3)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  have h6mul :
      ((((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) -
        (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ)) * 6 =
        (((t + 2) * (t + 3) / 2 : ℕ) : ℤ) * 6 := by
    linear_combination h1 - h2 - 3 * h3
  linarith

private theorem su_add_succ (k M : ℕ) (hk : k < M) (W : ℕ → ℤ) :
    let su := fun i : ℕ => ∑ j ∈ Ico i M, (-1 : ℤ) ^ (j - i) * W j
    su k + su (k + 1) = W k := by
  intro su
  have hsplit : su k = W k + ∑ j ∈ Ico (k + 1) M, (-1 : ℤ) ^ (j - k) * W j := by
    dsimp only [su]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hsplit]
  dsimp only [su]
  rw [add_assoc]
  suffices hcancel : (∑ j ∈ Ico (k + 1) M, (-1 : ℤ) ^ (j - k) * W j) +
      (∑ j ∈ Ico (k + 1) M, (-1 : ℤ) ^ (j - (k + 1)) * W j) = 0 by
    linarith
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro j hj
  have hjk : k + 1 ≤ j := (mem_Ico.mp hj).1
  rw [show j - k = (j - (k + 1)) + 1 by omega, pow_succ]
  ring

private theorem sg_add_succ (k M : ℕ) (hk : k < M) (W : ℕ → ℤ) :
    let sg := fun i : ℕ => ∑ j ∈ Ico i M, (-1 : ℤ) ^ (j - i) * (((j - i + 1 : ℕ) : ℤ) * W j)
    sg k + sg (k + 1) = ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * W j := by
  intro sg
  have hsplit_sg : sg k = W k +
      ∑ j ∈ Ico (k + 1) M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * W j) := by
    dsimp only [sg]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  have hsplit_u : (∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * W j) =
      W k + ∑ j ∈ Ico (k + 1) M, (-1 : ℤ) ^ (j - k) * W j := by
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

private theorem tri_sum_add_succ (k M : ℕ) (hk : k < M) (W : ℕ → ℤ) :
    let st := fun i : ℕ =>
      ∑ j ∈ Ico i M, (-1 : ℤ) ^ (j - i) * ((((j - i + 1) * (j - i + 2) / 2 : ℕ) : ℤ) * W j)
    st k + st (k + 1) =
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * W j) := by
  intro st
  have hsplit_st : st k = W k +
      ∑ j ∈ Ico (k + 1) M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * W j) := by
    dsimp only [st]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  have hsplit_sg :
      (∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * W j)) =
        W k + ∑ j ∈ Ico (k + 1) M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * W j) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  rw [hsplit_st, hsplit_sg]
  dsimp only [st]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjk : k + 1 ≤ j := (mem_Ico.mp hj).1
  let t : ℕ := j - (k + 1)
  have he1 : j - (k + 1) = t := rfl
  have he0 : j - k = t + 1 := by omega
  have htd := tri_diff t
  rw [he0, he1, show t + 1 + 1 = t + 2 by omega, show t + 1 + 2 = t + 3 by omega, pow_succ]
  calc
    (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) * W j) +
        (-1 : ℤ) ^ t * ((((t + 1) * (t + 2) / 2 : ℕ) : ℤ) * W j)
      = (-1 : ℤ) ^ t * (-1) *
          (((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) - (((t + 1) * (t + 2) / 2 : ℕ) : ℤ)) * W j) := by ring
    _ = (-1 : ℤ) ^ t * (-1) * (((t + 2 : ℕ) : ℤ) * W j) := by rw [htd]

private theorem tet_sum_add_succ (k M : ℕ) (hk : k < M) (W : ℕ → ℤ) :
    let stet := fun i : ℕ =>
      ∑ j ∈ Ico i M,
        (-1 : ℤ) ^ (j - i) * ((((j - i + 1) * (j - i + 2) * (j - i + 3) / 6 : ℕ) : ℤ) * W j)
    stet k + stet (k + 1) =
      ∑ j ∈ Ico k M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * W j) := by
  intro stet
  have hsplit_tet : stet k = W k +
      ∑ j ∈ Ico (k + 1) M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j) := by
    dsimp only [stet]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  have hsplit_tri :
      (∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * W j)) =
        W k + ∑ j ∈ Ico (k + 1) M,
          (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * W j) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  rw [hsplit_tet, hsplit_tri]
  dsimp only [stet]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjk : k + 1 ≤ j := (mem_Ico.mp hj).1
  let t : ℕ := j - (k + 1)
  have he1 : j - (k + 1) = t := rfl
  have he0 : j - k = t + 1 := by omega
  have htd := tet_diff t
  rw [he0, he1, show t + 1 + 1 = t + 2 by omega, show t + 1 + 2 = t + 3 by omega,
    show t + 1 + 3 = t + 4 by omega, pow_succ]
  calc
    (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) * W j) +
        (-1 : ℤ) ^ t * ((((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ) * W j)
      = (-1 : ℤ) ^ t * (-1) *
          (((((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) -
            (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ)) * W j) := by ring
    _ = (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) * W j) := by rw [htd]

private theorem quartic_green_pde (m : ℕ) (hm : 8 ≤ m) (W : ℕ → ℤ) (q_top c₀ : ℤ) :
    let E₄ := fun k : ℕ =>
      (∑ j ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    E₄ (m - 1) + 2 * c₀ = q_top ∧
    ∀ j < m - 1,
      (if j + 4 < m then E₄ j + 4 * E₄ (j + 1) + 6 * E₄ (j + 2) + 4 * E₄ (j + 3) + E₄ (j + 4)
       else if j + 4 = m then E₄ (m - 4) + 4 * E₄ (m - 3) + 6 * E₄ (m - 2) + 4 * E₄ (m - 1) + 2 * c₀
       else if j + 3 = m then E₄ (m - 3) + 4 * E₄ (m - 2) + 7 * E₄ (m - 1) + 8 * c₀
       else E₄ (m - 2) + 4 * E₄ (m - 1) + 6 * c₀) = W j := by
  intro E₄
  have hEm1 : E₄ (m - 1) = q_top - 2 * c₀ := by
    dsimp only [E₄]
    rw [show Ico (m - 1) (m - 1) = ∅ by simp, sum_empty, Nat.sub_self,
      show m - (m - 1) = 1 by omega]
    norm_num
    ring
  have hsing2 : Ico (m - 2) (m - 1) = {m - 2} := by
    ext x
    simp only [mem_Ico, mem_singleton]
    omega
  have hEm2 : E₄ (m - 2) = W (m - 2) - 4 * q_top + 2 * c₀ := by
    dsimp only [E₄]
    rw [hsing2, sum_singleton, Nat.sub_self, show m - 1 - (m - 2) = 1 by omega,
      show m - (m - 2) = 2 by omega]
    norm_num
    ring
  have hpair3 : Ico (m - 3) (m - 1) = insert (m - 3) {m - 2} := by
    ext x
    simp only [mem_Ico, mem_insert, mem_singleton]
    omega
  have hEm3 : E₄ (m - 3) = W (m - 3) - 4 * W (m - 2) + 9 * q_top - 2 * c₀ := by
    dsimp only [E₄]
    rw [hpair3, sum_insert (by simp; omega), sum_singleton, Nat.sub_self,
      show m - 2 - (m - 3) = 1 by omega, show m - 1 - (m - 3) = 2 by omega,
      show m - (m - 3) = 3 by omega]
    norm_num
    ring
  have htrip4 : Ico (m - 4) (m - 1) = insert (m - 4) (insert (m - 3) {m - 2}) := by
    ext x
    simp only [mem_Ico, mem_insert, mem_singleton]
    omega
  have hEm4 : E₄ (m - 4) =
      W (m - 4) - 4 * W (m - 3) + 10 * W (m - 2) - 16 * q_top + 2 * c₀ := by
    dsimp only [E₄]
    rw [htrip4, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton,
      Nat.sub_self, show m - 3 - (m - 4) = 1 by omega, show m - 2 - (m - 4) = 2 by omega,
      show m - 1 - (m - 4) = 3 by omega, show m - (m - 4) = 4 by omega]
    norm_num
    ring
  refine ⟨by linarith [hEm1], ?_⟩
  intro j hj
  by_cases hj4 : j + 4 < m
  · rw [if_pos hj4]
    let M : ℕ := m - 1
    let stet := fun i : ℕ =>
      ∑ r ∈ Ico i M,
        (-1 : ℤ) ^ (r - i) * ((((r - i + 1) * (r - i + 2) * (r - i + 3) / 6 : ℕ) : ℤ) * W r)
    let st := fun i : ℕ =>
      ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * ((((r - i + 1) * (r - i + 2) / 2 : ℕ) : ℤ) * W r)
    let sg := fun i : ℕ => ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * (((r - i + 1 : ℕ) : ℤ) * W r)
    let su := fun i : ℕ => ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * W r
    have hq0 := tet_sum_add_succ j M (by dsimp [M]; omega) W
    have hq1 := tet_sum_add_succ (j + 1) M (by dsimp [M]; omega) W
    have hq2 := tet_sum_add_succ (j + 2) M (by dsimp [M]; omega) W
    have hq3 := tet_sum_add_succ (j + 3) M (by dsimp [M]; omega) W
    have ht0 := tri_sum_add_succ j M (by dsimp [M]; omega) W
    have ht1 := tri_sum_add_succ (j + 1) M (by dsimp [M]; omega) W
    have ht2 := tri_sum_add_succ (j + 2) M (by dsimp [M]; omega) W
    have hg0 := sg_add_succ j M (by dsimp [M]; omega) W
    have hg1 := sg_add_succ (j + 1) M (by dsimp [M]; omega) W
    have hu0 := su_add_succ j M (by dsimp [M]; omega) W
    change stet j + stet (j + 1) = st j at hq0
    change stet (j + 1) + stet (j + 2) = st (j + 1) at hq1
    change stet (j + 2) + stet (j + 3) = st (j + 2) at hq2
    change stet (j + 3) + stet (j + 4) = st (j + 3) at hq3
    change st j + st (j + 1) = sg j at ht0
    change st (j + 1) + st (j + 2) = sg (j + 1) at ht1
    change st (j + 2) + st (j + 3) = sg (j + 2) at ht2
    change sg j + sg (j + 1) = su j at hg0
    change sg (j + 1) + sg (j + 2) = su (j + 1) at hg1
    change su j + su (j + 1) = W j at hu0
    have hstet_comb :
        stet j + 4 * stet (j + 1) + 6 * stet (j + 2) + 4 * stet (j + 3) + stet (j + 4) = W j := by
      linarith
    let L : ℕ := m - 1 - (j + 4)
    have ha0 : m - 1 - j = L + 4 := by dsimp [L]; omega
    have ha1 : m - 1 - (j + 1) = L + 3 := by dsimp [L]; omega
    have ha2 : m - 1 - (j + 2) = L + 2 := by dsimp [L]; omega
    have ha3 : m - 1 - (j + 3) = L + 1 := by dsimp [L]; omega
    have ha4 : m - 1 - (j + 4) = L := rfl
    have hb0 : m - j = L + 5 := by dsimp [L]; omega
    have hb1 : m - (j + 1) = L + 4 := by dsimp [L]; omega
    have hb2 : m - (j + 2) = L + 3 := by dsimp [L]; omega
    have hb3 : m - (j + 3) = L + 2 := by dsimp [L]; omega
    have hb4 : m - (j + 4) = L + 1 := by dsimp [L]; omega
    have htail_zero :
        ((-1 : ℤ) ^ (L + 4) * (((L + 5 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 5) * (2 * c₀)) +
        4 * ((-1 : ℤ) ^ (L + 3) * (((L + 4 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 4) * (2 * c₀)) +
        6 * ((-1 : ℤ) ^ (L + 2) * (((L + 3 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 3) * (2 * c₀)) +
        4 * ((-1 : ℤ) ^ (L + 1) * (((L + 2 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 2) * (2 * c₀)) +
        ((-1 : ℤ) ^ L * (((L + 1 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 1) * (2 * c₀)) = 0 := by
      rw [show L + 5 = L + 4 + 1 by omega, show L + 4 = L + 3 + 1 by omega,
        show L + 3 = L + 2 + 1 by omega, show L + 2 = L + 1 + 1 by omega]
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    have hE0 : E₄ j = stet j + (-1 : ℤ) ^ (L + 4) * (((L + 5 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 5) * (2 * c₀) := by
      dsimp only [E₄, stet, M]
      rw [ha0, hb0]
    have hE1 : E₄ (j + 1) = stet (j + 1) + (-1 : ℤ) ^ (L + 3) * (((L + 4 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 4) * (2 * c₀) := by
      dsimp only [E₄, stet, M]
      rw [ha1, hb1]
    have hE2 : E₄ (j + 2) = stet (j + 2) + (-1 : ℤ) ^ (L + 2) * (((L + 3 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 3) * (2 * c₀) := by
      dsimp only [E₄, stet, M]
      rw [ha2, hb2]
    have hE3 : E₄ (j + 3) = stet (j + 3) + (-1 : ℤ) ^ (L + 1) * (((L + 2 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 2) * (2 * c₀) := by
      dsimp only [E₄, stet, M]
      rw [ha3, hb3]
    have hE4 : E₄ (j + 4) = stet (j + 4) + (-1 : ℤ) ^ L * (((L + 1 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 1) * (2 * c₀) := by
      dsimp only [E₄, stet, M]
      rw [ha4, hb4]
    rw [hE0, hE1, hE2, hE3, hE4]
    linarith
  · rw [if_neg hj4]
    by_cases hj4_eq : j + 4 = m
    · rw [if_pos hj4_eq]
      have hjm4 : j = m - 4 := by omega
      rw [hjm4, hEm4, hEm3, hEm2, hEm1]
      ring
    · rw [if_neg hj4_eq]
      by_cases hj3_eq : j + 3 = m
      · rw [if_pos hj3_eq]
        have hjm3 : j = m - 3 := by omega
        rw [hjm3, hEm3, hEm2, hEm1]
        ring
      · rw [if_neg hj3_eq]
        have hjm2 : j = m - 2 := by omega
        rw [hjm2, hEm2, hEm1]
        ring

private theorem p_quartic_bound (s : ℕ) :
    let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
    (p (s + 4) + 4 * p (s + 3) + 6 * p (s + 2) + 4 * p (s + 1) + p s).natAbs ≤ 6 := by
  intro p
  have hmod : s % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hm : s % 5
  · have h1 : (s + 1) % 5 = 1 := by omega
    have h2 : (s + 2) % 5 = 2 := by omega
    have h3 : (s + 3) % 5 = 3 := by omega
    have h4 : (s + 4) % 5 = 4 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4]
    decide
  · have h1 : (s + 1) % 5 = 2 := by omega
    have h2 : (s + 2) % 5 = 3 := by omega
    have h3 : (s + 3) % 5 = 4 := by omega
    have h4 : (s + 4) % 5 = 0 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4]
    decide
  · have h1 : (s + 1) % 5 = 3 := by omega
    have h2 : (s + 2) % 5 = 4 := by omega
    have h3 : (s + 3) % 5 = 0 := by omega
    have h4 : (s + 4) % 5 = 1 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4]
    decide
  · have h1 : (s + 1) % 5 = 4 := by omega
    have h2 : (s + 2) % 5 = 0 := by omega
    have h3 : (s + 3) % 5 = 1 := by omega
    have h4 : (s + 4) % 5 = 2 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4]
    decide
  · have h1 : (s + 1) % 5 = 0 := by omega
    have h2 : (s + 2) % 5 = 1 := by omega
    have h3 : (s + 3) % 5 = 2 := by omega
    have h4 : (s + 4) % 5 = 3 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4]
    decide

private theorem p_quintic_bound (s : ℕ) :
    let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
    (p (s + 5) + 5 * p (s + 4) + 10 * p (s + 3) + 10 * p (s + 2) + 5 * p (s + 1) + p s).natAbs ≤ 10 := by
  intro p
  have hmod : s % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hm : s % 5
  · have h1 : (s + 1) % 5 = 1 := by omega
    have h2 : (s + 2) % 5 = 2 := by omega
    have h3 : (s + 3) % 5 = 3 := by omega
    have h4 : (s + 4) % 5 = 4 := by omega
    have h5 : (s + 5) % 5 = 0 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4, h5]
    decide
  · have h1 : (s + 1) % 5 = 2 := by omega
    have h2 : (s + 2) % 5 = 3 := by omega
    have h3 : (s + 3) % 5 = 4 := by omega
    have h4 : (s + 4) % 5 = 0 := by omega
    have h5 : (s + 5) % 5 = 1 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4, h5]
    decide
  · have h1 : (s + 1) % 5 = 3 := by omega
    have h2 : (s + 2) % 5 = 4 := by omega
    have h3 : (s + 3) % 5 = 0 := by omega
    have h4 : (s + 4) % 5 = 1 := by omega
    have h5 : (s + 5) % 5 = 2 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4, h5]
    decide
  · have h1 : (s + 1) % 5 = 4 := by omega
    have h2 : (s + 2) % 5 = 0 := by omega
    have h3 : (s + 3) % 5 = 1 := by omega
    have h4 : (s + 4) % 5 = 2 := by omega
    have h5 : (s + 5) % 5 = 3 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4, h5]
    decide
  · have h1 : (s + 1) % 5 = 0 := by omega
    have h2 : (s + 2) % 5 = 1 := by omega
    have h3 : (s + 3) % 5 = 2 := by omega
    have h4 : (s + 4) % 5 = 3 := by omega
    have h5 : (s + 5) % 5 = 4 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3, h4, h5]
    decide

private theorem abs_add_mul_le (s x : ℤ) (c : ℕ) :
    (s + (c : ℤ) * x).natAbs ≤ s.natAbs + c * x.natAbs := by
  refine (Int.natAbs_add_le s ((c : ℤ) * x)).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast]

private theorem abs_sum7_le (c1 c2 c3 c4 c5 c6 : ℕ) (x1 x2 x3 x4 x5 x6 x7 : ℤ) :
    ((c1 : ℤ) * x1 + (c2 : ℤ) * x2 + (c3 : ℤ) * x3 + (c4 : ℤ) * x4 +
      (c5 : ℤ) * x5 + (c6 : ℤ) * x6 + x7).natAbs ≤
    c1 * x1.natAbs + c2 * x2.natAbs + c3 * x3.natAbs + c4 * x4.natAbs +
      c5 * x5.natAbs + c6 * x6.natAbs + x7.natAbs := by
  have h6 := Int.natAbs_add_le
    ((c1 : ℤ) * x1 + (c2 : ℤ) * x2 + (c3 : ℤ) * x3 + (c4 : ℤ) * x4 +
      (c5 : ℤ) * x5 + (c6 : ℤ) * x6) x7
  have h5 := abs_add_mul_le
    ((c1 : ℤ) * x1 + (c2 : ℤ) * x2 + (c3 : ℤ) * x3 + (c4 : ℤ) * x4 + (c5 : ℤ) * x5) x6 c6
  have h4 := abs_add_mul_le
    ((c1 : ℤ) * x1 + (c2 : ℤ) * x2 + (c3 : ℤ) * x3 + (c4 : ℤ) * x4) x5 c5
  have h3 := abs_add_mul_le
    ((c1 : ℤ) * x1 + (c2 : ℤ) * x2 + (c3 : ℤ) * x3) x4 c4
  have h2 := abs_add_mul_le ((c1 : ℤ) * x1 + (c2 : ℤ) * x2) x3 c3
  have h1 := abs_add_mul_le ((c1 : ℤ) * x1) x2 c2
  have h0 : ((c1 : ℤ) * x1).natAbs = c1 * x1.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [h0] at h1
  exact h6.trans (Nat.add_le_add_right
    (h5.trans (Nat.add_le_add_right
      (h4.trans (Nat.add_le_add_right
        (h3.trans (Nat.add_le_add_right
          (h2.trans (Nat.add_le_add_right h1 _)) _)) _)) _)) _)

private theorem weighted7_le (c1 c2 c3 c4 c5 c6 : ℕ)
    {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 B : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7)
    (hB : c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 + c6 * b6 + b7 ≤ B) :
    c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4 + c5 * a5 + c6 * a6 + a7 ≤ B := by
  refine le_trans ?_ hB
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left c1 h1) (Nat.mul_le_mul_left c2 h2))
            (Nat.mul_le_mul_left c3 h3))
          (Nat.mul_le_mul_left c4 h4))
        (Nat.mul_le_mul_left c5 h5))
      (Nat.mul_le_mul_left c6 h6))
    h7

private theorem lin7_abs_le (c1 c2 c3 c4 c5 c6 : ℕ) (x1 x2 x3 x4 x5 x6 x7 : ℤ)
    {b1 b2 b3 b4 b5 b6 b7 B : ℕ}
    (h1 : x1.natAbs ≤ b1) (h2 : x2.natAbs ≤ b2) (h3 : x3.natAbs ≤ b3)
    (h4 : x4.natAbs ≤ b4) (h5 : x5.natAbs ≤ b5) (h6 : x6.natAbs ≤ b6)
    (h7 : x7.natAbs ≤ b7)
    (hB : c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 + c6 * b6 + b7 ≤ B) :
    ((c1 : ℤ) * x1 + (c2 : ℤ) * x2 + (c3 : ℤ) * x3 + (c4 : ℤ) * x4 +
      (c5 : ℤ) * x5 + (c6 : ℤ) * x6 + x7).natAbs ≤ B :=
  (abs_sum7_le c1 c2 c3 c4 c5 c6 x1 x2 x3 x4 x5 x6 x7).trans
    (weighted7_le c1 c2 c3 c4 c5 c6 h1 h2 h3 h4 h5 h6 h7 hB)

private theorem quartic_quintic_caps (m : ℕ) (hm : 8 ≤ m) (E : ℕ → ℤ) (c₀ : ℤ)
    (hc₀ : c₀.natAbs ≤ 1)
    (hw : ∀ k < m,
      ((if (m - k) % 5 = 1 ∨ (m - k) % 5 = 4 then (1 : ℤ)
        else if (m - k) % 5 = 2 ∨ (m - k) % 5 = 3 then -1 else 0) + E k).natAbs ≤ 2) :
    let D₄ := fun j : ℕ =>
      if j + 4 < m then E j + 4 * E (j + 1) + 6 * E (j + 2) + 4 * E (j + 3) + E (j + 4)
      else if j + 4 = m then E (m - 4) + 4 * E (m - 3) + 6 * E (m - 2) + 4 * E (m - 1) + 2 * c₀
      else if j + 3 = m then E (m - 3) + 4 * E (m - 2) + 7 * E (m - 1) + 8 * c₀
      else E (m - 2) + 4 * E (m - 1) + 6 * c₀
    (E (m - 1) + 2 * c₀).natAbs ≤ 5 ∧
    (∀ j < m - 1, (D₄ j).natAbs ≤ if j + 2 = m then 19 else 38) ∧
    (∀ r < m - 2,
      (D₄ r + if r + 1 = m - 2 then 2 * D₄ (m - 2) else D₄ (r + 1)).natAbs ≤ 74) := by
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  change ∀ k < m, (p (m - k) + E k).natAbs ≤ 2 at hw
  intro D₄
  have hp1 : p 1 = 1 := by decide
  have hp2 : p 2 = -1 := by decide
  have hp3 : p 3 = -1 := by decide
  have hp4 : p 4 = 1 := by decide
  have hp5 : p 5 = 0 := by decide
  have hcm1 : (1 + E (m - 1)).natAbs ≤ 2 := by
    have h := hw (m - 1) (by omega)
    rw [show m - (m - 1) = 1 by omega, hp1] at h
    exact h
  have hcm2 : (-1 + E (m - 2)).natAbs ≤ 2 := by
    have h := hw (m - 2) (by omega)
    rw [show m - (m - 2) = 2 by omega, hp2] at h
    exact h
  have hcm3 : (-1 + E (m - 3)).natAbs ≤ 2 := by
    have h := hw (m - 3) (by omega)
    rw [show m - (m - 3) = 3 by omega, hp3] at h
    exact h
  have hcm4 : (1 + E (m - 4)).natAbs ≤ 2 := by
    have h := hw (m - 4) (by omega)
    rw [show m - (m - 4) = 4 by omega, hp4] at h
    exact h
  have hcm5 : (0 + E (m - 5)).natAbs ≤ 2 := by
    have h := hw (m - 5) (by omega)
    rw [show m - (m - 5) = 5 by omega, hp5] at h
    exact h
  have hz0 : (0 : ℤ).natAbs ≤ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hid : E (m - 1) + 2 * c₀ =
        ((1 : ℕ) : ℤ) * (1 + E (m - 1)) + ((2 : ℕ) : ℤ) * c₀ + ((0 : ℕ) : ℤ) * 0 +
          ((0 : ℕ) : ℤ) * 0 + ((0 : ℕ) : ℤ) * 0 + ((0 : ℕ) : ℤ) * 0 + (-1 : ℤ) := by
      push_cast; ring
    rw [hid]
    exact lin7_abs_le 1 2 0 0 0 0 _ _ _ _ _ _ _ hcm1 hc₀ hz0 hz0 hz0 hz0
      (by decide : (-1 : ℤ).natAbs ≤ 1) (by decide)
  · intro j hj
    by_cases hj2 : j + 2 = m
    · rw [if_pos hj2]
      have hD : D₄ j = E (m - 2) + 4 * E (m - 1) + 6 * c₀ := by
        dsimp only [D₄]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hid : E (m - 2) + 4 * E (m - 1) + 6 * c₀ =
          ((1 : ℕ) : ℤ) * (-1 + E (m - 2)) + ((4 : ℕ) : ℤ) * (1 + E (m - 1)) +
            ((6 : ℕ) : ℤ) * c₀ + ((0 : ℕ) : ℤ) * 0 + ((0 : ℕ) : ℤ) * 0 +
            ((0 : ℕ) : ℤ) * 0 + (-3 : ℤ) := by
        push_cast; ring
      rw [hD, hid]
      exact lin7_abs_le 1 4 6 0 0 0 _ _ _ _ _ _ _ hcm2 hcm1 hc₀ hz0 hz0 hz0
        (by decide : (-3 : ℤ).natAbs ≤ 3) (by decide)
    · rw [if_neg hj2]
      by_cases hj3 : j + 3 = m
      · have hD : D₄ j = E (m - 3) + 4 * E (m - 2) + 7 * E (m - 1) + 8 * c₀ := by
          dsimp only [D₄]
          rw [if_neg (by omega), if_neg (by omega), if_pos hj3]
        have hid : E (m - 3) + 4 * E (m - 2) + 7 * E (m - 1) + 8 * c₀ =
            ((1 : ℕ) : ℤ) * (-1 + E (m - 3)) + ((4 : ℕ) : ℤ) * (-1 + E (m - 2)) +
              ((7 : ℕ) : ℤ) * (1 + E (m - 1)) + ((8 : ℕ) : ℤ) * c₀ + ((0 : ℕ) : ℤ) * 0 +
              ((0 : ℕ) : ℤ) * 0 + (-2 : ℤ) := by
          push_cast; ring
        rw [hD, hid]
        exact lin7_abs_le 1 4 7 8 0 0 _ _ _ _ _ _ _ hcm3 hcm2 hcm1 hc₀ hz0 hz0
          (by decide : (-2 : ℤ).natAbs ≤ 2) (by decide)
      · by_cases hj4 : j + 4 = m
        · have hD : D₄ j = E (m - 4) + 4 * E (m - 3) + 6 * E (m - 2) + 4 * E (m - 1) + 2 * c₀ := by
            dsimp only [D₄]
            rw [if_neg (by omega), if_pos hj4]
          have hid : E (m - 4) + 4 * E (m - 3) + 6 * E (m - 2) + 4 * E (m - 1) + 2 * c₀ =
              ((1 : ℕ) : ℤ) * (1 + E (m - 4)) + ((4 : ℕ) : ℤ) * (-1 + E (m - 3)) +
                ((6 : ℕ) : ℤ) * (-1 + E (m - 2)) + ((4 : ℕ) : ℤ) * (1 + E (m - 1)) +
                ((2 : ℕ) : ℤ) * c₀ + ((0 : ℕ) : ℤ) * 0 + (5 : ℤ) := by
            push_cast; ring
          rw [hD, hid]
          exact lin7_abs_le 1 4 6 4 2 0 _ _ _ _ _ _ _ hcm4 hcm3 hcm2 hcm1 hc₀ hz0
            (by decide : (5 : ℤ).natAbs ≤ 5) (by decide)
        · have hj4_lt : j + 4 < m := by omega
          have hD : D₄ j = E j + 4 * E (j + 1) + 6 * E (j + 2) + 4 * E (j + 3) + E (j + 4) := by
            dsimp only [D₄]
            rw [if_pos hj4_lt]
          rw [hD]
          let s : ℕ := m - (j + 4)
          have hq :
              (p (s + 4) + 4 * p (s + 3) + 6 * p (s + 2) + 4 * p (s + 1) + p s).natAbs ≤ 6 :=
            p_quartic_bound s
          have hqn :
              (-(p (s + 4) + 4 * p (s + 3) + 6 * p (s + 2) + 4 * p (s + 1) + p s)).natAbs ≤ 6 := by
            simpa only [Int.natAbs_neg] using hq
          have hc0 := hw j (by omega)
          have hc1 := hw (j + 1) (by omega)
          have hc2 := hw (j + 2) (by omega)
          have hc3 := hw (j + 3) (by omega)
          have hc4 := hw (j + 4) (by omega)
          rw [show m - j = s + 4 by dsimp [s]; omega] at hc0
          rw [show m - (j + 1) = s + 3 by dsimp [s]; omega] at hc1
          rw [show m - (j + 2) = s + 2 by dsimp [s]; omega] at hc2
          rw [show m - (j + 3) = s + 1 by dsimp [s]; omega] at hc3
          rw [show m - (j + 4) = s by rfl] at hc4
          have hid : E j + 4 * E (j + 1) + 6 * E (j + 2) + 4 * E (j + 3) + E (j + 4) =
              ((1 : ℕ) : ℤ) * (p (s + 4) + E j) + ((4 : ℕ) : ℤ) * (p (s + 3) + E (j + 1)) +
                ((6 : ℕ) : ℤ) * (p (s + 2) + E (j + 2)) + ((4 : ℕ) : ℤ) * (p (s + 1) + E (j + 3)) +
                ((1 : ℕ) : ℤ) * (p s + E (j + 4)) + ((0 : ℕ) : ℤ) * 0 +
                (-(p (s + 4) + 4 * p (s + 3) + 6 * p (s + 2) + 4 * p (s + 1) + p s)) := by
            push_cast; ring
          rw [hid]
          exact lin7_abs_le 1 4 6 4 1 0 _ _ _ _ _ _ _ hc0 hc1 hc2 hc3 hc4 hz0 hqn (by decide)
  · intro r hr
    by_cases hrm3 : r + 1 = m - 2
    · rw [if_pos hrm3]
      have hDr : D₄ r = E (m - 3) + 4 * E (m - 2) + 7 * E (m - 1) + 8 * c₀ := by
        dsimp only [D₄]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hDm2 : D₄ (m - 2) = E (m - 2) + 4 * E (m - 1) + 6 * c₀ := by
        dsimp only [D₄]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hid : D₄ r + 2 * D₄ (m - 2) =
          ((1 : ℕ) : ℤ) * (-1 + E (m - 3)) + ((6 : ℕ) : ℤ) * (-1 + E (m - 2)) +
            ((15 : ℕ) : ℤ) * (1 + E (m - 1)) + ((20 : ℕ) : ℤ) * c₀ + ((0 : ℕ) : ℤ) * 0 +
            ((0 : ℕ) : ℤ) * 0 + (-8 : ℤ) := by
        rw [hDr, hDm2]; push_cast; ring
      rw [hid]
      exact lin7_abs_le 1 6 15 20 0 0 _ _ _ _ _ _ _ hcm3 hcm2 hcm1 hc₀ hz0 hz0
        (by decide : (-8 : ℤ).natAbs ≤ 8) (by decide)
    · rw [if_neg hrm3]
      by_cases hrm4 : r + 4 = m
      · have hDr : D₄ r =
            E (m - 4) + 4 * E (m - 3) + 6 * E (m - 2) + 4 * E (m - 1) + 2 * c₀ := by
          dsimp only [D₄]
          rw [if_neg (by omega), if_pos hrm4]
        have hDr1 : D₄ (r + 1) = E (m - 3) + 4 * E (m - 2) + 7 * E (m - 1) + 8 * c₀ := by
          dsimp only [D₄]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hid : D₄ r + D₄ (r + 1) =
            ((1 : ℕ) : ℤ) * (1 + E (m - 4)) + ((5 : ℕ) : ℤ) * (-1 + E (m - 3)) +
              ((10 : ℕ) : ℤ) * (-1 + E (m - 2)) + ((11 : ℕ) : ℤ) * (1 + E (m - 1)) +
              ((10 : ℕ) : ℤ) * c₀ + ((0 : ℕ) : ℤ) * 0 + (3 : ℤ) := by
          rw [hDr, hDr1]; push_cast; ring
        rw [hid]
        exact lin7_abs_le 1 5 10 11 10 0 _ _ _ _ _ _ _ hcm4 hcm3 hcm2 hcm1 hc₀ hz0
          (by decide : (3 : ℤ).natAbs ≤ 3) (by decide)
      · by_cases hrm5 : r + 5 = m
        · have hrm5_eq : r = m - 5 := by omega
          have hDr : D₄ r =
              E (m - 5) + 4 * E (m - 4) + 6 * E (m - 3) + 4 * E (m - 2) + E (m - 1) := by
            dsimp only [D₄]
            rw [if_pos (by omega : r + 4 < m)]
            rw [hrm5_eq, show m - 5 + 1 = m - 4 by omega, show m - 5 + 2 = m - 3 by omega,
              show m - 5 + 3 = m - 2 by omega, show m - 5 + 4 = m - 1 by omega]
          have hDr1 : D₄ (r + 1) =
              E (m - 4) + 4 * E (m - 3) + 6 * E (m - 2) + 4 * E (m - 1) + 2 * c₀ := by
            dsimp only [D₄]
            rw [if_neg (by omega), if_pos (by omega : r + 1 + 4 = m)]
          have hid : D₄ r + D₄ (r + 1) =
              ((1 : ℕ) : ℤ) * (0 + E (m - 5)) + ((5 : ℕ) : ℤ) * (1 + E (m - 4)) +
                ((10 : ℕ) : ℤ) * (-1 + E (m - 3)) + ((10 : ℕ) : ℤ) * (-1 + E (m - 2)) +
                ((5 : ℕ) : ℤ) * (1 + E (m - 1)) + ((2 : ℕ) : ℤ) * c₀ + (10 : ℤ) := by
            rw [hDr, hDr1]; push_cast; ring
          rw [hid]
          exact lin7_abs_le 1 5 10 10 5 2 _ _ _ _ _ _ _ hcm5 hcm4 hcm3 hcm2 hcm1 hc₀
            (by decide : (10 : ℤ).natAbs ≤ 10) (by decide)
        · have hr5_lt : r + 5 < m := by omega
          have hDr : D₄ r = E r + 4 * E (r + 1) + 6 * E (r + 2) + 4 * E (r + 3) + E (r + 4) := by
            dsimp only [D₄]
            rw [if_pos (by omega : r + 4 < m)]
          have hDr1 : D₄ (r + 1) =
              E (r + 1) + 4 * E (r + 2) + 6 * E (r + 3) + 4 * E (r + 4) + E (r + 5) := by
            dsimp only [D₄]
            rw [if_pos (by omega : r + 1 + 4 < m)]
          let s : ℕ := m - (r + 5)
          have hq5 :
              (p (s + 5) + 5 * p (s + 4) + 10 * p (s + 3) + 10 * p (s + 2) + 5 * p (s + 1) +
                p s).natAbs ≤ 10 :=
            p_quintic_bound s
          have hq5n :
              (-(p (s + 5) + 5 * p (s + 4) + 10 * p (s + 3) + 10 * p (s + 2) + 5 * p (s + 1) +
                p s)).natAbs ≤ 10 := by
            simpa only [Int.natAbs_neg] using hq5
          have hc0 := hw r (by omega)
          have hc1 := hw (r + 1) (by omega)
          have hc2 := hw (r + 2) (by omega)
          have hc3 := hw (r + 3) (by omega)
          have hc4 := hw (r + 4) (by omega)
          have hc5 := hw (r + 5) (by omega)
          rw [show m - r = s + 5 by dsimp [s]; omega] at hc0
          rw [show m - (r + 1) = s + 4 by dsimp [s]; omega] at hc1
          rw [show m - (r + 2) = s + 3 by dsimp [s]; omega] at hc2
          rw [show m - (r + 3) = s + 2 by dsimp [s]; omega] at hc3
          rw [show m - (r + 4) = s + 1 by dsimp [s]; omega] at hc4
          rw [show m - (r + 5) = s by rfl] at hc5
          have hid : D₄ r + D₄ (r + 1) =
              ((1 : ℕ) : ℤ) * (p (s + 5) + E r) + ((5 : ℕ) : ℤ) * (p (s + 4) + E (r + 1)) +
                ((10 : ℕ) : ℤ) * (p (s + 3) + E (r + 2)) + ((10 : ℕ) : ℤ) * (p (s + 2) + E (r + 3)) +
                ((5 : ℕ) : ℤ) * (p (s + 1) + E (r + 4)) + ((1 : ℕ) : ℤ) * (p s + E (r + 5)) +
                (-(p (s + 5) + 5 * p (s + 4) + 10 * p (s + 3) + 10 * p (s + 2) + 5 * p (s + 1) +
                  p s)) := by
            rw [hDr, hDr1]; push_cast; ring
          rw [hid]
          exact lin7_abs_le 1 5 10 10 5 1 _ _ _ _ _ _ _ hc0 hc1 hc2 hc3 hc4 hc5 hq5n (by decide)

theorem prove_h1 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m hm
  refine ⟨?_, ?_⟩
  · intro W q_top c₀
    exact quartic_green_pde m hm W q_top c₀
  · intro E c₀ hc₀ hw
    exact quartic_quintic_caps m hm E c₀ hc₀ hw

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.prove_h1
