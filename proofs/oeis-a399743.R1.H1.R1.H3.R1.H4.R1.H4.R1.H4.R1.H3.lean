import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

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

private theorem su_add_succ (k M : ℕ) (hk : k < M) (f : ℕ → ℤ) :
    let su := fun i : ℕ => ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * f r
    su k + su (k + 1) = f k := by
  intro su
  have hsplit : su k = f k + ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * f r := by
    dsimp only [su]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hsplit]
  dsimp only [su]
  rw [add_assoc]
  suffices hcancel : (∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * f r) +
      (∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - (k + 1)) * f r) = 0 by
    linarith
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro r hr
  have hrk : k + 1 ≤ r := (mem_Ico.mp hr).1
  rw [show r - k = (r - (k + 1)) + 1 by omega, pow_succ]
  ring

private theorem sg_add_succ (k M : ℕ) (hk : k < M) (f : ℕ → ℤ) :
    let sg := fun i : ℕ => ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * (((r - i + 1 : ℕ) : ℤ) * f r)
    sg k + sg (k + 1) = ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * f r := by
  intro sg
  have hsplit_sg : sg k = f k +
      ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * f r) := by
    dsimp only [sg]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  have hsplit_u : (∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * f r) =
      f k + ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * f r := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hsplit_sg, hsplit_u]
  dsimp only [sg]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hrk : k + 1 ≤ r := (mem_Ico.mp hr).1
  let t : ℕ := r - (k + 1)
  have he1 : r - (k + 1) = t := rfl
  have he0 : r - k = t + 1 := by omega
  rw [he0, he1, pow_succ]
  push_cast
  ring

private theorem tri_sum_add_succ (k M : ℕ) (hk : k < M) (f : ℕ → ℤ) :
    let st := fun i : ℕ =>
      ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * ((((r - i + 1) * (r - i + 2) / 2 : ℕ) : ℤ) * f r)
    st k + st (k + 1) =
      ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * f r) := by
  intro st
  have hsplit_st : st k = f k +
      ∑ r ∈ Ico (k + 1) M,
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * f r) := by
    dsimp only [st]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  have hsplit_sg :
      (∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * f r)) =
        f k + ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * f r) := by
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
    (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) * f r) +
        (-1 : ℤ) ^ t * ((((t + 1) * (t + 2) / 2 : ℕ) : ℤ) * f r)
      = (-1 : ℤ) ^ t * (-1) *
          (((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) - (((t + 1) * (t + 2) / 2 : ℕ) : ℤ)) * f r) := by ring
    _ = (-1 : ℤ) ^ t * (-1) * (((t + 2 : ℕ) : ℤ) * f r) := by rw [htd]

private theorem tet_sum_add_succ (k M : ℕ) (hk : k < M) (f : ℕ → ℤ) :
    let stet := fun i : ℕ =>
      ∑ j ∈ Ico i M,
        (-1 : ℤ) ^ (j - i) * ((((j - i + 1) * (j - i + 2) * (j - i + 3) / 6 : ℕ) : ℤ) * f j)
    stet k + stet (k + 1) =
      ∑ j ∈ Ico k M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * f j) := by
  intro stet
  have hsplit_tet : stet k = f k +
      ∑ j ∈ Ico (k + 1) M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * f j) := by
    dsimp only [stet]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  have hsplit_tri :
      (∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * f j)) =
        f k + ∑ j ∈ Ico (k + 1) M,
          (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * f j) := by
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
    (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) * f j) +
        (-1 : ℤ) ^ t * ((((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ) * f j)
      = (-1 : ℤ) ^ t * (-1) *
          (((((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) -
            (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ)) * f j) := by ring
    _ = (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) / 2 : ℕ) : ℤ) * f j) := by rw [htd]

private theorem double_alt_eq_lin (M : ℕ) (W : ℕ → ℤ) :
    let V := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * W j
    let su := fun k : ℕ => ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * V r
    let sg := fun k : ℕ => ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * W j)
    ∀ d ≤ M, su (M - d) = sg (M - d) := by
  intro V su sg d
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
    have hu_step := su_add_succ k M hk_lt V
    have hg_step := sg_add_succ k M hk_lt W
    change su k + su (k + 1) = V k at hu_step
    change sg k + sg (k + 1) = V k at hg_step
    rw [hk1_eq] at hu_step hg_step
    change su k = sg k
    linarith

private theorem lin_alt_eq_tri (M : ℕ) (W : ℕ → ℤ) :
    let V := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * W j
    let sg_V := fun k : ℕ => ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r)
    let st_W := fun k : ℕ =>
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * W j)
    ∀ d ≤ M, sg_V (M - d) = st_W (M - d) := by
  intro V sg_V st_W d
  induction d with
  | zero =>
    intro _
    simp [sg_V, st_W]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let k : ℕ := M - (d + 1)
    have hk_lt : k < M := by dsimp [k]; omega
    have hk1_eq : k + 1 = M - d := by dsimp [k]; omega
    have hg_step := sg_add_succ k M hk_lt V
    have ht_step := tri_sum_add_succ k M hk_lt W
    have hdbl := double_alt_eq_lin M W (M - k) (by omega)
    dsimp only at hdbl
    rw [show M - (M - k) = k by omega] at hdbl
    change sg_V k + sg_V (k + 1) = ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * V r at hg_step
    change st_W k + st_W (k + 1) =
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * W j) at ht_step
    rw [hdbl] at hg_step
    rw [hk1_eq] at hg_step ht_step
    change sg_V k = st_W k
    linarith

private theorem tri_alt_eq_tet (M : ℕ) (W : ℕ → ℤ) :
    let V := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * W j
    let st_V := fun k : ℕ =>
      ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)
    let stet_W := fun k : ℕ =>
      ∑ j ∈ Ico k M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)
    ∀ d ≤ M, st_V (M - d) = stet_W (M - d) := by
  intro V st_V stet_W d
  induction d with
  | zero =>
    intro _
    simp [st_V, stet_W]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let k : ℕ := M - (d + 1)
    have hk_lt : k < M := by dsimp [k]; omega
    have hk1_eq : k + 1 = M - d := by dsimp [k]; omega
    have ht_step := tri_sum_add_succ k M hk_lt V
    have htet_step := tet_sum_add_succ k M hk_lt W
    have hlin := lin_alt_eq_tri M W (M - k) (by omega)
    dsimp only at hlin
    rw [show M - (M - k) = k by omega] at hlin
    change st_V k + st_V (k + 1) =
      ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r) at ht_step
    change stet_W k + stet_W (k + 1) =
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * W j) at htet_step
    rw [hlin] at ht_step
    rw [hk1_eq] at ht_step htet_step
    change st_V k = stet_W k
    linarith

theorem prove_h3 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro m hm W q_top c₀
  dsimp only
  intro k hk
  let M : ℕ := m - 1
  have hmain := tri_alt_eq_tet M W (M - k) (by dsimp [M]; omega)
  dsimp only at hmain
  rw [show M - (M - k) = k by dsimp [M]; omega] at hmain
  have hM_eq : m - 1 = M := rfl
  rw [hM_eq, hmain]

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.prove_h3
