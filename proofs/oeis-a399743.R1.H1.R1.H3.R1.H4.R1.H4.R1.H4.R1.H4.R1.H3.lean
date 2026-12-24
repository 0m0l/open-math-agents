import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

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

private theorem dvd_twelve_wtop (a : ℕ) : 12 ∣ a * (a + 1) * (a + 1) * (a + 2) := by
  have hmod : (a * (a + 1) * (a + 1) * (a + 2)) % 12 =
      ((a % 12) * ((a % 12) + 1) * ((a % 12) + 1) * ((a % 12) + 2)) % 12 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hlt : a % 12 < 12 := Nat.mod_lt a (by decide)
  apply Nat.dvd_of_mod_eq_zero
  rw [hmod]
  interval_cases (a % 12) <;> decide

private theorem dvd_twentyfour_consec (a : ℕ) : 24 ∣ a * (a + 1) * (a + 2) * (a + 3) := by
  have hmod : (a * (a + 1) * (a + 2) * (a + 3)) % 24 =
      ((a % 24) * ((a % 24) + 1) * ((a % 24) + 2) * ((a % 24) + 3)) % 24 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hlt : a % 24 < 24 := Nat.mod_lt a (by decide)
  apply Nat.dvd_of_mod_eq_zero
  rw [hmod]
  interval_cases (a % 24) <;> decide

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

private theorem pent_diff (t : ℕ) :
    (((t + 2) * (t + 3) * (t + 4) * (t + 5) / 24 : ℕ) : ℤ) -
      (((t + 1) * (t + 2) * (t + 3) * (t + 4) / 24 : ℕ) : ℤ) =
      (((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) := by
  have hd1 : 24 ∣ (t + 2) * (t + 3) * (t + 4) * (t + 5) := by
    simpa only [show t + 2 + 1 = t + 3 by omega, show t + 2 + 2 = t + 4 by omega,
      show t + 2 + 3 = t + 5 by omega] using dvd_twentyfour_consec (t + 2)
  have hd2 : 24 ∣ (t + 1) * (t + 2) * (t + 3) * (t + 4) := by
    simpa only [show t + 1 + 1 = t + 2 by omega, show t + 1 + 2 = t + 3 by omega,
      show t + 1 + 3 = t + 4 by omega] using dvd_twentyfour_consec (t + 1)
  have hd3 : 6 ∣ (t + 2) * (t + 3) * (t + 4) := by
    simpa only [show t + 2 + 1 = t + 3 by omega, show t + 2 + 2 = t + 4 by omega] using
      dvd_six_consec (t + 2)
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd1)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd2)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hd3)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  have h24mul :
      ((((t + 2) * (t + 3) * (t + 4) * (t + 5) / 24 : ℕ) : ℤ) -
        (((t + 1) * (t + 2) * (t + 3) * (t + 4) / 24 : ℕ) : ℤ)) * 24 =
        (((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) * 24 := by
    linear_combination h1 - h2 - 4 * h3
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

private theorem pent_sum_add_succ (k M : ℕ) (hk : k < M) (f : ℕ → ℤ) :
    let spent := fun i : ℕ =>
      ∑ r ∈ Ico i M,
        (-1 : ℤ) ^ (r - i) *
          ((((r - i + 1) * (r - i + 2) * (r - i + 3) * (r - i + 4) / 24 : ℕ) : ℤ) * f r)
    spent k + spent (k + 1) =
      ∑ r ∈ Ico k M,
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) * (r - k + 3) / 6 : ℕ) : ℤ) * f r) := by
  intro spent
  have hsplit_pent : spent k = f k +
      ∑ r ∈ Ico (k + 1) M,
        (-1 : ℤ) ^ (r - k) *
          ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * f r) := by
    dsimp only [spent]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  have hsplit_tet :
      (∑ r ∈ Ico k M,
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) * (r - k + 3) / 6 : ℕ) : ℤ) * f r)) =
        f k + ∑ r ∈ Ico (k + 1) M,
          (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) * (r - k + 3) / 6 : ℕ) : ℤ) * f r) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add]
    norm_num
  rw [hsplit_pent, hsplit_tet]
  dsimp only [spent]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hrk : k + 1 ≤ r := (mem_Ico.mp hr).1
  let t : ℕ := r - (k + 1)
  have he1 : r - (k + 1) = t := rfl
  have he0 : r - k = t + 1 := by omega
  have hpd := pent_diff t
  rw [he0, he1, show t + 1 + 1 = t + 2 by omega, show t + 1 + 2 = t + 3 by omega,
    show t + 1 + 3 = t + 4 by omega, show t + 1 + 4 = t + 5 by omega, pow_succ]
  calc
    (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) * (t + 4) * (t + 5) / 24 : ℕ) : ℤ) * f r) +
        (-1 : ℤ) ^ t * ((((t + 1) * (t + 2) * (t + 3) * (t + 4) / 24 : ℕ) : ℤ) * f r)
      = (-1 : ℤ) ^ t * (-1) *
          (((((t + 2) * (t + 3) * (t + 4) * (t + 5) / 24 : ℕ) : ℤ) -
            (((t + 1) * (t + 2) * (t + 3) * (t + 4) / 24 : ℕ) : ℤ)) * f r) := by ring
    _ = (-1 : ℤ) ^ t * (-1) * ((((t + 2) * (t + 3) * (t + 4) / 6 : ℕ) : ℤ) * f r) := by rw [hpd]

private theorem double_alt_eq_lin (M : ℕ) (X : ℕ → ℤ) :
    let u := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * X j
    let su := fun k : ℕ => ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * u r
    let sg := fun k : ℕ => ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * X j)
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
    have hg_step := sg_add_succ k M hk_lt X
    change su k + su (k + 1) = u k at hu_step
    change sg k + sg (k + 1) = u k at hg_step
    rw [hk1_eq] at hu_step hg_step
    change su k = sg k
    linarith

private theorem lin_alt_eq_tri (M : ℕ) (X : ℕ → ℤ) :
    let u := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * X j
    let sg_u := fun k : ℕ => ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * u r)
    let st_X := fun k : ℕ =>
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * X j)
    ∀ d ≤ M, sg_u (M - d) = st_X (M - d) := by
  intro u sg_u st_X d
  induction d with
  | zero =>
    intro _
    simp [sg_u, st_X]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let k : ℕ := M - (d + 1)
    have hk_lt : k < M := by dsimp [k]; omega
    have hk1_eq : k + 1 = M - d := by dsimp [k]; omega
    have hg_step := sg_add_succ k M hk_lt u
    have ht_step := tri_sum_add_succ k M hk_lt X
    have hdbl := double_alt_eq_lin M X (M - k) (by omega)
    dsimp only at hdbl
    rw [show M - (M - k) = k by omega] at hdbl
    change sg_u k + sg_u (k + 1) = ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * u r at hg_step
    change st_X k + st_X (k + 1) =
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * X j) at ht_step
    rw [hdbl] at hg_step
    rw [hk1_eq] at hg_step ht_step
    change sg_u k = st_X k
    linarith

private theorem tri_alt_eq_tet (M : ℕ) (X : ℕ → ℤ) :
    let u := fun r : ℕ => ∑ j ∈ Ico r M, (-1 : ℤ) ^ (j - r) * X j
    let st_u := fun k : ℕ =>
      ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * u r)
    let stet_X := fun k : ℕ =>
      ∑ j ∈ Ico k M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * X j)
    ∀ d ≤ M, st_u (M - d) = stet_X (M - d) := by
  intro u st_u stet_X d
  induction d with
  | zero =>
    intro _
    simp [st_u, stet_X]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let k : ℕ := M - (d + 1)
    have hk_lt : k < M := by dsimp [k]; omega
    have hk1_eq : k + 1 = M - d := by dsimp [k]; omega
    have ht_step := tri_sum_add_succ k M hk_lt u
    have htet_step := tet_sum_add_succ k M hk_lt X
    have hlin := lin_alt_eq_tri M X (M - k) (by omega)
    dsimp only at hlin
    rw [show M - (M - k) = k by omega] at hlin
    change st_u k + st_u (k + 1) =
      ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * u r) at ht_step
    change stet_X k + stet_X (k + 1) =
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * X j) at htet_step
    rw [hlin] at ht_step
    rw [hk1_eq] at ht_step htet_step
    change st_u k = stet_X k
    linarith

private theorem tet_alt_eq_pent (M : ℕ) (X : ℕ → ℤ) :
    let u := fun j : ℕ => ∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * X r
    let stet_u := fun k : ℕ =>
      ∑ j ∈ Ico k M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * u j)
    let spent_X := fun k : ℕ =>
      ∑ r ∈ Ico k M,
        (-1 : ℤ) ^ (r - k) *
          ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)
    ∀ d ≤ M, stet_u (M - d) = spent_X (M - d) := by
  intro u stet_u spent_X d
  induction d with
  | zero =>
    intro _
    simp [stet_u, spent_X]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let k : ℕ := M - (d + 1)
    have hk_lt : k < M := by dsimp [k]; omega
    have hk1_eq : k + 1 = M - d := by dsimp [k]; omega
    have htet_step := tet_sum_add_succ k M hk_lt u
    have hpent_step := pent_sum_add_succ k M hk_lt X
    have htri := tri_alt_eq_tet M X (M - k) (by omega)
    dsimp only at htri
    rw [show M - (M - k) = k by omega] at htri
    change stet_u k + stet_u (k + 1) =
      ∑ j ∈ Ico k M, (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) / 2 : ℕ) : ℤ) * u j) at htet_step
    change spent_X k + spent_X (k + 1) =
      ∑ r ∈ Ico k M,
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) * (r - k + 3) / 6 : ℕ) : ℤ) * X r) at hpent_step
    rw [htri] at htet_step
    rw [hk1_eq] at htet_step hpent_step
    change stet_u k = spent_X k
    linarith

private theorem wtop_sum (L : ℕ) :
    (∑ t ∈ range L, 2 * (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ)) +
      (((L + 1) * (L + 2) * (L + 3) / 6 : ℕ) : ℤ) =
      (((L + 1) * (L + 2) * (L + 2) * (L + 3) / 12 : ℕ) : ℤ) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [sum_range_succ]
    have hdC0 : 12 ∣ (L + 1) * (L + 2) * (L + 2) * (L + 3) := by
      simpa only [show L + 1 + 1 = L + 2 by omega, show L + 1 + 2 = L + 3 by omega] using
        dvd_twelve_wtop (L + 1)
    have hdC1 : 12 ∣ (L + 1 + 1) * (L + 1 + 2) * (L + 1 + 2) * (L + 1 + 3) := by
      simpa only [show L + 2 + 1 = L + 3 by omega, show L + 2 + 2 = L + 4 by omega,
        show L + 1 + 1 = L + 2 by omega, show L + 1 + 2 = L + 3 by omega,
        show L + 1 + 3 = L + 4 by omega] using dvd_twelve_wtop (L + 2)
    have hdA : 6 ∣ (L + 1) * (L + 2) * (L + 3) := by
      simpa only [show L + 1 + 1 = L + 2 by omega, show L + 1 + 2 = L + 3 by omega] using
        dvd_six_consec (L + 1)
    have hdB : 6 ∣ (L + 1 + 1) * (L + 1 + 2) * (L + 1 + 3) := by
      simpa only [show L + 2 + 1 = L + 3 by omega, show L + 2 + 2 = L + 4 by omega,
        show L + 1 + 1 = L + 2 by omega, show L + 1 + 2 = L + 3 by omega,
        show L + 1 + 3 = L + 4 by omega] using dvd_six_consec (L + 2)
    have hC0 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hdC0)
    have hC1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hdC1)
    have hA := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hdA)
    have hB := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hdB)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hC0 hC1 hA hB
    have h12 :
        ((((L + 1) * (L + 2) * (L + 2) * (L + 3) / 12 : ℕ) : ℤ) +
          (((L + 1) * (L + 2) * (L + 3) / 6 : ℕ) : ℤ) +
          (((L + 1 + 1) * (L + 1 + 2) * (L + 1 + 3) / 6 : ℕ) : ℤ)) * 12 =
        (((L + 1 + 1) * (L + 1 + 2) * (L + 1 + 2) * (L + 1 + 3) / 12 : ℕ) : ℤ) * 12 := by
      linear_combination hC0 + 2 * hA + 2 * hB - hC1
    linarith

theorem prove_h3 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro m hm X w_top q_top c₀
  dsimp only
  intro k hk
  let M : ℕ := m - 2
  let W := fun j : ℕ =>
    if j < m - 2 then
      (∑ r ∈ Ico j (m - 2), (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (m - 2 - j) * (2 * w_top)
    else if j = m - 2 then w_top else 0
  suffices hsum :
      (∑ j ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) =
      (∑ r ∈ Ico k (m - 2),
        (-1 : ℤ) ^ (r - k) *
          ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)) +
        (-1 : ℤ) ^ (m - 2 - k) *
          ((((m - 1 - k) * (m - k) * (m - k) * (m - k + 1) / 12 : ℕ) : ℤ) * w_top) by
    dsimp only [W] at hsum
    linarith
  by_cases hkm2 : k ≤ m - 2
  · have hm1_eq : m - 1 = M + 1 := by dsimp [M]; omega
    have hM_eq : m - 2 = M := rfl
    have hkM : k ≤ M := hkm2
    rw [hm1_eq, hM_eq, Finset.sum_Ico_succ_top hkM]
    have hWM : W M = w_top := by
      dsimp only [W, M]
      rw [if_neg (by omega), if_pos rfl]
    rw [hWM]
    let u := fun j : ℕ => ∑ r ∈ Ico j M, (-1 : ℤ) ^ (r - j) * X r
    have hsplit_inner :
        (∑ j ∈ Ico k M,
          (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) =
        (∑ j ∈ Ico k M,
          (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * u j)) +
        (∑ j ∈ Ico k M,
          ((-1 : ℤ) ^ (M - k) * w_top) *
            (2 * (((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ))) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hjM : j < M := (mem_Ico.mp hj).2
      have hjk : k ≤ j := (mem_Ico.mp hj).1
      have hWj : W j = u j + (-1 : ℤ) ^ (M - j) * (2 * w_top) := by
        dsimp only [W, u]
        rw [hM_eq, if_pos hjM]
      have hpow : (-1 : ℤ) ^ (j - k) * (-1 : ℤ) ^ (M - j) = (-1 : ℤ) ^ (M - k) := by
        rw [← pow_add, show (j - k) + (M - j) = M - k by omega]
      rw [hWj]
      calc
        (-1 : ℤ) ^ (j - k) *
            ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) *
              (u j + (-1 : ℤ) ^ (M - j) * (2 * w_top)))
          = (-1 : ℤ) ^ (j - k) *
              ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * u j) +
            ((-1 : ℤ) ^ (j - k) * (-1 : ℤ) ^ (M - j)) *
              (w_top * (2 * (((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ))) := by ring
        _ = _ := by rw [hpow]; ring
    rw [hsplit_inner]
    have hpent := tet_alt_eq_pent M X (M - k) (by omega)
    dsimp only at hpent
    rw [show M - (M - k) = k by omega] at hpent
    change (∑ j ∈ Ico k M,
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * u j)) =
      ∑ r ∈ Ico k M,
        (-1 : ℤ) ^ (r - k) *
          ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r) at hpent
    rw [hpent]
    let L : ℕ := M - k
    have hMk : M - k = L := rfl
    have hm1k : M + 1 - k = L + 1 := by dsimp [L, M]; omega
    have hmk : m - k = L + 2 := by dsimp [L, M]; omega
    have hmk1 : m - k + 1 = L + 3 := by dsimp [L, M]; omega
    have hw_range :
        (∑ j ∈ Ico k M,
          ((-1 : ℤ) ^ (M - k) * w_top) *
            (2 * (((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ))) =
        ((-1 : ℤ) ^ L * w_top) *
          (∑ t ∈ range L, 2 * (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ)) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, hMk]
      congr 1
      apply sum_congr rfl
      intro t _
      rw [Nat.add_sub_cancel_left]
    rw [hw_range, hMk, hm1k, hmk1, hmk]
    have hws := wtop_sum L
    calc
      (∑ r ∈ Ico k M,
          (-1 : ℤ) ^ (r - k) *
            ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)) +
        (-1 : ℤ) ^ L * w_top *
          (∑ t ∈ range L, 2 * (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ)) +
        (-1 : ℤ) ^ L * ((((L + 1) * (L + 2) * (L + 3) / 6 : ℕ) : ℤ) * w_top)
      = (∑ r ∈ Ico k M,
          (-1 : ℤ) ^ (r - k) *
            ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)) +
        (-1 : ℤ) ^ L *
          (((∑ t ∈ range L, 2 * (((t + 1) * (t + 2) * (t + 3) / 6 : ℕ) : ℤ)) +
            (((L + 1) * (L + 2) * (L + 3) / 6 : ℕ) : ℤ)) * w_top) := by ring
      _ = _ := by rw [hws]
  · have hkm1 : k = m - 1 := by omega
    rw [hkm1, show Ico (m - 1) (m - 1) = ∅ by simp,
      show Ico (m - 1) (m - 2) = ∅ by simp [show ¬ (m - 1 < m - 2) by omega],
      sum_empty, Nat.sub_self]
    simp
    
end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3.prove_h3
