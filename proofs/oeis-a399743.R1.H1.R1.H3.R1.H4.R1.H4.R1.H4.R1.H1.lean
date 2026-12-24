import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

open Finset

private theorem dvd_two_consec (a : ℕ) : 2 ∣ a * (a + 1) := by
  have hmod : (a * (a + 1)) % 2 = ((a % 2) * ((a % 2) + 1)) % 2 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
  apply Nat.dvd_of_mod_eq_zero
  rw [hmod]
  interval_cases (a % 2) <;> decide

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

private theorem sg_add_succ (k M : ℕ) (hk : k < M) (V : ℕ → ℤ) :
    let sg := fun i : ℕ => ∑ r ∈ Ico i M, (-1 : ℤ) ^ (r - i) * (((r - i + 1 : ℕ) : ℤ) * V r)
    sg k + sg (k + 1) = ∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * V r := by
  intro sg
  have hsplit_sg : sg k = V k +
      ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * (((r - k + 1 : ℕ) : ℤ) * V r) := by
    dsimp only [sg]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  have hsplit_u : (∑ r ∈ Ico k M, (-1 : ℤ) ^ (r - k) * V r) =
      V k + ∑ r ∈ Ico (k + 1) M, (-1 : ℤ) ^ (r - k) * V r := by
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

private theorem cubic_green_pde (m : ℕ) (hm : 6 ≤ m) (V : ℕ → ℤ) (q_top c₀ : ℤ) :
    let E₃ := fun k : ℕ =>
      (∑ r ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    E₃ (m - 1) + 2 * c₀ = q_top ∧
    ∀ r < m - 1,
      (if r + 3 < m then E₃ r + 3 * E₃ (r + 1) + 3 * E₃ (r + 2) + E₃ (r + 3)
       else if r + 3 = m then E₃ (m - 3) + 3 * E₃ (m - 2) + 3 * E₃ (m - 1) + 2 * c₀
       else E₃ (m - 2) + 4 * E₃ (m - 1) + 6 * c₀) = V r := by
  intro E₃
  have hEm1 : E₃ (m - 1) = q_top - 2 * c₀ := by
    dsimp only [E₃]
    rw [show Ico (m - 1) (m - 1) = ∅ by simp, sum_empty, Nat.sub_self,
      show m - (m - 1) = 1 by omega]
    norm_num
    ring
  have hsing2 : Ico (m - 2) (m - 1) = {m - 2} := by
    ext x
    simp only [mem_Ico, mem_singleton]
    omega
  have hEm2 : E₃ (m - 2) = V (m - 2) - 4 * q_top + 2 * c₀ := by
    dsimp only [E₃]
    rw [hsing2, sum_singleton, Nat.sub_self, show m - 1 - (m - 2) = 1 by omega,
      show m - (m - 2) = 2 by omega]
    norm_num
    ring
  have hpair3 : Ico (m - 3) (m - 1) = insert (m - 3) {m - 2} := by
    ext x
    simp only [mem_Ico, mem_insert, mem_singleton]
    omega
  have hEm3 : E₃ (m - 3) = V (m - 3) - 3 * V (m - 2) + 9 * q_top - 2 * c₀ := by
    dsimp only [E₃]
    rw [hpair3, sum_insert (by simp; omega), sum_singleton, Nat.sub_self,
      show m - 2 - (m - 3) = 1 by omega, show m - 1 - (m - 3) = 2 by omega,
      show m - (m - 3) = 3 by omega]
    norm_num
    ring
  refine ⟨by linarith [hEm1], ?_⟩
  intro r hr
  by_cases hr3 : r + 3 < m
  · rw [if_pos hr3]
    let M : ℕ := m - 1
    let st := fun i : ℕ =>
      ∑ j ∈ Ico i M, (-1 : ℤ) ^ (j - i) * ((((j - i + 1) * (j - i + 2) / 2 : ℕ) : ℤ) * V j)
    let sg := fun i : ℕ => ∑ j ∈ Ico i M, (-1 : ℤ) ^ (j - i) * (((j - i + 1 : ℕ) : ℤ) * V j)
    let su := fun i : ℕ => ∑ j ∈ Ico i M, (-1 : ℤ) ^ (j - i) * V j
    have ht0 := tri_sum_add_succ r M (by dsimp [M]; omega) V
    have ht1 := tri_sum_add_succ (r + 1) M (by dsimp [M]; omega) V
    have ht2 := tri_sum_add_succ (r + 2) M (by dsimp [M]; omega) V
    have hg0 := sg_add_succ r M (by dsimp [M]; omega) V
    have hg1 := sg_add_succ (r + 1) M (by dsimp [M]; omega) V
    have hu0 := su_add_succ r M (by dsimp [M]; omega) V
    change st r + st (r + 1) = sg r at ht0
    change st (r + 1) + st (r + 2) = sg (r + 1) at ht1
    change st (r + 2) + st (r + 3) = sg (r + 2) at ht2
    change sg r + sg (r + 1) = su r at hg0
    change sg (r + 1) + sg (r + 2) = su (r + 1) at hg1
    change su r + su (r + 1) = V r at hu0
    have hst_comb : st r + 3 * st (r + 1) + 3 * st (r + 2) + st (r + 3) = V r := by
      linarith
    let L : ℕ := m - 1 - (r + 3)
    have ha0 : m - 1 - r = L + 3 := by dsimp [L]; omega
    have ha1 : m - 1 - (r + 1) = L + 2 := by dsimp [L]; omega
    have ha2 : m - 1 - (r + 2) = L + 1 := by dsimp [L]; omega
    have ha3 : m - 1 - (r + 3) = L := rfl
    have hb0 : m - r = L + 4 := by dsimp [L]; omega
    have hb1 : m - (r + 1) = L + 3 := by dsimp [L]; omega
    have hb2 : m - (r + 2) = L + 2 := by dsimp [L]; omega
    have hb3 : m - (r + 3) = L + 1 := by dsimp [L]; omega
    have htail_zero :
        ((-1 : ℤ) ^ (L + 3) * (((L + 4 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 4) * (2 * c₀)) +
        3 * ((-1 : ℤ) ^ (L + 2) * (((L + 3 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 3) * (2 * c₀)) +
        3 * ((-1 : ℤ) ^ (L + 1) * (((L + 2 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 2) * (2 * c₀)) +
        ((-1 : ℤ) ^ L * (((L + 1 : ℕ) : ℤ) ^ 2 * q_top) +
          (-1 : ℤ) ^ (L + 1) * (2 * c₀)) = 0 := by
      rw [show L + 4 = L + 3 + 1 by omega, show L + 3 = L + 2 + 1 by omega,
        show L + 2 = L + 1 + 1 by omega]
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    have hE0 : E₃ r = st r + (-1 : ℤ) ^ (L + 3) * (((L + 4 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 4) * (2 * c₀) := by
      dsimp only [E₃, st, M]
      rw [ha0, hb0]
    have hE1 : E₃ (r + 1) = st (r + 1) + (-1 : ℤ) ^ (L + 2) * (((L + 3 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 3) * (2 * c₀) := by
      dsimp only [E₃, st, M]
      rw [ha1, hb1]
    have hE2 : E₃ (r + 2) = st (r + 2) + (-1 : ℤ) ^ (L + 1) * (((L + 2 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 2) * (2 * c₀) := by
      dsimp only [E₃, st, M]
      rw [ha2, hb2]
    have hE3 : E₃ (r + 3) = st (r + 3) + (-1 : ℤ) ^ L * (((L + 1 : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (L + 1) * (2 * c₀) := by
      dsimp only [E₃, st, M]
      rw [ha3, hb3]
    rw [hE0, hE1, hE2, hE3]
    linarith
  · rw [if_neg hr3]
    by_cases hr3_eq : r + 3 = m
    · rw [if_pos hr3_eq]
      have hrm3 : r = m - 3 := by omega
      rw [hrm3, hEm3, hEm2, hEm1]
      ring
    · rw [if_neg hr3_eq]
      have hrm2 : r = m - 2 := by omega
      rw [hrm2, hEm2, hEm1]
      ring

private theorem p_cubic_bound (s : ℕ) :
    let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
    (p (s + 3) + 3 * p (s + 2) + 3 * p (s + 1) + p s).natAbs ≤ 4 := by
  intro p
  have hmod : s % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hm : s % 5
  · have h1 : (s + 1) % 5 = 1 := by omega
    have h2 : (s + 2) % 5 = 2 := by omega
    have h3 : (s + 3) % 5 = 3 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3]
    decide
  · have h1 : (s + 1) % 5 = 2 := by omega
    have h2 : (s + 2) % 5 = 3 := by omega
    have h3 : (s + 3) % 5 = 4 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3]
    decide
  · have h1 : (s + 1) % 5 = 3 := by omega
    have h2 : (s + 2) % 5 = 4 := by omega
    have h3 : (s + 3) % 5 = 0 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3]
    decide
  · have h1 : (s + 1) % 5 = 4 := by omega
    have h2 : (s + 2) % 5 = 0 := by omega
    have h3 : (s + 3) % 5 = 1 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3]
    decide
  · have h1 : (s + 1) % 5 = 0 := by omega
    have h2 : (s + 2) % 5 = 1 := by omega
    have h3 : (s + 3) % 5 = 2 := by omega
    dsimp only [p]
    rw [hm, h1, h2, h3]
    decide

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

private theorem helmholtz_quartic_caps (m : ℕ) (hm : 6 ≤ m) (E : ℕ → ℤ) (c₀ : ℤ)
    (hc₀ : c₀.natAbs ≤ 1)
    (hw : ∀ k < m,
      ((if (m - k) % 5 = 1 ∨ (m - k) % 5 = 4 then (1 : ℤ)
        else if (m - k) % 5 = 2 ∨ (m - k) % 5 = 3 then -1 else 0) + E k).natAbs ≤ 2) :
    let D₃ := fun r : ℕ =>
      if r + 3 < m then E r + 3 * E (r + 1) + 3 * E (r + 2) + E (r + 3)
      else if r + 3 = m then E (m - 3) + 3 * E (m - 2) + 3 * E (m - 1) + 2 * c₀
      else E (m - 2) + 4 * E (m - 1) + 6 * c₀
    (E (m - 1) + 2 * c₀).natAbs ≤ 5 ∧
    (∀ r < m - 1, (D₃ r).natAbs ≤ 20) ∧
    (∀ j < m - 1,
      (D₃ j + if j + 1 = m - 1 then 0 else D₃ (j + 1)).natAbs ≤
        if j + 2 = m then 19 else 38) := by
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  change ∀ k < m, (p (m - k) + E k).natAbs ≤ 2 at hw
  intro D₃
  have hp1 : p 1 = 1 := by decide
  have hp2 : p 2 = -1 := by decide
  have hp3 : p 3 = -1 := by decide
  have hp4 : p 4 = 1 := by decide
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
  refine ⟨by omega, ?_, ?_⟩
  · intro r hr
    dsimp only [D₃]
    by_cases hr3 : r + 3 < m
    · rw [if_pos hr3]
      have hc0 := hw r (by omega)
      have hc1 := hw (r + 1) (by omega)
      have hc2 := hw (r + 2) (by omega)
      have hc3 := hw (r + 3) hr3
      let s : ℕ := m - (r + 3)
      have hcub : (p (s + 3) + 3 * p (s + 2) + 3 * p (s + 1) + p s).natAbs ≤ 4 :=
        p_cubic_bound s
      rw [show m - r = s + 3 by dsimp [s]; omega] at hc0
      rw [show m - (r + 1) = s + 2 by dsimp [s]; omega] at hc1
      rw [show m - (r + 2) = s + 1 by dsimp [s]; omega] at hc2
      rw [show m - (r + 3) = s by rfl] at hc3
      omega
    · rw [if_neg hr3]
      by_cases hr3_eq : r + 3 = m
      · rw [if_pos hr3_eq]
        omega
      · rw [if_neg hr3_eq]
        omega
  · intro j hj
    by_cases hj2 : j + 2 = m
    · rw [if_pos hj2, if_pos (by omega : j + 1 = m - 1), add_zero]
      dsimp only [D₃]
      rw [if_neg (by omega : ¬ (j + 3 < m)), if_neg (by omega : j + 3 ≠ m)]
      omega
    · rw [if_neg hj2, if_neg (by omega : j + 1 ≠ m - 1)]
      by_cases hj3 : j + 3 = m
      · have hD0 : D₃ j = E (m - 3) + 3 * E (m - 2) + 3 * E (m - 1) + 2 * c₀ := by
          dsimp only [D₃]
          rw [if_neg (by omega), if_pos hj3]
        have hD1 : D₃ (j + 1) = E (m - 2) + 4 * E (m - 1) + 6 * c₀ := by
          dsimp only [D₃]
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hD0, hD1]
        omega
      · by_cases hj4 : j + 4 = m
        · have hjeq : j = m - 4 := by omega
          have hj1 : j + 1 = m - 3 := by omega
          have hj2_eq : j + 2 = m - 2 := by omega
          have hj3_eq : j + 3 = m - 1 := by omega
          have hD0 : D₃ j = E (m - 4) + 3 * E (m - 3) + 3 * E (m - 2) + E (m - 1) := by
            dsimp only [D₃]
            rw [if_pos (by omega : j + 3 < m), hj1, hj2_eq, hj3_eq, hjeq]
          have hD1 : D₃ (j + 1) = E (m - 3) + 3 * E (m - 2) + 3 * E (m - 1) + 2 * c₀ := by
            dsimp only [D₃]
            rw [if_neg (by omega : ¬ (j + 1 + 3 < m)), if_pos (by omega : j + 1 + 3 = m)]
          rw [hD0, hD1]
          omega
        · have hj4_lt : j + 4 < m := by omega
          have hD0 : D₃ j = E j + 3 * E (j + 1) + 3 * E (j + 2) + E (j + 3) := by
            dsimp only [D₃]
            rw [if_pos (by omega)]
          have hD1 : D₃ (j + 1) = E (j + 1) + 3 * E (j + 2) + 3 * E (j + 3) + E (j + 4) := by
            dsimp only [D₃]
            rw [if_pos (by omega)]
          rw [hD0, hD1]
          have hc0 := hw j (by omega)
          have hc1 := hw (j + 1) (by omega)
          have hc2 := hw (j + 2) (by omega)
          have hc3 := hw (j + 3) (by omega)
          have hc4 := hw (j + 4) hj4_lt
          let s : ℕ := m - (j + 4)
          have hqrt :
              (p (s + 4) + 4 * p (s + 3) + 6 * p (s + 2) + 4 * p (s + 1) + p s).natAbs ≤ 6 :=
            p_quartic_bound s
          rw [show m - j = s + 4 by dsimp [s]; omega] at hc0
          rw [show m - (j + 1) = s + 3 by dsimp [s]; omega] at hc1
          rw [show m - (j + 2) = s + 2 by dsimp [s]; omega] at hc2
          rw [show m - (j + 3) = s + 1 by dsimp [s]; omega] at hc3
          rw [show m - (j + 4) = s by rfl] at hc4
          omega

theorem prove_h1 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m hm
  dsimp only
  refine ⟨?_, ?_⟩
  · intro V q_top c₀
    exact cubic_green_pde m hm V q_top c₀
  · intro E c₀ hc₀ hw
    exact helmholtz_quartic_caps m hm E c₀ hc₀ hw

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.prove_h1
