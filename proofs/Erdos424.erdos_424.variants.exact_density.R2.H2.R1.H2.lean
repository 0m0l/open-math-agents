import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1
import Mathlib

/-
Proof of `Erdos424.erdos_424.variants.exact_density.R2.H2.R1.H2` (positive linear lower bound
for Hofstadter's generated set).

Attribution and License:
Adapted from `Dominik-O22/erdos424-density` (`E424/Input/*`), authored by Dominik Opwis
(Palomar Registry entry PALOMAR-2026-12-05-000051,
https://github.com/Dominik-O22/erdos424-density), licensed under the Apache License, Version 2.0.
Copyright Dominik Opwis. Licensed under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0).

Changes from upstream:
- Flattened `E424/Input/{Gen,Defs,Cert,Step,Drift,Leaves,Count,Main}.lean` into a single file
  compatible with Lean 4.33.1 and `tools/lint.py` (removed module headers, `@[ext]`, and
  `set_option linter.style.header false`).
- Added the equivalence bridge between `E424.Inp.Gen` and `Erdos424.generatedSet`, and derived
  `OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1.H2` from `E424.Inp.lower_density`.
-/

open Finset

namespace E424.Inp








inductive Gen : ℕ → Prop
  | two : Gen 2
  | three : Gen 3
  | mul_sub_one {a b : ℕ} : Gen a → Gen b → a ≠ b → Gen (a * b - 1)


def genSet : Set ℕ := {n | Gen n}

theorem mem_iff (n : ℕ) : n ∈ genSet ↔ Gen n := Iff.rfl

theorem Gen.five : Gen 5 := .mul_sub_one .two .three (by norm_num)
theorem Gen.nine : Gen 9 := .mul_sub_one .two .five (by norm_num)
theorem Gen.fourteen : Gen 14 := .mul_sub_one .three .five (by norm_num)
theorem Gen.seventeen : Gen 17 := .mul_sub_one .two .nine (by norm_num)


def Letter (a : ℕ) : Prop := a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 14

theorem Letter.gen {a : ℕ} (h : Letter a) : Gen a := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [.two, .three, .five, .nine, .fourteen]

theorem Letter.two_le {a : ℕ} (h : Letter a) : 2 ≤ a := by unfold Letter at h; omega
theorem Letter.le {a : ℕ} (h : Letter a) : a ≤ 14 := by unfold Letter at h; omega


def IsMap (Q c : ℕ) : Prop := c < Q ∧ ∀ x, Gen x → 14 < x → Gen (Q * x - c) ∧ 14 < Q * x - c

theorem IsMap.one : IsMap 1 0 := ⟨by norm_num, fun x hx h => by simpa using ⟨hx, h⟩⟩


theorem IsMap.step {Q c a : ℕ} (h : IsMap Q c) (ha : Letter a) : IsMap (a * Q) (a * c + 1) := by
  have h2 := ha.two_le
  obtain ⟨hc, hx⟩ := h
  have hle : a * (c + 1) ≤ a * Q := Nat.mul_le_mul_left _ hc
  refine ⟨by nlinarith, fun x hxG h14 => ?_⟩
  obtain ⟨hg, hb⟩ := hx x hxG h14
  have heq : a * Q * x - (a * c + 1) = a * (Q * x - c) - 1 := by
    rw [Nat.mul_sub, mul_assoc, Nat.sub_sub]
  rw [heq]
  have : 2 * (Q * x - c) ≤ a * (Q * x - c) := Nat.mul_le_mul_right _ h2
  exact ⟨.mul_sub_one ha.gen hg (by have := ha.le; omega), by omega⟩









structure Ex where
  e2 : ℕ
  e3 : ℕ
  e5 : ℕ
  e7 : ℕ
deriving DecidableEq

theorem Ex.ext_eq {a b : Ex} (h2 : a.e2 = b.e2) (h3 : a.e3 = b.e3) (h5 : a.e5 = b.e5)
    (h7 : a.e7 = b.e7) : a = b := by
  cases a; cases b; congr

namespace Ex

def slope (ν : Ex) : ℕ := 2 ^ ν.e2 * 3 ^ ν.e3 * 5 ^ ν.e5 * 7 ^ ν.e7


def om (ν : Ex) : ℕ := ν.e2 + ν.e3 + ν.e5 + ν.e7


def mul (ν : Ex) (a : ℕ) : Ex :=
  if a = 2 then { ν with e2 := ν.e2 + 1 }
  else if a = 3 then { ν with e3 := ν.e3 + 1 }
  else if a = 5 then { ν with e5 := ν.e5 + 1 }
  else if a = 9 then { ν with e3 := ν.e3 + 2 }
  else { ν with e2 := ν.e2 + 1, e7 := ν.e7 + 1 }

end Ex


def h1 (ν : Ex) : ℤ := 2 * ν.e2 - 2 * ν.e3 + 2 * ν.e5 - 9 * ν.e7
def h2 (ν : Ex) : ℤ := ν.e2 - 2 * ν.e3 + ν.e5 + 9 * ν.e7
def h3 (ν : Ex) : ℤ := ν.e2 - 2 * ν.e5


def g (κ : Fin 6) (ν : Ex) : ℤ := ![h1 ν, -h1 ν, h2 ν, -h2 ν, h3 ν, -h3 ν] κ


def ell (a : ℕ) : ℕ := if a = 9 ∨ a = 14 then 2 else 1


def act (ν : Ex) (j : ℕ) : ℕ :=
  if j ≤ 4 then 14 else if j ≤ 7 then 9 else if j ≤ 12 then 5
  else if j = 13 then (if 0 < h1 ν then 3 else 5)
  else if j ≤ 19 then 3
  else if j = 20 then (if 0 < h2 ν then 3 else 2)
  else if j = 21 then 3
  else if j = 22 then 2
  else if j = 23 then (if 0 < h3 ν then 2 else 3)
  else 2


def Alive (j : ℕ) : Prop := 3 ≤ j ∧ j < 36


def leaves (L : ℕ) : ℕ → Ex → ℕ → Finset (Ex × ℕ)
  | 0, ν, N => {(ν, N)}
  | n + 1, ν, N =>
      if L ≤ ν.om then {(ν, N)}
      else (range (act ν (N % 36))).biUnion fun r =>
        leaves L n (ν.mul (act ν (N % 36))) (act ν (N % 36) * N + r)








def Utab : List (List ℕ) := [
  [0, 0, 0, 3000, 3198, 3174, 3284, 3577, 3487, 3665, 3439, 3796, 3665, 3009, 3323, 3500, 3210,
   3174, 3284, 3615, 3328, 3597, 3729, 3933, 3480, 3557, 3328, 3597, 3611, 3995, 3669, 3611, 3965,
   3795, 4046, 4407],
  [0, 0, 0, 4267, 4075, 3942, 3969, 3692, 3744, 3333, 3726, 3502, 3468, 3262, 3966, 3673, 3720,
   3942, 4028, 3691, 3864, 3720, 3411, 3483, 3244, 3681, 3692, 3720, 3655, 3322, 3337, 3572, 3362,
   3330, 3225, 3000],
  [0, 0, 0, 3919, 4046, 3000, 3006, 3137, 3385, 3421, 3148, 3347, 3315, 3517, 3056, 3181, 3172,
   3000, 3006, 3215, 3151, 3176, 3475, 3371, 3489, 3185, 3151, 3176, 3231, 3495, 3407, 3231, 3434,
   3389, 3484, 3635],
  [0, 0, 0, 3129, 3000, 4104, 4029, 3878, 3664, 3579, 3869, 3585, 3656, 3551, 4015, 3828, 3894,
   4104, 3876, 3810, 3485, 3770, 3553, 3656, 3535, 3847, 3923, 3770, 3558, 3536, 3621, 3774, 3480,
   3627, 3486, 3356],
  [0, 0, 0, 3249, 3357, 3150, 3243, 3383, 3130, 3000, 3071, 3098, 3164, 3256, 3256, 3060, 3229,
   3150, 3265, 3196, 3322, 3299, 3130, 3150, 3278, 3224, 3257, 3299, 3381, 3206, 3320, 3347, 3363,
   3404, 3455, 3604],
  [0, 0, 0, 3334, 3205, 3450, 3310, 3187, 3458, 3611, 3534, 3417, 3431, 3348, 3321, 3523, 3369,
   3450, 3310, 3268, 3345, 3227, 3468, 3104, 3325, 3357, 3345, 3227, 3224, 3224, 3278, 3224, 3163,
   3189, 3116, 3000]]

def U (κ : Fin 6) (j : ℕ) : ℕ := (Utab.getD κ []).getD j 0


def ed (κ : Fin 6) (a : ℕ) : ℕ :=
  ((if a = 2 then [12, 8, 11, 9, 11, 9]
    else if a = 3 then [8, 12, 8, 12, 10, 10]
    else if a = 5 then [12, 8, 11, 9, 8, 12]
    else if a = 9 then [6, 14, 6, 14, 10, 10]
    else [3, 17, 20, 0, 11, 9]) : List ℕ).getD κ 0


def letters (κ : Fin 6) (j : ℕ) : List ℕ :=
  if j ≤ 4 then [14] else if j ≤ 7 then [9] else if j ≤ 12 then [5]
  else if j = 13 then (if κ = 0 then [3] else if κ = 1 then [5] else [3, 5])
  else if j ≤ 19 then [3]
  else if j = 20 then (if κ = 2 then [3] else if κ = 3 then [2] else [3, 2])
  else if j = 21 then [3]
  else if j = 22 then [2]
  else if j = 23 then (if κ = 4 then [2] else if κ = 5 then [3] else [2, 3])
  else [2]

theorem cert : ∀ κ : Fin 6, ∀ j ∈ Ico 3 36, ∀ a ∈ letters κ j,
    (∑ r ∈ range a, U κ (a * j - 36 + r)) * 51 ^ ed κ a * 50 ^ (20 - ed κ a) * 2500 ^ ell a ≤
      a * 2499 ^ ell a * U κ j * 51 ^ 10 * 50 ^ 10 := by
  decide +kernel

theorem U_pos : ∀ κ : Fin 6, ∀ j ∈ Ico 3 36, 1 ≤ U κ j := by decide +kernel

theorem U_le (κ : Fin 6) (j : ℕ) : U κ j ≤ 5000 := by
  by_cases h : j < 36
  · have : ∀ κ : Fin 6, ∀ j < 36, U κ j ≤ 5000 := by decide +kernel
    exact this κ j h
  · have : ∀ κ : Fin 6, (Utab.getD κ []).length = 36 := by decide +kernel
    rw [U, List.getD_eq_default _ _ (by rw [this]; omega)]
    omega


theorem act_mem_letters {κ : Fin 6} {ν : Ex} (j : ℕ) (hg : 0 < g κ ν) : act ν j ∈ letters κ j := by
  rcases eq_or_ne j 13 with rfl | h13
  · by_cases h : 0 < h1 ν <;> fin_cases κ <;> simp_all [g, act, letters]
    omega
  rcases eq_or_ne j 20 with rfl | h20
  · by_cases h : 0 < h2 ν <;> fin_cases κ <;> simp_all [g, act, letters]
    omega
  rcases eq_or_ne j 23 with rfl | h23
  · by_cases h : 0 < h3 ν <;> fin_cases κ <;> simp_all [g, act, letters]
    omega
  simp only [act, letters, if_neg h13, if_neg h20, if_neg h23]
  split_ifs <;> simp








theorem act_letter (ν : Ex) (j : ℕ) : Letter (act ν j) := by
  unfold act Letter; split_ifs <;> omega

theorem slope_pos (ν : Ex) : 0 < ν.slope := by unfold Ex.slope; positivity

theorem slope_mul (ν : Ex) {a : ℕ} (ha : Letter a) : (ν.mul a).slope = a * ν.slope := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Ex.mul, Ex.slope, pow_succ] <;> ring

theorem om_mul (ν : Ex) {a : ℕ} (ha : Letter a) : (ν.mul a).om = ν.om + ell a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Ex.mul, Ex.om, ell] <;> omega


theorem g_mul (κ : Fin 6) (ν : Ex) {a : ℕ} (ha : Letter a) :
    g κ (ν.mul a) + 10 = g κ ν + ed κ a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> fin_cases κ <;>
    simp [Ex.mul, g, h1, h2, h3, ed] <;> omega

theorem ed_le (κ : Fin 6) {a : ℕ} (ha : Letter a) : ed κ a ≤ 20 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> revert κ <;> decide


theorem act_range (ν : Ex) {j : ℕ} (hj : Alive j) :
    39 ≤ act ν j * j ∧ act ν j * j + act ν j ≤ 72 := by
  obtain ⟨h3, h36⟩ := hj
  unfold act
  interval_cases j <;> simp <;> split_ifs <;> omega

theorem child_mod {ν : Ex} {N r : ℕ} (hN : Alive (N % 36)) (hr : r < act ν (N % 36)) :
    (act ν (N % 36) * N + r) % 36 = act ν (N % 36) * (N % 36) - 36 + r ∧
      (act ν (N % 36) * N + r) / 36 = act ν (N % 36) * (N / 36) + 1 := by
  have h := act_range ν hN
  set a := act ν (N % 36)
  have hdiv : a * N = a * (N % 36) + 36 * (a * (N / 36)) := by
    conv_lhs => rw [← Nat.mod_add_div N 36]
    ring
  constructor <;> omega

theorem child_alive {ν : Ex} {N r : ℕ} (hN : Alive (N % 36)) (hr : r < act ν (N % 36)) :
    Alive ((act ν (N % 36) * N + r) % 36) := by
  have h := act_range ν hN
  rw [(child_mod hN hr).1]
  unfold Alive
  omega


theorem child_isMap {ν : Ex} {N r : ℕ} (hN : Alive (N % 36)) (hr : r < act ν (N % 36))
    (hm : IsMap ν.slope (N / 36)) :
    IsMap (ν.mul (act ν (N % 36))).slope ((act ν (N % 36) * N + r) / 36) := by
  rw [slope_mul _ (act_letter _ _), (child_mod hN hr).2]
  exact hm.step (act_letter _ _)








noncomputable def lam : ℝ := 2499 / 2500

noncomputable def z : ℝ := 51 / 50


noncomputable def c0 : ℝ := 6 * (5000 * z ^ 10)


noncomputable def V (ν : Ex) (N : ℕ) : ℝ := ∑ κ : Fin 6, z ^ g κ ν * U κ (N % 36)

theorem lam_pos : 0 < lam := by norm_num [lam]
theorem lam_lt : lam < 1 := by norm_num [lam]
theorem z_pos : 0 < z := by norm_num [z]
theorem one_lt_z : 1 < z := by norm_num [z]
theorem c0_nonneg : 0 ≤ c0 := by have := z_pos; unfold c0; positivity

theorem V_nonneg (ν : Ex) (N : ℕ) : 0 ≤ V ν N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (zpow_pos z_pos _).le (Nat.cast_nonneg _)

theorem le_V {ν : Ex} {N : ℕ} (hN : Alive (N % 36)) (κ : Fin 6) : z ^ g κ ν ≤ V ν N := by
  have h1 : z ^ g κ ν * U κ (N % 36) ≤ V ν N :=
    Finset.single_le_sum (f := fun κ => z ^ g κ ν * (U κ (N % 36) : ℝ))
      (fun _ _ => mul_nonneg (zpow_pos z_pos _).le (Nat.cast_nonneg _)) (mem_univ κ)
  have h2 : (1 : ℝ) ≤ U κ (N % 36) := by exact_mod_cast U_pos κ _ (mem_Ico.2 hN)
  have h3 := zpow_pos z_pos (g κ ν)
  nlinarith


theorem zpow_g_mul (κ : Fin 6) (ν : Ex) {a : ℕ} (ha : Letter a) :
    z ^ g κ (ν.mul a) = z ^ g κ ν * z ^ ed κ a / z ^ 10 := by
  have h := g_mul κ ν ha
  have : g κ (ν.mul a) = g κ ν + (ed κ a : ℤ) - (10 : ℕ) := by push_cast; omega
  rw [this, zpow_sub₀ z_pos.ne', zpow_add₀ z_pos.ne', zpow_natCast, zpow_natCast]


theorem drift_pos (κ : Fin 6) {ν : Ex} {N : ℕ} (hN : Alive (N % 36)) (hg : 0 < g κ ν) :
    ∑ r ∈ range (act ν (N % 36)), z ^ g κ (ν.mul (act ν (N % 36))) *
        (U κ ((act ν (N % 36) * N + r) % 36) : ℝ) ≤
      act ν (N % 36) * (lam ^ ell (act ν (N % 36)) * (z ^ g κ ν * U κ (N % 36))) := by
  have hl := act_letter ν (N % 36)
  have hc := cert κ _ (mem_Ico.2 hN) _ (act_mem_letters (N % 36) hg)
  have hsum : ∀ r ∈ range (act ν (N % 36)), U κ ((act ν (N % 36) * N + r) % 36) =
      U κ (act ν (N % 36) * (N % 36) - 36 + r) := fun r hr => by
    rw [(child_mod hN (mem_range.1 hr)).1]
  rw [← mul_sum, zpow_g_mul κ ν hl, sum_congr rfl fun r hr => by rw [hsum r hr], ← Nat.cast_sum]
  have he := ed_le κ hl
  set a := act ν (N % 36)
  set S := ∑ r ∈ range a, U κ (a * (N % 36) - 36 + r)
  have hp := zpow_pos z_pos (g κ ν)
  have h50 : (50 : ℝ) ^ ed κ a * 50 ^ (20 - ed κ a) = 50 ^ 10 * 50 ^ 10 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hc' : (S : ℝ) * 51 ^ ed κ a * 50 ^ (20 - ed κ a) * 2500 ^ ell a ≤
      a * 2499 ^ ell a * U κ (N % 36) * 51 ^ 10 * 50 ^ 10 := by exact_mod_cast hc
  have key : (z ^ ed κ a / z ^ 10) * S ≤ a * (lam ^ ell a * U κ (N % 36)) := by
    unfold z lam
    rw [div_pow, div_pow, div_pow, div_div_div_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : (0 : ℝ) < 50 ^ (20 - ed κ a) * 2500 ^ ell a := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    have e : (a : ℝ) * (2499 ^ ell a / 2500 ^ ell a * (U κ (N % 36) : ℝ)) *
        (50 ^ ed κ a * 51 ^ 10) * (50 ^ (20 - ed κ a) * 2500 ^ ell a) =
        (a * 2499 ^ ell a * (U κ (N % 36) : ℝ) * 51 ^ 10 * 50 ^ 10) * 50 ^ 10 := by
      have h3 : (2500 : ℝ) ^ ell a ≠ 0 := by positivity
      calc (a : ℝ) * (2499 ^ ell a / 2500 ^ ell a * (U κ (N % 36) : ℝ)) *
            (50 ^ ed κ a * 51 ^ 10) * (50 ^ (20 - ed κ a) * 2500 ^ ell a)
          = a * 2499 ^ ell a * (U κ (N % 36) : ℝ) * 51 ^ 10 *
            (50 ^ ed κ a * 50 ^ (20 - ed κ a)) * (2500 ^ ell a / 2500 ^ ell a) := by ring
        _ = _ := by rw [h50, div_self h3]; ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_right hc' (by positivity : (0 : ℝ) ≤ 50 ^ 10)
    refine le_trans (le_of_eq ?_) h4
    ring
  calc z ^ g κ ν * z ^ ed κ a / z ^ 10 * S = z ^ g κ ν * ((z ^ ed κ a / z ^ 10) * S) := by ring
    _ ≤ z ^ g κ ν * (a * (lam ^ ell a * U κ (N % 36))) := by gcongr
    _ = _ := by ring


theorem drift_nonpos (κ : Fin 6) {ν : Ex} {N : ℕ} (hg : g κ ν ≤ 0) :
    ∑ r ∈ range (act ν (N % 36)), z ^ g κ (ν.mul (act ν (N % 36))) *
        (U κ ((act ν (N % 36) * N + r) % 36) : ℝ) ≤
      act ν (N % 36) * (5000 * z ^ 10) := by
  have hl := act_letter ν (N % 36)
  have h1 : z ^ g κ (ν.mul (act ν (N % 36))) ≤ z ^ 10 := by
    have h2 := g_mul κ ν hl
    have h3 := ed_le κ hl
    rw [← zpow_natCast z 10]
    exact zpow_le_zpow_right₀ one_lt_z.le (by push_cast; omega)
  have hz := z_pos
  refine (sum_le_card_nsmul _ _ (5000 * z ^ 10) fun r _ => ?_).trans (by simp)
  rw [mul_comm]
  refine mul_le_mul ?_ h1 (zpow_pos z_pos _).le (by norm_num)
  exact_mod_cast U_le κ _


theorem drift {ν : Ex} {N : ℕ} (hN : Alive (N % 36)) :
    ∑ r ∈ range (act ν (N % 36)), V (ν.mul (act ν (N % 36))) (act ν (N % 36) * N + r) ≤
      act ν (N % 36) * (lam ^ ell (act ν (N % 36)) * V ν N + c0) := by
  unfold V
  rw [sum_comm]
  set a := act ν (N % 36) with ha
  have key : ∀ κ : Fin 6, ∑ r ∈ range a, z ^ g κ (ν.mul a) * (U κ ((a * N + r) % 36) : ℝ) ≤
      a * (lam ^ ell a * (z ^ g κ ν * U κ (N % 36)) + 5000 * z ^ 10) := by
    intro κ
    have hz := z_pos
    have hl := lam_pos
    have hz' := zpow_pos z_pos (g κ ν)
    rcases lt_or_ge 0 (g κ ν) with hg | hg
    · refine (drift_pos κ hN hg).trans ?_
      rw [← ha, mul_add]
      have : (0 : ℝ) ≤ a * (5000 * z ^ 10) := by positivity
      linarith
    · refine (drift_nonpos κ (N := N) hg).trans ?_
      rw [← ha, mul_add]
      have : (0 : ℝ) ≤ a * (lam ^ ell a * (z ^ g κ ν * U κ (N % 36))) := by positivity
      linarith
  refine (Finset.sum_le_sum fun κ _ => key κ).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, c0]
  norm_num









theorem leaves_interval (L n : ℕ) (ν : Ex) (N : ℕ) {l : Ex × ℕ} (hl : l ∈ leaves L n ν N) :
    N * l.1.slope ≤ l.2 * ν.slope ∧ l.2 * ν.slope < (N + 1) * l.1.slope := by
  induction n generalizing ν N with
  | zero =>
      rw [leaves, mem_singleton] at hl
      subst hl
      exact ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (slope_pos _)⟩
  | succ n ih =>
      rw [leaves] at hl
      split_ifs at hl with hL
      · rw [mem_singleton] at hl
        subst hl
        exact ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (slope_pos _)⟩
      · obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
        rw [mem_range] at hr
        have h := ih _ _ hl
        rw [slope_mul _ (act_letter _ _)] at h
        set a := act ν (N % 36)
        have hp := slope_pos l.1
        have ha : 0 < a := by have := (act_letter ν (N % 36)).two_le; omega
        have hr' : r + 1 ≤ a := hr
        constructor
        · refine Nat.le_of_mul_le_mul_left ?_ ha
          calc a * (N * l.1.slope) ≤ (a * N + r) * l.1.slope := by nlinarith
            _ ≤ l.2 * (a * ν.slope) := h.1
            _ = a * (l.2 * ν.slope) := by ring
        · refine Nat.lt_of_mul_lt_mul_left (a := a) ?_
          calc a * (l.2 * ν.slope) = l.2 * (a * ν.slope) := by ring
            _ < (a * N + r + 1) * l.1.slope := h.2
            _ ≤ a * ((N + 1) * l.1.slope) := by nlinarith


theorem leaves_disj (L n : ℕ) (ν : Ex) (N a : ℕ) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (leaves L n ν (a * N + r)) (leaves L n ν (a * N + s)) := by
  rw [Finset.disjoint_left]
  intro l hr hs
  have h1 := leaves_interval L n _ _ hr
  have h2 := leaves_interval L n _ _ hs
  have h3 := Nat.lt_of_mul_lt_mul_right (h1.1.trans_lt h2.2)
  have h4 := Nat.lt_of_mul_lt_mul_right (h2.1.trans_lt h1.2)
  omega


theorem sum_leaves_succ (L n : ℕ) {ν : Ex} (N : ℕ) (hL : ¬ L ≤ ν.om) (Φ : Ex × ℕ → ℝ) :
    ∑ l ∈ leaves L (n + 1) ν N, Φ l = ∑ r ∈ range (act ν (N % 36)),
      ∑ l ∈ leaves L n (ν.mul (act ν (N % 36))) (act ν (N % 36) * N + r), Φ l := by
  rw [leaves, if_neg hL, sum_biUnion]
  intro r _ s _ hrs
  exact leaves_disj _ _ _ _ _ hrs


theorem mass (L n : ℕ) (ν : Ex) (N : ℕ) :
    ∑ l ∈ leaves L n ν N, (ν.slope : ℝ) / l.1.slope = 1 := by
  have h0 : (ν.slope : ℝ) ≠ 0 := by exact_mod_cast (slope_pos ν).ne'
  induction n generalizing ν N with
  | zero => rw [leaves, sum_singleton, div_self h0]
  | succ n ih =>
      by_cases hL : L ≤ ν.om
      · rw [leaves, if_pos hL, sum_singleton, div_self h0]
      rw [sum_leaves_succ L n N hL]
      have hl := act_letter ν (N % 36)
      set a := act ν (N % 36)
      have ha : (a : ℝ) ≠ 0 := by have := hl.two_le; exact_mod_cast (by omega : a ≠ 0)
      have hs : ((ν.mul a).slope : ℝ) = a * ν.slope := by exact_mod_cast slope_mul ν hl
      have hr : ∀ r ∈ range a, ∑ l ∈ leaves L n (ν.mul a) (a * N + r),
          (ν.slope : ℝ) / l.1.slope = 1 / a := by
        intro r _
        rw [← ih (ν.mul a) (a * N + r) (by rw [hs]; positivity), sum_div]
        refine sum_congr rfl fun l _ => ?_
        rw [hs]
        field_simp
      rw [sum_congr rfl hr, sum_const, card_range, nsmul_eq_mul]
      field_simp


theorem vmass (L n : ℕ) (ν : Ex) (N : ℕ) (hN : Alive (N % 36)) (hn : L ≤ ν.om + n) :
    ∑ l ∈ leaves L n ν N, (ν.slope : ℝ) / l.1.slope * V l.1 l.2 ≤
      lam ^ (L - ν.om) * V ν N + c0 * ∑ i ∈ range (L - ν.om), lam ^ i := by
  have h0 : (ν.slope : ℝ) ≠ 0 := by exact_mod_cast (slope_pos ν).ne'
  have hstop : L ≤ ν.om → ∑ l ∈ ({(ν, N)} : Finset (Ex × ℕ)), (ν.slope : ℝ) / l.1.slope * V l.1 l.2 ≤
      lam ^ (L - ν.om) * V ν N + c0 * ∑ i ∈ range (L - ν.om), lam ^ i := by
    intro h
    rw [sum_singleton, div_self h0, Nat.sub_eq_zero_of_le h]
    simp
  induction n generalizing ν N with
  | zero => rw [leaves]; exact hstop (by simpa using hn)
  | succ n ih =>
      by_cases hL : L ≤ ν.om
      · rw [leaves, if_pos hL]; exact hstop hL
      rw [sum_leaves_succ L n N hL]
      have hl := act_letter ν (N % 36)
      have hom := om_mul ν hl
      have hd := drift (ν := ν) hN
      have hch := fun r (hr : r < act ν (N % 36)) => child_alive hN hr
      set a := act ν (N % 36)
      have ha : (0 : ℝ) < a := by have := hl.two_le; exact_mod_cast (by omega : 0 < a)
      have hs : ((ν.mul a).slope : ℝ) = a * ν.slope := by exact_mod_cast slope_mul ν hl
      have hell : 1 ≤ ell a := by unfold ell; split_ifs <;> omega
      have hl0 := lam_pos
      have hl1 := lam_lt
      have hc := c0_nonneg
      set m := L - (ν.mul a).om with hm
      have hr : ∀ r ∈ range a, ∑ l ∈ leaves L n (ν.mul a) (a * N + r),
          (ν.slope : ℝ) / l.1.slope * V l.1 l.2 ≤
          1 / a * (lam ^ m * V (ν.mul a) (a * N + r) + c0 * ∑ i ∈ range m, lam ^ i) := by
        intro r hr
        have hs0 : ((ν.mul a).slope : ℝ) ≠ 0 := by rw [hs]; positivity
        have hi := ih (ν.mul a) (a * N + r) (hch r (mem_range.1 hr)) (by omega) hs0 (by
          intro h
          rw [sum_singleton, div_self hs0, Nat.sub_eq_zero_of_le h]
          simp)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi (by positivity))
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [hs]
        field_simp
      refine (sum_le_sum hr).trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      
      have h1 : 1 / (a : ℝ) * (lam ^ m * ∑ r ∈ range a, V (ν.mul a) (a * N + r) +
          a * (c0 * ∑ i ∈ range m, lam ^ i)) ≤
          lam ^ m * (lam ^ ell a * V ν N + c0) + c0 * ∑ i ∈ range m, lam ^ i := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ha]
        have := mul_le_mul_of_nonneg_left hd (pow_pos lam_pos m).le
        nlinarith
      refine h1.trans ?_
      have hV := V_nonneg ν N
      have hmle : m + 1 ≤ L - ν.om := by omega
      have h2 : lam ^ m * lam ^ ell a * V ν N ≤ lam ^ (L - ν.om) * V ν N := by
        refine mul_le_mul_of_nonneg_right ?_ hV
        rw [← pow_add]
        exact pow_le_pow_of_le_one hl0.le hl1.le (by omega)
      have h3 : lam ^ m + ∑ i ∈ range m, lam ^ i ≤ ∑ i ∈ range (L - ν.om), lam ^ i := by
        rw [add_comm, ← sum_range_succ]
        exact sum_le_sum_of_subset_of_nonneg (range_mono hmle) fun i _ _ => by positivity
      have h4 := mul_le_mul_of_nonneg_left h3 hc
      nlinarith


theorem leaves_valid (L n : ℕ) (ν : Ex) (N : ℕ) (hN : Alive (N % 36))
    (hm : IsMap ν.slope (N / 36)) {l : Ex × ℕ} (hl : l ∈ leaves L n ν N) :
    Alive (l.2 % 36) ∧ IsMap l.1.slope (l.2 / 36) := by
  induction n generalizing ν N with
  | zero =>
      rw [leaves, mem_singleton] at hl
      subst hl
      exact ⟨hN, hm⟩
  | succ n ih =>
      rw [leaves] at hl
      split_ifs at hl with hL
      · rw [mem_singleton] at hl
        subst hl
        exact ⟨hN, hm⟩
      · obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
        rw [mem_range] at hr
        exact ih _ _ (child_alive hN hr) (child_isMap hN hr hm) hl


theorem leaves_om (L n : ℕ) (ν : Ex) (N : ℕ) (hn : L ≤ ν.om + n) (hL : ν.om ≤ L + 1)
    {l : Ex × ℕ} (hl : l ∈ leaves L n ν N) : L ≤ l.1.om ∧ l.1.om ≤ L + 1 := by
  induction n generalizing ν N with
  | zero =>
      rw [leaves, mem_singleton] at hl
      subst hl
      exact ⟨by simpa using hn, hL⟩
  | succ n ih =>
      rw [leaves] at hl
      split_ifs at hl with hL'
      · rw [mem_singleton] at hl
        subst hl
        exact ⟨hL', hL⟩
      · obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
        have h := om_mul ν (act_letter ν (N % 36))
        have hell : 1 ≤ ell (act ν (N % 36)) ∧ ell (act ν (N % 36)) ≤ 2 := by
          unfold ell; split_ifs <;> omega
        exact ih _ _ (by omega) (by omega) hl









def Near (B m : ℕ) (ν : Ex) : Prop :=
  (ν.e2 ≤ 24 * m + B ∧ 24 * m ≤ ν.e2 + B) ∧ (ν.e3 ≤ 27 * m + B ∧ 27 * m ≤ ν.e3 + B) ∧
  (ν.e5 ≤ 12 * m + B ∧ 12 * m ≤ ν.e5 + B) ∧ (ν.e7 ≤ 2 * m + B ∧ 2 * m ≤ ν.e7 + B)


theorem near_of_g {R m : ℕ} {ν : Ex} (hm : 65 * m ≤ ν.om) (hm' : ν.om ≤ 65 * m + 1)
    (hg : ∀ κ, g κ ν ≤ R) : Near (R + 1) m ν := by
  have a0 : h1 ν ≤ R := hg 0
  have a1 : -h1 ν ≤ R := hg 1
  have a2 : h2 ν ≤ R := hg 2
  have a3 : -h2 ν ≤ R := hg 3
  have a4 : h3 ν ≤ R := hg 4
  have a5 : -h3 ν ≤ R := hg 5
  simp only [h1, h2, h3] at a0 a1 a2 a3 a4 a5
  simp only [Ex.om] at hm hm'
  unfold Near
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega


def box (B m : ℕ) : Finset Ex :=
  ((range (2 * B + 1) ×ˢ range (2 * B + 1)) ×ˢ (range (2 * B + 1) ×ˢ range (2 * B + 1))).image
    fun t => ⟨24 * m + B - t.1.1, 27 * m + B - t.1.2, 12 * m + B - t.2.1, 2 * m + B - t.2.2⟩

theorem mem_box {B m : ℕ} {ν : Ex} (h : Near B m ν) : ν ∈ box B m := by
  unfold Near at h
  refine mem_image.2 ⟨((24 * m + B - ν.e2, 27 * m + B - ν.e3), (12 * m + B - ν.e5, 2 * m + B - ν.e7)),
    ?_, ?_⟩
  · simp only [mem_product, mem_range]; omega
  · apply Ex.ext_eq <;> simp only <;> omega

theorem card_box (B m : ℕ) : (box B m).card ≤ (2 * B + 1) ^ 4 := by
  refine card_image_le.trans (le_of_eq ?_)
  simp only [card_product, card_range]
  ring


theorem vbound : ∃ W : ℝ, 0 < W ∧ ∀ L : ℕ,
    ∑ l ∈ leaves L L ⟨0, 0, 0, 0⟩ 3, 1 / (l.1.slope : ℝ) * V l.1 l.2 ≤ W := by
  refine ⟨V ⟨0, 0, 0, 0⟩ 3 + c0 * (1 - lam)⁻¹ + 1, ?_, fun L => ?_⟩
  · have := V_nonneg ⟨0, 0, 0, 0⟩ 3
    have := c0_nonneg
    have : 0 < (1 - lam)⁻¹ := inv_pos.2 (by linarith [lam_lt])
    positivity
  · have h := vmass L L ⟨0, 0, 0, 0⟩ 3 (by norm_num [Alive]) (by simp [Ex.om])
    simp only [Ex.om, Ex.slope, pow_zero, mul_one, Nat.cast_one, add_zero, Nat.sub_zero] at h
    refine h.trans ?_
    have h1 : lam ^ L ≤ 1 := pow_le_one₀ lam_pos.le lam_lt.le
    have h2 : ∑ i ∈ range L, lam ^ i ≤ (1 - lam)⁻¹ := by
      rw [← tsum_geometric_of_lt_one lam_pos.le lam_lt]
      exact (summable_geometric_of_lt_one lam_pos.le lam_lt).sum_le_tsum _
        fun i _ => pow_nonneg lam_pos.le i
    have h3 := mul_le_mul_of_nonneg_right h1 (V_nonneg ⟨0, 0, 0, 0⟩ 3)
    have h4 := mul_le_mul_of_nonneg_left h2 c0_nonneg
    linarith


theorem exists_dense : ∃ B : ℕ, 1 ≤ B ∧ ∃ κ > (0 : ℝ), ∀ m : ℕ, ∃ ν : Ex, Near B m ν ∧
    ∃ S : Finset ℕ, κ * ν.slope ≤ S.card ∧ ∀ c ∈ S, IsMap ν.slope c := by
  classical
  obtain ⟨W, hW, hvb⟩ := vbound
  
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (2 * W) one_lt_z
  refine ⟨R + 1, by omega, 1 / (72 * (2 * (R + 1 : ℕ) + 1 : ℕ) ^ 4), by positivity, fun m => ?_⟩
  set T := leaves (65 * m) (65 * m) ⟨0, 0, 0, 0⟩ 3 with hT
  have hval : ∀ l ∈ T, Alive (l.2 % 36) ∧ IsMap l.1.slope (l.2 / 36) := fun l hl =>
    leaves_valid _ _ _ _ (by norm_num [Alive]) (by simpa [Ex.slope] using IsMap.one) hl
  have hom : ∀ l ∈ T, 65 * m ≤ l.1.om ∧ l.1.om ≤ 65 * m + 1 := fun l hl =>
    leaves_om _ _ _ _ (by simp [Ex.om]) (by simp [Ex.om]) hl
  have hmass : ∑ l ∈ T, 1 / (l.1.slope : ℝ) = 1 := by
    have h := mass (65 * m) (65 * m) ⟨0, 0, 0, 0⟩ 3
    simpa only [Ex.slope, pow_zero, mul_one, Nat.cast_one] using h
  have hsp : ∀ ν : Ex, (0 : ℝ) < ν.slope := fun ν => by exact_mod_cast slope_pos ν
  
  set T' := T.filter fun l => V l.1 l.2 ≤ 2 * W with hT'
  have hhalf : 1 / 2 ≤ ∑ l ∈ T', 1 / (l.1.slope : ℝ) := by
    have h1 := sum_filter_add_sum_filter_not T (fun l => V l.1 l.2 ≤ 2 * W)
      fun l => 1 / (l.1.slope : ℝ)
    have h2 : ∑ l ∈ T.filter (fun l => ¬ V l.1 l.2 ≤ 2 * W), 1 / (l.1.slope : ℝ) ≤ 1 / 2 := by
      have h3 : 2 * W * ∑ l ∈ T.filter (fun l => ¬ V l.1 l.2 ≤ 2 * W), 1 / (l.1.slope : ℝ) ≤ W := by
        refine le_trans ?_ (hvb (65 * m))
        rw [mul_sum]
        refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun l _ _ =>
            mul_nonneg (one_div_nonneg.2 (hsp l.1).le) (V_nonneg _ _))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (not_le.1 (mem_filter.1 hl).2).le
          (one_div_nonneg.2 (hsp l.1).le)
      rw [← not_lt]
      intro h
      nlinarith
    linarith
  have hnear : ∀ l ∈ T', Near (R + 1) m l.1 := by
    intro l hl
    obtain ⟨hl, hlV⟩ := mem_filter.1 hl
    refine near_of_g (hom l hl).1 (hom l hl).2 fun κ => ?_
    have h := ((le_V (hval l hl).1 κ).trans hlV).trans_lt hR
    rw [← zpow_natCast] at h
    exact ((zpow_lt_zpow_iff_right₀ one_lt_z).1 h).le
  
  have hmaps : ∀ l ∈ T', l.1 ∈ box (R + 1) m := fun l hl => mem_box (hnear l hl)
  have hcard : ((box (R + 1) m).card : ℝ) ≤ ((2 * (R + 1) + 1 : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast card_box (R + 1) m
  set P : ℝ := ((2 * (R + 1) + 1 : ℕ) : ℝ) ^ 4 with hP
  have hP0 : 0 < P := by positivity
  obtain ⟨ν, hν, hpig⟩ : ∃ ν ∈ box (R + 1) m,
      1 / (2 * P) ≤ ∑ l ∈ T' with l.1 = ν, 1 / (l.1.slope : ℝ) := by
    by_contra hcon
    push Not at hcon
    rw [← sum_fiberwise_of_maps_to hmaps] at hhalf
    have hne : (box (R + 1) m).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty] at hhalf
      linarith
    have h1 := sum_lt_sum_of_nonempty hne hcon
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : ((box (R + 1) m).card : ℝ) * (1 / (2 * P)) ≤ P * (1 / (2 * P)) := by gcongr
    have h3 : P * (1 / (2 * P)) = 1 / 2 := by field_simp
    linarith
  have hfib : ∑ l ∈ T' with l.1 = ν, 1 / (l.1.slope : ℝ) =
      ((T'.filter fun l => l.1 = ν).card : ℝ) * (1 / ν.slope) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]
  set T₂ := T'.filter fun l => l.1 = ν with hT₂
  have hbig : 1 / (2 * P) * ν.slope ≤ T₂.card := by
    rw [hfib, mul_one_div, le_div_iff₀ (hsp ν)] at hpig
    exact hpig
  have hne : T₂.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < T₂.card := lt_of_lt_of_le (mul_pos (by positivity) (hsp ν)) hbig
    exact_mod_cast this
  have hmem : ∀ l ∈ T₂, l ∈ T ∧ l ∈ T' ∧ l.1 = ν := fun l hl =>
    ⟨(mem_filter.1 (mem_filter.1 hl).1).1, (mem_filter.1 hl).1, (mem_filter.1 hl).2⟩
  refine ⟨ν, ?_, T₂.image fun l => l.2 / 36, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := hne
    rw [← (hmem l hl).2.2]
    exact hnear l (hmem l hl).2.1
  · 
    have h36 : T₂.card ≤ 36 * (T₂.image fun l => l.2 / 36).card := by
      refine card_le_mul_card_image _ _ fun c _ => ?_
      refine (card_le_card_of_injOn (fun l => l.2 % 36) (t := range 36)
        (fun l _ => by simp [Nat.mod_lt]) ?_).trans (card_range 36).le
      intro l hl l' hl' h
      rw [mem_coe, mem_filter] at hl hl'
      refine Prod.ext ((hmem l hl.1).2.2.trans (hmem l' hl'.1).2.2.symm) ?_
      have h1 := hl.2
      have h2 := hl'.2
      simp only at h h1 h2
      omega
    have h36' : (T₂.card : ℝ) ≤ 36 * (T₂.image fun l => l.2 / 36).card := by exact_mod_cast h36
    have e : 1 / (72 * P) * ν.slope = 1 / (2 * P) * ν.slope / 36 := by field_simp; ring
    rw [e, div_le_iff₀ (by norm_num)]
    linarith
  · intro c hc
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
    have := (hval l (hmem l hl).1).2
    rwa [(hmem l hl).2.2] at this









def q : ℕ := 2 ^ 24 * 3 ^ 27 * 5 ^ 12 * 7 ^ 2


theorem append_pow {a : ℕ} (ha : Letter a) (k : ℕ) : ∃ φ : ℕ → ℕ, Function.Injective φ ∧
    (0 < k → ∀ c, 0 < φ c) ∧ ∀ Q c, IsMap Q c → IsMap (a ^ k * Q) (φ c) := by
  induction k with
  | zero => exact ⟨id, Function.injective_id, by simp, fun Q c h => by simpa using h⟩
  | succ k ih =>
      obtain ⟨φ, hinj, -, hφ⟩ := ih
      refine ⟨fun c => a * φ c + 1, fun c d h => ?_, fun _ c => Nat.succ_pos _, fun Q c h => ?_⟩
      · have h2 := ha.two_le
        exact hinj (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.succ_injective h))
      · have := (hφ Q c h).step ha
        rwa [← mul_assoc, ← pow_succ'] at this


theorem extend {B m : ℕ} (hB : 1 ≤ B) {ν : Ex} (hν : Near B m ν) :
    ∃ φ : ℕ → ℕ, Function.Injective φ ∧ ∀ c, IsMap ν.slope c →
      0 < φ c ∧ IsMap (q ^ (m + B)) (φ c) := by
  unfold Near at hν
  obtain ⟨d7, e7⟩ : ∃ d, 2 * (m + B) = d + ν.e7 := ⟨2 * (m + B) - ν.e7, by omega⟩
  obtain ⟨d2, e2⟩ : ∃ d, 24 * (m + B) = d + d7 + ν.e2 := ⟨24 * (m + B) - d7 - ν.e2, by omega⟩
  obtain ⟨d3, e3⟩ : ∃ d, 27 * (m + B) = d + ν.e3 := ⟨27 * (m + B) - ν.e3, by omega⟩
  obtain ⟨d5, e5⟩ : ∃ d, 12 * (m + B) = d + ν.e5 := ⟨12 * (m + B) - ν.e5, by omega⟩
  obtain ⟨φ1, i1, -, p1⟩ := append_pow (a := 14) (by simp [Letter]) d7
  obtain ⟨φ2, i2, -, p2⟩ := append_pow (a := 2) (by simp [Letter]) d2
  obtain ⟨φ3, i3, -, p3⟩ := append_pow (a := 3) (by simp [Letter]) d3
  obtain ⟨φ4, i4, pos, p4⟩ := append_pow (a := 5) (by simp [Letter]) d5
  refine ⟨φ4 ∘ φ3 ∘ φ2 ∘ φ1, i4.comp (i3.comp (i2.comp i1)), fun c hc =>
    ⟨pos (by omega) _, ?_⟩⟩
  have hq : q ^ (m + B) = 5 ^ d5 * (3 ^ d3 * (2 ^ d2 * (14 ^ d7 * ν.slope))) := by
    unfold q
    simp only [mul_pow, ← pow_mul]
    rw [e2, e3, e5, e7, show (14 : ℕ) = 2 * 7 by norm_num, mul_pow, Ex.slope]
    simp only [pow_add]
    ring
  rw [hq]
  exact p4 _ _ (p3 _ _ (p2 _ _ (p1 _ _ hc)))


theorem slope_ge {B m : ℕ} {ν : Ex} (hν : Near B m ν) :
    q ^ (m + B) ≤ q ^ B * 210 ^ B * ν.slope := by
  unfold Near at hν
  have h210 : 210 ^ B = 2 ^ B * 3 ^ B * 5 ^ B * 7 ^ B := by simp only [← mul_pow]; norm_num
  have hqm : q ^ m = 2 ^ (24 * m) * 3 ^ (27 * m) * 5 ^ (12 * m) * 7 ^ (2 * m) := by
    unfold q; simp only [mul_pow, ← pow_mul]
  have h2 : 2 ^ (24 * m) ≤ 2 ^ (B + ν.e2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ (27 * m) ≤ 3 ^ (B + ν.e3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 5 ^ (12 * m) ≤ 5 ^ (B + ν.e5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 7 ^ (2 * m) ≤ 7 ^ (B + ν.e7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h : q ^ m ≤ 210 ^ B * ν.slope := by
    rw [hqm]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h5) h7).trans (le_of_eq ?_)
    rw [h210, Ex.slope]
    simp only [pow_add]
    ring
  calc q ^ (m + B) = q ^ B * q ^ m := by rw [pow_add, mul_comm]
    _ ≤ q ^ B * (210 ^ B * ν.slope) := Nat.mul_le_mul_left _ h
    _ = _ := by ring


theorem inputK : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∃ K : ℕ, ∀ M : ℕ, 0 < M → ∃ n, M ≤ n ∧ n ≤ M + K ∧
    ∃ 𝒞 : Finset ℕ, κ * (q ^ n : ℕ) ≤ 𝒞.card ∧ ∀ c ∈ 𝒞, 0 < c ∧ c < q ^ n ∧
      ∀ x ∈ genSet, 14 < x → q ^ n * x - c ∈ genSet := by
  obtain ⟨B, hB, κ, hκ, h⟩ := exists_dense
  have hq0 : (0 : ℝ) < ((q ^ B * 210 ^ B : ℕ) : ℝ) := by
    have : 0 < q ^ B * 210 ^ B := by unfold q; positivity
    exact_mod_cast this
  refine ⟨min 1 (κ / (q ^ B * 210 ^ B : ℕ)), lt_min one_pos (div_pos hκ hq0), min_le_left _ _, B,
    fun M _ => ⟨M + B, by omega, le_rfl, ?_⟩⟩
  obtain ⟨ν, hν, S, hS, hmap⟩ := h M
  obtain ⟨φ, hinj, hφ⟩ := extend hB hν
  refine ⟨S.image φ, ?_, fun c hc => ?_⟩
  · rw [card_image_of_injective _ hinj]
    have h1 : ((q ^ (M + B) : ℕ) : ℝ) ≤ ((q ^ B * 210 ^ B : ℕ) : ℝ) * ν.slope := by
      exact_mod_cast slope_ge hν
    calc min 1 (κ / (q ^ B * 210 ^ B : ℕ)) * ((q ^ (M + B) : ℕ) : ℝ)
        ≤ κ / (q ^ B * 210 ^ B : ℕ) * (((q ^ B * 210 ^ B : ℕ) : ℝ) * ν.slope) :=
          mul_le_mul (min_le_right _ _) h1 (Nat.cast_nonneg _) (div_pos hκ hq0).le
      _ = κ * ν.slope := by field_simp
      _ ≤ S.card := hS
  · obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    obtain ⟨hpos, hm⟩ := hφ d (hmap d hd)
    refine ⟨hpos, hm.1, fun x hx h14 => ?_⟩
    rw [mem_iff] at hx ⊢
    exact (hm.2 x hx h14).1

open Classical in

theorem lower_density : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0,
    α * x ≤ ((Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ genSet)).card := by
  obtain ⟨κ, hκ, hκ1, K, hK⟩ := inputK
  have hq2 : 2 ≤ q := by norm_num [q]
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ (K + 1) := by positivity
  refine ⟨κ / (17 * q ^ (K + 1)), by positivity, ?_, 17 * q ^ (K + 1), ?_, fun x hx => ?_⟩
  · rw [div_le_one (by positivity)]
    have := one_le_pow₀ hqR.le (n := K + 1)
    linarith
  · have := one_le_pow₀ hqR.le (n := K + 1)
    linarith
  
  have hx1 : (1 : ℝ) ≤ x / (17 * q ^ K) := by
    rw [one_le_div (by positivity)]
    refine le_trans ?_ hx
    rw [pow_succ]
    have : (0 : ℝ) < (q : ℝ) ^ K := by positivity
    nlinarith
  obtain ⟨t, ht1, ht2⟩ := exists_nat_pow_near hx1 hqR
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exfalso
      rw [zero_add, pow_one, div_lt_iff₀ (by positivity)] at ht2
      rw [ge_iff_le, pow_succ] at hx
      linarith
    · exact h
  obtain ⟨n, hn1, hn2, 𝒞, hc, h𝒞⟩ := hK t ht0
  have hmem : ∀ c ∈ 𝒞, q ^ n * 17 - c ∈
      (Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ genSet) := by
    intro c hcm
    obtain ⟨h0, h1, h2⟩ := h𝒞 c hcm
    have hA := h2 17 ((mem_iff 17).2 Gen.seventeen) (by norm_num)
    rw [mem_filter, mem_Ioc, Nat.floor_zero]
    refine ⟨⟨by omega, Nat.le_floor ?_⟩, hA⟩
    rw [le_div_iff₀ (by positivity)] at ht1
    have h3 : ((q ^ n * 17 - c : ℕ) : ℝ) ≤ ((q ^ n * 17 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have h4 : (q : ℝ) ^ n ≤ q ^ (t + K) := pow_le_pow_right₀ hqR.le hn2
    rw [pow_add] at h4
    push_cast at h3
    nlinarith
  have hinj : Set.InjOn (fun c => q ^ n * 17 - c) (𝒞 : Set ℕ) := by
    intro c hc d hd h
    have h1 := (h𝒞 c hc).2.1
    have h2 := (h𝒞 d hd).2.1
    simp only at h
    omega
  have hcard := card_le_card_of_injOn _ hmem hinj
  have hcard' : (𝒞.card : ℝ) ≤
      ((Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ genSet)).card := by exact_mod_cast hcard
  refine le_trans ?_ hcard'
  refine le_trans ?_ hc
  rw [div_lt_iff₀ (by positivity)] at ht2
  have h5 : (q : ℝ) ^ t ≤ q ^ n := pow_le_pow_right₀ hqR.le hn1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast
  have h6 : x ≤ q ^ n * (17 * q ^ (K + 1)) := by
    calc x ≤ q ^ (t + 1) * (17 * q ^ K) := ht2.le
      _ = q ^ t * (17 * q ^ (K + 1)) := by ring
      _ ≤ _ := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h6 hκ.le]



end E424.Inp

namespace OMA_Erdos424_H2_Bridge

open E424.Inp

private lemma gen_to_seq {n : ℕ} (h : Gen n) : ∃ k, n ∈ Erdos424.sequenceSet k := by
  induction h with
  | two => exact ⟨0, by simp [Erdos424.sequenceSet]⟩
  | three => exact ⟨0, by simp [Erdos424.sequenceSet]⟩
  | @mul_sub_one a b _ _ hab iha ihb =>
      obtain ⟨ka, hka⟩ := iha
      obtain ⟨kb, hkb⟩ := ihb
      have hmono : ∀ i j, i ≤ j → Erdos424.sequenceSet i ⊆ Erdos424.sequenceSet j := by
        intro i j hij
        induction hij with
        | refl => exact Set.Subset.rfl
        | @step m _ ih => exact ih.trans (by intro x hx; exact Or.inl hx)
      refine ⟨max ka kb + 1, Or.inr ⟨a, b, hmono _ _ (le_max_left _ _) hka,
        hmono _ _ (le_max_right _ _) hkb, hab, rfl⟩⟩

private lemma gen_subset_generatedSet : genSet ⊆ Erdos424.generatedSet := by
  intro n hn
  obtain ⟨k, hk⟩ := gen_to_seq hn
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

end OMA_Erdos424_H2_Bridge

open Classical in
theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1.H2 := by
  obtain ⟨α, hα, -, x0, hx0, hld⟩ := E424.Inp.lower_density
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / α)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < 2 / α := by positivity
    exact_mod_cast this.trans hK
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (x0 + 1) 2)
  refine ⟨K, hKpos, N0, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (N0 : ℝ) := (le_max_right _ _).trans hN0
    have : (2 : ℝ) ≤ (n : ℝ) := this.trans (by exact_mod_cast hn)
    exact_mod_cast this
  have hnx : x0 ≤ ((n - 1 : ℕ) : ℝ) := by
    have h1 : x0 + 1 ≤ (N0 : ℝ) := (le_max_left _ _).trans hN0
    have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have hcount := hld ((n - 1 : ℕ) : ℝ) hnx
  have hsub : ((Finset.Ioc ⌊(0 : ℝ)⌋₊ ⌊((n - 1 : ℕ) : ℝ)⌋₊).filter (· ∈ E424.Inp.genSet) : Set ℕ) ⊆
      Erdos424.generatedSet ∩ Set.Iio n := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at hm
    exact ⟨OMA_Erdos424_H2_Bridge.gen_subset_generatedSet hm.2, by show m < n; omega⟩
  have hfin : (Erdos424.generatedSet ∩ Set.Iio n).Finite :=
    (Set.finite_Iio n).subset Set.inter_subset_right
  have hncard : ((Finset.Ioc ⌊(0 : ℝ)⌋₊ ⌊((n - 1 : ℕ) : ℝ)⌋₊).filter (· ∈ E424.Inp.genSet)).card ≤
      (Erdos424.generatedSet ∩ Set.Iio n).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  have hncardR : (((Finset.Ioc ⌊(0 : ℝ)⌋₊ ⌊((n - 1 : ℕ) : ℝ)⌋₊).filter (· ∈ E424.Inp.genSet)).card : ℝ) ≤
      ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) := by exact_mod_cast hncard
  have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hmul : (n : ℝ) ≤ (K : ℝ) * ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) := by
    have hKα : 2 < (K : ℝ) * α := by
      have := (div_lt_iff₀ hα).mp hK
      linarith
    have hstep1 : α * ((n : ℝ) / 2) ≤ ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) := by
      have : α * ((n : ℝ) / 2) ≤ α * ((n - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hhalf hα.le
      linarith
    have hstep2 : (K : ℝ) * (α * ((n : ℝ) / 2)) ≤ (K : ℝ) * ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) :=
      mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg K)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact_mod_cast hmul
