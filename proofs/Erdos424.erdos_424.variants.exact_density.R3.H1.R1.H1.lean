import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

Proof of R3.H1.R1.H1: Lemmas 3, 10, and 11 (positive density and rough-element families).
-/

section
open private primesIoc T2_brun_hooley T10_mertens_prod mem_primesIoc squarefree_P from OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1
open Finset

namespace E424

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- Every prime factor of `n` exceeds `z`. (`0` is never rough for `z ≥ 2`, `1` always is.) -/
def Rough (z : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

namespace Inp

/-- Inductive form of membership in the generated set. -/
inductive Gen : ℕ → Prop
  | two : Gen 2
  | three : Gen 3
  | mul_sub_one {a b : ℕ} : Gen a → Gen b → a ≠ b → Gen (a * b - 1)

theorem sequenceSet_mono : Monotone Erdos424.sequenceSet :=
  monotone_nat_of_le_succ fun n x hx => by
    rw [Erdos424.sequenceSet]; exact Or.inl hx

theorem mem_iff (n : ℕ) : n ∈ Erdos424.generatedSet ↔ Gen n := by
  unfold Erdos424.generatedSet
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing n with
    | zero =>
        simp only [Erdos424.sequenceSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
        rcases hk with rfl | rfl
        · exact .two
        · exact .three
    | succ k ih =>
        rw [Erdos424.sequenceSet] at hk
        rcases hk with hk | ⟨a, b, ha, hb, hab, rfl⟩
        · exact ih n hk
        · exact .mul_sub_one (ih a ha) (ih b hb) hab
  · intro h
    induction h with
    | two => exact ⟨0, by simp [Erdos424.sequenceSet]⟩
    | three => exact ⟨0, by simp [Erdos424.sequenceSet]⟩
    | @mul_sub_one a b _ _ hab iha ihb =>
        obtain ⟨i, hi⟩ := iha
        obtain ⟨j, hj⟩ := ihb
        refine ⟨max i j + 1, ?_⟩
        rw [Erdos424.sequenceSet]
        exact Or.inr ⟨a, b, sequenceSet_mono (le_max_left i j) hi,
          sequenceSet_mono (le_max_right i j) hj, hab, rfl⟩

theorem Gen.five : Gen 5 := .mul_sub_one .two .three (by norm_num)
theorem Gen.nine : Gen 9 := .mul_sub_one .two .five (by norm_num)
theorem Gen.fourteen : Gen 14 := .mul_sub_one .three .five (by norm_num)
theorem Gen.seventeen : Gen 17 := .mul_sub_one .two .nine (by norm_num)

/-- The five multipliers. -/
def Letter (a : ℕ) : Prop := a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 14

theorem Letter.gen {a : ℕ} (h : Letter a) : Gen a := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [.two, .three, .five, .nine, .fourteen]

theorem Letter.two_le {a : ℕ} (h : Letter a) : 2 ≤ a := by unfold Letter at h; omega
theorem Letter.le {a : ℕ} (h : Letter a) : a ≤ 14 := by unfold Letter at h; omega

/-- `x ↦ Q x - c` preserves the elements above 14. -/
def IsMap (Q c : ℕ) : Prop := c < Q ∧ ∀ x, Gen x → 14 < x → Gen (Q * x - c) ∧ 14 < Q * x - c

theorem IsMap.one : IsMap 1 0 := ⟨by norm_num, fun x hx h => by simpa using ⟨hx, h⟩⟩

/-- Compose with `y ↦ a y - 1`. -/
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

/-- Exponents of 2, 3, 5, 7. -/
structure Ex where
  e2 : ℕ
  e3 : ℕ
  e5 : ℕ
  e7 : ℕ
deriving DecidableEq

namespace Ex

theorem eq_of_projections {u v : Ex}
    (a : u.e2 = v.e2) (b : u.e3 = v.e3) (c : u.e5 = v.e5) (d : u.e7 = v.e7) : u = v := by
  cases u; cases v; simp_all

def slope (ν : Ex) : ℕ := 2 ^ ν.e2 * 3 ^ ν.e3 * 5 ^ ν.e5 * 7 ^ ν.e7

/-- Total number of prime factors: the clock. -/
def om (ν : Ex) : ℕ := ν.e2 + ν.e3 + ν.e5 + ν.e7

/-- Multiply by a letter. -/
def mul (ν : Ex) (a : ℕ) : Ex :=
  if a = 2 then { ν with e2 := ν.e2 + 1 }
  else if a = 3 then { ν with e3 := ν.e3 + 1 }
  else if a = 5 then { ν with e5 := ν.e5 + 1 }
  else if a = 9 then { ν with e3 := ν.e3 + 2 }
  else { ν with e2 := ν.e2 + 1, e7 := ν.e7 + 1 }

end Ex

/-- The three imbalances. They vanish at multiples of `(24, 27, 12, 2)`. -/
def h1 (ν : Ex) : ℤ := 2 * ν.e2 - 2 * ν.e3 + 2 * ν.e5 - 9 * ν.e7
def h2 (ν : Ex) : ℤ := ν.e2 - 2 * ν.e3 + ν.e5 + 9 * ν.e7
def h3 (ν : Ex) : ℤ := ν.e2 - 2 * ν.e5

/-- The signed imbalances `h1, -h1, h2, -h2, h3, -h3`. -/
def g (κ : Fin 6) (ν : Ex) : ℤ := ![h1 ν, -h1 ν, h2 ν, -h2 ν, h3 ν, -h3 ν] κ

/-- `Ω` of a letter. -/
def ell (a : ℕ) : ℕ := if a = 9 ∨ a = 14 then 2 else 1

/-- The letter used at state `j`. Only states 13, 20, 23 look at the imbalance. -/
def act (ν : Ex) (j : ℕ) : ℕ :=
  if j ≤ 4 then 14 else if j ≤ 7 then 9 else if j ≤ 12 then 5
  else if j = 13 then (if 0 < h1 ν then 3 else 5)
  else if j ≤ 19 then 3
  else if j = 20 then (if 0 < h2 ν then 3 else 2)
  else if j = 21 then 3
  else if j = 22 then 2
  else if j = 23 then (if 0 < h3 ν then 2 else 3)
  else 2

/-- The states. -/
def Alive (j : ℕ) : Prop := 3 ≤ j ∧ j < 36

/-- The stopped tree: subdivide (at most `n` times) until `Ω ≥ L`. -/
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

/-- `10 +` the increment of `g κ` under the letter `a`. -/
def ed (κ : Fin 6) (a : ℕ) : ℕ :=
  ((if a = 2 then [12, 8, 11, 9, 11, 9]
    else if a = 3 then [8, 12, 8, 12, 10, 10]
    else if a = 5 then [12, 8, 11, 9, 8, 12]
    else if a = 9 then [6, 14, 6, 14, 10, 10]
    else [3, 17, 20, 0, 11, 9]) : List ℕ).getD κ 0

/-- The letters possible at state `j` when `0 < g κ`. -/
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

/-- The letter chosen by `act` is one of the listed ones. -/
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

/-- `ed` is `10 +` the increment of `g`. -/
theorem g_mul (κ : Fin 6) (ν : Ex) {a : ℕ} (ha : Letter a) :
    g κ (ν.mul a) + 10 = g κ ν + ed κ a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> fin_cases κ <;>
    simp [Ex.mul, g, h1, h2, h3, ed] <;> omega

theorem ed_le (κ : Fin 6) {a : ℕ} (ha : Letter a) : ed κ a ≤ 20 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> revert κ <;> decide

/-- The image of an alive cell consists of alive cells. -/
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

/-- Children of a valid node are valid maps. -/
theorem child_isMap {ν : Ex} {N r : ℕ} (hN : Alive (N % 36)) (hr : r < act ν (N % 36))
    (hm : IsMap ν.slope (N / 36)) :
    IsMap (ν.mul (act ν (N % 36))).slope ((act ν (N % 36) * N + r) / 36) := by
  rw [slope_mul _ (act_letter _ _), (child_mod hN hr).2]
  exact hm.step (act_letter _ _)

noncomputable def lam : ℝ := 2499 / 2500

noncomputable def z : ℝ := 51 / 50

/-- `c0 = 6 · 5000 · z^10`. -/
noncomputable def c0 : ℝ := 6 * (5000 * z ^ 10)

/-- The potential. -/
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

/-- `z^(g κ (ν a)) = z^(g κ ν) z^(ed κ a) / z^10`. -/
theorem zpow_g_mul (κ : Fin 6) (ν : Ex) {a : ℕ} (ha : Letter a) :
    z ^ g κ (ν.mul a) = z ^ g κ ν * z ^ ed κ a / z ^ 10 := by
  have h := g_mul κ ν ha
  have : g κ (ν.mul a) = g κ ν + (ed κ a : ℤ) - (10 : ℕ) := by push_cast; omega
  rw [this, zpow_sub₀ z_pos.ne', zpow_add₀ z_pos.ne', zpow_natCast, zpow_natCast]

/-- Contraction of one potential, when its control is on. -/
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

/-- Trivial bound, when its control is off. -/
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

/-- **Drift inequality.** -/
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

/-- A leaf lies in the interval of its root. -/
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

/-- Subtrees of different children are disjoint. -/
theorem leaves_disj (L n : ℕ) (ν : Ex) (N a : ℕ) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (leaves L n ν (a * N + r)) (leaves L n ν (a * N + s)) := by
  rw [Finset.disjoint_left]
  intro l hr hs
  have h1 := leaves_interval L n _ _ hr
  have h2 := leaves_interval L n _ _ hs
  have h3 := Nat.lt_of_mul_lt_mul_right (h1.1.trans_lt h2.2)
  have h4 := Nat.lt_of_mul_lt_mul_right (h2.1.trans_lt h1.2)
  omega

/-- Sums over a subdivided node. -/
theorem sum_leaves_succ (L n : ℕ) {ν : Ex} (N : ℕ) (hL : ¬ L ≤ ν.om) (Φ : Ex × ℕ → ℝ) :
    ∑ l ∈ leaves L (n + 1) ν N, Φ l = ∑ r ∈ range (act ν (N % 36)),
      ∑ l ∈ leaves L n (ν.mul (act ν (N % 36))) (act ν (N % 36) * N + r), Φ l := by
  rw [leaves, if_neg hL, sum_biUnion]
  intro r _ s _ hrs
  exact leaves_disj _ _ _ _ _ hrs

/-- Total mass is conserved. -/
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

/-- Expected potential at the leaves. -/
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
      -- it remains to use the drift inequality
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

/-- Leaves are valid nodes. -/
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

/-- Leaves stop at the right time. -/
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

/-- `ν` is within `B` of `m (24, 27, 12, 2)`. -/
def Near (B m : ℕ) (ν : Ex) : Prop :=
  (ν.e2 ≤ 24 * m + B ∧ 24 * m ≤ ν.e2 + B) ∧ (ν.e3 ≤ 27 * m + B ∧ 27 * m ≤ ν.e3 + B) ∧
  (ν.e5 ≤ 12 * m + B ∧ 12 * m ≤ ν.e5 + B) ∧ (ν.e7 ≤ 2 * m + B ∧ 2 * m ≤ ν.e7 + B)

/-- Small imbalance and the right clock force `ν` to be near the target. -/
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

/-- The box of `Near`. -/
def box (B m : ℕ) : Finset Ex :=
  ((range (2 * B + 1) ×ˢ range (2 * B + 1)) ×ˢ (range (2 * B + 1) ×ˢ range (2 * B + 1))).image
    fun t => ⟨24 * m + B - t.1.1, 27 * m + B - t.1.2, 12 * m + B - t.2.1, 2 * m + B - t.2.2⟩

theorem mem_box {B m : ℕ} {ν : Ex} (h : Near B m ν) : ν ∈ box B m := by
  unfold Near at h
  refine mem_image.2 ⟨((24 * m + B - ν.e2, 27 * m + B - ν.e3), (12 * m + B - ν.e5, 2 * m + B - ν.e7)),
    ?_, ?_⟩
  · simp only [mem_product, mem_range]; omega
  · apply Ex.eq_of_projections <;> simp only <;> omega

theorem card_box (B m : ℕ) : (box B m).card ≤ (2 * B + 1) ^ 4 := by
  refine card_image_le.trans (le_of_eq ?_)
  simp only [card_product, card_range]
  ring

/-- The total expected potential is bounded, uniformly in the clock. -/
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

/-- **Many maps of one slope.** -/
theorem exists_dense : ∃ B : ℕ, 1 ≤ B ∧ ∃ κ > (0 : ℝ), ∀ m : ℕ, ∃ ν : Ex, Near B m ν ∧
    ∃ S : Finset ℕ, κ * ν.slope ≤ S.card ∧ ∀ c ∈ S, IsMap ν.slope c := by
  classical
  obtain ⟨W, hW, hvb⟩ := vbound
  -- `z ^ t ≤ 2 W` forces `t ≤ R`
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
  -- Markov: the leaves with `V ≤ 2 W` carry half of the mass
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
  -- pigeonhole over the box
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
  · -- at most 36 leaves share an offset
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

/-- The base slope. -/
def q : ℕ := 2 ^ 24 * 3 ^ 27 * 5 ^ 12 * 7 ^ 2

/-- Append `k` copies of a letter. -/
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

/-- Append a fixed word that brings a near exponent vector to `n (24, 27, 12, 2)` exactly. -/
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

/-- The appended slope is bounded. -/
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

/-- **Input K.** -/
theorem inputK : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∃ K : ℕ, ∀ M : ℕ, 0 < M → ∃ n, M ≤ n ∧ n ≤ M + K ∧
    ∃ 𝒞 : Finset ℕ, κ * (q ^ n : ℕ) ≤ 𝒞.card ∧ ∀ c ∈ 𝒞, 0 < c ∧ c < q ^ n ∧
      ∀ x ∈ Erdos424.generatedSet, 14 < x → q ^ n * x - c ∈ Erdos424.generatedSet := by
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
/-- **Positive lower density** (from `inputK` at `x = 17`); the counting form of `E424.L3`. -/
theorem lower_density : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0,
    α * x ≤ ((Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ Erdos424.generatedSet)).card := by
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
  -- `17 q^(t+K) ≤ x < 17 q^(t+K+1)`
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
      (Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ Erdos424.generatedSet) := by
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
      ((Ioc ⌊(0 : ℝ)⌋₊ ⌊x⌋₊).filter (· ∈ Erdos424.generatedSet)).card := by exact_mod_cast hcard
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

def eval : List ℕ → ℕ → ℕ
  | [], x => x
  | a :: w, x => eval w (a * x - 1)

def evalInt : List ℕ → ℤ → ℤ
  | [], x => x
  | a :: w, x => evalInt w (a * x - 1)

@[simp] theorem eval_cons (a : ℕ) (w : List ℕ) (x : ℕ) : eval (a :: w) x = eval w (a * x - 1) := rfl
@[simp] theorem evalInt_cons (a : ℕ) (w : List ℕ) (x : ℤ) :
    evalInt (a :: w) x = evalInt w (a * x - 1) := rfl

theorem eval_cast_eq_evalInt (w : List ℕ) {x : ℕ} (hx : 1 ≤ x) (hw : ∀ a ∈ w, 2 ≤ a) :
    (eval w x : ℤ) = evalInt w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
      have ha : 2 ≤ a := hw a (by simp)
      have h1 : 2 * 1 ≤ a * x := Nat.mul_le_mul ha hx
      rw [eval_cons, evalInt_cons, ih (by omega) fun b hb => hw b (by simp [hb])]
      congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ a * x)]
      ring

/-- Words in the letters preserve the elements above 14 (v2, Lemma 2). -/
theorem eval_gen {x : ℕ} (hx : Gen x) (h14 : 14 < x) (w : List ℕ) (hw : ∀ a ∈ w, Letter a) :
    Gen (eval w x) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih =>
      have ha := hw a (by simp)
      have h := (IsMap.one.step ha).2 x hx h14
      simp only [mul_one, mul_zero, zero_add] at h
      exact ih h.1 h.2 fun b hb => hw b (by simp [hb])

end Inp

/- ## The sets -/

/-- Hofstadter's set. -/
def A : Set ℕ := Erdos424.generatedSet

/-- Bridge to the inductive form of membership. -/
theorem mem_A_iff (n : ℕ) : n ∈ A ↔ Inp.Gen n := Inp.mem_iff n

theorem mul_sub_one_mem_A {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : a * b - 1 ∈ A := by
  rw [mem_A_iff] at *; exact .mul_sub_one ha hb hab

/- ## Windows -/

/- ## Divisor families -/

/-- `m_S = ∑ 1/s`. -/
noncomputable def ms (S : Finset ℕ) : ℝ := ∑ s ∈ S, 1 / (s : ℝ)

/- ## The exceptional sets of section 5 -/

/- ## Dirichlet polynomials (sections 7, 8) -/

/-- **Lemma 2.** Words map `A ∩ (14, ∞)` into `A`. -/
theorem L2 {x : ℕ} (hx : x ∈ A) (h14 : 14 < x) (w : List ℕ)
    (hw : ∀ a ∈ w, Inp.Letter a) : Inp.eval w x ∈ A := by
  rw [mem_A_iff] at *
  exact Inp.eval_gen hx h14 w hw

/-- The elements of `A` in `(u, v]`. -/
noncomputable def AIoc (u v : ℝ) : Finset ℕ :=
  open Classical in (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (· ∈ A)

/-- **Lemma 3**, counting form. -/
theorem L3 : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card :=
  Inp.lower_density

/-- **Lemma 3**, positive proportion in `(αx/2, x]`. -/
theorem L3_top : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0,
    α * x / 2 ≤ (AIoc (α * x / 2) x).card := by
  classical
  obtain ⟨α, hα, hα1, x0, hx0, h⟩ := L3
  refine ⟨α, hα, hα1, x0, hx0, fun x hx => ?_⟩
  have hxp : 0 < x := by linarith
  have hsub : AIoc 0 x ⊆ Ioc 0 ⌊α * x / 2⌋₊ ∪ AIoc (α * x / 2) x := by
    intro n hn
    simp only [AIoc, mem_filter, mem_Ioc, Nat.floor_zero, mem_union] at hn ⊢
    by_cases hle : n ≤ ⌊α * x / 2⌋₊
    · exact Or.inl ⟨hn.1.1, hle⟩
    · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hc' : ((AIoc 0 x).card : ℝ) ≤ ⌊α * x / 2⌋₊ + (AIoc (α * x / 2) x).card := by exact_mod_cast hc
  have hfl : (⌊α * x / 2⌋₊ : ℝ) ≤ α * x / 2 := Nat.floor_le (by positivity)
  have := h x hx
  linarith

theorem mem_84 : 84 ∈ A := mul_sub_one_mem_A (a := 5) (b := 17)
  ((mem_A_iff 5).mpr Inp.Gen.five) ((mem_A_iff 17).mpr Inp.Gen.seventeen)
  (by norm_num)

open Inp (evalInt evalInt_cons eval_cast_eq_evalInt Letter)

/-- Offset digit of a block: `3` for `U1`, `4` for `V1`. -/
def L6c (b : Bool) : ℕ := if b then 4 else 3

/-- `L6word bb n`: `n` blocks. Exponent `e` carries the block `bb e`; exponent `0` is the outermost
block, applied last. -/
def L6word (bb : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n + 1 => L6word (fun e => bb (e + 1)) n ++ (if bb 0 then [2, 3] else [3, 2])

theorem evalInt_append (w v : List ℕ) (x : ℤ) :
    evalInt (w ++ v) x = evalInt v (evalInt w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append, evalInt_cons, ih]

theorem L6word_letters (bb : ℕ → Bool) (n : ℕ) : ∀ a ∈ L6word bb n, a = 2 ∨ a = 3 := by
  induction n generalizing bb with
  | zero => simp [L6word]
  | succ n ih =>
      intro a ha
      simp only [L6word, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ih _ a ha
      · cases h : bb 0 <;> simp [h] at ha <;> omega

/-- Closed form of the affine map of a word. -/
theorem L6word_evalInt (n : ℕ) : ∀ (bb : ℕ → Bool) (x : ℤ),
    evalInt (L6word bb n) x = 6 ^ n * x - ∑ e ∈ range n, (L6c (bb e) : ℤ) * 6 ^ e := by
  induction n with
  | zero => intro bb x; simp [L6word, evalInt]
  | succ n ih =>
      intro bb x
      have hS : ∑ k ∈ range n, (L6c (bb (k + 1)) : ℤ) * 6 ^ (k + 1)
          = 6 * ∑ k ∈ range n, (L6c (bb (k + 1)) : ℤ) * 6 ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [L6word, evalInt_append, ih, Finset.sum_range_succ', hS]
      cases h : bb 0 <;> simp [evalInt, L6c, h] <;> ring

/-- The number of blocks: the exponents `e < P φ(P) + 2` carry the blocks. -/
def L6k (P : ℕ) : ℕ := P * Nat.totient P + 2

/-- Positions `e - 2` of the tail that carry `V1`: `t` multiples of `φ(P)`. Since `6^{2 + mφ} ≡ 36 mod P`,
choosing `t` of them shifts the offset by `36 t`. -/
def L6T (P t : ℕ) : Finset ℕ := (range t).image (fun m => m * Nat.totient P)

/-- Block choice at exponent `e`: exponent `0` is `top`, exponent `1` is `V1`, and the tail is `V1` exactly on
`L6T P t` (shifted by 2). -/
def L6bb (P : ℕ) (top : Bool) (t e : ℕ) : Bool :=
  if e = 0 then top else if e = 1 then true else decide (e - 2 ∈ L6T P t)

/-- The offset of the word `L6word (L6bb P top t) (L6k P)`: it evaluates to `6^k x - L6off`. -/
def L6off (P : ℕ) (top : Bool) (t : ℕ) : ℕ :=
  ∑ e ∈ range (L6k P), L6c (L6bb P top t e) * 6 ^ e

theorem L6c_le (b : Bool) : L6c b ≤ 4 := by cases b <;> simp [L6c]

/-- Digit sums with digits at most `4` stay below `6^n`. -/
theorem sum_digits_lt (c : ℕ → ℕ) (hc : ∀ e, c e ≤ 4) (n : ℕ) :
    5 * ∑ e ∈ range n, c e * 6 ^ e + 4 ≤ 4 * 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h : c n * 6 ^ n ≤ 4 * 6 ^ n := Nat.mul_le_mul_right _ (hc n)
      nlinarith

theorem L6off_lt (P : ℕ) (top : Bool) (t : ℕ) : L6off P top t < 6 ^ L6k P := by
  have h := sum_digits_lt (fun e => L6c (L6bb P top t e)) (fun e => L6c_le _) (L6k P)
  have hpos : 0 < 6 ^ L6k P := by positivity
  unfold L6off
  omega

theorem L6word_letters' (bb : ℕ → Bool) (n : ℕ) : ∀ a ∈ L6word bb n, Letter a := by
  intro a ha
  rcases L6word_letters bb n a ha with rfl | rfl <;> simp [Letter]

/-- Solve `36 t + a = 0` in `ZMod P` for some `t < P`, as `36` is a unit mod `P`. -/
theorem L6_solve (P : ℕ) [NeZero P] (h36 : Nat.Coprime 36 P) (a : ZMod P) :
    ∃ t < P, 36 * (t : ZMod P) + a = 0 := by
  set u : (ZMod P)ˣ := ZMod.unitOfCoprime 36 h36
  have hu : (u : ZMod P) = 36 := by
    rw [ZMod.coe_unitOfCoprime]; norm_num
  refine ⟨((-a) * ((u⁻¹ : (ZMod P)ˣ) : ZMod P)).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val, ← hu]
  linear_combination (-a) * Units.mul_inv u

/-- Offset split: the head is the two outer blocks, the tail is `V1` exactly on `L6T P t`. -/
theorem L6off_split (P t : ℕ) (top : Bool) (hφ : 0 < Nat.totient P) (ht : t ≤ P) :
    L6off P top t = L6c top + 6 * 4 + 3 * ∑ e ∈ range (P * Nat.totient P), 6 ^ (e + 2)
      + ∑ m ∈ range t, 6 ^ (m * Nat.totient P + 2) := by
  have hsub : L6T P t ⊆ range (P * Nat.totient P) := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
    have hm' : m < P := by rw [Finset.mem_range] at hm; omega
    rw [Finset.mem_range]
    nlinarith
  have htail : ∑ e ∈ range (P * Nat.totient P), L6c (L6bb P top t (e + 2)) * 6 ^ (e + 2)
      = 3 * ∑ e ∈ range (P * Nat.totient P), 6 ^ (e + 2)
        + ∑ m ∈ range t, 6 ^ (m * Nat.totient P + 2) := by
    have hterm : ∀ e, L6c (L6bb P top t (e + 2)) * 6 ^ (e + 2)
        = 3 * 6 ^ (e + 2) + if e ∈ L6T P t then 6 ^ (e + 2) else 0 := by
      intro e
      by_cases he : e ∈ L6T P t <;> simp [L6bb, L6c, he] <;> ring
    rw [Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, L6T,
      Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hφ hxy)]
  unfold L6off
  rw [L6k, show P * Nat.totient P + 2 = (P * Nat.totient P + 1) + 1 from rfl, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [show ∀ e, e + 1 + 1 = e + 2 from fun e => rfl]
  rw [htail]
  have h1 : L6c (L6bb P top t 1) = 4 := by simp [L6bb, L6c]
  have h0 : L6c (L6bb P top t 0) = L6c top := by simp [L6bb]
  rw [h1, h0]
  ring

/-- **Lemmas 5 and 6.** For `P` coprime to 6 there is one length `k` such that for both residues
`r ∈ {0, 8}` mod 9 the words `w_i` in `U1 : x ↦ 6x - 3`, `V1 : x ↦ 6x - 4` (with offsets `o i`)
send `x ≡ i mod P` to multiples of `P`, and everything to the class `r` mod 9. -/
theorem L6 (P : ℕ) (hP : P.Coprime 6) (hP0 : 0 < P) : ∃ k ≥ 2, ∀ r : ℕ, r = 0 ∨ r = 8 →
    ∃ o : ℕ → ℕ, (∀ i, o i < 6 ^ k) ∧
      (∀ x ∈ A, 14 < x → 6 ^ k * x - o (x % P) ∈ A) ∧
      ∀ x, 1 ≤ x → P ∣ 6 ^ k * x - o (x % P) ∧ (6 ^ k * x - o (x % P)) % 9 = r := by
  have hφ : 0 < Nat.totient P := Nat.totient_pos.2 hP0
  refine ⟨L6k P, by unfold L6k; omega, ?_⟩
  intro r hr
  have : NeZero P := ⟨hP0.ne'⟩
  have hcop6 : Nat.Coprime 6 P := hP.symm
  have h36 : Nat.Coprime 36 P := by
    have := Nat.Coprime.pow_left 2 hcop6
    norm_num at this
    exact this
  -- Fermat: `6^φ(P) ≡ 1 mod P`, so `6^{mφ + 2} ≡ 36`
  have hpow : (6 : ZMod P) ^ Nat.totient P = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hcop6)
    push_cast at h
    exact h
  have hpow2 : ∀ m : ℕ, (6 : ZMod P) ^ (m * Nat.totient P + 2) = 36 := by
    intro m
    rw [pow_add, mul_comm m, pow_mul, hpow, one_pow]
    norm_num
  have h9sq : (9 : ℕ) ∣ 6 ^ 2 := by norm_num
  set top : Bool := decide (r = 8) with htop
  -- cast of the offset: every tail `V1` adds `36` mod P
  have hcast : ∀ t, t ≤ P → ((L6off P top t : ℕ) : ZMod P) = (L6c top : ZMod P) + 6 * 4
      + 3 * ∑ e ∈ range (P * Nat.totient P), (6 : ZMod P) ^ (e + 2) + 36 * (t : ZMod P) := by
    intro t ht
    rw [L6off_split P t top hφ ht]
    push_cast
    simp only [hpow2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  -- for each residue `i`, a tail length `t` with `offset ≡ 6^k i mod P`
  have hex : ∀ i : ℕ, ∃ t < P, ((L6off P top t : ℕ) : ZMod P) = (6 : ZMod P) ^ L6k P * (i : ZMod P) := by
    intro i
    obtain ⟨t, ht, h⟩ := L6_solve P h36 ((L6c top : ZMod P) + 6 * 4
      + 3 * ∑ e ∈ range (P * Nat.totient P), (6 : ZMod P) ^ (e + 2) - 6 ^ L6k P * (i : ZMod P))
    refine ⟨t, ht, ?_⟩
    rw [hcast t ht.le]
    linear_combination h
  choose τ hτP hτ using hex
  have hle : ∀ i x : ℕ, 1 ≤ x → L6off P top (τ i) ≤ 6 ^ L6k P * x := by
    intro i x hx
    have h1 := L6off_lt P top (τ i)
    have h2 : 6 ^ L6k P ≤ 6 ^ L6k P * x := Nat.le_mul_of_pos_right _ hx
    omega
  refine ⟨fun i => L6off P top (τ i), fun i => L6off_lt P top (τ i), ?_, ?_⟩
  · -- membership: the word `L6word` is a word in the letters, so `L2` applies
    intro x hxA hx14
    dsimp only
    have hW := L2 hxA hx14 (L6word (L6bb P top (τ (x % P))) (L6k P)) (L6word_letters' _ _)
    have hev : Inp.eval (L6word (L6bb P top (τ (x % P))) (L6k P)) x
        = 6 ^ L6k P * x - L6off P top (τ (x % P)) := by
      have h1 := eval_cast_eq_evalInt (L6word (L6bb P top (τ (x % P))) (L6k P)) (x := x)
        (by omega) (fun a ha => by
          rcases L6word_letters _ _ a ha with rfl | rfl <;> norm_num)
      rw [L6word_evalInt] at h1
      have h2 : ((6 ^ L6k P * x - L6off P top (τ (x % P)) : ℕ) : ℤ)
          = 6 ^ L6k P * (x : ℤ) - ∑ e ∈ range (L6k P), (L6c (L6bb P top (τ (x % P)) e) : ℤ) * 6 ^ e := by
        rw [Nat.cast_sub (hle _ _ (by omega))]
        unfold L6off
        push_cast
        ring
      exact_mod_cast h1.trans h2.symm
    rw [← hev]
    exact hW
  · -- congruences: `x ≡ i mod P` gives `6^k x ≡ 6^k i ≡ offset`, and mod 9 only the outer digits survive
    intro x hx1
    dsimp only
    have hxi : (x : ZMod P) = ((x % P : ℕ) : ZMod P) := (ZMod.natCast_mod x P).symm
    have h9k : 9 ∣ 6 ^ L6k P * x := by
      refine Dvd.dvd.mul_right ?_ x
      unfold L6k
      rw [pow_add]
      exact Dvd.dvd.mul_left h9sq _
    have hdiv : 9 ∣ 3 * ∑ e ∈ range (P * Nat.totient P), 6 ^ (e + 2)
        + ∑ m ∈ range (τ (x % P)), 6 ^ (m * Nat.totient P + 2) := by
      refine dvd_add (Dvd.dvd.mul_left (Finset.dvd_sum fun e _ => ?_) 3)
        (Finset.dvd_sum fun m _ => ?_)
      · rw [pow_add]; exact Dvd.dvd.mul_left h9sq _
      · rw [pow_add]; exact Dvd.dvd.mul_left h9sq _
    have hoff9 : L6off P top (τ (x % P)) % 9 = (L6c top + 24) % 9 := by
      rw [L6off_split P _ top hφ (hτP _).le]
      omega
    constructor
    · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hle _ _ hx1), Nat.cast_mul, Nat.cast_pow]
      push_cast
      rw [hxi, hτ]
      ring
    · rcases hr with rfl | rfl
      · have hc : L6c top = 3 := by simp [L6c, htop]
        have := hle (x % P) x hx1
        omega
      · have hc : L6c top = 4 := by simp [L6c, htop]
        have := hle (x % P) x hx1
        omega

/-- `s(x) = 84 (6^k x - o(x mod P)) - 1`. -/
def sfun (P k : ℕ) (o : ℕ → ℕ) (x : ℕ) : ℕ := 84 * (6 ^ k * x - o (x % P)) - 1

/-- **Lemma 7**, size. -/
theorem sfun_bounds {P k : ℕ} {o : ℕ → ℕ} (ho : ∀ i, o i < 6 ^ k) {x : ℕ} (hx : 1 ≤ x) :
    84 * (6 ^ k * (x - 1)) ≤ sfun P k o x ∧ sfun P k o x < 84 * (6 ^ k * x) := by
  have h := ho (x % P)
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have h1 : 6 ^ k * (y + 1) = 6 ^ k * y + 6 ^ k := by ring
  unfold sfun
  rw [Nat.add_sub_cancel, h1]
  omega

/-- **Lemma 7**, injectivity. -/
theorem sfun_injOn {P k : ℕ} {o : ℕ → ℕ} (ho : ∀ i, o i < 6 ^ k) :
    Set.InjOn (sfun P k o) (Set.Ici 1) := by
  have key : ∀ x y : ℕ, 1 ≤ x → x < y → sfun P k o x < sfun P k o y := by
    intro x y hx hxy
    have h1 := (sfun_bounds (P := P) ho hx).2
    have h2 := (sfun_bounds (P := P) ho (hx.trans hxy.le)).1
    have h3 : 6 ^ k * x ≤ 6 ^ k * (y - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key x y hx h).ne
  · exact h
  · exact absurd hxy (key y x hy h).ne'

/-- **Lemma 7.** -/
theorem L7 (P : ℕ) (hP : P.Coprime 6) (hP0 : 0 < P) : ∃ k ≥ 2, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ o : ℕ → ℕ, (∀ i, o i < 6 ^ k) ∧ (∀ x ∈ A, 14 < x → sfun P k o x ∈ A) ∧
      ∀ x, 1 ≤ x → sfun P k o x % 54 = ρ ∧ 84 * P ∣ sfun P k o x + 1 := by
  obtain ⟨k, hk, h⟩ := L6 P hP hP0
  refine ⟨k, hk, fun ρ hρ => ?_⟩
  obtain ⟨o, ho, hA, hmod⟩ := h (if ρ = 53 then 0 else 8) (by split_ifs <;> simp)
  have hbig : ∀ x, 1 ≤ x → 1 ≤ 6 ^ k * x - o (x % P) := fun x hx => by
    have := ho (x % P)
    have : 6 ^ k * 1 ≤ 6 ^ k * x := Nat.mul_le_mul_left _ hx
    omega
  refine ⟨o, ho, fun x hx h14 => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · refine mul_sub_one_mem_A mem_84 (hA x hx h14) ?_
    have h1 := ho (x % P)
    have h2 : 6 ^ 2 ≤ 6 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h3 : 6 ^ k * 15 ≤ 6 ^ k * x := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h9 := (hmod x hx).2
    have h1 := hbig x hx
    unfold sfun
    rcases hρ with rfl | rfl
    · simp only [if_true] at h9; omega
    · simp only [show (23 : ℕ) ≠ 53 by norm_num, if_false] at h9; omega
  · have h1 := hbig x hx
    have : sfun P k o x + 1 = 84 * (6 ^ k * x - o (x % P)) := by unfold sfun; omega
    rw [this]
    exact Nat.mul_dvd_mul_left 84 (hmod x hx).1

open MeasureTheory

namespace LS

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  exact Complex.norm_exp_ofReal_mul_I _

theorem ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

theorem ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  rw [ee_add, ee_int, mul_one]

theorem conj_ee (x : ℝ) : starRingEnd ℂ (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem hasDerivAt_ee (m x : ℝ) :
    HasDerivAt (fun x : ℝ => ee (m * x)) ((2 * Real.pi * m : ℝ) * Complex.I * ee (m * x)) x := by
  unfold ee
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (m * x)) (2 * Real.pi * m) x := by
    simpa [mul_assoc] using ((hasDerivAt_id x).const_mul m).const_mul (2 * Real.pi)
  convert (h1.ofReal_comp.mul_const Complex.I).cexp using 1
  ring

theorem continuous_ee (m : ℝ) : Continuous fun x : ℝ => ee (m * x) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ee m x).continuousAt

theorem integral_ee (k : ℤ) : ∫ x in (-1 : ℝ)..2, ee (k * x) = if k = 0 then 3 else 0 := by
  split_ifs with hk
  · subst hk
    simp [ee]
    norm_num
  · have hne : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 2, HasDerivAt
        (fun x : ℝ => ee (k * x) / (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I)) (ee (k * x)) x := by
      intro x _
      exact ((hasDerivAt_ee k x).div_const (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I)).congr_deriv
        (mul_div_cancel_left₀ _ hne)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_ee k).intervalIntegrable _ _)]
    have h1 : ee ((k : ℝ) * 2) = 1 := by exact_mod_cast ee_int (k * 2)
    have h2 : ee ((k : ℝ) * (-1)) = 1 := by exact_mod_cast ee_int (k * (-1))
    rw [h1, h2, sub_self]

/-- Trigonometric polynomial with frequencies `n - M`. -/
noncomputable def tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ T, c n * ee (((n - M : ℤ) : ℝ) * x)

theorem continuous_tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) : Continuous (tpoly T M c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_ee _)

theorem hasDerivAt_tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (tpoly T M c)
      (tpoly T M (fun n => (2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * c n) x) x := by
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum fun n _ =>
    (hasDerivAt_ee ((n - M : ℤ) : ℝ) x).const_mul (c n)) (sum_congr rfl fun n _ => by ring)

/-- Parseval on three periods. -/
theorem integral_tpoly (T : Finset ℤ) (M : ℤ) (c : ℤ → ℂ) :
    ∫ x in (-1 : ℝ)..2, ‖tpoly T M c x‖ ^ 2 = 3 * ∑ n ∈ T, ‖c n‖ ^ 2 := by
  have key : ((∫ x in (-1 : ℝ)..2, ‖tpoly T M c x‖ ^ 2 : ℝ) : ℂ) =
      ((3 * ∑ n ∈ T, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h1 : ∀ x : ℝ, ((‖tpoly T M c x‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ T, ∑ m ∈ T, c n * starRingEnd ℂ (c m) * ee (((n - m : ℤ) : ℝ) * x) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', tpoly, map_sum, sum_mul_sum]
      refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      rw [map_mul, conj_ee]
      have : ((n - m : ℤ) : ℝ) * x = ((n - M : ℤ) : ℝ) * x + -(((m - M : ℤ) : ℝ) * x) := by
        push_cast; ring
      rw [this, ee_add]
      ring
    simp_rw [h1]
    rw [intervalIntegral.integral_finsetSum]
    swap
    · exact fun n _ => Continuous.intervalIntegrable (by unfold ee; fun_prop) _ _
    rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    swap
    · exact fun m _ => Continuous.intervalIntegrable (by unfold ee; fun_prop) _ _
    simp_rw [intervalIntegral.integral_const_mul, integral_ee, sub_eq_zero]
    rw [sum_eq_single n (fun m _ hm => by rw [if_neg hm.symm, mul_zero]) (fun h => absurd hn h)]
    rw [if_pos rfl, Complex.mul_conj']
    push_cast
    ring
  exact_mod_cast key

/-- Sobolev's inequality on an interval. -/
theorem sobolev_point {g g' h : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hh : Continuous h) (hle : ∀ x, |g' x| ≤ h x) {γ δ : ℝ} (hδ : 0 < δ) :
    g γ ≤ ∫ x in (γ - δ / 2)..(γ + δ / 2), (1 / δ * g x + h x) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hh0 : ∀ x, 0 ≤ h x := fun x => (abs_nonneg _).trans (hle x)
  set I := ∫ x in (γ - δ / 2)..(γ + δ / 2), h x with hI
  have hpt : ∀ x ∈ Set.Icc (γ - δ / 2) (γ + δ / 2), g γ - I ≤ g x := by
    intro x hx
    have h1 : g γ - g x = ∫ y in x..γ, g' y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg y)
        (hg'.intervalIntegrable _ _)).symm
    have h2 : |∫ y in x..γ, g' y| ≤ |∫ y in x..γ, h y| := by
      refine intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume) (f := g') (g := h) ?_
        (hh.intervalIntegrable _ _)
      exact Filter.Eventually.of_forall fun y => hle y
    have h3 : |∫ y in x..γ, h y| ≤ I := by
      rw [abs_le]
      rcases le_total x γ with hxγ | hxγ
      · have h4 : 0 ≤ ∫ y in x..γ, h y := intervalIntegral.integral_nonneg hxγ fun y _ => hh0 y
        have h5 : ∫ y in x..γ, h y ≤ I :=
          intervalIntegral.integral_mono_interval hx.1 hxγ (by linarith)
            (Filter.Eventually.of_forall hh0) (hh.intervalIntegrable _ _)
        constructor <;> linarith
      · have h4 : 0 ≤ ∫ y in γ..x, h y := intervalIntegral.integral_nonneg hxγ fun y _ => hh0 y
        have h5 : ∫ y in γ..x, h y ≤ I :=
          intervalIntegral.integral_mono_interval (by linarith) hxγ hx.2
            (Filter.Eventually.of_forall hh0) (hh.intervalIntegrable _ _)
        rw [intervalIntegral.integral_symm]
        constructor <;> linarith
    have := (le_abs_self _).trans (h2.trans h3)
    linarith
  have hint : ∫ _x in (γ - δ / 2)..(γ + δ / 2), (g γ - I) ≤ ∫ x in (γ - δ / 2)..(γ + δ / 2), g x :=
    intervalIntegral.integral_mono_on (by linarith) (by simp) (hgc.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (u := fun x => 1 / δ * g x)
    (by fun_prop) _ _) (hh.intervalIntegrable _ _), intervalIntegral.integral_const_mul, ← hI]
  have : g γ - I ≤ 1 / δ * ∫ x in (γ - δ / 2)..(γ + δ / 2), g x := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith
  linarith

/-- The core estimate, points in `[0,1)`, `δ ≤ 1`. -/
theorem large_sieve_core {ι : Type} (s : Finset ι) (γ : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h01 : ∀ i ∈ s, 0 ≤ γ i ∧ γ i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |γ i - γ j|)
    (M : ℤ) (N : ℕ) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    ∑ i ∈ s, ‖tpoly (Ico M (M + N)) M a (γ i)‖ ^ 2 ≤
      3 * (1 / δ + N + 4 * Real.pi ^ 2 * N) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  set T := Ico M (M + N)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set S := tpoly T M a with hS
  set S' := tpoly T M (fun n => (2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n) with hS'
  have hSc : Continuous S := continuous_tpoly _ _ _
  have hSc' : Continuous S' := continuous_tpoly _ _ _
  set h : ℝ → ℝ := fun x => N * ‖S x‖ ^ 2 + 1 / N * ‖S' x‖ ^ 2 with hh
  have hhc : Continuous h := by fun_prop
  set G : ℝ → ℝ := fun x => 1 / δ * ‖S x‖ ^ 2 + h x with hG
  have hGc : Continuous G := by fun_prop
  have hG0 : ∀ x, 0 ≤ G x := fun x => by simp only [hG, hh]; positivity
  have hpt : ∀ i ∈ s, ‖S (γ i)‖ ^ 2 ≤ ∫ x in Set.Ioo (γ i - δ / 2) (γ i + δ / 2), G x := by
    intro i _
    have := sobolev_point (g := fun x => ‖S x‖ ^ 2) (g' := fun x => 2 * inner ℝ (S x) (S' x))
      (h := h) (fun x => (hasDerivAt_tpoly T M a x).norm_sq)
      (by fun_prop) hhc (fun x => ?_) (γ := γ i) hδ
    · rwa [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at this
    · have h1 := abs_real_inner_le_norm (S x) (S' x)
      have h2 : 0 ≤ 1 / (N : ℝ) * (N * ‖S x‖ - ‖S' x‖) ^ 2 := by positivity
      have h3 : 1 / (N : ℝ) * (N * ‖S x‖ - ‖S' x‖) ^ 2 =
          N * ‖S x‖ ^ 2 - 2 * (‖S x‖ * ‖S' x‖) + 1 / N * ‖S' x‖ ^ 2 := by
        field_simp; ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [hh]
      linarith
  have hdisj : Set.Pairwise (s : Set ι)
      (Function.onFun Disjoint fun i => Set.Ioo (γ i - δ / 2) (γ i + δ / 2)) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    have := hsep i hi j hj hij
    have : |γ i - γ j| < δ := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    linarith
  have hGi : IntegrableOn G (Set.Ioc (-1) 2) :=
    (hGc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsub : (⋃ i ∈ s, Set.Ioo (γ i - δ / 2) (γ i + δ / 2)) ⊆ Set.Ioc (-1) 2 := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    have := h01 i hi
    constructor <;> linarith [hx.1, hx.2]
  have hsum : ∑ i ∈ s, ∫ x in Set.Ioo (γ i - δ / 2) (γ i + δ / 2), G x ≤
      ∫ x in (-1 : ℝ)..2, G x := by
    rw [← integral_biUnion_finset s (fun i _ => measurableSet_Ioo) hdisj
      (fun i hi => hGi.mono_set ((Set.subset_biUnion_of_mem (u := fun i =>
        Set.Ioo (γ i - δ / 2) (γ i + δ / 2)) hi).trans hsub)),
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set hGi (Filter.Eventually.of_forall hG0) hsub.eventuallyLE
  refine (sum_le_sum hpt).trans (hsum.trans ?_)
  have hGint : ∫ x in (-1 : ℝ)..2, G x = 1 / δ * (3 * ∑ n ∈ T, ‖a n‖ ^ 2) +
      (N * (3 * ∑ n ∈ T, ‖a n‖ ^ 2) + 1 / N * (3 * ∑ n ∈ T,
        ‖(2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n‖ ^ 2)) := by
    simp only [hG, hh]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, hS, hS', integral_tpoly]
  rw [hGint]
  have hder : ∑ n ∈ T, ‖(2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n‖ ^ 2 ≤
      4 * Real.pi ^ 2 * N ^ 2 * ∑ n ∈ T, ‖a n‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn := mem_Ico.mp hn
    have h1 : (0 : ℝ) ≤ ((n - M : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n - M)
    have h2 : ((n - M : ℤ) : ℝ) ≤ N := by exact_mod_cast (by omega : n - M ≤ (N : ℤ))
    have h3 : ((n - M : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr
    have : 0 < Real.pi ^ 2 := by positivity
    rw [mul_pow, mul_pow]
    nlinarith
  have h4 : 1 / (N : ℝ) * (3 * ∑ n ∈ T, ‖(2 * Real.pi * (n - M : ℤ) : ℝ) * Complex.I * a n‖ ^ 2) ≤
      1 / (N : ℝ) * (3 * (4 * Real.pi ^ 2 * N ^ 2 * ∑ n ∈ T, ‖a n‖ ^ 2)) := by gcongr
  have h5 : 1 / (N : ℝ) * (3 * (4 * Real.pi ^ 2 * N ^ 2 * ∑ n ∈ T, ‖a n‖ ^ 2)) =
      3 * (4 * Real.pi ^ 2 * N) * ∑ n ∈ T, ‖a n‖ ^ 2 := by field_simp
  nlinarith

theorem ee_eq_one {x : ℝ} (h : ee x = 1) : ∃ k : ℤ, x = k := by
  unfold ee at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have h1 : (((2 * Real.pi * x : ℝ) : ℂ)) = ((2 * Real.pi * k : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)
    push_cast
    ring
  have h2 : 2 * Real.pi * x = 2 * Real.pi * k := by exact_mod_cast h1
  exact mul_left_cancel₀ (by positivity) h2

theorem ee_zero : ee 0 = 1 := by simpa using ee_int 0

theorem ee_nat_mul (n : ℕ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  induction n with
  | zero => simp [ee_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, ← ee_add]
    congr 1
    push_cast
    ring

/-- Orthogonality of additive characters. -/
theorem sum_ee_range {d : ℕ} (hd : 0 < d) (s : ℤ) :
    ∑ ξ ∈ range d, ee ((ξ : ℝ) / d * s) = if (d : ℤ) ∣ s then (d : ℂ) else 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hterm : ∀ ξ : ℕ, ee ((ξ : ℝ) / d * s) = ee ((s : ℝ) / d) ^ ξ := by
    intro ξ
    rw [← ee_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have : (((d : ℤ) * t : ℤ) : ℝ) / d = (t : ℤ) := by push_cast; field_simp
    rw [this, ee_int]
    simp
  · have hne : ee ((s : ℝ) / d) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := ee_eq_one h1
      rw [div_eq_iff hd'] at hk
      exact h ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
    rw [geom_sum_eq hne, ← ee_nat_mul, mul_div_cancel₀ _ hd', ee_int, sub_self, zero_div]

/-- Grouping the fractions `ξ / d` by reduced denominator. -/
theorem sum_range_eq_sum_reduced {d : ℕ} (hd : 0 < d) (G : ℝ → ℂ) :
    ∑ ξ ∈ range d, G ((ξ : ℝ) / d) =
      ∑ e ∈ d.divisors, ∑ ξ ∈ range e with ξ.Coprime e, G ((ξ : ℝ) / e) := by
  have hmaps : ∀ ξ ∈ range d, d / ξ.gcd d ∈ d.divisors := fun ξ _ =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hd.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨⟨t, rfl⟩, -⟩ := Nat.mem_divisors.mp he
  have he0 : 0 < e := Nat.pos_of_mul_pos_right hd
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left hd
  have hfib : ∀ ξ ∈ (range (e * t)).filter (fun ξ => e * t / ξ.gcd (e * t) = e),
      ∃ η, ξ = η * t ∧ η < e ∧ η.Coprime e := by
    intro ξ hξ
    rw [mem_filter, mem_range] at hξ
    have hg0 : 0 < ξ.gcd (e * t) := Nat.gcd_pos_of_pos_right _ hd
    have hg : ξ.gcd (e * t) = t := by
      have := Nat.eq_mul_of_div_eq_left (Nat.gcd_dvd_right ξ (e * t)) hξ.2
      exact (Nat.eq_of_mul_eq_mul_left he0 this).symm
    obtain ⟨η, hη⟩ : t ∣ ξ := hg ▸ Nat.gcd_dvd_left ξ (e * t)
    rw [mul_comm] at hη
    subst hη
    refine ⟨η, rfl, Nat.lt_of_mul_lt_mul_right hξ.1, ?_⟩
    rw [Nat.gcd_mul_right] at hg
    exact Nat.eq_of_mul_eq_mul_right ht0 (by rw [hg, one_mul])
  refine sum_nbij' (fun ξ => ξ / t) (fun η => η * t) ?_ ?_ ?_ ?_ ?_
  · intro ξ hξ
    obtain ⟨η, rfl, h1, h2⟩ := hfib ξ hξ
    rw [Nat.mul_div_cancel _ ht0, mem_filter, mem_range]
    exact ⟨h1, h2⟩
  · intro η hη
    rw [mem_filter, mem_range] at hη ⊢
    refine ⟨Nat.mul_lt_mul_of_pos_right hη.1 ht0, ?_⟩
    rw [Nat.gcd_mul_right, hη.2.gcd_eq_one, one_mul, Nat.mul_div_cancel _ ht0]
  · intro ξ hξ
    obtain ⟨η, rfl, -, -⟩ := hfib ξ hξ
    rw [Nat.mul_div_cancel _ ht0]
  · intro η _
    exact Nat.mul_div_cancel _ ht0
  · intro ξ hξ
    obtain ⟨η, rfl, -, -⟩ := hfib ξ hξ
    rw [Nat.mul_div_cancel _ ht0]
    congr 1
    have : (t : ℝ) ≠ 0 := by positivity
    push_cast
    exact mul_div_mul_right _ _ this

/-- `∑_{z ∈ S} e(zγ)`. -/
noncomputable def hat (S : Finset ℕ) (γ : ℝ) : ℂ := ∑ z ∈ S, ee (z * γ)

/-- A weight depending on `x mod P` costs only a sum over the characters mod `P`. -/
theorem bilinear_le {P : ℕ} (hP : 0 < P) (φ : ℕ → ℂ) (hφ : ∀ i, ‖φ i‖ ≤ 1) (β : ℝ)
    (Q : ℕ) (𝒵 𝒞 : Finset ℕ) (hQ : ∀ z ∈ 𝒵, ∀ c ∈ 𝒞, c ≤ Q * z) :
    ‖∑ p ∈ 𝒵 ×ˢ 𝒞, φ ((Q * p.1 - p.2) % P) * ee (β * (Q * p.1 - p.2 : ℕ))‖ ≤
      ∑ a ∈ range P, ‖hat 𝒵 (Q * (β + a / P))‖ * ‖hat 𝒞 (β + a / P)‖ := by
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  set φh : ℕ → ℂ := fun a => 1 / P * ∑ i ∈ range P, φ i * ee ((a : ℝ) / P * (-i : ℤ)) with hφh
  have hφh1 : ∀ a, ‖φh a‖ ≤ 1 := by
    intro a
    rw [hφh, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div,
      inv_mul_le_iff₀ (by exact_mod_cast hP), mul_one]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_)
    · rw [norm_mul, norm_ee, mul_one]; exact hφ i
    · simp
  have hexp : ∀ x : ℕ, φ (x % P) = ∑ a ∈ range P, φh a * ee ((a : ℝ) / P * x) := by
    intro x
    have h1 : ∀ a ∈ range P, φh a * ee ((a : ℝ) / P * x) =
        1 / P * ∑ i ∈ range P, φ i * ee ((a : ℝ) / P * (x - i : ℤ)) := by
      intro a _
      rw [hφh, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← ee_add]
      congr 2
      push_cast
      ring
    rw [sum_congr rfl h1, ← mul_sum, sum_comm]
    simp_rw [← mul_sum, sum_ee_range hP]
    rw [sum_eq_single (x % P)]
    · rw [if_pos]
      · field_simp
      · exact (Nat.modEq_iff_dvd.mp (Nat.mod_modEq x P))
    · intro i hi hne
      rw [if_neg, mul_zero]
      intro hdvd
      refine hne ?_
      have : i % P = x % P := Nat.modEq_iff_dvd.mpr hdvd
      rwa [Nat.mod_eq_of_lt (mem_range.mp hi)] at this
    · intro h
      exact absurd (mem_range.mpr (Nat.mod_lt _ hP)) h
  have hmain : ∑ p ∈ 𝒵 ×ˢ 𝒞, φ ((Q * p.1 - p.2) % P) * ee (β * (Q * p.1 - p.2 : ℕ)) =
      ∑ a ∈ range P, φh a * (hat 𝒵 (Q * (β + a / P)) * starRingEnd ℂ (hat 𝒞 (β + a / P))) := by
    simp_rw [hexp, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [hat, hat, map_sum, sum_mul_sum, ← sum_product', mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_product] at hp
    rw [conj_ee, mul_assoc, ← ee_add, ← ee_add, Nat.cast_sub (hQ _ hp.1 _ hp.2)]
    congr 2
    push_cast
    ring
  rw [hmain]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul (φh a), norm_mul (hat _ _), Complex.norm_conj]
  exact mul_le_of_le_one_left (by positivity) (hφh1 a)

/-- Spacing of the points `uξ/e + va/R`. -/
theorem points_sep {E R u v e e' ξ ξ' a a' : ℕ} (he0 : 0 < e) (he0' : 0 < e') (hR : 0 < R)
    (he : e ≤ 2 * E) (he' : e' ≤ 2 * E) (heR : e.Coprime R) (heR' : e'.Coprime R)
    (hu : u.Coprime e) (hu' : u.Coprime e') (hv : v.Coprime R) (hξ : ξ < e) (hξ' : ξ' < e')
    (hξe : ξ.Coprime e) (hξe' : ξ'.Coprime e') (ha : a < R) (ha' : a' < R)
    (hne : ¬ (e = e' ∧ ξ = ξ' ∧ a = a')) (k : ℤ) :
    1 / (4 * (E : ℝ) ^ 2 * R) ≤
      |((u : ℝ) * ξ / e + (v : ℝ) * a / R) - ((u : ℝ) * ξ' / e' + (v : ℝ) * a' / R) - k| := by
  set num : ℤ := u * ξ * e' * R + v * a * e * e' - u * ξ' * e * R - v * a' * e * e' - k * e * e' * R
    with hnum
  have hnum0 : num ≠ 0 := by
    intro h0
    have key : ∀ {e e' ξ : ℕ}, e.Coprime R → u.Coprime e → ξ.Coprime e →
        (e : ℤ) ∣ u * ξ * e' * R → e ∣ e' := by
      intro e e' ξ h1 h2 h3 h4
      have h5 : e ∣ (u * ξ * R) * e' := by
        have : (e : ℤ) ∣ ((u * ξ * R * e' : ℕ) : ℤ) := by
          push_cast; convert h4 using 1; ring
        exact_mod_cast this
      exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right h2.symm h3.symm) h1).dvd_of_dvd_mul_left h5
    have h1 : e ∣ e' := key heR hu hξe ⟨u * ξ' * R + v * a' * e' + k * e' * R - v * a * e', by
      linear_combination h0⟩
    have h2 : e' ∣ e := key heR' hu' hξe' ⟨u * ξ * R + v * a * e - v * a' * e - k * e * R, by
      linear_combination -h0⟩
    obtain rfl := Nat.dvd_antisymm h1 h2
    have he0z : (e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    have h3 : (u : ℤ) * R * (ξ - ξ') = e * (k * R - v * (a - a')) := by
      refine mul_left_cancel₀ he0z ?_
      linear_combination h0
    have h4 : (e : ℤ) ∣ ξ - ξ' := by
      refine IsCoprime.dvd_of_dvd_mul_left (x := (e : ℤ)) (y := (u : ℤ) * R) ?_ ⟨_, h3⟩
      exact IsCoprime.mul_right (Nat.isCoprime_iff_coprime.mpr hu.symm)
        (Nat.isCoprime_iff_coprime.mpr heR)
    have h5 : ξ' = ξ := by
      have := Nat.modEq_iff_dvd.mpr h4
      exact Nat.ModEq.eq_of_lt_of_lt this hξ' hξ
    subst h5
    have h6 : (v : ℤ) * (a - a') = R * k := by
      rw [sub_self, mul_zero] at h3
      have := (mul_eq_zero.mp h3.symm).resolve_left he0z
      linear_combination -this
    have h7 : (R : ℤ) ∣ a - a' :=
      IsCoprime.dvd_of_dvd_mul_left (x := (R : ℤ)) (y := (v : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hv.symm) ⟨_, h6⟩
    have h8 : a' = a := Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.mpr h7) ha' ha
    exact hne ⟨rfl, rfl, h8.symm⟩
  have hepos : (0 : ℝ) < e := by exact_mod_cast he0
  have hepos' : (0 : ℝ) < e' := by exact_mod_cast he0'
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have heq : ((u : ℝ) * ξ / e + (v : ℝ) * a / R) - ((u : ℝ) * ξ' / e' + (v : ℝ) * a' / R) - k =
      (num : ℝ) / (e * e' * R) := by
    rw [hnum]
    push_cast
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < e * e' * R)]
  have hone : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast Int.one_le_abs hnum0
  have hle : (e : ℝ) * e' * R ≤ 4 * (E : ℝ) ^ 2 * R := by
    have h1 : (e : ℝ) ≤ 2 * E := by exact_mod_cast he
    have h2 : (e' : ℝ) ≤ 2 * E := by exact_mod_cast he'
    refine mul_le_mul_of_nonneg_right ?_ hRpos.le
    nlinarith
  exact div_le_div₀ (abs_nonneg _) hone (by positivity) hle

/-- The index set of reduced fractions with denominator in `(E, 2E]`, coprime to `6P`. -/
def fracs (E P : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Ioc E (2 * E)).filter fun e => e.Coprime (6 * P)).sigma fun e =>
    (range e).filter fun ξ => ξ.Coprime e

/-- The large sieve for the points `uξ/e + va/R`, `R ∣ P`. -/
theorem sieve_sum {C1 : ℝ} (hT1 : ∀ (ι : Type) (s : Finset ι) (γ : ι → ℝ) (δ : ℝ), 0 < δ →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, δ ≤ |γ i - γ j - k|) →
    ∀ (M : ℤ) (N : ℕ) (a : ℤ → ℂ),
    ∑ i ∈ s, ‖∑ n ∈ Ico M (M + N), a n * ee (n * γ i)‖ ^ 2 ≤
      C1 * (N + 1 / δ) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2)
    {E P R u v : ℕ} (hE : 1 ≤ E) (hR : 0 < R) (hRP : R ∣ P) (hv : v.Coprime R)
    (hu : ∀ e, e.Coprime (6 * P) → u.Coprime e) (S : Finset ℕ) (L : ℕ) (hS : ∀ z ∈ S, z < L) :
    ∑ i ∈ fracs E P, ∑ a ∈ range R, ‖hat S ((u : ℝ) * i.2 / i.1 + (v : ℝ) * a / R)‖ ^ 2 ≤
      C1 * (L + 4 * (E : ℝ) ^ 2 * R) * S.card := by
  classical
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h := hT1 ((Σ _ : ℕ, ℕ) × ℕ) (fracs E P ×ˢ range R)
    (fun p => (u : ℝ) * p.1.2 / p.1.1 + (v : ℝ) * p.2 / R) (1 / (4 * (E : ℝ) ^ 2 * R))
    (by positivity) ?_ 0 L (fun n => if n.toNat ∈ S then 1 else 0)
  · have hconv : ∀ γ : ℝ, ∑ n ∈ Ico (0 : ℤ) (0 + L),
        (if n.toNat ∈ S then (1 : ℂ) else 0) * ee (n * γ) = hat S γ := by
      intro γ
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← sum_filter, hat]
      refine sum_nbij' (fun n => n.toNat) (fun z => (z : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro n hn; exact (mem_filter.mp hn).2
      · intro z hz
        have := hS z hz
        rw [mem_filter, mem_Ico]
        refine ⟨by omega, by simpa using hz⟩
      · intro n hn
        have := (mem_Ico.mp (mem_filter.mp hn).1).1
        exact Int.toNat_of_nonneg this
      · intro z _; simp
      · intro n hn
        have := (mem_Ico.mp (mem_filter.mp hn).1).1
        have h2 : ((n.toNat : ℤ) : ℝ) = n := by rw [Int.toNat_of_nonneg this]
        rw [← h2]
        norm_cast
    have hcard : ∑ n ∈ Ico (0 : ℤ) (0 + L), ‖(if n.toNat ∈ S then (1 : ℂ) else 0)‖ ^ 2 =
        S.card := by
      have h1 : ∀ n : ℤ, ‖(if n.toNat ∈ S then (1 : ℂ) else 0)‖ ^ 2 =
          if n.toNat ∈ S then (1 : ℝ) else 0 := fun n => by split_ifs <;> simp
      have h2 := hconv 0
      simp only [mul_zero, ee_zero, mul_one, hat, sum_const, nsmul_eq_mul] at h2
      have h3 : ((∑ n ∈ Ico (0 : ℤ) (0 + L), (if n.toNat ∈ S then (1 : ℝ) else 0) : ℝ) : ℂ) =
          ((S.card : ℝ) : ℂ) := by
        push_cast
        rw [← h2]
        refine sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
      rw [sum_congr rfl fun n _ => h1 n]
      exact_mod_cast h3
    simp_rw [hconv] at h
    rw [hcard, one_div_one_div, sum_product] at h
    exact h
  · rintro ⟨⟨e, ξ⟩, a⟩ hp ⟨⟨e', ξ'⟩, a'⟩ hp' hne k
    simp only [fracs, mem_product, mem_sigma, mem_filter, mem_Ioc, mem_range] at hp hp'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩ := hp
    obtain ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4', h5'⟩, h6'⟩ := hp'
    have hc : ∀ {e : ℕ}, e.Coprime (6 * P) → e.Coprime R := fun h =>
      h.coprime_dvd_right (hRP.mul_left 6)
    refine points_sep (by omega) (by omega) hR h2 h2' (hc h3) (hc h3') (hu _ h3) (hu _ h3') hv h4 h4'
      h5 h5' h6 h6' ?_ k
    rintro ⟨rfl, rfl, rfl⟩
    exact hne rfl

theorem sum_range_periodic (g : ℕ → ℝ) (R : ℕ) (hg : ∀ m x, g (m * R + x) = g x) (m : ℕ) :
    ∑ a ∈ range (m * R), g a = m * ∑ a ∈ range R, g a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_congr rfl fun x _ => hg m x]
    push_cast
    ring

theorem coprime_q {m : ℕ} (h6 : m.Coprime 6) (h35 : m.Coprime 35) : m.Coprime Inp.q := by
  have h2 : m.Coprime 2 := h6.coprime_dvd_right (by norm_num)
  have h3 : m.Coprime 3 := h6.coprime_dvd_right (by norm_num)
  have h5 : m.Coprime 5 := h35.coprime_dvd_right (by norm_num)
  have h7 : m.Coprime 7 := h35.coprime_dvd_right (by norm_num)
  unfold Inp.q
  exact ((h2.pow_right _).mul_right (h3.pow_right _)).mul_right (h5.pow_right _) |>.mul_right (h7.pow_right _)

theorem coprime_84 {m : ℕ} (k : ℕ) (h6 : m.Coprime 6) (h35 : m.Coprime 35) :
    m.Coprime (84 * 6 ^ k) := by
  have h3 : m.Coprime 3 := h6.coprime_dvd_right (by norm_num)
  have h7 : m.Coprime 7 := h35.coprime_dvd_right (by norm_num)
  have h2 : m.Coprime 2 := h6.coprime_dvd_right (by norm_num)
  have h84 : m.Coprime (2 * 2 * 3 * 7) := ((h2.mul_right h2).mul_right h3).mul_right h7
  exact (by simpa using h84 : m.Coprime 84).mul_right (h6.pow_right _)

/-- `e(ξ s(x) / e)` splits into an additive character of `x` and a function of `x mod P`. -/
theorem ee_sfun {P k : ℕ} {o : ℕ → ℕ} (ho : ∀ i, o i < 6 ^ k) (e ξ : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    ee ((ξ : ℝ) / e * sfun P k o x) =
      ee (-((ξ : ℝ) / e * (84 * o (x % P) + 1))) * ee (((84 * 6 ^ k : ℕ) : ℝ) * ξ / e * x) := by
  have h1 := ho (x % P)
  have h2 : 6 ^ k * 1 ≤ 6 ^ k * x := Nat.mul_le_mul_left _ hx
  have h3 : ((sfun P k o x : ℕ) : ℝ) = 84 * (6 ^ k * x - o (x % P)) - 1 := by
    unfold sfun
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← ee_add, h3]
  congr 1
  push_cast
  ring

end LS

open LS

/-- **T1**, large sieve. `γ` is `δ`-separated mod 1. -/
theorem T1_large_sieve : ∃ C > 0, ∀ (ι : Type) (s : Finset ι) (γ : ι → ℝ) (δ : ℝ), 0 < δ →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, δ ≤ |γ i - γ j - k|) →
    ∀ (M : ℤ) (N : ℕ) (a : ℤ → ℂ),
    ∑ i ∈ s, ‖∑ n ∈ Ico M (M + N), a n * ee (n * γ i)‖ ^ 2 ≤
      C * (N + 1 / δ) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  refine ⟨3 * (2 + 4 * Real.pi ^ 2), by positivity, fun ι s γ δ hδ hsep M N a => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hfr : ∀ i, ‖∑ n ∈ Ico M (M + N), a n * ee (n * γ i)‖ =
      ‖tpoly (Ico M (M + N)) M a (Int.fract (γ i))‖ := by
    intro i
    have : ∑ n ∈ Ico M (M + N), a n * ee (n * γ i) =
        ee (M * γ i) * tpoly (Ico M (M + N)) M a (Int.fract (γ i)) := by
      rw [tpoly, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      have h : (n : ℝ) * γ i = M * γ i + (((n - M : ℤ) : ℝ) * Int.fract (γ i) +
          ((n - M) * ⌊γ i⌋ : ℤ)) := by
        simp only [Int.fract]; push_cast; ring
      rw [h, ee_add, ee_add_int]
      ring
    rw [this, norm_mul, norm_ee, one_mul]
  rw [sum_congr rfl fun i _ => by rw [hfr i]]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcore := large_sieve_core s (fun i => Int.fract (γ i)) (δ := min δ 1)
    (lt_min hδ one_pos) (min_le_right _ _)
    (fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun i hi j hj hij => ?_) M N hN a
  · refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    have h1 : 1 / min δ 1 ≤ 1 / δ + N := by
      rcases min_choice δ 1 with h | h <;> rw [h]
      · linarith
      · have : 0 < 1 / δ := by positivity
        linarith
    have h2 : 0 < Real.pi ^ 2 := by positivity
    have h3 : 0 < 1 / δ := by positivity
    nlinarith [mul_pos h2 h3]
  · refine (min_le_left _ _).trans ?_
    have h := hsep i hi j hj hij (⌊γ i⌋ - ⌊γ j⌋)
    have h' : Int.fract (γ i) - Int.fract (γ j) =
        γ i - γ j - ((⌊γ i⌋ - ⌊γ j⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    change δ ≤ |Int.fract (γ i) - Int.fract (γ j)|
    rwa [h']

/-- **Lemma 8**, bilinear large sieve, with the characters hidden: `w e` is `∑*_ξ W(ξ/e)`, and
`N_d = (|𝒵||𝒞| + ∑_{e ∣ d, e > 1} w e) / d`. (`w` is determined by Möbius inversion.) -/
theorem L8 : ∃ C > 0, ∀ (P : ℕ), Squarefree P → P.Coprime 6 → 35 ∣ P →
    ∀ (k : ℕ) (o : ℕ → ℕ), (∀ i, o i < 6 ^ k) → ∀ n ≥ 1, ∀ (α κ Z : ℝ) (𝒵 𝒞 : Finset ℕ),
    0 < α → 0 < κ → 1 ≤ Z →
    (∀ z ∈ 𝒵, 1 ≤ z ∧ (z : ℝ) ≤ Z) → α * Z / 2 ≤ 𝒵.card →
    (∀ c ∈ 𝒞, 0 < c ∧ c < Inp.q ^ n) → κ * (Inp.q ^ n : ℕ) ≤ 𝒞.card →
    ∃ w : ℕ → ℝ,
      (∀ d ≥ 1, d.Coprime (6 * P) →
        (((𝒵 ×ˢ 𝒞).filter fun p => d ∣ sfun P k o (Inp.q ^ n * p.1 - p.2)).card : ℝ) =
          (𝒵.card * 𝒞.card + ∑ e ∈ d.divisors.erase 1, w e) / d) ∧
      ∀ E : ℕ, 1 ≤ E → 4 * (E : ℝ) ^ 2 * P ≤ (Inp.q ^ n : ℕ) → 4 * (E : ℝ) ^ 2 * P ≤ Z →
        ∑ e ∈ Ioc E (2 * E) with e.Coprime (6 * P), |w e| ≤
          Real.sqrt (C / (α * κ)) * (𝒵.card * 𝒞.card) := by
  obtain ⟨C1, hC1, hT1⟩ := T1_large_sieve
  refine ⟨420 * C1 ^ 2, by positivity, ?_⟩
  intro P hsq hP6 h35 k o ho n hn α κ Z 𝒵 𝒞 hα hκ hZ h𝒵 h𝒵c h𝒞 h𝒞c
  set Q := Inp.q ^ n with hQdef
  have hP0 : 0 < P := hsq.ne_zero.bot_lt
  have hx : ∀ z ∈ 𝒵, ∀ c ∈ 𝒞, 1 ≤ Q * z - c ∧ c ≤ Q * z := by
    intro z hz c hc
    have h1 := (h𝒞 c hc).2
    have h2 : Q * 1 ≤ Q * z := Nat.mul_le_mul_left _ (h𝒵 z hz).1
    omega
  set S : ℕ × ℕ → ℕ := fun p => sfun P k o (Q * p.1 - p.2) with hS
  set W : ℕ → ℕ → ℂ := fun e ξ => ∑ p ∈ 𝒵 ×ˢ 𝒞, ee ((ξ : ℝ) / e * S p) with hW
  set wc : ℕ → ℂ := fun e => ∑ ξ ∈ range e with ξ.Coprime e, W e ξ with hwc
  refine ⟨fun e => (wc e).re, ?_, ?_⟩
  · intro d hd _
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h1 : ((((𝒵 ×ˢ 𝒞).filter fun p => d ∣ S p).card : ℂ)) * d = ∑ e ∈ d.divisors, wc e := by
      have h2 : ∀ p : ℕ × ℕ, (if d ∣ S p then (d : ℂ) else 0) =
          ∑ e ∈ d.divisors, ∑ ξ ∈ range e with ξ.Coprime e, ee ((ξ : ℝ) / e * S p) := by
        intro p
        have := sum_ee_range (d := d) hd (S p : ℤ)
        simp only [Int.natCast_dvd_natCast] at this
        rw [← this]
        exact sum_range_eq_sum_reduced hd fun y => ee (y * ((S p : ℤ) : ℝ))
      rw [card_filter, Nat.cast_sum, sum_mul]
      have h3 : ∀ p ∈ 𝒵 ×ˢ 𝒞, ((if d ∣ S p then 1 else 0 : ℕ) : ℂ) * d =
          if d ∣ S p then (d : ℂ) else 0 := fun p _ => by split_ifs <;> simp
      rw [sum_congr rfl h3]
      simp_rw [h2]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]
    have h4 : wc 1 = (𝒵.card * 𝒞.card : ℂ) := by
      simp [hwc, hW, ee_zero]
    rw [← add_sum_erase _ _ (Nat.one_mem_divisors.mpr (by omega)), h4] at h1
    rw [eq_div_iff hd0]
    have h5 := congrArg Complex.re h1
    simpa using h5
  · intro E hE hEQ hEZ
    obtain ⟨P', rfl⟩ := h35
    have hP'0 : 0 < P' := Nat.pos_of_mul_pos_left hP0
    have hP'6 : P'.Coprime 6 := hP6.coprime_dvd_left (Dvd.intro_left _ rfl)
    have hP'35 : P'.Coprime 35 := ((Nat.squarefree_mul_iff.mp hsq).1).symm
    obtain ⟨Q', hQ'⟩ : 35 ∣ Q :=
      (show 35 ∣ Inp.q by decide +kernel).trans (dvd_pow_self _ (by omega))
    have hvZ : Q'.Coprime P' :=
      (((coprime_q hP'6 hP'35).pow_right n).coprime_dvd_right (Dvd.intro_left _ hQ'.symm)).symm
    have hcop : ∀ e : ℕ, e.Coprime (6 * (35 * P')) → e.Coprime 6 ∧ e.Coprime 35 := fun e he =>
      ⟨he.coprime_dvd_right (Dvd.intro _ rfl),
        he.coprime_dvd_right ⟨6 * P', by ring⟩⟩
    set u := 84 * 6 ^ k with hu
    have huC : ∀ e : ℕ, e.Coprime (6 * (35 * P')) → u.Coprime e := fun e he =>
      (coprime_84 k (hcop e he).1 (hcop e he).2).symm
    have huZ : ∀ e : ℕ, e.Coprime (6 * (35 * P')) → (Q * u).Coprime e := fun e he =>
      (((coprime_q (hcop e he).1 (hcop e he).2).pow_right n).mul_right
        (coprime_84 k (hcop e he).1 (hcop e he).2)).symm
    have hQ0 : 0 < Q := pow_pos (by decide) n
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
    have hP'R : (0 : ℝ) < P' := by exact_mod_cast hP'0
    set γ : (Σ _ : ℕ, ℕ) → ℕ → ℝ := fun i a => (u : ℝ) * i.2 / i.1 + a / (35 * P' : ℕ) with hγ
    -- pointwise bound
    have hpt : ∀ e ξ : ℕ, ‖W e ξ‖ ≤ ∑ a ∈ range (35 * P'),
        ‖hat 𝒵 (Q * γ ⟨e, ξ⟩ a)‖ * ‖hat 𝒞 (γ ⟨e, ξ⟩ a)‖ := by
      intro e ξ
      have h := bilinear_le hP0
        (fun i => ee (-((ξ : ℝ) / e * (84 * o i + 1)))) (fun i => (norm_ee _).le)
        ((u : ℝ) * ξ / e) Q 𝒵 𝒞 (fun z hz c hc => (hx z hz c hc).2)
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [mem_product] at hp
      exact ee_sfun ho e ξ (hx _ hp.1 _ hp.2).1
    -- the sum over `𝒞`
    have hsumC : ∑ i ∈ fracs E (35 * P'), ∑ a ∈ range (35 * P'), ‖hat 𝒞 (γ i a)‖ ^ 2 ≤
        C1 * (2 * Q) * 𝒞.card := by
      have h := sieve_sum hT1 (v := 1) hE hP0 dvd_rfl (Nat.coprime_one_left _) huC 𝒞 Q
        (fun c hc => (h𝒞 c hc).2)
      simp only [Nat.cast_one, one_mul] at h
      refine h.trans ?_
      gcongr
      linarith
    -- the sum over `𝒵`
    have hsumZ : ∑ i ∈ fracs E (35 * P'), ∑ a ∈ range (35 * P'), ‖hat 𝒵 (Q * γ i a)‖ ^ 2 ≤
        35 * (C1 * (3 * Z) * 𝒵.card) := by
      have h := sieve_sum hT1 (P := 35 * P') (v := Q') hE hP'0 (Dvd.intro_left _ rfl) hvZ huZ 𝒵
        (⌊Z⌋₊ + 1) (fun z hz => Nat.lt_succ_of_le (Nat.le_floor (h𝒵 z hz).2))
      have hfold : ∀ i : (Σ _ : ℕ, ℕ), ∑ a ∈ range (35 * P'), ‖hat 𝒵 (Q * γ i a)‖ ^ 2 =
          35 * ∑ a ∈ range P',
            ‖hat 𝒵 (((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * a / P')‖ ^ 2 := by
        intro i
        have hpt' : ∀ a : ℕ, Q * γ i a =
            ((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * a / P' := by
          intro a
          have hQ'' : (Q : ℝ) = 35 * Q' := by exact_mod_cast hQ'
          simp only [hγ]
          rw [mul_add]
          congr 1
          · push_cast; ring
          · rw [hQ'']; push_cast; field_simp
        simp_rw [hpt']
        have := sum_range_periodic (fun a : ℕ =>
          ‖hat 𝒵 (((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * a / P')‖ ^ 2) P' ?_ 35
        · simpa using this
        · intro m x
          congr 2
          refine sum_congr rfl fun z _ => ?_
          rw [← ee_add_int _ (z * Q' * m : ℤ)]
          rw [← ee_add_int (z * (((Q * u : ℕ) : ℝ) * i.2 / i.1 + (Q' : ℝ) * x / P'))
            (z * Q' * m * 2 : ℤ)]
          congr 1
          push_cast
          field_simp
          ring
      simp_rw [hfold]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num)
      have hfl : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le (by linarith)
      have : 4 * (E : ℝ) ^ 2 * P' ≤ Z := by
        refine le_trans ?_ hEZ
        push_cast
        have : 0 ≤ 4 * (E : ℝ) ^ 2 * P' := by positivity
        linarith
      gcongr
      push_cast
      linarith
    -- conclusion
    have hstep : ∑ e ∈ Ioc E (2 * E) with e.Coprime (6 * (35 * P')), |(wc e).re| ≤
        ∑ i ∈ fracs E (35 * P'), ∑ a ∈ range (35 * P'),
          ‖hat 𝒵 (Q * γ i a)‖ * ‖hat 𝒞 (γ i a)‖ := by
      rw [fracs, sum_sigma]
      refine sum_le_sum fun e _ => (Complex.abs_re_le_norm _).trans ?_
      refine (norm_sum_le _ _).trans (sum_le_sum fun ξ _ => hpt e ξ)
    refine hstep.trans ?_
    rw [← sum_product'] at hsumC hsumZ ⊢
    have hCS := sum_mul_sq_le_sq_mul_sq (fracs E (35 * P') ×ˢ range (35 * P'))
      (fun p => ‖hat 𝒵 (Q * γ p.1 p.2)‖) (fun p => ‖hat 𝒞 (γ p.1 p.2)‖)
    have hprod := mul_le_mul hsumZ hsumC (sum_nonneg fun _ _ => by positivity)
      (by positivity : 0 ≤ 35 * (C1 * (3 * Z) * (𝒵.card : ℝ)))
    have hfin : 35 * (C1 * (3 * Z) * (𝒵.card : ℝ)) * (C1 * (2 * Q) * 𝒞.card) ≤
        420 * C1 ^ 2 / (α * κ) * (𝒵.card * 𝒞.card : ℝ) ^ 2 := by
      have h1 : Z ≤ 2 * 𝒵.card / α := by rw [le_div_iff₀ hα]; linarith
      have h2 : (Q : ℝ) ≤ 𝒞.card / κ := by rw [le_div_iff₀ hκ]; linarith
      calc 35 * (C1 * (3 * Z) * (𝒵.card : ℝ)) * (C1 * (2 * Q) * 𝒞.card)
          ≤ 35 * (C1 * (3 * (2 * 𝒵.card / α)) * (𝒵.card : ℝ)) *
            (C1 * (2 * (𝒞.card / κ)) * 𝒞.card) := by gcongr
        _ = _ := by field_simp; ring
    have hsq' := (hCS.trans hprod).trans hfin
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 𝒵.card * 𝒞.card),
      ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq'

namespace L9Aux

/-- Lower bound for the Mertens product, from the upper bound `hT` on the product of inverses. -/
theorem V_lower {C : ℝ} (hC : 0 < C) {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hT : ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log v / Real.log u) :
    Real.log u / (C * Real.log v) ≤ ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) := by
  have hpos : ∀ p ∈ primesIoc u v, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hP : 0 < ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) := Finset.prod_pos hpos
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := lt_of_lt_of_le hlu (Real.log_le_log (by linarith) huv)
  have hCv : 0 < C * Real.log v := mul_pos hC hlv
  rw [Finset.prod_inv_distrib] at hT
  have h1 : 1 ≤ (∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))) * (C * Real.log v / Real.log u) := by
    have := mul_le_mul_of_nonneg_left hT hP.le
    rwa [mul_inv_cancel₀ hP.ne'] at this
  have hx : 0 < C * Real.log v / Real.log u := div_pos hCv hlu
  calc Real.log u / (C * Real.log v) = 1 / (C * Real.log v / Real.log u) := by
        field_simp
    _ ≤ (∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))) * (C * Real.log v / Real.log u) /
          (C * Real.log v / Real.log u) := by gcongr
    _ = ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) := by field_simp

/-- `C ^ ω(e) ≤ e ^ (1/4)` when every prime factor of `e` is at least `C ^ 4`. -/
theorem pow_card_primeFactors_le {C : ℝ} (hC : 0 ≤ C) {e : ℕ} (he : e ≠ 0)
    (hp : ∀ p ∈ e.primeFactors, C ^ 4 ≤ (p : ℝ)) :
    C ^ e.primeFactors.card ≤ (e : ℝ) ^ (1 / 4 : ℝ) := by
  rw [← Finset.prod_const]
  have h2 : ∏ _p ∈ e.primeFactors, C ≤ ∏ p ∈ e.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) := by
    apply Finset.prod_le_prod (fun _ _ => hC)
    intro p hpm
    calc C = (C ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
          norm_num
      _ ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg hC 4) (hp p hpm) (by norm_num)
  have h3 : ∏ p ∈ e.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) =
      (∏ p ∈ e.primeFactors, (p : ℝ)) ^ (1 / 4 : ℝ) :=
    (Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p) _)
  have h4 : ∏ p ∈ e.primeFactors, (p : ℝ) ≤ (e : ℝ) := by
    have : (∏ p ∈ e.primeFactors, p) ≤ e :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero he) (Nat.prod_primeFactors_dvd e)
    rw [← Nat.cast_prod]
    exact_mod_cast this
  have h5 : (∏ p ∈ e.primeFactors, (p : ℝ)) ^ (1 / 4 : ℝ) ≤ (e : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) h4 (by norm_num)
  rw [h3] at h2
  exact h2.trans h5

/-- Dyadic summation. Weight `e ^ (-3/4)` on `e ∈ T`, where `T ⊆ (K0, Y]`. Each dyadic fiber
`{e | ⌊log₂ (e-1)⌋ = j}` (that is `2^j < e ≤ 2^(j+1)`) carries mass at most `B` in `v`, as long as
`2^j < Y`. The total is `B` times a geometric constant times `(K0/2)^(-3/4)`. -/
theorem dyadic_bound {v : ℕ → ℝ} (hv : ∀ e, 0 ≤ v e) {K0 : ℕ} (hK0 : 1 ≤ K0) {Y B : ℝ}
    (hB0 : 0 ≤ B) (T : Finset ℕ) (hT : ∀ e ∈ T, K0 < e ∧ (e : ℝ) ≤ Y)
    (hB : ∀ j : ℕ, (2 : ℝ) ^ j < Y → ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), v e ≤ B) :
    ∑ e ∈ T, v e * (e : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      B * ((1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ))) := by
  set s : ℝ := -(3 / 4 : ℝ) with hs
  set r : ℝ := (2 : ℝ) ^ s with hr
  set L : ℕ → ℕ := fun e => Nat.log 2 (e - 1) with hL
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ s = r ^ j := by
    intro j
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  -- every `e ∈ T` lies strictly above its fiber's `2^j`
  have hgt : ∀ e ∈ T, (2 : ℝ) ^ (L e) < e := by
    intro e he
    have hK := (hT e he).1
    have h1 : 2 ^ (L e) ≤ e - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ (L e) < e := by omega
    exact_mod_cast h2
  have hsup : ∀ e ∈ T, K0 ≤ e - 1 ∧ e - 1 < 2 ^ ((L e) + 1) := by
    intro e he
    have hK := (hT e he).1
    refine ⟨by omega, ?_⟩
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (e - 1)
    exact this
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := T.image L)
    (fun e he => Finset.mem_image_of_mem L he)]
  -- each fiber
  have hfiber : ∀ j ∈ T.image L, ∑ e ∈ T.filter (fun e => L e = j), v e * (e : ℝ) ^ s ≤
      B * r ^ j := by
    intro j hj
    obtain ⟨e0, he0, hLe0⟩ := Finset.mem_image.mp hj
    have hYj : (2 : ℝ) ^ j < Y := by
      have h1 := hgt e0 he0
      rw [hLe0] at h1
      exact h1.trans_le (hT e0 he0).2
    calc ∑ e ∈ T.filter (fun e => L e = j), v e * (e : ℝ) ^ s
        ≤ ∑ e ∈ T.filter (fun e => L e = j), v e * r ^ j := by
          refine Finset.sum_le_sum fun e he => ?_
          have hle := Finset.mem_filter.mp he
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hjle : (2 : ℝ) ^ j ≤ e := by
            have := hgt e hle.1
            rw [hle.2] at this
            exact this.le
          rw [← hpow]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hpos hjle (by norm_num [hs])) (hv e)
      _ = (∑ e ∈ T.filter (fun e => L e = j), v e) * r ^ j := by rw [Finset.sum_mul]
      _ ≤ B * r ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact hB j hYj
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  -- the fibers live in `[j0, N)`, `j0 = ⌊log₂ K0⌋`
  set j0 := Nat.log 2 K0 with hj0
  set N := (T.image L).sup id + 1 with hN
  have hsub : T.image L ⊆ Finset.Ico j0 N := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · have h1 := (hsup e he).2
      have hK0 : K0 < 2 ^ (L e + 1) := by have := (hsup e he).1; omega
      have := Nat.log_lt_of_lt_pow (by omega : K0 ≠ 0) hK0
      omega
    · have := Finset.le_sup (f := id) (Finset.mem_image_of_mem L he)
      simp only [id] at this
      omega
  have hK0lt : K0 < 2 ^ (j0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) K0
  have hK0R : (K0 : ℝ) < 2 ^ (j0 + 1) := by exact_mod_cast hK0lt
  have hhalf : (K0 : ℝ) / 2 ≤ (2 : ℝ) ^ j0 := by rw [pow_succ] at hK0R; linarith
  have hK0pos : (0 : ℝ) < (K0 : ℝ) / 2 := by
    have : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
    linarith
  have hrj : r ^ j0 ≤ ((K0 : ℝ) / 2) ^ s := by
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos hK0pos hhalf (by norm_num [hs])
  calc ∑ j ∈ T.image L, r ^ j ≤ ∑ j ∈ Finset.Ico j0 N, r ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ r ^ j0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
    _ = (1 - r)⁻¹ * r ^ j0 := by rw [div_eq_inv_mul]
    _ ≤ (1 - r)⁻¹ * ((K0 : ℝ) / 2) ^ s :=
        mul_le_mul_of_nonneg_left hrj (inv_nonneg.2 (by linarith))

/-- Sieve counting: the weighted sum `∑_{d ∣ P} lm d · #{p | d ∣ S p}` is at most the number of pairs
whose value is coprime to `P`, provided the Brun-Hooley weights satisfy `∑_{d ∣ (S p, P)} lm d ≤ [(S p, P) = 1]`. -/
theorem sieve_count (pairs : Finset (ℕ × ℕ)) (S : ℕ × ℕ → ℕ) (P : ℕ) (lm : ℕ → ℝ)
    (hlm : ∀ p ∈ pairs, ∑ d ∈ P.divisors with d ∣ S p, lm d ≤ if (S p).Coprime P then 1 else 0) :
    ∑ d ∈ P.divisors, lm d * ((pairs.filter fun p => d ∣ S p).card : ℝ) ≤
      ((pairs.filter fun p => (S p).Coprime P).card : ℝ) := by
  classical
  have hL : ∑ d ∈ P.divisors, lm d * ((pairs.filter fun p => d ∣ S p).card : ℝ) =
      ∑ p ∈ pairs, ∑ d ∈ P.divisors with d ∣ S p, lm d := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hR : ((pairs.filter fun p => (S p).Coprime P).card : ℝ) =
      ∑ p ∈ pairs, if (S p).Coprime P then 1 else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hL, hR]
  exact Finset.sum_le_sum hlm

/-- Expanding `∑_d lm d · N_d` when `N_d = (M + ∑_{e ∣ d, e > 1} w e) / d` for every `d ∣ P`:
the main term `M ∑ lm d / d` and the error `∑_{e > 1} w e ∑_{e ∣ d} lm d / d`. -/
theorem sieve_expand (P : ℕ) (lm w : ℕ → ℝ) (M : ℝ) (N : ℕ → ℝ)
    (hN : ∀ d ∈ P.divisors, N d = (M + ∑ e ∈ d.divisors.erase 1, w e) / d) :
    ∑ d ∈ P.divisors, lm d * N d = M * ∑ d ∈ P.divisors, lm d / d +
      ∑ e ∈ P.divisors.erase 1, w e * ∑ d ∈ P.divisors with e ∣ d, lm d / d := by
  classical
  rw [Finset.sum_congr rfl fun d hd => by rw [hN d hd]]
  have h1 : ∀ d ∈ P.divisors, lm d * ((M + ∑ e ∈ d.divisors.erase 1, w e) / d) =
      M * (lm d / d) + ∑ e ∈ d.divisors.erase 1, (lm d / d) * w e := by
    intro d _
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm' (t' := P.divisors.erase 1) (s' := fun e => P.divisors.filter fun d => e ∣ d)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul, mul_comm]
  · intro d e
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, ne_eq]
    have hdvd : ∀ x y : ℕ, y ∣ x → x ∣ P → y ∣ P := fun _ _ h1 h2 => h1.trans h2
    have hne : ∀ x : ℕ, x ∣ P → P ≠ 0 → x ≠ 0 := fun _ h1 h2 => by
      rintro rfl
      exact h2 (zero_dvd_iff.mp h1)
    constructor <;> intro h <;> aesop

/-- Choice of `K0`: large, above `KT`, `7` and `B`, with `m · (K0/2)^(-3/4) ≤ t`. -/
theorem exists_K0 (KT : ℕ) {m t B : ℝ} (hm : 0 < m) (ht : 0 < t) :
    ∃ K0 : ℕ, KT ≤ K0 ∧ 7 ≤ K0 ∧ B ≤ K0 ∧ m * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ)) ≤ t := by
  have hT : Filter.Tendsto (fun K : ℕ => ((K : ℝ) / 2) ^ (-(3 / 4 : ℝ))) Filter.atTop
      (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h1 : ∀ᶠ K : ℕ in Filter.atTop, ((K : ℝ) / 2) ^ (-(3 / 4 : ℝ)) < t / m :=
    (tendsto_order.1 hT).2 _ (div_pos ht hm)
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h1
  refine ⟨K1 + KT + 7 + ⌈B⌉₊, by omega, by omega, ?_, ?_⟩
  · have hB : B ≤ ⌈B⌉₊ := Nat.le_ceil B
    have hc : ⌈B⌉₊ ≤ K1 + KT + 7 + ⌈B⌉₊ := by omega
    have hc' : (⌈B⌉₊ : ℝ) ≤ ((K1 + KT + 7 + ⌈B⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
    linarith
  · have h := hK1 (K1 + KT + 7 + ⌈B⌉₊) (by omega)
    have h' := (lt_div_iff₀ hm).1 h
    rw [mul_comm]
    exact h'.le

/-- Eventually in `X`, the size conditions of `L9` hold. With `t = X^(1/3)` and `z = X^(1/100)`. -/
theorem eventually_params {α x0 Cq K0r P : ℝ} :
    ∃ X0 : ℝ, ∀ X ≥ X0, 1 < X ∧ K0r ≤ X ^ (1 / 100 : ℝ) ∧ x0 ≤ X ^ (1 / 3 : ℝ) ∧
      32 / α ≤ X ^ (1 / 3 : ℝ) ∧ 4 / α ≤ X ^ (1 / 3 : ℝ) ∧ Cq ≤ X ^ (1 / 3 : ℝ) ∧
      8 * P / α ≤ X ^ (7 / 75 : ℝ) := by
  have h1 : ∀ᶠ X in Filter.atTop, K0r ≤ X ^ (1 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop K0r
  have h2 : ∀ᶠ X in Filter.atTop, x0 ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop x0
  have h3 : ∀ᶠ X in Filter.atTop, 32 / α ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h4 : ∀ᶠ X in Filter.atTop, 4 / α ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h5 : ∀ᶠ X in Filter.atTop, Cq ≤ X ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Cq
  have h6 : ∀ᶠ X in Filter.atTop, 8 * P / α ≤ X ^ (7 / 75 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h7 : ∀ᶠ X : ℝ in Filter.atTop, 1 < X := Filter.eventually_gt_atTop 1
  have hall : ∀ᶠ X in Filter.atTop, 1 < X ∧ K0r ≤ X ^ (1 / 100 : ℝ) ∧ x0 ≤ X ^ (1 / 3 : ℝ) ∧
      32 / α ≤ X ^ (1 / 3 : ℝ) ∧ 4 / α ≤ X ^ (1 / 3 : ℝ) ∧ Cq ≤ X ^ (1 / 3 : ℝ) ∧
      8 * P / α ≤ X ^ (7 / 75 : ℝ) := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with X e1 e2 e3 e4 e5 e6 e7
    exact ⟨e7, e1, e2, e3, e4, e5, e6⟩
  exact Filter.eventually_atTop.1 hall

/-- `(z, c) ↦ Q z - c` is injective on pairs with `0 < c < Q`, `1 ≤ Q z - c`. -/
theorem qz_inj {Q z1 z2 c1 c2 : ℕ} (hc1 : c1 < Q) (hc2 : c2 < Q)
    (h : Q * z1 - c1 = Q * z2 - c2) (hx : 1 ≤ Q * z1 - c1) : z1 = z2 ∧ c1 = c2 := by
  have e1 : c1 ≤ Q * z1 := by omega
  have e2 : c2 ≤ Q * z2 := by omega
  have hz : z1 = z2 := by
    rcases lt_trichotomy z1 z2 with h12 | h12 | h12
    · have h3 : Q * (z1 + 1) ≤ Q * z2 := Nat.mul_le_mul_left Q h12
      rw [mul_add, mul_one] at h3
      omega
    · exact h12
    · have h3 : Q * (z2 + 1) ≤ Q * z1 := Nat.mul_le_mul_left Q h12
      rw [mul_add, mul_one] at h3
      omega
  subst hz
  exact ⟨rfl, by omega⟩

end L9Aux

open L9Aux

/-- The set counted in Lemma 9. -/
noncomputable def rough9 (a b X : ℝ) (ρ : ℕ) : Finset ℕ :=
  open Classical in (AIoc (a * X) (b * X)).filter fun s =>
    s % 54 = ρ ∧ Rough (X ^ (1 / 100 : ℝ)) s

theorem mem_rough9 {a b X : ℝ} {ρ s : ℕ} (ha : 0 ≤ a * X) (hb : 0 ≤ b * X) :
    s ∈ rough9 a b X ρ ↔ (a * X < s ∧ (s : ℝ) ≤ b * X) ∧ s ∈ A ∧ s % 54 = ρ ∧
      Rough (X ^ (1 / 100 : ℝ)) s := by
  simp only [rough9, AIoc, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto

set_option maxHeartbeats 1000000 in
/-- **Lemma 9** (sieve).

Constants, in the order they are fixed:
* `κ, K` from `inputK`; `α, x0` from `L3_top`; `cB, CB, KT` from `T2_brun_hooley`; `CM` from `T10_mertens_prod`;
  `C8` from `L8`.
* `ε = CB · √(C8/(α κ)) · (1 - 2^(-3/4))⁻¹`, and `K0 ≥ max(KT, 7, CB^4)` with `ε (K0/2)^(-3/4) ≤ cB/2`.
* `P = ∏_{4 < p ≤ K0} p`; `k` from `L7 P`; `g = 6^k`; `a = min 1 (10 g α)`, `b = 84 g`,
  `c = 25 cB α κ log K0 / CM`.
* `X0` from `eventually_params`. For `X ≥ X0`: `t = X^(1/3)`, `z = X^(1/100)`, `n` a good exponent
  with `Q = q^n ∈ [t, t²]`, `Z = X/Q ∈ [t, t²]`, `𝒵 = A ∩ (αZ/2, Z]`, `𝒞 = C_Q`.
  Sieve over `𝒫 = ∏_{K0 < p ≤ z} p` with the Brun-Hooley weights `lm` of `T2`.

Main term `M · cB · V` with `M = |𝒵||𝒞| ≥ ακX/2` and `V ≥ log K0 / (CM log z)`. Remainder
`≤ M V ε (K0/2)^(-3/4)` by `dyadic_bound` on `L8`'s blocks. Survivors `s = S(Qz - c)` are in `rough9`
and the map is injective. -/
theorem L9 : ∃ a b c X0 : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ a < b ∧ 0 < c ∧ 1 < X0 ∧
    ∀ X ≥ X0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      c * X / Real.log X ≤ (rough9 a b X ρ).card := by
  classical
  obtain ⟨κ, hκ, hκ1, K, hK⟩ := Inp.inputK
  obtain ⟨α, hα, hα1, x0, hx0, hL3⟩ := L3_top
  obtain ⟨cB, CB, KT, hcB, hCB1, hKT2, hT2⟩ := T2_brun_hooley
  obtain ⟨CM, hCM, hT10⟩ := T10_mertens_prod
  obtain ⟨C8, hC8, hL8⟩ := L8
  have hr1 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
  set ε : ℝ := CB * Real.sqrt (C8 / (α * κ)) * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ with hε
  have hεpos : 0 < ε :=
    mul_pos (mul_pos (by linarith) (Real.sqrt_pos.2 (div_pos hC8 (mul_pos hα hκ))))
      (inv_pos.2 (by linarith))
  obtain ⟨K0, hK0T, hK07, hK0C, hK0ε⟩ :=
    exists_K0 KT (t := cB / 2) (B := CB ^ 4) hεpos (by linarith)
  have hK0R : (7 : ℝ) ≤ K0 := by exact_mod_cast hK07
  -- the prime set of P, and its basic facts
  set P : ℕ := ∏ p ∈ primesIoc 4 (K0 : ℝ), p with hP
  have hmemP : ∀ p : ℕ, p ∈ primesIoc 4 (K0 : ℝ) ↔ 4 < p ∧ p ≤ K0 ∧ p.Prime := by
    intro p
    rw [mem_primesIoc (by norm_num) (by positivity)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  have hPsq : Squarefree P := squarefree_P (fun p hp => ((hmemP p).1 hp).2.2)
  have hPpos : 0 < P := Finset.prod_pos fun p hp => ((hmemP p).1 hp).2.2.pos
  have hcop6 : P.Coprime 6 := by
    rw [hP]
    refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨_, _, hpr⟩ := (hmemP p).1 hp
    refine (Nat.Prime.coprime_iff_not_dvd hpr).2 fun h => ?_
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | norm_num at hpr
  have h35 : 35 ∣ P := by
    have h5 : 5 ∈ primesIoc 4 (K0 : ℝ) := (hmemP 5).2 ⟨by norm_num, by omega, by norm_num⟩
    have h7 : 7 ∈ primesIoc 4 (K0 : ℝ) := (hmemP 7).2 ⟨by norm_num, hK07, by norm_num⟩
    have hsub : ({5, 7} : Finset ℕ) ⊆ primesIoc 4 (K0 : ℝ) := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have := Finset.prod_dvd_prod_of_subset ({5, 7} : Finset ℕ) (primesIoc 4 (K0 : ℝ)) id hsub
    rw [hP]
    norm_num [Finset.prod_pair] at this ⊢
    exact this
  -- primes dividing `6P` are at most `K0`, and primes `≤ K0` (other than 2, 3) divide `P`
  have hsmall : ∀ k : ℕ, k.Prime → k ∣ 6 * P → k ≤ K0 := by
    intro k hk hdiv
    rcases (Nat.Prime.dvd_mul hk).1 hdiv with h6 | hPk
    · have := Nat.le_of_dvd (by norm_num) h6
      omega
    · rw [hP] at hPk
      obtain ⟨q', hq', hkq⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 hPk
      have hk' : k = q' := (Nat.prime_dvd_prime_iff_eq hk ((hmemP q').1 hq').2.2).1 hkq
      rw [hk']
      exact ((hmemP q').1 hq').2.1
  have hdivP : ∀ k : ℕ, k.Prime → k ≤ K0 → k ∣ 6 * P := by
    intro k hk hkK
    by_cases h4 : k ≤ 4
    · have h6 : k ∣ 6 := by
        interval_cases k <;> first | decide | norm_num at hk
      exact Dvd.dvd.mul_right h6 P
    · have hkP : k ∣ P := by
        rw [hP]
        exact Finset.dvd_prod_of_mem (fun p => p) ((hmemP k).2 ⟨by omega, hkK, hk⟩)
      exact Dvd.dvd.mul_left hkP 6
  -- L7 gives the exponent `k` and the maps `o`
  obtain ⟨k, hk2, hk⟩ := L7 P hcop6 hPpos
  obtain ⟨X0, hX0⟩ := eventually_params (α := α) (x0 := x0)
    (Cq := ((Inp.q : ℝ)) ^ (K + 2)) (K0r := (K0 : ℝ)) (P := (P : ℝ))
  have hg1 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  refine ⟨min 1 (10 * (6 : ℝ) ^ k * α), 84 * (6 : ℝ) ^ k,
    25 * cB * α * κ * Real.log K0 / CM, max X0 2, lt_min one_pos (mul_pos (mul_pos (by norm_num)
      (by linarith)) hα), min_le_left _ _, by linarith, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hcB) hα) hκ)
      (Real.log_pos (by linarith))) hCM
  · exact lt_of_lt_of_le one_lt_two (le_max_right _ _)
  intro X hX ρ hρ
  obtain ⟨hX1, hz0, ht0, ht1, ht2, hQ0, hP8⟩ := hX0 X (le_of_max_le_left hX)
  obtain ⟨o, ho, hAk, hmod⟩ := hk ρ hρ
  have hXpos : 0 < X := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = X ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = X ^ (1 / 100 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at ht0 ht1 ht2 hQ0
  rw [← hz] at hz0
  have htpos : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hXpos _
  have hzpos : 0 < z := by rw [hz]; exact Real.rpow_pos_of_pos hXpos _
  have ht1' : 1 < t := by rw [ht]; exact Real.one_lt_rpow hX1 (by norm_num)
  have hX3 : t ^ 3 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hα0 : α ≠ 0 := hα.ne'
  -- `8 P z^24 ≤ α t`, from `8P/α ≤ X^(7/75)` and `t = z^24 X^(7/75)`
  have hz24P : 8 * (P : ℝ) * z ^ 24 ≤ α * t := by
    have e1 : t = z ^ 24 * X ^ (7 / 75 : ℝ) := by
      rw [ht, hz, ← Real.rpow_natCast (X ^ (1 / 100 : ℝ)) 24, ← Real.rpow_mul hXpos.le,
        ← Real.rpow_add hXpos]
      norm_num
    calc 8 * (P : ℝ) * z ^ 24 = (8 * P / α) * (α * z ^ 24) := by field_simp
      _ ≤ X ^ (7 / 75 : ℝ) * (α * z ^ 24) :=
          mul_le_mul_of_nonneg_right hP8 (mul_nonneg hα.le (pow_nonneg hzpos.le 24))
      _ = α * t := by rw [e1]; ring
  -- the good exponent `n` and `Q = q^n ∈ [t, t²]`
  have hqN : 2 ≤ Inp.q := by norm_num [Inp.q]
  have hq2 : (2 : ℝ) ≤ Inp.q := by exact_mod_cast hqN
  have hlogq : 0 < Real.log (Inp.q : ℝ) := Real.log_pos (by linarith)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈Real.log X / (3 * Real.log (Inp.q : ℝ))⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hdiv0 : 0 ≤ Real.log X / (3 * Real.log (Inp.q : ℝ)) :=
    div_nonneg hlogX (by linarith)
  have hMlo : Real.log X / (3 * Real.log (Inp.q : ℝ)) ≤ M := by
    have := Nat.le_ceil (Real.log X / (3 * Real.log (Inp.q : ℝ)))
    rw [hM]
    push_cast
    linarith
  have hMhi : (M : ℝ) ≤ Real.log X / (3 * Real.log (Inp.q : ℝ)) + 2 := by
    have := Nat.ceil_lt_add_one hdiv0
    rw [hM]
    push_cast
    linarith
  have hMpos : 0 < M := by rw [hM]; omega
  obtain ⟨n, hMn, hnK, 𝒞, hκQ, h𝒞⟩ := hK M hMpos
  have hnle : (n : ℝ) ≤ M + K := by exact_mod_cast hnK
  have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hnpos : 1 ≤ n := by omega
  have hkey : Real.log X / (3 * Real.log (Inp.q : ℝ)) * Real.log (Inp.q : ℝ) =
      Real.log X / 3 := by
    field_simp
  have hlogt : Real.log t = Real.log X / 3 := by
    rw [ht, Real.log_rpow hXpos]
    ring
  have hQN : 0 < Inp.q ^ n := pow_pos (by omega) n
  have hQpos : (0 : ℝ) < ((Inp.q ^ n : ℕ) : ℝ) := Nat.cast_pos.2 hQN
  have hQlo : t ≤ ((Inp.q ^ n : ℕ) : ℝ) := by
    rw [← Real.log_le_log_iff htpos hQpos, Nat.cast_pow, Real.log_pow, hlogt]
    have := mul_le_mul_of_nonneg_right (hMlo.trans hMn') hlogq.le
    rw [hkey] at this
    exact this
  have hQhi : ((Inp.q ^ n : ℕ) : ℝ) ≤ t ^ 2 := by
    have ht2pos : 0 < t ^ 2 := by positivity
    rw [← Real.log_le_log_iff hQpos ht2pos, Nat.cast_pow, Real.log_pow, Real.log_pow, hlogt]
    have hlq : ((K : ℝ) + 2) * Real.log (Inp.q : ℝ) =
        Real.log ((Inp.q : ℝ) ^ (K + 2)) := by
      rw [Real.log_pow]
      push_cast
      ring
    have hle : Real.log ((Inp.q : ℝ) ^ (K + 2)) ≤ Real.log t :=
      Real.log_le_log (by positivity) hQ0
    have hn2 : (n : ℝ) * Real.log (Inp.q : ℝ) ≤ (M + K) * Real.log (Inp.q : ℝ) :=
      mul_le_mul_of_nonneg_right hnle hlogq.le
    have hM2 : (M : ℝ) * Real.log (Inp.q : ℝ) ≤
        Real.log X / 3 + 2 * Real.log (Inp.q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hMhi hlogq.le
      rw [add_mul, hkey] at this
      linarith
    push_cast
    linarith
  -- `Z = X / Q ∈ [t, t²]`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = X / ((Inp.q ^ n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hQZ : ((Inp.q ^ n : ℕ) : ℝ) * Z = X := by
    rw [hZ]
    field_simp
  have hZt : t ≤ Z := by
    rw [hZ, le_div_iff₀ hQpos]
    calc t * ((Inp.q ^ n : ℕ) : ℝ) ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left hQhi htpos.le
      _ = X := by rw [← hX3]; ring
  have hx0Z : x0 ≤ Z := ht0.trans hZt
  have hαt : 32 ≤ α * t := by
    have := (div_le_iff₀ hα).1 ht1
    linarith
  have h4α : 4 ≤ α * t := by
    have := (div_le_iff₀ hα).1 ht2
    linarith
  have hαZ : 32 ≤ α * Z := le_trans hαt (mul_le_mul_of_nonneg_left hZt hα.le)
  have hZ0 : 0 ≤ Z := by linarith
  -- the sieve set `𝒵 = A ∩ (αZ/2, Z]`, and `𝒞 = C_Q`
  obtain ⟨𝒵, h𝒵⟩ : ∃ 𝒵 : Finset ℕ, 𝒵 = AIoc (α * Z / 2) Z := ⟨_, rfl⟩
  have hcard𝒵 : α * Z / 2 ≤ (𝒵.card : ℝ) := by rw [h𝒵]; exact hL3 Z hx0Z
  have hmem𝒵 : ∀ w ∈ 𝒵, α * Z / 2 < w ∧ (w : ℝ) ≤ Z ∧ w ∈ A := by
    intro w hw
    rw [h𝒵] at hw
    have hu0 : 0 ≤ α * Z / 2 := div_nonneg (mul_nonneg hα.le hZ0) (by norm_num)
    simp only [AIoc, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hu0,
      Nat.le_floor_iff hZ0] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hcond𝒵 : ∀ w ∈ 𝒵, 1 ≤ w ∧ (w : ℝ) ≤ Z := by
    intro w hw
    obtain ⟨h1, h2, _⟩ := hmem𝒵 w hw
    have h16 : (16 : ℝ) < w := by linarith
    have h16' : 16 < w := by exact_mod_cast h16
    exact ⟨by omega, h2⟩
  have hcond𝒞 : ∀ c ∈ 𝒞, 0 < c ∧ c < Inp.q ^ n := fun c hc => ⟨(h𝒞 c hc).1, (h𝒞 c hc).2.1⟩
  obtain ⟨w, hwN, hwS⟩ := hL8 P hPsq hcop6 h35 k o ho n hnpos α κ Z 𝒵 𝒞 hα hκ (by linarith)
    (fun w hw => hcond𝒵 w hw) hcard𝒵 hcond𝒞 hκQ
  -- the sieve data
  obtain ⟨S, hS⟩ : ∃ S : ℕ × ℕ → ℕ,
      S = fun p => sfun P k o (Inp.q ^ n * p.1 - p.2) := ⟨_, rfl⟩
  obtain ⟨pairs, hpairs⟩ : ∃ pr : Finset (ℕ × ℕ), pr = 𝒵 ×ˢ 𝒞 := ⟨_, rfl⟩
  obtain ⟨lm, lp, hz12, -, hsieve, hlow, -, hcon⟩ := hT2 K0 z hK0T hz0
  set Pc : ℕ := ∏ p ∈ primesIoc (K0 : ℝ) z, p with hPc
  set V : ℝ := ∏ p ∈ primesIoc (K0 : ℝ) z, (1 - 1 / (p : ℝ)) with hV
  have hzN : 0 ≤ z := hzpos.le
  have hK0N : (0 : ℝ) ≤ K0 := by positivity
  -- primes of `Pc` exceed `K0`
  have hbigp : ∀ p : ℕ, p.Prime → p ∣ Pc → K0 < p := by
    intro p hp hpd
    rw [hPc] at hpd
    obtain ⟨q', hq', hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpd
    obtain ⟨h1, _, h3⟩ := (mem_primesIoc hK0N hzN).1 hq'
    have hpq' : p = q' := (Nat.prime_dvd_prime_iff_eq hp h3).1 hpq
    rw [hpq']
    exact_mod_cast h1
  have hKbig : ∀ e ∈ Pc.divisors, e ≠ 1 → K0 < e := by
    intro e he hne
    have he1 : 1 < e := by
      have := Nat.pos_of_mem_divisors he
      omega
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 he1
    have hpe := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact lt_of_lt_of_le (hbigp p hpe (hpd.trans (Nat.dvd_of_mem_divisors he)))
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors he) hpd)
  have hcopd : ∀ d ∈ Pc.divisors, d.Coprime (6 * P) := by
    intro d hd
    apply Nat.coprime_of_dvd
    intro p hp hpd hp6
    have h1 : K0 < p := hbigp p hp (hpd.trans (Nat.dvd_of_mem_divisors hd))
    have h2 := hsmall p hp hp6
    omega
  -- the sieve identity (from L8) and the sieve inequality (from T2 (a))
  have hNd : ∀ d ∈ Pc.divisors, ((pairs.filter fun p => d ∣ S p).card : ℝ) =
      ((𝒵.card : ℝ) * 𝒞.card + ∑ e ∈ d.divisors.erase 1, w e) / d := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [hpairs, hS]
    exact hwN d hd1 (hcopd d hd)
  have hsv : ∑ d ∈ Pc.divisors, lm d * ((pairs.filter fun p => d ∣ S p).card : ℝ) ≤
      ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := by
    apply sieve_count pairs S Pc lm
    intro p _
    exact (hsieve (S p)).1
  have hexp := sieve_expand Pc lm w ((𝒵.card : ℝ) * 𝒞.card)
    (fun d => ((pairs.filter fun p => d ∣ S p).card : ℝ)) hNd
  have hMz0 : (0 : ℝ) ≤ (𝒵.card : ℝ) * 𝒞.card :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hVnn : 0 ≤ V := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast ((mem_primesIoc hK0N hzN).1 hp).2.2.two_le
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  -- main term
  have hmain : ((𝒵.card : ℝ) * 𝒞.card) * (cB * V) ≤
      ((𝒵.card : ℝ) * 𝒞.card) * ∑ d ∈ Pc.divisors, lm d / d :=
    mul_le_mul_of_nonneg_left hlow hMz0
  -- remainder: each `e ∈ Pc.divisors` with `e ≠ 1` and `e ≤ z^12` is in `T`
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Pc.divisors.erase 1).filter fun e : ℕ => (e : ℝ) ≤ z ^ 12 :=
    ⟨_, rfl⟩
  have hIzero : ∀ e ∈ Pc.divisors, z ^ 12 < (e : ℝ) →
      ∑ d ∈ Pc.divisors with e ∣ d, lm d / d = 0 := by
    intro e _ hbig
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_filter] at hd
    have hed : e ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd.1) hd.2
    have hlt : z ^ 12 < (d : ℝ) := lt_of_lt_of_le hbig (by exact_mod_cast hed)
    rw [(hz12 d hlt).1, zero_div]
  have hTprop : ∀ e ∈ T, K0 < e ∧ (e : ℝ) ≤ z ^ 12 := by
    intro e he
    rw [hT, Finset.mem_filter, Finset.mem_erase] at he
    exact ⟨hKbig e he.1.2 he.1.1, he.2⟩
  -- dyadic blocks: each fibre of `T` lies in one `L8` block
  have hBfib : ∀ j : ℕ, (2 : ℝ) ^ j < z ^ 12 →
      ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), |w e| ≤
        Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) := by
    intro j hj
    have hj' : ((2 ^ j : ℕ) : ℝ) < z ^ 12 := by push_cast; exact hj
    have hsq : ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ z ^ 24 := by
      calc ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ (z ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hj'.le 2
        _ = z ^ 24 := by ring
    have h4 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ α * t / 2 := by
      have h1 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * (P : ℝ) ≤ 4 * z ^ 24 * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Nat.cast_nonneg P)
      linarith
    have hαt' : α * t ≤ t := mul_le_of_le_one_left htpos.le hα1
    have hE1 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ ((Inp.q ^ n : ℕ) : ℝ) := by
      linarith
    have hE2 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ Z := by
      linarith
    have hsub : T.filter (fun e => Nat.log 2 (e - 1) = j) ⊆
        (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun e => e.Coprime (6 * P)) := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heT, hlog⟩ := he
      have hTe : e ∈ Pc.divisors.erase 1 := by
        rw [hT] at heT
        exact (Finset.mem_filter.1 heT).1
      have hedv : e ∈ Pc.divisors := Finset.mem_of_mem_erase hTe
      have hK := hKbig e hedv (Finset.ne_of_mem_erase hTe)
      have hle1 : 2 ^ j ≤ e - 1 := by
        have := Nat.pow_log_le_self 2 (show e - 1 ≠ 0 by omega)
        rw [hlog] at this
        exact this
      have hlt1 : e - 1 < 2 ^ (j + 1) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (e - 1)
        rw [hlog] at this
        exact this
      rw [pow_succ] at hlt1
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hcopd e hedv⟩
    calc ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), |w e|
        ≤ ∑ e ∈ (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun e => e.Coprime (6 * P)), |w e| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) :=
          hwS (2 ^ j) Nat.one_le_two_pow hE1 hE2
  -- the remainder: `|∑_e w e · I e| ≤ CB V ∑_{e∈T} |w e| e^(-3/4)`, then `dyadic_bound`
  have hTdiv : ∀ e ∈ T, e ∈ Pc.divisors := by
    intro e he
    rw [hT] at he
    exact Finset.mem_of_mem_erase (Finset.mem_filter.1 he).1
  have hpowp : ∀ e ∈ T, (CB : ℝ) ^ e.primeFactors.card / e ≤ (e : ℝ) ^ (-(3 / 4 : ℝ)) := by
    intro e he
    have hedv := hTdiv e he
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors hedv).ne'
    have hpr : ∀ p ∈ e.primeFactors, CB ^ 4 ≤ (p : ℝ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have h1 := hbigp p hpp (hpd.trans (Nat.dvd_of_mem_divisors hedv))
      have h2 : (K0 : ℝ) < p := by exact_mod_cast h1
      linarith
    have h1 := pow_card_primeFactors_le (C := CB) (by linarith) he0 hpr
    have hepos : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
    rw [div_le_iff₀ hepos]
    calc (CB : ℝ) ^ e.primeFactors.card ≤ (e : ℝ) ^ (1 / 4 : ℝ) := h1
      _ = (e : ℝ) ^ (-(3 / 4 : ℝ)) * e := by
        rw [show (1 / 4 : ℝ) = -(3 / 4) + 1 by norm_num, Real.rpow_add hepos, Real.rpow_one]
  have hCBV : 0 ≤ CB * V := mul_nonneg (by linarith) hVnn
  have hdy := dyadic_bound (v := fun e => |w e|) (fun e => abs_nonneg _) (K0 := K0) (by omega)
    (Y := z ^ 12) (B := Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card))
    (mul_nonneg (Real.sqrt_nonneg _) hMz0) T hTprop hBfib
  have hRm : |∑ e ∈ Pc.divisors.erase 1, w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      CB * V * (Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) *
        ((1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hfilt : ∑ e ∈ Pc.divisors.erase 1, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| =
        ∑ e ∈ T, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| := by
      rw [hT]
      refine (Finset.sum_filter_of_ne ?_).symm
      intro e he hne
      by_contra hp
      have hp' := not_le.1 hp
      apply hne
      rw [hIzero e (Finset.mem_of_mem_erase he) hp', mul_zero, abs_zero]
    rw [hfilt]
    calc ∑ e ∈ T, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d|
        ≤ ∑ e ∈ T, CB * V * (|w e| * (e : ℝ) ^ (-(3 / 4 : ℝ))) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hedv := hTdiv e he
          have hI := hcon e hedv
          have hpw := hpowp e he
          rw [abs_mul]
          calc |w e| * |∑ d ∈ Pc.divisors with e ∣ d, lm d / d|
              ≤ |w e| * (CB * V * ((CB : ℝ) ^ e.primeFactors.card / e)) := by
                refine mul_le_mul_of_nonneg_left (le_of_le_of_eq hI ?_) (abs_nonneg _)
                ring
            _ ≤ |w e| * (CB * V * (e : ℝ) ^ (-(3 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw hCBV) (abs_nonneg _)
            _ = CB * V * (|w e| * (e : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
      _ = CB * V * ∑ e ∈ T, |w e| * (e : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ CB * V * (Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) *
          ((1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hdy hCBV
  have hRm_final : |∑ e ∈ Pc.divisors.erase 1, w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) := by
    calc _ ≤ _ := hRm
      _ = ((𝒵.card : ℝ) * 𝒞.card) * V * (ε * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ))) := by
          rw [hε]
          ring
      _ ≤ ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) :=
          mul_le_mul_of_nonneg_left hK0ε (mul_nonneg hMz0 hVnn)
  -- the sieve lower bound
  beta_reduce at hexp
  have hGlow : ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) ≤
      ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := by
    have h1 := hsv
    rw [hexp] at h1
    have h2 := (abs_le.1 hRm_final).1
    linarith
  -- V lower bound (Mertens), and the size of `𝒵 × 𝒞`
  have h2K : (2 : ℝ) ≤ K0 := by linarith
  have hVlow : Real.log K0 / (CM * Real.log z) ≤ V :=
    L9Aux.V_lower hCM h2K hz0 (hT10 K0 z h2K hz0).1
  have hlogz : Real.log z = Real.log X / 100 := by
    rw [hz, Real.log_rpow hXpos]
    ring
  have hCM0 : CM ≠ 0 := hCM.ne'
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hVlow' : 100 * Real.log K0 / (CM * Real.log X) ≤ V := by
    have e1 : Real.log K0 / (CM * (Real.log X / 100)) = 100 * Real.log K0 / (CM * Real.log X) := by
      field_simp
    rw [← e1, ← hlogz]
    exact hVlow
  have hMz_lo : α * κ * X / 2 ≤ (𝒵.card : ℝ) * 𝒞.card := by
    calc α * κ * X / 2 = (α * Z / 2) * (κ * ((Inp.q ^ n : ℕ) : ℝ)) := by
          rw [← hQZ]
          ring
      _ ≤ (𝒵.card : ℝ) * 𝒞.card :=
          mul_le_mul hcard𝒵 hκQ (mul_nonneg hκ.le hQpos.le) (Nat.cast_nonneg _)
  -- every pair in the sieve has its entries in range
  have hpf : ∀ p ∈ pairs, 16 < p.1 ∧ p.2 < Inp.q ^ n ∧ α * Z / 2 < (p.1 : ℝ) ∧
      (p.1 : ℝ) ≤ Z ∧ p.1 ∈ A ∧ p.2 ∈ 𝒞 := by
    intro p hp
    rw [hpairs, Finset.mem_product] at hp
    obtain ⟨hw1, hc1⟩ := hp
    obtain ⟨hlo, hhi, hA⟩ := hmem𝒵 p.1 hw1
    have h16 : (16 : ℝ) < p.1 := by linarith
    have h16' : 16 < p.1 := by exact_mod_cast h16
    exact ⟨h16', (h𝒞 p.2 hc1).2.1, hlo, hhi, hA, hc1⟩
  have hxpos : ∀ p ∈ pairs, 1 ≤ Inp.q ^ n * p.1 - p.2 ∧ 14 < Inp.q ^ n * p.1 - p.2 := by
    intro p hp
    obtain ⟨h16, hcQ, -⟩ := hpf p hp
    have hQ16 : Inp.q ^ n * 16 ≤ Inp.q ^ n * p.1 := Nat.mul_le_mul_left _ h16.le
    constructor <;> omega
  have hA6 : 0 < 10 * (6 : ℝ) ^ k * α := mul_pos (mul_pos (by norm_num) (by positivity)) hα
  have hpos6 : (0 : ℝ) < 6 ^ k := by positivity
  -- injection of the surviving pairs into `rough9`
  have hcardG : (pairs.filter fun p => (S p).Coprime Pc).card ≤
      (rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ).card := by
    apply Finset.card_le_card_of_injOn (fun p => S p)
    · rintro ⟨w1, c1⟩ hp
      obtain ⟨hp1, hcop⟩ := Finset.mem_filter.1 hp
      obtain ⟨h16, hcQ, hlo, hhi, hA1, hc1⟩ := hpf _ hp1
      have h16' : 16 < w1 := h16
      have hcQ' : c1 < Inp.q ^ n := hcQ
      have hlo' : α * Z / 2 < (w1 : ℝ) := hlo
      have hhi' : (w1 : ℝ) ≤ Z := hhi
      have hA1' : w1 ∈ A := hA1
      have hxp := hxpos _ hp1
      have hx1 : 1 ≤ Inp.q ^ n * w1 - c1 := hxp.1
      have hx14 : 14 < Inp.q ^ n * w1 - c1 := hxp.2
      have hsub1 : c1 ≤ Inp.q ^ n * w1 := by omega
      have hSp : S (w1, c1) = sfun P k o (Inp.q ^ n * w1 - c1) := by rw [hS]
      have hcopS : Nat.Coprime (sfun P k o (Inp.q ^ n * w1 - c1)) Pc := by
        rw [← hSp]
        exact hcop
      have hxA : Inp.q ^ n * w1 - c1 ∈ A := (h𝒞 c1 hc1).2.2 w1 hA1' (by omega)
      have hAk' := hAk _ hxA hx14
      have hmod' := hmod _ hx1
      -- real size bounds for `x = Q w1 - c1`
      have hQpos' : (0 : ℝ) < ((Inp.q ^ n : ℕ) : ℝ) := hQpos
      have hxR : ((Inp.q ^ n * w1 - c1 : ℕ) : ℝ) =
          ((Inp.q ^ n : ℕ) : ℝ) * (w1 : ℝ) - (c1 : ℝ) := by
        rw [Nat.cast_sub hsub1, Nat.cast_mul]
      have hc1R : (c1 : ℝ) + 1 ≤ ((Inp.q ^ n : ℕ) : ℝ) := by
        have : c1 + 1 ≤ Inp.q ^ n := hcQ'
        exact_mod_cast this
      have hQw : α * X / 2 ≤ ((Inp.q ^ n : ℕ) : ℝ) * (w1 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlo'.le hQpos'.le
        have h2 : ((Inp.q ^ n : ℕ) : ℝ) * (α * Z / 2) = α * X / 2 := by
          rw [← hQZ]
          ring
        linarith
      have h4X : 4 * t ^ 2 ≤ α * X := by
        calc 4 * t ^ 2 ≤ (α * t) * t ^ 2 := mul_le_mul_of_nonneg_right h4α (sq_nonneg t)
          _ = α * X := by rw [← hX3]; ring
      have hQle : ((Inp.q ^ n : ℕ) : ℝ) ≤ α * X / 4 := by linarith [hQhi]
      have hxm : α * X / 4 ≤ (((Inp.q ^ n * w1 - c1 : ℕ) : ℝ)) - 1 := by
        rw [hxR]
        linarith
      -- the bounds `a X < s ≤ b X`
      have hupN := (sfun_bounds (P := P) ho hx1).2
      have hlowN := (sfun_bounds (P := P) ho hx1).1
      have hxX : (((Inp.q ^ n * w1 - c1 : ℕ) : ℝ)) ≤ X := by
        rw [hxR]
        have h1 : ((Inp.q ^ n : ℕ) : ℝ) * (w1 : ℝ) ≤ ((Inp.q ^ n : ℕ) : ℝ) * Z :=
          mul_le_mul_of_nonneg_left hhi' hQpos'.le
        rw [hQZ] at h1
        linarith
      have hupR : (sfun P k o (Inp.q ^ n * w1 - c1) : ℝ) < 84 * 6 ^ k * X := by
        have h1 : ((sfun P k o (Inp.q ^ n * w1 - c1) : ℕ) : ℝ) <
            ((84 * (6 ^ k * (Inp.q ^ n * w1 - c1)) : ℕ) : ℝ) := by exact_mod_cast hupN
        push_cast [Nat.cast_sub hx1] at h1
        have h2 : (6 : ℝ) ^ k * ((((Inp.q ^ n * w1 - c1 : ℕ) : ℝ))) ≤ 6 ^ k * X :=
          mul_le_mul_of_nonneg_left hxX hpos6.le
        linarith
      have hlowR : 84 * (6 : ℝ) ^ k * (α * X / 4) ≤ (sfun P k o (Inp.q ^ n * w1 - c1) : ℝ) := by
        have h1 : ((84 * (6 ^ k * (Inp.q ^ n * w1 - c1 - 1)) : ℕ) : ℝ) ≤
            ((sfun P k o (Inp.q ^ n * w1 - c1) : ℕ) : ℝ) := by exact_mod_cast hlowN
        have h2 : (((Inp.q ^ n * w1 - c1 - 1 : ℕ)) : ℝ) = (((Inp.q ^ n * w1 - c1 : ℕ) : ℝ)) - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        push_cast [Nat.cast_sub (show 1 ≤ Inp.q ^ n * w1 - c1 by omega)] at h1
        have h3 : (6 : ℝ) ^ k * (α * X / 4) ≤ 6 ^ k * ((((Inp.q ^ n * w1 - c1 : ℕ) : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left hxm hpos6.le
        linarith
      have hmin : min 1 (10 * (6 : ℝ) ^ k * α) * X ≤ 10 * (6 : ℝ) ^ k * α * X :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hXpos.le
      have hpos' : 0 < (6 : ℝ) ^ k * α * X := mul_pos (mul_pos hpos6 hα) hXpos
      show S (w1, c1) ∈ rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ
      rw [hSp, mem_rough9 (mul_nonneg (le_min zero_le_one hA6.le) hXpos.le)
        (mul_nonneg (by positivity) hXpos.le), ← hz]
      refine ⟨⟨?_, by linarith⟩, hAk', hmod'.1, ?_⟩
      · linarith
      · intro q' hq' hdvd
        by_contra hle
        have hle' : (q' : ℝ) ≤ z := not_lt.1 hle
        by_cases hK : q' ≤ K0
        · have h6 : q' ∣ 6 * P := hdivP q' hq' hK
          have h84 : q' ∣ 84 * P := dvd_trans h6 ⟨14, by ring⟩
          have h1 : q' ∣ sfun P k o (Inp.q ^ n * w1 - c1) + 1 :=
            dvd_trans h84 hmod'.2
          have h2 : q' ∣ 1 := (Nat.dvd_add_right hdvd).1 h1
          have h3 := Nat.dvd_one.1 h2
          have h4 := hq'.one_lt
          omega
        · have hK' : K0 < q' := by omega
          have hqPc : q' ∣ Pc := by
            rw [hPc]
            exact Finset.dvd_prod_of_mem (fun p => p)
              ((mem_primesIoc hK0N hzN).2 ⟨by exact_mod_cast hK', hle', hq'⟩)
          have hg : q' ∣ Nat.gcd (sfun P k o (Inp.q ^ n * w1 - c1)) Pc :=
            Nat.dvd_gcd hdvd hqPc
          rw [Nat.Coprime.gcd_eq_one hcopS] at hg
          have h3 := Nat.dvd_one.1 hg
          have h4 := hq'.one_lt
          omega
    · rintro ⟨w1, c1⟩ hp1 ⟨w2, c2⟩ hp2 heq
      have hp1' := (Finset.mem_filter.1 hp1).1
      have hp2' := (Finset.mem_filter.1 hp2).1
      have hca : c1 < Inp.q ^ n := (hpf _ hp1').2.1
      have hcb : c2 < Inp.q ^ n := (hpf _ hp2').2.1
      have hx1 : 1 ≤ Inp.q ^ n * w1 - c1 := (hxpos _ hp1').1
      have hx2 : 1 ≤ Inp.q ^ n * w2 - c2 := (hxpos _ hp2').1
      have heq' : S (w1, c1) = S (w2, c2) := heq
      rw [hS] at heq'
      have hxeq := sfun_injOn (P := P) ho (Set.mem_Ici.2 hx1) (Set.mem_Ici.2 hx2) heq'
      obtain ⟨hw, hc⟩ := qz_inj hca hcb hxeq hx1
      rw [hw, hc]
  -- assemble: main term ≥ ακX/2 · cB/2 · (100 log K0 / (CM log X))
  have hlX' : Real.log X ≠ 0 := hlogX.ne'
  have hfinal_eq : 25 * cB * α * κ * Real.log K0 / CM * X / Real.log X =
      (α * κ * X / 2) * (cB / 2) * (100 * Real.log K0 / (CM * Real.log X)) := by
    field_simp
    ring
  have hK0one : (1 : ℝ) ≤ K0 := by linarith
  have hYnn : 0 ≤ 100 * Real.log K0 / (CM * Real.log X) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hK0one)) (mul_nonneg hCM.le hlogX.le)
  calc 25 * cB * α * κ * Real.log K0 / CM * X / Real.log X
      = (α * κ * X / 2) * (cB / 2) * (100 * Real.log K0 / (CM * Real.log X)) := hfinal_eq
    _ ≤ ((𝒵.card : ℝ) * 𝒞.card) * (cB / 2) * V :=
        mul_le_mul (mul_le_mul_of_nonneg_right hMz_lo (by linarith)) hVlow' hYnn
          (mul_nonneg hMz0 (by linarith))
    _ = ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) := by ring
    _ ≤ ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := hGlow
    _ ≤ ((rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ).card : ℝ) := by
        exact_mod_cast hcardG

/-- **Lemma 10**, macroscopic family. -/
theorem L10 : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y ≤ s ∧ (s : ℝ) ≤ Y ^ (1 + τ) ∧ Rough (Y ^ (1 / 100 : ℝ)) s) ∧
      cS * τ ≤ ms S := by
  classical
  obtain ⟨a, b, c, X0, ha, ha1, hb1, hab, hc, hX0, h9⟩ := L9
  set r := b / a with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ ha]; linarith
  have hlr : 0 < Real.log r := Real.log_pos hr1
  have hb0 : 0 < b := by linarith
  refine ⟨c / (4 * b * Real.log r), by positivity, fun τ hτ hτ1 => ?_⟩
  refine ⟨max (max X0 2) (Real.exp (2 * Real.log r / τ)), fun Y hY ρ hρ => ?_⟩
  have hYX : X0 ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hY1 : 1 < Y := hX0.trans_le hYX
  have hY0 : 0 < Y := by linarith
  have hYe : Real.exp (2 * Real.log r / τ) ≤ Y := (le_max_right _ _).trans hY
  have hlY : 2 * Real.log r / τ ≤ Real.log Y := by
    rwa [Real.le_log_iff_exp_le hY0]
  have hlY' : 2 * Real.log r ≤ τ * Real.log Y := by
    rw [div_le_iff₀ hτ] at hlY; linarith
  have hlYpos : 0 < Real.log Y := Real.log_pos hY1
  set n : ℕ := ⌊τ * Real.log Y / Real.log r⌋₊ with hn
  set X : ℕ → ℝ := fun i => Y / a * r ^ i with hX
  have hXge : ∀ i, Y ≤ X i := fun i => by
    have h1 : Y ≤ Y / a := by rw [le_div_iff₀ ha]; nlinarith
    have h2 : 1 ≤ r ^ i := one_le_pow₀ hr1.le
    calc Y ≤ Y / a := h1
      _ = Y / a * 1 := by ring
      _ ≤ _ := by simp only [hX]; gcongr
  have hbX : ∀ i, b * X i = Y * r ^ (i + 1) := fun i => by
    simp only [hX, hr, pow_succ]; field_simp
  have haX : ∀ i, a * X i = Y * r ^ i := fun i => by
    simp only [hX]; field_simp
  have hrpow : ∀ i, i < n → Y * r ^ (i + 1) ≤ Y ^ (1 + τ) := fun i hi => by
    have hin : ((i + 1 : ℕ) : ℝ) ≤ τ * Real.log Y / Real.log r :=
      (Nat.le_floor_iff (by positivity)).mp (by omega)
    rw [le_div_iff₀ hlr] at hin
    rw [Real.rpow_add hY0, Real.rpow_one]
    gcongr
    have hr0 : 0 < r := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hY0]
    exact hin
  set S : Finset ℕ := (range n).biUnion fun i => rough9 a b (X i) ρ with hS
  have hmem : ∀ i s, s ∈ rough9 a b (X i) ρ → (Y * r ^ i < s ∧ (s : ℝ) ≤ Y * r ^ (i + 1)) ∧ s ∈ A ∧
      s % 54 = ρ ∧ Rough (X i ^ (1 / 100 : ℝ)) s := fun i s hs => by
    have hXi := (hY0.trans_le (hXge i)).le
    rw [mem_rough9 (by positivity) (by positivity), haX, hbX] at hs
    exact hs
  have hr0 : 0 < r := by linarith
  refine ⟨S, ⟨fun s hs => ?_, ?_⟩⟩
  · obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hs
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hmem i s hs
    refine ⟨h3, h4, ?_, h2.trans (hrpow i (mem_range.mp hi)), fun p hp hps => ?_⟩
    · have : 1 ≤ r ^ i := one_le_pow₀ hr1.le
      nlinarith
    · refine lt_of_le_of_lt ?_ (h5 p hp hps)
      exact Real.rpow_le_rpow hY0.le (hXge i) (by norm_num)
  · have hdisj : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j →
        Disjoint (rough9 a b (X i) ρ) (rough9 a b (X j) ρ) := by
      have key : ∀ i j, i < j → Disjoint (rough9 a b (X i) ρ) (rough9 a b (X j) ρ) := by
        intro i j hij
        refine disjoint_left.mpr fun s hs hs' => ?_
        have h1 := (hmem i s hs).1.2
        have h2 := (hmem j s hs').1.1
        have h3 : r ^ (i + 1) ≤ r ^ j := pow_le_pow_right₀ hr1.le hij
        nlinarith
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm
    have hsum : ms S = ∑ i ∈ range n, ms (rough9 a b (X i) ρ) := by
      unfold ms; rw [hS, sum_biUnion hdisj]
    have hterm : ∀ i ∈ range n, c / (2 * b * Real.log Y) ≤ ms (rough9 a b (X i) ρ) := by
      intro i hi
      have hXi0 : 0 < X i := hY0.trans_le (hXge i)
      have hXi1 : 1 < X i := hY1.trans_le (hXge i)
      have hlX : Real.log (X i) ≤ 2 * Real.log Y := by
        have h1 : X i ≤ Y ^ (1 + τ) := by
          refine le_trans ?_ (hrpow i (mem_range.mp hi))
          rw [← hbX]; nlinarith
        have := Real.log_le_log hXi0 h1
        rw [Real.log_rpow hY0] at this
        nlinarith
      have hlX0 : 0 < Real.log (X i) := Real.log_pos hXi1
      have hcard := h9 (X i) (hYX.trans (hXge i)) ρ hρ
      have hbXi : 0 < b * X i := by positivity
      calc c / (2 * b * Real.log Y) ≤ c / (b * Real.log (X i)) := by
            apply div_le_div_of_nonneg_left hc.le (by positivity)
            nlinarith
        _ = (c * X i / Real.log (X i)) * (1 / (b * X i)) := by field_simp
        _ ≤ (rough9 a b (X i) ρ).card * (1 / (b * X i)) := by gcongr
        _ = ∑ s ∈ rough9 a b (X i) ρ, 1 / (b * X i) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ms (rough9 a b (X i) ρ) := by
            refine sum_le_sum fun s hs => ?_
            obtain ⟨⟨h1, h2⟩, -⟩ := hmem i s hs
            have : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) h1
            rw [← hbX] at h2
            exact one_div_le_one_div_of_le this h2
    have hn2 : τ * Real.log Y / (2 * Real.log r) ≤ n := by
      have h1 := Nat.lt_floor_add_one (τ * Real.log Y / Real.log r)
      rw [← hn] at h1
      have h2 : 1 ≤ τ * Real.log Y / (2 * Real.log r) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : τ * Real.log Y / Real.log r = 2 * (τ * Real.log Y / (2 * Real.log r)) := by
        field_simp
      linarith
    rw [hsum]
    calc c / (4 * b * Real.log r) * τ
        = τ * Real.log Y / (2 * Real.log r) * (c / (2 * b * Real.log Y)) := by field_simp; ring
      _ ≤ n * (c / (2 * b * Real.log Y)) := by gcongr
      _ = ∑ i ∈ range n, c / (2 * b * Real.log Y) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hterm

/-- **Lemma 11**, block at `z` (Lemma 10 with `Y = z^100`, `τ = 1`). -/
theorem L11 : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s ∧ s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s) ∧
      cS ≤ ms S := by
  obtain ⟨cS, hcS, h⟩ := L10
  obtain ⟨Y0, hY0⟩ := h 1 one_pos le_rfl
  refine ⟨cS, hcS, max Y0 2, fun z hz ρ hρ => ?_⟩
  have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
  have hz1 : 1 ≤ z := by linarith
  have hzY : Y0 ≤ z ^ 100 := ((le_max_left _ _).trans hz).trans (le_self_pow₀ hz1 (by norm_num))
  obtain ⟨S, hS, hm⟩ := hY0 (z ^ 100) hzY ρ hρ
  refine ⟨S, fun s hs => ?_, by linarith⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS s hs
  refine ⟨lt_of_lt_of_le ?_ h3, ?_, ?_, h1, h2, h3⟩
  · exact lt_self_pow₀ (by linarith) (by norm_num)
  · rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul] at h4
    exact h4
  · have : (z ^ 100) ^ (1 / 100 : ℝ) = z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rwa [this] at h5

end E424
end

theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1.H1 := by
  refine ⟨?_, E424.L10, E424.L11⟩
  obtain ⟨α, hα, hα1, x0, hx0, h⟩ := E424.L3
  refine ⟨α, hα, hα1, x0, hx0, fun x hx => ?_⟩
  have hx' := h x hx
  simp only [E424.AIoc, E424.A, Nat.floor_zero] at hx'
  convert hx'
  all_goals congr!
