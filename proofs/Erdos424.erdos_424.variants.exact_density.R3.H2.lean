import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

This file combines the dependencies of the final density argument, including the affine-map
construction based on Korsky's interval coding, the large sieve, and the
positive-density estimate for rough elements. It takes the logarithmic
window estimate as a hypothesis and converts it to the desired limit.
Changes include local adaptations of continuity and extensionality proofs
and a direct identification of the finite count below n.
-/

section
/-!
# Erdős 424: definitions used by the tools
-/

open Finset

namespace E424

/-- `n^{-it}` as `exp(-(t log n) i)`. -/
noncomputable def nit (n : ℕ) (t : ℝ) : ℂ := Complex.exp (-(t * Real.log n : ℝ) * Complex.I)

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- Every prime factor of `n` exceeds `z`. (`0` is never rough for `z ≥ 2`, `1` always is.) -/
def Rough (z : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- The primes of `(u, v]` (`0 ≤ u`). -/
noncomputable def primesIoc (u v : ℝ) : Finset ℕ := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime

/-- The triangle kernel `ψ_Q(u) = Q (1 - Q|u|)_+`. -/
noncomputable def tri (Q u : ℝ) : ℝ := Q * max 0 (1 - Q * |u|)

end E424
end

section
/-!
# Input, part 1: the generated set, and affine maps that preserve it

Independent of any other formalisation. `Gen` is the inductive form of `Erdos424.generatedSet`.
`IsMap Q c` says that `x ↦ Q x - c` maps `{x ∈ A | 14 < x}` into itself.
-/


namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 3: the controlled subdivision process

A *node* is a pair `(ν, N)`: an exponent vector `ν` with slope `Q = 2^e2 3^e3 5^e5 7^e7`, and `N : ℕ`.
It stands for the interval `[N, N+1) / (36 Q)`, for the state (cell) `N % 36`, and for the affine map
`x ↦ Q x - N / 36` (floor). One step picks the letter `a = act ν (N % 36)` and cuts the interval into
`a` equal parts: the children are `(ν · a, a N + r)`, `r < a`.
-/

open Finset

namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 4: the finite certificate

`U κ j` are the weights of the six exponential potentials, `z = 51/50`, `lam = 2499/2500`.
`cert` is the one-step drift inequality with denominators cleared. The data were found with
`docs/input-certificate.py`, which checks them too.
-/

open Finset

namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 5: one step of the process (elementary identities)
-/

open Finset

namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 6: the potential and its drift
-/

open Finset

namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 7: the stopped tree
-/

open Finset

namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 8: many maps of one slope
-/

open Finset

namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 9: exact slopes `q ^ n`, and the interface used downstream

`inputK` has the statement of `E424.inputK`, with `q` from this file. `lower_density` is `E424.L3`.
-/

open Finset

namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Input, part 2: words (needed downstream by `S2.L2` and `RoughElements/L6`)

`eval w x` applies the maps `y ↦ a y - 1`, first letter first. `evalInt` is the same over `ℤ`.
-/


namespace E424.Inp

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

end E424.Inp
end

section
/-!
# Erdős 424, natural density 2/3: definitions and basic API

Blueprint: `density-proof-v2.md` with the corrections of `E424/PLAN.md`.

Conventions.
* A window `W : Win` is a pair of real endpoints `lo < hi` and stands for the integers of `(lo, hi]`.
  All averages are log-weighted and normalised by `W.len = log (hi / lo)`, so the normaliser is
  invariant under dilation and additive under concatenation.
* `ind p` is the real 0/1 indicator of a proposition.
* Constants: `θ = 1/100`, `C0 = 200`.  `K2 = (log lo)^C2` with `C2 = 200000`.
-/

open Finset

namespace E424

/- ## The sets -/

/-- The set of the problem, on formal-conjectures' definition. -/
def A : Set ℕ := Erdos424.generatedSet

/-- `U = {n ≥ 1 : n ≢ 1 mod 3}`. -/
def U : Set ℕ := {n | 1 ≤ n ∧ n % 3 ≠ 1}

/-- `B = U \ A`. -/
def B : Set ℕ := U \ A

open Classical in
/-- Real indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

/-- `f = 1_B`. -/
noncomputable def f (n : ℕ) : ℝ := ind (n ∈ B)

/-- `F z = f (3 z)`. -/
noncomputable def F (n : ℕ) : ℝ := f (3 * n)

/-- Bridge to the inductive form of membership. -/
theorem mem_A_iff (n : ℕ) : n ∈ A ↔ Inp.Gen n := Inp.mem_iff n

theorem mul_sub_one_mem_A {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : a * b - 1 ∈ A := by
  rw [mem_A_iff] at *; exact .mul_sub_one ha hb hab

theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_true (Or.inl hp), ind_true hp]; linarith [ind_nonneg q]
  · rw [ind_false hp, zero_add]; exact ind_mono fun h => h.resolve_left hp
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem f_nonneg (n : ℕ) : 0 ≤ f n := ind_nonneg _
theorem f_le_one (n : ℕ) : f n ≤ 1 := ind_le_one _
theorem F_nonneg (n : ℕ) : 0 ≤ F n := ind_nonneg _
theorem F_le_one (n : ℕ) : F n ≤ 1 := ind_le_one _
theorem f_eq_zero_or_one (n : ℕ) : f n = 0 ∨ f n = 1 := by
  by_cases h : n ∈ B
  · exact Or.inr (ind_true h)
  · exact Or.inl (ind_false h)

/- ## Windows -/

/-- A window: real endpoints, standing for the integers of `(lo, hi]`. -/
structure Win where
  lo : ℝ
  hi : ℝ

namespace Win

/-- Logarithmic length. -/
noncomputable def len (W : Win) : ℝ := Real.log (W.hi / W.lo)

/-- The integers of `(lo, hi]` (for `0 ≤ lo`). -/
noncomputable def pts (W : Win) : Finset ℕ := Ioc ⌊W.lo⌋₊ ⌊W.hi⌋₊

/-- `∑_{lo < n ≤ hi} g n / n`. -/
noncomputable def sum (W : Win) (g : ℕ → ℝ) : ℝ := ∑ n ∈ W.pts, g n / n

/-- The log-weighted average `E_W g`. -/
noncomputable def E (W : Win) (g : ℕ → ℝ) : ℝ := W.sum g / W.len

/-- `μ_W`. -/
noncomputable def mu (W : Win) (S : Set ℕ) : ℝ := W.E fun n => ind (n ∈ S)

/-- `W / c`. -/
noncomputable def div (W : Win) (c : ℝ) : Win := ⟨W.lo / c, W.hi / c⟩

/-- `D_W h = μ_W {n : F (n + h) ≠ F n}`. -/
noncomputable def D (W : Win) (h : ℕ) : ℝ := W.E fun n => ind (F (n + h) ≠ F n)

/-- The size of all boundary effects: `edge W = (log lo)^(-1/3)`. -/
noncomputable def edge (W : Win) : ℝ := Real.log W.lo ^ (-(1/3) : ℝ)

/-- The class `𝓦(N)` of windows of ratio `η` (with `lo ≥ 3` built in). -/
structure Adm (η N : ℝ) (W : Win) : Prop where
  three_le : 3 ≤ W.lo
  lo_lt : W.lo < W.hi
  le_lo : N ≤ W.lo
  le_len : η * Real.log W.lo ≤ W.len
  len_le : W.len ≤ 8 * η * Real.log W.lo

variable {W : Win} {g g' : ℕ → ℝ}

theorem mem_pts (h0 : 0 ≤ W.lo) (h : 0 ≤ W.hi) {n : ℕ} :
    n ∈ W.pts ↔ W.lo < n ∧ (n : ℝ) ≤ W.hi := by
  rw [pts, mem_Ioc, Nat.le_floor_iff h, Nat.floor_lt h0]

theorem lo_lt_of_mem_pts {n : ℕ} (h0 : 0 ≤ W.lo) (hn : n ∈ W.pts) : W.lo < n :=
  (Nat.floor_lt h0).mp (mem_Ioc.mp hn).1

theorem sum_add : W.sum (fun n => g n + g' n) = W.sum g + W.sum g' := by
  simp only [sum, add_div, sum_add_distrib]

theorem sum_sub : W.sum (fun n => g n - g' n) = W.sum g - W.sum g' := by
  simp only [sum, sub_div, sum_sub_distrib]

theorem sum_const_mul (c : ℝ) : W.sum (fun n => c * g n) = c * W.sum g := by
  simp only [sum, mul_div_assoc, mul_sum]

theorem sum_finset_sum {ι : Type*} (s : Finset ι) (G : ι → ℕ → ℝ) :
    W.sum (fun n => ∑ i ∈ s, G i n) = ∑ i ∈ s, W.sum (G i) := by
  simp only [sum, sum_div]; exact Finset.sum_comm

theorem sum_mono (h : ∀ n ∈ W.pts, g n ≤ g' n) : W.sum g ≤ W.sum g' :=
  sum_le_sum fun n hn => div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg n)

theorem sum_nonneg (h : ∀ n ∈ W.pts, 0 ≤ g n) : 0 ≤ W.sum g :=
  Finset.sum_nonneg fun n hn => div_nonneg (h n hn) (Nat.cast_nonneg n)

theorem sum_congr (h : ∀ n ∈ W.pts, g n = g' n) : W.sum g = W.sum g' :=
  Finset.sum_congr rfl fun n hn => by rw [h n hn]

theorem abs_sum_le : |W.sum g| ≤ W.sum fun n => |g n| := by
  unfold sum
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
  rw [abs_div, Nat.abs_cast]

theorem sum_concat {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Win.mk a b).sum g + (Win.mk b c).sum g = (Win.mk a c).sum g := by
  simp only [sum, pts]
  rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hab) (Nat.floor_mono hbc)]

theorem len_concat {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (Win.mk a b).len + (Win.mk b c).len = (Win.mk a c).len := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  simp only [len]
  rw [Real.log_div hb.ne' ha.ne', Real.log_div hc.ne' hb.ne', Real.log_div hc.ne' ha.ne']; ring

theorem len_div {c : ℝ} (hc : c ≠ 0) : (W.div c).len = W.len := by
  simp only [len, div]; rw [div_div_div_cancel_right₀ hc]

theorem E_add : W.E (fun n => g n + g' n) = W.E g + W.E g' := by
  simp only [E, sum_add, add_div]

theorem E_sub : W.E (fun n => g n - g' n) = W.E g - W.E g' := by
  simp only [E, sum_sub, sub_div]

theorem E_const_mul (c : ℝ) : W.E (fun n => c * g n) = c * W.E g := by
  simp only [E, sum_const_mul, mul_div_assoc]

theorem E_mono (hL : 0 ≤ W.len) (h : ∀ n ∈ W.pts, g n ≤ g' n) : W.E g ≤ W.E g' :=
  div_le_div_of_nonneg_right (sum_mono h) hL

theorem E_nonneg (hL : 0 ≤ W.len) (h : ∀ n ∈ W.pts, 0 ≤ g n) : 0 ≤ W.E g :=
  div_nonneg (sum_nonneg h) hL

theorem sum_eq_E_mul (hL : 0 < W.len) : W.sum g = W.E g * W.len := by
  unfold E; rw [div_mul_cancel₀ _ hL.ne']

namespace Adm

variable {η N : ℝ} (h : Adm η N W)

include h
theorem lo_pos : 0 < W.lo := by linarith [h.three_le]

theorem one_lt_log : 1 < Real.log W.lo := by
  rw [Real.lt_log_iff_exp_lt h.lo_pos]
  linarith [h.three_le, Real.exp_one_lt_d9]

theorem len_pos (hη : 0 < η) : 0 < W.len := by
  have := h.one_lt_log
  have := h.le_len
  nlinarith

theorem mono {N' : ℝ} (hN : N' ≤ N) : Adm η N' W :=
  ⟨h.three_le, h.lo_lt, hN.trans h.le_lo, h.le_len, h.len_le⟩

theorem hi_pos : 0 < W.hi := h.lo_pos.trans h.lo_lt

omit h in
/-- Dilating a window of ratio at most `tη` stays in the class as long as `log (lo / c)` keeps at least
the proportion `t / 8` of `log lo`. -/
theorem div {t c : ℝ} (hη : 0 ≤ η) (h : Adm η N W) (ht : W.len ≤ t * η * Real.log W.lo) {N' : ℝ}
    (hc : 1 ≤ c) (h3 : 3 ≤ W.lo / c) (hN : N' ≤ W.lo / c)
    (hlog : t / 8 * Real.log W.lo ≤ Real.log (W.lo / c)) : Adm η N' (W.div c) := by
  have hc0 : 0 < c := by linarith
  have hlo := h.lo_pos
  refine ⟨h3, div_lt_div_of_pos_right h.lo_lt hc0, hN, ?_, ?_⟩
  · rw [len_div hc0.ne']
    refine le_trans ?_ h.le_len
    refine mul_le_mul_of_nonneg_left ?_ hη
    exact Real.log_le_log (by change 0 < W.lo / c; positivity) (div_le_self hlo.le hc)
  · rw [len_div hc0.ne']
    refine ht.trans ?_
    change _ ≤ 8 * η * Real.log (W.lo / c)
    nlinarith

end Adm
end Win

/- ## Divisor families -/

/-- `m_S = ∑ 1/s`. -/
noncomputable def ms (S : Finset ℕ) : ℝ := ∑ s ∈ S, 1 / (s : ℝ)

/-- `r_S n = #{s ∈ S : s ∣ n}`, as a real number. -/
noncomputable def rc (S : Finset ℕ) (n : ℕ) : ℝ := ((S.filter (· ∣ n)).card : ℝ)

/-- A θ-family at `z` (`C0 = 200`). -/
def IsFam (z : ℝ) (S : Finset ℕ) : Prop := ∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s

/-- `T` is a union of `J` θ-families ("blocks") at `z_0, z_1 ≥ z_0^200, ...`.
A single family is the case `J = 1`. -/
def IsBlocks (J : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (z : ℕ → ℝ) (S : ℕ → Finset ℕ), (∀ j < J, 3 ≤ z j ∧ IsFam (z j) (S j)) ∧
    (∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) ∧ T = (range J).biUnion S

/-- The macroscopic family of Lemma 10: `S ⊂ A ∩ [Y, Y^{1+τ}]`, `s ≡ ρ mod 54`, `Y^{1/100}`-rough,
of mass at least `c τ`. -/
structure MacroFam (c τ Y : ℝ) (ρ : ℕ) (S : Finset ℕ) : Prop where
  mem : ∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y ≤ s ∧ (s : ℝ) ≤ Y ^ (1 + τ) ∧ Rough (Y ^ (1 / 100 : ℝ)) s
  mass : c * τ ≤ ms S

/-- The block of Lemma 11 at `z`. -/
structure BlockFam (c z : ℝ) (ρ : ℕ) (S : Finset ℕ) : Prop where
  fam : IsFam z S
  mem : ∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s
  mass : c ≤ ms S

theorem ms_nonneg (S : Finset ℕ) : 0 ≤ ms S := Finset.sum_nonneg fun _ _ => by positivity
theorem rc_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ rc S n := Nat.cast_nonneg _

theorem rc_eq_sum (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S, if s ∣ n then (1 : ℝ) else 0 := by
  rw [rc, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]

theorem rc_eq_sum' (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S with s ∣ n, (1 : ℝ) := by
  rw [rc, Finset.sum_const, nsmul_eq_mul, mul_one]

/- ## The exceptional sets of section 5 -/

/-- `E_s = {y ∈ U : f y ≠ f (s y - 1)}`. -/
def Es (s : ℕ) : Set ℕ := {y | y ∈ U ∧ f y ≠ f (s * y - 1)}
def G1 : Set ℕ := {w | w ∈ U ∧ F w ≠ f w}
def G2 : Set ℕ := {z | F (2 * z) ≠ F z}
def G3 : Set ℕ := {z | F (3 * z) ≠ F z}

/-- `#{s ∈ S : s ∣ n, F n ≠ F (n / s)}`. -/
noncomputable def badCount (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ s ∈ S with s ∣ n, ind (F n ≠ F (n / s))

/-- `∑_{s ∣ n} |F n - F (n / s)|`; equal to `badCount` since `F` is 0/1 valued. -/
theorem badCount_eq (S : Finset ℕ) (n : ℕ) :
    badCount S n = ∑ s ∈ S with s ∣ n, |F n - F (n / s)| := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases f_eq_zero_or_one (3 * n) with h | h <;>
  rcases f_eq_zero_or_one (3 * (n / s)) with h' | h' <;>
  simp [F, h, h', ind]

/- ## Dirichlet polynomials (sections 7, 8) -/

/-- Smooth dyadic partition of unity on the log scale: supported in `[1,4]`, values in `[0,1]`,
`∑_k gw (x / 2^k) = 1` for `x > 0`. -/
noncomputable def gw (x : ℝ) : ℝ :=
  if 0 < x then Real.smoothTransition (Real.logb 2 x) - Real.smoothTransition (Real.logb 2 x - 1)
  else 0

/-- `F_N(t) = ∑ gw(n/N) F(n) n^{-1-it}`, any real `N > 0`. -/
noncomputable def Fp (N t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((gw (n / N) * F n / n : ℝ) : ℂ) * nit n t

/-- `Err_N^S(t) = F_N(t) - m_S^{-1} ∑_{s ∈ S} s^{-1-it} F_{N/s}(t)`. -/
noncomputable def Err (S : Finset ℕ) (N t : ℝ) : ℂ :=
  Fp N t - ((ms S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp (N / s) t

/-- `𝒩(W)`: the exponents `k` with `[N/4, 16 N] ⊂ [lo, hi]`, `N = 2^k`. -/
noncomputable def Win.dy (W : Win) : Finset ℕ :=
  (range (⌈W.hi⌉₊ + 1)).filter fun k => 4 * W.lo ≤ 2 ^ k ∧ 16 * 2 ^ k ≤ W.hi

/-- `C2 = 200000`. -/
def C2 : ℕ := 200000

/-- `K2 = (log lo)^C2`. -/
noncomputable def K2 (lo : ℝ) : ℝ := Real.log lo ^ C2

/-- `H1 = K2^C0`. -/
noncomputable def H1 (lo : ℝ) : ℝ := K2 lo ^ 200

/-- `ξ = K2^{ϖ/2} = (log lo)^100` (`ϖ = 1/1000`). -/
noncomputable def xi (lo : ℝ) : ℝ := Real.log lo ^ 100

/-- The cell polynomial `P_v(t)`, the sum over `s ∈ S` with `⌊ξ log s⌋ = v`. -/
noncomputable def Pv (lo : ℝ) (S : Finset ℕ) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ s ∈ S with ⌊xi lo * Real.log (s : ℕ)⌋₊ = v, ((1 / s : ℝ) : ℂ) * nit s t

/-- `𝒰`: some cell polynomial exceeds `K2^{-ϖ} = (log lo)^{-200}`. -/
def Ubad (lo : ℝ) (S : Finset ℕ) : Set ℝ := {t | ∃ v, (Real.log lo ^ 200)⁻¹ < ‖Pv lo S v t‖}

/-- `Band_N = {N^0.58 ≤ |t| ≤ N / H1}`. -/
def Band (lo N : ℝ) : Set ℝ := {t | N ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ N / H1 lo}

/-- `|t| ≤ N / H1`. -/
def Low (lo N : ℝ) : Set ℝ := Set.Icc (-(N / H1 lo)) (N / H1 lo)

/-- `F̄(x) = ∑_n F(n)/n ψ_Q(x - log n)`; for `Q ≥ 1` all nonzero terms have `n ≤ e^{x+1}`. -/
noncomputable def Fb (Q x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊Real.exp (x + 1)⌋₊, F n / n * tri Q (x - Real.log n)

/-- `Q = lo^0.59`. -/
noncomputable def Qs (lo : ℝ) : ℝ := lo ^ (0.59 : ℝ)

/-- `∫_{log lo + 3}^{log hi - 3} |F(⌊e^x⌋) - F̄(x)|² dx`, the quantity of Proposition G. -/
noncomputable def L2err (W : Win) : ℝ :=
  ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (F ⌊Real.exp x⌋₊ - Fb (Qs W.lo) x) ^ 2

end E424
end

section
/-!
# Section 2: the input, Lemmas 2-4

Everything here is proved; the logarithmic form of Lemma 3 is in `E424/Setup/L3log.lean`.
-/

open Finset

namespace E424

/-- **Lemma 2.** Words map `A ∩ (14, ∞)` into `A`. -/
theorem L2 {x : ℕ} (hx : x ∈ A) (h14 : 14 < x) (w : List ℕ)
    (hw : ∀ a ∈ w, Inp.Letter a) : Inp.eval w x ∈ A := by
  rw [mem_A_iff] at *
  exact Inp.eval_gen hx h14 w hw

/-- **Input K** in the form used: in every `K + 1` consecutive exponents there is a *good* one. -/
theorem inputK : ∃ κ > (0 : ℝ), κ ≤ 1 ∧ ∃ K : ℕ, ∀ M : ℕ, 0 < M → ∃ n, M ≤ n ∧ n ≤ M + K ∧
    ∃ 𝒞 : Finset ℕ, κ * (Inp.q ^ n : ℕ) ≤ 𝒞.card ∧ ∀ c ∈ 𝒞, 0 < c ∧ c < Inp.q ^ n ∧
      ∀ x ∈ A, 14 < x → Inp.q ^ n * x - c ∈ A :=
  Inp.inputK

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

/-- **Lemma 4**, `A ⊂ U`. -/
theorem A_subset_U : A ⊆ U := by
  intro n hn
  rw [mem_A_iff] at hn
  induction hn with
  | two => exact ⟨by norm_num, by norm_num⟩
  | three => exact ⟨by norm_num, by norm_num⟩
  | @mul_sub_one a b _ _ hab iha ihb =>
      obtain ⟨ha1, ha⟩ := iha
      obtain ⟨hb1, hb⟩ := ihb
      have h2 : 2 ≤ a * b := by
        rcases Nat.lt_or_gt_of_ne hab with h | h <;> nlinarith
      refine ⟨by omega, fun h => ?_⟩
      have h3 : a * b % 3 = 2 := by omega
      rw [Nat.mul_mod] at h3
      have : a % 3 = 0 ∨ a % 3 = 2 := by omega
      have : b % 3 = 0 ∨ b % 3 = 2 := by omega
      rcases ‹a % 3 = 0 ∨ a % 3 = 2› with h | h <;> rcases ‹b % 3 = 0 ∨ b % 3 = 2› with h' | h' <;>
        simp [h, h'] at h3

/-- **Lemma 4**, `f (s y - 1) ≤ f y`. -/
theorem L4 {s y : ℕ} (hs : s ∈ A) (hy : y ∈ U) (hne : s ≠ y) : f (s * y - 1) ≤ f y := by
  refine ind_mono fun h => ⟨hy, fun hyA => h.2 (mul_sub_one_mem_A hs hyA hne)⟩

theorem f_eq_zero_of_not_U {n : ℕ} (h : n ∉ U) : f n = 0 := ind_false fun hB => h hB.1
theorem f_eq_zero_of_mem_A {n : ℕ} (h : n ∈ A) : f n = 0 := ind_false fun hB => hB.2 h

theorem two_mem : 2 ∈ A := (mem_A_iff 2).mpr .two
theorem three_mem : 3 ∈ A := (mem_A_iff 3).mpr .three
theorem nine_mem : 9 ∈ A := (mem_A_iff 9).mpr Inp.Gen.nine
theorem mem_84 : 84 ∈ A := mul_sub_one_mem_A (a := 5) (b := 17)
  ((mem_A_iff 5).mpr Inp.Gen.five) ((mem_A_iff 17).mpr Inp.Gen.seventeen)
  (by norm_num)

/-- For `s ≡ 2 mod 3` the map `y ↦ s y - 1` preserves membership in `U` both ways. -/
theorem mem_U_iff_of_mod {s y : ℕ} (hs : s % 3 = 2) (hy : 1 ≤ y) : s * y - 1 ∈ U ↔ y ∈ U := by
  have h : s * y % 3 = 2 * (y % 3) % 3 := by rw [Nat.mul_mod, hs]
  have h1 : 2 ≤ s := by omega
  have h2 : 2 ≤ s * y := by nlinarith
  simp only [U, Set.mem_ofPred_eq]
  omega

end E424
end

section
/-!
# Section 3 of v2: L6

Words of affine maps `x ↦ a x - 1` with `a ∈ {2, 3}`. A block `[3, 2]` is `U1 : x ↦ 6x - 3`, a block
`[2, 3]` is `V1 : x ↦ 6x - 4`. A word of `k` blocks has slope `6^k`; its offset is read off the exponents.
-/

open Finset

namespace E424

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
      cases bb 0 <;> simp [evalInt, L6c] <;> ring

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
      by_cases he : e ∈ L6T P t <;> simp [L6bb, L6c, he]
      ring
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

end E424
end

section
/-!
# Section 3 of v2: L7
-/

open Finset

namespace E424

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

end E424
end

section
/-!
# Erdős 424: tool T1. Absolute existential constants; Mathlib only.

Gallagher's proof: Sobolev's inequality on disjoint intervals around the points, then Parseval.
-/

open Finset MeasureTheory

namespace E424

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

theorem continuous_ee' : Continuous ee := by simpa using continuous_ee 1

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

end LS

open LS in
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

end E424
end

section
/-!
# Auxiliary lemmas for Lemma 8: additive characters, reduced fractions, the two large sieve sums
-/

open Finset

namespace E424.LS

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

end E424.LS
end

section
/-!
# Section 3 of v2: L8
-/

open Finset

namespace E424

namespace LS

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

end E424
end

section
/-!
# Erdős 424: helpers for tool T10 (Mertens). Mathlib only.

Chain. `Pn n = ∑_{p ≤ n} log p / p = log n + O(1)` from Legendre's formula and Chebyshev's
`θ x ≤ log 4 · x`. Abel summation with `f t = (log t)⁻¹` then gives
`∑_{u<p≤v} 1/p = log (log v / log u) + O(1 / log u)`. The product bounds follow from
`1 + x ≤ exp x` applied to each factor.
-/

open Finset MeasureTheory

namespace E424.T10Aux

/-- The weight `log k / k` at primes, `0` elsewhere. -/
noncomputable def cw (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0

/-- `Pn n = ∑_{k ≤ n} cw k = ∑_{p ≤ n} log p / p`. -/
noncomputable def Pn (n : ℕ) : ℝ := ∑ k ∈ Icc 0 n, cw k

/-- Sum of `8 k^{-7/4}`, which bounds `∑_p log p / (p (p-1))`. -/
noncomputable def K0 : ℝ := ∑' k : ℕ, 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹

lemma K0_nonneg : 0 ≤ K0 :=
  tsum_nonneg fun k => mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))

lemma Pn_eq_filter (n : ℕ) : Pn n = ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / p := by
  unfold Pn cw
  rw [Finset.sum_filter]

/-! ## Factorials -/

lemma log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hl := Real.log_le_log (div_pos (pow_pos hn' n) hf) h
  rw [Real.log_div (pow_pos hn' n).ne' hf.ne', Real.log_pow, Real.log_exp] at hl
  linarith

lemma log_factorial_le (n : ℕ) : Real.log n.factorial ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have := Real.log_le_log hf h
  rwa [Real.log_pow] at this

lemma log_factorial_eq (n : ℕ) : Real.log n.factorial =
    ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [Real.log_nat_eq_sum_factorization]
  simp [Finsupp.sum, Nat.support_factorization]

/-- `p ≤ n` gives `⌊n/p⌋ ≤ v_p(n!)`. -/
lemma nat_div_le_factorization {p n : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (n := n) (b := Nat.log p n + 2) (by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma primes_subset_primeFactors (n : ℕ) :
    (Icc 0 n).filter Nat.Prime ⊆ n.factorial.primeFactors := by
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [Nat.mem_primeFactors]
  exact ⟨hp.2, (hp.2.dvd_factorial).mpr hp.1.2, n.factorial_ne_zero⟩

lemma primeFactors_subset_primes (n : ℕ) :
    n.factorial.primeFactors ⊆ (Icc 0 n).filter Nat.Prime := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp, hdvd, -⟩ := hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨Nat.zero_le _, (hp.dvd_factorial).mp hdvd⟩, hp⟩

/-! ## Discrete Mertens bounds for `Pn` -/

/-- Lower bound on `log n!` from `v_p(n!) ≥ ⌊n/p⌋`. -/
lemma weighted_le_log_factorial (n : ℕ) :
    ∑ p ∈ (Icc 0 n).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p ≤ Real.log n.factorial := by
  rw [log_factorial_eq]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (primes_subset_primeFactors n) ?_)
  · apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast nat_div_le_factorization hp.2
    have h2 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have hm := Nat.mod_lt n hp.2.pos
      have : (n : ℝ) < (p : ℝ) * (n / p : ℕ) + p := by
        have hd := Nat.div_add_mod n p
        have : n < p * (n / p) + p := by omega
        exact_mod_cast this
      rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
      nlinarith
    have h3 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    exact mul_le_mul_of_nonneg_right (h2.trans h1) h3
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- `Pn n ≤ log n + log 4`. -/
lemma Pn_le (n : ℕ) : Pn n ≤ Real.log n + Real.log 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Pn, cw]
    exact Real.log_nonneg (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := weighted_le_log_factorial n
  have h2 := log_factorial_le n
  have h3 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn'.le
  have htheta : ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  have hsplit : ∑ p ∈ (Icc 0 n).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * Pn n - Chebyshev.theta n := by
    rw [← htheta, Pn_eq_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at h1
  have h4 : (n : ℝ) * Pn n ≤ (n : ℝ) * (Real.log n + Real.log 4) := by
    rw [mul_add]
    rw [mul_comm (Real.log 4)] at h3
    linarith
  exact le_of_mul_le_mul_left h4 hn'

lemma log_div_le_rpow (k : ℕ) (hk : 2 ≤ k) :
    Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k := by linarith
  have hden : (0 : ℝ) < k * ((k : ℝ) - 1) := mul_pos hpos (by linarith)
  have hr : 0 < (k : ℝ) ^ ((7 : ℝ) / 4) := Real.rpow_pos_of_pos hpos _
  have hlog : Real.log k ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div hpos.le (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [show (k : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * (k : ℝ) ^ ((1 : ℝ) / 4) by ring]
      at h
  have hmul : (k : ℝ) ^ ((7 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_add hpos, show (7 : ℝ) / 4 + 1 / 4 = 2 by norm_num, Real.rpow_two]
  have key : Real.log k * (k : ℝ) ^ ((7 : ℝ) / 4) ≤ 8 * (k * ((k : ℝ) - 1)) := by
    calc Real.log k * (k : ℝ) ^ ((7 : ℝ) / 4)
        ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((7 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hlog hr.le
      _ = 4 * ((k : ℝ) ^ ((7 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 4 * (k : ℝ) ^ 2 := by rw [hmul]
      _ ≤ 8 * (k * ((k : ℝ) - 1)) := by nlinarith
  rw [div_le_iff₀ hden]
  have e : 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ * (k * ((k : ℝ) - 1))
      = (8 * (k * ((k : ℝ) - 1))) / (k : ℝ) ^ ((7 : ℝ) / 4) := by ring
  rw [e, le_div_iff₀ hr]
  exact key

/-- `∑_{p ≤ n} log p / (p (p-1)) ≤ K0`. -/
lemma sum_log_div_le (n : ℕ) :
    ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ K0 := by
  have hsum : Summable (fun k : ℕ => 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 8
  have hnn : ∀ k : ℕ, 0 ≤ 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := fun k => by positivity
  calc ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime, 8 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        exact log_div_le_rpow p (Nat.Prime.two_le (Finset.mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ Icc 0 n, 8 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hnn k)
    _ ≤ K0 := hsum.sum_le_tsum _ (fun k _ => hnn k)

/-- `log n! ≤ n P(n) + n K0` via Legendre's `v_p(n!) ≤ n/(p-1)`. -/
lemma log_factorial_le_Pn (n : ℕ) : Real.log n.factorial ≤ n * Pn n + n * K0 := by
  rw [log_factorial_eq]
  calc ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime, (n.factorial.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg (primeFactors_subset_primes n)
          (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime,
          (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        have hp1 : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
        have hle : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
          have h := Nat.factorization_factorial_le_div_pred hpp n
          calc (n.factorial.factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h
            _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
            _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [hcast]
        have hid : (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))
            = (n : ℝ) / ((p : ℝ) - 1) * Real.log p := by
          field_simp
          ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg p)
    _ = n * Pn n + n * ∑ p ∈ (Icc 0 n).filter Nat.Prime,
          Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Pn_eq_filter]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ n * Pn n + n * K0 := by
        have := sum_log_div_le n
        gcongr

/-- Lower bound `log n - 1 - K0 ≤ Pn n` from `n log n - n ≤ log n!` and `log n! ≤ n Pn n + n K0`. -/
lemma log_sub_le_Pn (n : ℕ) : Real.log n - 1 - K0 ≤ Pn n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Pn, cw]
    linarith [K0_nonneg]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := log_factorial_ge n
  have h2 := log_factorial_le_Pn n
  have h3 : (n : ℝ) * (Real.log n - 1 - K0) = n * Real.log n - n - n * K0 := by ring
  have h4 : (n : ℝ) * (Real.log n - 1 - K0) ≤ n * Pn n := by linarith
  exact le_of_mul_le_mul_left h4 hn'

/-- `|Pn n - log n| ≤ log 4 + 1 + |K0|` for every `n`. -/
lemma Pn_abs_le (n : ℕ) : |Pn n - Real.log n| ≤ Real.log 4 + 1 + |K0| := by
  have h1 := Pn_le n
  have h2 := log_sub_le_Pn n
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le K0, le_abs_self K0, abs_nonneg K0]

/-! ## Pn bounded on the real line -/

/-- `|Pn ⌊t⌋ - log t| ≤ K` for all `t ≥ 1`. -/
lemma Pn_floor_bound : ∃ K, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → |Pn ⌊t⌋₊ - Real.log t| ≤ K := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 4 + 1 + |K0| + Real.log 2, by linarith [abs_nonneg K0], fun t ht => ?_⟩
  have hf : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlt : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hfpos : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hf
  have hlog1 : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log (by linarith) hfl
  have hlog2 : Real.log t ≤ Real.log ⌊t⌋₊ + Real.log 2 := by
    have h2f : t ≤ 2 * (⌊t⌋₊ : ℝ) := by linarith
    have hpos : (0 : ℝ) < ⌊t⌋₊ := by linarith
    have := Real.log_le_log (by linarith) h2f
    rw [Real.log_mul (by norm_num) hpos.ne'] at this
    linarith
  have h1 := Pn_abs_le ⌊t⌋₊
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ## Abel summation -/

lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => (Real.log s)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
  (Real.hasDerivAt_log (by linarith : (0 : ℝ) < t).ne').inv (Real.log_pos ht).ne'

lemma continuousOn_inv_log_Ici {u : ℝ} (hu : 2 ≤ u) : ContinuousOn Real.log (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  exact (Real.continuousAt_log h0).continuousWithinAt

/-- The derivative `-t⁻¹ / (log t)^2` of `(log t)⁻¹`, continuous on `[u, ∞)`. -/
lemma continuousOn_g {u : ℝ} (hu : 2 ≤ u) :
    ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_inv₀ h0).neg).div ((Real.continuousAt_log h0).pow 2) (pow_ne_zero 2 hl)

lemma integral_g (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∫ t in Set.Ioc u v, -t⁻¹ / (Real.log t) ^ 2 = (Real.log v)⁻¹ - (Real.log u)⁻¹ := by
  have hint : IntervalIntegrable (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) MeasureTheory.volume u v :=
    ((continuousOn_g hu).mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (Real.log s)⁻¹)
      (f' := fun t => -t⁻¹ / (Real.log t) ^ 2)
      (fun x hx => hasDerivAt_inv_log (by rw [Set.uIcc_of_le huv] at hx; linarith [hx.1])) hint]

lemma integral_log_part (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Real.log t =
      -(Real.log (Real.log v) - Real.log (Real.log u)) := by
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun s => -Real.log (Real.log s))
      ((-x⁻¹ / (Real.log x) ^ 2) * Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    have hx1 : 1 < x := by linarith [hx.1]
    have hlx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    have h : HasDerivAt (fun y => -Real.log (Real.log y)) (-(x⁻¹ / Real.log x)) x :=
      ((Real.hasDerivAt_log hx0).log hlx).neg
    exact h.congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t)
      MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact ((continuousOn_g hu).mono Set.Icc_subset_Ici_self).mul
      ((continuousOn_inv_log_Ici hu).mono Set.Icc_subset_Ici_self)
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -Real.log (Real.log s))
      (f' := fun t => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) hderiv hint]
  ring

/-- The error term of Abel summation: `|∫ g (Pn - log)| ≤ K / log u`. -/
lemma integral_err_le {K : ℝ} (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v)
    (hK : ∀ t : ℝ, 1 ≤ t → |Pn ⌊t⌋₊ - Real.log t| ≤ K) :
    |∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)| ≤
      K * (Real.log u)⁻¹ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 1 le_rfl)
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hgI : IntegrableOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Ioc u v) :=
    ((continuousOn_g hu).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hbound_int : IntegrableOn (fun t : ℝ => K * -(-t⁻¹ / (Real.log t) ^ 2)) (Set.Ioc u v) :=
    (hgI.neg).const_mul K
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc u v)),
      ‖(-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)‖ ≤ K * -(-t⁻¹ / (Real.log t) ^ 2) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have hgnn : 0 ≤ -(-t⁻¹ / (Real.log t) ^ 2) := by
      rw [neg_div, neg_neg]
      exact div_nonneg (inv_nonneg.mpr ht0.le) (sq_nonneg _)
    have hgabs : |-t⁻¹ / (Real.log t) ^ 2| = -(-t⁻¹ / (Real.log t) ^ 2) :=
      abs_of_nonpos (by linarith)
    rw [Real.norm_eq_abs, abs_mul, hgabs, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK t ht1.le) hgnn
  calc |∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)|
      = ‖∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Ioc u v, K * -(-t⁻¹ / (Real.log t) ^ 2) :=
        MeasureTheory.norm_integral_le_of_norm_le hbound_int hae
    _ = K * ((Real.log u)⁻¹ - (Real.log v)⁻¹) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, integral_g u v hu huv]
        ring
    _ ≤ K * (Real.log u)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith [inv_nonneg.mpr hlv0.le]) hK0

/-- The Abel weights `(log k)⁻¹ * cw k` over `(⌊u⌋, ⌊v⌋]` are the primes' `1/p`. -/
lemma sum_Ioc_inv_eq (u v : ℝ) :
    ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (Real.log k)⁻¹ * cw k = ∑ p ∈ primesIoc u v, 1 / (p : ℝ) := by
  unfold primesIoc
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  unfold cw
  split_ifs with hk
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.two_le
    have hl : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hk0 : (k : ℝ) ≠ 0 := by intro h; linarith
    rw [← mul_div_assoc, inv_mul_cancel₀ hl]
  · simp

/-- Abel summation: `∑_{u<p≤v} 1/p` as boundary terms minus an integral against `Pn`. -/
lemma abel_sum_eq (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, 1 / (p : ℝ) =
      (Real.log v)⁻¹ * Pn ⌊v⌋₊ - (Real.log u)⁻¹ * Pn ⌊u⌋₊ -
        ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ := by
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hgcont : ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc u v) :=
    (continuousOn_g hu).mono Set.Icc_subset_Ici_self
  have hf_diff : ∀ t ∈ Set.Icc u v, DifferentiableAt ℝ (fun s => (Real.log s)⁻¹) t :=
    fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt
  have hint : IntegrableOn (deriv fun s => (Real.log s)⁻¹) (Set.Icc u v) := by
    refine IntegrableOn.congr_fun hgcont.integrableOn_Icc (fun t ht => ?_) measurableSet_Icc
    exact (hasDerivAt_inv_log (by linarith [ht.1])).deriv.symm
  have h := sum_mul_eq_sub_sub_integral_mul cw hu0 huv hf_diff hint
  beta_reduce at h
  have hR : ∫ t in Set.Ioc u v, deriv (fun s : ℝ => (Real.log s)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, cw k
      = ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht1 : 1 < t := by linarith [ht.1]
    rw [(hasDerivAt_inv_log ht1).deriv]
    rfl
  rw [sum_Ioc_inv_eq u v, hR] at h
  exact h

/-! ## Mertens for `∑_{u<p≤v} 1/p` -/

lemma mertens_bound : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    |∑ p ∈ primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤ C / Real.log u := by
  obtain ⟨K, hK0, hK⟩ := Pn_floor_bound
  refine ⟨3 * K, by linarith, fun u v hu huv => ?_⟩
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hgcont : ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc u v) :=
    (continuousOn_g hu).mono Set.Icc_subset_Ici_self
  have hglogI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) (Set.Ioc u v) :=
    ((hgcont.mul ((continuousOn_inv_log_Ici hu).mono Set.Icc_subset_Ici_self)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgPI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊) (Set.Ioc u v) :=
    (integrableOn_mul_sum_Icc cw (m := 0) (by linarith) hgcont.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgerrI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t))
      (Set.Ioc u v) :=
    (hgPI.sub hglogI).congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hsplit : ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ =
      (∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) +
        ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t) := by
    rw [← MeasureTheory.integral_add hglogI hgerrI]
    congr 1
    funext t
    ring
  have hE := integral_err_le (K := K) u v hu huv hK
  have hlogdiv : Real.log (Real.log v / Real.log u) = Real.log (Real.log v) - Real.log (Real.log u) :=
    Real.log_div hlv0.ne' hlu.ne'
  have hv1 : (Real.log v)⁻¹ * Real.log v = 1 := inv_mul_cancel₀ hlv0.ne'
  have hu1 : (Real.log u)⁻¹ * Real.log u = 1 := inv_mul_cancel₀ hlu.ne'
  have hbv : |(Real.log v)⁻¹ * (Pn ⌊v⌋₊ - Real.log v)| ≤ K * (Real.log u)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlv0)]
    have h1 := hK v (by linarith)
    have h2 : (Real.log v)⁻¹ ≤ (Real.log u)⁻¹ := inv_anti₀ hlu hlv
    calc (Real.log v)⁻¹ * |Pn ⌊v⌋₊ - Real.log v| ≤ (Real.log u)⁻¹ * K :=
          mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.mpr hlu.le)
      _ = K * (Real.log u)⁻¹ := mul_comm _ _
  have hbu : |(Real.log u)⁻¹ * (Pn ⌊u⌋₊ - Real.log u)| ≤ K * (Real.log u)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlu)]
    have h1 := hK u (by linarith)
    calc (Real.log u)⁻¹ * |Pn ⌊u⌋₊ - Real.log u| ≤ (Real.log u)⁻¹ * K :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlu.le)
      _ = K * (Real.log u)⁻¹ := mul_comm _ _
  rw [abel_sum_eq u v hu huv, hsplit, integral_log_part u v hu huv, hlogdiv]
  set E := ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t) with hEdef
  set bv := (Real.log v)⁻¹ * (Pn ⌊v⌋₊ - Real.log v) with hbvdef
  set bu := (Real.log u)⁻¹ * (Pn ⌊u⌋₊ - Real.log u) with hbudef
  have key : (Real.log v)⁻¹ * Pn ⌊v⌋₊ - (Real.log u)⁻¹ * Pn ⌊u⌋₊ -
      (-(Real.log (Real.log v) - Real.log (Real.log u)) + E) -
      (Real.log (Real.log v) - Real.log (Real.log u)) = bv - bu - E := by
    rw [hbvdef, hbudef]
    linear_combination hv1 - hu1
  rw [key, div_eq_mul_inv]
  have h3 : |bv - bu - E| ≤ |bv| + |bu| + |E| :=
    (abs_sub _ _).trans (by linarith [abs_sub bv bu])
  have hEabs : |E| ≤ K * (Real.log u)⁻¹ := hE
  linarith

/-! ## Products -/

lemma two_le_of_mem_primesIoc {u v : ℝ} {p : ℕ} (hp : p ∈ primesIoc u v) : (2 : ℝ) ≤ p := by
  have := (Finset.mem_filter.mp hp).2.two_le
  exact_mod_cast this

lemma sum_inv_sq_primes_le (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
  have hk : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hkn : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_le_floor huv
  have hk' : (2 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hk
  have hsub : primesIoc u v ⊆ Ioc ⌊u⌋₊ ⌊v⌋₊ := Finset.filter_subset _ _
  calc ∑ p ∈ primesIoc u v, ((p : ℝ) ^ 2)⁻¹
      ≤ ∑ p ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ ≤ (⌊u⌋₊ : ℝ)⁻¹ - (⌊v⌋₊ : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) hkn
    _ ≤ 1 / 2 := by
        have h1 : (⌊u⌋₊ : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hk'
        have h2 : (0 : ℝ) ≤ (⌊v⌋₊ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        norm_num at h1 ⊢
        linarith

lemma one_div_sub_le {p : ℝ} (hp : 2 ≤ p) : 1 / (p - 1) ≤ 1 / p + 2 * (p ^ 2)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have e : 2 * (p ^ 2)⁻¹ = 2 / p ^ 2 := by ring
  rw [e, div_add_div _ _ hp0.ne' (pow_pos hp0 2).ne',
    div_le_div_iff₀ hp1 (mul_pos hp0 (pow_pos hp0 2))]
  nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp)]

lemma sum_inv_sub_le (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1 := by
  calc ∑ p ∈ primesIoc u v, 1 / ((p : ℝ) - 1)
      ≤ ∑ p ∈ primesIoc u v, (1 / (p : ℝ) + 2 * ((p : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun p hp => one_div_sub_le (two_le_of_mem_primesIoc hp)
    _ = ∑ p ∈ primesIoc u v, 1 / (p : ℝ) + ∑ p ∈ primesIoc u v, 2 * ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_add_distrib
    _ ≤ ∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1 := by
        have := sum_inv_sq_primes_le u v hu huv
        rw [← Finset.mul_sum]
        linarith

lemma one_sub_inv_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ 1 - 1 / p := by
  have : 1 / p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

lemma prod_upper (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1) := by
  calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ primesIoc u v, Real.exp (1 / ((p : ℝ) - 1)) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact inv_nonneg.mpr (one_sub_inv_nonneg (two_le_of_mem_primesIoc hp))
        · intro p hp
          have hp2 := two_le_of_mem_primesIoc hp
          have hp0 : (p : ℝ) ≠ 0 := by intro h; linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
          have e : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
            field_simp
            ring
          rw [e]
          linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
    _ = Real.exp (∑ p ∈ primesIoc u v, 1 / ((p : ℝ) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1) :=
        Real.exp_le_exp.mpr (sum_inv_sub_le u v hu huv)

lemma prod_lower (u v : ℝ) :
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ primesIoc u v, 1 / (p : ℝ)) := by
  calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ primesIoc u v, Real.exp (-(1 / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact one_sub_inv_nonneg (two_le_of_mem_primesIoc hp)
        · intro p hp
          linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (∑ p ∈ primesIoc u v, -(1 / (p : ℝ))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-∑ p ∈ primesIoc u v, 1 / (p : ℝ)) := by rw [Finset.sum_neg_distrib]

lemma mertens_prod_bound : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log v / Real.log u ∧
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) ≤ C * Real.log u / Real.log v := by
  obtain ⟨C0, hC0, hS⟩ := mertens_bound
  refine ⟨Real.exp (C0 / Real.log 2 + 1), Real.exp_pos _, fun u v hu huv => ?_⟩
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2u : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  have hS' := abs_le.mp (hS u v hu huv)
  have hCu : C0 / Real.log u ≤ C0 / Real.log 2 := div_le_div_of_nonneg_left hC0.le hl2 hl2u
  have hE1 : Real.exp (C0 / Real.log u) ≤ Real.exp (C0 / Real.log 2 + 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hL : Real.exp (Real.log (Real.log v / Real.log u)) = Real.log v / Real.log u :=
    Real.exp_log (div_pos hlv0 hlu)
  constructor
  · calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹
        ≤ Real.exp (∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1) := prod_upper u v hu huv
      _ ≤ Real.exp (Real.log (Real.log v / Real.log u) + C0 / Real.log u + 1) :=
          Real.exp_le_exp.mpr (by linarith [hS'.2])
      _ = Real.exp (Real.log (Real.log v / Real.log u)) * (Real.exp (C0 / Real.log u) * Real.exp 1) := by
          rw [Real.exp_add, Real.exp_add, mul_assoc]
      _ ≤ Real.exp (Real.log (Real.log v / Real.log u)) * (Real.exp (C0 / Real.log 2) * Real.exp 1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hCu) (Real.exp_pos 1).le
      _ = Real.exp (C0 / Real.log 2 + 1) * (Real.log v / Real.log u) := by
          rw [hL, Real.exp_add]
          ring
      _ = Real.exp (C0 / Real.log 2 + 1) * Real.log v / Real.log u := (mul_div_assoc _ _ _).symm
  · calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))
        ≤ Real.exp (-∑ p ∈ primesIoc u v, 1 / (p : ℝ)) := prod_lower u v
      _ ≤ Real.exp (-Real.log (Real.log v / Real.log u) + C0 / Real.log u) :=
          Real.exp_le_exp.mpr (by linarith [hS'.1])
      _ = Real.exp (-Real.log (Real.log v / Real.log u)) * Real.exp (C0 / Real.log u) :=
          Real.exp_add _ _
      _ ≤ Real.exp (-Real.log (Real.log v / Real.log u)) * Real.exp (C0 / Real.log 2 + 1) :=
          mul_le_mul_of_nonneg_left hE1 (Real.exp_pos _).le
      _ = Real.exp (C0 / Real.log 2 + 1) * Real.log u / Real.log v := by
          rw [Real.exp_neg, hL, inv_div]
          ring

end E424.T10Aux
end

section
/-!
# Erdős 424: tool T10. Absolute existential constants; Mathlib only.

The proofs live in `E424/Tools/T10Aux.lean` (Mertens' estimates via Legendre and Chebyshev, then
Abel summation).
-/

open Finset

namespace E424

/-- **T10**, Mertens. -/
theorem T10_mertens : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    |∑ p ∈ primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤ C / Real.log u :=
  T10Aux.mertens_bound

/-- **T10**, product form. Follows from `T10_mertens`. -/
theorem T10_mertens_prod : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log v / Real.log u ∧
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) ≤ C * Real.log u / Real.log v :=
  T10Aux.mertens_prod_bound

end E424
end

section
/-!
# Erdős 424: helpers for T2. Layered Brun-Hooley weights on subsets of a finite set.
Weights are functions on finite sets of primes; `x p` plays the role of `1/p`.
-/

open Finset

namespace E424.BH

/-- Truncated Möbius function on sets. -/
noncomputable def tr (b : ℕ) (B : Finset ℕ) : ℝ := if #B ≤ b then (-1) ^ #B else 0

/-- `∑_{E ⊆ D ⊆ S} f(D) ∏_{p ∈ D} x_p`. -/
noncomputable def cs (x : ℕ → ℝ) (S : Finset ℕ) (f : Finset ℕ → ℝ) (E : Finset ℕ) : ℝ :=
  ∑ D ∈ S.powerset with E ⊆ D, f D * ∏ p ∈ D, x p

lemma cs_empty (x : ℕ → ℝ) (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    cs x S f ∅ = ∑ D ∈ S.powerset, f D * ∏ p ∈ D, x p := by simp [cs]

/-- Bonferroni with weights. -/
lemma bonf (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) : ∀ b : ℕ,
    0 ≤ (-1 : ℝ) ^ b * (∑ B ∈ T.powerset, tr b B * ∏ p ∈ B, x p - ∏ p ∈ T, (1 - x p)) := by
  induction T using Finset.induction_on with
  | empty => intro b; simp [tr]
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa := hx a (mem_insert_self a s)
    have hV : 0 ≤ ∏ p ∈ s, (1 - x p) := prod_nonneg fun p hp => by linarith [(hs p hp).2]
    intro b
    rw [sum_powerset_insert ha, prod_insert ha]
    rcases b with _ | b
    · have h0 : ∑ t ∈ s.powerset, tr 0 (insert a t) * ∏ p ∈ insert a t, x p = 0 := by
        refine sum_eq_zero fun t ht => ?_
        have : a ∉ t := fun h => ha (mem_powerset.1 ht h)
        simp [tr, card_insert_of_notMem this]
      have := ih hs 0
      rw [h0]
      simp only [pow_zero, one_mul] at this ⊢
      nlinarith
    · have h1 : ∑ t ∈ s.powerset, tr (b + 1) (insert a t) * ∏ p ∈ insert a t, x p =
          - x a * ∑ t ∈ s.powerset, tr b t * ∏ p ∈ t, x p := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
        rw [prod_insert hat]
        simp only [tr, card_insert_of_notMem hat, add_le_add_iff_right]
        split_ifs <;> ring
      have i1 := ih hs (b + 1)
      have i2 := mul_nonneg hxa.1 (ih hs b)
      rw [h1]
      rw [pow_succ] at i1 ⊢
      nlinarith

/-- Elementary symmetric sums are at most `L^k/k!`. -/
lemma esymm_le (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p) : ∀ k : ℕ,
    (∑ B ∈ T.powerset with #B = k, ∏ p ∈ B, x p) ≤ (∑ p ∈ T, x p) ^ k / (k.factorial : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
    intro k
    rcases k with _ | k
    · simp [filter_singleton]
    · simp [filter_singleton]
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 ≤ x p := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa := hx a (mem_insert_self a s)
    have hL : 0 ≤ ∑ p ∈ s, x p := sum_nonneg hs
    intro k
    rw [sum_filter, sum_powerset_insert ha, sum_insert ha, ← sum_filter]
    rcases k with _ | k
    · have h0 : ∑ t ∈ s.powerset, (if #(insert a t) = 0 then ∏ p ∈ insert a t, x p else 0) = 0 := by
        refine sum_eq_zero fun t ht => ?_
        simp
      have := ih hs 0
      rw [h0]
      simpa using this
    · have h1 : ∑ t ∈ s.powerset, (if #(insert a t) = k + 1 then ∏ p ∈ insert a t, x p else 0) =
          x a * ∑ t ∈ s.powerset with #t = k, ∏ p ∈ t, x p := by
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
        rw [prod_insert hat, card_insert_of_notMem hat]
        simp
      rw [h1]
      have i1 := ih hs (k + 1)
      have i2 := mul_le_mul_of_nonneg_left (ih hs k) hxa
      set L := ∑ p ∈ s, x p
      have hb : L ^ (k + 1) + (k + 1) * x a * L ^ k ≤ (x a + L) ^ (k + 1) := by
        clear i1 i2 h1
        induction k with
        | zero => simp; linarith
        | succ k ihk =>
          have hxL : 0 ≤ x a + L := by linarith
          have := mul_le_mul_of_nonneg_left ihk hxL
          have h3 : 0 ≤ (k + 1) * x a ^ 2 * L ^ k := by positivity
          push_cast
          calc _ ≤ (x a + L) * (L ^ (k + 1) + (k + 1) * x a * L ^ k) := by
                ring_nf at h3 ⊢; linarith
            _ ≤ _ := by rw [pow_succ' (x a + L) (k + 1)]; exact this
      have hf : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hf' : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have e : x a * (L ^ k / (k.factorial : ℝ)) =
          ((k + 1) * x a * L ^ k) / ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; field_simp
      calc _ ≤ L ^ (k + 1) / ((k + 1).factorial : ℝ) + x a * (L ^ k / (k.factorial : ℝ)) :=
            add_le_add i1 i2
        _ = (L ^ (k + 1) + (k + 1) * x a * L ^ k) / ((k + 1).factorial : ℝ) := by
            rw [e, add_div]
        _ ≤ _ := by gcongr

/-- Sums over subsets of a disjoint union factor. -/
lemma sum_split {S T R : Finset ℕ} (hd : Disjoint S T) (hR : R ⊆ S ∪ T) (f g : Finset ℕ → ℝ) :
    ∑ D ∈ R.powerset, f (D ∩ S) * g (D ∩ T) =
      (∑ A ∈ (R ∩ S).powerset, f A) * ∑ B ∈ (R ∩ T).powerset, g B := by
  rw [sum_mul_sum, ← sum_product']
  have hdd : ∀ a, a ∈ S → a ∉ T := fun a h => disjoint_left.1 hd h
  refine sum_nbij' (fun D => (D ∩ S, D ∩ T)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [mem_product, mem_powerset] at hD ⊢
    exact ⟨inter_subset_inter_right hD, inter_subset_inter_right hD⟩
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h ⊢
    exact union_subset (h.1.trans inter_subset_left) (h.2.trans inter_subset_left)
  · intro D hD
    simp only [mem_powerset] at hD ⊢
    rw [← inter_union_distrib_left, inter_eq_left]
    exact hD.trans hR
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h
    have hA : ∀ a ∈ A, a ∈ S := fun a ha => (mem_inter.1 (h.1 ha)).2
    have hB : ∀ a ∈ B, a ∈ T := fun a ha => (mem_inter.1 (h.2 ha)).2
    ext a <;> grind
  · intro D _; rfl

lemma prod_split {S T D : Finset ℕ} (hd : Disjoint S T) (hD : D ⊆ S ∪ T) (x : ℕ → ℝ) :
    ∏ p ∈ D, x p = (∏ p ∈ D ∩ S, x p) * ∏ p ∈ D ∩ T, x p := by
  rw [← prod_union (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left,
    inter_eq_left.2 hD]

lemma cs_split {S T E : Finset ℕ} (hd : Disjoint S T) (hE : E ⊆ S ∪ T) (x : ℕ → ℝ)
    (f g : Finset ℕ → ℝ) :
    cs x (S ∪ T) (fun D => f (D ∩ S) * g (D ∩ T)) E = cs x S f (E ∩ S) * cs x T g (E ∩ T) := by
  unfold cs
  rw [sum_filter, sum_filter, sum_filter]
  have h := sum_split hd (Subset.refl (S ∪ T))
    (fun A => if E ∩ S ⊆ A then f A * ∏ p ∈ A, x p else 0)
    (fun B => if E ∩ T ⊆ B then g B * ∏ p ∈ B, x p else 0)
  rw [union_inter_cancel_left, union_inter_cancel_right] at h
  rw [← h]
  refine sum_congr rfl fun D hD => ?_
  have hD' := mem_powerset.1 hD
  rw [prod_split hd hD' x]
  by_cases hED : E ⊆ D
  · rw [if_pos hED, if_pos (inter_subset_inter_right hED), if_pos (inter_subset_inter_right hED)]
    ring
  · rw [if_neg hED]
    by_cases h1 : E ∩ S ⊆ D ∩ S
    · have h2 : ¬ E ∩ T ⊆ D ∩ T := by
        intro h2
        apply hED
        intro a ha
        rcases mem_union.1 (hE ha) with h | h
        · exact (mem_inter.1 (h1 (mem_inter.2 ⟨ha, h⟩))).1
        · exact (mem_inter.1 (h2 (mem_inter.2 ⟨ha, h⟩))).1
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma cs_sub (x : ℕ → ℝ) (S : Finset ℕ) (f g : Finset ℕ → ℝ) (E : Finset ℕ) :
    cs x S (fun D => f D - g D) E = cs x S f E - cs x S g E := by
  unfold cs
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun D _ => by ring

/-- `∑_{F ⊆ B ⊆ T} |f(B)| x(B) ≤ x(F) ∏ (1 + x)` for `|f| ≤ 1`. -/
lemma abs_cs_le (x : ℕ → ℝ) {T F : Finset ℕ} (hx : ∀ p ∈ T, 0 ≤ x p) (hF : F ⊆ T)
    (f : Finset ℕ → ℝ) (hf : ∀ B, |f B| ≤ 1) :
    |cs x T f F| ≤ (∏ p ∈ F, x p) * ∏ p ∈ T, (1 + x p) := by
  have hw : ∀ B ⊆ T, 0 ≤ ∏ p ∈ B, x p := fun B hB => prod_nonneg fun p hp => hx p (hB hp)
  have he : ∑ B ∈ T.powerset with F ⊆ B, ∏ p ∈ B, x p =
      (∏ p ∈ F, x p) * ∏ p ∈ T \ F, (1 + x p) := by
    rw [prod_one_add, mul_sum]
    refine sum_nbij' (fun B => B \ F) (fun B => F ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB ⊢
      exact sdiff_subset_sdiff hB.1 (Subset.refl _)
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB ⊢
      exact ⟨union_subset hF (hB.trans sdiff_subset), subset_union_left⟩
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      exact union_sdiff_of_subset hB.2
    · intro B hB
      simp only [mem_powerset] at hB
      rw [union_sdiff_cancel_left]
      exact (disjoint_sdiff).mono_right hB
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      rw [mul_comm, prod_sdiff hB.2]
  calc |cs x T f F| ≤ ∑ B ∈ T.powerset with F ⊆ B, |f B * ∏ p ∈ B, x p| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ B ∈ T.powerset with F ⊆ B, ∏ p ∈ B, x p := by
        refine sum_le_sum fun B hB => ?_
        have := hw B (mem_powerset.1 (mem_filter.1 hB).1)
        rw [abs_mul, abs_of_nonneg this]
        exact mul_le_of_le_one_left this (hf B)
    _ = (∏ p ∈ F, x p) * ∏ p ∈ T \ F, (1 + x p) := he
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (hw F hF)
        rw [← prod_sdiff hF]
        refine le_mul_of_one_le_right (prod_nonneg fun p hp => ?_) ?_
        · linarith [hx p (mem_sdiff.1 hp).1]
        · refine (prod_const_one (s := F)).symm.trans_le ?_
          exact prod_le_prod (fun _ _ => zero_le_one) fun p hp => by linarith [hx p (hF hp)]

/-- Sieve weights `lp, lm` on the subsets of `S` with loss `t` and levels `Qp, Qm`. -/
structure Sys (x : ℕ → ℝ) (S : Finset ℕ) (t Qp Qm : ℝ) (lp lm : Finset ℕ → ℝ) : Prop where
  lo : ∀ R ⊆ S, ∑ D ∈ R.powerset, lm D ≤ if R = ∅ then 1 else 0
  hi : ∀ R ⊆ S, (if R = ∅ then (1 : ℝ) else 0) ≤ ∑ D ∈ R.powerset, lp D
  abs_lp : ∀ D, |lp D| ≤ 1
  supp_p : ∀ D ⊆ S, lp D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ Qp
  supp_m : ∀ D ⊆ S, lm D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ Qm
  V_le : ∏ p ∈ S, (1 - x p) ≤ cs x S lp ∅
  le_V : cs x S lm ∅ ≤ ∏ p ∈ S, (1 - x p)
  ratio : (1 - t) * cs x S lp ∅ ≤ cs x S lm ∅
  coef_p : ∀ E ⊆ S, |cs x S lp E| ≤ cs x S lp ∅ * (12 ^ #E * ∏ p ∈ E, x p)
  coef_m : ∀ E ⊆ S, |cs x S lm E| ≤ (1 + t) * cs x S lp ∅ * (24 ^ #E * ∏ p ∈ E, x p)

/-- The empty system. -/
lemma sys_empty (x : ℕ → ℝ) {t Qp Qm : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ Qp) (hm : 1 ≤ Qm) :
    Sys x ∅ t Qp Qm (fun _ => 1) (fun _ => 1) := by
  have h : cs x ∅ (fun _ => 1) ∅ = 1 := by simp [cs]
  refine ⟨?_, ?_, by simp, ?_, ?_, by simp [h], by simp [h], by simp [h, ht], ?_, ?_⟩
  · intro R hR; simp [subset_empty.1 hR]
  · intro R hR; simp [subset_empty.1 hR]
  · intro R hR; simpa [subset_empty.1 hR] using hp
  · intro R hR; simpa [subset_empty.1 hR] using hm
  · intro R hR; simp [subset_empty.1 hR, h]
  · intro R hR; simp [subset_empty.1 hR, h, ht]

/-- One layer `T` with truncation `b`, loss `ε`. -/
structure Layer (x : ℕ → ℝ) (T : Finset ℕ) (ε w : ℝ) (b : ℕ) (yp ym : Finset ℕ → ℝ) : Prop where
  lo : ∀ R ⊆ T, ∑ D ∈ R.powerset, ym D ≤ if R = ∅ then 1 else 0
  hi : ∀ R ⊆ T, (if R = ∅ then (1 : ℝ) else 0) ≤ ∑ D ∈ R.powerset, yp D
  abs_yp : ∀ D, |yp D| ≤ 1
  supp_p : ∀ D ⊆ T, yp D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ w ^ b
  supp_m : ∀ D ⊆ T, yp D - ym D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ w ^ (b + 1)
  pos : 0 < cs x T yp ∅
  V_le : ∏ p ∈ T, (1 - x p) ≤ cs x T yp ∅
  le_V : cs x T ym ∅ ≤ ∏ p ∈ T, (1 - x p)
  loss_nonneg : 0 ≤ cs x T yp ∅ - cs x T ym ∅
  loss : cs x T yp ∅ - cs x T ym ∅ ≤ ε * cs x T yp ∅
  coef_p : ∀ F ⊆ T, F ≠ ∅ → |cs x T yp F| ≤ cs x T yp ∅ * (12 ^ #F * ∏ p ∈ F, x p)
  coef_m : ∀ F ⊆ T, F ≠ ∅ → |cs x T yp F - cs x T ym F| ≤ cs x T yp ∅ * (12 ^ #F * ∏ p ∈ F, x p)

lemma sys_step {x : ℕ → ℝ} {S T : Finset ℕ} {t ε Qp Qm w : ℝ} {b : ℕ}
    {lp lm yp ym : Finset ℕ → ℝ} (hd : Disjoint S T) (hx : ∀ p ∈ S ∪ T, 0 ≤ x p ∧ x p ≤ 1)
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hQp : 0 ≤ Qp)
    (hs : Sys x S t Qp Qm lp lm) (hl : Layer x T ε w b yp ym) {Qm' : ℝ}
    (h1 : Qm * w ^ b ≤ Qm') (h2 : Qp * w ^ (b + 1) ≤ Qm') :
    Sys x (S ∪ T) (t + ε) (Qp * w ^ b) Qm' (fun D => lp (D ∩ S) * yp (D ∩ T))
      (fun D => lm (D ∩ S) * yp (D ∩ T) - lp (D ∩ S) * (yp (D ∩ T) - ym (D ∩ T))) := by
  have hempS : ∀ f g : Finset ℕ → ℝ, cs x (S ∪ T) (fun D => f (D ∩ S) * g (D ∩ T)) ∅ =
      cs x S f ∅ * cs x T g ∅ := fun f g => by
    simpa using cs_split hd (empty_subset _) x f g
  have hsplit : ∀ E ⊆ S ∪ T, cs x (S ∪ T)
      (fun D => lm (D ∩ S) * yp (D ∩ T) - lp (D ∩ S) * (yp (D ∩ T) - ym (D ∩ T))) E =
      cs x S lm (E ∩ S) * cs x T yp (E ∩ T) -
        cs x S lp (E ∩ S) * (cs x T yp (E ∩ T) - cs x T ym (E ∩ T)) := fun E hE => by
    rw [cs_sub, cs_split hd hE, cs_split hd hE x lp (fun D => yp D - ym D), cs_sub]
  have hm0 := hsplit ∅ (empty_subset _)
  simp only [empty_inter] at hm0
  have hVS : 0 ≤ ∏ p ∈ S, (1 - x p) :=
    prod_nonneg fun p hp => by linarith [(hx p (mem_union_left _ hp)).2]
  have hVT : 0 ≤ ∏ p ∈ T, (1 - x p) :=
    prod_nonneg fun p hp => by linarith [(hx p (mem_union_right _ hp)).2]
  have hMp : 0 ≤ cs x S lp ∅ := hVS.trans hs.V_le
  have hYp := hl.pos
  have hcard : ∀ E ⊆ S ∪ T, #E = #(E ∩ S) + #(E ∩ T) := fun E hE => by
    rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.2 hE]
  have hxpos : ∀ E ⊆ S ∪ T, 0 ≤ ∏ p ∈ E, x p := fun E hE =>
    prod_nonneg fun p hp => (hx p (hE hp)).1
  have hcp : ∀ F ⊆ T, |cs x T yp F| ≤ cs x T yp ∅ * (12 ^ #F * ∏ p ∈ F, x p) := fun F hF => by
    by_cases h : F = ∅
    · simp [h, abs_of_pos hYp]
    · exact hl.coef_p F hF h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    rw [sum_sub_distrib, sum_split hd hR lm yp, sum_split hd hR lp (fun D => yp D - ym D),
      sum_sub_distrib]
    have a1 := hs.lo (R ∩ S) inter_subset_right
    have a2 := hs.hi (R ∩ S) inter_subset_right
    have b1 := hl.lo (R ∩ T) inter_subset_right
    have b2 := hl.hi (R ∩ T) inter_subset_right
    have hRe : R = ∅ ↔ R ∩ S = ∅ ∧ R ∩ T = ∅ := by
      rw [← union_eq_empty, ← inter_union_distrib_left, inter_eq_left.2 hR]
    simp only [hRe]
    generalize ∑ D ∈ (R ∩ S).powerset, lm D = am at *
    generalize ∑ D ∈ (R ∩ S).powerset, lp D = ap at *
    generalize ∑ D ∈ (R ∩ T).powerset, ym D = bm at *
    generalize ∑ D ∈ (R ∩ T).powerset, yp D = bp at *
    by_cases c1 : R ∩ S = ∅ <;> by_cases c2 : R ∩ T = ∅ <;> simp [c1, c2] at * <;> nlinarith
  · intro R hR
    rw [sum_split hd hR lp yp]
    have a2 := hs.hi (R ∩ S) inter_subset_right
    have b2 := hl.hi (R ∩ T) inter_subset_right
    have hRe : R = ∅ ↔ R ∩ S = ∅ ∧ R ∩ T = ∅ := by
      rw [← union_eq_empty, ← inter_union_distrib_left, inter_eq_left.2 hR]
    simp only [hRe]
    by_cases c1 : R ∩ S = ∅ <;> by_cases c2 : R ∩ T = ∅ <;> simp [c1, c2] at * <;> nlinarith
  · intro D
    rw [abs_mul]
    exact mul_le_one₀ (hs.abs_lp _) (abs_nonneg _) (hl.abs_yp _)
  · intro D hD h
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 h
    rw [prod_split hd hD (fun p => (p : ℝ))]
    exact mul_le_mul (hs.supp_p _ inter_subset_right n1) (hl.supp_p _ inter_subset_right n2)
      (prod_nonneg fun _ _ => Nat.cast_nonneg _) hQp
  · intro D hD h
    rw [prod_split hd hD (fun p => (p : ℝ))]
    have hn : ∀ B : Finset ℕ, 0 ≤ ∏ p ∈ B, (p : ℝ) :=
      fun B => prod_nonneg fun _ _ => Nat.cast_nonneg _
    by_cases c : lm (D ∩ S) * yp (D ∩ T) = 0
    · have c2 : lp (D ∩ S) * (yp (D ∩ T) - ym (D ∩ T)) ≠ 0 := by
        intro c2; exact h (by simp only [c, c2, sub_zero])
      obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 c2
      exact (mul_le_mul (hs.supp_p _ inter_subset_right n1) (hl.supp_m _ inter_subset_right n2)
        (hn _) hQp).trans h2
    · obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 c
      exact (mul_le_mul (hs.supp_m _ inter_subset_right n1) (hl.supp_p _ inter_subset_right n2)
        (hn _) ((hn _).trans (hs.supp_m _ inter_subset_right n1))).trans h1
  · rw [prod_union hd, hempS]
    exact mul_le_mul hs.V_le hl.V_le hVT hMp
  · rw [prod_union hd, hm0]
    have e1 := hs.V_le
    have e2 := hs.le_V
    have e3 := hl.V_le
    have e4 := hl.le_V
    nlinarith [mul_nonneg (sub_nonneg.2 (e2.trans e1)) (sub_nonneg.2 e3),
      mul_nonneg hMp (sub_nonneg.2 e4), mul_nonneg hVT (sub_nonneg.2 e2)]
  · rw [hm0, hempS]
    have e1 := mul_le_mul_of_nonneg_right hs.ratio hYp.le
    have e2 := mul_le_mul_of_nonneg_left hl.loss hMp
    nlinarith
  · intro E hE
    rw [cs_split hd hE, hempS, abs_mul, hcard E hE, prod_split hd hE, pow_add]
    calc _ ≤ _ := mul_le_mul (hs.coef_p _ inter_subset_right) (hcp _ inter_subset_right)
          (abs_nonneg _) ((abs_nonneg _).trans (hs.coef_p _ inter_subset_right))
      _ = _ := by ring
  · intro E hE
    rw [hsplit E hE, hempS, hcard E hE, prod_split hd hE, pow_add]
    have c1 := hs.coef_m (E ∩ S) inter_subset_right
    have c2 := hs.coef_p (E ∩ S) inter_subset_right
    have c3 := hcp (E ∩ T) inter_subset_right
    have wS := hxpos (E ∩ S) (inter_subset_left.trans hE)
    have wT := hxpos (E ∩ T) (inter_subset_left.trans hE)
    have hpow : (12 : ℝ) ^ #(E ∩ S) ≤ 24 ^ #(E ∩ S) := by gcongr; norm_num
    have hMY := mul_nonneg hMp hYp.le
    set mS := ∏ p ∈ E ∩ S, x p
    set mT := ∏ p ∈ E ∩ T, x p
    set a := cs x S lp ∅
    set y := cs x T yp ∅
    have c2' : |cs x S lp (E ∩ S)| ≤ a * (24 ^ #(E ∩ S) * mS) :=
      c2.trans (by gcongr)
    have k1 : |cs x S lm (E ∩ S) * cs x T yp (E ∩ T)| ≤
        (1 + t) * a * (24 ^ #(E ∩ S) * mS) * (y * (12 ^ #(E ∩ T) * mT)) := by
      rw [abs_mul]
      exact mul_le_mul c1 c3 (abs_nonneg _) ((abs_nonneg _).trans c1)
    have hZ : 0 ≤ a * y * (24 ^ #(E ∩ S) * mS) := by positivity
    by_cases h : E ∩ T = ∅
    · have hmT : mT = 1 := by simp [mT, h]
      have k2 : |cs x S lp (E ∩ S) * (cs x T yp (E ∩ T) - cs x T ym (E ∩ T))| ≤
          a * (24 ^ #(E ∩ S) * mS) * (ε * y) := by
        rw [abs_mul, h, abs_of_nonneg hl.loss_nonneg]
        exact mul_le_mul c2' hl.loss hl.loss_nonneg ((abs_nonneg _).trans c2')
      refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
      rw [hmT, h]
      simp only [card_empty, pow_zero]
      nlinarith
    · have k2 : |cs x S lp (E ∩ S) * (cs x T yp (E ∩ T) - cs x T ym (E ∩ T))| ≤
          a * (24 ^ #(E ∩ S) * mS) * (y * (12 ^ #(E ∩ T) * mT)) := by
        rw [abs_mul]
        exact mul_le_mul c2' (hl.coef_m _ inter_subset_right h) (abs_nonneg _)
          ((abs_nonneg _).trans c2')
      refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
      have hc : #(E ∩ T) ≠ 0 := card_ne_zero.2 (nonempty_iff_ne_empty.2 h)
      have h24 : (2 : ℝ) * 12 ^ #(E ∩ T) ≤ 24 ^ #(E ∩ T) := by
        rw [show (24 : ℝ) = 2 * 12 by norm_num, mul_pow]
        gcongr
        exact le_self_pow₀ (by norm_num) hc
      calc _ = a * y * (24 ^ #(E ∩ S) * mS) * mT * (2 + t) * 12 ^ #(E ∩ T) := by ring
        _ ≤ a * y * (24 ^ #(E ∩ S) * mS) * mT * ((1 + (t + ε)) * 2) * 12 ^ #(E ∩ T) := by
            gcongr; linarith
        _ = a * y * (24 ^ #(E ∩ S) * mS) * mT * (1 + (t + ε)) * (2 * 12 ^ #(E ∩ T)) := by ring
        _ ≤ a * y * (24 ^ #(E ∩ S) * mS) * mT * (1 + (t + ε)) * 24 ^ #(E ∩ T) := by
            have : 0 ≤ a * y * (24 ^ #(E ∩ S) * mS) * mT * (1 + (t + ε)) := by positivity
            exact mul_le_mul_of_nonneg_left h24 this
        _ = _ := by ring

lemma one_sub_sum_le (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) :
    1 - ∑ p ∈ T, x p ≤ ∏ p ∈ T, (1 - x p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa := hx a (mem_insert_self a s)
    have hV : ∏ p ∈ s, (1 - x p) ≤ 1 :=
      prod_le_one (fun p hp => by linarith [(hs p hp).2]) fun p hp => by linarith [(hs p hp).1]
    rw [sum_insert ha, prod_insert ha]
    nlinarith [ih hs]

/-- The truncated Möbius functions form a layer. -/
lemma layer_tr (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1)
    (hL : ∑ p ∈ T, x p ≤ 3 / 4) {b : ℕ} (hb : Even b) {w ε : ℝ} (hw : 1 ≤ w)
    (hTw : ∀ p ∈ T, (p : ℝ) ≤ w) (hε : 4 * ((3 / 4) ^ (b + 1) / ((b + 1).factorial : ℝ)) ≤ ε) :
    Layer x T ε w b (tr b) (tr (b + 1)) := by
  have hL0 : 0 ≤ ∑ p ∈ T, x p := sum_nonneg fun p hp => (hx p hp).1
  have hV := one_sub_sum_le x T hx
  have hb1 := bonf x T hx b
  have hb2 := bonf x T hx (b + 1)
  rw [pow_succ, hb.neg_one_pow] at hb2
  rw [hb.neg_one_pow] at hb1
  rw [← cs_empty] at hb1 hb2
  have hR : ∀ (R : Finset ℕ) (c : ℕ), 0 ≤ (-1 : ℝ) ^ c * (∑ B ∈ R.powerset, tr c B -
      if R = ∅ then 1 else 0) := fun R c => by
    have := bonf (fun _ => 1) R (by simp) c
    simpa [prod_const, zero_pow_eq] using this
  have habs : ∀ c B, |tr c B| ≤ 1 := fun c B => by
    unfold tr; split_ifs <;> simp
  have hdiff : ∀ B, tr b B - tr (b + 1) B = if #B = b + 1 then 1 else 0 := fun B => by
    unfold tr
    rcases lt_trichotomy #B (b + 1) with h | h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), sub_self]
    · rw [if_neg (by omega), if_pos (by omega), if_pos h, h, pow_succ, hb.neg_one_pow]; norm_num
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_self]
  have hloss : cs x T (tr b) ∅ - cs x T (tr (b + 1)) ∅ =
      ∑ B ∈ T.powerset with #B = b + 1, ∏ p ∈ B, x p := by
    rw [← cs_sub, cs_empty, sum_filter]
    exact sum_congr rfl fun B _ => by rw [hdiff]; split_ifs <;> simp
  have hsupp : ∀ D ⊆ T, ∀ c, #D ≤ c → (∏ p ∈ D, (p : ℝ)) ≤ w ^ c := fun D hD c hc =>

    calc (∏ p ∈ D, (p : ℝ)) ≤ ∏ _p ∈ D, w :=
          prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => hTw p (hD hp)
      _ = w ^ #D := prod_const w
      _ ≤ w ^ c := pow_le_pow_right₀ hw hc
  have hexp : ∏ p ∈ T, (1 + x p) ≤ 3 := by
    calc ∏ p ∈ T, (1 + x p) ≤ ∏ p ∈ T, Real.exp (x p) :=
          prod_le_prod (fun p hp => by linarith [(hx p hp).1]) fun p _ => by
            linarith [Real.add_one_le_exp (x p)]
      _ = Real.exp (∑ p ∈ T, x p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hcoef : ∀ f : Finset ℕ → ℝ, (∀ B, |f B| ≤ 1) → ∀ F ⊆ T, F ≠ ∅ →
      |cs x T f F| ≤ cs x T (tr b) ∅ * (12 ^ #F * ∏ p ∈ F, x p) := fun f hf F hF hne => by
    have h1 := abs_cs_le x (fun p hp => (hx p hp).1) hF f hf
    have hwF : 0 ≤ ∏ p ∈ F, x p := prod_nonneg fun p hp => (hx p (hF hp)).1
    have h12 : (12 : ℝ) ≤ 12 ^ #F :=
      le_self_pow₀ (by norm_num) (card_ne_zero.2 (nonempty_iff_ne_empty.2 hne))
    have hM : (1 : ℝ) / 4 ≤ cs x T (tr b) ∅ := by linarith
    calc _ ≤ (∏ p ∈ F, x p) * 3 := h1.trans (by gcongr)
      _ ≤ (∏ p ∈ F, x p) * (cs x T (tr b) ∅ * 12 ^ #F) := by
          gcongr; nlinarith
      _ = _ := by ring
  refine ⟨?_, ?_, habs b, ?_, ?_, by linarith, by linarith, by linarith, ?_, ?_,
    hcoef _ (habs b), ?_⟩
  · intro R _
    have := hR R (b + 1)
    rw [pow_succ, hb.neg_one_pow] at this
    linarith
  · intro R _
    have := hR R b
    rw [hb.neg_one_pow] at this
    linarith
  · intro D hD h
    refine hsupp D hD b ?_
    by_contra hc
    exact h (by simp [tr, hc])
  · intro D hD h
    refine hsupp D hD (b + 1) ?_
    by_contra hc
    exact h (by rw [hdiff, if_neg (by omega)])
  · rw [hloss]
    exact sum_nonneg fun B hB => prod_nonneg fun p hp =>
      (hx p (mem_powerset.1 (mem_filter.1 hB).1 hp)).1
  · rw [hloss]
    have h1 := esymm_le x T (fun p hp => (hx p hp).1) (b + 1)
    have h2 : (∑ p ∈ T, x p) ^ (b + 1) / ((b + 1).factorial : ℝ) ≤
        (3 / 4) ^ (b + 1) / ((b + 1).factorial : ℝ) := by gcongr
    have hM : (1 : ℝ) / 4 ≤ cs x T (tr b) ∅ := by linarith
    have h0 : (0 : ℝ) ≤ (3 / 4) ^ (b + 1) / ((b + 1).factorial : ℝ) := by positivity
    nlinarith
  · intro F hF hne
    rw [← cs_sub]
    exact hcoef _ (fun B => by rw [hdiff]; split_ifs <;> simp) F hF hne

end E424.BH
end

section
/-!
# Erdős 424: tool T2. Absolute existential constants; Mathlib only.
-/

open Finset

namespace E424

namespace BH

lemma mem_primesIoc {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℕ} :
    p ∈ primesIoc u v ↔ u < p ∧ (p : ℝ) ≤ v ∧ p.Prime := by
  simp [primesIoc, Nat.floor_lt hu, Nat.le_floor_iff hv, and_assoc]

lemma fact_bound (l : ℕ) :
    4 * ((3 / 4 : ℝ) ^ (2 * l + 2 + 1) / ((2 * l + 2 + 1).factorial : ℝ)) ≤ 9 / 32 / 2 ^ l := by
  have h1 : 6 * 2 ^ l ≤ (2 * l + 2 + 1).factorial := by
    induction l with
    | zero => decide
    | succ l ih =>
      rw [show 2 * (l + 1) + 2 + 1 = (2 * l + 2 + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, pow_succ]
      generalize (2 * l + 2 + 1).factorial = F at *
      calc 6 * (2 ^ l * 2) = 2 * (1 * (6 * 2 ^ l)) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ih)
  have h1' : (6 : ℝ) * 2 ^ l ≤ ((2 * l + 2 + 1).factorial : ℝ) := by exact_mod_cast h1
  have h2 : (3 / 4 : ℝ) ^ (2 * l + 2 + 1) ≤ 27 / 64 := by
    rw [show 2 * l + 2 + 1 = 3 + 2 * l by ring, pow_add]
    have : (3 / 4 : ℝ) ^ (2 * l) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  calc _ ≤ 4 * ((27 / 64 : ℝ) / (6 * 2 ^ l)) := by gcongr
    _ = _ := by field_simp; norm_num

lemma exists_sys {K0 : ℕ} (hK : 2 ≤ K0)
    (hM : ∀ u v : ℝ, (K0 : ℝ) ≤ u → u ≤ v → v ≤ u ^ 2 →
      ∑ p ∈ primesIoc u v, 1 / (p : ℝ) ≤ 3 / 4) :
    ∀ (n l : ℕ) (z : ℝ), 1 ≤ z → z ≤ (K0 : ℝ) ^ (2 ^ n) → ∃ lp lm : Finset ℕ → ℝ,
      Sys (fun p => 1 / (p : ℝ)) (primesIoc K0 z) (9 / 16 / 2 ^ l) (z ^ (4 * l + 8))
        (z ^ (4 * l + 9)) lp lm := by
  have hK' : (2 : ℝ) ≤ K0 := by exact_mod_cast hK
  intro n
  induction n with
  | zero =>
    intro l z hz hzK
    have he : primesIoc K0 z = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      rw [mem_primesIoc (by linarith) (by linarith)] at hp
      simp only [pow_zero, pow_one] at hzK
      linarith [hp.1, hp.2.1]
    rw [he]
    exact ⟨_, _, sys_empty _ (by positivity) (one_le_pow₀ hz) (one_le_pow₀ hz)⟩
  | succ n ih =>
    intro l z hz hzK
    set r := √z with hr
    have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hz
    have hrr : r ^ 2 = z := Real.sq_sqrt (by linarith)
    have hrz : r ≤ z := by nlinarith
    have hrK : r ≤ (K0 : ℝ) ^ (2 ^ n) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← pow_mul, ← pow_succ]
      exact hzK
    obtain ⟨lp, lm, hs⟩ := ih (l + 1) r hr1 hrK
    set u := max (K0 : ℝ) r with hu
    have hu0 : 0 ≤ u := le_max_of_le_right (by linarith)
    have hT : ∀ p ∈ primesIoc u z, u < p ∧ (p : ℝ) ≤ z ∧ p.Prime := fun p hp =>
      (mem_primesIoc hu0 (by linarith)).1 hp
    have hS : ∀ p ∈ primesIoc K0 r, (K0 : ℝ) < p ∧ (p : ℝ) ≤ r ∧ p.Prime := fun p hp =>
      (mem_primesIoc (by linarith) (by linarith)).1 hp
    have hun : primesIoc K0 z = primesIoc K0 r ∪ primesIoc u z := by
      ext p
      rw [mem_union, mem_primesIoc (by linarith) (by linarith),
        mem_primesIoc (by linarith) (by linarith), mem_primesIoc hu0 (by linarith), hu, max_lt_iff]
      rcases le_or_gt (p : ℝ) r with h | h
      · constructor
        · rintro ⟨a, b, c⟩; exact Or.inl ⟨a, h, c⟩
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, h.trans hrz, c⟩
          · exact ⟨a.1, b, c⟩
      · constructor
        · rintro ⟨a, b, c⟩; exact Or.inr ⟨⟨a, h⟩, b, c⟩
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, b.trans hrz, c⟩
          · exact ⟨a.1, b, c⟩
    have hd : Disjoint (primesIoc K0 r) (primesIoc u z) := by
      refine disjoint_left.2 fun p h1 h2 => ?_
      have := (hT p h2).1
      have := (hS p h1).2.1
      have : r ≤ u := le_max_right _ _
      linarith
    have hx01 : ∀ p : ℕ, p.Prime → 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 := fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      exact ⟨by positivity, (div_le_one (by linarith)).2 this⟩
    have hL : ∑ p ∈ primesIoc u z, 1 / (p : ℝ) ≤ 3 / 4 := by
      rcases le_or_gt u z with h | h
      · refine hM u z (le_max_left _ _) h ?_
        rw [← hrr]
        exact pow_le_pow_left₀ (by linarith) (le_max_right _ _) 2
      · have : primesIoc u z = ∅ := eq_empty_of_forall_notMem fun p hp => by
          have := hT p hp
          linarith [this.1, this.2.1]
        rw [this]; norm_num
    have hl := layer_tr (fun p => 1 / (p : ℝ)) (primesIoc u z) (fun p hp => hx01 p (hT p hp).2.2)
      hL (b := 2 * l + 2) ⟨l + 1, by ring⟩ hz (fun p hp => (hT p hp).2.1) (fact_bound l)
    have e1 : r ^ (4 * (l + 1) + 8) = z ^ (2 * l + 6) := by
      rw [← hrr, ← pow_mul]; congr 1; ring
    have key := sys_step hd (fun p hp => ?_) (by positivity) (by positivity) (by positivity) hs hl
      (Qm' := z ^ (4 * l + 9)) ?_ ?_
    · rw [hun]
      have e2 : r ^ (4 * (l + 1) + 8) * z ^ (2 * l + 2) = z ^ (4 * l + 8) := by
        rw [e1, ← pow_add]; congr 1; ring
      have e3 : (9 / 16 / 2 ^ (l + 1) + 9 / 32 / 2 ^ l : ℝ) = 9 / 16 / 2 ^ l := by
        rw [pow_succ]; field_simp; norm_num
      rw [e2, e3] at key
      exact ⟨_, _, key⟩
    · rcases mem_union.1 hp with h | h
      · exact hx01 p (hS p h).2.2
      · exact hx01 p (hT p h).2.2
    · calc r ^ (4 * (l + 1) + 9) * z ^ (2 * l + 2) = z ^ (2 * l + 6) * r * z ^ (2 * l + 2) := by
            rw [← e1]; ring
        _ ≤ z ^ (2 * l + 6) * z * z ^ (2 * l + 2) := by gcongr
        _ = _ := by ring
    · rw [e1]; apply le_of_eq; ring

variable {S : Finset ℕ}

lemma primeFactors_P (hS : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, p).primeFactors = S :=
  Nat.primeFactors_prod hS

lemma squarefree_P (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hpa := hS a (mem_insert_self a s)
    rw [prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun p hp => ?_, hpa.prime.squarefree, ih hs⟩
    exact (Nat.coprime_primes hpa (hs p hp)).2 fun h => ha (h ▸ hp)

lemma sum_div (hS : ∀ p ∈ S, p.Prime) (G : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, G d = ∑ D ∈ S.powerset, G (∏ p ∈ D, p) := by
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
  refine sum_nbij' (fun d => d.primeFactors) (fun D => ∏ p ∈ D, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_powerset]
    have := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP
    rwa [primeFactors_P hS] at this
  · intro D hD
    exact Nat.mem_divisors.2 ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 hD), hP⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro D hD
    exact primeFactors_P fun p hp => hS p (mem_powerset.1 hD hp)
  · intro d hd
    rw [Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]

/-- The weight on integers belonging to a weight on sets of primes. -/
noncomputable def wt (S : Finset ℕ) (f : Finset ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∣ ∏ p ∈ S, p then f d.primeFactors else 0

lemma wt_prod (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {D : Finset ℕ} (hD : D ⊆ S) :
    wt S f (∏ p ∈ D, p) = f D := by
  rw [wt, if_pos (prod_dvd_prod_of_subset _ _ _ hD), primeFactors_P fun p hp => hS p (hD hp)]

lemma sum_wt_dvd (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors with d ∣ n, wt S f d =
      ∑ D ∈ (S.filter (· ∣ n)).powerset, f D := by
  rw [sum_filter, sum_div hS]
  have : (S.filter (· ∣ n)).powerset = S.powerset.filter (fun D => ∏ p ∈ D, p ∣ n) := by
    ext D
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h
      refine ⟨h.trans (filter_subset _ _), ?_⟩
      exact prod_primes_dvd n (fun p hp => (hS p (mem_filter.1 (h hp)).1).prime)
        fun p hp => (mem_filter.1 (h hp)).2
    · rintro ⟨h1, h2⟩ p hp
      exact mem_filter.2 ⟨h1 hp, (dvd_prod_of_mem _ hp).trans h2⟩
  rw [this, sum_filter]
  refine sum_congr rfl fun D hD => ?_
  rw [wt_prod hS f (mem_powerset.1 hD)]

lemma sum_wt_div (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {e : ℕ} (he : e ∣ ∏ p ∈ S, p) :
    ∑ d ∈ (∏ p ∈ S, p).divisors with e ∣ d, wt S f d / d =
      cs (fun p => 1 / (p : ℝ)) S f e.primeFactors := by
  have hesq := (squarefree_P hS).squarefree_of_dvd he
  rw [sum_filter, sum_div hS, cs, sum_filter]
  refine sum_congr rfl fun D hD => ?_
  have hD' := mem_powerset.1 hD
  rw [wt_prod hS f hD']
  have h1 : e ∣ ∏ p ∈ D, p ↔ e.primeFactors ⊆ D := by
    constructor
    · intro h
      have := Nat.primeFactors_mono h (prod_ne_zero_iff.2 fun p hp => (hS p (hD' hp)).ne_zero)
      rwa [primeFactors_P fun p hp => hS p (hD' hp)] at this
    · intro h
      rw [← Nat.prod_primeFactors_of_squarefree hesq]
      exact prod_dvd_prod_of_subset _ _ _ h
  simp only [h1, one_div, prod_inv_distrib, Nat.cast_prod]
  simp only [div_eq_mul_inv]

lemma sum_wt_div_all (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, wt S f d / d = cs (fun p => 1 / (p : ℝ)) S f ∅ := by
  have := sum_wt_div hS f (one_dvd _)
  simpa using this

lemma wt_supp {f : Finset ℕ → ℝ} (hS : ∀ p ∈ S, p.Prime) {Q : ℝ}
    (hf : ∀ D ⊆ S, f D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ Q) {d : ℕ} (hd : Q < d) : wt S f d = 0 := by
  unfold wt
  split_ifs with h
  · by_contra hne
    have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    have h1 := Nat.primeFactors_mono h hP
    rw [primeFactors_P hS] at h1
    have h2 := hf _ h1 hne
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd h)] at h2
    linarith
  · rfl

end BH

open BH

/-- **T2**, Brun-Hooley in dimension 1 (Hooley's lower sieve with the coefficient bound).
`|λ⁺| ≤ 1` is not in v2 but T3 needs it. -/
theorem T2_brun_hooley : ∃ c C : ℝ, ∃ K : ℕ, 0 < c ∧ 1 ≤ C ∧ 2 ≤ K ∧
    ∀ (K0 : ℕ) (z : ℝ), K ≤ K0 → (K0 : ℝ) ≤ z → ∃ lm lp : ℕ → ℝ,
      (∀ d : ℕ, z ^ 12 < d → lm d = 0 ∧ lp d = 0) ∧ (∀ d, |lp d| ≤ 1) ∧
      (∀ n : ℕ,
        ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with d ∣ n, lm d ≤
          (if n.Coprime (∏ p ∈ primesIoc K0 z, p) then 1 else 0) ∧
        (if n.Coprime (∏ p ∈ primesIoc K0 z, p) then (1 : ℝ) else 0) ≤
          ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with d ∣ n, lp d) ∧
      c * ∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ)) ≤
        ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors, lm d / d ∧
      ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors, lp d / d ≤
        C * ∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ)) ∧
      ∀ e ∈ (∏ p ∈ primesIoc K0 z, p).divisors,
        |∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with e ∣ d, lm d / d| ≤
          C * (∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ))) * C ^ e.primeFactors.card / e := by
  obtain ⟨A, hA, hMert⟩ := T10_mertens
  refine ⟨7 / 16, 24, ⌈Real.exp (20 * A)⌉₊ + 2, by norm_num, by norm_num, by omega, ?_⟩
  intro K0 z hK0 hz
  have hK2 : 2 ≤ K0 := by omega
  have hK2' : (2 : ℝ) ≤ K0 := by exact_mod_cast hK2
  have hKe : Real.exp (20 * A) ≤ K0 := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hM : ∀ u v : ℝ, (K0 : ℝ) ≤ u → u ≤ v → v ≤ u ^ 2 →
      ∑ p ∈ primesIoc u v, 1 / (p : ℝ) ≤ 3 / 4 := by
    intro u v hu huv hvu
    have h1 := (abs_le.1 (hMert u v (by linarith) huv)).2
    have hlu : 20 * A ≤ Real.log u := (Real.le_log_iff_exp_le (by linarith)).2 (hKe.trans hu)
    have hlu0 : 0 < Real.log u := by linarith
    have h2 : A / Real.log u ≤ 1 / 20 := by
      rw [div_le_div_iff₀ hlu0 (by norm_num)]; linarith
    have h3 : Real.log v / Real.log u ≤ 2 := by
      rw [div_le_iff₀ hlu0]
      calc Real.log v ≤ Real.log (u ^ 2) := Real.log_le_log (by linarith) hvu
        _ = _ := by rw [Real.log_pow]; norm_num
    have hlv : 0 < Real.log v := Real.log_pos (by linarith)
    have h4 := Real.log_le_log (by positivity) h3
    linarith [Real.log_two_lt_d9]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt z (show (1 : ℝ) < K0 by linarith)
  have hn' : z ≤ (K0 : ℝ) ^ (2 ^ n) :=
    hn.le.trans (pow_le_pow_right₀ (by linarith) Nat.lt_two_pow_self.le)
  have hz1 : 1 ≤ z := by linarith
  obtain ⟨lp, lm, hs⟩ := exists_sys hK2 hM n 0 z hz1 hn'
  set S := primesIoc K0 z with hSdef
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.1 hp).2
  simp only [pow_zero, div_one, mul_zero, zero_add] at hs
  have hV := hs.V_le
  have hV2 := hs.le_V
  have hr := hs.ratio
  refine ⟨wt S lm, wt S lp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have q1 : z ^ 9 ≤ z ^ 12 := pow_le_pow_right₀ hz1 (by norm_num)
    have q2 : z ^ 8 ≤ z ^ 12 := pow_le_pow_right₀ hz1 (by norm_num)
    exact ⟨wt_supp hS hs.supp_m (q1.trans_lt hd), wt_supp hS hs.supp_p (q2.trans_lt hd)⟩
  · intro d
    unfold wt
    split_ifs
    · exact hs.abs_lp _
    · simp
  · intro n
    rw [sum_wt_dvd hS, sum_wt_dvd hS]
    have hc : n.Coprime (∏ p ∈ S, p) ↔ S.filter (· ∣ n) = ∅ := by
      rw [Nat.coprime_prod_right_iff, filter_eq_empty_iff]
      refine forall₂_congr fun p hp => ?_
      rw [Nat.coprime_comm, (hS p hp).coprime_iff_not_dvd]
    simp only [hc]
    exact ⟨hs.lo _ (filter_subset _ _), hs.hi _ (filter_subset _ _)⟩
  · rw [sum_wt_div_all hS]
    linarith
  · rw [sum_wt_div_all hS]
    have hV0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    linarith
  · intro e he
    have hed := Nat.dvd_of_mem_divisors he
    have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    rw [sum_wt_div hS lm hed]
    have hsub := Nat.primeFactors_mono hed hP
    rw [primeFactors_P hS] at hsub
    have h1 := hs.coef_m _ hsub
    have h2 : ∏ p ∈ e.primeFactors, 1 / (p : ℝ) = 1 / e := by
      simp only [one_div, prod_inv_distrib]
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
        ((squarefree_P hS).squarefree_of_dvd hed)]
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : (1 + 9 / 16) * cs (fun p => 1 / (p : ℝ)) S lp ∅ ≤
        24 * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      have hV0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
        have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
        rw [sub_nonneg, div_le_one (by linarith)]; exact this
      linarith
    calc _ ≤ (24 * ∏ p ∈ S, (1 - 1 / (p : ℝ))) * (24 ^ #e.primeFactors * (1 / (e : ℝ))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

end E424
end

section
/-!
# Lemma 9 auxiliaries (E424, section 3)

Three pure lemmas used by `L9`:
- `V_lower`: lower bound for the Mertens product `∏_{u<p≤v} (1 - 1/p)`, from its upper bound on the inverse.
- `pow_card_primeFactors_le`: `C ^ ω(e) ≤ e ^ (1/4)` when every prime factor of `e` is at least `C ^ 4`.
- `dyadic_bound`: `∑ v e * e ^ (-3/4)` over `e > K0`, when each dyadic block `2^j < e ≤ 2^(j+1)` has
  weight at most `B`; the bound is `B` times a geometric constant times `(K0/2)^(-3/4)`.
-/

open Finset

namespace E424.L9Aux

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

end E424.L9Aux
end

section
/-!
# Section 3 of v2: L9
-/

open Finset

namespace E424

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
  obtain ⟨κ, hκ, hκ1, K, hK⟩ := inputK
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
    rw [BH.mem_primesIoc (by norm_num) (by positivity)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  have hPsq : Squarefree P := BH.squarefree_P (fun p hp => ((hmemP p).1 hp).2.2)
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
    obtain ⟨h1, _, h3⟩ := (BH.mem_primesIoc hK0N hzN).1 hq'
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
      exact_mod_cast ((BH.mem_primesIoc hK0N hzN).1 hp).2.2.two_le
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
              ((BH.mem_primesIoc hK0N hzN).2 ⟨by exact_mod_cast hK', hle', hq'⟩)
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






end E424
end

section
/-!
# Section 3 of v2: L10
-/

open Finset

namespace E424

/-- **Lemma 10**, macroscopic family. -/
theorem L10 : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, MacroFam cS τ Y ρ S := by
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
    ∃ S : Finset ℕ, BlockFam cS z ρ S := by
  obtain ⟨cS, hcS, h⟩ := L10
  obtain ⟨Y0, hY0⟩ := h 1 one_pos le_rfl
  refine ⟨cS, hcS, max Y0 2, fun z hz ρ hρ => ?_⟩
  have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
  have hz1 : 1 ≤ z := by linarith
  have hzY : Y0 ≤ z ^ 100 := ((le_max_left _ _).trans hz).trans (le_self_pow₀ hz1 (by norm_num))
  obtain ⟨S, hS⟩ := hY0 (z ^ 100) hzY ρ hρ
  refine ⟨S, ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS.mem s hs
    refine ⟨lt_of_lt_of_le ?_ h3, ?_, ?_⟩
    · exact lt_self_pow₀ (by linarith) (by norm_num)
    · rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul] at h4
      exact h4
    · have : (z ^ 100) ^ (1 / 100 : ℝ) = z := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rwa [this] at h5
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS.mem s hs
    exact ⟨h1, h2, h3⟩
  · have := hS.mass; linarith

/-- Macroscopic families are θ-families at `Y^{1/100}`. -/
theorem MacroFam.isFam {c τ Y : ℝ} {ρ : ℕ} {S : Finset ℕ} (hY : 1 < Y) (hτ : τ ≤ 1)
    (h : MacroFam c τ Y ρ S) : IsFam (Y ^ (1 / 100 : ℝ)) S := by
  intro s hs
  obtain ⟨-, -, h3, h4, h5⟩ := h.mem s hs
  refine ⟨lt_of_lt_of_le ?_ h3, h4.trans ?_, h5⟩
  · calc Y ^ (1 / 100 : ℝ) < Y ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
      _ = Y := Real.rpow_one Y
  · rw [← Real.rpow_natCast (Y ^ (1 / 100 : ℝ)), ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num; linarith)

end E424
end

section
/-!
# Erdős 424: tool T3. Absolute existential constants; Mathlib only.
-/

open Finset

namespace E424

/-- Multiples of `d` in `(⌊x⌋, ⌊x+y⌋]`. -/
lemma abs_card_multiples_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) :
    |(#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} : ℝ) - y / d| ≤ 1 := by
  have hab : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : #{n ∈ Ioc 0 ⌊x + y⌋₊ | d ∣ n} =
      #{n ∈ Ioc 0 ⌊x⌋₊ | d ∣ n} + #{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} := by
    rw [← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab]
    exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div, ← Nat.floor_div_natCast,
    ← Nat.floor_div_natCast] at h1
  have h2 : (⌊(x + y) / d⌋₊ : ℝ) =
      ⌊x / d⌋₊ + (#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} : ℝ) := by exact_mod_cast h1
  have a1 := Nat.floor_le (show 0 ≤ x / d by positivity)
  have a2 := Nat.lt_floor_add_one (x / d)
  have b1 := Nat.floor_le (show 0 ≤ (x + y) / d by positivity)
  have b2 := Nat.lt_floor_add_one ((x + y) / d)
  rw [add_div] at b1 b2
  rw [← add_div] at b1 b2
  have e : (x + y) / d = x / d + y / d := add_div _ _ _
  rw [abs_le]
  constructor <;> linarith

/-- **T3**, rough numbers in intervals. -/
theorem T3_rough_interval : ∃ C > 0, ∀ z y x : ℝ, 2 ≤ z → z ≤ y → 0 ≤ x →
    ∀ s : Finset ℕ, (∀ n ∈ s, x < n ∧ (n : ℝ) ≤ x + y ∧ Rough z n) →
    (s.card : ℝ) ≤ C * y / Real.log z := by
  obtain ⟨c, C, K, -, hC, hK, hT2⟩ := T2_brun_hooley
  obtain ⟨A, hA, hT10⟩ := T10_mertens_prod
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  refine ⟨48 * Real.log K + 24 * C * A * Real.log K + 2, by positivity, ?_⟩
  intro z y x hz hzy hx s hs
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hy : 0 ≤ y := by linarith
  set I := Ioc ⌊x⌋₊ ⌊x + y⌋₊ with hI
  have hsI : s ⊆ I := fun n hn => by
    obtain ⟨h1, h2, -⟩ := hs n hn
    exact mem_Ioc.2 ⟨(Nat.floor_lt hx).2 h1, Nat.le_floor h2⟩
  set w := z ^ ((1 : ℝ) / 24) with hw
  have hw24 : w ^ 24 = z := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hlw : Real.log z = 24 * Real.log w := by
    rw [← hw24, Real.log_pow]; norm_num
  rw [le_div_iff₀ hlz]
  rcases lt_or_ge w K with hwK | hwK
  · have h1 : Real.log w ≤ Real.log K := Real.log_le_log (by linarith) hwK.le
    have h2 : (#s : ℝ) ≤ 2 * y := by
      have := abs_card_multiples_le hx hy one_pos
      have h3 := (abs_le.1 this).2
      simp only [one_dvd, filter_true, Nat.cast_one, div_one] at h3
      have h4 : (#s : ℝ) ≤ #I := by exact_mod_cast card_le_card hsI
      linarith
    calc (#s : ℝ) * Real.log z ≤ 2 * y * (24 * Real.log K) := by
          rw [hlw]; exact mul_le_mul h2 (by linarith) (by linarith) (by linarith)
      _ = (48 * Real.log K) * y := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 24 * C * A * Real.log K := by positivity
          linarith
  · obtain ⟨lm, lp, hsupp, habs, hpt, -, hM, -⟩ := hT2 K w le_rfl hwK
    set S := primesIoc K w with hSdef
    set P := ∏ p ∈ S, p with hP
    have hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ w := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact ⟨h2, (Nat.le_floor_iff (by linarith)).1 (mem_Ioc.1 h1).2⟩
    have hlw0 : 0 < Real.log w := by linarith
    have hV := (hT10 K w hK' hwK).2
    set q := w ^ 12 with hq
    have hqq : q * q = z := by rw [hq, ← hw24]; ring
    have hwz : w ≤ z := by rw [← hw24]; exact le_self_pow₀ hw1 (by norm_num)
    have hcop : ∀ n ∈ s, n.Coprime P := fun n hn => by
      refine Nat.Coprime.prod_right fun p hp => ?_
      rw [Nat.coprime_comm, (hS p hp).1.coprime_iff_not_dvd]
      intro hpn
      have := (hs n hn).2.2 p (hS p hp).1 hpn
      linarith [(hS p hp).2]
    have h1 : (#s : ℝ) ≤ ∑ n ∈ I, ∑ d ∈ P.divisors with d ∣ n, lp d := by
      calc (#s : ℝ) = ∑ n ∈ s, if n.Coprime P then (1 : ℝ) else 0 := by
            rw [sum_congr rfl fun n hn => if_pos (hcop n hn)]; simp
        _ ≤ ∑ n ∈ I, if n.Coprime P then (1 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg hsI fun n _ _ => by split_ifs <;> norm_num
        _ ≤ _ := sum_le_sum fun n _ => (hpt n).2
    have h2 : ∑ n ∈ I, ∑ d ∈ P.divisors with d ∣ n, lp d =
        ∑ d ∈ P.divisors, lp d * (#{n ∈ I | d ∣ n} : ℝ) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h3 : ∑ d ∈ P.divisors, lp d * (#{n ∈ I | d ∣ n} : ℝ) ≤
        y * (∑ d ∈ P.divisors, lp d / d) + ∑ d ∈ P.divisors, if (d : ℝ) ≤ q then 1 else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun d hd => ?_
      split_ifs with hdq
      · have e := abs_card_multiples_le hx hy (Nat.pos_of_mem_divisors hd)
        have : lp d * ((#{n ∈ I | d ∣ n} : ℝ) - y / d) ≤ 1 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_one₀ (habs d) (abs_nonneg _) e
        calc _ = y * (lp d / d) + lp d * ((#{n ∈ I | d ∣ n} : ℝ) - y / d) := by ring
          _ ≤ _ := by linarith
      · rw [(hsupp d (not_le.1 hdq)).2]; simp
    have hq0 : 0 < q := by positivity
    have h4 : (∑ d ∈ P.divisors, if (d : ℝ) ≤ q then (1 : ℝ) else 0) ≤ q := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : #(P.divisors.filter fun d : ℕ => (d : ℝ) ≤ q) ≤ #(Ioc 0 ⌊q⌋₊) := card_le_card fun d hd => by
        obtain ⟨a, b⟩ := mem_filter.1 hd
        exact mem_Ioc.2 ⟨Nat.pos_of_mem_divisors a, Nat.le_floor b⟩
      rw [Nat.card_Ioc, Nat.sub_zero] at this
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hq0.le)
    have h5 : q * Real.log z ≤ 2 * y := by
      have e1 : Real.log z = 2 * Real.log q := by
        rw [← hqq, Real.log_mul hq0.ne' hq0.ne']; ring
      have e2 := Real.log_le_sub_one_of_pos hq0
      nlinarith
    have h6 : (y * ∑ d ∈ P.divisors, lp d / d) * Real.log z ≤ 24 * C * A * Real.log K * y := by
      calc _ ≤ (y * (C * (A * Real.log K / Real.log w))) * Real.log z := by
            gcongr
            exact hM.trans (by gcongr)
        _ = _ := by rw [hlw]; field_simp
    calc (#s : ℝ) * Real.log z ≤ (y * (∑ d ∈ P.divisors, lp d / d) + q) * Real.log z := by
          gcongr; linarith
      _ ≤ 24 * C * A * Real.log K * y + 2 * y := by rw [add_mul]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg hlK.le hy]

end E424
end

section
/-!
# Section 3 helpers for L12

`rough_mass`: the reciprocal sum over z-rough integers `n ≤ z^K` is at most `A K` (Euler product, via T10).
`card_divisors_rough`: a rough integer `n ≤ z^K` has at most `2^K` divisors.
`sum_inv_le_of_fiber`: a sum of `1/g i` is at most the fiber size times the sum over the image of `g`.
`card_fiber_lcm2`, `card_fiber_lcm4`: tuples from a set with a fixed lcm are divisor tuples of that lcm.
-/

open Finset

namespace E424

/-- Mass bound: the reciprocal sum over z-rough integers `n ≤ z^K` is at most `A K`. -/
theorem rough_mass : ∃ A > 0, ∀ z : ℝ, 2 ≤ z → ∀ K : ℕ, 1 ≤ K → ∀ D : Finset ℕ,
    (∀ n ∈ D, 0 < n ∧ (n : ℝ) ≤ z ^ K ∧ Rough z n) → ∑ n ∈ D, 1 / (n : ℝ) ≤ A * K := by
  obtain ⟨A, hA, hT⟩ := T10_mertens_prod
  refine ⟨A, hA, fun z hz K hK D hD => ?_⟩
  have hz0 : 0 < z := by linarith
  have hzl : 0 < Real.log z := Real.log_pos (by linarith)
  set P := primesIoc z (z ^ K) with hP
  set M := ⌊z ^ K⌋₊ + 1 with hM
  have hprime : ∀ a ∈ P, a.Prime := fun a ha => by
    rw [hP, primesIoc, mem_filter] at ha
    exact ha.2
  have hPge : ∀ a ∈ P, (2 : ℝ) ≤ a := fun a ha => by exact_mod_cast (hprime a ha).two_le
  -- every prime factor of an element of D lies in P
  have hPmem : ∀ n ∈ D, ∀ p, p.Prime → p ∣ n → p ∈ P := by
    intro n hn p hp hpn
    obtain ⟨hn0, hle, hr⟩ := hD n hn
    have hzp : z < p := hr p hp hpn
    have hpk : (p : ℝ) ≤ z ^ K :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hn0 hpn) hle
    rw [hP, primesIoc, mem_filter, mem_Ioc]
    exact ⟨⟨(Nat.floor_lt hz0.le).2 hzp, Nat.le_floor hpk⟩, hp⟩
  have hzero : ∀ n ∈ D, ∀ p, p ∉ P → n.factorization p = 0 := by
    intro n hn p hp
    by_cases hpp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun h => hp (hPmem n hn p hpp h)
    · exact Nat.factorization_eq_zero_of_not_prime n hpp
  -- exponent vectors indexed by P, and the weight of such a vector
  let F : ℕ → (∀ a ∈ P, ℕ) := fun n a _ => n.factorization a
  let W : (∀ a ∈ P, ℕ) → ℝ := fun x => ∏ a ∈ P.attach, (1 / (a.1 : ℝ)) ^ x a.1 a.2
  have hW : ∀ n ∈ D, W (F n) = 1 / (n : ℝ) := by
    intro n hn
    obtain ⟨hn0, -, -⟩ := hD n hn
    have hsupp : n.factorization.support ⊆ P := by
      intro a ha
      rw [Nat.support_factorization] at ha
      exact hPmem n hn a (Nat.prime_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors ha)
    have hnP : n = ∏ a ∈ P, a ^ n.factorization a := by
      have h := Nat.prod_factorization_pow_eq_self hn0.ne'
      rw [Finsupp.prod_of_support_subset _ hsupp _ (fun i _ => pow_zero i)] at h
      exact h.symm
    have hreal : (n : ℝ) = ∏ a ∈ P, (a : ℝ) ^ n.factorization a := by
      exact_mod_cast hnP
    show (∏ a ∈ P.attach, (1 / (a.1 : ℝ)) ^ n.factorization a.1) = 1 / (n : ℝ)
    rw [Finset.prod_attach P (fun a => (1 / (a : ℝ)) ^ n.factorization a), hreal, one_div,
      ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [one_div, inv_pow]
  have hFmem : ∀ n ∈ D, F n ∈ P.pi (fun _ => range M) := by
    intro n hn
    obtain ⟨hn0, hle, -⟩ := hD n hn
    rw [Finset.mem_pi]
    intro a ha
    rw [mem_range]
    have hdvd : a ^ n.factorization a ∣ n := Nat.ordProj_dvd n a
    have hpow : n.factorization a < a ^ n.factorization a :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hprime a ha).two_le _)
    have hnk : n ≤ ⌊z ^ K⌋₊ := Nat.le_floor hle
    have hle' : a ^ n.factorization a ≤ n := Nat.le_of_dvd hn0 hdvd
    rw [hM]
    exact Nat.lt_succ_of_le ((hpow.le.trans hle').trans hnk)
  have hinj : Set.InjOn F D := by
    intro n hn m hm hnm
    obtain ⟨hn0, -, -⟩ := hD n hn
    obtain ⟨hm0, -, -⟩ := hD m hm
    refine Nat.eq_of_factorization_eq hn0.ne' hm0.ne' fun p => ?_
    by_cases hp : p ∈ P
    · have := congrArg (fun f => f p hp) hnm
      simpa [F] using this
    · rw [hzero n hn p hp, hzero m hm p hp]
  have hWnn : ∀ x, 0 ≤ W x := fun x =>
    Finset.prod_nonneg fun a _ => pow_nonneg (by have := hPge a a.2; positivity) _
  -- a finite geometric series is at most its infinite sum
  have hgeom : ∀ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k ≤ (1 - 1 / (a : ℝ))⁻¹ := by
    intro a ha
    have hr0 : 0 ≤ 1 / (a : ℝ) := by have := hPge a ha; positivity
    have hr1 : 1 / (a : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (hPge a ha)
    have hpos : 0 < 1 - 1 / (a : ℝ) := by linarith
    have h := geom_sum_mul_neg (1 / (a : ℝ)) M
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    linarith [pow_nonneg hr0 M]
  have hprod_geom : ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k = ∑ x ∈ P.pi (fun _ => range M), W x :=
    Finset.prod_sum P (fun _ => range M) (fun a k => (1 / (a : ℝ)) ^ k)
  have hsum_img : ∑ n ∈ D, 1 / (n : ℝ) = ∑ x ∈ D.image F, W x := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun n hn => (hW n hn).symm
  have hsub : ∑ x ∈ D.image F, W x ≤ ∑ x ∈ P.pi (fun _ => range M), W x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
        exact hFmem n hn)
      (fun x _ _ => hWnn x)
  have hgeomprod : ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k ≤ ∏ a ∈ P, (1 - 1 / (a : ℝ))⁻¹ :=
    Finset.prod_le_prod (fun a ha => Finset.sum_nonneg fun k _ => by
      have := hPge a ha
      have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
      exact pow_nonneg this _) hgeom
  have hzK : z ≤ z ^ K := le_self_pow₀ (by linarith) (by omega)
  have hTP := (hT z (z ^ K) hz hzK).1
  have hlog : A * Real.log (z ^ K) / Real.log z = A * K := by
    rw [Real.log_pow]
    field_simp
  calc ∑ n ∈ D, 1 / (n : ℝ) = ∑ x ∈ D.image F, W x := hsum_img
    _ ≤ ∑ x ∈ P.pi (fun _ => range M), W x := hsub
    _ = ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k := hprod_geom.symm
    _ ≤ ∏ a ∈ P, (1 - 1 / (a : ℝ))⁻¹ := hgeomprod
    _ ≤ A * Real.log (z ^ K) / Real.log z := hTP
    _ = A * K := hlog

/-- A rough integer `n ≤ z^K` (with `z ≥ 2`) has at most `2^K` divisors. -/
theorem card_divisors_rough {z : ℝ} (hz : 2 ≤ z) {K : ℕ} {n : ℕ} (hn : n ≠ 0)
    (hr : Rough z n) (hle : (n : ℝ) ≤ z ^ K) : n.divisors.card ≤ 2 ^ K := by
  have hz0 : 0 < z := by linarith
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h.symm
  have hsum : ∑ p ∈ n.primeFactors, n.factorization p ≤ K := by
    have h1 : z ^ (∑ p ∈ n.primeFactors, n.factorization p) ≤ (n : ℝ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      conv_rhs => rw [hprod]
      push_cast
      refine Finset.prod_le_prod (fun _ _ => pow_nonneg hz0.le _) fun p hp => pow_le_pow_left₀ hz0.le ?_ _
      exact (hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
    exact (pow_le_pow_iff_right₀ (by linarith)).1 (h1.trans hle)
  calc n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => Nat.lt_two_pow_self
    _ = 2 ^ ∑ p ∈ n.primeFactors, n.factorization p := (Finset.prod_pow_eq_pow_sum _ _ _)
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hsum

/-- Fiber sums: `∑ 1/g i` is at most the largest fiber times the sum of `1/j` over the image. -/
theorem sum_inv_le_of_fiber {ι : Type*} (s : Finset ι) (g : ι → ℕ) {B : ℝ}
    (hB : ∀ j ∈ s.image g, ((s.filter fun i => g i = j).card : ℝ) ≤ B) :
    ∑ i ∈ s, 1 / (g i : ℝ) ≤ B * ∑ j ∈ s.image g, 1 / (j : ℝ) := by
  calc ∑ i ∈ s, 1 / (g i : ℝ)
      = ∑ j ∈ s.image g, ∑ i ∈ s.filter (fun i => g i = j), 1 / (g i : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) (fun i => 1 / (g i : ℝ))).symm
    _ ≤ ∑ j ∈ s.image g, B * (1 / (j : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hc : ∑ i ∈ s.filter (fun i => g i = j), 1 / (g i : ℝ)
            = ∑ i ∈ s.filter (fun i => g i = j), 1 / (j : ℝ) :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hB j hj) (by positivity)
    _ = B * ∑ j ∈ s.image g, 1 / (j : ℝ) := by rw [Finset.mul_sum]

theorem lcm_le_mul_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a.lcm b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))

theorem rough_lcm {z : ℝ} {a b : ℕ} (ha : Rough z a) (hb : Rough z b) : Rough z (a.lcm b) := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))) with h | h
  · exact ha p hp h
  · exact hb p hp h

/-- The pairs of `S` with a fixed lcm `j` are pairs of divisors of `j`. -/
theorem card_fiber_lcm2 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
    ((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card ≤ j.divisors.card ^ 2 := by
  calc ((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card
      ≤ (j.divisors ×ˢ j.divisors).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_filter] at hx
        have h1 : x.1 ∣ j := by rw [← hx.2]; exact Nat.dvd_lcm_left _ _
        have h2 : x.2 ∣ j := by rw [← hx.2]; exact Nat.dvd_lcm_right _ _
        simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨h1, hj⟩, ⟨h2, hj⟩⟩
    _ = j.divisors.card ^ 2 := by rw [card_product, sq]

/-- The 4-tuples of `S` with a fixed lcm `j` are 4-tuples of divisors of `j`. -/
theorem card_fiber_lcm4 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
      x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card ≤ j.divisors.card ^ 4 := by
  calc ((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card
      ≤ (j.divisors ×ˢ j.divisors ×ˢ j.divisors ×ˢ j.divisors).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_filter] at hx
        obtain ⟨-, hx⟩ := hx
        have h1 : x.1 ∣ j := by rw [← hx]; exact Nat.dvd_lcm_left _ _
        have h2 : x.2.1 ∣ j := by
          rw [← hx]; exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
        have h3 : x.2.2.1 ∣ j := by
          rw [← hx]; exact ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_right _ _)
        have h4 : x.2.2.2 ∣ j := by
          rw [← hx]; exact ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_right _ _)
        simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨h1, hj⟩, ⟨h2, hj⟩, ⟨h3, hj⟩, h4, hj⟩
    _ = j.divisors.card ^ 4 := by rw [card_product, card_product, card_product]; ring

end E424
end

section
/-!
# Section 3 of v2: L12
-/

open Finset

namespace E424

/-- Members of a θ-family are positive, at most `z^200`, and z-rough. -/
theorem isFam_mem {z : ℝ} {S : Finset ℕ} (hz : 2 ≤ z) (hS : IsFam z S) {s : ℕ} (hs : s ∈ S) :
    0 < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s := by
  obtain ⟨h1, h2, h3⟩ := hS s hs
  refine ⟨?_, h2, h3⟩
  have : (0 : ℝ) < s := by linarith
  exact_mod_cast this

/-- **Lemma 12(b)**, four-fold lcm sum over a θ-family. -/
theorem L12_lcm4 : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
    ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ) ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨((2 : ℝ) ^ 800) ^ 4 * (A * ((800 : ℕ) : ℝ)),
    mul_pos (by positivity) (mul_pos hA (by norm_num)), fun z hz S hS => ?_⟩
  have hsum : ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ)
      = ∑ x ∈ S ×ˢ S ×ˢ S ×ˢ S, 1 / ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ) := by
    simp only [Finset.sum_product]
  rw [hsum]
  have hmem : ∀ x ∈ S ×ˢ S ×ˢ S ×ˢ S, 0 < x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) ∧
      ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ) ≤ z ^ 800 ∧
      Rough z (x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))) := by
    intro x hx
    simp only [Finset.mem_product] at hx
    obtain ⟨a1, a2, a3, a4⟩ := hx
    obtain ⟨p1, pa, ra⟩ := isFam_mem hz hS a1
    obtain ⟨p2, pb, rb⟩ := isFam_mem hz hS a2
    obtain ⟨p3, pc, rc⟩ := isFam_mem hz hS a3
    obtain ⟨p4, pd, rd⟩ := isFam_mem hz hS a4
    have hcd := lcm_le_mul_nat p3 p4
    have hbcd := (lcm_le_mul_nat p2 (Nat.lcm_pos p3 p4)).trans (Nat.mul_le_mul_left x.2.1 hcd)
    have habcd := (lcm_le_mul_nat p1 (Nat.lcm_pos p2 (Nat.lcm_pos p3 p4))).trans
      (Nat.mul_le_mul_left x.1 hbcd)
    refine ⟨Nat.lcm_pos p1 (Nat.lcm_pos p2 (Nat.lcm_pos p3 p4)), ?_,
      rough_lcm ra (rough_lcm rb (rough_lcm rc rd))⟩
    have hreal : ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ)
        ≤ (x.1 : ℝ) * ((x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ))) := by
      exact_mod_cast habcd
    calc _ ≤ _ := hreal
      _ ≤ z ^ 200 * (z ^ 200 * (z ^ 200 * z ^ 200)) := by
        gcongr
      _ = z ^ 800 := by ring
  have hB : ∀ j ∈ (S ×ˢ S ×ˢ S ×ˢ S).image
      (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))),
      ((((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 800) ^ 4 := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hpos, hle, hr⟩ := hmem x hx
    have hd : (x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))).divisors.card ≤ 2 ^ 800 :=
      card_divisors_rough hz hpos.ne' hr hle
    have hc := (card_fiber_lcm4 S hpos.ne').trans (Nat.pow_le_pow_left hd 4)
    exact_mod_cast hc
  have hfib := sum_inv_le_of_fiber (S ×ˢ S ×ˢ S ×ˢ S)
    (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))) hB
  have hmass' := hmass z hz 800 (by norm_num)
    ((S ×ˢ S ×ˢ S ×ˢ S).image (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))))
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact hmem x hx)
  calc _ ≤ ((2 : ℝ) ^ 800) ^ 4 * ∑ j ∈ (S ×ˢ S ×ˢ S ×ˢ S).image
        (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))), 1 / (j : ℝ) := hfib
    _ ≤ ((2 : ℝ) ^ 800) ^ 4 * (A * ((800 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)

/-- **Lemma 12(b)**, mass. (Directly: `∑ 1/s ≤ ∏_{z<p≤z^200} (1-1/p)⁻¹`.) -/
theorem L12_mass : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ms S ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨A * ((200 : ℕ) : ℝ), mul_pos hA (by norm_num), fun z hz S hS => ?_⟩
  exact hmass z hz 200 (by norm_num) S fun s hs => isFam_mem hz hS hs

/-- **Lemma 12(b)**, gcd sum (`gcd/(s s') = 1/lcm`). -/
theorem L12_gcd : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
    ∑ s ∈ S, ∑ s' ∈ S, (s.gcd s' : ℝ) / (s * s') ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨((2 : ℝ) ^ 400) ^ 2 * (A * ((400 : ℕ) : ℝ)),
    mul_pos (by positivity) (mul_pos hA (by norm_num)), fun z hz S hS => ?_⟩
  have hgcd : ∀ s ∈ S, ∀ s' ∈ S, (s.gcd s' : ℝ) / (s * s') = 1 / ((s.lcm s' : ℕ) : ℝ) := by
    intro s hs s' hs'
    obtain ⟨hpos, -, -⟩ := isFam_mem hz hS hs
    obtain ⟨hpos', -, -⟩ := isFam_mem hz hS hs'
    have hm : ((s.gcd s' : ℕ) : ℝ) * ((s.lcm s' : ℕ) : ℝ) = (s : ℝ) * s' := by
      exact_mod_cast Nat.gcd_mul_lcm s s'
    have hl : (0 : ℝ) < ((s.lcm s' : ℕ) : ℝ) := by exact_mod_cast Nat.lcm_pos hpos hpos'
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hpos
    have hs0' : (0 : ℝ) < s' := by exact_mod_cast hpos'
    rw [div_eq_div_iff (mul_pos hs0 hs0').ne' hl.ne']
    linear_combination hm
  have hsum : ∑ s ∈ S, ∑ s' ∈ S, (s.gcd s' : ℝ) / (s * s')
      = ∑ x ∈ S ×ˢ S, 1 / ((x.1.lcm x.2 : ℕ) : ℝ) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => hgcd s hs s' hs'
  rw [hsum]
  have hmem : ∀ x ∈ S ×ˢ S, 0 < x.1.lcm x.2 ∧ ((x.1.lcm x.2 : ℕ) : ℝ) ≤ z ^ 400 ∧
      Rough z (x.1.lcm x.2) := by
    intro x hx
    simp only [Finset.mem_product] at hx
    obtain ⟨p1, pa, ra⟩ := isFam_mem hz hS hx.1
    obtain ⟨q1, qb, rb⟩ := isFam_mem hz hS hx.2
    refine ⟨Nat.lcm_pos p1 q1, ?_, rough_lcm ra rb⟩
    have hnat : x.1.lcm x.2 ≤ x.1 * x.2 := lcm_le_mul_nat p1 q1
    have hreal : ((x.1.lcm x.2 : ℕ) : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hnat
    calc _ ≤ (x.1 : ℝ) * (x.2 : ℝ) := hreal
      _ ≤ z ^ 200 * z ^ 200 := by gcongr
      _ = z ^ 400 := by ring
  have hB : ∀ j ∈ (S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2),
      ((((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 400) ^ 2 := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hpos, hle, hr⟩ := hmem x hx
    have hd : (x.1.lcm x.2).divisors.card ≤ 2 ^ 400 := card_divisors_rough hz hpos.ne' hr hle
    have hc := (card_fiber_lcm2 S hpos.ne').trans (Nat.pow_le_pow_left hd 2)
    exact_mod_cast hc
  have hfib := sum_inv_le_of_fiber (S ×ˢ S) (fun x : ℕ × ℕ => x.1.lcm x.2) hB
  have hmass' := hmass z hz 400 (by norm_num) ((S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2))
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact hmem x hx)
  calc _ ≤ ((2 : ℝ) ^ 400) ^ 2 * ∑ j ∈ (S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2), 1 / (j : ℝ) :=
        hfib
    _ ≤ ((2 : ℝ) ^ 400) ^ 2 * (A * ((400 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)

/-- **Lemma 12(c)**, short intervals. -/
theorem L12_short : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ x l : ℝ, 0 < x →
    z ≤ x * l → ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ) ≤ C * l / Real.log z := by
  obtain ⟨C, hC, hT3⟩ := T3_rough_interval
  refine ⟨C, hC, fun z hz S hS x l hx hzl => ?_⟩
  have hlog : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hF : ∀ s ∈ S.filter (fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l)),
      x < (s : ℝ) ∧ (s : ℝ) ≤ x + x * l ∧ Rough z s := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have e : x * (1 + l) = x + x * l := by ring
    exact ⟨hs.2.1, le_of_le_of_eq hs.2.2 e, (isFam_mem hz hS hs.1).2.2⟩
  have hcard := hT3 z (x * l) x hz hzl hx.le _ hF
  calc ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ)
      ≤ ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / x :=
        Finset.sum_le_sum fun s hs => one_div_le_one_div_of_le hx (Finset.mem_filter.1 hs).2.1.le
    _ = ((S.filter fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l)).card : ℝ) * (1 / x) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * (x * l) / Real.log z) * (1 / x) :=
        mul_le_mul_of_nonneg_right hcard (one_div_pos.2 hx).le
    _ = C * l / Real.log z := by
        field_simp

end E424
end

section
/-!
# Section 10: helpers for Lemma 41 (Turán-Kubilius in natural density)

Counting multiples in `(X, 2X]`, expanding the second moment of `rc T - ms T` over pairs of divisors,
and the gcd structure of blocks (distinct blocks are coprime, since each block is rough at a scale below the
next block).
-/

open Finset

namespace E424

/-- The integers of `(X, 2X]` divisible by `d` are within 1 of `X/d`. -/
lemma card_dvd_Ioc_bounds {X : ℝ} (hX : 0 ≤ X) {d : ℕ} (hd : 0 < d) :
    X * (1 / (d : ℝ)) - 1 ≤ ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => d ∣ n)).card ∧
    ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => d ∣ n)).card ≤ X * (1 / (d : ℝ)) + 1 := by
  have h0 := abs_card_multiples_le hX hX hd
  rw [← two_mul] at h0
  have h := abs_le.1 h0
  have e : X * (1 / (d : ℝ)) = X / d := by ring
  rw [e]
  constructor <;> linarith [h.1, h.2]

/-- Expanding the second moment over `I`: a pair `s, t` contributes the multiples of `lcm s t`. -/
lemma sum_sq_expand (I T : Finset ℕ) :
    ∑ n ∈ I, (rc T n - ms T) ^ 2 =
      ∑ s ∈ T, ∑ t ∈ T, ((I.filter fun n => Nat.lcm s t ∣ n).card : ℝ)
        - 2 * ms T * ∑ s ∈ T, ((I.filter fun n => s ∣ n).card : ℝ)
        + ((I.filter fun n => 1 ∣ n).card : ℝ) * ms T ^ 2 := by
  have hpt : ∀ n : ℕ, (rc T n - ms T) ^ 2 =
      ∑ s ∈ T, ∑ t ∈ T, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0)
        - 2 * ms T * ∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0) + ms T ^ 2 := by
    intro n
    have hA : (∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0)) ^ 2 =
        ∑ s ∈ T, ∑ t ∈ T, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0) := by
      rw [sq, sum_mul_sum]
    rw [rc_eq_sum]
    calc _ = (∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0)) ^ 2
          - 2 * ms T * ∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0) + ms T ^ 2 := by ring
      _ = _ := by rw [hA]
  have hlcm : ∀ s t : ℕ, ∑ n ∈ I, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0)
      = ((I.filter fun n => Nat.lcm s t ∣ n).card : ℝ) := by
    intro s t
    rw [← sum_boole (fun n => Nat.lcm s t ∣ n) I]
    refine sum_congr rfl fun n _ => ?_
    by_cases h1 : s ∣ n <;> by_cases h2 : t ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
  have hdiv : ∀ s : ℕ, ∑ n ∈ I, (if s ∣ n then (1 : ℝ) else 0)
      = ((I.filter fun n => s ∣ n).card : ℝ) := fun s => by
    rw [← sum_boole (fun n => s ∣ n) I]
  have h1 : ∑ n ∈ I, ∑ s ∈ T, ∑ t ∈ T, (if s ∣ n then (1 : ℝ) else 0) * (if t ∣ n then (1 : ℝ) else 0)
      = ∑ s ∈ T, ∑ t ∈ T, ((I.filter fun n => Nat.lcm s t ∣ n).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => hlcm s t
  have h2 : ∑ n ∈ I, 2 * ms T * ∑ s ∈ T, (if s ∣ n then (1 : ℝ) else 0)
      = 2 * ms T * ∑ s ∈ T, ((I.filter fun n => s ∣ n).card : ℝ) := by
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun s _ => hdiv s
  have h3 : ∑ n ∈ I, ms T ^ 2 = ((I.filter fun n => 1 ∣ n).card : ℝ) * ms T ^ 2 := by
    rw [filter_true_of_mem fun n _ => one_dvd n, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun n _ => hpt n, sum_add_distrib, sum_sub_distrib, h1, h2, h3]

/-- `1/lcm s t` splits as `1/(s t) + gcd/(s t)` when `gcd > 1`, and equals `1/(s t)` otherwise. -/
lemma one_div_lcm_le (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    1 / (Nat.lcm s t : ℝ) ≤
      1 / ((s : ℝ) * t) + (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) := by
  have hgl : (Nat.gcd s t : ℝ) * (Nat.lcm s t : ℝ) = (s : ℝ) * t := by
    exact_mod_cast Nat.gcd_mul_lcm s t
  have hg : 0 < Nat.gcd s t := Nat.gcd_pos_of_pos_left t hs
  have hst : (0 : ℝ) < (s : ℝ) * t := by positivity
  have hl : (0 : ℝ) < Nat.lcm s t := by exact_mod_cast Nat.lcm_pos hs ht
  have h1st : (0 : ℝ) ≤ 1 / ((s : ℝ) * t) := by positivity
  split_ifs with h1
  · have e : 1 / (Nat.lcm s t : ℝ) = (Nat.gcd s t : ℝ) / ((s : ℝ) * t) := by
      rw [div_eq_div_iff hl.ne' hst.ne']
      linarith [hgl]
    rw [e]
    have : (0 : ℝ) ≤ 1 / ((s : ℝ) * t) := by positivity
    linarith
  · have hg1 : Nat.gcd s t = 1 := by omega
    have hl' : (Nat.lcm s t : ℝ) = (s : ℝ) * t := by
      rw [hg1] at hgl
      push_cast at hgl
      linarith [hgl]
    rw [hl', add_zero]

/-- Block scales increase: `z j ^ 200 ≤ z k` for `j < k < J`. -/
lemma blocks_scale {J : ℕ} {z : ℕ → ℝ} (hz : ∀ j < J, 3 ≤ z j)
    (hmono : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) :
    ∀ j k, j < k → k < J → z j ^ 200 ≤ z k := by
  intro j k hjk
  have hjk' : j + 1 ≤ k := hjk
  clear hjk
  induction k, hjk' using Nat.le_induction with
  | base => intro hkJ; exact hmono j hkJ
  | succ k hjk ih =>
    intro hkJ
    have hk : k < J := by omega
    have h1 : z k ≤ z k ^ 200 := le_self_pow₀ (by linarith [hz k hk]) (by norm_num)
    exact (ih hk).trans (h1.trans (hmono k hkJ))

/-- Two different blocks are coprime: a number of block `j` is at most `z j ^ 200 ≤ z k`,
below every prime factor of a number of block `k`, which is `z k`-rough. -/
lemma gcd_eq_one_of_blocks {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hz : ∀ j < J, 3 ≤ z j) (hfam : ∀ j < J, IsFam (z j) (S j))
    (hscale : ∀ j k, j < k → k < J → z j ^ 200 ≤ z k)
    {j k : ℕ} (hjk : j < k) (hk : k < J) {s t : ℕ} (hs : s ∈ S j) (ht : t ∈ S k) :
    Nat.gcd s t = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_left s t)
  have hpt : p ∣ t := hpg.trans (Nat.gcd_dvd_right s t)
  obtain ⟨hzs, hsz, -⟩ := hfam j (by omega) s hs
  obtain ⟨-, -, hrt⟩ := hfam k hk t ht
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by linarith [hz j (by omega)]
    exact_mod_cast this
  have h2 : (p : ℝ) ≤ s := by exact_mod_cast Nat.le_of_dvd hs0 hps
  have h1 : z k < p := hrt p hp hpt
  linarith [hscale j k hjk hk]

/-- Every element of a union of blocks lies in one block. -/
lemma exists_block_of_mem {J : ℕ} {S : ℕ → Finset ℕ} {T : Finset ℕ} (hT : T = (range J).biUnion S)
    {s : ℕ} (hs : s ∈ T) : ∃ j < J, s ∈ S j := by
  rw [hT, mem_biUnion] at hs
  obtain ⟨j, hj, hsj⟩ := hs
  exact ⟨j, mem_range.1 hj, hsj⟩

/-- Sum over pairs of `T` restricted to `B × B`, for `B ⊆ T`, is at most the sum over `B × B`. -/
lemma sum_ite_block_le (T B : Finset ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ s t, 0 ≤ g s t) :
    ∑ s ∈ T, ∑ t ∈ T, (if s ∈ B ∧ t ∈ B then g s t else 0) ≤ ∑ s ∈ B, ∑ t ∈ B, g s t := by
  rw [← sum_product' (f := fun s t => if s ∈ B ∧ t ∈ B then g s t else 0),
    ← sum_product' (f := g), ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hg p.1 p.2
  intro p hp
  simp only [mem_filter, mem_product] at hp
  exact mem_product.2 hp.2

/-- Swap the order of a triple sum over `T × T × range J`. -/
lemma sum_swap_block (T : Finset ℕ) (J : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ s ∈ T, ∑ t ∈ T, ∑ j ∈ range J, f s t j = ∑ j ∈ range J, ∑ s ∈ T, ∑ t ∈ T, f s t j := by
  calc ∑ s ∈ T, ∑ t ∈ T, ∑ j ∈ range J, f s t j = ∑ s ∈ T, ∑ j ∈ range J, ∑ t ∈ T, f s t j :=
        sum_congr rfl fun s _ => sum_comm
    _ = ∑ j ∈ range J, ∑ s ∈ T, ∑ t ∈ T, f s t j := sum_comm

/-- The gcd part of the second moment: pairs with `gcd > 1` lie in a single block, so their
total weight is at most the sum of the `J` block sums. -/
lemma sum_gcd_gt_le {J : ℕ} {S : ℕ → Finset ℕ} {C : ℝ} {T : Finset ℕ} (hT : T = (range J).biUnion S)
    (hblk : ∀ j < J, ∑ s ∈ S j, ∑ t ∈ S j, (Nat.gcd s t : ℝ) / ((s : ℝ) * t) ≤ C)
    (hcop : ∀ j k, j < J → k < J → j ≠ k → ∀ s ∈ S j, ∀ t ∈ S k, Nat.gcd s t = 1) :
    ∑ s ∈ T, ∑ t ∈ T, (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
      ≤ J * C := by
  have hpair : ∀ s ∈ T, ∀ t ∈ T,
      (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) ≤
        ∑ j ∈ range J, (if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) := by
    intro s hs t ht
    split_ifs with hg
    · obtain ⟨j1, hj1, hs1⟩ := exists_block_of_mem hT hs
      obtain ⟨j2, hj2, ht2⟩ := exists_block_of_mem hT ht
      have hj : j1 = j2 := by
        by_contra hne
        have h1 := hcop j1 j2 hj1 hj2 hne s hs1 t ht2
        rw [h1] at hg
        omega
      subst hj
      calc _ = (if s ∈ S j1 ∧ t ∈ S j1 then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) :=
            (if_pos ⟨hs1, ht2⟩).symm
        _ ≤ _ := single_le_sum (f := fun j => if s ∈ S j ∧ t ∈ S j then
              (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
            (fun j _ => by split_ifs <;> positivity) (mem_range.2 hj1)
    · exact sum_nonneg fun j _ => by split_ifs <;> positivity
  have hg : ∀ s t : ℕ, 0 ≤ (Nat.gcd s t : ℝ) / ((s : ℝ) * t) := fun s t => by positivity
  calc ∑ s ∈ T, ∑ t ∈ T, (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
      ≤ ∑ s ∈ T, ∑ t ∈ T, ∑ j ∈ range J,
          (if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) :=
        sum_le_sum fun s hs => sum_le_sum fun t ht => hpair s hs t ht
    _ = ∑ j ∈ range J, ∑ s ∈ T, ∑ t ∈ T,
          (if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) :=
        sum_swap_block T J (fun s t j =>
          if s ∈ S j ∧ t ∈ S j then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)
    _ ≤ ∑ j ∈ range J, C := sum_le_sum fun j hj =>
        (sum_ite_block_le T (S j) (fun s t => (Nat.gcd s t : ℝ) / ((s : ℝ) * t)) hg).trans
          (hblk j (mem_range.1 hj))
    _ = J * C := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

end E424
end

section
/-!
# Section 10: Lemma 41, Turán-Kubilius in natural density

For blocks `T = ⋃ S_j`, expand `∑ (rc T n - ms T)²` over pairs `s, t ∈ T`. A pair contributes
`X/lcm(s,t)` up to an error of at most 1, and `∑ 1/lcm(s,t) ≤ ms² + ∑_{gcd>1} gcd/(st)`. Pairs with
`gcd > 1` lie in one block, so the last sum is at most `J · C` by L12(b). The error terms total `O(|T|²) ≤ X`.
-/

open Finset

namespace E424

/-- **Lemma 41**, Turán-Kubilius in natural density. -/
theorem L41 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ X : ℝ, 1 ≤ X →
    (∀ s ∈ T, (s : ℝ) ≤ X ^ (0.1 : ℝ)) →
    ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (rc T n - ms T) ^ 2 ≤ C * J * X := by
  obtain ⟨C1, hC1, hG⟩ := L12_gcd
  refine ⟨C1 + 4, by positivity, fun J T hT X hX hTX => ?_⟩
  obtain ⟨z, S, hfam, hmono, hT⟩ := hT
  have hX0 : 0 ≤ X := by linarith
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · have hT0 : T = ∅ := by rw [hT]; simp
    subst hT0
    simp [rc, ms]
  have hz3 : ∀ j < J, 3 ≤ z j := fun j hj => (hfam j hj).1
  have hfam' : ∀ j < J, IsFam (z j) (S j) := fun j hj => (hfam j hj).2
  have hsc := blocks_scale hz3 hmono
  have hcop : ∀ j k, j < J → k < J → j ≠ k → ∀ s ∈ S j, ∀ t ∈ S k, Nat.gcd s t = 1 := by
    intro j k hj hk hne s hs t ht
    rcases lt_or_gt_of_ne hne with h | h
    · exact gcd_eq_one_of_blocks hz3 hfam' hsc h hk hs ht
    · rw [Nat.gcd_comm]
      exact gcd_eq_one_of_blocks hz3 hfam' hsc h hj ht hs
  have hblk : ∀ j < J, ∑ s ∈ S j, ∑ t ∈ S j, (Nat.gcd s t : ℝ) / ((s : ℝ) * t) ≤ C1 :=
    fun j hj => hG (z j) (by linarith [hz3 j hj]) (S j) (hfam' j hj)
  have hgsum := sum_gcd_gt_le hT hblk hcop
  have hpos : ∀ s ∈ T, 0 < s := by
    intro s hs
    obtain ⟨j, hj, hsj⟩ := exists_block_of_mem hT hs
    have h := (hfam' j hj s hsj).1
    have : (0 : ℝ) < s := by linarith [hz3 j hj]
    exact_mod_cast this
  have hms0 : 0 ≤ ms T := ms_nonneg T
  have hmsT : ms T ≤ T.card := by
    unfold ms
    calc ∑ s ∈ T, 1 / (s : ℝ) ≤ ∑ s ∈ T, (1 : ℝ) := sum_le_sum fun s hs => by
          have : (0 : ℝ) < s := by exact_mod_cast hpos s hs
          have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hpos s hs
          rw [div_le_iff₀ this]
          linarith
      _ = T.card := by simp
  have hTcard : (T.card : ℝ) ^ 2 ≤ X := by
    have hsub : T ⊆ Icc 1 ⌊X ^ (0.1 : ℝ)⌋₊ := fun s hs =>
      mem_Icc.2 ⟨hpos s hs, Nat.le_floor (hTX s hs)⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : (T.card : ℝ) ≤ X ^ (0.1 : ℝ) := by
      have : T.card ≤ ⌊X ^ (0.1 : ℝ)⌋₊ := by omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (Real.rpow_nonneg hX0 _))
    have h3 : (T.card : ℝ) ^ 2 ≤ (X ^ (0.1 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    have h4 : (X ^ (0.1 : ℝ)) ^ 2 = X ^ (0.2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
      norm_num
    have h5 : X ^ (0.2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    rw [Real.rpow_one] at h5
    linarith
  rw [sum_sq_expand]
  -- diagonal-free count bounds
  have hA : ∑ s ∈ T, ∑ t ∈ T, (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => Nat.lcm s t ∣ n).card : ℝ) ≤
      X * ∑ s ∈ T, ∑ t ∈ T, 1 / (Nat.lcm s t : ℝ) + (T.card : ℝ) ^ 2 := by
    calc _ ≤ ∑ s ∈ T, ∑ t ∈ T, (X * (1 / (Nat.lcm s t : ℝ)) + 1) :=
          sum_le_sum fun s hs => sum_le_sum fun t ht =>
            (card_dvd_Ioc_bounds hX0 (Nat.lcm_pos (hpos s hs) (hpos t ht))).2
      _ = _ := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
          ring
  have hB : X * ms T - T.card ≤ ∑ s ∈ T, (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => s ∣ n).card : ℝ) := by
    calc X * ms T - T.card = ∑ s ∈ T, (X * (1 / (s : ℝ)) - 1) := by
          unfold ms
          simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
      _ ≤ _ := sum_le_sum fun s hs => (card_dvd_Ioc_bounds hX0 (hpos s hs)).1
  have hc1 : (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => 1 ∣ n).card : ℝ) ≤ X + 1 := by
    have := (card_dvd_Ioc_bounds hX0 one_pos).2
    simpa using this
  have hGsum : ∑ s ∈ T, ∑ t ∈ T, 1 / (Nat.lcm s t : ℝ) ≤ ms T ^ 2 + J * C1 := by
    have hsq : ∑ s ∈ T, ∑ t ∈ T, 1 / ((s : ℝ) * t) = ms T ^ 2 := by
      rw [sq]
      unfold ms
      rw [sum_mul_sum]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => (one_div_mul_one_div _ _).symm
    calc ∑ s ∈ T, ∑ t ∈ T, 1 / (Nat.lcm s t : ℝ)
        ≤ ∑ s ∈ T, ∑ t ∈ T, (1 / ((s : ℝ) * t) +
            (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0)) :=
          sum_le_sum fun s hs => sum_le_sum fun t ht =>
            one_div_lcm_le s t (hpos s hs) (hpos t ht)
      _ = ∑ s ∈ T, ∑ t ∈ T, 1 / ((s : ℝ) * t) +
            ∑ s ∈ T, ∑ t ∈ T, (if 1 < Nat.gcd s t then (Nat.gcd s t : ℝ) / ((s : ℝ) * t) else 0) := by
          simp only [sum_add_distrib]
      _ ≤ ms T ^ 2 + J * C1 := by rw [hsq]; linarith [hgsum]
  have hXJ : X ≤ J * X := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have hsub2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * ms T)
  have hc1' := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (ms T))
  have hG2 := mul_le_mul_of_nonneg_left hGsum hX0
  have hms2 : ms T ^ 2 ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ hms0 hmsT 2
  have hmsc : ms T * T.card ≤ (T.card : ℝ) * T.card :=
    mul_le_mul_of_nonneg_right hmsT (Nat.cast_nonneg _)
  nlinarith

end E424
end

section
/-!
# Section 10: Lemma 42 (proved from Lemma 41)
-/

open Finset

namespace E424

/-- `#(B ∩ (X, 2X])`. -/
noncomputable def bcount (X : ℝ) : ℝ := ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n

/-- **Lemma 42.** -/
theorem L42 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ X : ℝ, 2 ≤ X →
    (∀ s ∈ T, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ X ^ (0.1 : ℝ)) →
    bcount X * ms T ≤ (∑ s ∈ T, bcount (X / s)) + C * Real.sqrt J * X + ms T := by
  obtain ⟨C, hC, h41⟩ := L41
  refine ⟨Real.sqrt (2 * C), by positivity, fun J T hT X hX hmem => ?_⟩
  have hX0 : 0 < X := by linarith
  set I := Ioc ⌊X⌋₊ ⌊2 * X⌋₊ with hI
  have hmemI : ∀ n ∈ I, X < n ∧ (n : ℝ) ≤ 2 * X := fun n hn => by
    rw [hI, mem_Ioc, Nat.floor_lt hX0.le, Nat.le_floor_iff (by positivity)] at hn; exact hn
  have hcardI : (I.card : ℝ) ≤ 2 * X := by
    have : I.card ≤ ⌊2 * X⌋₊ := by rw [hI, Nat.card_Ioc]; omega
    calc (I.card : ℝ) ≤ ⌊2 * X⌋₊ := by exact_mod_cast this
      _ ≤ 2 * X := Nat.floor_le (by positivity)
  -- shift by one
  have hshift : bcount X - 1 ≤ ∑ n ∈ I, f (n - 1) := by
    unfold bcount
    have hle : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
    have hre : ∑ n ∈ I, f (n - 1) = ∑ n ∈ Ico ⌊X⌋₊ ⌊2 * X⌋₊, f n := by
      refine sum_bij' (fun n _ => n - 1) (fun n _ => n + 1) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [hI, mem_Ioc, mem_Ico] <;> intros <;> first | omega | trivial
    rw [hre]
    have h1 : ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n ≤ (∑ n ∈ Ico ⌊X⌋₊ ⌊2 * X⌋₊, f n) + f ⌊2 * X⌋₊ := by
      have hsub : Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ⊆ insert ⌊2 * X⌋₊ (Ico ⌊X⌋₊ ⌊2 * X⌋₊) := by
        intro n hn
        simp only [mem_Ioc, mem_insert, mem_Ico] at hn ⊢
        omega
      refine (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => f_nonneg n).trans ?_
      rw [sum_insert (by simp)]
      linarith
    linarith [f_le_one ⌊2 * X⌋₊]
  -- divisor side
  have hdiv : ∑ n ∈ I, f (n - 1) * rc T n ≤ ∑ s ∈ T, bcount (X / s) := by
    have h1 : ∑ n ∈ I, f (n - 1) * rc T n = ∑ s ∈ T, ∑ n ∈ I with s ∣ n, f (n - 1) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [rc_eq_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [h1]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hsA, hs3, hsX⟩ := hmem s hs
    have hs1 : 1 ≤ s := by omega
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    unfold bcount
    have h2 : ∑ n ∈ I with s ∣ n, f (n - 1) =
        ∑ y ∈ Ioc ⌊X / s⌋₊ ⌊2 * (X / s)⌋₊, f (s * y - 1) := by
      symm
      refine sum_bij' (fun y _ => s * y) (fun n _ => n / s) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        rw [mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity),
          div_lt_iff₀ hs0, mul_div_assoc', le_div_iff₀ hs0] at hy
        rw [mem_filter, hI, mem_Ioc, Nat.floor_lt hX0.le, Nat.le_floor_iff (by positivity)]
        push_cast
        exact ⟨⟨by linarith, by linarith⟩, dvd_mul_right s y⟩
      · intro n hn
        obtain ⟨hn, y, rfl⟩ := mem_filter.mp hn
        have := hmemI _ hn
        rw [Nat.mul_div_cancel_left y hs1, mem_Ioc, Nat.floor_lt (by positivity),
          Nat.le_floor_iff (by positivity), div_lt_iff₀ hs0, mul_div_assoc', le_div_iff₀ hs0]
        push_cast at this
        exact ⟨by linarith, by linarith⟩
      · intro y _; exact Nat.mul_div_cancel_left y hs1
      · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
      · intro y _; rfl
    rw [h2]
    refine sum_le_sum fun y hy => ?_
    rw [mem_Ioc, Nat.floor_lt (by positivity), div_lt_iff₀ hs0] at hy
    by_cases hyU : y ∈ U
    · refine L4 hsA hyU fun hsy => ?_
      have h3 : (s : ℝ) * s ≤ X := by
        calc (s : ℝ) * s ≤ X ^ (0.1 : ℝ) * X ^ (0.1 : ℝ) := by gcongr
          _ = X ^ (0.2 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
          _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = X := Real.rpow_one X
      rw [← hsy] at hy
      linarith [hy.1]
    · rw [f_eq_zero_of_not_U hyU]
      refine (f_eq_zero_of_not_U fun hU => hyU ?_).le
      have hy1 : 1 ≤ y := by
        by_contra h0
        have : y = 0 := by omega
        rw [this] at hy
        have := hy.1
        simp at this
        linarith
      exact (mem_U_iff_of_mod hs3 hy1).mp hU
  -- Cauchy-Schwarz
  have hcs : ∑ n ∈ I, |rc T n - ms T| ≤ Real.sqrt (2 * C) * Real.sqrt J * X := by
    have h1 := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) fun n => |rc T n - ms T|
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
    have h2 := h41 J T hT X (by linarith) fun s hs => (hmem s hs).2.2
    have h3 : (∑ n ∈ I, |rc T n - ms T|) ^ 2 ≤ (Real.sqrt (2 * C) * Real.sqrt J * X) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      calc _ ≤ (I.card : ℝ) * ∑ n ∈ I, (rc T n - ms T) ^ 2 := h1
        _ ≤ 2 * X * (C * J * X) := by
            refine mul_le_mul hcardI h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    exact le_of_sq_le_sq h3 (by positivity)
  have hsplit : (∑ n ∈ I, f (n - 1)) * ms T ≤
      ∑ n ∈ I, f (n - 1) * rc T n + ∑ n ∈ I, |rc T n - ms T| := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    have h1 := neg_abs_le (rc T n - ms T)
    have h2 := f_nonneg (n - 1)
    have h3 := f_le_one (n - 1)
    have h4 := abs_nonneg (rc T n - ms T)
    nlinarith
  have hms := ms_nonneg T
  nlinarith

end E424
end

section
/-!
# Section 10: Lemma 43

Exchange the sums. For a fixed `n` in the window `(X/z^200, 2X/z]`, the `s ∈ S` with `n ∈ (X/s, 2X/s]`
are the `s` with `X/n < s ≤ 2X/n`. If `2X/n < z` there are none, since every `s ∈ S` exceeds `z`.
Otherwise they are `z`-rough numbers in an interval of length `2X/n ≥ z`, and T3 counts them by
`2X/(n log z)`.
-/

open Finset

namespace E424

/-- **Lemma 43.** -/
theorem L43 : ∃ C > 0, ∀ z : ℝ, 4 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ X : ℝ, 1 ≤ X →
    ∑ s ∈ S, bcount (X / s) ≤ C * X / Real.log z * (Win.mk (X / z ^ 200) (2 * X / z)).sum f := by
  obtain ⟨C, hC, hT3⟩ := T3_rough_interval
  refine ⟨2 * C, by positivity, fun z hz S hS X hX => ?_⟩
  have hz0 : 0 < z := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hlog : 0 < Real.log z := Real.log_pos (by linarith)
  set V := Ioc ⌊X / z ^ 200⌋₊ ⌊2 * X / z⌋₊ with hV
  have hW : (Win.mk (X / z ^ 200) (2 * X / z)).sum f = ∑ n ∈ V, f n / n := rfl
  -- the `s`-term, as a sum over the window `V`
  have hsV : ∀ s ∈ S, bcount (X / s) =
      ∑ n ∈ V, if (X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) then f n else 0 := by
    intro s hs
    obtain ⟨hzs, hsz, -⟩ := hS s hs
    have hs0 : (0 : ℝ) < s := by linarith
    have hsub : Ioc ⌊X / s⌋₊ ⌊2 * (X / s)⌋₊ ⊆ V := by
      intro n hn
      rw [mem_Ioc] at hn ⊢
      have h1 : X / z ^ 200 ≤ X / s := div_le_div_of_nonneg_left hX0 hs0 hsz
      have h2 : 2 * (X / s) ≤ 2 * X / z := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by linarith) hz0 hzs.le
      exact ⟨lt_of_le_of_lt (Nat.floor_mono h1) hn.1, hn.2.trans (Nat.floor_mono h2)⟩
    have hfilt : V.filter (fun n : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) =
        Ioc ⌊X / s⌋₊ ⌊2 * (X / s)⌋₊ := by
      ext n
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨(Nat.floor_lt (div_nonneg hX0 hs0.le)).2 h1,
          (Nat.le_floor_iff (by have := div_nonneg hX0 hs0.le; linarith)).2 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hsub (mem_Ioc.2 ⟨h1, h2⟩), (Nat.floor_lt (div_nonneg hX0 hs0.le)).1 h1,
          (Nat.le_floor_iff (by have := div_nonneg hX0 hs0.le; linarith)).1 h2⟩
    unfold bcount
    rw [← sum_filter, hfilt]
  -- for a fixed `n` in the window, at most `2C X/(n log z)` divisors `s ∈ S`
  have key : ∀ n ∈ V, ((S.filter fun s : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)).card : ℝ) ≤
      2 * C * X / n / Real.log z := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hiff : ∀ s : ℕ, 0 < (s : ℝ) →
        ((X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) ↔ (X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n))) := by
      intro s hs
      rw [div_lt_iff₀ hs, div_lt_iff₀ hn0, ← mul_div_assoc, le_div_iff₀ hs, ← mul_div_assoc,
        le_div_iff₀ hn0, mul_comm (n : ℝ) s]
    have hfilt : S.filter (fun s : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) =
        S.filter (fun s : ℕ => X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n)) :=
      filter_congr fun s hs => hiff s (by linarith [(hS s hs).1])
    rw [hfilt]
    rcases lt_or_ge (2 * (X / n)) z with hlt | hge
    · have hempty : S.filter (fun s : ℕ => X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n)) = ∅ :=
        filter_eq_empty_iff.2 fun s hs hP => by linarith [(hS s hs).1, hP.2]
      rw [hempty, card_empty, Nat.cast_zero]
      have : 0 ≤ X / (n : ℝ) := div_nonneg hX0 hn0.le
      positivity
    · have hcard := hT3 z (2 * (X / n)) (X / n) (by linarith) hge (div_nonneg hX0 hn0.le)
        (S.filter fun s : ℕ => X / (n : ℝ) < s ∧ (s : ℝ) ≤ 2 * (X / n)) fun s hs => by
          have hsS := (mem_filter.1 hs).1
          have hP := (mem_filter.1 hs).2
          exact ⟨hP.1, by linarith [hP.2], (hS s hsS).2.2⟩
      calc _ ≤ _ := hcard
        _ = _ := by ring
  calc ∑ s ∈ S, bcount (X / s)
      = ∑ s ∈ S, ∑ n ∈ V, (if (X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) then f n else 0) :=
        sum_congr rfl hsV
    _ = ∑ n ∈ V, ∑ s ∈ S, (if (X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)) then f n else 0) :=
        sum_comm
    _ = ∑ n ∈ V, f n * ((S.filter fun s : ℕ => X / (s : ℝ) < n ∧ (n : ℝ) ≤ 2 * (X / s)).card : ℝ) := by
        refine sum_congr rfl fun n _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ V, f n * (2 * C * X / n / Real.log z) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (key n hn) (f_nonneg n)
    _ = 2 * C * X / Real.log z * (Win.mk (X / z ^ 200) (2 * X / z)).sum f := by
        rw [hW, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        ring

end E424
end

section
/-!
# The theorem: `generatedSet` has natural density 2/3

Proved from Proposition L, Lemmas 11, 42, 43.
-/

open Finset Filter

namespace E424

/-- Missing integers have small logarithmic weight in long windows. -/
def WindowBound : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ W : Win, 3 ≤ W.lo → W.lo < W.hi →
    N ≤ W.lo → η * Real.log W.lo ≤ W.len → W.sum f ≤ ε * W.len

/-- The count of missing integers on a dyadic interval is sublinear. -/
theorem bcount_small (window : WindowBound) (ε : ℝ) (hε : 0 < ε) : ∃ X0 ≥ (1 : ℝ), ∀ X ≥ X0, bcount X ≤ ε * X := by
  obtain ⟨cS, hcS, z0, h11⟩ := L11
  obtain ⟨C42, hC42, h42⟩ := L42
  obtain ⟨C43, hC43, h43⟩ := L43
  -- choose `J`
  obtain ⟨j, hj⟩ := exists_nat_ge (3 * C42 / (cS * ε))
  set J := (j + 1) ^ 2 with hJ
  have hsJ : Real.sqrt (J : ℝ) = j + 1 := by
    rw [hJ]; push_cast; exact Real.sqrt_sq (by positivity)
  have hJ0 : (0 : ℝ) < J := by rw [hJ]; positivity
  have hj' : 3 * C42 ≤ cS * ε * (j + 1) := by
    rw [div_le_iff₀ (by positivity)] at hj; nlinarith [mul_pos hcS hε]
  have hJC : C42 * Real.sqrt J ≤ cS * J * (ε / 3) := by
    have : (J : ℝ) = (j + 1) * (j + 1) := by rw [hJ]; push_cast; ring
    rw [hsJ, this]
    have : 0 < (j : ℝ) + 1 := by positivity
    nlinarith
  -- scales `z_i = X^{e_i}`
  set e : ℕ → ℝ := fun i => 200 ^ i / (10 * 200 ^ J) with he
  have he0 : ∀ i, 0 < e i := fun i => by simp only [he]; positivity
  have hes : ∀ i, e i * 200 = e (i + 1) := fun i => by simp only [he, pow_succ]; ring
  have he1 : ∀ i, i < J → e i * 200 ≤ 0.1 := fun i hi => by
    rw [hes]
    simp only [he]
    rw [div_le_iff₀ (by positivity)]
    have : (200 : ℝ) ^ (i + 1) ≤ 200 ^ J := pow_le_pow_right₀ (by norm_num) hi
    linarith
  set η := 199 * e 0 with hη
  have hη0 : 0 < η := by have := he0 0; positivity
  have hemono : ∀ i, e 0 ≤ e i := fun i => by
    simp only [he]
    gcongr
    · norm_num
    · exact Nat.zero_le i
  set ε1 := cS * ε / (3 * (200 * C43)) with hε1
  have hε10 : 0 < ε1 := by positivity
  obtain ⟨N, hN⟩ := window η hη0 ε1 hε10
  have ev : ∀ᶠ X : ℝ in atTop, max 4 z0 ≤ X ^ e 0 ∧ max 3 N ≤ X ^ (0.9 : ℝ) ∧ max 2 (3 / ε) ≤ X :=
    ((tendsto_rpow_atTop (he0 0)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _).and (eventually_ge_atTop _))
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp ev
  refine ⟨max 1 X0, le_max_left _ _, fun X hX => ?_⟩
  obtain ⟨hz, h9, hX2'⟩ := hX0 X ((le_max_right _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX2'
  have hXε : 3 / ε ≤ X := (le_max_right _ _).trans hX2'
  have hX1 : 1 ≤ X := by linarith
  have hXp : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set z : ℕ → ℝ := fun i => X ^ e i with hzdef
  have hz4 : ∀ i, max 4 z0 ≤ z i := fun i =>
    hz.trans (Real.rpow_le_rpow_of_exponent_le hX1 (hemono i))
  have hzpos : ∀ i, 0 < z i := fun i => Real.rpow_pos_of_pos hXp _
  have hz200 : ∀ i, z i ^ 200 = z (i + 1) := fun i => by
    simp only [hzdef]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le, ← hes]; norm_num
  have hz200' : ∀ i, i < J → z i ^ 200 ≤ X ^ (0.1 : ℝ) := fun i hi => by
    rw [hz200]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    rw [← hes]; exact he1 i hi
  choose S hS using fun i => h11 (z i) ((le_max_right _ _).trans (hz4 i)) 53 (Or.inl rfl)
  set T := (range J).biUnion S with hT
  have hblocks : IsBlocks J T :=
    ⟨z, S, fun i _ => ⟨by linarith [(le_max_left _ _).trans (hz4 i)], (hS i).fam⟩,
      fun i _ => (hz200 i).le, rfl⟩
  have hzmono : ∀ i k, i ≤ k → z i ≤ z k := fun i k hik => by
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    simp only [he]
    gcongr
    norm_num
  have hdisj : ∀ i ∈ range J, ∀ k ∈ range J, i ≠ k → Disjoint (S i) (S k) := by
    have key : ∀ i k, i < k → Disjoint (S i) (S k) := fun i k hik => by
      refine disjoint_left.mpr fun s hs hs' => ?_
      have h1 := ((hS i).fam s hs).2.1
      have h2 := ((hS k).fam s hs').1
      rw [hz200] at h1
      have := hzmono (i + 1) k hik
      linarith
    intro i _ k _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact key i k h
    · exact (key k i h).symm
  have hmsT : cS * J ≤ ms T := by
    have : ms T = ∑ i ∈ range J, ms (S i) := by unfold ms; rw [hT, sum_biUnion hdisj]
    rw [this]
    calc cS * J = ∑ i ∈ range J, cS := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ => (hS i).mass
  have hmsT0 : 0 < ms T := lt_of_lt_of_le (by positivity) hmsT
  have hmem : ∀ s ∈ T, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ X ^ (0.1 : ℝ) := by
    intro s hs
    obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hs
    have h1 := (hS i).mem s hs
    exact ⟨h1.1, by omega, (((hS i).fam s hs).2.1).trans (hz200' i (mem_range.mp hi))⟩
  have main := h42 J T hblocks X hX2 hmem
  -- each block
  have hblock : ∀ i ∈ range J, ∑ s ∈ S i, bcount (X / s) ≤ 200 * C43 * ε1 * X := by
    intro i hi
    have hz4' : 4 ≤ z i := (le_max_left _ _).trans (hz4 i)
    have hlz : 0 < Real.log (z i) := Real.log_pos (by linarith)
    refine (h43 (z i) hz4' (S i) (hS i).fam X hX1).trans ?_
    set W : Win := ⟨X / z i ^ 200, 2 * X / z i⟩ with hW
    have hlo : X ^ (0.9 : ℝ) ≤ W.lo := by
      change _ ≤ X / z i ^ 200
      rw [le_div_iff₀ (by have := hzpos i; positivity)]
      calc X ^ (0.9 : ℝ) * z i ^ 200 ≤ X ^ (0.9 : ℝ) * X ^ (0.1 : ℝ) := by
            gcongr; exact hz200' i (mem_range.mp hi)
        _ = X := by rw [← Real.rpow_add hXp]; norm_num
    have hlen : W.len = Real.log 2 + 199 * Real.log (z i) := by
      have hp := hzpos i
      have : W.hi / W.lo = 2 * z i ^ 199 := by
        change (2 * X / z i) / (X / z i ^ 200) = _
        field_simp
      rw [Win.len, this, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    have hlz2 : Real.log 2 ≤ Real.log (z i) := Real.log_le_log (by norm_num) (by linarith)
    have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have hlogz : Real.log (z i) = e i * Real.log X := Real.log_rpow hXp _
    have hWlo3 : 3 ≤ W.lo := ((le_max_left _ _).trans h9).trans hlo
    have hWloX : W.lo ≤ X := by
      change X / z i ^ 200 ≤ X
      exact div_le_self hXp.le (one_le_pow₀ (by linarith))
    have hlt : W.lo < W.hi := by
      have hpos : 0 < W.len := by rw [hlen]; positivity
      by_contra hcon
      rw [not_lt] at hcon
      have hhi : 0 < W.hi := by
        have := hzpos i
        change 0 < 2 * X / z i
        positivity
      have : W.len ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr hcon)
      linarith
    have hP := hN W hWlo3 hlt (((le_max_right _ _).trans h9).trans hlo) (by
      rw [hlen, hlogz, hη]
      have h1 : Real.log W.lo ≤ Real.log X := Real.log_le_log (by linarith) hWloX
      have h2 := hemono i
      have h3 := he0 0
      calc 199 * e 0 * Real.log W.lo ≤ 199 * e 0 * Real.log X := by gcongr
        _ ≤ 199 * e i * Real.log X := by gcongr
        _ ≤ _ := by linarith)
    calc C43 * X / Real.log (z i) * W.sum f
        ≤ C43 * X / Real.log (z i) * (ε1 * (200 * Real.log (z i))) := by
          gcongr
          refine hP.trans ?_
          gcongr
          rw [hlen]; linarith
      _ = 200 * C43 * ε1 * X := by field_simp
  have hsumT : ∑ s ∈ T, bcount (X / s) ≤ J * (200 * C43 * ε1 * X) := by
    rw [hT, sum_biUnion hdisj]
    calc _ ≤ ∑ i ∈ range J, 200 * C43 * ε1 * X := sum_le_sum hblock
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hε1' : 200 * C43 * ε1 = cS * (ε / 3) := by rw [hε1]; field_simp
  rw [hε1'] at hsumT
  have h1X : 1 ≤ ε / 3 * X := by
    rw [div_le_iff₀ hε] at hXε; linarith
  have hfin : bcount X * ms T ≤ ε * X * ms T := by
    have e1 : J * (cS * (ε / 3) * X) ≤ ε / 3 * X * ms T := by
      calc J * (cS * (ε / 3) * X) = ε / 3 * X * (cS * J) := by ring
        _ ≤ _ := by gcongr
    have e2 : C42 * Real.sqrt J * X ≤ ε / 3 * X * ms T := by
      calc C42 * Real.sqrt J * X ≤ cS * J * (ε / 3) * X := by gcongr
        _ = ε / 3 * X * (cS * J) := by ring
        _ ≤ _ := by gcongr
    have e3 : ms T ≤ ε / 3 * X * ms T := by nlinarith
    linarith
  exact le_of_mul_le_mul_right hfin hmsT0

/-- `#(B ∩ [1, x])`. -/
noncomputable def bsum (x : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n

theorem bsum_le_self (x : ℝ) (hx : 0 ≤ x) : bsum x ≤ x := by
  unfold bsum
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊, f n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : ℝ) := sum_le_sum fun n _ => f_le_one n
    _ = ⌊x⌋₊ := by simp
    _ ≤ x := Nat.floor_le hx

theorem bsum_double (x : ℝ) (hx : 0 ≤ x) : bsum x = bsum (x / 2) + bcount (x / 2) := by
  unfold bsum bcount
  rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), show 2 * (x / 2) = x by ring,
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono (by linarith))]

theorem bsum_small (window : WindowBound) (ε : ℝ) (hε : 0 < ε) : ∃ K ≥ (0 : ℝ), ∀ x ≥ 0, bsum x ≤ K + ε * x := by
  obtain ⟨X0, hX0, h⟩ := bcount_small window ε hε
  refine ⟨2 * X0, by positivity, ?_⟩
  have key : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 2 ^ n * X0 → bsum x ≤ 2 * X0 + ε * x := by
    intro n
    induction n with
    | zero =>
        intro x hx hle
        have := bsum_le_self x hx
        have : 0 ≤ ε * x := by positivity
        rw [pow_zero, one_mul] at hle
        linarith
    | succ n ih =>
        intro x hx hle
        rcases le_or_gt x (2 * X0) with h1 | h1
        · have := bsum_le_self x hx
          have : 0 ≤ ε * x := by positivity
          linarith
        · have e1 := ih (x / 2) (by positivity) (by rw [pow_succ] at hle; linarith)
          have e2 := h (x / 2) (by linarith)
          rw [bsum_double x hx]
          linarith
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_ge (x / X0)
  refine key n x hx ?_
  rw [div_le_iff₀ (by linarith)] at hn
  have : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  nlinarith

open Classical in
/-- `#(U ∩ [0, n)) = 2n/3 + O(1)`. -/
theorem card_U (n : ℕ) :
    |(((range n).filter (· ∈ U)).card : ℝ) - 2 / 3 * n| ≤ 2 := by
  have key : ∀ n : ℕ, (n = 0 → ((range n).filter (· ∈ U)).card = 0) ∧
      (0 < n → n % 3 = 0 → 3 * ((range n).filter (· ∈ U)).card + 3 = 2 * n) ∧
      (n % 3 = 1 → 3 * ((range n).filter (· ∈ U)).card + 2 = 2 * n) ∧
      (n % 3 = 2 → 3 * ((range n).filter (· ∈ U)).card + 4 = 2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [range_add_one, filter_insert]
        have hU : n ∈ U ↔ 1 ≤ n ∧ n % 3 ≠ 1 := Iff.rfl
        by_cases h : n ∈ U
        · rw [if_pos h, card_insert_of_notMem (by simp)]
          rw [hU] at h
          omega
        · rw [if_neg h]
          rw [hU] at h
          omega
  have hk := key n
  have h1 : 3 * ((range n).filter (· ∈ U)).card ≤ 2 * n := by omega
  have h2 : 2 * n ≤ 3 * ((range n).filter (· ∈ U)).card + 4 := by omega
  have h1' : 3 * (((range n).filter (· ∈ U)).card : ℝ) ≤ 2 * n := by exact_mod_cast h1
  have h2' : 2 * (n : ℝ) ≤ 3 * (((range n).filter (· ∈ U)).card : ℝ) + 4 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

open Classical in
theorem card_A (n : ℕ) : |(((range n).filter (· ∈ A)).card : ℝ) - 2 / 3 * n| ≤ 2 + bsum n := by
  have hsub : (range n).filter (· ∈ A) ⊆ (range n).filter (· ∈ U) := fun m hm => by
    rw [mem_filter] at *; exact ⟨hm.1, A_subset_U hm.2⟩
  have hdiff : (((range n).filter (· ∈ U)).card : ℝ) - ((range n).filter (· ∈ A)).card ≤ bsum n := by
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 : ((((range n).filter (· ∈ U)) \ ((range n).filter (· ∈ A))).card : ℝ) ≤ bsum n := by
      unfold bsum f ind
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine Nat.cast_le.mpr (card_le_card fun m hm => ?_)
      obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hmn, hmU⟩ := Finset.mem_filter.mp hm1
      have hmA : m ∉ A := fun h => hm2 (Finset.mem_filter.mpr ⟨hmn, h⟩)
      rw [mem_range] at hmn
      rw [mem_filter, mem_Ioc, Nat.floor_natCast]
      exact ⟨⟨hmU.1, hmn.le⟩, hmU, hmA⟩
    have h1' : ((((range n).filter (· ∈ U)) \ ((range n).filter (· ∈ A))).card : ℝ) +
        ((range n).filter (· ∈ A)).card = ((range n).filter (· ∈ U)).card := by exact_mod_cast h1
    linarith
  have hle : (((range n).filter (· ∈ A)).card : ℝ) ≤ ((range n).filter (· ∈ U)).card := by
    exact_mod_cast card_le_card hsub
  have hU := abs_le.mp (card_U n)
  rw [abs_le]; constructor <;> linarith [hU.1, hU.2]

/-- The natural density of the set is `2/3`. -/
theorem hasDensity_two_thirds (window : WindowBound) :
    Tendsto (fun n : ℕ => ((A ∩ Set.Iio n).ncard : ℝ) / n) atTop (nhds (2 / 3)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := bsum_small window (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * (2 + K) / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : 3 * (2 + K) ≤ ε * n := by
    rw [div_le_iff₀ hε] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    nlinarith
  have hpd : (A ∩ Set.Iio n) = (((range n).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext m; simp [and_comm]
  rw [hpd, Set.ncard_coe_finset, Real.dist_eq]
  have h1 := card_A n
  have h2 := hK n hn0.le
  have h3 : (((range n).filter (· ∈ A)).card : ℝ) / n - 2 / 3 =
      (((range n).filter (· ∈ A)).card - 2 / 3 * n) / n := by field_simp
  rw [h3, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  have : 0 < ε * n := by positivity
  linarith

end E424

end

theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R3.H2 := by
  intro long_windows
  apply E424.hasDensity_two_thirds
  intro η hη ε hε
  obtain ⟨N, hN⟩ := long_windows η hη ε hε
  refine ⟨N, fun W hlo hlt hNlo hlen => ?_⟩
  classical
  have hf (n : ℕ) : E424.f n =
      if (1 ≤ n ∧ n % 3 ≠ 1 ∧ n ∉ Erdos424.generatedSet) then (1 : ℝ) else 0 := by
    split_ifs with h
    · exact E424.ind_true ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · exact E424.ind_false fun hB => h ⟨hB.1.1, hB.1.2, hB.2⟩
  simp only [E424.Win.sum, E424.Win.pts, E424.Win.len, hf]
  exact hN W.lo W.hi hlo hlt hNlo hlen
