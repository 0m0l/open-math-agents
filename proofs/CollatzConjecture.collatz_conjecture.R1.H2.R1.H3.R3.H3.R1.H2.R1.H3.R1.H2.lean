import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Finite Collatz Stopping Times on `[900000, 1200000)`

Verifies Collatz finite stopping times on `[900000, 1200000)` via a 10-step mod-1024 affine sieve
and three accelerated bounded blocks.
-/

namespace Collatz900k

open CollatzConjecture

private def astep (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else (3 * x + 1) / 2

private lemma astep_sound (x : ℕ) : ∃ s : ℕ, collatzStep^[s] x = astep x := by
  unfold astep
  cases h : Nat.beq (x % 2) 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : x % 2 ≠ 0 := fun h0 => by
      have ht : Nat.beq (x % 2) 0 = true := Nat.beq_eq.mpr h0
      rw [h] at ht
      exact Bool.noConfusion ht
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    have he2 : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
    refine ⟨2, ?_⟩
    change collatzStep (collatzStep x) = (3 * x + 1) / 2
    unfold collatzStep
    rw [if_neg ho, if_pos he2]
  · simp only [↓reduceIte]
    have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    refine ⟨1, ?_⟩
    change collatzStep x = x / 2
    unfold collatzStep
    rw [if_pos he]

private def dropsBelow (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x => if Nat.blt x target then true else dropsBelow target fuel (astep x)

private lemma dropsBelow_sound (target : ℕ) : ∀ fuel x : ℕ,
    dropsBelow target fuel x = true → ∃ i : ℕ, collatzStep^[i] x < target
  | 0, x, h => by
    simp only [dropsBelow, Nat.blt_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [dropsBelow] at h
    cases hx : Nat.blt x target
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi⟩ := dropsBelow_sound target fuel (astep x) h
      obtain ⟨s, hs⟩ := astep_sound x
      refine ⟨i + s, ?_⟩
      rw [Function.iterate_add_apply, hs]
      exact hi
    · exact ⟨0, Nat.blt_eq.mp hx⟩

private def affineDrops (r0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => Nat.ble a 1024 && Nat.blt (a * 878 + b) (1024 * 878 + r0)
  | fuel + 1, a, b =>
    if Nat.ble a 1024 && Nat.blt (a * 878 + b) (1024 * 878 + r0) then true
    else if Nat.beq (a % 2) 0 then
      if Nat.beq (b % 2) 0 then affineDrops r0 fuel (a / 2) (b / 2)
      else affineDrops r0 fuel (3 * (a / 2)) ((3 * b + 1) / 2)
    else false

private lemma affine_lt_of_base {r0 q a b : ℕ} (hq : 878 ≤ q)
    (ha : a ≤ 1024) (hbase : a * 878 + b < 1024 * 878 + r0) :
    a * q + b < 1024 * q + r0 := by
  have hmul : a * (q - 878) ≤ 1024 * (q - 878) := Nat.mul_le_mul_right (q - 878) ha
  have haq : a * q = a * 878 + a * (q - 878) := by
    rw [← Nat.mul_add, show 878 + (q - 878) = q by omega]
  have hmq : 1024 * q = 1024 * 878 + 1024 * (q - 878) := by
    rw [← Nat.mul_add, show 878 + (q - 878) = q by omega]
  omega

private lemma affineDrops_sound (r0 q : ℕ) (hq : 878 ≤ q) : ∀ fuel a b : ℕ,
    affineDrops r0 fuel a b = true → ∃ i : ℕ, collatzStep^[i] (a * q + b) < 1024 * q + r0
  | 0, a, b, h => by
    simp only [affineDrops, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact ⟨0, affine_lt_of_base hq h.1 h.2⟩
  | fuel + 1, a, b, h => by
    simp only [affineDrops] at h
    cases hstop : (Nat.ble a 1024 && Nat.blt (a * 878 + b) (1024 * 878 + r0))
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : Nat.beq (a % 2) 0
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [ha, ↓reduceIte] at h
        have ha0 : a % 2 = 0 := Nat.beq_eq.mp ha
        have ha2 : a = 2 * (a / 2) := by omega
        have haq2 : a * q = 2 * (a / 2 * q) := by
          conv_lhs => rw [ha2]
          ring
        cases hb : Nat.beq (b % 2) 0
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          have hbne : b % 2 ≠ 0 := fun h0 => by
            have ht : Nat.beq (b % 2) 0 = true := Nat.beq_eq.mpr h0
            rw [hb] at ht
            exact Bool.noConfusion ht
          have hb1 : b % 2 = 1 := by omega
          obtain ⟨i, hi⟩ := affineDrops_sound r0 q hq fuel (3 * (a / 2)) ((3 * b + 1) / 2) h
          obtain ⟨s, hs⟩ := astep_sound (a * q + b)
          have hstep : astep (a * q + b) = 3 * (a / 2) * q + (3 * b + 1) / 2 := by
            unfold astep
            have hmod : (a * q + b) % 2 = 1 := by omega
            have hbeq : Nat.beq ((a * q + b) % 2) 0 = false := by rw [hmod]; rfl
            rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 : 3 * (a * q) = 2 * (3 * (a / 2) * q) := by
              conv_lhs => rw [haq2]
              ring
            have hsum : 3 * (a * q + b) + 1 = 2 * (3 * (a / 2) * q + (3 * b + 1) / 2) := by
              rw [Nat.mul_add, h1]
              omega
            omega
          refine ⟨i + s, ?_⟩
          rw [Function.iterate_add_apply, hs, hstep]
          exact hi
        · simp only [hb, ↓reduceIte] at h
          have hb0 : b % 2 = 0 := Nat.beq_eq.mp hb
          obtain ⟨i, hi⟩ := affineDrops_sound r0 q hq fuel (a / 2) (b / 2) h
          obtain ⟨s, hs⟩ := astep_sound (a * q + b)
          have hstep : astep (a * q + b) = a / 2 * q + b / 2 := by
            unfold astep
            have hmod : (a * q + b) % 2 = 0 := by omega
            have hbeq : Nat.beq ((a * q + b) % 2) 0 = true := by rw [hmod]; rfl
            rw [hbeq]
            simp only [↓reduceIte]
            have hsum : a * q + b = 2 * (a / 2 * q + b / 2) := by omega
            omega
          refine ⟨i + s, ?_⟩
          rw [Function.iterate_add_apply, hs, hstep]
          exact hi
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hstop
      exact ⟨0, affine_lt_of_base hq hstop.1 hstop.2⟩

private def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkBlock f lo d && checkBlock f (lo + 2 ^ d) d

private lemma checkBlock_sound {f : ℕ → Bool} : ∀ d lo q : ℕ,
    checkBlock f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [checkBlock, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkBlock_sound d lo q h.1 h1 hlt
    · exact checkBlock_sound d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

private def res1024 : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283,
   303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623,
   639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927,
   935, 959, 991, 1007, 1019, 1023]

private def checkR (r : ℕ) : Bool :=
  res1024.any (fun x => Nat.beq x r) || affineDrops r 10 1024 r

private def checkQ (q : ℕ) : Bool :=
  res1024.all fun r =>
    let n := 1024 * q + r
    if Nat.blt n 900000 || Nat.ble 1200000 n then true
    else dropsBelow n 225 n

private lemma checkR_ok : checkBlock checkR 0 10 = true := by decide +kernel
private lemma checkQ_1 : checkBlock checkQ 878 7 = true := by decide +kernel
private lemma checkQ_2 : checkBlock checkQ 1006 7 = true := by decide +kernel
private lemma checkQ_3 : checkBlock checkQ 1134 6 = true := by decide +kernel

end Collatz900k

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H2 := by
  intro n hlo hhi _
  have hdiv : 1024 * (n / 1024) + n % 1024 = n := Nat.div_add_mod n 1024
  have hr_ok : Collatz900k.checkR (n % 1024) = true :=
    Collatz900k.checkBlock_sound 10 0 (n % 1024) Collatz900k.checkR_ok
      (Nat.zero_le _) (by have := Nat.mod_lt n (by decide : 0 < 1024); omega)
  simp only [Collatz900k.checkR, Bool.or_eq_true] at hr_ok
  rcases hr_ok with hmem | hdrop
  · rw [List.any_eq_true] at hmem
    obtain ⟨r, hr_in, hreq⟩ := hmem
    have hreq' : r = n % 1024 := Nat.beq_eq.mp hreq
    rw [hreq'] at hr_in
    have hq_ok : Collatz900k.checkQ (n / 1024) = true := by
      by_cases h1 : n / 1024 < 1006
      · exact Collatz900k.checkBlock_sound 7 878 (n / 1024) Collatz900k.checkQ_1
          (by omega) (by omega)
      · by_cases h2 : n / 1024 < 1134
        · exact Collatz900k.checkBlock_sound 7 1006 (n / 1024) Collatz900k.checkQ_2
            (by omega) (by omega)
        · exact Collatz900k.checkBlock_sound 6 1134 (n / 1024) Collatz900k.checkQ_3
            (by omega) (by omega)
    dsimp only [Collatz900k.checkQ] at hq_ok
    have hr := List.all_eq_true.mp hq_ok (n % 1024) hr_in
    rw [hdiv] at hr
    have h1 : Nat.blt n 900000 = false := by
      cases hc : Nat.blt n 900000
      · rfl
      · have := Nat.blt_eq.mp hc; omega
    have h2 : Nat.ble 1200000 n = false := by
      cases hc : Nat.ble 1200000 n
      · rfl
      · have := Nat.ble_eq.mp hc; omega
    rw [h1, h2] at hr
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hr
    exact Collatz900k.dropsBelow_sound n 225 n hr
  · have hq : 878 ≤ n / 1024 := by omega
    have hres := Collatz900k.affineDrops_sound (n % 1024) (n / 1024) hq 10 1024 (n % 1024) hdrop
    rwa [hdiv] at hres
