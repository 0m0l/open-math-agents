import OMAReductions.R_oeis_a007921_R2

/-!
For the even gaps not divisible by three, pair the two residual
gap classes 6m+2 and 6m+4. Explicit prime witnesses cover a new
bounded interval in both classes through a common block checker.
Source: https://oeis.org/A007921
-/

namespace OMA.R_oeis_a007921_R2_H2_R1

open OMA.S_oeis_a007921

private def good (m : ℕ) (r : ℕ × ℕ) : Prop :=
  r.1.Prime ∧ (r.1+6*m+2).Prime ∧ r.2.Prime ∧ (r.2+6*m+4).Prime

private instance (m : ℕ) (r : ℕ × ℕ) : Decidable (good m r) := by
  unfold good
  infer_instance

private def checked (b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | r :: rs => decide (good b r) && checked (b+1) rs

private theorem fromBlock (m b : ℕ) (rs : List (ℕ × ℕ)) (hl : b ≤ m)
    (hh : m < b + rs.length) (ok : checked b rs = true) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  induction rs generalizing b with
  | nil => simp at hh; omega
  | cons r rs ih =>
    simp only [List.length_cons] at hh
    change (decide (good b r) && checked (b+1) rs) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases eq : m = b
    · subst m
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ok.1
      exact ⟨⟨_, r.1, h₂, h₁, by omega⟩, ⟨_, r.2, h₄, h₃, by omega⟩⟩
    · exact ih (b+1) (by omega) (by omega) ok.2

set_option maxRecDepth 16384 in
private theorem block167 (m : ℕ) (hl : 167 ≤ m) (hh : m ≤ 190) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 167
    [(5, 3), (3, 7), (3, 3), (11, 7), (3, 3), (5, 3), (11, 7), (3, 3),
     (11, 7), (3, 3), (5, 3), (17, 19), (11, 13), (5, 3), (3, 3), (3, 7),
     (3, 7), (3, 43), (5, 3), (5, 3), (5, 3), (23, 19), (17, 13), (11, 7)] hl (by change m < 191; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block191 (m : ℕ) (hl : 191 ≤ m) (hh : m ≤ 214) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 191
    [(3, 3), (17, 7), (3, 19), (5, 3), (29, 7), (3, 7), (3, 7), (3, 31),
     (5, 3), (11, 13), (5, 3), (3, 7), (3, 7), (3, 3), (5, 3), (11, 19),
     (5, 3), (29, 7), (3, 19), (17, 13), (11, 7), (3, 3), (3, 7), (3, 3)] hl (by change m < 215; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block215 (m : ℕ) (hl : 215 ≤ m) (hh : m ≤ 238) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 215
    [(5, 3), (3, 3), (3, 13), (11, 7), (3, 3), (5, 3), (53, 31), (47, 31),
     (41, 19), (53, 13), (29, 7), (3, 7), (3, 7), (3, 37), (5, 3), (17, 43),
     (11, 19), (5, 3), (23, 7), (3, 19), (11, 13), (5, 3), (3, 3), (3, 7)] hl (by change m < 239; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block239 (m : ℕ) (hl : 239 ≤ m) (hh : m ≤ 262) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 239
    [(3, 13), (5, 3), (3, 3), (5, 3), (11, 19), (5, 3), (11, 7), (3, 3),
     (3, 3), (3, 7), (3, 13), (29, 7), (3, 13), (17, 7), (3, 31), (5, 3),
     (11, 19), (5, 3), (5, 3), (3, 7), (3, 13), (5, 3), (3, 13), (5, 3)] hl (by change m < 263; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block263 (m : ℕ) (hl : 263 ≤ m) (hh : m ≤ 286) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 263
    [(3, 19), (11, 13), (5, 3), (3, 7), (3, 3), (3, 7), (3, 3), (5, 3),
     (29, 7), (3, 31), (17, 67), (11, 19), (5, 3), (5, 3), (3, 3), (23, 37),
     (17, 19), (11, 13), (5, 3), (3, 3), (23, 7), (3, 13), (11, 7), (3, 3)] hl (by change m < 287; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block287 (m : ℕ) (hl : 287 ≤ m) (hh : m ≤ 310) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 287
    [(17, 7), (3, 79), (5, 3), (5, 3), (5, 3), (5, 3), (17, 61), (11, 19),
     (5, 3), (5, 3), (3, 3), (11, 19), (5, 3), (29, 7), (3, 13), (17, 7),
     (3, 67), (5, 3), (29, 13), (23, 7), (3, 31), (11, 19), (5, 3), (5, 3)] hl (by change m < 311; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block311 (m : ℕ) (hl : 311 ≤ m) (hh : m ≤ 334) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 311
    [(3, 3), (3, 3), (53, 7), (3, 13), (41, 7), (3, 7), (3, 7), (3, 19),
     (17, 13), (11, 7), (3, 3), (17, 13), (11, 7), (3, 3), (41, 19), (29, 13),
     (23, 7), (3, 7), (3, 19), (5, 3), (5, 3), (3, 3), (3, 37), (5, 3)] hl (by change m < 335; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block335 (m : ℕ) (hl : 335 ≤ m) (hh : m ≤ 358) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 335
    [(5, 3), (11, 7), (3, 3), (23, 7), (3, 31), (11, 19), (5, 3), (29, 7),
     (3, 7), (3, 13), (11, 7), (3, 3), (3, 3), (23, 7), (3, 13), (11, 7),
     (3, 3), (17, 13), (11, 7), (3, 3), (5, 3), (3, 3), (17, 7), (3, 61)] hl (by change m < 359; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block359 (m : ℕ) (hl : 359 ≤ m) (hh : m ≤ 382) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 359
    [(5, 3), (17, 43), (11, 37), (5, 3), (23, 31), (17, 19), (11, 13), (5, 3),
     (3, 7), (3, 31), (5, 3), (17, 13), (11, 7), (3, 3), (3, 31), (5, 3),
     (17, 13), (11, 7), (3, 3), (3, 37), (5, 3), (5, 3), (5, 3), (3, 13)] hl (by change m < 383; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block383 (m : ℕ) (hl : 383 ≤ m) (hh : m ≤ 406) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 383
    [(11, 7), (3, 3), (29, 19), (23, 13), (17, 7), (3, 7), (3, 3), (5, 3),
     (3, 7), (3, 37), (11, 19), (5, 3), (5, 3), (3, 3), (5, 3), (3, 7),
     (3, 13), (71, 7), (3, 7), (3, 7), (3, 19), (11, 13), (5, 3), (3, 7)] hl (by change m < 407; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block407 (m : ℕ) (hl : 407 ≤ m) (hh : m ≤ 430) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 407
    [(3, 13), (17, 7), (3, 19), (5, 3), (5, 3), (3, 67), (23, 61), (17, 43),
     (11, 37), (5, 3), (17, 37), (11, 19), (5, 3), (17, 7), (3, 13), (5, 3),
     (3, 7), (3, 3), (5, 3), (59, 19), (29, 13), (23, 7), (3, 13), (11, 7)] hl (by change m < 431; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block431 (m : ℕ) (hl : 431 ≤ m) (hh : m ≤ 454) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 431
    [(3, 3), (23, 13), (17, 7), (3, 13), (5, 3), (3, 13), (23, 7), (3, 31),
     (11, 19), (5, 3), (11, 7), (3, 3), (3, 31), (5, 3), (5, 3), (5, 3),
     (3, 3), (3, 7), (3, 13), (5, 3), (3, 3), (5, 3), (11, 7), (3, 3)] hl (by change m < 455; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block455 (m : ℕ) (hl : 455 ≤ m) (hh : m ≤ 478) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 455
    [(17, 7), (3, 13), (5, 3), (3, 37), (11, 19), (5, 3), (23, 7), (3, 13),
     (11, 7), (3, 3), (5, 3), (3, 3), (29, 13), (23, 7), (3, 19), (11, 13),
     (5, 3), (3, 7), (3, 19), (5, 3), (5, 3), (3, 19), (23, 13), (17, 7)] hl (by change m < 479; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block479 (m : ℕ) (hl : 479 ≤ m) (hh : m ≤ 502) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 479
    [(3, 19), (5, 3), (29, 7), (3, 7), (3, 7), (3, 19), (5, 3), (53, 7),
     (3, 13), (23, 7), (3, 19), (11, 13), (5, 3), (3, 7), (3, 7), (3, 3),
     (29, 37), (23, 19), (17, 13), (11, 7), (3, 3), (17, 7), (3, 13), (5, 3)] hl (by change m < 503; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

set_option maxRecDepth 16384 in
private theorem block503 (m : ℕ) (hl : 503 ≤ m) (hh : m ≤ 511) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  exact fromBlock m 503
    [(3, 19), (11, 13), (5, 3), (3, 43), (5, 3), (11, 31), (5, 3), (5, 3),
     (11, 13)] hl (by change m < 512; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good])

theorem bounded (m : ℕ) (hl : 167 ≤ m) (hh : m ≤ 511) :
    IsPrimeDiff (6*m+2) ∧ IsPrimeDiff (6*m+4) := by
  rcases le_or_gt m 334 with hlo | hhi
  ·
    rcases le_or_gt m 238 with hlo | hhi
    ·
      rcases le_or_gt m 190 with hlo | hhi
      ·
        exact block167 m (by omega) (by omega)
      ·
        rcases le_or_gt m 214 with hlo | hhi
        ·
          exact block191 m (by omega) (by omega)
        ·
          exact block215 m (by omega) (by omega)
    ·
      rcases le_or_gt m 286 with hlo | hhi
      ·
        rcases le_or_gt m 262 with hlo | hhi
        ·
          exact block239 m (by omega) (by omega)
        ·
          exact block263 m (by omega) (by omega)
      ·
        rcases le_or_gt m 310 with hlo | hhi
        ·
          exact block287 m (by omega) (by omega)
        ·
          exact block311 m (by omega) (by omega)
  ·
    rcases le_or_gt m 430 with hlo | hhi
    ·
      rcases le_or_gt m 382 with hlo | hhi
      ·
        rcases le_or_gt m 358 with hlo | hhi
        ·
          exact block335 m (by omega) (by omega)
        ·
          exact block359 m (by omega) (by omega)
      ·
        rcases le_or_gt m 406 with hlo | hhi
        ·
          exact block383 m (by omega) (by omega)
        ·
          exact block407 m (by omega) (by omega)
    ·
      rcases le_or_gt m 478 with hlo | hhi
      ·
        rcases le_or_gt m 454 with hlo | hhi
        ·
          exact block431 m (by omega) (by omega)
        ·
          exact block455 m (by omega) (by omega)
      ·
        rcases le_or_gt m 502 with hlo | hhi
        ·
          exact block479 m (by omega) (by omega)
        ·
          exact block503 m (by omega) (by omega)

def H1 : Prop := ∀ m : ℕ, 511 < m → IsPrimeDiff (6*m+2)

def H2 : Prop := ∀ m : ℕ, 511 < m → IsPrimeDiff (6*m+4)

theorem main : H1 → H2 → OMA.R_oeis_a007921_R2.H2 := by
  intro h₂ h₄ k hk he h3
  have ev : k % 2 = 0 := Nat.even_iff.mp he
  have nv : k % 3 ≠ 0 := fun z => h3 (Nat.dvd_of_mod_eq_zero z)
  let m := k / 6
  have lo : 167 ≤ m := by omega
  have cases : k = 6*m+2 ∨ k = 6*m+4 := by omega
  rcases cases with eq | eq
  · rw [eq]
    rcases le_or_gt m 511 with hs | hs
    · exact (bounded m lo hs).1
    · exact h₂ m hs
  · rw [eq]
    rcases le_or_gt m 511 with hs | hs
    · exact (bounded m lo hs).2
    · exact h₄ m hs

end OMA.R_oeis_a007921_R2_H2_R1
