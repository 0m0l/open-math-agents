import OMAReductions.R_oeis_a307087_R1

/-!
# Affine descent and zero-hit elimination for `oeis-a307087.R1.H1`

We eliminate seven infinite affine congruence classes of `k` for the starting pair
`(2*k + 2, 3*k + 4)`:
- `k = 1260*t + 1172` (4 steps → `(0, 0)`, reaching the fixed point `(0, 0)` immediately)
- `k = 10*t + 5`      (3 steps → `(2*(3*t + 1) + 2, 3*(3*t + 1) + 4)`, `k' = 3*t + 1 < k`)
- `k = 275*t + 203`   (4 steps → `(2*(180*t + 133) + 2, 3*(180*t + 133) + 4)`, `k' = 180*t + 133 < k`)
- `k = 1260*t + 892`  (4 steps → `(2*(468*t + 331) + 2, 3*(468*t + 331) + 4)`, `k' = 468*t + 331 < k`)
- `k = 150*t + 100`   (5 steps → `(2*(144*t + 97) + 2, 3*(144*t + 97) + 4)`, `k' = 144*t + 97 < k`)
- `k = 3025*t + 2898` (6 steps → `(2*(2205*t + 2113) + 2, 3*(2205*t + 2113) + 4)`, `k' = 2205*t + 2113 < k`)
- `k = 750*t + 350`   (7 steps → `(2*(36*t + 16) + 2, 3*(36*t + 16) + 4)`, `k' = 36*t + 16 < k`)

Combined with strong induction on `k`, this reduces `OMA.R_oeis_a307087_R1.H1` to the
remaining `k % 5 = 0` branch (`H1`) and `k % 5 ≠ 0` branch (`H2`).
-/

namespace OMA.R_oeis_a307087_R1_H1_R1

open OMA.S_oeis_a307087 OMA.R_oeis_a307087_R1 Filter

/-- Remaining `k ≡ 0 (mod 5)` cases after eliminating `10*t + 5`, `150*t + 100`, and `750*t + 350`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 5 = 0 → k % 10 ≠ 5 → k % 150 ≠ 100 → k % 750 ≠ 350 →
    ∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
      let u := step^[j] (2 * k + 2, 3 * k + 4)
      u.1 + u.2 ≤ B

/-- Remaining `k ≢ 0 (mod 5)` cases after eliminating `275*t + 203`, `1260*t + 892`,
`1260*t + 1172`, and `3025*t + 2898`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 5 ≠ 0 → k % 275 ≠ 203 → k % 1260 ≠ 892 → k % 1260 ≠ 1172 → k % 3025 ≠ 2898 →
    ∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
      let u := step^[j] (2 * k + 2, 3 * k + 4)
      u.1 + u.2 ≤ B

section

private lemma frequently_pull_back {u v : ℕ × ℕ} (s : ℕ) (hs : step^[s] u = v)
    {B : ℕ} (h : ∃ᶠ j : ℕ in atTop, (step^[j] v).1 + (step^[j] v).2 ≤ B) :
    ∃ᶠ j : ℕ in atTop, (step^[j] u).1 + (step^[j] u).2 ≤ B := by
  rw [Filter.frequently_atTop] at h ⊢
  intro N
  obtain ⟨j, hj, hB⟩ := h N
  refine ⟨j + s, by omega, ?_⟩
  simpa only [Function.iterate_add_apply, hs] using hB

private lemma step_affine (b a r q : ℕ) (hq : a * b = r + (a + b + 1) * q)
    (hr : r < a + b + 1) :
    step (b, a) = (a, r) := by
  apply Prod.ext
  · rfl
  · change a * b % (a + b + 1) = r
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma orbit_zero_fixed (j : ℕ) : step^[j] (0, 0) = (0, 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private lemma orbit_mod1260_1172 (t : ℕ) :
    step^[4] (2 * (1260 * t + 1172) + 2, 3 * (1260 * t + 1172) + 4) = (0, 0) := by
  have h0 : (2 * (1260 * t + 1172) + 2, 3 * (1260 * t + 1172) + 4) =
      (2520 * t + 2346, 3780 * t + 3520) := by ext <;> ring
  have s1 := step_affine (2520 * t + 2346) (3780 * t + 3520) (3276 * t + 3051) (1512 * t + 1407)
    (by ring) (by omega)
  have s2 := step_affine (3780 * t + 3520) (3276 * t + 3051) (936 * t + 872) (1755 * t + 1634)
    (by ring) (by omega)
  have s3 := step_affine (3276 * t + 3051) (936 * t + 872) 0 (728 * t + 678)
    (by ring) (by omega)
  have s4 : step (936 * t + 872, 0) = (0, 0) := by
    simp [step]
  change step (step (step (step _))) = _
  rw [h0, s1, s2, s3, s4]

private lemma orbit_mod10_5 (t : ℕ) :
    step^[3] (2 * (10 * t + 5) + 2, 3 * (10 * t + 5) + 4) =
      (2 * (3 * t + 1) + 2, 3 * (3 * t + 1) + 4) := by
  have h0 : (2 * (10 * t + 5) + 2, 3 * (10 * t + 5) + 4) = (20 * t + 12, 30 * t + 19) := by
    ext <;> ring
  have s1 := step_affine (20 * t + 12) (30 * t + 19) (6 * t + 4) (12 * t + 7)
    (by ring) (by omega)
  have s2 := step_affine (30 * t + 19) (6 * t + 4) (6 * t + 4) (5 * t + 3)
    (by ring) (by omega)
  have s3 : step (6 * t + 4, 6 * t + 4) = (2 * (3 * t + 1) + 2, 3 * (3 * t + 1) + 4) := by
    rw [show (6 * t + 4, 6 * t + 4) = (2 * (3 * t + 1) + 2, 2 * (3 * t + 1) + 2) by ext <;> ring]
    exact even_first (3 * t + 1)
  change step (step (step _)) = _
  rw [h0, s1, s2, s3]

private lemma orbit_mod275_203 (t : ℕ) :
    step^[4] (2 * (275 * t + 203) + 2, 3 * (275 * t + 203) + 4) =
      (2 * (180 * t + 133) + 2, 3 * (180 * t + 133) + 4) := by
  have h0 : (2 * (275 * t + 203) + 2, 3 * (275 * t + 203) + 4) =
      (550 * t + 408, 825 * t + 613) := by ext <;> ring
  have s1 := step_affine (550 * t + 408) (825 * t + 613) (990 * t + 736) (330 * t + 244)
    (by ring) (by omega)
  have s2 := step_affine (825 * t + 613) (990 * t + 736) (360 * t + 268) (450 * t + 334)
    (by ring) (by omega)
  have s3 := step_affine (990 * t + 736) (360 * t + 268) (360 * t + 268) (264 * t + 196)
    (by ring) (by omega)
  have s4 : step (360 * t + 268, 360 * t + 268) =
      (2 * (180 * t + 133) + 2, 3 * (180 * t + 133) + 4) := by
    rw [show (360 * t + 268, 360 * t + 268) =
      (2 * (180 * t + 133) + 2, 2 * (180 * t + 133) + 2) by ext <;> ring]
    exact even_first (180 * t + 133)
  change step (step (step (step _))) = _
  rw [h0, s1, s2, s3, s4]

private lemma orbit_mod1260_892 (t : ℕ) :
    step^[4] (2 * (1260 * t + 892) + 2, 3 * (1260 * t + 892) + 4) =
      (2 * (468 * t + 331) + 2, 3 * (468 * t + 331) + 4) := by
  have h0 : (2 * (1260 * t + 892) + 2, 3 * (1260 * t + 892) + 4) =
      (2520 * t + 1786, 3780 * t + 2680) := by ext <;> ring
  have s1 := step_affine (2520 * t + 1786) (3780 * t + 2680) (3276 * t + 2323) (1512 * t + 1071)
    (by ring) (by omega)
  have s2 := step_affine (3780 * t + 2680) (3276 * t + 2323) (936 * t + 664) (1755 * t + 1244)
    (by ring) (by omega)
  have s3 := step_affine (3276 * t + 2323) (936 * t + 664) (936 * t + 664) (728 * t + 516)
    (by ring) (by omega)
  have s4 : step (936 * t + 664, 936 * t + 664) =
      (2 * (468 * t + 331) + 2, 3 * (468 * t + 331) + 4) := by
    rw [show (936 * t + 664, 936 * t + 664) =
      (2 * (468 * t + 331) + 2, 2 * (468 * t + 331) + 2) by ext <;> ring]
    exact even_first (468 * t + 331)
  change step (step (step (step _))) = _
  rw [h0, s1, s2, s3, s4]

private lemma orbit_mod150_100 (t : ℕ) :
    step^[5] (2 * (150 * t + 100) + 2, 3 * (150 * t + 100) + 4) =
      (2 * (144 * t + 97) + 2, 3 * (144 * t + 97) + 4) := by
  have h0 : (2 * (150 * t + 100) + 2, 3 * (150 * t + 100) + 4) =
      (300 * t + 202, 450 * t + 304) := by ext <;> ring
  have s1 := step_affine (300 * t + 202) (450 * t + 304) (90 * t + 61) (180 * t + 121)
    (by ring) (by omega)
  have s2 := step_affine (450 * t + 304) (90 * t + 61) (360 * t + 244) (75 * t + 50)
    (by ring) (by omega)
  have s3 := step_affine (90 * t + 61) (360 * t + 244) (288 * t + 196) (72 * t + 48)
    (by ring) (by omega)
  have s4 := step_affine (360 * t + 244) (288 * t + 196) (288 * t + 196) (160 * t + 108)
    (by ring) (by omega)
  have s5 : step (288 * t + 196, 288 * t + 196) =
      (2 * (144 * t + 97) + 2, 3 * (144 * t + 97) + 4) := by
    rw [show (288 * t + 196, 288 * t + 196) =
      (2 * (144 * t + 97) + 2, 2 * (144 * t + 97) + 2) by ext <;> ring]
    exact even_first (144 * t + 97)
  change step (step (step (step (step _)))) = _
  rw [h0, s1, s2, s3, s4, s5]

private lemma orbit_mod3025_2898 (t : ℕ) :
    step^[6] (2 * (3025 * t + 2898) + 2, 3 * (3025 * t + 2898) + 4) =
      (2 * (2205 * t + 2113) + 2, 3 * (2205 * t + 2113) + 4) := by
  have h0 : (2 * (3025 * t + 2898) + 2, 3 * (3025 * t + 2898) + 4) =
      (6050 * t + 5798, 9075 * t + 8698) := by ext <;> ring
  have s1 := step_affine (6050 * t + 5798) (9075 * t + 8698) (10890 * t + 10438) (3630 * t + 3478)
    (by ring) (by omega)
  have s2 := step_affine (9075 * t + 8698) (10890 * t + 10438) (3960 * t + 3796) (4950 * t + 4744)
    (by ring) (by omega)
  have s3 := step_affine (10890 * t + 10438) (3960 * t + 3796) (6930 * t + 6643) (2904 * t + 2783)
    (by ring) (by omega)
  have s4 := step_affine (3960 * t + 3796) (6930 * t + 6643) (4410 * t + 4228) (2520 * t + 2415)
    (by ring) (by omega)
  have s5 := step_affine (6930 * t + 6643) (4410 * t + 4228) (4410 * t + 4228) (2695 * t + 2583)
    (by ring) (by omega)
  have s6 : step (4410 * t + 4228, 4410 * t + 4228) =
      (2 * (2205 * t + 2113) + 2, 3 * (2205 * t + 2113) + 4) := by
    rw [show (4410 * t + 4228, 4410 * t + 4228) =
      (2 * (2205 * t + 2113) + 2, 2 * (2205 * t + 2113) + 2) by ext <;> ring]
    exact even_first (2205 * t + 2113)
  change step (step (step (step (step (step _))))) = _
  rw [h0, s1, s2, s3, s4, s5, s6]

private lemma orbit_mod750_350 (t : ℕ) :
    step^[7] (2 * (750 * t + 350) + 2, 3 * (750 * t + 350) + 4) =
      (2 * (36 * t + 16) + 2, 3 * (36 * t + 16) + 4) := by
  have h0 : (2 * (750 * t + 350) + 2, 3 * (750 * t + 350) + 4) =
      (1500 * t + 702, 2250 * t + 1054) := by ext <;> ring
  have s1 := step_affine (1500 * t + 702) (2250 * t + 1054) (450 * t + 211) (900 * t + 421)
    (by ring) (by omega)
  have s2 := step_affine (2250 * t + 1054) (450 * t + 211) (1800 * t + 844) (375 * t + 175)
    (by ring) (by omega)
  have s3 := step_affine (450 * t + 211) (1800 * t + 844) (1440 * t + 676) (360 * t + 168)
    (by ring) (by omega)
  have s4 := step_affine (1800 * t + 844) (1440 * t + 676) (360 * t + 169) (800 * t + 375)
    (by ring) (by omega)
  have s5 := step_affine (1440 * t + 676) (360 * t + 169) (72 * t + 34) (288 * t + 135)
    (by ring) (by omega)
  have s6 := step_affine (360 * t + 169) (72 * t + 34) (72 * t + 34) (60 * t + 28)
    (by ring) (by omega)
  have s7 : step (72 * t + 34, 72 * t + 34) =
      (2 * (36 * t + 16) + 2, 3 * (36 * t + 16) + 4) := by
    rw [show (72 * t + 34, 72 * t + 34) =
      (2 * (36 * t + 16) + 2, 2 * (36 * t + 16) + 2) by ext <;> ring]
    exact even_first (36 * t + 16)
  change step (step (step (step (step (step (step _)))))) = _
  rw [h0, s1, s2, s3, s4, s5, s6, s7]

end

theorem main : H1 → H2 → OMA.R_oeis_a307087_R1.H1 := by
  intro h₁ h₂ k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk10 : k % 10 = 5
    · let t := k / 10
      have hk : k = 10 * t + 5 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (3 * t + 1) (by omega)
      exact ⟨B, hk ▸ frequently_pull_back 3 (orbit_mod10_5 t) hB⟩
    by_cases hk150 : k % 150 = 100
    · let t := k / 150
      have hk : k = 150 * t + 100 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (144 * t + 97) (by omega)
      exact ⟨B, hk ▸ frequently_pull_back 5 (orbit_mod150_100 t) hB⟩
    by_cases hk750 : k % 750 = 350
    · let t := k / 750
      have hk : k = 750 * t + 350 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (36 * t + 16) (by omega)
      exact ⟨B, hk ▸ frequently_pull_back 7 (orbit_mod750_350 t) hB⟩
    by_cases hk275 : k % 275 = 203
    · let t := k / 275
      have hk : k = 275 * t + 203 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (180 * t + 133) (by omega)
      exact ⟨B, hk ▸ frequently_pull_back 4 (orbit_mod275_203 t) hB⟩
    by_cases hk1260_892 : k % 1260 = 892
    · let t := k / 1260
      have hk : k = 1260 * t + 892 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (468 * t + 331) (by omega)
      exact ⟨B, hk ▸ frequently_pull_back 4 (orbit_mod1260_892 t) hB⟩
    by_cases hk1260_1172 : k % 1260 = 1172
    · let t := k / 1260
      have hk : k = 1260 * t + 1172 := by dsimp [t]; omega
      refine ⟨0, hk ▸ frequently_pull_back 4 (orbit_mod1260_1172 t) ?_⟩
      exact Filter.Frequently.of_forall fun j => by rw [orbit_zero_fixed]; decide
    by_cases hk3025 : k % 3025 = 2898
    · let t := k / 3025
      have hk : k = 3025 * t + 2898 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (2205 * t + 2113) (by omega)
      exact ⟨B, hk ▸ frequently_pull_back 6 (orbit_mod3025_2898 t) hB⟩
    by_cases hk5 : k % 5 = 0
    · exact h₁ k hk5 hk10 hk150 hk750
    · exact h₂ k hk5 hk275 hk1260_892 hk1260_1172 hk3025

end OMA.R_oeis_a307087_R1_H1_R1
