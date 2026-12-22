import OMAReductions.R_oeis_a307087_R1

/-!
# Affine zero-hit and self-descent elimination for `oeis-a307087.R1.H2`

We eliminate five infinite affine congruence classes of `k` for the starting pair
`(3*k + 3, 6*k + 6)`:
- `k = 4563*t + 1306`  (5 steps → `(0, 0)`, reaching the fixed point `(0, 0)` immediately)
- `k = 3978*t + 1672`  (6 steps → `(0, 0)`, reaching the fixed point `(0, 0)` immediately)
- `k = 59163*t + 7141` (5 steps → `(0, 0)`, reaching the fixed point `(0, 0)` immediately)
- `k = 21450*t + 17152` (4 steps → `(3*(10384*t + 8303) + 3, 6*(10384*t + 8303) + 6)`, `k' < k`)
- `k = 59163*t + 27343` (4 steps → `(3*(3280*t + 1515) + 3, 6*(3280*t + 1515) + 6)`, `k' < k`)

Combined with strong induction on `k`, this reduces `OMA.R_oeis_a307087_R1.H2` to the
remaining even `k % 2 = 0` branch (`H1`) and odd `k % 2 = 1` branch (`H2`).
-/

namespace OMA.R_oeis_a307087_R1_H2_R1

open OMA.S_oeis_a307087 OMA.R_oeis_a307087_R1 Filter

/-- Remaining even `k` cases after eliminating `4563*t + 1306`, `3978*t + 1672`,
`59163*t + 7141`, `21450*t + 17152`, and `59163*t + 27343`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 0 →
    k % 4563 ≠ 1306 → k % 3978 ≠ 1672 → k % 59163 ≠ 7141 →
    k % 21450 ≠ 17152 → k % 59163 ≠ 27343 →
    ∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
      let u := step^[j] (3 * k + 3, 6 * k + 6)
      u.1 + u.2 ≤ B

/-- Remaining odd `k` cases after eliminating `4563*t + 1306`, `59163*t + 7141`,
and `59163*t + 27343`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 1 →
    k % 4563 ≠ 1306 → k % 59163 ≠ 7141 → k % 59163 ≠ 27343 →
    ∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
      let u := step^[j] (3 * k + 3, 6 * k + 6)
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
    rw [Function.iterate_succ_apply']
    rw [ih]
    rfl

private lemma orbit_mod4563_1306 (t : ℕ) :
    step^[5] (3 * (4563 * t + 1306) + 3, 6 * (4563 * t + 1306) + 6) = (0, 0) := by
  have h0 : (3 * (4563 * t + 1306) + 3, 6 * (4563 * t + 1306) + 6) =
      (13689 * t + 3921, 27378 * t + 7842) := by ext <;> ring
  have s1 := step_affine (13689 * t + 3921) (27378 * t + 7842)
    (31941 * t + 9150) (9126 * t + 2613) (by ring) (by omega)
  have s2 := step_affine (27378 * t + 7842) (31941 * t + 9150)
    (34398 * t + 9854) (14742 * t + 4222) (by ring) (by omega)
  have s3 := step_affine (31941 * t + 9150) (34398 * t + 9854)
    (15288 * t + 4380) (16562 * t + 4744) (by ring) (by omega)
  have s4 := step_affine (34398 * t + 9854) (15288 * t + 4380)
    0 (10584 * t + 3032) (by ring) (by omega)
  have s5 : step (15288 * t + 4380, 0) = (0, 0) := by simp [step]
  change step (step (step (step (step _)))) = _
  rw [h0, s1, s2, s3, s4, s5]

private lemma orbit_mod3978_1672 (t : ℕ) :
    step^[6] (3 * (3978 * t + 1672) + 3, 6 * (3978 * t + 1672) + 6) = (0, 0) := by
  have h0 : (3 * (3978 * t + 1672) + 3, 6 * (3978 * t + 1672) + 6) =
      (11934 * t + 5019, 23868 * t + 10038) := by ext <;> ring
  have s1 := step_affine (11934 * t + 5019) (23868 * t + 10038)
    (27846 * t + 11712) (7956 * t + 3345) (by ring) (by omega)
  have s2 := step_affine (23868 * t + 10038) (27846 * t + 11712)
    (2142 * t + 901) (12852 * t + 5405) (by ring) (by omega)
  have s3 := step_affine (27846 * t + 11712) (2142 * t + 901)
    (17136 * t + 7208) (1989 * t + 836) (by ring) (by omega)
  have s4 := step_affine (2142 * t + 901) (17136 * t + 7208)
    (15232 * t + 6408) (1904 * t + 800) (by ring) (by omega)
  have s5 := step_affine (17136 * t + 7208) (15232 * t + 6408)
    0 (8064 * t + 3392) (by ring) (by omega)
  have s6 : step (15232 * t + 6408, 0) = (0, 0) := by simp [step]
  change step (step (step (step (step (step _))))) = _
  rw [h0, s1, s2, s3, s4, s5, s6]

private lemma orbit_mod59163_7141 (t : ℕ) :
    step^[5] (3 * (59163 * t + 7141) + 3, 6 * (59163 * t + 7141) + 6) = (0, 0) := by
  have h0 : (3 * (59163 * t + 7141) + 3, 6 * (59163 * t + 7141) + 6) =
      (177489 * t + 21426, 354978 * t + 42852) := by ext <;> ring
  have s1 := step_affine (177489 * t + 21426) (354978 * t + 42852)
    (414141 * t + 49995) (118326 * t + 14283) (by ring) (by omega)
  have s2 := step_affine (354978 * t + 42852) (414141 * t + 49995)
    (91020 * t + 10988) (191142 * t + 23074) (by ring) (by omega)
  have s3 := step_affine (414141 * t + 49995) (91020 * t + 10988)
    (9840 * t + 1188) (74620 * t + 9008) (by ring) (by omega)
  have s4 := step_affine (91020 * t + 10988) (9840 * t + 1188)
    0 (8880 * t + 1072) (by ring) (by omega)
  have s5 : step (9840 * t + 1188, 0) = (0, 0) := by simp [step]
  change step (step (step (step (step _)))) = _
  rw [h0, s1, s2, s3, s4, s5]

private lemma orbit_mod21450_17152 (t : ℕ) :
    step^[4] (3 * (21450 * t + 17152) + 3, 6 * (21450 * t + 17152) + 6) =
      (3 * (10384 * t + 8303) + 3, 6 * (10384 * t + 8303) + 6) := by
  have h0 : (3 * (21450 * t + 17152) + 3, 6 * (21450 * t + 17152) + 6) =
      (64350 * t + 51459, 128700 * t + 102918) := by ext <;> ring
  have s1 := step_affine (64350 * t + 51459) (128700 * t + 102918)
    (150150 * t + 120072) (42900 * t + 34305) (by ring) (by omega)
  have s2 := step_affine (128700 * t + 102918) (150150 * t + 120072)
    (97350 * t + 77849) (69300 * t + 55417) (by ring) (by omega)
  have s3 := step_affine (150150 * t + 120072) (97350 * t + 77849)
    (31152 * t + 24912) (59059 * t + 47228) (by ring) (by omega)
  have s4 := step_affine (97350 * t + 77849) (31152 * t + 24912)
    (62304 * t + 49824) (23600 * t + 18872) (by ring) (by omega)
  have h1 : (31152 * t + 24912, 62304 * t + 49824) =
      (3 * (10384 * t + 8303) + 3, 6 * (10384 * t + 8303) + 6) := by ext <;> ring
  change step (step (step (step _))) = _
  rw [h0, s1, s2, s3, s4, h1]

private lemma orbit_mod59163_27343 (t : ℕ) :
    step^[4] (3 * (59163 * t + 27343) + 3, 6 * (59163 * t + 27343) + 6) =
      (3 * (3280 * t + 1515) + 3, 6 * (3280 * t + 1515) + 6) := by
  have h0 : (3 * (59163 * t + 27343) + 3, 6 * (59163 * t + 27343) + 6) =
      (177489 * t + 82032, 354978 * t + 164064) := by ext <;> ring
  have s1 := step_affine (177489 * t + 82032) (354978 * t + 164064)
    (414141 * t + 191409) (118326 * t + 54687) (by ring) (by omega)
  have s2 := step_affine (354978 * t + 164064) (414141 * t + 191409)
    (91020 * t + 42068) (191142 * t + 88342) (by ring) (by omega)
  have s3 := step_affine (414141 * t + 191409) (91020 * t + 42068)
    (9840 * t + 4548) (74620 * t + 34488) (by ring) (by omega)
  have s4 := step_affine (91020 * t + 42068) (9840 * t + 4548)
    (19680 * t + 9096) (8880 * t + 4104) (by ring) (by omega)
  have h1 : (9840 * t + 4548, 19680 * t + 9096) =
      (3 * (3280 * t + 1515) + 3, 6 * (3280 * t + 1515) + 6) := by ext <;> ring
  change step (step (step (step _))) = _
  rw [h0, s1, s2, s3, s4, h1]

private lemma zero_frequently_le_zero :
    ∃ᶠ j : ℕ in atTop, (step^[j] (0, 0)).1 + (step^[j] (0, 0)).2 ≤ 0 := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨N, le_rfl, ?_⟩
  simp [orbit_zero_fixed]

theorem main : H1 → H2 → OMA.R_oeis_a307087_R1.H2 := by
  intro h₁ h₂ k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases c1 : k % 4563 = 1306
    · have hk : k = 4563 * (k / 4563) + 1306 := by omega
      rw [hk]
      exact ⟨0, frequently_pull_back 5 (orbit_mod4563_1306 _) zero_frequently_le_zero⟩
    by_cases c2 : k % 3978 = 1672
    · have hk : k = 3978 * (k / 3978) + 1672 := by omega
      rw [hk]
      exact ⟨0, frequently_pull_back 6 (orbit_mod3978_1672 _) zero_frequently_le_zero⟩
    by_cases c3 : k % 59163 = 7141
    · have hk : k = 59163 * (k / 59163) + 7141 := by omega
      rw [hk]
      exact ⟨0, frequently_pull_back 5 (orbit_mod59163_7141 _) zero_frequently_le_zero⟩
    by_cases c4 : k % 21450 = 17152
    · let t := k / 21450
      have hk : k = 21450 * t + 17152 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (10384 * t + 8303) (by omega)
      rw [hk]
      exact ⟨B, frequently_pull_back 4 (orbit_mod21450_17152 t) hB⟩
    by_cases c5 : k % 59163 = 27343
    · let t := k / 59163
      have hk : k = 59163 * t + 27343 := by dsimp [t]; omega
      obtain ⟨B, hB⟩ := ih (3280 * t + 1515) (by omega)
      rw [hk]
      exact ⟨B, frequently_pull_back 4 (orbit_mod59163_27343 t) hB⟩
    by_cases heven : k % 2 = 0
    · exact h₁ k heven c1 c2 c3 c4 c5
    · have hodd : k % 2 = 1 := by omega
      exact h₂ k hodd c1 c3 c5

end

end OMA.R_oeis_a307087_R1_H2_R1
