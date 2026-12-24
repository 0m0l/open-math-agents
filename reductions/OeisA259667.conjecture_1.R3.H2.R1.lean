import OMAReductions.R_OeisA259667_conjecture_1_R3

-- Credit: @TeamB3

/-!
# Deeper 3-adic periodicity and valuation split for `OeisA259667.conjecture_1.R3.H2`

We generalize the five-digit periodicity lemma from `R3` to arbitrary block length `k`,
prove that every survivor with `3 ∤ w` must satisfy `w % 3 = 2` (since digit `v + 1` of
`2 * 4 ^ (3 ^ v * w) - 1` is `2 * w % 3`), and filter the remaining exponents to the
nine-digit survivors modulo `3 ^ 9 = 19683` (256 of 13122 coprime classes per valuation,
eliminating 98.05% of coprime residue classes). The survivors are split into three
disjoint valuation branches: `v = 0`, `v = 1`, and `v ∈ {2, 3}`.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H2_R1

private theorem cube_one_add (a : ℕ) :
    (1 + a) ^ 3 = 1 + 3 * a + 3 * a ^ 2 + a ^ 3 := by
  ring

private theorem four_pow_step {v u : ℕ} (hu : 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u) :
    4 ^ 3 ^ (v + 1) =
      1 + 3 ^ (v + 1 + 1) * (u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3) := by
  have e : (4 : ℕ) ^ 3 ^ (v + 1) = (4 ^ 3 ^ v) ^ 3 := by
    rw [← Nat.pow_mul, ← Nat.pow_succ]
  rw [e, hu, cube_one_add]
  have h1 : (3 : ℕ) ^ (v + 1 + 1) = 3 * 3 ^ (v + 1) := by
    rw [Nat.pow_succ]; ring
  have h2 : (3 : ℕ) ^ (2 * v + 1) = 3 ^ v * 3 ^ (v + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3 : (3 : ℕ) ^ (v + 1) = 3 * 3 ^ v := by
    rw [Nat.pow_succ]; ring
  rw [h1, h2, h3]
  ring

private theorem four_pow_scaled (v : ℕ) : ∃ u : ℕ, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u := by
  induction v with
  | zero => exact ⟨1, by decide⟩
  | succ v ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨_, four_pow_step hu⟩

private theorem pow_three_pos (n : ℕ) : 0 < 3 ^ n := Nat.pow_pos (by decide)

private theorem pow_four_pos (n : ℕ) : 0 < 4 ^ n := Nat.pow_pos (by decide)

private theorem pow_mod_one {a m : ℕ} (h : a % m = 1 % m) : ∀ n : ℕ, (a ^ n) % m = 1 % m
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_one h n, h, ← Nat.mul_mod, Nat.one_mul]

/-- General `k`-digit 3-adic periodicity: the `k` ternary digits of `2 * 4 ^ (3 ^ v * w) - 1`
starting at position `v + 1` depend only on `w % 3 ^ k`. -/
private theorem digit_block_period (v w k : ℕ) :
    ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) % 3 ^ k =
      ((2 * 4 ^ (3 ^ v * (w % 3 ^ k)) - 1) / 3 ^ (v + 1)) % 3 ^ k := by
  obtain ⟨u, hu⟩ := four_pow_scaled (v + k)
  let M := 3 ^ (v + 1) * 3 ^ k
  have hp : ((4 : ℕ) ^ 3 ^ v) ^ (3 ^ k) = 4 ^ 3 ^ (v + k) := by
    rw [← Nat.pow_mul, Nat.pow_add]
  have hm : (3 : ℕ) ^ (v + k + 1) = M := by
    change 3 ^ (v + k + 1) = 3 ^ (v + 1) * 3 ^ k
    rw [show v + k + 1 = v + 1 + k by omega, Nat.pow_add]
  have hbase : (((4 : ℕ) ^ 3 ^ v) ^ (3 ^ k)) % M = 1 % M := by
    rw [hp, hu, hm, Nat.add_mul_mod_self_left]
  have hpow : (4 ^ (3 ^ v * w)) % M = (4 ^ (3 ^ v * (w % 3 ^ k))) % M := by
    rw [Nat.pow_mul, Nat.pow_mul]
    have hw_eq : w = w % 3 ^ k + 3 ^ k * (w / 3 ^ k) := (Nat.mod_add_div w (3 ^ k)).symm
    conv_lhs => rw [hw_eq, Nat.pow_add, Nat.pow_mul]
    rw [Nat.mul_mod, pow_mod_one hbase (w / 3 ^ k), ← Nat.mul_mod, Nat.mul_one]
  have h2m : (2 * 4 ^ (3 ^ v * w)) % M = (2 * 4 ^ (3 ^ v * (w % 3 ^ k))) % M := by
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
  have hpos1 : 1 ≤ 2 * 4 ^ (3 ^ v * w) := by
    have := pow_four_pos (3 ^ v * w); omega
  have hpos2 : 1 ≤ 2 * 4 ^ (3 ^ v * (w % 3 ^ k)) := by
    have := pow_four_pos (3 ^ v * (w % 3 ^ k)); omega
  have hsub : (2 * 4 ^ (3 ^ v * w) - 1) % M = (2 * 4 ^ (3 ^ v * (w % 3 ^ k)) - 1) % M := by
    have hsub_mod : ∀ a b : ℕ, 1 ≤ a → 0 < b → (a - 1) % b = (a % b + (b - 1)) % b := by
      intro a b ha hb
      by_cases h0 : a % b = 0
      · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
        have hqpos : 1 ≤ q := by
          cases q with
          | zero => simp at hq; omega
          | succ q' => omega
        have he : a - 1 = (b - 1) + b * (q - 1) := by
          have : b * q = b + b * (q - 1) := by
            conv_lhs => rw [show q = 1 + (q - 1) by omega, Nat.mul_add, Nat.mul_one]
          omega
        rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : b - 1 < b), he, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : b - 1 < b)]
      · have hmod_lt : a % b < b := Nat.mod_lt a hb
        have hlt_b : a % b - 1 < b := by omega
        have he : a - 1 = (a % b - 1) + b * (a / b) := by
          have := Nat.mod_add_div a b; omega
        rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_b]
        have he2 : a % b + (b - 1) = (a % b - 1) + b := by omega
        rw [he2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_b]
    have hMpos : 0 < M := Nat.mul_pos (pow_three_pos (v + 1)) (pow_three_pos k)
    rw [hsub_mod _ _ hpos1 hMpos, hsub_mod _ _ hpos2 hMpos, h2m]
  have := congrArg (fun n : ℕ => n / 3 ^ (v + 1)) hsub
  simpa only [M, Nat.mod_mul_right_div_self] using this

private theorem one_add_pow (a : ℕ) : ∀ w : ℕ, ∃ c : ℕ, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := one_add_pow a w
    refine ⟨w + c + a * c, ?_⟩
    rw [Nat.pow_succ, hc]
    ring

private theorem pow_three_dvd_succ (n : ℕ) : 3 ∣ 3 ^ (n + 1) :=
  ⟨3 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩

private theorem four_pow_unit_mod_three (v : ℕ) :
    ∃ u : ℕ, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u ∧ u % 3 = 1 := by
  induction v with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ v ih =>
    obtain ⟨u, hu, hr⟩ := ih
    refine ⟨_, four_pow_step hu, ?_⟩
    have h1 : (3 ^ (v + 1) * u ^ 2) % 3 = 0 := by
      rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd (pow_three_dvd_succ v), Nat.zero_mul, Nat.zero_mod]
    have h2 : (3 ^ (2 * v + 1) * u ^ 3) % 3 = 0 := by
      rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd (pow_three_dvd_succ (2 * v)), Nat.zero_mul, Nat.zero_mod]
    omega

/-- Digit `v + 1` of `2 * 4 ^ (3 ^ v * w) - 1` is `2 * w % 3`. -/
private theorem first_digit_after_zeros (v w : ℕ) :
    ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) % 3 = 2 * w % 3 := by
  obtain ⟨u, hu, hr⟩ := four_pow_unit_mod_three v
  obtain ⟨c, hc⟩ := one_add_pow (3 ^ (v + 1) * u) w
  have hn : 2 * 4 ^ (3 ^ v * w) - 1 =
      1 + 3 ^ (v + 1) * (2 * u * w + 3 ^ (v + 1) * (2 * u ^ 2 * c)) := by
    rw [Nat.pow_mul, hu, hc]
    have he : 2 * (1 + 3 ^ (v + 1) * u * w + (3 ^ (v + 1) * u) ^ 2 * c) =
        (1 + 3 ^ (v + 1) * (2 * u * w + 3 ^ (v + 1) * (2 * u ^ 2 * c))) + 1 := by
      ring
    omega
  have hlt : 1 < 3 ^ (v + 1) := by
    have : 3 ≤ 3 ^ (v + 1) := by
      rw [Nat.pow_succ]
      have := pow_three_pos v; omega
    omega
  have hpos : 0 < 3 ^ (v + 1) := by omega
  have hz : (3 ^ (v + 1) * (2 * u ^ 2 * c)) % 3 = 0 := by
    rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd (pow_three_dvd_succ v), Nat.zero_mul, Nat.zero_mod]
  rw [hn, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
    Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod, Nat.mul_mod (2 * u) w, Nat.mul_mod 2 u, hr]
  norm_num

/-- Every survivor with `w % 3 ≠ 0` must satisfy `w % 3 = 2`. -/
private theorem survivor_mod_three {v w : ℕ} (hw : w % 3 ≠ 0)
    (h5 : ∀ i : ℕ, i < 5 →
      ((2 * 4 ^ (3 ^ v * (w % 243)) - 1) / 3 ^ (v + 1) % 243) / 3 ^ i % 3 ≠ 2) :
    w % 3 = 2 := by
  have h0 := h5 0 (by decide)
  simp only [Nat.pow_zero, Nat.div_one] at h0
  have hp := digit_block_period v w 5
  have h243 : (3 : ℕ) ^ 5 = 243 := by decide
  rw [h243] at hp
  have hd3 : (3 : ℕ) ∣ 243 := by decide
  have hmod : (((2 * 4 ^ (3 ^ v * (w % 243)) - 1) / 3 ^ (v + 1)) % 243) % 3 =
      ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) % 3 := by
    rw [← hp, Nat.mod_mod_of_dvd _ hd3]
  rw [hmod, first_digit_after_zeros] at h0
  omega

private theorem pow_three_dvd_pow {a b : ℕ} (h : a ≤ b) : 3 ^ a ∣ 3 ^ b := by
  refine ⟨3 ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

/-- Valuation `v = 0` branch filtered to 9-digit survivors modulo `19683` (256 / 13122 classes). -/
def H1 : Prop :=
  ∀ w : ℕ, w % 3 = 2 → 3 ≤ w →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (w % 3 ^ 9) - 1) / 3 ^ 1 % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, 10 ≤ j ∧ (2 * 4 ^ w - 1) / 3 ^ j % 3 = 2

/-- Valuation `v = 1` branch filtered to 9-digit survivors modulo `19683` (256 / 13122 classes). -/
def H2 : Prop :=
  ∀ w : ℕ, w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 * (w % 3 ^ 9)) - 1) / 3 ^ 2 % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, 11 ≤ j ∧ (2 * 4 ^ (3 * w) - 1) / 3 ^ j % 3 = 2

/-- Valuations `v ∈ {2, 3}` branch filtered to 9-digit survivors modulo `19683`
(256 / 13122 classes for each `v`). -/
def H3 : Prop :=
  ∀ v w : ℕ, 2 ≤ v → v < 4 → w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 ^ v * (w % 3 ^ 9)) - 1) / 3 ^ (v + 1) % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

theorem main : H1 → H2 → H3 → OMA.R_OeisA259667_conjecture_1_R3.H2 := by
  intro hV0 hV1 hV23 v w hv hw hm h5
  have hw2 : w % 3 = 2 := survivor_mod_three hw h5
  by_cases hex : ∃ j : ℕ, v + 6 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2
  · exact hex
  have hno_ge : ∀ j : ℕ, v + 6 ≤ j → (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 ≠ 2 :=
    fun j hj h => hex ⟨j, hj, h⟩
  have hno_lt5 : ∀ i : ℕ, i < 5 → (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1 + i) % 3 ≠ 2 := by
    intro i hi
    have hp := digit_block_period v w 5
    have h243 : (3 : ℕ) ^ 5 = 243 := by decide
    rw [h243] at hp
    have hd : 3 ^ (i + 1) ∣ 243 := by
      rw [← h243]; exact pow_three_dvd_pow (by omega)
    have he := congrArg (fun a : ℕ => a / 3 ^ i)
      (Nat.mod_mod_of_dvd ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) hd)
    rw [hp] at he
    rw [Nat.pow_succ 3 i, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at he
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at he
    rw [← he]
    exact h5 i hi
  have hno_all : ∀ i : ℕ, i < 9 → (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1 + i) % 3 ≠ 2 := by
    intro i hi
    by_cases hlt : i < 5
    · exact hno_lt5 i hlt
    · exact hno_ge (v + 1 + i) (by omega)
  have hwin9 : ∀ i : ℕ, i < 9 → ((2 * 4 ^ (3 ^ v * (w % 3 ^ 9)) - 1) / 3 ^ (v + 1) % 3 ^ 9) / 3 ^ i % 3 ≠ 2 := by
    intro i hi
    have hp := digit_block_period v w 9
    have hd : 3 ^ (i + 1) ∣ 3 ^ 9 := pow_three_dvd_pow (by omega)
    have he := congrArg (fun a : ℕ => a / 3 ^ i)
      (Nat.mod_mod_of_dvd ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) hd)
    rw [hp] at he
    rw [Nat.pow_succ 3 i, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at he
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at he
    rw [he]
    exact hno_all i hi
  rcases (show v = 0 ∨ v = 1 ∨ (2 ≤ v ∧ v < 4) by omega) with rfl | rfl | ⟨hv2, hv4⟩
  · simp only [Nat.pow_zero, Nat.one_mul] at hm hwin9 hno_ge ⊢
    obtain ⟨j, hj, h2⟩ := hV0 w hw2 hm hwin9
    exact False.elim (hno_ge j (by omega) h2)
  · simp only [Nat.pow_one] at hwin9 hno_ge ⊢
    obtain ⟨j, hj, h2⟩ := hV1 w hw2 hwin9
    exact False.elim (hno_ge j (by omega) h2)
  · obtain ⟨j, hj, h2⟩ := hV23 v w hv2 hv4 hw2 hwin9
    exact False.elim (hno_ge j (by omega) h2)

end OMA.R_OeisA259667_conjecture_1_R3_H2_R1
