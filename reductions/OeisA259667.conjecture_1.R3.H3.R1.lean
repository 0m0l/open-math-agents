import OMAReductions.R_OeisA259667_conjecture_1_R3

/-!
# Nine-digit ternary sieve for higher 3-adic valuations

For `m = 3 ^ v * w` with `v ≥ 8` and `3 ∤ w`, the nine ternary digits of
`2 * 4 ^ m - 1` immediately above the initial `1` and `v` zeros stabilize to the
uniform linear formula `5702 * w % 19683` (extending the five-digit formula
`113 * w % 243` since `5702 % 243 = 113`).

Splitting at `v = 8`:
- `H1` handles the four remaining intermediate valuations `4 ≤ v < 8`.
- `H2` handles all `v ≥ 8`, requiring only exponents surviving the nine-digit
  sieve mod `3 ^ 9 = 19683` (eliminating `80.25%` of `H3`'s survivors, or
  `98.05%` of all `w` with `3 ∤ w`) and raising the digit-search threshold from
  `v + 6` to `v + 10`.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H3_R1

private theorem four_pow_step {v u : ℕ} (hu : 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u) :
    4 ^ 3 ^ (v + 1) =
      1 + 3 ^ (v + 1 + 1) * (u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3) := by
  have e : (4 : ℕ) ^ 3 ^ (v + 1) = (4 ^ 3 ^ v) ^ 3 := by rw [← pow_mul, ← pow_succ]
  rw [e, hu, show 2 * v + 1 = v + v + 1 by omega, pow_succ 3 (v + v), pow_add 3 v v,
    pow_succ 3 (v + 1), pow_succ 3 v]
  ring

private theorem step_mod {v u r : ℕ} (h : u % 19683 = r) :
    (u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3) % 19683 =
      (r + 3 ^ (v + 1) * r ^ 2 + 3 ^ (2 * v + 1) * r ^ 3) % 19683 := by
  have h1 : u % 19683 = r % 19683 := by omega
  have h2 : u ^ 2 % 19683 = r ^ 2 % 19683 := by
    rw [pow_two, pow_two, Nat.mul_mod, h1, ← Nat.mul_mod]
  have h3 : u ^ 3 % 19683 = r ^ 3 % 19683 := by
    rw [show u ^ 3 = u ^ 2 * u by ring, show r ^ 3 = r ^ 2 * r by ring,
      Nat.mul_mod, h2, h1, ← Nat.mul_mod]
  have ht2 : (3 ^ (v + 1) * u ^ 2) % 19683 = (3 ^ (v + 1) * r ^ 2) % 19683 := by
    rw [Nat.mul_mod, h2, ← Nat.mul_mod]
  have ht3 : (3 ^ (2 * v + 1) * u ^ 3) % 19683 = (3 ^ (2 * v + 1) * r ^ 3) % 19683 := by
    rw [Nat.mul_mod, h3, ← Nat.mul_mod]
  calc (u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3) % 19683
      = ((u + 3 ^ (v + 1) * u ^ 2) % 19683 + (3 ^ (2 * v + 1) * u ^ 3) % 19683) % 19683 :=
        Nat.add_mod _ _ _
    _ = ((u % 19683 + (3 ^ (v + 1) * u ^ 2) % 19683) % 19683 +
          (3 ^ (2 * v + 1) * u ^ 3) % 19683) % 19683 := by
        rw [Nat.add_mod u]
    _ = ((r % 19683 + (3 ^ (v + 1) * r ^ 2) % 19683) % 19683 +
          (3 ^ (2 * v + 1) * r ^ 3) % 19683) % 19683 := by
        rw [h1, ht2, ht3]
    _ = (r + 3 ^ (v + 1) * r ^ 2 + 3 ^ (2 * v + 1) * r ^ 3) % 19683 := by
        rw [← Nat.add_mod r, ← Nat.add_mod (r + _)]

private theorem step_pack {v r r' : ℕ}
    (h : ∃ u : ℕ, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u ∧ u % 19683 = r)
    (hr : (r + 3 ^ (v + 1) * r ^ 2 + 3 ^ (2 * v + 1) * r ^ 3) % 19683 = r') :
    ∃ u : ℕ, 4 ^ 3 ^ (v + 1) = 1 + 3 ^ (v + 1 + 1) * u ∧ u % 19683 = r' := by
  obtain ⟨u, hu, hm⟩ := h
  exact ⟨_, four_pow_step hu, (step_mod hm).trans hr⟩

private theorem four_pow_eight :
    ∃ u : ℕ, 4 ^ 3 ^ 8 = 1 + 3 ^ 9 * u ∧ u % 19683 = 2851 := by
  have h0 : ∃ u : ℕ, 4 ^ 3 ^ 0 = 1 + 3 ^ 1 * u ∧ u % 19683 = 1 :=
    ⟨1, by norm_num, by norm_num⟩
  have h1 := step_pack h0 (r' := 7) (by norm_num)
  have h2 := step_pack h1 (r' := 9709) (by norm_num)
  have h3 := step_pack h2 (r' := 17593) (by norm_num)
  have h4 := step_pack h3 (r' := 14272) (by norm_num)
  have h5 := step_pack h4 (r' := 17431) (by norm_num)
  have h6 := step_pack h5 (r' := 7225) (by norm_num)
  have h7 := step_pack h6 (r' := 15973) (by norm_num)
  exact step_pack h7 (r' := 2851) (by norm_num)

private theorem four_pow_stable9 (v : ℕ) (hv : 8 ≤ v) :
    ∃ u : ℕ, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u ∧ u % 19683 = 2851 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 8 + t := ⟨v - 8, by omega⟩
  clear hv
  induction t with
  | zero => exact four_pow_eight
  | succ t ih =>
    obtain ⟨u, hu, hr⟩ := ih
    have hd₁ : 19683 ∣ 3 ^ (8 + t + 1) := Nat.pow_dvd_pow 3 (by omega : 9 ≤ 8 + t + 1)
    have hd₂ : 19683 ∣ 3 ^ (2 * (8 + t) + 1) :=
      Nat.pow_dvd_pow 3 (by omega : 9 ≤ 2 * (8 + t) + 1)
    have hz₁ := (hd₁.mul_right (u ^ 2)).modEq_zero_nat
    have hz₂ := (hd₂.mul_right (u ^ 3)).modEq_zero_nat
    have h := ((Nat.ModEq.refl u).add hz₁).add hz₂
    refine ⟨_, four_pow_step hu, ?_⟩
    exact h.trans (show u ≡ 2851 [MOD 19683] from hr)

private theorem one_add_pow (a : ℕ) : ∀ w : ℕ, ∃ c : ℕ, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := one_add_pow a w
    exact ⟨w + c + a * c, by rw [pow_succ, hc]; ring⟩

private theorem nine_digit_stable (v w : ℕ) (hv : 8 ≤ v) :
    ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) % 19683 = 5702 * w % 19683 := by
  obtain ⟨u, hu, hr⟩ := four_pow_stable9 v hv
  obtain ⟨c, hc⟩ := one_add_pow (3 ^ (v + 1) * u) w
  have hn : 2 * 4 ^ (3 ^ v * w) - 1 =
      1 + 3 ^ (v + 1) * (2 * u * w + 3 ^ (v + 1) * (2 * u ^ 2 * c)) := by
    rw [pow_mul, hu, hc]
    apply Nat.sub_eq_of_eq_add
    ring
  have hlt : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) (by norm_num)
  have hd : 19683 ∣ 3 ^ (v + 1) := Nat.pow_dvd_pow 3 (by omega : 9 ≤ v + 1)
  have hz := Nat.mod_eq_zero_of_dvd (hd.mul_right (2 * u ^ 2 * c))
  rw [hn, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mod, hz, add_zero, Nat.mod_mod, Nat.mul_mod (2 * u) w, Nat.mul_mod 2 u, hr]
  exact (Nat.mul_mod 5702 w 19683).symm

private theorem digit_of_block {n v r i : ℕ} (hr : n / 3 ^ (v + 1) % 19683 = r)
    (hi : i < 9) (hd2 : r / 3 ^ i % 3 = 2) :
    n / 3 ^ (v + 1 + i) % 3 = 2 := by
  have hd : 3 ^ (i + 1) ∣ 19683 := Nat.pow_dvd_pow 3 (by omega : i + 1 ≤ 9)
  have he := congrArg (fun a : ℕ => a / 3 ^ i) (Nat.mod_mod_of_dvd (n / 3 ^ (v + 1)) hd)
  rw [← hr] at hd2
  rw [pow_succ 3 i, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at he
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  exact he.symm.trans hd2

private theorem low_five_agree (w i : ℕ) (hi : i < 5) :
    (5702 * w % 19683) / 3 ^ i % 3 = (113 * w % 243) / 3 ^ i % 3 := by
  have hd243 : 243 ∣ 19683 := by norm_num
  have h1 : (5702 * w % 19683) % 243 = 113 * w % 243 := by
    rw [Nat.mod_mod_of_dvd _ hd243, Nat.mul_mod 5702 w 243, show 5702 % 243 = 113 by norm_num,
      ← Nat.mul_mod 113 w 243]
  have hdi : 3 ^ (i + 1) ∣ 243 := Nat.pow_dvd_pow 3 (by omega : i + 1 ≤ 5)
  have he := congrArg (fun a : ℕ => a / 3 ^ i) (Nat.mod_mod_of_dvd (5702 * w % 19683) hdi)
  rw [h1] at he
  rw [pow_succ 3 i, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at he
  exact he.symm

/-- Intermediate valuations `4 ≤ v < 8` retaining the five-digit ternary sieve. -/
def H1 : Prop :=
  ∀ v w : ℕ, 4 ≤ v → v < 8 → w % 3 ≠ 0 →
    (∀ i : ℕ, i < 5 → (113 * w % 243) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 6 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

/-- Higher valuations `v ≥ 8` after applying the uniform nine-digit ternary sieve
modulo `3 ^ 9 = 19683`. -/
def H2 : Prop :=
  ∀ v w : ℕ, 8 ≤ v → w % 3 ≠ 0 →
    (∀ i : ℕ, i < 9 → (5702 * w % 19683) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R3.H3 := by
  intro hSmall hLarge v w hv hw h5
  by_cases hv8 : v < 8
  · exact hSmall v w hv hv8 hw h5
  · have hge8 : 8 ≤ v := by omega
    by_cases h9 : ∀ i : ℕ, i < 9 → (5702 * w % 19683) / 3 ^ i % 3 ≠ 2
    · obtain ⟨j, hj, hd⟩ := hLarge v w hge8 hw h9
      exact ⟨j, by omega, hd⟩
    · push Not at h9
      obtain ⟨i, hi, hd⟩ := h9
      have hi5 : 5 ≤ i := by
        by_contra hlt
        push Not at hlt
        have heq := low_five_agree w i hlt
        exact h5 i hlt (heq.symm.trans hd)
      refine ⟨v + 1 + i, by omega, ?_⟩
      exact digit_of_block (nine_digit_stable v w hge8) hi hd

end OMA.R_OeisA259667_conjecture_1_R3_H3_R1
