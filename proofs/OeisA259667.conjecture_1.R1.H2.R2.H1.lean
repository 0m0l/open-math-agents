import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2

/-!
# An all-depth ternary sieve for Catalan numbers modulo six

The Lucas congruence and first-order power identities come from the preceding
reduction `OeisA259667.conjecture_1.R1.H2.R1` by @rickmanelius.
-/

private lemma two_mem_digits : ∀ (m N : ℕ), N / 3 ^ m % 3 = 2 → 2 ∈ Nat.digits 3 N
  | 0, N, h => by
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp at h
      · exact hN
    rw [Nat.digits_def' (by norm_num) hN]
    simp only [pow_zero, Nat.div_one] at h
    exact List.mem_cons.mpr (Or.inl h.symm)
  | m + 1, N, h => by
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp at h
      · exact hN
    rw [Nat.digits_def' (by norm_num) hN]
    apply List.mem_cons_of_mem
    apply two_mem_digits m (N / 3)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

/-- `(1 + a) ^ w = 1 + a w + a ^ 2 c` for some `c`. -/
private lemma one_add_pow (a : ℕ) : ∀ w : ℕ, ∃ c, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := one_add_pow a w
    exact ⟨w + c + a * c, by rw [pow_succ, hc]; ring⟩

/-- `4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) u` with `u ≡ 1 (mod 3)`. -/
private lemma four_pow_three_pow : ∀ v : ℕ, ∃ u, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u ∧ u % 3 = 1
  | 0 => ⟨1, by norm_num, by norm_num⟩
  | v + 1 => by
    obtain ⟨u, hu, hu3⟩ := four_pow_three_pow v
    refine ⟨u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3, ?_, ?_⟩
    · have e : 4 ^ 3 ^ (v + 1) = (4 ^ 3 ^ v) ^ 3 := by rw [← pow_mul, ← pow_succ]
      rw [e, hu]
      ring
    · have h1 : 3 ^ (v + 1) * u ^ 2 = 3 * (3 ^ v * u ^ 2) := by ring
      have h2 : 3 ^ (2 * v + 1) * u ^ 3 = 3 * (3 ^ (2 * v) * u ^ 3) := by ring
      rw [h1, h2]
      omega

private lemma centralBinom_mod_three (n : ℕ) : n.centralBinom % 3 =
    if 2 ∈ Nat.digits 3 n then 0 else if n % 2 = 0 then 1 else 2 := by
  have hp : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    have hq := ih (n / 3) (Nat.div_lt_self hn (by norm_num))
    have hl : (2 * n).choose n % 3 =
        ((2 * n) % 3).choose (n % 3) * ((2 * n) / 3).choose (n / 3) % 3 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.centralBinom_eq_two_mul_choose, hl, Nat.digits_def' (by norm_num) hn]
    rw [Nat.centralBinom_eq_two_mul_choose] at hq
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h
    · rw [show (2 * n) % 3 = 0 by omega, show (2 * n) / 3 = 2 * (n / 3) by omega, h]
      simp only [Nat.choose_self, one_mul, List.mem_cons]
      rw [hq, show n % 2 = n / 3 % 2 by omega]
      simp
    · rw [show (2 * n) % 3 = 2 by omega, show (2 * n) / 3 = 2 * (n / 3) by omega, h]
      simp only [List.mem_cons, show (2 : ℕ) ≠ 1 by norm_num, false_or]
      rw [Nat.mul_mod, hq]
      have hpar : n % 2 = 0 ↔ n / 3 % 2 = 1 := by omega
      by_cases h2 : 2 ∈ Nat.digits 3 (n / 3)
      · simp [h2]
      · by_cases he : n / 3 % 2 = 0
        · have : ¬ n % 2 = 0 := by omega
          simp [h2, he, this]
        · have : n % 2 = 0 := by omega
          simp [h2, he, this]
    · rw [show (2 * n) % 3 = 1 by omega, h]
      simp

/-- `2 ^ k ≡ 1` or `2 (mod 3)` according to the parity of `k`. -/
private lemma two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- `a (2 ^ k - 1) = 1` with `k > 0` forces `k` odd and no digit `2` in `2 ^ k - 1`. -/
private lemma odd_and_no_two {k : ℕ} (hk : OeisA259667.a (2 ^ k - 1) = 1) (hkpos : 0 < k) :
    k % 2 = 1 ∧ 2 ∉ Nat.digits 3 (2 ^ k - 1) := by
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hone
  have hcb := succ_mul_catalan_eq_centralBinom (2 ^ k - 1)
  rw [hsucc] at hcb
  have h6 : catalan (2 ^ k - 1) % 6 = 1 := hk
  have h3 : catalan (2 ^ k - 1) % 3 = 1 := by omega
  have hodd : (2 ^ k - 1) % 2 = 1 := by
    have : 2 ^ k % 2 = 0 := by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ]
      simp
    omega
  have hmod : (2 ^ k - 1).centralBinom % 3 = 2 ^ k % 3 := by
    rw [← hcb, Nat.mul_mod, h3, mul_one, Nat.mod_mod]
  have hc3 := centralBinom_mod_three (2 ^ k - 1)
  rw [hmod, two_pow_mod_three] at hc3
  rw [if_neg (by omega : ¬ (2 ^ k - 1) % 2 = 0)] at hc3
  by_cases hk2 : k % 2 = 0
  · rw [if_pos hk2] at hc3
    split_ifs at hc3 <;> omega
  · rw [if_neg hk2] at hc3
    refine ⟨by omega, fun h2 => ?_⟩
    rw [if_pos h2] at hc3
    omega

/-- The next output digit is affine in the next exponent digit, at every depth. -/
theorem OMA.a259667_digit_lift (j n : ℕ) :
    (2*4^j-1) / 3^(n+1) % 3 =
    ((2*4^(j % 3^n)-1) / 3^(n+1) + 2*(j/3^n)) % 3 := by
  let s := j % 3^n
  let d := j / 3^n
  let B := 3^(n+1)
  obtain ⟨u, hu, unit⟩ := four_pow_three_pow n
  obtain ⟨c, hc⟩ := one_add_pow (B*u) d
  have splitPow : 4^j = 4^s * (1 + B*u*d + (B*u)^2*c) := by
    calc 4^j = 4^(s + 3^n*d) := congrArg (4^·) (Nat.mod_add_div j (3^n)).symm
      _ = _ := by rw [pow_add, pow_mul, hu]; exact congrArg (4^s*·) hc
  have split : 2*4^j-1 = (2*4^s-1) + B*(2*4^s*u*d + B*(2*4^s*u^2*c)) := by
    have pos : 0 < 4^s := by positivity
    have eq : 2*4^j = 2*4^s + B*(2*4^s*u*d + B*(2*4^s*u^2*c)) := by rw [splitPow]; ring
    omega
  change (2*4^j-1)/B % 3 = ((2*4^s-1)/B + 2*d) % 3
  rw [split, Nat.add_mul_div_left _ _ (show 0 < B by dsimp [B]; positivity)]
  have powMod : 4^s % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have blockMod : B % 3 = 0 := by simp [B, pow_succ]
  have tail : (2*4^s*u*d + B*(2*4^s*u^2*c)) % 3 = (2*d)%3 := by
    simp [Nat.add_mod, Nat.mul_mod, powMod, unit, blockMod]
  exact Nat.ModEq.add Nat.ModEq.rfl tail

private theorem exponent_condition : OMA.R_OeisA259667_conjecture_1_R1_H2_R2.H1 := by
  intro k pos residue
  obtain ⟨odd, noTwo⟩ := odd_and_no_two residue pos
  let j := k/2
  have index : k = 2*j+1 := by dsimp [j]; omega
  have number : 2^k-1 = 2*4^j-1 := by rw [index, pow_succ, pow_mul]; ring
  refine ⟨j, index, fun n forbidden => ?_⟩
  have digit := OMA.a259667_digit_lift j n
  apply noTwo
  rw [number]
  apply two_mem_digits (n+1)
  omega

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R2.H1 := exponent_condition
