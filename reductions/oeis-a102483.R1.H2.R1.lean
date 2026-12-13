import OMAReductions.R_oeis_a102483_R1

-- Reduction oeis-a102483.R1.H2.R1 of step oeis-a102483.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a102483_R1_H2_R1

/-- The base-four repunits in this range avoid ternary words with leading
digit 1 and all remaining digits in `{0, 2}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 500000000 ≤ n → ∀ w : List ℕ, (∀ d ∈ w, d ≤ 1) →
    (4 ^ (n + 1) - 1) / 3 ≠ 3 ^ w.length + 2 * Nat.ofDigits 3 w

/-- The normalized shifted powers of four in this range avoid ternary words
with leading digit 1 and all remaining digits in `{0, 2}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 500000000 < n → ∀ w : List ℕ, (∀ d ∈ w, d ≤ 1) →
    (2 * 4 ^ n + 1) / 3 ≠ 3 ^ w.length + 2 * Nat.ofDigits 3 w

private theorem shiftedWord (l : List ℕ)
    (hl : ∀ d ∈ l, 1 ≤ d ∧ d ≤ 2) :
    2 * Nat.ofDigits 3 l + 1 =
      3 ^ l.length + 2 * Nat.ofDigits 3 (l.map fun d => d - 1) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
      have hd := hl d (by simp)
      have ht := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
      simp only [Nat.ofDigits_cons, List.length_cons, List.map_cons, pow_succ]
      omega

theorem main : H1 → H2 → OMA.R_oeis_a102483_R1.H2 := by
  intro hOdd hEven k hk _
  by_contra hZero
  have hkPos : 0 < (2 : ℕ) ^ k := by positivity
  let digits := Nat.digits 3 (2 ^ k / 3)
  have hDigits (d : ℕ) (hd : d ∈ digits) : 1 ≤ d ∧ d ≤ 2 := by
    have hdPos : d ≠ 0 := by
      rintro rfl
      apply hZero
      rw [Nat.digits_def' (by decide) hkPos]
      exact List.mem_cons_of_mem _ hd
    have hdLt := Nat.digits_lt_base (by decide : 1 < 3) hd
    omega
  let w := digits.map fun d => d - 1
  have hw : ∀ d ∈ w, d ≤ 1 := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    have := (hDigits e he).2
    omega
  have hWord : 2 * (2 ^ k / 3) + 1 = 3 ^ w.length + 2 * Nat.ofDigits 3 w := by
    simpa only [digits, w, Nat.ofDigits_digits, List.length_map] using
      shiftedWord digits hDigits
  let n := k / 2
  have hSplit : k = 2 * n + k % 2 := by dsimp [n]; omega
  have hPow : (2 : ℕ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; rfl
  have hMod : 4 ^ n ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow n
  have hDiv := Nat.mod_add_div ((2 : ℕ) ^ k) 3
  by_cases hParity : k % 2 = 0
  · have hIndex : k = 2 * n := by omega
    have hPower : (2 : ℕ) ^ k = 4 ^ n := by rw [hIndex, hPow]
    have hUnits : 2 ^ k % 3 = 1 := by
      rw [hPower]
      simpa [Nat.ModEq] using hMod
    have hValue : (2 * 4 ^ n + 1) / 3 = 2 * (2 ^ k / 3) + 1 := by omega
    exact hEven n (by omega) w hw (hValue.trans hWord)
  · have hIndex : k = 2 * n + 1 := by omega
    have hPower : (2 : ℕ) ^ k = 2 * 4 ^ n := by rw [hIndex, pow_succ, hPow, mul_comm]
    have hUnits : 2 ^ k % 3 = 2 := by
      rw [hPower]
      simpa [Nat.ModEq] using hMod.mul_left 2
    have hNext : (4 : ℕ) ^ (n + 1) = 2 * 2 ^ k := by rw [pow_succ, hPower]; ring
    have hValue : (4 ^ (n + 1) - 1) / 3 = 2 * (2 ^ k / 3) + 1 := by omega
    exact hOdd n (by omega) w hw (hValue.trans hWord)

end OMA.R_oeis_a102483_R1_H2_R1
