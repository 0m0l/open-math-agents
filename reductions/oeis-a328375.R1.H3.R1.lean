import OMAReductions.R_oeis_a328375_R1

/-!
A decimal window of width d depends only on one exponent residue after d.
The six low digits give a finite sieve. For exponents it misses, the remaining
step asks for a higher window, tested using its own bounded exponent.
Four-digit observation (Jon E. Schoenfield, 2019): https://oeis.org/A328375
Credit: @manolosake
-/

namespace OMA.R_oeis_a328375_R1_H3_R1

private theorem low_three (n : ℕ) (h : n % 1000 = 777) :
    Nat.digits 10 n = [7, 7, 7] ++ Nat.digits 10 (n / 10 / 10 / 10) := by
  have h₀ : n % 10 = 7 := by omega
  have h₁ : n / 10 % 10 = 7 := by omega
  have h₂ : n / 10 / 10 % 10 = 7 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n / 10 ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show n / 10 / 10 ≠ 0 by omega),
      h₀, h₁, h₂]
  rfl

private theorem window_in_digits (j n : ℕ) (h : n / 10 ^ j % 1000 = 777) :
    [7, 7, 7] <:+: Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    rw [low_three n (by simpa using h)]
    exact List.infix_append_left
  | succ j ih =>
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h
    have h' : n / 10 / 10 ^ j % 1000 = 777 := by
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h
    obtain ⟨pre, post, hp⟩ := ih (n / 10) h'
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    exact ⟨n % 10 :: pre, post, congrArg (List.cons (n % 10)) hp⟩

private theorem has777_of_window (k j : ℕ)
    (h : 2 ^ k % 10 ^ (j + 3) / 10 ^ j = 777) : OMA.S_oeis_a328375.Has777 k := by
  rw [pow_add, Nat.mod_mul_right_div_self] at h
  simpa [OMA.S_oeis_a328375.Has777] using (window_in_digits j (2 ^ k) h).reverse

set_option maxHeartbeats 3200000 in
/-- Among the 12,500 representatives 6,...,12,505, exactly 46 have a
three-seven window in the low six digits. The 125 consecutive blocks keep
the finite count within the kernel's recursion limit. -/
theorem six_digit_count :
    ((List.range 125).map fun block =>
      (List.range 100).countP fun offset =>
        let last := 2 ^ (6 + (100 * block + offset)) % 1000000
        (List.range 4).any fun j => last / 10 ^ j % 1000 == 777).sum = 46 := by
  decide +kernel

/-- Equality of terminal digits is classified by the exact exponent period. -/
def H1 : Prop :=
  ∀ d i j : ℕ, d + 1 ≤ i → d + 1 ≤ j →
    (2 ^ i ≡ 2 ^ j [MOD 10 ^ (d + 1)] ↔ i ≡ j [MOD 4 * 5 ^ d])

/-- An exponent missed by the six-digit sieve has a higher three-seven window.
The test exponent for a window at offset j is less than j + 3 + 4 * 5^(j+2). -/
def H2 : Prop :=
  ∀ k : ℕ, 45000 < k →
    (∀ j : ℕ, j < 4 →
      2 ^ (6 + (k - 6) % 12500) % 10 ^ (j + 3) / 10 ^ j ≠ 777) →
    ∃ j : ℕ, 4 ≤ j ∧ j + 3 ≤ k ∧
      2 ^ (j + 3 + (k - (j + 3)) % (4 * 5 ^ (j + 2))) % 10 ^ (j + 3) / 10 ^ j = 777

theorem main : H1 → H2 → OMA.R_oeis_a328375_R1.H3 := by
  intro period higher k hk
  have rep (d : ℕ) (hd : d + 1 ≤ k) :
      2 ^ k ≡ 2 ^ (d + 1 + (k - (d + 1)) % (4 * 5 ^ d)) [MOD 10 ^ (d + 1)] := by
    apply (period d k _ hd (by omega)).2
    have he := (Nat.mod_modEq (k - (d + 1)) (4 * 5 ^ d)).symm.add_left (d + 1)
    rwa [show d + 1 + (k - (d + 1)) = k by omega] at he
  by_cases hs : ∀ j : ℕ, j < 4 →
      2 ^ (6 + (k - 6) % 12500) % 10 ^ (j + 3) / 10 ^ j ≠ 777
  · obtain ⟨j, _, hj, hit⟩ := higher k hk hs
    have eqmod : 2 ^ k % 10 ^ (j + 3) =
        2 ^ (j + 3 + (k - (j + 3)) % (4 * 5 ^ (j + 2))) % 10 ^ (j + 3) :=
      rep (j + 2) hj
    exact has777_of_window k j (by rwa [eqmod])
  · push Not at hs
    obtain ⟨j, hj, hit⟩ := hs
    have h6 : 2 ^ k ≡ 2 ^ (6 + (k - 6) % 12500) [MOD 10 ^ 6] := rep 5 (by omega)
    have eqmod : 2 ^ k % 10 ^ (j + 3) = 2 ^ (6 + (k - 6) % 12500) % 10 ^ (j + 3) :=
      h6.of_dvd (pow_dvd_pow 10 (show j + 3 ≤ 6 by omega))
    exact has777_of_window k j (by rwa [eqmod])

end OMA.R_oeis_a328375_R1_H3_R1
