import OMAStatements.S_mse_214319

/-!
# Reduction mse-214319.R1: binary digits of `7ⁿ` modulo `4ⁿ`, by parity of `n`

Since `4ⁿ = 2ⁿ · 2ⁿ`, `⌊7ⁿ / 2ⁿ⌋ mod 2ⁿ = ⌊(7ⁿ mod 4ⁿ) / 2ⁿ⌋` (`Nat.mod_mul_right_div_self`), so the
claim says exactly that the residue of `7ⁿ` modulo `4ⁿ` is at least `2ⁿ`: the binary digits of `7ⁿ` in
positions `n, …, 2n - 1` are not all zero. `main` proves that this canonical form implies the
statement; the canonical form is split by the parity of `n` (`7ⁿ = 49^m` or `7 · 49^m`):

* `H1`: even `n ≥ 4`;
* `H2`: odd `n ≥ 3`.

(For `n = 2` the canonical form fails: `49 mod 16 = 1 < 4`, matching `⌊49/4⌋ = 12 ≡ 0 (mod 4)`.)
-/

namespace OMA.R_mse_214319_R1

/-- Even `n ≥ 3`: the residue of `7ⁿ` modulo `4ⁿ` is at least `2ⁿ`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Even n → 2 ^ n ≤ 7 ^ n % 4 ^ n

/-- Odd `n ≥ 3`: the residue of `7ⁿ` modulo `4ⁿ` is at least `2ⁿ`. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → 2 ^ n ≤ 7 ^ n % 4 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_mse_214319.main := by
  intro h1 h2 n hn h
  have key : 2 ^ n ≤ 7 ^ n % 4 ^ n := by
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he
    · exact h2 n hn ho
  have e : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [e] at key
  have hd := Nat.mod_mul_right_div_self (7 ^ n) (2 ^ n) (2 ^ n)
  rw [h, Nat.div_eq_zero_iff] at hd
  rcases hd with h0 | hlt
  · exact absurd h0 (by positivity)
  · omega

end OMA.R_mse_214319_R1
