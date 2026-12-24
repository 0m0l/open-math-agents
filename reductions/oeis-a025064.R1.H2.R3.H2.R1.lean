import OMAReductions.R_oeis_a025064_R1_H2_R3

-- Reduction oeis-a025064.R1.H2.R3.H2.R1 of step oeis-a025064.R1.H2.R3.H2
-- Credit: @elzup

/-!
# Eliminating most prime residue classes in the `m + 1 = p ^ 2` family

`R1.H2.R3.H2` asks for `Representable m` whenever `m > 1848` is even and `m + 1 = p ^ 2` with `p`
prime. Then `p ≥ 47`, and `m = p ^ 2 - 1`.

For `a ≥ 1`, the equation `m = a*b + b*c + a*c` is the same as
`m + a ^ 2 = (a + b) * (a + c)`. So every divisor `d` of `m + a ^ 2` with `2 * a < d` and
`d * d < m + a ^ 2` gives the witness `(a, d - a, (m + a ^ 2) / d - a)` (`rep_of_dvd_add_sq`).

Because `m + a ^ 2 = p ^ 2 + (a ^ 2 - 1)`, a fixed pair `(a, d)` works for every prime `p` in a
fixed residue class mod `d` (`rep_of_mod`):

* `p ≡ ±1 (mod 8)`:  `a = 4`, `d = 16`  (`16 ∣ p^2 + 15`)
* `p ≡ ±1 (mod 9)`:  `a = 3`, `d = 9`   (`9 ∣ p^2 + 8`)
* `p ≡ ±2 (mod 7)`:  `a = 2`, `d = 7`   (`7 ∣ p^2 + 3`)
* `p ≡ ±5 (mod 11)`: `a = 3`, `d = 11`  (`11 ∣ p^2 + 8`)
* `p ≡ ±6 (mod 13)`: `a = 2`, `d = 13`  (`13 ∣ p^2 + 3`)
* `p ≡ ±2 (mod 19)`: `a = 4`, `d = 19`  (`19 ∣ p^2 + 15`)
* `p ≡ ±4 (mod 19)`: `a = 2`, `d = 19`  (`19 ∣ p^2 + 3`)

Together these remove about `88.5%` of the primes (`1 - 28/243`). The primes that remain are split
by `p mod 8` into `H1` (`p ≡ 3`) and `H2` (`p ≡ 5`).
-/

namespace OMA.R_oeis_a025064_R1_H2_R3_H2_R1

open OMA.S_oeis_a025064

/-- Survivors with `p ≡ 3 (mod 8)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 47 ≤ p → p % 8 = 3 →
    ¬ (p % 9 = 1 ∨ p % 9 = 8) →
    ¬ (p % 7 = 2 ∨ p % 7 = 5) →
    ¬ (p % 11 = 5 ∨ p % 11 = 6) →
    ¬ (p % 13 = 6 ∨ p % 13 = 7) →
    ¬ (p % 19 = 2 ∨ p % 19 = 17) →
    ¬ (p % 19 = 4 ∨ p % 19 = 15) →
    Representable (p ^ 2 - 1)

/-- Survivors with `p ≡ 5 (mod 8)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 47 ≤ p → p % 8 = 5 →
    ¬ (p % 9 = 1 ∨ p % 9 = 8) →
    ¬ (p % 7 = 2 ∨ p % 7 = 5) →
    ¬ (p % 11 = 5 ∨ p % 11 = 6) →
    ¬ (p % 13 = 6 ∨ p % 13 = 7) →
    ¬ (p % 19 = 2 ∨ p % 19 = 17) →
    ¬ (p % 19 = 4 ∨ p % 19 = 15) →
    Representable (p ^ 2 - 1)

/-- Construction from a divisor of `m + a ^ 2`: if `d ∣ m + a ^ 2`, `2 * a < d` and
`d * d < m + a ^ 2`, then `(a, d - a, (m + a ^ 2) / d - a)` is a witness. -/
lemma rep_of_dvd_add_sq {m a d : ℕ} (ha : 0 < a) (had : 2 * a < d)
    (hdiv : d ∣ m + a ^ 2) (hbig : d * d < m + a ^ 2) : Representable m := by
  obtain ⟨e, he⟩ := hdiv
  have hde : d < e := by
    by_contra h
    push_neg at h
    have h2 : d * e ≤ d * d := Nat.mul_le_mul (le_refl d) h
    rw [← he] at h2
    exact absurd hbig (not_lt.mpr h2)
  have hda : a ≤ d := by omega
  have hea : a ≤ e := by omega
  have hcast1 : ((d - a : ℕ) : ℤ) = (d : ℤ) - (a : ℤ) := Nat.cast_sub hda
  have hcast2 : ((e - a : ℕ) : ℤ) = (e : ℤ) - (a : ℤ) := Nat.cast_sub hea
  have hcast3 : (m : ℤ) + (a : ℤ) ^ 2 = (d : ℤ) * (e : ℤ) := by exact_mod_cast he
  have hkey : (m : ℤ) = (a : ℤ) * ((d - a : ℕ) : ℤ) + ((d - a : ℕ) : ℤ) * ((e - a : ℕ) : ℤ)
      + (a : ℤ) * ((e - a : ℕ) : ℤ) := by
    rw [hcast1, hcast2]
    linear_combination hcast3
  refine ⟨a, d - a, e - a, ha, by omega, by omega, ?_⟩
  exact_mod_cast hkey

/-- Residue-class version: if `m + 1 = p ^ 2`, `a ^ 2 = c + 1`, `p % d = r` and
`d ∣ r ^ 2 + c`, then `d ∣ m + a ^ 2` and the divisor construction applies. -/
lemma rep_of_mod {m p a d r c : ℕ} (hm : 1848 < m) (hmp : m + 1 = p ^ 2)
    (ha : 0 < a) (had : 2 * a < d) (hd : d * d ≤ 1849) (hc : a ^ 2 = c + 1)
    (hr : p % d = r) (hrc : (r ^ 2 + c) % d = 0) : Representable m := by
  have hdiv : d ∣ p ^ 2 + c := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod, hr, ← Nat.add_mod]
    exact hrc
  have heq : m + a ^ 2 = p ^ 2 + c := by omega
  refine rep_of_dvd_add_sq ha had ?_ ?_
  · rw [heq]
    exact hdiv
  · omega

/-- `1848 < m` and `m + 1 = p ^ 2` with `p` prime force `47 ≤ p`
(`43 ^ 2 = 1849`, and `44, 45, 46` are not prime). -/
lemma prime_ge_47 {m p : ℕ} (hp : p.Prime) (hm : 1848 < m) (hmp : m + 1 = p ^ 2) :
    47 ≤ p := by
  have hp44 : 44 ≤ p := by
    by_contra h
    have h' : p ≤ 43 := by omega
    have h2 : p ^ 2 ≤ 43 ^ 2 := Nat.pow_le_pow_left h' 2
    have h3 : (43 : ℕ) ^ 2 = 1849 := by norm_num
    omega
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h45 : p ≠ 45 := by
    rintro rfl
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by norm_num)) with h | h <;>
      omega
  omega

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R3.H2 := by
  intro h1 h2 m hm _heven hex
  obtain ⟨p, hp, hmp⟩ := hex
  have hp47 : 47 ≤ p := prime_ge_47 hp hm hmp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  -- `p ≡ ±1 (mod 8)`: `a = 4`, `d = 16`.
  by_cases h8 : p % 8 = 1 ∨ p % 8 = 7
  · have h16 : p % 16 = 1 ∨ p % 16 = 9 ∨ p % 16 = 7 ∨ p % 16 = 15 := by omega
    rcases h16 with h | h | h | h <;>
      exact rep_of_mod (a := 4) (d := 16) (c := 15) hm hmp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)
  -- `p ≡ ±1 (mod 9)`: `a = 3`, `d = 9`.
  by_cases h9 : p % 9 = 1 ∨ p % 9 = 8
  · rcases h9 with h | h <;>
      exact rep_of_mod (a := 3) (d := 9) (c := 8) hm hmp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)
  -- `p ≡ ±2 (mod 7)`: `a = 2`, `d = 7`.
  by_cases h7 : p % 7 = 2 ∨ p % 7 = 5
  · rcases h7 with h | h <;>
      exact rep_of_mod (a := 2) (d := 7) (c := 3) hm hmp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)
  -- `p ≡ ±5 (mod 11)`: `a = 3`, `d = 11`.
  by_cases h11 : p % 11 = 5 ∨ p % 11 = 6
  · rcases h11 with h | h <;>
      exact rep_of_mod (a := 3) (d := 11) (c := 8) hm hmp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)
  -- `p ≡ ±6 (mod 13)`: `a = 2`, `d = 13`.
  by_cases h13 : p % 13 = 6 ∨ p % 13 = 7
  · rcases h13 with h | h <;>
      exact rep_of_mod (a := 2) (d := 13) (c := 3) hm hmp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)
  -- `p ≡ ±2 (mod 19)`: `a = 4`, `d = 19`.
  by_cases h19a : p % 19 = 2 ∨ p % 19 = 17
  · rcases h19a with h | h <;>
      exact rep_of_mod (a := 4) (d := 19) (c := 15) hm hmp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)
  -- `p ≡ ±4 (mod 19)`: `a = 2`, `d = 19`.
  by_cases h19b : p % 19 = 4 ∨ p % 19 = 15
  · rcases h19b with h | h <;>
      exact rep_of_mod (a := 2) (d := 19) (c := 3) hm hmp
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)
  -- Survivors: `p ≡ 3` or `p ≡ 5 (mod 8)`.
  have h8' : p % 8 = 3 ∨ p % 8 = 5 := by
    have h8n := not_or.mp h8
    omega
  have hm' : m = p ^ 2 - 1 := by omega
  rw [hm']
  rcases h8' with h | h
  · exact h1 p hp hp47 h h9 h7 h11 h13 h19a h19b
  · exact h2 p hp hp47 h h9 h7 h11 h13 h19a h19b

end OMA.R_oeis_a025064_R1_H2_R3_H2_R1
