import OMAReductions.R_oeis_a090698_R1_H2_R1

/-! A modular sieve for the odd branch of OEIS A090698.
Each of the eighteen congruences gives a certified proper divisor.
The remaining odd candidates are left open. -/
namespace OMA.R_oeis_a090698_R1_H2_R1_H2_R1

private theorem residue_proper_divisor {s d r q : ℕ}
    (hs : 9 ≤ s) (hq : 1 < q) (hq' : q ≤ 1933)
    (hperiod : (4 : ℕ) ^ d ≡ 1 [MOD q])
    (hvalue : (4 : ℕ) ^ r ≡ 3 [MOD q])
    (hres : s % d = r) :
    ∃ a : ℕ, 1 < a ∧ a < 4 ^ s - 3 ∧ a ∣ 4 ^ s - 3 := by
  have he : d * (s / d) + r = s := by
    simpa [hres] using Nat.div_add_mod s d
  have hh : (4 : ℕ) ^ (d * (s / d)) ≡ 1 [MOD q] := by
    rw [pow_mul]
    simpa only [one_pow] using hperiod.pow (s / d)
  have hc : (4 : ℕ) ^ s ≡ 3 [MOD q] := by
    rw [← he, pow_add]
    simpa only [one_mul] using hh.mul hvalue
  have hlarge : (4 : ℕ) ^ 9 ≤ 4 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hc0 : 3 ≤ (4 : ℕ) ^ s := by
    have H : (3 : ℕ) ≤ 4 ^ 9 := by decide
    exact H.trans hlarge
  have hdvd : q ∣ (4 : ℕ) ^ s - 3 := (Nat.modEq_iff_dvd' hc0).mp hc.symm
  have hgt : q < (4 : ℕ) ^ s - 3 := by
    have H : (4 : ℕ) ^ 9 = 262144 := by decide
    rw [H] at hlarge
    omega
  exact ⟨q, hq, hgt, hdvd⟩

private theorem power_mod_blocks {q d k r a b c : ℕ}
    (he : d = 128 * k + r)
    (ha : (4 : ℕ) ^ 128 ≡ a [MOD q])
    (hb : (4 : ℕ) ^ r ≡ b [MOD q])
    (hc : a ^ k * b ≡ c [MOD q]) :
    (4 : ℕ) ^ d ≡ c [MOD q] := by
  rw [he, pow_add, pow_mul]
  exact ((ha.pow k).mul hb).trans hc

def H1 : Prop :=
  ∀ s : ℕ, 9 ≤ s → (s % 65 = 36 ∨
    s % 131 = 107 ∨
    s % 179 = 124 ∨
    s % 191 = 92 ∨
    s % 233 = 225 ∨
    s % 239 = 132 ∨
    s % 322 = 71 ∨
    s % 281 = 265 ∨
    s % 426 = 237 ∨
    s % 419 = 114 ∨
    s % 443 = 351 ∨
    s % 293 = 239 ∨
    s % 593 = 323 ∨
    s % 629 = 548 ∨
    s % 761 = 93 ∨
    s % 935 = 495 ∨
    s % 251 = 65 ∨
    s % 725 = 411) → ¬ (4 ^ s - 3).Prime

theorem H1_proof : H1 := by
  intro s hs h
  have finish (q d r : ℕ) (hq : 1 < q) (hq' : q ≤ 1933)
      (hp : (4 : ℕ) ^ d ≡ 1 [MOD q])
      (hv : (4 : ℕ) ^ r ≡ 3 [MOD q])
      (hr : s % d = r) : ¬ (4 ^ s - 3).Prime := by
    obtain ⟨a, ha, hlt, hdvd⟩ := residue_proper_divisor hs hq hq' hp hv hr
    intro hp'
    rcases hp'.eq_one_or_self_of_dvd a hdvd with h1 | h2 <;> omega
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · exact finish 131 65 36 (by decide) (by decide)
      (by decide)
      (by decide) h1
  · exact finish 263 131 107 (by decide) (by decide)
      (power_mod_blocks (k := 1) (r := 3) (a := 37) (b := 64)
        (by decide) (by decide) (by decide) (by decide))
      (by decide) h2
  · exact finish 359 179 124 (by decide) (by decide)
      (power_mod_blocks (k := 1) (r := 51) (a := 50) (b := 79)
        (by decide) (by decide) (by decide) (by decide))
      (by decide) h3
  · exact finish 383 191 92 (by decide) (by decide)
      (power_mod_blocks (k := 1) (r := 63) (a := 286) (b := 229)
        (by decide) (by decide) (by decide) (by decide))
      (by decide) h4
  · exact finish 467 233 225 (by decide) (by decide)
      (power_mod_blocks (k := 1) (r := 105) (a := 113) (b := 62)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 1) (r := 97) (a := 113) (b := 186)
        (by decide) (by decide) (by decide) (by decide)) h5
  · exact finish 479 239 132 (by decide) (by decide)
      (power_mod_blocks (k := 1) (r := 111) (a := 305) (b := 245)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 1) (r := 4) (a := 305) (b := 256)
        (by decide) (by decide) (by decide) (by decide)) h6
  · exact finish 1933 322 71 (by decide) (by decide)
      (power_mod_blocks (k := 2) (r := 66) (a := 175) (b := 1059)
        (by decide) (by decide) (by decide) (by decide))
      (by decide) h7
  · exact finish 563 281 265 (by decide) (by decide)
      (power_mod_blocks (k := 2) (r := 25) (a := 179) (b := 304)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 2) (r := 9) (a := 179) (b := 349)
        (by decide) (by decide) (by decide) (by decide)) h8
  · exact finish 853 426 237 (by decide) (by decide)
      (power_mod_blocks (k := 3) (r := 42) (a := 262) (b := 752)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 1) (r := 109) (a := 262) (b := 420)
        (by decide) (by decide) (by decide) (by decide)) h9
  · exact finish 839 419 114 (by decide) (by decide)
      (power_mod_blocks (k := 3) (r := 35) (a := 608) (b := 477)
        (by decide) (by decide) (by decide) (by decide))
      (by decide) h10
  · exact finish 887 443 351 (by decide) (by decide)
      (power_mod_blocks (k := 3) (r := 59) (a := 333) (b := 676)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 2) (r := 95) (a := 333) (b := 317)
        (by decide) (by decide) (by decide) (by decide)) h11
  · exact finish 587 293 239 (by decide) (by decide)
      (power_mod_blocks (k := 2) (r := 37) (a := 138) (b := 219)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 1) (r := 111) (a := 138) (b := 268)
        (by decide) (by decide) (by decide) (by decide)) h12
  · exact finish 1187 593 323 (by decide) (by decide)
      (power_mod_blocks (k := 4) (r := 81) (a := 855) (b := 971)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 2) (r := 67) (a := 855) (b := 199)
        (by decide) (by decide) (by decide) (by decide)) h13
  · exact finish 1259 629 548 (by decide) (by decide)
      (power_mod_blocks (k := 4) (r := 117) (a := 873) (b := 446)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 4) (r := 36) (a := 873) (b := 79)
        (by decide) (by decide) (by decide) (by decide)) h14
  · exact finish 1523 761 93 (by decide) (by decide)
      (power_mod_blocks (k := 5) (r := 121) (a := 934) (b := 922)
        (by decide) (by decide) (by decide) (by decide))
      (by decide) h15
  · exact finish 1871 935 495 (by decide) (by decide)
      (power_mod_blocks (k := 7) (r := 39) (a := 1225) (b := 874)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 3) (r := 111) (a := 1225) (b := 324)
        (by decide) (by decide) (by decide) (by decide)) h16
  · exact finish 503 251 65 (by decide) (by decide)
      (power_mod_blocks (k := 1) (r := 123) (a := 32) (b := 393)
        (by decide) (by decide) (by decide) (by decide))
      (by decide) h17
  · exact finish 1451 725 411 (by decide) (by decide)
      (power_mod_blocks (k := 5) (r := 85) (a := 1243) (b := 764)
        (by decide) (by decide) (by decide) (by decide))
      (power_mod_blocks (k := 3) (r := 27) (a := 1243) (b := 1199)
        (by decide) (by decide) (by decide) (by decide)) h18

-- Avoid naming the upstream private Candidate definition in this file.
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (2 * n^2 + 1).Prime →
    n % 5 ≠ 2 → n % 5 ≠ 3 →
    n % 11 ≠ 2 → n % 11 ≠ 9 →
    n % 29 ≠ 5 → n % 29 ≠ 24 →
    n % 41 ≠ 6 → n % 41 ≠ 35 →
    n % 2 = 1 → ¬ ((n^2) % 65 = 36 ∨
      (n^2) % 131 = 107 ∨
      (n^2) % 179 = 124 ∨
      (n^2) % 191 = 92 ∨
      (n^2) % 233 = 225 ∨
      (n^2) % 239 = 132 ∨
      (n^2) % 322 = 71 ∨
      (n^2) % 281 = 265 ∨
      (n^2) % 426 = 237 ∨
      (n^2) % 419 = 114 ∨
      (n^2) % 443 = 351 ∨
      (n^2) % 293 = 239 ∨
      (n^2) % 593 = 323 ∨
      (n^2) % 629 = 548 ∨
      (n^2) % 761 = 93 ∨
      (n^2) % 935 = 495 ∨
      (n^2) % 251 = 65 ∨
      (n^2) % 725 = 411) → ¬ (4^(n^2)-3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090698_R1_H2_R1.H2 := by
  intro h1 h2 n hc hodd
  change 6 ≤ n ∧ (2*n^2+1).Prime ∧ n%5≠2 ∧ n%5≠3 ∧
    ¬ (n%11=2 ∨ n%11=9) ∧ ¬ (n%29=5 ∨ n%29=24) ∧
    ¬ (n%41=6 ∨ n%41=35) at hc
  rcases hc with ⟨hn, hp, h52, h53, h23, h59, h83⟩
  have hn3 : 3 ≤ n := (by decide : 3 ≤ 6).trans hn
  have hs : 9 ≤ n^2 := by simpa using Nat.pow_le_pow_left hn3 2
  by_cases hit : ((n^2) % 65 = 36 ∨
      (n^2) % 131 = 107 ∨
      (n^2) % 179 = 124 ∨
      (n^2) % 191 = 92 ∨
      (n^2) % 233 = 225 ∨
      (n^2) % 239 = 132 ∨
      (n^2) % 322 = 71 ∨
      (n^2) % 281 = 265 ∨
      (n^2) % 426 = 237 ∨
      (n^2) % 419 = 114 ∨
      (n^2) % 443 = 351 ∨
      (n^2) % 293 = 239 ∨
      (n^2) % 593 = 323 ∨
      (n^2) % 629 = 548 ∨
      (n^2) % 761 = 93 ∨
      (n^2) % 935 = 495 ∨
      (n^2) % 251 = 65 ∨
      (n^2) % 725 = 411)
  · exact h1 _ hs hit
  · exact h2 n hn hp h52 h53
      (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr h))
      (fun h => h59 (Or.inl h)) (fun h => h59 (Or.inr h))
      (fun h => h83 (Or.inl h)) (fun h => h83 (Or.inr h)) hodd hit

end OMA.R_oeis_a090698_R1_H2_R1_H2_R1
