import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1

-- Step Lemoine.lemoine_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Lemoine.lemoine_conjecture.R1.H2.R1.H2.R1.H1`

Proves both components of the extended small-prime witness sieve and mod-30 residue classification
for the `n ≡ 5 (mod 6)` branch of Lemoine's conjecture:
1. **Small-prime witness discharge**: when `q ∈ {11, 17, 23, 29}` and `p = n - 2q` is prime,
   `p ≥ 9943 ≥ 13` and `p % 6 = 1`; when `p ∈ {13, 19, 31, 37}` and `q = (n - p) / 2` is prime,
   `q ≥ 4982 ≥ 11` forces `q` to be odd (`q % 2 = 1`) and `q % 3 = 2`, hence `q % 6 = 5`.
2. **Mod-30 and mod-5 structure**: every prime `p ≥ 43` with `p % 6 = 1` (resp. `q ≥ 41` with
   `q % 6 = 5`) is not divisible by `5`, restricting `p % 30` to `{1, 7, 13, 19}` and `q % 30` to
   `{11, 17, 23, 29}`, and forcing `p % 5 = (3 * q) % 5` whenever `p + 2 * q = n ≡ 5 (mod 30)`.
-/

namespace OMA.LemoineSmallPrimeMod30H1

private lemma of_small_q {n q : ℕ} (hn : 10001 < n) (h6 : n % 6 = 5)
    (hq_prime : q.Prime) (hq11 : 11 ≤ q) (hq29 : q ≤ 29) (hq6 : q % 6 = 5)
    (hp_prime : (n - 2 * q).Prime) :
    ∃ p q' : ℕ, p.Prime ∧ q'.Prime ∧ 13 ≤ p ∧ 11 ≤ q' ∧ p % 6 = 1 ∧ q' % 6 = 5 ∧ p + 2 * q' = n :=
  ⟨n - 2 * q, q, hp_prime, hq_prime, by omega, hq11, by omega, hq6, by omega⟩

private lemma of_small_p {n p : ℕ} (hn : 10001 < n) (h6 : n % 6 = 5)
    (hp_prime : p.Prime) (hp13 : 13 ≤ p) (hp37 : p ≤ 37) (hp6 : p % 6 = 1)
    (hq_prime : ((n - p) / 2).Prime) :
    ∃ p' q : ℕ, p'.Prime ∧ q.Prime ∧ 13 ≤ p' ∧ 11 ≤ q ∧ p' % 6 = 1 ∧ q % 6 = 5 ∧ p' + 2 * q = n := by
  have hq_odd : ((n - p) / 2) % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ (n - p) / 2 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hq_prime.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  exact ⟨p, (n - p) / 2, hp_prime, hq_prime, hp13, by omega, hp6, by omega, by omega⟩

private lemma small_witness_discharge (n : ℕ) (hn : 10001 < n) (h6 : n % 6 = 5)
    (hw : (n - 22).Prime ∨ (n - 34).Prime ∨ (n - 46).Prime ∨ (n - 58).Prime ∨
      ((n - 13) / 2).Prime ∨ ((n - 19) / 2).Prime ∨ ((n - 31) / 2).Prime ∨ ((n - 37) / 2).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ 11 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  rcases hw with h11 | h17 | h23 | h29 | h13 | h19 | h31 | h37
  · exact of_small_q hn h6 (q := 11) (by decide) (by omega) (by omega) (by decide) h11
  · exact of_small_q hn h6 (q := 17) (by decide) (by omega) (by omega) (by decide) h17
  · exact of_small_q hn h6 (q := 23) (by decide) (by omega) (by omega) (by decide) h23
  · exact of_small_q hn h6 (q := 29) (by decide) (by omega) (by omega) (by decide) h29
  · exact of_small_p hn h6 (p := 13) (by decide) (by omega) (by omega) (by decide) h13
  · exact of_small_p hn h6 (p := 19) (by decide) (by omega) (by omega) (by decide) h19
  · exact of_small_p hn h6 (p := 31) (by decide) (by omega) (by omega) (by decide) h31
  · exact of_small_p hn h6 (p := 37) (by decide) (by omega) (by omega) (by decide) h37

private lemma mod30_structure (p q n : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp43 : 43 ≤ p) (hq41 : 41 ≤ q) (hp6 : p % 6 = 1) (hq6 : q % 6 = 5)
    (heq : p + 2 * q = n) :
    (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧
    (q % 30 = 11 ∨ q % 30 = 17 ∨ q % 30 = 23 ∨ q % 30 = 29) ∧
    (n % 30 = 5 → p % 5 = (3 * q) % 5) := by
  have hp5 : p % 5 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq5 : q % 5 ≠ 0 := by
    intro h0
    rcases hq.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  refine ⟨by omega, by omega, fun hn30 => by omega⟩

end OMA.LemoineSmallPrimeMod30H1

open OMA.LemoineSmallPrimeMod30H1 in
theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1.H1 :=
  ⟨small_witness_discharge, mod30_structure⟩
