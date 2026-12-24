import OMAStatements.S_oeis_a160266

/-!
# Reduction R1 for OEIS A160266: unconditional elimination of all even `n` (2n+1 ≡ 1 mod 4)

Unconditionally proves:
1. `cosets 0 = 0` and `0 < cosets n` for all `n ≥ 1` (since `1` is always a minimal
   orbit representative modulo odd `2 * n + 1`).
2. `f (2 * n + 1)` is odd and strictly less than `2 * n + 1` for every even `n ≥ 1`
   (because `4 ∣ 3 * (2 * n + 1) + 1`, so `v_2(3 * (2 * n + 1) + 1) ≥ 2`).
3. By strong induction on `n`, every even `n ≥ 1` reduces to an odd `n' < n` (or hits `1`),
   eliminating half of all natural numbers unconditionally and reducing `OMA.S_oeis_a160266.main`
   to `H1` (`n % 4 = 1`, i.e. `2n+1 ≡ 3 mod 8`) and `H2` (`n % 4 = 3`, i.e. `2n+1 ≡ 7 mod 8`).
-/

namespace OMA.R_oeis_a160266_R1

open OMA.S_oeis_a160266

private lemma cosets_zero : cosets 0 = 0 := by
  simp [cosets]

private lemma cosets_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cosets n := by
  rw [cosets]
  refine Finset.card_pos.mpr ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, by omega, ?_⟩
  intro j _
  have hcop : Nat.Coprime (2 ^ j) (2 * n + 1) :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left j
  have hne : (2 ^ j * 1) % (2 * n + 1) ≠ 0 := by
    rw [mul_one]
    intro h0
    have hdvd : (2 * n + 1) ∣ 2 ^ j := Nat.dvd_of_mod_eq_zero h0
    have h1 : 2 * n + 1 = 1 := Nat.eq_one_of_dvd_coprimes hcop.symm (dvd_refl _) hdvd
    omega
  omega

private lemma f_odd (m : ℕ) : Odd (f m) := by
  unfold f
  have hpos : 3 * m + 1 ≠ 0 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnotdvd : ¬ 2 ∣ (3 * m + 1) / 2 ^ padicValNat 2 (3 * m + 1) := by
    intro h2
    have hpow : 2 ^ padicValNat 2 (3 * m + 1) ∣ 3 * m + 1 := pow_padicValNat_dvd
    have hpow1 : 2 ^ (padicValNat 2 (3 * m + 1) + 1) ∣ 3 * m + 1 := by
      rw [pow_succ]
      exact (Nat.dvd_div_iff_mul_dvd hpow).mp h2
    have hle := (padicValNat_dvd_iff_le hpos).mp hpow1
    omega
  exact Nat.odd_iff.mpr (by omega)

private lemma f_even_lt {n : ℕ} (hn : 1 ≤ n) (he : n % 2 = 0) :
    f (2 * n + 1) < 2 * n + 1 := by
  have hdvd : 2 ^ 2 ∣ 3 * (2 * n + 1) + 1 := ⟨3 * (n / 2) + 1, by omega⟩
  have hpos : 3 * (2 * n + 1) + 1 ≠ 0 := by omega
  have hle_v : 2 ≤ padicValNat 2 (3 * (2 * n + 1) + 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (padicValNat_dvd_iff_le hpos).mp hdvd
  have h4le : 4 ≤ 2 ^ padicValNat 2 (3 * (2 * n + 1) + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ padicValNat 2 (3 * (2 * n + 1) + 1) :=
        Nat.pow_le_pow_right (by omega) hle_v
  unfold f
  calc (3 * (2 * n + 1) + 1) / 2 ^ padicValNat 2 (3 * (2 * n + 1) + 1)
      ≤ (3 * (2 * n + 1) + 1) / 4 := Nat.div_le_div_left h4le (by omega)
    _ < 2 * n + 1 := by omega

private lemma odd_converges
    (h1 : ∀ n : ℕ, 1 ≤ n → n % 4 = 1 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1)
    (h2 : ∀ n : ℕ, 1 ≤ n → n % 4 = 3 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1) :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] (2 * n + 1) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h41 : n % 4 = 1
    · exact h1 n hn h41
    · by_cases h43 : n % 4 = 3
      · exact h2 n hn h43
      · have he : n % 2 = 0 := by omega
        have hlt : f (2 * n + 1) < 2 * n + 1 := f_even_lt hn he
        have hodd : Odd (f (2 * n + 1)) := f_odd (2 * n + 1)
        obtain ⟨m, hm⟩ := hodd
        by_cases hm0 : m = 0
        · refine ⟨1, ?_⟩
          simp [hm, hm0]
        · have hm_lt : m < n := by omega
          obtain ⟨k, hk⟩ := ih m hm_lt (by omega)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hm]
          exact hk

/-- `H1`: Collatz convergence for odd numbers `2 * n + 1 ≡ 3 (mod 8)` (`n % 4 = 1`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 4 = 1 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1

/-- `H2`: Collatz convergence for odd numbers `2 * n + 1 ≡ 7 (mod 8)` (`n % 4 = 3`). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 4 = 3 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160266.main := by
  intro h1 h2 n hn
  obtain ⟨k, hk⟩ := odd_converges h1 h2 n hn
  refine ⟨k, ?_⟩
  rw [hk]
  simpa [cosets_zero] using cosets_pos hn

end OMA.R_oeis_a160266_R1
