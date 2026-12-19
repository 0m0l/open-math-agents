import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1
import Mathlib

/-!
A finite prime cover is equivalent to a positive period `d` for which
every `k*2^r+1`, `r < d`, has a common factor with `2^d-1`. The factors
of `2^d-1` then give the finite cover. Conversely, Fermat's little
theorem gives a common period for the odd primes in any finite cover.

A checked period for a seed `c` modulo `M` also covers every `k` with
`k ≡ c*2^j [MOD M]`, since this shifts all exponents by `j`. We apply
this to four known seeds, including a covering family without the prime
`3`. The still open inputs are separated by divisibility by `3`.
-/

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R1

open Erdos1113

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1113.erdos_1113.variants.filaseta_finch_kozek.R1.H1.lean
private theorem period_reduction {M d : ℕ} (hper : 2^d ≡ 1 [MOD M]) (n : ℕ) :
    2^n ≡ 2^(n%d) [MOD M] := by
  have hpow : (2 : ℕ)^n = (2^d)^(n/d)*2^(n%d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hpow]
  have h := hper.pow (n/d)
  simpa only [one_pow, one_mul] using h.mul_right ((2 : ℕ)^(n%d))

private theorem finite_cover_of_shift {k c j M d : ℕ} (hm : 0 < M) (hd : 0 < d)
    (hper : 2^d ≡ 1 [MOD M]) (hcert : ∀ r < d, 1 < Nat.gcd M (c*2^r+1))
    (hk : k ≡ c*2^j [MOD M]) : HasFinitePrimeCoveringSet k := by
  refine ⟨M.primeFactors, fun p hp => Nat.prime_of_mem_primeFactors hp, ?_⟩
  intro n
  let r := (n+j)%d
  have hg : 1 < Nat.gcd M (c*2^r+1) := hcert r (Nat.mod_lt _ hd)
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd M (c*2^r+1) ≠ 1)
  have hpM := hpG.trans (Nat.gcd_dvd_left M (c*2^r+1))
  have hpterm := hpG.trans (Nat.gcd_dvd_right M (c*2^r+1))
  have hshift := (hk.mul_right ((2 : ℕ)^n)).add_right 1
  rw [show (c*2^j)*2^n+1 = c*2^(n+j)+1 by rw [pow_add]; ring] at hshift
  have hred := ((period_reduction hper (n+j)).mul_left c).add_right 1
  exact ⟨p, hp.mem_primeFactors hpM hm.ne', (Nat.ModEq.dvd_iff (hshift.trans hred) hpM).mpr hpterm⟩

private theorem one_lt_two_pow {d : ℕ} (hd : 0 < d) : 1 < (2 : ℕ)^d := by
  have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ d by omega)
  exact (by decide : 1 < 2).trans_le (by simpa only [pow_one] using h)

private theorem finite_cover_iff_period (k : ℕ) :
    HasFinitePrimeCoveringSet k ↔ ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2^d-1) (k*2^r+1) := by
  constructor
  · rintro ⟨P, hP, hcover⟩
    let d := ∏ p ∈ P, (p-1)
    have hd : 0 < d := by
      apply Finset.prod_pos
      intro p hp
      have h := (hP p hp).two_le
      omega
    refine ⟨d, hd, ?_⟩
    intro r _
    obtain ⟨p, hpP, hpd⟩ := hcover (r+d)
    have hp := hP p hpP
    have heven : 2 ∣ (2 : ℕ)^(r+d) := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ r+d)
      rw [hi, pow_add, pow_one]
      exact dvd_mul_right 2 _
    have hp₂ : p ≠ 2 := by
      rintro rfl
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right heven k)).mp hpd)
    let _ : Fact p.Prime := ⟨hp⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hzero
      have hp_le := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hzero)
      have htwo_le := hp.two_le
      omega
    obtain ⟨q, hperiod⟩ : p-1 ∣ d := Finset.dvd_prod_of_mem (fun a : ℕ => a-1) hpP
    have hpow : (2 : ZMod p)^d = 1 := by
      rw [hperiod, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow]
    have hpM : p ∣ 2^d-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have hle : 1 ≤ (2 : ℕ)^d := (one_lt_two_pow hd).le
      push_cast [hle]
      rw [hpow, sub_self]
    have hpnum : p ∣ k*2^r+1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
      push_cast at hz
      rw [pow_add, hpow, mul_one] at hz
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      exact hz
    have hM : 0 < (2 : ℕ)^d-1 := by
      have h := one_lt_two_pow hd
      omega
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hM) (Nat.dvd_gcd hpM hpnum))
  · rintro ⟨d, hd, hcert⟩
    let M := (2 : ℕ)^d-1
    have h := one_lt_two_pow hd
    have hm : 0 < M := by dsimp only [M]; omega
    have hM : M+1 = (2 : ℕ)^d := by dsimp only [M]; omega
    have h0 : M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have hper : 2^d ≡ 1 [MOD M] := by simpa only [hM, zero_add] using h0.add_right 1
    exact finite_cover_of_shift (j := 0) hm hd hper hcert (by rw [pow_zero, mul_one])

private theorem selfridge_rotations {k j : ℕ} (hk : k ≡ 78557*2^j [MOD 70050435]) :
    HasFinitePrimeCoveringSet k :=
  finite_cover_of_shift (d := 36) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hk

private theorem second_seed_rotations {k j : ℕ} (hk : k ≡ 271129*2^j [MOD 5592405]) :
    HasFinitePrimeCoveringSet k :=
  finite_cover_of_shift (d := 24) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hk

private theorem fermat_seed_rotations {k j : ℕ}
    (hk : k ≡ 201446503145165177*2^j [MOD 18446744073709551615]) : HasFinitePrimeCoveringSet k :=
  finite_cover_of_shift (d := 64) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hk

private theorem no_three_seed_rotations {k j : ℕ}
    (hk : k ≡ 21484572547591559649*2^j [MOD 444482897840456965274785]) : HasFinitePrimeCoveringSet k :=
  finite_cover_of_shift (d := 360) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hk

/-- The remaining inputs divisible by `3`, outside the known cover with no prime `3`. -/
def H1 : Prop := ∀ k : ℕ, k.IsSierpinskiNumber → 3 ∣ k →
  (¬ k ≡ 78557 [MOD 70050435]) → (¬ k ≡ 271129 [MOD 5592405]) →
  (¬ ∃ j : ℕ, k ≡ 21484572547591559649*2^j [MOD 444482897840456965274785]) →
  k.IsPerfectPower ∨ ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2^d-1) (k*2^r+1)

/-- The remaining inputs prime to `3`, outside the rotations of the three classical seeds. -/
def H2 : Prop := ∀ k : ℕ, k.IsSierpinskiNumber → ¬ 3 ∣ k →
  (¬ k ≡ 78557 [MOD 70050435]) → (¬ k ≡ 271129 [MOD 5592405]) →
  (¬ ∃ j : ℕ, k ≡ 78557*2^j [MOD 70050435]) →
  (¬ ∃ j : ℕ, k ≡ 271129*2^j [MOD 5592405]) →
  (¬ ∃ j : ℕ, k ≡ 201446503145165177*2^j [MOD 18446744073709551615]) →
  k.IsPerfectPower ∨ ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2^d-1) (k*2^r+1)

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1.H2 := by
  intro h1 h2 k hk hfirst hsecond
  by_cases h3 : 3 ∣ k
  · by_cases hc : ∃ j : ℕ, k ≡ 21484572547591559649*2^j [MOD 444482897840456965274785]
    · obtain ⟨j, hj⟩ := hc
      exact Or.inr (no_three_seed_rotations hj)
    · exact (h1 k hk h3 hfirst hsecond hc).imp_right (finite_cover_iff_period k).mpr
  · by_cases ha : ∃ j : ℕ, k ≡ 78557*2^j [MOD 70050435]
    · obtain ⟨j, hj⟩ := ha
      exact Or.inr (selfridge_rotations hj)
    by_cases hb : ∃ j : ℕ, k ≡ 271129*2^j [MOD 5592405]
    · obtain ⟨j, hj⟩ := hb
      exact Or.inr (second_seed_rotations hj)
    by_cases hc : ∃ j : ℕ, k ≡ 201446503145165177*2^j [MOD 18446744073709551615]
    · obtain ⟨j, hj⟩ := hc
      exact Or.inr (fermat_seed_rotations hj)
    exact (h2 k hk h3 hfirst hsecond ha hb hc).imp_right (finite_cover_iff_period k).mpr

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R1
