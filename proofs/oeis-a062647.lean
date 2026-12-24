import OMAStatements.S_oeis_a062647
import Mathlib
-- Credit: @pankajarm

namespace OMA.A062647Aux
open OMA.S_oeis_a062647

lemma pow_le (k : ℕ) : 80 ^ k ≤ 81 ^ k := Nat.pow_le_pow_left (by norm_num) k

lemma gap_succ (k : ℕ) : gap k < gap (k + 1) := by
  unfold gap
  have h := pow_le k
  have : 0 < 80 ^ k := by positivity
  rw [pow_succ, pow_succ]
  zify [h, Nat.mul_le_mul h (by norm_num : 80 ≤ 81)]
  nlinarith

lemma gap_mono {a b : ℕ} (h : a < b) : gap a < gap b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact (ih h).trans (gap_succ b)
    · subst h; exact gap_succ a

lemma gap_one : gap 1 = 1 := by norm_num [gap]

lemma gap_dvd (d e : ℕ) : gap d ∣ gap (d * e) := by
  unfold gap
  rw [pow_mul, pow_mul]
  exact Nat.sub_dvd_pow_sub_pow _ _ _

lemma k_prime (k : ℕ) (hk : (gap k).Prime) : k.Prime := by
  have hk2 : 2 ≤ k := by
    by_contra h
    interval_cases k
    · simp [gap] at hk; exact Nat.not_prime_zero hk
    · rw [gap_one] at hk; exact Nat.not_prime_one hk
  refine Nat.prime_def.mpr ⟨hk2, fun m hm => ?_⟩
  obtain ⟨e, rfl⟩ := hm
  have hdvd := gap_dvd m e
  rcases (Nat.dvd_prime hk).mp hdvd with h | h
  · rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp at hk2
      · left; rfl
    · have := gap_mono (show 1 < m by omega); rw [gap_one] at this; omega
  · by_contra hne
    push Not at hne
    have he : e ≠ 0 := by rintro rfl; simp at hk2
    have hlt : m < m * e := by
      rcases hne with ⟨h1, h2⟩
      have : 2 ≤ e := by
        by_contra hc
        interval_cases e <;> simp_all
      have : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp at hk2
        · exact h0
      nlinarith
    have := gap_mono hlt
    omega

end OMA.A062647Aux

open OMA.A062647Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  intro k p hg hp hpd
  have hpk : p = OMA.S_oeis_a062647.gap k := (Nat.prime_dvd_prime_iff_eq hp hg).mp hpd
  subst hpk
  have hk := k_prime k hg
  have hk2 : k ≠ 2 := by
    rintro rfl
    norm_num [OMA.S_oeis_a062647.gap] at hg
  have hodd : Odd k := hk.odd_of_ne_two hk2
  have h1 : 1 < OMA.S_oeis_a062647.gap k := hg.one_lt
  -- modular facts
  have hle := pow_le k
  have hmodk : (k : ℤ) ∣ (OMA.S_oeis_a062647.gap k : ℤ) - 1 := by
    have : Fact k.Prime := ⟨hk⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold OMA.S_oeis_a062647.gap
    push_cast [hle]
    rw [ZMod.pow_card, ZMod.pow_card]
    norm_num
  have hmod2 : (2 : ℤ) ∣ (OMA.S_oeis_a062647.gap k : ℤ) - 1 := by
    unfold OMA.S_oeis_a062647.gap
    push_cast [hle]
    have hk0 : k ≠ 0 := hk.ne_zero
    have : Even ((80 : ℤ) ^ k) := (by decide : Even (80 : ℤ)).pow_of_ne_zero hk0
    have : Odd ((81 : ℤ) ^ k) := (by decide : Odd (81 : ℤ)).pow
    rw [← even_iff_two_dvd]
    obtain ⟨a, ha⟩ := ‹Even ((80 : ℤ) ^ k)›
    obtain ⟨b, hb⟩ := ‹Odd ((81 : ℤ) ^ k)›
    rw [ha, hb]; exact ⟨b - a, by ring⟩
  have hcop : IsCoprime (2 : ℤ) k := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 k := (Nat.coprime_primes Nat.prime_two hk).mpr (Ne.symm hk2)
    simpa [Int.gcd] using this
  obtain ⟨n, hn⟩ := hcop.mul_dvd hmod2 hmodk
  have hn' : (0 : ℤ) ≤ n := by
    have hkpos : (0 : ℤ) < k := by exact_mod_cast hk.pos
    have : (0 : ℤ) < (OMA.S_oeis_a062647.gap k : ℤ) - 1 := by omega
    rw [hn] at this
    by_contra h; push Not at h; nlinarith
  refine ⟨n.toNat, ?_, ?_⟩
  · have hkpos : (0 : ℤ) < k := by exact_mod_cast hk.pos
    have : (0 : ℤ) < (OMA.S_oeis_a062647.gap k : ℤ) - 1 := by omega
    rw [hn] at this
    have : (0 : ℤ) < n := by nlinarith
    omega
  · zify
    rw [Int.toNat_of_nonneg hn']
    linarith
