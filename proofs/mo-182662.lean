import OMAStatements.S_mo_182662
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_182662.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Signature and r2 + 1 = (p + 1)/2 for odd prime p
    intro p hp hodd
    have hphi : Nat.totient p = p - 1 := Nat.totient_prime hp
    rcases hodd with ⟨t, rfl⟩
    rw [hphi]
    omega
  · -- 2. Cyclotomic degree ratios and q ≡ 1 (mod p) criterion
    refine ⟨fun m n h ↦ Nat.totient_dvd_of_dvd h, ?_, by decide⟩
    intro p q hp hq hne
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have hratio : Nat.totient (p * q) / Nat.totient p = q - 1 := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hq,
        Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr hp.pos)]
    refine ⟨hratio, ?_⟩
    rw [hratio]
    have hqpos : 1 ≤ q := hq.one_le
    constructor
    · rintro ⟨k, hk⟩
      have hqeq : q = p * k + 1 := by omega
      rw [hqeq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hp.one_lt]
    · intro hmod
      refine ⟨q / p, ?_⟩
      have hdiv := Nat.div_add_mod q p
      omega
  · -- 3. Iwasawa mu-invariant monotonicity and +1 shift
    intro p hp f g f₀ g₀ μf μg hf hg hfg hf_eq _ hg_eq hg_ndvd
    obtain ⟨h, hh⟩ := hfg
    have hμ : μf ≤ μg := by
      by_contra hgt
      push Not at hgt
      have hdvd : ((p : ℤ) : Polynomial ℤ) ^ (μg + 1) ∣ g := by
        rw [hh, hf_eq]
        refine ⟨((p : ℤ) : Polynomial ℤ) ^ (μf - (μg + 1)) * f₀ * h, ?_⟩
        calc ((p : ℤ) : Polynomial ℤ) ^ μf * f₀ * h
            = (((p : ℤ) : Polynomial ℤ) ^ (μg + 1) * ((p : ℤ) : Polynomial ℤ) ^ (μf - (μg + 1))) * f₀ * h := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          _ = _ := by ring
      rw [hg_eq] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hpc_ne : ((p : ℤ) : Polynomial ℤ) ^ μg ≠ 0 :=
        pow_ne_zero _ (by rw [← C_eq_intCast]; exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      exact hg_ndvd ⟨q, mul_left_cancel₀ hpc_ne (by rw [hq, pow_succ]; ring)⟩
    exact ⟨hμ, by rw [hf_eq, pow_succ']; ring⟩
  · -- 4. Infinitely many primes q ≡ 1 (mod p) via Dirichlet's theorem
    intro p hp B
    obtain ⟨q, hq_gt, hq_pr, hq_mod⟩ := Nat.forall_exists_prime_gt_and_modEq B hp.ne_zero (Nat.coprime_one_left p)
    refine ⟨q, hq_gt.le, hq_pr, ?_⟩
    have h := hq_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
    exact h
