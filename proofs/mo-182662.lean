import OMAStatements.S_mo_182662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182662.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp hodd
    obtain ⟨k, hk⟩ := hodd
    have h := Nat.totient_prime hp
    refine ⟨h, ?_, ?_⟩ <;> omega
  · intro m n h
    exact Nat.totient_dvd_of_dvd h
  · intro p q hp hq hne
    have h : Nat.totient (p * q) / Nat.totient p = q - 1 := by
      rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime hq]
      exact Nat.mul_div_cancel_left _ (Nat.totient_pos.2 hp.pos)
    refine ⟨h, ?_⟩
    rw [h]
    have h1 : 1 ≤ q := hq.one_lt.le
    rw [← Nat.modEq_iff_dvd' h1]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hp.one_lt]
    exact eq_comm
  · refine ⟨by decide, by decide⟩
  · intro p _ f g f0 g0 a b hf hg hfg ef hf0 eg hg0
    have hp : Nat.Prime p := Fact.out
    have hP : Prime (((p : ℤ) : Polynomial ℤ)) := by
      have : Prime (Polynomial.C (p:ℤ)) := Polynomial.prime_C_iff.2 (Nat.prime_iff_prime_int.1 hp)
      simpa using this
    refine ⟨?_, by rw [ef, pow_succ']; ring⟩
    have h1 : ((p : ℤ) : Polynomial ℤ) ^ a ∣ ((p : ℤ) : Polynomial ℤ) ^ b * g0 := by
      rw [← eg]
      exact dvd_trans ⟨f0, ef⟩ hfg
    by_contra hc
    have h2 : ((p : ℤ) : Polynomial ℤ) ^ (b+1) ∣ ((p : ℤ) : Polynomial ℤ) ^ b * g0 :=
      dvd_trans (pow_dvd_pow _ (by omega)) h1
    rw [pow_succ] at h2
    exact hg0 ((mul_dvd_mul_iff_left (pow_ne_zero _ hP.ne_zero)).1 h2)
  · intro p hp B
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨q, hq, hqp, hm⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := p) (a := 1) isUnit_one B
    refine ⟨q, hq.le, hqp, ?_⟩
    have := (ZMod.natCast_eq_natCast_iff' q 1 p).1 (by simpa using hm)
    rwa [Nat.mod_eq_of_lt hp.one_lt] at this
