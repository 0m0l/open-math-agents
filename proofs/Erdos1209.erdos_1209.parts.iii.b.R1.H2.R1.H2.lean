import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R1
import Mathlib

namespace FermatQuotientPow

theorem fermat_split (p c : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c) :
    c ^ (p - 1) = 1 + p * ((c ^ (p - 1) - 1) / p) := by
  have hcop : Nat.Coprime c p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc).symm
  have hmod : c ^ (p - 1) ≡ 1 [MOD p] := by
    have h := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at h
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hpc (dvd_zero p)
  have hle : 1 ≤ c ^ (p - 1) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hc0)
  have hdvd : p ∣ c ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have hq := Nat.mul_div_cancel' hdvd
  rw [hq]
  omega

theorem one_add_pow (P q : ℤ) (e : ℕ) :
    ∃ c : ℤ, (1 + P * q) ^ e = 1 + (e : ℤ) * P * q + P ^ 2 * c := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (e : ℤ) * q ^ 2 + P * q * c, ?_⟩
    rw [pow_succ, hc]
    push_cast
    ring

end FermatQuotientPow

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R1.H2 := by
  intro p a b e hp hp2 hpa hb hdiv
  have hpb : ¬ p ∣ b := by
    intro h
    have h1 : p ∣ b + a ^ e := (dvd_pow_self p two_ne_zero).trans hdiv
    have h2 : p ∣ a ^ e := (Nat.dvd_add_right h).mp h1
    exact hpa (hp.dvd_of_dvd_pow h2)
  have hA := FermatQuotientPow.fermat_split p a hp hpa
  have hB := FermatQuotientPow.fermat_split p b hp hpb
  generalize (a ^ (p - 1) - 1) / p = qa at hA ⊢
  generalize (b ^ (p - 1) - 1) / p = qb at hB ⊢
  have hev : Even (p - 1) := ⟨p / 2, by have := hp.eq_two_or_odd; omega⟩
  have hAz : ((a : ℤ) ^ (p - 1)) = 1 + (p : ℤ) * qa := by exact_mod_cast hA
  have hBz : ((b : ℤ) ^ (p - 1)) = 1 + (p : ℤ) * qb := by exact_mod_cast hB
  have hdz : ((p : ℤ) ^ 2) ∣ (b : ℤ) + (a : ℤ) ^ e := by exact_mod_cast hdiv
  -- b ≡ -(a^e) modulo p^2, so b^(p-1) ≡ (a^e)^(p-1) = (a^(p-1))^e
  have hmod : (b : ℤ) ≡ -((a : ℤ) ^ e) [ZMOD (p : ℤ) ^ 2] := by
    apply Int.modEq_iff_dvd.mpr
    have : -((a : ℤ) ^ e) - (b : ℤ) = -((b : ℤ) + (a : ℤ) ^ e) := by ring
    rw [this]
    exact (dvd_neg).mpr hdz
  have hpow := hmod.pow (p - 1)
  rw [hev.neg_pow, ← pow_mul, mul_comm e (p - 1), pow_mul, hAz, hBz] at hpow
  obtain ⟨c, hc⟩ := FermatQuotientPow.one_add_pow (p : ℤ) (qa : ℤ) e
  rw [hc] at hpow
  have hd2 : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * ((e : ℤ) * qa - qb) := by
    have h := Int.modEq_iff_dvd.mp hpow
    have : 1 + (e : ℤ) * (p : ℤ) * qa + (p : ℤ) ^ 2 * c - (1 + (p : ℤ) * qb)
        = (p : ℤ) * ((e : ℤ) * qa - qb) + (p : ℤ) * (p : ℤ) * c := by ring
    rw [this, ← sq] at h
    have h' := (dvd_add_left (dvd_mul_right ((p : ℤ) ^ 2) c)).mp h
    rwa [sq] at h'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := (mul_dvd_mul_iff_left hp0).mp hd2
  have key : ((qb : ℤ) : ZMod p) = (((e : ℤ) * qa : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr hd
  push_cast at key
  exact key
