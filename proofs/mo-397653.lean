import OMAStatements.S_mo_397653

open OMA.S_mo_397653

namespace OMA.P_mo_397653

theorem no_power (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsDomain R] [CharP R p] [PerfectRing R p]
    (n : ℕ) (a : WittVector p R) :
    a ^ p ≠ (p : WittVector p R) ^ (n * p + 1) := by
  let c : WittVector p R →+* R := WittVector.constantCoeff
  have hc : c (p : WittVector p R) = 0 := WittVector.coeff_p_zero p R
  have hnz : (p : WittVector p R) ≠ 0 := WittVector.p_nonzero p R
  have hunit : ¬ IsUnit (p : WittVector p R) := by
    intro hu
    have hv := hu.map c
    rw [hc] at hv
    exact not_isUnit_zero hv
  have hp : p.Prime := Fact.out
  induction n generalizing a with
  | zero =>
    intro h
    have h0 : (c a) ^ p = 0 := by
      rw [← map_pow, h, map_pow, hc, zero_pow (by omega : 0 * p + 1 ≠ 0)]
    have ha : (p : WittVector p R) ∣ a :=
      Ideal.mem_span_singleton.mp
        ((WittVector.mem_span_p_iff_coeff_zero_eq_zero a).mpr (eq_zero_of_pow_eq_zero h0))
    obtain ⟨b, rfl⟩ := ha
    rw [mul_pow] at h
    have hd : (p : WittVector p R) ^ p ∣ (p : WittVector p R) ^ (0 * p + 1) :=
      ⟨b ^ p, h.symm⟩
    have := (pow_dvd_pow_iff hnz hunit).mp hd
    have := hp.two_le
    omega
  | succ n ih =>
    intro h
    have h0 : (c a) ^ p = 0 := by
      rw [← map_pow, h, map_pow, hc, zero_pow (by omega : (n + 1) * p + 1 ≠ 0)]
    have ha : (p : WittVector p R) ∣ a :=
      Ideal.mem_span_singleton.mp
        ((WittVector.mem_span_p_iff_coeff_zero_eq_zero a).mpr (eq_zero_of_pow_eq_zero h0))
    obtain ⟨b, rfl⟩ := ha
    rw [mul_pow, Nat.succ_mul, show n * p + p + 1 = p + (n * p + 1) by omega,
      pow_add] at h
    exact ih b (mul_left_cancel₀ (pow_ne_zero _ hnz) h)

end OMA.P_mo_397653

open OMA.P_mo_397653

theorem OMA.solution : type_of% @OMA.S_mo_397653.main := by
  intro p hp
  have hp' : p.Prime := Fact.out
  let R := PreTilt 𝓞_ℂ_[p] p
  letI : IsDomain R :=
    PreTilt.isDomain ℂ_[p] (PadicComplex.valued p).v 𝓞_ℂ_[p] (PadicComplexInt.integers p) p
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp'.pos
  constructor
  · rintro ⟨f⟩
    have hv : (PadicComplex.valued p).v x ≤ 1 := by
      apply (pow_le_one_iff hp'.ne_zero).mp
      rw [← map_pow, hx]
      have h := (PadicComplexInt.integers p).2 (p : 𝓞_ℂ_[p])
      rwa [map_natCast] at h
    let y : 𝓞_ℂ_[p] := ⟨x, hv⟩
    have hy : y ^ p = (p : 𝓞_ℂ_[p]) := by
      apply Subtype.ext
      exact hx
    have hf : f y ^ p = (p : WittVector p R) := by
      rw [← map_pow, hy, map_natCast]
    exact no_power p R 0 (f y) (by simpa using hf)
  · rintro ⟨f⟩
    let W := WittVector p R
    let q : W := p
    let S := Localization.Away q
    let F : W →+* S := algebraMap W S
    have hq : q ≠ 0 := WittVector.p_nonzero p R
    have hf : f x ^ p = F q := by
      rw [← map_pow, hx, map_natCast]
      exact (map_natCast F p).symm
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q (f x)
    change f x * F q ^ n = F a at ha
    have h : F (a ^ p) = F (q ^ (n * p + 1)) := by
      rw [map_pow, ← ha, mul_pow, hf, ← pow_mul, map_pow]
      rw [pow_succ, mul_comm]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq q h
    exact no_power p R n a (mul_left_cancel₀ (pow_ne_zero m hq) hm)
