-- Credit: @longvvy

import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1

namespace Erdos1052AltQuotientOrder

private theorem solve_H3 :
    OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro q e r _hq he hodd hr hrdvd
  have he0 : e ≠ 0 := by omega
  let Q : ℤ := ∑ i ∈ Finset.range e, (-(q : ℤ)) ^ i
  have hQmul : Q * (1 + (q : ℤ)) = 1 + (q : ℤ) ^ e := by
    have hgeom := geom_sum_mul (-(q : ℤ)) e
    have hneg : (-(q : ℤ)) ^ e = -((q : ℤ) ^ e) := hodd.neg_pow (q : ℤ)
    change Q * (-(q : ℤ) - 1) = (-(q : ℤ)) ^ e - 1 at hgeom
    rw [hneg] at hgeom
    linarith
  have hdvd_nat : 1 + q ∣ 1 + q ^ e := by
    apply Int.ofNat_dvd.mp
    refine ⟨Q, ?_⟩
    push_cast
    linarith
  have hquot_int : (((1 + q ^ e) / (1 + q) : ℕ) : ℤ) = Q := by
    have hmul : (((1 + q ^ e) / (1 + q) : ℕ) : ℤ) * (1 + (q : ℤ)) = Q * (1 + (q : ℤ)) := by
      rw [hQmul]
      have hnat : (1 + q ^ e) / (1 + q) * (1 + q) = 1 + q ^ e := Nat.div_mul_cancel hdvd_nat
      exact_mod_cast hnat
    exact mul_right_cancel₀ (by positivity) hmul
  have : Fact r.Prime := ⟨hr⟩
  let a : ZMod r := -(q : ZMod r)
  have hsum_zero : ∑ i ∈ Finset.range e, a ^ i = 0 := by
    have hcast0 : ((((1 + q ^ e) / (1 + q) : ℕ) : ℤ) : ZMod r) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.ofNat_dvd.mpr hrdvd
    rw [hquot_int] at hcast0
    simpa [Q, a] using hcast0
  have hae : a ^ e = 1 := by
    have hgeom := geom_sum_mul a e
    rw [hsum_zero, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  by_cases ha1 : a = 1
  · have he_zero : (e : ZMod r) = 0 := by
      simpa [ha1] using hsum_zero
    have hre : r ∣ e := (ZMod.natCast_eq_zero_iff e r).mp he_zero
    exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hre, he0⟩, Or.inl rfl⟩
  · have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow he0] at hae
      exact zero_ne_one hae
    let u : (ZMod r)ˣ := Units.mk0 a ha0
    have hu_pow : u ^ e = 1 := by
      ext
      simp [u, hae]
    have hu_ne : u ≠ 1 := by
      intro h1
      apply ha1
      simpa [u] using congrArg Units.val h1
    let d := orderOf u
    have hd_dvd_e : d ∣ e := orderOf_dvd_of_pow_eq_one hu_pow
    have hd_ne_one : d ≠ 1 := by
      intro h1
      have := pow_orderOf_eq_one u
      rw [show orderOf u = 1 from h1, pow_one] at this
      exact hu_ne this
    have hd_dvd_r : d ∣ r - 1 := by
      have h1 : d ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hr] at h1
      exact h1
    let l := d.minFac
    have hl_prime : l.Prime := Nat.minFac_prime hd_ne_one
    have hl_dvd_d : l ∣ d := Nat.minFac_dvd d
    exact ⟨l, Nat.mem_primeFactors.mpr ⟨hl_prime, hl_dvd_d.trans hd_dvd_e, he0⟩,
      Or.inr (hl_dvd_d.trans hd_dvd_r)⟩

end Erdos1052AltQuotientOrder

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1.H3 :=
  Erdos1052AltQuotientOrder.solve_H3
