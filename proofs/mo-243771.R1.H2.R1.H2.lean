import OMAReductions.R_mo_243771_R1_H2_R1
-- Step mo-243771.R1.H2.R1.H2: hypothesis H2 of reduction mo-243771.R1.H2.R1
-- Credit: @lennyRug

namespace OMA.P_mo_243771_R1_H2_R1_H2

lemma refl (p : ℕ) [Fact p.Prime] : ∀ k : ℕ, k ≤ p - 1 →
    ((k.factorial : ℕ) : ZMod p) * (((p - 1 - k).factorial : ℕ) : ZMod p) = (-1) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [ZMod.wilsons_lemma]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have e : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    rw [e, Nat.factorial_succ, Nat.cast_mul] at ih'
    have hc : ((p - 1 - (k + 1) + 1 : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show p - 1 - (k + 1) + 1 + (k + 1) = p by omega, ZMod.natCast_self]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination (-1) * ih' + ((k.factorial : ℕ) : ZMod p) *
      (((p - 1 - (k + 1)).factorial : ℕ) : ZMod p) * hc

lemma cast_pm_one (p q : ℕ) [Fact p.Prime] (hp5 : 5 < p) (hp2 : p % 2 = 1) (hq : q.Prime)
    (hqp : q < p) : (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1 := by
  constructor
  · intro h
    have h1 : (q : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt (by omega)] at h1
    exact hq.one_lt.ne' h1
  · intro h
    have h1 : ((q + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [h]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 : q = p - 1 := by omega
    have h4 : q = 2 := by
      rcases hq.eq_one_or_self_of_dvd 2 (by omega) with h5 | h5
      · omega
      · exact h5.symm
    omega

lemma fact_ne_zero (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp h
  omega

end OMA.P_mo_243771_R1_H2_R1_H2

open OMA.P_mo_243771_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_243771_R1_H2_R1.H2 := by
  intro p hp hp5
  haveI := Fact.mk hp
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  constructor
  · rintro ⟨q, m, hq, hqp, hm2, hmp, hmod⟩
    have hqm : (q : ZMod p) = ((m.factorial : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff q m.factorial p).mpr hmod
    obtain ⟨hne1, hne2⟩ := cast_pm_one p q hp5 hp2 hq hqp
    by_cases hle : m ≤ (p - 1) / 2
    · exact ⟨q, m, hq, hqp, by omega, hle, Or.inl ⟨hm2, hmod⟩⟩
    · have hr := refl p (p - 1 - m) (by omega)
      rw [show p - 1 - (p - 1 - m) = m by omega, ← hqm] at hr
      have hk2 : 2 ≤ p - 1 - m := by
        by_contra hlt
        have hcase : p - 1 - m = 0 ∨ p - 1 - m = 1 := by omega
        rcases hcase with h0 | h0
        · rw [h0] at hr
          simp at hr
          exact hne2 hr
        · rw [h0] at hr
          simp at hr
          exact hne1 hr
      refine ⟨q, p - 1 - m, hq, hqp, hk2, by omega, Or.inr ?_⟩
      rw [mul_comm]
      exact_mod_cast hr
  · rintro ⟨q, k, hq, hqp, hk2, hkh, hdisj⟩
    rcases hdisj with ⟨hk3, hmod⟩ | hmul
    · exact ⟨q, k, hq, hqp, hk3, by omega, hmod⟩
    · have hr := refl p k (by omega)
      have hne := fact_ne_zero p k (by omega)
      have hqm : (q : ZMod p) = (((p - 1 - k).factorial : ℕ) : ZMod p) := by
        apply mul_left_cancel₀ hne
        rw [hr, mul_comm]
        exact_mod_cast hmul
      refine ⟨q, p - 1 - k, hq, hqp, by omega, by omega, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff q _ p).mp hqm
