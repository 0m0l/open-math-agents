import OMAStatements.S_arxiv_2502_02143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main := by
  intro r k s d hg h1 h2 hN
  by_cases hr : r = 0
  · subst hr
    refine ⟨0, ?_⟩
    simp at hg ⊢
    rw [Int.gcd_comm]; simpa [Int.gcd, Int.natAbs_abs] using hg
  set g : ℤ := (Int.gcd r k : ℤ) with hgdef
  have hgs : IsCoprime g s := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hgpos : 0 < Int.gcd r k := Int.gcd_pos_of_ne_zero_left k hr
  have hg0 : g ≠ 0 := by rw [hgdef]; exact_mod_cast hgpos.ne'
  obtain ⟨r', hr'⟩ : g ∣ r := Int.gcd_dvd_left r k
  obtain ⟨k', hk'⟩ : g ∣ k := Int.gcd_dvd_right r k
  have hcop : IsCoprime k' r' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd hgpos
    rw [← hgdef] at this
    rw [hr', hk', Int.mul_ediv_cancel_left _ hg0, Int.mul_ediv_cancel_left _ hg0] at this
    rw [Int.gcd_comm]; exact this
  have hr'0 : r' ≠ 0 := by rintro rfl; simp at hr'; exact hr hr'
  set q := r'.natAbs with hq
  haveI : NeZero q := ⟨by rw [hq]; exact Int.natAbs_ne_zero.mpr hr'0⟩
  have hunit : IsUnit (k' : ZMod q) := by
    obtain ⟨u, v, huv⟩ := hcop
    have hr0 : (r' : ZMod q) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [hq]; exact Int.natAbs_dvd.mpr dvd_rfl
    have : (u : ZMod q) * k' = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod q)) huv
      push_cast at this; rw [hr0] at this; simpa using this
    exact isUnit_iff_exists_inv.mpr ⟨u, by rw [mul_comm]; exact this⟩
  set N := k ^ 2 * d - r * s with hNdef
  obtain ⟨p, hpgt, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit
    ((r ^ 2 - 1).natAbs + N.natAbs)
  have hdv : (q : ℤ) ∣ (p : ℤ) - k' := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; exact hpk.symm
  obtain ⟨t, ht⟩ : r' ∣ (p : ℤ) - k' := by rw [hq] at hdv; exact Int.natAbs_dvd.mp hdv
  refine ⟨t, ?_⟩
  have hu : k + r * t = g * p := by rw [hk', hr', mul_assoc, ← mul_add, ← ht]; ring
  rw [← Int.isCoprime_iff_gcd_eq_one, hu]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hr21 : r ^ 2 - 1 ≠ 0 := by
    intro h; have : (r - 1) * (r + 1) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (by omega)
    · exact h2 (by omega)
  apply IsCoprime.symm
  apply IsCoprime.mul_left
  · apply IsCoprime.mul_right
    · exact ⟨r' * r, -1, by rw [hr']; ring⟩
    · have e : s + 2 * k * t * d + r * t ^ 2 * d = s + g * (2 * k' * t * d + r' * t ^ 2 * d) := by
        rw [hk', hr']; ring
      rw [e]; exact hgs.add_mul_left_right _
  · apply IsCoprime.mul_right
    · rw [Prime.coprime_iff_not_dvd hpZ]
      intro hd
      have h5 := Nat.le_of_dvd (Int.natAbs_pos.mpr hr21) (Int.natAbs_dvd_natAbs.mpr hd)
      simp at h5; omega
    · rw [Prime.coprime_iff_not_dvd hpZ]
      intro hd
      have key : r * (s + 2 * k * t * d + r * t ^ 2 * d) = d * (k + r * t) ^ 2 - N := by
        rw [hNdef]; ring
      rw [hu] at key
      have : (p : ℤ) ∣ N := by
        have h3 : (p : ℤ) ∣ d * (g * p) ^ 2 := ⟨d * g ^ 2 * p, by ring⟩
        have h4 : (p:ℤ) ∣ r * (s + 2 * k * t * d + r * t ^ 2 * d) := dvd_mul_of_dvd_right hd _
        rw [key] at h4
        have := dvd_sub h3 h4; simpa using this
      have := Int.le_of_dvd hN this
      omega
