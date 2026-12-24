import OMAReductions.R_oeis_a248516_R1_H2_R1

-- Reused by lts-wiki: OMA.R_oeis_a248516_R1_H2_R1.H2 states the same proposition as OMA.R_oeis_a248516_R1_H1_R1.H2,
-- solved in proofs/oeis-a248516.R1.H1.R1.H2.lean (LTS 10df77b). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10df77ba5cc772c9e091226e1da220be5cd3a96b/proofs/oeis-a248516.R1.H1.R1.H2.lean (via LTS Wiki)

private lemma quad_eval {F r c : ℕ} (hF : 0 < F) (hFc : F * c = r ^ 2 + 1) (m : ℕ) :
    ((m * F + r) ^ 2 + 1) / F = F * m ^ 2 + 2 * r * m + c := by
  have heq : (m * F + r) ^ 2 + 1 = F * (F * m ^ 2 + 2 * r * m + c) := by
    calc
      (m * F + r) ^ 2 + 1
          = F * (F * m ^ 2 + 2 * r * m) + (r ^ 2 + 1) := by ring
      _ = F * (F * m ^ 2 + 2 * r * m) + F * c := by rw [← hFc]
      _ = F * (F * m ^ 2 + 2 * r * m + c) := by ring
  rw [heq, Nat.mul_div_cancel_left _ hF]

theorem OMA.solution : OMA.R_oeis_a248516_R1_H2_R1.H2 := by
  intro F r hr p hp
  have hFpos : 0 < F := by
    rcases hr with ⟨c, hc⟩
    by_contra h0
    have hF0 : F = 0 := by omega
    rw [hF0, zero_mul] at hc
    omega
  rcases hr with ⟨c, hc⟩
  have hFc : F * c = r ^ 2 + 1 := hc.symm
  by_contra hall
  push Not at hall
  have h0 : p ∣ c := by
    have := hall 0
    rw [quad_eval hFpos hFc 0] at this
    simpa using this
  have h1 : p ∣ F + 2 * r + c := by
    have := hall 1
    rw [quad_eval hFpos hFc 1] at this
    simpa using this
  have h2 : p ∣ 4 * F + 4 * r + c := by
    have := hall 2
    rw [quad_eval hFpos hFc 2] at this
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm, mul_left_comm, mul_assoc] using this
  rcases h0 with ⟨a0, ha0⟩
  rcases h1 with ⟨a1, ha1⟩
  rcases h2 with ⟨a2, ha2⟩
  by_cases hp2 : p = 2
  · subst hp2
    have h2F : 2 ∣ F := by omega
    have h4 : 4 ∣ r ^ 2 + 1 := by
      rcases h2F with ⟨k, hk⟩
      refine ⟨k * a0, ?_⟩
      rw [← hFc, hk, ha0]; ring
    have hmod : (r ^ 2 + 1) % 4 ≠ 0 := by
      have hr4 : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hr4 with h | h | h | h
      · have : r ^ 2 % 4 = 0 := by rw [pow_two, Nat.mul_mod, h]
        omega
      · have : r ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, h]
        omega
      · have : r ^ 2 % 4 = 0 := by rw [pow_two, Nat.mul_mod, h]
        omega
      · have : r ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, h]
        omega
    exact hmod (Nat.dvd_iff_mod_eq_zero.mp h4)
  · have h2F_int : (p : ℤ) ∣ 2 * (F : ℤ) := by
      refine ⟨(a2 : ℤ) - 2 * (a1 : ℤ) + (a0 : ℤ), ?_⟩
      zify at ha0 ha1 ha2
      linarith
    have h4r_int : (p : ℤ) ∣ 4 * (r : ℤ) := by
      refine ⟨4 * (a1 : ℤ) - (a2 : ℤ) - 3 * (a0 : ℤ), ?_⟩
      zify at ha0 ha1 ha2
      linarith
    have h2F : p ∣ 2 * F := Int.ofNat_dvd.mp (by exact_mod_cast h2F_int)
    have h4r : p ∣ 4 * r := Int.ofNat_dvd.mp (by exact_mod_cast h4r_int)
    have hp_not_2 : ¬ p ∣ 2 := by
      intro hd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have hge : 2 ≤ p := hp.two_le
      omega
    have hpF : p ∣ F := (hp.dvd_mul.mp h2F).resolve_left hp_not_2
    have hpr : p ∣ r := by
      have h4eq : 4 * r = 2 * (2 * r) := by ring
      rw [h4eq] at h4r
      have h2r : p ∣ 2 * r := (hp.dvd_mul.mp h4r).resolve_left hp_not_2
      exact (hp.dvd_mul.mp h2r).resolve_left hp_not_2
    have hp_r2_1 : p ∣ r ^ 2 + 1 := by
      rw [← hFc]
      exact dvd_mul_of_dvd_left hpF c
    have hp_r2 : p ∣ r ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hpr r
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hp_r2).mp hp_r2_1
    exact hp.not_dvd_one hp1
