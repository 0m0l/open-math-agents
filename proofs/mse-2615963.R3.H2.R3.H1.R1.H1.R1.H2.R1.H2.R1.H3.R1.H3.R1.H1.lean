import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Proof: take w = z mod m, where m = lcm 9 (lcm of t (t - 1)). Each t (t - 1) and 9 divide m,
-- so w satisfies every congruence z does. The hypothesis z (a / t) ≡ 1 makes a / t a unit
-- modulo t (t - 1), and a / 3 a unit modulo 9, so any v with the same congruences agrees with z
-- modulo every factor, hence modulo m, and v < m forces v = w.

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1
  intro T z b
  dsimp only
  intro ha hz h3 hdiv h9
  have htdvd : ∀ t ∈ T, t ∣ ∏ t ∈ T, t := fun t ht => Finset.dvd_prod_of_mem id ht
  have hat : ∀ t ∈ T, 0 < (∏ t ∈ T, t) / t := by
    intro t ht
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos (htdvd t ht) ha
    exact Nat.div_pos (Nat.le_of_dvd ha (htdvd t ht)) ht0
  have hza : ∀ t ∈ T, 2 ≤ z * ((∏ t ∈ T, t) / t) := by
    intro t ht
    have h := hat t ht
    nlinarith
  have hmodt : ∀ t ∈ T, z * ((∏ t ∈ T, t) / t) ≡ 1 [MOD t * (t - 1)] := by
    intro t ht
    exact ((Nat.modEq_iff_dvd' (by have := hza t ht; omega)).2 (hdiv t ht)).symm
  have hf0 : ∀ t ∈ T, t * (t - 1) ≠ 0 := by
    intro t ht h0
    have h := hdiv t ht
    rw [h0, zero_dvd_iff] at h
    have := hza t ht
    omega
  have hL : (T.lcm fun t => t * (t - 1)) ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨t, ht, hft⟩
    exact hf0 t ht hft
  have hm : 0 < Nat.lcm 9 (T.lcm fun t => t * (t - 1)) :=
    Nat.lcm_pos (by norm_num) (Nat.pos_of_ne_zero hL)
  have hfm : ∀ t ∈ T, t * (t - 1) ∣ Nat.lcm 9 (T.lcm fun t => t * (t - 1)) := fun t ht =>
    dvd_trans (Finset.dvd_lcm (f := fun t => t * (t - 1)) ht) (Nat.dvd_lcm_right _ _)
  have h9m : 9 ∣ Nat.lcm 9 (T.lcm fun t => t * (t - 1)) := Nat.dvd_lcm_left _ _
  show 0 < Nat.lcm 9 (T.lcm fun t => t * (t - 1)) ∧
    ∃ w, w < Nat.lcm 9 (T.lcm fun t => t * (t - 1)) ∧
      ((∀ t ∈ T, Nat.ModEq (t * (t - 1)) (w * ((∏ t ∈ T, t) / t)) 1) ∧
        Nat.ModEq 9 (w * ((∏ t ∈ T, t) / 3)) b) ∧
      (∀ v < Nat.lcm 9 (T.lcm fun t => t * (t - 1)),
        ((∀ t ∈ T, Nat.ModEq (t * (t - 1)) (v * ((∏ t ∈ T, t) / t)) 1) ∧
          Nat.ModEq 9 (v * ((∏ t ∈ T, t) / 3)) b) → v = w) ∧
      z = w + Nat.lcm 9 (T.lcm fun t => t * (t - 1)) * (z / Nat.lcm 9 (T.lcm fun t => t * (t - 1)))
  refine ⟨hm, z % Nat.lcm 9 (T.lcm fun t => t * (t - 1)), Nat.mod_lt _ hm, ⟨?_, ?_⟩, ?_,
    (Nat.mod_add_div _ _).symm⟩
  · intro t ht
    exact (Nat.ModEq.mul_right _ (Nat.mod_mod_of_dvd z (hfm t ht) :
      z % Nat.lcm 9 (T.lcm fun t => t * (t - 1)) ≡ z [MOD t * (t - 1)])).trans (hmodt t ht)
  · exact (Nat.ModEq.mul_right _ (Nat.mod_mod_of_dvd z h9m :
      z % Nat.lcm 9 (T.lcm fun t => t * (t - 1)) ≡ z [MOD 9])).trans h9
  · rintro v hv ⟨hvt, hv9⟩
    have hcopt : ∀ t ∈ T, Nat.Coprime (t * (t - 1)) ((∏ t ∈ T, t) / t) := by
      intro t ht
      have h := (hmodt t ht).gcd_eq
      rw [Nat.gcd_one_left] at h
      exact (Nat.Coprime.coprime_mul_left h).symm
    have hcop9 : Nat.Coprime 9 ((∏ t ∈ T, t) / 3) := by
      have h := (hmodt 3 h3).gcd_eq
      rw [Nat.gcd_one_left] at h
      have h6 : Nat.Coprime ((∏ t ∈ T, t) / 3) 6 := Nat.Coprime.coprime_mul_left h
      have h3' : Nat.Coprime ((∏ t ∈ T, t) / 3) 3 :=
        Nat.Coprime.coprime_dvd_right (by norm_num) h6
      exact (Nat.Coprime.pow_right 2 h3').symm
    have hvz : ∀ t ∈ T, v ≡ z [MOD t * (t - 1)] := fun t ht =>
      Nat.ModEq.cancel_right_of_coprime (hcopt t ht) ((hvt t ht).trans (hmodt t ht).symm)
    have hvz9 : v ≡ z [MOD 9] := Nat.ModEq.cancel_right_of_coprime hcop9 (hv9.trans h9.symm)
    have hdvd : Nat.lcm 9 (T.lcm fun t => t * (t - 1)) ∣ ((z : ℤ) - v).natAbs := by
      apply Nat.lcm_dvd
      · exact Int.natCast_dvd.1 ((Nat.modEq_iff_dvd).1 hvz9)
      · apply Finset.lcm_dvd
        intro t ht
        exact Int.natCast_dvd.1 ((Nat.modEq_iff_dvd).1 (hvz t ht))
    have hvm : v ≡ z [MOD Nat.lcm 9 (T.lcm fun t => t * (t - 1))] :=
      (Nat.modEq_iff_dvd).2 (Int.natCast_dvd.2 hdvd)
    have h := hvm
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt hv] at h
    exact h
