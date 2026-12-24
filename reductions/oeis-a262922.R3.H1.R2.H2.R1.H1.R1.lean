import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1

-- Reduction oeis-a262922.R3.H1.R2.H2.R1.H1.R1 of step oeis-a262922.R3.H1.R2.H2.R1.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H1_R1

open OMA.S_oeis_a262922

private lemma odd_of_even_mod_coprime {R u m : ℕ} (hm : m % 2 = 0)
    (hg : (sequence R u m).gcd (m + 2) = 1) : sequence R u m % 2 = 1 := by
  by_contra hpar
  have h2a : 2 ∣ sequence R u m := Nat.dvd_of_mod_eq_zero (by omega)
  have h2m : 2 ∣ m + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2g : 2 ∣ (sequence R u m).gcd (m + 2) := Nat.dvd_gcd h2a h2m
  rw [hg] at h2g
  omega

private lemma add_step {R u m : ℕ} (hg : (sequence R u m).gcd (m + 2) = 1) :
    sequence R u (m + 1) = sequence R u m + (m + 2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u m]
  rw [if_pos hg]

private lemma div_step {R u m : ℕ} (hg : (sequence R u m).gcd (m + 2) ≠ 1) :
    (sequence R u m).gcd (m + 2) * sequence R u (m + 1) = sequence R u m := by
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u m]
  rw [if_neg hg]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private lemma block6_step {R u m : ℕ} (hR_even : Even R) (hm_even : m % 2 = 0)
    (h0 : (sequence R u m).gcd (m + 2) = 1)
    (h1 : (sequence R u (m + 1)).gcd (m + 3) = 1)
    (h3 : (sequence R u (m + 3)).gcd (m + 5) = 1)
    (h4 : (sequence R u (m + 4)).gcd (m + 6) = 1)
    (h6 : (sequence R u (m + 6)).gcd (m + 8) = 1) :
    2 ∣ (sequence R u (m + 2)).gcd (m + 4) ∧
    3 ≤ (sequence R u (m + 5)).gcd (m + 7) ∧
    (sequence R u (m + 5)).gcd (m + 7) % 2 = 1 ∧
    (sequence R u (m + 5)).gcd (m + 7) * sequence R u (m + 6) = sequence R u (m + 5) ∧
    sequence R u (m + 2) = sequence R u m + 2 * m + 5 + 2 * R ∧
    (sequence R u (m + 2)).gcd (m + 4) * sequence R u (m + 3) = sequence R u (m + 2) ∧
    sequence R u (m + 5) = sequence R u (m + 3) + 2 * m + 11 + 2 * R := by
  have hRe : R % 2 = 0 := Nat.even_iff.mp hR_even
  have ha0_odd : sequence R u m % 2 = 1 := odd_of_even_mod_coprime hm_even h0
  have ha2 : sequence R u (m + 2) = sequence R u m + 2 * m + 5 + 2 * R := by
    have ha1 : sequence R u (m + 1) = sequence R u m + (m + 2) + R := add_step h0
    have hstep := add_step (R := R) (u := u) (m := m + 1) (by
      rwa [show (m + 1) + 2 = m + 3 by omega])
    rw [show (m + 1) + 1 = m + 2 by omega, show (m + 1) + 2 = m + 3 by omega] at hstep
    omega
  have h2_d2 : 2 ∣ (sequence R u (m + 2)).gcd (m + 4) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have hne1_d2 : (sequence R u (m + 2)).gcd (m + 4) ≠ 1 := by
    intro h
    rw [h] at h2_d2
    omega
  have hmul2 : (sequence R u (m + 2)).gcd (m + 4) * sequence R u (m + 3) = sequence R u (m + 2) := by
    have h := div_step (R := R) (u := u) (m := m + 2) (by
      rwa [show (m + 2) + 2 = m + 4 by omega])
    rwa [show (m + 2) + 1 = m + 3 by omega, show (m + 2) + 2 = m + 4 by omega] at h
  have ha4_odd : sequence R u (m + 4) % 2 = 1 := by
    refine odd_of_even_mod_coprime (m := m + 4) (by omega) ?_
    rwa [show (m + 4) + 2 = m + 6 by omega]
  have ha6_odd : sequence R u (m + 6) % 2 = 1 := by
    refine odd_of_even_mod_coprime (m := m + 6) (by omega) ?_
    rwa [show (m + 6) + 2 = m + 8 by omega]
  have ha4 : sequence R u (m + 4) = sequence R u (m + 3) + (m + 5) + R := by
    have h := add_step (R := R) (u := u) (m := m + 3) (by
      rwa [show (m + 3) + 2 = m + 5 by omega])
    rwa [show (m + 3) + 1 = m + 4 by omega, show (m + 3) + 2 = m + 5 by omega] at h
  have ha5 : sequence R u (m + 5) = sequence R u (m + 3) + 2 * m + 11 + 2 * R := by
    have h := add_step (R := R) (u := u) (m := m + 4) (by
      rwa [show (m + 4) + 2 = m + 6 by omega])
    rw [show (m + 4) + 1 = m + 5 by omega, show (m + 4) + 2 = m + 6 by omega] at h
    omega
  have ha5_odd : sequence R u (m + 5) % 2 = 1 := by omega
  have hne1_d5 : (sequence R u (m + 5)).gcd (m + 7) ≠ 1 := by
    intro hg
    have h := add_step (R := R) (u := u) (m := m + 5) (by
      rwa [show (m + 5) + 2 = m + 7 by omega])
    rw [show (m + 5) + 1 = m + 6 by omega, show (m + 5) + 2 = m + 7 by omega] at h
    omega
  have hd5_pos : 0 < (sequence R u (m + 5)).gcd (m + 7) :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  have hd5_odd : (sequence R u (m + 5)).gcd (m + 7) % 2 = 1 := by
    by_contra hpar
    have h2d : 2 ∣ (sequence R u (m + 5)).gcd (m + 7) := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ m + 7 := h2d.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨s, hs⟩ := h2m
    omega
  have hd5_ge3 : 3 ≤ (sequence R u (m + 5)).gcd (m + 7) := by omega
  have hmul5 : (sequence R u (m + 5)).gcd (m + 7) * sequence R u (m + 6) = sequence R u (m + 5) := by
    have h := div_step (R := R) (u := u) (m := m + 5) (by
      rwa [show (m + 5) + 2 = m + 7 by omega])
    rwa [show (m + 5) + 1 = m + 6 by omega, show (m + 5) + 2 = m + 7 by omega] at h
  exact ⟨h2_d2, hd5_ge3, hd5_odd, hmul5, ha2, hmul2, ha5⟩

private lemma block6_div4 {R u m : ℕ} (hR_even : Even R) (hm_mod4 : m % 4 = 0)
    (h0 : (sequence R u m).gcd (m + 2) = 1)
    (h1 : (sequence R u (m + 1)).gcd (m + 3) = 1)
    (h3 : (sequence R u (m + 3)).gcd (m + 5) = 1)
    (h4 : (sequence R u (m + 4)).gcd (m + 6) = 1)
    (h6 : (sequence R u (m + 6)).gcd (m + 8) = 1) :
    4 ∣ (sequence R u (m + 2)).gcd (m + 4) ∧
    3 ≤ (sequence R u (m + 5)).gcd (m + 7) ∧
    (sequence R u (m + 5)).gcd (m + 7) % 2 = 1 ∧
    (sequence R u (m + 5)).gcd (m + 7) * sequence R u (m + 6) = sequence R u (m + 5) ∧
    4 * sequence R u (m + 3) ≤ sequence R u m + 2 * m + 5 + 2 * R ∧
    sequence R u (m + 5) = sequence R u (m + 3) + 2 * m + 11 + 2 * R ∧
    12 * sequence R u (m + 6) ≤ sequence R u m + 10 * m + 49 + 10 * R := by
  have hb := block6_step hR_even (by omega) h0 h1 h3 h4 h6
  obtain ⟨h2_d2, hd5_ge3, hd5_odd, hmul5, ha2, hmul2, ha5⟩ := hb
  have hRe : R % 2 = 0 := Nat.even_iff.mp hR_even
  have ha4_odd : sequence R u (m + 4) % 2 = 1 := by
    refine odd_of_even_mod_coprime (m := m + 4) (by omega) ?_
    rwa [show (m + 4) + 2 = m + 6 by omega]
  have ha4 : sequence R u (m + 4) = sequence R u (m + 3) + (m + 5) + R := by
    have h := add_step (R := R) (u := u) (m := m + 3) (by
      rwa [show (m + 3) + 2 = m + 5 by omega])
    rwa [show (m + 3) + 1 = m + 4 by omega, show (m + 3) + 2 = m + 5 by omega] at h
  have h4_d2 : 4 ∣ (sequence R u (m + 2)).gcd (m + 4) := by
    by_contra hnot4
    have ha2_not4 : ¬ 4 ∣ sequence R u (m + 2) := by
      intro h4a
      exact hnot4 (Nat.dvd_gcd h4a (Nat.dvd_of_mod_eq_zero (by omega)))
    have ha3_odd : sequence R u (m + 3) % 2 = 1 := by
      by_contra hpar
      have h2a3 : 2 ∣ sequence R u (m + 3) := Nat.dvd_of_mod_eq_zero (by omega)
      have h4p : 4 ∣ (sequence R u (m + 2)).gcd (m + 4) * sequence R u (m + 3) := by
        obtain ⟨s, hs⟩ := h2_d2
        obtain ⟨t, ht⟩ := h2a3
        refine ⟨s * t, ?_⟩
        rw [hs, ht]; ring
      rw [hmul2] at h4p
      exact ha2_not4 h4p
    omega
  have hd2_ge4 : 4 ≤ (sequence R u (m + 2)).gcd (m + 4) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) h4_d2
  have hle3 : 4 * sequence R u (m + 3) ≤ sequence R u m + 2 * m + 5 + 2 * R := by
    calc 4 * sequence R u (m + 3)
        ≤ (sequence R u (m + 2)).gcd (m + 4) * sequence R u (m + 3) := Nat.mul_le_mul_right _ hd2_ge4
      _ = sequence R u (m + 2) := hmul2
      _ = sequence R u m + 2 * m + 5 + 2 * R := ha2
  have hle6 : 12 * sequence R u (m + 6) ≤ sequence R u m + 10 * m + 49 + 10 * R := by
    have h1 : 3 * sequence R u (m + 6) ≤ sequence R u (m + 5) := by
      calc 3 * sequence R u (m + 6)
          ≤ (sequence R u (m + 5)).gcd (m + 7) * sequence R u (m + 6) := Nat.mul_le_mul_right _ hd5_ge3
        _ = sequence R u (m + 5) := hmul5
    omega
  exact ⟨h4_d2, hd5_ge3, hd5_odd, hmul5, hle3, ha5, hle6⟩

private lemma block12_bound {R u M q j : ℕ} (hR_even : Even R) (hn0_mod4 : (M + 3 * q) % 4 = 0)
    (hpat : ∀ k : ℕ,
      (sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
      (sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1) :
    let m := M + 3 * q + 12 * j
    4 ∣ (sequence R u (m + 2)).gcd (m + 4) ∧
    3 ≤ (sequence R u (m + 5)).gcd (m + 7) ∧
    (sequence R u (m + 5)).gcd (m + 7) % 2 = 1 ∧
    (sequence R u (m + 5)).gcd (m + 7) * sequence R u (m + 6) = sequence R u (m + 5) ∧
    4 * sequence R u (m + 3) ≤ sequence R u m + 2 * m + 5 + 2 * R ∧
    sequence R u (m + 5) = sequence R u (m + 3) + 2 * m + 11 + 2 * R ∧
    72 * sequence R u (m + 12) ≤ sequence R u m + 82 * m + 805 + 82 * R := by
  intro m
  have hgcd0 : ∀ t : ℕ, (sequence R u (m + 3 * t)).gcd (m + 3 * t + 2) = 1 := by
    intro t
    have h := (hpat (q + 4 * j + t)).1
    rwa [show M + 3 * (q + 4 * j + t) = m + 3 * t by dsimp [m]; omega] at h
  have hgcd1 : ∀ t : ℕ, (sequence R u (m + 3 * t + 1)).gcd (m + 3 * t + 3) = 1 := by
    intro t
    have h := (hpat (q + 4 * j + t)).2
    rwa [show M + 3 * (q + 4 * j + t) + 1 = m + 3 * t + 1 by dsimp [m]; omega,
         show M + 3 * (q + 4 * j + t) + 3 = m + 3 * t + 3 by dsimp [m]; omega] at h
  have b1 := block6_div4 (R := R) (u := u) (m := m) hR_even (by dsimp [m]; omega)
    (by simpa using hgcd0 0)
    (by simpa using hgcd1 0)
    (by have h := hgcd0 1; rwa [show m + 3 * 1 = m + 3 by omega, show m + 3 + 2 = m + 5 by omega] at h)
    (by have h := hgcd1 1; rwa [show m + 3 * 1 + 1 = m + 4 by omega, show m + 3 * 1 + 3 = m + 6 by omega] at h)
    (by have h := hgcd0 2; rwa [show m + 3 * 2 = m + 6 by omega, show m + 6 + 2 = m + 8 by omega] at h)
  have b2 := block6_step (R := R) (u := u) (m := m + 6) hR_even (by dsimp [m]; omega)
    (by have h := hgcd0 2; rwa [show m + 3 * 2 = m + 6 by omega, show m + 6 + 2 = m + 8 by omega] at h)
    (by have h := hgcd1 2; rwa [show m + 3 * 2 + 1 = (m + 6) + 1 by omega, show m + 3 * 2 + 3 = (m + 6) + 3 by omega] at h)
    (by have h := hgcd0 3; rwa [show m + 3 * 3 = (m + 6) + 3 by omega, show m + 3 * 3 + 2 = (m + 6) + 5 by omega] at h)
    (by have h := hgcd1 3; rwa [show m + 3 * 3 + 1 = (m + 6) + 4 by omega, show m + 3 * 3 + 3 = (m + 6) + 6 by omega] at h)
    (by have h := hgcd0 4; rwa [show m + 3 * 4 = (m + 6) + 6 by omega, show m + 3 * 4 + 2 = (m + 6) + 8 by omega] at h)
  obtain ⟨h4_d2, hd5_ge3, hd5_odd, hmul5, hle3, ha5, hle6⟩ := b1
  obtain ⟨h2_d8, hd11_ge3, _, hmul11, ha8, hmul8, ha11⟩ := b2
  rw [show m + 6 + 2 = m + 8 by omega] at h2_d8 ha8 hmul8
  rw [show m + 6 + 4 = m + 10 by omega] at h2_d8 hmul8
  rw [show m + 6 + 3 = m + 9 by omega] at hmul8 ha11
  rw [show m + 6 + 5 = m + 11 by omega] at hd11_ge3 hmul11 ha11
  rw [show m + 6 + 6 = m + 12 by omega] at hmul11
  rw [show m + 6 + 7 = m + 13 by omega] at hd11_ge3 hmul11
  have hd8_ge2 : 2 ≤ (sequence R u (m + 8)).gcd (m + 10) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) h2_d8
  have hle9 : 2 * sequence R u (m + 9) ≤ sequence R u (m + 6) + 2 * m + 17 + 2 * R := by
    calc 2 * sequence R u (m + 9)
        ≤ (sequence R u (m + 8)).gcd (m + 10) * sequence R u (m + 9) := Nat.mul_le_mul_right _ hd8_ge2
      _ = sequence R u (m + 8) := hmul8
      _ = sequence R u (m + 6) + 2 * (m + 6) + 5 + 2 * R := ha8
      _ = sequence R u (m + 6) + 2 * m + 17 + 2 * R := by omega
  have hle12 : 3 * sequence R u (m + 12) ≤ sequence R u (m + 9) + 2 * m + 23 + 2 * R := by
    calc 3 * sequence R u (m + 12)
        ≤ (sequence R u (m + 11)).gcd (m + 13) * sequence R u (m + 12) := Nat.mul_le_mul_right _ hd11_ge3
      _ = sequence R u (m + 11) := hmul11
      _ = sequence R u (m + 9) + 2 * (m + 6) + 11 + 2 * R := ha11
      _ = sequence R u (m + 9) + 2 * m + 23 + 2 * R := by omega
  have h72 : 72 * sequence R u (m + 12) ≤ sequence R u m + 82 * m + 805 + 82 * R := by linarith
  exact ⟨h4_d2, hd5_ge3, hd5_odd, hmul5, hle3, ha5, h72⟩

private lemma exists_trap {R u M q : ℕ} (hR_even : Even R) (hn0_mod4 : (M + 3 * q) % 4 = 0)
    (hpat : ∀ k : ℕ,
      (sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
      (sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1) :
    ∃ J : ℕ, ∀ j ≥ J,
      5 * sequence R u (M + 3 * q + 12 * j) ≤ 6 * (M + 3 * q + 12 * j) + 6 * R + 100 := by
  let n : ℕ → ℕ := fun j => M + 3 * q + 12 * j
  have hstep : ∀ j : ℕ,
      72 * sequence R u (n (j + 1)) ≤ sequence R u (n j) + 82 * n j + 805 + 82 * R := by
    intro j
    have h := (block12_bound (R := R) (u := u) (M := M) (q := q) (j := j) hR_even hn0_mod4 hpat).2.2.2.2.2.2
    rwa [show n (j + 1) = n j + 12 by dsimp [n]; omega]
  have hJ0 : ∃ J : ℕ, 5 * sequence R u (n J) ≤ 6 * n J + 6 * R + 100 := by
    by_contra hnone
    push Not at hnone
    have hdec : ∀ j : ℕ, sequence R u (n (j + 1)) < sequence R u (n j) := by
      intro j
      have hgt := hnone j
      have h72 := hstep j
      linarith
    have hlin : ∀ j : ℕ, sequence R u (n j) + j ≤ sequence R u (n 0) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h := hdec j
        omega
    have hbad := hlin (sequence R u (n 0) + 1)
    omega
  obtain ⟨J, hJ⟩ := hJ0
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction t with
  | zero => simpa using hJ
  | succ t ih =>
    have hprev : 5 * sequence R u (n (J + t)) ≤ 6 * n (J + t) + 6 * R + 100 := ih (by omega)
    change 5 * sequence R u (n (J + (t + 1))) ≤ 6 * n (J + (t + 1)) + 6 * R + 100
    rw [show J + (t + 1) = J + t + 1 by omega]
    have h72 := hstep (J + t)
    have hn_eq : n (J + t + 1) = n (J + t) + 12 := by dsimp [n]; omega
    rw [hn_eq] at h72 ⊢
    linarith

private theorem no_mod3_ne2 {R u M q J : ℕ} (hR : 4 ≤ R) (hR_even : Even R)
    (hM_ne2 : M % 3 ≠ 2) (hn0_mod4 : (M + 3 * q) % 4 = 0)
    (hpat : ∀ k : ℕ,
      (sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
      (sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1)
    (htrap : ∀ j ≥ J,
      5 * sequence R u (M + 3 * q + 12 * j) ≤ 6 * (M + 3 * q + 12 * j) + 6 * R + 100) :
    False := by
  let n0 : ℕ := M + 3 * q
  let aRem : ℕ := if M % 3 = 0 then 7 else 11
  have hcop : aRem.Coprime 12 := by
    dsimp [aRem]
    split_ifs <;> decide
  have hn0_rem : (n0 + 7) % 12 = aRem := by
    dsimp [n0, aRem]
    split_ifs <;> omega
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (n0 + 12 * J + 7) (14 * R + 100))
      (by norm_num : (12 : ℕ) ≠ 0) hcop
  have hp_rem : p % 12 = aRem := by
    have : p % 12 = aRem % 12 := hp_mod
    have ha_lt : aRem < 12 := by dsimp [aRem]; split_ifs <;> omega
    rwa [Nat.mod_eq_of_lt ha_lt] at this
  have hp_lb1 : n0 + 12 * J + 7 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_lb2 : 14 * R + 100 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  let j : ℕ := (p - (n0 + 7)) / 12
  have hj_ge : J ≤ j := by dsimp [j]; omega
  have hp_eq : n0 + 12 * j + 7 = p := by dsimp [j]; omega
  let m : ℕ := n0 + 12 * j
  have hb := block12_bound (R := R) (u := u) (M := M) (q := q) (j := j) hR_even hn0_mod4 hpat
  obtain ⟨_, hd5_ge3, _, hmul5, hle3, ha5, _⟩ := hb
  have hm_eq : M + 3 * q + 12 * j = m := rfl
  rw [hm_eq] at hd5_ge3 hmul5 hle3 ha5
  have htr : 5 * sequence R u m ≤ 6 * m + 6 * R + 100 := htrap j hj_ge
  have hm_p : m + 7 = p := hp_eq
  have hdvd_p : (sequence R u (m + 5)).gcd p ∣ p := Nat.gcd_dvd_right _ _
  have hd_ge3 : 3 ≤ (sequence R u (m + 5)).gcd p := by rwa [← hm_p]
  have hd_eq_p : (sequence R u (m + 5)).gcd p = p := by
    rcases hp_prime.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp
    · omega
    · exact hp
  have hmul_p : p * sequence R u (m + 6) = sequence R u (m + 5) := by
    rw [← hd_eq_p, ← hm_p]
    exact hmul5
  have hgt_2p : 2 * p < sequence R u (m + 5) := by linarith
  have hlt_3p : sequence R u (m + 5) < 3 * p := by linarith
  rw [← hmul_p] at hgt_2p hlt_3p
  have hgt2 : 2 < sequence R u (m + 6) := by
    by_contra h
    have hle : p * sequence R u (m + 6) ≤ p * 2 := Nat.mul_le_mul_left p (by omega)
    omega
  have hlt3 : sequence R u (m + 6) < 3 := by
    by_contra h
    have hge : p * 3 ≤ p * sequence R u (m + 6) := Nat.mul_le_mul_left p (by omega)
    omega
  omega

/-- Remaining `M % 3 = 2` branch of `t3.H1` where the odd divisor at `n0 + 12*j + 5`
is eventually constant equal to `3`. -/
def H1 : Prop :=
  ∀ (R u M q J : ℕ), 4 ≤ R → Even R → 0 < u → M % 3 = 2 → (M + 3 * q) % 4 = 0 →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1 ∧
          sequence R u (M + 3 * k + 2) < sequence R u (M + 3 * k + 5)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ j ≥ J,
      5 * sequence R u (M + 3 * q + 12 * j) ≤ 6 * (M + 3 * q + 12 * j) + 6 * R + 100) →
    (∀ j ≥ J, 4 ∣ (sequence R u (M + 3 * q + 12 * j + 2)).gcd (M + 3 * q + 12 * j + 4)) →
    (∀ j ≥ J, (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7) = 3) →
    False

/-- Remaining `M % 3 = 2` branch of `t3.H1` where the odd divisor at `n0 + 12*j + 5`
is at least `5` infinitely often. -/
def H2 : Prop :=
  ∀ (R u M q J : ℕ), 4 ≤ R → Even R → 0 < u → M % 3 = 2 → (M + 3 * q) % 4 = 0 →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1 ∧
          sequence R u (M + 3 * k + 2) < sequence R u (M + 3 * k + 5)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ j ≥ J,
      5 * sequence R u (M + 3 * q + 12 * j) ≤ 6 * (M + 3 * q + 12 * j) + 6 * R + 100) →
    (∀ j ≥ J, 4 ∣ (sequence R u (M + 3 * q + 12 * j + 2)).gcd (M + 3 * q + 12 * j + 4)) →
    (∀ j ≥ J, 3 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7)) →
    (∀ K ≥ J, ∃ j ≥ K,
      5 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7)) →
    False

/-- Choose `q ∈ {0, 1, 2, 3}` with `(M + 3 * q) % 4 = 0`, establish the linear trap
`5 * a(n_j) ≤ 6 * n_j + 6 * R + 100`, rule out `M % 3 ∈ {0, 1}` via Dirichlet's theorem
on primes modulo `12`, and split `M % 3 = 2` on whether the odd divisor hits `≥ 5` i.o. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H2_R1.H1 := by
  intro h1 h2 R u M hR hR_even hu htail
  obtain ⟨hper, hpat⟩ := htail
  have hgcd : ∀ k : ℕ,
      (sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
      (sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1 :=
    fun k => ⟨(hpat k).1.1, (hpat k).2.1.1⟩
  have hq_ex : ∃ q : ℕ, (M + 3 * q) % 4 = 0 := by
    refine ⟨M % 4, by omega⟩
  obtain ⟨q, hq⟩ := hq_ex
  obtain ⟨J, htrap⟩ := exists_trap (R := R) (u := u) (M := M) (q := q) hR_even hq hgcd
  by_cases hM2 : M % 3 = 2
  · have h4_all : ∀ j ≥ J,
        4 ∣ (sequence R u (M + 3 * q + 12 * j + 2)).gcd (M + 3 * q + 12 * j + 4) :=
      fun j _ => (block12_bound (R := R) (u := u) (M := M) (q := q) (j := j) hR_even hq hgcd).1
    have h3_all : ∀ j ≥ J,
        3 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7) :=
      fun j _ => (block12_bound (R := R) (u := u) (M := M) (q := q) (j := j) hR_even hq hgcd).2.1
    by_cases hge5 : ∀ K ≥ J, ∃ j ≥ K,
        5 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7)
    · exact h2 R u M q J hR hR_even hu hM2 hq hper hpat htrap h4_all h3_all hge5
    · push Not at hge5
      obtain ⟨K, hJK, hK⟩ := hge5
      have heq3 : ∀ j ≥ K,
          (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7) = 3 := by
        intro j hj
        have hb := block12_bound (R := R) (u := u) (M := M) (q := q) (j := j) hR_even hq hgcd
        have hge3 := hb.2.1
        have hodd := hb.2.2.1
        have hlt5 := hK j hj
        omega
      exact h1 R u M q K hR hR_even hu hM2 hq hper hpat
        (fun j hj => htrap j (by omega))
        (fun j hj => h4_all j (by omega))
        heq3
  · exact no_mod3_ne2 hR hR_even hM2 hq hgcd htrap

end OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H1_R1
