import OMAReductions.R_oeis_a262922_R3_H1_R2

-- Reduction oeis-a262922.R3.H1.R2.H2.R1 of step oeis-a262922.R3.H1.R2.H2
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H1_R2_H2_R1

open OMA.S_oeis_a262922

/-- No tail can consist solely of growth steps: two consecutive growth steps turn
an odd value at an even index `n0` into an even value at `n0 + 2`, contradicting
coprimality with the even modulus `n0 + 4`. -/
private theorem no_all_add {R u N : ℕ}
    (hno : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1) :
    False := by
  let n0 : ℕ := 2 * N
  have hg0 : Nat.gcd (sequence R u n0) (n0 + 2) = 1 := hno n0 (by dsimp [n0]; omega)
  have hg1 : Nat.gcd (sequence R u (n0 + 1)) (n0 + 3) = 1 := hno (n0 + 1) (by dsimp [n0]; omega)
  have hg2 : Nat.gcd (sequence R u (n0 + 2)) (n0 + 4) = 1 := hno (n0 + 2) (by dsimp [n0]; omega)
  have ha0_odd : sequence R u n0 % 2 = 1 := by
    by_contra hpar
    have h2a : 2 ∣ sequence R u n0 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ n0 + 2 := ⟨N + 1, by dsimp [n0]; omega⟩
    have h2g : 2 ∣ Nat.gcd (sequence R u n0) (n0 + 2) := Nat.dvd_gcd h2a h2m
    rw [hg0] at h2g
    omega
  have ha1 : sequence R u (n0 + 1) = sequence R u n0 + (n0 + 2) + R := by
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u n0]
    rw [if_pos hg0]
  have ha2 : sequence R u (n0 + 2) = sequence R u (n0 + 1) + (n0 + 3) + R := by
    have hidx : n0 + 2 = (n0 + 1) + 1 := by omega
    have hmod : (n0 + 1) + 2 = n0 + 3 := by omega
    rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (n0 + 1)]
    rw [hmod, if_pos hg1]
  have h2a2 : 2 ∣ sequence R u (n0 + 2) := Nat.dvd_of_mod_eq_zero (by omega)
  have h2m2 : 2 ∣ n0 + 4 := ⟨N + 2, by dsimp [n0]; omega⟩
  have h2g2 : 2 ∣ Nat.gcd (sequence R u (n0 + 2)) (n0 + 4) := Nat.dvd_gcd h2a2 h2m2
  rw [hg2] at h2g2
  omega

/-- If a period-3 tail has two consecutive false positions `M + 3*k` and `M + 3*k + 1`
(forcing growth steps there), then `R` must be even. -/
private lemma two_false_forces_even_R {R u M : ℕ}
    (hf : ∀ k : ℕ,
      (sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
      (sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1) :
    Even R := by
  let n : ℕ := if M % 2 = 0 then M else M + 3
  have hn_even : n % 2 = 0 := by dsimp [n]; split_ifs <;> omega
  have hgn4 : Nat.gcd (sequence R u (n + 4)) (n + 6) = 1 := by
    dsimp [n]
    split_ifs
    · have h := (hf 1).2
      rwa [show M + 3 * 1 + 1 = M + 4 by omega,
           show M + 3 * 1 + 3 = M + 6 by omega] at h
    · have h := (hf 2).2
      rwa [show M + 3 * 2 + 1 = M + 3 + 4 by omega,
           show M + 3 * 2 + 3 = M + 3 + 6 by omega] at h
  have hgn6 : Nat.gcd (sequence R u (n + 6)) (n + 8) = 1 := by
    dsimp [n]
    split_ifs
    · have h := (hf 2).1
      rwa [show M + 3 * 2 = M + 6 by omega,
           show M + 6 + 2 = M + 8 by omega] at h
    · have h := (hf 3).1
      rwa [show M + 3 * 3 = M + 3 + 6 by omega,
           show M + 3 + 6 + 2 = M + 3 + 8 by omega] at h
  have hodd_of_even_mod : ∀ m : ℕ, m % 2 = 0 →
      Nat.gcd (sequence R u m) (m + 2) = 1 → sequence R u m % 2 = 1 := by
    intro m hm hg
    by_contra hpar
    have h2a : 2 ∣ sequence R u m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ m + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2g : 2 ∣ Nat.gcd (sequence R u m) (m + 2) := Nat.dvd_gcd h2a h2m
    rw [hg] at h2g
    omega
  have ha4_odd : sequence R u (n + 4) % 2 = 1 :=
    hodd_of_even_mod (n + 4) (by omega) hgn4
  have ha6_odd : sequence R u (n + 6) % 2 = 1 :=
    hodd_of_even_mod (n + 6) (by omega) hgn6
  have ha5 : sequence R u (n + 5) = sequence R u (n + 4) + (n + 6) + R := by
    have hidx : n + 5 = (n + 4) + 1 := by omega
    have hmod : (n + 4) + 2 = n + 6 := by omega
    rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (n + 4)]
    rw [hmod, if_pos hgn4]
  by_contra hR_not_even
  have hR_odd : R % 2 = 1 := by
    rw [Nat.even_iff] at hR_not_even
    omega
  have ha5_even : sequence R u (n + 5) % 2 = 0 := by omega
  have hstep5 : sequence R u (n + 6) =
      if Nat.gcd (sequence R u (n + 5)) (n + 7) = 1 then
        sequence R u (n + 5) + (n + 7) + R
      else
        sequence R u (n + 5) / Nat.gcd (sequence R u (n + 5)) (n + 7) := by
    have hidx : n + 6 = (n + 5) + 1 := by omega
    have hmod : (n + 5) + 2 = n + 7 := by omega
    rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (n + 5)]
  by_cases hg5 : Nat.gcd (sequence R u (n + 5)) (n + 7) = 1
  · rw [if_pos hg5] at hstep5
    omega
  · rw [if_neg hg5] at hstep5
    let d := Nat.gcd (sequence R u (n + 5)) (n + 7)
    have hd_odd : d % 2 = 1 := by
      by_contra hpar
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have h2m : 2 ∣ n + 7 := h2d.trans (Nat.gcd_dvd_right _ _)
      obtain ⟨s, hs⟩ := h2m
      omega
    have hmul : d * sequence R u (n + 6) = sequence R u (n + 5) := by
      rw [hstep5]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hprod_odd : (d * sequence R u (n + 6)) % 2 = 1 := by
      rw [Nat.mul_mod, hd_odd, ha6_odd]
    rw [hmul] at hprod_odd
    omega

/-- Period-3 tail with even `R` and pattern `(F, F, T)` starting at `M`. -/
def H1 : Prop :=
  ∀ (R u M : ℕ), 4 ≤ R → Even R → 0 < u →
    ¬ ((∀ n ≥ M,
          ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
              sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
            ((sequence R u n).gcd (n + 2) ≠ 1 ∨
              sequence R u (n + 4) ≤ sequence R u (n + 1))) ∧
      (∀ k : ℕ,
        ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
            sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
          ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1 ∧
            sequence R u (M + 3 * k + 2) < sequence R u (M + 3 * k + 5)) ∧
          ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
            sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))))

/-- Period-3 tail with pattern `(F, T, T)` starting at `M`. -/
def H2 : Prop :=
  ∀ (R u M : ℕ), 4 ≤ R → 0 < u →
    ¬ ((∀ n ≥ M,
          ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
              sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
            ((sequence R u n).gcd (n + 2) ≠ 1 ∨
              sequence R u (n + 4) ≤ sequence R u (n + 1))) ∧
      (∀ k : ℕ,
        ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
            sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
          ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
            sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
          ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
            sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))))

/-- All-true tail at period `T = 3`. -/
def H3 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    ¬ (∀ n ≥ N,
      (sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 4) ≤ sequence R u (n + 1))

/-- Split the period-3 tail across the 8 patterns of `(P N, P (N + 1), P (N + 2))`:
`(F, F, F)` is eliminated by `no_all_add`, and the three two-false patterns force
`Even R` via `two_false_forces_even_R`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R3_H1_R2.H2 := by
  intro h1 h2 h3 R u N hR hu hper
  let P : ℕ → Prop := fun n =>
    (sequence R u n).gcd (n + 2) ≠ 1 ∨ sequence R u (n + 4) ≤ sequence R u (n + 1)
  have hstep : ∀ n ≥ N, P (n + 3) ↔ P n := by
    intro n hn
    dsimp only [P]
    rw [show (n + 3) + 2 = n + 5 by omega,
        show (n + 3) + 4 = n + 7 by omega,
        show (n + 3) + 1 = n + 4 by omega]
    exact hper n hn
  have hshift : ∀ a, N ≤ a → ∀ k, P (a + 3 * k) ↔ P a := by
    intro a ha k
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : a + 3 * (k + 1) = (a + 3 * k) + 3 := by omega
      rw [hidx]
      exact (hstep (a + 3 * k) (by omega)).trans ih
  have hneg_at : ∀ m : ℕ, ¬ P m →
      (sequence R u m).gcd (m + 2) = 1 ∧ sequence R u (m + 1) < sequence R u (m + 4) := by
    intro m hnp
    dsimp only [P] at hnp
    push Not at hnp
    exact hnp
  have hfft : ∀ M ≥ N, (∀ k : ℕ, ¬ P (M + 3 * k) ∧ ¬ P (M + 3 * k + 1) ∧ P (M + 3 * k + 2)) →
      False := by
    intro M hMN hpat
    have hgcd2 : ∀ k : ℕ,
        (sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
        (sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1 := by
      intro k
      obtain ⟨h0, h1p, _⟩ := hpat k
      refine ⟨(hneg_at _ h0).1, ?_⟩
      have h := (hneg_at _ h1p).1
      rwa [show (M + 3 * k + 1) + 2 = M + 3 * k + 3 by omega] at h
    have hReven : Even R := two_false_forces_even_R hgcd2
    apply h1 R u M hR hReven hu
    refine ⟨fun n hn => hper n (by omega), ?_⟩
    intro k
    obtain ⟨h0, h1p, h2p⟩ := hpat k
    refine ⟨hneg_at _ h0, ?_, ?_⟩
    · have h := hneg_at _ h1p
      rwa [show (M + 3 * k + 1) + 2 = M + 3 * k + 3 by omega,
           show (M + 3 * k + 1) + 1 = M + 3 * k + 2 by omega,
           show (M + 3 * k + 1) + 4 = M + 3 * k + 5 by omega] at h
    · dsimp only [P] at h2p
      rwa [show (M + 3 * k + 2) + 2 = M + 3 * k + 4 by omega,
           show (M + 3 * k + 2) + 4 = M + 3 * k + 6 by omega,
           show (M + 3 * k + 2) + 1 = M + 3 * k + 3 by omega] at h2p
  have hftt : ∀ M ≥ N, (∀ k : ℕ, ¬ P (M + 3 * k) ∧ P (M + 3 * k + 1) ∧ P (M + 3 * k + 2)) →
      False := by
    intro M hMN hpat
    apply h2 R u M hR hu
    refine ⟨fun n hn => hper n (by omega), ?_⟩
    intro k
    obtain ⟨h0, h1p, h2p⟩ := hpat k
    refine ⟨hneg_at _ h0, ?_, ?_⟩
    · dsimp only [P] at h1p
      rwa [show (M + 3 * k + 1) + 2 = M + 3 * k + 3 by omega,
           show (M + 3 * k + 1) + 4 = M + 3 * k + 5 by omega,
           show (M + 3 * k + 1) + 1 = M + 3 * k + 2 by omega] at h1p
    · dsimp only [P] at h2p
      rwa [show (M + 3 * k + 2) + 2 = M + 3 * k + 4 by omega,
           show (M + 3 * k + 2) + 4 = M + 3 * k + 6 by omega,
           show (M + 3 * k + 2) + 1 = M + 3 * k + 3 by omega] at h2p
  have h0s : ∀ k : ℕ, P (N + 3 * k) ↔ P N := hshift N le_rfl
  have h1s : ∀ k : ℕ, P (N + 1 + 3 * k) ↔ P (N + 1) := hshift (N + 1) (by omega)
  have h2s : ∀ k : ℕ, P (N + 2 + 3 * k) ↔ P (N + 2) := hshift (N + 2) (by omega)
  by_cases hp0 : P N
  · by_cases hp1 : P (N + 1)
    · by_cases hp2 : P (N + 2)
      · apply h3 R u N hR hu
        intro n hn
        have hrem : (n - N) % 3 = 0 ∨ (n - N) % 3 = 1 ∨ (n - N) % 3 = 2 := by omega
        rcases hrem with hr | hr | hr
        · rw [show n = N + 3 * ((n - N) / 3) by omega]
          exact (h0s _).mpr hp0
        · rw [show n = N + 1 + 3 * ((n - N) / 3) by omega]
          exact (h1s _).mpr hp1
        · rw [show n = N + 2 + 3 * ((n - N) / 3) by omega]
          exact (h2s _).mpr hp2
      · apply hftt (N + 2) (by omega)
        intro k
        refine ⟨?_, ?_, ?_⟩
        · exact fun hp => hp2 ((h2s k).mp hp)
        · rw [show N + 2 + 3 * k + 1 = N + 3 * (k + 1) by omega]
          exact (h0s (k + 1)).mpr hp0
        · rw [show N + 2 + 3 * k + 2 = N + 1 + 3 * (k + 1) by omega]
          exact (h1s (k + 1)).mpr hp1
    · by_cases hp2 : P (N + 2)
      · apply hftt (N + 1) (by omega)
        intro k
        refine ⟨?_, ?_, ?_⟩
        · exact fun hp => hp1 ((h1s k).mp hp)
        · rw [show N + 1 + 3 * k + 1 = N + 2 + 3 * k by omega]
          exact (h2s k).mpr hp2
        · rw [show N + 1 + 3 * k + 2 = N + 3 * (k + 1) by omega]
          exact (h0s (k + 1)).mpr hp0
      · apply hfft (N + 1) (by omega)
        intro k
        refine ⟨?_, ?_, ?_⟩
        · exact fun hp => hp1 ((h1s k).mp hp)
        · rw [show N + 1 + 3 * k + 1 = N + 2 + 3 * k by omega]
          exact fun hp => hp2 ((h2s k).mp hp)
        · rw [show N + 1 + 3 * k + 2 = N + 3 * (k + 1) by omega]
          exact (h0s (k + 1)).mpr hp0
  · by_cases hp1 : P (N + 1)
    · by_cases hp2 : P (N + 2)
      · apply hftt N le_rfl
        intro k
        refine ⟨?_, ?_, ?_⟩
        · exact fun hp => hp0 ((h0s k).mp hp)
        · rw [show N + 3 * k + 1 = N + 1 + 3 * k by omega]
          exact (h1s k).mpr hp1
        · rw [show N + 3 * k + 2 = N + 2 + 3 * k by omega]
          exact (h2s k).mpr hp2
      · apply hfft (N + 2) (by omega)
        intro k
        refine ⟨?_, ?_, ?_⟩
        · exact fun hp => hp2 ((h2s k).mp hp)
        · rw [show N + 2 + 3 * k + 1 = N + 3 * (k + 1) by omega]
          exact fun hp => hp0 ((h0s (k + 1)).mp hp)
        · rw [show N + 2 + 3 * k + 2 = N + 1 + 3 * (k + 1) by omega]
          exact (h1s (k + 1)).mpr hp1
    · by_cases hp2 : P (N + 2)
      · apply hfft N le_rfl
        intro k
        refine ⟨?_, ?_, ?_⟩
        · exact fun hp => hp0 ((h0s k).mp hp)
        · rw [show N + 3 * k + 1 = N + 1 + 3 * k by omega]
          exact fun hp => hp1 ((h1s k).mp hp)
        · rw [show N + 3 * k + 2 = N + 2 + 3 * k by omega]
          exact (h2s k).mpr hp2
      · apply no_all_add (R := R) (u := u) (N := N)
        intro n hn
        have hnp : ¬ P n := by
          have hrem : (n - N) % 3 = 0 ∨ (n - N) % 3 = 1 ∨ (n - N) % 3 = 2 := by omega
          rcases hrem with hr | hr | hr
          · rw [show n = N + 3 * ((n - N) / 3) by omega]
            exact fun hp => hp0 ((h0s _).mp hp)
          · rw [show n = N + 1 + 3 * ((n - N) / 3) by omega]
            exact fun hp => hp1 ((h1s _).mp hp)
          · rw [show n = N + 2 + 3 * ((n - N) / 3) by omega]
            exact fun hp => hp2 ((h2s _).mp hp)
        exact (hneg_at n hnp).1

end OMA.R_oeis_a262922_R3_H1_R2_H2_R1
