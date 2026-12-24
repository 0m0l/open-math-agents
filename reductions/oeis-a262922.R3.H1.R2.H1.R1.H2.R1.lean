import OMAReductions.R_oeis_a262922_R3_H1_R2_H1_R1

-- Reduction oeis-a262922.R3.H1.R2.H1.R1.H2.R1 of step oeis-a262922.R3.H1.R2.H1.R1.H2
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1

open OMA.S_oeis_a262922

private lemma sequence_pos {R u : ℕ} (hu : 0 < u) : ∀ n, 0 < sequence R u n
  | 0 => hu
  | n + 1 => by
    have ih : 0 < sequence R u n := sequence_pos hu n
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
    split_ifs
    · omega
    · exact Nat.div_pos
        (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

/-- In a no-AA tail where all sufficiently large odd moduli add, every even modulus
divides (`gcd ≥ 2`) and `a(2k)` is eventually trapped inside `[2k + 2 + R, 4k + 2R - 2]`. -/
private lemma even_trap {R u N M : ℕ} (hR : 4 ≤ R) (hu : 0 < u) (hNM : N ≤ M)
    (hnoAA : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1))
    (hodd_add : ∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1) :
    ∃ K : ℕ, M + 1 ≤ 2 * K ∧
      (∀ k ≥ K, 2 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) ∧
      (∀ k ≥ K, 2 * k + 2 + R ≤ sequence R u (2 * k) ∧
        sequence R u (2 * k) ≤ 4 * k + 2 * R - 2) := by
  let M0 : ℕ := M / 2 + 1
  have hM0_lb : M + 1 ≤ 2 * M0 := by dsimp [M0]; omega
  have hodd_step : ∀ k ≥ M0 - 1,
      sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
    intro k hk
    have hodd : Odd ((2 * k + 1) + 2) := ⟨k + 1, by omega⟩
    have hg := hodd_add (2 * k + 1) (by dsimp [M0] at hk; omega) hodd
    have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
    rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
    rw [hmod, if_pos hg]
  have hev_ge2 : ∀ k ≥ M0, 2 ≤ (sequence R u (2 * k)).gcd (2 * k + 2) := by
    intro k hk
    have hprev_odd : Odd ((2 * k - 1) + 2) := ⟨k, by omega⟩
    have hprev_add := hodd_add (2 * k - 1) (by omega) hprev_odd
    have hstep := hnoAA (2 * k - 1) (by omega)
    have hle_next : sequence R u (2 * k + 1) ≤ sequence R u (2 * k) := by
      rcases hstep with hne | hle
      · exact absurd hprev_add hne
      · rwa [show (2 * k - 1) + 2 = 2 * k + 1 by omega,
             show (2 * k - 1) + 1 = 2 * k by omega] at hle
    have hne1 : (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 := by
      intro hg1
      have hinc : sequence R u (2 * k + 1) = sequence R u (2 * k) + (2 * k + 2) + R := by
        rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k)]
        rw [if_pos hg1]
      omega
    have hpos : 0 < (sequence R u (2 * k)).gcd (2 * k + 2) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  have hev_lb : ∀ k ≥ M0, 2 * k + 2 + R ≤ sequence R u (2 * k) := by
    intro k hk
    have h := hodd_step (k - 1) (by omega)
    have ha_pos : 1 ≤ sequence R u (2 * (k - 1) + 1) := sequence_pos hu (2 * (k - 1) + 1)
    rw [show 2 * (k - 1) + 2 = 2 * k by omega,
        show 2 * (k - 1) + 3 = 2 * k + 1 by omega] at h
    omega
  have hrec : ∀ k ≥ M0, 2 * sequence R u (2 * k + 2) ≤ sequence R u (2 * k) + 4 * k + 6 + 2 * R := by
    intro k hk
    have hd2 := hev_ge2 k hk
    have hne1 : (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 := by omega
    have hval : sequence R u (2 * k + 1) =
        sequence R u (2 * k) / (sequence R u (2 * k)).gcd (2 * k + 2) := by
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k)]
      rw [if_neg hne1]
    have hmul : (sequence R u (2 * k)).gcd (2 * k + 2) * sequence R u (2 * k + 1) =
        sequence R u (2 * k) := by
      rw [hval]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2mul : 2 * sequence R u (2 * k + 1) ≤ sequence R u (2 * k) := by
      calc 2 * sequence R u (2 * k + 1)
          ≤ (sequence R u (2 * k)).gcd (2 * k + 2) * sequence R u (2 * k + 1) :=
            Nat.mul_le_mul_right _ hd2
        _ = sequence R u (2 * k) := hmul
    have hadd := hodd_step k (by omega)
    omega
  let e : ℕ → ℤ := fun k => (sequence R u (2 * k) : ℤ) - (4 * (k : ℤ) + 2 * (R : ℤ) - 2)
  have he_rec : ∀ k ≥ M0, 2 * e (k + 1) ≤ e k := by
    intro k hk
    have h2 := hrec k hk
    dsimp only [e]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    omega
  have hex_K : ∃ K ≥ M0, sequence R u (2 * K) ≤ 4 * K + 2 * R - 2 := by
    by_contra hnone
    push Not at hnone
    have hpos : ∀ t : ℕ, 1 ≤ e (M0 + t) := by
      intro t
      have := hnone (M0 + t) (by omega)
      dsimp only [e]
      omega
    have hdec : ∀ t : ℕ, e (M0 + (t + 1)) < e (M0 + t) := by
      intro t
      have hp := hpos t
      have hr := he_rec (M0 + t) (by omega)
      rw [show M0 + (t + 1) = (M0 + t) + 1 by omega]
      omega
    have hlin : ∀ t : ℕ, e (M0 + t) + (t : ℤ) ≤ e M0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have := hdec t
        omega
    have h0 : 1 ≤ e M0 := by simpa using hpos 0
    have ht : ((e M0).toNat : ℤ) = e M0 := Int.toNat_of_nonneg (by omega)
    have h1 := hpos (e M0).toNat
    have h2 := hlin (e M0).toNat
    rw [ht] at h2
    omega
  obtain ⟨K, hM0K, hK_ub⟩ := hex_K
  have hev_ub : ∀ k ≥ K, sequence R u (2 * k) ≤ 4 * k + 2 * R - 2 := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero => simpa using hK_ub
    | succ t ih =>
      have hprev := ih (by omega)
      have h2 := hrec (K + t) (by omega)
      rw [show 2 * (K + (t + 1)) = 2 * (K + t) + 2 by omega]
      omega
  exact ⟨K, by omega, fun k hk => hev_ge2 k (by omega),
    fun k hk => ⟨hev_lb k (by omega), hev_ub k hk⟩⟩

/-- Trapped branch where even moduli hit `gcd ≥ 4` infinitely often. -/
def H1 : Prop :=
  ∀ (R u N M K : ℕ), 4 ≤ R → 0 < u → N ≤ M → M + 1 ≤ 2 * K →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1) →
    (∀ k ≥ K, 2 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    (∀ k ≥ K, 2 * k + 2 + R ≤ sequence R u (2 * k) ∧
      sequence R u (2 * k) ≤ 4 * k + 2 * R - 2) →
    (∀ M' ≥ K, ∃ k ≥ M', 4 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    False

/-- Trapped branch where all sufficiently large even moduli satisfy `gcd ∈ {2, 3}` and
hit `gcd = 3` infinitely often. -/
def H2 : Prop :=
  ∀ (R u N M K : ℕ), 4 ≤ R → 0 < u → N ≤ M → M + 1 ≤ 2 * K →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1) →
    (∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) = 2 ∨
      (sequence R u (2 * k)).gcd (2 * k + 2) = 3) →
    (∀ k ≥ K, 2 * k + 2 + R ≤ sequence R u (2 * k) ∧
      sequence R u (2 * k) ≤ 4 * k + 2 * R - 2) →
    (∀ M' ≥ K, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 3) →
    False

/-- Establish the sharp linear trap `2k + 2 + R ≤ a(2k) ≤ 4k + 2R - 2` via `even_trap`,
then split on whether even moduli hit `gcd ≥ 4` i.o. or stay in `{2, 3}` hitting `3` i.o. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 R u N M hR hu hNM hnoAA hodd_add heven_io
  obtain ⟨K, hMK, hge2, htrap⟩ := even_trap hR hu hNM hnoAA hodd_add
  by_cases hge4 : ∀ M' ≥ K, ∃ k ≥ M', 4 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)
  · exact h1 R u N M K hR hu hNM hMK hnoAA hodd_add hge2 htrap hge4
  · push Not at hge4
    obtain ⟨K', hKK', hK'⟩ := hge4
    have h23 : ∀ k ≥ K', (sequence R u (2 * k)).gcd (2 * k + 2) = 2 ∨
        (sequence R u (2 * k)).gcd (2 * k + 2) = 3 := by
      intro k hk
      have hlo := hge2 k (by omega)
      have hhi := hK' k hk
      omega
    have h3_io : ∀ M' ≥ K', ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 3 := by
      intro M' hM'
      obtain ⟨n, hn, hev, h3⟩ := heven_io (2 * M') (by omega)
      obtain ⟨t, ht⟩ := hev
      let k : ℕ := t - 1
      have hn_eq : n = 2 * k := by dsimp [k]; omega
      have hk_ge : M' ≤ k := by dsimp [k]; omega
      rw [hn_eq] at h3
      have hhi := hK' k (by omega)
      exact ⟨k, hk_ge, by omega⟩
    exact h2 R u N M K' hR hu hNM (by omega) hnoAA hodd_add h23
      (fun k hk => htrap k (by omega)) h3_io

end OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1
