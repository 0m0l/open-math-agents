import OMAReductions.R_oeis_a262922_R3_H1_R2_H1_R1

-- Reduction oeis-a262922.R3.H1.R2.H1.R1.H1.R1 of step oeis-a262922.R3.H1.R2.H1.R1.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1

open OMA.S_oeis_a262922

/-- In a no-AA tail, all sufficiently large even moduli cannot be coprime: each even add
forces the following odd modulus to divide by some `d ≥ 3`, trapping `2 * a(2k) ≤ 2k + 2 + R`
and yielding `p < a(2k+1) < 2p` with `p ∣ a(2k+1)` for a large prime `p = 2k + 3`. -/
private theorem no_noAA_all_even_add {R u N M : ℕ} (hR : 4 ≤ R) (hNM : N ≤ 2 * M)
    (hnoAA : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1))
    (heven : ∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) = 1) :
    False := by
  have hadd_eq : ∀ k ≥ M,
      sequence R u (2 * k + 1) = sequence R u (2 * k) + (2 * k + 2) + R := by
    intro k hk
    have hg := heven k hk
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k)]
    rw [if_pos hg]
  have hmid_div : ∀ k ≥ M,
      3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3) ∧
      (sequence R u (2 * k + 1)).gcd (2 * k + 3) ∣ 2 * k + 3 ∧
      (sequence R u (2 * k + 1)).gcd (2 * k + 3) * sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) := by
    intro k hk
    have hg0 := heven k hk
    have hstep := hnoAA (2 * k) (by omega)
    have hle_next : sequence R u (2 * k + 2) ≤ sequence R u (2 * k + 1) := by
      rcases hstep with hne | hle
      · exact absurd hg0 hne
      · exact hle
    have hne1 : (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1 := by
      intro hg1
      have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
      have hinc : sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
        rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
        rw [hmod, if_pos hg1]
      omega
    have hpos : 0 < (sequence R u (2 * k + 1)).gcd (2 * k + 3) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    have hne2 : (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 2 := by
      intro h2eq
      have h2d : 2 ∣ 2 * k + 3 := by have h := Nat.gcd_dvd_right (sequence R u (2 * k + 1)) (2 * k + 3); rwa [h2eq] at h
      obtain ⟨s, hs⟩ := h2d
      omega
    have hval : sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) / (sequence R u (2 * k + 1)).gcd (2 * k + 3) := by
      have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
      rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
      rw [hmod, if_neg hne1]
    refine ⟨by omega, Nat.gcd_dvd_right _ _, ?_⟩
    rw [hval]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h3le : ∀ k ≥ M, 3 * sequence R u (2 * k + 2) ≤ sequence R u (2 * k) + (2 * k + 2) + R := by
    intro k hk
    obtain ⟨hd3, _, hmul⟩ := hmid_div k hk
    have hadd := hadd_eq k hk
    calc 3 * sequence R u (2 * k + 2)
        ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3) * sequence R u (2 * k + 2) :=
          Nat.mul_le_mul_right _ hd3
      _ = sequence R u (2 * k + 1) := hmul
      _ = sequence R u (2 * k) + (2 * k + 2) + R := hadd
  have hex_K : ∃ K ≥ M, 2 * sequence R u (2 * K) ≤ 2 * K + 2 + R := by
    by_contra hnone
    push Not at hnone
    have hdec : ∀ t : ℕ, sequence R u (2 * (M + (t + 1))) < sequence R u (2 * (M + t)) := by
      intro t
      have hgt := hnone (M + t) (by omega)
      have h3 := h3le (M + t) (by omega)
      rw [show 2 * (M + (t + 1)) = 2 * (M + t) + 2 by omega]
      omega
    have hlin : ∀ t : ℕ, sequence R u (2 * (M + t)) + t ≤ sequence R u (2 * M) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h := hdec t
        omega
    have hbad := hlin (sequence R u (2 * M) + 1)
    omega
  obtain ⟨K, hMK, hK_bd⟩ := hex_K
  have htrap : ∀ k ≥ K, 2 * sequence R u (2 * k) ≤ 2 * k + 2 + R := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero => simpa using hK_bd
    | succ t ih =>
      have hprev := ih (by omega)
      have h3 := h3le (K + t) (by omega)
      rw [show 2 * (K + (t + 1)) = 2 * (K + t) + 2 by omega]
      omega
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (2 * K + 3) (4 * R + 3))
  have hp_ge_K : 2 * K + 3 ≤ p := (le_max_left _ _).trans hp_ge
  have hp_ge_R : 4 * R + 3 ≤ p := (le_max_right _ _).trans hp_ge
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let k : ℕ := (p - 3) / 2
  have hk_eq : 2 * k + 3 = p := by dsimp [k]; omega
  have hk_ge_K : K ≤ k := by dsimp [k]; omega
  obtain ⟨hd3, hd_dvd, hmul⟩ := hmid_div k (by omega)
  rw [hk_eq] at hd3 hd_dvd hmul
  have hd_eq_p : (sequence R u (2 * k + 1)).gcd p = p := by
    rcases hp.eq_one_or_self_of_dvd _ hd_dvd with h1 | hs
    · omega
    · exact hs
  rw [hd_eq_p] at hmul
  have hbd_k := htrap k hk_ge_K
  have ha1_eq := hadd_eq k (by omega)
  have hp_lt : p < sequence R u (2 * k + 1) := by omega
  have ha1_lt_2p : sequence R u (2 * k + 1) < 2 * p := by omega
  have hq_cases : sequence R u (2 * k + 2) ≤ 1 ∨ 2 ≤ sequence R u (2 * k + 2) := by omega
  rcases hq_cases with hle1 | hge2
  · have : p * sequence R u (2 * k + 2) ≤ p * 1 := Nat.mul_le_mul_left p hle1
    omega
  · have : p * 2 ≤ p * sequence R u (2 * k + 2) := Nat.mul_le_mul_left p hge2
    omega

/-- In a no-AA tail with odd `gcd ≥ 3` i.o., even moduli also hit `gcd ≥ 3` i.o. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ M ≥ N, ∃ n ≥ M, Odd (n + 2) ∧ 3 ≤ (sequence R u n).gcd (n + 2)) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    False

/-- In a no-AA tail with odd `gcd ≥ 3` i.o., all sufficiently large even moduli satisfy
`gcd ≤ 2` and hit `gcd = 2` infinitely often. -/
def H2 : Prop :=
  ∀ (R u N M : ℕ), 4 ≤ R → 0 < u → N ≤ 2 * M →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ M' ≥ N, ∃ n ≥ M', Odd (n + 2) ∧ 3 ≤ (sequence R u n).gcd (n + 2)) →
    (∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≤ 2) →
    (∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 2) →
    False

/-- Split on whether even moduli hit `gcd ≥ 3` i.o.; if bounded by `2`, they must still
hit `gcd = 2` i.o. because the all-even-add branch is closed by `no_noAA_all_even_add`. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 R u N hR hu hnoAA hodd_io
  by_cases hev3 : ∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)
  · exact h1 R u N hR hu hnoAA hodd_io hev3
  · push Not at hev3
    obtain ⟨M, hNM, hM⟩ := hev3
    have hle2 : ∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≤ 2 := fun k hk => by
      have := hM k hk; omega
    have hev2_io : ∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 2 := by
      by_contra hnone
      push Not at hnone
      obtain ⟨M', hMM', hM'⟩ := hnone
      have hall1 : ∀ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 1 := by
        intro k hk
        have hpos : 0 < (sequence R u (2 * k)).gcd (2 * k + 2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have hle := hle2 k (by omega)
        have hne2 := hM' k hk
        omega
      exact no_noAA_all_even_add hR (by omega) hnoAA hall1
    exact h2 R u N M hR hu (by omega) hnoAA hodd_io hle2 hev2_io

end OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1
