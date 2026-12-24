import OMAReductions.R_oeis_a262922_R3_H2_R1
import Mathlib

-- Reduction oeis-a262922.R3.H2.R1.H1.R1 of step oeis-a262922.R3.H2.R1.H1
-- Credit: @waleed91919
--
-- Eliminates both mixed 2-periodic patterns of the T = 2 atom word
--   A n := (sequence R u n).gcd (n + 2) ≠ 1 ∨ sequence R u (n + 3) ≤ sequence R u (n + 1)
-- for all R ≥ 4 and u > 0, and establishes infinitely many even and odd divisions
-- in the remaining all-true T = 2 regime.
--
-- For the mixed pattern (one parity all-false, the other all-true), the false parity
-- forces strict growth Y (k+1) > Y k of the inputs at the true parity, which forces
-- every true-parity step to divide by g k ≥ 2 and gives z (k+1) = Y k / g k + R - 1 → ∞.
-- Large odd primes p eliminate odd moduli; large even moduli 2p force g k = 2,
-- which propagates forever via 2 Y j > 3 (m j + 1 + R). Binary halving of
-- E t = (2 m + 2 R - 6) - Y forces Y = 2 m + 2 R - 6 identically, contradicting
-- g = 2 at a multiple of 2(R - 3) for R ≥ 5 and contradicting coprimality at the
-- preceding step for R = 4.
--
-- In the remaining all-true regime, neither all even steps nor all odd steps can
-- eventually add (since the post-addition values would decrease along that parity
-- while exceeding the growing modulus), and not all steps can eventually divide.
-- The reduction splits on whether even steps add infinitely often or eventually always divide.

namespace OMA.R_oeis_a262922_R3_H2_R1_H1_R1

open OMA.S_oeis_a262922

private lemma seq_pos {R u : ℕ} (hu : 0 < u) : ∀ n, 0 < sequence R u n
  | 0 => hu
  | n + 1 => by
    have ih := seq_pos (R := R) hu n
    rw [OMA.S_oeis_a262922.sequence.eq_2]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

private lemma step_add {R u n : ℕ} (h : (sequence R u n).gcd (n + 2) = 1) :
    sequence R u (n + 1) = sequence R u n + (n + 2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

private lemma step_div {R u n : ℕ} (h : (sequence R u n).gcd (n + 2) ≠ 1) :
    sequence R u (n + 1) = sequence R u n / (sequence R u n).gcd (n + 2) := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_neg h]

private lemma mixed_div {R u p0 : ℕ} (hR : 4 ≤ R) (hu : 0 < u)
    (hfalse : ∀ k, ¬ ((sequence R u (p0 + 2 * k)).gcd (p0 + 2 * k + 2) ≠ 1 ∨
      sequence R u (p0 + 2 * k + 3) ≤ sequence R u (p0 + 2 * k + 1)))
    (htrue : ∀ k, (sequence R u (p0 + 2 * k + 1)).gcd (p0 + 2 * k + 3) ≠ 1 ∨
      sequence R u (p0 + 2 * k + 4) ≤ sequence R u (p0 + 2 * k + 2))
    (k : ℕ) :
    (sequence R u (p0 + 2 * k + 1)).gcd (p0 + 2 * k + 3) ≠ 1 := by
  intro hg0
  have hadd : ∀ j, (sequence R u (p0 + 2 * j)).gcd (p0 + 2 * j + 2) = 1 := by
    intro j
    by_contra hne
    exact hfalse j (Or.inl hne)
  have hinc : ∀ j, sequence R u (p0 + 2 * j + 1) < sequence R u (p0 + 2 * (j + 1) + 1) := by
    intro j
    have hn : ¬ sequence R u (p0 + 2 * j + 3) ≤ sequence R u (p0 + 2 * j + 1) :=
      fun hle => hfalse j (Or.inr hle)
    rw [show p0 + 2 * (j + 1) + 1 = p0 + 2 * j + 3 by omega]
    omega
  have ha0 : sequence R u (p0 + 2 * k + 1) =
      sequence R u (p0 + 2 * k) + (p0 + 2 * k + 2) + R :=
    step_add (hadd k)
  have hpos0 : 0 < sequence R u (p0 + 2 * k) := seq_pos hu _
  have hY0 : p0 + 2 * k + 3 + R ≤ sequence R u (p0 + 2 * k + 1) := by omega
  have hstep1 : sequence R u (p0 + 2 * k + 2) =
      sequence R u (p0 + 2 * k + 1) + (p0 + 2 * k + 3) + R := by
    simpa only [show p0 + 2 * k + 1 + 1 = p0 + 2 * k + 2 by omega] using step_add hg0
  have hle4 : sequence R u (p0 + 2 * k + 4) ≤ sequence R u (p0 + 2 * k + 2) := by
    rcases htrue k with hne | hle
    · exact absurd hg0 hne
    · exact hle
  have ha1 : sequence R u (p0 + 2 * k + 3) =
      sequence R u (p0 + 2 * k + 2) + (p0 + 2 * k + 4) + R := by
    simpa only [show p0 + 2 * (k + 1) = p0 + 2 * k + 2 by omega,
      show p0 + 2 * (k + 1) + 1 = p0 + 2 * k + 3 by omega,
      show p0 + 2 * (k + 1) + 2 = p0 + 2 * k + 4 by omega] using step_add (hadd (k + 1))
  have hg1 : (sequence R u (p0 + 2 * k + 3)).gcd (p0 + 2 * k + 5) ≠ 1 := by
    intro heq
    have h4 : sequence R u (p0 + 2 * k + 4) =
        sequence R u (p0 + 2 * k + 3) + (p0 + 2 * k + 5) + R := by
      simpa only [show p0 + 2 * k + 3 + 1 = p0 + 2 * k + 4 by omega] using step_add heq
    omega
  have hdiv1 : sequence R u (p0 + 2 * k + 4) =
      sequence R u (p0 + 2 * k + 3) /
        (sequence R u (p0 + 2 * k + 3)).gcd (p0 + 2 * k + 5) := by
    simpa only [show p0 + 2 * k + 3 + 1 = p0 + 2 * k + 4 by omega] using step_div hg1
  have hg1_pos : 0 < (sequence R u (p0 + 2 * k + 3)).gcd (p0 + 2 * k + 5) :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  have hg1_ge2 : 2 ≤ (sequence R u (p0 + 2 * k + 3)).gcd (p0 + 2 * k + 5) := by omega
  have hhalf : 2 * sequence R u (p0 + 2 * k + 4) ≤ sequence R u (p0 + 2 * k + 3) := by
    rw [hdiv1]
    calc 2 * (sequence R u (p0 + 2 * k + 3) /
            (sequence R u (p0 + 2 * k + 3)).gcd (p0 + 2 * k + 5))
        ≤ (sequence R u (p0 + 2 * k + 3)).gcd (p0 + 2 * k + 5) *
            (sequence R u (p0 + 2 * k + 3) /
              (sequence R u (p0 + 2 * k + 3)).gcd (p0 + 2 * k + 5)) :=
          Nat.mul_le_mul_right _ hg1_ge2
      _ ≤ sequence R u (p0 + 2 * k + 3) := Nat.mul_div_le _ _
  have ha2 : sequence R u (p0 + 2 * k + 5) =
      sequence R u (p0 + 2 * k + 4) + (p0 + 2 * k + 6) + R := by
    simpa only [show p0 + 2 * (k + 2) = p0 + 2 * k + 4 by omega,
      show p0 + 2 * (k + 2) + 1 = p0 + 2 * k + 5 by omega,
      show p0 + 2 * (k + 2) + 2 = p0 + 2 * k + 6 by omega] using step_add (hadd (k + 2))
  have hinc1 : sequence R u (p0 + 2 * k + 3) < sequence R u (p0 + 2 * k + 5) := by
    simpa only [show p0 + 2 * (k + 1) + 1 = p0 + 2 * k + 3 by omega,
      show p0 + 2 * (k + 1 + 1) + 1 = p0 + 2 * k + 5 by omega] using hinc (k + 1)
  omega

private lemma mixed_impossible {R u p0 : ℕ} (hR : 4 ≤ R) (hu : 0 < u)
    (hfalse : ∀ k, ¬ ((sequence R u (p0 + 2 * k)).gcd (p0 + 2 * k + 2) ≠ 1 ∨
      sequence R u (p0 + 2 * k + 3) ≤ sequence R u (p0 + 2 * k + 1)))
    (htrue : ∀ k, (sequence R u (p0 + 2 * k + 1)).gcd (p0 + 2 * k + 3) ≠ 1 ∨
      sequence R u (p0 + 2 * k + 4) ≤ sequence R u (p0 + 2 * k + 2)) :
    False := by
  let Y : ℕ → ℕ := fun k => sequence R u (p0 + 2 * k + 1)
  let m : ℕ → ℕ := fun k => p0 + 2 * k + 3
  let g : ℕ → ℕ := fun k => (Y k).gcd (m k)
  have hadd : ∀ k, (sequence R u (p0 + 2 * k)).gcd (p0 + 2 * k + 2) = 1 := by
    intro k
    by_contra hne
    exact hfalse k (Or.inl hne)
  have hY_add : ∀ k, Y k = sequence R u (p0 + 2 * k) + (p0 + 2 * k + 2) + R :=
    fun k => step_add (hadd k)
  have hY_ge : ∀ k, m k + R ≤ Y k := by
    intro k
    have hp := seq_pos hu (p0 + 2 * k) (R := R)
    have ha := hY_add k
    dsimp only [Y, m] at ha ⊢
    omega
  have hinc : ∀ k, Y k < Y (k + 1) := by
    intro k
    have hn : ¬ sequence R u (p0 + 2 * k + 3) ≤ sequence R u (p0 + 2 * k + 1) :=
      fun hle => hfalse k (Or.inr hle)
    dsimp only [Y]
    rw [show p0 + 2 * (k + 1) + 1 = p0 + 2 * k + 3 by omega]
    omega
  have hg_ne1 : ∀ k, g k ≠ 1 := fun k => mixed_div hR hu hfalse htrue k
  have hg_pos : ∀ k, 0 < g k := fun k => Nat.gcd_pos_of_pos_right _ (by dsimp only [m]; omega)
  have hg_ge2 : ∀ k, 2 ≤ g k := fun k => by have := hg_ne1 k; have := hg_pos k; omega
  have hstep : ∀ k, Y (k + 1) = Y k / g k + (m k + 1) + R := by
    intro k
    have h1 : sequence R u (p0 + 2 * k + 2) = Y k / g k := by
      simpa only [Y, m, g, show p0 + 2 * k + 1 + 1 = p0 + 2 * k + 2 by omega] using
        step_div (hg_ne1 k)
    have h2 : Y (k + 1) = sequence R u (p0 + 2 * k + 2) + (m k + 1) + R := by
      simpa only [Y, m, show p0 + 2 * (k + 1) = p0 + 2 * k + 2 by omega,
        show p0 + 2 * (k + 1) + 1 = p0 + 2 * k + 3 by omega,
        show p0 + 2 * (k + 1) + 2 = p0 + 2 * k + 3 + 1 by omega] using hY_add (k + 1)
    rw [h2, h1]
  have hY_lt : ∀ k, Y k < 2 * (m k + 1 + R) := by
    intro k
    have hs := hstep k
    have hi := hinc k
    have hge := hg_ge2 k
    have hmul : 2 * (Y k / g k) ≤ Y k :=
      (Nat.mul_le_mul_right _ hge).trans (Nat.mul_div_le _ _)
    omega
  have hz_unb : ∀ C k, C * (C + 1) < m k → C < Y (k + 1) - m (k + 1) := by
    intro C k hmk
    by_contra hle
    have hle' : Y (k + 1) - m (k + 1) ≤ C := by omega
    have hzk_pos : 0 < Y k - m k := by have := hY_ge k; omega
    have hzk_le : Y k - m k ≤ C + 1 := by
      have hi := hinc k
      have : m (k + 1) = m k + 2 := by dsimp only [m]; omega
      omega
    have hgdvd : g k ∣ Y k - m k := by
      have h1 : g k ∣ Y k := Nat.gcd_dvd_left _ _
      have h2 : g k ∣ m k := Nat.gcd_dvd_right _ _
      exact Nat.dvd_sub h1 h2
    have hg_le : g k ≤ C + 1 := (Nat.le_of_dvd hzk_pos hgdvd).trans hzk_le
    have hq_le : Y k / g k ≤ C := by
      have hs := hstep k
      have : m (k + 1) = m k + 2 := by dsimp only [m]; omega
      omega
    have hYk_le : Y k ≤ (C + 1) * C := by
      calc Y k = g k * (Y k / g k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ ≤ (C + 1) * C := Nat.mul_le_mul hg_le hq_le
    have hge := hY_ge k
    have hcomm : (C + 1) * C = C * (C + 1) := Nat.mul_comm _ _
    omega
  by_cases hpar : m 0 % 2 = 1
  · -- Odd modulus lane: choose a large odd prime p = m k
    let C := R + 5
    obtain ⟨p, hp_ge, hp_prime⟩ :=
      Nat.exists_infinite_primes (max (m 0 + 2 * (C * (C + 1) + 2)) (2 * R + 5))
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    let k := (p - m 0) / 2
    have hmk : m k = p := by
      dsimp only [m, k]
      have : m 0 = p0 + 3 := rfl
      omega
    have hmk_big : C * (C + 1) < m k := by
      rw [hmk]
      have : m 0 + 2 * (C * (C + 1) + 2) ≤ p := le_trans (le_max_left _ _) hp_ge
      omega
    have hzk1 : C < Y (k + 1) - m (k + 1) := hz_unb C k hmk_big
    have hgk_eq : g k = p := by
      have hdvd : g k ∣ p := hmk ▸ Nat.gcd_dvd_right (Y k) (m k)
      rcases (Nat.dvd_prime hp_prime).mp hdvd with h1 | hp'
      · exact absurd h1 (hg_ne1 k)
      · exact hp'
    have hYk_lt : Y k < 3 * p := by
      have hl := hY_lt k
      rw [hmk] at hl
      have : 2 * R + 5 ≤ p := le_trans (le_max_right _ _) hp_ge
      omega
    have hq_le : Y k / g k ≤ 2 := by
      rw [hgk_eq]
      have : Y k / p < 3 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hs := hstep k
    have hm1 : m (k + 1) = m k + 2 := by dsimp only [m]; omega
    dsimp only [C] at hzk1
    omega
  · -- Even modulus lane: choose a large odd prime p with 2 * p = m k
    let C := 2 * R + 20
    obtain ⟨p, hp_ge, hp_prime⟩ :=
      Nat.exists_infinite_primes (max (m 0 + 2 * (C * (C + 1) + 4)) (2 * R + 20))
    have hm0_even : m 0 % 2 = 0 := by omega
    let k := (2 * p - m 0) / 2
    have hmk : m k = 2 * p := by
      dsimp only [m, k]
      have : m 0 = p0 + 3 := rfl
      omega
    have hk_pos : 1 ≤ k := by
      dsimp only [k]
      have : m 0 + 2 * (C * (C + 1) + 4) ≤ p := le_trans (le_max_left _ _) hp_ge
      omega
    have hmk_prev_big : C * (C + 1) < m (k - 1) := by
      have : m 0 + 2 * (C * (C + 1) + 4) ≤ p := le_trans (le_max_left _ _) hp_ge
      have hmp : m (k - 1) + 2 = m k := by dsimp only [m]; omega
      omega
    have hmk_big : C * (C + 1) < m k := by
      have hmp : m (k - 1) + 2 = m k := by dsimp only [m]; omega
      omega
    have hzk : C < Y k - m k := by
      have h := hz_unb C (k - 1) hmk_prev_big
      rwa [show k - 1 + 1 = k by omega] at h
    have hzk1 : C < Y (k + 1) - m (k + 1) := hz_unb C k hmk_big
    have hgk_eq2 : g k = 2 := by
      have hdvd : g k ∣ 2 * p := hmk ▸ Nat.gcd_dvd_right (Y k) (m k)
      have hnp : ¬ p ∣ g k := by
        intro hpd
        have hp_le : p ≤ g k := Nat.le_of_dvd (hg_pos k) hpd
        have hYk_lt : Y k < 5 * p := by
          have hl := hY_lt k
          rw [hmk] at hl
          have : 2 * R + 20 ≤ p := le_trans (le_max_right _ _) hp_ge
          omega
        have hq_le : Y k / g k ≤ 4 := by
          have h1 : Y k / g k ≤ Y k / p := Nat.div_le_div_left hp_le hp_prime.pos
          have h2 : Y k / p < 5 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hs := hstep k
        have hm1 : m (k + 1) = m k + 2 := by dsimp only [m]; omega
        dsimp only [C] at hzk1
        omega
      have hd2 : g k ∣ 2 := by
        have hcop : Nat.Coprime (g k) p := (hp_prime.coprime_iff_not_dvd.mpr hnp).symm
        exact hcop.dvd_of_dvd_mul_right hdvd
      have hle2 := Nat.le_of_dvd (by norm_num) hd2
      have hge2 := hg_ge2 k
      omega
    have h2Y1 : 3 * (m (k + 1) + 1 + R) < 2 * Y (k + 1) := by
      have hs := hstep k
      rw [hgk_eq2] at hs
      have h2dvd : 2 ∣ Y k := hgk_eq2 ▸ Nat.gcd_dvd_left (Y k) (m k)
      have h2q : 2 * (Y k / 2) = Y k := Nat.mul_div_cancel' h2dvd
      have hm1 : m (k + 1) = m k + 2 := by dsimp only [m]; omega
      have hge := hY_ge k
      dsimp only [C] at hzk
      omega
    have h_all_two : ∀ t, 3 * (m (k + 1 + t) + 1 + R) < 2 * Y (k + 1 + t) ∧ g (k + 1 + t) = 2 := by
      have force_two : ∀ j, 3 * (m j + 1 + R) < 2 * Y j → g j = 2 := by
        intro j hbig
        by_contra hne
        have hge3 : 3 ≤ g j := by have := hg_ge2 j; omega
        have hmul : 3 * (Y j / g j) ≤ Y j :=
          (Nat.mul_le_mul_right _ hge3).trans (Nat.mul_div_le _ _)
        have hs := hstep j
        have hi := hinc j
        omega
      intro t
      induction t with
      | zero =>
        simp only [Nat.add_zero]
        exact ⟨h2Y1, force_two (k + 1) h2Y1⟩
      | succ t ih =>
        obtain ⟨hbig, hgt⟩ := ih
        have h2dvd : 2 ∣ Y (k + 1 + t) := hgt ▸ Nat.gcd_dvd_left _ _
        have h2q : 2 * (Y (k + 1 + t) / 2) = Y (k + 1 + t) := Nat.mul_div_cancel' h2dvd
        have hs := hstep (k + 1 + t)
        rw [hgt] at hs
        have hnext_big : 3 * (m (k + 1 + (t + 1)) + 1 + R) < 2 * Y (k + 1 + (t + 1)) := by
          have hm1 : m (k + 1 + (t + 1)) = m (k + 1 + t) + 2 := by dsimp only [m]; omega
          have hmbig : 12 ≤ m (k + 1 + t) := by
            have : m k ≤ m (k + 1 + t) := by dsimp only [m]; omega
            have : 2 * R + 20 ≤ p := le_trans (le_max_right _ _) hp_ge
            omega
          have hs' : Y (k + 1 + (t + 1)) = Y (k + 1 + t) / 2 + (m (k + 1 + t) + 1) + R := by
            simpa only [show k + 1 + (t + 1) = k + 1 + t + 1 by omega] using hs
          omega
        exact ⟨hnext_big, force_two _ hnext_big⟩
    -- Exact binary halving of E t = (2 m + 2 R - 6) - Y
    let E : ℕ → ℤ := fun t =>
      (2 * (m (k + 1 + t) : ℤ) + 2 * (R : ℤ) - 6) - (Y (k + 1 + t) : ℤ)
    have hE_step : ∀ t, 2 * E (t + 1) = E t := by
      intro t
      have hgt := (h_all_two t).2
      have h2dvd : 2 ∣ Y (k + 1 + t) := hgt ▸ Nat.gcd_dvd_left _ _
      have h2q : 2 * (Y (k + 1 + t) / 2) = Y (k + 1 + t) := Nat.mul_div_cancel' h2dvd
      have hs := hstep (k + 1 + t)
      rw [hgt] at hs
      have hs' : 2 * Y (k + 1 + (t + 1)) = Y (k + 1 + t) + 2 * m (k + 1 + t) + 2 + 2 * R := by
        have h1 : Y (k + 1 + (t + 1)) = Y (k + 1 + t) / 2 + (m (k + 1 + t) + 1) + R := by
          simpa only [show k + 1 + (t + 1) = k + 1 + t + 1 by omega] using hs
        omega
      have hm1 : (m (k + 1 + (t + 1)) : ℤ) = (m (k + 1 + t) : ℤ) + 2 := by
        have : m (k + 1 + (t + 1)) = m (k + 1 + t) + 2 := by dsimp only [m]; omega
        exact_mod_cast this
      have hs_z : 2 * (Y (k + 1 + (t + 1)) : ℤ) =
          (Y (k + 1 + t) : ℤ) + 2 * (m (k + 1 + t) : ℤ) + 2 + 2 * (R : ℤ) := by
        exact_mod_cast hs'
      dsimp only [E]
      linarith
    have hE_pow : ∀ t, (2 : ℤ) ^ t * E t = E 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, mul_assoc, hE_step t, ih]
    have hE0 : E 0 = 0 := by
      by_contra hne
      let n0 := (E 0).natAbs
      have hn0_pos : 0 < n0 := Int.natAbs_pos.mpr hne
      have hdvd : (2 : ℤ) ^ n0 ∣ E 0 := ⟨E n0, (hE_pow n0).symm⟩
      have hdvd_nat : 2 ^ n0 ∣ n0 := by
        have h1 : ((2 ^ n0 : ℕ) : ℤ) ∣ E 0 := by simpa using hdvd
        exact Int.ofNat_dvd_left.mp h1
      have hle : 2 ^ n0 ≤ n0 := Nat.le_of_dvd hn0_pos hdvd_nat
      have hlt : n0 < 2 ^ n0 := Nat.lt_two_pow_self
      omega
    have hY_eq : ∀ t, Y (k + 1 + t) = 2 * m (k + 1 + t) + 2 * R - 6 := by
      intro t
      have hEt : E t = 0 := by
        have h := hE_pow t
        rw [hE0] at h
        have h2ne : (2 : ℤ) ^ t ≠ 0 := by positivity
        exact (mul_eq_zero.mp h).resolve_left h2ne
      dsimp only [E] at hEt
      omega
    by_cases hR4 : R = 4
    · -- R = 4: Y (k+1) = 2 m (k+1) + 2 forces preceding term = m (k+1) - 1, not coprime
      have hY1 := hY_eq 0
      simp only [Nat.add_zero] at hY1
      have ha1 := hY_add (k + 1)
      have hg_prev := hadd (k + 1)
      have heq_prev : sequence R u (p0 + 2 * (k + 1)) = p0 + 2 * (k + 1) + 2 := by
        dsimp only [Y, m] at hY1 ha1
        omega
      rw [heq_prev, Nat.gcd_self] at hg_prev
      omega
    · -- R ≥ 5: pick t so 2(R - 3) divides m (k + 1 + t), contradicting g = 2
      have hR5 : 5 ≤ R := by omega
      let q := R - 3
      have hq2 : 2 ≤ q := by omega
      have hm1_even : m (k + 1) % 2 = 0 := by
        have : m (k + 1) = m k + 2 := by dsimp only [m]; omega
        omega
      let t := q - (m (k + 1) / 2) % q
      have hdvd_m : 2 * q ∣ m (k + 1 + t) := by
        have hmt_add : m (k + 1 + t) = m (k + 1) + 2 * t := by
          dsimp only [m]
          omega
        have hmt : m (k + 1 + t) = 2 * (m (k + 1) / 2 + t) := by
          omega
        rw [hmt]
        apply Nat.mul_dvd_mul_left 2
        have hrem : (m (k + 1) / 2) % q < q := Nat.mod_lt _ (by omega)
        have hdiv_eq : m (k + 1) / 2 + t = q * (m (k + 1) / 2 / q + 1) := by
          have hdm := Nat.div_add_mod (m (k + 1) / 2) q
          rw [Nat.mul_add, mul_one]
          dsimp only [t]
          omega
        exact ⟨m (k + 1) / 2 / q + 1, hdiv_eq⟩
      have hdvd_Y : 2 * q ∣ Y (k + 1 + t) := by
        have hYt := hY_eq t
        have hYq : Y (k + 1 + t) = 2 * m (k + 1 + t) + 2 * q := by
          dsimp only [q]; omega
        rw [hYq]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_m 2) dvd_rfl
      have hdvd_g : 2 * q ∣ g (k + 1 + t) := Nat.dvd_gcd hdvd_Y hdvd_m
      rw [(h_all_two t).2] at hdvd_g
      have hle := Nat.le_of_dvd (by norm_num) hdvd_g
      omega

private lemma not_all_even_add {R u N : ℕ}
    (hall : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 3) ≤ sequence R u (n + 1)) :
    ∀ M, ∃ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 := by
  intro M
  by_contra hno
  push Not at hno
  let K := max M N
  have hdec : ∀ t, sequence R u (2 * (K + t) + 1) ≤ sequence R u (2 * K + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hA := hall (2 * (K + t)) (by dsimp only [K]; omega)
      have h1 := hno (K + t) (by dsimp only [K]; omega)
      rcases hA with hne | hle
      · exact absurd h1 hne
      · have hle' : sequence R u (2 * (K + (t + 1)) + 1) ≤ sequence R u (2 * (K + t) + 1) := by
          simpa only [show 2 * (K + (t + 1)) + 1 = 2 * (K + t) + 3 by omega] using hle
        exact hle'.trans ih
  let t0 := sequence R u (2 * K + 1)
  have hle := hdec t0
  have ha := step_add (hno (K + t0) (by dsimp only [K]; omega))
  omega

private lemma not_all_odd_add {R u N : ℕ}
    (hall : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 3) ≤ sequence R u (n + 1)) :
    ∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1 := by
  intro M
  by_contra hno
  push Not at hno
  let K := max M N
  have hdec : ∀ t, sequence R u (2 * (K + t) + 2) ≤ sequence R u (2 * K + 2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hA := hall (2 * (K + t) + 1) (by dsimp only [K]; omega)
      have h1 := hno (K + t) (by dsimp only [K]; omega)
      rcases hA with hne | hle
      · exact absurd h1 hne
      · have hle' : sequence R u (2 * (K + (t + 1)) + 2) ≤ sequence R u (2 * (K + t) + 2) := by
          simpa only [show 2 * (K + (t + 1)) + 2 = 2 * (K + t) + 1 + 3 by omega,
            show 2 * (K + t) + 2 = 2 * (K + t) + 1 + 1 by omega] using hle
        exact hle'.trans ih
  let t0 := sequence R u (2 * K + 2)
  have hle := hdec t0
  have ha : sequence R u (2 * (K + t0) + 2) =
      sequence R u (2 * (K + t0) + 1) + (2 * (K + t0) + 3) + R := by
    simpa only [show 2 * (K + t0) + 1 + 1 = 2 * (K + t0) + 2 by omega] using
      step_add (hno (K + t0) (by dsimp only [K]; omega))
  omega

private lemma not_all_div {R u N : ℕ} (hu : 0 < u)
    (hdiv : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1) : False := by
  have hdrop : ∀ t, sequence R u (N + t) + t ≤ sequence R u N := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hd := step_div (hdiv (N + t) (by omega))
      have hg_pos : 0 < (sequence R u (N + t)).gcd (N + t + 2) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have hg_ge2 : 2 ≤ (sequence R u (N + t)).gcd (N + t + 2) := by
        have := hdiv (N + t) (by omega); omega
      have hpos := seq_pos hu (N + t) (R := R)
      have hmul : 2 * sequence R u (N + t + 1) ≤ sequence R u (N + t) := by
        rw [hd]
        exact (Nat.mul_le_mul_right _ hg_ge2).trans (Nat.mul_div_le _ _)
      rw [show N + (t + 1) = N + t + 1 by omega]
      omega
  have hle := hdrop (sequence R u N)
  have hpos := seq_pos hu (N + sequence R u N) (R := R)
  omega

/-- All-true T = 2 atom regime where every even step eventually divides, while
odd steps both add and divide infinitely often. -/
def H1 : Prop :=
  ∀ (R u K : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ 2 * K,
      (sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 3) ≤ sequence R u (n + 1)) →
    (∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1) →
    False

/-- All-true T = 2 atom regime where even steps both add and divide infinitely
often, and odd steps divide infinitely often. -/
def H2 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ N,
      (sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 3) ≤ sequence R u (n + 1)) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) = 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R1.H1 := by
  intro h1 h2 R u N hR hu hper
  have hshift : ∀ a k, N ≤ a →
      (((sequence R u (a + 2 * k)).gcd (a + 2 * k + 2) ≠ 1 ∨
          sequence R u (a + 2 * k + 3) ≤ sequence R u (a + 2 * k + 1)) ↔
        ((sequence R u a).gcd (a + 2) ≠ 1 ∨
          sequence R u (a + 3) ≤ sequence R u (a + 1))) := by
    intro a k ha
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hper (a + 2 * k) (by omega)
      have hstep' :
          ((sequence R u (a + 2 * (k + 1))).gcd (a + 2 * (k + 1) + 2) ≠ 1 ∨
              sequence R u (a + 2 * (k + 1) + 3) ≤ sequence R u (a + 2 * (k + 1) + 1)) ↔
            ((sequence R u (a + 2 * k)).gcd (a + 2 * k + 2) ≠ 1 ∨
              sequence R u (a + 2 * k + 3) ≤ sequence R u (a + 2 * k + 1)) := by
        simpa only [show a + 2 * (k + 1) = a + 2 * k + 2 by omega,
          show a + 2 * (k + 1) + 2 = a + 2 * k + 4 by omega,
          show a + 2 * (k + 1) + 3 = a + 2 * k + 5 by omega,
          show a + 2 * (k + 1) + 1 = a + 2 * k + 3 by omega] using hstep
      exact hstep'.trans ih
  by_cases hN0 : (sequence R u N).gcd (N + 2) ≠ 1 ∨
      sequence R u (N + 3) ≤ sequence R u (N + 1)
  · by_cases hN1 : (sequence R u (N + 1)).gcd (N + 1 + 2) ≠ 1 ∨
        sequence R u (N + 1 + 3) ≤ sequence R u (N + 1 + 1)
    · -- Both parities true: all-true T = 2 regime
      exfalso
      have hall : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 3) ≤ sequence R u (n + 1) := by
        intro n hn
        rcases Nat.even_or_odd (n - N) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hnk : n = N + 2 * k := by omega
          rw [hnk]
          exact (hshift N k le_rfl).mpr hN0
        · have hnk : n = N + 1 + 2 * k := by omega
          rw [hnk]
          exact (hshift (N + 1) k (by omega)).mpr hN1
      have heven_div := not_all_even_add hall
      have hodd_div := not_all_odd_add hall
      by_cases heven_add : ∀ M, ∃ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) = 1
      · exact h2 R u N hR hu hall heven_add heven_div hodd_div
      · push Not at heven_add
        obtain ⟨M0, hM0⟩ := heven_add
        let K := max M0 N
        have hKM0 : M0 ≤ K := le_max_left _ _
        have hKN : N ≤ K := le_max_right _ _
        have hallK : ∀ n ≥ 2 * K, (sequence R u n).gcd (n + 2) ≠ 1 ∨
            sequence R u (n + 3) ≤ sequence R u (n + 1) :=
          fun n hn => hall n (by omega)
        have hevK : ∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 :=
          fun k hk => hM0 k (by omega)
        have hodd_add : ∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 := by
          intro M
          by_contra hno
          push Not at hno
          let N' := 2 * max K M
          apply not_all_div (R := R) (u := u) (N := N') hu
          intro n hn
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
          · have h2k : n = 2 * k := by omega
            rw [h2k]
            exact hevK k (by dsimp only [N'] at hn; omega)
          · have h2k : n = 2 * k + 1 := by omega
            rw [h2k]
            simpa only [show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
              hno k (by dsimp only [N'] at hn; omega)
        exact h1 R u K hR hu hallK hevK hodd_add hodd_div
    · -- A N true, A (N+1) false: mixed pattern with p0 = N + 1
      exfalso
      refine mixed_impossible (R := R) (u := u) (p0 := N + 1) hR hu ?_ ?_
      · intro k
        rw [hshift (N + 1) k (by omega)]
        exact hN1
      · intro k
        have h := (hshift N (k + 1) le_rfl).mpr hN0
        simpa only [show N + 2 * (k + 1) = N + 1 + 2 * k + 1 by omega,
          show N + 2 * (k + 1) + 2 = N + 1 + 2 * k + 3 by omega,
          show N + 2 * (k + 1) + 3 = N + 1 + 2 * k + 4 by omega,
          show N + 2 * (k + 1) + 1 = N + 1 + 2 * k + 2 by omega] using h
  · by_cases hN1 : (sequence R u (N + 1)).gcd (N + 1 + 2) ≠ 1 ∨
        sequence R u (N + 1 + 3) ≤ sequence R u (N + 1 + 1)
    · -- A N false, A (N+1) true: mixed pattern with p0 = N
      exfalso
      refine mixed_impossible (R := R) (u := u) (p0 := N) hR hu ?_ ?_
      · intro k
        rw [hshift N k le_rfl]
        exact hN0
      · intro k
        have h := (hshift (N + 1) k (by omega)).mpr hN1
        simpa only [show N + 1 + 2 * k = N + 2 * k + 1 by omega,
          show N + 1 + 2 * k + 2 = N + 2 * k + 3 by omega,
          show N + 1 + 2 * k + 3 = N + 2 * k + 4 by omega,
          show N + 1 + 2 * k + 1 = N + 2 * k + 2 by omega] using h
    · -- Both parities false: target holds directly
      intro n hn
      rcases Nat.even_or_odd (n - N) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hnk : n = N + 2 * k := by omega
        rw [hnk, hshift N k le_rfl]
        exact hN0
      · have hnk : n = N + 1 + 2 * k := by omega
        rw [hnk, hshift (N + 1) k (by omega)]
        exact hN1

end OMA.R_oeis_a262922_R3_H2_R1_H1_R1
