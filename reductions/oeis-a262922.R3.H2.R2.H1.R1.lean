import OMAReductions.R_oeis_a262922_R3_H2_R2

-- Reduction oeis-a262922.R3.H2.R2.H1.R1 of step oeis-a262922.R3.H2.R2.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H2_R2_H1_R1

open OMA.S_oeis_a262922

/-- Every term of `sequence R u` stays strictly positive when `u > 0`. -/
private lemma sequence_pos {R u : ℕ} (hu : 0 < u) : ∀ n, 0 < sequence R u n
  | 0 => hu
  | n + 1 => by
      have ih : 0 < sequence R u n := sequence_pos hu n
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
      by_cases hg : Nat.gcd (sequence R u n) (n + 2) = 1
      · rw [if_pos hg]
        omega
      · rw [if_neg hg]
        exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))

/-- In any tail where every even step adds and strictly grows over the next two steps,
a large prime odd modulus `p = 2 * k + 3` forces `p < a(2*k+1) < 2*p` while
`p ∣ a(2*k+1)`, contradiction. -/
private theorem no_even_all_add {R u N : ℕ} (hR : 4 ≤ R) (hu : 0 < u)
    (heven : ∀ k ≥ N,
      (sequence R u (2 * k)).gcd (2 * k + 2) = 1 ∧
      sequence R u (2 * k + 1) < sequence R u (2 * k + 3)) :
    False := by
  have hodd_val : ∀ k ≥ N, sequence R u (2 * k) % 2 = 1 := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 1 := (heven k hk).1
    by_contra hpar
    have h2a : 2 ∣ sequence R u (2 * k) := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ 2 * k + 2 := ⟨k + 1, by omega⟩
    have h2g : 2 ∣ Nat.gcd (sequence R u (2 * k)) (2 * k + 2) := Nat.dvd_gcd h2a h2m
    rw [hg] at h2g
    omega
  have hadd_eq : ∀ k ≥ N,
      sequence R u (2 * k + 1) = sequence R u (2 * k) + (2 * k + 2) + R := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 1 := (heven k hk).1
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k)]
    rw [if_pos hg]
  have hmid_div : ∀ k ≥ N,
      let d := Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3)
      3 ≤ d ∧ d ∣ 2 * k + 3 ∧ d * sequence R u (2 * k + 2) = sequence R u (2 * k + 1) := by
    intro k hk
    have ha_odd := hodd_val k hk
    have ha2_odd := hodd_val (k + 1) (by omega)
    have h1 := hadd_eq k hk
    have hne1 : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) ≠ 1 := by
      intro hg1
      have h2eq : sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
        have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
        have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
        rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
        rw [hmod, if_pos hg1]
      have hidx2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx2] at ha2_odd
      omega
    have hpos : 0 < Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    have hne2 : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) ≠ 2 := by
      intro h2
      have h2d : 2 ∣ 2 * k + 3 := by
        have h := Nat.gcd_dvd_right (sequence R u (2 * k + 1)) (2 * k + 3)
        rwa [h2] at h
      obtain ⟨s, hs⟩ := h2d
      omega
    have hdvd_a : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) ∣ sequence R u (2 * k + 1) :=
      Nat.gcd_dvd_left _ _
    have hval : sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) / Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) := by
      have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
      rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
      rw [hmod, if_neg hne1]
    exact ⟨by omega, Nat.gcd_dvd_right _ _, by rw [hval]; exact Nat.mul_div_cancel' hdvd_a⟩
  have hbound : ∀ k ≥ N, 2 * sequence R u (2 * k + 2) < 2 * k + 4 + R := by
    intro k hk
    obtain ⟨hd3, _, hmul⟩ := hmid_div k hk
    have hlt := (heven k hk).2
    have hnext : sequence R u (2 * k + 3) = sequence R u (2 * k + 2) + (2 * k + 4) + R := by
      have h := hadd_eq (k + 1) (by omega)
      have hi1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have hi2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hi1, hi2] at h
      rwa [show 2 * k + 2 + 2 = 2 * k + 4 by omega] at h
    have h3le : 3 * sequence R u (2 * k + 2) ≤ sequence R u (2 * k + 1) := by
      calc 3 * sequence R u (2 * k + 2)
          ≤ Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) * sequence R u (2 * k + 2) :=
            Nat.mul_le_mul_right _ hd3
        _ = sequence R u (2 * k + 1) := hmul
    omega
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (2 * (N + 1) + 3) (4 * R + 3))
  have hp_ge_N : 2 * (N + 1) + 3 ≤ p := (le_max_left _ _).trans hp_ge
  have hp_ge_R : 4 * R + 3 ≤ p := (le_max_right _ _).trans hp_ge
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let k : ℕ := (p - 3) / 2
  have hk_eq : 2 * k + 3 = p := by dsimp [k]; omega
  have hk_ge : N + 1 ≤ k := by dsimp [k]; omega
  obtain ⟨hd3, hd_dvd, hmul⟩ := hmid_div k (by omega)
  rw [hk_eq] at hd3 hd_dvd hmul
  have hd_eq_p : Nat.gcd (sequence R u (2 * k + 1)) p = p := by
    rcases hp.eq_one_or_self_of_dvd _ hd_dvd with h1 | hs
    · omega
    · exact hs
  rw [hd_eq_p] at hmul
  have hprev_bd := hbound (k - 1) (by omega)
  have hprev_eq1 : 2 * (k - 1) + 2 = 2 * k := by omega
  have hprev_eq2 : 2 * (k - 1) + 4 = 2 * k + 2 := by omega
  rw [hprev_eq1, hprev_eq2] at hprev_bd
  have ha_pos : 1 ≤ sequence R u (2 * k) := sequence_pos hu (2 * k)
  have ha1_eq := hadd_eq k (by omega)
  have hp_lt : p < sequence R u (2 * k + 1) := by omega
  have ha1_lt_2p : sequence R u (2 * k + 1) < 2 * p := by omega
  have hq_cases : sequence R u (2 * k + 2) ≤ 1 ∨ 2 ≤ sequence R u (2 * k + 2) := by omega
  rcases hq_cases with hle1 | hge2
  · have : p * sequence R u (2 * k + 2) ≤ p * 1 := Nat.mul_le_mul_left p hle1
    omega
  · have : p * 2 ≤ p * sequence R u (2 * k + 2) := Nat.mul_le_mul_left p hge2
    omega

/-- Alternating even-true, odd-false tail at period `T = 2`. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    ¬ (∀ k ≥ N,
      ((sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 ∧
          sequence R u (2 * k + 2) < sequence R u (2 * k + 4)) ∧
        ((sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 ∨
          sequence R u (2 * k + 3) ≤ sequence R u (2 * k + 1)))

/-- All-true tail at period `T = 2`. -/
def H2 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    ¬ (∀ n ≥ N,
      (sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 3) ≤ sequence R u (n + 1))

/-- Split the period-2 tail by parity values; the two even-false cases are eliminated
directly by `no_even_all_add`. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2.H1 := by
  intro h1 h2 R u N hR hu hper
  let P : ℕ → Prop := fun n =>
    (sequence R u n).gcd (n + 2) ≠ 1 ∨ sequence R u (n + 3) ≤ sequence R u (n + 1)
  have hstep : ∀ n ≥ N, P (n + 2) ↔ P n := by
    intro n hn
    dsimp only [P]
    rw [show (n + 2) + 2 = n + 4 by omega,
        show (n + 2) + 3 = n + 5 by omega,
        show (n + 2) + 1 = n + 3 by omega]
    exact hper n hn
  have hshift : ∀ a, N ≤ a → ∀ t, P (a + 2 * t) ↔ P a := by
    intro a ha t
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : a + 2 * (t + 1) = (a + 2 * t) + 2 := by omega
      rw [hidx]
      exact (hstep (a + 2 * t) (by omega)).trans ih
  let K : ℕ := N / 2 + 1
  have hK_even : ∀ k ≥ K, P (2 * k) ↔ P (2 * K) := by
    intro k hk
    have heq : 2 * k = 2 * K + 2 * (k - K) := by omega
    rw [heq]
    exact hshift (2 * K) (by dsimp [K]; omega) (k - K)
  have hK_odd : ∀ k ≥ K, P (2 * k + 1) ↔ P (2 * K + 1) := by
    intro k hk
    have heq : 2 * k + 1 = (2 * K + 1) + 2 * (k - K) := by omega
    rw [heq]
    exact hshift (2 * K + 1) (by dsimp [K]; omega) (k - K)
  by_cases he : P (2 * K)
  · by_cases ho : P (2 * K + 1)
    · apply h2 R u (2 * K) hR hu
      intro n hn
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : m ≥ K := by omega
        have hidx : m + m = 2 * m := by omega
        rw [hidx]
        exact (hK_even m hm).mpr he
      · have hm : m ≥ K := by omega
        exact (hK_odd m hm).mpr ho
    · apply h1 R u K hR hu
      intro k hk
      constructor
      · have hnp : ¬ P (2 * k + 1) := fun hp => ho ((hK_odd k hk).mp hp)
        dsimp only [P] at hnp
        push Not at hnp
        exact hnp
      · exact (hK_even k hk).mpr he
  · apply no_even_all_add hR hu (N := K)
    intro k hk
    have hnp : ¬ P (2 * k) := fun hp => he ((hK_even k hk).mp hp)
    dsimp only [P] at hnp
    push Not at hnp
    exact hnp

end OMA.R_oeis_a262922_R3_H2_R2_H1_R1
