import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1

-- Reduction oeis-a262922.R3.H1.R2.H2.R1.H2.R1 of step oeis-a262922.R3.H1.R2.H2.R1.H2
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1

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

private lemma div2_step {R u m : ℕ} (hg : (sequence R u m).gcd (m + 2) = 2) :
    2 * sequence R u (m + 1) = sequence R u m := by
  have hdvd : 2 ∣ sequence R u m := by
    have h := Nat.gcd_dvd_left (sequence R u m) (m + 2)
    rwa [hg] at h
  have hval : sequence R u (m + 1) = sequence R u m / 2 := by
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u m]
    rw [if_neg (by omega), hg]
  rw [hval]
  exact Nat.mul_div_cancel' hdvd

/-- Under `(F, T, T)` with `m0` even and `m_j = m0 + 6*j`, we cannot have all odd steps add
and both `m_j + 2` and `m_j + 4` divide by `2` eventually: `4 * e(j+1) = e(j)` pins
`3 * a(m_j) = 8 * m_j + 8 * R - 21`, giving `4 ∣ gcd(a(m_j+2), m_j+4) = 2` when `Odd R`
and `4 ∣ gcd(a(m_j+4), m_j+6) = 2` when `Even R`. -/
private theorem no_t3_h2_odd_add_div2 {R u m0 K : ℕ} (hm0_even : m0 % 2 = 0)
    (h0_add : ∀ j ≥ K, (sequence R u (m0 + 6 * j)).gcd (m0 + 6 * j + 2) = 1)
    (h1_add : ∀ j ≥ K, (sequence R u (m0 + 6 * j + 1)).gcd (m0 + 6 * j + 3) = 1)
    (h2_div : ∀ j ≥ K, (sequence R u (m0 + 6 * j + 2)).gcd (m0 + 6 * j + 4) = 2)
    (h3_add : ∀ j ≥ K, (sequence R u (m0 + 6 * j + 3)).gcd (m0 + 6 * j + 5) = 1)
    (h4_div : ∀ j ≥ K, (sequence R u (m0 + 6 * j + 4)).gcd (m0 + 6 * j + 6) = 2)
    (h5_add : ∀ j ≥ K, (sequence R u (m0 + 6 * j + 5)).gcd (m0 + 6 * j + 7) = 1) :
    False := by
  let m : ℕ → ℕ := fun j => m0 + 6 * j
  have hs0 : ∀ j ≥ K, sequence R u (m j + 1) = sequence R u (m j) + (m j + 2) + R :=
    fun j hj => add_step (h0_add j hj)
  have hs1 : ∀ j ≥ K, sequence R u (m j + 2) = sequence R u (m j + 1) + (m j + 3) + R := by
    intro j hj
    have h := add_step (R := R) (u := u) (m := m j + 1) (by
      rw [show (m j + 1) + 2 = m j + 3 by omega]; exact h1_add j hj)
    rwa [show (m j + 1) + 1 = m j + 2 by omega, show (m j + 1) + 2 = m j + 3 by omega] at h
  have hs2 : ∀ j ≥ K, 2 * sequence R u (m j + 3) = sequence R u (m j + 2) := by
    intro j hj
    have h := div2_step (R := R) (u := u) (m := m j + 2) (by
      rw [show (m j + 2) + 2 = m j + 4 by omega]; exact h2_div j hj)
    rwa [show (m j + 2) + 1 = m j + 3 by omega] at h
  have hs3 : ∀ j ≥ K, sequence R u (m j + 4) = sequence R u (m j + 3) + (m j + 5) + R := by
    intro j hj
    have h := add_step (R := R) (u := u) (m := m j + 3) (by
      rw [show (m j + 3) + 2 = m j + 5 by omega]; exact h3_add j hj)
    rwa [show (m j + 3) + 1 = m j + 4 by omega, show (m j + 3) + 2 = m j + 5 by omega] at h
  have hs4 : ∀ j ≥ K, 2 * sequence R u (m j + 5) = sequence R u (m j + 4) := by
    intro j hj
    have h := div2_step (R := R) (u := u) (m := m j + 4) (by
      rw [show (m j + 4) + 2 = m j + 6 by omega]; exact h4_div j hj)
    rwa [show (m j + 4) + 1 = m j + 5 by omega] at h
  have hs5 : ∀ j ≥ K, sequence R u (m (j + 1)) = sequence R u (m j + 5) + (m j + 7) + R := by
    intro j hj
    have h := add_step (R := R) (u := u) (m := m j + 5) (by
      rw [show (m j + 5) + 2 = m j + 7 by omega]; exact h5_add j hj)
    rwa [show (m j + 5) + 1 = m (j + 1) by dsimp [m]; omega,
         show (m j + 5) + 2 = m j + 7 by omega] at h
  let e : ℕ → ℤ := fun j => 3 * (sequence R u (m j) : ℤ) - (8 * (m j : ℤ) + 8 * (R : ℤ) - 21)
  have hrec : ∀ j ≥ K, 4 * e (j + 1) = e j := by
    intro j hj
    have h0 := hs0 j hj
    have h1 := hs1 j hj
    have h2 := hs2 j hj
    have h3 := hs3 j hj
    have h4 := hs4 j hj
    have h5 := hs5 j hj
    have hm_inc : m (j + 1) = m j + 6 := by dsimp [m]; omega
    dsimp only [e]
    omega
  have hpow : ∀ t : ℕ, (4 : ℤ) ^ t * e (K + t) = e K := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc (4 : ℤ) ^ (t + 1) * e (K + (t + 1))
          = (4 : ℤ) ^ t * (4 * e ((K + t) + 1)) := by
            rw [show K + (t + 1) = (K + t) + 1 by omega]; ring
        _ = (4 : ℤ) ^ t * e (K + t) := by rw [hrec (K + t) (by omega)]
        _ = e K := ih
  let J : ℕ := K + (e K).natAbs + 1
  have he_zero : ∀ j ≥ J, e j = 0 := by
    intro j hj
    by_contra hne
    have hpos : 1 ≤ (e j).natAbs := Nat.pos_of_ne_zero (fun h => hne (Int.natAbs_eq_zero.mp h))
    have hp := hpow (j - K)
    rw [show K + (j - K) = j by omega] at hp
    have habs : 4 ^ (j - K) * (e j).natAbs = (e K).natAbs := by
      have := congrArg Int.natAbs hp
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hle : 4 ^ (j - K) ≤ (e K).natAbs := by
      calc 4 ^ (j - K) = 4 ^ (j - K) * 1 := by ring
        _ ≤ 4 ^ (j - K) * (e j).natAbs := Nat.mul_le_mul_left _ hpos
        _ = (e K).natAbs := habs
    have hlt : j - K < 4 ^ (j - K) := Nat.lt_pow_self (by norm_num : 1 < 4)
    omega
  by_cases hR_odd : R % 2 = 1
  · let j : ℕ := if (m J + 4) % 4 = 0 then J else J + 1
    have hj_ge : K ≤ j := by dsimp [j]; split_ifs <;> omega
    have h4mm : (m j + 4) % 4 = 0 := by
      dsimp [j, m]
      split_ifs <;> omega
    have h4m : 4 ∣ m j + 4 := Nat.dvd_of_mod_eq_zero h4mm
    have hz := he_zero j (by dsimp [j]; split_ifs <;> omega)
    have h0 := hs0 j hj_ge
    have h1 := hs1 j hj_ge
    have ha2_eq : 3 * (sequence R u (m j + 2) : ℤ) + 62 = 14 * ((m j + 4 : ℕ) : ℤ) + 14 * (R : ℤ) := by
      dsimp only [e] at hz; omega
    have h4a : 4 ∣ sequence R u (m j + 2) := Nat.dvd_of_mod_eq_zero (by omega)
    have h4g : 4 ∣ (sequence R u (m j + 2)).gcd (m j + 4) := Nat.dvd_gcd h4a h4m
    have hg := h2_div j hj_ge
    change (sequence R u (m j + 2)).gcd (m j + 4) = 2 at hg
    rw [hg] at h4g
    omega
  · let j : ℕ := if (m J + 6) % 4 = 0 then J else J + 1
    have hj_ge : K ≤ j := by dsimp [j]; split_ifs <;> omega
    have h4mm : (m j + 6) % 4 = 0 := by
      dsimp [j, m]
      split_ifs <;> omega
    have h4m : 4 ∣ m j + 6 := Nat.dvd_of_mod_eq_zero h4mm
    have hz := he_zero j (by dsimp [j]; split_ifs <;> omega)
    have h0 := hs0 j hj_ge
    have h1 := hs1 j hj_ge
    have h2 := hs2 j hj_ge
    have h3 := hs3 j hj_ge
    have ha4_eq : 3 * (sequence R u (m j + 4) : ℤ) + 48 = 10 * ((m j + 6 : ℕ) : ℤ) + 10 * (R : ℤ) := by
      dsimp only [e] at hz; omega
    have h4a : 4 ∣ sequence R u (m j + 4) := Nat.dvd_of_mod_eq_zero (by omega)
    have h4g : 4 ∣ (sequence R u (m j + 4)).gcd (m j + 6) := Nat.dvd_gcd h4a h4m
    have hg := h4_div j hj_ge
    change (sequence R u (m j + 4)).gcd (m j + 6) = 2 at hg
    rw [hg] at h4g
    omega

/-- Odd moduli hit `gcd ≥ 3` infinitely often under the `(F, T, T)` period-3 tail. -/
def H1 : Prop :=
  ∀ (R u M : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
          sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)) →
    False

/-- All sufficiently large odd moduli add, and even positions `m_j + 2` or `m_j + 4`
(where `m_j = M + 3*(M % 2) + 6*j` is even) hit `gcd ≥ 3` infinitely often. -/
def H2 : Prop :=
  ∀ (R u M K : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
          sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ k ≥ K, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ K' ≥ K, ∃ j ≥ K',
      3 ≤ (sequence R u (M + 3 * (M % 2) + 6 * j + 2)).gcd (M + 3 * (M % 2) + 6 * j + 4) ∨
      3 ≤ (sequence R u (M + 3 * (M % 2) + 6 * j + 4)).gcd (M + 3 * (M % 2) + 6 * j + 6)) →
    False

/-- All sufficiently large odd moduli add, `m_j + 2` divides by `2`, `m_j + 4` has `gcd ≤ 2`,
and `m_j + 4` adds infinitely often. -/
def H3 : Prop :=
  ∀ (R u M K : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
          sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ k ≥ K, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ j ≥ K, (sequence R u (M + 3 * (M % 2) + 6 * j + 2)).gcd (M + 3 * (M % 2) + 6 * j + 4) = 2) →
    (∀ j ≥ K, (sequence R u (M + 3 * (M % 2) + 6 * j + 4)).gcd (M + 3 * (M % 2) + 6 * j + 6) ≤ 2) →
    (∀ K' ≥ K, ∃ j ≥ K',
      (sequence R u (M + 3 * (M % 2) + 6 * j + 4)).gcd (M + 3 * (M % 2) + 6 * j + 6) = 1) →
    False

/-- Split on odd `gcd ≥ 3` i.o., even(`m_j+2, m_j+4`) `gcd ≥ 3` i.o., and `m_j+4` adding i.o.;
the remaining all-odd-add / all-`d = 2` branch is closed by `no_t3_h2_odd_add_div2`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 R u M hR hu htail
  obtain ⟨hper, hpat⟩ := htail
  by_cases hodd3 : ∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)
  · exact h1 R u M hR hu hper hpat hodd3
  · push Not at hodd3
    obtain ⟨K, _, hK_odd⟩ := hodd3
    have hodd_add : ∀ k ≥ K, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 := by
      intro k hk
      have hpos : 0 < (sequence R u (2 * k + 1)).gcd (2 * k + 3) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have hlt3 := hK_odd k hk
      have hne2 : (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 2 := by
        intro h2eq
        have h2d : 2 ∣ 2 * k + 3 := by have h := Nat.gcd_dvd_right (sequence R u (2 * k + 1)) (2 * k + 3); rwa [h2eq] at h
        obtain ⟨s, hs⟩ := h2d
        omega
      omega
    let m0 : ℕ := M + 3 * (M % 2)
    have hm0_even : m0 % 2 = 0 := by dsimp [m0]; omega
    by_cases hev3 : ∀ K' ≥ K, ∃ j ≥ K',
        3 ≤ (sequence R u (m0 + 6 * j + 2)).gcd (m0 + 6 * j + 4) ∨
        3 ≤ (sequence R u (m0 + 6 * j + 4)).gcd (m0 + 6 * j + 6)
    · exact h2 R u M K hR hu hper hpat hodd_add hev3
    · push Not at hev3
      obtain ⟨K1, hKK1, hK1⟩ := hev3
      have h0_add : ∀ j ≥ K1, (sequence R u (m0 + 6 * j)).gcd (m0 + 6 * j + 2) = 1 := by
        intro j _
        have h := (hpat (M % 2 + 2 * j)).1.1
        rwa [show M + 3 * (M % 2 + 2 * j) = m0 + 6 * j by dsimp [m0]; omega] at h
      have h1_add : ∀ j ≥ K1, (sequence R u (m0 + 6 * j + 1)).gcd (m0 + 6 * j + 3) = 1 := by
        intro j hj
        have h := hodd_add ((m0 + 6 * j) / 2) (by dsimp [m0]; omega)
        rwa [show 2 * ((m0 + 6 * j) / 2) + 1 = m0 + 6 * j + 1 by omega,
             show 2 * ((m0 + 6 * j) / 2) + 3 = m0 + 6 * j + 3 by omega] at h
      have h3_add : ∀ j ≥ K1, (sequence R u (m0 + 6 * j + 3)).gcd (m0 + 6 * j + 5) = 1 := by
        intro j hj
        have h := hodd_add ((m0 + 6 * j + 2) / 2) (by dsimp [m0]; omega)
        rwa [show 2 * ((m0 + 6 * j + 2) / 2) + 1 = m0 + 6 * j + 3 by omega,
             show 2 * ((m0 + 6 * j + 2) / 2) + 3 = m0 + 6 * j + 5 by omega] at h
      have h5_add : ∀ j ≥ K1, (sequence R u (m0 + 6 * j + 5)).gcd (m0 + 6 * j + 7) = 1 := by
        intro j hj
        have h := hodd_add ((m0 + 6 * j + 4) / 2) (by dsimp [m0]; omega)
        rwa [show 2 * ((m0 + 6 * j + 4) / 2) + 1 = m0 + 6 * j + 5 by omega,
             show 2 * ((m0 + 6 * j + 4) / 2) + 3 = m0 + 6 * j + 7 by omega] at h
      have h2_div : ∀ j ≥ K1, (sequence R u (m0 + 6 * j + 2)).gcd (m0 + 6 * j + 4) = 2 := by
        intro j hj
        have ha0_odd := odd_of_even_mod_coprime (by omega : (m0 + 6 * j) % 2 = 0) (h0_add j hj)
        have ha1 := add_step (h0_add j hj)
        have ha2 := add_step (R := R) (u := u) (m := m0 + 6 * j + 1) (by
          rw [show (m0 + 6 * j + 1) + 2 = m0 + 6 * j + 3 by omega]; exact h1_add j hj)
        rw [show (m0 + 6 * j + 1) + 1 = m0 + 6 * j + 2 by omega,
            show (m0 + 6 * j + 1) + 2 = m0 + 6 * j + 3 by omega] at ha2
        have h2a : 2 ∣ sequence R u (m0 + 6 * j + 2) := Nat.dvd_of_mod_eq_zero (by omega)
        have h2m : 2 ∣ m0 + 6 * j + 4 := Nat.dvd_of_mod_eq_zero (by omega)
        have h2g : 2 ∣ (sequence R u (m0 + 6 * j + 2)).gcd (m0 + 6 * j + 4) := Nat.dvd_gcd h2a h2m
        have hpos : 0 < (sequence R u (m0 + 6 * j + 2)).gcd (m0 + 6 * j + 4) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have hge2 := Nat.le_of_dvd hpos h2g
        have hlt3 := (hK1 j hj).1
        omega
      have h4_le2 : ∀ j ≥ K1, (sequence R u (m0 + 6 * j + 4)).gcd (m0 + 6 * j + 6) ≤ 2 :=
        fun j hj => by have := (hK1 j hj).2; omega
      by_cases h4_io : ∀ K' ≥ K1, ∃ j ≥ K',
          (sequence R u (m0 + 6 * j + 4)).gcd (m0 + 6 * j + 6) = 1
      · exact h3 R u M K1 hR hu hper hpat (fun k hk => hodd_add k (by omega)) h2_div h4_le2 h4_io
      · push Not at h4_io
        obtain ⟨K2, hK1K2, hK2⟩ := h4_io
        have h4_div : ∀ j ≥ K2, (sequence R u (m0 + 6 * j + 4)).gcd (m0 + 6 * j + 6) = 2 := by
          intro j hj
          have hpos : 0 < (sequence R u (m0 + 6 * j + 4)).gcd (m0 + 6 * j + 6) :=
            Nat.gcd_pos_of_pos_right _ (by omega)
          have hle := h4_le2 j (by omega)
          have hne1 := hK2 j hj
          omega
        exact no_t3_h2_odd_add_div2 hm0_even
          (fun j hj => h0_add j (by omega))
          (fun j hj => h1_add j (by omega))
          (fun j hj => h2_div j (by omega))
          (fun j hj => h3_add j (by omega))
          h4_div
          (fun j hj => h5_add j (by omega))

end OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1
