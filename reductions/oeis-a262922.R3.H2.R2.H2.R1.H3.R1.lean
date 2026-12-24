import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1

-- Reduction oeis-a262922.R3.H2.R2.H2.R1.H3.R1 of step oeis-a262922.R3.H2.R2.H2.R1.H3
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H3_R1

open OMA.S_oeis_a262922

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

/-- No tail with step `m_k = m0 + 4*k` can satisfy `m_k` adds, `m_k + 1` adds,
`m_k + 2` divides by `2`, and `m_k + 3` adds for all `k ≥ M`:
`2 * e(k+1) = e(k)` forces `a(m_k) = 4*m_k + 4*R - 17` eventually, whence
`a(m_k + 1) = 5 * (m_k + R - 3)` shares the factor `5` with `m_k + 3` when
`k = K + (m0 + 4*K + 3) % 5`. -/
private theorem no_step4_add_add_div2_add {R u m0 M : ℕ} (_hR : 4 ≤ R)
    (h0_add : ∀ k ≥ M, (sequence R u (m0 + 4 * k)).gcd (m0 + 4 * k + 2) = 1)
    (h1_add : ∀ k ≥ M, (sequence R u (m0 + 4 * k + 1)).gcd (m0 + 4 * k + 3) = 1)
    (h2_div : ∀ k ≥ M, (sequence R u (m0 + 4 * k + 2)).gcd (m0 + 4 * k + 4) = 2)
    (h3_add : ∀ k ≥ M, (sequence R u (m0 + 4 * k + 3)).gcd (m0 + 4 * k + 5) = 1) :
    False := by
  let m : ℕ → ℕ := fun k => m0 + 4 * k
  have hs0 : ∀ k ≥ M, sequence R u (m k + 1) = sequence R u (m k) + (m k + 2) + R :=
    fun k hk => add_step (h0_add k hk)
  have hs1 : ∀ k ≥ M, sequence R u (m k + 2) = sequence R u (m k + 1) + (m k + 3) + R := by
    intro k hk
    have h := add_step (R := R) (u := u) (m := m k + 1) (by
      rw [show (m k + 1) + 2 = m k + 3 by omega]; exact h1_add k hk)
    rwa [show (m k + 1) + 1 = m k + 2 by omega, show (m k + 1) + 2 = m k + 3 by omega] at h
  have hs2 : ∀ k ≥ M, 2 * sequence R u (m k + 3) = sequence R u (m k + 2) := by
    intro k hk
    have h := div2_step (R := R) (u := u) (m := m k + 2) (by
      rw [show (m k + 2) + 2 = m k + 4 by omega]; exact h2_div k hk)
    rwa [show (m k + 2) + 1 = m k + 3 by omega] at h
  have hs3 : ∀ k ≥ M, sequence R u (m (k + 1)) = sequence R u (m k + 3) + (m k + 5) + R := by
    intro k hk
    have h := add_step (R := R) (u := u) (m := m k + 3) (by
      rw [show (m k + 3) + 2 = m k + 5 by omega]; exact h3_add k hk)
    rwa [show (m k + 3) + 1 = m (k + 1) by dsimp [m]; omega,
         show (m k + 3) + 2 = m k + 5 by omega] at h
  let e : ℕ → ℤ := fun k => (sequence R u (m k) : ℤ) - (4 * (m k : ℤ) + 4 * (R : ℤ) - 17)
  have hrec : ∀ k ≥ M, 2 * e (k + 1) = e k := by
    intro k hk
    have h0 := hs0 k hk
    have h1 := hs1 k hk
    have h2 := hs2 k hk
    have h3 := hs3 k hk
    have hm_inc : m (k + 1) = m k + 4 := by dsimp [m]; omega
    dsimp only [e]
    omega
  have hpow : ∀ t : ℕ, (2 : ℤ) ^ t * e (M + t) = e M := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc (2 : ℤ) ^ (t + 1) * e (M + (t + 1))
          = (2 : ℤ) ^ t * (2 * e ((M + t) + 1)) := by
            rw [show M + (t + 1) = (M + t) + 1 by omega]; ring
        _ = (2 : ℤ) ^ t * e (M + t) := by rw [hrec (M + t) (by omega)]
        _ = e M := ih
  let K : ℕ := M + (e M).natAbs + 1
  have he_zero : ∀ k ≥ K, e k = 0 := by
    intro k hk
    by_contra hne
    have hpos : 1 ≤ (e k).natAbs := Nat.pos_of_ne_zero (fun h => hne (Int.natAbs_eq_zero.mp h))
    have hp := hpow (k - M)
    rw [show M + (k - M) = k by omega] at hp
    have habs : 2 ^ (k - M) * (e k).natAbs = (e M).natAbs := by
      have := congrArg Int.natAbs hp
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hle : 2 ^ (k - M) ≤ (e M).natAbs := by
      calc 2 ^ (k - M) = 2 ^ (k - M) * 1 := by ring
        _ ≤ 2 ^ (k - M) * (e k).natAbs := Nat.mul_le_mul_left _ hpos
        _ = (e M).natAbs := habs
    have hlt : k - M < 2 ^ (k - M) := Nat.lt_pow_self (by norm_num : 1 < 2)
    omega
  let k : ℕ := K + (m0 + 4 * K + 3) % 5
  have hk_ge : M ≤ k := by dsimp [k, K]; omega
  have hz := he_zero k (by dsimp [k]; omega)
  have h0 := hs0 k hk_ge
  have h5a : 5 ∣ sequence R u (m k + 1) := by
    refine Nat.dvd_of_mod_eq_zero ?_
    dsimp only [e] at hz
    omega
  have h5m : 5 ∣ m k + 3 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    dsimp [k, m]
    omega
  have h5g : 5 ∣ (sequence R u (m k + 1)).gcd (m k + 3) := Nat.dvd_gcd h5a h5m
  have hg := h1_add k hk_ge
  change (sequence R u (m k + 1)).gcd (m k + 3) = 1 at hg
  rw [hg] at h5g
  omega

/-- Odd moduli hit `gcd ≥ 3` infinitely often under the period-4 `(T, ?, F, ?)` tail. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1))) →
    (∀ k ≥ N,
      ((sequence R u (4 * k)).gcd (4 * k + 2) ≠ 1 ∨
          sequence R u (4 * k + 5) ≤ sequence R u (4 * k + 1)) ∧
        ((sequence R u (4 * k + 2)).gcd (4 * k + 4) = 1 ∧
          sequence R u (4 * k + 3) < sequence R u (4 * k + 7))) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)) →
    False

/-- All sufficiently large odd moduli add, and even moduli `4*k` hit `gcd ≥ 3` i.o. -/
def H2 : Prop :=
  ∀ (R u N M : ℕ), 4 ≤ R → 0 < u → N ≤ M →
    (∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1))) →
    (∀ k ≥ N,
      ((sequence R u (4 * k)).gcd (4 * k + 2) ≠ 1 ∨
          sequence R u (4 * k + 5) ≤ sequence R u (4 * k + 1)) ∧
        ((sequence R u (4 * k + 2)).gcd (4 * k + 4) = 1 ∧
          sequence R u (4 * k + 3) < sequence R u (4 * k + 7))) →
    (∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (4 * k)).gcd (4 * k + 2)) →
    False

/-- Split on odd `gcd ≥ 3` i.o. vs `4*k` hitting `gcd ≥ 3` i.o.; the remaining
all-odd-add / `d_{4k} = 2` branch is closed for all `R ≥ 4` by `no_step4_add_add_div2_add`. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2_H2_R1.H3 := by
  intro h1 h2 R u N hR hu htail
  obtain ⟨hper, hpat⟩ := htail
  by_cases hodd3 : ∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)
  · exact h1 R u N hR hu hper hpat hodd3
  · push Not at hodd3
    obtain ⟨M, hNM, hM⟩ := hodd3
    have hodd_add : ∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 := by
      intro k hk
      have hpos : 0 < (sequence R u (2 * k + 1)).gcd (2 * k + 3) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have hlt3 := hM k hk
      have hne2 : (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 2 := by
        intro h2eq
        have h2d : 2 ∣ 2 * k + 3 := by have h := Nat.gcd_dvd_right (sequence R u (2 * k + 1)) (2 * k + 3); rwa [h2eq] at h
        obtain ⟨s, hs⟩ := h2d
        omega
      omega
    by_cases h0_io : ∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (4 * k)).gcd (4 * k + 2)
    · exact h2 R u N M hR hu hNM hper hpat hodd_add h0_io
    · push Not at h0_io
      obtain ⟨M', hMM', hM'⟩ := h0_io
      have h0_add : ∀ k ≥ M', (sequence R u (2 + 4 * k)).gcd (2 + 4 * k + 2) = 1 := by
        intro k hk
        have h := (hpat k (by omega)).2.1
        rwa [show 4 * k + 2 = 2 + 4 * k by omega,
             show 4 * k + 4 = 2 + 4 * k + 2 by omega] at h
      have h1_add : ∀ k ≥ M', (sequence R u (2 + 4 * k + 1)).gcd (2 + 4 * k + 3) = 1 := by
        intro k hk
        have h := hodd_add (2 * k + 1) (by omega)
        rwa [show 2 * (2 * k + 1) + 1 = 2 + 4 * k + 1 by omega,
             show 2 * (2 * k + 1) + 3 = 2 + 4 * k + 3 by omega] at h
      have h3_add : ∀ k ≥ M', (sequence R u (2 + 4 * k + 3)).gcd (2 + 4 * k + 5) = 1 := by
        intro k hk
        have h := hodd_add (2 * k + 2) (by omega)
        rwa [show 2 * (2 * k + 2) + 1 = 2 + 4 * k + 3 by omega,
             show 2 * (2 * k + 2) + 3 = 2 + 4 * k + 5 by omega] at h
      have h2_div : ∀ k ≥ M', (sequence R u (2 + 4 * k + 2)).gcd (2 + 4 * k + 4) = 2 := by
        intro k hk
        have h0g := h0_add k hk
        have ha0_odd : sequence R u (2 + 4 * k) % 2 = 1 := by
          by_contra hpar
          have h2a : 2 ∣ sequence R u (2 + 4 * k) := Nat.dvd_of_mod_eq_zero (by omega)
          have h2m : 2 ∣ 2 + 4 * k + 2 := Nat.dvd_of_mod_eq_zero (by omega)
          have h2g : 2 ∣ (sequence R u (2 + 4 * k)).gcd (2 + 4 * k + 2) := Nat.dvd_gcd h2a h2m
          rw [h0g] at h2g
          omega
        have ha1 := add_step h0g
        have ha2 := add_step (R := R) (u := u) (m := 2 + 4 * k + 1) (by
          rw [show (2 + 4 * k + 1) + 2 = 2 + 4 * k + 3 by omega]; exact h1_add k hk)
        rw [show (2 + 4 * k + 1) + 1 = 2 + 4 * k + 2 by omega,
            show (2 + 4 * k + 1) + 2 = 2 + 4 * k + 3 by omega] at ha2
        have h2a : 2 ∣ sequence R u (2 + 4 * k + 2) := Nat.dvd_of_mod_eq_zero (by omega)
        have h2m : 2 ∣ 2 + 4 * k + 4 := Nat.dvd_of_mod_eq_zero (by omega)
        have h2g : 2 ∣ (sequence R u (2 + 4 * k + 2)).gcd (2 + 4 * k + 4) := Nat.dvd_gcd h2a h2m
        have hpos : 0 < (sequence R u (2 + 4 * k + 2)).gcd (2 + 4 * k + 4) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have hge2 := Nat.le_of_dvd hpos h2g
        have hlt3 := hM' (k + 1) (by omega)
        rw [show 4 * (k + 1) = 2 + 4 * k + 2 by omega,
            show 2 + 4 * k + 2 + 2 = 2 + 4 * k + 4 by omega] at hlt3
        omega
      exact no_step4_add_add_div2_add hR h0_add h1_add h2_div h3_add

end OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H3_R1
