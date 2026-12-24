import OMAReductions.R_oeis_a262922_R3_H2_R2_H1_R1

-- Reduction oeis-a262922.R3.H2.R2.H1.R1.H1.R1 of step oeis-a262922.R3.H2.R2.H1.R1.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H2_R2_H1_R1_H1_R1

open OMA.S_oeis_a262922

/-- No tail can have every even index divide by `2` and every odd index add:
`2 * e(k+1) = e(k)` forces `a(2*k) = 4*k + 2*R - 2` eventually, giving `a(2*k+1) = 2*k + 3`
for `R = 4` and `2*(R-3) ∣ gcd(a(2*k), 2*k+2)` when `(R-3) ∣ (k+1)` for `R ≥ 5`. -/
private theorem no_even_div2_odd_add {R u M : ℕ} (hR : 4 ≤ R)
    (heven : ∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) = 2)
    (hodd : ∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) :
    False := by
  have hstep1 : ∀ k ≥ M, 2 * sequence R u (2 * k + 1) = sequence R u (2 * k) := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 2 := heven k hk
    have hdvd : 2 ∣ sequence R u (2 * k) := by
      have h := Nat.gcd_dvd_left (sequence R u (2 * k)) (2 * k + 2)
      rwa [hg] at h
    have hval : sequence R u (2 * k + 1) = sequence R u (2 * k) / 2 := by
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k)]
      rw [if_neg (by omega), hg]
    rw [hval]
    exact Nat.mul_div_cancel' hdvd
  have hstep2 : ∀ k ≥ M,
      sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) = 1 := hodd k hk
    have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
    rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
    rw [hmod, if_pos hg]
  let e : ℕ → ℤ := fun k => (sequence R u (2 * k) : ℤ) - (4 * (k : ℤ) + 2 * (R : ℤ) - 2)
  have hrec : ∀ k ≥ M, 2 * e (k + 1) = e k := by
    intro k hk
    have h1 := hstep1 k hk
    have h2 := hstep2 k hk
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    dsimp only [e]
    rw [hidx]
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
  have hge_K : ∀ k ≥ K, sequence R u (2 * k) = 4 * k + 2 * R - 2 := by
    intro k hk
    have hzero : e k = 0 := by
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
    dsimp only [e] at hzero
    omega
  by_cases hR4 : R = 4
  · have h1 := hstep1 K (by dsimp [K]; omega)
    have haK := hge_K K le_rfl
    have hg := hodd K (by dsimp [K]; omega)
    have hval : sequence R u (2 * K + 1) = 2 * K + 3 := by omega
    rw [hval, Nat.gcd_self] at hg
    omega
  · let r : ℕ := (K + 1) % (R - 3)
    let k : ℕ := K + ((R - 3) - r)
    have hk_ge : K ≤ k := by dsimp [k]; omega
    have hdvdk : R - 3 ∣ k + 1 := by
      have hdm : K + 1 = (R - 3) * ((K + 1) / (R - 3)) + r := (Nat.div_add_mod (K + 1) (R - 3)).symm
      have hr_le : r ≤ R - 3 := le_of_lt (Nat.mod_lt _ (by omega))
      refine ⟨(K + 1) / (R - 3) + 1, ?_⟩
      dsimp only [k]
      calc K + (R - 3 - r) + 1 = K + 1 + (R - 3 - r) := by omega
        _ = (R - 3) * ((K + 1) / (R - 3)) + r + (R - 3 - r) := by congr 1
        _ = (R - 3) * ((K + 1) / (R - 3)) + (r + (R - 3 - r)) := by omega
        _ = (R - 3) * ((K + 1) / (R - 3)) + (R - 3) := by rw [Nat.add_sub_of_le hr_le]
        _ = (R - 3) * ((K + 1) / (R - 3) + 1) := by ring
    have hdm : 2 * (R - 3) ∣ 2 * k + 2 := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this]
      exact Nat.mul_dvd_mul_left 2 hdvdk
    have hda : 2 * (R - 3) ∣ sequence R u (2 * k) := by
      rw [hge_K k hk_ge, show 4 * k + 2 * R - 2 = 2 * (2 * k + 2) + 2 * (R - 3) by omega]
      exact dvd_add (dvd_mul_of_dvd_right hdm 2) (dvd_refl _)
    have hdg : 2 * (R - 3) ∣ Nat.gcd (sequence R u (2 * k)) (2 * k + 2) := Nat.dvd_gcd hda hdm
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 2 := heven k (by dsimp [K] at hk_ge; omega)
    rw [hg] at hdg
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hdg
    omega

/-- Even moduli hit `gcd ≥ 3` infinitely often under the alternating `T = 2` tail. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    (∀ k ≥ N,
      ((sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 ∧
          sequence R u (2 * k + 2) < sequence R u (2 * k + 4)) ∧
        ((sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 ∨
          sequence R u (2 * k + 3) ≤ sequence R u (2 * k + 1))) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    False

/-- All sufficiently large even moduli have `gcd ≤ 2` and add infinitely often. -/
def H2 : Prop :=
  ∀ (R u N M : ℕ), 4 ≤ R → 0 < u → N ≤ M →
    (∀ k ≥ N,
      ((sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 ∧
          sequence R u (2 * k + 2) < sequence R u (2 * k + 4)) ∧
        ((sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 ∨
          sequence R u (2 * k + 3) ≤ sequence R u (2 * k + 1))) →
    (∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≤ 2) →
    (∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 1) →
    False

/-- Split on whether even moduli hit `gcd ≥ 3` infinitely often, and if bounded by `2`,
whether they add infinitely often; the all-div-2 case is closed by `no_even_div2_odd_add`. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2_H1_R1.H1 := by
  intro h1 h2 R u N hR hu htail
  by_cases hge3 : ∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)
  · exact h1 R u N hR hu htail hge3
  · push Not at hge3
    obtain ⟨M, hNM, hM⟩ := hge3
    have hle2 : ∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≤ 2 := fun k hk => by
      have := hM k hk; omega
    by_cases hadd : ∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 1
    · exact h2 R u N M hR hu hNM htail hle2 hadd
    · push Not at hadd
      obtain ⟨M', hMM', hM'⟩ := hadd
      have hdiv2 : ∀ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 2 := by
        intro k hk
        have hpos : 0 < (sequence R u (2 * k)).gcd (2 * k + 2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have hne1 := hM' k hk
        have hle := hle2 k (by omega)
        omega
      exact no_even_div2_odd_add hR hdiv2 (fun k hk => (htail k (by omega)).1.1)

end OMA.R_oeis_a262922_R3_H2_R2_H1_R1_H1_R1
