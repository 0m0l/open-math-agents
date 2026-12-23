import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2

-- Credit: @Takagi-Masao
-- Reduction `oeis-a262922.R1.H2.R1.H2.R2.H3.R1`: splits the last open leaf of the R2 route.
--
-- `H3` of `oeis-a262922.R1.H2.R1.H2.R2` says: a reset exists that is preceded neither by `R`
-- division lanes nor by the minimal excursion (flat adding lane, adding lane, `R-1` division
-- lanes).  `least_flat_next_reset_is_bad` shows that the first reset after a least-valued flat
-- lane is such a reset, so the leaf is about one excursion that starts at a least-valued flat
-- lane `x0` (value `c`) and ends at the first reset `x` after it.
--
-- Two parameters of that excursion are split here.
--
-- * the value `c` of the least flat lane.  For `c = 1` the excursion is the one the `D = 8`,
--   `D = 12`, parity and `no_two_seven_lanes` machinery was built for, and
--   `one_value_no_full_trail` shows that its trailing run of division lanes has length at
--   most `R - 2`.  For `c ≥ 2` nothing of that machinery applies.
-- * for `c ≥ 2`, the lane `x - R` at distance `R` before the bad reset `x`.  Since the reset
--   is bad, the trailing run of division lanes has length at most `R - 1`, so that lane is
--   an adding lane (trailing run of exactly `R - 1` division lanes), a division lane
--   (trailing run of at most `R - 2` division lanes), or a reset lane itself (two resets at
--   distance `R`).

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

/-- **H1 — the least flat value is one.**

All the data of `oeis-a262922.R1.H2.R1.H2.R2.H3`, plus: a least-valued flat lane has value
`1`.  By `one_value_no_full_trail` the trailing run of division lanes before the bad reset
then has at most `R - 2` lanes. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g))) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      sequence R u (N+x0) = 1) →
    Even T → False

/-- **H2 — the least flat value is at least two, and the lane at distance `R` before the bad
reset adds.**  The trailing run of division lanes before that reset has length exactly
`R - 1`; this is the case in which the minimal excursion (excluded by `min_excursion_false`)
is the smallest possible shape, and in which an excursion with two adding lanes forces the
flat value to be the distance of the second adding lane. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g)) ∧
      (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1)) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      2 ≤ sequence R u (N+x0)) →
    Even T → False

/-- **H3 — the least flat value is at least two, and the lane at distance `R` before the bad
reset divides.**  The trailing run of division lanes before that reset has length at most
`R - 2`. -/
def H3 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g)) ∧
      (∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = g)) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      2 ≤ sequence R u (N+x0)) →
    Even T → False

/-- **H4 — the least flat value is at least two, and the lane at distance `R` before the bad
reset is itself a reset.**  Two resets at distance `R`. -/
def H4 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g)) ∧
      (0 < (d (x-R)).val ∧ (d (x-R+1)).val = 0 ∧
        T * sequence R u (N+(x-R)) = (d (x-R)).val * (N+(x-R)+2))) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      2 ≤ sequence R u (N+x0)) →
    Even T → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a262922_R1_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 R u T N d hR hu hT hper haff hdp ⟨hdiv, hbad⟩ hEven
  have hbad' := hbad
  obtain ⟨x, hx1, hx2, hx3, hxR, hnot1, hnot2⟩ := hbad'
  obtain ⟨x0, hx0, hx0add, hx0min⟩ := A262922.ResetLag.flat_add_min
    (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hu hper haff ⟨x+1, hx2⟩
  by_cases hc : sequence R u (N+x0) = 1
  · exact h1 R u T N d hR hu hT hper haff hdp ⟨hdiv, hbad⟩ ⟨x0, hx0, hx0min, hc⟩ hEven
  · have hcpos : 0 < sequence R u (N+x0) := positive hu R (N+x0)
    have hc2 : 2 ≤ sequence R u (N+x0) := by omega
    have hleast : ∃ x0, (d x0).val = 0 ∧
        (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
        2 ≤ sequence R u (N+x0) := ⟨x0, hx0, hx0min, hc2⟩
    rcases lane_trichotomy hper haff hu (x-R) with ⟨g, hg⟩ | hres
    · by_cases hg1 : g = 1
      · refine h2 R u T N d hR hu hT hper haff hdp ⟨hdiv, ?_⟩ hleast hEven
        exact ⟨x, hx1, hx2, hx3, hxR, hnot1, hnot2, fun k => (hg k).trans hg1⟩
      · have hgpos : 0 < g := by
          have h0 := hg 0
          simp only [zero_mul, add_zero] at h0
          have hpos : 0 < (sequence R u (N+(x-R)+0*T)).gcd (N+(x-R)+0*T+2) :=
            Nat.gcd_pos_of_pos_right _ (by omega)
          simp only [zero_mul, add_zero] at hpos
          rw [h0] at hpos
          exact hpos
        refine h3 R u T N d hR hu hT hper haff hdp ⟨hdiv, ?_⟩ hleast hEven
        exact ⟨x, hx1, hx2, hx3, hxR, hnot1, hnot2, g, by omega, hg⟩
    · refine h4 R u T N d hR hu hT hper haff hdp ⟨hdiv, ?_⟩ hleast hEven
      exact ⟨x, hx1, hx2, hx3, hxR, hnot1, hnot2, hres⟩

end OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1

-- recheck after checker-side FAULT (HTTP 429 during first run)
