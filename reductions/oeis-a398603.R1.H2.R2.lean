import OMAReductions.R_oeis_a398603_R1

-- Reduction oeis-a398603.R1.H2.R2 of step oeis-a398603.R1.H2
-- Credit: @EN1AK

namespace OMA.R_oeis_a398603_R1_H2_R2

open OMA.S_oeis_a398603

/-- Cancellation of an inert prime square in sums of two squares. -/
def H1 : Prop := ∀ r k : ℕ, r.Prime → r % 4 = 3 → r ∣ k → P1 k →
  r ^ 2 ∣ k ∧ P1 (k / r ^ 2)

/-- The normalized case: the distinguished square and the common difference
have no common inert prime factor. -/
def H2 : Prop := ∀ n, 38 ≤ n → ∀ m d t : ℕ, 0 < d → 4 ∣ d → m % 2 = 1 →
    d * (n - 1) ≤ m → (∀ i < n, P1 (m - d * i)) →
    (∃ i < n, m - d * i = t ^ 2) → (∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ p ∣ t) →
    (∀ r : ℕ, r.Prime → r % 4 = 3 → r ∣ t → ¬ r ∣ d) →
    ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D * (n - 1) ≤ M ∧ ∀ i < n, P2 (M - D * i)

theorem main : H1 → H2 → OMA.R_oeis_a398603_R1.H2 := by
  intro h1 h2 n hn m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d t hd h4 hodd hb hp hsq hnp
    by_cases hc : ∃ r : ℕ, r.Prime ∧ r % 4 = 3 ∧ r ∣ t ∧ r ∣ d
    · obtain ⟨r, hr, hr4, hrt, hrd⟩ := hc
      obtain ⟨i, hi, hsqi⟩ := hsq
      have hid : d * i ≤ m :=
        (Nat.mul_le_mul_left d (show i ≤ n - 1 by omega)).trans hb
      have hrm : r ∣ m := by
        rw [← Nat.sub_add_cancel hid]
        apply dvd_add
        · rw [hsqi]
          simpa [pow_two] using dvd_mul_of_dvd_left hrt t
        · exact dvd_mul_of_dvd_left hrd i
      have hr_all (j : ℕ) : r ∣ m - d * j :=
        Nat.dvd_sub hrm (dvd_mul_of_dvd_left hrd j)
      have hq : 0 < r ^ 2 := pow_pos (by omega : 0 < r) 2
      have hqm : r ^ 2 ∣ m := (h1 r m hr hr4 hrm (by simpa using hp 0 (by omega))).1
      have hqdi : r ^ 2 ∣ m - d * 1 :=
        (h1 r (m - d * 1) hr hr4 (hr_all 1) (hp 1 (by omega))).1
      have hdle : d ≤ m := by
        have hstep : d * 1 ≤ d * (n - 1) := Nat.mul_le_mul_left d (by omega)
        simpa using hstep.trans hb
      have hqd : r ^ 2 ∣ d := by
        have hdiff := Nat.dvd_sub hqm hqdi
        simpa only [Nat.mul_one, Nat.sub_sub_self hdle] using hdiff
      have hpdiv : ∀ j < n, P1 ((m - d * j) / r ^ 2) := fun j hj =>
        (h1 r (m - d * j) hr hr4 (hr_all j) (hp j hj)).2
      obtain ⟨M, hM⟩ := hqm
      obtain ⟨D, hD⟩ := hqd
      obtain ⟨T, hT⟩ := hrt
      subst m
      subst d
      subst t
      have hmpos : 0 < r ^ 2 * M :=
        (Nat.mul_pos hd (by omega : 0 < n - 1)).trans_le hb
      have hMpos : 0 < M := Nat.pos_of_ne_zero (fun h => by subst M; simp at hmpos)
      have hqgt : 1 < r ^ 2 := by nlinarith [hr.two_le]
      have hMlt : M < r ^ 2 * M := by
        simpa using Nat.mul_lt_mul_of_pos_right hqgt hMpos
      have hDpos : 0 < D := Nat.pos_of_ne_zero (fun h => by subst D; simp at hd)
      have hq4 : r ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hr4]
      have hD4 : 4 ∣ D := by
        apply Nat.dvd_of_mod_eq_zero
        have hmod := Nat.mod_eq_zero_of_dvd h4
        rw [Nat.mul_mod, hq4] at hmod
        simpa using hmod
      have hr2 : r % 2 = 1 := by omega
      have hq2 : r ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hr2]
      have hModd : M % 2 = 1 := by
        rw [Nat.mul_mod, hq2] at hodd
        simpa using hodd
      have hbound : D * (n - 1) ≤ M := by
        apply Nat.le_of_mul_le_mul_left (c := r ^ 2) _ hq
        simpa only [Nat.mul_assoc] using hb
      have hp' : ∀ j < n, P1 (M - D * j) := by
        intro j hj
        have hs := hpdiv j hj
        have heq : r ^ 2 * M - r ^ 2 * D * j = r ^ 2 * (M - D * j) := by
          rw [Nat.mul_sub, Nat.mul_assoc]
        rw [heq, Nat.mul_div_cancel_left _ hq] at hs
        exact hs
      have hsquare : ∃ j < n, M - D * j = T ^ 2 := by
        refine ⟨i, hi, Nat.eq_of_mul_eq_mul_left hq ?_⟩
        calc
          r ^ 2 * (M - D * i) = r ^ 2 * M - r ^ 2 * D * i := by
            rw [Nat.mul_sub, Nat.mul_assoc]
          _ = (r * T) ^ 2 := hsqi
          _ = r ^ 2 * T ^ 2 := by ring
      have hnp' : ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ p ∣ T := by
        intro p hp' hpmod hpT
        exact hnp p hp' hpmod (dvd_mul_of_dvd_right hpT r)
      obtain ⟨X, Y, hXY, hY, hboundY, hp2Y⟩ :=
        ih M hMlt D T hDpos hD4 hModd hbound hp' hsquare hnp'
      exact ⟨X, Y, hXY.trans (Nat.le_mul_of_pos_left M hq), hY, hboundY, hp2Y⟩
    · push_neg at hc
      exact h2 n hn m d t hd h4 hodd hb hp hsq hnp hc

end OMA.R_oeis_a398603_R1_H2_R2
