import OMAReductions.R_oeis_a261302_R2

/-!
# A261302, reduction R2.H2.R1: predecessor unit-step exclusion and quadratic split

Any hypothetical full jump (`1 < a n` with `a n ∣ 2 * n + 1`) for `n > 100` satisfies:

* `3 ≤ a n` and `3 * a n ≤ 2 * n + 1` (since `2 * n + 1` is odd and `a n < 2 * n + 1`);
* `0 < a (n - 1)` (a full jump cannot occur immediately after a reset `a (n - 1) = 0`, because
  `2 * n - 1` and `2 * n + 1` are coprime);
* `Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1` and `a (n - 1) = a n + 1` (a full jump cannot
  occur immediately after any non-unit gcd jump, because the prior gcd divides `a n`, hence
  both `2 * n - 1` and `2 * n + 1`, forcing it to be `1`).

With these structural constraints proved outright, `OMA.R_oeis_a261302_R2.H2` splits cleanly into
two orthogonal regimes:

* `H1`: small-remainder full jumps (`a n ^ 2 ≤ 2 * n + 1`);
* `H2`: large-remainder / small-quotient full jumps (`2 * n + 1 < a n ^ 2`).
-/

namespace OMA.R_oeis_a261302_R2_H2_R1

open OMA.S_oeis_a261302 (a)

/-- Small-remainder regime: no full jump with `a n ^ 2 ≤ 2 * n + 1` after a unit-gcd step. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1)

/-- Large-remainder regime: no full jump with `2 * n + 1 < a n ^ 2` and odd quotient `≥ 3`
after a unit-gcd step. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 3 ≤ a n → 2 * n + 1 < a n ^ 2 →
    3 * a n ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1)

theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (2 * n + 1) := by
  rw [OMA.R_oeis_a261302_R2.recurrence n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  simp

theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n + 1) = 2 * n + 1 := by
  rw [OMA.R_oeis_a261302_R2.recurrence n hn, ha]
  simp only [Nat.cast_zero, Nat.gcd_zero_left, Int.zero_sub, Int.natAbs_neg,
    Int.natAbs_natCast]

theorem remainder_lt (n : ℕ) (hn : 1 ≤ n) : a n < 2 * n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · by_cases hz : a n = 0
      · rw [restart n hn' hz]
        omega
      · have hs := step n hn' (Nat.pos_of_ne_zero hz)
        have hp := ih hn'
        omega
    · have he : n = 0 := by omega
      subst n
      decide

theorem full_jump_odd_ge_three (n : ℕ) (hn : 1 ≤ n)
    (hx : 1 < a n) (hdvd : a n ∣ 2 * n + 1) :
    3 ≤ a n ∧ 3 * a n ≤ 2 * n + 1 := by
  obtain ⟨c, hc⟩ := hdvd
  have hlt := remainder_lt n hn
  have ha3 : 3 ≤ a n := by
    by_contra hlt3
    have h2 : a n = 2 := by omega
    rw [h2] at hc
    omega
  have hc3 : 3 ≤ c := by
    by_contra hltc
    have hcle : c ≤ 2 := by omega
    interval_cases c <;> omega
  have hmul : a n * 3 ≤ a n * c := Nat.mul_le_mul_left (a n) hc3
  exact ⟨ha3, by omega⟩

theorem full_jump_prev_pos (m : ℕ) (hm : 1 ≤ m)
    (hdvd : a (m + 1) ∣ 2 * (m + 1) + 1) :
    0 < a m := by
  by_contra hle
  have hz : a m = 0 := by omega
  have hr := restart m hm hz
  rw [hr] at hdvd
  have hshape : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  rw [hshape] at hdvd
  have htwo : 2 * m + 1 ∣ 2 := (Nat.dvd_add_right (dvd_refl (2 * m + 1))).mp hdvd
  have hle2 : 2 * m + 1 ≤ 2 := Nat.le_of_dvd (by decide) htwo
  omega

theorem full_jump_prev_unit (m : ℕ) (hm : 1 ≤ m)
    (hpos : 0 < a m) (hdvd : a (m + 1) ∣ 2 * (m + 1) + 1) :
    Nat.gcd (a m) (2 * m + 1) = 1 ∧ a m = a (m + 1) + 1 := by
  let g := Nat.gcd (a m) (2 * m + 1)
  have hs : a (m + 1) = a m - g := step m hm hpos
  have hg_dvd_am : g ∣ a m := Nat.gcd_dvd_left _ _
  have hg_dvd_prev : g ∣ 2 * m + 1 := Nat.gcd_dvd_right _ _
  have hg_dvd_next_a : g ∣ a (m + 1) := by
    rw [hs]
    exact Nat.dvd_sub hg_dvd_am (dvd_refl g)
  have hg_dvd_next : g ∣ 2 * (m + 1) + 1 := hg_dvd_next_a.trans hdvd
  have hshape : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  rw [hshape] at hg_dvd_next
  have htwo : g ∣ 2 := (Nat.dvd_add_right hg_dvd_prev).mp hg_dvd_next
  have hone : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left htwo m)).mp hg_dvd_prev
  have hg1 : g = 1 := Nat.dvd_one.mp hone
  have hle : g ≤ a m := Nat.gcd_le_left _ hpos
  rw [hg1] at hs hle
  exact ⟨hg1, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a261302_R2.H2 := by
  intro hsmall hlarge n hn hx hdvd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨ha3, h3a⟩ := full_jump_odd_ge_three (m + 1) (by omega) hx hdvd
  have hpos := full_jump_prev_pos m hm hdvd
  obtain ⟨hunit, hprev⟩ := full_jump_prev_unit m hm hpos hdvd
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  by_cases hsq : a (m + 1) ^ 2 ≤ 2 * (m + 1) + 1
  · exact hsmall (m + 1) hn ha3 hsq (by rw [hsub]; exact hprev) (by rw [hsub]; exact hunit) hdvd
  · exact hlarge (m + 1) hn ha3 (Nat.lt_of_not_ge hsq) h3a
      (by rw [hsub]; exact hprev) (by rw [hsub]; exact hunit) hdvd

end OMA.R_oeis_a261302_R2_H2_R1
