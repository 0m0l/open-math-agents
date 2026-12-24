import OMAReductions.R_oeis_a261301_R1_H2_R1

-- Reduction oeis-a261301.R1.H2.R1.H2.R1 of oeis-a261301.R1.H2.R1.H2.
-- Proves the global odd-diagonal invariant `∀ n ≥ 3, (n + a n) % 2 = 1`, which forces
-- every non-unit gcd step `g = gcd (a i) i > 1` to be odd (`g ≥ 3`), and splits the
-- remaining landing condition into `g = 3` (H1) and odd `g ≥ 5` (H2).

namespace OMA.R_oeis_a261301_R1_H2_R1_H2_R1

open OMA.S_oeis_a261301

private theorem positive_step {i : ℕ} (hi : 0 < i) (hx : 0 < a i) :
    a (i + 1) = a i - Nat.gcd (a i) i := by
  rw [a, if_neg hi.ne', ← Int.ofNat_sub (Nat.le_of_dvd hx (Nat.gcd_dvd_left (a i) i))]
  rfl

private theorem reset {i : ℕ} (hi : 0 < i) (zero : a i = 0) : a (i + 1) = i := by
  rw [a, if_neg hi.ne', zero]
  simp

private theorem odd_diag : ∀ n : ℕ, 3 ≤ n → (n + a n) % 2 = 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h2 : n = 2
    · subst h2
      have h3 : a (2 + 1) = 2 := by decide
      omega
    · have hn3 : 3 ≤ n := by omega
      have hodd := ih hn3
      by_cases hz : a n = 0
      · rw [reset (by omega) hz]
        omega
      · have hx : 0 < a n := by omega
        have hstep := positive_step (by omega) hx
        let g := Nat.gcd (a n) n
        have hg_le : g ≤ a n := Nat.le_of_dvd hx (Nat.gcd_dvd_left (a n) n)
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hx
        have hg_dvd_sum : g ∣ n + a n :=
          Nat.dvd_add (Nat.gcd_dvd_right (a n) n) (Nat.gcd_dvd_left (a n) n)
        have hg_odd : g % 2 = 1 := by
          by_contra h
          have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
          have h2s : 2 ∣ n + a n := h2g.trans hg_dvd_sum
          have hmod := Nat.mod_eq_zero_of_dvd h2s
          omega
        change a (n + 1) = a n - g at hstep
        omega

/-- Dominant odd-gcd landing regime: `gcd (a i) i = 3`. -/
def H1 : Prop := ∀ i k : ℕ, 3 ≤ i → 0 < k →
    Nat.gcd (a i) i = 3 → a i = (k + 1) * 3 →
    3000 < i + 1 + k * 3 → k * 3 < (i + 1 + k * 3).minFac → (i + 1 + k * 3).Prime

/-- Higher odd-gcd landing regime: odd `g ≥ 5`. -/
def H2 : Prop := ∀ i g k : ℕ, 3 ≤ i → 5 ≤ g → g % 2 = 1 → 0 < k →
    Nat.gcd (a i) i = g → a i = (k + 1) * g →
    3000 < i + 1 + k * g → k * g < (i + 1 + k * g).minFac → (i + 1 + k * g).Prime

theorem main : H1 → H2 → OMA.R_oeis_a261301_R1_H2_R1.H2 := by
  intro h3 h5 i g k hi hg hk hgcd hai hbig hbelow
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl
    · have h1 : a 1 = 1 := rfl
      nlinarith
    · have h2 : a 2 = 0 := by decide
      nlinarith
  have hodd : (i + a i) % 2 = 1 := odd_diag i hi3
  have hg_dvd_sum : g ∣ i + a i :=
    Nat.dvd_add (hgcd ▸ Nat.gcd_dvd_right (a i) i) (hgcd ▸ Nat.gcd_dvd_left (a i) i)
  have hg_odd : g % 2 = 1 := by
    by_contra h
    have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
    have h2s : 2 ∣ i + a i := h2g.trans hg_dvd_sum
    have hmod := Nat.mod_eq_zero_of_dvd h2s
    omega
  by_cases hg3 : g = 3
  · subst hg3
    exact h3 i k hi3 hk hgcd hai hbig hbelow
  · exact h5 i g k hi3 (by omega) hg_odd hk hgcd hai hbig hbelow

end OMA.R_oeis_a261301_R1_H2_R1_H2_R1
