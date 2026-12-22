import OMAReductions.R_oeis_a186253_R1

namespace OMA.R_oeis_a186253_R1_H2_R1

open OMA.S_oeis_a186253
open OMA.R_oeis_a186253_R1

/-- Proper drops with `d = 3` in the small-countdown regime `w^2 < N`
(with `N` odd and `3 ∤ N`). -/
def H1 : Prop := ∀ k : ℕ,
  let d := Nat.gcd (v k) (k + 1)
  let w := v k - d
  let N := k + 2 + w
  d = 3 → 3 < v k → ¬N.Prime → Odd N → ¬(3 ∣ N) → w * w < N → N.minFac ≤ w

/-- Proper drops with prime `d > 3` in the small-countdown regime `w^2 < N`
(with `N` odd, `3 ∤ N`, `5 ∤ N`). -/
def H2 : Prop := ∀ k : ℕ,
  let d := Nat.gcd (v k) (k + 1)
  let w := v k - d
  let N := k + 2 + w
  3 < d → d.Prime → d < v k → ¬N.Prime → Odd N → ¬(3 ∣ N) → ¬(5 ∣ N) → w * w < N → N.minFac ≤ w

/-- Proper drops with composite `d > 3` in the small-countdown regime `w^2 < N`
(with `N` odd, `3 ∤ N`, `5 ∤ N`). -/
def H3 : Prop := ∀ k : ℕ,
  let d := Nat.gcd (v k) (k + 1)
  let w := v k - d
  let N := k + 2 + w
  3 < d → ¬d.Prime → d < v k → ¬N.Prime → Odd N → ¬(3 ∣ N) → ¬(5 ∣ N) → w * w < N → N.minFac ≤ w

lemma odd_sum_ge_two (k : ℕ) : Odd ((k + 2) + 1 + v (k + 2)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let j := k + 2
    change Odd (j + 1 + v j) at ih
    change Odd ((j + 1) + 1 + v (j + 1))
    by_cases h : v j = 0
    · rw [after_zero j h]
      exact ⟨j + 1, by omega⟩
    · have pos : 0 < v j := by omega
      have oddG := ih.of_dvd_nat (dvd_add (Nat.gcd_dvd_right (v j) (j + 1))
        (Nat.gcd_dvd_left (v j) (j + 1)))
      have h₁ := Nat.odd_iff.mp ih
      have h₂ := Nat.odd_iff.mp oddG
      have h₃ := Nat.gcd_le_left (j + 1) pos
      rw [after_positive j pos, Nat.odd_iff]
      omega

lemma two_le_k_of_proper_drop {k : ℕ}
    (hd_gt : 1 < Nat.gcd (v k) (k + 1)) (hd_lt : Nat.gcd (v k) (k + 1) < v k) :
    2 ≤ k := by
  by_contra hlt
  have hvk : 2 ≤ v k := by omega
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [show v 0 = 1 by decide] at hvk; omega
  · rw [show v 1 = 0 by decide] at hvk; omega

lemma d_dvd_w (k : ℕ) :
    Nat.gcd (v k) (k + 1) ∣ v k - Nat.gcd (v k) (k + 1) :=
  Nat.dvd_sub (Nat.gcd_dvd_left (v k) (k + 1)) (dvd_refl _)

lemma d_odd {k : ℕ}
    (hd_gt : 1 < Nat.gcd (v k) (k + 1)) (hd_lt : Nat.gcd (v k) (k + 1) < v k) :
    Odd (Nat.gcd (v k) (k + 1)) := by
  have hk : 2 ≤ k := two_le_k_of_proper_drop hd_gt hd_lt
  have hodd : Odd (k + 1 + v k) := by
    simpa [Nat.sub_add_cancel hk] using odd_sum_ge_two (k - 2)
  exact hodd.of_dvd_nat (dvd_add (Nat.gcd_dvd_right (v k) (k + 1))
    (Nat.gcd_dvd_left (v k) (k + 1)))

lemma odd_N {k : ℕ}
    (hd_gt : 1 < Nat.gcd (v k) (k + 1)) (hd_lt : Nat.gcd (v k) (k + 1) < v k) :
    Odd (k + 2 + (v k - Nat.gcd (v k) (k + 1))) := by
  have hk : 2 ≤ k := two_le_k_of_proper_drop hd_gt hd_lt
  have hodd_sum : Odd (k + 1 + v k) := by
    simpa [Nat.sub_add_cancel hk] using odd_sum_ge_two (k - 2)
  have hodd_d : Odd (Nat.gcd (v k) (k + 1)) := d_odd hd_gt hd_lt
  have h1 := Nat.odd_iff.mp hodd_sum
  have h2 := Nat.odd_iff.mp hodd_d
  rw [Nat.odd_iff]
  omega

lemma minFac_le_of_sq_ge {N w : ℕ} (hcomp : ¬N.Prime) (hN : 2 ≤ N) (hsq : N ≤ w * w) :
    N.minFac ≤ w := by
  have h1 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a186253_R1.H2 := by
  intro h1 h2 h3 k
  dsimp only
  set d := Nat.gcd (v k) (k + 1)
  set w := v k - d
  set N := k + 2 + w
  intro hd_gt hd_lt hcomp
  have hodd_d : Odd d := d_odd hd_gt hd_lt
  have hodd_N : Odd N := odd_N hd_gt hd_lt
  have hd_ge3 : 3 ≤ d := by
    have := Nat.odd_iff.mp hodd_d
    omega
  have hd_le_w : d ≤ w := Nat.le_of_dvd (by omega) (d_dvd_w k)
  by_cases hsq : N ≤ w * w
  · exact minFac_le_of_sq_ge hcomp (by omega) hsq
  · have hw_lt : w * w < N := by omega
    by_cases h3dvd : 3 ∣ N
    · have hmin : N.minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) h3dvd
      omega
    · by_cases hd3 : d = 3
      · exact h1 k hd3 (by omega) hcomp hodd_N h3dvd hw_lt
      · have hd_gt3 : 3 < d := by omega
        have hd_ge5 : 5 ≤ d := by
          have := Nat.odd_iff.mp hodd_d
          omega
        by_cases h5dvd : 5 ∣ N
        · have hmin : N.minFac ≤ 5 := Nat.minFac_le_of_dvd (by decide) h5dvd
          omega
        · by_cases hp : d.Prime
          · exact h2 k hd_gt3 hp hd_lt hcomp hodd_N h3dvd h5dvd hw_lt
          · exact h3 k hd_gt3 hp hd_lt hcomp hodd_N h3dvd h5dvd hw_lt

end OMA.R_oeis_a186253_R1_H2_R1
