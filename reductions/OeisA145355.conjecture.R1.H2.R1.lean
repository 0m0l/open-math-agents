import OMAReductions.R_OeisA145355_conjecture_R1
import Mathlib.Data.Nat.Sqrt

-- Reduction OeisA145355.conjecture.R1.H2.R1 of step OeisA145355.conjecture.R1.H2
-- Credit: @Alewawa

/-!
# Upper square gaps for factorials

For `n ≥ 4`, compare `n! / 4` with the product of its integer square root
and the successor of that root.
-/

namespace OMA.R_OeisA145355_conjecture_R1_H2_R1

/-- A uniform gap estimate at the next square above `n! / 4` in the even-root case. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, 4 ≤ n →
    let m : ℤ := (n.factorial / 4 : ℕ)
    let a : ℤ := (n.factorial / 4).sqrt
    a * (a + 1) < m →
    a + 1 ≤ (A : ℤ) * ((a + 1) ^ 2 - m)

/-- A uniform estimate for the shifted gap to `a * (a + 1)` in the odd-root case. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 4 ≤ n →
    let m : ℤ := (n.factorial / 4 : ℕ)
    let a : ℤ := (n.factorial / 4).sqrt
    m ≤ a * (a + 1) →
    a + 1 ≤ (B : ℤ) * (a * (a + 1) - m + 1)

private theorem bound_from_first_square {N q r C : ℤ}
    (hq : 0 ≤ q) (hprev : (q - 1) ^ 2 ≤ N) (hnext : N < q ^ 2)
    (hC : 1 ≤ C) (hbound : q ≤ C * (q ^ 2 - N)) (hr : N < r ^ 2) :
    r ≤ C * (r ^ 2 - N) := by
  have hgap : 0 ≤ r ^ 2 - N := by omega
  by_cases hr0 : r ≤ 0
  · exact hr0.trans (mul_nonneg (by omega) hgap)
  have hqr : q ≤ r := by
    by_contra! h
    have hp := mul_nonneg (show 0 ≤ q - 1 - r by omega)
      (show 0 ≤ q - 1 + r by omega)
    nlinarith only [hp, hprev, hr]
  rcases eq_or_lt_of_le hqr with heq | hlt
  · simpa [heq] using hbound
  have hp := mul_nonneg (show 0 ≤ r - q - 1 by omega)
    (show 0 ≤ r + q by omega)
  have hlarge : r ≤ r ^ 2 - N := by nlinarith only [hp, hq, hnext]
  calc
    r ≤ r ^ 2 - N := hlarge
    _ = 1 * (r ^ 2 - N) := (one_mul _).symm
    _ ≤ C * (r ^ 2 - N) := mul_le_mul_of_nonneg_right hC hgap

theorem main : H1 → H2 → OMA.R_OeisA145355_conjecture_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let U : ℕ := 2 * (A + B) + 1
  let C : ℤ := U
  have hC : 1 ≤ C := by
    dsimp [C, U]
    omega
  have hCA : 2 * (A : ℤ) ≤ C := by
    dsimp [C, U]
    omega
  have hCB : 2 * (B : ℤ) ≤ C := by
    dsimp [C, U]
    omega
  refine ⟨U, ?_⟩
  intro n hn r hr
  change r ≤ C * (r ^ 2 - (n.factorial : ℤ))
  by_cases hn4 : 4 ≤ n
  · let m : ℤ := (n.factorial / 4 : ℕ)
    let a : ℤ := (n.factorial / 4).sqrt
    have hdvd : 4 ∣ n.factorial := Nat.dvd_factorial (by decide) hn4
    have hfac : 4 * m = (n.factorial : ℤ) := by
      dsimp only [m]
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have ha : 0 ≤ a := Int.natCast_nonneg _
    have hlo : a ^ 2 ≤ m := by
      dsimp only [a, m]
      exact_mod_cast Nat.sqrt_le' (n.factorial / 4)
    have hhi : m < (a + 1) ^ 2 := by
      dsimp only [a, m]
      exact_mod_cast Nat.lt_succ_sqrt' (n.factorial / 4)
    rcases lt_or_ge (a * (a + 1)) m with heven | hodd
    · let q : ℤ := 2 * (a + 1)
      have hstep : a * (a + 1) + 1 ≤ m := by omega
      have hprev : (q - 1) ^ 2 ≤ (n.factorial : ℤ) := by
        dsimp only [q]
        nlinarith only [hfac, hstep]
      have hnext : (n.factorial : ℤ) < q ^ 2 := by
        dsimp only [q]
        nlinarith only [hfac, hhi]
      have hb : a + 1 ≤ (A : ℤ) * ((a + 1) ^ 2 - m) := hA n hn4 heven
      apply bound_from_first_square (q := q) (by dsimp [q]; omega) hprev hnext hC ?_ hr
      calc
        q ≤ (2 * (A : ℤ)) * ((a + 1) ^ 2 - m) := by
          dsimp only [q]
          linarith only [hb]
        _ ≤ (2 * (A : ℤ)) * (q ^ 2 - (n.factorial : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp only [q]
          nlinarith only [hfac, hhi]
        _ ≤ C * (q ^ 2 - (n.factorial : ℤ)) :=
          mul_le_mul_of_nonneg_right hCA (by omega)
    · let q : ℤ := 2 * a + 1
      have hprev : (q - 1) ^ 2 ≤ (n.factorial : ℤ) := by
        dsimp only [q]
        nlinarith only [hfac, hlo]
      have hnext : (n.factorial : ℤ) < q ^ 2 := by
        dsimp only [q]
        nlinarith only [hfac, hodd]
      have hb : a + 1 ≤ (B : ℤ) * (a * (a + 1) - m + 1) := hB n hn4 hodd
      apply bound_from_first_square (q := q) (by dsimp [q]; omega) hprev hnext hC ?_ hr
      calc
        q ≤ (2 * (B : ℤ)) * (a * (a + 1) - m + 1) := by
          dsimp only [q]
          linarith only [hb]
        _ ≤ (2 * (B : ℤ)) * (q ^ 2 - (n.factorial : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp only [q]
          nlinarith only [hfac, hodd]
        _ ≤ C * (q ^ 2 - (n.factorial : ℤ)) :=
          mul_le_mul_of_nonneg_right hCB (by omega)
  · interval_cases n <;> norm_num [Nat.factorial] at hr ⊢
    · apply bound_from_first_square (q := 2) (by norm_num) (by norm_num) (by norm_num) hC ?_ hr
      norm_num
      omega
    · apply bound_from_first_square (q := 3) (by norm_num) (by norm_num) (by norm_num) hC ?_ hr
      norm_num
      omega

end OMA.R_OeisA145355_conjecture_R1_H2_R1
