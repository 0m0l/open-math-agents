import OMAReductions.R_oeis_a039508_R1_H2_R1
import Mathlib

/-! Stopping time `19` for the `3x + 5` map on the classes `x = 4096 q + r`: `simp` runs the
nineteen steps symbolically, giving `2187 q + c < 4096 q + r`. -/

private lemma T_ev {A B : ℕ} (hA : A % 2 = 0) (hB : B % 2 = 0) (q : ℕ) :
    OMA.S_oeis_a039508.T (A * q + B) = A / 2 * q + B / 2 := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hA
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hB
  subst ha
  subst hb
  unfold OMA.S_oeis_a039508.T
  have hm : ((2*a)*q + 2*b) % 2 = 0 := by
    rw [show (2*a)*q + 2*b = 2*(a*q+b) by ring]
    exact Nat.mul_mod_right 2 (a*q+b)
  rw [if_pos hm]
  have h1 : (2*a)/2 = a := by omega
  have h2 : (2*b)/2 = b := by omega
  rw [h1, h2, show (2*a)*q + 2*b = 2*(a*q+b) by ring]
  exact Nat.mul_div_right (a*q+b) (m := 2) (by norm_num)

private lemma T_od {A B : ℕ} (hA : A % 2 = 0) (hB : B % 2 = 1) (q : ℕ) :
    OMA.S_oeis_a039508.T (A * q + B) = (3 * A) * q + (3 * B + 5) := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hA
  obtain ⟨c, hc⟩ : ∃ c, B = 2*c + 1 := ⟨B/2, by omega⟩
  subst ha
  subst hc
  unfold OMA.S_oeis_a039508.T
  have hm : ((2*a)*q + (2*c+1)) % 2 = 1 := by
    rw [show (2*a)*q + (2*c+1) = 2*(a*q+c)+1 by ring, Nat.add_mod, Nat.mul_mod_right]
  rw [if_neg (by rw [hm]; decide)]
  ring

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R1.H1 := by
  intro x _ _ hr
  refine ⟨19, Or.inl ?_⟩
  rw [show x = 4096 * (x / 4096) + x % 4096 by omega]
  generalize x / 4096 = q
  generalize x % 4096 = r at hr ⊢
  fin_cases hr <;> simp [Function.iterate_succ_apply', T_ev, T_od] <;> omega
