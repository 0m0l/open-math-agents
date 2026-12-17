import OMAReductions.R_oeis_a290203_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a290203_R2.H1 := by
  intro Q m k j hQ hkm hnd
  haveI : Fact Q.Prime := ⟨hQ⟩
  induction j generalizing m k with
  | zero => rw [pow_zero, Nat.mod_one, Nat.mod_one]
  | succ j ih =>
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := Q) (n := m) (k := k)
    have hcop : ¬ Q ∣ (m % Q).choose (k % Q) * (m / Q).choose (k / Q) := by
      intro hd
      apply hnd
      exact (Nat.modEq_zero_iff_dvd.mp ((hL.trans (Nat.modEq_zero_iff_dvd.mpr hd))))
    have h1 : ¬ Q ∣ (m % Q).choose (k % Q) := fun h => hcop (dvd_mul_of_dvd_left h _)
    have h2 : ¬ Q ∣ (m / Q).choose (k / Q) := fun h => hcop (dvd_mul_of_dvd_right h _)
    have hk1 : k % Q ≤ m % Q := by
      by_contra hlt
      push_neg at hlt
      exact h1 (by rw [Nat.choose_eq_zero_of_lt hlt]; exact dvd_zero _)
    have hk2 : k / Q ≤ m / Q := Nat.div_le_div_right hkm
    have h3 := ih (m / Q) (k / Q) hk2 h2
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul (x := m)]
    have := hQ.pos
    nlinarith
