import OMAStatements.S_oeis_a060765
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

open Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a060765.main := by
  intro n h p hp hpn
  obtain ⟨a, ha, largest⟩ := (n.divisors.filter (· < p)).exists_max_image id
    ⟨1, by simp [h.1.ne', hp.one_lt]⟩
  simp [h.1.ne'] at ha largest
  obtain ⟨han, hap⟩ := ha
  have ha0 := Nat.pos_of_dvd_of_pos han h.1
  have coprime := Nat.coprime_of_lt_prime ha0.ne' hap hp
  obtain ⟨m, hm⟩ := coprime.symm.mul_dvd_of_dvd_of_dvd han hpn
  have hm0 : 0 < m := by
    by_contra hz
    rw [show m = 0 by omega, mul_zero] at hm
    exact h.1.ne' hm
  have reverse {x y : ℕ} (hx : x ∣ n) (hy : y ∣ n) (hxy : x < y) : n / y < n / x :=
    (Nat.div_lt_div_left h.1.ne' hy hx).2 hxy
  have gap : n / a - n / p ∣ n := h.2 _ _ (Nat.div_dvd_of_dvd hpn)
    (Nat.div_dvd_of_dvd han) (reverse han hpn hap) fun d hd hlo hhi => by
      have hl : a < n / d := by
        simpa [Nat.div_div_self han h.1.ne'] using reverse hd (Nat.div_dvd_of_dvd han) hhi
      have hu : n / d < p := by
        simpa [Nat.div_div_self hpn h.1.ne'] using reverse (Nat.div_dvd_of_dvd hpn) hd hlo
      exact (not_le_of_gt hl) (largest _ (Nat.div_dvd_of_dvd hd) hu)
  have hqa : n / a = p * m := by rw [hm, mul_assoc, Nat.mul_div_cancel_left _ ha0]
  have hqp : n / p = a * m := by rw [hm, mul_comm a p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  -- Cancel the common quotient m from the divisibility of the reflected gap.
  rw [hqa, hqp, ← Nat.sub_mul, hm] at gap
  have gapDvd := Nat.dvd_of_mul_dvd_mul_right hm0 gap
  have gapOne := Nat.eq_one_of_dvd_coprimes (((Nat.coprime_sub_self_left hap.le).2 coprime).mul_right
    ((Nat.coprime_self_sub_left hap.le).2 coprime.symm)) dvd_rfl gapDvd
  rw [show p - 1 = a by omega, hqp]
  exact dvd_mul_right _ _
