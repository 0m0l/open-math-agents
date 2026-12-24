import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
The reciprocal gap bounds the least prime outside a prefix.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1

open Finset

-- Bound the least denominator outside a given subset.
private theorem next_le (P Q : Finset ℕ) (m p : ℕ) (hm : 0 < m)
    (hP : ∀ q ∈ P, 2 ≤ q) (hQP : Q ⊆ P) (hp : p ∈ P \ Q)
    (hmin : ∀ q ∈ P \ Q, p ≤ q)
    (hs : (∑ q ∈ P, (∏ t ∈ P, t) / q) = (∏ t ∈ P, t) * m + 1) :
    let a := ∏ t ∈ Q, t
    let g := a * m - ∑ t ∈ Q, a / t
    0 < g ∧ p * g < (P \ Q).card * a := by
  let R := P \ Q
  let a := ∏ q ∈ Q, q
  let b := ∏ q ∈ R, q
  let n := ∏ q ∈ P, q
  let C := ∑ q ∈ Q, a / q
  let D := ∑ q ∈ R, n / q
  have ha : 0 < a := prod_pos fun q hq => lt_of_lt_of_le (Nat.zero_lt_two) (hP q (hQP hq))
  have hb : 0 < b := prod_pos fun q hq =>
    lt_of_lt_of_le (Nat.zero_lt_two) (hP q (mem_sdiff.mp hq).1)
  have hba : b * a = n := prod_sdiff hQP
  have hdvd : p ∣ b := dvd_prod_of_mem id hp
  have hbp : p * (b / p) = b := Nat.mul_div_cancel' hdvd
  have hbpPos : 0 < b / p := by
    apply Nat.pos_of_ne_zero
    intro he
    simp [he] at hbp
    exact hb.ne' hbp.symm
  have hnp : n / p = a * (b / p) := by
    rw [← hba, mul_comm b a, Nat.mul_div_assoc _ hdvd]
  have haD : a ≤ D := by
    calc
      a ≤ a * (b / p) := by simpa using Nat.mul_le_mul_left a hbpPos
      _ = n / p := hnp.symm
      _ ≤ D := single_le_sum (fun _ _ => Nat.zero_le _) hp
  have hsplit : b * C + D = b * (a * m) + 1 := by
    have hleft : (∑ q ∈ Q, n / q) = b * C := by
      rw [show C = ∑ q ∈ Q, a / q from rfl, mul_sum]
      refine sum_congr rfl fun q hq => ?_
      have hdiv : q ∣ a := dvd_prod_of_mem id hq
      rw [← hba, Nat.mul_div_assoc _ hdiv]
    have he := sum_sdiff hQP (f := fun q => n / q)
    change D + (∑ q ∈ Q, n / q) = ∑ q ∈ P, n / q at he
    change (∑ q ∈ P, n / q) = n * m + 1 at hs
    rw [hleft, hs, ← hba, mul_assoc, add_comm D] at he
    exact he
  have hC : C < a * m := by
    by_contra! hC
    have hge := Nat.mul_le_mul_left b hC
    have hD : D = 1 := by omega
    have ha1 : a = 1 := by omega
    have hQempty : Q = ∅ := by
      by_contra hQ
      obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hQ
      have hdiv : q ∣ a := dvd_prod_of_mem id hq
      rw [ha1] at hdiv
      have he := Nat.dvd_one.mp hdiv
      have := hP q (hQP hq)
      omega
    have hC0 : C = 0 := by simp [C, hQempty]
    rw [hC0, ha1, one_mul] at hC
    exact (Nat.not_le_of_lt hm) hC
  let g := a * m - C
  have hg : 0 < g := Nat.sub_pos_of_lt hC
  have hbg : b * g + 1 = D := by
    change b * (a * m - C) + 1 = D
    rw [Nat.mul_sub_left_distrib]
    omega
  have hupper : D ≤ R.card * (n / p) := by
    calc
      D ≤ ∑ _ ∈ R, n / p := sum_le_sum fun q hq => Nat.div_le_div_left (hmin q hq)
        (lt_of_lt_of_le (Nat.zero_lt_two) (hP p (mem_sdiff.mp hp).1))
      _ = _ := by simp
  have hfinal : (p * g) * (b / p) < (R.card * a) * (b / p) := by
    calc
      _ = (p * (b / p)) * g := by ring
      _ = b * g := congrArg (· * g) hbp
      _ < D := by omega
      _ ≤ R.card * (n / p) := hupper
      _ = _ := by rw [hnp, mul_assoc]
  exact ⟨hg, Nat.lt_of_mul_lt_mul_right hfinal⟩

theorem bound : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  next_le

end OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1.bound
