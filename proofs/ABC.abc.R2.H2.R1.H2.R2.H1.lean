import OMAReductions.R_ABC_abc_R2_H2_R1_H2_R2
import Mathlib

namespace RadQuartic

lemma one_le_rad (n : ℕ) : 1 ≤ ABC.radical n := by
  unfold ABC.radical
  exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le

lemma rad_le_self {n : ℕ} (hn : n ≠ 0) : ABC.radical n ≤ n := by
  unfold ABC.radical
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
  first
    | exact Nat.prod_primeFactors_dvd n
    | simpa using Nat.prod_primeFactors_dvd n

lemma rad_mul_le (a b : ℕ) : ABC.radical (a * b) ≤ ABC.radical a * ABC.radical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]
    calc ABC.radical 0 = ABC.radical 0 * 1 := (mul_one _).symm
      _ ≤ ABC.radical 0 * ABC.radical b := Nat.mul_le_mul_left _ (one_le_rad b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]
    calc ABC.radical 0 = 1 * ABC.radical 0 := (one_mul _).symm
      _ ≤ ABC.radical a * ABC.radical 0 := Nat.mul_le_mul_right _ (one_le_rad a)
  unfold ABC.radical
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  have h := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
  have h1 : 1 ≤ (a.primeFactors ∩ b.primeFactors).prod id :=
    Finset.one_le_prod' fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
  calc (a.primeFactors ∪ b.primeFactors).prod id
      ≤ (a.primeFactors ∪ b.primeFactors).prod id * (a.primeFactors ∩ b.primeFactors).prod id := by
        first
          | exact Nat.le_mul_of_pos_right _ h1
          | exact Nat.le_mul_of_pos_right h1
          | nlinarith
    _ = a.primeFactors.prod id * b.primeFactors.prod id := h

lemma diff16 (u v : ℕ) (huv : u < v) :
    v ^ 16 - u ^ 16 = (v ^ 4 - u ^ 4) * ((v ^ 4 + u ^ 4) * (v ^ 8 + u ^ 8)) := by
  have hb : u ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left huv.le 4
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hb
  have e16v : v ^ 16 = (v ^ 4) ^ 4 := by ring
  have e16u : u ^ 16 = (u ^ 4) ^ 4 := by ring
  have e8v : v ^ 8 = (v ^ 4) ^ 2 := by ring
  have e8u : u ^ 8 = (u ^ 4) ^ 2 := by ring
  rw [e16v, e16u, e8v, e8u, hc]
  generalize u ^ 4 = b
  rw [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

lemma cofactor_le (u v : ℕ) (huv : u < v) :
    (v ^ 4 + u ^ 4) * (v ^ 8 + u ^ 8) ≤ 4 * v ^ 12 := by
  have h1 : u ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left huv.le 4
  have h2 : u ^ 8 ≤ v ^ 8 := Nat.pow_le_pow_left huv.le 8
  have g1 : v ^ 4 + u ^ 4 ≤ 2 * v ^ 4 := by
    rw [two_mul]; exact Nat.add_le_add_left h1 _
  have g2 : v ^ 8 + u ^ 8 ≤ 2 * v ^ 8 := by
    rw [two_mul]; exact Nat.add_le_add_left h2 _
  calc (v ^ 4 + u ^ 4) * (v ^ 8 + u ^ 8) ≤ (2 * v ^ 4) * (2 * v ^ 8) := Nat.mul_le_mul g1 g2
    _ = 4 * v ^ 12 := by ring

end RadQuartic

theorem OMA.solution : OMA.R_ABC_abc_R2_H2_R1_H2_R2.H1 := by
  unfold OMA.R_ABC_abc_R2_H2_R1_H2_R2.H1
  intro u v huv
  have hv0 : 0 < v := by omega
  have p4 : 0 < v ^ 4 := pow_pos hv0 4
  have p8 : 0 < v ^ 8 := pow_pos hv0 8
  have hyz0 : (v ^ 4 + u ^ 4) * (v ^ 8 + u ^ 8) ≠ 0 :=
    (Nat.mul_pos (by omega) (by omega)).ne'
  rw [RadQuartic.diff16 u v huv]
  calc ABC.radical ((v ^ 4 - u ^ 4) * ((v ^ 4 + u ^ 4) * (v ^ 8 + u ^ 8)))
      ≤ ABC.radical (v ^ 4 - u ^ 4) * ABC.radical ((v ^ 4 + u ^ 4) * (v ^ 8 + u ^ 8)) :=
        RadQuartic.rad_mul_le _ _
    _ ≤ ABC.radical (v ^ 4 - u ^ 4) * (4 * v ^ 12) :=
        Nat.mul_le_mul_left _ ((RadQuartic.rad_le_self hyz0).trans (RadQuartic.cofactor_le u v huv))
    _ = 4 * v ^ 12 * ABC.radical (v ^ 4 - u ^ 4) := Nat.mul_comm _ _
