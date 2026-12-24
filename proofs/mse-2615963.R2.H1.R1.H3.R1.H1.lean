import OMAReductions.R_mse_2615963_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R2_H1_R1_H3_R1_H1

lemma inv_formula_zmod16 {p : ℕ} (hp4 : p % 4 = 3) :
    (p : ZMod 16) * (-2 - (p : ZMod 16)) = 1 := by
  rw [← ZMod.natCast_mod p 16]
  have h16 : p % 16 = 3 ∨ p % 16 = 7 ∨ p % 16 = 11 ∨ p % 16 = 15 := by omega
  rcases h16 with h | h | h | h <;> rw [h] <;> decide

lemma prod_sum_zmod16 (s : Finset ℕ) (hs : ∀ p ∈ s, p % 4 = 3) :
    ∃ F : ZMod 16,
      (∏ p ∈ s, (p : ZMod 16)) =
        (-1 : ZMod 16) ^ s.card + (-1 : ZMod 16) ^ (s.card + 1) * (4 : ZMod 16) * F ∧
      (∑ p ∈ s, (p : ZMod 16)) = -(s.card : ZMod 16) + (4 : ZMod 16) * F := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨F, hprod, hsum⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have ha3 : a % 4 = 3 := hs a (Finset.mem_insert_self a s)
    have hf : ∃ f : ZMod 16, (a : ZMod 16) = -1 + (4 : ZMod 16) * f := by
      rw [← ZMod.natCast_mod a 16]
      have h16 : a % 16 = 3 ∨ a % 16 = 7 ∨ a % 16 = 11 ∨ a % 16 = 15 := by omega
      rcases h16 with h | h | h | h
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨2, by rw [h]; decide⟩
      · exact ⟨3, by rw [h]; decide⟩
      · exact ⟨0, by rw [h]; decide⟩
    obtain ⟨f, hfa⟩ := hf
    have h16_zero : (16 : ZMod 16) = 0 := by decide
    refine ⟨F + f, ?_, ?_⟩
    · rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hprod, hfa]
      rcases neg_one_pow_eq_or (ZMod 16) s.card with hc | hc
      · have hc1 : (-1 : ZMod 16) ^ (s.card + 1) = -1 := by rw [pow_succ, hc]; ring
        have hc2 : (-1 : ZMod 16) ^ (s.card + 1 + 1) = 1 := by rw [pow_succ, hc1]; ring
        rw [hc, hc1, hc2]
        linear_combination -f * F * h16_zero
      · have hc1 : (-1 : ZMod 16) ^ (s.card + 1) = 1 := by rw [pow_succ, hc]; ring
        have hc2 : (-1 : ZMod 16) ^ (s.card + 1 + 1) = -1 := by rw [pow_succ, hc1]; ring
        rw [hc, hc1, hc2]
        linear_combination f * F * h16_zero
    · rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hsum, hfa]
      push_cast
      ring

lemma sq_eq_one_zmod3 {m : ℕ} (h3 : m % 3 ≠ 0) : (m : ZMod 3) ^ 2 = 1 := by
  rw [← ZMod.natCast_mod m 3]
  have hcase : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcase with h | h <;> rw [h] <;> decide

end OMA.P_mse_2615963_R2_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R2_H1_R1_H3_R1.H1 := by
  intro n k hsqf hcard4 hall3 hk4 hsum
  have h16_zero : (16 : ZMod 16) = 0 := by decide
  have hprod_n : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsqf
  obtain ⟨F, hprod16, hsum16⟩ :=
    OMA.P_mse_2615963_R2_H1_R1_H3_R1_H1.prod_sum_zmod16 n.primeFactors hall3
  have hodd_card : Odd n.primeFactors.card := Nat.odd_iff.mpr (by omega)
  have heven_succ : Even (n.primeFactors.card + 1) := Nat.even_iff.mpr (by omega)
  rw [hodd_card.neg_one_pow, heven_succ.neg_one_pow, one_mul] at hprod16
  have hn16 : (n : ZMod 16) = -1 + (4 : ZMod 16) * F := by
    have hcast : ((∏ p ∈ n.primeFactors, p : ℕ) : ZMod 16) = (n : ZMod 16) := by rw [hprod_n]
    rw [Nat.cast_prod] at hcast
    rw [← hcast, hprod16]
  have hterm16 : ∀ p ∈ n.primeFactors,
      ((n / p : ℕ) : ZMod 16) = (n : ZMod 16) * (-2 - (p : ZMod 16)) := by
    intro p hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hmul : ((n / p : ℕ) : ZMod 16) * (p : ZMod 16) = (n : ZMod 16) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hp_dvd]
    have hinv := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H1.inv_formula_zmod16 (hall3 p hp)
    calc ((n / p : ℕ) : ZMod 16)
        = ((n / p : ℕ) : ZMod 16) * ((p : ZMod 16) * (-2 - (p : ZMod 16))) := by rw [hinv, mul_one]
      _ = (((n / p : ℕ) : ZMod 16) * (p : ZMod 16)) * (-2 - (p : ZMod 16)) := by ring
      _ = (n : ZMod 16) * (-2 - (p : ZMod 16)) := by rw [hmul]
  have hsum_div16 : ((∑ p ∈ n.primeFactors, n / p : ℕ) : ZMod 16) =
      (n.primeFactors.card : ZMod 16) := by
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm16, ← Finset.mul_sum]
    have hinner : ∑ p ∈ n.primeFactors, (-2 - (p : ZMod 16)) =
        -(n.primeFactors.card : ZMod 16) * 2 - ∑ p ∈ n.primeFactors, (p : ZMod 16) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hinner, hsum16, hn16]
    set q := n.primeFactors.card / 4
    have hcard_eq : n.primeFactors.card = 4 * q + 1 := by omega
    have hcard_cast : (n.primeFactors.card : ZMod 16) = 4 * (q : ZMod 16) + 1 := by
      conv_lhs => rw [hcard_eq]
      push_cast
      ring
    rw [hcard_cast]
    linear_combination (-(F : ZMod 16) * (q : ZMod 16) - F ^ 2) * h16_zero
  obtain ⟨c, rfl⟩ := hk4
  have hrhs16 : (((4 * c) * n + 1 : ℕ) : ZMod 16) = 1 - ((4 * c : ℕ) : ZMod 16) := by
    push_cast
    rw [hn16]
    linear_combination (c : ZMod 16) * F * h16_zero
  have heq16 : (n.primeFactors.card : ZMod 16) = 1 - ((4 * c : ℕ) : ZMod 16) := by
    rw [← hsum_div16, hsum, hrhs16]
  have hcard_k_cast : ((n.primeFactors.card + 4 * c : ℕ) : ZMod 16) = ((1 : ℕ) : ZMod 16) := by
    push_cast at heq16 ⊢
    linear_combination heq16
  have hcard_k_mod16 : (n.primeFactors.card + 4 * c) % 16 = 1 := by
    have hm := (ZMod.natCast_eq_natCast_iff' (n.primeFactors.card + 4 * c) 1 16).mp hcard_k_cast
    simpa using hm
  have hsum_p_cast : ((∑ p ∈ n.primeFactors, p : ℕ) : ZMod 16) = ((n + 4 * c : ℕ) : ZMod 16) := by
    rw [Nat.cast_sum, hsum16, Nat.cast_add, hn16, heq16]
    push_cast
    ring
  have hsum_p_mod16 : (∑ p ∈ n.primeFactors, p) % 16 = (n + 4 * c) % 16 :=
    (ZMod.natCast_eq_natCast_iff' _ _ 16).mp hsum_p_cast
  refine ⟨hcard_k_mod16, hsum_p_mod16, ?_⟩
  intro hn3
  have hn3_mod : n % 3 ≠ 0 := fun h0 => hn3 (Nat.dvd_of_mod_eq_zero h0)
  have hterm3 : ∀ p ∈ n.primeFactors, ((n / p : ℕ) : ZMod 3) = (n : ZMod 3) * (p : ZMod 3) := by
    intro p hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hmul : ((n / p : ℕ) : ZMod 3) * (p : ZMod 3) = (n : ZMod 3) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hp_dvd]
    have hp3_mod : p % 3 ≠ 0 := fun h0 => hn3 ((Nat.dvd_of_mod_eq_zero h0).trans hp_dvd)
    have hp_sq := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H1.sq_eq_one_zmod3 hp3_mod
    calc ((n / p : ℕ) : ZMod 3)
        = ((n / p : ℕ) : ZMod 3) * (p : ZMod 3) ^ 2 := by rw [hp_sq, mul_one]
      _ = (((n / p : ℕ) : ZMod 3) * (p : ZMod 3)) * (p : ZMod 3) := by ring
      _ = (n : ZMod 3) * (p : ZMod 3) := by rw [hmul]
  have hcast3 : ((∑ p ∈ n.primeFactors, n / p : ℕ) : ZMod 3) = (((4 * c) * n + 1 : ℕ) : ZMod 3) := by
    rw [hsum]
  rw [Nat.cast_sum, Finset.sum_congr rfl hterm3, ← Finset.mul_sum] at hcast3
  have hn_sq3 := OMA.P_mse_2615963_R2_H1_R1_H3_R1_H1.sq_eq_one_zmod3 hn3_mod
  have hsum_p_cast3 : ((∑ p ∈ n.primeFactors, p : ℕ) : ZMod 3) = ((n + 4 * c : ℕ) : ZMod 3) := by
    push_cast at hcast3 ⊢
    linear_combination (n : ZMod 3) * hcast3 +
      (((4 * (c : ZMod 3)) - ∑ p ∈ n.primeFactors, (p : ZMod 3)) * hn_sq3)
  have hsum_p_mod3 : (∑ p ∈ n.primeFactors, p) % 3 = (n + 4 * c) % 3 :=
    (ZMod.natCast_eq_natCast_iff' _ _ 3).mp hsum_p_cast3
  omega
