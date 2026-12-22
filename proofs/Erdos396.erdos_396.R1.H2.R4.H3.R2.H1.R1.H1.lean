import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H1_R1
import Mathlib

open Finset

namespace OMAR1H2R4Aux

theorem cnt (N q c : ℕ) (hq : 0 < q) :
    ((range N).filter (fun m => q ∣ m + c)).card ≤ N / q + 1 := by
  calc ((range N).filter (fun m => q ∣ m + c)).card ≤ (range (N / q + 1)).card := by
        refine card_le_card_of_injOn (fun m => m / q) (fun m hm => ?_) (fun a ha b hb hab => ?_)
        · rw [mem_coe, mem_filter, mem_range] at hm
          rw [mem_coe, mem_range]
          have := Nat.div_le_div_right (c := q) hm.1.le
          show m / q < N / q + 1
          omega
        · rw [mem_coe, mem_filter] at ha hb
          have h1 : a % q = b % q := Nat.ModEq.add_right_cancel' c
            ((Nat.modEq_zero_iff_dvd.mpr ha.2).trans (Nat.modEq_zero_iff_dvd.mpr hb.2).symm)
          have hab' : a / q = b / q := hab
          rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hab', h1]
    _ = N / q + 1 := card_range _

end OMAR1H2R4Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H1_R1.H1 := by
  classical
  intro L d hL hd
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  refine ⟨(2 * L + 1) * L + 3, fun t ht => ?_⟩
  have hsub : ((Finset.range (2 ^ ((d' + 1) * t))).filter fun m =>
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
        4 * L * t ≤ ((m + L).descFactorial L).factorization p) ⊆
      (range (2 * L + 1)).biUnion (fun p => (range L).biUnion (fun j =>
        (range (2 ^ ((d' + 1) * t))).filter (fun m => 2 ≤ p ∧ p ^ (4 * t) ∣ m + (L - j)))) := by
    intro m hm
    obtain ⟨hmN, p, hp, hpL, hv⟩ := mem_filter.mp hm
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by rw [mem_range] at hi; omega),
      Finsupp.finset_sum_apply] at hv
    have hex : ∃ j ∈ range L, 4 * t ≤ (m + L - j).factorization p := by
      by_contra hc
      push_neg at hc
      have h2 := Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) hc
      simp only [sum_const, card_range, smul_eq_mul] at h2
      have : L * (4 * t) = 4 * L * t := by ring
      omega
    obtain ⟨j, hj, hjv⟩ := hex
    rw [mem_range] at hj
    have hdvd : p ^ (4 * t) ∣ m + L - j :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr hjv
    simp only [mem_biUnion, mem_filter, mem_range]
    refine ⟨p, by omega, j, hj, mem_range.mp hmN, hp.two_le, ?_⟩
    rwa [show m + (L - j) = m + L - j by omega]
  have hcard : ((range (2 * L + 1)).biUnion (fun p => (range L).biUnion (fun j =>
        (range (2 ^ ((d' + 1) * t))).filter (fun m => 2 ≤ p ∧ p ^ (4 * t) ∣ m + (L - j))))).card ≤
      (2 * L + 1) * (L * (2 ^ ((d' + 1) * t) / 2 ^ (4 * t) + 1)) := by
    apply card_biUnion_le.trans
    calc _ ≤ ∑ p ∈ range (2 * L + 1), L * (2 ^ ((d' + 1) * t) / 2 ^ (4 * t) + 1) := by
          apply sum_le_sum
          intro p _
          apply card_biUnion_le.trans
          calc _ ≤ ∑ j ∈ range L, (2 ^ ((d' + 1) * t) / 2 ^ (4 * t) + 1) := by
                apply sum_le_sum
                intro j _
                by_cases hp2 : 2 ≤ p
                · have hc := OMAR1H2R4Aux.cnt (2 ^ ((d' + 1) * t)) (p ^ (4 * t)) (L - j) (by positivity)
                  have hdv : 2 ^ ((d' + 1) * t) / p ^ (4 * t) ≤ 2 ^ ((d' + 1) * t) / 2 ^ (4 * t) :=
                    Nat.div_le_div_left (Nat.pow_le_pow_left hp2 _) (by positivity)
                  refine le_trans (card_le_card ?_) (hc.trans (by omega))
                  intro m hm
                  rw [mem_filter] at hm ⊢
                  exact ⟨hm.1, hm.2.2⟩
                · rw [filter_false_of_mem (fun m _ h => hp2 h.1)]
                  simp
            _ = L * (2 ^ ((d' + 1) * t) / 2 ^ (4 * t) + 1) := by simp
      _ = (2 * L + 1) * (L * (2 ^ ((d' + 1) * t) / 2 ^ (4 * t) + 1)) := by simp
  refine le_trans (card_le_card hsub) (le_trans hcard ?_)
  rw [show d' + 1 - 1 = d' by omega]
  have hX : 2 ^ ((d' + 1) * t) / 2 ^ (4 * t) * 2 ^ (4 * t) ≤ 2 ^ ((d' + 1) * t) :=
    Nat.div_mul_le_self _ _
  generalize 2 ^ ((d' + 1) * t) / 2 ^ (4 * t) = X at hX ⊢
  have hd't : t ≤ d' * t := Nat.le_mul_of_pos_left t (by omega)
  have hE : 2 ^ ((d' + 1) * t) = 2 ^ (d' * t - 2) * 2 ^ (t + 2) := by
    rw [← pow_add]; congr 1; rw [Nat.add_mul, one_mul]; omega
  have htt : t < 2 ^ t := Nat.lt_two_pow_self
  have h4 : (2 * L + 1) * L * 2 ^ (t + 2) ≤ 2 ^ (4 * t) := by
    calc (2 * L + 1) * L * 2 ^ (t + 2) ≤ 2 ^ t * 2 ^ (t + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (2 * t + 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (4 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : (2 * L + 1) * L * X ≤ 2 ^ (d' * t - 2) := by
    have h : (2 * L + 1) * L * X * 2 ^ (4 * t) ≤ 2 ^ (d' * t - 2) * 2 ^ (4 * t) := by
      calc (2 * L + 1) * L * X * 2 ^ (4 * t) = (2 * L + 1) * L * (X * 2 ^ (4 * t)) := by ring
        _ ≤ (2 * L + 1) * L * (2 ^ (d' * t - 2) * 2 ^ (t + 2)) :=
          Nat.mul_le_mul_left _ (hE ▸ hX)
        _ = 2 ^ (d' * t - 2) * ((2 * L + 1) * L * 2 ^ (t + 2)) := by ring
        _ ≤ 2 ^ (d' * t - 2) * 2 ^ (4 * t) := Nat.mul_le_mul_left _ h4
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  have h6 : (2 * L + 1) * L ≤ 2 ^ (d' * t - 2) := by
    have h1 := @Nat.lt_two_pow_self (t - 2)
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show t - 2 ≤ d' * t - 2 by omega)
    omega
  have h7 : 2 ^ (d' * t - 1) = 2 ^ (d' * t - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  calc (2 * L + 1) * (L * (X + 1)) = (2 * L + 1) * L * X + (2 * L + 1) * L := by ring
    _ ≤ 2 ^ (d' * t - 2) * 2 := by omega
    _ = 2 ^ (d' * t - 1) := h7.symm
