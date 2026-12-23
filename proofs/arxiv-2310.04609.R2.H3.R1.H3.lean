import OMAReductions.R_arxiv_2310_04609_R2_H3_R1
import Mathlib
open Finset Real OMA.S_arxiv_2310_04609

private theorem threshold (d : ℕ) (hd : 3 ≤ d) : reconstructionThreshold d ≤ 1 := by
  let x := 1 / √((d : ℝ)-1)
  have he : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d - 1 := by linarith
  have a : 4/3 ≤ √((d : ℝ)-1) := by
    nlinarith [Real.sqrt_nonneg ((d : ℝ)-1),Real.sq_sqrt hp.le]
  have hx : x ≤ 3/4 := (div_le_iff₀ (by linarith : 0 < √((d : ℝ)-1))).mpr (by linarith)
  have xn : 0 < x := by unfold x; positivity
  have r : 0 < 1-x := by linarith
  change Real.log ((1+x)/(1-x)) / 2 ≤ 1
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [Real.log_le_iff_le_exp (by positivity)]
  apply le_trans (b := 7) ((div_le_iff₀ r).mpr (by linarith))
  rw [show (1:ℝ)*2 = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem OMA.solution : OMA.R_arxiv_2310_04609_R2_H3_R1.H3 := by
  classical
  intro d β hd hb ht n k G s
  have el : ((directedEdges G).card : ℝ) + n ≤ (n : ℝ)^2 := by
    have H : directedEdges G ⊆ (univ : Finset (Fin n)).offDiag := by
      intro e he
      exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_filter.mp he).2.ne⟩
    have h := card_le_card H
    rw [offDiag_card,card_univ,Fintype.card_fin] at h
    have h' : (directedEdges G).card + n ≤ n^2 := by
      rw [sq]
      have : n ≤ n*n := by nlinarith
      omega
    exact_mod_cast h'
  let W := @gibbsWeight n k G β
  have wp (i) : 0 < W i := Real.exp_pos _
  let E := fun i : State n k => ∑ e ∈ directedEdges G, spin i e.1 * spin i e.2
  have rate (i) : W i ≤ W s * Real.exp ((n:ℝ)^2 - n) := by
    have h : E i - E s ≤ ∑ _e ∈ directedEdges G, (2:ℝ) := by
      unfold E
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro e _
      unfold spin
      split_ifs <;> norm_num
    simp only [sum_const,nsmul_eq_mul] at h
    change Real.exp (β / 2 * E i) ≤ Real.exp (β / 2 * E s) * _
    rw [← Real.exp_add,Real.exp_le_exp]
    have b := ht.le.trans (threshold d hd)
    nlinarith [mul_le_mul_of_nonneg_left h hb,
      mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) (directedEdges G).card)]
  have card : (Fintype.card (State n k) : ℝ) ≤ Real.exp n := by
    have h := Fintype.card_le_of_injective (fun i : State n k => i.val) Subtype.val_injective
    rw [Fintype.card_finset,Fintype.card_fin] at h
    apply le_trans (b := (2 : ℝ)^n) (by exact_mod_cast h)
    apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le n).trans
    rw [← Real.exp_nat_mul,mul_one]
  have ht' : 0 < ∑ i, W i :=
    sum_pos (fun i _ => wp i) ⟨s,mem_univ s⟩
  change Real.log (1 / (W s / ∑ i, W i)) ≤ _
  rw [one_div,inv_div,Real.log_le_iff_le_exp (div_pos ht' (wp s)),div_le_iff₀ (wp s)]
  apply (sum_le_sum (s := univ) (fun i _ => rate i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right card (mul_pos (wp s) (Real.exp_pos _)).le).trans
  rw [mul_left_comm,← Real.exp_add,add_sub_cancel,mul_comm]
