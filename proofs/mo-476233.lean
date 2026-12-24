import OMAStatements.S_mo_476233
import Mathlib.Analysis.PSeries

namespace OMA.Helper
open OMA.S_mo_476233

lemma blockMass_eq (k : ℕ) : blockMass k = 1 / (((k:ℝ)+1)*((k:ℝ)+2)) := by
  unfold blockMass; field_simp; ring

lemma blockMass_pos (k : ℕ) : 0 < blockMass k := by
  rw [blockMass_eq]; positivity

lemma blockMass_nonneg (k : ℕ) : 0 ≤ blockMass k := (blockMass_pos k).le

lemma blockMass_le_one (k : ℕ) : blockMass k ≤ 1 := by
  rw [blockMass_eq, div_le_one (by positivity)]; nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]

lemma partial_blockMass (n : ℕ) : ∑ k ∈ Finset.range n, blockMass k = 1 - 1 / ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; unfold blockMass; push_cast; ring

lemma hasSum_blockMass : HasSum blockMass 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg blockMass_nonneg]
  simp_rw [partial_blockMass]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1:ℝ)
  simpa using this

lemma flagWeight_nonneg (x : Flag) : 0 ≤ flagWeight x := by
  unfold flagWeight; have := blockMass_nonneg x.1; positivity

lemma block_sum (k : ℕ) : HasSum (fun y : Fin (2^(k+1)) => flagWeight ⟨k, y⟩) (blockMass k) := by
  convert hasSum_fintype (fun y : Fin (2^(k+1)) => flagWeight ⟨k, y⟩)
  simp [flagWeight]
  field_simp

lemma hasSum_flag : HasSum flagWeight 1 := by
  have hs : Summable flagWeight := by
    rw [summable_sigma_of_nonneg flagWeight_nonneg]
    refine ⟨fun k => (block_sum k).summable, ?_⟩
    convert hasSum_blockMass.summable with k
    exact (block_sum k).tsum_eq
  exact HasSum.sigma_of_hasSum hasSum_blockMass block_sum hs

lemma negMul_block (k : ℕ) :
    Real.log 2 / ((k:ℝ)+2) ≤ ∑' y : Fin (2^(k+1)), Real.negMulLog (flagWeight ⟨k, y⟩) := by
  rw [tsum_fintype]
  simp only [flagWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := blockMass_pos k
  have hm1 := blockMass_le_one k
  have hlm : Real.log (blockMass k) ≤ 0 := Real.log_nonpos hm.le hm1
  have hN : (0:ℝ) < 2 ^ (k+1) := by positivity
  rw [Real.negMulLog, Real.log_div hm.ne' hN.ne', Real.log_pow]
  have e : (2:ℝ) ^ (k+1) * (-(blockMass k / 2 ^ (k+1)) *
      (Real.log (blockMass k) - ((k+1 : ℕ) : ℝ) * Real.log 2))
      = blockMass k * (((k:ℝ)+1) * Real.log 2) - blockMass k * Real.log (blockMass k) := by
    push_cast; field_simp; ring
  push_cast at e ⊢
  rw [e]
  have e2 : blockMass k * (((k:ℝ)+1) * Real.log 2) = Real.log 2 / ((k:ℝ)+2) := by
    rw [blockMass_eq]; field_simp
  rw [e2]
  nlinarith

lemma not_summable_flag : ¬ Summable (fun x : Flag => Real.negMulLog (flagWeight x)) := by
  intro h
  have hnn : ∀ x : Flag, 0 ≤ Real.negMulLog (flagWeight x) := fun x =>
    Real.negMulLog_nonneg (flagWeight_nonneg x)
      (le_trans (div_le_self (blockMass_nonneg _) (one_le_pow₀ (by norm_num))) (blockMass_le_one _))
  rw [summable_sigma_of_nonneg hnn] at h
  have h2 : Summable (fun k : ℕ => Real.log 2 / ((k:ℝ)+2)) :=
    h.2.of_nonneg_of_le (fun k => by positivity) negMul_block
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h3 : Summable (fun k : ℕ => (fun n : ℕ => 1 / (n : ℝ)) (k + 2)) :=
    (h2.div_const (Real.log 2)).congr (fun k => by push_cast; field_simp)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp h3)

end OMA.Helper

open OMA.Helper OMA.S_mo_476233 in
theorem OMA.solution : type_of% @OMA.S_mo_476233.main := by
  refine ⟨?_, ?_, flagWeight_nonneg, hasSum_flag, not_summable_flag⟩
  · intro H _ _ n V ξ obs p hξ horth hcomm hp hsum v D
    have hon : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      split_ifs with h
      · subst h; simp [v, inner_self_eq_norm_sq_to_K, hξ]
      · exact horth i j h ξ ξ
    have hD : ∀ x, D x = ∑ i, ((p i : ℂ) * inner ℂ (v i) x) • v i := by
      intro x
      simp only [D, finiteDensity, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.coe_smul', Pi.smul_apply, InnerProductSpace.rankOne_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul]
    refine ⟨hon, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hD, Finset.sum_eq_single i]
      · rw [inner_self_eq_norm_sq_to_K, hon.1 i]; simp
      · intro j _ hj; rw [orthonormal_iff_ite.mp hon j i, if_neg hj]; simp
      · simp
    · intro x hx; rw [hD]; simp [hx]
    · intro x
      rw [hD, inner_sum]
      simp only [inner_smul_right, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [← inner_conj_symm (v i) x, mul_comm, ← mul_assoc, mul_right_comm, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (Complex.normSq_nonneg _) (hp i)
    · intro A hA
      have : ∀ i, inner ℂ (v i) (A (v i)) = inner ℂ ξ (A ξ) := by
        intro i; simp only [v]; rw [hcomm i A hA]; exact (V i).inner_map_map _ _
      simp only [this, ← Finset.sum_mul]
      rw [← Complex.ofReal_sum, hsum]; simp
  · intro n
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    push_cast
    field_simp
