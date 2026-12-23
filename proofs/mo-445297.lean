import OMAStatements.S_mo_445297

open OMA.S_mo_445297

namespace OMA.P_mo_445297

lemma power_bound (p x y : ℝ) (hp : 1 ≤ p)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y ^ p - x ^ p| ≤ p * |y - x| := by
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => t ^ p) (f' := fun t : ℝ => p * t ^ (p - 1))
    (C := p)
    (fun t _ => (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
      exact mul_le_of_le_one_right (by linarith) (Real.rpow_le_one ht.1 ht.2 (by linarith)))
    hx hy
  simpa only [Real.norm_eq_abs] using h

lemma point_bound (p ε u v : ℝ) (hp : 1 ≤ p)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (he : u ≤ ε) : abs (|u - v| ^ p - v ^ p) ≤ p * ε := by
  have hw : |u - v| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩⟩
  have hb : abs (|u - v| - v) ≤ u := by
    rcases le_total v u with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
      exact ⟨by linarith [hv.1], by linarith [hv.1]⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
      exact ⟨by linarith, by linarith [hu.1]⟩
  exact (power_bound p v |u - v| hp hv hw).trans
    (mul_le_mul_of_nonneg_left (hb.trans he) (by linarith))

lemma gaussian_query (height a ε r : ℝ) (hh : 0 ≤ height) (ha : 0 ≤ a)
    (he : 0 < ε) (hr : 0 ≤ r) :
    (ε ≤ gaussian height a r ↔
      ε ≤ height ∧ (a = 0 ∨ r ≤ Real.sqrt (Real.log (height / ε)) / a)) := by
  have hupper : gaussian height a r ≤ height := by
    unfold gaussian
    apply mul_le_of_le_one_right hh
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg _))
  by_cases hh' : ε ≤ height
  · have hhpos : 0 < height := he.trans_le hh'
    by_cases ha' : a = 0
    · simp [gaussian, ha', hh']
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha')
    have hl : 0 ≤ Real.log (height / ε) :=
      Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using hh'))
    have hs := Real.sq_sqrt hl
    have hsn := Real.sqrt_nonneg (Real.log (height / ε))
    have ham : 0 ≤ a * r := mul_nonneg ha hr
    have hlog : ε ≤ gaussian height a r ↔ (a * r)^2 ≤ Real.log (height / ε) := by
      unfold gaussian
      rw [← Real.log_le_log_iff he (mul_pos hhpos (Real.exp_pos _)),
        Real.log_mul hhpos.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hhpos.ne' he.ne']
      constructor <;> intro h <;> linarith
    rw [hlog]
    simp only [hh', true_and, ha', false_or]
    rw [le_div_iff₀ hap, mul_comm r a]
    constructor
    · intro h
      by_contra! hn
      have := mul_pos (sub_pos.mpr hn) (show 0 < a * r + Real.sqrt (Real.log (height / ε)) by linarith)
      nlinarith
    · intro h
      have := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hsn ham)
      nlinarith
  · exact ⟨fun h => False.elim (hh' (h.trans hupper)), fun h => False.elim (hh' h.1)⟩

end OMA.P_mo_445297

open OMA.P_mo_445297

theorem OMA.solution : type_of% @OMA.S_mo_445297.main := by
  constructor
  · intro k hk p ε hp he f g inside hf hg ho
    dsimp only
    let d : Fin k → ℝ := fun i => |f i - g i| ^ p - g i ^ p
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hsum : (∑ i ∈ Finset.univ \ inside, d i) =
        (∑ i, |f i - g i| ^ p) - (∑ i, g i ^ p) - (∑ i ∈ inside, d i) := by
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ inside)]
      simp only [d, Finset.sum_sub_distrib]
    have hdiff : quadrature p f g -
        sparseEstimate p (backgroundMean (fun i => g i ^ p)) f g (fun i => g i ^ p) inside =
        (∑ i ∈ Finset.univ \ inside, d i) / (k : ℝ) := by
      rw [hsum]
      unfold quadrature sparseEstimate backgroundMean
      dsimp [d]
      ring
    have hb : |quadrature p f g -
        sparseEstimate p (backgroundMean (fun i => g i ^ p)) f g (fun i => g i ^ p) inside| ≤
        p * ε * ((k : ℝ) - (inside.card : ℝ)) / (k : ℝ) := by
      rw [hdiff, abs_div, abs_of_pos hk']
      apply div_le_div_of_nonneg_right _ hk'.le
      calc
        |∑ i ∈ Finset.univ \ inside, d i| ≤ ∑ i ∈ Finset.univ \ inside, |d i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.univ \ inside, p * ε := by
          apply Finset.sum_le_sum
          intro i hi
          exact point_bound p ε (f i) (g i) hp (hf i) (hg i) (ho i (Finset.mem_sdiff.mp hi).2)
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_sdiff (Finset.subset_univ inside)]
          simp only [Finset.card_univ, Fintype.card_fin]
          ring
    refine ⟨hb, ?_⟩
    intro target η ht
    exact (abs_sub_le target (quadrature p f g) _).trans (add_le_add ht hb)
  · exact gaussian_query
