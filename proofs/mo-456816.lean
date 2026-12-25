import OMAStatements.S_mo_456816
import Mathlib

open OMA.S_mo_456816

private lemma sum_shift_add {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ j : ZMod N, f (j + 1)) = ∑ j : ZMod N, f j :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) f

private lemma sbp (N : ℕ) [NeZero N] (V : ZMod N → ℝ) (φ ψ : ZMod N → ℂ) :
    l2Inner N φ (discSchrod N V ψ) =
      (∑ j : ZMod N, star (φ (j + 1) - φ j) * (ψ (j + 1) - ψ j)) +
        ∑ j : ZMod N, (V j : ℂ) * star (φ j) * ψ j := by
  unfold l2Inner discSchrod
  have h1 : (∑ j : ZMod N, star (φ j) * (-(ψ (j + 1) - 2 * ψ j + ψ (j - 1)) + (V j : ℂ) * ψ j)) =
      (∑ j : ZMod N, (-(star (φ j) * ψ (j + 1)) + 2 * (star (φ j) * ψ j) - star (φ j) * ψ (j - 1))) +
        ∑ j : ZMod N, (V j : ℂ) * star (φ j) * ψ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]; congr 1
  have hsh1 : (∑ j : ZMod N, star (φ j) * ψ (j - 1)) = ∑ j : ZMod N, star (φ (j + 1)) * ψ j := by
    have := sum_shift_add (N := N) (fun j => star (φ j) * ψ (j - 1))
    simpa [add_sub_cancel_right] using this.symm
  have hsh2 : (∑ j : ZMod N, star (φ (j + 1)) * ψ (j + 1)) = ∑ j : ZMod N, star (φ j) * ψ j :=
    sum_shift_add (fun j => star (φ j) * ψ j)
  calc (∑ j : ZMod N, (-(star (φ j) * ψ (j + 1)) + 2 * (star (φ j) * ψ j) - star (φ j) * ψ (j - 1)))
      = -(∑ j : ZMod N, star (φ j) * ψ (j + 1)) + 2 * (∑ j : ZMod N, star (φ j) * ψ j) -
          (∑ j : ZMod N, star (φ j) * ψ (j - 1)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
    _ = -(∑ j : ZMod N, star (φ j) * ψ (j + 1)) + (∑ j : ZMod N, star (φ (j + 1)) * ψ (j + 1)) +
          (∑ j : ZMod N, star (φ j) * ψ j) - (∑ j : ZMod N, star (φ (j + 1)) * ψ j) := by
        rw [hsh1, hsh2]; ring
    _ = ∑ j : ZMod N, star (φ (j + 1) - φ j) * (ψ (j + 1) - ψ j) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp [star_sub]; ring

theorem OMA.solution : type_of% @OMA.S_mo_456816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sbp
  · -- (2) Self-adjointness & real quadratic form
    intro N _ V φ ψ
    have hself : l2Inner N φ (discSchrod N V ψ) = star (l2Inner N ψ (discSchrod N V φ)) := by
      rw [sbp N V φ ψ, sbp N V ψ φ, star_add, star_sum, star_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by simp [star_mul]
      · exact Finset.sum_congr rfl fun j _ => by simp [star_mul, Complex.conj_ofReal]; ring
    refine ⟨hself, ?_⟩
    have h := congr_arg Complex.im (by rw [sbp N V ψ ψ] : l2Inner N ψ (discSchrod N V ψ) = _)
    rw [h]
    simp only [Complex.add_im, Complex.im_sum]
    rw [Finset.sum_eq_zero fun _ _ => by simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring,
      Finset.sum_eq_zero fun _ _ => by simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring,
      add_zero]
  · -- (3) Spectral Rayleigh bounds [m, 4 + M]
    intro N _ V m M ψ hV
    have hre : (l2Inner N ψ (discSchrod N V ψ)).re =
        (∑ j : ZMod N, Complex.normSq (ψ (j + 1) - ψ j)) +
          ∑ j : ZMod N, V j * Complex.normSq (ψ j) := by
      rw [sbp N V ψ ψ]
      simp only [Complex.add_re, Complex.re_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by
          simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      · exact Finset.sum_congr rfl fun j _ => by
          simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im]; ring
    have hnn_dir : 0 ≤ ∑ j : ZMod N, Complex.normSq (ψ (j + 1) - ψ j) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hup_dir : (∑ j : ZMod N, Complex.normSq (ψ (j + 1) - ψ j)) ≤ 4 * cNormSq N ψ := by
      have hpt : ∀ j : ZMod N, Complex.normSq (ψ (j + 1) - ψ j) ≤
          2 * Complex.normSq (ψ (j + 1)) + 2 * Complex.normSq (ψ j) := fun j => by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        nlinarith [sq_nonneg ((ψ (j + 1)).re + (ψ j).re), sq_nonneg ((ψ (j + 1)).im + (ψ j).im)]
      have hsh : (∑ j : ZMod N, Complex.normSq (ψ (j + 1))) = cNormSq N ψ :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j => Complex.normSq (ψ j))
      calc (∑ j : ZMod N, Complex.normSq (ψ (j + 1) - ψ j))
          ≤ ∑ j : ZMod N, (2 * Complex.normSq (ψ (j + 1)) + 2 * Complex.normSq (ψ j)) :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = 2 * (∑ j : ZMod N, Complex.normSq (ψ (j + 1))) + 2 * cNormSq N ψ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ = 4 * cNormSq N ψ := by rw [hsh]; ring
    have hlo_V : m * cNormSq N ψ ≤ ∑ j : ZMod N, V j * Complex.normSq (ψ j) := by
      unfold cNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hV j).1 (Complex.normSq_nonneg _)
    have hhi_V : (∑ j : ZMod N, V j * Complex.normSq (ψ j)) ≤ M * cNormSq N ψ := by
      unfold cNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hV j).2 (Complex.normSq_nonneg _)
    exact ⟨by linarith, by linarith⟩
  · -- (4) Exact L² mass conservation for time-dependent noise
    intro N _ V ψ T hT hode
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun s => cNormSq N (ψ s)) 0 t := fun t ht => by
      have hsum : HasDerivAt (fun s => ∑ j : ZMod N, Complex.normSq (ψ s j))
          (∑ j : ZMod N, 2 * (star (ψ t j) * ((-Complex.I) * discSchrod N (V t) (ψ t) j)).re) t :=
        HasDerivAt.fun_sum fun j _ => by
          have hj := hode t ht j
          have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hj
          have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hj
          have hns : HasDerivAt (fun s => (ψ s j).re ^ 2 + (ψ s j).im ^ 2)
              (2 * (ψ t j).re * ((-Complex.I) * discSchrod N (V t) (ψ t) j).re +
               2 * (ψ t j).im * ((-Complex.I) * discSchrod N (V t) (ψ t) j).im) t := by
            have hr2 := (by simpa [Function.comp_def] using hre : HasDerivAt (fun s => (ψ s j).re) _ t).fun_pow 2
            have hi2 := (by simpa [Function.comp_def] using him : HasDerivAt (fun s => (ψ s j).im) _ t).fun_pow 2
            simpa [pow_one] using hr2.fun_add hi2
          have hfn : (fun s => (ψ s j).re ^ 2 + (ψ s j).im ^ 2) = fun s => Complex.normSq (ψ s j) :=
            funext fun s => by simp [Complex.normSq_apply, sq]
          rw [hfn] at hns
          have hv : 2 * (ψ t j).re * ((-Complex.I) * discSchrod N (V t) (ψ t) j).re +
              2 * (ψ t j).im * ((-Complex.I) * discSchrod N (V t) (ψ t) j).im =
              2 * (star (ψ t j) * ((-Complex.I) * discSchrod N (V t) (ψ t) j)).re := by
            simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
          rwa [hv] at hns
      have hval : (∑ j : ZMod N, 2 * (star (ψ t j) * ((-Complex.I) * discSchrod N (V t) (ψ t) j)).re) = 0 := by
        rw [← Finset.mul_sum]
        have hre_sum : (∑ j : ZMod N, (star (ψ t j) * ((-Complex.I) * discSchrod N (V t) (ψ t) j)).re) =
            ((-Complex.I) * l2Inner N (ψ t) (discSchrod N (V t) (ψ t))).re := by
          unfold l2Inner; rw [Finset.mul_sum, Complex.re_sum]
          exact Finset.sum_congr rfl fun j _ => by congr 1; ring
        rw [hre_sum]
        have him0 : (l2Inner N (ψ t) (discSchrod N (V t) (ψ t))).im = 0 := by
          have h := congr_arg Complex.im (by rw [sbp N (V t) (ψ t) (ψ t)] : l2Inner N (ψ t) (discSchrod N (V t) (ψ t)) = _)
          rw [h]; simp only [Complex.add_im, Complex.im_sum]
          rw [Finset.sum_eq_zero fun _ _ => by simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring,
            Finset.sum_eq_zero fun _ _ => by simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring,
            add_zero]
        simp [Complex.mul_re, him0]
      exact (hval ▸ hsum)
    refine ⟨hd, ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      exact continuousOn_const.intervalIntegrable)
    simp at hftc
    exact sub_eq_zero.mp hftc.symm
