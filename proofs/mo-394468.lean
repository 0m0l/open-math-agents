import OMAStatements.S_mo_394468

open OMA.S_mo_394468
open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_394468.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m U lam hU hV hlam
    let g : Fin m → ℝ := fun k => if lam k = 0 then 0 else -(lam k)⁻¹
    let p : Fin m → ℂ := fun k => if lam k = 0 then 1 else 0
    let l : Fin m → ℂ := fun k => lam k
    let D : Fin m → ℂ := fun k => g k
    have hg : specGreen U lam = U * diagonal D * U.conjTranspose := by
      have hd : (fun k : Fin m => if lam k = 0 then (0 : ℂ) else -((lam k : ℂ)⁻¹)) = D := by
        funext k
        by_cases hk : lam k = 0 <;> simp [D, g, hk]
      rw [specGreen, hd]
    change _ ∧ _ ∧ (∀ u, u = (U * diagonal p * U.conjTranspose).mulVec u -
      (specGreen U lam).mulVec ((U * diagonal l * U.conjTranspose).mulVec u)) ∧ _
    rw [hg]
    have hstar (s : Fin m → ℂ) :
        (star s) ᵥ* U = star (U.conjTranspose *ᵥ s) := by
      ext k
      simp [vecMul, mulVec, dotProduct, conjTranspose_apply, star_sum, mul_comm]
    have hq (a : Fin m → ℝ) (s : Fin m → ℂ) :
        dotProduct (star s) ((U * diagonal (fun k => (a k : ℂ)) * U.conjTranspose) *ᵥ s) =
          ∑ k, ((a k * Complex.normSq ((U.conjTranspose *ᵥ s) k) : ℝ) : ℂ) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hstar]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro k _
      rw [mulVec_diagonal, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      simp only [Pi.star_apply, starRingEnd_apply]
      ring
    have hn (s : Fin m → ℂ) :
        (dotProduct (star s) s).re = ∑ k, Complex.normSq ((U.conjTranspose *ᵥ s) k) := by
      have h := hq (fun _ => 1) s
      simp [diagonal_one, hV] at h
      simpa using congrArg Complex.re h
    have hre (s : Fin m → ℂ) :
        (dotProduct (star s) ((U * diagonal D * U.conjTranspose) *ᵥ s)).re =
          ∑ k, g k * Complex.normSq ((U.conjTranspose *ᵥ s) k) := by
      simpa using congrArg Complex.re (hq g s)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hD : star D = D := by
        funext k
        change star ((g k : ℝ) : ℂ) = (g k : ℂ)
        exact Complex.conj_ofReal _
      simp [conjTranspose_mul, hD, Matrix.mul_assoc]
    · intro s
      constructor
      · rw [hre]
        apply Finset.sum_nonpos
        intro k _
        apply mul_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
        by_cases hk : lam k = 0
        · simp [g, hk]
        · simpa [g, hk] using inv_nonneg.mpr (hlam k)
      · simpa [D] using congrArg Complex.im (hq g s)
    · intro u
      have hcombine : U * diagonal p * U.conjTranspose -
          (U * diagonal D * U.conjTranspose) * (U * diagonal l * U.conjTranspose) = 1 := by
        have hdiag : diagonal p - diagonal D * diagonal l = 1 := by
          rw [diagonal_mul_diagonal, diagonal_sub, ← diagonal_one]
          congr 1
          funext k
          by_cases hk : lam k = 0
          · simp [p, D, g, l, hk]
          · simp [p, D, g, l, hk, inv_mul_cancel₀]
        have hmul : (U * diagonal D * U.conjTranspose) *
            (U * diagonal l * U.conjTranspose) =
              U * (diagonal D * diagonal l) * U.conjTranspose := by
          calc
            _ = U * diagonal D * (U.conjTranspose * U) * diagonal l * U.conjTranspose := by
              simp only [Matrix.mul_assoc]
            _ = _ := by simp [hU, Matrix.mul_assoc]
        rw [hmul, ← sub_mul, ← mul_sub, hdiag, mul_one, hV]
      rw [mulVec_mulVec, ← sub_mulVec, hcombine, one_mulVec]
    · intro s lmin lmax hs hmin hb
      have hp : diagonal p *ᵥ (U.conjTranspose *ᵥ s) = 0 := by
        change (U * diagonal p * U.conjTranspose) *ᵥ s = 0 at hs
        have h := congrArg (fun v => U.conjTranspose *ᵥ v) hs
        have huv : U.conjTranspose * (U * diagonal p * U.conjTranspose) =
            diagonal p * U.conjTranspose := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, one_mul]
        simpa only [mulVec_mulVec, huv, mulVec_zero] using h
      have hz (k : Fin m) (hk : lam k = 0) : (U.conjTranspose *ᵥ s) k = 0 := by
        have h := congrFun hp k
        simpa [mulVec_diagonal, p, hk] using h
      rw [hn, hre, Finset.mul_sum, Finset.mul_sum]
      constructor <;> apply Finset.sum_le_sum <;> intro k _
      · by_cases hk : lam k = 0
        · simp [hz k hk]
        · have hk' := lt_of_le_of_ne (hlam k) (Ne.symm hk)
          apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
          simpa [g, hk] using inv_anti₀ hmin (hb k hk').1
      · by_cases hk : lam k = 0
        · simp [hz k hk]
        · have hk' := lt_of_le_of_ne (hlam k) (Ne.symm hk)
          apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
          simpa [g, hk] using inv_anti₀ hk' (hb k hk').2
  · intro t ht ht'
    unfold green1D
    refine ⟨?_, ?_, by norm_num, by norm_num, by ring⟩
    · nlinarith [sq_nonneg (t - 1/2)]
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  · intro u hu he
    have htwo : (1 : WithTop ENat) + 1 = 2 := by norm_num
    have h : ContDiff ℝ ((1 : WithTop ENat) + 1) u := by rwa [htwo]
    have hu' : ContDiff ℝ 1 (deriv u) := h.deriv'
    have du (x : ℝ) : HasDerivAt u (deriv u x) x :=
      (hu.differentiable (by norm_num) x).hasDerivAt
    have ddu (x : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
      (hu'.differentiable (by norm_num) x).hasDerivAt
    have dg (x : ℝ) : HasDerivAt green1D (x - 1/2) x := by
      unfold green1D
      convert (((hasDerivAt_id x).pow 2).sub (hasDerivAt_id x)).div_const 2 using 1 <;> first | rfl | simp [id] <;> ring
    have da (x : ℝ) :
        HasDerivAt (fun t => (t - 1/2) * u t) (u x + (x - 1/2) * deriv u x) x := by
      simpa only [Pi.mul_def, id_eq, one_mul] using
        (((hasDerivAt_id x).sub_const (1/2)).mul (du x))
    have db (x : ℝ) :
        HasDerivAt (fun t => green1D t * deriv u t)
          ((x - 1/2) * deriv u x + green1D x * deriv (deriv u) x) x := by
      exact (dg x).mul (ddu x)
    have dc (x : ℝ) :
        HasDerivAt (fun t => (t - 1/2) * u t - green1D t * deriv u t)
          (u x + green1D x * (-deriv (deriv u) x)) x := by
      convert (da x).sub (db x) using 1 <;> first | rfl | ring
    have ci : Continuous (fun t => green1D t * (-deriv (deriv u) t)) :=
      (continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt).mul
        (hu'.continuous_deriv (by norm_num)).neg
    have hs : Continuous (fun x => u x + green1D x * (-deriv (deriv u) x)) :=
      hu.continuous.add ci
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun x _ => dc x)
      (hs.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (hu.continuous.intervalIntegrable 0 1) (ci.intervalIntegrable 0 1)] at hi
    rw [hi]
    norm_num [green1D, ← he]
    ring
  · intro d C hd hd' hC
    have hlog : Real.log (d ^ 2) ≤ 0 :=
      Real.log_nonpos (by positivity) (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd')])
    exact ⟨by simpa using mul_le_mul_of_nonpos_right hC hlog, hlog⟩
