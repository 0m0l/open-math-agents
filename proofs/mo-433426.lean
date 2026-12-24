import OMAStatements.S_mo_433426
import Mathlib

open Real Complex MeasureTheory OMA.S_mo_433426

private lemma hasDerivAt_update_pi {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s : ℝ => Function.update x j s) (Pi.single j (1 : ℝ)) (x j) := by
  rw [hasDerivAt_pi]; intro k
  by_cases hkj : k = j
  · subst hkj; simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x k)
  · simpa only [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj] using
      hasDerivAt_const (x j) (x k)

private lemma pderivC_eq_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (x : Fin d → ℝ) (j : Fin d) :
    pderivC j f x = fderiv ℝ f x (Pi.single j 1) := by
  have h0 : Function.update x j (x j) = x := Function.update_eq_self j x
  have hfd' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    rw [h0]; exact (hf.differentiable one_ne_zero x).hasFDerivAt
  exact (hfd'.comp_hasDerivAt (x j) (hasDerivAt_update_pi x j)).deriv

private lemma pderivC2_eq_snd_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 2 f)
    (x : Fin d → ℝ) (i j : Fin d) :
    pderivC i (pderivC j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have heq : pderivC j f = fun y => fderiv ℝ f y (Pi.single j 1) :=
    funext fun y => pderivC_eq_fderiv hf1 y j
  rw [heq]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h0 : Function.update x i (x i) = x := Function.update_eq_self i x
  have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (Function.update x i (x i)) := by
    rw [h0]; exact (hdf.differentiable one_ne_zero x).hasFDerivAt
  have hc := hfd'.comp_hasDerivAt (x i) (hasDerivAt_update_pi x i)
  exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
    (x i) hc).deriv

private lemma laplC_comp_affine {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 2 f)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.transpose * R = 1) (b x : Fin d → ℝ) :
    laplC (fun y => f (R.mulVec y + b)) x = laplC f (R.mulVec x + b) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (R.mulVecLin).toContinuousLinearMap
  have hL : ∀ v, L v = R.mulVec v := fun _ => rfl
  have hg1 : ∀ y, fderiv ℝ (fun z => f (L z + b)) y =
      (fderiv ℝ f (L y + b)).comp L := fun y => by
    have hfd1 : HasFDerivAt f (fderiv ℝ f (L y + b)) (L y + b) :=
      ((hf.of_le (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
    have hlin : HasFDerivAt (fun z => L z + b) L y := L.hasFDerivAt.add_const b
    exact (hfd1.comp y hlin).fderiv
  have hg_cd : ContDiff ℝ 2 (fun z => f (L z + b)) :=
    hf.comp (L.contDiff.add contDiff_const)
  have hg2 : ∀ i, pderivC i (pderivC i (fun z => f (L z + b))) x =
      fderiv ℝ (fderiv ℝ f) (L x + b) (L (Pi.single i 1)) (L (Pi.single i 1)) := fun i => by
    rw [pderivC2_eq_snd_fderiv hg_cd x i i]
    have hdeq : (fun y => fderiv ℝ (fun z => f (L z + b)) y (Pi.single i 1)) =
        fun y => fderiv ℝ f (L y + b) (L (Pi.single i 1)) := by
      funext y; rw [hg1 y]; rfl
    have h1 : fderiv ℝ (fderiv ℝ (fun z => f (L z + b))) x (Pi.single i 1) (Pi.single i 1) =
        fderiv ℝ (fun y => fderiv ℝ (fun z => f (L z + b)) y (Pi.single i 1)) x (Pi.single i 1) := by
      have hdf := ((hg_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))).hasFDerivAt.comp x hdf).fderiv ▸ rfl
    rw [h1, hdeq]
    have hdf := ((hf.fderiv_right (by norm_num)).differentiable one_ne_zero (L x + b)).hasFDerivAt
    have hlin : HasFDerivAt (fun y => L y + b) L x := L.hasFDerivAt.add_const b
    have hc := (ContinuousLinearMap.apply ℝ ℂ (L (Pi.single i (1 : ℝ)))).hasFDerivAt.comp x
      (hdf.comp x hlin)
    change fderiv ℝ (⇑((ContinuousLinearMap.apply ℝ ℂ) (L (Pi.single i 1))) ∘
      fderiv ℝ f ∘ fun y => L y + b) x (Pi.single i 1) = _
    rw [hc.fderiv]; rfl
  have hL_single : ∀ i : Fin d, L (Pi.single i 1) = ∑ k : Fin d, R k i • Pi.single k (1 : ℝ) := by
    intro i; funext k
    simp only [hL, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hRRt : R * R.transpose = 1 := mul_eq_one_comm.mp hR
  change ∑ i : Fin d, pderivC i (pderivC i (fun z => f (L z + b))) x =
    ∑ k : Fin d, pderivC k (pderivC k f) (L x + b)
  simp only [hg2, hL_single, map_sum, map_smul, sum_apply, smul_apply]
  calc ∑ i : Fin d, ∑ k : Fin d, R k i • ∑ l : Fin d, R l i •
          fderiv ℝ (fderiv ℝ f) (L x + b) (Pi.single l 1) (Pi.single k 1)
      = ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin d, R k i * R l i : ℝ) •
          fderiv ℝ (fderiv ℝ f) (L x + b) (Pi.single l 1) (Pi.single k 1) := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, (if k = l then (1 : ℝ) else 0) •
          fderiv ℝ (fderiv ℝ f) (L x + b) (Pi.single l 1) (Pi.single k 1) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have hkl := congrFun (congrFun hRRt k) l
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hkl
        rw [hkl]
    _ = ∑ k : Fin d, pderivC k (pderivC k f) (L x + b) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          pderivC2_eq_snd_fderiv hf]

private lemma contDiff_slice_space {d : ℕ} {Ψ : (Fin d → ℝ) → ℝ → ℂ}
    (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ)) (t : ℝ) :
    ContDiff ℝ 2 (fun y => Ψ y t) :=
  hΨ.comp (contDiff_id.prodMk contDiff_const)

private lemma hasDerivAt_exp_I_linear (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((a + b * s : ℝ) : ℂ)))
      (Complex.I * (b : ℂ) * Complex.exp (Complex.I * ((a + b * t : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((a + b * s : ℝ) : ℂ)) (b : ℂ) t := by
    have hr : HasDerivAt (fun s : ℝ => a + b * s) b t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).const_add a
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have h2 : HasDerivAt (fun s : ℝ => Complex.I * ((a + b * s : ℝ) : ℂ)) (Complex.I * (b : ℂ)) t :=
    h1.const_mul Complex.I
  exact h2.cexp.congr_deriv (by ring)

private lemma norm_exp_I_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma contDiff_darkSoliton_t {θ a v x : ℝ} :
    ∀ t : ℝ, HasDerivAt (fun s => darkSoliton1D θ a v x s)
      (Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * t : ℝ) : ℂ)) *
        (Complex.I * (-((v ^ 2 + 1 : ℝ) : ℂ)) *
            ((Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2) : ℝ) : ℂ) +
          ((-2 * v / Real.sqrt 2 *
            (Real.cosh ((x - a - 2 * v * t) / Real.sqrt 2) ^ 2)⁻¹ : ℝ) : ℂ))) t := by
  intro t
  have hphase : HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * s : ℝ) : ℂ)))
      (Complex.I * (-((v ^ 2 + 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * t : ℝ) : ℂ))) t := by
    have heq : (fun s : ℝ => Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * s : ℝ) : ℂ))) =
        fun s : ℝ => Complex.exp (Complex.I * (((θ + v * (x - a)) + -(v ^ 2 + 1) * s : ℝ) : ℂ)) := by
      funext s; congr 2; push_cast; ring
    rw [heq]
    refine (hasDerivAt_exp_I_linear (θ + v * (x - a)) (-(v ^ 2 + 1)) t).congr_deriv ?_
    push_cast; ring
  have harg : HasDerivAt (fun s : ℝ => (x - a - 2 * v * s) / Real.sqrt 2)
      (-2 * v / Real.sqrt 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => x - a - 2 * v * s) (-2 * v) t := by
      have hm := (hasDerivAt_id' t).const_mul (2 * v)
      exact ((hasDerivAt_const t (x - a)).sub hm).congr_deriv (by ring)
    exact (h1.div_const (Real.sqrt 2))
  have htanh : HasDerivAt (fun s : ℝ => Real.tanh ((x - a - 2 * v * s) / Real.sqrt 2))
      (-2 * v / Real.sqrt 2 * (Real.cosh ((x - a - 2 * v * t) / Real.sqrt 2) ^ 2)⁻¹) t := by
    have hd_tanh : ∀ u : ℝ, HasDerivAt Real.tanh ((Real.cosh u ^ 2)⁻¹) u := fun u => by
      have hne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
      have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hne
      have heq : Real.tanh = fun r => Real.sinh r / Real.cosh r := funext Real.tanh_eq_sinh_div_cosh
      rw [heq]
      refine h.congr_deriv ?_
      field_simp [hne]
      linarith [Real.cosh_sq_sub_sinh_sq u]
    exact ((hd_tanh _).comp t harg).congr_deriv (by ring)
  have htanhC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t htanh
  refine (hphase.mul htanhC).congr_deriv ?_
  simp only [Function.comp_apply, Complex.ofRealCLM_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_433426.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d σ Ψ hΨ hsol
    have hslice : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t) := contDiff_slice_space hΨ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Phase invariance
      intro θ x t
      set c := Complex.exp (Complex.I * (θ : ℂ))
      have hc_norm : ‖c‖ = 1 := norm_exp_I_real θ
      have hdt : deriv (fun s => c * Ψ x s) t = c * deriv (fun s => Ψ x s) t :=
        (((hΨ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t).hasDerivAt.const_mul c).deriv
      have hp1 : ∀ j y, pderivC j (fun z => c * Ψ z t) y = c * pderivC j (fun z => Ψ z t) y := by
        intro j y
        have hhd : HasDerivAt (fun s => Ψ (Function.update y j s) t) (pderivC j (fun z => Ψ z t) y) (y j) := by
          have hd := (((hslice t).of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
          have h0 : Function.update y j (y j) = y := Function.update_eq_self j y
          have hfd' : HasFDerivAt (fun z => Ψ z t) (fderiv ℝ (fun z => Ψ z t) y) (Function.update y j (y j)) := by
            rwa [h0]
          have hc := hfd'.comp_hasDerivAt (y j) (hasDerivAt_update_pi y j)
          rwa [pderivC_eq_fderiv ((hslice t).of_le (by norm_num)) y j]
        exact (hhd.const_mul c).deriv
      have hlap : laplC (fun z => c * Ψ z t) x = c * laplC (fun z => Ψ z t) x := by
        simp only [laplC, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show pderivC j (fun z => c * Ψ z t) = fun y => c * pderivC j (fun z => Ψ z t) y from
          funext (hp1 j)]
        have hjcd : ContDiff ℝ 1 (pderivC j (fun z => Ψ z t)) := by
          rw [show pderivC j (fun z => Ψ z t) = fun y => fderiv ℝ (fun z => Ψ z t) y (Pi.single j 1) from
            funext fun y => pderivC_eq_fderiv ((hslice t).of_le (by norm_num)) y j]
          exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).contDiff.comp
            ((hslice t).fderiv_right (m := 1) (by norm_num))
        have hhd : HasDerivAt (fun s => pderivC j (fun z => Ψ z t) (Function.update x j s))
            (pderivC j (pderivC j (fun z => Ψ z t)) x) (x j) := by
          have h0 : Function.update x j (x j) = x := Function.update_eq_self j x
          have hfd' : HasFDerivAt (pderivC j (fun z => Ψ z t))
              (fderiv ℝ (pderivC j (fun z => Ψ z t)) x) (Function.update x j (x j)) := by
            rw [h0]; exact (hjcd.differentiable one_ne_zero x).hasFDerivAt
          have hc := hfd'.comp_hasDerivAt (x j) (hasDerivAt_update_pi x j)
          rwa [pderivC_eq_fderiv hjcd x j]
        exact (hhd.const_mul c).deriv
      rw [hdt, hlap, norm_mul, hc_norm, one_mul]
      have hs := hsol x t
      linear_combination c * hs
    · -- Translation invariance
      intro a x t
      have hlap := laplC_comp_affine (hslice t) (1 : Matrix (Fin d) (Fin d) ℝ) (by simp) (-a) x
      have harg : (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x + -a = x - a := by
        simp [Matrix.one_mulVec, sub_eq_add_neg]
      have heq_fn : (fun y => Ψ (y - a) t) = fun y => Ψ ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec y + -a) t := by
        funext y; simp [Matrix.one_mulVec, sub_eq_add_neg]
      rw [heq_fn, hlap, harg]
      exact hsol (x - a) t
    · -- Orthogonal rotation invariance
      intro R hR x t
      have hlap := laplC_comp_affine (hslice t) R hR 0 x
      simp only [add_zero] at hlap
      rw [hlap]
      exact hsol (R.mulVec x) t
    · -- Galilean boost invariance
      intro v x t
      set φ : (Fin d → ℝ) → ℝ → ℝ :=
        fun y s => (∑ j : Fin d, v j * y j) - (∑ j : Fin d, (v j) ^ 2) * s
      set E : (Fin d → ℝ) → ℝ → ℂ := fun y s => Complex.exp (Complex.I * (φ y s : ℂ))
      set y₀ : Fin d → ℝ := fun j => x j - 2 * t * v j
      have hnormE : ‖E x t‖ = 1 := norm_exp_I_real (φ x t)
      have hΨ_t : HasDerivAt (fun s => Ψ (fun j => x j - 2 * s * v j) s)
          (deriv (fun s => Ψ y₀ s) t -
            ∑ j : Fin d, ((2 * v j : ℝ) : ℂ) * pderivC j (fun z => Ψ z t) y₀) t := by
        have hpath : HasDerivAt (fun s : ℝ => ((fun j => x j - 2 * s * v j), s))
            ((fun j => -2 * v j), (1 : ℝ)) t := by
          refine HasDerivAt.prodMk ?_ (hasDerivAt_id' t)
          rw [hasDerivAt_pi]; intro j
          exact ((hasDerivAt_const t (x j)).sub (((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const (v j))).congr_deriv (by ring)
        have hfd : HasFDerivAt (Function.uncurry Ψ) (fderiv ℝ (Function.uncurry Ψ) (y₀, t))
            ((fun j => x j - 2 * t * v j), t) :=
          ((hΨ.of_le (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
        have hc := HasFDerivAt.comp_hasDerivAt t (f := fun s : ℝ => ((fun j => x j - 2 * s * v j), s)) hfd hpath
        have hsplit : ((fun j => -2 * v j), (1 : ℝ)) =
            ((0 : Fin d → ℝ), (1 : ℝ)) + ∑ j : Fin d, (-2 * v j) • (Pi.single j (1 : ℝ), (0 : ℝ)) := by
          ext j
          · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
              zero_add, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
              add_zero]
        have hf01 : fderiv ℝ (Function.uncurry Ψ) (y₀, t) (0, 1) = deriv (fun s => Ψ y₀ s) t := by
          have hp : HasDerivAt (fun s : ℝ => (y₀, s)) ((0 : Fin d → ℝ), (1 : ℝ)) t :=
            (hasDerivAt_const t y₀).prodMk (hasDerivAt_id' t)
          exact (hfd.comp_hasDerivAt t hp).deriv.symm
        have hfj : ∀ j : Fin d,
            fderiv ℝ (Function.uncurry Ψ) (y₀, t) (Pi.single j 1, 0) = pderivC j (fun z => Ψ z t) y₀ := by
          intro j
          have h0 : Function.update y₀ j (y₀ j) = y₀ := Function.update_eq_self j y₀
          have hp : HasDerivAt (fun s : ℝ => (Function.update y₀ j s, t)) (Pi.single j 1, (0 : ℝ)) (y₀ j) :=
            (hasDerivAt_update_pi y₀ j).prodMk (hasDerivAt_const (y₀ j) t)
          have hfd' : HasFDerivAt (Function.uncurry Ψ) (fderiv ℝ (Function.uncurry Ψ) (y₀, t))
              (Function.update y₀ j (y₀ j), t) := by rwa [h0]
          exact (hfd'.comp_hasDerivAt (y₀ j) hp).deriv.symm
        refine hc.congr_deriv ?_
        rw [hsplit, map_add, map_sum, hf01]
        simp only [map_smul, hfj, Complex.real_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      have hE_t : HasDerivAt (fun s => E x s)
          (Complex.I * (-((∑ j : Fin d, (v j) ^ 2 : ℝ) : ℂ)) * E x t) t := by
        have heq : (fun s => E x s) = fun s =>
            Complex.exp (Complex.I * (((∑ j : Fin d, v j * x j) +
              -(∑ j : Fin d, (v j) ^ 2) * s : ℝ) : ℂ)) := by
          funext s; simp only [E, φ]; congr 2; push_cast; ring
        rw [heq]
        refine (hasDerivAt_exp_I_linear _ _ t).congr_deriv ?_
        simp only [E, φ]; congr 2; congr 1
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      have hdt := (hE_t.mul hΨ_t).deriv
      have hlap_gal : laplC (fun y => E y t * Ψ (fun j => y j - 2 * t * v j) t) x =
          E x t * (laplC (fun z => Ψ z t) y₀ +
            2 * Complex.I * ∑ j : Fin d, (v j : ℂ) * pderivC j (fun z => Ψ z t) y₀ -
            (((∑ j : Fin d, (v j) ^ 2 : ℝ) : ℂ) * Ψ y₀ t)) := by
        have hp_prod : ∀ j (y : Fin d → ℝ),
            pderivC j (fun z => E z t * Ψ (fun k => z k - 2 * t * v k) t) y =
              E y t * (Complex.I * (v j : ℂ) * Ψ (fun k => y k - 2 * t * v k) t +
                pderivC j (fun z => Ψ z t) (fun k => y k - 2 * t * v k)) := by
          intro j y
          have hEj : HasDerivAt (fun s => E (Function.update y j s) t)
              (Complex.I * (v j : ℂ) * E y t) (y j) := by
            have hlin : HasDerivAt (fun s => φ (Function.update y j s) t) (v j) (y j) := by
              change HasDerivAt (fun s => (∑ k, v k * Function.update y j s k) -
                (∑ k, (v k) ^ 2) * t) (v j) (y j)
              have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
                show HasDerivAt (fun s => v k * Function.update y j s k)
                    (if k = j then v j else 0) (y j) from by
                  by_cases hkj : k = j
                  · subst hkj
                    simpa only [Function.update_self, if_true, mul_one] using
                      (hasDerivAt_id' (y k)).const_mul (v k)
                  · simpa only [Function.update_of_ne hkj, if_neg hkj] using
                      hasDerivAt_const (y j) (v k * y k)
              simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_zero] using
                hs.sub_const ((∑ k : Fin d, (v k) ^ 2) * t)
            have hC := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (y j) hlin).const_mul Complex.I
            refine hC.cexp.congr_deriv ?_
            simp only [E, Function.update_eq_self, Function.comp_apply, Complex.ofRealCLM_apply]
            ring
          have hΨj : HasDerivAt (fun s => Ψ (fun k => Function.update y j s k - 2 * t * v k) t)
              (pderivC j (fun z => Ψ z t) (fun k => y k - 2 * t * v k)) (y j) := by
            have htr : (fun s => (fun k => Function.update y j s k - 2 * t * v k)) =
                fun s => Function.update (fun k => y k - 2 * t * v k) j (s - 2 * t * v j) := by
              funext s k; by_cases hkj : k = j
              · subst hkj; simp [Function.update_self]
              · simp [Function.update_of_ne hkj]
            change HasDerivAt (fun s => Ψ ((fun s k => Function.update y j s k - 2 * t * v k) s) t) _ _
            rw [htr]
            have h0 : Function.update (fun k => y k - 2 * t * v k) j (y j - 2 * t * v j) =
                fun k => y k - 2 * t * v k := Function.update_eq_self j _
            have hupd : HasDerivAt (fun s => Function.update (fun k => y k - 2 * t * v k) j (s - 2 * t * v j))
                (Pi.single j 1) (y j) := by
              rw [hasDerivAt_pi]; intro k
              by_cases hkj : k = j
              · subst hkj
                simpa only [Function.update_self, Pi.single_eq_same] using
                  (hasDerivAt_id' (y k)).sub_const (2 * t * v k)
              · simpa only [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj] using
                  hasDerivAt_const (y j) (y k - 2 * t * v k)
            have hfd' : HasFDerivAt (fun z => Ψ z t)
                (fderiv ℝ (fun z => Ψ z t) (fun k => y k - 2 * t * v k))
                (Function.update (fun k => y k - 2 * t * v k) j (y j - 2 * t * v j)) := by
              rw [h0]; exact (((hslice t).of_le (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
            exact (hfd'.comp_hasDerivAt (y j) hupd).congr_deriv
              (pderivC_eq_fderiv ((hslice t).of_le (by norm_num)) _ j).symm
          have hd := (hEj.mul hΨj).deriv
          simp only [Function.update_eq_self] at hd
          exact hd.trans (by ring)
        simp only [laplC]
        have hterm : ∀ j : Fin d,
            pderivC j (pderivC j (fun z => E z t * Ψ (fun k => z k - 2 * t * v k) t)) x =
              E x t * (pderivC j (pderivC j (fun z => Ψ z t)) y₀ +
                2 * Complex.I * (v j : ℂ) * pderivC j (fun z => Ψ z t) y₀ -
                ((v j : ℂ) ^ 2) * Ψ y₀ t) := by
          intro j
          rw [show pderivC j (fun z => E z t * Ψ (fun k => z k - 2 * t * v k) t) =
              fun y => E y t * (Complex.I * (v j : ℂ) * Ψ (fun k => y k - 2 * t * v k) t +
                pderivC j (fun z => Ψ z t) (fun k => y k - 2 * t * v k)) from funext (hp_prod j)]
          have hEj : HasDerivAt (fun s => E (Function.update x j s) t)
              (Complex.I * (v j : ℂ) * E x t) (x j) := by
            have hlin : HasDerivAt (fun s => φ (Function.update x j s) t) (v j) (x j) := by
              change HasDerivAt (fun s => (∑ k, v k * Function.update x j s k) -
                (∑ k, (v k) ^ 2) * t) (v j) (x j)
              have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
                show HasDerivAt (fun s => v k * Function.update x j s k)
                    (if k = j then v j else 0) (x j) from by
                  by_cases hkj : k = j
                  · subst hkj; simpa only [Function.update_self, if_true, mul_one] using
                      (hasDerivAt_id' (x k)).const_mul (v k)
                  · simpa only [Function.update_of_ne hkj, if_neg hkj] using
                      hasDerivAt_const (x j) (v k * x k)
              simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_zero] using
                hs.sub_const ((∑ k : Fin d, (v k) ^ 2) * t)
            exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x j) hlin).const_mul Complex.I).cexp.congr_deriv
              (by simp only [E, Function.update_eq_self, Function.comp_apply, Complex.ofRealCLM_apply]; ring)
          have hshift : ∀ {g : (Fin d → ℝ) → ℂ}, ContDiff ℝ 1 g →
              HasDerivAt (fun s => g (fun k => Function.update x j s k - 2 * t * v k))
                (pderivC j g y₀) (x j) := fun {g} hg => by
            have htr : (fun s => (fun k => Function.update x j s k - 2 * t * v k)) =
                fun s => Function.update y₀ j (s - 2 * t * v j) := by
              funext s k; by_cases hkj : k = j
              · subst hkj; simp [Function.update_self, y₀]
              · simp [Function.update_of_ne hkj, y₀]
            change HasDerivAt (fun s => g ((fun s k => Function.update x j s k - 2 * t * v k) s)) _ _
            rw [htr]
            have h0 : Function.update y₀ j (x j - 2 * t * v j) = y₀ := Function.update_eq_self j y₀
            have hupd : HasDerivAt (fun s => Function.update y₀ j (s - 2 * t * v j))
                (Pi.single j 1) (x j) := by
              rw [hasDerivAt_pi]; intro k
              by_cases hkj : k = j
              · subst hkj; simpa only [Function.update_self, Pi.single_eq_same] using
                  (hasDerivAt_id' (x k)).sub_const (2 * t * v k)
              · simpa only [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj] using
                  hasDerivAt_const (x j) (y₀ k)
            have hfd' : HasFDerivAt g (fderiv ℝ g y₀)
                (Function.update y₀ j (x j - 2 * t * v j)) := by
              rw [h0]; exact (hg.differentiable one_ne_zero y₀).hasFDerivAt
            exact (hfd'.comp_hasDerivAt (x j) hupd).congr_deriv (pderivC_eq_fderiv hg y₀ j).symm
          have hpdj_cd : ContDiff ℝ 1 (pderivC j (fun z => Ψ z t)) := by
            rw [show pderivC j (fun z => Ψ z t) = fun y => fderiv ℝ (fun z => Ψ z t) y (Pi.single j 1) from
              funext fun y => pderivC_eq_fderiv ((hslice t).of_le (by norm_num)) y j]
            exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).contDiff.comp
              ((hslice t).fderiv_right (m := 1) (by norm_num))
          have hinner := ((hshift ((hslice t).of_le (by norm_num))).const_mul (Complex.I * (v j : ℂ))).add
            (hshift hpdj_cd)
          have hd := (hEj.mul hinner).deriv
          simp only [Pi.add_apply, Function.update_eq_self] at hd
          exact hd.trans (by
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination E x t * (v j : ℂ) ^ 2 * Ψ y₀ t * hI2)
        simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        congr 1; simp only [Finset.mul_sum, mul_assoc, ← Finset.sum_mul,
          Complex.ofReal_sum, Complex.ofReal_pow]
      have hdt' : deriv (fun s => E x s * Ψ (fun j => x j - 2 * s * v j) s) t = _ := hdt
      change Complex.I * deriv (fun s => E x s * Ψ (fun j => x j - 2 * s * v j) s) t =
        -laplC (fun y => E y t * Ψ (fun j => y j - 2 * t * v j) t) x +
          ((‖E x t * Ψ y₀ t‖ ^ σ : ℝ) : ℂ) * (E x t * Ψ y₀ t)
      rw [hdt', hlap_gal, norm_mul, hnormE, one_mul]
      have hs := hsol y₀ t
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hsum2 : (∑ j : Fin d, ((2 * v j : ℝ) : ℂ) * pderivC j (fun z => Ψ z t) y₀) =
          2 * ∑ j : Fin d, (v j : ℂ) * pderivC j (fun z => Ψ z t) y₀ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      rw [hsum2]
      linear_combination E x t * hs - E x t * ((∑ j : Fin d, (v j) ^ 2 : ℝ) : ℂ) * Ψ y₀ t * hI2
    · -- Scaling invariance
      intro lam hσ hlam x t
      have hdt : deriv (fun s => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (lam • x) (lam ^ 2 * s)) t =
          ((lam ^ (2 / σ) * lam ^ 2 : ℝ) : ℂ) * deriv (fun s => Ψ (lam • x) s) (lam ^ 2 * t) := by
        have hΨt : HasDerivAt (fun s => Ψ (lam • x) s) (deriv (fun s => Ψ (lam • x) s) (lam ^ 2 * t))
            (lam ^ 2 * t) :=
          ((hΨ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) _).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => lam ^ 2 * s) (lam ^ 2) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (lam ^ 2)
        have hd : HasDerivAt (fun s => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (lam • x) (lam ^ 2 * s))
            (((lam ^ (2 / σ) * lam ^ 2 : ℝ) : ℂ) * deriv (fun s => Ψ (lam • x) s) (lam ^ 2 * t)) t :=
          ((HasDerivAt.scomp t hΨt hlin).const_mul ((lam ^ (2 / σ) : ℝ) : ℂ)).congr_deriv
            (by simp only [Complex.real_smul, Complex.ofReal_mul]; ring)
        exact hd.deriv
      have hlap : laplC (fun y => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (lam • y) (lam ^ 2 * t)) x =
          ((lam ^ (2 / σ) * lam ^ 2 : ℝ) : ℂ) * laplC (fun z => Ψ z (lam ^ 2 * t)) (lam • x) := by
        let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := lam • ContinuousLinearMap.id ℝ (Fin d → ℝ)
        have hcd := hslice (lam ^ 2 * t)
        have hg_cd : ContDiff ℝ 2 (fun y => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (L y) (lam ^ 2 * t)) :=
          contDiff_const.mul (hcd.comp L.contDiff)
        change ∑ j : Fin d, pderivC j (pderivC j (fun y => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (L y) (lam ^ 2 * t))) x =
          ((lam ^ (2 / σ) * lam ^ 2 : ℝ) : ℂ) * ∑ j : Fin d, pderivC j (pderivC j (fun z => Ψ z (lam ^ 2 * t))) (L x)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderivC2_eq_snd_fderiv hg_cd x j j, pderivC2_eq_snd_fderiv hcd (L x) j j]
        have hf1 : ∀ y, fderiv ℝ (fun z => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (L z) (lam ^ 2 * t)) y =
            ((lam ^ (2 / σ) : ℝ) : ℂ) • (fderiv ℝ (fun z => Ψ z (lam ^ 2 * t)) (L y)).comp L := fun y => by
          have h1 := ((hcd.of_le (by norm_num)).differentiable one_ne_zero (L y)).hasFDerivAt
          have hc := h1.comp y L.hasFDerivAt
          exact (hc.const_mul ((lam ^ (2 / σ) : ℝ) : ℂ)).fderiv
        have hf2 : fderiv ℝ (fderiv ℝ (fun z => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (L z) (lam ^ 2 * t))) x
            (Pi.single j 1) (Pi.single j 1) =
            fderiv ℝ (fun y => ((lam ^ (2 / σ) : ℝ) : ℂ) *
              (fderiv ℝ (fun z => Ψ z (lam ^ 2 * t)) (L y)) (L (Pi.single j 1))) x (Pi.single j 1) := by
          have hdeq : (fun y => fderiv ℝ (fun z => ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (L z) (lam ^ 2 * t)) y (Pi.single j 1)) =
              fun y => ((lam ^ (2 / σ) : ℝ) : ℂ) *
                (fderiv ℝ (fun z => Ψ z (lam ^ 2 * t)) (L y)) (L (Pi.single j 1)) := by
            funext y; rw [hf1 y]; rfl
          rw [← hdeq]
          have hdf := ((hg_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
          exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x hdf).fderiv ▸ rfl
        rw [hf2]
        have hdf := ((hcd.fderiv_right (by norm_num)).differentiable one_ne_zero (L x)).hasFDerivAt
        have hc := ((ContinuousLinearMap.apply ℝ ℂ (L (Pi.single j (1 : ℝ)))).hasFDerivAt.comp x
          (hdf.comp x L.hasFDerivAt)).const_mul ((lam ^ (2 / σ) : ℝ) : ℂ)
        change fderiv ℝ (fun y => ((lam ^ (2 / σ) : ℝ) : ℂ) *
          (⇑((ContinuousLinearMap.apply ℝ ℂ) (L (Pi.single j 1))) ∘
            (fderiv ℝ fun y => Ψ y (lam ^ 2 * t)) ∘ ⇑L) y) x (Pi.single j 1) = _
        rw [hc.fderiv]
        simp only [L, Function.comp_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.id_apply, map_smul,
          smul_apply, Complex.real_smul]
        rw [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      have hpow : (‖((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (lam • x) (lam ^ 2 * t)‖ : ℝ) ^ σ =
          lam ^ 2 * ‖Ψ (lam • x) (lam ^ 2 * t)‖ ^ σ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _),
            Real.mul_rpow (Real.rpow_nonneg hlam.le _) (norm_nonneg _),
            ← Real.rpow_mul hlam.le, div_mul_cancel₀ 2 hσ, Real.rpow_two]
      rw [hdt, hlap, hpow]
      have hs := hsol (lam • x) (lam ^ 2 * t)
      have hcast : ((lam ^ (2 / σ) * lam ^ 2 : ℝ) : ℂ) =
          ((lam ^ (2 / σ) : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_mul]
      linear_combination ((lam ^ (2 / σ) : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * hs
  · -- Periodic 1D mass conservation
    intro σ L V Ψ hL hΨ hsol hper t₀
    let ρ : ℝ → ℝ → ℝ := fun x t => ‖Ψ x t‖ ^ 2
    have hρ_eq : ∀ x t, ρ x t = (Ψ x t).re ^ 2 + (Ψ x t).im ^ 2 := fun x t => by
      dsimp only [ρ]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hρ_dt : ∀ x t, HasDerivAt (fun s => ρ x s)
        (-2 * (starRingEnd ℂ (Ψ x t) * deriv (fun z => deriv (fun r => Ψ r t) z) x).im) t := by
      intro x t
      have hΨt : HasDerivAt (fun s => Ψ x s) (deriv (fun s => Ψ x s) t) t :=
        ((hΨ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t).hasDerivAt
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hΨt
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hΨt
      have hd : HasDerivAt (fun s => ρ x s)
          (2 * (Ψ x t).re * (deriv (fun s => Ψ x s) t).re +
           2 * (Ψ x t).im * (deriv (fun s => Ψ x s) t).im) t := by
        rw [show (fun s => ρ x s) = fun s => (Ψ x s).re ^ 2 + (Ψ x s).im ^ 2 from
          funext fun s => hρ_eq x s]
        exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by
          simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
      refine hd.congr_deriv ?_
      have heq : 2 * (Ψ x t).re * (deriv (fun s => Ψ x s) t).re +
          2 * (Ψ x t).im * (deriv (fun s => Ψ x s) t).im =
          2 * (starRingEnd ℂ (Ψ x t) * (Complex.I * deriv (fun s => Ψ x s) t)).im := by
        simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.I_re, Complex.I_im]; ring
      rw [heq, hsol x t]
      simp only [mul_add, mul_neg, Complex.add_im, Complex.neg_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, mul_zero, sub_zero, add_zero]
      ring
    -- Dominated differentiation under interval integral on [0, L]
    have hK_bdd : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
        ‖-2 * (starRingEnd ℂ (Ψ x t) * deriv (fun z => deriv (fun r => Ψ r t) z) x).im‖ ≤ C := by
      have hcd_d1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hΨ.fderiv_right (by norm_num))
      have hcont_d2 : Continuous (fun p : ℝ × ℝ =>
          fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0)) p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp
          (hcd_d1.continuous_fderiv one_ne_zero)
      have hux : ∀ x t, deriv (fun z => deriv (fun r => Ψ r t) z) x =
          fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0)) (x, t) (1, 0) := by
        intro x t
        have h1 : ∀ z, deriv (fun r => Ψ r t) z = fderiv ℝ (Function.uncurry Ψ) (z, t) (1, 0) := by
          intro z
          have hfd := ((hΨ.of_le (by norm_num)).differentiable one_ne_zero (z, t)).hasFDerivAt
          exact (hfd.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t))).deriv
        rw [show (fun z => deriv (fun r => Ψ r t) z) =
            fun z => fderiv ℝ (Function.uncurry Ψ) (z, t) (1, 0) from funext h1]
        have hfd := (hcd_d1.differentiable one_ne_zero (x, t)).hasFDerivAt
        exact (hfd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))).deriv
      have hcont : Continuous (fun p : ℝ × ℝ =>
          ‖-2 * (starRingEnd ℂ (Ψ p.1 p.2) * deriv (fun z => deriv (fun r => Ψ r p.2) z) p.1).im‖) := by
        rw [show (fun p : ℝ × ℝ =>
            ‖-2 * (starRingEnd ℂ (Ψ p.1 p.2) * deriv (fun z => deriv (fun r => Ψ r p.2) z) p.1).im‖) =
            fun p : ℝ × ℝ =>
              ‖-2 * (starRingEnd ℂ (Function.uncurry Ψ p) *
                fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0)) p (1, 0)).im‖ from
          funext fun p => by rw [hux p.1 p.2]; rfl]
        exact (continuous_const.mul (Complex.continuous_im.comp
          ((Complex.continuous_conj.comp hΨ.continuous).mul hcont_d2))).norm
      have hcomp : IsCompact (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨C, fun x hx t ht => ?_⟩
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC (x, t) ⟨hx, ht⟩
    obtain ⟨C, hC⟩ := hK_bdd
    have hcont_t : ∀ t, Continuous (fun x => ρ x t) := fun t => by
      have : Continuous (fun x => Ψ x t) := hΨ.continuous.comp (continuous_id.prodMk continuous_const)
      exact this.norm.pow 2
    have hcont_dt : ∀ t, Continuous (fun x =>
        -2 * (starRingEnd ℂ (Ψ x t) * deriv (fun z => deriv (fun r => Ψ r t) z) x).im) := by
      intro t
      have hcd_d1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hΨ.fderiv_right (by norm_num))
      have hcont_d2 : Continuous (fun x : ℝ =>
          fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0)) (x, t) (1, 0)) :=
        ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp
          (hcd_d1.continuous_fderiv one_ne_zero)).comp (continuous_id.prodMk continuous_const)
      have hux : ∀ x, deriv (fun z => deriv (fun r => Ψ r t) z) x =
          fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0)) (x, t) (1, 0) := by
        intro x
        have h1 : ∀ z, deriv (fun r => Ψ r t) z = fderiv ℝ (Function.uncurry Ψ) (z, t) (1, 0) := by
          intro z
          have hfd := ((hΨ.of_le (by norm_num)).differentiable one_ne_zero (z, t)).hasFDerivAt
          exact (hfd.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t))).deriv
        rw [show (fun z => deriv (fun r => Ψ r t) z) =
            fun z => fderiv ℝ (Function.uncurry Ψ) (z, t) (1, 0) from funext h1]
        have hfd := (hcd_d1.differentiable one_ne_zero (x, t)).hasFDerivAt
        exact (hfd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))).deriv
      rw [show (fun x => -2 * (starRingEnd ℂ (Ψ x t) * deriv (fun z => deriv (fun r => Ψ r t) z) x).im) =
          fun x => -2 * (starRingEnd ℂ (Ψ x t) *
            fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0)) (x, t) (1, 0)).im from
        funext fun x => by rw [hux x]]
      exact continuous_const.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp (hΨ.continuous.comp (continuous_id.prodMk continuous_const))).mul hcont_d2))
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume)
      (F := fun s x => ρ x s)
      (F' := fun s x => -2 * (starRingEnd ℂ (Ψ x s) * deriv (fun z => deriv (fun r => Ψ r s) z) x).im)
      (bound := fun _ => C) (s := Metric.ball t₀ 1)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall fun s => (hcont_t s).aestronglyMeasurable)
      ((hcont_t t₀).intervalIntegrable 0 L)
      (hcont_dt t₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x hx s hs => by
        rw [Set.uIoc_of_le hL.le] at hx
        have hs' : s ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; constructor <;> linarith
        exact hC x ⟨hx.1.le, hx.2⟩ s hs')
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Filter.Eventually.of_forall fun x _ s _ => hρ_dt x s)
    rw [hdiff_int.2.deriv]
    let J : ℝ → ℝ := fun x => -2 * (starRingEnd ℂ (Ψ x t₀) * deriv (fun r => Ψ r t₀) x).im
    have hJ_d : ∀ x : ℝ, HasDerivAt J
        (-2 * (starRingEnd ℂ (Ψ x t₀) * deriv (fun z => deriv (fun r => Ψ r t₀) z) x).im) x := by
      intro x
      have hcd_x : ContDiff ℝ 2 (fun r => Ψ r t₀) :=
        hΨ.comp (contDiff_id.prodMk contDiff_const)
      have hΨx : HasDerivAt (fun r => Ψ r t₀) (deriv (fun r => Ψ r t₀) x) x :=
        ((hcd_x.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt
      have hΨxx : HasDerivAt (fun z => deriv (fun r => Ψ r t₀) z)
          (deriv (fun z => deriv (fun r => Ψ r t₀) z) x) x :=
        ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (fun r => Ψ r t₀) from hcd_x)).2.2.differentiable
          one_ne_zero x).hasDerivAt
      have hcΨx : HasDerivAt (fun r => starRingEnd ℂ (Ψ r t₀))
          (starRingEnd ℂ (deriv (fun r => Ψ r t₀) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hΨx
      have hprod := hcΨx.mul hΨxx
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hprod
      refine (him.const_mul (-2)).congr_deriv ?_
      simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hJ_d x)
      ((hcont_dt t₀).intervalIntegrable 0 L)]
    simp only [J, (hper t₀).1, (hper t₀).2, sub_self]
  · -- Exact 1D defocusing cubic dark soliton
    intro θ a v x t
    have hdt := (contDiff_darkSoliton_t (θ := θ) (a := a) (v := v) (x := x) t).deriv
    have hdx_all : ∀ r : ℝ, HasDerivAt (fun y => darkSoliton1D θ a v y t)
        (Complex.exp (Complex.I * ((θ + v * (r - a) - (v ^ 2 + 1) * t : ℝ) : ℂ)) *
          (Complex.I * (v : ℂ) * ((Real.tanh ((r - a - 2 * v * t) / Real.sqrt 2) : ℝ) : ℂ) +
            ((1 / Real.sqrt 2 * (Real.cosh ((r - a - 2 * v * t) / Real.sqrt 2) ^ 2)⁻¹ : ℝ) : ℂ))) r := by
      intro r
      have hph : HasDerivAt
          (fun y : ℝ => Complex.exp (Complex.I * ((θ + v * (y - a) - (v ^ 2 + 1) * t : ℝ) : ℂ)))
          (Complex.I * (v : ℂ) *
            Complex.exp (Complex.I * ((θ + v * (r - a) - (v ^ 2 + 1) * t : ℝ) : ℂ))) r := by
        have heq : (fun y : ℝ => Complex.exp (Complex.I * ((θ + v * (y - a) - (v ^ 2 + 1) * t : ℝ) : ℂ))) =
            fun y : ℝ => Complex.exp (Complex.I * (((θ - v * a - (v ^ 2 + 1) * t) + v * y : ℝ) : ℂ)) := by
          funext y; congr 2; push_cast; ring
        rw [heq]
        refine (hasDerivAt_exp_I_linear _ v r).congr_deriv ?_
        push_cast; ring
      have harg : HasDerivAt (fun y : ℝ => (y - a - 2 * v * t) / Real.sqrt 2) (1 / Real.sqrt 2) r :=
        (((hasDerivAt_id' r).sub_const a).sub_const (2 * v * t)).div_const (Real.sqrt 2)
      have hd_tanh : ∀ u : ℝ, HasDerivAt Real.tanh ((Real.cosh u ^ 2)⁻¹) u := fun u => by
        have hne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
        have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hne
        rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
        exact h.congr_deriv (by field_simp [hne]; linarith [Real.cosh_sq_sub_sinh_sq u])
      have htC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r ((hd_tanh _).comp r harg)
      refine (hph.mul htC).congr_deriv ?_
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; ring
    have hdeq : (fun r => deriv (fun y => darkSoliton1D θ a v y t) r) =
        fun r => Complex.exp (Complex.I * ((θ + v * (r - a) - (v ^ 2 + 1) * t : ℝ) : ℂ)) *
          (Complex.I * (v : ℂ) * ((Real.tanh ((r - a - 2 * v * t) / Real.sqrt 2) : ℝ) : ℂ) +
            ((1 / Real.sqrt 2 * (Real.cosh ((r - a - 2 * v * t) / Real.sqrt 2) ^ 2)⁻¹ : ℝ) : ℂ)) :=
      funext fun r => (hdx_all r).deriv
    have hxx : deriv (fun z => deriv (fun r => darkSoliton1D θ a v r t) z) x =
        Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * t : ℝ) : ℂ)) *
          (-((v ^ 2 : ℝ) : ℂ) * ((Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2) : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) *
              (((Real.cosh ((x - a - 2 * v * t) / Real.sqrt 2) ^ 2)⁻¹ : ℝ) : ℂ) -
            ((Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2) *
              (Real.cosh ((x - a - 2 * v * t) / Real.sqrt 2) ^ 2)⁻¹ : ℝ) : ℂ)) := by
      rw [hdeq]
      set u := (x - a - 2 * v * t) / Real.sqrt 2
      have hph : HasDerivAt
          (fun y : ℝ => Complex.exp (Complex.I * ((θ + v * (y - a) - (v ^ 2 + 1) * t : ℝ) : ℂ)))
          (Complex.I * (v : ℂ) *
            Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * t : ℝ) : ℂ))) x := by
        have heq : (fun y : ℝ => Complex.exp (Complex.I * ((θ + v * (y - a) - (v ^ 2 + 1) * t : ℝ) : ℂ))) =
            fun y : ℝ => Complex.exp (Complex.I * (((θ - v * a - (v ^ 2 + 1) * t) + v * y : ℝ) : ℂ)) := by
          funext y; congr 2; push_cast; ring
        rw [heq]
        refine (hasDerivAt_exp_I_linear _ v x).congr_deriv ?_
        push_cast; ring
      have harg : HasDerivAt (fun y : ℝ => (y - a - 2 * v * t) / Real.sqrt 2) (1 / Real.sqrt 2) x :=
        (((hasDerivAt_id' x).sub_const a).sub_const (2 * v * t)).div_const (Real.sqrt 2)
      have hd_tanh : ∀ w : ℝ, HasDerivAt Real.tanh ((Real.cosh w ^ 2)⁻¹) w := fun w => by
        have hne : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
        have h := (Real.hasDerivAt_sinh w).div (Real.hasDerivAt_cosh w) hne
        rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
        exact h.congr_deriv (by field_simp [hne]; linarith [Real.cosh_sq_sub_sinh_sq w])
      have hd_sech2 : ∀ w : ℝ, HasDerivAt (fun s => (Real.cosh s ^ 2)⁻¹)
          (-2 * Real.tanh w * (Real.cosh w ^ 2)⁻¹) w := fun w => by
        have hcne : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
        have hc2 : HasDerivAt (fun s => Real.cosh s ^ 2) (2 * Real.cosh w * Real.sinh w) w :=
          ((Real.hasDerivAt_cosh w).pow 2).congr_deriv (by push_cast; ring)
        refine (hc2.inv (pow_ne_zero 2 hcne)).congr_deriv ?_
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcne]
      have ht1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hd_tanh u).comp x harg)).const_mul (Complex.I * (v : ℂ))
      have ht2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (((hd_sech2 u).comp x harg).const_mul (1 / Real.sqrt 2))
      refine (hph.mul (ht1.add ht2)).deriv.trans ?_
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsq2ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2v : (2 : ℝ) / Real.sqrt 2 * v = Real.sqrt 2 * v := by
        field_simp [hsq2ne]; rw [Real.sq_sqrt (by norm_num)]
      have hinv2 : (1 : ℝ) / Real.sqrt 2 * (1 / Real.sqrt 2 * (-2)) = -1 := by
        field_simp [hsq2ne]; linarith
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h2vC : ((2 : ℂ) / (Real.sqrt 2 : ℂ)) * (v : ℂ) = (Real.sqrt 2 : ℂ) * (v : ℂ) := by
        exact_mod_cast h2v
      have hinv2C : (1 : ℂ) / (Real.sqrt 2 : ℂ) * (1 / (Real.sqrt 2 : ℂ) * (-2)) = -1 := by
        exact_mod_cast hinv2
      have hu_eq : (x - a - 2 * v * t) / Real.sqrt 2 = u := rfl
      simp only [hu_eq, Function.comp_apply, Pi.add_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
      linear_combination
        Complex.exp (Complex.I * ((θ : ℂ) + (v : ℂ) * ((x : ℂ) - (a : ℂ)) - ((v : ℂ) ^ 2 + 1) * (t : ℂ))) *
          ((v : ℂ) ^ 2 * ((Real.tanh u : ℝ) : ℂ) * hI2 +
           Complex.I * (((Real.cosh u : ℝ) : ℂ) ^ 2)⁻¹ * h2vC +
           ((Real.tanh u : ℝ) : ℂ) * (((Real.cosh u : ℝ) : ℂ) ^ 2)⁻¹ * hinv2C)
    rw [hdt, hxx]
    have hnorm : ‖darkSoliton1D θ a v x t‖ ^ 2 =
        Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2) ^ 2 := by
      simp only [darkSoliton1D, norm_mul, norm_exp_I_real, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hsech : (Real.cosh ((x - a - 2 * v * t) / Real.sqrt 2) ^ 2)⁻¹ =
        1 - Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2) ^ 2 := by
      have hcne : Real.cosh ((x - a - 2 * v * t) / Real.sqrt 2) ≠ 0 := (Real.cosh_pos _).ne'
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcne]
      linarith [Real.cosh_sq_sub_sinh_sq ((x - a - 2 * v * t) / Real.sqrt 2)]
    rw [hnorm, hsech]
    simp only [darkSoliton1D]
    set E := Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * t : ℝ) : ℂ))
    set th : ℝ := Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h2s : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      have hs : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]; linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2sC : (2 : ℂ) / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by exact_mod_cast h2s
    push_cast
    linear_combination E * (-2 * ((v : ℂ) ^ 2 + 1) * (th : ℂ) * hI2 +
      ((v : ℂ) ^ 2 + 1) * (th : ℂ) * hI2 -
      Complex.I * (v : ℂ) * (1 - (th : ℂ) ^ 2) * h2sC)
  · -- Phase symmetry breaking by log(z / z*)
    dsimp only
    rw [mul_one, map_one, div_one, Complex.log_one]
    have hval : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; norm_num
    rw [hval, Complex.conj_I, div_neg, div_self Complex.I_ne_zero, Complex.log_neg_one]
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im, mul_one, mul_zero, add_zero] at hi
    linarith [Real.pi_pos]
  · -- Translation symmetry breaking
    intro V x₀ x₁ hne
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h; have := congrFun h 0; norm_num at this
    · intro h; have := congrFun h x₁
      simp only [mul_one, sub_sub_cancel] at this
      exact hne this.symm
  · -- Rotation symmetry breaking
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · change (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]).transpose * Matrix.of ![![(0 : ℝ), -1], ![1, 0]] = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · change Matrix.det (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) = 1
      rw [Matrix.det_fin_two]; norm_num
    · intro h
      have h1 := congrFun h ![1, 0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      norm_num at h1
