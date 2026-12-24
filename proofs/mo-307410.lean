import OMAStatements.S_mo_307410
import Mathlib

open Matrix intervalIntegral

private def gamma (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-Complex.I * (v 2 : ℂ), -(v 1 : ℂ) - Complex.I * (v 0 : ℂ)],
              ![(v 1 : ℂ) - Complex.I * (v 0 : ℂ), Complex.I * (v 2 : ℂ)]]

private def Pchir (s : ℝ) (N : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + ((s : ℂ) * Complex.I) • gamma N

private lemma gamma_anticomm (v w : Fin 3 → ℝ) :
    gamma v * gamma w + gamma w * gamma v =
      ((-2 * ∑ k : Fin 3, v k * w k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma, Fin.sum_univ_three] <;>
    apply Complex.ext <;> simp <;> ring

private lemma gamma_sq (v : Fin 3 → ℝ) :
    gamma v * gamma v =
      ((-(∑ k : Fin 3, (v k) ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gamma, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue,
      ite_true, smul_eq_mul, mul_one, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_pow] <;>
    apply Complex.ext <;> simp [pow_two] <;> ring

private lemma gamma_skew (v : Fin 3 → ℝ) : star (gamma v) = -gamma v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma, Matrix.star_apply] <;>
    apply Complex.ext <;> simp

private lemma igamma_sq (N : Fin 3 → ℝ) (hN : ∑ k : Fin 3, (N k) ^ 2 = 1) :
    (Complex.I • gamma N) * (Complex.I • gamma N) = 1 := by
  rw [smul_mul_smul_comm, gamma_sq, hN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.I_mul_I]

private lemma igamma_herm (N : Fin 3 → ℝ) :
    star (Complex.I • gamma N) = Complex.I • gamma N := by
  rw [star_smul, gamma_skew]
  ext i j; simp

private lemma contDiff_upd {d : ℕ} (y : Fin d → ℝ) (i : Fin d) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t : ℝ => Function.update y i t) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases hji : j = i
  · subst hji
    have : (fun t : ℝ => Function.update y j t j) = id := funext fun t => Function.update_self j t y
    rw [this]; exact contDiff_id
  · have : (fun t : ℝ => Function.update y i t j) = fun _ => y j :=
      funext fun t => Function.update_of_ne hji t y
    rw [this]; exact contDiff_const

private lemma hasFDerivAt_upd {d : ℕ} (y : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasFDerivAt (fun s : ℝ => Function.update y i s)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i 1)) t := by
  have h1 : HasFDerivAt (fun s : ℝ => Function.update y i s)
      (ContinuousLinearMap.pi fun j => if j = i then (1 : ℝ →L[ℝ] ℝ) else 0) t := by
    rw [hasFDerivAt_pi]; intro j
    by_cases hji : j = i
    · subst hji
      have heq : (fun s : ℝ => Function.update y j s j) = id := funext fun s => Function.update_self j s y
      rw [heq, if_pos rfl]
      exact hasFDerivAt_id (𝕜 := ℝ) t
    · have heq : (fun s : ℝ => Function.update y i s j) = fun _ => y j :=
        funext fun s => Function.update_of_ne hji s y
      rw [heq, if_neg hji]
      exact hasFDerivAt_const (𝕜 := ℝ) (y j) t
  refine h1.congr_fderiv ?_
  ext j
  by_cases hji : j = i <;> simp [hji, Pi.single_apply]

private lemma hasDerivAt_comp_upd {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin d → ℝ) → E} {g' : (Fin d → ℝ) →L[ℝ] E}
    (y : Fin d → ℝ) (i : Fin d) (hg : HasFDerivAt g g' y) :
    HasDerivAt (fun t : ℝ => g (Function.update y i t)) (g' (Pi.single i 1)) (y i) := by
  have hg' : HasFDerivAt g g' (Function.update y i (y i)) := by rwa [Function.update_eq_self]
  have hc := hg'.comp (y i) (hasFDerivAt_upd y i (y i))
  simpa [Function.comp_def] using hc.hasDerivAt

private lemma hasDerivAt_complex_of_re_im {f : ℝ → ℂ} {t : ℝ}
    (hr : ContDiff ℝ 1 (fun s => (f s).re)) (hi : ContDiff ℝ 1 (fun s => (f s).im)) :
    HasDerivAt f ⟨deriv (fun s => (f s).re) t, deriv (fun s => (f s).im) t⟩ t := by
  have h1 : HasDerivAt (fun s => ((f s).re : ℂ)) ((deriv (fun s => (f s).re) t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hr.differentiable one_ne_zero t).hasDerivAt
  have h2 : HasDerivAt (fun s => ((f s).im : ℂ) * Complex.I)
      (((deriv (fun s => (f s).im) t : ℝ) : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hi.differentiable one_ne_zero t).hasDerivAt).mul_const _
  have hsum : HasDerivAt (fun s => ((f s).re : ℂ) + ((f s).im : ℂ) * Complex.I)
      (((deriv (fun s => (f s).re) t : ℝ) : ℂ) + ((deriv (fun s => (f s).im) t : ℝ) : ℂ) * Complex.I) t :=
    h1.fun_add h2
  have heq : (fun s => ((f s).re : ℂ) + ((f s).im : ℂ) * Complex.I) = f := by
    ext s; exact Complex.re_add_im (f s)
  have hdeq : ((deriv (fun s => (f s).re) t : ℝ) : ℂ) +
      ((deriv (fun s => (f s).im) t : ℝ) : ℂ) * Complex.I =
      ⟨deriv (fun s => (f s).re) t, deriv (fun s => (f s).im) t⟩ := by
    apply Complex.ext <;> simp
  rw [heq, hdeq] at hsum; exact hsum

private lemma skew_re_inner_zero (v : Fin 3 → ℝ) (ψ : Fin 2 → ℂ) :
    (∑ i : Fin 2, star (ψ i) * (gamma v).mulVec ψ i).re = 0 := by
  simp only [Fin.sum_univ_two, gamma, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma pair_self_eq_zero_imp {ψ : Fin 2 → ℂ}
    (h : ∑ i : Fin 2, star (ψ i) * ψ i = 0) : ψ = 0 := by
  have hre := congrArg Complex.re h
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.zero_re] at hre
  have h00 : (ψ 0).re = 0 := by nlinarith [sq_nonneg (ψ 0).re, sq_nonneg (ψ 0).im, sq_nonneg (ψ 1).re, sq_nonneg (ψ 1).im]
  have h01 : (ψ 0).im = 0 := by nlinarith [sq_nonneg (ψ 0).re, sq_nonneg (ψ 0).im, sq_nonneg (ψ 1).re, sq_nonneg (ψ 1).im]
  have h10 : (ψ 1).re = 0 := by nlinarith [sq_nonneg (ψ 0).re, sq_nonneg (ψ 0).im, sq_nonneg (ψ 1).re, sq_nonneg (ψ 1).im]
  have h11 : (ψ 1).im = 0 := by nlinarith [sq_nonneg (ψ 0).re, sq_nonneg (ψ 0).im, sq_nonneg (ψ 1).re, sq_nonneg (ψ 1).im]
  ext i; fin_cases i <;> apply Complex.ext <;> simp [h00, h01, h10, h11]

theorem OMA.solution : type_of% @OMA.S_mo_307410.main := by
  dsimp only
  change (∀ v w : Fin 3 → ℝ,
      gamma v * gamma w + gamma w * gamma v = _ ∧ gamma v * gamma v = _ ∧ star (gamma v) = -gamma v) ∧ _
  refine ⟨fun v w => ⟨gamma_anticomm v w, gamma_sq v, gamma_skew v⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1b. Lichnerowicz D^2 = -Δ on C^2 spinors (using Schwarz symmetry of mixed partials).
    intro ψ x hC2
    have hpd_cd : ∀ (m : Fin 3) (i : Fin 2) (y : Fin 3 → ℝ),
        DifferentiableAt ℝ (fun t => ψ (Function.update y m t) i) (y m) := by
      intro m i y
      exact (hasDerivAt_complex_of_re_im
        (((hC2 i).1.comp (contDiff_upd y m)).of_le (by norm_num))
        (((hC2 i).2.comp (contDiff_upd y m)).of_le (by norm_num))).differentiableAt
    have hcomm : ∀ (k m : Fin 3) (i : Fin 2),
        deriv (fun t : ℝ => deriv (fun s : ℝ =>
          ψ (Function.update (Function.update x k t) m s) i) (Function.update x k t m)) (x k) =
        deriv (fun t : ℝ => deriv (fun s : ℝ =>
          ψ (Function.update (Function.update x m t) k s) i) (Function.update x m t k)) (x m) := by
      intro k m i
      by_cases hkm : k = m
      · subst hkm; rfl
      · -- Use Schwarz symmetry (isSymmSndFDerivAt) on re and im parts separately!
        have hschwarz : ∀ (g : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 2 g →
            deriv (fun t => deriv (fun s => g (Function.update (Function.update x k t) m s)) (x m)) (x k) =
            deriv (fun t => deriv (fun s => g (Function.update (Function.update x m t) k s)) (x k)) (x m) := by
          intro g hg
          have hsym := (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
          have heq_f : ∀ (a b : Fin 3) (hab : a ≠ b) (y : Fin 3 → ℝ),
              deriv (fun s => g (Function.update y b s)) (y b) =
                fderiv ℝ g y (Pi.single b 1) := by
            intro a b _ y
            have hupd_d := hasFDerivAt_upd y b (y b)
            have hc := (hg.differentiable (by norm_num) _).hasFDerivAt.comp (y b) hupd_d
            rw [Function.update_eq_self] at hc
            simpa [Function.comp_def] using hc.hasDerivAt.deriv
          have hstep : ∀ (a b : Fin 3) (hab : a ≠ b),
              deriv (fun t => deriv (fun s => g (Function.update (Function.update x a t) b s)) (x b)) (x a) =
                fderiv ℝ (fderiv ℝ g) x (Pi.single a 1) (Pi.single b 1) := by
            intro a b hab
            have hfun : (fun t => deriv (fun s => g (Function.update (Function.update x a t) b s)) (x b)) =
                fun t => fderiv ℝ g (Function.update x a t) (Pi.single b 1) := by
              ext t
              have hb : Function.update x a t b = x b := Function.update_of_ne (Ne.symm hab) t x
              have := heq_f a b hab (Function.update x a t)
              rw [hb] at this; exact this
            rw [hfun]
            have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
              (hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero x
            have houter := (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).hasFDerivAt.comp x hdf.hasFDerivAt
            simpa [Function.comp_def] using (hasDerivAt_comp_upd x a houter).deriv
          rw [hstep k m hkm, hstep m k (Ne.symm hkm)]
          exact hsym (Pi.single k (1 : ℝ)) (Pi.single m (1 : ℝ))
        have hd_re_im : ∀ (y : Fin 3 → ℝ) (a : Fin 3),
            deriv (fun s => ψ (Function.update y a s) i) (y a) =
              ⟨deriv (fun s => (ψ (Function.update y a s) i).re) (y a),
               deriv (fun s => (ψ (Function.update y a s) i).im) (y a)⟩ := by
          intro y a
          exact (hasDerivAt_complex_of_re_im
            (((hC2 i).1.comp (contDiff_upd y a)).of_le (by norm_num))
            (((hC2 i).2.comp (contDiff_upd y a)).of_le (by norm_num))).deriv
        -- Note: inner functions are C1 in t, so derivative splits into re and im!
        have hcr : ∀ (a b : Fin 3) (hab : a ≠ b),
            deriv (fun t => deriv (fun s => ψ (Function.update (Function.update x a t) b s) i)
              (Function.update x a t b)) (x a) =
            ⟨deriv (fun t => deriv (fun s => (ψ (Function.update (Function.update x a t) b s) i).re) (x b)) (x a),
             deriv (fun t => deriv (fun s => (ψ (Function.update (Function.update x a t) b s) i).im) (x b)) (x a)⟩ := by
          intro a b hab
          have hf_eq : (fun t => deriv (fun s => ψ (Function.update (Function.update x a t) b s) i)
              (Function.update x a t b)) =
              fun t => ⟨deriv (fun s => (ψ (Function.update (Function.update x a t) b s) i).re) (x b),
                        deriv (fun s => (ψ (Function.update (Function.update x a t) b s) i).im) (x b)⟩ := by
            ext t
            rw [hd_re_im (Function.update x a t) b, Function.update_of_ne (Ne.symm hab)]
          rw [hf_eq]
          have hC1_part : ∀ (g : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 2 g →
              ContDiff ℝ 1 (fun t => deriv (fun s => g (Function.update (Function.update x a t) b s)) (x b)) := by
            intro g hg
            have heq : (fun t => deriv (fun s => g (Function.update (Function.update x a t) b s)) (x b)) =
                fun t => fderiv ℝ g (Function.update x a t) (Pi.single b 1) := by
              ext t
              have hupd_d := hasFDerivAt_upd (Function.update x a t) b (x b)
              have hc := (hg.differentiable (by norm_num) _).hasFDerivAt.comp (x b) hupd_d
              have hb : Function.update (Function.update x a t) b (x b) = Function.update x a t := by
                rw [← Function.update_of_ne (Ne.symm hab) t x, Function.update_eq_self]
              rw [hb] at hc; simpa [Function.comp_def] using hc.hasDerivAt.deriv
            rw [heq]
            exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).contDiff.comp
              ((hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).comp (contDiff_upd x a))
          exact (hasDerivAt_complex_of_re_im
            (hC1_part _ (hC2 i).1) (hC1_part _ (hC2 i).2)).deriv
        rw [hcr k m hkm, hcr m k (Ne.symm hkm)]
        apply Complex.ext
        · exact hschwarz _ (hC2 i).1
        · exact hschwarz _ (hC2 i).2
    -- Now expand D(D ψ) x using linearity of deriv across Fin 3 sum and matrix multiplication!
    ext i
    simp only [Finset.sum_apply, Pi.neg_apply]
    have hpd_lin : ∀ (k : Fin 3) (r : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) (f : (Fin 3 → ℝ) → Fin 2 → ℂ),
        (∀ j, DifferentiableAt ℝ (fun t => f (Function.update x k t) j) (x k)) →
        deriv (fun t => A.mulVec (f (Function.update x k t)) r) (x k) =
          A.mulVec (fun j => deriv (fun t => f (Function.update x k t) j) (x k)) r := by
      intro k r A f hdf
      have : ∀ j, HasDerivAt (fun t => A r j * f (Function.update x k t) j)
          (A r j * deriv (fun t => f (Function.update x k t) j) (x k)) (x k) :=
        fun j => (hdf j).hasDerivAt.const_mul (A r j)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => this j
      simpa [Matrix.mulVec, dotProduct] using hsum.deriv
    have hpd_sum : ∀ (k : Fin 3) (g : Fin 3 → ℝ → ℂ),
        (∀ m, DifferentiableAt ℝ (g m) (x k)) →
        deriv (fun t => ∑ m : Fin 3, g m t) (x k) = ∑ m : Fin 3, deriv (g m) (x k) := by
      intro k g hdg
      exact (HasDerivAt.fun_sum fun m _ => (hdg m).hasDerivAt).deriv
    -- Each inner partial derivative m of ψ is C^1 in all coordinates.
    have hpd_diff : ∀ (k m : Fin 3) (j : Fin 2),
        DifferentiableAt ℝ (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) j)
          (Function.update x k t m)) (x k) := by
      intro k m j
      have hre_c1 : ∀ (g : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 2 g →
          DifferentiableAt ℝ (fun t => deriv (fun s => g (Function.update (Function.update x k t) m s))
            (Function.update x k t m)) (x k) := by
        intro g hg
        have heq : (fun t => deriv (fun s => g (Function.update (Function.update x k t) m s))
            (Function.update x k t m)) =
            fun t => fderiv ℝ g (Function.update x k t) (Pi.single m (1 : ℝ)) := by
          ext t
          have hupd_d := hasFDerivAt_upd (Function.update x k t) m (Function.update x k t m)
          have hc := (hg.differentiable (by norm_num) _).hasFDerivAt.comp _ hupd_d
          rw [Function.update_eq_self] at hc; simpa [Function.comp_def] using hc.hasDerivAt.deriv
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single m (1 : ℝ))).contDiff.comp
          ((hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).comp (contDiff_upd x k))).differentiable one_ne_zero (x k)
      have heq_c : (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) j)
            (Function.update x k t m)) =
          fun t => ((deriv (fun s => (ψ (Function.update (Function.update x k t) m s) j).re)
              (Function.update x k t m) : ℝ) : ℂ) +
            ((deriv (fun s => (ψ (Function.update (Function.update x k t) m s) j).im)
              (Function.update x k t m) : ℝ) : ℂ) * Complex.I := by
        ext t
        have hd := (hasDerivAt_complex_of_re_im
          (((hC2 j).1.comp (contDiff_upd (Function.update x k t) m)).of_le (by norm_num))
          (((hC2 j).2.comp (contDiff_upd (Function.update x k t) m)).of_le (by norm_num))
          (t := Function.update x k t m)).deriv
        rw [hd]; apply Complex.ext <;> simp
      rw [heq_c]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x k) (hre_c1 _ (hC2 j).1).hasDerivAt |>.add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x k) (hre_c1 _ (hC2 j).2).hasDerivAt).mul_const _)).differentiableAt
    have hstep1 : ∀ k : Fin 3,
        (gamma (Pi.single k (1 : ℝ))).mulVec (fun j => deriv (fun t =>
          (∑ m : Fin 3, (gamma (Pi.single m (1 : ℝ))).mulVec
            (fun l => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
              (Function.update x k t m))) j) (x k)) i =
        ∑ m : Fin 3, (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ))).mulVec
          (fun l => deriv (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
            (Function.update x k t m)) (x k)) i := by
      intro k
      have hmid : ∀ j : Fin 2,
          deriv (fun t => (∑ m : Fin 3, (gamma (Pi.single m (1 : ℝ))).mulVec
            (fun l => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
              (Function.update x k t m))) j) (x k) =
          ∑ m : Fin 3, (gamma (Pi.single m (1 : ℝ))).mulVec
            (fun l => deriv (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
              (Function.update x k t m)) (x k)) j := by
        intro j
        simp only [Finset.sum_apply]
        rw [hpd_sum k _ (fun m => by
          simp only [Matrix.mulVec, dotProduct]
          exact (HasDerivAt.fun_sum fun l _ => (hpd_diff k m l).hasDerivAt.const_mul _).differentiableAt)]
        refine Finset.sum_congr rfl fun m _ => ?_
        exact hpd_lin k j (gamma (Pi.single m (1 : ℝ)))
          (fun y l => deriv (fun s => ψ (Function.update y m s) l) (y m)) (fun l => hpd_diff k m l)
      have hmid_fn : (fun j => deriv (fun t => (∑ m : Fin 3, (gamma (Pi.single m (1 : ℝ))).mulVec
            (fun l => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
              (Function.update x k t m))) j) (x k)) =
          ∑ m : Fin 3, (gamma (Pi.single m (1 : ℝ))).mulVec
            (fun l => deriv (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
              (Function.update x k t m)) (x k)) := by
        ext j; rw [hmid j, Finset.sum_apply]
      rw [hmid_fn, Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_mulVec]
    have hD2 : ∑ k : Fin 3, (gamma (Pi.single k (1 : ℝ))).mulVec (fun j => deriv (fun t =>
          (∑ m : Fin 3, (gamma (Pi.single m (1 : ℝ))).mulVec
            (fun l => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
              (Function.update x k t m))) j) (x k)) i =
        ∑ k : Fin 3, ∑ m : Fin 3, (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ))).mulVec
          (fun l => deriv (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
            (Function.update x k t m)) (x k)) i :=
      Finset.sum_congr rfl fun k _ => hstep1 k
    have hgoal_eq : (∑ k : Fin 3, (gamma (Pi.single k (1 : ℝ))).mulVec (fun j => deriv (fun t =>
          (∑ m : Fin 3, (gamma (Pi.single m (1 : ℝ))).mulVec
            (fun l => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
              (Function.update x k t m))) j) (x k)) i) =
        ∑ k : Fin 3, ∑ m : Fin 3, (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ))).mulVec
          (fun l => deriv (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
            (Function.update x k t m)) (x k)) i := hD2
    refine Eq.trans hgoal_eq ?_
    let H : Fin 3 → Fin 3 → Fin 2 → ℂ := fun k m l =>
      deriv (fun t => deriv (fun s => ψ (Function.update (Function.update x k t) m s) l)
        (Function.update x k t m)) (x k)
    have hHsym : ∀ k m, H k m = H m k := fun k m => funext fun l => hcomm k m l
    have hdouble : 2 * ∑ k : Fin 3, ∑ m : Fin 3,
          (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ))).mulVec (H k m) i =
        ∑ k : Fin 3, ∑ m : Fin 3,
          (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ)) +
            gamma (Pi.single m (1 : ℝ)) * gamma (Pi.single k (1 : ℝ))).mulVec (H k m) i := by
      have hswap : ∑ k : Fin 3, ∑ m : Fin 3,
            (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ))).mulVec (H k m) i =
          ∑ k : Fin 3, ∑ m : Fin 3,
            (gamma (Pi.single m (1 : ℝ)) * gamma (Pi.single k (1 : ℝ))).mulVec (H k m) i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [hHsym m k]
      rw [two_mul]
      conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Matrix.add_mulVec]
    have hrhs : ∑ k : Fin 3, ∑ m : Fin 3,
          (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ)) +
            gamma (Pi.single m (1 : ℝ)) * gamma (Pi.single k (1 : ℝ))).mulVec (H k m) i =
        -(2 * ∑ k : Fin 3, H k k i) := by
      have hterm : ∀ k m : Fin 3,
          (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ)) +
            gamma (Pi.single m (1 : ℝ)) * gamma (Pi.single k (1 : ℝ))).mulVec (H k m) i =
          if k = m then -2 * H k m i else 0 := by
        intro k m
        have hac := gamma_anticomm (Pi.single k (1 : ℝ)) (Pi.single m (1 : ℝ))
        rw [hac]
        by_cases hkm : k = m
        · subst hkm
          have hdot : ∑ l : Fin 3, (Pi.single (M := fun _ => ℝ) k 1 l) * (Pi.single (M := fun _ => ℝ) k 1 l) = 1 := by
            fin_cases k <;> simp [Fin.sum_univ_three]
          rw [hdot]; fin_cases i <;> simp
        · have hdot : ∑ l : Fin 3, (Pi.single (M := fun _ => ℝ) k 1 l) * (Pi.single (M := fun _ => ℝ) m 1 l) = 0 := by
            fin_cases k <;> fin_cases m <;> first | contradiction | simp [Fin.sum_univ_three]
          rw [hdot]; simp [hkm]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      simp [Fin.sum_univ_three]
    have h2eq : (2 : ℂ) * ∑ k : Fin 3, ∑ m : Fin 3,
          (gamma (Pi.single k (1 : ℝ)) * gamma (Pi.single m (1 : ℝ))).mulVec (H k m) i =
        (2 : ℂ) * (-(∑ k : Fin 3, H k k i)) := by
      rw [hdouble, hrhs]; ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq
  · -- 2. Chirality operators P_+- properties.
    intro N hN
    have h1 : Pchir 1 N = 1 + Complex.I • gamma N := by simp [Pchir]
    have hm1 : Pchir (-1) N = 1 - Complex.I • gamma N := by simp [Pchir, sub_eq_add_neg]
    have hsq := igamma_sq N hN
    have hherm := igamma_herm N
    have htr : (gamma N).trace = 0 := by simp [gamma, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    change star (Pchir 1 N) = Pchir 1 N ∧ star (Pchir (-1) N) = Pchir (-1) N ∧
      Pchir 1 N * Pchir 1 N = (2 : ℂ) • Pchir 1 N ∧ Pchir (-1) N * Pchir (-1) N = (2 : ℂ) • Pchir (-1) N ∧
      Pchir 1 N + Pchir (-1) N = (2 : ℂ) • 1 ∧ Pchir 1 N * Pchir (-1) N = 0 ∧ Pchir (-1) N * Pchir 1 N = 0 ∧
      (Pchir 1 N).trace = 2 ∧ (Pchir (-1) N).trace = 2
    rw [h1, hm1]
    refine ⟨by rw [star_add, star_one, hherm], by rw [star_sub, star_one, hherm],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hsq, two_smul]; abel
    · rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hsq, two_smul]; abel
    · rw [two_smul]; abel
    · rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hsq]; abel
    · rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hsq]; abel
    · simp [Matrix.trace_add, htr]
    · simp [Matrix.trace_sub, htr]
  · -- 3. Lopatinskii-Shapiro ellipticity for P_+-
    intro N T s hs hN hNT hT ψ hP hsym
    have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hTpos : 0 < Real.sqrt (∑ k : Fin 3, (T k) ^ 2) := by
      apply Real.sqrt_pos.mpr
      by_contra h; push Not at h
      have h0 := le_antisymm h (Finset.sum_nonneg fun k _ => sq_nonneg _)
      apply hT; ext k
      exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0 k (Finset.mem_univ k))
    have hPeq : ((s : ℂ) * Complex.I) • (gamma N).mulVec ψ = -ψ := by
      have h0 : (Pchir s N).mulVec ψ = 0 := hP
      rw [Pchir, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hiN : Complex.I • (gamma N).mulVec ψ = (-(s : ℂ)) • ψ := by
      have hmul := congrArg (fun v => (s : ℂ) • v) hPeq
      simp only [smul_smul, smul_neg] at hmul
      have : (s : ℂ) * ((s : ℂ) * Complex.I) = Complex.I := by
        rw [← mul_assoc, ← sq, hs2, one_mul]
      rw [this, ← neg_smul] at hmul; exact hmul
    set rT : ℝ := Real.sqrt (∑ k : Fin 3, (T k) ^ 2)
    have hTeq : (gamma T).mulVec ψ = ((s : ℂ) * (rT : ℂ)) • ψ := by
      have h0 : (gamma T).mulVec ψ + (rT : ℂ) • (Complex.I • (gamma N).mulVec ψ) = 0 := by
        have h' : (gamma T + (Complex.I * (rT : ℂ)) • gamma N).mulVec ψ = 0 := hsym
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, mul_comm, ← smul_smul] at h'
        exact h'
      rw [hiN, smul_smul] at h0
      have h1 : (gamma T).mulVec ψ = -(((rT : ℂ) * -(s : ℂ)) • ψ) := eq_neg_of_add_eq_zero_left h0
      rw [h1, ← neg_smul]; congr 1; ring
    have hre := skew_re_inner_zero T ψ
    rw [hTeq] at hre
    have hcoeff : ∑ i : Fin 2, star (ψ i) * (((s : ℂ) * (rT : ℂ)) • ψ) i =
        ((s * rT : ℝ) : ℂ) * ∑ i : Fin 2, star (ψ i) * ψ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
    rw [hcoeff] at hre
    have hreal : (s * rT) * (∑ i : Fin 2, star (ψ i) * ψ i).re = 0 := by
      simpa [Complex.mul_re] using hre
    have hsr_ne : s * rT ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hTpos.ne'
    have hre0 : (∑ i : Fin 2, star (ψ i) * ψ i).re = 0 := (mul_eq_zero.mp hreal).resolve_left hsr_ne
    have hnorm0 : ∑ i : Fin 2, star (ψ i) * ψ i = 0 := by
      apply Complex.ext
      · exact hre0
      · simp [Fin.sum_univ_two, Complex.mul_im]; ring
    exact pair_self_eq_zero_imp hnorm0
  · -- 4. Orthogonal corner anticommutation and forced vanishing.
    intro N1 N2 hN1 hN2 horth
    have hanti : (Complex.I • gamma N1) * (Complex.I • gamma N2) +
        (Complex.I • gamma N2) * (Complex.I • gamma N1) = 0 := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, gamma_anticomm, horth]
      simp
    refine ⟨hanti, ?_⟩
    intro s1 s2 hs1 hs2 ψ hP1 hP2
    have h1 : (Complex.I • gamma N1).mulVec ψ = -(s1 : ℂ) • ψ := by
      have hs1_sq : (s1 : ℂ) ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have h0 : (Pchir s1 N1).mulVec ψ = 0 := hP1
      rw [Pchir, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h0
      have hmul := congrArg (fun v => (s1 : ℂ) • v) (eq_neg_of_add_eq_zero_right h0)
      simp only [smul_smul, smul_neg, Matrix.smul_mulVec] at hmul ⊢
      have : (s1 : ℂ) * ((s1 : ℂ) * Complex.I) = Complex.I := by rw [← mul_assoc, ← sq, hs1_sq, one_mul]
      rw [this] at hmul
      rwa [← neg_smul] at hmul
    have h2 : (Complex.I • gamma N2).mulVec ψ = -(s2 : ℂ) • ψ := by
      have hs2_sq : (s2 : ℂ) ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
      have h0 : (Pchir s2 N2).mulVec ψ = 0 := hP2
      rw [Pchir, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h0
      have hmul := congrArg (fun v => (s2 : ℂ) • v) (eq_neg_of_add_eq_zero_right h0)
      simp only [smul_smul, smul_neg, Matrix.smul_mulVec] at hmul ⊢
      have : (s2 : ℂ) * ((s2 : ℂ) * Complex.I) = Complex.I := by rw [← mul_assoc, ← sq, hs2_sq, one_mul]
      rw [this] at hmul
      rwa [← neg_smul] at hmul
    have happ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.mulVec ψ) hanti
    rw [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      h2, h1, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2, smul_smul, smul_smul] at happ
    have hcomb : (2 * (s1 : ℂ) * (s2 : ℂ)) • ψ = 0 := by
      rw [← add_smul] at happ
      convert happ using 2; ring
    have hne : (2 * (s1 : ℂ) * (s2 : ℂ)) ≠ 0 := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
    exact (smul_eq_zero.mp hcomb).resolve_left hne
  · -- 5. 1D Dirac Green's identity and uniqueness on [0, L].
    intro L hL
    refine ⟨?_, ?_⟩
    · intro ψ φ hψ hφ
      have hψ_d : ∀ (i : Fin 2) (t : ℝ), HasDerivAt (fun s => ψ s i) (deriv (fun s => ψ s i) t) t := by
        intro i t
        have h := hasDerivAt_complex_of_re_im (hψ i).1 (hψ i).2 (t := t)
        rw [← h.deriv] at h; exact h
      have hφ_d : ∀ (i : Fin 2) (t : ℝ), HasDerivAt (fun s => φ s i) (deriv (fun s => φ s i) t) t := by
        intro i t
        have h := hasDerivAt_complex_of_re_im (hφ i).1 (hφ i).2 (t := t)
        rw [← h.deriv] at h; exact h
      have hconj_d : ∀ (i : Fin 2) (t : ℝ),
          HasDerivAt (fun s => star (ψ s i)) (star (deriv (fun s => ψ s i) t)) t := by
        intro i t
        have hr : HasDerivAt (fun s => ((ψ s i).re : ℂ)) ((deriv (fun s => (ψ s i).re) t : ℝ) : ℂ) t :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hψ i).1.differentiable one_ne_zero t).hasDerivAt
        have hi : HasDerivAt (fun s => ((ψ s i).im : ℂ) * Complex.I) (((deriv (fun s => (ψ s i).im) t : ℝ) : ℂ) * Complex.I) t :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hψ i).2.differentiable one_ne_zero t).hasDerivAt).mul_const _
        have hs : HasDerivAt (fun s => ((ψ s i).re : ℂ) - ((ψ s i).im : ℂ) * Complex.I)
            (((deriv (fun s => (ψ s i).re) t : ℝ) : ℂ) - ((deriv (fun s => (ψ s i).im) t : ℝ) : ℂ) * Complex.I) t :=
          hr.fun_sub hi
        have hfun : (fun s => ((ψ s i).re : ℂ) - ((ψ s i).im : ℂ) * Complex.I) = fun s => star (ψ s i) := by
          ext s; apply Complex.ext <;> simp [Complex.star_def]
        have hval : ((deriv (fun s => (ψ s i).re) t : ℝ) : ℂ) - ((deriv (fun s => (ψ s i).im) t : ℝ) : ℂ) * Complex.I =
            star (deriv (fun s => ψ s i) t) := by
          rw [(hasDerivAt_complex_of_re_im (hψ i).1 (hψ i).2 (t := t)).deriv]
          apply Complex.ext <;> simp [Complex.star_def]
        rw [hfun, hval] at hs; exact hs
      have hF : ∀ t : ℝ, HasDerivAt
          (fun s => ∑ i : Fin 2, star ((gamma ![0, 0, 1]).mulVec (ψ s) i) * φ s i)
          ((∑ i : Fin 2, star ((gamma ![0, 0, 1]).mulVec (fun j => deriv (fun s => ψ s j) t) i) * φ t i) -
            (∑ i : Fin 2, star (ψ t i) * (gamma ![0, 0, 1]).mulVec (fun j => deriv (fun s => φ s j) t) i)) t := by
        intro t
        have hskew := gamma_skew ![0, 0, 1]
        have heq_f : ∀ s, (∑ i : Fin 2, star ((gamma ![0, 0, 1]).mulVec (ψ s) i) * φ s i) =
            -(∑ i : Fin 2, star (ψ s i) * (gamma ![0, 0, 1]).mulVec (φ s) i) := by
          intro s
          simp only [Fin.sum_univ_two, gamma, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
          simp; ring
        have hprod := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (hconj_d i t).fun_mul (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
            (hφ_d j t).const_mul (gamma ![0, 0, 1] i j))).neg
        refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall heq_f)).congr_deriv ?_
        simp only [Fin.sum_univ_two, gamma, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.star_apply, Complex.star_def]
        simp [Complex.conj_ofReal]; ring
      have hcont_d : ∀ i : Fin 2, Continuous (fun t => deriv (fun s => ψ s i) t) := by
        intro i
        have heq : (fun t => deriv (fun s => ψ s i) t) =
            fun t => ⟨deriv (fun s => (ψ s i).re) t, deriv (fun s => (ψ s i).im) t⟩ :=
          funext fun t => (hasDerivAt_complex_of_re_im (hψ i).1 (hψ i).2 (t := t)).deriv
        rw [heq]
        exact ((Complex.continuous_ofReal.comp ((hψ i).1.continuous_deriv le_rfl)).add
          ((Complex.continuous_ofReal.comp ((hψ i).2.continuous_deriv le_rfl)).mul (continuous_const (y := Complex.I)))).congr
          fun t => by apply Complex.ext <;> simp
      have hcont_dφ : ∀ i : Fin 2, Continuous (fun t => deriv (fun s => φ s i) t) := by
        intro i
        have heq : (fun t => deriv (fun s => φ s i) t) =
            fun t => ⟨deriv (fun s => (φ s i).re) t, deriv (fun s => (φ s i).im) t⟩ :=
          funext fun t => (hasDerivAt_complex_of_re_im (hφ i).1 (hφ i).2 (t := t)).deriv
        rw [heq]
        exact ((Complex.continuous_ofReal.comp ((hφ i).1.continuous_deriv le_rfl)).add
          ((Complex.continuous_ofReal.comp ((hφ i).2.continuous_deriv le_rfl)).mul (continuous_const (y := Complex.I)))).congr
          fun t => by apply Complex.ext <;> simp
      have hcont_ψ : ∀ i : Fin 2, Continuous (fun t => ψ t i) := fun i =>
        ((Complex.continuous_ofReal.comp (hψ i).1.continuous).add
          ((Complex.continuous_ofReal.comp (hψ i).2.continuous).mul (continuous_const (y := Complex.I)))).congr
          fun t => Complex.re_add_im (ψ t i)
      have hcont_φ : ∀ i : Fin 2, Continuous (fun t => φ t i) := fun i =>
        ((Complex.continuous_ofReal.comp (hφ i).1.continuous).add
          ((Complex.continuous_ofReal.comp (hφ i).2.continuous).mul (continuous_const (y := Complex.I)))).congr
          fun t => Complex.re_add_im (φ t i)
      have hc : Continuous (fun t =>
          (∑ i : Fin 2, star ((gamma ![0, 0, 1]).mulVec (fun j => deriv (fun s => ψ s j) t) i) * φ t i) -
          (∑ i : Fin 2, star (ψ t i) * (gamma ![0, 0, 1]).mulVec (fun j => deriv (fun s => φ s j) t) i)) := by
        simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Complex.star_def]
        exact (((((Complex.continuous_conj.comp ((continuous_const.mul (hcont_d 0)).add (continuous_const.mul (hcont_d 1)))).mul (hcont_φ 0)).add
          ((Complex.continuous_conj.comp ((continuous_const.mul (hcont_d 0)).add (continuous_const.mul (hcont_d 1)))).mul (hcont_φ 1)))).sub
          (((Complex.continuous_conj.comp (hcont_ψ 0)).mul ((continuous_const.mul (hcont_dφ 0)).add (continuous_const.mul (hcont_dφ 1)))).add
          ((Complex.continuous_conj.comp (hcont_ψ 1)).mul ((continuous_const.mul (hcont_dφ 0)).add (continuous_const.mul (hcont_dφ 1))))))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hc.intervalIntegrable 0 L)
    · intro ψ hψ hd0 hPL hP0 t ht
      have hconst : ∀ i : Fin 2, ψ t i = ψ 0 i := by
        intro i
        have hre_0 : (ψ t i).re = (ψ 0 i).re := by
          have hd_re : ∀ s ∈ Set.Icc 0 L, deriv (fun u => (ψ u i).re) s = 0 := by
            intro s hs
            have h := (hasDerivAt_complex_of_re_im (hψ i).1 (hψ i).2 (t := s)).deriv
            have hz : deriv (fun u => ψ u i) s = 0 := by fin_cases i; exact (hd0 s hs).1; exact (hd0 s hs).2
            rw [hz] at h; exact (congrArg Complex.re h).symm
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
            (fun s _ => ((hψ i).1.differentiable one_ne_zero s).hasDerivAt)
            (((hψ i).1.continuous_deriv le_rfl).intervalIntegrable 0 t)
          have h0 : ∫ s in (0 : ℝ)..t, deriv (fun u => (ψ u i).re) s = 0 :=
            (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => by
              rw [Set.uIoc_of_le ht.1] at hs; exact hd_re s ⟨hs.1.le, hs.2.trans ht.2⟩)).trans intervalIntegral.integral_zero
          linarith
        have him_0 : (ψ t i).im = (ψ 0 i).im := by
          have hd_im : ∀ s ∈ Set.Icc 0 L, deriv (fun u => (ψ u i).im) s = 0 := by
            intro s hs
            have h := (hasDerivAt_complex_of_re_im (hψ i).1 (hψ i).2 (t := s)).deriv
            have hz : deriv (fun u => ψ u i) s = 0 := by fin_cases i; exact (hd0 s hs).1; exact (hd0 s hs).2
            rw [hz] at h; exact (congrArg Complex.im h).symm
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
            (fun s _ => ((hψ i).2.differentiable one_ne_zero s).hasDerivAt)
            (((hψ i).2.continuous_deriv le_rfl).intervalIntegrable 0 t)
          have h0 : ∫ s in (0 : ℝ)..t, deriv (fun u => (ψ u i).im) s = 0 :=
            (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => by
              rw [Set.uIoc_of_le ht.1] at hs; exact hd_im s ⟨hs.1.le, hs.2.trans ht.2⟩)).trans intervalIntegral.integral_zero
          linarith
        exact Complex.ext hre_0 him_0
      have hL0 : ψ L = ψ 0 := funext fun i => by
        -- derive ψ L i = ψ 0 i from same FTC!
        have hre_0 : (ψ L i).re = (ψ 0 i).re := by
          have hd_re : ∀ s ∈ Set.Icc 0 L, deriv (fun u => (ψ u i).re) s = 0 := by
            intro s hs
            have h := (hasDerivAt_complex_of_re_im (hψ i).1 (hψ i).2 (t := s)).deriv
            have hz : deriv (fun u => ψ u i) s = 0 := by fin_cases i; exact (hd0 s hs).1; exact (hd0 s hs).2
            rw [hz] at h; exact (congrArg Complex.re h).symm
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
            (fun s _ => ((hψ i).1.differentiable one_ne_zero s).hasDerivAt)
            (((hψ i).1.continuous_deriv le_rfl).intervalIntegrable 0 L)
          have h0 : ∫ s in (0 : ℝ)..L, deriv (fun u => (ψ u i).re) s = 0 :=
            (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => by
              rw [Set.uIoc_of_le hL.le] at hs; exact hd_re s ⟨hs.1.le, hs.2⟩)).trans intervalIntegral.integral_zero
          linarith
        have him_0 : (ψ L i).im = (ψ 0 i).im := by
          have hd_im : ∀ s ∈ Set.Icc 0 L, deriv (fun u => (ψ u i).im) s = 0 := by
            intro s hs
            have h := (hasDerivAt_complex_of_re_im (hψ i).1 (hψ i).2 (t := s)).deriv
            have hz : deriv (fun u => ψ u i) s = 0 := by fin_cases i; exact (hd0 s hs).1; exact (hd0 s hs).2
            rw [hz] at h; exact (congrArg Complex.im h).symm
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
            (fun s _ => ((hψ i).2.differentiable one_ne_zero s).hasDerivAt)
            (((hψ i).2.continuous_deriv le_rfl).intervalIntegrable 0 L)
          have h0 : ∫ s in (0 : ℝ)..L, deriv (fun u => (ψ u i).im) s = 0 :=
            (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => by
              rw [Set.uIoc_of_le hL.le] at hs; exact hd_im s ⟨hs.1.le, hs.2⟩)).trans intervalIntegral.integral_zero
          linarith
        exact Complex.ext hre_0 him_0
      rw [hL0] at hPL
      have hψ0_0 : ψ 0 = 0 := by
        have hsum : (Pchir 1 ![0, 0, 1] + Pchir 1 (-![0, 0, 1])).mulVec (ψ 0) = 0 := by
          rw [Matrix.add_mulVec]
          change (Pchir 1 ![0, 0, 1]).mulVec (ψ 0) + (Pchir 1 (-![0, 0, 1])).mulVec (ψ 0) = 0
          have hPL' : (Pchir 1 ![0, 0, 1]).mulVec (ψ 0) = 0 := hPL
          have hP0' : (Pchir 1 (-![0, 0, 1])).mulVec (ψ 0) = 0 := hP0
          rw [hPL', hP0', add_zero]
        have heq : Pchir 1 ![0, 0, 1] + Pchir 1 (-![0, 0, 1]) = (2 : ℂ) • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pchir, gamma] <;> norm_num
        rw [heq, Matrix.smul_mulVec, Matrix.one_mulVec] at hsum
        exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
      ext i; rw [hconst i, hψ0_0]
