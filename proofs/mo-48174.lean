import OMAStatements.S_mo_48174
import Mathlib

open MeasureTheory Set

private def phiMat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![⟨x 0, x 1⟩, ⟨-x 2, x 3⟩], ![⟨x 2, x 3⟩, ⟨x 0, -x 1⟩]]

private lemma normSq_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp; ring

private lemma phiMat_det (x : Fin 4 → ℝ) :
    (phiMat x).det = ((∑ k : Fin 4, (x k) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, Fin.sum_univ_four]
  simp only [Complex.ofReal_add, Complex.ofReal_pow]
  apply Complex.ext <;> simp [phiMat, pow_two] <;> ring

private lemma phiMat_star_mul (x : Fin 4 → ℝ) :
    star (phiMat x) * phiMat x =
      ((∑ k : Fin 4, (x k) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [phiMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.star_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.isValue, ite_true, ite_false, smul_eq_mul, mul_one, mul_zero,
      Complex.ofReal_add, Complex.ofReal_pow] <;>
    apply Complex.ext <;> simp [pow_two] <;> ring

private lemma phiMat_mul_star (x : Fin 4 → ℝ) :
    phiMat x * star (phiMat x) =
      ((∑ k : Fin 4, (x k) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [phiMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.star_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.isValue, ite_true, ite_false, smul_eq_mul, mul_one, mul_zero,
      Complex.ofReal_add, Complex.ofReal_pow] <;>
    apply Complex.ext <;> simp [pow_two] <;> ring

private lemma frob_eq_trace {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 = (star A * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma pd_r_eq {x : Fin 3 → ℝ} (hx : x ≠ 0) (m : Fin 3) :
    let r : (Fin 3 → ℝ) → ℝ := fun y => Real.sqrt (∑ i : Fin 3, (y i) ^ 2)
    deriv (fun t : ℝ => r (Function.update x m t)) (x m) = x m / r x := by
  intro r
  have hsum_pos : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin 3, (x i) ^ 2 = 0 :=
      le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
    apply hx; ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h0 i (Finset.mem_univ i)
    exact eq_zero_of_pow_eq_zero this
  have hsq : ∀ t : ℝ, ∑ i : Fin 3, (Function.update x m t i) ^ 2 =
      t ^ 2 + ∑ i ∈ Finset.univ.erase m, (x i) ^ 2 := by
    intro t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hinner : HasDerivAt (fun t : ℝ => ∑ i : Fin 3, (Function.update x m t i) ^ 2)
      (2 * x m) (x m) := by
    have heq : (fun t : ℝ => ∑ i : Fin 3, (Function.update x m t i) ^ 2) =
        fun t => t ^ 2 + ∑ i ∈ Finset.univ.erase m, (x i) ^ 2 := funext hsq
    rw [heq]
    exact ((hasDerivAt_pow 2 (x m)).add_const _).congr_deriv (by ring)
  have hupd : Function.update x m (x m) = x := Function.update_eq_self m x
  have hpos_t : (∑ i : Fin 3, (Function.update x m (x m) i) ^ 2) ≠ 0 := by
    rw [hupd]; exact hsum_pos.ne'
  have hsqrt := hinner.sqrt hpos_t
  refine hsqrt.congr_deriv ?_ |>.deriv
  rw [hupd]; ring

private lemma pd_u_eq {x : Fin 3 → ℝ} (hx : x ≠ 0) (m k : Fin 3) :
    let r : (Fin 3 → ℝ) → ℝ := fun y => Real.sqrt (∑ i : Fin 3, (y i) ^ 2)
    let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y j => y j / r y
    deriv (fun t : ℝ => u (Function.update x m t) k) (x m) =
      ((if k = m then (1 : ℝ) else 0) * (r x) ^ 2 - x k * x m) / (r x) ^ 3 := by
  intro r u
  have hr_pos : 0 < r x := by
    apply Real.sqrt_pos.mpr
    by_contra h; push Not at h
    have h0 := le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
    apply hx; ext i
    exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0 i (Finset.mem_univ i))
  have hsum_pos : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
    have : (r x) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    nlinarith
  have hsq : ∀ t : ℝ, ∑ i : Fin 3, (Function.update x m t i) ^ 2 =
      t ^ 2 + ∑ i ∈ Finset.univ.erase m, (x i) ^ 2 := by
    intro t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hupd : Function.update x m (x m) = x := Function.update_eq_self m x
  have hr_d : HasDerivAt (fun t : ℝ => r (Function.update x m t)) (x m / r x) (x m) := by
    have hi : HasDerivAt (fun t : ℝ => ∑ i : Fin 3, (Function.update x m t i) ^ 2) (2 * x m) (x m) := by
      rw [show (fun t : ℝ => ∑ i : Fin 3, (Function.update x m t i) ^ 2) =
          fun t => t ^ 2 + ∑ i ∈ Finset.univ.erase m, (x i) ^ 2 from funext hsq]
      exact ((hasDerivAt_pow 2 (x m)).add_const _).congr_deriv (by ring)
    exact (hi.sqrt (by rw [hupd]; exact hsum_pos.ne')).congr_deriv (by rw [hupd]; ring)
  have hnum_d : HasDerivAt (fun t : ℝ => Function.update x m t k) (if k = m then 1 else 0) (x m) := by
    by_cases hkm : k = m
    · subst hkm; simp only [Function.update_self, ite_true]; exact hasDerivAt_id _
    · simp only [Function.update_of_ne hkm, hkm, ite_false]; exact hasDerivAt_const _ _
  have hdiv : HasDerivAt (fun t : ℝ => Function.update x m t k / r (Function.update x m t))
      (((if k = m then (1 : ℝ) else 0) * r (Function.update x m (x m)) -
          Function.update x m (x m) k * (x m / r x)) / (r (Function.update x m (x m))) ^ 2) (x m) :=
    hnum_d.div hr_d (by rw [hupd]; exact hr_pos.ne')
  refine hdiv.congr_deriv ?_ |>.deriv
  rw [hupd]; field_simp [hr_pos.ne']

theorem OMA.solution : type_of% @OMA.S_mo_48174.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1a. Φ x ∈ SU(2) ↔ ∑ x_k^2 = 1
    intro x
    change phiMat x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ _
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    constructor
    · intro ⟨_, hdet⟩
      have hd := congr_arg Complex.re (phiMat_det x)
      rw [hdet, Complex.one_re, Complex.ofReal_re] at hd; exact hd.symm
    · intro hsum
      refine ⟨?_, ?_⟩
      · rw [phiMat_star_mul, hsum]; simp
      · rw [phiMat_det, hsum]; simp
  · -- 1b. Frobenius norm squared
    intro x
    change ∑ i : Fin 2, ∑ j : Fin 2, ‖phiMat x i j‖ ^ 2 = _
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, phiMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, normSq_mk]
    ring
  · -- 1c. Surjectivity S^3 → SU(2)
    intro g hg
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff'] at hg
    obtain ⟨hstar, hdet⟩ := hg
    have hinv : star g = Matrix.adjugate g := by
      have h1 : g * Matrix.adjugate g = 1 := by
        rw [Matrix.mul_adjugate, hdet, one_smul]
      calc star g = star g * 1 := (Matrix.mul_one _).symm
        _ = star g * (g * Matrix.adjugate g) := by rw [h1]
        _ = (star g * g) * Matrix.adjugate g := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * Matrix.adjugate g := by rw [hstar]
        _ = Matrix.adjugate g := Matrix.one_mul _
    have h11 : g 1 1 = star (g 0 0) := by
      have := congr_fun (congr_fun hinv 0) 0
      simpa [Matrix.star_apply, Matrix.adjugate_fin_two] using this.symm
    have h01 : g 0 1 = -star (g 1 0) := by
      have := congr_fun (congr_fun hinv 1) 0
      simp [Matrix.star_apply, Matrix.adjugate_fin_two] at this
      have h := congr_arg (fun z : ℂ => -star z) this
      have h' : g 0 1 = -star (g 1 0) := by
        have := congr_arg Neg.neg h
        simp only [neg_neg, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
        exact this
      exact h'
    refine ⟨![(g 0 0).re, (g 0 0).im, (g 1 0).re, (g 1 0).im], ?_, ?_⟩
    · have hsum_re : ((g 0 0).re ^ 2 + (g 0 0).im ^ 2 + (g 1 0).re ^ 2 + (g 1 0).im ^ 2) = 1 := by
        have hd : (g 0 0 * g 1 1 - g 0 1 * g 1 0).re = 1 := by
          rw [← Matrix.det_fin_two, hdet]; simp
        rw [h11, h01] at hd
        simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im] at hd; linarith
      simpa [Fin.sum_univ_four] using hsum_re
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [h11, h01]
  · -- 1d. Equatorial S^2 inside SU(2)
    intro y
    refine ⟨?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.star_apply]
    · change phiMat ![0, y 0, y 1, y 2] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ _
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
      have hsum : ∑ k : Fin 4, ((![0, y 0, y 1, y 2] : Fin 4 → ℝ) k) ^ 2 =
          ∑ k : Fin 3, (y k) ^ 2 := by
        simp [Fin.sum_univ_four, Fin.sum_univ_three]
      constructor
      · intro ⟨_, hdet⟩
        have hd := congr_arg Complex.re (phiMat_det ![0, y 0, y 1, y 2])
        rw [hdet, hsum, Complex.one_re, Complex.ofReal_re] at hd; exact hd.symm
      · intro hy
        refine ⟨?_, ?_⟩
        · rw [phiMat_star_mul, hsum, hy]; simp
        · rw [phiMat_det, hsum, hy]; simp
  · -- 1e. Block embedding SU(2) ↪ SU(2 + k)
    intro k g hg
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff'] at hg ⊢
    obtain ⟨hstar, hdet⟩ := hg
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose]
      have hcb : Matrix.conjTranspose (Matrix.fromBlocks g 0 0 (1 : Matrix (Fin k) (Fin k) ℂ)) =
          Matrix.fromBlocks (Matrix.conjTranspose g) 0 0 1 := by
        ext i j; cases i <;> cases j <;> simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
      rw [hcb, Matrix.fromBlocks_multiply]
      simp [← Matrix.star_eq_conjTranspose, hstar, Matrix.fromBlocks_one]
    · simp [hdet]
  · -- 2. Maurer-Cartan bi-invariance on U(N)
    intro N A
    refine ⟨frob_eq_trace A, ?_, ?_⟩
    · intro hskew
      rw [frob_eq_trace A, hskew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    · intro g L R hg hL hR
      rw [Matrix.mem_unitaryGroup_iff'] at hg hL hR
      have hleft : ∀ U : Matrix (Fin N) (Fin N) ℂ, star U * U = 1 →
          ∀ B : Matrix (Fin N) (Fin N) ℂ,
          ∑ i : Fin N, ∑ j : Fin N, ‖(U * B) i j‖ ^ 2 =
            ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := by
        intro U hU B
        rw [frob_eq_trace, frob_eq_trace, star_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (star U) U B, hU, Matrix.one_mul]
      have hright : ∀ U : Matrix (Fin N) (Fin N) ℂ, star U * U = 1 →
          ∀ B : Matrix (Fin N) (Fin N) ℂ,
          ∑ i : Fin N, ∑ j : Fin N, ‖(B * U) i j‖ ^ 2 =
            ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := by
        intro U hU B
        have hUU : U * star U = 1 := mul_eq_one_comm.mp hU
        rw [frob_eq_trace, frob_eq_trace, star_mul, Matrix.mul_assoc (star U) (star B) (B * U),
          Matrix.trace_mul_comm, Matrix.mul_assoc (star B) (B * U) (star U),
          Matrix.mul_assoc B U (star U), hUU, Matrix.mul_one]
      have hsimp : star (L * g * R) * (L * A * R) = (star R * (star g * A)) * R := by
        simp only [star_mul, Matrix.mul_assoc]
        have : star L * (L * (A * R)) = A * R := by
          rw [← Matrix.mul_assoc (star L) L, hL, Matrix.one_mul]
        rw [this]
      refine ⟨?_, hleft (star g) (by rw [star_star]; exact mul_eq_one_comm.mp hg) A⟩
      rw [hsimp, hright R hR, hleft (star R) (by rw [star_star]; exact mul_eq_one_comm.mp hR)]
  · -- 3. D-dimensional Dirichlet energy scaling
    intro D u lam hlam
    have hf : ∀ x : Fin D → ℝ,
        ‖fderiv ℝ (fun y => u (lam • y)) x‖ ^ 2 =
        lam ^ 2 * ‖fderiv ℝ u (lam • x)‖ ^ 2 := by
      intro x
      have hcomp_fd : fderiv ℝ (fun y => u (lam • y)) x = lam • fderiv ℝ u (lam • x) := by
        by_cases hd : DifferentiableAt ℝ u (lam • x)
        · have h1 : HasFDerivAt (fun y : Fin D → ℝ => lam • y)
              (lam • ContinuousLinearMap.id ℝ (Fin D → ℝ)) x :=
            (hasFDerivAt_id x).const_smul lam
          have h2 : HasFDerivAt (fun y : Fin D → ℝ => u (lam • y))
              ((fderiv ℝ u (lam • x)).comp (lam • ContinuousLinearMap.id ℝ (Fin D → ℝ))) x :=
            hd.hasFDerivAt.comp x h1
          rw [h2.fderiv]
          ext v; simp
        · have hnd : ¬ DifferentiableAt ℝ (fun y => u (lam • y)) x := by
            intro h
            have hinv : HasFDerivAt (fun y : Fin D → ℝ => lam⁻¹ • y)
                (lam⁻¹ • ContinuousLinearMap.id ℝ (Fin D → ℝ)) (lam • x) :=
              (hasFDerivAt_id (lam • x)).const_smul lam⁻¹
            have hback : DifferentiableAt ℝ (fun y => u (lam • (lam⁻¹ • y))) (lam • x) :=
              (show DifferentiableAt ℝ (fun y => u (lam • y)) (lam⁻¹ • (lam • x)) by
                simpa [hlam.ne'] using h).comp (lam • x) hinv.differentiableAt
            exact hd (by simpa [hlam.ne'] using hback)
          rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd, smul_zero]
      rw [hcomp_fd, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
    simp_rw [hf, MeasureTheory.integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => ‖fderiv ℝ u y‖ ^ 2) lam (hR := hlam.le)]
    simp only [Module.finrank_fin_fun, smul_eq_mul]
    rw [← mul_assoc]
    congr 1
    rw [Real.rpow_sub hlam, Real.rpow_natCast, show lam ^ (2 : ℝ) = lam ^ (2 : ℕ) by norm_cast,
      div_eq_mul_inv]
  · -- 4. 3D hedgehog harmonic map and radial energy
    refine ⟨?_, ?_⟩
    · intro x hx
      set r : (Fin 3 → ℝ) → ℝ := fun y => Real.sqrt (∑ i : Fin 3, (y i) ^ 2)
      set u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y k => y k / r y
      set pd : Fin 3 → ((Fin 3 → ℝ) → ℝ) → (Fin 3 → ℝ) → ℝ := fun m f y =>
        deriv (fun t : ℝ => f (Function.update y m t)) (y m)
      have hsum_pos : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
        by_contra h; push Not at h
        have h0 := le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
        apply hx; ext i
        exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0 i (Finset.mem_univ i))
      have hr_pos : 0 < r x := Real.sqrt_pos.mpr hsum_pos
      have hr_sq : (r x) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hpd_val : ∀ y : Fin 3 → ℝ, y ≠ 0 → ∀ m k : Fin 3,
          pd m (fun z => u z k) y =
            ((if k = m then (1 : ℝ) else 0) * (r y) ^ 2 - y k * y m) / (r y) ^ 3 :=
        fun y hy m k => pd_u_eq hy m k
      have hgrad_sq : ∑ k : Fin 3, ∑ m : Fin 3, (pd m (fun y => u y k) x) ^ 2 = 2 / (r x) ^ 2 := by
        have hne : r x ≠ 0 := hr_pos.ne'
        simp_rw [hpd_val x hx]
        simp only [Fin.sum_univ_three, ite_true, ite_false,
          show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
        have hr_sq' : (r x) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
          simpa [Fin.sum_univ_three] using hr_sq
        field_simp [hne]
        rw [show (r x) ^ 4 = ((r x) ^ 2) ^ 2 by ring, hr_sq']
        ring
      refine ⟨?_, hgrad_sq, ?_⟩
      · have hsum_u : ∑ k : Fin 3, (u x k) ^ 2 = ∑ k : Fin 3, (x k) ^ 2 / (r x) ^ 2 :=
          Finset.sum_congr rfl fun k _ => div_pow (x k) (r x) 2
        rw [hsum_u]
        rw [← Finset.sum_div, hr_sq, div_self hsum_pos.ne']
      · intro k
        rw [hgrad_sq]
        have hne : r x ≠ 0 := hr_pos.ne'
        have hpd2 : ∀ m : Fin 3,
            pd m (fun y => pd m (fun z => u z k) y) x =
              ((if k = m then (1 : ℝ) else 0) * (-2 * x m * (r x) ^ 2) -
                x k * (r x) ^ 2 + 3 * x k * (x m) ^ 2) / (r x) ^ 5 := by
          intro m
          have hev : (fun t : ℝ => pd m (fun z => u z k) (Function.update x m t)) =ᶠ[nhds (x m)]
              (fun t : ℝ => ((if k = m then (1 : ℝ) else 0) * (r (Function.update x m t)) ^ 2 -
                Function.update x m t k * Function.update x m t m) /
                (r (Function.update x m t)) ^ 3) := by
            have hne_ev : ∀ᶠ t in nhds (x m), Function.update x m t ≠ 0 := by
              have hcont : Continuous (fun t : ℝ => ∑ i : Fin 3, (Function.update x m t i) ^ 2) := by
                refine continuous_finsetSum _ fun i _ => ?_
                by_cases him : i = m
                · subst him; simp only [Function.update_self]; exact continuous_id.pow 2
                · simp only [Function.update_of_ne him]; exact continuous_const
              have hval0 : (0 : ℝ) < ∑ i : Fin 3, (Function.update x m (x m) i) ^ 2 := by
                rw [Function.update_eq_self]; exact hsum_pos
              have hpos_ev := hcont.continuousAt.eventually (Ioi_mem_nhds hval0)
              filter_upwards [hpos_ev] with t ht h0
              rw [h0] at ht; simp at ht
            filter_upwards [hne_ev] with t ht
            exact hpd_val (Function.update x m t) ht m k
          rw [show pd m (fun y => pd m (fun z => u z k) y) x =
              deriv (fun t : ℝ => pd m (fun z => u z k) (Function.update x m t)) (x m) from rfl,
            hev.deriv_eq]
          have hupd : Function.update x m (x m) = x := Function.update_eq_self m x
          have hsq_eq : ∀ t : ℝ, (r (Function.update x m t)) ^ 2 =
              t ^ 2 + ∑ i ∈ Finset.univ.erase m, (x i) ^ 2 := by
            intro t
            dsimp [r]
            rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
            congr 1; exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          have hr_d : HasDerivAt (fun t : ℝ => r (Function.update x m t)) (x m / r x) (x m) := by
            have hi : HasDerivAt (fun t : ℝ => ∑ i : Fin 3, (Function.update x m t i) ^ 2)
                (2 * x m) (x m) := by
              have : (fun t : ℝ => ∑ i : Fin 3, (Function.update x m t i) ^ 2) =
                  fun t => t ^ 2 + ∑ i ∈ Finset.univ.erase m, (x i) ^ 2 := by
                ext t
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
                congr 1; exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              rw [this]; exact ((hasDerivAt_pow 2 (x m)).add_const _).congr_deriv (by ring)
            exact (hi.sqrt (by rw [hupd]; exact hsum_pos.ne')).congr_deriv (by rw [hupd]; ring)
          have hnum1 : HasDerivAt (fun t : ℝ => (if k = m then (1 : ℝ) else 0) * (r (Function.update x m t)) ^ 2)
              ((if k = m then (1 : ℝ) else 0) * (2 * x m)) (x m) := by
            simp_rw [hsq_eq]
            exact (((hasDerivAt_pow 2 (x m)).add_const _).const_mul _).congr_deriv (by ring)
          have hk_d : HasDerivAt (fun t : ℝ => Function.update x m t k) (if k = m then 1 else 0) (x m) := by
            by_cases hkm : k = m
            · subst hkm; simp only [Function.update_self, ite_true]; exact hasDerivAt_id _
            · simp only [Function.update_of_ne hkm, hkm, ite_false]; exact hasDerivAt_const _ _
          have hm_d : HasDerivAt (fun t : ℝ => Function.update x m t m) 1 (x m) := by
            simp only [Function.update_self]; exact hasDerivAt_id _
          have hnum_d := hnum1.sub (hk_d.mul hm_d)
          have hden_d : HasDerivAt (fun t : ℝ => (r (Function.update x m t)) ^ 3)
              (3 * (r x) ^ 2 * (x m / r x)) (x m) :=
            (hr_d.pow 3).congr_deriv (by rw [hupd]; ring)
          have hq : HasDerivAt (fun t : ℝ =>
                ((if k = m then (1 : ℝ) else 0) * (r (Function.update x m t)) ^ 2 -
                  Function.update x m t k * Function.update x m t m) /
                (r (Function.update x m t)) ^ 3) _ (x m) :=
            hnum_d.div hden_d (by rw [hupd]; exact pow_ne_zero 3 hne)
          refine hq.congr_deriv ?_ |>.deriv
          simp only [Pi.sub_apply, Pi.mul_apply, hupd]
          field_simp [hne]; ring
        have hsum_pd2 : ∑ m : Fin 3, pd m (fun y => pd m (fun z => u z k) y) x =
            ∑ m : Fin 3, ((if k = m then (1 : ℝ) else 0) * (-2 * x m * (r x) ^ 2) -
              x k * (r x) ^ 2 + 3 * x k * (x m) ^ 2) / (r x) ^ 5 :=
          Finset.sum_congr rfl fun m _ => hpd2 m
        rw [hsum_pd2]
        fin_cases k <;>
        · simp only [Fin.sum_univ_three, ite_true, ite_false,
            show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          dsimp [u]
          field_simp [hne]
          have hr_sq' : (r x) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
            simpa [Fin.sum_univ_three] using hr_sq
          rw [show Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) = r x by dsimp [r]; rw [Fin.sum_univ_three]]
          have hr4 : (r x) ^ 4 = ((r x) ^ 2) ^ 2 := by ring
          have hr2 : (r x) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := hr_sq'
          field_simp [hne]; rw [hr2]; ring
    · -- Radial energy integrability in D = 3 vs divergence in D = 2
      intro R hR
      have h3_ae : (fun s : ℝ => (2 / s ^ 2) * s ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 R)]
          (fun _ => (2 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        field_simp [hs.1.ne']
      have hfin : volume (Set.Ioo 0 R) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      refine ⟨?_, ?_, ?_⟩
      · exact (integrableOn_const (hs := hfin.ne)).congr_fun_ae h3_ae.symm
      · rw [MeasureTheory.integral_congr_ae h3_ae, MeasureTheory.setIntegral_const,
          Real.volume_real_Ioo_of_le hR.le, smul_eq_mul]; ring
      · intro hint2
        have h2_ae : (fun s : ℝ => s⁻¹) =ᵐ[volume.restrict (Set.Ioo 0 R)]
            (fun s : ℝ => (1 / s ^ 2) * s) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          field_simp [hs.1.ne']
        have hinv : IntegrableOn (fun s : ℝ => s⁻¹) (Set.Ioo 0 R) := hint2.congr_fun_ae h2_ae.symm
        have hlog : ∀ ε ∈ Set.Ioo 0 R,
            Real.log R - Real.log ε ≤ ∫ s in Set.Ioo 0 R, s⁻¹ := by
          intro ε hε
          have hsub' : Set.Ioo ε R ⊆ Set.Ioo 0 R := fun s hs => ⟨lt_trans hε.1 hs.1, hs.2⟩
          have hmono : ∫ s in Set.Ioo ε R, s⁻¹ ≤ ∫ s in Set.Ioo 0 R, s⁻¹ :=
            MeasureTheory.setIntegral_mono_set hinv
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact inv_nonneg.mpr hs.1.le)
              hsub'.eventuallyLE
          have heval : ∫ s in Set.Ioo ε R, s⁻¹ = Real.log R - Real.log ε := by
            rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hε.2.le,
              integral_inv_of_pos hε.1 hR, Real.log_div hR.ne' hε.1.ne']
          linarith
        set I : ℝ := ∫ s in Set.Ioo 0 R, s⁻¹
        set ε : ℝ := min (R / 2) (R * Real.exp (-(|I| + 1)))
        have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
        have hε_lt : ε < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hle := hlog ε ⟨hε_pos, hε_lt⟩
        have hlog_le : Real.log ε ≤ Real.log (R * Real.exp (-(|I| + 1))) :=
          Real.log_le_log hε_pos (min_le_right _ _)
        rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
        linarith [le_abs_self I]
