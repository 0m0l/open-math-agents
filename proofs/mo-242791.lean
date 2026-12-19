import OMAStatements.S_mo_242791

/- Crux. For every n : ℕ, every finite set S of lines in ProjectiveSpace n,
and all x y : ProjectiveSpace n with x ∉ S and y ∉ S, there is an
equivalence e of ProjectiveSpace n with e x = y and ∀ s ∈ S, e s = s.
Both e and e.symm are induced in the projector embedding by globally
smooth real maps on ProjectorMatrix n. For every p : ProjectiveSpace n
and c d : ℝ → ProjectiveSpace n with c 0 = p and d 0 = p for which
projector ∘ c and projector ∘ d are differentiable at 0, the pairing of
their projector velocities at p equals that of e ∘ c and e ∘ d at e p.
-/

open OMA.S_mo_242791
open scoped ContDiff Matrix.Norms.Elementwise Matrix BigOperators Topology
open Matrix Filter Set

noncomputable section

namespace OMA.ToricProof

abbrev Mat (n : ℕ) := ProjectorMatrix n

private theorem matrix_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Mat n}
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => f x i j)) : ContDiff ℝ ∞ f :=
  contDiff_pi.2 fun i => contDiff_pi.2 (h i)

private theorem matrix_entry_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Mat n} (h : ContDiff ℝ ∞ f)
    (i j : Fin (n + 1)) : ContDiff ℝ ∞ (fun x => f x i j) :=
  contDiff_pi.1 (contDiff_pi.1 h i) j

private theorem matrix_mul_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → Mat n} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x * g x) := by
  apply matrix_smooth
  intro i j
  change ContDiff ℝ ∞ (fun x => ∑ k, f x i k * g x k j)
  exact ContDiff.sum fun k _ =>
    (matrix_entry_smooth hf i k).mul (matrix_entry_smooth hg k j)

private theorem matrix_star_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Mat n} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x)ᴴ) := by
  apply matrix_smooth
  intro i j
  exact Complex.conjCLE.contDiff.comp (matrix_entry_smooth hf j i)

private theorem trace_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Mat n} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => trace (f x)) :=
  ContDiff.sum fun i _ => matrix_entry_smooth hf i i

private theorem matrix_deriv_mul {n : ℕ} {f g : ℝ → Mat n} {A B : Mat n} {t : ℝ}
    (hf : HasDerivAt f A t) (hg : HasDerivAt g B t) :
    HasDerivAt (fun s => f s * g s) (A * g t + f t * B) t := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).mul
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

private theorem matrix_deriv_star {n : ℕ} {f : ℝ → Mat n} {A : Mat n} {t : ℝ}
    (hf : HasDerivAt f A t) :
    HasDerivAt (fun s => (f s)ᴴ) Aᴴ t := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf j) i)

private theorem trace_deriv {n : ℕ} {f : ℝ → Mat n} {A : Mat n} {t : ℝ}
    (hf : HasDerivAt f A t) : HasDerivAt (fun s => trace (f s)) (trace A) t :=
  HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) i

private def normSum {n : ℕ} (v : Vectors n) : ℂ := ∑ i, v i * star (v i)

private theorem normSum_real {n : ℕ} (v : Vectors n) :
    normSum v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp [normSum, Complex.mul_conj]

private theorem normSum_ne {n : ℕ} {v : Vectors n} (hv : v ≠ 0) : normSum v ≠ 0 := by
  rw [normSum_real, Complex.ofReal_ne_zero]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact ne_of_gt (Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩)

private theorem projector_line {n : ℕ} {v : Vectors n} (hv : v ≠ 0) :
    projector (lineOfVector v) = projectorOfVector v := by
  simp only [lineOfVector, dif_neg hv]
  rfl

private theorem projector_smooth {n : ℕ} :
    ContDiffOn ℝ ∞ (fun v : Vectors n => projector (lineOfVector v)) {v | v ≠ 0} := by
  apply ContDiffOn.congr _ (fun _ hv => projector_line hv)
  have hnorm : ContDiff ℝ ∞ (normSum : Vectors n → ℂ) :=
    ContDiff.sum fun i _ =>
      (contDiff_apply ℝ ℂ i).mul (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i))
  apply contDiffOn_pi.2
  intro i
  apply contDiffOn_pi.2
  intro j
  simp only [projectorOfVector, Matrix.of_apply, div_eq_mul_inv]
  exact ((contDiff_apply ℝ ℂ i).mul
    (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ j))).contDiffOn.mul
    (hnorm.contDiffOn.inv (fun _ hv => normSum_ne hv))

private theorem projector_curve {n : ℕ} {v : Vectors n} (hv : v ≠ 0) (u : Vectors n) :
    DifferentiableAt ℝ (fun t : ℝ => projector (lineOfVector (v + t • u))) 0 := by
  have hpath : Differentiable ℝ (fun t : ℝ => v + t • u) := by fun_prop
  have hmem : {v : Vectors n | v ≠ 0} ∈ 𝓝 (v + (0 : ℝ) • u) := by
    simpa using isOpen_ne.mem_nhds hv
  exact DifferentiableAt.comp (f := fun t : ℝ => v + t • u) 0
    ((projector_smooth.contDiffAt hmem).differentiableAt (by simp)) hpath.differentiableAt

private theorem projector_idem {n : ℕ} (p : ProjectiveSpace n) :
    projector p * projector p = projector p := by
  induction p using Projectivization.ind with
  | h v hv =>
    change projectorOfVector v * projectorOfVector v = projectorOfVector v
    ext i j
    simp only [Matrix.mul_apply, projectorOfVector, Matrix.of_apply]
    change (∑ k, v i * star (v k) / normSum v * (v k * star (v j) / normSum v)) =
      v i * star (v j) / normSum v
    simp_rw [show ∀ k, v i * star (v k) / normSum v * (v k * star (v j) / normSum v) =
        (v i * star (v j) / normSum v / normSum v) * (v k * star (v k)) by
      intro k
      ring]
    rw [← Finset.mul_sum, ← normSum, div_mul_cancel₀ _ (normSum_ne hv)]

private theorem projector_star {n : ℕ} (p : ProjectiveSpace n) :
    (projector p)ᴴ = projector p := by
  induction p using Projectivization.ind with
  | h v hv =>
    change (projectorOfVector v)ᴴ = projectorOfVector v
    ext i j
    change star (v j * star (v i) / normSum v) = v i * star (v j) / normSum v
    rw [div_eq_mul_inv, star_mul, star_mul, star_star, star_inv₀, normSum_real]
    simp [div_eq_mul_inv, mul_comm]

private theorem tangent_idem {n : ℕ} {c : ℝ → ProjectiveSpace n} {A : Mat n}
    (hA : HasDerivAt (fun t => projector (c t)) A 0) :
    A * projector (c 0) + projector (c 0) * A = A := by
  have h := matrix_deriv_mul hA hA
  simp only [projector_idem] at h
  rw [← h.deriv, hA.deriv]

private theorem tangent_star {n : ℕ} {c : ℝ → ProjectiveSpace n} {A : Mat n}
    (hA : HasDerivAt (fun t => projector (c t)) A 0) : Aᴴ = A := by
  have h := matrix_deriv_star hA
  simp only [projector_star] at h
  rw [← h.deriv, hA.deriv]

private def conjugate {n : ℕ} (U P : Mat n) : Mat n := U * P * Uᴴ

private theorem conjugate_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {U P : E → Mat n} (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (fun x => conjugate (U x) (P x)) :=
  matrix_mul_smooth (matrix_mul_smooth hU hP) (matrix_star_smooth hU)

private theorem conjugate_deriv {n : ℕ} (U : Mat n) {f : ℝ → Mat n}
    {A : Mat n} {t : ℝ} (hf : HasDerivAt f A t) :
    HasDerivAt (fun s => conjugate U (f s)) (conjugate U A) t := by
  simpa only [conjugate, zero_mul, mul_zero, zero_add, add_zero] using
    matrix_deriv_mul (matrix_deriv_mul (hasDerivAt_const t U) hf)
      (hasDerivAt_const t Uᴴ)

private theorem conjugate_form {n : ℕ} {U : Mat n} (hU : Uᴴ * U = 1)
    (P A B : Mat n) :
    fubiniStudy (conjugate U P) (conjugate U A) (conjugate U B) = fubiniStudy P A B := by
  have h (X Y : Mat n) : conjugate U X * conjugate U Y = conjugate U (X * Y) := by
    simp only [conjugate, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, one_mul]
  rw [fubiniStudy, h, h, conjugate, Matrix.trace_mul_cycle, hU, one_mul]
  rfl

private def generator {n : ℕ} (R P : Mat n) : Mat n := Complex.I • (R * P - P * R)

private theorem pairing_generator {n : ℕ} (P R A : Mat n)
    (hP : P * P = P) (hPs : Pᴴ = P) (hRs : Rᴴ = R) (hAs : Aᴴ = A)
    (hA : A * P + P * A = A) :
    fubiniStudy P (generator R P) A = -(trace (R * A)).re / 2 := by
  have hPAP : P * A * P = 0 := by
    have hh := congrArg (fun M => P * M) hA
    simp only [mul_add, ← Matrix.mul_assoc, hP] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  have hzero : trace (P * (R * P) * A) = 0 := by
    rw [← Matrix.mul_assoc P R, Matrix.mul_assoc (P * R) P A,
      Matrix.trace_mul_comm (P * R), ← Matrix.mul_assoc (P * A) P R,
      hPAP, zero_mul, trace_zero]
  have hconj : (trace (R * P * A)).re = (trace (P * R * A)).re := by
    have hc := Matrix.trace_conjTranspose (R * P * A)
    simp only [conjTranspose_mul, hRs, hPs, hAs, Complex.star_def] at hc
    have hre := congrArg Complex.re hc
    simpa only [Complex.conj_re, Matrix.trace_mul_comm A (P * R)] using hre.symm
  have hsum : (trace (R * A)).re = 2 * (trace (P * R * A)).re := by
    calc
      _ = (trace (R * (A * P + P * A))).re := by rw [hA]
      _ = _ := by
        rw [mul_add, trace_add, Complex.add_re, ← Matrix.mul_assoc R A,
          ← Matrix.mul_assoc R P, hconj, Matrix.trace_mul_cycle R A P]
        ring
  unfold fubiniStudy generator
  rw [Matrix.mul_smul, smul_mul_assoc, trace_smul, smul_eq_mul, mul_sub, sub_mul,
    trace_sub, hzero, ← Matrix.mul_assoc P P R, hP, zero_sub, Complex.mul_im]
  simp [hsum]
  ring

private theorem mulVec_unitary_injective {n : ℕ} {U : Mat n} (hU : Uᴴ * U = 1) :
    Function.Injective U.mulVec := by
  intro v w h
  have hh := congrArg Uᴴ.mulVec h
  simpa only [mulVec_mulVec, hU, one_mulVec] using hh

private def unitAct {n : ℕ} (U : Mat n) (hU : Uᴴ * U = 1) :
    ProjectiveSpace n → ProjectiveSpace n :=
  Projectivization.map U.mulVecLin (mulVec_unitary_injective hU)

private theorem unitAct_mk {n : ℕ} (U : Mat n) (hU : Uᴴ * U = 1)
    (v : Vectors n) (hv : v ≠ 0) :
    unitAct U hU (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (U *ᵥ v)
        (fun h => hv (mulVec_unitary_injective hU (h.trans (mulVec_zero U).symm))) := rfl

private theorem unitAct_one {n : ℕ} (p : ProjectiveSpace n) : unitAct 1 (by simp) p = p := by
  induction p using Projectivization.ind with
  | h v hv => simp only [unitAct_mk, one_mulVec]

private theorem unitAct_mul {n : ℕ} (U V : Mat n) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (p : ProjectiveSpace n) :
    unitAct U hU (unitAct V hV p) =
      unitAct (U * V) (by simp [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, hV]) p := by
  induction p using Projectivization.ind with
  | h v hv => simp only [unitAct_mk, mulVec_mulVec]

private theorem projector_covariant {n : ℕ} (U : Mat n) (hU : Uᴴ * U = 1)
    (p : ProjectiveSpace n) : projector (unitAct U hU p) = conjugate U (projector p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [unitAct_mk]
    change projectorOfVector (U *ᵥ v) = conjugate U (projectorOfVector v)
    have hnorm (w : Vectors n) : normSum w = star w ⬝ᵥ w := by
      simp only [normSum, dotProduct, Pi.star_apply, mul_comm]
    have hpres : normSum (U *ᵥ v) = normSum v := by
      rw [hnorm, hnorm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]
    have hproj (w : Vectors n) :
        projectorOfVector w = (normSum w)⁻¹ • vecMulVec w (star w) := by
      ext i j
      change w i * star (w j) / normSum w = (normSum w)⁻¹ * (w i * star (w j))
      rw [div_eq_mul_inv, mul_comm]
    rw [hproj, hproj, hpres, conjugate, Matrix.mul_smul, smul_mul_assoc, mul_vecMulVec,
      vecMulVec_mul, star_mulVec]

private def phaseMatrix {n : ℕ} (R : Mat n) (a : Circle) : Mat n :=
  1 + ((a : ℂ) - 1) • R

private theorem phaseMatrix_one {n : ℕ} (R : Mat n) : phaseMatrix R 1 = 1 := by
  simp [phaseMatrix]

private theorem phaseMatrix_mul {n : ℕ} (R : Mat n) (hR : R * R = R) (a b : Circle) :
    phaseMatrix R a * phaseMatrix R b = phaseMatrix R (a * b) := by
  simp only [phaseMatrix, Circle.coe_mul, add_mul, mul_add, mul_one, one_mul,
    smul_mul_assoc, Matrix.mul_smul, smul_smul, hR, add_assoc, ← add_smul]
  congr 2
  ring

private theorem phaseMatrix_star {n : ℕ} (R : Mat n) (hR : Rᴴ = R) (a : Circle) :
    (phaseMatrix R a)ᴴ = phaseMatrix R a⁻¹ := by
  simp only [phaseMatrix, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hR,
    star_sub, star_one, Complex.star_def, Circle.coe_inv_eq_conj]

private theorem phaseMatrix_unitary {n : ℕ} (R : Mat n)
    (hR : R * R = R) (hRs : Rᴴ = R) (a : Circle) :
    (phaseMatrix R a)ᴴ * phaseMatrix R a = 1 := by
  rw [phaseMatrix_star R hRs, phaseMatrix_mul R hR, inv_mul_cancel, phaseMatrix_one]

private def level {n : ℕ} (R P : Mat n) : ℝ := (trace (R * P)).re

private theorem level_smooth {n : ℕ} (R : Mat n) : ContDiff ℝ ∞ (level R) :=
  Complex.reCLM.contDiff.comp (trace_smooth (matrix_mul_smooth contDiff_const contDiff_id))

private theorem phase_level {n : ℕ} (R P : Mat n) (hR : R * R = R)
    (hRs : Rᴴ = R) (a : Circle) : level R (conjugate (phaseMatrix R a) P) = level R P := by
  have hcomm : Commute R (phaseMatrix R a) := by
    unfold phaseMatrix Commute SemiconjBy
    simp [mul_add, add_mul]
  unfold level conjugate
  rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hcomm.eq,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc, phaseMatrix_unitary R hR hRs, one_mul]

private theorem circle_exp_smooth : ContDiff ℝ ∞ (fun t : ℝ => (Circle.exp t : ℂ)) := by
  simp only [Circle.coe_exp]
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem circle_exp_deriv {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (Circle.exp (f s) : ℂ))
      ((f' : ℂ) * Complex.I * (Circle.exp (f t) : ℂ)) t := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf).mul_const Complex.I
  simpa only [Circle.coe_exp, Function.comp_apply, Complex.ofRealCLM_apply,
    mul_comm _ (Complex.exp _)] using h.cexp

private def axis {n : ℕ} (i : Fin (n + 1)) : ProjectiveSpace n :=
  lineOfVector (Pi.single i 1)

private structure SymplecticEquiv (n : ℕ) where
  equiv : ProjectiveSpace n ≃ ProjectiveSpace n
  forward : Mat n → Mat n
  backward : Mat n → Mat n
  forward_smooth : ContDiff ℝ ∞ forward
  backward_smooth : ContDiff ℝ ∞ backward
  forward_projector : ∀ p, projector (equiv p) = forward (projector p)
  backward_projector : ∀ p, projector (equiv.symm p) = backward (projector p)
  preserves : ∀ (p : ProjectiveSpace n) (c d : ℝ → ProjectiveSpace n),
    c 0 = p → d 0 = p →
    DifferentiableAt ℝ (fun t => projector (c t)) 0 →
    DifferentiableAt ℝ (fun t => projector (d t)) 0 →
    fubiniStudy (projector (equiv p))
      (projectorVelocity (fun t => equiv (c t)))
      (projectorVelocity (fun t => equiv (d t))) =
    fubiniStudy (projector p) (projectorVelocity c) (projectorVelocity d)

private theorem curve_forward {n : ℕ} (e : SymplecticEquiv n)
    {c : ℝ → ProjectiveSpace n} (hc : DifferentiableAt ℝ (fun t => projector (c t)) 0) :
    DifferentiableAt ℝ (fun t => projector (e.equiv (c t))) 0 := by
  simp only [e.forward_projector]
  exact e.forward_smooth.differentiable (by simp) |>.differentiableAt.comp 0 hc

private theorem curve_backward {n : ℕ} (e : SymplecticEquiv n)
    {c : ℝ → ProjectiveSpace n} (hc : DifferentiableAt ℝ (fun t => projector (c t)) 0) :
    DifferentiableAt ℝ (fun t => projector (e.equiv.symm (c t))) 0 := by
  simp only [e.backward_projector]
  exact e.backward_smooth.differentiable (by simp) |>.differentiableAt.comp 0 hc

private def SymplecticEquiv.refl (n : ℕ) : SymplecticEquiv n where
  equiv := Equiv.refl _
  forward := id
  backward := id
  forward_smooth := contDiff_id
  backward_smooth := contDiff_id
  forward_projector _ := rfl
  backward_projector _ := rfl
  preserves _ _ _ _ _ _ _ := rfl

private def SymplecticEquiv.trans {n : ℕ} (e f : SymplecticEquiv n) : SymplecticEquiv n where
  equiv := e.equiv.trans f.equiv
  forward := f.forward ∘ e.forward
  backward := e.backward ∘ f.backward
  forward_smooth := f.forward_smooth.comp e.forward_smooth
  backward_smooth := e.backward_smooth.comp f.backward_smooth
  forward_projector p := (f.forward_projector _).trans (congrArg _ (e.forward_projector p))
  backward_projector p := (e.backward_projector _).trans (congrArg _ (f.backward_projector p))
  preserves p c d hc hd hdc hdd :=
    (f.preserves (e.equiv p) (fun t => e.equiv (c t)) (fun t => e.equiv (d t))
      (congrArg _ hc) (congrArg _ hd) (curve_forward e hdc) (curve_forward e hdd)).trans
      (e.preserves p c d hc hd hdc hdd)

private def SymplecticEquiv.symm {n : ℕ} (e : SymplecticEquiv n) : SymplecticEquiv n where
  equiv := e.equiv.symm
  forward := e.backward
  backward := e.forward
  forward_smooth := e.backward_smooth
  backward_smooth := e.forward_smooth
  forward_projector := e.backward_projector
  backward_projector := e.forward_projector
  preserves p c d hc hd hdc hdd := by
    symm
    simpa only [Equiv.apply_symm_apply] using
      e.preserves (e.equiv.symm p) (fun t => e.equiv.symm (c t)) (fun t => e.equiv.symm (d t))
        (congrArg _ hc) (congrArg _ hd) (curve_backward e hdc) (curve_backward e hdd)

private theorem form_skew {n : ℕ} (P A B : Mat n)
    (hP : Pᴴ = P) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    fubiniStudy P A B = -fubiniStudy P B A := by
  have h := congrArg Complex.im (trace_conjTranspose (P * A * B))
  simp only [conjTranspose_mul, hP, hA, hB, Complex.star_def, Complex.conj_im] at h
  unfold fubiniStudy
  rw [← Matrix.mul_assoc B A P, trace_mul_cycle B A P] at h
  linarith

private theorem generator_star {n : ℕ} {R P : Mat n}
    (hR : Rᴴ = R) (hP : Pᴴ = P) : (generator R P)ᴴ = generator R P := by
  simp [generator, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, hR, hP,
    smul_sub]
  abel

private theorem form_add_left {n : ℕ} (P A B C : Mat n) :
    fubiniStudy P (A + B) C = fubiniStudy P A C + fubiniStudy P B C := by
  simp [fubiniStudy, mul_add, add_mul, trace_add]

private theorem form_add_right {n : ℕ} (P A B C : Mat n) :
    fubiniStudy P A (B + C) = fubiniStudy P A B + fubiniStudy P A C := by
  simp [fubiniStudy, mul_add, trace_add]

private theorem form_smul_left {n : ℕ} (P A B : Mat n) (a : ℝ) :
    fubiniStudy P (a • A) B = a * fubiniStudy P A B := by
  simp [fubiniStudy, trace_smul, Complex.real_smul]

private theorem form_smul_right {n : ℕ} (P A B : Mat n) (a : ℝ) :
    fubiniStudy P A (a • B) = a * fubiniStudy P A B := by
  simp [fubiniStudy, trace_smul, Complex.real_smul]

private theorem twist_form {n : ℕ} (P R A B : Mat n)
    (hP : P * P = P) (hPs : Pᴴ = P) (hRs : Rᴴ = R)
    (hAs : Aᴴ = A) (hBs : Bᴴ = B)
    (hA : A * P + P * A = A) (hB : B * P + P * B = B) (k : ℝ) :
    fubiniStudy P (A + (k * level R A) • generator R P)
      (B + (k * level R B) • generator R P) = fubiniStudy P A B := by
  have hGs := generator_star hRs hPs
  have hGG : fubiniStudy P (generator R P) (generator R P) = 0 := by
    have h := form_skew P (generator R P) (generator R P) hPs hGs hGs
    linarith
  rw [form_add_left, form_add_right, form_add_right,
    form_smul_left, form_smul_left, form_smul_right, form_smul_right,
    hGG, form_skew P A (generator R P) hPs hAs hGs,
    pairing_generator P R A hP hPs hRs hAs hA,
    pairing_generator P R B hP hPs hRs hBs hB]
  unfold level
  ring

private theorem conjugate_comp {n : ℕ} (U V P : Mat n) :
    conjugate U (conjugate V P) = conjugate (U * V) P := by
  simp only [conjugate, conjTranspose_mul, Matrix.mul_assoc]

private theorem phase_deriv_zero {n : ℕ} (R : Mat n)
    {f : ℝ → ℝ} {k : ℝ} (hf : HasDerivAt f k 0) (h0 : f 0 = 0) :
    HasDerivAt (fun t => phaseMatrix R (Circle.exp (f t))) (k • (Complex.I • R)) 0 := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  have h := (((circle_exp_deriv hf).sub_const (1 : ℂ)).mul_const (R i j)).const_add
    ((1 : Mat n) i j)
  simpa only [h0, Circle.exp_zero, Circle.coe_one, mul_one, phaseMatrix, Matrix.add_apply,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc] using h

private theorem conjugate_phase_deriv {n : ℕ} (R : Mat n)
    (hR : R * R = R) (hRs : Rᴴ = R)
    {f : ℝ → ℝ} {k : ℝ} (hf : HasDerivAt f k 0)
    {c : ℝ → Mat n} {A : Mat n} (hc : HasDerivAt c A 0) :
    HasDerivAt (fun t => conjugate (phaseMatrix R (Circle.exp (f t))) (c t))
      (conjugate (phaseMatrix R (Circle.exp (f 0))) (A + k • generator R (c 0))) 0 := by
  have hp := phase_deriv_zero R (hf.sub_const (f 0)) (sub_self (f 0))
  have hstar : (k • (Complex.I • R))ᴴ = -(k • (Complex.I • R)) := by
    simp only [conjTranspose_smul, star_trivial, hRs, Complex.star_def, Complex.conj_I,
      neg_smul, smul_neg]
  have h := matrix_deriv_mul (matrix_deriv_mul hp hc) (matrix_deriv_star hp)
  have ht : HasDerivAt (fun t => conjugate (phaseMatrix R (Circle.exp (f t - f 0))) (c t))
      (A + k • generator R (c 0)) 0 := by
    refine h.congr_deriv ?_
    have hz : phaseMatrix R (Circle.exp (f 0 - f 0)) = 1 := by
      rw [sub_self, Circle.exp_zero, phaseMatrix_one]
    rw [hz, conjTranspose_one, mul_one, one_mul, hstar, mul_neg]
    simp only [one_mul, Matrix.mul_smul, smul_mul_assoc, generator, smul_add,
      smul_neg, sub_eq_add_neg]
    abel
  convert conjugate_deriv (phaseMatrix R (Circle.exp (f 0))) ht using 1
  funext t
  rw [conjugate_comp, phaseMatrix_mul R hR, ← Circle.exp_add]
  congr 3
  ring

private def twistMat {n : ℕ} (R : Mat n) (f : ℝ → ℝ) (P : Mat n) : Mat n :=
  conjugate (phaseMatrix R (Circle.exp (f (level R P)))) P

private theorem twistMat_smooth {n : ℕ} (R : Mat n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (twistMat R f) := by
  apply conjugate_smooth _ contDiff_id
  apply matrix_smooth
  intro i j
  simp only [phaseMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact contDiff_const.add (((circle_exp_smooth.comp (hf.comp (level_smooth R))).sub
    contDiff_const).mul contDiff_const)

private def twistLine {n : ℕ} (R : Mat n) (hR : R * R = R) (hRs : Rᴴ = R)
    (f : ℝ → ℝ) (p : ProjectiveSpace n) : ProjectiveSpace n :=
  unitAct (phaseMatrix R (Circle.exp (f (level R (projector p)))))
    (phaseMatrix_unitary R hR hRs _) p

private theorem twistLine_projector {n : ℕ} (R : Mat n) (hR : R * R = R) (hRs : Rᴴ = R)
    (f : ℝ → ℝ) (p : ProjectiveSpace n) :
    projector (twistLine R hR hRs f p) = twistMat R f (projector p) :=
  projector_covariant _ _ _

private theorem unitAct_congr {n : ℕ} {U V : Mat n} {hU : Uᴴ * U = 1} {hV : Vᴴ * V = 1}
    (h : U = V) (p : ProjectiveSpace n) : unitAct U hU p = unitAct V hV p := by
  subst V
  rfl

private theorem twistLine_cancel {n : ℕ} (R : Mat n) (hR : R * R = R) (hRs : Rᴴ = R)
    (f g : ℝ → ℝ) (h : ∀ x, f x + g x = 0) (p : ProjectiveSpace n) :
    twistLine R hR hRs f (twistLine R hR hRs g p) = p := by
  let q := twistLine R hR hRs g p
  have hl : level R (projector q) = level R (projector p) := by
    rw [show projector q = twistMat R g (projector p) from twistLine_projector R hR hRs g p,
      twistMat, phase_level R _ hR hRs]
  let a := Circle.exp (f (level R (projector p)))
  let b := Circle.exp (g (level R (projector p)))
  calc
    twistLine R hR hRs f q = unitAct (phaseMatrix R a) (phaseMatrix_unitary R hR hRs a) q :=
      congrArg (fun l => unitAct (phaseMatrix R (Circle.exp (f l)))
        (phaseMatrix_unitary R hR hRs _) q) hl
    _ = unitAct (phaseMatrix R 1) (phaseMatrix_unitary R hR hRs 1) p := by
      have hab : a * b = 1 := by
        dsimp [a, b]
        rw [← Circle.exp_add, h, Circle.exp_zero]
      have he : phaseMatrix R a * phaseMatrix R b = phaseMatrix R 1 :=
        (phaseMatrix_mul R hR a b).trans (congrArg (phaseMatrix R) hab)
      refine (unitAct_mul _ _ _ _ p).trans ?_
      exact unitAct_congr he p
    _ = p := (unitAct_congr (phaseMatrix_one R) p).trans (unitAct_one p)

private def twist {n : ℕ} (R : Mat n) (hR : R * R = R) (hRs : Rᴴ = R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : SymplecticEquiv n where
  equiv :=
    { toFun := twistLine R hR hRs f
      invFun := twistLine R hR hRs (-f)
      left_inv := twistLine_cancel R hR hRs (-f) f (fun x => neg_add_cancel (f x))
      right_inv := twistLine_cancel R hR hRs f (-f) (fun x => add_neg_cancel (f x)) }
  forward := twistMat R f
  backward := twistMat R (-f)
  forward_smooth := twistMat_smooth R hf
  backward_smooth := twistMat_smooth R hf.neg
  forward_projector := twistLine_projector R hR hRs f
  backward_projector := twistLine_projector R hR hRs (-f)
  preserves p c d hc hd hdc hdd := by
    change fubiniStudy (projector (twistLine R hR hRs f p))
      (deriv (fun t => projector (twistLine R hR hRs f (c t))) 0)
      (deriv (fun t => projector (twistLine R hR hRs f (d t))) 0) = _
    simp only [twistLine_projector]
    have hθ (a : ℝ → ProjectiveSpace n) (ha : a 0 = p)
        (hda : DifferentiableAt ℝ (fun t => projector (a t)) 0) :
        HasDerivAt (fun t => f (level R (projector (a t))))
          (deriv f (level R (projector p)) * level R (projectorVelocity a)) 0 := by
      have hl := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (trace_deriv (matrix_deriv_mul (hasDerivAt_const 0 R) hda.hasDerivAt))
      simp only [zero_mul, zero_add] at hl
      have ht := (hf.differentiable (by simp) (level R (projector (a 0)))).hasDerivAt
      have hl' : HasDerivAt (fun t => level R (projector (a t)))
          (level R (projectorVelocity a)) 0 := hl
      simpa only [ha, Function.comp_apply] using! ht.comp 0 hl'
    have hmove (a : ℝ → ProjectiveSpace n) (ha : a 0 = p)
        (hda : DifferentiableAt ℝ (fun t => projector (a t)) 0) :
        deriv (fun t => twistMat R f (projector (a t))) 0 =
          conjugate (phaseMatrix R (Circle.exp (f (level R (projector p)))))
            (projectorVelocity a +
              (deriv f (level R (projector p)) * level R (projectorVelocity a)) •
                generator R (projector p)) := by
      simpa only [ha, twistMat, projectorVelocity] using! (conjugate_phase_deriv R hR hRs (hθ a ha hda) hda.hasDerivAt).deriv
    rw [hmove c hc hdc, hmove d hd hdd, twistMat,
      conjugate_form (phaseMatrix_unitary R hR hRs _)]
    exact twist_form _ _ _ _ (projector_idem p) (projector_star p) hRs
      (tangent_star hdc.hasDerivAt) (tangent_star hdd.hasDerivAt)
      (hc ▸ tangent_idem hdc.hasDerivAt) (hd ▸ tangent_idem hdd.hasDerivAt) _

private theorem line_mk {n : ℕ} {v : Vectors n} (hv : v ≠ 0) :
    lineOfVector v = Projectivization.mk ℂ v hv := dif_neg hv

private theorem line_rep {n : ℕ} (p : ProjectiveSpace n) : lineOfVector p.rep = p :=
  (line_mk p.rep_nonzero).trans p.mk_rep

private theorem line_smul {n : ℕ} {v : Vectors n} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    lineOfVector (c • v) = lineOfVector v := by
  rw [line_mk (smul_ne_zero hc hv), line_mk hv]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, rfl⟩

private theorem normSum_dot {n : ℕ} (v : Vectors n) : normSum v = star v ⬝ᵥ v := by
  simp only [normSum, dotProduct, Pi.star_apply, mul_comm]

private theorem projector_mulVec {n : ℕ} (v w : Vectors n) :
    projectorOfVector v *ᵥ w = ((star v ⬝ᵥ w) / normSum v) • v := by
  ext i
  simp only [mulVec, dotProduct, projectorOfVector, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, div_eq_mul_inv, normSum]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem projector_injective {n : ℕ} :
    Function.Injective (projector : ProjectiveSpace n → Mat n) := by
  intro p q h
  have h' := congrArg (fun M => M *ᵥ p.rep) h
  have he (r : ProjectiveSpace n) : projector r = projectorOfVector r.rep :=
    (congrArg projector (line_rep r)).symm.trans (projector_line r.rep_nonzero)
  change projector p *ᵥ p.rep = projector q *ᵥ p.rep at h'
  rw [he p, he q, projector_mulVec, projector_mulVec, ← normSum_dot,
    div_self (normSum_ne p.rep_nonzero), one_smul] at h'
  exact p.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    ⟨_, h'.symm⟩).trans q.mk_rep)

private theorem projector_trace {n : ℕ} (p : ProjectiveSpace n) : trace (projector p) = 1 := by
  rw [← line_rep p, projector_line p.rep_nonzero]
  change (∑ i, p.rep i * star (p.rep i) / normSum p.rep) = 1
  rw [← Finset.sum_div, ← normSum, div_self (normSum_ne p.rep_nonzero)]

private theorem level_self_ne {n : ℕ} {p q : ProjectiveSpace n} (hpq : p ≠ q) :
    level (projector p) (projector p) ≠ level (projector p) (projector q) := by
  intro h
  let P := projector p
  let Q := projector q
  have hstar : (trace (P * Q)) = star (trace (P * Q)) := by
    rw [← trace_conjTranspose, conjTranspose_mul]
    change trace (P * Q) = trace ((projector q)ᴴ * (projector p)ᴴ)
    rw [projector_star, projector_star, trace_mul_comm]
  have hreal := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at hreal
  have hval : trace (P * Q) = 1 := by
    change (trace (P * P)).re = (trace (P * Q)).re at h
    rw [projector_idem, projector_trace, Complex.one_re] at h
    exact Complex.ext h.symm (by simp; linarith)
  have hz : trace ((P - Q)ᴴ * (P - Q)) = 0 := by
    change trace ((projector p - projector q)ᴴ * (projector p - projector q)) = 0
    rw [conjTranspose_sub, projector_star, projector_star, sub_mul, mul_sub, mul_sub,
      projector_idem, projector_idem, trace_sub, trace_sub, trace_sub,
      projector_trace, projector_trace, trace_mul_comm (projector q), hval]
    ring
  rw [← star_vec_dotProduct_vec] at hz
  have hre := congrArg Complex.re hz
  have hnorm (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re, hnorm] at hre
  have hvec : vec (P - Q) = 0 := by
    funext i
    apply Complex.normSq_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg
      (vec (P - Q) j))).mp hre i (Finset.mem_univ i)
  exact hpq (projector_injective (sub_eq_zero.mp (vec_eq_zero_iff.mp hvec)))

private theorem normSum_pos {n : ℕ} {v : Vectors n} (hv : v ≠ 0) : 0 < (normSum v).re := by
  have h₀ : 0 ≤ ∑ i, Complex.normSq (v i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [normSum_real, Complex.ofReal_re]
  refine lt_of_le_of_ne h₀ fun h => normSum_ne hv ?_
  rw [normSum_real, ← h, Complex.ofReal_zero]

private theorem normSum_smul {n : ℕ} (c : ℂ) (v : Vectors n) :
    normSum (c • v) = (c * star c) * normSum v := by
  simp only [normSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, star_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def equalize {n : ℕ} (x v : Vectors n) : Vectors n :=
  (Real.sqrt ((normSum x).re / (normSum v).re) : ℂ) • v

private theorem equalize_self {n : ℕ} {x : Vectors n} (hx : x ≠ 0) :
    equalize x x = x := by
  simp [equalize, (normSum_pos hx).ne']

private theorem equalize_continuous {n : ℕ} {x : Vectors n} (hx : x ≠ 0) :
    ContinuousAt (equalize x) x := by
  have h : Continuous (normSum : Vectors n → ℂ) := by
    unfold normSum
    fun_prop
  have hn := (Complex.continuous_re.comp h).continuousAt (x := x)
  exact (Complex.continuous_ofReal.continuousAt.comp
    ((continuousAt_const.div hn (normSum_pos hx).ne').sqrt)).smul continuousAt_id

private theorem equalize_norm {n : ℕ} {x v : Vectors n} (hx : x ≠ 0) (hv : v ≠ 0) :
    normSum (equalize x v) = normSum x := by
  unfold equalize
  rw [normSum_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two,
    Real.sq_sqrt (div_nonneg (normSum_pos hx).le (normSum_pos hv).le)]
  have h (w : Vectors n) : normSum w = ((normSum w).re : ℂ) := by
    rw [normSum_real, Complex.ofReal_re]
  calc
    _ = ((normSum x).re / (normSum v).re : ℝ) * ((normSum v).re : ℂ) := by
      exact congrArg (fun t : ℂ => ((normSum x).re / (normSum v).re : ℝ) * t) (h v)
    _ = normSum x := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (normSum_pos hv).ne', ← h x]

private theorem equalize_line {n : ℕ} {x v : Vectors n} (hx : x ≠ 0) (hv : v ≠ 0) :
    lineOfVector (equalize x v) = lineOfVector v :=
  line_smul hv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
    (div_pos (normSum_pos hx) (normSum_pos hv))).ne')

private theorem phase_moves {n : ℕ} {x y : Vectors n} (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : normSum y = normSum x) (ha : x + y ≠ 0) :
    ∃ a : Circle, unitAct (phaseMatrix (projector (lineOfVector (x + y))) a)
      (phaseMatrix_unitary _ (projector_idem _) (projector_star _) a) (lineOfVector x) =
        lineOfVector y := by
  let α := star (x + y) ⬝ᵥ x
  have hα : α + star α = normSum (x + y) := by
    change (star (x + y) ⬝ᵥ x) + star (star (x + y) ⬝ᵥ x) = normSum (x + y)
    rw [← star_dotProduct x (x + y), normSum_dot]
    simp only [star_add, add_dotProduct, dotProduct_add, ← normSum_dot, heq]
    abel
  have hα₀ : α ≠ 0 := by
    intro h
    exact normSum_ne ha (by simpa [h] using hα.symm)
  let a : Circle := ⟨-star α / α,
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, norm_neg, norm_star, div_self (norm_ne_zero_iff.mpr hα₀)])⟩
  have hc : ((a : ℂ) - 1) * (α / normSum (x + y)) = -1 := by
    change (-star α / α - 1) * (α / normSum (x + y)) = -1
    have hne : α + star α ≠ 0 := hα ▸ normSum_ne ha
    rw [← hα]
    field_simp
    ring
  have hm : phaseMatrix (projector (lineOfVector (x + y))) a *ᵥ x = -y := by
    rw [phaseMatrix, add_mulVec, one_mulVec, smul_mulVec, projector_line ha,
      projector_mulVec, smul_smul, hc, neg_one_smul]
    abel
  refine ⟨a, ?_⟩
  have hh : ∀ (U : Mat n) (hU : Uᴴ * U = 1), unitAct U hU (lineOfVector x) =
      lineOfVector (U *ᵥ x) := by
    intro U hU
    rw [line_mk hx, unitAct_mk, line_mk
      (fun h => hx (mulVec_unitary_injective hU (h.trans (mulVec_zero U).symm)))]
  rw [hh, hm, ← neg_one_smul ℂ y, line_smul hy (neg_ne_zero.mpr one_ne_zero)]

private theorem move_nearby {n : ℕ} (S : Finset (ProjectiveSpace n)) {x : Vectors n}
    (hx : x ≠ 0) (hS : lineOfVector x ∉ S) :
    ∀ᶠ v in 𝓝 x, ∃ e : SymplecticEquiv n, e.equiv (lineOfVector x) = lineOfVector v ∧
      ∀ p ∈ S, e.equiv p = p := by
  let a := fun v => x + equalize x v
  have ha : a x = (2 : ℂ) • x := by
    rw [show a x = x + equalize x x from rfl, equalize_self hx, two_smul]
  have haz : a x ≠ 0 := ha ▸ smul_ne_zero (by norm_num) hx
  have hac : ContinuousAt a x := continuousAt_const.add (equalize_continuous hx)
  have hPa : ContinuousAt (fun v => projector (lineOfVector (a v))) x :=
    (projector_smooth.continuousOn.continuousAt (isOpen_ne.mem_nhds haz)).comp hac
  have hmoves :
      ∀ᶠ v in 𝓝 x, ∀ p ∈ S,
        level (projector (lineOfVector (a v))) (projector (lineOfVector x)) ≠
        level (projector (lineOfVector (a v))) (projector p) := by
    apply (eventually_all_finset S).2
    intro p hp
    have hcont (q : ProjectiveSpace n) : ContinuousAt
        (fun v => level (projector (lineOfVector (a v))) (projector q)) x := by
      simp only [level, trace_mul_comm _ (projector q)]
      exact ((level_smooth (projector q)).continuous.continuousAt).comp hPa
    refine ((hcont _).ne_iff_eventually_ne (hcont _)).mp ?_
    rw [ha, line_smul hx (by norm_num : (2 : ℂ) ≠ 0)]
    exact level_self_ne (fun h => hS (h.symm ▸ hp))
  filter_upwards [isOpen_ne.mem_nhds hx, hac.eventually_ne haz, hmoves]
    with v hv hav hsep
  have hev : equalize x v ≠ 0 := by
    intro h
    exact normSum_ne hx (by rw [← equalize_norm hx hv, h]; simp [normSum])
  obtain ⟨b, hb⟩ := phase_moves hx hev (equalize_norm hx hv) hav
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective b
  let R := projector (lineOfVector (a v))
  let q := level R (projector (lineOfVector x))
  let f : ℝ → ℝ := fun t => θ * ∏ p ∈ S, (t - level R (projector p)) /
    (q - level R (projector p))
  have hf : ContDiff ℝ ∞ f := by
    exact contDiff_const.mul (contDiff_prod fun p _ =>
      (contDiff_id.sub contDiff_const).div_const _)
  have hfq : f q = θ := by
    unfold f
    rw [Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    · intro p hp
      exact div_self (sub_ne_zero.mpr (hsep p hp))
  have hfp (p : ProjectiveSpace n) (hp : p ∈ S) : f (level R (projector p)) = 0 := by
    unfold f
    rw [Finset.prod_eq_zero hp (by simp), mul_zero]
  refine ⟨twist R (projector_idem _) (projector_star _) f hf, ?_, ?_⟩
  · change unitAct (phaseMatrix R (Circle.exp (f q)))
      (phaseMatrix_unitary R (projector_idem _) (projector_star _) _) (lineOfVector x) =
        lineOfVector v
    exact (congrArg (fun c => unitAct (phaseMatrix R c)
      (phaseMatrix_unitary R (projector_idem _) (projector_star _) c) (lineOfVector x))
      (congrArg Circle.exp hfq |>.trans hθ)).trans (hb.trans (equalize_line hx hv))
  · intro p hp
    change twistLine R (projector_idem _) (projector_star _) f p = p
    have hz : Circle.exp (f (level R (projector p))) = 1 := by
      rw [hfp p hp, Circle.exp_zero]
    have he : p = unitAct (phaseMatrix R 1)
        (phaseMatrix_unitary R (projector_idem _) (projector_star _) 1) p := by
      exact ((unitAct_congr (phaseMatrix_one R) p).trans (unitAct_one p)).symm
    exact (congrArg (fun c => unitAct (phaseMatrix R c)
      (phaseMatrix_unitary R (projector_idem _) (projector_star _) c) p) hz).trans he.symm

private theorem mem_line_submodule {n : ℕ} {v : Vectors n} (hv : v ≠ 0)
    (p : ProjectiveSpace n) : v ∈ p.submodule ↔ lineOfVector v = p := by
  rw [p.submodule_eq, Submodule.mem_span_singleton, line_mk hv]
  rw [← (Projectivization.mk_eq_mk_iff' ℂ v p.rep hv p.rep_nonzero), p.mk_rep]

private theorem move_point {n : ℕ} (S : Finset (ProjectiveSpace n))
    (x y : ProjectiveSpace n) (hx : x ∉ S) (hy : y ∉ S) :
    ∃ e : SymplecticEquiv n, e.equiv x = y ∧ ∀ p ∈ S, e.equiv p = p := by
  classical
  let v : ℂ → Vectors n := fun t => x.rep + t • (y.rep - x.rep)
  have hvc : Continuous v := by unfold v; fun_prop
  have hv0 : v 0 = x.rep := by simp [v]
  have hv1 : v 1 = y.rep := by simp [v]
  let T : Finset (Submodule ℂ (Vectors n)) := insert ⊥ (S.image Projectivization.submodule)
  let B : Set ℂ := ⋃ L ∈ (↑T : Set (Submodule ℂ (Vectors n))), {t | v t ∈ L}
  have h0 (L : Submodule ℂ (Vectors n)) (hL : L ∈ T) : v 0 ∉ L := by
    rw [hv0]
    rcases Finset.mem_insert.1 hL with rfl | hL
    · exact fun h => x.rep_nonzero ((Submodule.mem_bot ℂ).mp h)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
      exact fun h => hx (((mem_line_submodule x.rep_nonzero p).mp h ▸ line_rep x) ▸ hp)
  have h1 (L : Submodule ℂ (Vectors n)) (hL : L ∈ T) : v 1 ∉ L := by
    rw [hv1]
    rcases Finset.mem_insert.1 hL with rfl | hL
    · exact fun h => y.rep_nonzero ((Submodule.mem_bot ℂ).mp h)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
      have hne : lineOfVector y.rep ≠ p := by simpa only [line_rep] using (ne_of_mem_of_not_mem hp hy).symm
      exact fun h => hne ((mem_line_submodule y.rep_nonzero p).mp h)
  have hfinite : B.Finite := by
    refine T.finite_toSet.biUnion fun L hL => Set.Subsingleton.finite ?_
    intro t ht u hu
    by_contra hne
    have he : v t - v u = (t - u) • (y.rep - x.rep) := by
      dsimp [v]
      rw [sub_smul]
      abel
    have hm : y.rep - x.rep ∈ L := by
      have h := L.smul_mem (t - u)⁻¹ (he ▸ L.sub_mem ht hu)
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h
    apply h0 L hL
    rw [hv0]
    have hh := L.sub_mem ht (L.smul_mem t hm)
    change x.rep + t • (y.rep - x.rep) - t • (y.rep - x.rep) ∈ L at hh
    rwa [add_sub_cancel_right] at hh
  have hnz {t : ℂ} (ht : t ∈ Bᶜ) : v t ≠ 0 := by
    intro h
    exact ht (mem_iUnion₂.mpr ⟨⊥, Finset.mem_insert_self _ _, (Submodule.mem_bot ℂ).mpr h⟩)
  have havoid {t : ℂ} (ht : t ∈ Bᶜ) : lineOfVector (v t) ∉ S := by
    intro h
    exact ht (mem_iUnion₂.mpr ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h),
      (mem_line_submodule (hnz ht) _).mpr rfl⟩)
  let A : ℂ → Prop := fun t =>
    ∃ e : SymplecticEquiv n, e.equiv x = lineOfVector (v t) ∧ ∀ p ∈ S, e.equiv p = p
  have hlocal (t : ℂ) (ht : t ∈ Bᶜ) : ∀ᶠ u in 𝓝 t, A u ↔ A t := by
    have h := hvc.continuousAt.eventually (move_nearby S (hnz ht) (havoid ht))
    filter_upwards [h] with u hu
    obtain ⟨e, he, hfix⟩ := hu
    constructor
    · rintro ⟨f, hf, hff⟩
      refine ⟨f.trans e.symm, ?_, ?_⟩
      · change e.equiv.symm (f.equiv x) = lineOfVector (v t)
        rw [hf, ← he, Equiv.symm_apply_apply]
      · intro p hp
        change e.equiv.symm (f.equiv p) = p
        rw [hff p hp]
        exact e.equiv.symm_apply_eq.mpr (hfix p hp).symm
    · rintro ⟨f, hf, hff⟩
      refine ⟨f.trans e, ?_, ?_⟩
      · exact (congrArg e.equiv hf).trans he
      · intro p hp
        exact (congrArg e.equiv (hff p hp)).trans (hfix p hp)
  have hcl : IsClopen {t : (↑(Bᶜ : Set ℂ) : Type) | A t} := by
    have E (t : (↑(Bᶜ : Set ℂ) : Type)) : ∀ᶠ u : (↑(Bᶜ : Set ℂ) : Type) in 𝓝 t, A u ↔ A t :=
      continuous_subtype_val.continuousAt.eventually (hlocal t t.property)
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
    · intro t ht
      exact (E t).mono fun u hu hA => ht (hu.mp hA)
    · intro t ht
      exact (E t).mono fun u hu => hu.mpr ht
  have h0' : (0 : ℂ) ∈ Bᶜ := fun h => by
    obtain ⟨L, hL, h⟩ := mem_iUnion₂.mp h
    exact h0 L hL h
  have h1' : (1 : ℂ) ∈ Bᶜ := fun h => by
    obtain ⟨L, hL, h⟩ := mem_iUnion₂.mp h
    exact h1 L hL h
  have hconn := (hfinite.countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  letI : PreconnectedSpace (Bᶜ : Set ℂ) := isPreconnected_iff_preconnectedSpace.mp hconn
  have hA0 : A 0 := ⟨SymplecticEquiv.refl n, by simp [SymplecticEquiv.refl, hv0, line_rep],
    fun _ _ => rfl⟩
  obtain hempty | huniv := isClopen_iff.mp hcl
  · have hmem : (⟨0, h0'⟩ : (↑(Bᶜ : Set ℂ) : Type)) ∈ {t : (↑(Bᶜ : Set ℂ) : Type) | A t} := hA0
    rw [hempty] at hmem
    contradiction
  · have hmem : (⟨1, h1'⟩ : (↑(Bᶜ : Set ℂ) : Type)) ∈ {t : (↑(Bᶜ : Set ℂ) : Type) | A t} := huniv ▸ mem_univ _
    have hA1 : A 1 := hmem
    simpa only [A, hv1, line_rep] using hA1

private def diagonalCoe {n : ℕ} (g : Torus n) : Fin (n + 1) → ℂ :=
  Fin.cases 1 (fun i => (g i : ℂ))

private def diagonalTorus {n : ℕ} (g : Torus n) : Mat n := diagonal (diagonalCoe g)

private theorem diagonal_unitary {n : ℕ} (g : Torus n) :
    (diagonalTorus g)ᴴ * diagonalTorus g = 1 := by
  unfold diagonalTorus
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [diagonalCoe]
  · change star (g j : ℂ) * (g j : ℂ) = 1
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private def std {n : ℕ} (g : Torus n) : ProjectiveSpace n → ProjectiveSpace n :=
  unitAct (diagonalTorus g) (diagonal_unitary g)

private theorem std_one {n : ℕ} (p : ProjectiveSpace n) : std 1 p = p := by
  have h : diagonalTorus (1 : Torus n) = 1 := by
    rw [diagonalTorus, ← diagonal_one]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact (unitAct_congr h p).trans (unitAct_one p)

private theorem std_mul {n : ℕ} (g h : Torus n) (p : ProjectiveSpace n) :
    std (g * h) p = std g (std h p) := by
  have hm : diagonalTorus (g * h) = diagonalTorus g * diagonalTorus h := by
    simp only [diagonalTorus, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Fin.cases (one_mul _).symm (fun _ => rfl) i
  exact (unitAct_congr hm p).trans (unitAct_mul _ _ _ _ p).symm

private theorem std_line {n : ℕ} (g : Torus n) (v : Vectors n) (hv : v ≠ 0) :
    std g (lineOfVector v) =
      lineOfVector (fun i => diagonalCoe g i * v i) := by
  have h : diagonalTorus g *ᵥ v ≠ 0 := fun h => hv (mulVec_unitary_injective (diagonal_unitary g)
    (h.trans (mulVec_zero _).symm))
  have hh : (diagonalTorus g) *ᵥ v = (fun i => diagonalCoe g i * v i) :=
    funext (mulVec_diagonal _ _)
  rw [line_mk hv, std, unitAct_mk, ← line_mk h, hh]

private theorem single_ne {n : ℕ} (i : Fin (n + 1)) :
    (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) ≠ 0 := fun h => by
  have hh := congrFun h i
  simp at hh

private theorem axis_injective {n : ℕ} : Function.Injective (axis (n := n)) := by
  intro i j h
  unfold axis at h
  rw [line_mk (single_ne i), line_mk (single_ne j), Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  by_contra hij
  have hh := congrFun ha i
  simp [Pi.single_eq_of_ne hij] at hh

private theorem std_axis {n : ℕ} (g : Torus n) (i : Fin (n + 1)) : std g (axis i) = axis i := by
  unfold axis
  rw [std_line g _ (single_ne i)]
  have hd : diagonalCoe g i ≠ 0 := Fin.cases one_ne_zero (fun j => Circle.coe_ne_zero (g j)) i
  convert line_smul (single_ne i) hd using 2
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem std_fixed {n : ℕ} (p : ProjectiveSpace n) :
    (∀ g : Torus n, std g p = p) ↔ p ∈ range (axis (n := n)) := by
  classical
  constructor
  · intro hp
    let v := p.rep
    have hv : v ≠ 0 := p.rep_nonzero
    have hvp : lineOfVector v = p := line_rep p
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    have hz : ∀ j, j ≠ i → v j = 0 := by
      intro j hji
      by_contra hj
      have he (g : Torus n) : diagonalCoe g i = diagonalCoe g j := by
        have h := hp g
        rw [← hvp, std, line_mk hv, unitAct_mk, Projectivization.mk_eq_mk_iff'] at h
        obtain ⟨c, hc⟩ := h
        simp only [diagonalTorus] at hc
        have hci := congrFun hc i
        have hcj := congrFun hc j
        simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at hci hcj
        exact (mul_right_cancel₀ hi hci).symm.trans (mul_right_cancel₀ hj hcj)
      have sep (a b : Fin (n + 1)) (ha : a ≠ b) (h : ∀ g : Torus n,
          diagonalCoe g a = diagonalCoe g b) : a = 0 := by
        refine Fin.cases (fun _ _ => rfl) (fun k => ?_) a ha h
        intro hab heq
        exfalso
        let g := Function.update (1 : Torus n) k (-(1 : Circle))
        have hg : diagonalCoe g k.succ = -1 := by simp [diagonalCoe, g]
        have hb : diagonalCoe g b = 1 := by
          refine Fin.cases (fun _ => rfl) (fun l => ?_) b hab
          intro hkl
          have hn : l ≠ k := fun h => hkl (congrArg Fin.succ h.symm)
          simp [diagonalCoe, g, Function.update_of_ne hn]
        have H := heq g
        rw [hg, hb] at H
        norm_num at H
      exact hji ((sep j i hji (fun g => (he g).symm)).trans (sep i j (Ne.symm hji) he).symm)
    refine ⟨i, ?_⟩
    have h : v = v i • Pi.single i (1 : ℂ) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [hz _ hji, Pi.single_eq_of_ne hji]
    calc
      axis i = lineOfVector (v i • Pi.single i 1) := (line_smul (single_ne i) hi).symm
      _ = lineOfVector v := congrArg lineOfVector h.symm
      _ = p := hvp
  · rintro ⟨i, rfl⟩ g
    exact std_axis g i

private theorem std_faithful {n : ℕ} (g h : Torus n) (he : ∀ p, std g p = std h p) : g = h := by
  let v : Vectors n := fun _ => 1
  have hv : v ≠ 0 := fun hz => one_ne_zero (congrFun hz (0 : Fin (n + 1)))
  have hh := he (Projectivization.mk ℂ v hv)
  simp only [std, unitAct_mk, Projectivization.mk_eq_mk_iff'] at hh
  obtain ⟨a, ha⟩ := hh
  have h0 := congrFun ha (0 : Fin (n + 1))
  simp only [Pi.smul_apply, smul_eq_mul, diagonalTorus, mulVec_diagonal, v,
    diagonalCoe, Fin.cases_zero, mul_one] at h0
  rw [h0, one_smul] at ha
  funext i
  apply Subtype.ext
  have hi := congrFun ha i.succ
  simp only [diagonalTorus, mulVec_diagonal, v, diagonalCoe, Fin.cases_succ, mul_one] at hi
  exact hi.symm

private theorem std_projector {n : ℕ} (g : Torus n) (p : ProjectiveSpace n) :
    projector (std g p) = conjugate (diagonalTorus g) (projector p) :=
  projector_covariant _ _ _

private theorem std_curve {n : ℕ} (g : Torus n) {c : ℝ → ProjectiveSpace n}
    (hc : DifferentiableAt ℝ (fun t => projector (c t)) 0) :
    DifferentiableAt ℝ (fun t => projector (std g (c t))) 0 := by
  simp only [std_projector]
  exact (conjugate_deriv _ hc.hasDerivAt).differentiableAt

private theorem std_preserves {n : ℕ} (g : Torus n) (p : ProjectiveSpace n)
    (c d : ℝ → ProjectiveSpace n)
    (hc : DifferentiableAt ℝ (fun t => projector (c t)) 0)
    (hd : DifferentiableAt ℝ (fun t => projector (d t)) 0) :
    fubiniStudy (projector (std g p))
      (projectorVelocity (fun t => std g (c t)))
      (projectorVelocity (fun t => std g (d t))) =
      fubiniStudy (projector p) (projectorVelocity c) (projectorVelocity d) := by
  simp only [std_projector, projectorVelocity]
  have h (a : ℝ → ProjectiveSpace n)
      (ha : DifferentiableAt ℝ (fun t => projector (a t)) 0) :
      deriv (fun t => conjugate (diagonalTorus g) (projector (a t))) 0 =
        conjugate (diagonalTorus g) (deriv (fun t => projector (a t)) 0) :=
    (conjugate_deriv (diagonalTorus g) ha.hasDerivAt).deriv
  rw [h c hc, h d hd]
  exact conjugate_form (diagonal_unitary g) _ _ _

private def lieDiagonal {n : ℕ} (ξ : LieAlgebra n) : Mat n :=
  diagonal (Fin.cases 0 fun i => (ξ i : ℂ))

private theorem lieDiagonal_star {n : ℕ} (ξ : LieAlgebra n) :
    (lieDiagonal ξ)ᴴ = lieDiagonal ξ := by
  rw [lieDiagonal, diagonal_conjTranspose]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem diagonal_exp_smooth {n : ℕ} :
    ContDiff ℝ ∞ (fun ξ : LieAlgebra n => diagonalTorus (torusExp ξ)) := by
  apply matrix_smooth
  intro i j
  by_cases h : i = j
  · subst j
    simp only [diagonalTorus, diagonal_apply_eq]
    refine Fin.cases ?_ (fun k => ?_) i
    · exact contDiff_const
    · exact circle_exp_smooth.comp (contDiff_apply ℝ ℝ k)
  · simp only [diagonalTorus, diagonal_apply_ne _ h]
    exact contDiff_const

private theorem diagonal_exp_zero {n : ℕ} (ξ : LieAlgebra n) :
    diagonalTorus (torusExp ((0 : ℝ) • ξ)) = 1 := by
  rw [diagonalTorus, ← diagonal_one]
  congr 1
  funext i
  refine Fin.cases rfl (fun k => ?_) i
  simp [diagonalCoe, torusExp]

private theorem diagonal_exp_deriv {n : ℕ} (ξ : LieAlgebra n) :
    HasDerivAt (fun t : ℝ => diagonalTorus (torusExp (t • ξ))) (Complex.I • lieDiagonal ξ) 0 := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  by_cases h : i = j
  · subst j
    simp only [diagonalTorus, diagonal_apply_eq, Matrix.smul_apply, lieDiagonal]
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [diagonalCoe] using (hasDerivAt_const (0 : ℝ) (1 : ℂ))
    · have h := circle_exp_deriv ((hasDerivAt_id (0 : ℝ)).mul_const (ξ k))
      simpa [diagonalCoe, torusExp, Pi.smul_apply, smul_eq_mul, mul_comm] using h
  · simp only [diagonalTorus, lieDiagonal, diagonal_apply_ne _ h, Matrix.smul_apply, smul_zero]
    exact hasDerivAt_const _ _

private theorem std_infinitesimal {n : ℕ} (ξ : LieAlgebra n) (p : ProjectiveSpace n) :
    HasDerivAt (fun t : ℝ => projector (std (torusExp (t • ξ)) p))
      (generator (lieDiagonal ξ) (projector p)) 0 := by
  simp only [std_projector, conjugate]
  have h := diagonal_exp_deriv ξ
  have hd := matrix_deriv_mul (matrix_deriv_mul h (hasDerivAt_const 0 (projector p)))
    (matrix_deriv_star h)
  have hs : (Complex.I • lieDiagonal ξ)ᴴ = -(Complex.I • lieDiagonal ξ) := by
    simp only [conjTranspose_smul, lieDiagonal_star, Complex.star_def, Complex.conj_I, neg_smul]
  refine hd.congr_deriv ?_
  rw [diagonal_exp_zero, conjTranspose_one, mul_one, mul_zero, add_zero, one_mul, hs]
  simp only [generator, mul_neg, Matrix.mul_smul, smul_mul_assoc, sub_eq_add_neg, smul_add, smul_neg]

private theorem diagonal_invariant {n : ℕ} (g : Torus n) (P : Mat n) (i : Fin (n + 1)) :
    conjugate (diagonalTorus g) P i i = P i i := by
  have hinv (a : Circle) : (a : ℂ) * star (a : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one]
  have h (j : Fin (n + 1)) : diagonalCoe g j * star (diagonalCoe g j) = 1 := by
    refine Fin.cases ?_ (fun k => hinv (g k)) j
    simp [diagonalCoe]
  simp only [conjugate, diagonalTorus, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  change diagonalCoe g i * P i i * star (diagonalCoe g i) = P i i
  linear_combination P i i * h i

private def moment {n : ℕ} (p : ProjectiveSpace n) (i : Fin n) : ℝ :=
  -(projector p i.succ i.succ).re / 2

private theorem moment_invariant {n : ℕ} (g : Torus n) (p : ProjectiveSpace n) :
    moment (std g p) = moment p := by
  funext i
  simp only [moment, std_projector, diagonal_invariant]

private theorem moment_pair {n : ℕ} (ξ : LieAlgebra n) (q : ProjectiveSpace n) :
    ∑ i, moment q i * ξ i = -level (lieDiagonal ξ) (projector q) / 2 := by
  simp only [level, lieDiagonal, trace, diag, diagonal_mul, Complex.re_sum, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add,
    Complex.re_ofReal_mul, moment, ← Finset.sum_neg_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem moment_deriv {n : ℕ} (ξ : LieAlgebra n) (c : ℝ → ProjectiveSpace n)
    (hc : DifferentiableAt ℝ (fun t => projector (c t)) 0) :
    deriv (fun t => ∑ i, moment (c t) i * ξ i) 0 =
      fubiniStudy (projector (c 0))
        (projectorVelocity (fun t : ℝ => std (torusExp (t • ξ)) (c 0))) (projectorVelocity c) := by
  simp only [moment_pair]
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (trace_deriv (matrix_deriv_mul (hasDerivAt_const 0 (lieDiagonal ξ)) hc.hasDerivAt))
  simp only [zero_mul, zero_add] at hh
  have h' : HasDerivAt (fun t => level (lieDiagonal ξ) (projector (c t)))
      (level (lieDiagonal ξ) (projectorVelocity c)) 0 := hh
  have hleft : deriv (fun t => -level (lieDiagonal ξ) (projector (c t)) / 2) 0 =
      -level (lieDiagonal ξ) (projectorVelocity c) / 2 := (h'.neg.div_const 2).deriv
  have hright : projectorVelocity (fun t : ℝ => std (torusExp (t • ξ)) (c 0)) =
      generator (lieDiagonal ξ) (projector (c 0)) := (std_infinitesimal ξ (c 0)).deriv
  rw [hleft, hright]
  exact (pairing_generator _ _ _ (projector_idem _) (projector_star _)
    (lieDiagonal_star ξ) (tangent_star hc.hasDerivAt) (tangent_idem hc.hasDerivAt)).symm

private theorem place_axes {n : ℕ} (z : Fin (n + 1) → ProjectiveSpace n)
    (hz : Function.Injective z) :
    ∃ e : SymplecticEquiv n, ∀ i, e.equiv (axis i) = z i := by
  classical
  have h (s : Finset (Fin (n + 1))) : ∃ e : SymplecticEquiv n,
      ∀ i ∈ s, e.equiv (axis i) = z i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨SymplecticEquiv.refl n, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨e, he⟩ := ih
      have hsource : e.equiv (axis i) ∉ s.image z := by
        rw [Finset.mem_image]
        rintro ⟨j, hj, hj'⟩
        exact hi (axis_injective (e.equiv.injective ((he j hj).trans hj')) ▸ hj)
      have htarget : z i ∉ s.image z := by
        rw [Finset.mem_image]
        rintro ⟨j, hj, hj'⟩
        exact hi (hz hj' ▸ hj)
      obtain ⟨f, hf, hfix⟩ := move_point (s.image z) _ _ hsource htarget
      refine ⟨e.trans f, ?_⟩
      intro j hj
      change f.equiv (e.equiv (axis j)) = z j
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hf
      · rw [he j hj]
        exact hfix _ (Finset.mem_image_of_mem z hj)
  obtain ⟨e, he⟩ := h Finset.univ
  exact ⟨e, fun i => he i (Finset.mem_univ i)⟩

private def transported {n : ℕ} (e : SymplecticEquiv n) :
    MulAction (Torus n) (ProjectiveSpace n) where
  smul g p := e.equiv (std g (e.equiv.symm p))
  one_smul p := by
    change e.equiv (std 1 (e.equiv.symm p)) = p
    rw [std_one, Equiv.apply_symm_apply]
  mul_smul g h p := by
    change e.equiv (std (g * h) (e.equiv.symm p)) =
      e.equiv (std g (e.equiv.symm (e.equiv (std h (e.equiv.symm p)))))
    rw [Equiv.symm_apply_apply, std_mul]

private theorem transported_faithful {n : ℕ} (e : SymplecticEquiv n) :
    letI := transported e
    FaithfulSMul (Torus n) (ProjectiveSpace n) := by
  letI := transported e
  constructor
  intro g h he
  apply std_faithful g h
  intro p
  have h' := he (e.equiv p)
  change e.equiv (std g (e.equiv.symm (e.equiv p))) =
    e.equiv (std h (e.equiv.symm (e.equiv p))) at h'
  rw [Equiv.symm_apply_apply] at h'
  exact e.equiv.injective h'

private theorem transported_fixed {n : ℕ} (e : SymplecticEquiv n)
    (z : Fin (n + 1) → ProjectiveSpace n) (he : ∀ i, e.equiv (axis i) = z i)
    (p : ProjectiveSpace n) :
    letI := transported e
    (∀ g : Torus n, g • p = p) ↔ p ∈ range z := by
  change (∀ g : Torus n, e.equiv (std g (e.equiv.symm p)) = p) ↔ p ∈ range z
  simp only [← Equiv.eq_symm_apply, std_fixed]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (he i).symm.trans ((congrArg e.equiv hi).trans (e.equiv.apply_symm_apply p))⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, e.equiv.eq_symm_apply.mpr ((he i).trans hi)⟩

private theorem transported_smooth {n : ℕ} (e : SymplecticEquiv n) :
    ContDiffOn ℝ ∞
      (fun t : LieAlgebra n × Vectors n =>
        projector (e.equiv (std (torusExp t.1) (e.equiv.symm (lineOfVector t.2)))))
      {t | t.2 ≠ 0} := by
  let F : LieAlgebra n × Mat n → Mat n := fun t =>
    e.forward (conjugate (diagonalTorus (torusExp t.1)) (e.backward t.2))
  let G : LieAlgebra n × Vectors n → LieAlgebra n × Mat n := fun t =>
    (t.1, projector (lineOfVector t.2))
  have hF : ContDiff ℝ ∞ F :=
    e.forward_smooth.comp (conjugate_smooth (diagonal_exp_smooth.comp contDiff_fst)
      (e.backward_smooth.comp contDiff_snd))
  have hP : ContDiffOn ℝ ∞
      (fun t : LieAlgebra n × Vectors n => projector (lineOfVector t.2)) {t | t.2 ≠ 0} :=
    projector_smooth.comp contDiff_snd.contDiffOn fun _ ht => ht
  have hG : ContDiffOn ℝ ∞ G {t | t.2 ≠ 0} := contDiff_fst.contDiffOn.prodMk hP
  refine (hF.fun_comp_contDiffOn hG).congr ?_
  intro t _
  simp only [F, G, e.forward_projector, std_projector, e.backward_projector]

private theorem transported_moment_smooth {n : ℕ} (e : SymplecticEquiv n) :
    ContDiffOn ℝ ∞ (fun v : Vectors n => moment (e.equiv.symm (lineOfVector v)))
      {v | v ≠ 0} := by
  refine contDiffOn_pi.2 fun i => ?_
  let F : Mat n → ℝ := fun P => -(e.backward P i.succ i.succ).re / 2
  have hF : ContDiff ℝ ∞ F :=
    (Complex.reCLM.contDiff.comp
      (matrix_entry_smooth e.backward_smooth i.succ i.succ)).neg.div_const 2
  refine (hF.fun_comp_contDiffOn (projector_smooth (n := n))).congr ?_
  intro v _
  simp only [F, moment, e.backward_projector]

private theorem transported_hamiltonian {n : ℕ} (e : SymplecticEquiv n) :
    letI := transported e
    IsHamiltonian (n := n) := by
  letI := transported e
  refine ⟨transported_smooth e, ?_, fun p => moment (e.equiv.symm p),
    transported_moment_smooth e, ?_, ?_⟩
  · intro g v hv u w
    let p := lineOfVector v
    let c (u : Vectors n) := fun t : ℝ => lineOfVector (v + t • u)
    let q := e.equiv.symm p
    let b (u : Vectors n) := fun t : ℝ => e.equiv.symm (c u t)
    have h0 (u : Vectors n) : c u 0 = p := by simp [c, p]
    have hb (u : Vectors n) : b u 0 = q := congrArg e.equiv.symm (h0 u)
    have hd (u : Vectors n) : DifferentiableAt ℝ (fun t => projector (c u t)) 0 :=
      projector_curve hv u
    have hdb (u : Vectors n) : DifferentiableAt ℝ (fun t => projector (b u t)) 0 :=
      curve_backward e (hd u)
    exact (e.preserves (std g q) (fun t => std g (b u t)) (fun t => std g (b w t))
      (congrArg (std g) (hb u)) (congrArg (std g) (hb w))
      (std_curve g (hdb u)) (std_curve g (hdb w))).trans
      ((std_preserves g q (b u) (b w) (hdb u) (hdb w)).trans
        (e.symm.preserves p (c u) (c w) (h0 u) (h0 w) (hd u) (hd w)))
  · intro g p
    change moment (e.equiv.symm (e.equiv (std g (e.equiv.symm p)))) =
      moment (e.equiv.symm p)
    rw [Equiv.symm_apply_apply, moment_invariant]
  · intro v hv ξ w
    let p := lineOfVector v
    let q := e.equiv.symm p
    let b := fun t : ℝ => e.equiv.symm (lineOfVector (v + t • w))
    let a := fun t : ℝ => std (torusExp (t • ξ)) q
    have hb : b 0 = q := by simp [b, q, p]
    have ha : a 0 = q := by
      have hzero : torusExp ((0 : ℝ) • ξ) = 1 := by
        funext i
        simp [torusExp]
      simp only [a, hzero, std_one]
    have hdb : DifferentiableAt ℝ (fun t => projector (b t)) 0 :=
      curve_backward e (projector_curve hv w)
    have hda : DifferentiableAt ℝ (fun t => projector (a t)) 0 :=
      (std_infinitesimal ξ q).differentiableAt
    change deriv (fun t => ∑ i, moment (b t) i * ξ i) 0 =
      fubiniStudy (projector p)
        (projectorVelocity (fun t => e.equiv (a t)))
        (projectorVelocity (fun t => lineOfVector (v + t • w)))
    have he := e.preserves q a b ha hb hda hdb
    have hm := moment_deriv ξ b hdb
    rw [hb] at hm
    exact hm.trans (by simpa only [q, b, Equiv.apply_symm_apply] using he.symm)

end OMA.ToricProof

open OMA.ToricProof in
theorem OMA.solution : type_of% @OMA.S_mo_242791.main := by
  intro n z hz
  obtain ⟨e, he⟩ := place_axes z hz
  exact ⟨transported e, transported_faithful e, transported_hamiltonian e,
    transported_fixed e z he⟩
