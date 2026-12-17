import OMAStatements.S_mo_423060

open OMA.S_mo_423060 Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise Topology ContDiff

namespace OMA.P_mo_423060

noncomputable section

local instance : LieRing CMat := LieRing.ofAssociativeRing
local instance : LieRing U := LieRing.ofAssociativeRing

private def fMat : CMat := !![0, 0; 1, 0]
private abbrev e : U := gen eMat
private abbrev h : U := gen hMat
private abbrev f₀ : U := gen fMat

private def comm {A : Type*} [Ring A] (a b : A) : A := a * b - b * a

private lemma comm_add {A : Type*} [Ring A] (a b c : A) :
    comm a (b + c) = comm a b + comm a c := by
  unfold comm
  noncomm_ring

private lemma comm_mul {A : Type*} [Ring A] (a b c : A) :
    comm a (b * c) = comm a b * c + b * comm a c := by
  unfold comm
  noncomm_ring

private lemma comm_rev {A : Type*} [Ring A] (a b : A) : comm a b = -comm b a := by
  unfold comm
  noncomm_ring

private lemma gen_comm (x y : CMat) : comm (gen x) (gen y) = gen (comm x y) :=
  (gen.map_lie x y).symm

private lemma comm_he : comm h e = e + e := by
  rw [gen_comm, ← map_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, hMat, eMat]

private lemma comm_hf : comm h f₀ = -(f₀ + f₀) := by
  rw [gen_comm, ← map_add, ← map_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, hMat, fMat]

private lemma comm_ef : comm e f₀ = h := by
  rw [gen_comm]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, hMat, eMat, fMat]

private def quadratic : U := h * h + (e * f₀ + e * f₀) + (f₀ * e + f₀ * e)

private lemma casimir_quadratic : casimir = (-1 / 4 : ℂ) • quadratic := by
  have ht : (tMat : CMat) = eMat - fMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tMat, eMat, fMat]
  have hfe : f₀ * e = e * f₀ - h := by
    have hh := comm_ef
    unfold comm at hh
    exact eq_sub_of_add_eq (by simpa [add_comm] using (sub_eq_iff_eq_add.mp hh).symm)
  unfold casimir quadratic
  rw [ht, map_sub, mul_sub, hfe]
  simp only [smul_add, smul_sub]
  module

private lemma comm_quadratic_left : ∀ x : CMat, Commute (gen x) quadratic := by
  have self (a : U) : comm a a = 0 := sub_self _
  have he : Commute e quadratic := by
    apply sub_eq_zero.mp
    change comm e quadratic = 0
    have h' : comm e h = -(e + e) := by rw [comm_rev e h, comm_he]
    unfold quadratic
    simp only [comm_add, comm_mul, self, h', comm_ef]
    noncomm_ring
  have hf : Commute f₀ quadratic := by
    apply sub_eq_zero.mp
    change comm f₀ quadratic = 0
    have h' : comm f₀ h = f₀ + f₀ := by rw [comm_rev f₀ h, comm_hf, neg_neg]
    have he' : comm f₀ e = -h := by rw [comm_rev f₀ e, comm_ef]
    unfold quadratic
    simp only [comm_add, comm_mul, self, h', he']
    noncomm_ring
  have hh : Commute h quadratic := by
    apply sub_eq_zero.mp
    change comm h quadratic = 0
    unfold quadratic
    simp only [comm_add, comm_mul, self, comm_he, comm_hf]
    noncomm_ring
  have hi (x : CMat) : Commute (gen (1 : CMat)) (gen x) := by
    apply sub_eq_zero.mp
    change comm (gen (1 : CMat)) (gen x) = 0
    rw [gen_comm]
    simp [comm]
  have hq : Commute (gen (1 : CMat)) quadratic := by
    unfold quadratic
    exact (((hi hMat).mul_right (hi hMat)).add_right
      (((hi eMat).mul_right (hi fMat)).add_right ((hi eMat).mul_right (hi fMat)))).add_right
      (((hi fMat).mul_right (hi eMat)).add_right ((hi fMat).mul_right (hi eMat)))
  intro x
  have hx : x = x 0 1 • eMat + x 1 0 • fMat +
      ((x 0 0 - x 1 1) / 2) • hMat + ((x 0 0 + x 1 1) / 2) • (1 : CMat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eMat, fMat, hMat, smul_eq_mul] <;> ring
  rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  exact (((he.smul_left _).add_left (hf.smul_left _)).add_left (hh.smul_left _)).add_left
    (hq.smul_left _)

private lemma central : ∀ a : U, Commute casimir a := by
  rw [casimir_quadratic]
  intro a
  suffices Commute quadratic a from this.smul_left _
  let q := UniversalEnvelopingAlgebra.mkAlgHom ℂ CMat
  obtain ⟨b, rfl⟩ := (RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ CMat)) a
  change Commute quadratic (q b)
  induction b using TensorAlgebra.induction with
  | algebraMap r =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes r quadratic).symm
  | ι x => exact (comm_quadratic_left x).symm
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

private lemma groupOpen : IsOpen groupDomain :=
  isOpen_lt continuous_const continuous_id.matrix_det

private lemma planeOpen : IsOpen planeDomain :=
  isOpen_lt continuous_const continuous_snd

private lemma lower_ne {g : Mat} (hg : g ∈ groupDomain) {z : ℂ} (hz : 0 < z.im) :
    lower g z ≠ 0 := by
  let G : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero g (ne_of_gt hg)
  exact UpperHalfPlane.denom_ne_zero_of_im G (ne_of_gt hz)

private lemma mobius_im_pos {g : Mat} (hg : g ∈ groupDomain) {z : ℂ} (hz : 0 < z.im) :
    0 < (mobius g z).im := by
  let G : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero g (ne_of_gt hg)
  change 0 < (UpperHalfPlane.num G z / UpperHalfPlane.denom G z).im
  rw [UpperHalfPlane.moebius_im]
  exact div_pos (mul_pos hg hz) (Complex.normSq_pos.mpr (lower_ne hg hz))

private lemma lower_mul {g j : Mat} {z : ℂ} (hj : lower j z ≠ 0) :
    lower (g * j) z = lower g (mobius j z) * lower j z := by
  simp only [mobius, lower, upper, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add,
    Complex.ofReal_mul] at hj ⊢
  field_simp [hj]
  ring

private lemma upper_mul {g j : Mat} {z : ℂ} (hj : lower j z ≠ 0) :
    upper (g * j) z = upper g (mobius j z) * lower j z := by
  simp only [mobius, lower, upper, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add,
    Complex.ofReal_mul] at hj ⊢
  field_simp [hj]
  ring

private lemma mobius_mul {g j : Mat} {z : ℂ} (hj : lower j z ≠ 0) :
    mobius (g * j) z = mobius g (mobius j z) := by
  unfold mobius at ⊢
  rw [upper_mul hj, lower_mul hj, mul_div_mul_right _ _ hj]
  rfl

private lemma phase_mul (z w : ℂ) : phase (z * w) = phase z * phase w := by
  simp only [phase, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

private lemma phase_norm {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  simp [phase, Complex.norm_real, hz]

private lemma phase_nonzero {z : ℂ} (hz : z ≠ 0) : phase z ≠ 0 :=
  div_ne_zero hz (by exact_mod_cast norm_ne_zero_iff.mpr hz)

private lemma section_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : sectionMat x y ∈ groupDomain := by
  simpa [groupDomain, sectionMat, Matrix.det_fin_two] using hy

private lemma lower_section (x y : ℝ) : lower (sectionMat x y) Complex.I = 1 := by
  simp [sectionMat, lower]

private lemma mobius_section (x y : ℝ) :
    mobius (sectionMat x y) Complex.I = (x : ℂ) + (y : ℂ) * Complex.I := by
  rw [mobius, lower_section, div_one]
  simp [upper, sectionMat, add_comm]

private lemma lift_section (k : ℕ) (f : (ℝ × ℝ) → ℂ) (x y : ℝ) :
    lift k f (sectionMat x y) = f (x, y) := by
  simp [lift, phase, lower_section, mobius_section, pair, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

private lemma lift_norm (k : ℕ) (f : (ℝ × ℝ) → ℂ) {g : Mat} (hg : g ∈ groupDomain) :
    ‖lift k f g‖ = ‖f (pair (mobius g Complex.I))‖ := by
  rw [lift, norm_mul, norm_pow, norm_inv, phase_norm (lower_ne hg (by simp)), inv_one,
    one_pow, one_mul]

private lemma lower_scale (g : Mat) (z : ℂ) (r : ℝ) :
    lower (r • g) z = (r : ℂ) * lower g z := by
  simp [lower, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma upper_scale (g : Mat) (z : ℂ) (r : ℝ) :
    upper (r • g) z = (r : ℂ) * upper g z := by
  simp [upper, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma lift_scale (k : ℕ) (f : (ℝ × ℝ) → ℂ) (g : Mat) {r : ℝ} (hr : 0 < r) :
    lift k f (r • g) = lift k f g := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hphase : phase (r : ℂ) = 1 := by
    simp [phase, Complex.norm_real, Real.norm_of_nonneg hr.le, hrC]
  simp only [lift, mobius, lower_scale, upper_scale, phase_mul, hphase, one_mul,
    mul_div_mul_left _ _ hrC]

private lemma lower_rotation (θ : ℝ) :
    lower (rotation θ) Complex.I = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp [lower, OMA.S_mo_423060.rotation, add_comm, Complex.ofReal_sin, Complex.ofReal_cos]

private lemma mobius_rotation (θ : ℝ) : mobius (rotation θ) Complex.I = Complex.I := by
  apply (div_eq_iff (by rw [lower_rotation]; exact Complex.exp_ne_zero _)).mpr
  change (Real.cos θ : ℂ) * Complex.I + (Real.sin θ : ℂ) =
    Complex.I * (((-Real.sin θ : ℝ) : ℂ) * Complex.I + (Real.cos θ : ℂ))
  push_cast
  linear_combination Complex.sin (θ : ℂ) * Complex.I_mul_I

private lemma lift_rotation (k : ℕ) (f : (ℝ × ℝ) → ℂ) (g : Mat) (θ : ℝ) :
    lift k f (g * rotation θ) =
      Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) * lift k f g := by
  have hr : lower (rotation θ) Complex.I ≠ 0 := by
    rw [lower_rotation]
    exact Complex.exp_ne_zero _
  have hp : phase (lower (rotation θ) Complex.I) = lower (rotation θ) Complex.I := by
    have hn : ‖lower (rotation θ) Complex.I‖ = 1 := by
      rw [lower_rotation, Complex.norm_exp]
      simp [Complex.mul_re]
    simp [phase, hn]
  rw [lift, lift, lower_mul hr, mobius_mul hr, mobius_rotation, phase_mul, hp, lower_rotation,
    _root_.mul_inv, mul_pow, ← Complex.exp_neg, neg_neg, ← Complex.exp_nat_mul]
  ring_nf

private lemma lift_invariant (k : ℕ) (f : (ℝ × ℝ) → ℂ) :
    weightLaw k f ↔ ∀ γ : Mat, integerModular γ → ∀ g : Mat, g ∈ groupDomain →
      lift k f (γ * g) = lift k f g := by
  constructor
  · intro hf γ hγ g hg
    have hz := mobius_im_pos hg (z := Complex.I) (by simp)
    have hj := lower_ne hg (z := Complex.I) (by simp)
    have hγp : γ ∈ groupDomain := by simp [groupDomain, hγ.1]
    have hp := phase_nonzero (lower_ne hγp hz)
    rw [lift, lift, lower_mul hj, mobius_mul hj, phase_mul, hf γ hγ _ hz,
      _root_.mul_inv, mul_pow]
    calc
      _ = (phase (lower γ (mobius g Complex.I)) *
          (phase (lower γ (mobius g Complex.I)))⁻¹)^k *
          ((phase (lower g Complex.I))⁻¹ ^ k * f (pair (mobius g Complex.I))) := by
        rw [mul_pow]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hp, one_pow, one_mul]
  · intro hf γ hγ z hz
    have hg := section_pos z.re hz
    have hv := hf γ hγ _ hg
    have hγp : γ ∈ groupDomain := by simp [groupDomain, hγ.1]
    have hp := phase_nonzero (lower_ne hγp hz)
    have hsection : mobius (sectionMat z.re z.im) Complex.I = z := by
      rw [mobius_section, Complex.re_add_im]
    rw [lift, lower_mul (by simp [lower_section]), mobius_mul (by simp [lower_section]),
      lower_section, mul_one, hsection, lift_section] at hv
    have hv' := congrArg (fun w : ℂ => phase (lower γ z)^k * w) hv
    simpa [← mul_assoc, ← mul_pow, hp, pair] using hv'

private lemma lift_smooth {n : WithTop ℕ∞} {k : ℕ} {f : (ℝ × ℝ) → ℂ}
    (hf : ContDiffOn ℝ n f planeDomain) : ContDiffOn ℝ n (lift k f) groupDomain := by
  intro g hg
  have hj := lower_ne hg (z := Complex.I) (by simp)
  have hm := mobius_im_pos hg (z := Complex.I) (by simp)
  have hc (i j : Fin 2) : ContDiffAt ℝ n (fun g : Mat => (g i j : ℂ)) g :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp g (contDiff_apply_apply ℝ ℝ i j).contDiffAt
  have hl : ContDiffAt ℝ n (fun g : Mat => lower g Complex.I) g :=
    ((hc 1 0).mul contDiffAt_const).add (hc 1 1)
  have hu : ContDiffAt ℝ n (fun g : Mat => upper g Complex.I) g :=
    ((hc 0 0).mul contDiffAt_const).add (hc 0 1)
  have hz : ContDiffAt ℝ n (fun g : Mat => mobius g Complex.I) g := by
    simpa only [mobius, div_eq_mul_inv, Pi.mul_apply] using hu.mul (hl.fun_inv hj)
  have hpair : ContDiffAt ℝ n (fun g : Mat => pair (mobius g Complex.I)) g :=
    (Complex.reCLM.contDiff.contDiffAt.comp g hz).prodMk
      (Complex.imCLM.contDiff.contDiffAt.comp g hz)
  have hn : ContDiffAt ℝ n (fun g : Mat => (‖lower g Complex.I‖ : ℂ)) g :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp g (hl.norm ℂ hj)
  apply ContDiffAt.contDiffWithinAt
  have hm' : pair (mobius g Complex.I) ∈ planeDomain := hm
  have hf' := (hf _ hm').contDiffAt (planeOpen.mem_nhds hm')
  have hp : ContDiffAt ℝ n (fun g : Mat => phase (lower g Complex.I)) g :=
    by
      have hn' : (‖lower g Complex.I‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hj
      simpa only [phase, div_eq_mul_inv, Pi.mul_apply] using hl.mul (hn.fun_inv hn')
  exact ((hp.fun_inv (phase_nonzero hj)).pow k).mul (hf'.comp g hpair)

private lemma diffAt_of_cd {F : Mat → ℂ} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n F groupDomain) {g : Mat} (hg : g ∈ groupDomain) (hn : 1 ≤ n) :
    DifferentiableAt ℝ F g :=
  ((hF g hg).contDiffAt (groupOpen.mem_nhds hg)).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))

private lemma rightDiff_smooth {F : Mat → ℂ}
    (hF : ContDiffOn ℝ 2 F groupDomain) (X : Mat) :
    ContDiffOn ℝ 1 (rightDiff X F) groupDomain := by
  unfold rightDiff
  exact (hF.fderiv_of_isOpen groupOpen (by norm_num)).clm_apply
    (by
      apply ContDiff.contDiffOn
      have hm (i j : Fin 2) : ContDiff ℝ 1 (fun g : Mat => (g * X) i j) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((contDiff_apply_apply ℝ ℝ i (0 : Fin 2)).mul contDiff_const).add
          ((contDiff_apply_apply ℝ ℝ i (1 : Fin 2)).mul contDiff_const)
      exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hm i j)

private lemma deriv_curve {F : Mat → ℂ} {g V : Mat} {p : ℝ → Mat} {t : ℝ}
    (hF : DifferentiableAt ℝ F g) (hp : HasDerivAt p V t) (he : p t = g) :
    deriv (fun s => F (p s)) t = fderiv ℝ F g V := by
  subst g
  exact (hF.hasFDerivAt.comp_hasDerivAt t hp).deriv

private lemma affineCurve (g V : Mat) :
    HasDerivAt (fun t : ℝ => g + t • V) V 0 := by
  have hD := ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add g
  simpa only [one_smul, zero_add] using! hD

private lemma rightDiff_affine {F : Mat → ℂ} {g : Mat} (hF : DifferentiableAt ℝ F g)
    (X : Mat) :
    rightDiff X F g = deriv (fun t : ℝ => F (g + t • (g * X))) 0 :=
  (deriv_curve hF (affineCurve g (g * X)) (by simp)).symm

private lemma scale_mem {g : Mat} (hg : g ∈ groupDomain) {r : ℝ} (hr : 0 < r) :
    r • g ∈ groupDomain := by
  change 0 < Matrix.det (r • g)
  rw [Matrix.det_smul, Fintype.card_fin]
  exact mul_pos (pow_pos hr _) hg

private def scaleInv (F : Mat → ℂ) : Prop :=
  ∀ g : Mat, g ∈ groupDomain → ∀ r : ℝ, 0 < r → F (r • g) = F g

private lemma local_path {p : ℝ → Mat} {u : ℝ} (hp : ContinuousAt p u)
    (hu : p u ∈ groupDomain) : ∀ᶠ t in 𝓝 u, p t ∈ groupDomain :=
  hp (groupOpen.mem_nhds hu)

private lemma rightDiff_scale {F : Mat → ℂ} (hF : DifferentiableOn ℝ F groupDomain)
    (hi : scaleInv F) (X : Mat) : scaleInv (rightDiff X F) := by
  intro g hg r hr
  rw [rightDiff_affine ((hF _ (scale_mem hg hr)).differentiableAt
      (groupOpen.mem_nhds (scale_mem hg hr))),
    rightDiff_affine ((hF _ hg).differentiableAt (groupOpen.mem_nhds hg))]
  apply Filter.EventuallyEq.deriv_eq
  have hp := local_path (affineCurve g (g * X)).continuousAt (by simpa using hg)
  filter_upwards [hp] with t ht
  simpa [smul_add, smul_mul_assoc, smul_comm r t] using hi (g + t • (g * X)) ht r hr

private def tangentX : Mat := !![0, 1; 0, 0]
private def tangentY : Mat := !![1, 0; 0, 0]

private lemma deriv_secX (x y : ℝ) :
    HasDerivAt (fun u : ℝ => sectionMat u y) tangentX x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [sectionMat, tangentX, hasDerivAt_const, hasDerivAt_id']

private lemma deriv_secY (x y : ℝ) :
    HasDerivAt (fun v : ℝ => sectionMat x v) tangentY y := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [sectionMat, tangentY, hasDerivAt_const, hasDerivAt_id']

private lemma sec_mul_e (x y : ℝ) : sectionMat x y * eMat = y • tangentX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sectionMat, eMat, tangentX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sec_mul_h (x y : ℝ) :
    sectionMat x y * hMat = (2 * y) • tangentY - sectionMat x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sectionMat, hMat, tangentY, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma eval_e {F : Mat → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℝ F (sectionMat x y)) :
    rightDiff eMat F (sectionMat x y) =
      y • deriv (fun u => F (sectionMat u y)) x := by
  rw [deriv_curve hF (deriv_secX x y) rfl, rightDiff, sec_mul_e, map_smul]

private lemma eval_h {F : Mat → ℂ} (hi : scaleInv F) {x y : ℝ} (hy : 0 < y)
    (hF : DifferentiableAt ℝ F (sectionMat x y)) :
    rightDiff hMat F (sectionMat x y) =
      (2 * y) • deriv (fun v => F (sectionMat x v)) y := by
  let g := sectionMat x y
  have hs : HasDerivAt (fun r : ℝ => r • g) g 1 := by
    simpa only [one_smul, zero_add] using! (hasDerivAt_id' (1 : ℝ)).smul_const g
  have he : fderiv ℝ F g g = 0 := by
    rw [← deriv_curve hF hs (by simp [g])]
    have hp : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 0 < r := Ioi_mem_nhds zero_lt_one
    have he : (fun r : ℝ => F (r • g)) =ᶠ[𝓝 (1 : ℝ)] (fun _ => F g) := by
      filter_upwards [hp] with r hr
      exact hi g (section_pos x hy) r hr
    rw [he.deriv_eq, deriv_const]
  rw [deriv_curve hF (deriv_secY x y) rfl, rightDiff, sec_mul_h, map_sub, map_smul]
  simp only [g] at he
  rw [he, sub_zero]

private lemma rotation_deriv (g : Mat) :
    HasDerivAt (fun θ : ℝ => g * rotation θ) (g * tMat) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hs := Real.hasDerivAt_sin (0 : ℝ)
  have hc := Real.hasDerivAt_cos (0 : ℝ)
  fin_cases j
  · simpa [OMA.S_mo_423060.rotation, tMat, Matrix.mul_apply, Fin.sum_univ_two] using!
      (hc.const_mul (g i 0)).add (hs.neg.const_mul (g i 1))
  · simpa [OMA.S_mo_423060.rotation, tMat, Matrix.mul_apply, Fin.sum_univ_two] using!
      (hs.const_mul (g i 0)).add (hc.const_mul (g i 1))

private lemma rotation_zero : rotation 0 = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_423060.rotation]

private lemma eval_t {k : ℕ} {f : (ℝ × ℝ) → ℂ} {g : Mat}
    (hF : DifferentiableAt ℝ (lift k f) g) :
    rightDiff tMat (lift k f) g = ((k : ℂ) * Complex.I) * lift k f g := by
  rw [rightDiff, ← deriv_curve hF (rotation_deriv g) (by rw [rotation_zero, mul_one])]
  simp_rw [lift_rotation]
  have hc : HasDerivAt
      (fun θ : ℝ => (k : ℂ) * Complex.I * (θ : ℂ)) ((k : ℂ) * Complex.I) 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_mul
      ((k : ℂ) * Complex.I)
  simpa using (hc.cexp.mul_const (lift k f g)).deriv

private lemma casimir_section {k : ℕ} {f : (ℝ × ℝ) → ℂ}
    (hf : ContDiffOn ℝ 2 f planeDomain) (x y : ℝ) (hy : 0 < y) :
    casimirAction (lift k f) (sectionMat x y) = laplacian k f x y := by
  let F := lift k f
  have hF : ContDiffOn ℝ 2 F groupDomain := lift_smooth hf
  have hi : scaleInv F := fun g _ r hr => lift_scale k f g hr
  have hd : ∀ g ∈ groupDomain, DifferentiableAt ℝ F g := fun g hg => diffAt_of_cd hF hg (by norm_num)
  have hd₁ (X : Mat) : ∀ g ∈ groupDomain, DifferentiableAt ℝ (rightDiff X F) g :=
    fun g hg => diffAt_of_cd (rightDiff_smooth hF X) hg le_rfl
  have hp : ∀ᶠ v in 𝓝 y, 0 < v := Ioi_mem_nhds hy
  have he (u : ℝ) : rightDiff eMat F (sectionMat u y) = y • dx f u y := by
    rw [eval_e (hd _ (section_pos u hy))]
    simp only [F, lift_section, dx]
  have hh (v : ℝ) (hv : 0 < v) : rightDiff hMat F (sectionMat x v) = (2 * v) • dy f x v := by
    rw [eval_h hi hv (hd _ (section_pos x hv))]
    simp only [F, lift_section, dy]
  have ht (u : ℝ) :
      rightDiff tMat F (sectionMat u y) = ((k : ℂ) * Complex.I) * f (u, y) := by
    change rightDiff tMat (lift k f) _ = _
    rw [eval_t (hd _ (section_pos u hy)), lift_section]
  have hhy : (fun v => rightDiff hMat F (sectionMat x v)) =ᶠ[𝓝 y]
      (fun v => (2 * v) • dy f x v) := by
    filter_upwards [hp] with v hv using hh v hv
  have hslice : ContDiffOn ℝ 2 (fun v : ℝ => f (x, v)) (Set.Ioi 0) :=
    hf.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hv => hv)
  have hdy : DifferentiableAt ℝ (fun v => dy f x v) y := by
    unfold dy
    exact (((hslice.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)) y hy).contDiffAt
      (Ioi_mem_nhds hy)).differentiableAt_one
  have hr : HasDerivAt (fun v : ℝ => 2 * v) 2 y := hasDerivAt_const_mul 2
  have hh' :
      deriv (fun v => (2 * v) • dy f x v) y =
        (2 * y) • deriv (fun v => dy f x v) y + (2 : ℝ) • dy f x y :=
    (hr.smul hdy.hasDerivAt).deriv
  change casimirAction F (sectionMat x y) = _
  unfold casimirAction laplacian
  rw [eval_h (rightDiff_scale (hF.differentiableOn (by norm_num)) hi hMat)
      hy (hd₁ hMat _ (section_pos x hy)), hhy.deriv_eq, hh',
    eval_e (hd₁ eMat _ (section_pos x hy)), show
      (fun u => rightDiff eMat F (sectionMat u y)) = (fun u => y • dx f u y) from funext he,
    eval_e (hd₁ tMat _ (section_pos x hy)), show
      (fun u => rightDiff tMat F (sectionMat u y)) =
        (fun u => ((k : ℂ) * Complex.I) * f (u, y)) from funext ht,
    hh y hy]
  have hxe : deriv (fun u => y • dx f u y) x =
      y • deriv (fun u => dx f u y) x := by
    simp only [Complex.real_smul]
    exact deriv_const_mul_field _
  rw [hxe, deriv_const_mul_field]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_one, dx]
  ring

private def secondDiff (F : Mat → ℂ) (g : Mat) : Mat →ₗ[ℝ] Mat →ₗ[ℝ] ℂ where
  toFun X :=
    { toFun := fun Y =>
        (fderiv ℝ (fderiv ℝ F) g (g * X)) (g * Y) + fderiv ℝ F g (g * (X * Y))
      map_add' := by
        intro Y Z
        simp only [mul_add, map_add]
        abel
      map_smul' := by
        intro r Y
        simp only [mul_smul_comm, map_smul, smul_add, RingHom.id_apply] }
  map_add' := by
    intro X Y
    ext Z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, mul_add, map_add,
      _root_.add_apply]
    abel
  map_smul' := by
    intro r X
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_mul_assoc,
      mul_smul_comm, map_smul, RingHom.id_apply, _root_.smul_apply, smul_add]

private lemma deriv_eval_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : V → (V →L[ℝ] ℂ)} {Q : V →L[ℝ] (V →L[ℝ] ℂ)}
    {u v w : V} {r : ℝ → V} (hq : HasFDerivAt q Q u) (hr : HasDerivAt r w 0) :
    HasDerivAt (fun t => q (u + t • v) (r t)) (Q v (r 0) + q u w) 0 := by
  have hline : HasDerivAt (fun t : ℝ => q (u + t • v)) (Q v) 0 :=
    HasFDerivAt.hasLineDerivAt (𝕜 := ℝ) (E := V) (F := V →L[ℝ] ℂ)
      (f := q) (L := Q) (x := u) hq v
  simpa only [zero_smul, add_zero] using (hline.clm_apply hr)

private lemma iterated_rightDiff {F : Mat → ℂ} (hf : ContDiffOn ℝ 2 F groupDomain)
    {g : Mat} (hg : g ∈ groupDomain) (X Y : Mat) :
    rightDiff X (rightDiff Y F) g = secondDiff F g X Y := by
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) g :=
    (((hf.fderiv_of_isOpen groupOpen (m := 1) (by norm_num)) g hg).contDiffAt
      (groupOpen.mem_nhds hg)).differentiableAt_one
  first
  | let p := fun t : ℝ => g + t • (g * X)
    have h₂ : HasDerivAt (fun t => p t * Y) ((g * X) * Y) 0 := by
      simpa only [p, add_mul, smul_mul_assoc] using! affineCurve (g * Y) ((g * X) * Y)
    have hq : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) g) g := hdF.hasFDerivAt
    have hd := deriv_eval_line (V := Mat) (q := fderiv ℝ F) (Q := fderiv ℝ (fderiv ℝ F) g)
      (u := g) (v := g * X) (w := (g * X) * Y) (r := fun t => p t * Y) hq h₂
    rw [rightDiff_affine (diffAt_of_cd (rightDiff_smooth hf Y) hg le_rfl)]
    simpa only [p, zero_smul, add_zero, mul_assoc, rightDiff, secondDiff, LinearMap.coe_mk,
      AddHom.coe_mk] using! hd.deriv
  | let R : Mat →L[ℝ] Mat := (Matrix.mulRightLinearMap (Fin 2) ℝ Y).toContinuousLinearMap
    have hR (a : Mat) : R a = a * Y := rfl
    have h := (hdF.hasFDerivAt.clm_apply (R.hasFDerivAt (x := g))).fderiv
    have he := congrArg (fun D : Mat →L[ℝ] ℂ => D (g * X)) h
    simpa only [rightDiff, secondDiff, LinearMap.coe_mk, AddHom.coe_mk, hR,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.add_apply,
      mul_assoc, add_comm] using! he

private def sMat : Mat := (2 : ℝ) • eMat - tMat

private lemma te_comm : (tMat : Mat) * eMat - eMat * tMat = hMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eMat, hMat, tMat]

private lemma casimir_symmetric {F : Mat → ℂ} (hf : ContDiffOn ℝ 2 F groupDomain)
    {g : Mat} (hg : g ∈ groupDomain) :
    casimirAction F g = (-1 / 4 : ℝ) •
      (secondDiff F g hMat hMat + secondDiff F g sMat sMat - secondDiff F g tMat tMat) := by
  let B := secondDiff F g
  have hs := ((hf g hg).contDiffAt (groupOpen.mem_nhds hg)).isSymmSndFDerivAt
    (by simp)
  have hb : B tMat eMat = B eMat tMat + rightDiff hMat F g := by
    have ht : B tMat eMat - B eMat tMat = rightDiff hMat F g := by
      let a : ℂ := fderiv ℝ (fderiv ℝ F) g (g * tMat) (g * eMat)
      let b : ℂ := fderiv ℝ F g (g * (tMat * eMat))
      let c : ℂ := fderiv ℝ F g (g * (eMat * tMat))
      change a + b - (fderiv ℝ (fderiv ℝ F) g (g * eMat) (g * tMat) + c) = _
      have he : fderiv ℝ (fderiv ℝ F) g (g * eMat) (g * tMat) = a := by
        simpa only [a] using! hs.eq (g * eMat) (g * tMat)
      rw [he]
      calc
        _ = b - c := by abel
        _ = _ := by dsimp only [b, c]; rw [← map_sub, ← mul_sub, te_comm]; rfl
    exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  unfold casimirAction
  simp_rw [iterated_rightDiff hf hg]
  change (-1 / 4 : ℝ) • B hMat hMat - B eMat eMat + B eMat tMat +
    (1 / 2 : ℝ) • rightDiff hMat F g = (-1 / 4 : ℝ) • (B hMat hMat + B sMat sMat - B tMat tMat)
  simp only [sMat, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hb]
  module

private lemma rotation_det (θ : ℝ) : (rotation θ).det = 1 := by
  simp [OMA.S_mo_423060.rotation, Matrix.det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rotation_mem {g : Mat} (hg : g ∈ groupDomain) (θ : ℝ) :
    g * rotation θ ∈ groupDomain := by
  change 0 < (g * rotation θ).det
  rwa [Matrix.det_mul, rotation_det, mul_one]

private lemma rotation_inverse (θ : ℝ) : rotation (-θ) * rotation θ = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_423060.rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]

private def rotateTangent (θ : ℝ) (X : Mat) : Mat :=
  rotation θ * X * rotation (-θ)

private lemma tangent_right (θ : ℝ) (X : Mat) :
    rotateTangent θ X * rotation θ = rotation θ * X := by
  simp [rotateTangent, mul_assoc, rotation_inverse θ]

private def trigA (θ : ℝ) : ℝ := Real.cos θ ^ 2 - Real.sin θ ^ 2
private def trigB (θ : ℝ) : ℝ := 2 * Real.sin θ * Real.cos θ

private lemma trig_unit (θ : ℝ) : trigA θ ^ 2 + trigB θ ^ 2 = 1 := by
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2)^2 := by unfold trigA trigB; ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, one_pow]

private lemma rotate_h (θ : ℝ) :
    rotateTangent θ hMat = trigA θ • hMat - trigB θ • sMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotateTangent, OMA.S_mo_423060.rotation, hMat, eMat, tMat, sMat, trigA, trigB,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma rotate_s (θ : ℝ) :
    rotateTangent θ sMat = trigB θ • hMat + trigA θ • sMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotateTangent, OMA.S_mo_423060.rotation, hMat, eMat, tMat, sMat, trigA, trigB,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma rotate_t (θ : ℝ) : rotateTangent θ tMat = tMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotateTangent, OMA.S_mo_423060.rotation, tMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rightDiff_rotates {F G : Mat → ℂ} {θ : ℝ} {c : ℂ}
    (hF : DifferentiableOn ℝ F groupDomain) (hG : DifferentiableOn ℝ G groupDomain)
    (hc : ∀ g ∈ groupDomain, F (g * rotation θ) = c * G g) {g : Mat} (hg : g ∈ groupDomain)
    (X : Mat) :
    rightDiff X F (g * rotation θ) = c * rightDiff (rotateTangent θ X) G g := by
  have hgR := rotation_mem hg θ
  rw [rightDiff_affine ((hF _ hgR).differentiableAt (groupOpen.mem_nhds hgR)),
    rightDiff_affine ((hG _ hg).differentiableAt (groupOpen.mem_nhds hg)),
    ← deriv_const_mul_field]
  apply Filter.EventuallyEq.deriv_eq
  let X' := rotateTangent θ X
  have hx := local_path (affineCurve g (g * X')).continuousAt (by simpa using hg)
  filter_upwards [hx] with t ht
  have hp : g * rotation θ + t • (g * rotation θ * X) = (g + t • (g * X')) * rotation θ := by
    simp only [add_mul, smul_mul_assoc, mul_assoc, X', tangent_right]
  rw [hp]
  exact hc _ ht

private lemma secondDiff_rotates {F : Mat → ℂ} (hf : ContDiffOn ℝ 2 F groupDomain)
    {θ : ℝ} {c : ℂ} (hc : ∀ g ∈ groupDomain, F (g * rotation θ) = c * F g)
    {g : Mat} (hg : g ∈ groupDomain) (X Y : Mat) :
    secondDiff F (g * rotation θ) X Y =
      c * secondDiff F g (rotateTangent θ X) (rotateTangent θ Y) := by
  rw [← iterated_rightDiff hf (rotation_mem hg θ), ← iterated_rightDiff hf hg]
  have hfd := hf.differentiableOn (by norm_num : 2 ≠ (0 : WithTop ℕ∞))
  have h1 (Z : Mat) := (rightDiff_smooth hf Z).differentiableOn (by norm_num)
  apply rightDiff_rotates (h1 Y) (h1 (rotateTangent θ Y)) _ hg
  intro g' hg'
  exact rightDiff_rotates hfd hfd hc hg' Y

private lemma symmetric_rotation (B : Mat →ₗ[ℝ] Mat →ₗ[ℝ] ℂ) (θ : ℝ) :
    B (rotateTangent θ hMat) (rotateTangent θ hMat) +
        B (rotateTangent θ sMat) (rotateTangent θ sMat) =
      B hMat hMat + B sMat sMat := by
  simp only [rotate_h, rotate_s, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul]
  have hunit := congrArg Complex.ofReal (trig_unit θ)
  push_cast at hunit
  linear_combination (B hMat hMat + B sMat sMat) * hunit

private lemma casimir_rotation {F : Mat → ℂ} (hf : ContDiffOn ℝ 2 F groupDomain)
    {θ : ℝ} {c : ℂ} (hc : ∀ g ∈ groupDomain, F (g * rotation θ) = c * F g)
    {g : Mat} (hg : g ∈ groupDomain) :
    casimirAction F (g * rotation θ) = c * casimirAction F g := by
  rw [casimir_symmetric hf (rotation_mem hg θ), casimir_symmetric hf hg]
  simp_rw [secondDiff_rotates hf hc hg]
  rw [rotate_t, ← mul_add, ← mul_sub, symmetric_rotation]
  simp only [Complex.real_smul]
  ring

private lemma casimir_scale {F : Mat → ℂ} (hf : ContDiffOn ℝ 2 F groupDomain) (hs : scaleInv F) :
    scaleInv (casimirAction F) := by
  have fd := hf.differentiableOn (by norm_num : 2 ≠ (0 : WithTop ℕ∞))
  have h (X : Mat) := rightDiff_scale fd hs X
  have h₂ (X Y : Mat) := rightDiff_scale
    ((rightDiff_smooth hf Y).differentiableOn (by norm_num)) (h Y) X
  intro g hg r hr
  simp only [casimirAction, h₂ hMat hMat g hg r hr, h₂ eMat eMat g hg r hr,
    h₂ eMat tMat g hg r hr, h hMat g hg r hr]

private lemma iwasawa {g : Mat} (hg : g ∈ groupDomain) :
    ∃ x y r θ : ℝ, 0 < y ∧ 0 < r ∧ g = (r • sectionMat x y) * rotation θ := by
  let z := lower g Complex.I
  have hz : z ≠ 0 := lower_ne hg (by simp)
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let θ := z.arg
  let m := g * rotation θ
  have hm := rotation_mem hg θ
  have hzc : z.re = g 1 1 := by simp [z, lower, Complex.add_re, Complex.mul_re]
  have hzs : z.im = g 1 0 := by simp [z, lower, Complex.add_im, Complex.mul_im]
  have hrc : r * Real.cos θ = g 1 1 := (Complex.norm_mul_cos_arg z).trans hzc
  have hrs : r * Real.sin θ = g 1 0 := (Complex.norm_mul_sin_arg z).trans hzs
  have hm₀ : m 1 0 = 0 := by
    simp only [m, Matrix.mul_apply, Fin.sum_univ_two]
    change g 1 0 * Real.cos θ + g 1 1 * (-Real.sin θ) = 0
    rw [← hrc, ← hrs]
    ring
  have hm₁ : m 1 1 = r := by
    simp only [m, Matrix.mul_apply, Fin.sum_univ_two]
    change g 1 0 * Real.sin θ + g 1 1 * Real.cos θ = r
    rw [← hrc, ← hrs]
    calc
      _ = r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hmy : 0 < m 0 0 := by
    change 0 < m.det at hm
    rw [Matrix.det_fin_two, hm₀, hm₁, mul_zero, sub_zero] at hm
    exact pos_of_mul_pos_left hm hr.le
  refine ⟨m 0 1 / r, m 0 0 / r, r, -θ, div_pos hmy hr, hr, ?_⟩
  have hs : r • sectionMat (m 0 1 / r) (m 0 0 / r) = m := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sectionMat, hm₀, hm₁, mul_div_cancel₀,
      ne_of_gt hr, mul_comm]
  have hri : rotation θ * rotation (-θ) = (1 : Mat) := by simpa using rotation_inverse (-θ)
  rw [hs, show m = g * rotation θ from rfl, mul_assoc, hri, mul_one]


private lemma casimir_global {k : ℕ} {f : (ℝ × ℝ) → ℂ}
    (hf : ContDiffOn ℝ 2 f planeDomain) {g : Mat} (hg : g ∈ groupDomain) :
    casimirAction (lift k f) g = lift k (fun p => laplacian k f p.1 p.2) g := by
  obtain ⟨x, y, r, θ, hy, hr, rfl⟩ := iwasawa hg
  rw [casimir_rotation (lift_smooth hf) (fun a _ => lift_rotation k f a θ)
    (scale_mem (section_pos x hy) hr),
    casimir_scale (lift_smooth hf) (fun a _ r hr => lift_scale k f a hr) _ (section_pos x hy) r hr,
    casimir_section hf x y hy, lift_rotation, lift_scale _ _ _ hr, lift_section]

private lemma eigen_iff {k : ℕ} {f : (ℝ × ℝ) → ℂ}
    (hf : ContDiffOn ℝ 2 f planeDomain) (eig : ℂ) :
    (∀ x y : ℝ, 0 < y → laplacian k f x y = eig * f (x, y)) ↔
      ∀ g : Mat, g ∈ groupDomain → casimirAction (lift k f) g = eig * lift k f g := by
  constructor
  · intro hl g hg
    have hp : 0 < (pair (mobius g Complex.I)).2 := mobius_im_pos hg (z := Complex.I) (by simp)
    rw [casimir_global hf hg, lift, hl _ _ hp, lift]
    ring
  · intro hl x y hy
    have hh := hl _ (section_pos x hy)
    rwa [casimir_section hf x y hy, lift_section] at hh

private lemma k_orthogonal {k : ℕ} (hk : 0 < k) (f f₀ : (ℝ × ℝ) → ℂ) (g : Mat) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      lift k f (g * rotation θ) * star (lift 0 f₀ (g * rotation θ))) = 0 := by
  simp_rw [lift_rotation]
  simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, one_mul]
  simp_rw [mul_assoc _ (lift k f g) (star (lift 0 f₀ g))]
  rw [intervalIntegral.integral_mul_const]
  have hc : (k : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast ne_of_gt hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have hex : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hex, Complex.exp_nat_mul_two_pi_mul_I]
  simp

theorem solution : type_of% @OMA.S_mo_423060.main := by
  refine ⟨central, ?_⟩
  intro k hk f hf
  have hf₂ : ContDiffOn ℝ 2 f planeDomain := contDiffOn_infty.mp hf 2
  exact ⟨lift_smooth hf, fun _ hg => lift_norm k f hg, fun g _ θ => lift_rotation k f g θ,
    fun g _ r hr => lift_scale k f g hr, lift_invariant k f,
    fun x y hy => ⟨lift_section k f x y, casimir_section hf₂ x y hy⟩,
    fun _ hg => casimir_global hf₂ hg, eigen_iff hf₂,
    fun f₀ g _ => k_orthogonal hk f f₀ g⟩

end

end OMA.P_mo_423060

theorem OMA.solution : type_of% @OMA.S_mo_423060.main := OMA.P_mo_423060.solution
