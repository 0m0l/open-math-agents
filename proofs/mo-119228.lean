import OMAStatements.S_mo_119228

/- Crux: for every v w in the tangent Lie algebra of the lifted SL₂(ℝ),
if their coordinates are (t,b) and (u,c) in ℝ × ℂ, respectively, then
the coordinates of ⁅v,w⁆ are (2 * im (b * conj c), 2 * I * (t * c - u * b)).
The lift uses real rotation angles, with complex off-diagonal entry b
and diagonal entry sqrt (1 + normSq b) * exp (t * I). -/

open scoped Manifold ContDiff Topology ComplexConjugate

open Function Set Complex

noncomputable section

namespace OMA.Cover119228

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev G := E

private def coord : E ≃L[ℝ] ℝ × ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex])

private def ang (g : G) : ℝ := (coord g).1
private def off (g : G) : ℂ := (coord g).2
private def enc (t : ℝ) (b : ℂ) : G := coord.symm (t, b)

@[simp] private theorem ang_enc (t : ℝ) (b : ℂ) : ang (enc t b) = t :=
  congrArg Prod.fst (coord.apply_symm_apply (t,b))

@[simp] private theorem off_enc (t : ℝ) (b : ℂ) : off (enc t b) = b :=
  congrArg Prod.snd (coord.apply_symm_apply (t,b))

private theorem extG {g h : G} (ht : ang g = ang h) (hb : off g = off h) : g = h :=
  coord.injective (Prod.ext ht hb)

private def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

@[simp] private theorem rot_zero : rot 0 = 1 := by simp [rot]
private theorem rot_add (t u : ℝ) : rot (t+u) = rot t * rot u := by
  simp [rot, add_mul, Complex.exp_add]

@[simp] private theorem rot_norm (t : ℝ) : ‖rot t‖ = 1 := norm_exp_ofReal_mul_I t
@[simp] private theorem rot_conj (t : ℝ) : conj (rot t) = rot (-t) := by
  simp [rot, ← Complex.exp_conj]

private def rad (b : ℂ) : ℝ := Real.sqrt (1 + normSq b)
private theorem rad_pos (b : ℂ) : 0 < rad b := by
  unfold rad
  exact Real.sqrt_pos.2 (by linarith [normSq_nonneg b])
private theorem rad_sq (b : ℂ) : rad b ^ 2 = 1 + normSq b := by
  exact Real.sq_sqrt (by linarith [normSq_nonneg b])
private theorem norm_lt_rad (b : ℂ) : ‖b‖ < rad b := by
  have h := rad_sq b
  rw [normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg b, rad_pos b]
@[simp] private theorem rad_zero : rad 0 = 1 := by simp [rad]
@[simp] private theorem rad_neg (b : ℂ) : rad (-b) = rad b := by simp [rad]

private def diag (g : G) : ℂ := (rad (off g) : ℂ) * rot (ang g)

@[simp] private theorem norm_diag (g : G) : ‖diag g‖ = rad (off g) := by
  simp [diag, norm_mul, abs_of_pos (rad_pos _)]
private theorem diag_ne (g : G) : diag g ≠ 0 := norm_pos_iff.1 (by simpa using rad_pos (off g))
private theorem diag_sq (g : G) : normSq (diag g) = 1 + normSq (off g) := by
  rw [normSq_eq_norm_sq, norm_diag, rad_sq]

private def corr (g h : G) : ℂ := 1 + off g * conj (off h) / (diag g * diag h)
private def unitG : G := enc 0 0
private def mulG (g h : G) : G :=
  enc (ang g + ang h + arg (corr g h)) (diag g * off h + off g * conj (diag h))
private def invG (g : G) : G := enc (-ang g) (-off g)

@[simp] private theorem diag_unit : diag unitG = 1 := by simp [diag, unitG]
@[simp] private theorem diag_inv (g : G) : diag (invG g) = conj (diag g) := by
  simp [diag, invG]

private theorem real_one_add_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < (1 + z).re := by
  simp only [add_re, one_re]
  linarith [abs_re_le_norm z, neg_abs_le z.re]

private theorem corr_pos (g h : G) : 0 < (corr g h).re := by
  apply real_one_add_pos
  rw [norm_div, norm_mul, norm_mul, norm_conj, norm_diag, norm_diag, div_lt_one
    (mul_pos (rad_pos _) (rad_pos _))]
  exact mul_lt_mul'' (norm_lt_rad _) (norm_lt_rad _) (norm_nonneg _) (norm_nonneg _)

private theorem diag_mul (g h : G) :
    diag (mulG g h) = diag g * diag h + off g * conj (off h) := by
  let z := diag g * diag h + off g * conj (off h)
  have hz : z = (diag g * diag h) * corr g h := by
    dsimp [z, corr]
    field_simp [diag_ne]
  have hnorm : normSq z = 1 + normSq (off (mulG g h)) := by
    have hcross : (diag g * diag h * conj (off g * conj (off h))).re =
        (diag g * off h * conj (off g * conj (diag h))).re := by
      congr 1
      simp only [map_mul, starRingEnd_self_apply]
      ring
    dsimp only [z]
    simp only [mulG, off_enc, normSq_add, normSq_mul, normSq_conj, diag_sq]
    rw [hcross]
    ring
  have hr : ‖z‖ = rad (off (mulG g h)) := by
    rw [normSq_eq_norm_sq, ← rad_sq] at hnorm
    nlinarith [norm_nonneg z, rad_pos (off (mulG g h))]
  have hb : ‖z‖ = rad (off g) * rad (off h) * ‖corr g h‖ := by
    rw [hz, norm_mul, norm_mul, norm_diag, norm_diag]
  calc
    diag (mulG g h) = (‖z‖ : ℂ) * (rot (ang g) * rot (ang h) * rot (arg (corr g h))) := by
      unfold diag
      rw [← hr]
      simp only [mulG, ang_enc, rot_add]
    _ = z := by
      rw [hb, hz, diag, diag]
      push_cast
      have hp := norm_mul_exp_arg_mul_I (corr g h)
      change (‖corr g h‖ : ℂ) * rot (arg (corr g h)) = corr g h at hp
      conv_rhs => rw [← hp]
      ring_nf

@[simp] private theorem mulG_unit (g : G) : mulG g unitG = g := by
  apply extG
  · simp [mulG, corr, unitG]
  · simp [mulG, unitG, diag]

@[simp] private theorem unit_mulG (g : G) : mulG unitG g = g := by
  apply extG
  · simp [mulG, corr, unitG]
  · simp [mulG, unitG, diag]

private theorem inv_mulG (g : G) : mulG (invG g) g = unitG := by
  have hc : corr (invG g) g = ((1 - normSq (off g) / normSq (diag g) : ℝ) : ℂ) := by
    rw [corr, diag_inv, mul_comm (conj (diag g)), mul_conj]
    simp only [invG, off_enc, neg_mul, mul_conj, ofReal_sub, ofReal_one, ofReal_div]
    ring
  have hp : 0 ≤ 1 - normSq (off g) / normSq (diag g) := by
    rw [diag_sq, sub_nonneg, div_le_one (by linarith [normSq_nonneg (off g)])]
    linarith
  apply extG
  · simp only [mulG, ang_enc, hc, arg_ofReal_of_nonneg hp]
    simp [invG, unitG]
  · simp only [mulG, off_enc, diag_inv]
    simp only [invG, unitG, off_enc]
    ring

private theorem contDiff_rot {k : ℕ∞ω} : ContDiff ℝ k rot := by
  change ContDiff ℝ k (Complex.exp ∘ fun t : ℝ => Complex.ofRealCLM t * I)
  have h : ContDiff ℝ k (Complex.ofRealCLM : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact Complex.contDiff_exp.comp (h.mul contDiff_const)

private theorem contDiff_rad {k : ℕ∞ω} : ContDiff ℝ k rad := by
  unfold rad
  apply ContDiff.sqrt
  · simp only [normSq_apply]
    exact contDiff_const.add
      (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff |>.add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  · intro z
    linarith [normSq_nonneg z]

private theorem contDiff_ang {k : ℕ∞ω} : ContDiff ℝ k (fun g : E => ang g) :=
  coord.contDiff.fst

private theorem contDiff_off {k : ℕ∞ω} : ContDiff ℝ k (fun g : E => off g) :=
  coord.contDiff.snd

private theorem contDiff_diag {k : ℕ∞ω} : ContDiff ℝ k (fun g : E => diag g) := by
  unfold diag
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_rad.comp contDiff_off)).mul
    (contDiff_rot.comp contDiff_ang)

private theorem contDiff_arg_pos {k : ℕ∞ω} {z : ℂ} (hz : 0 < z.re) :
    ContDiffAt ℝ k arg z := by
  have hlog : ContDiffAt ℝ k Complex.log z :=
    (AnalyticAt.restrictScalars (𝕜 := ℝ) (analyticAt_clog (Or.inl hz))).contDiffAt
  simpa only [Function.comp_def, Complex.imCLM_apply, log_im] using
    Complex.imCLM.contDiff.contDiffAt.comp z hlog

set_option maxHeartbeats 800000 in
private theorem smooth_mulG {k : ℕ∞ω} :
    ContDiff ℝ k (fun p : E × E => (mulG p.1 p.2 : E)) := by
  have hfst : ContDiff ℝ k (Prod.fst : E × E → E) := contDiff_fst
  have hsnd : ContDiff ℝ k (Prod.snd : E × E → E) := contDiff_snd
  have h₁ := contDiff_ang.comp hfst
  have h₂ := contDiff_ang.comp hsnd
  have hc := contDiff_off.comp hfst
  have hd := contDiff_off.comp hsnd
  have he := contDiff_diag.comp hfst
  have hf := contDiff_diag.comp hsnd
  have hinv : ContDiff ℝ k (fun p : E × E => (diag p.1 * diag p.2)⁻¹) :=
    (he.mul hf).fun_inv (fun p => mul_ne_zero (diag_ne p.1) (diag_ne p.2))
  have hq : ContDiff ℝ k (fun p : E × E => corr p.1 p.2) := by
    unfold corr
    simp only [div_eq_mul_inv]
    exact contDiff_const.add
      ((hc.mul (Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp hd)).mul hinv)
  have harg : ContDiff ℝ k (fun p : E × E => arg (corr p.1 p.2)) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (contDiff_arg_pos (corr_pos p.1 p.2)).comp p hq.contDiffAt
  exact coord.symm.contDiff.comp
    ((h₁.add h₂ |>.add harg).prodMk (he.mul hd |>.add (hc.mul (Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp hf))))

private theorem smooth_invG {k : ℕ∞ω} :
    ContDiff ℝ k (fun g : E => (invG g : E)) := by
  have h₁ : ContDiff ℝ k (fun g : E => ang g) := contDiff_ang
  have h₂ : ContDiff ℝ k (fun g : E => off g) := contDiff_off
  exact coord.symm.contDiff.comp (h₁.neg.prodMk h₂.neg)

private theorem continuous_ang : Continuous ang :=
  contDiff_ang (k := ∞) |>.continuous

private theorem continuous_mulG : Continuous (fun p : G × G => mulG p.1 p.2) :=
  smooth_mulG (k := ∞) |>.continuous

private theorem angle_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f h : A → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hr : ∀ x, rot (f x) = rot (h x)) (a : A) (ha : f a = h a) : f = h := by
  have hi : Continuous fun x : ℝ => (x : ℂ) * I := Complex.ofRealCLM.continuous.mul_const I
  have he := Complex.isCoveringMap_exp.eq_of_comp_eq (hi.comp hf) (hi.comp hh)
    (funext fun x => Subtype.ext (hr x)) a
    (show (f a : ℂ) * I = (h a : ℂ) * I by rw [ha])
  funext x
  have hx := congrFun he x
  simpa using congrArg Complex.im hx

private theorem mulG_assoc (g h k : G) : mulG (mulG g h) k = mulG g (mulG h k) := by
  have om (a b : G) : off (mulG a b) = diag a * off b + off a * conj (diag b) := by
    simp only [mulG, off_enc]
  have ho (a b c : G) : off (mulG (mulG a b) c) = off (mulG a (mulG b c)) := by
    simp only [om, diag_mul, map_add, map_mul, starRingEnd_self_apply]
    ring
  have hd (a b c : G) : diag (mulG (mulG a b) c) = diag (mulG a (mulG b c)) := by
    simp only [diag_mul, om, map_add, map_mul, starRingEnd_self_apply]
    ring
  let f : G × G × G → G := fun p => mulG (mulG p.1 p.2.1) p.2.2
  let h' : G × G × G → G := fun p => mulG p.1 (mulG p.2.1 p.2.2)
  have hc₁ : Continuous f := continuous_mulG.comp
    ((continuous_mulG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  have hc₂ : Continuous h' := continuous_mulG.comp
    (continuous_fst.prodMk (continuous_mulG.comp continuous_snd))
  have ha := angle_unique (continuous_ang.comp hc₁) (continuous_ang.comp hc₂)
    (fun p => by
      have hh := hd p.1 p.2.1 p.2.2
      change diag (f p) = diag (h' p) at hh
      unfold diag at hh
      have hOff : off (f p) = off (h' p) := ho p.1 p.2.1 p.2.2
      rw [hOff] at hh
      exact mul_left_cancel₀ (ofReal_ne_zero.mpr (rad_pos _).ne') hh)
    (unitG, unitG, unitG) (by simp [f, h'])
  exact extG (congrFun ha (g,h,k)) (ho g h k)

local instance : Group G where
  one := unitG
  mul := mulG
  inv := invG
  mul_assoc := mulG_assoc
  one_mul := unit_mulG
  mul_one := mulG_unit
  inv_mul_cancel := inv_mulG

local instance : LieGroup 𝓘(ℝ, E) ∞ G where
  toIsManifold := inferInstance
  contMDiff_mul := by
    change ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : E × E => (mulG p.1 p.2 : E))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact smooth_mulG.contMDiff
  contMDiff_inv := smooth_invG.contMDiff

local instance : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

@[simp] private theorem ang_zero : ang (0 : E) = 0 := by simp [ang]
@[simp] private theorem off_zero : off (0 : E) = 0 := by simp [off]
@[simp] private theorem diag_zero : diag (0 : E) = 1 := by simp [diag]

private theorem one_eq_zero : (1 : G) = (0 : E) := by
  apply extG <;> change _ = _ <;> simp [show (1 : G) = unitG from rfl, unitG]

@[simp] private theorem ang_smul (s : ℝ) (v : E) : ang (s • v) = s * ang v := by
  simp [ang]

@[simp] private theorem off_smul (s : ℝ) (v : E) : off (s • v) = s • off v := by
  simp [off]

private theorem deriv_off_line (v : E) :
    HasDerivAt (fun s : ℝ => off (s • v)) (off v) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const (off v)

private theorem deriv_ang_line (v : E) :
    HasDerivAt (fun s : ℝ => ang (s • v)) (ang v) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ang v)

private theorem deriv_conj {f : ℝ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun s => conj (f s)) (conj d) 0 :=
  Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

private theorem deriv_im {f : ℝ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun s => (f s).im) d.im 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem deriv_diag_line (v : E) :
    HasDerivAt (fun s : ℝ => diag (s • v)) ((ang v : ℂ) * I) 0 := by
  have hquad : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * normSq (off v)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (normSq (off v))).const_add 1
  have hrad : HasDerivAt (fun s : ℝ => rad (off (s • v))) 0 0 := by
    have hs := hquad.sqrt (by norm_num)
    simp at hs
    convert hs using 1
    funext s
    simp only [off_smul, rad, Complex.real_smul, normSq_mul, normSq_ofReal, sq]
  have ht := ((deriv_ang_line v).ofReal_comp.mul_const I).cexp
  have h := hrad.ofReal_comp.fun_mul ht
  simpa [diag, rot, Pi.mul_apply] using h

private theorem deriv_arg_one {f : ℝ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) (h1 : f 0 = 1) :
    HasDerivAt (fun s => arg (f s)) d.im 0 := by
  have hlog := (Complex.hasStrictFDerivAt_log_real (x := 1) (Or.inl (by norm_num))).hasFDerivAt
  have hc : HasDerivAt (Complex.log ∘ f) d 0 := by
    simpa using hlog.comp_hasDerivAt_of_eq 0 h h1.symm
  simpa only [Function.comp_apply, log_im] using deriv_im hc

private theorem deriv_corr_line (g : G) (v : E) :
    HasDerivAt (fun s : ℝ => corr g (s • v)) (off g * conj (off v) / diag g) 0 := by
  have hnum := (deriv_conj (deriv_off_line v)).const_mul (off g)
  have hden := (deriv_diag_line v).const_mul (diag g)
  have h := (hnum.div hden (by simpa using diag_ne g)).const_add 1
  simpa [corr, pow_two, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, diag_ne g] using h

private def field (v : E) (g : E) : E :=
  enc (ang v + (off g * conj (off v) / diag g).im)
    (diag g * off v - off g * ((ang v : ℂ) * I))

private theorem fderiv_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {v : E} {d : F} (hf : DifferentiableAt ℝ f 0)
    (h : HasDerivAt (fun s : ℝ => f (s • v)) d 0) : fderiv ℝ f 0 v = d := by
  have hline := (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa using hd.deriv.symm.trans h.deriv

private theorem left_fderiv (g v : E) :
    fderiv ℝ (fun h : E => mulG g h) 0 v = field v g := by
  have hdiff : DifferentiableAt ℝ (fun h : E => (mulG g h : E)) 0 :=
    (smooth_mulG (k := ∞) |>.comp (contDiff_prodMk_right g)).differentiable (by simp) 0
  apply fderiv_of_line hdiff
  have ht := (deriv_ang_line v).const_add (ang g)
  have harg := deriv_arg_one (deriv_corr_line g v) (by rw [zero_smul]; simp [corr])
  have hz := ((deriv_off_line v).const_mul (diag g)).add
    ((deriv_conj (deriv_diag_line v)).const_mul (off g))
  have hh := coord.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((ht.add harg).prodMk hz)
  simpa [field, mulG, enc, Function.comp_def, sub_eq_add_neg, map_mul, mul_neg] using hh

private theorem deriv_field_line (v w : E) :
    fderiv ℝ (field w) 0 v =
      enc ((off v * conj (off w)).im)
        (((ang v : ℂ) * I) * off w - off v * ((ang w : ℂ) * I)) := by
  have hf : DifferentiableAt ℝ (field w) 0 := by
    have hc : DifferentiableAt ℝ (fun g : E => diag g) 0 :=
      (contDiff_diag (k := ∞)).differentiable (by simp) 0
    have ho : DifferentiableAt ℝ (fun g : E => off g) 0 :=
      (contDiff_off (k := ∞)).differentiable (by simp) 0
    have hq : DifferentiableAt ℝ (fun x : E => off x * conj (off w) / diag x) 0 := by
      rw [show (fun x : E => off x * conj (off w) / diag x) =
        (fun x : E => off x * conj (off w) * (diag x)⁻¹) by simp only [div_eq_mul_inv]]
      exact (ho.mul_const _).mul (hc.inv (diag_ne (0 : E)))
    unfold field enc
    apply coord.symm.differentiableAt.comp
    apply DifferentiableAt.prodMk
    · exact DifferentiableAt.add (differentiableAt_const _) <|
        Complex.imCLM.differentiableAt.comp 0 hq
    · exact (hc.mul_const _).sub (ho.mul_const _)
  apply fderiv_of_line hf
  have hq := ((deriv_off_line v).mul_const (conj (off w))).div (deriv_diag_line v)
    (by simp)
  have ht := (deriv_im hq).const_add (ang w)
  have hz := ((deriv_diag_line v).mul_const (off w)).sub
    ((deriv_off_line v).mul_const ((ang w : ℂ) * I))
  have hh := coord.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (ht.prodMk hz)
  simpa [field, enc, Function.comp_def] using hh

private theorem field_zero (v : E) : field v 0 = v := by
  apply extG <;> simp [field]

private theorem bracket_fields (v w : E) :
    coord (VectorField.lieBracket ℝ (field v) (field w) 0) =
      (2 * (off v * conj (off w)).im,
        2 * I * ((ang v : ℂ) * off w - (ang w : ℂ) * off v)) := by
  rw [VectorField.lieBracket, field_zero, field_zero,
    deriv_field_line, deriv_field_line, map_sub]
  simp only [enc, coord.apply_symm_apply, Prod.mk_sub_mk]
  congr 1
  · simp only [mul_im, conj_re, conj_im]
    ring
  · ring

private theorem simple_of_bracket {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    (e : A ≃ₗ[ℝ] ℝ × ℂ)
    (hb : ∀ v w : A, e ⁅v, w⁆ =
      (2 * ((e v).2 * conj (e w).2).im,
        2 * I * (((e v).1 : ℂ) * (e w).2 - ((e w).1 : ℂ) * (e v).2))) :
    LieAlgebra.IsSimple ℝ A := by
  let V (t : ℝ) (z : ℂ) : A := e.symm (t,z)
  have hV (t : ℝ) (z : ℂ) : e (V t z) = (t,z) := e.apply_symm_apply _
  have hv (v : A) : V (e v).1 (e v).2 = v := e.symm_apply_apply _
  have hbr (t u : ℝ) (b c : ℂ) :
      ⁅V t b, V u c⁆ = V (2 * (b * conj c).im) (2 * I * ((t : ℂ)*c - (u : ℂ)*b)) := by
    apply e.injective
    rw [hb, hV, hV, hV]
  have hzero : V 0 0 = 0 := e.symm.map_zero
  have hs (s t : ℝ) (z : ℂ) : s • V t z = V (s*t) (s • z) := by
    apply e.injective
    simp only [map_smul, hV, Prod.smul_mk, smul_eq_mul]
  have hadd (t : ℝ) (z : ℂ) : V t 0 + V 0 z = V t z := by
    apply e.injective
    simp [hV]
  constructor
  · intro J
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    right
    obtain ⟨v, hvJ, hv0⟩ : ∃ v ∈ J, v ≠ 0 := by
      by_contra! hn
      apply hJ
      apply le_antisymm _ bot_le
      intro x hx
      simpa using hn x hx
    have haxis (r : ℝ) (hr : r ≠ 0) (hm : V r 0 ∈ J) : V 1 0 ∈ J := by
      have h := J.smul_mem r⁻¹ hm
      simpa [hs, inv_mul_cancel₀ hr] using h
    have hT : V 1 0 ∈ J := by
      let b := (e v).2
      by_cases hz : b = 0
      · have hr : (e v).1 ≠ 0 := by
          intro hr
          apply hv0
          rw [← hv v, hr, show (e v).2 = 0 from hz, hzero]
        apply haxis _ hr
        simpa only [← hz, hv, b] using hvJ
      · have hm : V 0 (2 * I * b) ∈ J := by
          have h := J.lie_mem (x := V 1 0) hvJ
          rw [← hv v, hbr] at h
          simpa [b] using h
        have hh := J.lie_mem (x := V 0 b) hm
        have hcalc : ⁅V 0 b, V 0 (2 * I * b)⁆ = V (-4 * normSq b) 0 := by
          rw [hbr]
          congr 1
          · simp only [map_mul, map_ofNat, conj_I, mul_im, mul_re,
              show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl,
              zero_mul, mul_zero, add_zero, sub_zero, neg_re, neg_im, I_re, I_im,
              zero_add, zero_sub, one_mul, mul_one, conj_re, conj_im, normSq_apply]
            ring
          · simp
        rw [hcalc] at hh
        exact haxis _ (mul_ne_zero (by norm_num) (normSq_pos.mpr hz).ne') hh
    apply top_unique
    intro w _
    have h1 : V (e w).1 0 ∈ J := by
      simpa [hs] using J.smul_mem (e w).1 hT
    have h2 : V 0 (e w).2 ∈ J := by
      let z := (e w).2
      have he : ⁅V 0 (I * z / 2), V 1 0⁆ = V 0 z := by
        rw [hbr]
        simp only [map_zero, mul_zero, zero_im, ofReal_zero, zero_mul, ofReal_one, one_mul, zero_sub]
        congr 1
        calc
          2 * I * -(I * z / 2) = -(I * I) * z := by ring
          _ = z := by rw [I_mul_I, neg_neg, one_mul]
      rw [← he]
      exact J.lie_mem hT
    rw [← hv w, ← hadd]
    exact J.add_mem h1 h2
  · intro h
    have h' := @trivial_lie_zero A A _ _ h (V 0 I) (V 0 1)
    rw [hbr] at h'
    have hm := congrArg (fun v => (e v).1) h'
    norm_num [hV] at hm

private def lin (g : G) (z : ℂ) : ℂ := diag g * z + off g * conj z

private def qact (g : G) (t : ℝ) : ℂ :=
  1 + off g * conj (rot t) / (diag g * rot t)

private def act (g : G) (t : ℝ) : ℝ := ang g + t + arg (qact g t)

private theorem qact_pos (g : G) (t : ℝ) : 0 < (qact g t).re := by
  apply real_one_add_pos
  rw [norm_div, norm_mul, norm_mul, norm_conj, rot_norm, norm_diag, mul_one, mul_one,
    div_lt_one (rad_pos _)]
  exact norm_lt_rad _

@[simp] private theorem act_one (t : ℝ) : act 1 t = t := by
  change act unitG t = t
  simp [act, qact, unitG]

private theorem continuous_act : Continuous (fun p : G × ℝ => act p.1 p.2) := by
  have hb : Continuous (fun g : G => off g) := (contDiff_off (k := ∞)).continuous
  have hd : Continuous (fun g : G => diag g) := (contDiff_diag (k := ∞)).continuous
  have hrot : Continuous (fun p : G × ℝ => rot p.2) :=
    (contDiff_rot (k := ∞)).continuous.comp continuous_snd
  have hc : Continuous (fun p : G × ℝ => qact p.1 p.2) :=
    continuous_const.add (((hb.comp continuous_fst).mul
      (Complex.conjLIE.toContinuousLinearEquiv.continuous.comp hrot)).div
      ((hd.comp continuous_fst).mul hrot)
      (fun p => mul_ne_zero (diag_ne p.1) (Complex.exp_ne_zero _)))
  have ha : Continuous (fun p : G × ℝ => arg (qact p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.continuousAt_arg (Or.inl (qact_pos p.1 p.2))).comp (f := fun p : G × ℝ => qact p.1 p.2) (hc.continuousAt (x := p))
  exact ((continuous_ang.comp continuous_fst).add continuous_snd).add ha

private theorem lin_mul (g h : G) (z : ℂ) : lin (g*h) z = lin g (lin h z) := by
  change lin (mulG g h) z = lin g (lin h z)
  simp only [lin, diag_mul]
  have ho : off (mulG g h) = diag g * off h + off g * conj (diag h) := by
    simp only [mulG, off_enc]
  rw [ho]
  simp only [map_add, map_mul, starRingEnd_self_apply]
  ring

private theorem lin_rescale (g : G) (r : ℝ) (z : ℂ) :
    lin g ((r : ℂ) * z) = (r : ℂ) * lin g z := by
  simp only [lin, map_mul, conj_ofReal]
  ring

private theorem lin_factor (g : G) (t : ℝ) : lin g (rot t) = diag g * rot t * qact g t := by
  unfold lin qact
  field_simp [diag_ne, rot, Complex.exp_ne_zero]

private theorem lin_ne (g : G) (t : ℝ) : lin g (rot t) ≠ 0 := by
  rw [lin_factor]
  apply mul_ne_zero (mul_ne_zero (diag_ne _) (Complex.exp_ne_zero _))
  intro h
  have hh := qact_pos g t
  simpa [h] using hh

private theorem lin_ray (g : G) (t : ℝ) :
    lin g (rot t) = (‖lin g (rot t)‖ : ℂ) * rot (act g t) := by
  have hn : ‖lin g (rot t)‖ = rad (off g) * ‖qact g t‖ := by
    rw [lin_factor, norm_mul, norm_mul, norm_diag, rot_norm, mul_one]
  rw [hn, lin_factor, diag, act, rot_add, rot_add, ofReal_mul]
  have he := norm_mul_exp_arg_mul_I (qact g t)
  change (‖qact g t‖ : ℂ) * rot (arg (qact g t)) = qact g t at he
  conv_lhs => rw [← he]
  ring

private theorem rot_act_mul (g h : G) (t : ℝ) :
    rot (act (g*h) t) = rot (act g (act h t)) := by
  have he := lin_ray (g*h) t
  have he' : lin (g*h) (rot t) =
      ((‖lin h (rot t)‖ * ‖lin g (rot (act h t))‖ : ℝ) : ℂ) * rot (act g (act h t)) := by
    calc
      _ = lin g (lin h (rot t)) := lin_mul g h _
      _ = lin g ((‖lin h (rot t)‖ : ℂ) * rot (act h t)) := congrArg (lin g) (lin_ray h t)
      _ = (‖lin h (rot t)‖ : ℂ) * lin g (rot (act h t)) := lin_rescale g _ _
      _ = _ := by
        conv_lhs => rw [lin_ray g (act h t)]
        rw [ofReal_mul, mul_assoc]
  have hn := congrArg norm he'
  simp only [norm_mul, rot_norm, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hn
  rw [← hn] at he'
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (lin_ne _ _))) (he.symm.trans he')

private theorem act_mul (g h : G) (t : ℝ) : act (g*h) t = act g (act h t) := by
  let f : G × G × ℝ → ℝ := fun p => act (p.1 * p.2.1) p.2.2
  let h' : G × G × ℝ → ℝ := fun p => act p.1 (act p.2.1 p.2.2)
  have hmul : Continuous (fun p : G × G => p.1 * p.2) := continuous_mulG
  have h₁ : Continuous f := continuous_act.comp
    ((hmul.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  have h₂ : Continuous h' := continuous_act.comp
    (continuous_fst.prodMk (continuous_act.comp continuous_snd))
  have he := angle_unique h₁ h₂ (fun p => rot_act_mul p.1 p.2.1 p.2.2)
    (1, 1, 0) (by simp [f, h'])
  exact congrFun he (g,h,t)

private theorem act_injective (g : G) : Injective (act g) := by
  intro t u h
  have hh := congrArg (act g⁻¹) h
  rw [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at hh
  exact hh

private theorem act_period (g : G) (t : ℝ) :
    act g (t + 2 * Real.pi) = act g t + 2 * Real.pi := by
  have hp : rot (2 * Real.pi) = 1 := by simpa [rot] using Complex.exp_two_pi_mul_I
  simp only [act, qact, rot_add, hp, mul_one]
  ring

private theorem act_mono (g : G) : StrictMono (act g) := by
  have hc : Continuous (act g) := continuous_act.comp (continuous_const.prodMk continuous_id)
  rcases hc.strictMono_of_inj (act_injective g) with h | h
  · exact h
  · have hh := h (show (0 : ℝ) < 0 + 2 * Real.pi by linarith [Real.pi_pos])
    rw [act_period] at hh
    linarith [Real.pi_pos]

private theorem act_faithful (g : G) (h : ∀ t, act g t = t) : g = 1 := by
  have him (t : ℝ) : (diag g + off g * (conj (rot t) * conj (rot t))).im = 0 := by
    have hr : rot t * conj (rot t) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, rot_norm]
      norm_num
    have he := congrArg (fun z => (z * conj (rot t)).im) (lin_ray g t)
    rw [h t, mul_assoc, hr, mul_one, ofReal_im] at he
    simpa only [lin, add_mul, mul_assoc, hr, mul_one] using he
  have hp : rot (Real.pi / 2) = I := by simpa [rot] using Complex.exp_pi_div_two_mul_I
  have hq : conj (rot (Real.pi / 4)) * conj (rot (Real.pi / 4)) = -I := by
    rw [← map_mul, ← rot_add, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, hp]
    simp
  have h₁ := him 0
  have h₂ := him (Real.pi / 2)
  have h₃ := him (Real.pi / 4)
  simp only [rot_zero, map_one, mul_one, add_im] at h₁
  simp only [hp, conj_I] at h₂
  rw [show (-I) * (-I) = -1 by rw [neg_mul_neg, I_mul_I], mul_neg, mul_one, add_im, neg_im] at h₂
  simp only [hq, add_im, mul_neg, neg_im, mul_I_im] at h₃
  have hb : off g = 0 := Complex.ext (by linarith [zero_re]) (by linarith [zero_im])
  have ht := h 0
  simp [act, qact, hb] at ht
  apply extG
  · simpa [show (1 : G) = unitG from rfl, unitG] using ht
  · simpa [show (1 : G) = unitG from rfl, unitG] using hb

private theorem compact_eq_bot (K : Subgroup G) (hK : IsCompact (K : Set G)) : K = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply act_faithful
  intro t
  let orbit := (fun k => act k t) '' (K : Set G)
  have hc : IsCompact orbit := hK.image (continuous_act.comp (continuous_id.prodMk continuous_const))
  have hn : orbit.Nonempty := ⟨act 1 t, 1, K.one_mem, rfl⟩
  obtain ⟨m, hm, hmax⟩ := hc.exists_isGreatest hn
  obtain ⟨k, hk, hkm⟩ := hm
  have hfix (l : G) (hl : l ∈ K) : act l m = m := by
    have hbound (a : G) (ha : a ∈ K) : act a m ≤ m := by
      apply hmax
      exact ⟨a*k, K.mul_mem ha hk, (act_mul a k t).trans (congrArg (act a) hkm)⟩
    apply le_antisymm (hbound l hl)
    have hh := (act_mono l).monotone (hbound l⁻¹ (K.inv_mem hl))
    simpa only [← act_mul, mul_inv_cancel, act_one] using hh
  have ht : t = m := calc
    t = act k⁻¹ (act k t) := by rw [← act_mul, inv_mul_cancel, act_one]
    _ = m := (congrArg (act k⁻¹) hkm).trans (hfix k⁻¹ (K.inv_mem hk))
  rw [ht, hfix g hg]

private theorem nontrivialG : (enc 1 0 : G) ≠ 1 := by
  intro h
  have hh := congrArg ang h
  simpa [unitG, show (1 : G) = unitG from rfl] using hh

universe u

private abbrev U := ULift.{u} G

private def liftHomeo : U.{u} ≃ₜ E := Homeomorph.ulift

private def liftChart : OpenPartialHomeomorph U.{u} E := liftHomeo.toOpenPartialHomeomorph

local instance : ChartedSpace E U.{u} := liftChart.singletonChartedSpace rfl

local instance {k : ℕ∞ω} : IsManifold 𝓘(ℝ, E) k U.{u} := liftChart.isManifold_singleton rfl

local instance : SecondCountableTopology U.{u} := liftHomeo.secondCountableTopology

local instance : ConnectedSpace U.{u} := liftHomeo.connectedSpace_iff.mpr inferInstance

private theorem down_smooth {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k (ULift.down : U.{u} → E) := by
  rw [contMDiff_iff]
  refine ⟨liftHomeo.continuous, fun x y => ?_⟩
  exact contDiff_id.contDiffOn

private theorem up_smooth {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k (ULift.up : E → U.{u}) := by
  rw [contMDiff_iff]
  refine ⟨liftHomeo.symm.continuous, fun x y => ?_⟩
  exact contDiff_id.contDiffOn

local instance : LieGroup 𝓘(ℝ, E) ∞ U.{u} where
  toIsManifold := inferInstance
  contMDiff_mul := by
    have h₁ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : U.{u} × U.{u} => p.1.down) := down_smooth.comp contMDiff_fst
    have h₂ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : U.{u} × U.{u} => p.2.down) := down_smooth.comp contMDiff_snd
    exact up_smooth.comp ((contMDiff_mul 𝓘(ℝ, E) ∞ (G := G)).comp (h₁.prodMk h₂))
  contMDiff_inv := up_smooth.comp ((smooth_invG (k := ∞)).contMDiff.comp down_smooth)

local instance : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) U.{u} :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private theorem down_mfderiv (x : U.{u}) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ULift.down : U.{u} → E) x = ContinuousLinearMap.id ℝ E := by
  have h := (down_smooth.{u} (k := ∞)).mdifferentiable (by simp) x
  rw [h.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact fderiv_id

private theorem up_mfderiv (x : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ULift.up : E → U.{u}) x = ContinuousLinearMap.id ℝ E := by
  have h := (up_smooth.{u} (k := ∞)).mdifferentiable (by simp) x
  rw [h.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact fderiv_id

private theorem lift_field (v : GroupLieAlgebra 𝓘(ℝ, E) U.{u}) (g : U.{u}) :
    mulInvariantVectorField (I := 𝓘(ℝ, E)) v g = (field v g.down : E) := by
  let f : U.{u} → U.{u} := fun x => g * x
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (1 : U.{u}) :=
    (contMDiff_mul_left (n := ∞) (a := g)).mdifferentiable (by simp) 1
  unfold mulInvariantVectorField
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (1 : U.{u}) v = _
  rw [hd.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change (fderiv ℝ (fun h : E => mulG g.down h) (1 : G)) v = _
  erw [one_eq_zero]
  exact left_fderiv g.down v

private theorem lift_bracket (v w : GroupLieAlgebra 𝓘(ℝ, E) U.{u}) :
    coord (⁅v, w⁆ : GroupLieAlgebra 𝓘(ℝ, E) U.{u}) =
      (2 * (off v * conj (off w)).im,
        2 * I * ((ang v : ℂ) * off w - (ang w : ℂ) * off v)) := by
  let x : U.{u} := 1
  have hdown : (extChartAt 𝓘(ℝ, E) x : U.{u} → E) = ULift.down := rfl
  have hup : ((extChartAt 𝓘(ℝ, E) x).symm : E → U.{u}) = ULift.up := rfl
  have hpull (z : GroupLieAlgebra 𝓘(ℝ, E) U.{u}) :
      VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
        (ULift.up : E → U.{u}) (mulInvariantVectorField z) univ =
      (fun y : E => (field z y : TangentSpace 𝓘(ℝ, E) y)) := by
    funext y
    rw [VectorField.mpullbackWithin_apply, mfderivWithin_univ, up_mfderiv]
    change (ContinuousLinearMap.id ℝ E).inverse (mulInvariantVectorField z (ULift.up y) : E) =
      field z y
    rw [ContinuousLinearMap.inverse_id]
    exact lift_field z (ULift.up y)
  rw [GroupLieAlgebra.bracket_def, ← VectorField.mlieBracketWithin_univ]
  change coord (VectorField.mlieBracketWithin 𝓘(ℝ, E) (mulInvariantVectorField v)
    (mulInvariantVectorField w) univ x) = _
  rw [VectorField.mlieBracketWithin_apply, hdown, hup]
  rw [down_mfderiv, ModelWithCorners.range_eq_univ, preimage_univ, inter_self]
  have hx : x.down = (1 : G) := rfl
  let F (z : GroupLieAlgebra 𝓘(ℝ, E) U.{u}) : E → E :=
    fun y => VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      (ULift.up : E → U.{u}) (mulInvariantVectorField z) univ y
  have hF (z : GroupLieAlgebra 𝓘(ℝ, E) U.{u}) : F z = field z :=
    funext fun y => congrFun (hpull z) y
  change coord ((ContinuousLinearMap.id ℝ E).inverse
    (VectorField.lieBracketWithin ℝ (F v) (F w) univ x.down)) = _
  rw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    hF, hF, hx, one_eq_zero, VectorField.lieBracketWithin_univ]
  exact bracket_fields v w

private theorem lift_semisimple : OMA.S_mo_119228.HasSemisimpleLieAlgebra 3 U.{u} := by
  change LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) U.{u})
  letI : LieAlgebra.IsSimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) U.{u}) :=
    simple_of_bracket (A := GroupLieAlgebra 𝓘(ℝ, E) U.{u}) coord.toLinearEquiv lift_bracket
  infer_instance

private theorem lift_compact_eq_bot (K : Subgroup U.{u}) (hK : IsCompact (K : Set U.{u})) :
    K = ⊥ := by
  let f : U.{u} ≃* G := MulEquiv.ulift
  have hk : IsCompact (K.map f.toMonoidHom : Set G) := by
    rw [Subgroup.coe_map]
    exact hK.image liftHomeo.continuous
  have hb := compact_eq_bot _ hk
  apply le_antisymm _ bot_le
  intro g hg
  have hmem : f g ∈ K.map f.toMonoidHom := ⟨g, hg, rfl⟩
  rw [hb, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (f.injective (hmem.trans f.map_one.symm))

private theorem disprove : ¬ (type_of% @OMA.S_mo_119228.main.{u}) := by
  intro h
  haveI : PreconnectedSpace U.{u} := (inferInstance : ConnectedSpace U.{u}).toPreconnectedSpace
  haveI : Subsingleton (ConnectedComponents U.{u}) := ConnectedComponents.subsingleton
  have hf : Finite (ConnectedComponents U.{u}) := Finite.of_injective (fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)
  have heq := h (G := U.{u}) lift_semisimple hf ⊥
    (by simpa using isCompact_singleton (x := (1 : U.{u})))
    (fun L hL _ => lift_compact_eq_bot L hL)
  have hm : ULift.up (enc 1 0) ∈ Subgroup.normalizer ((⊥ : Subgroup U.{u}) : Set U.{u}) := by
    rw [Subgroup.normalizer_eq_top (H := (⊥ : Subgroup U.{u}))]
    exact Subgroup.mem_top _
  rw [heq, Subgroup.mem_bot] at hm
  exact nontrivialG (congrArg ULift.down hm)

end OMA.Cover119228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119228.main) :=
  OMA.Cover119228.disprove
