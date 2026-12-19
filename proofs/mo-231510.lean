import OMAStatements.S_mo_231510

/-!
# Volume preserving conjugacy in Hartman-Grobman theorem

Source: https://mathoverflow.net/questions/231510
Credit: @tbarton16

The Hartman-Grobman theorem gives a germ of a homeomorphism h conjugating
a C¹ diffeomorphism germ f at a fixed point x to its hyperbolic differential
Df(x). If f preserves standard volume, can h also be chosen to preserve
standard volume?

The question is stated affirmatively for every finite dimension n, with
coordinates indexed by Fin n. A diffeomorphism germ is represented by a C¹
diffeomorphism between open neighborhoods of x. Hyperbolicity means that no
complex eigenvalue of Df(x) has modulus one. Standard volume is Lebesgue
measure, and a local map preserves volume if it pushes Lebesgue measure on
its source to Lebesgue measure on its target, both restricted to those sets.

The conjugating germ is represented by a homeomorphism between open
neighborhoods of x and 0, sending x to 0. The germ identity
h ∘ f ∘ h⁻¹ = Df(x) is expressed as h(f(y)) = Df(x)(h(y)) on some open
neighborhood of x where both sides are defined.
-/

namespace Src.S_mo_231510

open MeasureTheory

abbrev Ambient (n : ℕ) := Fin n → ℝ

def PreservesVolume {n : ℕ} (e : OpenPartialHomeomorph (Ambient n) (Ambient n)) : Prop :=
  MeasurePreserving (fun y : e.source => e (y : Ambient n))
    (Measure.comap (Subtype.val : e.source → Ambient n) volume)
    (volume.restrict e.target)

def Claim : Prop :=
    ∀ (n : ℕ) (x : Ambient n)
      (f : PartialDiffeomorph (modelWithCornersSelf ℝ (Ambient n))
        (modelWithCornersSelf ℝ (Ambient n)) (Ambient n) (Ambient n) 1),
      let e := f.toOpenPartialHomeomorph
      let A := fderiv ℝ (fun y : Ambient n => e y) x
      x ∈ e.source →
      e x = x →
      PreservesVolume e →
      (∀ z : ℂ, ((LinearMap.charpoly A.toLinearMap).map (algebraMap ℝ ℂ)).IsRoot z →
        ‖z‖ ≠ 1) →
      ∃ h : OpenPartialHomeomorph (Ambient n) (Ambient n),
        x ∈ h.source ∧ h x = 0 ∧ PreservesVolume h ∧
          ∃ W : Set (Ambient n), IsOpen W ∧ x ∈ W ∧
            ∀ y ∈ W, y ∈ e.source ∧ y ∈ h.source ∧ e y ∈ h.source ∧
              h (e y) = A (h y) 

end Src.S_mo_231510

open MeasureTheory Set Src.S_mo_231510 Topology
noncomputable section

def deta (t : ℝ) : ℝ := if t = 0 then 0 else (1/100 : ℝ) / (1 + abs (Real.log t))

lemma deta_zero : deta 0 = 0 := by simp [deta]

lemma deta_nonneg (t : ℝ) : 0 ≤ deta t := by
  unfold deta
  split_ifs with h
  · exact le_rfl
  · positivity

lemma deta_le (t : ℝ) : deta t ≤ 1/100 := by
  unfold deta
  split_ifs with h
  · norm_num
  · have h1 : (1:ℝ) ≤ 1 + abs (Real.log t) := by
      have := abs_nonneg (Real.log t)
      linarith
    apply div_le_self (by norm_num) h1

lemma deta_cont_at_zero : ContinuousAt deta 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨Real.exp (-( (1/100 : ℝ) / ε)), Real.exp_pos _, ?_⟩
  intro t ht
  rw [Real.dist_0_eq_abs] at ht
  rw [deta_zero, Real.dist_0_eq_abs]
  by_cases h0 : t = 0
  · simp [h0, deta_zero, hε]
  · have habspos : 0 < abs t := abs_pos.2 h0
    have hlt : abs t < Real.exp (-( (1/100 : ℝ) / ε)) := ht
    have hlog : Real.log (abs t) < -( (1/100 : ℝ) / ε) := by
      have := Real.log_lt_log habspos hlt
      simpa using this
    rw [Real.log_abs] at hlog
    have hneglog : Real.log t < 0 := by
      have hη : (0:ℝ) < (1/100 : ℝ) / ε := by positivity
      have : -( (1/100 : ℝ) / ε) < 0 := neg_lt_zero.2 hη
      exact hlog.trans this
    have habslog : abs (Real.log t) = - Real.log t := abs_of_neg hneglog
    have hL : (1/100 : ℝ) / ε < abs (Real.log t) := by
      rw [habslog]
      linarith
    have hden : (1/100 : ℝ) / ε < 1 + abs (Real.log t) := by linarith
    have hdenpos : 0 < 1 + abs (Real.log t) := by
      have := abs_nonneg (Real.log t)
      linarith
    have hde : deta t = (1/100 : ℝ) / (1 + abs (Real.log t)) := by simp [deta, h0]
    rw [hde, abs_of_nonneg (by positivity)]
    apply (div_lt_iff₀ hdenpos).2
    have hmul := mul_lt_mul_of_pos_left hden hε
    have hη : ε * ((1/100 : ℝ) / ε) = 1/100 := by field_simp [hε.ne']
    rw [hη] at hmul
    exact hmul

lemma deta_cont : Continuous deta := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h0 : t = 0
  · simpa [h0] using deta_cont_at_zero
  · have hlog : ContinuousAt Real.log t := Real.continuousAt_log h0
    have hden : ContinuousAt (fun u => 1 + abs (Real.log u)) t := by
      exact continuousAt_const.add hlog.abs
    have hdenpos : 1 + abs (Real.log t) ≠ 0 := by
      have := abs_nonneg (Real.log t)
      linarith
    have hdiv : ContinuousAt (fun u => (1/100 : ℝ) / (1 + abs (Real.log u))) t :=
      continuousAt_const.div hden hdenpos
    -- deta agrees with this in a neighborhood of t (since t≠0)
    apply hdiv.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds h0] with u hu
    have hu' : u ≠ 0 := hu
    rw [deta, if_neg hu']

def phi (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, deta x

lemma phi_hasDerivAt (t : ℝ) : HasDerivAt phi (deta t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact deta_cont.intervalIntegrable _ _
  · exact deta_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact deta_cont.continuousAt

lemma phi_deriv : deriv phi = deta := by
  funext t
  exact (phi_hasDerivAt t).deriv

lemma phi_contDiff : ContDiff ℝ 1 phi := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (phi_hasDerivAt t).differentiableAt, by rw [phi_deriv]; exact deta_cont⟩

lemma phi_lipschitz (t : ℝ) : |phi t| ≤ (1/100 : ℝ) * |t| := by
  have hbound : ∀ x ∈ Set.uIoc (0:ℝ) t, ‖deta x‖ ≤ (1/100 : ℝ) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (deta_nonneg x)]
    exact deta_le x
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := deta) hbound
  simpa [phi, Real.norm_eq_abs, sub_zero] using h

def sfun (z : Ambient 2) : ℝ := z 0 - (1/4 : ℝ) • z 1
def Afun (z : Ambient 2) : Ambient 2 := ![(2 : ℝ) • z 0, (1/2 : ℝ) • z 1]
def Ffun (z : Ambient 2) : Ambient 2 := ![(2 : ℝ) • z 0 + phi (sfun z), (1/2 : ℝ) • z 1 + phi (sfun z)]

def slin : Ambient 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) -
    (1/4 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

def Alin : Ambient 2 →L[ℝ] Ambient 2 :=
  ContinuousLinearMap.pi (fun i => if i = 0 then
      (2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    else (1/2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))

def Flin (z : Ambient 2) : Ambient 2 →L[ℝ] Ambient 2 :=
  ContinuousLinearMap.pi (fun i => if i = 0 then
      (2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) + deta (sfun z) • slin
    else (1/2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) + deta (sfun z) • slin)

lemma slin_apply (z : Ambient 2) : slin z = sfun z - 0 := by
  simp [slin, sfun]

lemma sfun_hasFDerivAt (z : Ambient 2) : HasFDerivAt sfun slin z := by
  unfold sfun slin
  exact (hasFDerivAt_apply 0 z).sub ((hasFDerivAt_apply 1 z).const_smul (1/4 : ℝ))

lemma Afun_hasFDerivAt (z : Ambient 2) : HasFDerivAt Afun Alin z := by
  apply hasFDerivAt_pi.2
  intro i
  fin_cases i
  · dsimp [Afun, Alin]
    exact (hasFDerivAt_apply 0 z).const_smul (2 : ℝ)
  · dsimp [Afun, Alin]
    exact (hasFDerivAt_apply 1 z).const_smul (1/2 : ℝ)

lemma Ffun_hasFDerivAt (z : Ambient 2) : HasFDerivAt Ffun (Flin z) z := by
  have hphi : HasFDerivAt (fun w => phi (sfun w)) (deta (sfun z) • slin) z := by
    have h := (phi_hasDerivAt (sfun z)).hasFDerivAt.comp z (sfun_hasFDerivAt z)
    apply h.congr_fderiv
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  apply hasFDerivAt_pi.2
  intro i
  fin_cases i
  · have h := ((hasFDerivAt_apply 0 z).const_smul (2 : ℝ)).add hphi
    dsimp [Ffun, Flin]
    exact h
  · have h := ((hasFDerivAt_apply 1 z).const_smul (1/2 : ℝ)).add hphi
    dsimp [Ffun, Flin]
    exact h

lemma Ffun_fderiv (z : Ambient 2) : fderiv ℝ Ffun z = Flin z := (Ffun_hasFDerivAt z).fderiv
lemma Afun_fderiv (z : Ambient 2) : fderiv ℝ Afun z = Alin := (Afun_hasFDerivAt z).fderiv

lemma sfun_contDiff : ContDiff ℝ 1 sfun := by
  unfold sfun
  exact (contDiff_apply ℝ ℝ 0).sub ((contDiff_apply ℝ ℝ 1).const_smul (1/4 : ℝ))

lemma Afun_contDiff : ContDiff ℝ 1 Afun := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · dsimp [Afun]
    exact (contDiff_apply ℝ ℝ 0).const_smul (2 : ℝ)
  · dsimp [Afun]
    exact (contDiff_apply ℝ ℝ 1).const_smul (1/2 : ℝ)

lemma Ffun_contDiff : ContDiff ℝ 1 Ffun := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · dsimp [Ffun]
    exact ((contDiff_apply ℝ ℝ 0).const_smul (2 : ℝ)).add (phi_contDiff.comp sfun_contDiff)
  · dsimp [Ffun]
    exact ((contDiff_apply ℝ ℝ 1).const_smul (1/2 : ℝ)).add (phi_contDiff.comp sfun_contDiff)

lemma Flin_det (z : Ambient 2) : (Flin z).det = 1 := by
  let b := Pi.basisFun ℝ (Fin 2)
  change LinearMap.det (Flin z).toLinearMap = 1
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (Flin z).toLinearMap =
      !![2 + deta (sfun z), - (deta (sfun z)) / 4; deta (sfun z), 1/2 - deta (sfun z) / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.single_apply, Flin, slin,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.sub_apply, smul_apply] <;> ring
  rw [hmat, Matrix.det_fin_two]
  simp
  ring

lemma Flin_zero : Flin 0 = Alin := by
  ext v i
  fin_cases i
  · simp [Flin, Alin, sfun, deta_zero]
  · simp [Flin, Alin, sfun, deta_zero]

lemma Alin_charpoly : LinearMap.charpoly Alin.toLinearMap =
    (Polynomial.X - Polynomial.C (2:ℝ)) * (Polynomial.X - Polynomial.C (1/2:ℝ)) := by
  let b := Pi.basisFun ℝ (Fin 2)
  have hcp : LinearMap.charpoly Alin.toLinearMap =
      (LinearMap.toMatrix b b Alin.toLinearMap).charpoly := (LinearMap.charpoly_toMatrix Alin.toLinearMap b).symm
  rw [hcp]
  have hmat : LinearMap.toMatrix b b Alin.toLinearMap = Matrix.diagonal ![(2:ℝ), 1/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, Flin, Alin, Matrix.diagonal]
  rw [hmat, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp

lemma Alin_hyperbolic (z : ℂ) (hz : ((LinearMap.charpoly Alin.toLinearMap).map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ ≠ 1 := by
  rw [Alin_charpoly] at hz
  have hmap : (((Polynomial.X - Polynomial.C (2:ℝ)) * (Polynomial.X - Polynomial.C (1/2:ℝ))).map (algebraMap ℝ ℂ)).IsRoot z := hz
  have hfact : ((Polynomial.X - Polynomial.C (2:ℂ)) * (Polynomial.X - Polynomial.C (1/2:ℂ))).IsRoot z := by
    simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hmap
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at hfact
  rcases hfact with h|h
  · have hz2 : z = 2 := by
      have := sub_eq_zero.1 (by simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h)
      simpa using this
    rw [hz2]
    norm_num
  · have hz2 : z = 1/2 := by
      have := sub_eq_zero.1 (by simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h)
      simpa using this
    rw [hz2]
    norm_num

lemma pv_of_det_one {n : ℕ} (e : OpenPartialHomeomorph (Ambient n) (Ambient n))
    (hf : ∀ x ∈ e.source, HasFDerivWithinAt (fun y : Ambient n => e y) (fderiv ℝ (fun y : Ambient n => e y) x) e.source x)
    (hinj : Set.InjOn (fun y : Ambient n => e y) e.source)
    (hdet : ∀ x ∈ e.source, |(fderiv ℝ (fun y : Ambient n => e y) x).det| = 1) :
    Src.S_mo_231510.PreservesVolume e := by
  classical
  unfold Src.S_mo_231510.PreservesVolume
  have hs : MeasurableSet e.source := e.open_source.measurableSet
  let g : Ambient n → Ambient n →L[ℝ] Ambient n := fun x => if x ∈ e.source then fderiv ℝ (fun y : Ambient n => e y) x else ContinuousLinearMap.id ℝ (Ambient n)
  have hg : ∀ x ∈ e.source, HasFDerivWithinAt (fun y : Ambient n => e y) (g x) e.source x := by
    intro x hx; simpa [g, hx] using hf x hx
  have hdet' : ∀ x, |(g x).det| = 1 := by
    intro x; by_cases hx : x ∈ e.source
    · simpa [g, hx] using hdet x hx
    · have hid : (ContinuousLinearMap.id ℝ (Ambient n)).det = 1 := by
        change LinearMap.det (ContinuousLinearMap.id ℝ (Ambient n)).toLinearMap = 1
        rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
      simp [g, hx, hid]
  have h := restrict_map_withDensity_abs_det_fderiv_eq_addHaar (μ := volume) (f := fun y : Ambient n => e y) (f' := g) hs hg hinj
  have hd : (fun x => ENNReal.ofReal |(g x).det|) = fun _ => 1 := by
    funext x; simp [hdet' x]
  have hd1 : (fun _ : Ambient n => (1 : ENNReal)) = 1 := rfl
  rw [hd, hd1, withDensity_one] at h
  have him : (fun y : Ambient n => e y) '' e.source = e.target := e.image_source_eq_target
  rw [him] at h
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun y : e.source => e y) :=
      continuousOn_iff_continuous_domRestrict.1 e.continuousOn_toFun
    exact hcont.measurable
  · have hfun : (fun y : e.source => e y) = e.source.domRestrict (fun y => e y) := rfl
    rw [hfun]
    exact h


lemma Alin_det : Alin.det = 1 := by
  have := Flin_det 0
  rw [Flin_zero] at this
  exact this

lemma Alin_det_ne_zero : Alin.det ≠ 0 := by
  rw [Alin_det]
  norm_num

noncomputable def fEquiv : Ambient 2 ≃L[ℝ] Ambient 2 :=
  Alin.toContinuousLinearEquivOfDetNeZero Alin_det_ne_zero

lemma fEquiv_coe : (fEquiv : Ambient 2 →L[ℝ] Ambient 2) = Alin := by
  exact ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero Alin Alin_det_ne_zero

noncomputable def fIFT : OpenPartialHomeomorph (Ambient 2) (Ambient 2) :=
  (Ffun_contDiff.contDiffAt).toOpenPartialHomeomorph Ffun
    (by
      have h := Ffun_hasFDerivAt 0
      rw [Flin_zero] at h
      have hc : (fEquiv : Ambient 2 →L[ℝ] Ambient 2) = Alin := fEquiv_coe
      rw [← hc] at h
      exact h)
    (by norm_num)

lemma fIFT_coe : (fIFT : Ambient 2 → Ambient 2) = Ffun := by
  exact ContDiffAt.toOpenPartialHomeomorph_coe _ _ _

lemma fIFT_source : 0 ∈ fIFT.source := by
  exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

lemma Ffun_zero : Ffun 0 = 0 := by
  ext i
  fin_cases i <;> simp [Ffun, sfun, phi]

lemma fIFT_zero : fIFT 0 = 0 := by
  rw [fIFT_coe]
  exact Ffun_zero

lemma fIFT_eventuallyEq (x : Ambient 2) (hx : x ∈ fIFT.source) : fIFT =ᶠ[𝓝 x] Ffun := by
  apply Set.EqOn.eventuallyEq_of_mem _ (fIFT.open_source.mem_nhds hx)
  intro y hy
  rw [fIFT_coe]

lemma fIFT_contDiffAt (x : Ambient 2) (hx : x ∈ fIFT.source) : ContDiffAt ℝ 1 fIFT x := by
  apply (Ffun_contDiff.contDiffAt).congr_of_eventuallyEq
  exact fIFT_eventuallyEq x hx

lemma fIFT_hasFDerivAt (x : Ambient 2) (hx : x ∈ fIFT.source) :
    HasFDerivAt fIFT (Flin x) x := by
  apply (Ffun_hasFDerivAt x).congr_of_eventuallyEq
  exact fIFT_eventuallyEq x hx

noncomputable def fPD : PartialDiffeomorph (modelWithCornersSelf ℝ (Ambient 2))
    (modelWithCornersSelf ℝ (Ambient 2)) (Ambient 2) (Ambient 2) 1 where
  toPartialEquiv := fIFT.toPartialEquiv
  open_source := fIFT.open_source
  open_target := fIFT.open_target
  contMDiffOn_toFun := by
    apply ContDiffOn.contMDiffOn
    intro x hx
    exact (fIFT_contDiffAt x hx).contDiffWithinAt
  contMDiffOn_invFun := by
    apply ContDiffOn.contMDiffOn
    intro y hy
    let z := fIFT.symm y
    have hzy : z ∈ fIFT.source := fIFT.map_target hy
    have hdet : (Flin z).det ≠ 0 := by
      rw [Flin_det z]
      norm_num
    let ez := (Flin z).toContinuousLinearEquivOfDetNeZero hdet
    have hez : (ez : Ambient 2 →L[ℝ] Ambient 2) = Flin z :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (Flin z) hdet
    have hde : HasFDerivAt fIFT (ez : Ambient 2 →L[ℝ] Ambient 2) z := by
      rw [hez]
      exact fIFT_hasFDerivAt z hzy
    have hcd : ContDiffAt ℝ 1 fIFT z := fIFT_contDiffAt z hzy
    exact (fIFT.contDiffAt_symm hy hde hcd).contDiffWithinAt

lemma fPD_toOpenPartialHomeomorph : fPD.toOpenPartialHomeomorph = fIFT := rfl

lemma fPD_source : 0 ∈ fPD.toOpenPartialHomeomorph.source := by
  rw [fPD_toOpenPartialHomeomorph]
  exact fIFT_source

lemma fPD_zero : fPD.toOpenPartialHomeomorph 0 = 0 := by
  rw [fPD_toOpenPartialHomeomorph]
  exact fIFT_zero

lemma fPD_fderiv (x : Ambient 2) (hx : x ∈ fPD.toOpenPartialHomeomorph.source) :
    fderiv ℝ (fun y => fPD.toOpenPartialHomeomorph y) x = Flin x := by
  have hx' : x ∈ fIFT.source := by simpa [fPD_toOpenPartialHomeomorph] using hx
  have heq : (fun y => fPD.toOpenPartialHomeomorph y) =ᶠ[𝓝 x] Ffun := by
    simpa [fPD_toOpenPartialHomeomorph] using fIFT_eventuallyEq x hx'
  rw [heq.fderiv_eq, Ffun_fderiv]

lemma fPD_hasFDerivWithinAt (x : Ambient 2) (hx : x ∈ fPD.toOpenPartialHomeomorph.source) :
    HasFDerivWithinAt (fun y => fPD.toOpenPartialHomeomorph y)
      (fderiv ℝ (fun y => fPD.toOpenPartialHomeomorph y) x) fPD.toOpenPartialHomeomorph.source x := by
  rw [fPD_fderiv x hx]
  apply HasFDerivAt.hasFDerivWithinAt
  have hx' : x ∈ fIFT.source := by simpa [fPD_toOpenPartialHomeomorph] using hx
  simpa [fPD_toOpenPartialHomeomorph] using fIFT_hasFDerivAt x hx'

lemma fPD_preservesVolume : PreservesVolume fPD.toOpenPartialHomeomorph := by
  apply pv_of_det_one
  · intro x hx
    exact fPD_hasFDerivWithinAt x hx
  · exact fPD.toOpenPartialHomeomorph.injOn
  · intro x hx
    rw [fPD_fderiv x hx, Flin_det x]
    norm_num

lemma fPD_A : fderiv ℝ (fun y => fPD.toOpenPartialHomeomorph y) 0 = Alin := by
  rw [fPD_fderiv 0 fPD_source, Flin_zero]

lemma fPD_hyperbolic (z : ℂ)
    (hz : ((LinearMap.charpoly (fderiv ℝ (fun y => fPD.toOpenPartialHomeomorph y) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ ≠ 1 := by
  rw [fPD_A] at hz
  exact Alin_hyperbolic z hz

lemma phi_mvt {a b : ℝ} (h : a < b) : ∃ c ∈ Ioo a b, deta c = (phi b - phi a) / (b - a) := by
  have hfc : ContinuousOn phi (Icc a b) := phi_contDiff.continuous.continuousOn
  have hfd : DifferentiableOn ℝ phi (Ioo a b) :=
    fun x _ => (phi_hasDerivAt x).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope phi h hfc hfd
  exact ⟨c, hc, by simpa [phi_deriv] using hcd⟩

lemma phi_mvt_ne {a b : ℝ} (h : a ≠ b) : ∃ c ∈ Set.uIoo a b, deta c = (phi b - phi a) / (b - a) := by
  rcases lt_or_gt_of_ne h with hab | hab
  · obtain ⟨c, hc, hcd⟩ := phi_mvt hab
    exact ⟨c, by simpa [Set.uIoo_of_le hab.le] using hc, hcd⟩
  · obtain ⟨c, hc, hcd⟩ := phi_mvt hab
    refine ⟨c, by simpa [Set.uIoo_of_ge hab.le] using hc, ?_⟩
    have hne : a - b ≠ 0 := sub_ne_zero.2 (ne_of_gt hab)
    have hne' : b - a ≠ 0 := sub_ne_zero.2 (ne_of_lt hab)
    field_simp [hne, hne'] at hcd ⊢
    linarith

lemma loc_step (z : Ambient 2) (hxy : (1/8 : ℝ) * |z 1| ≤ |z 0|) :
    (3/2 : ℝ) * |z 0| ≤ |Ffun z 0| ∧ (1/8 : ℝ) * |Ffun z 1| ≤ |Ffun z 0| := by
  have hsabs : |sfun z| ≤ 3 * |z 0| := by
    unfold sfun
    have h1 : |(1/4 : ℝ) • z 1| = (1/4 : ℝ) * |z 1| := by
      rw [smul_eq_mul, abs_mul]
      norm_num
    have htri := abs_sub (z 0) ((1/4 : ℝ) • z 1)
    rw [h1] at htri
    have h2 : (1/4 : ℝ) * |z 1| ≤ 2 * |z 0| := by
      have : |z 1| ≤ 8 * |z 0| := by nlinarith
      nlinarith
    linarith
  have hphi : |phi (sfun z)| ≤ (3/100 : ℝ) * |z 0| := by
    have := phi_lipschitz (sfun z)
    have h3 : (1/100 : ℝ) * |sfun z| ≤ (1/100 : ℝ) * (3 * |z 0|) :=
      mul_le_mul_of_nonneg_left hsabs (by norm_num)
    linarith
  have hx0 : Ffun z 0 = 2 * z 0 + phi (sfun z) := by simp [Ffun, smul_eq_mul]
  have hy0 : Ffun z 1 = (1/2 : ℝ) * z 1 + phi (sfun z) := by simp [Ffun, smul_eq_mul]
  have hxlower : (197/100 : ℝ) * |z 0| ≤ |Ffun z 0| := by
    rw [hx0]
    have habs : |2 * z 0| = 2 * |z 0| := by rw [abs_mul]; norm_num
    have h := abs_sub_abs_le_abs_add (2 * z 0) (phi (sfun z))
    rw [habs] at h
    -- h : 2|x| - |φ| ≤ |2x + φ|
    have hphi' : |phi (sfun z)| ≤ (3/100 : ℝ) * |z 0| := hphi
    linarith
  have hx : (3/2 : ℝ) * |z 0| ≤ |Ffun z 0| := by
    have : (3/2 : ℝ) * |z 0| ≤ (197/100 : ℝ) * |z 0| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      norm_num
    exact this.trans hxlower
  refine ⟨hx, ?_⟩
  have hyupper : |Ffun z 1| ≤ (403/100 : ℝ) * |z 0| := by
    rw [hy0]
    have htri := abs_add_le ((1/2 : ℝ) * z 1) (phi (sfun z))
    have habs : |(1/2 : ℝ) * z 1| = (1/2 : ℝ) * |z 1| := by rw [abs_mul]; norm_num
    rw [habs] at htri
    have h1 : (1/2 : ℝ) * |z 1| ≤ 4 * |z 0| := by
      have : |z 1| ≤ 8 * |z 0| := by nlinarith
      nlinarith
    linarith
  -- (1/8)|y'| ≤ (1/8)(403/100)|x| = 403/800 |x| ≤ 3/2 |x| ≤ |x'|
  have h18 : (1/8 : ℝ) * |Ffun z 1| ≤ (1/8 : ℝ) * ((403/100 : ℝ) * |z 0|) :=
    mul_le_mul_of_nonneg_left hyupper (by norm_num)
  have h2 : (1/8 : ℝ) * ((403/100 : ℝ) * |z 0|) ≤ (3/2 : ℝ) * |z 0| := by
    have hc : (1/8 : ℝ) * (403/100 : ℝ) ≤ 3/2 := by norm_num
    calc (1/8 : ℝ) * ((403/100 : ℝ) * |z 0|) = ((1/8 : ℝ) * (403/100 : ℝ)) * |z 0| := by ring
      _ ≤ (3/2 : ℝ) * |z 0| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  exact (h18.trans h2).trans hx

lemma loc_exp (z : Ambient 2) (j d : ℕ)
    (hxy : (1/8 : ℝ) * |(Ffun^[j] z) 1| ≤ |(Ffun^[j] z) 0|) :
    (3/2 : ℝ)^d * |(Ffun^[j] z) 0| ≤ |(Ffun^[j+d] z) 0| ∧
      (1/8 : ℝ) * |(Ffun^[j+d] z) 1| ≤ |(Ffun^[j+d] z) 0| := by
  induction d with
  | zero => simpa using hxy
  | succ d ih =>
      obtain ⟨he, hc⟩ := ih
      have hs := loc_step (Ffun^[j+d] z) hc
      have hidx : j + (d+1) = (j+d).succ := by omega
      have hiter : Ffun^[j+(d+1)] z = Ffun (Ffun^[j+d] z) := by
        rw [hidx, Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · calc (3/2 : ℝ)^(d+1) * |(Ffun^[j] z) 0| = (3/2 : ℝ) * ((3/2 : ℝ)^d * |(Ffun^[j] z) 0|) := by ring
          _ ≤ (3/2 : ℝ) * |(Ffun^[j+d] z) 0| := mul_le_mul_of_nonneg_left he (by norm_num)
          _ ≤ |Ffun (Ffun^[j+d] z) 0| := hs.1
          _ = |(Ffun^[j+(d+1)] z) 0| := by rw [hiter]
      · rw [hiter]
        exact hs.2

lemma loc_lemma (z : Ambient 2) (r : ℝ) (k j : ℕ) (hjk : j ≤ k)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r) :
    |(Ffun^[j] z) 0| ≤ (1/8 : ℝ) * |(Ffun^[j] z) 1| + (2/3 : ℝ)^(k-j) * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hR j hjk 0)
  by_cases hxy : (1/8 : ℝ) * |(Ffun^[j] z) 1| ≤ |(Ffun^[j] z) 0|
  · obtain ⟨he, _⟩ := loc_exp z j (k-j) hxy
    have hidx : j + (k-j) = k := Nat.add_sub_of_le hjk
    rw [hidx] at he
    have hfinal : |(Ffun^[k] z) 0| ≤ r := hR k le_rfl 0
    have hle : (3/2 : ℝ)^(k-j) * |(Ffun^[j] z) 0| ≤ r := he.trans hfinal
    have hpow : 0 < (3/2 : ℝ)^(k-j) := by positivity
    have hdiv : |(Ffun^[j] z) 0| ≤ r / (3/2 : ℝ)^(k-j) := by
      apply (le_div_iff₀ hpow).2
      simpa [mul_comm] using hle
    have hdeq : r / (3/2 : ℝ)^(k-j) = (2/3 : ℝ)^(k-j) * r := by
      rw [div_pow, div_eq_mul_inv, inv_div, mul_comm, ← div_pow]
    have hbound : |(Ffun^[j] z) 0| ≤ (2/3 : ℝ)^(k-j) * r := by simpa [hdeq] using hdiv
    exact hbound.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg _)))
  · exact (le_of_lt (lt_of_not_ge hxy)).trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by norm_num) _) hr))

lemma tail_le (z : Ambient 2) (r σ : ℝ) (k J i : ℕ) (hi : i ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ) :
    (2/3 : ℝ)^(k-i) * r ≤ (1/16) * (1/4)^i * σ := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hR 0 (Nat.zero_le k) 0)
  have h1 : (2/3 : ℝ)^(k-i) ≤ (2/3 : ℝ)^(k-J) := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    omega
  have h2 : (1/4 : ℝ)^J ≤ (1/4 : ℝ)^i := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  have h3 : (2/3 : ℝ)^(k-i) * r ≤ (2/3 : ℝ)^(k-J) * r :=
    mul_le_mul_of_nonneg_right h1 hr
  have h4 : (1/16 : ℝ) * (1/4 : ℝ)^J * σ ≤ (1/16 : ℝ) * (1/4 : ℝ)^i * σ := by
    have hσ : 0 ≤ σ := by
      -- σ could be negative? htail with nonneg LHS gives RHS nonneg; but need σ≥0
      by_contra hσ
      have hneg : (1/16 : ℝ) * (1/4 : ℝ)^J * σ < 0 := by
        have hp : 0 < (1/4 : ℝ)^J := by positivity
        have := mul_pos (mul_pos (by norm_num : (0:ℝ)<1/16) hp) (neg_pos.2 (lt_of_not_ge hσ))
        linarith
      have hnn : 0 ≤ (2/3 : ℝ)^(k-J) * r := mul_nonneg (pow_nonneg (by norm_num) _) hr
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hσ
  exact (h3.trans htail).trans h4

lemma distortion_step (z : Ambient 2) (r σ : ℝ) (k J i : ℕ) (hJ : J ≤ k) (hi : i ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hy_i : (1/4 : ℝ)^i * σ ≤ |(Ffun^[i] z) 1|) :
    |(Ffun^[i] z) 0| ≤ (3/16 : ℝ) * |(Ffun^[i] z) 1| ∧
    (1/16 : ℝ) * |(Ffun^[i] z) 1| ≤ |sfun (Ffun^[i] z)| ∧
    |sfun (Ffun^[i] z)| ≤ |(Ffun^[i] z) 1| ∧
    (1/4 : ℝ)^(i+1) * σ ≤ |(Ffun^[i+1] z) 1| := by
  have htail_i := tail_le z r σ k J i hi hR htail
  have hloc := loc_lemma z r k i (le_trans hi hJ) hR
  have htail_y : (1/16 : ℝ) * (1/4 : ℝ)^i * σ ≤ (1/16 : ℝ) * |(Ffun^[i] z) 1| := by
    have := mul_le_mul_of_nonneg_left hy_i (by norm_num : (0:ℝ) ≤ 1/16)
    simpa [mul_assoc] using this
  have hx : |(Ffun^[i] z) 0| ≤ (3/16 : ℝ) * |(Ffun^[i] z) 1| := by
    have h1 : (2/3 : ℝ)^(k-i) * r ≤ (1/16 : ℝ) * |(Ffun^[i] z) 1| := htail_i.trans htail_y
    linarith [hloc, h1]
  have hsdef : sfun (Ffun^[i] z) = (Ffun^[i] z) 0 - (1/4 : ℝ) * (Ffun^[i] z) 1 := by
    simp [sfun, smul_eq_mul]
  have habs4 : |(1/4 : ℝ) * (Ffun^[i] z) 1| = (1/4 : ℝ) * |(Ffun^[i] z) 1| := by
    rw [abs_mul]
    norm_num
  have hslow : (1/16 : ℝ) * |(Ffun^[i] z) 1| ≤ |sfun (Ffun^[i] z)| := by
    have h := abs_sub_abs_le_abs_sub ((1/4 : ℝ) * (Ffun^[i] z) 1) ((Ffun^[i] z) 0)
    rw [habs4] at h
    have hcomm : |(1/4 : ℝ) * (Ffun^[i] z) 1 - (Ffun^[i] z) 0| = |sfun (Ffun^[i] z)| := by
      rw [hsdef, abs_sub_comm]
    rw [hcomm] at h
    have hy0 : 0 ≤ |(Ffun^[i] z) 1| := abs_nonneg _
    linarith
  have hsup : |sfun (Ffun^[i] z)| ≤ |(Ffun^[i] z) 1| := by
    rw [hsdef]
    have h := abs_sub ((Ffun^[i] z) 0) ((1/4 : ℝ) * (Ffun^[i] z) 1)
    rw [habs4] at h
    have hy0 : 0 ≤ |(Ffun^[i] z) 1| := abs_nonneg _
    linarith
  have hynext : (1/4 : ℝ)^(i+1) * σ ≤ |(Ffun^[i+1] z) 1| := by
    have hiter : Ffun^[i+1] z = Ffun (Ffun^[i] z) := Function.iterate_succ_apply' Ffun i z
    have hFy : Ffun (Ffun^[i] z) 1 = (1/2 : ℝ) * (Ffun^[i] z) 1 + phi (sfun (Ffun^[i] z)) := by
      simp [Ffun, smul_eq_mul]
    have hphi : |phi (sfun (Ffun^[i] z))| ≤ (1/100 : ℝ) * |(Ffun^[i] z) 1| := by
      have := phi_lipschitz (sfun (Ffun^[i] z))
      have h1 : (1/100 : ℝ) * |sfun (Ffun^[i] z)| ≤ (1/100 : ℝ) * |(Ffun^[i] z) 1| :=
        mul_le_mul_of_nonneg_left hsup (by norm_num)
      linarith
    have h := abs_sub_abs_le_abs_add ((1/2 : ℝ) * (Ffun^[i] z) 1) (phi (sfun (Ffun^[i] z)))
    have habs2 : |(1/2 : ℝ) * (Ffun^[i] z) 1| = (1/2 : ℝ) * |(Ffun^[i] z) 1| := by
      rw [abs_mul]
      norm_num
    rw [habs2] at h
    have hge : (1/4 : ℝ) * |(Ffun^[i] z) 1| ≤ |Ffun (Ffun^[i] z) 1| := by
      rw [hFy]
      have hy0 : 0 ≤ |(Ffun^[i] z) 1| := abs_nonneg _
      linarith
    have hpow : (1/4 : ℝ)^(i+1) * σ = (1/4 : ℝ) * ((1/4 : ℝ)^i * σ) := by ring
    have hmul := mul_le_mul_of_nonneg_left hy_i (by norm_num : (0:ℝ) ≤ 1/4)
    rw [hiter]
    linarith
  exact ⟨hx, hslow, hsup, hynext⟩

lemma distortion (z : Ambient 2) (r σ : ℝ) (k J j : ℕ) (hJ : J ≤ k) (hj : j ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hout : σ ≤ |z 1|) :
    (1/4 : ℝ)^j * σ ≤ |(Ffun^[j] z) 1| ∧
    |(Ffun^[j] z) 0| ≤ (3/16 : ℝ) * |(Ffun^[j] z) 1| ∧
    (1/16 : ℝ) * |(Ffun^[j] z) 1| ≤ |sfun (Ffun^[j] z)| ∧
    |sfun (Ffun^[j] z)| ≤ |(Ffun^[j] z) 1| := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have hy0 : (1/4 : ℝ)^0 * σ ≤ |(Ffun^[0] z) 1| := by simpa using hout
      have hstep := distortion_step z r σ k J 0 hJ (Nat.zero_le J) hR htail hy0
      exact ⟨hy0, hstep.1, hstep.2.1, hstep.2.2.1⟩
  | succ j ih =>
      intro hj
      have hj' : j ≤ J := le_trans (Nat.le_succ j) hj
      have ih' := ih hj'
      have hstep_j := distortion_step z r σ k J j hJ hj' hR htail ih'.1
      have hy_next : (1/4 : ℝ)^(j+1) * σ ≤ |(Ffun^[j+1] z) 1| := hstep_j.2.2.2
      have hstep_next := distortion_step z r σ k J (j+1) hJ hj hR htail hy_next
      exact ⟨hy_next, hstep_next.1, hstep_next.2.1, hstep_next.2.2.1⟩

def Dconst (σ : ℝ) : ℝ := max (Real.log (16/σ)) (Real.log 4)

lemma deta_lower_of_abs_ge (s : ℝ) (σ : ℝ) (j : ℕ) (hs8 : |s| ≤ 1/8)
    (hσ : 0 < σ) (hσ8 : σ ≤ 1/8)
    (ha : (1/16 : ℝ) * ((1/4 : ℝ)^j * σ) ≤ |s|) :
    (1/100 : ℝ) / ((Dconst σ + 1) * ((j : ℝ) + 1)) ≤ deta s := by
  set a := (1/16 : ℝ) * ((1/4 : ℝ)^j * σ)
  have ha_pos : 0 < a := by
    exact mul_pos (by norm_num) (mul_pos (pow_pos (by norm_num) j) hσ)
  have hs_pos : 0 < |s| := lt_of_lt_of_le ha_pos ha
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, abs_zero] at hs_pos
    exact lt_irrefl 0 hs_pos
  have hlog : Real.log (1/|s|) ≤ Real.log (1/a) := by
    apply Real.log_le_log (by positivity)
    exact one_div_le_one_div_of_le ha_pos ha
  have hp4 : (1/4 : ℝ)^j = 1/(4^j) := by rw [div_pow, one_pow]
  have ha_eq : a = σ / (16 * 4^j) := by
    dsimp [a]
    rw [hp4]
    field_simp
  have h1a : 1/a = (16/σ) * 4^j := by
    rw [ha_eq]
    field_simp [hσ.ne']
  have hlog_a : Real.log (1/a) = Real.log (16/σ) + (j : ℝ) * Real.log 4 := by
    rw [h1a]
    rw [Real.log_mul (div_ne_zero (by norm_num) hσ.ne') (pow_ne_zero j (by norm_num))]
    rw [Real.log_pow]
  have hC1 : Real.log (16/σ) ≤ Dconst σ := le_max_left _ _
  have hC2 : Real.log 4 ≤ Dconst σ := le_max_right _ _
  have hj0 : (0:ℝ) ≤ j := by positivity
  have hjC : (j : ℝ) * Real.log 4 ≤ (j : ℝ) * Dconst σ :=
    mul_le_mul_of_nonneg_left hC2 hj0
  have hC : Real.log (1/a) ≤ Dconst σ * ((j : ℝ) + 1) := by
    rw [hlog_a]
    calc Real.log (16/σ) + (j : ℝ) * Real.log 4 ≤ Dconst σ + (j : ℝ) * Dconst σ := add_le_add hC1 hjC
      _ = Dconst σ * ((j : ℝ) + 1) := by ring
  have hlog_le : Real.log (1/|s|) ≤ Dconst σ * ((j : ℝ) + 1) := hlog.trans hC
  have hlt : |s| < 1 := lt_of_le_of_lt hs8 (by norm_num)
  have hlogneg : Real.log s < 0 := by
    have h := Real.log_neg hs_pos hlt
    rwa [Real.log_abs] at h
  have hlog_abs : abs (Real.log s) = Real.log (1/|s|) := by
    have habs : abs (Real.log s) = - Real.log s := abs_of_neg hlogneg
    have hinv : Real.log (1/|s|) = - Real.log s := by
      rw [one_div, Real.log_inv, Real.log_abs]
    rw [habs, hinv]
  have h16 : 1 < 16/σ := by
    rw [lt_div_iff₀ hσ]
    linarith
  have hlog16 : 0 < Real.log (16/σ) := Real.log_pos h16
  have hCpos : 0 < Dconst σ := lt_of_lt_of_le hlog16 hC1
  have hden_le : 1 + abs (Real.log s) ≤ (Dconst σ + 1) * ((j : ℝ) + 1) := by
    rw [hlog_abs]
    have h1 : 1 + Dconst σ * ((j : ℝ) + 1) ≤ (Dconst σ + 1) * ((j : ℝ) + 1) := by
      nlinarith
    exact (add_le_add_right hlog_le 1).trans h1
  have hden_pos : 0 < 1 + abs (Real.log s) := by
    have := abs_nonneg (Real.log s)
    linarith
  have hD_pos : 0 < (Dconst σ + 1) * ((j : ℝ) + 1) := by
    have : 0 < (j : ℝ) + 1 := by positivity
    exact mul_pos (by linarith) this
  have hdeta : deta s = (1/100 : ℝ) / (1 + abs (Real.log s)) := by
    simp [deta, hs0]
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/100) hden_pos hden_le
  rw [hdeta]
  exact hdiv

lemma s_abs_lower (z : Ambient 2) (r σ : ℝ) (k J j : ℕ) (hJ : J ≤ k) (hj : j ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hout : σ ≤ |z 1|) :
    (1/16 : ℝ) * ((1/4 : ℝ)^j * σ) ≤ |sfun (Ffun^[j] z)| := by
  obtain ⟨hy, hx, hslow, hsup⟩ := distortion z r σ k J j hJ hj hR htail hout
  have h1 : (1/16 : ℝ) * ((1/4 : ℝ)^j * σ) ≤ (1/16 : ℝ) * |(Ffun^[j] z) 1| :=
    mul_le_mul_of_nonneg_left hy (by norm_num)
  exact h1.trans hslow

lemma abs_le_of_mem_uIoo {sp sq c : ℝ} (hc : c ∈ Set.uIoo sp sq) : |c| ≤ max |sp| |sq| := by
  dsimp [Set.uIoo] at hc
  rcases le_total sp sq with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hc
    exact abs_le_max_abs_abs hc.1.le hc.2.le
  · rw [min_eq_right hle, max_eq_left hle] at hc
    have h := abs_le_max_abs_abs hc.1.le hc.2.le
    rwa [max_comm] at h

lemma delta_lower (z : Ambient 2) (r σ : ℝ) (k J j : ℕ) (hr8 : r ≤ 1/8)
    (hσ : 0 < σ) (hσr : σ ≤ r) (hJ : J ≤ k) (hj : j ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hout : σ ≤ |z 1|) :
    (1/100 : ℝ) / ((Dconst σ + 1) * ((j : ℝ) + 1)) ≤ deta (sfun (Ffun^[j] z)) := by
  obtain ⟨hy, hx, hslow, hsup⟩ := distortion z r σ k J j hJ hj hR htail hout
  have hR_j : ∀ l, |(Ffun^[j] z) l| ≤ r := fun l => hR j (le_trans hj hJ) l
  have hy_r : |(Ffun^[j] z) 1| ≤ r := hR_j 1
  have hs_r : |sfun (Ffun^[j] z)| ≤ r := hsup.trans hy_r
  have hs_8 : |sfun (Ffun^[j] z)| ≤ 1/8 := hs_r.trans hr8
  have hσ8 : σ ≤ 1/8 := hσr.trans hr8
  exact deta_lower_of_abs_ge _ _ _ hs_8 hσ hσ8 (s_abs_lower z r σ k J j hJ hj hR htail hout)

lemma deta_neg (t : ℝ) : deta (-t) = deta t := by
  by_cases h : t = 0
  · simp [h, deta_zero]
  · have hneg : -t ≠ 0 := neg_ne_zero.2 h
    simp [deta, h, hneg, Real.log_neg_eq_log]

lemma phi_neg (t : ℝ) : phi (-t) = - phi t := by
  have hg : Differentiable ℝ (fun u => phi (-u) + phi u) := by
    exact ((phi_contDiff.differentiable (by norm_num)).comp differentiable_neg).add
      (phi_contDiff.differentiable (by norm_num))
  have hderiv : ∀ u, deriv (fun u => phi (-u) + phi u) u = 0 := by
    intro u
    have h1 : deriv (fun u => phi (-u)) u = - deta (-u) := by
      rw [deriv_comp_neg, phi_deriv]
    have h2 : deriv phi u = deta u := by rw [phi_deriv]
    have h3 := deriv_add
      ((phi_contDiff.differentiable (by norm_num)).comp differentiable_neg).differentiableAt
      (phi_contDiff.differentiable (by norm_num)).differentiableAt (f := fun u => phi (-u)) (g := phi) (x := u)
    have h3' : deriv (fun u => phi (-u) + phi u) u = deriv (fun u => phi (-u)) u + deriv phi u := by
      exact h3
    rw [h3', h1, h2, deta_neg]
    ring
  have hc := is_const_of_deriv_eq_zero hg hderiv t 0
  have h0 : phi (-0 : ℝ) + phi 0 = 0 := by simp [phi]
  rw [h0] at hc
  linarith

lemma Ffun_neg (z : Ambient 2) : Ffun (-z) = - Ffun z := by
  have hs : sfun (-z) = - sfun z := by dsimp [sfun]; ring
  ext i
  fin_cases i <;> simp [Ffun, hs, phi_neg, add_comm]

lemma Ffun_iterate_neg (j : ℕ) (z : Ambient 2) : Ffun^[j] (-z) = - Ffun^[j] z := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply' Ffun j (-z), ih, Ffun_neg, ← Function.iterate_succ_apply' Ffun j z]

lemma y_sign_pos (z : Ambient 2) (r σ : ℝ) (k J j : ℕ) (hJ : J ≤ k) (hj : j ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hσ : 0 < σ) (hout : σ ≤ z 1) : 0 < (Ffun^[j] z) 1 := by
  revert hj
  induction j with
  | zero => intro hj; exact hσ.trans_le hout
  | succ j ih =>
      intro hj
      have hj' : j ≤ J := le_trans (Nat.le_succ j) hj
      have ihy : 0 < (Ffun^[j] z) 1 := ih hj'
      have hdist := distortion z r σ k J j hJ hj' hR htail (le_trans hout (le_abs_self (z 1)))
      obtain ⟨hy, hx, hslow, hsup⟩ := hdist
      have habs : |(Ffun^[j] z) 1| = (Ffun^[j] z) 1 := abs_of_pos ihy
      have hs : |sfun (Ffun^[j] z)| ≤ (Ffun^[j] z) 1 := by
        rw [← habs]
        exact hsup
      have hphi : |phi (sfun (Ffun^[j] z))| ≤ (1/100 : ℝ) * (Ffun^[j] z) 1 := by
        have := phi_lipschitz (sfun (Ffun^[j] z))
        have h1 : (1/100 : ℝ) * |sfun (Ffun^[j] z)| ≤ (1/100 : ℝ) * (Ffun^[j] z) 1 :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
        linarith
      have hFy : (Ffun^[j+1] z) 1 = (1/2 : ℝ) * (Ffun^[j] z) 1 + phi (sfun (Ffun^[j] z)) := by
        rw [Function.iterate_succ_apply']
        simp [Ffun, smul_eq_mul]
      have hneg := neg_abs_le (phi (sfun (Ffun^[j] z)))
      rw [hFy]
      linarith

lemma y_sign_neg (z : Ambient 2) (r σ : ℝ) (k J j : ℕ) (hJ : J ≤ k) (hj : j ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] (-z)) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hσ : 0 < σ) (hout : z 1 ≤ -σ) : (Ffun^[j] z) 1 < 0 := by
  have hpos := y_sign_pos (-z) r σ k J j hJ hj hR htail hσ (by simpa using neg_le_neg hout)
  have := Ffun_iterate_neg j z
  -- (Ffun^[j] (-z)) 1 = - (Ffun^[j] z) 1
  have h1 : (Ffun^[j] (-z)) 1 = - (Ffun^[j] z) 1 := by
    rw [this]
    rfl
  rw [h1] at hpos
  linarith

lemma s_mul_y_neg (z : Ambient 2) (r σ : ℝ) (k J j : ℕ) (hJ : J ≤ k) (hj : j ≤ J)
    (hR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hσ : 0 < σ) (hout : σ ≤ |z 1|) : sfun (Ffun^[j] z) * z 1 < 0 := by
  have hz0 : z 1 ≠ 0 := by
    intro h
    rw [h, abs_zero] at hout
    linarith
  have hdist := distortion z r σ k J j hJ hj hR htail hout
  obtain ⟨hy, hx, hslow, hsup⟩ := hdist
  have hsdef : sfun (Ffun^[j] z) = (Ffun^[j] z) 0 - (1/4 : ℝ) * (Ffun^[j] z) 1 := by
    simp [sfun, smul_eq_mul]
  rcases lt_or_gt_of_ne hz0 with hneg | hpos
  · have habs0 : |z 1| = - z 1 := abs_of_neg hneg
    have houtneg : z 1 ≤ -σ := by rw [habs0] at hout; linarith
    have hRneg : ∀ i ≤ k, ∀ l, |(Ffun^[i] (-z)) l| ≤ r := by
      intro i hi l
      rw [Ffun_iterate_neg]
      simpa using hR i hi l
    have hyj : (Ffun^[j] z) 1 < 0 := y_sign_neg z r σ k J j hJ hj hRneg htail hσ houtneg
    have habs : |(Ffun^[j] z) 1| = - (Ffun^[j] z) 1 := abs_of_neg hyj
    have hx' : |(Ffun^[j] z) 0| ≤ (3/16 : ℝ) * (- (Ffun^[j] z) 1) := by
      rw [habs] at hx
      exact hx
    have hxl : - |(Ffun^[j] z) 0| ≤ (Ffun^[j] z) 0 := neg_abs_le _
    have hspos : 0 < sfun (Ffun^[j] z) := by
      rw [hsdef]
      linarith
    exact mul_neg_of_pos_of_neg hspos hneg
  · have hyj : 0 < (Ffun^[j] z) 1 := y_sign_pos z r σ k J j hJ hj hR htail hσ (by
      have habs0 : |z 1| = z 1 := abs_of_pos hpos
      rw [habs0] at hout
      exact hout)
    have habs : |(Ffun^[j] z) 1| = (Ffun^[j] z) 1 := abs_of_pos hyj
    have hx' : |(Ffun^[j] z) 0| ≤ (3/16 : ℝ) * (Ffun^[j] z) 1 := by
      rw [habs] at hx
      exact hx
    have hxu : (Ffun^[j] z) 0 ≤ |(Ffun^[j] z) 0| := le_abs_self _
    have hsneg : sfun (Ffun^[j] z) < 0 := by
      rw [hsdef]
      linarith
    exact mul_neg_of_neg_of_pos hsneg hpos

lemma abs_ge_of_mem_uIoo {sp sq c a : ℝ} (hc : c ∈ Set.uIoo sp sq)
    (hp : a ≤ |sp|) (hq : a ≤ |sq|) (hs : 0 < sp * sq) : a ≤ |c| := by
  dsimp [Set.uIoo] at hc
  rcases (mul_pos_iff.1 hs) with ⟨hsp, hsq⟩ | ⟨hsp, hsq⟩
  · have hpa : a ≤ sp := by rwa [abs_of_pos hsp] at hp
    have hqa : a ≤ sq := by rwa [abs_of_pos hsq] at hq
    have hmin : a ≤ sp ⊓ sq := le_min hpa hqa
    have hposmin : 0 < sp ⊓ sq := lt_min hsp hsq
    have hcpos : 0 < c := hposmin.trans hc.1
    have hac : a < c := hmin.trans_lt hc.1
    rw [abs_of_pos hcpos]
    exact hac.le
  · have hpa : a ≤ -sp := by rwa [abs_of_neg hsp] at hp
    have hqa : a ≤ -sq := by rwa [abs_of_neg hsq] at hq
    have hsp' : sp ≤ -a := by linarith
    have hsq' : sq ≤ -a := by linarith
    have hmax : sp ⊔ sq ≤ -a := max_le hsp' hsq'
    have hmaxneg : sp ⊔ sq < 0 := max_lt hsp hsq
    have hcneg : c < 0 := hc.2.trans hmaxneg
    have hac : c < -a := hc.2.trans_le hmax
    rw [abs_of_neg hcneg]
    linarith

lemma mvt_delta_lower (p q : Ambient 2) (r σ : ℝ) (k J j : ℕ) (hr8 : r ≤ 1/8)
    (hσ : 0 < σ) (hσr : σ ≤ r) (hJ : J ≤ k) (hj : j ≤ J)
    (hpR : ∀ i ≤ k, ∀ l, |(Ffun^[i] p) l| ≤ r) (hqR : ∀ i ≤ k, ∀ l, |(Ffun^[i] q) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J) * r ≤ (1/16) * (1/4)^J * σ)
    (hout : σ ≤ |p 1|) (hyeq : p 1 = q 1) :
    ∃ c, deta c * (sfun (Ffun^[j] q) - sfun (Ffun^[j] p)) =
        phi (sfun (Ffun^[j] q)) - phi (sfun (Ffun^[j] p)) ∧
      (1/100 : ℝ) / ((Dconst σ + 1) * ((j : ℝ) + 1)) ≤ deta c := by
  have houtq : σ ≤ |q 1| := by rw [← hyeq]; exact hout
  have hdistp := distortion p r σ k J j hJ hj hpR htail hout
  have hdistq := distortion q r σ k J j hJ hj hqR htail houtq
  obtain ⟨hyp, hxp, hslowp, hsupp⟩ := hdistp
  obtain ⟨hyq, hxq, hslowq, hsupq⟩ := hdistq
  have hR_pj : ∀ l, |(Ffun^[j] p) l| ≤ r := fun l => hpR j (le_trans hj hJ) l
  have hR_qj : ∀ l, |(Ffun^[j] q) l| ≤ r := fun l => hqR j (le_trans hj hJ) l
  have hsp8 : |sfun (Ffun^[j] p)| ≤ 1/8 := (hsupp.trans (hR_pj 1)).trans hr8
  have hsq8 : |sfun (Ffun^[j] q)| ≤ 1/8 := (hsupq.trans (hR_qj 1)).trans hr8
  have hσ8 : σ ≤ 1/8 := hσr.trans hr8
  by_cases hs : sfun (Ffun^[j] p) = sfun (Ffun^[j] q)
  · refine ⟨sfun (Ffun^[j] p), ?_, ?_⟩
    · simp [hs]
    · exact deta_lower_of_abs_ge _ _ _ hsp8 hσ hσ8 (s_abs_lower p r σ k J j hJ hj hpR htail hout)
  · obtain ⟨c, hc, hcd⟩ := phi_mvt_ne hs
    have hdenom : sfun (Ffun^[j] q) - sfun (Ffun^[j] p) ≠ 0 := by
      intro h
      apply hs
      linarith
    have hsp := s_mul_y_neg p r σ k J j hJ hj hpR htail hσ hout
    have hsq := s_mul_y_neg q r σ k J j hJ hj hqR htail hσ houtq
    have hsq' : sfun (Ffun^[j] q) * p 1 < 0 := by rwa [← hyeq] at hsq
    have hY0 : p 1 ≠ 0 := by
      intro h
      rw [h, abs_zero] at hout
      linarith
    have hY2 : 0 < (p 1)^2 := sq_pos_of_ne_zero hY0
    have hprodpos : 0 < (sfun (Ffun^[j] p) * p 1) * (sfun (Ffun^[j] q) * p 1) :=
      mul_pos_of_neg_of_neg hsp hsq'
    have heq : (sfun (Ffun^[j] p) * p 1) * (sfun (Ffun^[j] q) * p 1) =
        (sfun (Ffun^[j] p) * sfun (Ffun^[j] q)) * (p 1)^2 := by ring
    rw [heq] at hprodpos
    have hss : 0 < sfun (Ffun^[j] p) * sfun (Ffun^[j] q) :=
      (mul_pos_iff_of_pos_right hY2).1 hprodpos
    have ha := abs_ge_of_mem_uIoo hc
      (s_abs_lower p r σ k J j hJ hj hpR htail hout)
      (s_abs_lower q r σ k J j hJ hj hqR htail houtq) hss
    have hc8 : |c| ≤ 1/8 := (abs_le_of_mem_uIoo hc).trans (max_le hsp8 hsq8)
    refine ⟨c, ?_, ?_⟩
    · rw [hcd]
      field_simp [hdenom]
    · exact deta_lower_of_abs_ge c σ j hc8 hσ hσ8 ha

lemma mvt_eq (p q : Ambient 2) : ∃ c, deta c * (sfun q - sfun p) = phi (sfun q) - phi (sfun p) := by
  by_cases hs : sfun p = sfun q
  · exact ⟨sfun p, by simp [hs]⟩
  · obtain ⟨c, hc, hcd⟩ := phi_mvt_ne hs
    have hd : sfun q - sfun p ≠ 0 := sub_ne_zero.2 (fun h => hs h.symm)
    refine ⟨c, ?_⟩
    rw [hcd]
    field_simp [hd]

lemma cone_step (p q : Ambient 2) (c : ℝ) (hc0 : 0 ≤ deta c) (hc100 : deta c ≤ 1/100)
    (hcone : |p 1 - q 1| ≤ |p 0 - q 0|)
    (heq : deta c * (sfun q - sfun p) = phi (sfun q) - phi (sfun p)) :
    (2 + (3/4)*deta c) * |p 0 - q 0| ≤ |Ffun p 0 - Ffun q 0| ∧
      |Ffun p 1 - Ffun q 1| ≤ |Ffun p 0 - Ffun q 0| := by
  set X := p 0 - q 0
  set Y := p 1 - q 1
  set δ := deta c
  have hss : sfun p - sfun q = X - (1/4)*Y := by
    simp [sfun, X, Y, smul_eq_mul]
    ring
  have hφ : phi (sfun p) - phi (sfun q) = δ*(X - (1/4)*Y) := by
    have h := heq
    rw [← hss]
    linarith
  have hFx : Ffun p 0 - Ffun q 0 = (2+δ)*X - (δ/4)*Y := by
    have h1 : Ffun p 0 = 2*p 0 + phi (sfun p) := by simp [Ffun, smul_eq_mul]
    have h2 : Ffun q 0 = 2*q 0 + phi (sfun q) := by simp [Ffun, smul_eq_mul]
    rw [h1, h2]
    have := hφ
    simp [X, Y] at this ⊢
    linarith
  have hFy : Ffun p 1 - Ffun q 1 = δ*X + (1/2 - δ/4)*Y := by
    have h1 : Ffun p 1 = (1/2)*p 1 + phi (sfun p) := by simp [Ffun, smul_eq_mul]
    have h2 : Ffun q 1 = (1/2)*q 1 + phi (sfun q) := by simp [Ffun, smul_eq_mul]
    rw [h1, h2]
    have := hφ
    simp [X, Y] at this ⊢
    linarith
  have hX : 0 ≤ |X| := abs_nonneg _
  have h2δ : 0 ≤ 2 + δ := by linarith
  have hcoef : 0 ≤ 1/2 - δ/4 := by linarith
  have hδ4 : 0 ≤ δ/4 := by linarith
  have hexpand : (2+(3/4)*δ)*|X| ≤ |(2+δ)*X - (δ/4)*Y| := by
    have h1 := abs_sub_abs_le_abs_sub ((2+δ)*X) ((δ/4)*Y)
    have habs1 : |(2+δ)*X| = (2+δ)*|X| := by rw [abs_mul, abs_of_nonneg h2δ]
    have habs2 : |(δ/4)*Y| = (δ/4)*|Y| := by rw [abs_mul, abs_of_nonneg hδ4]
    rw [habs1, habs2] at h1
    have hYle : (δ/4)*|Y| ≤ (δ/4)*|X| := mul_le_mul_of_nonneg_left hcone hδ4
    have heq2 : (2+(3/4)*δ)*|X| = (2+δ)*|X| - (δ/4)*|X| := by ring
    linarith
  have hFybound : |δ*X + (1/2 - δ/4)*Y| ≤ (1/2 + (3/4)*δ)*|X| := by
    have h := abs_add_le (δ*X) ((1/2 - δ/4)*Y)
    rw [abs_mul, abs_of_nonneg hc0, abs_mul, abs_of_nonneg hcoef] at h
    have hYle : (1/2 - δ/4)*|Y| ≤ (1/2 - δ/4)*|X| := mul_le_mul_of_nonneg_left hcone hcoef
    have heq2 : (1/2 + (3/4)*δ)*|X| = δ*|X| + (1/2 - δ/4)*|X| := by ring
    linarith
  have hle : (1/2 + (3/4)*δ)*|X| ≤ (2 + (3/4)*δ)*|X| := by
    apply mul_le_mul_of_nonneg_right _ hX
    linarith
  rw [hFx]
  refine ⟨hexpand, ?_⟩
  rw [hFy]
  exact hFybound.trans (hle.trans hexpand)

lemma width_gen (p q : Ambient 2) (g : ℕ → ℝ) (n : ℕ)
    (hg0 : ∀ i ∈ Finset.range n, 0 ≤ g i)
    (hstep : ∀ i ∈ Finset.range n, ∃ c, deta c * (sfun (Ffun^[i] q) - sfun (Ffun^[i] p)) =
        phi (sfun (Ffun^[i] q)) - phi (sfun (Ffun^[i] p)) ∧ g i ≤ deta c)
    (hcone0 : |p 1 - q 1| ≤ |p 0 - q 0|) :
    (∏ i ∈ Finset.range n, (2 + (3/4)*g i)) * |p 0 - q 0| ≤
        |(Ffun^[n] p) 0 - (Ffun^[n] q) 0| ∧
      |(Ffun^[n] p) 1 - (Ffun^[n] q) 1| ≤ |(Ffun^[n] p) 0 - (Ffun^[n] q) 0| := by
  revert hg0 hstep
  induction n with
  | zero => intro hg0 hstep; exact ⟨by simp, hcone0⟩
  | succ n ih =>
      intro hg0 hstep
      have hg0' : ∀ i ∈ Finset.range n, 0 ≤ g i := by
        intro i hi
        exact hg0 i (Finset.mem_range.2 (lt_trans (Finset.mem_range.1 hi) (Nat.lt_succ_self n)))
      have hstep' : ∀ i ∈ Finset.range n, ∃ c, deta c * (sfun (Ffun^[i] q) - sfun (Ffun^[i] p)) =
          phi (sfun (Ffun^[i] q)) - phi (sfun (Ffun^[i] p)) ∧ g i ≤ deta c := by
        intro i hi
        exact hstep i (Finset.mem_range.2 (lt_trans (Finset.mem_range.1 hi) (Nat.lt_succ_self n)))
      obtain ⟨hprod, hcone⟩ := ih hg0' hstep'
      have hgn : 0 ≤ g n := hg0 n (Finset.mem_range.2 (Nat.lt_succ_self n))
      obtain ⟨c, hc_eq, hc_ge⟩ := hstep n (Finset.mem_range.2 (Nat.lt_succ_self n))
      have hc0 : 0 ≤ deta c := hgn.trans hc_ge
      have hc100 := deta_le c
      have hcs := cone_step (Ffun^[n] p) (Ffun^[n] q) c hc0 hc100 hcone hc_eq
      rw [Function.iterate_succ_apply' Ffun n p, Function.iterate_succ_apply' Ffun n q]
      refine ⟨?_, hcs.2⟩
      rw [Finset.prod_range_succ]
      have hfac_nonneg : 0 ≤ 2 + (3/4)*g n := by linarith
      have hfac_le : 2 + (3/4)*g n ≤ 2 + (3/4)*deta c := by linarith
      have hx_nonneg : 0 ≤ |(Ffun^[n] p) 0 - (Ffun^[n] q) 0| := abs_nonneg _
      calc (∏ i ∈ Finset.range n, (2 + (3/4)*g i)) * (2 + (3/4)*g n) * |p 0 - q 0|
          = (2 + (3/4)*g n) * ((∏ i ∈ Finset.range n, (2 + (3/4)*g i)) * |p 0 - q 0|) := by ring
        _ ≤ (2 + (3/4)*g n) * |(Ffun^[n] p) 0 - (Ffun^[n] q) 0| :=
            mul_le_mul_of_nonneg_left hprod hfac_nonneg
        _ ≤ (2 + (3/4)*deta c) * |(Ffun^[n] p) 0 - (Ffun^[n] q) 0| :=
            mul_le_mul_of_nonneg_right hfac_le hx_nonneg
        _ ≤ |Ffun (Ffun^[n] p) 0 - Ffun (Ffun^[n] q) 0| := hcs.1

lemma Dconst_pos (σ : ℝ) (hσ : 0 < σ) (hσ8 : σ ≤ 1/8) : 0 < Dconst σ := by
  have h16 : 1 < 16/σ := by
    rw [lt_div_iff₀ hσ]
    linarith
  exact lt_of_lt_of_le (Real.log_pos h16) (le_max_left _ _)

def dfun (σ : ℝ) (i : ℕ) : ℝ := (1/100 : ℝ) / ((Dconst σ + 1) * ((i : ℝ) + 1))

lemma dfun_nonneg (σ : ℝ) (hσ : 0 < σ) (hσ8 : σ ≤ 1/8) (i : ℕ) : 0 ≤ dfun σ i := by
  have hC := Dconst_pos σ hσ hσ8
  apply div_nonneg (by norm_num)
  exact mul_nonneg (by linarith) (by positivity)

lemma dfun_eq (σ : ℝ) (i : ℕ) : dfun σ i = ((1/100 : ℝ) / (Dconst σ + 1)) * (1 / ((i : ℝ) + 1)) := by
  unfold dfun
  field_simp

lemma prod_one_add_ge (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 + f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hfn := hf n
      have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range n, (1 + f i) :=
        Finset.prod_nonneg (fun i hi => by have := hf i; linarith)
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg (fun i hi => hf i)
      have hprod1 : 1 ≤ ∏ i ∈ Finset.range n, (1 + f i) := le_trans (by linarith) ih
      calc 1 + (∑ i ∈ Finset.range n, f i + f n)
          = (1 + ∑ i ∈ Finset.range n, f i) + f n := by ring
        _ ≤ (∏ i ∈ Finset.range n, (1 + f i)) + f n := by linarith
        _ ≤ (∏ i ∈ Finset.range n, (1 + f i)) + f n * (∏ i ∈ Finset.range n, (1 + f i)) := by
            have := mul_le_mul_of_nonneg_left hprod1 hfn
            linarith
        _ = (∏ i ∈ Finset.range n, (1 + f i)) * (1 + f n) := by ring

lemma prod_ge (σ : ℝ) (hσ : 0 < σ) (hσ8 : σ ≤ 1/8) (j : ℕ) :
    2^j * (1 + (3/8 : ℝ)*∑ i ∈ Finset.range j, dfun σ i) ≤
      ∏ i ∈ Finset.range j, (2 + (3/4 : ℝ)*dfun σ i) := by
  have hfac : ∀ i ∈ Finset.range j, 2*(1 + (3/8 : ℝ)*dfun σ i) = 2 + (3/4 : ℝ)*dfun σ i := by
    intro i hi
    ring
  have hprod : ∏ i ∈ Finset.range j, (2 + (3/4 : ℝ)*dfun σ i) =
      ∏ i ∈ Finset.range j, 2*(1 + (3/8 : ℝ)*dfun σ i) :=
    Finset.prod_congr rfl (fun i hi => (hfac i hi).symm)
  rw [hprod, Finset.prod_mul_distrib]
  have h2 : ∏ _ ∈ Finset.range j, (2 : ℝ) = 2^j := by simp
  rw [h2]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) j)
  have h := prod_one_add_ge (fun i => (3/8 : ℝ)*dfun σ i) (fun i => by
    have := dfun_nonneg σ hσ hσ8 i
    positivity) j
  have hsum : ∑ i ∈ Finset.range j, (3/8 : ℝ)*dfun σ i = (3/8 : ℝ)*∑ i ∈ Finset.range j, dfun σ i := by
    rw [← Finset.mul_sum]
  rwa [hsum] at h

lemma exists_J_ge (σ : ℝ) (hσ : 0 < σ) (hσ8 : σ ≤ 1/8) (M : ℝ) :
    ∃ J, M ≤ 1 + (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i := by
  have hCpos : 0 < Dconst σ + 1 := by
    have := Dconst_pos σ hσ hσ8
    linarith
  have hC : 0 < (3/8 : ℝ)*((1/100 : ℝ)/(Dconst σ + 1)) := by
    apply mul_pos (by norm_num)
    exact div_pos (by norm_num) hCpos
  have hsum := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hmul := (Filter.tendsto_const_mul_atTop_of_pos hC).2 hsum
  have heq : (fun J => (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i) =
      (fun J => (3/8 : ℝ)*((1/100 : ℝ)/(Dconst σ + 1)) * ∑ i ∈ Finset.range J, (1 / (i + 1) : ℝ)) := by
    funext J
    have hterm : ∀ i ∈ Finset.range J, dfun σ i =
        ((1/100 : ℝ)/(Dconst σ + 1))*(1 / (i + 1) : ℝ) := fun i hi => dfun_eq σ i
    calc (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i
        = (3/8 : ℝ)*∑ i ∈ Finset.range J, ((1/100 : ℝ)/(Dconst σ + 1))*(1 / (i + 1) : ℝ) := by
          rw [Finset.sum_congr rfl hterm]
      _ = (3/8 : ℝ)*(((1/100 : ℝ)/(Dconst σ + 1))*∑ i ∈ Finset.range J, (1 / (i + 1) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (3/8 : ℝ)*((1/100 : ℝ)/(Dconst σ + 1)) * ∑ i ∈ Finset.range J, (1 / (i + 1) : ℝ) := by ring
  rw [← heq] at hmul
  have hev := hmul.eventually_ge_atTop (M - 1)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hev
  exact ⟨J, by linarith [hJ J le_rfl]⟩

lemma exists_tail (J : ℕ) (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) :
    ∃ k ≥ J, (2/3 : ℝ)^(k-J)*r ≤ (1/16)*(1/4)^J*σ := by
  have hδ : 0 < (1/16 : ℝ)*(1/4)^J*σ := by positivity
  have hpow : Filter.Tendsto (fun n => (2/3 : ℝ)^n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Filter.Tendsto (fun n => (2/3 : ℝ)^n*r) Filter.atTop (𝓝 (0*r)) := hpow.mul_const r
  simp at hmul
  have hev := hmul.eventually_lt_const hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨J+N, Nat.le_add_right _ _, ?_⟩
  have hN' := hN N le_rfl
  have hsub : J+N-J = N := by omega
  rw [hsub]
  exact le_of_lt hN'

lemma prod_split_outer (σ : ℝ) (J k : ℕ) (hJk : J ≤ k) :
    ∏ i ∈ Finset.range k, (2 + (3/4 : ℝ)*(if i < J then dfun σ i else 0)) =
      (∏ i ∈ Finset.range J, (2 + (3/4 : ℝ)*dfun σ i)) * 2^(k-J) := by
  conv_lhs => rw [← Nat.add_sub_cancel' hJk]
  rw [Finset.prod_range_add]
  apply congr_arg₂ _
  · apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.mem_range.1 hi]
  · have h : ∀ i ∈ Finset.range (k-J),
        (2 + (3/4 : ℝ)*(if J+i < J then dfun σ (J+i) else 0)) = 2 := by
      intro i hi
      simp
    rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]

lemma prod_outer_lower (σ : ℝ) (hσ : 0 < σ) (hσ8 : σ ≤ 1/8) (J k : ℕ) (hJk : J ≤ k) :
    2^k*(1 + (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i) ≤
      ∏ i ∈ Finset.range k, (2 + (3/4 : ℝ)*(if i < J then dfun σ i else 0)) := by
  rw [prod_split_outer σ J k hJk]
  have hprod := prod_ge σ hσ hσ8 J
  have h2 : (2 : ℝ)^k = 2^J*2^(k-J) := by
    rw [← pow_add, Nat.add_sub_cancel' hJk]
  rw [h2]
  have hpos : 0 ≤ (2 : ℝ)^(k-J) := pow_nonneg (by norm_num) _
  calc 2^J*2^(k-J)*(1 + (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i)
      = (2^J*(1 + (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i))*2^(k-J) := by ring
    _ ≤ (∏ i ∈ Finset.range J, (2 + (3/4 : ℝ)*dfun σ i))*2^(k-J) :=
        mul_le_mul_of_nonneg_right hprod hpos

lemma width_central (p q : Ambient 2) (k : ℕ) (hcone0 : |p 1 - q 1| ≤ |p 0 - q 0|) :
    2^k*|p 0 - q 0| ≤ |(Ffun^[k] p) 0 - (Ffun^[k] q) 0| := by
  have hgen := width_gen p q (fun _ => 0) k (fun i hi => le_rfl) (fun i hi => by
    obtain ⟨c, hc⟩ := mvt_eq (Ffun^[i] p) (Ffun^[i] q)
    exact ⟨c, hc, deta_nonneg c⟩) hcone0
  simpa using hgen.1

lemma width_outer_final (p q : Ambient 2) (r σ : ℝ) (k J : ℕ) (hr8 : r ≤ 1/8)
    (hσ : 0 < σ) (hσr : σ ≤ r) (hJ : J ≤ k)
    (hpR : ∀ i ≤ k, ∀ l, |(Ffun^[i] p) l| ≤ r) (hqR : ∀ i ≤ k, ∀ l, |(Ffun^[i] q) l| ≤ r)
    (htail : (2/3 : ℝ)^(k-J)*r ≤ (1/16)*(1/4)^J*σ)
    (hout : σ ≤ |p 1|) (hyeq : p 1 = q 1) :
    (2^k*(1 + (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i))*|p 0 - q 0| ≤
      |(Ffun^[k] p) 0 - (Ffun^[k] q) 0| := by
  have hσ8 := hσr.trans hr8
  have hcone0 : |p 1 - q 1| ≤ |p 0 - q 0| := by simp [hyeq]
  have hg0 : ∀ i ∈ Finset.range k, 0 ≤ (if i < J then dfun σ i else 0) := by
    intro i hi
    by_cases hiJ : i < J
    · simp [hiJ, dfun_nonneg σ hσ hσ8 i]
    · simp [hiJ]
  have hstep : ∀ i ∈ Finset.range k, ∃ c, deta c * (sfun (Ffun^[i] q) - sfun (Ffun^[i] p)) =
      phi (sfun (Ffun^[i] q)) - phi (sfun (Ffun^[i] p)) ∧ (if i < J then dfun σ i else 0) ≤ deta c := by
    intro i hi
    by_cases hiJ : i < J
    · have hm := mvt_delta_lower p q r σ k J i hr8 hσ hσr hJ (le_of_lt hiJ) hpR hqR htail hout hyeq
      obtain ⟨c, hc, hge⟩ := hm
      exact ⟨c, hc, by simpa [hiJ, dfun] using hge⟩
    · obtain ⟨c, hc⟩ := mvt_eq (Ffun^[i] p) (Ffun^[i] q)
      exact ⟨c, hc, by simpa [hiJ] using deta_nonneg c⟩
  have hgen := width_gen p q (fun i => if i < J then dfun σ i else 0) k hg0 hstep hcone0
  have hprod := prod_outer_lower σ hσ hσ8 J k hJ
  have hx : 0 ≤ |p 0 - q 0| := abs_nonneg _
  exact (mul_le_mul_of_nonneg_right hprod hx).trans hgen.1

lemma exists_cube_subset {U : Set (Ambient 2)} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ a > 0, Set.Icc (fun _ => -a) (fun _ => a) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  refine ⟨ε/2, by linarith, ?_⟩
  intro z hz
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  have hdist : dist z 0 ≤ ε/2 := by
    apply (dist_pi_le_iff (by linarith)).2
    intro i
    have hi := Set.mem_Icc.1 hz
    simp only [Pi.zero_apply]
    rw [dist_zero_right, Real.norm_eq_abs]
    exact abs_le.2 ⟨hi.1 i, hi.2 i⟩
  rw [dist_zero_right] at hdist
  exact lt_of_le_of_lt hdist (by linarith)

def Stay (T : Ambient 2 → Ambient 2) (k : ℕ) (R : Set (Ambient 2)) : Set (Ambient 2) :=
  {z | ∀ j ≤ k, T^[j] z ∈ R}

lemma Stay_mem {T : Ambient 2 → Ambient 2} {k : ℕ} {R : Set (Ambient 2)} {z : Ambient 2} :
    z ∈ Stay T k R ↔ ∀ j ≤ k, T^[j] z ∈ R := Iff.rfl

lemma Stay_eq_iInter (T : Ambient 2 → Ambient 2) (k : ℕ) (R : Set (Ambient 2)) :
    Stay T k R = ⋂ j : ℕ, if j ≤ k then T^[j] ⁻¹' R else Set.univ := by
  ext z
  simp only [Stay, Set.mem_setOf_eq, Set.mem_iInter]
  constructor
  · intro h j
    by_cases hj : j ≤ k
    · simp [hj, h j hj]
    · simp [hj]
  · intro h j hj
    have := h j
    simpa [hj] using this

lemma Stay_closed (T : Ambient 2 → Ambient 2) (k : ℕ) (R : Set (Ambient 2))
    (hT : Continuous T) (hR : IsClosed R) : IsClosed (Stay T k R) := by
  rw [Stay_eq_iInter]
  apply isClosed_iInter
  intro j
  by_cases hj : j ≤ k
  · simp [hj, hR.preimage (hT.iterate j)]
  · simp [hj]

lemma Stay_compact (T : Ambient 2 → Ambient 2) (k : ℕ) (R : Set (Ambient 2))
    (hT : Continuous T) (hR : IsClosed R) (hRc : IsCompact R) : IsCompact (Stay T k R) := by
  apply hRc.of_isClosed_subset (Stay_closed T k R hT hR)
  intro z hz
  exact hz 0 (Nat.zero_le k)

lemma Stay_measurable (T : Ambient 2 → Ambient 2) (k : ℕ) (R : Set (Ambient 2))
    (hT : Continuous T) (hR : IsClosed R) : MeasurableSet (Stay T k R) :=
  (Stay_closed T k R hT hR).measurableSet

lemma iter_conj {h : OpenPartialHomeomorph (Ambient 2) (Ambient 2)} {W : Set (Ambient 2)}
    (hW : ∀ y ∈ W, y ∈ fPD.toOpenPartialHomeomorph.source ∧ y ∈ h.source ∧
      fPD.toOpenPartialHomeomorph y ∈ h.source ∧
        h (fPD.toOpenPartialHomeomorph y) = Alin (h y))
    {z : Ambient 2} {j : ℕ} (hz : ∀ i < j, Ffun^[i] z ∈ W) :
    h (Ffun^[j] z) = Alin^[j] (h z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hz' : ∀ i < j, Ffun^[i] z ∈ W := fun i hi => hz i (lt_trans hi (Nat.lt_succ_self j))
      have ihj := ih hz'
      have hjw : Ffun^[j] z ∈ W := hz j (Nat.lt_succ_self j)
      obtain ⟨hes, hhs, hehs, hconj⟩ := hW (Ffun^[j] z) hjw
      have hiter : Ffun^[j+1] z = Ffun (Ffun^[j] z) := Function.iterate_succ_apply' Ffun j z
      have heq : fPD.toOpenPartialHomeomorph (Ffun^[j] z) = Ffun (Ffun^[j] z) := by
        rw [fPD_toOpenPartialHomeomorph, fIFT_coe]
      rw [hiter, ← heq, hconj, ihj]
      exact (Function.iterate_succ_apply' Alin j (h z)).symm

lemma Stay_image_eq {h : OpenPartialHomeomorph (Ambient 2) (Ambient 2)} {W R : Set (Ambient 2)} {k : ℕ}
    (hW : ∀ y ∈ W, y ∈ fPD.toOpenPartialHomeomorph.source ∧ y ∈ h.source ∧
      fPD.toOpenPartialHomeomorph y ∈ h.source ∧
        h (fPD.toOpenPartialHomeomorph y) = Alin (h y))
    (hR : R ⊆ W) :
    h '' Stay Ffun k R = Stay Alin k (h '' R) := by
  have heq : ∀ y, fPD.toOpenPartialHomeomorph y = Ffun y := fun y => by
    rw [fPD_toOpenPartialHomeomorph, fIFT_coe]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    intro j hjk
    have hzj : ∀ i < j, Ffun^[i] z ∈ W := fun i hi => hR (hz i (le_trans (le_of_lt hi) hjk))
    have := iter_conj hW hzj
    exact ⟨Ffun^[j] z, hz j hjk, this⟩
  · intro hw
    have hw0 := hw 0 (Nat.zero_le k)
    simp at hw0
    obtain ⟨z, hzR, hzw⟩ := hw0
    have hP : ∀ j ≤ k, Ffun^[j] z ∈ R := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
          intro hjk
          have hzj : ∀ i < j, Ffun^[i] z ∈ W := fun i hi => hR (ih i hi (le_trans (le_of_lt hi) hjk))
          have hconj := iter_conj hW hzj
          have hwj := hw j hjk
          rw [← hzw] at hwj
          obtain ⟨r, hrR, hr⟩ := hwj
          have hrs : r ∈ h.source := (hW r (hR hrR)).2.1
          have hfs : Ffun^[j] z ∈ h.source := by
            cases j with
            | zero => exact (hW z (hR hzR)).2.1
            | succ j' =>
                have hprev : Ffun^[j'] z ∈ R := ih j' (Nat.lt_succ_self j') (le_trans (Nat.le_succ j') hjk)
                have := (hW (Ffun^[j'] z) (hR hprev)).2.2.1
                rwa [heq, ← Function.iterate_succ_apply' Ffun j' z] at this
          have heqr : h r = h (Ffun^[j] z) := hr.trans hconj.symm
          have := h.injOn hrs hfs heqr
          rwa [this] at hrR
    exact ⟨z, hP, hzw⟩

lemma volume_image_eq {h : OpenPartialHomeomorph (Ambient 2) (Ambient 2)} (hpv : PreservesVolume h)
    {S : Set (Ambient 2)} (hS : MeasurableSet S) (hSs : S ⊆ h.source) :
    volume (h '' S) = volume S := by
  have hs : MeasurableSet h.source := h.open_source.measurableSet
  have ht : MeasurableSet h.target := h.open_target.measurableSet
  let f : h.source → Ambient 2 := fun y => h y
  have hf : Measurable f := by
    have hcont : Continuous f := continuousOn_iff_continuous_domRestrict.1 h.continuousOn_toFun
    exact hcont.measurable
  have hemb : MeasurableEmbedding f := by
    have hcomp : f = (fun y : h.target => (y : Ambient 2)) ∘ h.toHomeomorphSourceTarget := by
      funext y
      simp [f]
    rw [hcomp]
    exact (MeasurableEmbedding.subtype_coe ht).comp h.toHomeomorphSourceTarget.measurableEmbedding
  let S' : Set h.source := Subtype.val ⁻¹' S
  have hS' : MeasurableSet S' := hS.preimage measurable_subtype_coe
  have himage : f '' S' = h '' S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hSs hy⟩, hy, rfl⟩
  have himage_meas : MeasurableSet (h '' S) := himage ▸ hemb.measurableSet_image' hS'
  have hrestrict := hpv.restrict_image_emb hemb S'
  have hmeasure := (Measure.ext_iff.1 hrestrict.map_eq) Set.univ MeasurableSet.univ
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hmeasure
  -- hmeasure : comap.restrict? actually map_apply gives comap S' univ = target.restrict image univ
  have hcomap : (Measure.comap (Subtype.val : h.source → Ambient 2) volume) S' = volume S := by
    have hc := Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => hs.subtype_image ht) volume hS'
    rw [hc]
    have hsv : Subtype.val '' S' = S := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, hSs hz⟩, hz, rfl⟩
    rw [hsv]
  have hsub : h '' S ⊆ h.target := (Set.image_mono hSs).trans h.toPartialEquiv.image_source_subset
  have htarget : (volume.restrict h.target) (h '' S) = volume (h '' S) := by
    rw [Measure.restrict_apply himage_meas, Set.inter_eq_left.2 hsub]
  rw [hcomap, himage, htarget] at hmeasure
  exact hmeasure.symm

lemma Alin_apply_zero (z : Ambient 2) : Alin z 0 = 2*z 0 := by
  simp [Alin]

lemma Alin_apply_one (z : Ambient 2) : Alin z 1 = (1/2 : ℝ)*z 1 := by
  simp [Alin]

lemma Alin_iterate_apply_zero (j : ℕ) (z : Ambient 2) : (Alin^[j] z) 0 = 2^j*z 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', Alin_apply_zero, ih, pow_succ]
      ring

lemma Alin_iterate_apply_one (j : ℕ) (z : Ambient 2) : (Alin^[j] z) 1 = (1/2 : ℝ)^j*z 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', Alin_apply_one, ih, pow_succ]
      ring

lemma linear_stay_superset (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Set.Icc (fun i : Fin 2 => if i = 0 then -(a/2^k) else -a)
        (fun i : Fin 2 => if i = 0 then a/2^k else a) ⊆
      Stay Alin k (Set.Icc (fun _ => -a) (fun _ => a)) := by
  intro z hz j hj
  have hzIcc := Set.mem_Icc.1 hz
  have hz0 : |z 0| ≤ a/2^k := by
    have h0 := hzIcc.1 0
    have h1 := hzIcc.2 0
    simp at h0 h1
    exact abs_le.2 ⟨h0, h1⟩
  have hz1 : |z 1| ≤ a := by
    have h0 := hzIcc.1 1
    have h1 := hzIcc.2 1
    simp at h0 h1
    exact abs_le.2 ⟨h0, h1⟩
  have h2j : (0 : ℝ) < 2^j := by positivity
  have h2k : (0 : ℝ) < 2^k := by positivity
  have hle : (2:ℝ)^j ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hj
  have hdiv : 2^j*(a/2^k) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ h2k]
    have h := mul_le_mul_of_nonneg_right hle ha.le
    simpa [mul_comm] using h
  have habs0 : |(Alin^[j] z) 0| ≤ a := by
    rw [Alin_iterate_apply_zero, abs_mul, abs_of_pos h2j]
    exact (mul_le_mul_of_nonneg_left hz0 (le_of_lt h2j)).trans hdiv
  have habs1 : |(Alin^[j] z) 1| ≤ a := by
    rw [Alin_iterate_apply_one, abs_mul, abs_of_pos (pow_pos (by norm_num) j)]
    calc (1/2 : ℝ)^j*|z 1| ≤ (1/2 : ℝ)^j*a :=
          mul_le_mul_of_nonneg_left hz1 (pow_nonneg (by norm_num) j)
      _ ≤ 1*a := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) ha.le
      _ = a := one_mul a
  apply Set.mem_Icc.2
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact (abs_le.1 habs0).1
    · exact (abs_le.1 habs1).1
  · fin_cases i
    · exact (abs_le.1 habs0).2
    · exact (abs_le.1 habs1).2

lemma volume_linear_rect (a : ℝ) (ha : 0 < a) (k : ℕ) :
    volume (Set.Icc (fun i : Fin 2 => if i = 0 then -(a/2^k) else -a)
        (fun i : Fin 2 => if i = 0 then a/2^k else a)) = ENNReal.ofReal (4*a^2/2^k) := by
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]
  have h0 : (fun i : Fin 2 => if i = 0 then a/2^k else a) 0 -
      (fun i : Fin 2 => if i = 0 then -(a/2^k) else -a) 0 = 2*(a/2^k) := by
    simp
    ring
  have h1 : (fun i : Fin 2 => if i = 0 then a/2^k else a) 1 -
      (fun i : Fin 2 => if i = 0 then -(a/2^k) else -a) 1 = 2*a := by
    simp
    ring
  rw [h0, h1, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2*(a/2^k))]
  apply congr_arg
  ring

lemma linear_stay_volume_lower (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ENNReal.ofReal (4*a^2/2^k) ≤ volume (Stay Alin k (Set.Icc (fun _ => -a) (fun _ => a))) := by
  rw [← volume_linear_rect a ha k]
  exact measure_mono (linear_stay_superset a ha k)

lemma section_volume_le {S : Set (ℝ × ℝ)} {y : ℝ} {w : ℝ}
    (hw : ∀ x x', (x, y) ∈ S → (x', y) ∈ S → |x - x'| ≤ w) :
    volume ((fun x => (x, y)) ⁻¹' S) ≤ ENNReal.ofReal w := by
  have hdiam : Metric.ediam ((fun x => (x, y)) ⁻¹' S) ≤ ENNReal.ofReal w := by
    apply Metric.ediam_le
    intro x hx x' hx'
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hw x x' hx hx')
  exact (Real.volume_le_diam _).trans hdiam

lemma volume_stay_le (r σ : ℝ) (k J : ℕ) (M : ℝ) (hr : 0 < r) (hr8 : r ≤ 1/8)
    (hσ : 0 < σ) (hσr : σ ≤ r) (hJ : J ≤ k)
    (htail : (2/3 : ℝ)^(k-J)*r ≤ (1/16)*(1/4)^J*σ)
    (hM : 1 ≤ M) (hJM : M ≤ 1 + (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i) :
    volume (Stay Ffun k (Set.Icc (fun _ => -r) (fun _ => r))) ≤
      ENNReal.ofReal ((2*σ)*((2*r)/2^k) + (2*r)*(((2*r)/2^k)/M)) := by
  set R := Set.Icc (fun _ => -r) (fun _ => r)
  set S := Stay Ffun k R
  set B := (2*r)/2^k
  have h2k : (0 : ℝ) < 2^k := by positivity
  have hBpos : 0 < B := div_pos (by linarith) h2k
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hFcont : Continuous Ffun := Ffun_contDiff.continuous
  have hSclosed : IsClosed S := Stay_closed Ffun k R hFcont isClosed_Icc
  have hSmeas : MeasurableSet S := hSclosed.measurableSet
  have hRmem : ∀ {z : Ambient 2}, z ∈ S → ∀ j ≤ k, ∀ l, |(Ffun^[j] z) l| ≤ r := by
    intro z hz j hjk l
    have h := Set.mem_Icc.1 (hz j hjk)
    exact abs_le.2 ⟨h.1 l, h.2 l⟩
  let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp := volume_preserving_finTwoArrow ℝ
  have he2 : ∀ z : Ambient 2, e2 z = (z 0, z 1) := fun z => rfl
  set S' := e2 '' S
  have hS'meas : MeasurableSet S' := e2.measurableEmbedding.measurableSet_image' hSmeas
  have hvol : volume S = volume S' := by
    have h := (Measure.ext_iff.1 hmp.map_eq) S' hS'meas
    rw [Measure.map_apply hmp.measurable hS'meas] at h
    have hpre : e2 ⁻¹' S' = S := Set.preimage_image_eq S e2.injective
    rw [hpre] at h
    exact h
  have hprod := Measure.prod_apply_symm (μ := volume) (ν := volume) hS'meas
  rw [← Measure.volume_eq_prod ℝ ℝ] at hprod
  set wreal : ℝ → ℝ := fun y => if |y| < σ then B else B/M
  set g : ℝ → ENNReal := fun y =>
    (Set.Icc (-r) r).indicator (fun y => ENNReal.ofReal (wreal y)) y
  have hwidth : ∀ z z' : Ambient 2, z ∈ S → z' ∈ S → z 1 = z' 1 → |z 0 - z' 0| ≤ wreal (z 1) := by
    intro z z' hz hz' hyeq
    have hcone0 : |z 1 - z' 1| ≤ |z 0 - z' 0| := by simp [hyeq]
    have hdiff : |(Ffun^[k] z) 0 - (Ffun^[k] z') 0| ≤ 2*r := by
      have hzk := hRmem hz k le_rfl 0
      have hz'k := hRmem hz' k le_rfl 0
      have hsub := abs_sub (Ffun^[k] z 0) (Ffun^[k] z' 0)
      linarith
    by_cases hy : |z 1| < σ
    · have hw := width_central z z' k hcone0
      have hle : 2^k*|z 0 - z' 0| ≤ 2*r := hw.trans hdiff
      have hB : |z 0 - z' 0| ≤ B := by
        apply (le_div_iff₀ h2k).2
        simpa [mul_comm] using hle
      simpa [wreal, hy] using hB
    · have hout : σ ≤ |z 1| := le_of_not_gt hy
      have hpR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z) l| ≤ r := hRmem hz
      have hqR : ∀ i ≤ k, ∀ l, |(Ffun^[i] z') l| ≤ r := hRmem hz'
      have hw := width_outer_final z z' r σ k J hr8 hσ hσr hJ hpR hqR htail hout hyeq
      have hle : (2^k*M)*|z 0 - z' 0| ≤ 2*r := by
        have hMk : 2^k*M*|z 0 - z' 0| ≤ 2^k*(1 + (3/8 : ℝ)*∑ i ∈ Finset.range J, dfun σ i)*|z 0 - z' 0| := by
          have h2k' : 0 ≤ (2 : ℝ)^k := le_of_lt h2k
          have habs : 0 ≤ |z 0 - z' 0| := abs_nonneg _
          have h := mul_le_mul_of_nonneg_left hJM h2k'
          exact mul_le_mul_of_nonneg_right h habs
        exact hMk.trans (hw.trans hdiff)
      have hB : |z 0 - z' 0| ≤ B/M := by
        rw [show B/M = (2*r)/(2^k*M) by rw [div_div]]
        apply (le_div_iff₀ (mul_pos h2k hMpos)).2
        simpa [mul_comm, mul_left_comm, mul_assoc] using hle
      simpa [wreal, hy] using hB
  have hbound : ∀ y, volume ((fun x => (x, y)) ⁻¹' S') ≤ g y := by
    intro y
    by_cases hyr : y ∈ Set.Icc (-r) r
    · have hg : g y = ENNReal.ofReal (wreal y) := Set.indicator_of_mem hyr _
      rw [hg]
      apply section_volume_le
      intro x x' hx hx'
      obtain ⟨z, hzS, hzeq⟩ := hx
      obtain ⟨z', hz'S, hz'eq⟩ := hx'
      have hz0 : z 0 = x := by have := congrArg Prod.fst hzeq; simpa [he2] using this
      have hz1 : z 1 = y := by have := congrArg Prod.snd hzeq; simpa [he2] using this
      have hz'0 : z' 0 = x' := by have := congrArg Prod.fst hz'eq; simpa [he2] using this
      have hz'1 : z' 1 = y := by have := congrArg Prod.snd hz'eq; simpa [he2] using this
      have hyeq : z 1 = z' 1 := by rw [hz1, hz'1]
      have hw := hwidth z z' hzS hz'S hyeq
      rw [hz1] at hw
      rw [← hz0, ← hz'0]
      exact hw
    · have hempty : ((fun x => (x, y)) ⁻¹' S') = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx
        obtain ⟨z, hzS, hzeq⟩ := hx
        have hz1 : z 1 = y := by have := congrArg Prod.snd hzeq; simpa [he2] using this
        have h := hRmem hzS 0 (Nat.zero_le k) 1
        have h' : |y| ≤ r := by simpa [Function.iterate_zero_apply, hz1] using h
        exact hyr (Set.mem_Icc.2 (abs_le.1 h'))
      have hg : g y = 0 := Set.indicator_of_notMem hyr _
      rw [hempty, hg]
      simp
  set σind : ℝ → ENNReal := (Set.Icc (-σ) σ).indicator (fun _ => ENNReal.ofReal B)
  set rind : ℝ → ENNReal := (Set.Icc (-r) r).indicator (fun _ => ENNReal.ofReal (B/M))
  have hg_le : ∀ y, g y ≤ σind y + rind y := by
    intro y
    by_cases hyr : y ∈ Set.Icc (-r) r
    · have hg : g y = ENNReal.ofReal (wreal y) := Set.indicator_of_mem hyr _
      by_cases hy : |y| < σ
      · have hyσ : y ∈ Set.Icc (-σ) σ := Set.mem_Icc.2 ⟨(abs_lt.1 hy).1.le, (abs_lt.1 hy).2.le⟩
        have hσind : σind y = ENNReal.ofReal B := Set.indicator_of_mem hyσ _
        have hw : wreal y = B := by simp [wreal, hy]
        rw [hg, hw, hσind]
        exact le_add_of_nonneg_right (zero_le)
      · have hrind : rind y = ENNReal.ofReal (B/M) := Set.indicator_of_mem hyr _
        have hw : wreal y = B/M := by simp [wreal, hy]
        rw [hg, hw, hrind]
        exact le_add_of_nonneg_left (zero_le)
    · have hg : g y = 0 := Set.indicator_of_notMem hyr _
      rw [hg]
      exact zero_le
  have hσmeas : Measurable σind := measurable_const.indicator measurableSet_Icc
  have hrmeas : Measurable rind := measurable_const.indicator measurableSet_Icc
  have hintσ : ∫⁻ y, σind y ∂volume = ENNReal.ofReal B * volume (Set.Icc (-σ) σ) :=
    lintegral_indicator_const measurableSet_Icc _
  have hintr : ∫⁻ y, rind y ∂volume = ENNReal.ofReal (B/M) * volume (Set.Icc (-r) r) :=
    lintegral_indicator_const measurableSet_Icc _
  have hvolσ : volume (Set.Icc (-σ) σ) = ENNReal.ofReal (2*σ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hvolr : volume (Set.Icc (-r) r) = ENNReal.ofReal (2*r) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hint_sum : ∫⁻ y, (σind y + rind y) ∂volume =
      ENNReal.ofReal B * ENNReal.ofReal (2*σ) + ENNReal.ofReal (B/M) * ENNReal.ofReal (2*r) := by
    rw [lintegral_add_left hσmeas, hintσ, hintr, hvolσ, hvolr]
  have hmain : volume S ≤ ∫⁻ y, (σind y + rind y) ∂volume := by
    rw [hvol, hprod]
    exact (lintegral_mono hbound).trans (lintegral_mono hg_le)
  have hBnonneg : 0 ≤ B := le_of_lt hBpos
  have hBMnonneg : 0 ≤ B/M := div_nonneg hBnonneg (le_of_lt hMpos)
  have hσnonneg : 0 ≤ 2*σ := by linarith
  have hrnonneg : 0 ≤ 2*r := by linarith
  have hfinal : ENNReal.ofReal B * ENNReal.ofReal (2*σ) + ENNReal.ofReal (B/M) * ENNReal.ofReal (2*r) =
      ENNReal.ofReal ((2*σ)*B + (2*r)*(B/M)) := by
    rw [← ENNReal.ofReal_mul hBnonneg, ← ENNReal.ofReal_mul hBMnonneg,
      ← ENNReal.ofReal_add (mul_nonneg hBnonneg hσnonneg) (mul_nonneg hBMnonneg hrnonneg)]
    apply congr_arg
    ring
  exact hmain.trans_eq (hint_sum.trans hfinal)

lemma Stay_mono {T : Ambient 2 → Ambient 2} {k : ℕ} {R₁ R₂ : Set (Ambient 2)}
    (hR : R₁ ⊆ R₂) : Stay T k R₁ ⊆ Stay T k R₂ :=
  fun z hz j hj => hR (hz j hj)

theorem Task.claim_fails : ¬ Src.S_mo_231510.Claim := by
  intro hClaim
  have hC := hClaim 2 0 fPD
  have hx : (0 : Ambient 2) ∈ fPD.toOpenPartialHomeomorph.source := fPD_source
  have hfix : fPD.toOpenPartialHomeomorph 0 = 0 := fPD_zero
  have hpv : PreservesVolume fPD.toOpenPartialHomeomorph := fPD_preservesVolume
  have hhyp := hC hx hfix hpv fPD_hyperbolic
  obtain ⟨h, hh0, hh0eq, hhpv, W, hWopen, hW0, hW⟩ := hhyp
  rw [fPD_A] at hW
  obtain ⟨r0, hr0, hR0⟩ := exists_cube_subset hWopen hW0
  set r := min r0 (1/16)
  have hr : 0 < r := lt_min hr0 (by norm_num)
  have hr8 : r ≤ 1/8 := (min_le_right _ _).trans (by norm_num)
  have hrr0 : r ≤ r0 := min_le_left _ _
  have hR : Set.Icc (fun _ => -r) (fun _ => r) ⊆ W := by
    intro z hz
    apply hR0
    have hmem := Set.mem_Icc.1 hz
    apply Set.mem_Icc.2
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact (neg_le_neg hrr0).trans (hmem.1 i)
    · exact (hmem.2 i).trans hrr0
  have hsource : Set.Icc (fun _ => -r) (fun _ => r) ⊆ h.source := by
    intro z hz
    exact (hW z (hR hz)).2.1
  -- h''R contains a cube around 0
  have hball_sub_R : Metric.ball (0 : Ambient 2) (r/2) ⊆ Set.Icc (fun _ => -r) (fun _ => r) := by
    intro z hz
    have hdist : dist z 0 < r/2 := Metric.mem_ball.1 hz
    have habs : ∀ i, |z i| < r := by
      intro i
      have h1 : dist (z i) ((0 : Ambient 2) i) ≤ dist z (0 : Ambient 2) := dist_le_pi_dist z (0 : Ambient 2) i
      simp only [Pi.zero_apply] at h1
      rw [dist_zero_right, Real.norm_eq_abs] at h1
      exact lt_of_le_of_lt h1 (lt_trans hdist (by linarith))
    apply Set.mem_Icc.2
    exact ⟨fun i => (abs_lt.1 (habs i)).1.le, fun i => (abs_lt.1 (habs i)).2.le⟩
  have hball_sub_source : Metric.ball (0 : Ambient 2) (r/2) ⊆ h.source :=
    hball_sub_R.trans hsource
  have hball_open : IsOpen (Metric.ball (0 : Ambient 2) (r/2)) := Metric.isOpen_ball
  have himage_open : IsOpen (h '' Metric.ball (0 : Ambient 2) (r/2)) :=
    h.isOpen_image_of_subset_source hball_open hball_sub_source
  have h0image : (0 : Ambient 2) ∈ h '' Metric.ball (0 : Ambient 2) (r/2) := by
    refine ⟨0, Metric.mem_ball_self (by linarith), ?_⟩
    exact hh0eq
  obtain ⟨a, ha, haR⟩ := exists_cube_subset himage_open h0image
  have haR' : Set.Icc (fun _ => -a) (fun _ => a) ⊆ h '' Set.Icc (fun _ => -r) (fun _ => r) :=
    haR.trans (Set.image_mono hball_sub_R)
  -- choose σ, M, J, k
  set σ := min r (a^2/(8*r))
  have ha2 : 0 < a^2 := sq_pos_of_pos ha
  have hσpos : 0 < σ := lt_min hr (div_pos ha2 (by linarith))
  have hσr : σ ≤ r := min_le_left _ _
  have hσ8 : σ ≤ 1/8 := hσr.trans hr8
  have hσa : σ ≤ a^2/(8*r) := min_le_right _ _
  set M := max 1 (8*r^2/a^2)
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hMa : 8*r^2/a^2 ≤ M := le_max_right _ _
  obtain ⟨J, hJ⟩ := exists_J_ge σ hσpos hσ8 M
  obtain ⟨k, hJk, htail⟩ := exists_tail J r σ hr hσpos
  have hSmeas : MeasurableSet (Stay Ffun k (Set.Icc (fun _ => -r) (fun _ => r))) :=
    Stay_measurable Ffun k _ Ffun_contDiff.continuous isClosed_Icc
  have hSsource : Stay Ffun k (Set.Icc (fun _ => -r) (fun _ => r)) ⊆ h.source := by
    intro z hz
    exact hsource (hz 0 (Nat.zero_le k))
  have hStay_image : h '' Stay Ffun k (Set.Icc (fun _ => -r) (fun _ => r)) =
      Stay Alin k (h '' Set.Icc (fun _ => -r) (fun _ => r)) := Stay_image_eq hW hR
  have hvol_image : volume (h '' Stay Ffun k (Set.Icc (fun _ => -r) (fun _ => r))) =
      volume (Stay Ffun k (Set.Icc (fun _ => -r) (fun _ => r))) :=
    volume_image_eq hhpv hSmeas hSsource
  have hStay_mono : Stay Alin k (Set.Icc (fun _ => -a) (fun _ => a)) ⊆
      Stay Alin k (h '' Set.Icc (fun _ => -r) (fun _ => r)) := Stay_mono haR'
  have hlower : ENNReal.ofReal (4*a^2/2^k) ≤
      volume (Stay Ffun k (Set.Icc (fun _ => -r) (fun _ => r))) := by
    rw [← hvol_image, hStay_image]
    exact (linear_stay_volume_lower a ha k).trans (measure_mono hStay_mono)
  have hupper := volume_stay_le r σ k J M hr hr8 hσpos hσr hJk htail hM hJ
  -- compare real bounds
  have h2k : (0 : ℝ) < 2^k := by positivity
  have h4a : 0 < 4*a^2/2^k := div_pos (by positivity) h2k
  have hσbound : 4*σ*r ≤ a^2/2 := by
    have h := mul_le_mul_of_nonneg_left hσa (by linarith : (0 : ℝ) ≤ 4*r)
    have heq : 4*r*(a^2/(8*r)) = a^2/2 := by
      field_simp [hr.ne']
      ring
    rw [heq] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hMlow_pos : 0 < 8*r^2/a^2 := div_pos (by positivity) ha2
  have hinv : 1/M ≤ a^2/(8*r^2) := by
    have h := one_div_le_one_div_of_le hMlow_pos hMa
    rwa [one_div_div] at h
  have hMbound : 4*r^2/M ≤ a^2/2 := by
    have h := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4*r^2)
    have heq : 4*r^2*(a^2/(8*r^2)) = a^2/2 := by
      field_simp [hr2.ne']
      ring
    rw [heq] at h
    have h1 : 4*r^2/M = 4*r^2*(1/M) := by ring
    rwa [h1]
  have hsum : 4*σ*r + 4*r^2/M ≤ a^2 := by linarith
  have hsumlt : 4*σ*r + 4*r^2/M < 4*a^2 := lt_of_le_of_lt hsum (by nlinarith [ha2])
  have hL : (2*σ)*((2*r)/2^k) + (2*r)*(((2*r)/2^k)/M) = (4*σ*r + 4*r^2/M)/2^k := by
    field_simp [h2k.ne', hMpos.ne']
    ring
  have hLlt : (2*σ)*((2*r)/2^k) + (2*r)*(((2*r)/2^k)/M) < 4*a^2/2^k := by
    rw [hL]
    exact div_lt_div_of_pos_right hsumlt h2k
  have hcontra : ENNReal.ofReal (4*a^2/2^k) < ENNReal.ofReal (4*a^2/2^k) :=
    lt_of_le_of_lt (hlower.trans hupper) ((ENNReal.ofReal_lt_ofReal_iff h4a).2 hLlt)
  exact lt_irrefl _ hcontra

end

/-! ## Bridge to the merged statement -/

namespace Src.S_mo_231510.Bridge

open MeasureTheory Topology

/-- The identification of `EuclideanSpace ℝ (Fin n)` with `Fin n → ℝ`. -/
noncomputable abbrev eucl (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Ambient n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

lemma volume_image_eucl {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    volume (eucl n '' C) = volume C := by
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  exact (MeasurePreserving.symm _
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))).measure_preimage_equiv C

lemma volume_image_eucl_symm {n : ℕ} (B : Set (Ambient n)) :
    volume ((eucl n).symm '' B) = volume B := by
  rw [ContinuousLinearEquiv.image_symm_eq_preimage]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv B

lemma volume_image_of_pv {n : ℕ} {e : OpenPartialHomeomorph (Ambient n) (Ambient n)}
    (hpv : PreservesVolume e) {S : Set (Ambient n)} (hS : MeasurableSet S) (hSs : S ⊆ e.source) :
    volume (e '' S) = volume S := by
  have hs : MeasurableSet e.source := e.open_source.measurableSet
  have ht : MeasurableSet e.target := e.open_target.measurableSet
  have hf : Measurable (fun y : e.source => e (y : Ambient n)) :=
    (continuousOn_iff_continuous_domRestrict.1 e.continuousOn_toFun).measurable
  have hemb : MeasurableEmbedding (fun y : e.source => e (y : Ambient n)) := by
    have hcomp : (fun y : e.source => e (y : Ambient n)) =
        (fun y : e.target => (y : Ambient n)) ∘ e.toHomeomorphSourceTarget := by
      funext y
      simp
    rw [hcomp]
    exact (MeasurableEmbedding.subtype_coe ht).comp e.toHomeomorphSourceTarget.measurableEmbedding
  have hS' : MeasurableSet (Subtype.val ⁻¹' S : Set e.source) := hS.preimage measurable_subtype_coe
  have himage : (fun y : e.source => e (y : Ambient n)) '' (Subtype.val ⁻¹' S) = e '' S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hSs hy⟩, hy, rfl⟩
  have himage_meas : MeasurableSet (e '' S) := himage ▸ hemb.measurableSet_image' hS'
  have hrestrict := hpv.restrict_image_emb hemb (Subtype.val ⁻¹' S)
  have hmeasure := (Measure.ext_iff.1 hrestrict.map_eq) Set.univ MeasurableSet.univ
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hmeasure
  have hcomap : (Measure.comap (Subtype.val : e.source → Ambient n) volume) (Subtype.val ⁻¹' S) =
      volume S := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => hs.subtype_image ht) volume hS']
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hSs hz⟩, hz, rfl⟩
  have hsub : e '' S ⊆ e.target := (Set.image_mono hSs).trans e.toPartialEquiv.image_source_subset
  have htarget : (volume.restrict e.target) (e '' S) = volume (e '' S) := by
    rw [Measure.restrict_apply himage_meas, Set.inter_eq_left.2 hsub]
  rw [hcomap, himage, htarget] at hmeasure
  exact hmeasure.symm

lemma pv_of_image {n : ℕ} (h : OpenPartialHomeomorph (Ambient n) (Ambient n))
    (H : ∀ S ⊆ h.source, MeasurableSet S → volume (h '' S) = volume S) : PreservesVolume h := by
  unfold PreservesVolume
  have hs : MeasurableSet h.source := h.open_source.measurableSet
  have hφ : Measurable (fun y : h.source => h (y : Ambient n)) :=
    (continuousOn_iff_continuous_domRestrict.1 h.continuousOn_toFun).measurable
  refine ⟨hφ, ?_⟩
  ext B hB
  have hpre : MeasurableSet ((fun y : h.source => h (y : Ambient n)) ⁻¹' B) := hφ hB
  rw [Measure.map_apply hφ hB, Measure.restrict_apply hB,
    Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hs.subtype_image ht) volume hpre]
  have hval : Subtype.val '' ((fun y : h.source => h (y : Ambient n)) ⁻¹' B) =
      h.source ∩ h ⁻¹' B := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hz, hzB⟩
      exact ⟨⟨z, hz⟩, hzB, rfl⟩
  have hmeas : MeasurableSet (h.source ∩ h ⁻¹' B) := hval ▸ hs.subtype_image hpre
  have himg : h '' (h.source ∩ h ⁻¹' B) = B ∩ h.target := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
      exact ⟨hyB, h.map_source hy⟩
    · rintro ⟨hzB, hz⟩
      refine ⟨h.symm z, ⟨h.map_target hz, ?_⟩, h.right_inv hz⟩
      show h (h.symm z) ∈ B
      rw [h.right_inv hz]
      exact hzB
  rw [hval, ← himg, H _ Set.inter_subset_left hmeas]

/-- The merged statement implies our `Claim`. -/
theorem claim_of_main
    (hm : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)),
      ContDiffAt ℝ 1 f x → f x = x → OMA.S_mo_231510.IsHyperbolic (fderiv ℝ f x) →
      (∃ U ∈ 𝓝 x, ∀ S ⊆ U, MeasurableSet S → volume (f '' S) = volume S) →
        ∃ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
          x ∈ h.source ∧ h x = 0 ∧
            (∀ S ⊆ h.source, MeasurableSet S → volume (h '' S) = volume S) ∧
            ∀ y ∈ h.source, f y ∈ h.source → h (f y) = fderiv ℝ f x (h y)) :
    Claim := by
  intro n x f e A hx hfix hpv hhyp
  have hcdOn : ContDiffOn ℝ 1 (fun y : Ambient n => e y) e.source :=
    contMDiffOn_iff_contDiffOn.1 f.contMDiffOn_toFun
  have hcd : ContDiffAt ℝ 1 (fun y : Ambient n => e y) x :=
    hcdOn.contDiffAt (e.open_source.mem_nhds hx)
  have hA : HasFDerivAt (fun y : Ambient n => e y) A x :=
    (hcd.differentiableAt (by norm_num)).hasFDerivAt
  let x' : EuclideanSpace ℝ (Fin n) := (eucl n).symm x
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => (eucl n).symm (e (eucl n z))
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((eucl n).symm : Ambient n →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (A.comp (eucl n : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n))
  have hx'e : eucl n x' = x := (eucl n).apply_symm_apply x
  have hgy : ∀ y, g ((eucl n).symm y) = (eucl n).symm (e y) := by
    intro y
    show (eucl n).symm (e (eucl n ((eucl n).symm y))) = (eucl n).symm (e y)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hD : HasFDerivAt g D x' := by
    have hA' : HasFDerivAt (fun y : Ambient n => e y) A (eucl n x') := by
      rw [hx'e]
      exact hA
    have h1 : HasFDerivAt (fun z => e (eucl n z))
        (A.comp (eucl n : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n)) x' :=
      hA'.comp x' (eucl n).hasFDerivAt
    exact (eucl n).symm.hasFDerivAt.comp x' h1
  have hgcd : ContDiffAt ℝ 1 g x' := by
    have hcd' : ContDiffAt ℝ 1 (fun y : Ambient n => e y) (eucl n x') := by
      rw [hx'e]
      exact hcd
    have h1 : ContDiffAt ℝ 1 (fun z => e (eucl n z)) x' :=
      hcd'.comp x' (eucl n).contDiff.contDiffAt
    exact (eucl n).symm.contDiff.contDiffAt.comp x' h1
  have hgfix : g x' = x' := by
    rw [hgy, hfix]
  have hhyp' : OMA.S_mo_231510.IsHyperbolic (fderiv ℝ g x') := by
    rw [hD.fderiv]
    intro z hz1 hz0
    apply hhyp z _ hz1
    have hconj : D.toLinearMap = ((eucl n).symm.toLinearEquiv).conj A.toLinearMap := by
      ext v
      simp [D, LinearEquiv.conj_apply]
    rw [hconj, LinearEquiv.charpoly_conj] at hz0
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact hz0
  have hvol : ∃ U ∈ 𝓝 x', ∀ S ⊆ U, MeasurableSet S → volume (g '' S) = volume S := by
    refine ⟨eucl n ⁻¹' e.source,
      (e.open_source.preimage (eucl n).continuous).mem_nhds (by show eucl n x' ∈ e.source; rw [hx'e]; exact hx),
      ?_⟩
    intro S hSU hS
    have himg : g '' S = (eucl n).symm '' ((fun y : Ambient n => e y) '' (eucl n '' S)) := by
      rw [Set.image_image, Set.image_image]
    have hS0 : MeasurableSet (eucl n '' S) := by
      rw [ContinuousLinearEquiv.image_eq_preimage_symm]
      exact hS.preimage (eucl n).symm.continuous.measurable
    have hS0s : eucl n '' S ⊆ e.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact hSU hz
    rw [himg, volume_image_eucl_symm, volume_image_of_pv hpv hS0 hS0s, volume_image_eucl]
  obtain ⟨h', hx', h0', hvol', hconj'⟩ := hm n g x' hgcd hgfix hhyp' hvol
  let h : OpenPartialHomeomorph (Ambient n) (Ambient n) :=
    (eucl n).symm.toHomeomorph.transOpenPartialHomeomorph (h'.transHomeomorph (eucl n).toHomeomorph)
  have hh_apply : ∀ y, h y = eucl n (h' ((eucl n).symm y)) := fun y => rfl
  have hh_source : ∀ y, y ∈ h.source ↔ (eucl n).symm y ∈ h'.source := fun y => Iff.rfl
  have hxh : x ∈ h.source := (hh_source x).2 hx'
  refine ⟨h, hxh, ?_, ?_, ?_⟩
  · rw [hh_apply]
    show eucl n (h' x') = 0
    rw [h0', map_zero]
  · apply pv_of_image h
    intro S hS hSm
    have himg : h '' S = eucl n '' (h' '' ((eucl n).symm '' S)) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun y _ => hh_apply y
    have hsub : (eucl n).symm '' S ⊆ h'.source := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hh_source y).1 (hS hy)
    have hmeas : MeasurableSet ((eucl n).symm '' S) := by
      rw [ContinuousLinearEquiv.image_symm_eq_preimage]
      exact hSm.preimage (eucl n).continuous.measurable
    rw [himg, volume_image_eucl, hvol' _ hsub hmeas, volume_image_eucl_symm]
  · refine ⟨(e.source ∩ e ⁻¹' h.source) ∩ h.source,
      (e.isOpen_inter_preimage h.open_source).inter h.open_source, ⟨⟨hx, ?_⟩, hxh⟩, ?_⟩
    · show e x ∈ h.source
      rw [hfix]
      exact hxh
    · rintro y ⟨⟨hye, hyeh⟩, hyh⟩
      refine ⟨hye, hyh, hyeh, ?_⟩
      have hgs : g ((eucl n).symm y) ∈ h'.source := by
        rw [hgy]
        exact (hh_source _).1 hyeh
      have key := hconj' ((eucl n).symm y) ((hh_source y).1 hyh) hgs
      rw [hD.fderiv, hgy] at key
      rw [hh_apply, hh_apply, key]
      show eucl n ((eucl n).symm (A (eucl n (h' ((eucl n).symm y))))) =
        A (eucl n (h' ((eucl n).symm y)))
      rw [ContinuousLinearEquiv.apply_symm_apply]

end Src.S_mo_231510.Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231510.main) :=
  fun hm => Task.claim_fails (Src.S_mo_231510.Bridge.claim_of_main hm)
