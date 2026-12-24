import OMAStatements.S_arxiv_2603_17939
import Mathlib

open scoped Topology ContDiff Matrix ComplexOrder
open OMA.S_arxiv_2603_17939

private def conjCLE (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ) where
  toFun := conjVec
  map_add' x y := by ext j; simp [conjVec]
  map_smul' r x := by ext j; simp [conjVec, Complex.real_smul]
  invFun := conjVec
  left_inv x := by ext j; simp [conjVec]
  right_inv x := by ext j; simp [conjVec]
  continuous_toFun := continuous_pi fun j => Complex.continuous_conj.comp (continuous_apply j)
  continuous_invFun := continuous_pi fun j => Complex.continuous_conj.comp (continuous_apply j)

private lemma conjVec_conjVec {n : ℕ} (z : Fin n → ℂ) : conjVec (conjVec z) = z := by
  ext j; simp [conjVec]

private lemma conjVec_I_smul {n : ℕ} (v : Fin n → ℂ) :
    conjVec (Complex.I • v) = -(Complex.I • conjVec v) := by
  ext j; simp [conjVec]

private noncomputable def leviForm {n : ℕ} (f : (Fin n → ℂ) → ℝ) (y v : Fin n → ℂ) : ℝ :=
  sndDeriv f y v v + sndDeriv f y (Complex.I • v) (Complex.I • v)

private lemma complexHessian_isHermitian {n : ℕ} {f : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f y) : (complexHessian f y).IsHermitian := by
  have hsymm : IsSymmSndFDerivAt ℝ f y := hf.isSymmSndFDerivAt (by simp)
  ext j k
  apply Complex.ext
  · simp only [Matrix.conjTranspose_apply, Complex.star_def, complexHessian, sndDeriv,
      Complex.conj_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    rw [hsymm.eq (Pi.single k 1) (Pi.single j 1),
      hsymm.eq (Pi.single k Complex.I) (Pi.single j Complex.I)]
    ring
  · simp only [Matrix.conjTranspose_apply, Complex.star_def, complexHessian, sndDeriv,
      Complex.conj_im, Complex.sub_im, Complex.div_ofNat_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    rw [hsymm.eq (Pi.single k 1) (Pi.single j Complex.I),
      hsymm.eq (Pi.single k Complex.I) (Pi.single j 1)]
    ring

private lemma vec_expand_real {n : ℕ} (v : Fin n → ℂ) :
    v = ∑ j : Fin n, ((v j).re • (Pi.single j 1 : Fin n → ℂ) +
      (v j).im • (Pi.single j Complex.I : Fin n → ℂ)) := by
  ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  rw [Finset.sum_eq_single k]
  · simp [Complex.re_add_im]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma I_smul_expand_real {n : ℕ} (v : Fin n → ℂ) :
    Complex.I • v = ∑ j : Fin n, ((-(v j).im) • (Pi.single j 1 : Fin n → ℂ) +
      (v j).re • (Pi.single j Complex.I : Fin n → ℂ)) := by
  ext k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply, Complex.real_smul]
  rw [Finset.sum_eq_single k]
  · simp only [Pi.single_eq_same, mul_one]
    apply Complex.ext <;> simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma bilin_quad_expand {n : ℕ}
    (B : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) (v : Fin n → ℂ) :
    B v v + B (Complex.I • v) (Complex.I • v) =
      ∑ j : Fin n, ∑ k : Fin n,
        (((v j).re * (v k).re + (v j).im * (v k).im) *
            (B (Pi.single j 1) (Pi.single k 1) +
              B (Pi.single j Complex.I) (Pi.single k Complex.I)) +
          ((v j).re * (v k).im - (v j).im * (v k).re) *
            (B (Pi.single j 1) (Pi.single k Complex.I) -
              B (Pi.single j Complex.I) (Pi.single k 1))) := by
  have expand_pair : ∀ u : Fin n → ℂ, ∀ a b : Fin n → ℝ,
      u = ∑ j : Fin n, (a j • (Pi.single j 1 : Fin n → ℂ) +
        b j • (Pi.single j Complex.I : Fin n → ℂ)) →
      B u u = ∑ j : Fin n, ∑ k : Fin n,
        (a j * a k * B (Pi.single j 1) (Pi.single k 1) +
         a j * b k * B (Pi.single j 1) (Pi.single k Complex.I) +
         b j * a k * B (Pi.single j Complex.I) (Pi.single k 1) +
         b j * b k * B (Pi.single j Complex.I) (Pi.single k Complex.I)) := by
    intro u a b hu
    conv_lhs => rw [hu]
    let w : Fin n → (Fin n → ℂ) := fun j => a j • (Pi.single j 1 : Fin n → ℂ) + b j • (Pi.single j Complex.I : Fin n → ℂ)
    change B (∑ j : Fin n, w j) (∑ k : Fin n, w k) = _
    have houter : B (∑ j : Fin n, w j) = ∑ j : Fin n, B (w j) := map_sum B w Finset.univ
    rw [houter, sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [w, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [expand_pair v (fun j => (v j).re) (fun j => (v j).im) (vec_expand_real v),
    expand_pair (Complex.I • v) (fun j => -(v j).im) (fun j => (v j).re) (I_smul_expand_real v)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma dotProduct_complexHessian_re {n : ℕ} {f : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ}
    (v : Fin n → ℂ) :
    (star v ⬝ᵥ (complexHessian f y *ᵥ v)).re = leviForm f y v / 4 := by
  have h1 : star v ⬝ᵥ (complexHessian f y *ᵥ v) =
      ∑ j : Fin n, ∑ k : Fin n, starRingEnd ℂ (v j) * complexHessian f y j k * v k := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [h1, Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [leviForm, sndDeriv, sndDeriv, bilin_quad_expand, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [complexHessian, sndDeriv, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma im_quad_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (v : Fin n → ℂ) : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have h : starRingEnd ℂ (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul,
      Pi.star_apply, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have hkj : starRingEnd ℂ (M k j) = M j k := by
      have := congr_fun (congr_fun hM.eq j) k
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    rw [hkj]; ring
  exact Complex.conj_eq_iff_im.mp h

private lemma complexHessian_posSemidef_iff {n : ℕ} {f : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f y) :
    (complexHessian f y).PosSemidef ↔ ∀ v : Fin n → ℂ, 0 ≤ leviForm f y v := by
  have hH : (complexHessian f y).IsHermitian := complexHessian_isHermitian hf
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩ v
    have hv := (Complex.le_def.mp (hpos v)).1
    simp only [Complex.zero_re, dotProduct_complexHessian_re] at hv
    linarith
  · intro h
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, dotProduct_complexHessian_re]
      linarith [h v]
    · have him := im_quad_eq_zero hH v
      exact him.symm

private lemma complexHessian_posDef_iff {n : ℕ} {f : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f y) :
    (complexHessian f y).PosDef ↔ ∀ v : Fin n → ℂ, v ≠ 0 → 0 < leviForm f y v := by
  have hH : (complexHessian f y).IsHermitian := complexHessian_isHermitian hf
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩ v hv
    have hlt := Complex.lt_def.mp (hpos hv)
    simp only [Complex.zero_re, dotProduct_complexHessian_re] at hlt
    linarith
  · intro h
    refine ⟨hH, fun v hv => ?_⟩
    rw [Complex.lt_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, dotProduct_complexHessian_re]
      linarith [h v hv]
    · have him := im_quad_eq_zero hH v
      exact him.symm

private lemma fderiv_antiholo {n : ℕ} {g : (Fin n → ℂ) → (Fin n → ℂ)} {x : Fin n → ℂ}
    (hg : ContDiffAt ℂ 2 (fun w => g (conjVec w)) (conjVec x)) :
    ContDiffAt ℝ 2 g x ∧
      ∀ v : Fin n → ℂ, fderiv ℝ g x (Complex.I • v) = -(Complex.I • fderiv ℝ g x v) := by
  let h : (Fin n → ℂ) → (Fin n → ℂ) := fun w => g (conjVec w)
  have hcomp : g = h ∘ conjCLE n := by
    ext w j; simp [h, conjCLE, conjVec_conjVec]
  have hcd : ContDiffAt ℝ 2 g x := by
    rw [hcomp]
    exact (hg.restrict_scalars ℝ).comp x (conjCLE n).contDiff.contDiffAt
  have hdh : HasFDerivAt h ((fderiv ℂ h (conjVec x)).restrictScalars ℝ) (conjVec x) :=
    ((hg.differentiableAt (by simp)).hasFDerivAt).restrictScalars ℝ
  have hdg : HasFDerivAt g
      (((fderiv ℂ h (conjVec x)).restrictScalars ℝ).comp (conjCLE n).toContinuousLinearMap) x := by
    rw [hcomp]
    exact hdh.comp x (conjCLE n).hasFDerivAt
  refine ⟨hcd, fun v => ?_⟩
  rw [hdg.fderiv]
  change (fderiv ℂ h (conjVec x)) (conjVec (Complex.I • v)) =
    -(Complex.I • (fderiv ℂ h (conjVec x)) (conjVec v))
  rw [conjVec_I_smul, map_neg, map_smul]

private lemma fderiv_apply_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {z w : E}
    (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (fun x => fderiv ℝ g x w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ g) z)) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp z hd.hasFDerivAt

private lemma antiholo_harmonic {n : ℕ} {g : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hg : ContDiffAt ℝ 2 g z)
    (hanti : ∀ᶠ x in 𝓝 z, ∀ v : Fin n → ℂ,
      fderiv ℝ g x (Complex.I • v) = -(Complex.I • fderiv ℝ g x v))
    (v : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ g) z v v +
      fderiv ℝ (fderiv ℝ g) z (Complex.I • v) (Complex.I • v) = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ g z := hg.isSymmSndFDerivAt (by simp)
  have hrel : ∀ u : Fin n → ℂ,
      fderiv ℝ (fderiv ℝ g) z u (Complex.I • v) =
        -(Complex.I • fderiv ℝ (fderiv ℝ g) z u v) := by
    intro u
    have heq : (fun x => fderiv ℝ g x (Complex.I • v)) =ᶠ[𝓝 z]
        (fun x => -(Complex.I • fderiv ℝ g x v)) := by
      filter_upwards [hanti] with x hx
      exact hx v
    have hlhs : HasFDerivAt (fun x => fderiv ℝ g x (Complex.I • v))
        ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (Complex.I • v)).comp
          (fderiv ℝ (fderiv ℝ g) z)) z := fderiv_apply_deriv hg
    let negICLM : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      { toFun := fun y => -(Complex.I • y)
        map_add' := fun a b => by rw [smul_add, neg_add]
        map_smul' := fun r a => by dsimp; rw [smul_neg, smul_comm]
        cont := continuous_neg.comp (continuous_const_smul Complex.I) }
    have hrhs : HasFDerivAt (fun x => negICLM (fderiv ℝ g x v))
        (negICLM.comp ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) v).comp
          (fderiv ℝ (fderiv ℝ g) z))) z :=
      negICLM.hasFDerivAt.comp z (fderiv_apply_deriv hg)
    have hfeq := (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs
    have happ := congr_arg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L u) hfeq
    simpa [negICLM] using happ
  have h1 := hrel (Complex.I • v)
  rw [hsymm.eq (Complex.I • v) v, hrel v] at h1
  rw [h1]
  simp [smul_smul, Complex.I_mul_I]

private lemma leviForm_comp_antiholo {n : ℕ}
    {f : (Fin n → ℂ) → ℝ} {g : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f (g z))
    (hg : ContDiffAt ℝ 2 g z)
    (hanti : ∀ᶠ x in 𝓝 z, ∀ v : Fin n → ℂ,
      fderiv ℝ g x (Complex.I • v) = -(Complex.I • fderiv ℝ g x v))
    (v : Fin n → ℂ) :
    leviForm (f ∘ g) z v = leviForm f (g z) (fderiv ℝ g z v) := by
  have hdg_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ g x := by
    obtain ⟨u, hu, hcu⟩ := hg.contDiffOn le_rfl (by simp)
    rcases mem_nhds_iff.mp hu with ⟨t, htu, ht_open, hzt⟩
    filter_upwards [ht_open.mem_nhds hzt] with x hx
    exact ((hcu.mono htu).contDiffAt (ht_open.mem_nhds hx)).differentiableAt two_ne_zero
  have hdf_ev : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f (g x) := by
    obtain ⟨u, hu, hcu⟩ := hf.contDiffOn le_rfl (by simp)
    rcases mem_nhds_iff.mp hu with ⟨t, htu, ht_open, hzt⟩
    have hcont : ContinuousAt g z := hg.continuousAt
    filter_upwards [hcont.eventually (ht_open.mem_nhds hzt)] with x hx
    exact ((hcu.mono htu).contDiffAt (ht_open.mem_nhds hx)).differentiableAt two_ne_zero
  have hchain : ∀ w : Fin n → ℂ,
      sndDeriv (f ∘ g) z w w =
        sndDeriv f (g z) (fderiv ℝ g z w) (fderiv ℝ g z w) +
          fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z w w) := by
    intro w
    have hcomp_ev : (fun x => fderiv ℝ (f ∘ g) x w) =ᶠ[𝓝 z]
        (fun x => fderiv ℝ f (g x) (fderiv ℝ g x w)) := by
      filter_upwards [hdf_ev, hdg_ev] with x hfx hgx
      rw [fderiv_comp x hfx hgx, ContinuousLinearMap.comp_apply]
    have hfg : ContDiffAt ℝ 2 (f ∘ g) z := hf.comp z hg
    have hlhs : HasFDerivAt (fun x => fderiv ℝ (f ∘ g) x w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (f ∘ g)) z)) z :=
      fderiv_apply_deriv hfg
    have h1 : HasFDerivAt (fun x => fderiv ℝ f (g x))
        ((fderiv ℝ (fderiv ℝ f) (g z)).comp (fderiv ℝ g z)) z :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp
        z (hg.differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun x => fderiv ℝ g x w)
        ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) w).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
      fderiv_apply_deriv hg
    have hrhs := h1.clm_apply h2
    have heq := (hlhs.congr_of_eventuallyEq hcomp_ev.symm).unique hrhs
    have happ := congr_arg (fun L : (Fin n → ℂ) →L[ℝ] ℝ => L w) heq
    simpa [sndDeriv, add_comm] using happ
  have hharm := antiholo_harmonic hg hanti v
  have hAv : fderiv ℝ g z (Complex.I • v) = -(Complex.I • fderiv ℝ g z v) :=
    hanti.self_of_nhds v
  rw [leviForm, hchain v, hchain (Complex.I • v), hAv]
  have hneg : sndDeriv f (g z) (-(Complex.I • fderiv ℝ g z v)) (-(Complex.I • fderiv ℝ g z v)) =
      sndDeriv f (g z) (Complex.I • fderiv ℝ g z v) (Complex.I • fderiv ℝ g z v) := by
    simp [sndDeriv]
  rw [hneg, leviForm]
  have hzero : fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z v v) +
      fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z (Complex.I • v) (Complex.I • v)) = 0 := by
    rw [← map_add, hharm, map_zero]
  linarith

private lemma sndDeriv_congr {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ}
    (h : f₁ =ᶠ[𝓝 y] f₂) :
    complexHessian f₁ y = complexHessian f₂ y := by
  have hd : fderiv ℝ f₁ =ᶠ[𝓝 y] fderiv ℝ f₂ := by
    filter_upwards [h.eventually_nhds] with w hw
    exact Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hw
  have hd2 : fderiv ℝ (fderiv ℝ f₁) y = fderiv ℝ (fderiv ℝ f₂) y := hd.fderiv_eq
  ext j k
  simp [complexHessian, sndDeriv, hd2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17939.main := by
  intro n X _ _ _ Y _ _ _ σ ⟨hσ_cont, hσ_symm_cont, hσ_holo, hσ_inv_holo⟩ ψ
  have key : ∀ eX ∈ atlas (Fin n → ℂ) X, ∀ z ∈ eX.target,
      let x := eX.symm z
      let eY := chartAt (Fin n → ℂ) (σ x)
      let g := fun w => eY (σ (eX.symm w))
      let f := ψ ∘ eY.symm
      complexHessian (ψ ∘ σ ∘ eX.symm) z = complexHessian (f ∘ g) z ∧
      ContDiffAt ℝ 2 g z ∧
      Function.Injective (fderiv ℝ g z) ∧
      (∀ᶠ w in 𝓝 z, ∀ v : Fin n → ℂ,
        fderiv ℝ g w (Complex.I • v) = -(Complex.I • fderiv ℝ g w v)) ∧
      eY ∈ atlas (Fin n → ℂ) Y ∧
      g z ∈ eY.target := by
    intro eX heX z hz
    let x := eX.symm z
    let eY := chartAt (Fin n → ℂ) (σ x)
    have heY : eY ∈ atlas (Fin n → ℂ) Y := chart_mem_atlas (Fin n → ℂ) (σ x)
    let g : (Fin n → ℂ) → (Fin n → ℂ) := fun w => eY (σ (eX.symm w))
    let h : (Fin n → ℂ) → (Fin n → ℂ) := fun w => eX (σ.symm (eY.symm w))
    let f : (Fin n → ℂ) → ℝ := ψ ∘ eY.symm
    let U : Set (Fin n → ℂ) := eX.target ∩ eX.symm ⁻¹' (σ ⁻¹' eY.source)
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro w hw
      have h1 : eX.target ∈ 𝓝 w := eX.open_target.mem_nhds hw.1
      have h2 : eX.symm ⁻¹' (σ ⁻¹' eY.source) ∈ 𝓝 w :=
        (eX.continuousOn_symm.continuousAt h1).eventually
          ((eY.open_source.preimage hσ_cont).mem_nhds hw.2)
      exact Filter.inter_mem h1 h2
    have hzU : z ∈ U := ⟨hz, mem_chart_source (Fin n → ℂ) (σ x)⟩
    have hg_gz : g z ∈ eY.target := eY.map_source hzU.2
    have hg_anti_at : ∀ w ∈ U, ContDiffAt ℂ 2 (fun t => g (conjVec t)) (conjVec w) :=
      fun w hw => hσ_holo eX heX eY heY w hw.1 hw.2
    have hg_cd : ContDiffAt ℝ 2 g z := (fderiv_antiholo (hg_anti_at z hzU)).1
    have hanti : ∀ᶠ w in 𝓝 z, ∀ v : Fin n → ℂ,
        fderiv ℝ g w (Complex.I • v) = -(Complex.I • fderiv ℝ g w v) := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      exact (fderiv_antiholo (hg_anti_at w hw)).2
    have hh_cd : ContDiffAt ℝ 2 h (g z) :=
      (fderiv_antiholo (hσ_inv_holo eY heY eX heX (g z) hg_gz (by
        simp [g, eY.left_inv hzU.2, eX.map_target hz]))).1
    have hhg : h ∘ g =ᶠ[𝓝 z] id := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      simp [h, g, eY.left_inv hw.2, eX.right_inv hw.1]
    have hinj : Function.Injective (fderiv ℝ g z) := by
      have hcomp := fderiv_comp z (hh_cd.differentiableAt two_ne_zero)
        (hg_cd.differentiableAt two_ne_zero)
      have hid : fderiv ℝ (h ∘ g) z = ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
        rw [hhg.fderiv_eq, fderiv_id]
      rw [hid] at hcomp
      intro u v huv
      have := congr_arg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L u) hcomp
      have h2 := congr_arg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L v) hcomp
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at this h2
      rw [this, h2, huv]
    have hfeq : (ψ ∘ σ ∘ eX.symm) =ᶠ[𝓝 z] (f ∘ g) := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      simp [f, g, eY.left_inv hw.2]
    exact ⟨sndDeriv_congr hfeq, hg_cd, hinj, hanti, heY, hg_gz⟩
  constructor
  · intro hψ eX heX z hz
    let eY := chartAt (Fin n → ℂ) (σ (eX.symm z))
    let g := fun w => eY (σ (eX.symm w))
    let f := ψ ∘ eY.symm
    obtain ⟨hH, hg_cd, _, hanti, heY, hgz⟩ := key eX heX z hz
    obtain ⟨hf_cd, hf_psd⟩ := hψ eY heY (g z) hgz
    have hcomp_cd : ContDiffAt ℝ 2 (f ∘ g) z := hf_cd.comp z hg_cd
    have hfeq : (ψ ∘ σ ∘ eX.symm) =ᶠ[𝓝 z] (f ∘ g) := by
      let U : Set (Fin n → ℂ) := eX.target ∩ eX.symm ⁻¹' (σ ⁻¹' eY.source)
      have hU_open : IsOpen U := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have h1 : eX.target ∈ 𝓝 w := eX.open_target.mem_nhds hw.1
        have h2 : eX.symm ⁻¹' (σ ⁻¹' eY.source) ∈ 𝓝 w :=
          (eX.continuousOn_symm.continuousAt h1).eventually
            ((eY.open_source.preimage hσ_cont).mem_nhds hw.2)
        exact Filter.inter_mem h1 h2
      filter_upwards [hU_open.mem_nhds ⟨hz, mem_chart_source (Fin n → ℂ) (σ (eX.symm z))⟩]
        with w hw
      simp [f, g, eY.left_inv hw.2]
    refine ⟨hcomp_cd.congr_of_eventuallyEq hfeq, ?_⟩
    change (complexHessian (ψ ∘ σ ∘ eX.symm) z).PosSemidef
    rw [hH, complexHessian_posSemidef_iff hcomp_cd]
    intro v
    rw [leviForm_comp_antiholo hf_cd hg_cd hanti v]
    exact (complexHessian_posSemidef_iff hf_cd).mp hf_psd (fderiv ℝ g z v)
  · intro hψ eX heX z hz
    let eY := chartAt (Fin n → ℂ) (σ (eX.symm z))
    let g := fun w => eY (σ (eX.symm w))
    let f := ψ ∘ eY.symm
    obtain ⟨hH, hg_cd, hinj, hanti, heY, hgz⟩ := key eX heX z hz
    obtain ⟨hf_cd, hf_pd⟩ := hψ eY heY (g z) hgz
    have hcomp_cd : ContDiffAt ℝ 2 (f ∘ g) z := hf_cd.comp z hg_cd
    have hfeq : (ψ ∘ σ ∘ eX.symm) =ᶠ[𝓝 z] (f ∘ g) := by
      let U : Set (Fin n → ℂ) := eX.target ∩ eX.symm ⁻¹' (σ ⁻¹' eY.source)
      have hU_open : IsOpen U := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have h1 : eX.target ∈ 𝓝 w := eX.open_target.mem_nhds hw.1
        have h2 : eX.symm ⁻¹' (σ ⁻¹' eY.source) ∈ 𝓝 w :=
          (eX.continuousOn_symm.continuousAt h1).eventually
            ((eY.open_source.preimage hσ_cont).mem_nhds hw.2)
        exact Filter.inter_mem h1 h2
      filter_upwards [hU_open.mem_nhds ⟨hz, mem_chart_source (Fin n → ℂ) (σ (eX.symm z))⟩]
        with w hw
      simp [f, g, eY.left_inv hw.2]
    refine ⟨hcomp_cd.congr_of_eventuallyEq hfeq, ?_⟩
    change (complexHessian (ψ ∘ σ ∘ eX.symm) z).PosDef
    rw [hH, complexHessian_posDef_iff hcomp_cd]
    intro v hv
    rw [leviForm_comp_antiholo hf_cd hg_cd hanti v]
    apply (complexHessian_posDef_iff hf_cd).mp hf_pd
    intro h0
    exact hv (hinj (by simpa using h0))
