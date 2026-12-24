import OMAStatements.S_mo_107468
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow

open OMA.S_mo_107468
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

namespace OMA.P_mo_107468

variable {n : ℕ}

noncomputable abbrev liftV : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm

lemma metric (a b : Fin n → ℂ) : stdMetric a b = ⟪liftV a, liftV b⟫_ℝ := by
  simp only [stdMetric, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change _ = (b i * star (a i)).re
  simp [Complex.mul_re, mul_comm]

lemma gram (a b : Fin n → ℂ) :
    stdMetric a b ^ 2 + stdSymp a b ^ 2 ≤ stdNormSq a * stdNormSq b := by
  let z := ⟪liftV a, liftV b⟫_ℂ
  have h := pow_le_pow_left₀ (norm_nonneg z) (norm_inner_le_norm (liftV a) (liftV b)) 2
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← metric, ← metric] at h
  have hr : z.re = stdMetric a b := by
    change Complex.reLm (∑ i, b i * star (a i)) = stdMetric a b
    rw [map_sum]
    unfold stdMetric
    exact Finset.sum_congr rfl fun i _ => by
      change (b i * star (a i)).re = _
      simp [Complex.mul_re, mul_comm]
  have hi : z.im = stdSymp a b := by
    change Complex.imLm (∑ i, b i * star (a i)) = stdSymp a b
    rw [map_sum]
    unfold stdSymp
    exact Finset.sum_congr rfl fun i _ => by
      change (b i * star (a i)).im = _
      simp [Complex.mul_im, mul_comm, sub_eq_add_neg] <;> ring
  simpa [hr, hi, pow_two, stdNormSq] using h

lemma normPos (a : Fin n → ℂ) : 0 < stdNormSq a ↔ a ≠ 0 := by
  rw [stdNormSq, metric, real_inner_self_pos, ne_eq, ← map_zero (liftV (n := n))]
  exact not_congr liftV.injective.eq_iff

lemma normNonneg (a : Fin n → ℂ) : 0 ≤ stdNormSq a := by
  rw [stdNormSq, metric]
  exact real_inner_self_nonneg

lemma conform (b : Fin n → ℂ) :
    stdNormSq (-stdJ b) = stdNormSq b ∧ stdMetric (-stdJ b) b = 0 ∧
    stdSymp (-stdJ b) b = stdNormSq b ∧ stdMetric (-stdJ b) b = 0 := by
  simp [stdNormSq, stdMetric, stdSymp, stdJ, Complex.I_mul_re, Complex.I_mul_im,
    mul_comm, sub_eq_add_neg, add_comm]

lemma calib (a b : Fin n → ℂ) :
    stdMetric a b = stdSymp a (stdJ b) ∧ stdJ (stdJ a) = -a ∧
    energyDensity a b = stdSymp a b + stdNormSq (a + stdJ b) / 2 ∧
    stdSymp a b ≤ areaDensity a b ∧ areaDensity a b ≤ energyDensity a b ∧
    ((stdSymp a b = areaDensity a b ∧ areaDensity a b = energyDensity a b) ↔ a + stdJ b = 0) := by
  have hE : energyDensity a b = stdSymp a b + stdNormSq (a + stdJ b) / 2 := by
    suffices h : stdNormSq (a + stdJ b) = stdNormSq a + stdNormSq b - 2 * stdSymp a b by
      unfold energyDensity
      linarith
    simp only [stdNormSq, stdSymp, stdMetric, stdJ, Pi.add_apply, Complex.add_re, Complex.add_im,
      Complex.I_mul_re, Complex.I_mul_im, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_, hE, ?_, ?_, ?_⟩
  · simp [stdMetric, stdSymp, stdJ, Complex.I_mul_re, Complex.I_mul_im, sub_eq_add_neg]
  · ext i
    simp [stdJ, ← mul_assoc, Complex.I_mul_I]
  · exact Real.le_sqrt_of_sq_le (by linarith [gram a b])
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by unfold energyDensity; linarith [normNonneg a, normNonneg b], ?_⟩
    unfold energyDensity
    nlinarith [sq_nonneg (stdNormSq a - stdNormSq b), sq_nonneg (stdMetric a b)]
  · constructor
    · rintro ⟨h, h'⟩
      by_contra hn
      linarith [(normPos _).2 hn]
    · intro h
      rw [eq_neg_of_add_eq_zero_left h]
      obtain ⟨hn, hg, hw, _⟩ := conform b
      simp [areaDensity, energyDensity, hn, hg, hw, ← pow_two, Real.sqrt_sq (normNonneg b)]

lemma mer (a b : Fin n → ℂ) (h : a + stdJ b = 0) :
    areaDensity a b = stdNormSq b := by
  rw [eq_neg_of_add_eq_zero_left h]
  obtain ⟨hn, hg, _, _⟩ := conform b
  simp [areaDensity, hn, hg, ← pow_two, Real.sqrt_sq (normNonneg b)]

abbrev X := ℝ × ℝ
abbrev es : X := (1, 0)
abbrev et : X := (0, 1)
noncomputable abbrev jMap : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := Complex.I • ContinuousLinearMap.id ℝ _

lemma derivPartial {u : X → Fin n → ℂ} {p : X} (h : ContDiffAt ℝ 2 u p) (d : X) :
    HasFDerivAt (fun q => fderiv ℝ u q d)
      ((ContinuousLinearMap.apply ℝ _ d).comp (fderiv ℝ (fderiv ℝ u) p)) p :=
  (ContinuousLinearMap.apply ℝ (Fin n → ℂ) d).hasFDerivAt.comp p
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

lemma harmonic {u : X → Fin n → ℂ} {p : X} (h : ContDiffAt ℝ 2 u p)
    (hc : (fun q => partialS u q + stdJ (partialT u q)) =ᶠ[nhds p] 0) :
    laplacian u p = 0 := by
  have hd := (derivPartial h es).add (jMap.hasFDerivAt.comp p (derivPartial h et))
  have hz := hc.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ ((fun q => fderiv ℝ u q es) + (⇑jMap ∘ fun q => fderiv ℝ u q et)) p =
    fderiv ℝ (fun _ => (0 : Fin n → ℂ)) p at hz
  rw [hd.fderiv, fderiv_const_apply] at hz
  have hex (d : X) : fderiv ℝ (fderiv ℝ u) p d es +
      stdJ (fderiv ℝ (fderiv ℝ u) p d et) = 0 :=
    congrArg (fun f : X →L[ℝ] (Fin n → ℂ) => f d) hz
  have hm := (h.isSymmSndFDerivAt (by simp)).eq es et
  have hs := hex es
  rw [hm] at hs
  funext i
  have h₁ := congrFun hs i
  have h₂ := congrFun (hex et) i
  simp only [Pi.add_apply, Pi.zero_apply, stdJ] at h₁ h₂
  have hh := congrArg (Complex.I * ·) h₂
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_zero] at hh
  change (fderiv ℝ (fun q => fderiv ℝ u q es) p es) i +
    (fderiv ℝ (fun q => fderiv ℝ u q et) p et) i = 0
  rw [(derivPartial h es).fderiv, (derivPartial h et).fderiv]
  simp only [comp_apply, apply_apply]
  linear_combination h₁ - hh

lemma basisApply (D : X →L[ℝ] (Fin n → ℂ)) (x : X) :
    D x = x.1 • D es + x.2 • D et := by
  have hx : x = x.1 • es + x.2 • et := by ext <;> simp [es, et]
  conv_lhs => rw [hx, map_add, map_smul, map_smul]

lemma regular (D : X →L[ℝ] (Fin n → ℂ)) (h : D es = -stdJ (D et)) (hd : D ≠ 0) :
    Function.Injective D ∧ 0 < stdNormSq (D es) := by
  have hb : D et ≠ 0 := by
    intro hz
    apply hd
    apply ContinuousLinearMap.ext
    intro x
    have hj : stdJ (0 : Fin n → ℂ) = 0 := by
      funext i
      change Complex.I * 0 = 0
      exact mul_zero _
    rw [basisApply, h, hz, hj]
    simp
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hz := map_sub D x y
    rw [hxy, sub_self, basisApply, h] at hz
    obtain ⟨i, hi⟩ : ∃ i, D et i ≠ 0 := by
      by_contra! hh
      exact hb (funext hh)
    have hzi := congrFun hz i
    change _ = (0 : ℂ) at hzi
    have hf : ((↑(x.2 - y.2) : ℂ) - (↑(x.1 - y.1) : ℂ) * Complex.I) * D et i = 0 := by
      rw [← hzi]
      simp only [Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        stdJ, Complex.real_smul]
      ring
    have hq := (mul_eq_zero.mp hf).resolve_right hi
    apply Prod.ext
    · apply sub_eq_zero.mp
      have hqi := congrArg Complex.im hq
      simp [Complex.sub_im, Complex.mul_im] at hqi
      linarith
    · apply sub_eq_zero.mp
      simpa [Complex.sub_re, Complex.mul_re] using congrArg Complex.re hq
  · rw [h, (conform _).1]
    exact (normPos _).2 hb

noncomputable abbrev metricD (a b : Fin n → ℂ) (A B : X →L[ℝ] (Fin n → ℂ)) : X →L[ℝ] ℝ :=
  (fderivInnerCLM ℝ (liftV a, liftV b)).comp
    (((liftV (n := n)).toContinuousLinearMap.comp A).prod ((liftV (n := n)).toContinuousLinearMap.comp B))

lemma derivMetric {a b : X → Fin n → ℂ} {A B : X →L[ℝ] (Fin n → ℂ)} {p : X}
    (ha : HasFDerivAt a A p) (hb : HasFDerivAt b B p) :
    HasFDerivAt (fun q => stdMetric (a q) (b q)) (metricD (a p) (b p) A B) p := by
  simpa only [metric, metricD, Function.comp_apply, ContinuousLinearEquiv.coe_coe] using!
    (((liftV (n := n)).toContinuousLinearMap.hasFDerivAt.comp p ha).inner ℝ
      ((liftV (n := n)).toContinuousLinearMap.hasFDerivAt.comp p hb))

lemma metricD_eval (a b : Fin n → ℂ) (A B : X →L[ℝ] (Fin n → ℂ)) (d : X) :
    metricD a b A B d = stdMetric a (B d) + stdMetric (A d) b := by
  simp [metricD, metric, fderivInnerCLM_apply]

lemma metricComm (a b : Fin n → ℂ) : stdMetric a b = stdMetric b a := by
  simp only [metric, real_inner_comm (liftV a)]

lemma flux {u v : X → Fin n → ℂ} {V : X →L[ℝ] (Fin n → ℂ)} {p d : X}
    (χ : ℝ → ℝ) (hχ : DifferentiableAt ℝ χ (stdNormSq (u p)))
    (hu : DifferentiableAt ℝ u p) (hv : HasFDerivAt v V p) :
    fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (v q) (u q)) p d =
      χ (stdNormSq (u p)) * (stdMetric (v p) (fderiv ℝ u p d) + stdMetric (V d) (u p)) +
      2 * deriv χ (stdNormSq (u p)) * stdMetric (fderiv ℝ u p d) (u p) * stdMetric (v p) (u p) := by
  have h := (hχ.hasDerivAt.comp_hasFDerivAt p
    (derivMetric hu.hasFDerivAt hu.hasFDerivAt)).mul (derivMetric hv hu.hasFDerivAt)
  change HasFDerivAt (fun q => χ (stdNormSq (u q)) * stdMetric (v q) (u q)) _ p at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, metricD_eval, stdNormSq, Function.comp_apply]
  rw [metricComm (u p) (fderiv ℝ u p d)]
  ring

noncomputable abbrev zMap : X →L[ℝ] ℂ := Complex.equivRealProdCLM.symm

noncomputable abbrev cuspD (p : X) : X →L[ℝ] (Fin 2 → ℂ) :=
  pi fun i => if i = 0 then (2 • zMap p) • zMap else (3 • zMap p ^ 2) • zMap

lemma cuspDeriv (p : X) : fderiv ℝ cuspCurve p = cuspD p := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · simp only [cuspCurve, hi, if_true]
    change HasFDerivAt (fun q : X => zMap q ^ 2) ((2 • zMap p) • zMap) p
    simpa only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] using! (zMap.hasFDerivAt (x := p)).pow 2
  · simp only [cuspCurve, hi, if_false]
    change HasFDerivAt (fun q : X => zMap q ^ 3) ((3 • zMap p ^ 2) • zMap) p
    simpa only [show (3 : ℕ) - 1 = 2 from rfl] using! (zMap.hasFDerivAt (x := p)).pow 3

lemma cuspS (p : X) (i : Fin 2) :
    partialS cuspCurve p i = if i = 0 then 2 * zMap p else 3 * zMap p ^ 2 := by
  by_cases hi : i = 0 <;>
    simp [partialS, cuspDeriv, cuspD, hi, es, Complex.equivRealProdCLM_symm_apply, nsmul_eq_mul] <;> ring

lemma cuspT (p : X) (i : Fin 2) :
    partialT cuspCurve p i = partialS cuspCurve p i * Complex.I := by
  by_cases hi : i = 0 <;>
    simp [partialT, cuspDeriv, cuspD, cuspS, hi, et, Complex.equivRealProdCLM_symm_apply, nsmul_eq_mul] <;> ring

lemma cuspHol : IsJHolomorphic cuspCurve Set.univ := by
  intro p hp
  funext i
  simp [stdJ, cuspT, ← mul_assoc, mul_right_comm Complex.I, Complex.I_mul_I]

end OMA.P_mo_107468

open OMA.P_mo_107468

theorem OMA.solution : type_of% @OMA.S_mo_107468.main := by
  refine ⟨fun _ => calib, ?_, ?_, ?_, ?_⟩
  · intro n ι s w pts u v hu hw he
    have H : ∀ i, areaDensity (partialS u (pts i)) (partialT u (pts i)) =
        stdSymp (partialS u (pts i)) (partialT u (pts i)) := fun i =>
      ((calib _ _).2.2.2.2.2.mpr (hu _ (Set.mem_univ _))).1.symm
    simp only [H]
    exact ⟨trivial, he.trans_le (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (calib _ _).2.2.2.1 (hw i hi))⟩
  · intro n Ω u ho hd hu p hp
    have hm := ho.mem_nhds hp
    have hc : (fun q => partialS u q + stdJ (partialT u q)) =ᶠ[nhds p] 0 :=
      Filter.mem_of_superset hm fun q hq => hu q hq
    have h := eq_neg_of_add_eq_zero_left (hu p hp)
    obtain ⟨hn, hg, _, _⟩ := conform (partialT u p)
    exact ⟨harmonic (hd.contDiffAt hm) hc, by rw [h, hn], by rw [h, hg], regular _ h⟩
  · intro n Ω u χ ho hd hu hχ hm
    dsimp only
    intro p hp
    have hc : ContDiffAt ℝ 2 u p := hd.contDiffAt (ho.mem_nhds hp)
    have hχ' := hχ.differentiable (by norm_num) (stdNormSq (u p))
    have hl := harmonic hc (Filter.mem_of_superset (ho.mem_nhds hp) fun q hq => hu q hq)
    let a := partialS u p
    let b := partialT u p
    have hab : a = -stdJ b := eq_neg_of_add_eq_zero_left (hu p hp)
    have harea : areaDensity a b = stdNormSq b := mer _ _ (hu p hp)
    have hN : stdNormSq a = stdNormSq b := hab ▸ (conform b).1
    have hL : stdMetric (partialS (partialS u) p) (u p) +
        stdMetric (partialT (partialT u) p) (u p) = 0 := by
      simp only [metric, ← inner_add_left, ← map_add]
      change ⟪liftV (laplacian u p), liftV (u p)⟫_ℝ = 0
      simp [hl]
    have h1 := flux χ hχ' (hc.differentiableAt (by norm_num)) (derivPartial hc es) (d := es)
    have h2 := flux χ hχ' (hc.differentiableAt (by norm_num)) (derivPartial hc et) (d := et)
    change scalarPartialS _ p = _ at h1
    change scalarPartialT _ p = _ at h2
    simp only [comp_apply, apply_apply] at h1 h2
    have hss : partialS (partialS u) p = fderiv ℝ (fderiv ℝ u) p es es := by
      change fderiv ℝ (fun q => fderiv ℝ u q es) p es = _
      rw [(derivPartial hc es).fderiv]
      rfl
    have htt : partialT (partialT u) p = fderiv ℝ (fderiv ℝ u) p et et := by
      change fderiv ℝ (fun q => fderiv ℝ u q et) p et = _
      rw [(derivPartial hc et).fderiv]
      rfl
    rw [← hss] at h1
    rw [← htt] at h2
    change scalarPartialS (fun q => χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q)) p =
      χ (stdNormSq (u p)) * (stdNormSq a + stdMetric (partialS (partialS u) p) (u p)) +
      2 * deriv χ (stdNormSq (u p)) * stdMetric a (u p) * stdMetric a (u p) at h1
    change scalarPartialT (fun q => χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q)) p =
      χ (stdNormSq (u p)) * (stdNormSq b + stdMetric (partialT (partialT u) p) (u p)) +
      2 * deriv χ (stdNormSq (u p)) * stdMetric b (u p) * stdMetric b (u p) at h2
    have hG : stdMetric a (u p) = stdSymp (u p) b := by
      rw [hab]
      simp [stdMetric, stdSymp, stdJ, Complex.I_mul_re, Complex.I_mul_im, sub_eq_add_neg, mul_comm]
    have hB := gram (u p) b
    rw [← hG, metricComm (u p) b] at hB
    rw [h1, h2, harea, hN]
    constructor
    · linear_combination χ (stdNormSq (u p)) * hL
    · nlinarith [mul_nonneg (neg_nonneg.mpr (hm (stdNormSq (u p))))
        (sub_nonneg.mpr hB), congrArg (χ (stdNormSq (u p)) * ·) hL]
  · refine ⟨?_, cuspHol, ?_, ?_, ?_, ?_⟩
    · apply contDiff_pi.mpr
      intro i
      by_cases hi : i = 0
      · simp only [cuspCurve, hi, if_true]
        change ContDiff ℝ 2 (fun p : X => zMap p ^ 2)
        exact zMap.contDiff.pow 2
      · simp only [cuspCurve, hi, if_false]
        change ContDiff ℝ 2 (fun p : X => zMap p ^ 3)
        exact zMap.contDiff.pow 3
    · funext i
      by_cases hi : i = 0 <;> simp [cuspCurve, hi] <;> rfl
    · rw [cuspDeriv]
      apply ContinuousLinearMap.ext
      intro d
      funext i
      by_cases hi : i = 0 <;> simp [cuspD, hi]
    · intro p
      have hn : Complex.normSq (Complex.equivRealProdCLM.symm p) = p.1 ^ 2 + p.2 ^ 2 := by
        simp [Complex.normSq_apply, pow_two]
      have hp := cuspHol p (Set.mem_univ _)
      have hN := (conform (partialT cuspCurve p)).1
      have hn' : stdNormSq (partialS cuspCurve p) = stdNormSq (partialT cuspCurve p) := by
        rw [eq_neg_of_add_eq_zero_left hp]
        exact hN
      have he := (mer _ _ hp).trans hn'.symm
      rw [he]
      constructor <;>
        simp [stdNormSq, stdMetric, ← Complex.normSq_apply, Fin.sum_univ_two, cuspCurve, cuspS,
          Complex.normSq_mul, map_pow, hn] <;> ring
    · refine ⟨fun r => 2 * r ^ 4 + 3 * r ^ 6, by norm_num, ?_, ?_⟩
      · intro r
        refine (((hasDerivAt_pow 4 r).const_mul 2).add
          ((hasDerivAt_pow 6 r).const_mul 3)).congr_deriv ?_
        norm_num <;> ring
      · intro R hR
        refine ⟨rfl, ?_, ?_⟩ <;> nlinarith [pow_pos hR 4, pow_pos hR 6]
