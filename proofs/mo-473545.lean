import OMAStatements.S_mo_473545

open Set Topology Filter unitInterval
open scoped Topology

noncomputable section

namespace OMA.P_mo_473545

open OMA.S_mo_473545

def PositiveRealStructure (J : C4 → C4) : Prop :=
  Function.Involutive J ∧
  (∀ z w, J (z + w) = J z + J w) ∧
  (∀ (a : ℂ) z, J (a • z) = star a • J z) ∧
  (∀ z w, minkowski (J z) (J w) = star (minkowski z w)) ∧
  ∀ z ≠ 0, (minkowski z (J z)).im = 0 ∧ 0 < (minkowski z (J z)).re

def GluedEuclideanRealForms (c : ℝ) : Prop :=
  ∃ J : R4 → (C4 → C4), IsLocallyConstant J ∧
    (∀ p, PositiveRealStructure (J p)) ∧
    ∀ p z, J (shift 1 p) (complexBoost c z) = complexBoost c (J p z)

def chronological (c : ℝ) (P Q : Spacetime) : Prop :=
  ∃ p q : R4, project p = P ∧ project q = Q ∧ futureCone (develop c q - develop c p)

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem project_surjective : Function.Surjective project := by
  rintro ⟨r,z,x,y⟩
  refine ⟨(r, (AddCircle.equivIco 1 0 z).val, x, y), ?_⟩
  simp [project]

theorem project_shift (n : ℤ) (p : R4) : project (shift n p) = project p := by
  simp only [project, shift, Prod.mk.injEq, true_and, and_true]
  have h : ((n : ℝ) : Angle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨n, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_add, h, add_zero]

theorem develop_shift (c s : ℝ) (p : R4) :
    develop c (shift s p) = boost (c * s) (develop c p) := by
  simp only [develop, shift, boost]
  rw [show p.1 + c * (p.2.1 + s) = c * s + (p.1 + c * p.2.1) by ring,
      show p.1 - c * (p.2.1 + s) = -(c * s) + (p.1 - c * p.2.1) by ring]
  simp only [Real.exp_add]

theorem develop_range (c : ℝ) (hc : c ≠ 0) : range (develop c) = positiveWedge := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_pos _⟩
  · rintro (hp : 0 < p.1 ∧ 0 < p.2.1)
    let r := (Real.log p.1 + Real.log p.2.1) / 2
    let s := (Real.log p.1 - Real.log p.2.1) / (2 * c)
    refine ⟨(r,s,p.2.2.1,p.2.2.2), ?_⟩
    have h₁ : r + c*s = Real.log p.1 := by dsimp [r,s]; field_simp; ring
    have h₂ : r - c*s = Real.log p.2.1 := by dsimp [r,s]; field_simp; ring
    change (Real.exp (r+c*s), Real.exp (r-c*s), p.2.2.1, p.2.2.2) = p
    rw [h₁, h₂, Real.exp_log hp.1, Real.exp_log hp.2]

theorem develop_injective (c : ℝ) (hc : c ≠ 0) : Function.Injective (develop c) := by
  intro p q h
  have h₁ := Real.exp_injective (congrArg Prod.fst h)
  have h₂ := Real.exp_injective (congrArg (fun v : R4 => v.2.1) h)
  have h₃ := congrArg (fun v : R4 => v.2.2) h
  have h₁' : p.1 + c*p.2.1 = q.1 + c*q.2.1 := h₁
  have h₂' : p.1 - c*p.2.1 = q.1 - c*q.2.1 := h₂
  have hpq : c * p.2.1 = c * q.2.1 := by linarith
  exact Prod.ext (by linarith) (Prod.ext (mul_left_cancel₀ hc hpq) h₃)

theorem positiveConj_commutes : ∀ z, positiveConj (realConj z) = realConj (positiveConj z) := by
  intro z
  simp [positiveConj, realConj]

theorem positiveConj_positive : PositiveRealStructure positiveConj := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [positiveConj]
  · intro z w
    simp [positiveConj, star_add, neg_add_rev, add_comm]
  · intro a z
    simp [positiveConj, smul_eq_mul, star_mul, mul_comm]
  · intro z w
    simp only [minkowski, positiveConj, Complex.star_def, map_add, map_sub, map_mul,
      map_neg, neg_neg, mul_neg, neg_mul]
    ring
  · intro z hz
    have hex :
        minkowski z (positiveConj z) =
          ((Complex.normSq z.1 + Complex.normSq z.2.1 +
            Complex.normSq z.2.2.1 + Complex.normSq z.2.2.2 : ℝ) : ℂ) := by
      simp only [minkowski, positiveConj, mul_neg, neg_mul, neg_neg, sub_neg_eq_add,
        Complex.ofReal_add, Complex.star_def]
      rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
    rw [hex, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have h₁ := Complex.normSq_nonneg z.1
    have h₂ := Complex.normSq_nonneg z.2.1
    have h₃ := Complex.normSq_nonneg z.2.2.1
    have h₄ := Complex.normSq_nonneg z.2.2.2
    by_contra! hx
    obtain ⟨a,b,d,e⟩ := z
    exact hz (Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
      (Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
        (Prod.ext (Complex.normSq_eq_zero.mp (by linarith)) (Complex.normSq_eq_zero.mp (by linarith)))))

theorem boost_preserves_minkowski (c : ℝ) (x y : C4) :
    minkowski (complexBoost c x) (complexBoost c y) = minkowski x y := by
  have h : (Real.exp c : ℂ) * (Real.exp (-c) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  simp only [minkowski, complexBoost]
  linear_combination - (x.1*y.2.1 + x.2.1*y.1) * h

theorem no_glued_euclidean_real_forms (c : ℝ) (hc : c ≠ 0) : ¬ GluedEuclideanRealForms c := by
  rintro ⟨J, hJloc, hJpos, equiv⟩
  have hJ (p q : R4) : J p = J q := hJloc.apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ p) (mem_univ q)
  have heq (z : C4) : J 0 (complexBoost c z) = complexBoost c (J 0 z) := by
    simpa only [hJ (shift 1 0) 0] using equiv 0 z
  let e : C4 := (1,0,0,0)
  have hne : e ≠ 0 := by intro h; exact one_ne_zero (congrArg Prod.fst h)
  have he : complexBoost c e = (Real.exp c : ℂ) • e := by simp [e, complexBoost]
  have hpos := hJpos 0
  have hE := hpos.2.2.2.2 e hne
  have hlin : J 0 (complexBoost c e) = (Real.exp c : ℂ) • J 0 e := by
    rw [he, hpos.2.2.1, Complex.star_def, Complex.conj_ofReal]
  have hbez := boost_preserves_minkowski c e (J 0 e)
  rw [← heq e, hlin, he] at hbez
  have hbilin (a : ℂ) (v w : C4) :
      minkowski (a • v) (a • w) = a^2 * minkowski v w := by
    simp [minkowski, smul_eq_mul]
    ring
  rw [hbilin] at hbez
  have hR := congrArg Complex.re hbez
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hR
  have hsplit : (Real.exp c * Real.exp c - 1) * (minkowski e (J 0 e)).re = 0 := by
    linear_combination hR
  have hsc := (mul_eq_zero.mp hsplit).resolve_right hE.2.ne'
  have h1 : Real.exp c = 1 := by nlinarith [Real.exp_pos c]
  exact hc (Real.exp_injective (h1.trans Real.exp_zero.symm))

def timeShift (d : ℝ) (P : Spacetime) : Spacetime :=
  (P.1 + d, P.2)

def spatialSquared (P Q : Spacetime) : ℝ :=
  (Q.2.2.1-P.2.2.1)^2 + (Q.2.2.2-P.2.2.2)^2

private theorem spatialSquared_comm (P Q : Spacetime) :
    spatialSquared P Q = spatialSquared Q P := by unfold spatialSquared; ring

private theorem chronological_bounds {c : ℝ} (hc : 0 < c)
    {P Q : Spacetime} (h : chronological c P Q) :
    P.1 < Q.1 ∧ c * dist P.2.1 Q.2.1 < Q.1-P.1 ∧
      spatialSquared P Q < 2 * (Real.exp Q.1 - Real.exp P.1)^2 := by
  obtain ⟨p,q,rfl,rfl,h⟩ := h
  have h₁ : Real.exp (p.1+c*p.2.1) < Real.exp (q.1+c*q.2.1) := sub_pos.mp h.1
  have h₂ : Real.exp (p.1-c*p.2.1) < Real.exp (q.1-c*q.2.1) := sub_pos.mp h.2.1
  rw [Real.exp_lt_exp] at h₁ h₂
  have hdist : dist (p.2.1 : Angle) (q.2.1 : Angle) ≤ |p.2.1-q.2.1| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  have hAbs : |c * (p.2.1-q.2.1)| < q.1-p.1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hc] at hAbs
  refine ⟨by change p.1 < q.1; linarith, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hdist hc.le).trans_lt hAbs
  · have hs := h.2.2
    change (q.2.2.1-p.2.2.1)^2 + (q.2.2.2-p.2.2.2)^2 <
      2 * (Real.exp (q.1+c*q.2.1) - Real.exp (p.1+c*p.2.1)) *
        (Real.exp (q.1-c*q.2.1) - Real.exp (p.1-c*p.2.1)) at hs
    change (q.2.2.1-p.2.2.1)^2 + (q.2.2.2-p.2.2.2)^2 <
      2 * (Real.exp q.1 - Real.exp p.1)^2
    have ha : Real.exp ((q.1 + c*q.2.1+p.1-c*p.2.1)/2)^2 =
        Real.exp (q.1+c*q.2.1) * Real.exp (p.1-c*p.2.1) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp ((q.1-c*q.2.1+p.1+c*p.2.1)/2)^2 =
        Real.exp (p.1+c*p.2.1) * Real.exp (q.1-c*q.2.1) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hab : Real.exp ((q.1+c*q.2.1+p.1-c*p.2.1)/2) *
        Real.exp ((q.1-c*q.2.1+p.1+c*p.2.1)/2) = Real.exp q.1 * Real.exp p.1 := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hprod (r t : ℝ) : Real.exp (r+c*t)*Real.exp (r-c*t) = Real.exp r ^ 2 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hdiff := sq_nonneg (Real.exp ((q.1+c*q.2.1+p.1-c*p.2.1)/2) -
        Real.exp ((q.1-c*q.2.1+p.1+c*p.2.1)/2))
    nlinarith only [hprod p.1 p.2.1, hprod q.1 q.2.1, ha, hb, hab, hdiff, hs]

private theorem timeShift_chronological (c : ℝ) (P : Spacetime) {d : ℝ} (hd : 0 < d) :
    chronological c P (timeShift d P) := by
  obtain ⟨p, rfl⟩ := project_surjective P
  let q : R4 := (p.1 + d, p.2)
  refine ⟨p,q,rfl,rfl,?_⟩
  have h₁ : 0 < Real.exp (p.1 + d + c*p.2.1) - Real.exp (p.1+c*p.2.1) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have h₂ : 0 < Real.exp (p.1 + d - c*p.2.1) - Real.exp (p.1-c*p.2.1) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  refine ⟨h₁,h₂,?_⟩
  simpa [q, develop] using mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) h₁) h₂

private def epsilon (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

private theorem epsilon_pos (n : ℕ) : 0 < epsilon n := by unfold epsilon; positivity

private theorem epsilon_tendsto : Tendsto epsilon atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem time_approach (r s : ℝ) :
    Tendsto (fun n => r + s * epsilon n) atTop (𝓝 r) := by
  simpa using tendsto_const_nhds.add (epsilon_tendsto.const_mul s :
    Tendsto (fun n => s * epsilon n) atTop (𝓝 (s * 0)))

private theorem spatial_approach (r s : ℝ) :
    Tendsto (fun n => 2 * (Real.exp (r + s * epsilon n) - Real.exp r)^2) atTop (𝓝 0) := by
  have hout : Continuous (fun t : ℝ => 2 * (Real.exp t - Real.exp r)^2) := by fun_prop
  simpa [Function.comp_def] using hout.continuousAt.tendsto.comp (time_approach r s)

private theorem equal_of_spatial_bounds {c : ℝ} (hc : 0 < c) {P Q : Spacetime}
    (ht : P.1 = Q.1) (ha : c*dist P.2.1 Q.2.1 ≤ 0)
    (hs : spatialSquared P Q ≤ 0) : P = Q := by
  have ha' : dist P.2.1 Q.2.1 = 0 :=
    le_antisymm (by
      by_contra! h
      exact (not_le_of_gt (show 0 < c * dist P.2.1 Q.2.1 from mul_pos hc h)) ha) dist_nonneg
  have hx : P.2.2.1 = Q.2.2.1 := by
    unfold spatialSquared at hs
    nlinarith only [hs, sq_nonneg (Q.2.2.2-P.2.2.2), sq_nonneg (Q.2.2.1-P.2.2.1)]
  have hy : P.2.2.2 = Q.2.2.2 := by
    unfold spatialSquared at hs
    nlinarith only [hs, sq_nonneg (Q.2.2.2-P.2.2.2), sq_nonneg (Q.2.2.1-P.2.2.1)]
  exact Prod.ext ht (Prod.ext (dist_eq_zero.mp ha') (Prod.ext hx hy))

theorem future_distinguishing {c : ℝ} (hc : 0 < c) {P Q : Spacetime}
    (he : ∀ R, chronological c P R ↔ chronological c Q R) : P = Q := by
  have forward (X Y : Spacetime)
      (h : ∀ R, chronological c X R → chronological c Y R) (n : ℕ) :=
    chronological_bounds hc (h _ (timeShift_chronological c X (epsilon_pos n)))
  have h₁ := forward P Q (fun R => (he R).mp)
  have h₂ := forward Q P (fun R => (he R).mpr)
  have ht₁ : Q.1 ≤ P.1 := ge_of_tendsto' (time_approach P.1 1) (fun n => by
    simpa [timeShift] using (h₁ n).1.le)
  have ht₂ : P.1 ≤ Q.1 := ge_of_tendsto' (time_approach Q.1 1) (fun n => by
    simpa [timeShift] using (h₂ n).1.le)
  have ht := le_antisymm ht₂ ht₁
  refine equal_of_spatial_bounds hc ht ?_ ?_
  · apply ge_of_tendsto' epsilon_tendsto
    intro n
    have hb := (h₁ n).2.1.le
    simp only [timeShift, ← ht, add_sub_cancel_left] at hb
    simpa only [dist_comm] using hb
  · apply ge_of_tendsto' (spatial_approach P.1 1)
    intro n
    have hb := (h₁ n).2.2.le
    rw [spatialSquared_comm] at hb
    simpa [timeShift, spatialSquared, ← ht] using hb

theorem past_distinguishing {c : ℝ} (hc : 0 < c) {P Q : Spacetime}
    (he : ∀ R, chronological c R P ↔ chronological c R Q) : P = Q := by
  have backward (X Y : Spacetime)
      (h : ∀ R, chronological c R X → chronological c R Y) (n : ℕ) := by
    have hXZ : chronological c (timeShift (-epsilon n) X) X := by
      have h' := timeShift_chronological c (timeShift (-epsilon n) X) (epsilon_pos n)
      simpa [timeShift] using h'
    exact chronological_bounds hc (h _ hXZ)
  have h₁ := backward P Q (fun R => (he R).mp)
  have h₂ := backward Q P (fun R => (he R).mpr)
  have ht₁ : P.1 ≤ Q.1 := le_of_tendsto' (time_approach P.1 (-1)) (fun n => by
    simpa [timeShift] using (h₁ n).1.le)
  have ht₂ : Q.1 ≤ P.1 := le_of_tendsto' (time_approach Q.1 (-1)) (fun n => by
    simpa [timeShift] using (h₂ n).1.le)
  have ht := le_antisymm ht₁ ht₂
  refine equal_of_spatial_bounds hc ht ?_ ?_
  · apply ge_of_tendsto' epsilon_tendsto
    intro n
    simpa [timeShift, ← ht] using (h₁ n).2.1.le
  · apply ge_of_tendsto' (spatial_approach P.1 (-1))
    intro n
    have hb := (h₁ n).2.2.le
    simp only [timeShift, spatialSquared, neg_one_mul, ← ht] at hb ⊢
    linear_combination hb

theorem project_fibers (p q : R4) : project p = project q ↔ ∃ n : ℤ, shift n p = q := by
  constructor
  · intro h
    have hr : p.1 = q.1 := congrArg (fun a : Spacetime => a.1) h
    have hx : p.2.2 = q.2.2 := by
      simpa only [project] using congrArg (fun a : Spacetime => a.2.2) h
    have hθ : (q.2.1 : Angle) = (p.2.1 : Angle) := by
      simpa only [project] using (congrArg (fun a : Spacetime => a.2.1) h).symm
    have hz : ((q.2.1-p.2.1 : ℝ) : Angle) = 0 := by
      rw [AddCircle.coe_sub, hθ, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
    have hn' : (n : ℝ) = q.2.1-p.2.1 := by simpa [zsmul_eq_mul] using hn
    exact ⟨n, Prod.ext hr (Prod.ext (show p.2.1 + n = q.2.1 by linarith) hx)⟩
  · rintro ⟨n,rfl⟩
    exact (project_shift n p).symm

theorem develop_analytic (c : ℝ) (p : R4) : AnalyticAt ℝ (develop c) p := by
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let v := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  let w := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  have h₁ : AnalyticAt ℝ (fun y => Real.exp (y.1+c*y.2.1)) p := by
    have he : AnalyticAt ℝ Real.exp (p.1+c*p.2.1) := by fun_prop
    have hlin : AnalyticAt ℝ (fun y : R4 => y.1+c*y.2.1) p :=
      (u.analyticAt p).add (analyticAt_const.mul (v.analyticAt p))
    exact he.comp (f := fun y : R4 => y.1+c*y.2.1) hlin
  have h₂ : AnalyticAt ℝ (fun y => Real.exp (y.1-c*y.2.1)) p := by
    have he : AnalyticAt ℝ Real.exp (p.1-c*p.2.1) := by fun_prop
    have hlin : AnalyticAt ℝ (fun y : R4 => y.1-c*y.2.1) p :=
      (u.analyticAt p).sub (analyticAt_const.mul (v.analyticAt p))
    exact he.comp (f := fun y : R4 => y.1-c*y.2.1) hlin
  exact h₁.prod (h₂.prod (w.analyticAt p))

theorem project_continuous : Continuous project := by
  unfold project
  fun_prop

theorem angle_lift_exists (γ : C(unitInterval, Spacetime)) (s : ℝ)
    (hs : (γ 0).2.1 = (s : Angle)) :
    ∃ θ : C(unitInterval, ℝ), (∀ t, (θ t : Angle) = (γ t).2.1) ∧ θ 0 = s := by
  let angle : C(unitInterval, Angle) := ⟨fun t => (γ t).2.1, by fun_prop⟩
  let hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨f, hf, h0⟩ := hcov.exists_path_lifts angle s hs
  exact ⟨f, fun t => congrFun hf t, h0⟩

def boostLinear (c : ℝ) : C4 →L[ℂ] C4 :=
  (Real.exp c : ℂ) • ContinuousLinearMap.id ℂ ℂ |>.prodMap
    (((Real.exp (-c) : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)))

private theorem boostLinear_apply (c : ℝ) (z : C4) :
    boostLinear c z = complexBoost c z := rfl

theorem complexBoost_derivative (c : ℝ) (z : C4) :
    HasFDerivAt (complexBoost c) (boostLinear c) z := by
  have he : (boostLinear c : C4 → C4) = complexBoost c := funext (boostLinear_apply c)
  rw [← he]
  exact (boostLinear c).hasFDerivAt

theorem boost_complexifies (c : ℝ) (p : R4) :
    complexBoost c (complexify p) = complexify (boost c p) := by
  simp [complexBoost, complexify, boost, Complex.ofReal_mul]

theorem futureCone_boost (c : ℝ) (v : R4) : futureCone (boost c v) ↔ futureCone v := by
  have h₁ := Real.exp_pos c
  have h₂ := Real.exp_pos (-c)
  have he : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hf : 2 * (Real.exp c * v.1) * (Real.exp (-c) * v.2.1) = 2 * v.1 * v.2.1 := by
    linear_combination (2 * v.1 * v.2.1) * he
  change (0 < Real.exp c * v.1 ∧ 0 < Real.exp (-c) * v.2.1 ∧
    v.2.2.1 ^ 2 + v.2.2.2 ^ 2 < 2 * (Real.exp c * v.1) * (Real.exp (-c) * v.2.1)) ↔
      (0 < v.1 ∧ 0 < v.2.1 ∧ v.2.2.1 ^ 2 + v.2.2.2 ^ 2 < 2 * v.1 * v.2.1)
  rw [mul_pos_iff_of_pos_left h₁, mul_pos_iff_of_pos_left h₂, hf]

def euclideanEmbedding (v : R4) : C4 :=
  ((v.1 : ℂ) + (v.2.1 : ℂ)*Complex.I, -(v.1 : ℂ)+(v.2.1 : ℂ)*Complex.I, v.2.2.1, v.2.2.2)

theorem euclideanEmbedding_isReal (v : R4) :
    positiveConj (euclideanEmbedding v) = euclideanEmbedding v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [positiveConj, euclideanEmbedding]
    ring
  · simp [positiveConj, euclideanEmbedding]
    ring
  · simp [positiveConj, euclideanEmbedding]
  · simp [positiveConj, euclideanEmbedding]

theorem euclideanEmbedding_metric (v w : R4) :
    minkowski (euclideanEmbedding v) (euclideanEmbedding w) =
      ((2*v.1*w.1 + 2*v.2.1*w.2.1 + v.2.2.1*w.2.2.1 + v.2.2.2*w.2.2.2 : ℝ) : ℂ) := by
  simp only [minkowski, euclideanEmbedding]
  ring_nf
  simp [Complex.I_sq]

theorem euclideanEmbedding_range :
    range euclideanEmbedding = {v | positiveConj v = v} := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact euclideanEmbedding_isReal v
  · intro hz
    let a : R4 := (z.1.re, z.1.im, z.2.2.1.re, z.2.2.2.re)
    have hB := congrArg (fun v : C4 => v.2.1) hz
    have hC := congrArg (fun v : C4 => v.2.2.1) hz
    have hD := congrArg (fun v : C4 => v.2.2.2) hz
    refine ⟨a, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · apply Complex.ext <;> simp [a, euclideanEmbedding]
    · rw [← hB]
      apply Complex.ext <;> simp [a, euclideanEmbedding, positiveConj]
    · change star z.2.2.1 = z.2.2.1 at hC
      have hi := congrArg Complex.im hC
      apply Complex.ext <;> simp [a, euclideanEmbedding] at hi ⊢
      linarith
    · change star z.2.2.2 = z.2.2.2 at hD
      have hi := congrArg Complex.im hD
      apply Complex.ext <;> simp [a, euclideanEmbedding] at hi ⊢
      linarith

theorem realConj_complexify (v : R4) : realConj (complexify v) = complexify v := by
  simp [realConj, complexify]

theorem futureVector_in_cone {w : R4} (hw : w ∈ positiveWedge) :
    futureCone (futureVector w) := by
  refine ⟨hw.1, hw.2, ?_⟩
  change (0:ℝ)^2 + 0^2 < 2*w.1*w.2.1
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero]
  exact mul_pos (mul_pos (by norm_num) hw.1) hw.2

theorem futureVector_equivariant (s : ℝ) (w : R4) :
    futureVector (boost s w) = boost s (futureVector w) := rfl

def causalTest (a b j k : ℝ) (z : R4) : ℝ :=
  a * z.1 + b * z.2.1 - j * z.2.2.1 - k * z.2.2.2

private theorem positive_causalTest {z : R4} (hz : futureCone z) {a b j k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hjk : j^2+k^2 ≤ 2*a*b) :
    0 < causalTest a b j k z := by
  obtain ⟨hu,hv,hxy⟩ := hz
  let x := z.2.2.1
  let y := z.2.2.2
  have hd : (j*x+k*y)^2 ≤ (j^2+k^2)*(x^2+y^2) := by
    nlinarith only [sq_nonneg (j*y-k*x)]
  have hh : (j^2+k^2)*(x^2+y^2) ≤ (2*a*b)*(x^2+y^2) :=
    mul_le_mul_of_nonneg_right hjk (by positivity)
  have hm : (2*a*b)*(x^2+y^2) < (2*a*b)*(2*z.1*z.2.1) :=
    mul_lt_mul_of_pos_left hxy (by positivity)
  have hf : (2*a*b)*(2*z.1*z.2.1) ≤ (a*z.1+b*z.2.1)^2 := by
    nlinarith only [sq_nonneg (a*z.1-b*z.2.1)]
  have hs := hd.trans_lt (hh.trans_lt (hm.trans_le hf))
  have hp : 0 < a*z.1+b*z.2.1 := by positivity
  have hsmall : j*x+k*y < a*z.1+b*z.2.1 := by
    by_contra! h
    have hh' := mul_self_le_mul_self hp.le h
    nlinarith only [hs,hh']
  unfold causalTest
  dsimp [x,y] at hsmall
  linarith

private theorem futureCone_of_tests {z : R4} (hu : 0 < z.1) (hv : 0 < z.2.1)
    (h : ∀ a b j k : ℝ, 0 < a → 0 < b → j^2+k^2 ≤ 2*a*b → 0 < causalTest a b j k z) :
    futureCone z := by
  refine ⟨hu,hv,?_⟩
  by_contra! hbad
  let x := z.2.2.1
  let y := z.2.2.2
  let K := 2*z.1*z.2.1
  let S := x^2+y^2
  have hKS : K ≤ S := hbad
  have hK : 0 < K := by dsimp [K]; positivity
  have hS : 0 < S := hK.trans_le hKS
  let r := K/S
  have hr : 0 < r := div_pos hK hS
  have hr' : r ≤ 1 := (div_le_one hS).mpr hKS
  have he : r*S = K := div_mul_cancel₀ _ hS.ne'
  have hnorm : (r*x)^2+(r*y)^2 ≤ 2*z.2.1*z.1 := by
    calc
      _ = r * (r*S) := by dsimp [S]; ring
      _ = r*K := by rw [he]
      _ ≤ 1*K := mul_le_mul_of_nonneg_right hr' hK.le
      _ = _ := by dsimp [K]; ring
  have htest := h z.2.1 z.1 (r*x) (r*y) hv hu hnorm
  have heq : causalTest z.2.1 z.1 (r*x) (r*y) z = K-r*S := by
    unfold causalTest
    dsimp [K,S,x,y]
    ring
  rw [heq, he, sub_self] at htest
  exact (lt_irrefl _ htest)

private theorem scalar_endpoints {g : ℝ → ℝ} (hCont : ContinuousOn g (Icc 0 1))
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivAt g d t ∧ 0 < d) : g 0 < g 1 := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1) hCont
    (fun t ht => by
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hdpos⟩ := h t ht
      rwa [hd.deriv])
  exact hm (by norm_num) (by norm_num) (by norm_num)

private def coordinateU : R4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _

private def coordinateV : R4 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp
  (ContinuousLinearMap.snd ℝ ℝ _)

private def coordinateXY : R4 →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ _).comp
  (ContinuousLinearMap.snd ℝ ℝ _)

private def coordinateX : R4 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coordinateXY

private def coordinateY : R4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coordinateXY

private def testLinear (a b j k : ℝ) : R4 →L[ℝ] ℝ :=
  a • coordinateU + b • coordinateV - j • coordinateX - k • coordinateY

private theorem testLinear_apply (a b j k : ℝ) (z : R4) :
    testLinear a b j k z = causalTest a b j k z := rfl

theorem timelikeWedgePath_endpoints {f : ℝ → R4} (hf : TimelikeWedgePath f) :
    futureCone (f 1-f 0) := by
  have mono (L : R4 →L[ℝ] ℝ) (hL : ∀ z, futureCone z → 0 < L z) :
      0 < L (f 1-f 0) := by
    rw [map_sub]
    apply sub_pos.mpr
    apply scalar_endpoints (L.continuous.comp_continuousOn hf.1)
    intro t ht
    obtain ⟨d, hd, hp⟩ := hf.2.2 t ht
    exact ⟨L d, L.hasFDerivAt.comp_hasDerivAt t hd, hL d hp⟩
  exact futureCone_of_tests (mono coordinateU fun _ h => h.1)
    (mono coordinateV fun _ h => h.2.1) (fun a b j k ha hb hk => by
      rw [← testLinear_apply]
      exact mono (testLinear a b j k) fun z hz =>
        (testLinear_apply a b j k z).symm ▸ positive_causalTest hz ha hb hk)

theorem wedge_segment {p q : R4} (hp : p ∈ positiveWedge) (hq : q ∈ positiveWedge)
    (hc : futureCone (q-p)) :
    ∃ f, TimelikeWedgePath f ∧ f 0 = p ∧ f 1 = q := by
  let f : ℝ → R4 := fun t => p + t • (q-p)
  refine ⟨f, ⟨(by fun_prop), ?_, ?_⟩, by simp [f], by simp [f]⟩
  · intro t ht
    change 0 < p.1+t*(q.1-p.1) ∧ 0 < p.2.1+t*(q.2.1-p.2.1)
    obtain ⟨hp₁,hp₂⟩ := hp
    obtain ⟨hq₁,hq₂⟩ := hq
    have hpre (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : 0 < p+t*(q-p) := by
      rw [show p+t*(q-p) = (1-t)*p+t*q by ring]
      by_cases h : 0 < t
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos h hq)
      · have hz : t = 0 := le_antisymm (le_of_not_gt h) ht.1
        simpa [hz] using hp
    exact ⟨hpre _ _ hp₁ hq₁, hpre _ _ hp₂ hq₂⟩
  · intro t _
    refine ⟨q-p, ?_, hc⟩
    simpa [f] using (((hasDerivAt_id t).smul_const (q-p)).const_add p)

theorem pathChronological_iff (c : ℝ) (P Q : Spacetime) :
    pathChronological c P Q ↔ chronological c P Q := by
  constructor
  · rintro ⟨p,q,hp,hq,f,hf,h₀,h₁⟩
    exact ⟨p,q,hp,hq,h₀ ▸ h₁ ▸ timelikeWedgePath_endpoints hf⟩
  · rintro ⟨p,q,hp,hq,h⟩
    exact ⟨p,q,hp,hq,wedge_segment ⟨Real.exp_pos _,Real.exp_pos _⟩
      ⟨Real.exp_pos _,Real.exp_pos _⟩ h⟩

theorem futurePath_distinguishing {c : ℝ} (hc : 0 < c) {P Q : Spacetime}
    (h : ∀ R, pathChronological c P R ↔ pathChronological c Q R) : P = Q :=
  future_distinguishing hc (fun R => (pathChronological_iff _ _ _).symm.trans
    ((h R).trans (pathChronological_iff _ _ _)))

theorem pastPath_distinguishing {c : ℝ} (hc : 0 < c) {P Q : Spacetime}
    (h : ∀ R, pathChronological c R P ↔ pathChronological c R Q) : P = Q :=
  past_distinguishing hc (fun R => (pathChronological_iff _ _ _).symm.trans
    ((h R).trans (pathChronological_iff _ _ _)))

private theorem minkowski_comm (u v : C4) : minkowski u v = minkowski v u := by
  unfold minkowski
  ring

private theorem minkowski_separates {z : C4} (h : ∀ v, minkowski z v = 0) : z = 0 := by
  have h₁ : z.1 = 0 := by simpa [minkowski] using h (0,1,0,0)
  have h₂ : z.2.1 = 0 := by simpa [minkowski] using h (1,0,0,0)
  have h₃ : z.2.2.1 = 0 := by simpa [minkowski] using h (0,0,1,0)
  have h₄ : z.2.2.2 = 0 := by simpa [minkowski] using h (0,0,0,1)
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))

private theorem metric_tensor_rigidity {L : C4 → C4} (hL : Function.Surjective L)
    {H : C4 → C4 → C4} (symm : ∀ a b, H a b = H b a)
    (eq : ∀ a b d, minkowski (H a b) (L d) + minkowski (L b) (H a d) = 0) :
    ∀ a b, H a b = 0 := by
  intro a b
  apply minkowski_separates
  intro y
  obtain ⟨d,rfl⟩ := hL y
  have h₁ := eq a b d
  have h₂ := eq b a d
  have h₃ := eq d a b
  rw [minkowski_comm (L b)] at h₁
  rw [symm b a, minkowski_comm (L a)] at h₂
  rw [symm d a, symm d b, minkowski_comm (L a)] at h₃
  linear_combination (h₁ + h₂ - h₃) / 2

private def complexU : C4 →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ _

private def complexV : C4 →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
  (ContinuousLinearMap.snd ℂ ℂ _)

private def complexXY : C4 →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.snd ℂ ℂ _).comp
  (ContinuousLinearMap.snd ℂ ℂ _)

private def complexX : C4 →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp complexXY

private def complexY : C4 →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp complexXY

private def realCoordinates (z : C4) : R4 := (z.1.re,z.2.1.re,z.2.2.1.re,z.2.2.2.re)

private def imagCoordinates (z : C4) : R4 := (z.1.im,z.2.1.im,z.2.2.1.im,z.2.2.2.im)

private theorem norm_complexify_real_le (z : C4) : ‖complexify (realCoordinates z)‖ ≤ ‖z‖ := by
  simp only [realCoordinates, complexify, Prod.norm_def, Complex.norm_real, Real.norm_eq_abs]
  gcongr <;> apply Complex.abs_re_le_norm

private theorem norm_complexify_imag_le (z : C4) : ‖complexify (imagCoordinates z)‖ ≤ ‖z‖ := by
  simp only [imagCoordinates, complexify, Prod.norm_def, Complex.norm_real, Real.norm_eq_abs]
  gcongr <;> apply Complex.abs_im_le_norm

theorem complexification_unique_at_zero {f : C4 → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hreal : ∀ x : R4, complexify x ∈ Metric.ball 0 r → f (complexify x) = 0) :
    EqOn f 0 (Metric.ball 0 (r/4)) := by
  intro z hz
  let a := complexify (realCoordinates z)
  let b := complexify (imagCoordinates z)
  let γ : ℂ → C4 := fun w => a+w•b
  have hza : ‖a‖ ≤ ‖z‖ := norm_complexify_real_le z
  have hzb : ‖b‖ ≤ ‖z‖ := norm_complexify_imag_le z
  have hzn : ‖z‖ < r/4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hin : MapsTo γ (Metric.ball 0 2) (Metric.ball 0 r) := by
    intro w hw
    have hwn : ‖w‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖γ w‖ ≤ ‖a‖ + ‖w‖ * ‖b‖ := by simpa [γ, norm_smul] using norm_add_le a (w • b)
      _ ≤ ‖z‖ + 2 * ‖z‖ := by gcongr
      _ < r := by linarith
  have hγ (w : ℂ) : AnalyticAt ℂ γ w :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hcomp : AnalyticOnNhd ℂ (f ∘ γ) (Metric.ball 0 2) := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    exact hf.comp (fun w _ => (hγ w).differentiableAt.differentiableWithinAt) hin
  have hI : γ Complex.I = z := by
    ext <;> simp [γ,a,b,complexify,realCoordinates,imagCoordinates] <;>
      apply Complex.ext <;> simp
  have hγreal (t : ℝ) : γ (t : ℂ) = complexify (realCoordinates z + t • imagCoordinates z) := by
    simp [γ,a,b,complexify,realCoordinates,imagCoordinates,Complex.ofReal_add,Complex.ofReal_mul]
  let seq : ℕ → ℂ := fun n => epsilon n
  have hseq : Tendsto seq atTop (𝓝 0) := by
    simpa [seq, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp epsilon_tendsto
  have hseq_mem (n : ℕ) : seq n ∈ {w | (f ∘ γ) w = 0} \ {(0:ℂ)} := by
    have hlt : epsilon n ≤ 1 := by
      unfold epsilon
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hv : seq n ∈ Metric.ball 0 2 := by
      simp only [seq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (epsilon_pos n)]
      linarith
    refine ⟨?_, by simpa [seq] using (epsilon_pos n).ne'⟩
    change f (γ (epsilon n : ℂ)) = 0
    rw [hγreal]
    apply hreal
    simpa only [seq, hγreal] using hin hv
  have hclosure : (0:ℂ) ∈ closure ({w | (f ∘ γ) w = 0} \ {(0:ℂ)}) :=
    mem_closure_of_tendsto hseq (Filter.Eventually.of_forall hseq_mem)
  have he := hcomp.eqOn_zero_of_preconnected_of_mem_closure (convex_ball (0:ℂ) 2).isPreconnected
    (show (0:ℂ) ∈ Metric.ball 0 2 by simp) hclosure
  have heI := he (show Complex.I ∈ Metric.ball 0 2 by simp [Metric.mem_ball, dist_zero_right])
  simpa [Function.comp_def, hI] using heI

private theorem coordinate_decomposition (z : C4) :
    z = complexify (realCoordinates z) + Complex.I • complexify (imagCoordinates z) := by
  symm
  ext <;> simp [complexify,realCoordinates,imagCoordinates] <;>
    apply Complex.ext <;> simp

private theorem minkowski_star_both (u v : C4) :
    minkowski (star u) (star v) = star (minkowski u v) := by
  change minkowski (realConj u) (realConj v) = star (minkowski u v)
  simp only [minkowski, realConj, map_add, map_sub, map_mul, map_neg, Complex.star_def]

private theorem minkowski_add_smul_imag (a b x y : C4) :
    minkowski (a + Complex.I • b) (x + Complex.I • y) =
      minkowski a x - minkowski b y + Complex.I * (minkowski a y + minkowski b x) := by
  simp [minkowski, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem pullback_real_metric_at_fixed_point
    (A : C4 →L[ℂ] C4) (hreal : ∀ a b : R4, (minkowski (A (complexify a)) (A (complexify b))).im = 0)
    (u v : C4) :
    minkowski (A (star u)) (A (star v)) = star (minkowski (A u) (A v)) := by
  let a := complexify (realCoordinates u)
  let b := complexify (imagCoordinates u)
  let x := complexify (realCoordinates v)
  let y := complexify (imagCoordinates v)
  have ha : star a = a := realConj_complexify _
  have hb : star b = b := realConj_complexify _
  have hx : star x = x := realConj_complexify _
  have hy : star y = y := realConj_complexify _
  have hfix (s t : R4) : star (minkowski (A (complexify s)) (A (complexify t))) =
      minkowski (A (complexify s)) (A (complexify t)) := by
    apply Complex.ext
    · simp
    · simp [hreal s t]
  have hax : star (minkowski (A a) (A x)) = minkowski (A a) (A x) := hfix _ _
  have hby : star (minkowski (A b) (A y)) = minkowski (A b) (A y) := hfix _ _
  have hay : star (minkowski (A a) (A y)) = minkowski (A a) (A y) := hfix _ _
  have hbx : star (minkowski (A b) (A x)) = minkowski (A b) (A x) := hfix _ _
  change minkowski (A (star u)) (A (star v)) = star (minkowski (A u) (A v))
  rw [show u = a + Complex.I • b from coordinate_decomposition _,
      show v = x + Complex.I • y from coordinate_decomposition _]
  simp only [star_add, star_smul, ha,hb,hx,hy, Complex.star_def, Complex.conj_I, neg_smul,
     map_add, map_neg, map_smul]
  rw [← smul_neg, ← smul_neg]
  rw [minkowski_add_smul_imag, minkowski_add_smul_imag]
  have hl (s t : C4) : minkowski (-s) t = -minkowski s t := by
    simp [minkowski]
    ring
  have hr (s t : C4) : minkowski s (-t) = -minkowski s t := by
    simp [minkowski]
    ring
  change (starRingEnd ℂ) (minkowski (A a) (A x)) = _ at hax
  change (starRingEnd ℂ) (minkowski (A b) (A y)) = _ at hby
  change (starRingEnd ℂ) (minkowski (A a) (A y)) = _ at hay
  change (starRingEnd ℂ) (minkowski (A b) (A x)) = _ at hbx
  simp only [hl, hr, neg_neg, map_sub, map_add, map_mul, hax, hby, hay, hbx, Complex.conj_I]
  ring

private theorem pullbackMinkowski_differentiable {s : Set C4} (hs : IsOpen s)
    {F : C4 → C4} (hf : ContDiffOn ℂ 2 F s) (u v : C4) :
    DifferentiableOn ℂ (fun z => pullbackMinkowski F z u v) s := by
  intro p hp
  have hD : DifferentiableAt ℂ (fderiv ℂ F) p :=
    (((hf.contDiffAt (hs.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hU := (ContinuousLinearMap.apply ℂ C4 u).differentiableAt.comp p hD
  have hV := (ContinuousLinearMap.apply ℂ C4 v).differentiableAt.comp p hD
  have hu (L : C4 →L[ℂ] ℂ) : DifferentiableAt ℂ (fun z => L (fderiv ℂ F z u)) p :=
    L.differentiableAt.comp p hU
  have hv (L : C4 →L[ℂ] ℂ) : DifferentiableAt ℂ (fun z => L (fderiv ℂ F z v)) p :=
    L.differentiableAt.comp p hV
  exact (((((hu complexU).neg.mul (hv complexV)).sub ((hu complexV).mul (hv complexU))).add
    ((hu complexX).mul (hv complexX))).add ((hu complexY).mul (hv complexY))).differentiableWithinAt

theorem pullbackMinkowski_real_symmetry {F : C4 → C4} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℂ 2 F (Metric.ball 0 r))
    (hreal : ∀ p : R4, complexify p ∈ Metric.ball 0 r →
      ∀ u v : R4, (pullbackMinkowski F (complexify p) (complexify u) (complexify v)).im = 0)
    {z : C4} (hz : z ∈ Metric.ball 0 (r/4)) (u v : C4) :
    pullbackMinkowski F (star z) (star u) (star v) = star (pullbackMinkowski F z u v) := by
  let g : C4 → ℂ := fun w => pullbackMinkowski F w u v -
    star (pullbackMinkowski F (star w) (star u) (star v))
  have hdiff (a b : C4) := pullbackMinkowski_differentiable Metric.isOpen_ball hF a b
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    intro w hw
    have hnorm : ‖star w‖ = ‖w‖ := norm_star _
    have hstar : star w ∈ Metric.ball (0:C4) r := by
      simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hw
    have h₁ := (hdiff u v w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    have h₂ := (hdiff (star u) (star v) (star w) hstar).differentiableAt
      (Metric.isOpen_ball.mem_nhds hstar)
    have h₃ := h₂.star_star
    rw [star_star] at h₃
    exact (h₁.sub h₃).differentiableWithinAt
  have hg_real (p : R4) (hp : complexify p ∈ Metric.ball 0 r) : g (complexify p) = 0 := by
    have hJ : star (complexify p) = complexify p := realConj_complexify p
    unfold g
    rw [hJ]
    unfold pullbackMinkowski
    rw [pullback_real_metric_at_fixed_point _ (hreal p hp) u v, star_star, sub_self]
  have he : g z = 0 := complexification_unique_at_zero hr hg hg_real hz
  simpa only [star_star] using (congrArg star (sub_eq_zero.mp he)).symm

theorem localReflectionMetric {F G : C4 → C4} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℂ 2 F (Metric.ball 0 r))
    (hreal : ∀ p : R4, complexify p ∈ Metric.ball 0 r →
      ∀ u v : R4, (pullbackMinkowski F (complexify p) (complexify u) (complexify v)).im = 0)
    {w : C4} (hG : DifferentiableAt ℂ G (star w))
    (hcoord : G (star w) ∈ Metric.ball 0 (r/4))
    (hInv : (F ∘ G) =ᶠ[𝓝 (star w)] id)
    (u v : C4) :
    pullbackMinkowski (localReflection F G) w u v = minkowski u v := by
  let z := G (star w)
  have hzn : ‖z‖ < r/4 := by simpa [z, Metric.mem_ball, dist_zero_right] using hcoord
  have hz : z ∈ Metric.ball 0 r := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hsz : star z ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_star] using hz
  have hdF (s : C4) (hs : s ∈ Metric.ball 0 r) : HasFDerivAt F (fderiv ℂ F s) s :=
    ((hF.contDiffAt (Metric.isOpen_ball.mem_nhds hs)).differentiableAt (by norm_num)).hasFDerivAt
  have hdG := hG.hasFDerivAt
  have hrG := hdG.star_star
  rw [star_star] at hrG
  have hrew := (hdF (star z) hsz).comp w hrG
  have hdInv := ((hdF z hz).comp (star w) hdG).congr_of_eventuallyEq hInv.symm
  have hLin (q : C4) :
      fderiv ℂ F z (fderiv ℂ G (star w) q) = q := by
    have he := hdInv.unique (hasFDerivAt_id (star w))
    exact congrArg (fun L : C4 →L[ℂ] C4 => L q) he
  unfold pullbackMinkowski localReflection
  rw [hrew.fderiv]
  change minkowski (fderiv ℂ F (star z) (star (fderiv ℂ G (star w) (star u))))
      (fderiv ℂ F (star z) (star (fderiv ℂ G (star w) (star v)))) = _
  have hm := pullbackMinkowski_real_symmetry hr hF hreal hcoord
      (fderiv ℂ G (star w) (star u)) (fderiv ℂ G (star w) (star v))
  unfold pullbackMinkowski at hm
  rw [hm, hLin, hLin, minkowski_star_both, star_star]

private def realProjU : C4 →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ _

private def realProjV : C4 →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ _).comp
  (ContinuousLinearMap.snd ℝ ℂ _)

private def realProjXY : C4 →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.snd ℝ ℂ _).comp
  (ContinuousLinearMap.snd ℝ ℂ _)

private def realProjX : C4 →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp realProjXY

private def realProjY : C4 →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp realProjXY

private theorem metric_deriv_real {a b : ℝ → C4} {a' b' : C4} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => minkowski (a s) (b s))
      (minkowski a' (b t) + minkowski (a t) b') t := by
  have der (L : C4 →L[ℝ] ℂ) {f : ℝ → C4} {f' : C4} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun s => L (f s)) (L f') t := L.hasFDerivAt.comp_hasDerivAt t hf
  convert ((((der realProjU ha).neg.mul (der realProjV hb)).sub
    ((der realProjV ha).mul (der realProjU hb))).add
      ((der realProjX ha).mul (der realProjX hb))).add
        ((der realProjY ha).mul (der realProjY hb)) using 1
  all_goals try rfl
  all_goals try dsimp [minkowski, realProjU, realProjV, realProjX, realProjY, realProjXY]
  all_goals try ring

theorem flat_real_isometry_secondDerivative_zero {s : Set C4} (hs : IsOpen s)
    {F : C4 → C4} (hF : ContDiffOn ℝ 2 F s)
    (hL : ∀ x ∈ s, Function.Surjective (fderiv ℝ F x))
    (isometry : ∀ x ∈ s, ∀ a b, minkowski (fderiv ℝ F x a) (fderiv ℝ F x b) = minkowski a b)
    {x : C4} (hx : x ∈ s) : fderiv ℝ (fderiv ℝ F) x = 0 := by
  have hc : ContDiffAt ℝ 2 F x := hF.contDiffAt (hs.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym := hc.isSymmSndFDerivAt (by norm_num)
  let L := fderiv ℝ F x
  let H := fderiv ℝ (fderiv ℝ F) x
  have hzero := metric_tensor_rigidity (L := L) (H := fun a b => H a b) (hL x hx)
    (fun a b => hsym a b) (by
      intro a b d
      let curve : ℝ → C4 := fun t => x + t • a
      have hcurve : HasDerivAt curve a 0 := by
        simpa [curve] using (((hasDerivAt_id (0:ℝ)).smul_const a).const_add x)
      have hcurve0 : curve 0 = x := by simp [curve]
      have hder := (show HasFDerivAt (fderiv ℝ F) H (curve 0) from
        hcurve0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hcurve
      have hev (v : C4) :
          HasDerivAt (fun t => fderiv ℝ F (curve t) v) (H a v) 0 :=
        (ContinuousLinearMap.apply ℝ C4 v).hasFDerivAt.comp_hasDerivAt 0 hder
      have hmetric := metric_deriv_real (hev b) (hev d)
      rw [hcurve0] at hmetric
      have hh : ∀ᶠ t in 𝓝 (0:ℝ),
          minkowski (fderiv ℝ F (curve t) b) (fderiv ℝ F (curve t) d) = minkowski b d := by
        have hneigh : s ∈ 𝓝 (curve 0) := hcurve0.symm ▸ hs.mem_nhds hx
        filter_upwards [hcurve.continuousAt hneigh] with t ht
        exact isometry (curve t) ht b d
      have hconst := (hasDerivAt_const (0:ℝ) (minkowski b d)).congr_of_eventuallyEq hh
      exact hmetric.unique hconst)
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  exact hzero a b

theorem flat_real_isometry_constant_derivative {s : Set C4} (hs : IsOpen s)
    (hconn : IsPreconnected s) {F : C4 → C4} (hF : ContDiffOn ℝ 2 F s)
    (hL : ∀ x ∈ s, Function.Surjective (fderiv ℝ F x))
    (hisom : ∀ x ∈ s, ∀ a b, minkowski (fderiv ℝ F x a) (fderiv ℝ F x b) = minkowski a b)
    {x y : C4} (hx : x ∈ s) (hy : y ∈ s) : fderiv ℝ F x = fderiv ℝ F y := by
  apply hs.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hconn _ _ hx hy
  · intro p hp
    have hc := hF.contDiffAt (hs.mem_nhds hp)
    exact ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).differentiableWithinAt
  · exact fun p hp => flat_real_isometry_secondDerivative_zero hs hF hL hisom hp

theorem localReflection_constant_tangent {F G : C4 → C4} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℂ 2 F (Metric.ball 0 r))
    (hreal : ∀ p : R4, complexify p ∈ Metric.ball 0 r →
      ∀ u v : R4, (pullbackMinkowski F (complexify p) (complexify u) (complexify v)).im = 0)
    {s : Set C4} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hG : ∀ w ∈ s, ContDiffAt ℂ 2 G (star w))
    (hcoord : ∀ w ∈ s, G (star w) ∈ Metric.ball 0 (r/4))
    (hInv : ∀ w ∈ s, (F ∘ G) =ᶠ[𝓝 (star w)] id)
    {x y : C4} (hx : x ∈ s) (hy : y ∈ s) :
    fderiv ℝ (localReflection F G) x = fderiv ℝ (localReflection F G) y := by
  have hz (w : C4) (hw : w ∈ s) : star (G (star w)) ∈ Metric.ball 0 r := by
    have hn := hcoord w hw
    simp only [Metric.mem_ball, dist_zero_right, norm_star] at hn ⊢
    linarith
  have hstar (w : C4) : ContDiffAt ℝ 2 (star : C4 → C4) w :=
    ((starL' ℝ : C4 ≃L[ℝ] C4) : C4 →L[ℝ] C4).contDiff.contDiffAt
  have hSmooth : ContDiffOn ℝ 2 (localReflection F G) s := by
    intro w hw
    have hFD := (hF.contDiffAt (Metric.isOpen_ball.mem_nhds (hz w hw))).restrict_scalars ℝ
    have hGD := (hG w hw).restrict_scalars ℝ
    exact (hFD.comp w ((hstar (G (star w))).comp w (hGD.comp w (hstar w)))).contDiffWithinAt
  have hisom (w : C4) (hw : w ∈ s) (u v : C4) :
      minkowski (fderiv ℝ (localReflection F G) w u)
        (fderiv ℝ (localReflection F G) w v) = minkowski u v := by
    have hdG : DifferentiableAt ℂ G (star w) := (hG w hw).differentiableAt (by norm_num)
    have hdR := hdG.star_star
    rw [star_star] at hdR
    have hdF := (hF.contDiffAt (Metric.isOpen_ball.mem_nhds (hz w hw))).differentiableAt
      (by norm_num)
    have hℂ : DifferentiableAt ℂ (localReflection F G) w := hdF.comp w hdR
    have he := (hℂ.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [he]
    exact localReflectionMetric hr hF hreal hdG (hcoord w hw) (hInv w hw) u v
  have hsurj (w : C4) (hw : w ∈ s) : Function.Surjective (fderiv ℝ (localReflection F G) w) := by
    let L := fderiv ℝ (localReflection F G) w
    apply (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp
    intro a b he
    have hd : L (a-b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr he
    have hZero := minkowski_separates (z := a-b) (fun v => by
      have h := hisom w hw (a-b) v
      change minkowski (L (a-b)) (L v) = minkowski (a-b) v at h
      rw [hd] at h
      simpa [minkowski] using h.symm)
    exact sub_eq_zero.mp hZero
  exact flat_real_isometry_constant_derivative hs hconn hSmooth hsurj hisom hx hy

theorem no_deck_covariant_positive_tangents (c : ℝ) (hc : 0 < c)
    (J : R4 → C4 → C4) (hLocal : IsLocallyConstant J)
    (hReal : ∀ p, PositiveRealStructure (J p))
    (hDeck : ∀ p z, J (shift 1 p) (complexBoost c z) = complexBoost c (J p z)) : False :=
  no_glued_euclidean_real_forms c hc.ne' ⟨J, hLocal, hReal, hDeck⟩

def inducedConjugation (A : C4 ≃L[ℂ] C4) (z : C4) : C4 := A (star (A.symm z))

theorem inducedConjugation_positive (A : C4 ≃L[ℂ] C4)
    (hreal : ∀ u v : R4, (minkowski (A (complexify u)) (A (complexify v))).im = 0)
    (hpos : ∀ u : R4, u ≠ 0 → 0 < (minkowski (A (complexify u)) (A (complexify u))).re) :
    PositiveRealStructure (inducedConjugation A) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z
    simp [inducedConjugation]
  · intro z w
    simp [inducedConjugation, star_add]
  · intro k z
    simp [inducedConjugation, star_smul]
  · intro z w
    unfold inducedConjugation
    have h := pullback_real_metric_at_fixed_point A.toContinuousLinearMap hreal (A.symm z) (A.symm w)
    change minkowski (A (star (A.symm z))) (A (star (A.symm w))) =
      star (minkowski (A (A.symm z)) (A (A.symm w))) at h
    simpa using h
  · intro z hz
    let u := A.symm z
    let p := realCoordinates u
    let q := imagCoordinates u
    let a := A (complexify p)
    let b := A (complexify q)
    have hu : u = complexify p + Complex.I • complexify q := coordinate_decomposition u
    have hz' : z = a + Complex.I • b := by
      have hmap := congrArg A hu
      simpa [u,a,b] using hmap
    have hJ : inducedConjugation A z = a + Complex.I • (-b) := by
      change A (star u) = _
      rw [hu]
      have hp : star (complexify p) = complexify p := realConj_complexify p
      have hq : star (complexify q) = complexify q := realConj_complexify q
      simp only [star_add, star_smul, hp,hq, map_add, map_smul, map_neg, smul_neg, Complex.star_def,
        Complex.conj_I, neg_smul, a, b]
    have hEq : minkowski z (inducedConjugation A z) = minkowski a a + minkowski b b := by
      rw [hJ, hz', minkowski_add_smul_imag]
      have hn (x y : C4) : minkowski x (-y) = -minkowski x y := by simp [minkowski]; ring
      rw [hn, hn, minkowski_comm b a]
      ring
    have hnonneg (v : R4) : 0 ≤ (minkowski (A (complexify v)) (A (complexify v))).re := by
      by_cases hv : v = 0
      · rw [hv, show complexify (0:R4) = (0:C4) by rfl, map_zero]; simp [minkowski]
      · exact (hpos v hv).le
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! he
      apply hz
      rw [hz']
      simp [a,b,he.1,he.2,show complexify (0:R4) = (0:C4) by rfl]
    rw [hEq, Complex.add_im, Complex.add_re]
    refine ⟨by simp [a,b,hreal], ?_⟩
    rcases hpq with hp' | hq'
    · exact add_pos_of_pos_of_nonneg (hpos p hp') (hnonneg q)
    · exact add_pos_of_nonneg_of_pos (hnonneg p) (hpos q hq')

theorem CoordinateSlice.tangentField_constant {p : C4} (S : CoordinateSlice p)
    {w : C4} (hw : w ∈ S.region) : S.tangentField w = S.tangentField p := by
  have he := localReflection_constant_tangent S.radius_pos S.smoothF S.real_metric S.isOpen_region
    S.connected_region S.smoothG S.G_range S.rightInv hw S.center_mem
  exact funext fun v => congrArg (fun L : C4 →L[ℝ] C4 => L (star v)) he

theorem CoordinateSlice.positive_at_center {p : C4} (S : CoordinateSlice p) :
    PositiveRealStructure (S.tangentField p) := by
  have h₀ : (0:C4) ∈ Metric.ball 0 S.radius := Metric.mem_ball_self S.radius_pos
  have hF : HasFDerivAt S.F (fderiv ℂ S.F 0) 0 :=
    ((S.smoothF.contDiffAt (Metric.isOpen_ball.mem_nhds h₀)).differentiableAt (by norm_num)).hasFDerivAt
  have hG' := (S.smoothG p S.center_mem).differentiableAt (by norm_num)
  rw [S.centerReal] at hG'
  have hG := hG'.hasFDerivAt
  let L := fderiv ℂ S.F 0
  let M := fderiv ℂ S.G p
  have hFM : Function.RightInverse M L := by
    intro z
    have he := S.rightInv p S.center_mem
    rw [S.centerReal] at he
    have hd : HasFDerivAt S.F L (S.G p) := by rwa [S.G_center]
    have hi := ((hd.comp p hG).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id p)
    exact congrArg (fun D : C4 →L[ℂ] C4 => D z) hi
  have hMF : Function.LeftInverse M L := by
    intro z
    have hd : HasFDerivAt S.G M (S.F 0) := by rwa [S.F_center]
    have hi := ((hd.comp 0 hF).congr_of_eventuallyEq S.leftInv_atCenter.symm).unique
      (hasFDerivAt_id (0:C4))
    exact congrArg (fun D : C4 →L[ℂ] C4 => D z) hi
  let A : C4 ≃L[ℂ] C4 :=
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap, invFun := M, left_inv := hMF, right_inv := hFM }
      continuous_toFun := L.continuous
      continuous_invFun := M.continuous }
  have hR := hG.star_star
  rw [S.centerReal] at hR
  have hd : HasFDerivAt S.F L ((star ∘ S.G ∘ star) p) := by
    simpa only [Function.comp_apply, S.centerReal, S.G_center, star_zero] using hF
  have hT := ((hd.comp p hR).restrictScalars ℝ).fderiv
  have hform : S.tangentField p = inducedConjugation A := by
    funext v
    unfold CoordinateSlice.tangentField localReflection
    rw [hT]
    change L (star (M (star (star v)))) = L (star (M v))
    rw [star_star]
  rw [hform]
  have hbase : complexify (0:R4) ∈ Metric.ball 0 S.radius := by simpa [complexify] using h₀
  apply inducedConjugation_positive
  · intro u v
    change (minkowski (L (complexify u)) (L (complexify v))).im = 0
    simpa only [pullbackMinkowski, show complexify (0:R4) = (0:C4) by rfl] using S.real_metric 0 hbase u v
  · intro u hu
    change 0 < (minkowski (L (complexify u)) (L (complexify u))).re
    simpa only [pullbackMinkowski, show complexify (0:R4) = (0:C4) by rfl] using S.positive_metric 0 hbase u hu

private theorem centered_slice_derivative_surjective (S : CoordinateSlice (0 : C4)) :
    Function.Surjective (fderiv ℂ S.F 0) := by
  have hF := (S.smoothF.contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).differentiableAt
    (by norm_num)
  have hG := (S.smoothG 0 S.center_mem).differentiableAt (by norm_num)
  rw [star_zero] at hG
  have hFG := S.rightInv 0 S.center_mem
  rw [star_zero] at hFG
  have hF' : HasFDerivAt S.F (fderiv ℂ S.F 0) (S.G 0) := by
    rw [S.G_center]
    exact hF.hasFDerivAt
  have h := ((hF'.comp 0 hG.hasFDerivAt).congr_of_eventuallyEq hFG.symm).unique
    (hasFDerivAt_id (0 : C4))
  intro v
  exact ⟨fderiv ℂ S.G 0 v, congrArg (fun L : C4 →L[ℂ] C4 => L v) h⟩

private theorem centered_slice_intertwines (S : CoordinateSlice (0 : C4)) :
    ∀ᶠ x in 𝓝 (0 : C4), x ∈ Metric.ball 0 S.radius ∧
      ∀ z, star x = x → S.tangentField 0 (fderiv ℂ S.F x z) = fderiv ℂ S.F x (star z) := by
  have hBall : ∀ᶠ x in 𝓝 (0 : C4), x ∈ Metric.ball 0 S.radius :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos)
  have hFcont := (S.smoothF.contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).continuousAt
  have hStar : Continuous (star : C4 → C4) :=
    (starL' ℝ : C4 ≃L[ℝ] C4).continuous
  have hRegion : ∀ᶠ x in 𝓝 (0 : C4), star (S.F x) ∈ S.region := by
    have hcont : ContinuousAt (fun x => star (S.F x)) 0 := hStar.continuousAt.comp hFcont
    apply hcont
    simpa only [S.F_center, star_zero] using S.isOpen_region.mem_nhds S.center_mem
  filter_upwards [hBall, hRegion, eventually_eventually_nhds.2 S.leftInv_atCenter] with x hx hw hleft
  refine ⟨hx, ?_⟩
  intro z hreal
  let K : C4 →L[ℝ] C4 := (starL' ℝ : C4 ≃L[ℝ] C4).toContinuousLinearMap
  let R := localReflection S.F S.G
  set w := star (S.F x) with hw_def
  have hEq : (R ∘ star ∘ S.F) =ᶠ[𝓝 x] S.F ∘ star := by
    filter_upwards [hleft] with y hy
    change S.F (star (S.G (star (star (S.F y))))) = S.F (star y)
    rw [star_star, show S.G (S.F y) = y from hy]
  have hx' : HasFDerivAt S.F (fderiv ℂ S.F x) x :=
    ((S.smoothF.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hR : DifferentiableAt ℂ R w := by
    have hy := S.G_range w hw
    have hy' : star (S.G (star w)) ∈ Metric.ball (0 : C4) S.radius := by
      simp only [Metric.mem_ball, dist_zero_right, norm_star] at hy ⊢
      linarith [S.radius_pos]
    have hG := ((S.smoothG w hw).differentiableAt (by norm_num)).star_star
    rw [star_star] at hG
    exact ((S.smoothF.contDiffAt (Metric.isOpen_ball.mem_nhds hy')).differentiableAt
      (by norm_num)).comp w hG
  have hR' := (hR.restrictScalars ℝ).hasFDerivAt
  have h₁ := hR'.comp x (K.hasFDerivAt.comp x (hx'.restrictScalars ℝ))
  have hxStar : HasFDerivAt S.F ((fderiv ℂ S.F x).restrictScalars ℝ) (star x) := by
    rw [hreal]
    exact hx'.restrictScalars ℝ
  have h₂ := hxStar.comp x K.hasFDerivAt
  have h := (h₁.congr_of_eventuallyEq hEq.symm).unique h₂
  rw [← CoordinateSlice.tangentField_constant S hw]
  exact congrArg (fun L : C4 →L[ℝ] C4 => L z) h

private theorem derivative_of_translated_germ {F A : C4 → C4} {p x : C4}
    (hA : DifferentiableAt ℂ A x)
    (h : ∀ᶠ y in 𝓝 x, F (p + y) = F p + A y) :
    HasFDerivAt F (fderiv ℂ A x) (p + x) := by
  have hSub : HasFDerivAt (fun y : C4 => y - p) (ContinuousLinearMap.id ℂ C4) (p + x) :=
    (hasFDerivAt_id (p + x)).sub_const p
  have hSubx : p + x - p = x := by abel
  have hA' := hA.hasFDerivAt.const_add (F p)
  rw [← hSubx] at hA'
  have hDeriv := hA'.comp (p + x) hSub
  have hNear := hSub.continuousAt.tendsto.eventually (hSubx.symm ▸ h)
  have hEq : F =ᶠ[𝓝 (p+x)] (fun y => (F p + A (y-p))) := by
    filter_upwards [hNear] with y hy
    change F (p + (y - p)) = F p + A (y - p) at hy
    rwa [show p + (y - p) = y by abel] at hy
  simpa only [hSubx, ContinuousLinearMap.comp_id, Function.comp_def] using
    hDeriv.congr_of_eventuallyEq hEq

theorem no_analytic_wick_gluing (c : ℝ) (hc : 0 < c) : ¬ AnalyticWickGluing c := by
  rintro ⟨F, hCharts, hDeck⟩
  choose S hS using hCharts
  let J (p : R4) := (S p).tangentField 0
  let D (p : R4) := fderiv ℂ F (complexify p)
  have hFD (p : R4) : HasFDerivAt F (fderiv ℂ (S p).F 0) (complexify p) := by
    have hDiff := ((S p).smoothF.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (S p).radius_pos))).differentiableAt (by norm_num)
    simpa only [add_zero] using derivative_of_translated_germ hDiff (hS p)
  have hD (p : R4) : D p = fderiv ℂ (S p).F 0 := (hFD p).fderiv
  have hSurj (p : R4) : Function.Surjective (D p) := by
    rw [hD p]
    exact centered_slice_derivative_surjective (S p)
  have hJC (p : R4) (z : C4) : J p (D p z) = D p (star z) := by
    rw [hD p]
    exact (mem_of_mem_nhds (centered_slice_intertwines (S p))).2 z (star_zero _)
  have hLocal : IsLocallyConstant J := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    let offset (q : R4) := complexify q - complexify p
    have hContinuous : Continuous (fun q : R4 => complexify q) := by
      unfold complexify
      fun_prop
    have hNear : Tendsto offset (𝓝 p) (𝓝 0) := by
      have ht : Tendsto offset (𝓝 p) (𝓝 (offset p)) :=
        (hContinuous.sub (continuous_const (y := complexify p))).continuousAt.tendsto
      simpa only [offset, sub_self] using ht
    filter_upwards [hNear.eventually (centered_slice_intertwines (S p)),
      hNear.eventually (eventually_eventually_nhds.2 (hS p))] with q hq hEq
    have hreal : star (offset q) = offset q := by
      have hfix (x : R4) : star (complexify x) = complexify x := realConj_complexify x
      simp only [offset, star_sub, hfix]
    have hDiff := ((S p).smoothF.contDiffAt (Metric.isOpen_ball.mem_nhds hq.1)).differentiableAt
      (by norm_num)
    have he : complexify p + offset q = complexify q := by dsimp [offset]; abel
    have hd : D q = fderiv ℂ (S p).F (offset q) := by
      have h := (derivative_of_translated_germ hDiff hEq).fderiv
      rwa [he] at h
    funext v
    obtain ⟨z, rfl⟩ := hSurj q v
    rw [hJC, hd]
    exact (hq.2 z hreal).symm
  refine no_deck_covariant_positive_tangents c hc J hLocal
    (fun p => CoordinateSlice.positive_at_center (S p)) ?_
  intro p v
  have he : complexify p + deckStep = complexify (shift 1 p) := by
    simp [complexify, shift, deckStep, Complex.ofReal_add]
  have hShift : HasFDerivAt F (D (shift 1 p)) (complexify p + deckStep) := by
    simpa only [he, hD] using hFD (shift 1 p)
  have hId : HasFDerivAt (fun z : C4 => z + deckStep)
      (ContinuousLinearMap.id ℂ C4) (complexify p) :=
    (hasFDerivAt_id (complexify p)).add_const deckStep
  have hComp := hShift.comp (complexify p) hId
  have hBase : HasFDerivAt F (D p) (complexify p) := by rw [hD]; exact hFD _
  have hBoost := (complexBoost_derivative c (F (complexify p))).comp (complexify p) hBase
  have hDeck' : (fun z : C4 => F (z + deckStep)) =ᶠ[𝓝 (complexify p)]
      (complexBoost c ∘ F) := hDeck p
  have hEq := (hComp.congr_of_eventuallyEq hDeck'.symm).unique hBoost
  have hCov (z : C4) : D (shift 1 p) z = complexBoost c (D p z) :=
    by simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply,
      boostLinear_apply] using
      congrArg (fun L : C4 →L[ℂ] C4 => L z) hEq
  obtain ⟨z, rfl⟩ := hSurj p v
  rw [← hCov z, hJC, hCov, hJC]

private def euclideanCLinear : C4 →L[ℂ] C4 :=
  (complexU + Complex.I • complexV).prod
    ((-complexU + Complex.I • complexV).prod complexXY)

private def euclideanCInverse : C4 →L[ℂ] C4 :=
  (((2:ℂ)⁻¹) • (complexU - complexV)).prod
    (((-(Complex.I) / 2) • (complexU + complexV)).prod complexXY)

private theorem euclideanCLinear_apply (v : C4) : euclideanCLinear v =
    (v.1 + Complex.I*v.2.1, -v.1 + Complex.I*v.2.1,v.2.2) := rfl

private theorem euclideanCInverse_apply (v : C4) : euclideanCInverse v =
    ((2:ℂ)⁻¹ * (v.1-v.2.1), (-Complex.I/2)*(v.1+v.2.1),v.2.2) := rfl

private theorem euclideanCInverse_left : Function.LeftInverse euclideanCInverse euclideanCLinear := by
  intro v
  rw [euclideanCLinear_apply, euclideanCInverse_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (2:ℂ)⁻¹ * ((v.1+Complex.I*v.2.1)-(-v.1+Complex.I*v.2.1)) = v.1
    ring
  · change (-Complex.I/2) * ((v.1+Complex.I*v.2.1)+(-v.1+Complex.I*v.2.1)) = v.2.1
    linear_combination - v.2.1 * Complex.I_sq

private theorem euclideanCInverse_right : Function.RightInverse euclideanCInverse euclideanCLinear := by
  intro v
  rw [euclideanCInverse_apply, euclideanCLinear_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (2:ℂ)⁻¹*(v.1-v.2.1) + Complex.I*((-Complex.I/2)*(v.1+v.2.1)) = v.1
    linear_combination - ((v.1+v.2.1)/2) * Complex.I_sq
  · change -((2:ℂ)⁻¹*(v.1-v.2.1)) + Complex.I*((-Complex.I/2)*(v.1+v.2.1)) = v.2.1
    linear_combination - ((v.1+v.2.1)/2) * Complex.I_sq

private theorem euclideanCLinear_real (v : R4) :
    euclideanCLinear (complexify v) = euclideanEmbedding v := by
  rw [euclideanCLinear_apply]
  change ((v.1:ℂ) + Complex.I*(v.2.1:ℂ), -(v.1:ℂ) + Complex.I*(v.2.1:ℂ),
    (v.2.2.1:ℂ), (v.2.2.2:ℂ)) = euclideanEmbedding v
  simp [euclideanEmbedding, mul_comm]

private def euclideanCEquiv : C4 ≃L[ℂ] C4 :=
  { toLinearEquiv :=
      { toLinearMap := euclideanCLinear.toLinearMap, invFun := euclideanCInverse,
        left_inv := euclideanCInverse_left, right_inv := euclideanCInverse_right }
    continuous_toFun := euclideanCLinear.continuous
    continuous_invFun := euclideanCInverse.continuous }

theorem standard_wick_chart (p : R4) : Nonempty (CoordinateSlice (complexify p)) := by
  let P := complexify p
  let F : C4 → C4 := fun z => euclideanCLinear z + P
  let G : C4 → C4 := fun z => euclideanCInverse (z-P)
  let B : C4 ≃ₜ C4 :=
    (euclideanCEquiv.toHomeomorph.trans (Homeomorph.addRight P)).trans
      (starL' ℝ : C4 ≃L[ℝ] C4).toHomeomorph
  have hP : star P = P := realConj_complexify p
  have heF : F 0 = P := by simp [F]
  have heG : G P = 0 := by simp [G]
  have hder (z : C4) : fderiv ℂ F z = euclideanCLinear :=
    (euclideanCLinear.hasFDerivAt.add_const P).fderiv
  have hmetric (z : C4) (u v : R4) : pullbackMinkowski F z (complexify u) (complexify v) =
      ((2*u.1*v.1 + 2*u.2.1*v.2.1 + u.2.2.1*v.2.2.1 + u.2.2.2*v.2.2.2 : ℝ) : ℂ) := by
    unfold pullbackMinkowski
    rw [hder]
    rw [euclideanCLinear_real, euclideanCLinear_real]
    exact euclideanEmbedding_metric u v
  have hFG (z : C4) : F (G z) = z := by
    change euclideanCLinear (euclideanCInverse (z-P)) + P = z
    rw [euclideanCInverse_right]
    exact sub_add_cancel z P
  have hGF (z : C4) : G (F z) = z := by
    change euclideanCInverse (euclideanCLinear z + P - P) = z
    rw [add_sub_cancel_right]
    exact euclideanCInverse_left z
  refine ⟨{
    F := F
    G := G
    radius := 1
    radius_pos := by norm_num
    region := B '' Metric.ball 0 (1/4)
    isOpen_region := B.isOpenMap _ Metric.isOpen_ball
    connected_region := (convex_ball (0:C4) (1/4)).isPreconnected.image B B.continuous.continuousOn
    center_mem := ⟨0, Metric.mem_ball_self (by norm_num), by change star (F 0) = P; rw [heF,hP]⟩
    centerReal := hP
    F_center := heF
    G_center := heG
    smoothF := (show ContDiff ℂ 2 F by unfold F; fun_prop).contDiffOn
    smoothG := fun _ _ => (show ContDiff ℂ 2 G by unfold G; fun_prop).contDiffAt
    G_range := ?_
    rightInv := fun _ _ => Filter.Eventually.of_forall hFG
    leftInv_atCenter := Filter.Eventually.of_forall hGF
    real_metric := ?_
    positive_metric := ?_ }⟩
  · rintro w ⟨z,hz,rfl⟩
    change G (star (star (F z))) ∈ Metric.ball 0 ((1:ℝ)/4)
    rw [star_star, hGF]
    exact hz
  · intro x _ u v
    rw [hmetric, Complex.ofReal_im]
  · intro x _ u hu
    rw [hmetric, Complex.ofReal_re]
    by_contra! h
    obtain ⟨u₁,u₂,u₃,u₄⟩ := u
    change 2*u₁*u₁ + 2*u₂*u₂ + u₃*u₃ + u₄*u₄ ≤ 0 at h
    have h₁ : u₁ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃, sq_nonneg u₄]
    have h₂ : u₂ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃, sq_nonneg u₄]
    have h₃ : u₃ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃, sq_nonneg u₄]
    have h₄ : u₄ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃, sq_nonneg u₄]
    exact hu (Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄)))

theorem complexDevelop_real (c : ℝ) (p : R4) :
    complexDevelop c (complexify p) = complexify (develop c p) := by
  simp only [complexDevelop, complexify, develop, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_exp]

theorem complexDevelop_deck (c : ℝ) (z : C4) :
    complexDevelop c (z + deckStep) = complexBoost c (complexDevelop c z) := by
  change (Complex.exp (z.1 + 0 + (c : ℂ) * (z.2.1 + 1)),
      Complex.exp (z.1 + 0 - (c : ℂ) * (z.2.1 + 1)), z.2.2 + 0) = _
  rw [show z.1 + 0 + (c : ℂ) * (z.2.1 + 1) = (c : ℂ) + (z.1 + (c : ℂ) * z.2.1) by ring,
    show z.1 + 0 - (c : ℂ) * (z.2.1 + 1) = -(c : ℂ) + (z.1 - (c : ℂ) * z.2.1) by ring]
  simp only [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, add_zero,
    complexDevelop, complexBoost]

theorem complexDevelop_regular (c : ℝ) (hc : c ≠ 0) (z : C4) :
    AnalyticAt ℂ (complexDevelop c) z ∧ Function.Bijective (fderiv ℂ (complexDevelop c) z) := by
  let sumProjection := complexU + (c : ℂ) • complexV
  let differenceProjection := complexU - (c : ℂ) • complexV
  have hSum := (Complex.hasDerivAt_exp (sumProjection z)).comp_hasFDerivAt z sumProjection.hasFDerivAt
  have hDifference := (Complex.hasDerivAt_exp (differenceProjection z)).comp_hasFDerivAt z differenceProjection.hasFDerivAt
  have hD := hSum.prodMk (hDifference.prodMk complexXY.hasFDerivAt)
  have hExp (w : ℂ) : AnalyticAt ℂ Complex.exp w := by fun_prop
  have hAnalyticSum := (hExp (sumProjection z)).comp (sumProjection.analyticAt z)
  have hAnalyticDifference := (hExp (differenceProjection z)).comp (differenceProjection.analyticAt z)
  refine ⟨hAnalyticSum.prod (hAnalyticDifference.prod (complexXY.analyticAt z)), ?_⟩
  have hDerivative (v : C4) : fderiv ℂ (complexDevelop c) z v =
      (Complex.exp (sumProjection z) * sumProjection v, Complex.exp (differenceProjection z) * differenceProjection v, v.2.2) := by
    exact congrArg (fun L : C4 →L[ℂ] C4 => L v) hD.fderiv
  have hLin (v : C4) (hv : fderiv ℂ (complexDevelop c) z v = 0) : v = 0 := by
    rw [hDerivative] at hv
    have hPlus := (mul_eq_zero.mp (congrArg Prod.fst hv)).resolve_left (Complex.exp_ne_zero _)
    have hMinus := (mul_eq_zero.mp (congrArg (fun u : C4 => u.2.1) hv)).resolve_left
      (Complex.exp_ne_zero _)
    change v.1 + (c : ℂ) * v.2.1 = 0 at hPlus
    change v.1 - (c : ℂ) * v.2.1 = 0 at hMinus
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hProduct : (c : ℂ) * v.2.1 = 0 := by
      linear_combination (hPlus - hMinus) / 2
    have h₂ : v.2.1 = 0 := (mul_eq_zero.mp hProduct).resolve_left hc'
    have h₁ : v.1 = 0 := by simpa [h₂] using hPlus
    have hTail := congrArg (fun u : C4 => u.2.2) hv
    exact Prod.ext h₁ (Prod.ext h₂ hTail)
  let D := fderiv ℂ (complexDevelop c) z
  have hInjective : Function.Injective D := by
    intro v w he
    apply sub_eq_zero.mp
    exact hLin (v - w) (by change D (v - w) = 0; rw [map_sub, he, sub_self])
  exact ⟨hInjective, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hInjective⟩

end OMA.P_mo_473545

open OMA.S_mo_473545 OMA.P_mo_473545 in
theorem OMA.solution : type_of% @OMA.S_mo_473545.main := by
  intro c hc
  refine ⟨complexDevelop_real c, complexDevelop_deck c, complexDevelop_regular c hc.ne',
    fun _ hp => futureVector_in_cone hp, futureVector_equivariant,
    fun p => standard_wick_chart (develop c p), ?_, ?_, no_analytic_wick_gluing c hc⟩
  · intro P Q he
    exact futurePath_distinguishing hc he
  · intro P Q he
    exact pastPath_distinguishing hc he
