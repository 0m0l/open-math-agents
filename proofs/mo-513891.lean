import OMAStatements.S_mo_513891

namespace OMA.P_mo_513891

open Set Filter Complex
open scoped Topology

private theorem exists_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (g : X → ℂ) (hg : Continuous g)
    (hn : ∀ x, g x ≠ 0) (x : X) :
    ∃ L : X → ℂ, Continuous L ∧ ∀ a, exp (L a) = g a := by
  let f : C(X, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨g a, hn a⟩, hg.subtype_mk hn⟩
  obtain ⟨L, hL, _⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    f x (log (g x)) (Subtype.ext (exp_log (hn x)))
  exact ⟨L, L.continuous, fun a => congrArg Subtype.val (congrFun hL.2 a)⟩

private theorem exp_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) {k : ℂ} (he : ∀ x, exp (f x) = k) (a b : X) :
    f a = f b :=
  isCoveringMap_exp.const_of_comp hf (fun x y => Subtype.ext ((he x).trans (he y).symm)) a b

private theorem log_difference {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) {k : ℂ}
    (he : ∀ x, exp (f x) = k * exp (g x)) (a b : X) :
    f a - g a = f b - g b := by
  apply exp_const (hf.sub hg) (k := k) (a := a) (b := b)
  intro x
  change exp (f x - g x) = k
  rw [exp_sub, he, mul_div_cancel_right₀ _ (exp_ne_zero _)]

/-- The divided difference with its continuous value on the diagonal. -/
private noncomputable def dd (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.1 = p.2 then deriv γ p.1 else (γ p.1 - γ p.2) / ((p.1 - p.2 : ℝ) : ℂ)

private theorem dd_cont {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) : Continuous (dd γ) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  by_cases hab : a = b
  · subst b
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hc : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
    have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,a), dist (deriv γ p.1) (deriv γ a) < ε :=
      Metric.continuousAt_iff'.mp
        (hc.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).continuousAt ε hε
    have hs := (hγ.hasStrictDerivAt (x := a) (by simp)).hasStrictFDerivAt.isLittleO.bound
      (half_pos hε)
    filter_upwards [h₁, hs] with p hp hs
    by_cases hp' : p.1 = p.2
    · simpa [dd, hp'] using hp
    · have hne : ((p.1 - p.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hp'
      have hnorm : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp')
      have hs' : ‖γ p.1 - γ p.2 - ((p.1 - p.2 : ℝ) : ℂ) * deriv γ a‖ ≤
          ε / 2 * ‖p.1 - p.2‖ := by
        simpa [Complex.real_smul, div_eq_mul_inv] using hs
      simp only [dd, if_neg hp', if_true, dist_eq_norm]
      have heq : (γ p.1 - γ p.2) / ((p.1 - p.2 : ℝ) : ℂ) - deriv γ a =
          (γ p.1 - γ p.2 - ((p.1 - p.2 : ℝ) : ℂ) * deriv γ a) /
            ((p.1 - p.2 : ℝ) : ℂ) := by
        field_simp
      rw [heq, norm_div, Complex.norm_real]
      exact lt_of_le_of_lt ((div_le_iff₀ hnorm).2 hs') (half_lt_self hε)
  · have hd : Continuous fun p : ℝ × ℝ => p.1 - p.2 := continuous_fst.sub continuous_snd
    have hd' : ((a - b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
    have hcont : ContinuousAt
        (fun p : ℝ × ℝ => (γ p.1 - γ p.2) / ((p.1 - p.2 : ℝ) : ℂ)) (a,b) :=
      ((hγ.continuous.comp continuous_fst).sub (hγ.continuous.comp continuous_snd)).continuousAt.div
        (continuous_ofReal.comp hd).continuousAt hd'
    apply hcont.congr
    filter_upwards [hd.continuousAt.eventually_ne (sub_ne_zero.mpr hab)] with p hp
    simp [dd, sub_ne_zero.mp hp]

private noncomputable def secant (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.2 - p.1 = 1 then -deriv γ p.2
  else dd γ p / ((1 - (p.2 - p.1) : ℝ) : ℂ)

private theorem secant_diag (γ : ℝ → ℂ) (t : ℝ) :
    secant γ (t,t) = deriv γ t := by simp [secant, dd]

private theorem secant_formula {γ : ℝ → ℂ} {x y : ℝ}
    (hxy : x ≠ y) (hd : y - x ≠ 1) :
    secant γ (x,y) = (γ y - γ x) /
      (((y - x : ℝ) : ℂ) * ((1 - (y - x) : ℝ) : ℂ)) := by
  simp only [secant, dd, if_neg hxy, if_neg hd, div_div]
  rw [show x - y = -(y - x) by ring, Complex.ofReal_neg, neg_mul, div_neg, ← neg_div, neg_sub]

/-- Near the closing corner, use the complementary interval and reverse the chord. -/
private theorem secant_alt {γ : ℝ → ℂ} (hp : Function.Periodic γ 1)
    {p : ℝ × ℝ} (h : p.2 - p.1 ≠ 0) :
    secant γ p = -(dd γ (p.2,p.1 + 1) / ((p.2 - p.1 : ℝ) : ℂ)) := by
  rcases p with ⟨x,y⟩
  by_cases hd : y - x = 1
  · have he : y = x + 1 := by linarith
    simp [secant, dd, he]
  · have hxy : x ≠ y := by intro he; apply h; simp [he]
    have hyx : y ≠ x + 1 := by intro he; apply hd; rw [he]; ring
    rw [secant_formula hxy hd]
    simp only [dd, if_neg hyx, hp x, div_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    have he : ((y : ℂ) - ((x : ℂ) + 1)) = - (1 - ((y : ℂ) - (x : ℂ))) := by ring
    rw [he, neg_mul, div_neg, neg_neg, mul_comm]

private theorem secant_cont {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ 1) : Continuous (secant γ) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hd : Continuous fun p : ℝ × ℝ => p.2 - p.1 := continuous_snd.sub continuous_fst
  by_cases h : p.2 - p.1 = 1
  · have hn : p.2 - p.1 ≠ 0 := by simp [h]
    have hc : Continuous fun q : ℝ × ℝ => dd γ (q.2, q.1 + 1) :=
      (dd_cont hγ).comp (continuous_snd.prodMk (continuous_fst.add continuous_const))
    have hc' := (hc.continuousAt.div (continuous_ofReal.comp hd).continuousAt
      (by exact_mod_cast hn : ((p.2 - p.1 : ℝ) : ℂ) ≠ 0)).neg
    apply hc'.congr
    filter_upwards [hd.continuousAt.eventually_ne hn] with q hq
    exact (secant_alt hp hq).symm
  · have hn : ((1 - (p.2 - p.1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Ne.symm h)
    have he : Continuous fun q : ℝ × ℝ => ((1 - (q.2 - q.1) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.sub hd)
    apply ((dd_cont hγ).continuousAt.div he.continuousAt hn).congr
    filter_upwards [hd.continuousAt.eventually_ne h] with q hq
    simp [secant, hq]

private theorem distinct_near {γ : ℝ → ℂ} (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) {x y : ℝ} (hxy : x < y) (hyx : y - x < 1) :
    γ x ≠ γ y := by
  intro he
  let k := ⌊x⌋
  let u : ℝ := x - k
  let v : ℝ := y - k
  have hu : u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have huv : u < v := by dsimp [u, v]; linarith
  have hdiff : v - u < 1 := by dsimp [u, v]; linarith
  have hEq : γ u = γ v := by
    have hx : γ u = γ x := by simpa only [u, mul_one] using hp.sub_int_mul_eq (x := x) k
    have hy : γ v = γ y := by simpa only [v, mul_one] using hp.sub_int_mul_eq (x := y) k
    exact hx.trans (he.trans hy.symm)
  by_cases hv : v < 1
  · exact (ne_of_lt huv) (hi hu ⟨hu.1.trans huv.le, hv⟩ hEq)
  · have hv' : v - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
    have hvEq : γ v = γ (v - 1) := by
      convert hp (v - 1) using 1
      congr 1
      ring
    have := hi hu hv' (hEq.trans hvEq)
    linarith

private def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

private theorem convex_triangle : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₀,hx₁,hx₂⟩
  rcases hy with ⟨hy₀,hy₁,hy₂⟩
  change 0 ≤ a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 ≤ a * x.2 + b * y.2 ∧
    a * x.2 + b * y.2 ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀), ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hy₁ hb)
  · linarith [mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb]

private theorem secant_ne {γ : ℝ → ℂ} (hv : ∀ t, deriv γ t ≠ 0)
    (hdist : ∀ x y : ℝ, x < y → y - x < 1 → γ x ≠ γ y) (p : triangle) :
    secant γ p ≠ 0 := by
  rcases p with ⟨⟨x,y⟩, hx, hxy, hy⟩
  change secant γ (x,y) ≠ 0
  change 0 ≤ x at hx
  change x ≤ y at hxy
  change y ≤ 1 at hy
  rcases hxy.eq_or_lt with he | he
  · subst y
    simpa [secant_diag] using hv x
  by_cases hd : y - x = 1
  · simpa [secant, hd] using hv y
  rw [secant_formula he.ne hd]
  have hd₁ : ((y - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr he.ne'
  have hd₂ : ((1 - (y - x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hd)
  have hd' : y - x < 1 := lt_of_le_of_ne (by linarith) hd
  exact div_ne_zero (sub_ne_zero.mpr (hdist x y he hd').symm) (mul_ne_zero hd₁ hd₂)

private theorem periodic_deriv {γ : ℝ → ℂ} (hp : Function.Periodic γ 1) :
    Function.Periodic (deriv γ) 1 := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrFun (congrArg deriv (funext hp)) t

private theorem secant_edges {γ : ℝ → ℂ} (hp : Function.Periodic γ 1)
    (t : Icc (0 : ℝ) 1) :
    secant γ (t,1) = -secant γ (0,t) := by
  have hp₀ : γ 1 = γ 0 := by simpa using hp 0
  have hpd₀ : deriv γ 1 = deriv γ 0 := by simpa using periodic_deriv hp 0
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · have ht' : (t : ℝ) = 0 := ht.symm
    simp [ht', secant, dd, hpd₀]
  rcases eq_or_lt_of_le t.2.2 with ht' | ht'
  · simp [ht', secant, dd]
  rw [secant_formula ht'.ne (by linarith), secant_formula ht.ne (by linarith), hp₀]
  simp only [sub_zero, Complex.ofReal_sub, Complex.ofReal_one]
  rw [sub_sub_cancel, mul_comm (1 - (t : ℝ) : ℂ), ← neg_div, neg_sub]

private theorem based_turn {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ 1) (hv : ∀ t, deriv γ t ≠ 0)
    (hdist : ∀ x y : ℝ, x < y → y - x < 1 → γ x ≠ γ y)
    (hmin : ∀ t, (γ 0).re ≤ (γ t).re) {L : ℝ → ℂ}
    (hL : Continuous L) (heL : ∀ t, exp (L t) = deriv γ t) :
    (L 1).im - (L 0).im = 2 * Real.pi * (if (deriv γ 0).im < 0 then 1 else -1) := by
  have hder := (hγ.differentiable (by simp) 0).hasDerivAt
  have hreal : HasDerivAt (fun t => (γ t).re) (deriv γ 0).re 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt 0 hder
  have hmin' : IsMinOn (fun t => (γ t).re) univ 0 := fun t _ => hmin t
  have hzero : (deriv γ 0).re = 0 := by
    rw [← hreal.deriv]
    exact (hmin'.isLocalMin (by simp)).deriv_eq_zero
  let left : Icc (0 : ℝ) 1 → triangle := fun t => ⟨(0,t), le_rfl, t.2.1, t.2.2⟩
  let top : Icc (0 : ℝ) 1 → triangle := fun t => ⟨(t,1), t.2.1, t.2.2, le_rfl⟩
  let diag : Icc (0 : ℝ) 1 → triangle := fun t => ⟨(t,t), t.2.1, le_rfl, t.2.2⟩
  have hlc : Continuous left := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have htc : Continuous top := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hdc : Continuous diag := (continuous_subtype_val.prodMk continuous_subtype_val).subtype_mk _
  letI : ContractibleSpace triangle := convex_triangle.contractibleSpace ⟨left 0, (left 0).2⟩
  letI : LocallyPathConnectedSpace triangle := convex_triangle.locallyPathConnectedSpace
  obtain ⟨A, hA, heA⟩ := exists_log
    (fun p : triangle => secant γ p) ((secant_cont hγ hp).comp continuous_subtype_val)
    (secant_ne hv hdist) (left 0)
  -- The two boundary chords differ by a half-turn.
  have hedge : A (top 1) - A (left 1) = A (top 0) - A (left 0) := by
    apply log_difference (hA.comp htc) (hA.comp hlc) (k := -1) (a := 1) (b := 0)
    intro t
    rw [Function.comp_apply, Function.comp_apply, heA, heA, neg_one_mul]
    exact secant_edges hp t
  have hdiag : L 1 - A (diag 1) = L 0 - A (diag 0) := by
    have e := log_difference (hL.comp (continuous_subtype_val :
      Continuous (Subtype.val : Icc (0 : ℝ) 1 → ℝ))) (hA.comp hdc) (k := 1)
      (fun t => by
        rw [Function.comp_apply, Function.comp_apply, heL, heA, one_mul]
        exact (secant_diag γ t).symm) 1 0
    exact e
  have hchanges : L 1 - L 0 = 2 * (A (left 1) - A (left 0)) := by
    have e₁ : top 1 = diag 1 := rfl
    have e₂ : top 0 = left 1 := rfl
    have e₃ : diag 0 = left 0 := rfl
    rw [e₁, e₂] at hedge
    rw [e₃] at hdiag
    linear_combination hdiag + hedge
  let g : Icc (0 : ℝ) 1 → ℂ := fun t => secant γ (left t)
  have hgc : Continuous g := (secant_cont hγ hp).comp (continuous_subtype_val.comp hlc)
  have hgn : ∀ t, g t ≠ 0 := fun t => secant_ne hv hdist (left t)
  have hg₀ : g 0 = deriv γ 0 := secant_diag γ 0
  have hg₁ : g 1 = -deriv γ 0 := by
    have hpd₀ : deriv γ 1 = deriv γ 0 := by simpa using periodic_deriv hp 0
    change secant γ (0,1) = -deriv γ 0
    simp [secant, hpd₀]
  have hgr : ∀ t, 0 ≤ (g t).re := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have et : t = 0 := Subtype.ext ht.symm
      simp [et, hg₀, hzero]
    rcases eq_or_lt_of_le t.2.2 with ht' | ht'
    · have et : t = 1 := Subtype.ext ht'
      simp [et, hg₁, hzero]
    change 0 ≤ (secant γ (0,(t : ℝ))).re
    rw [secant_formula ht.ne (by linarith), sub_zero, ← Complex.ofReal_mul, div_ofReal_re, sub_re]
    exact div_nonneg (sub_nonneg.mpr (hmin t)) (mul_nonneg ht.le (by linarith))
  -- The supporting line puts the left edge in the closed right half-plane.
  have hslit : ∀ t, g t ∈ slitPlane := by
    intro t
    rw [mem_slitPlane_iff]
    rcases (hgr t).eq_or_lt with hh | hh
    · right
      intro hi
      exact hgn t (Complex.ext (by simpa using hh.symm) (by simpa using hi))
    · exact Or.inl hh
  have hlog : Continuous (fun t => log (g t)) := continuous_iff_continuousAt.mpr
    fun t => (continuousAt_clog (hslit t)).comp hgc.continuousAt
  have hc : A (left 1) - log (g 1) = A (left 0) - log (g 0) := by
    apply log_difference (hA.comp hlc) hlog (k := 1) (a := 1) (b := 0)
    intro t
    simpa only [Function.comp_apply, heA, exp_log (hgn t), one_mul, g]
  have hc' : A (left 1) - A (left 0) = log (g 1) - log (g 0) := by
    linear_combination hc
  rw [hc', hg₁, hg₀] at hchanges
  have hh := congrArg Complex.im hchanges
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, im_ofReal_mul] at hh
  simp only [sub_im, log_im] at hh
  have hn : (deriv γ 0).im ≠ 0 := by
    intro hi
    exact hv 0 (Complex.ext (by simpa using hzero) (by simpa using hi))
  by_cases ht : (deriv γ 0).im < 0
  · have h₁ := arg_eq_neg_pi_div_two_iff.mpr ⟨hzero, ht⟩
    have h₂ : (-deriv γ 0).arg = Real.pi / 2 :=
      arg_eq_pi_div_two_iff (z := -deriv γ 0) |>.mpr ⟨by simp [hzero], by simpa using ht⟩
    rw [h₁, h₂] at hh
    rw [if_pos ht]
    linarith
  · have ht' := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hn)
    have h₁ := arg_eq_pi_div_two_iff.mpr ⟨hzero, ht'⟩
    have h₂ : (-deriv γ 0).arg = -(Real.pi / 2) :=
      arg_eq_neg_pi_div_two_iff (z := -deriv γ 0) |>.mpr ⟨by simp [hzero], by simpa using ht'⟩
    rw [h₁, h₂] at hh
    rw [if_neg ht]
    linarith

private theorem log_period_change {f L : ℝ → ℂ} (hp : Function.Periodic f 1)
    (hL : Continuous L) (he : ∀ t, exp (L t) = f t) (s t : ℝ) :
    L (s + 1) - L s = L (t + 1) - L t := by
  apply log_difference (hL.comp (continuous_id.add continuous_const)) hL (k := 1)
    (a := s) (b := t)
  intro u
  change exp (L (u + 1)) = 1 * exp (L u)
  rw [he, he, hp u, one_mul]

private theorem tangent_turn {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) (hv : ∀ t, deriv γ t ≠ 0)
    {L : ℝ → ℂ} (hL : Continuous L) (he : ∀ t, exp (L t) = deriv γ t)
    (s : ℝ) (hs : ∀ t, (γ s).re ≤ (γ t).re) :
    (L (s + 1)).im - (L s).im = 2 * Real.pi * (if (deriv γ s).im < 0 then 1 else -1) := by
  let g : ℝ → ℂ := fun t => γ (t + s)
  have hd (t : ℝ) : deriv g t = deriv γ (t + s) := deriv_comp_add_const γ s t
  have hg : ContDiff ℝ 1 g := hγ.comp (contDiff_id.add contDiff_const)
  have hpg : Function.Periodic g 1 := by
    intro t
    dsimp [g]
    rw [show t + 1 + s = t + s + 1 by ring, hp (t + s)]
  have hng : ∀ t, deriv g t ≠ 0 := fun t => hd t ▸ hv (t + s)
  have hdg : ∀ x y : ℝ, x < y → y - x < 1 → g x ≠ g y := by
    intro x y hxy hyx
    exact distinct_near hp hi (by linarith : x + s < y + s) (by linarith)
  have hmg : ∀ t, (g 0).re ≤ (g t).re := fun t => by simpa [g] using hs (t + s)
  have hlc : Continuous (fun t => L (t + s)) := hL.comp (continuous_id.add continuous_const)
  have hle : ∀ t, exp (L (t + s)) = deriv g t := fun t => (he _).trans (hd t).symm
  simpa [hd, add_comm 1 s] using based_turn hg hpg hng hdg hmg hlc hle

open OMA.S_mo_513891

private theorem linear_coordinate (F : ℂ →L[ℝ] ℝ) (z : ℂ) :
    F z = z.re * F 1 + z.im * F I := by
  have he : z = z.re • (1 : ℂ) + z.im • I := by
    simpa [Complex.real_smul] using (re_add_im z).symm
  calc
    F z = F (z.re • (1 : ℂ) + z.im • I) := congrArg F he
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private theorem vector_ne {F : ℂ →L[ℝ] ℝ} (hF : F ≠ 0) :
    (F I : ℂ) - (F 1 : ℂ) * I ≠ 0 := by
  intro h
  have h₁ : F 1 = 0 := by simpa [sub_im, mul_im] using congrArg Complex.im h
  have h₂ : F I = 0 := by simpa [sub_re, mul_re] using congrArg Complex.re h
  apply hF
  ext z
  simp [linear_coordinate F z, h₁, h₂]

private theorem ratio_real {F : ℂ →L[ℝ] ℝ} {z : ℂ} (hz : F z = 0) :
    (((F I : ℂ) - (F 1 : ℂ) * I) / z).im = 0 := by
  rw [div_im]
  simp only [sub_im, ofReal_im, mul_im, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_sub, sub_re, ofReal_re, mul_re, sub_zero]
  have he := (linear_coordinate F z).symm.trans hz
  rw [← sub_div]
  have hn : -F 1 * z.re - F I * z.im = 0 := by linear_combination -he
  rw [hn, zero_div]

private theorem equal_angle_changes {f g A B : ℝ → ℂ}
    (hA : Continuous A) (hB : Continuous B)
    (heA : ∀ t, exp (A t) = f t) (heB : ∀ t, exp (B t) = g t)
    (hr : ∀ t, (f t / g t).im = 0) (s t : ℝ) :
    (A s).im - (A t).im = (B s).im - (B t).im := by
  -- The squared ratio is positive, so its real logarithm contributes no angle.
  let D : ℝ → ℂ := fun u => A u - B u
  let w : ℝ → ℝ := fun u => (exp (D u)).re
  have hD := hA.sub hB
  have hw : Continuous w := continuous_re.comp (continuous_exp.comp hD)
  have he : ∀ u, exp (D u) = f u / g u := fun u => by simp [D, exp_sub, heA, heB]
  have hw' (u : ℝ) : (w u : ℂ) = exp (D u) := by
    apply Complex.ext
    · simp [w]
    · simp [he, hr]
  have hw₀ (u : ℝ) : w u ≠ 0 := by
    intro hh
    exact exp_ne_zero (D u) (by rw [← hw', hh, ofReal_zero])
  have hlog : Continuous (fun u => Real.log (w u ^ 2)) := by
    exact (hw.pow 2).log (fun u => pow_ne_zero _ (hw₀ u))
  let E : ℝ → ℂ := fun u => D u + D u - (Real.log (w u ^ 2) : ℂ)
  have hEc : Continuous E := (hD.add hD).sub (continuous_ofReal.comp hlog)
  have hEe (u : ℝ) : exp (E u) = 1 := by
    dsimp [E]
    rw [exp_sub, exp_add, ← hw', ← ofReal_mul, ← pow_two,
      ← ofReal_exp, Real.exp_log (sq_pos_of_ne_zero (hw₀ u))]
    exact div_self (by exact_mod_cast pow_ne_zero 2 (hw₀ u))
  have hh := congrArg Complex.im (exp_const hEc hEe s t)
  simp only [E, D, sub_im, add_im, ofReal_im, sub_zero] at hh
  linarith

end OMA.P_mo_513891

open OMA.S_mo_513891 OMA.P_mo_513891

theorem OMA.solution : type_of% @OMA.S_mo_513891.main := by
  intro c r hr φ hφ hregular γ hγ hperiod hinj hvelocity hlevel
  let f : ℝ → ℂ := fun t => tangentField φ (γ t)
  have hmem (t : ℝ) : γ t ∈ Metric.ball c r ∧ φ (γ t) = 0 := by
    have e : γ t ∈ Set.range γ := ⟨t, rfl⟩
    rwa [hlevel] at e
  have hdiff (t : ℝ) : DifferentiableAt ℝ φ (γ t) :=
    ((hφ.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem t).1)).differentiableAt (by simp))
  have hfc : Continuous f := by
    have hc : Continuous (fun t => fderiv ℝ φ (γ t)) :=
      (hφ.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).comp_continuous
        hγ.continuous (fun t => (hmem t).1)
    have hc₁ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp hc
    have hc₂ := (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp hc
    exact (Complex.continuous_ofReal.comp hc₂).sub
      ((Complex.continuous_ofReal.comp hc₁).mul continuous_const)
  have hfn (t : ℝ) : f t ≠ 0 := vector_ne (hregular _ (hmem t).1 (hmem t).2)
  have hratio (t : ℝ) : (f t / deriv γ t).im = 0 := by
    have hγt := (hγ.differentiable (by simp) t).hasDerivAt
    have hcomp := (hdiff t).hasFDerivAt.comp_hasDerivAt t hγt
    have he : (φ ∘ γ) = fun _ : ℝ => (0 : ℝ) := funext fun u => (hmem u).2
    exact ratio_real (by simpa [he] using hcomp.deriv.symm)
  obtain ⟨A, hA, heA⟩ := exists_log f hfc hfn 0
  obtain ⟨B, hB, heB⟩ := exists_log (deriv γ) (hγ.continuous_deriv (by simp)) hvelocity 0
  obtain ⟨s, hs, hmin₀⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Complex.continuous_re.comp hγ.continuous).continuousOn
  have hmin (t : ℝ) : (γ s).re ≤ (γ t).re := by
    obtain ⟨u, hu, he⟩ := hperiod.exists_mem_Ico₀ (by norm_num) t
    rw [he]
    exact hmin₀ (Set.Ico_subset_Icc_self hu)
  let n : ℤ := if (deriv γ s).im < 0 then 1 else -1
  have hn (u : ℝ) (hu : ∀ t, (γ u).re ≤ (γ t).re) :
      (B (u + 1)).im - (B u).im = 2 * Real.pi *
        ((if (deriv γ u).im < 0 then (1 : ℤ) else -1) : ℝ) := by
    convert tangent_turn hγ hperiod hinj hvelocity hB heB u hu using 2
    split <;> norm_num
  have hshift (t : ℝ) :
      (B (t + 1)).im - (B t).im = (B (s + 1)).im - (B s).im :=
    congrArg Complex.im (log_period_change (periodic_deriv hperiod) hB heB t s)
  refine ⟨n, ⟨A, hA, heA, ?_⟩, ?_, ?_⟩
  · intro t
    rw [equal_angle_changes hA hB heA heB hratio (t + 1) t, hshift]
    by_cases hsign : (deriv γ s).im < 0 <;> simpa [n, hsign] using hn s hmin
  · dsimp [n]
    split <;> simp
  · intro u hu
    have h := (hn s hmin).symm.trans ((hshift u).symm.trans (hn u hu))
    exact_mod_cast mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) h
