import OMAStatements.S_mo_279463

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_279463

section
variable {J : Set ℝ}

lemma qDeriv (ho : IsOpen J) (hj : OrdConnected J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) {a x : ℝ} (ha : a ∈ J) (hx : x ∈ J) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hj.uIcc_subset ha hx)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter ho hf x hx)
    (hf.continuousAt (ho.mem_nhds hx))

lemma qFTC (ho : IsOpen J) (hj : OrdConnected J)
    {f g : ℝ → ℝ} (hf : ContinuousOn f J) {a : ℝ} (ha : a ∈ J) (c : ℝ) :
    (∀ x ∈ J, g x = c + ∫ t in a..x, f t) ↔
    g a = c ∧ ∀ x ∈ J, HasDerivAt g (f x) x := by
  constructor
  · intro h
    refine ⟨by simpa using h a ha, fun x hx => ?_⟩
    have he : (fun y => c + ∫ t in a..y, f t) =ᶠ[𝓝 x] g := by
      filter_upwards [ho.mem_nhds hx] with y hy using (h y hy).symm
    exact ((qDeriv ho hj hf ha hx).const_add c).congr_of_eventuallyEq he.symm
  · rintro ⟨h₀, hd⟩ x hx
    have hs := hj.uIcc_subset ha hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hs hy))
      (hf.mono hs).intervalIntegrable, ← h₀]
    ring

lemma qTime (ho : IsOpen J) (hj : OrdConnected J)
    {α β f : ℝ → ℝ} (hα : ContinuousOn α J) (hβ : ContinuousOn β J)
    (hd : ∀ x ∈ J, DifferentiableAt ℝ f x) {a : ℝ} (ha : a ∈ J) (c : ℝ) :
    let E := fun x => Real.exp (∫ t in a..x, α t)
    (∀ x ∈ J, f x = (c + ∫ t in a..x, E t * β t) / E x) ↔
    f a = c ∧ ∀ x ∈ J, deriv f x = β x - α x * f x := by
  intro E
  have hn (x : ℝ) : E x ≠ 0 := Real.exp_ne_zero _
  have he : E a = 1 := by simp [E]
  have hE (x : ℝ) (hx : x ∈ J) : HasDerivAt E (E x * α x) x :=
    (qDeriv ho hj hα ha hx).exp
  have hc : ContinuousOn E J := fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have h := qFTC ho hj (f := fun x => E x * β x) (hc.mul hβ) ha c (g := fun x => E x * f x)
  constructor
  · intro H
    obtain ⟨h₀, h₁⟩ := h.mp (fun x hx => by
      exact (mul_comm _ _).trans ((eq_div_iff (hn x)).mp (H x hx)))
    refine ⟨by simpa [he] using h₀, fun x hx => ?_⟩
    have hh := ((hE x hx).mul (hd x hx).hasDerivAt).unique (h₁ x hx)
    apply (mul_left_cancel₀ (hn x))
    linear_combination hh
  · rintro ⟨h₀,h₁⟩ x hx
    apply (eq_div_iff (hn x)).mpr
    rw [mul_comm]
    apply h.mpr ⟨by simpa [he] using h₀, fun y hy => ?_⟩ x hx
    have hh : E y * α y * f y + E y * deriv f y = E y * β y := by rw [h₁ y hy]; ring
    rw [← hh]
    exact (hE y hy).mul (hd y hy).hasDerivAt

lemma qRadial (ho : IsOpen J) (hj : OrdConnected J)
    {k f : ℝ → ℝ} (hk : ContinuousOn k J) (hp : ∀ x ∈ J, x ≠ 0)
    (hd : ∀ x ∈ J, DifferentiableAt ℝ f x) {a b : ℝ} (ha : a ∈ J) :
    (∀ x ∈ J, f x = f a + b * (1 / a - 1 / x) + ∫ s in a..x, (∫ t in a..s, k t) / s^2) ↔
    a^2 * deriv f a = b ∧ ∀ x ∈ J, HasDerivAt (fun y => y^2 * deriv f y) (k x) x := by
  let K := fun s => ∫ t in a..s, k t
  have hK : ContinuousOn K J := fun x hx => (qDeriv ho hj hk ha hx).continuousAt.continuousWithinAt
  have hInv (x : ℝ) (hx : x ∈ J) : HasDerivAt (fun s : ℝ => 1 / a - 1 / s) (1 / x^2) x := by
    simpa only [one_div, neg_neg] using (hasDerivAt_inv (hp x hx)).const_sub (1 / a)
  have hQ (x : ℝ) (hx : x ∈ J) : HasDerivAt
      (fun s => f a + b * (1 / a - 1 / s) + ∫ t in a..s, K t / t^2)
      ((b + K x) / x^2) x := by
    have hC : ContinuousOn (fun t => K t / t^2) J :=
      hK.div (continuous_id.pow 2).continuousOn (fun x hx => pow_ne_zero 2 (hp x hx))
    have he : b * (1 / x^2) + K x / x^2 = (b + K x) / x^2 := by ring
    rw [← he]
    exact (((hInv x hx).const_mul b).const_add (f a)).add (qDeriv ho hj hC ha hx)
  rw [← qFTC ho hj hk ha b (g := fun y => y^2 * deriv f y)]
  constructor
  · intro h x hx
    have he : f =ᶠ[𝓝 x] (fun s => f a + b * (1 / a - 1 / s) + ∫ t in a..s, K t / t^2) := by
      filter_upwards [ho.mem_nhds hx] with s hs using h s hs
    change x ^ 2 * deriv f x = b + K x
    rw [((hQ x hx).congr_of_eventuallyEq he).deriv]
    field_simp [hp x hx]
  · intro h x hx
    let G := fun s => f a + b * (1 / a - 1 / s) + ∫ t in a..s, K t / t^2
    have hzero (s : ℝ) (hs : s ∈ J) : HasDerivAt (fun y => f y - G y) 0 s := by
      have hh : deriv f s = (b + K s) / s^2 := by
        apply (eq_div_iff (pow_ne_zero 2 (hp s hs))).mpr
        rw [mul_comm]
        exact h s hs
      have hF := (hd s hs).hasDerivAt
      rw [hh] at hF
      have hS := hF.sub (hQ s hs)
      rw [sub_self] at hS
      exact hS
    have hz := (qFTC ho hj (f := fun _ => 0) (g := fun y => f y - G y) continuousOn_const ha 0).mpr
      ⟨by simp [G, K], hzero⟩ x hx
    simpa [G, K, sub_eq_zero] using hz

end

lemma qVDeriv {f : ℝ × ℝ → ℝ} {v r : ℝ}
    (hf : DifferentiableAt ℝ f (v,r)) :
    HasDerivAt (fun t => f (t,r)) (fderiv ℝ f (v,r) (1,0)) v :=
  hf.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_id v).prodMk (hasDerivAt_const v r))

lemma qRDeriv {f : ℝ × ℝ → ℝ} {v r : ℝ}
    (hf : DifferentiableAt ℝ f (v,r)) :
    HasDerivAt (fun t => f (v,t)) (fderiv ℝ f (v,r) (0,1)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r v).prodMk (hasDerivAt_id r))

lemma qPartials {U : Set (ℝ × ℝ)} (ho : IsOpen U) {f : ℝ × ℝ → ℝ}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ (n+1) f U) :
    ContDiffOn ℝ n (dv f) U ∧ ContDiffOn ℝ n (dr f) U := by
  have hF := ((contDiffOn_succ_iff_fderiv_of_isOpen ho).mp hf).2.2
  have hd := hf.differentiableOn (by simp)
  constructor
  · refine (hF.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
    rintro ⟨v,r⟩ hp
    exact (qVDeriv ((hd _ hp).differentiableAt (ho.mem_nhds hp))).deriv
  · refine (hF.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
    rintro ⟨v,r⟩ hp
    exact (qRDeriv ((hd _ hp).differentiableAt (ho.mem_nhds hp))).deriv

lemma qParticular {U : Set (ℝ × ℝ)} (hp : ∀ p ∈ U, 0 < p.2) :
    IsSolution U (fun p => 1 / p.2) (fun _ => 0) := by
  refine ⟨contDiffOn_const.div contDiff_snd.contDiffOn (fun p h => (hp p h).ne'),
    contDiffOn_const, ?_⟩
  rintro ⟨v,r⟩ h
  have hr : r ≠ 0 := (hp (v,r) h).ne'
  have h₁ : ∀ s : ℝ, dr (fun p => 1 / p.2) (v,s) = -1 / s ^ 2 := by
    intro s
    change deriv (fun t : ℝ => 1 / t) s = _
    simp [one_div, deriv_inv, neg_div]
  have h₂ : dr (dr (fun p => 1 / p.2)) (v,r) = 2 / r ^ 3 := by
    change deriv (fun s => dr (fun p => 1 / p.2) (v,s)) r = _
    simp_rw [h₁]
    have hD := (hasDerivAt_const r (-1 : ℝ)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
    refine hD.deriv.trans ?_
    simp only [Pi.pow_apply, id_eq]
    field_simp
    ring
  constructor
  · simp [dv, dr]
  · rw [h₂, h₁]
    simp [dv, dr]
    field_simp

lemma qRectangle {U : Set (ℝ × ℝ)} (ho : IsOpen U) {v r : ℝ} (h : (v,r) ∈ U) :
    ∃ vl vh rl rh, v ∈ Ioo vl vh ∧ r ∈ Ioo rl rh ∧ (Ioo vl vh).prod (Ioo rl rh) ⊆ U := by
  obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds h)
  obtain ⟨vl,vh,hv,hva⟩ := (show ∀ᶠ x in 𝓝 v, x ∈ A from ha).exists_Ioo_subset
  obtain ⟨rl,rh,hr,hrb⟩ := (show ∀ᶠ x in 𝓝 r, x ∈ B from hb).exists_Ioo_subset
  exact ⟨vl,vh,rl,rh,hv,hr,fun p hp => hab ⟨hva hp.1, hrb hp.2⟩⟩

lemma qTimeAlg {r D P Q M : ℝ} (hr : r ≠ 0) :
    (2 * D / r^2 = P^2 + (1 - 2 * M / r) * P * Q) ↔
    D = (r^2 / 2) * (P^2 + P * Q) - r * (P * Q) * M := by
  have he : 2 * D / r^2 - (P^2 + (1 - 2 * M / r) * P * Q) =
      (2 / r^2) * (D - ((r^2 / 2) * (P^2 + P * Q) - r * (P * Q) * M)) := by
    field_simp [hr]
    ring
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right (div_ne_zero (by norm_num) (pow_ne_zero 2 hr)), sub_eq_zero]

lemma qRadAlg {r D DD P Q : ℝ} (hr : r ≠ 0) :
    (2 * r * D + r^2 * DD = r^3 * (P * Q)) ↔ DD / r = P * Q - 2 * D / r^2 := by
  have he : (2 * r * D + r^2 * DD) - r^3 * (P * Q) =
      r^3 * (DD / r - (P * Q - 2 * D / r^2)) := by
    field_simp [hr]
    ring
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right (pow_ne_zero 3 hr), sub_eq_zero]

set_option maxHeartbeats 800000 in
lemma qLocal {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hpos : ∀ p ∈ U, 0 < p.2)
    {m ψ : ℝ × ℝ → ℝ} (hm : ContDiffOn ℝ 2 m U) (hψ : ContDiffOn ℝ 1 ψ U)
    {V J : Set ℝ} (hV : IsOpen V) (hJ : IsOpen J) (cV : OrdConnected V) (cJ : OrdConnected J)
    (hsub : V.prod J ⊆ U) {v₀ r₀ r₁ : ℝ} (hv₀ : v₀ ∈ V) (hr₀ : r₀ ∈ J) (hr₁ : r₁ ∈ J)
    (hlt : r₀ < r₁) :
    (∀ p ∈ V.prod J,
      (2 * dv m p / p.2 ^ 2 = (dv ψ p)^2 + (1 - 2 * m p / p.2) * dv ψ p * dr ψ p) ∧
      (dr (dr m) p / p.2 = dv ψ p * dr ψ p - 2 * dr m p / p.2 ^ 2)) ↔
    ∃ a b : ℝ, let T := timeMass ψ v₀ r₀ a b
      ∀ p ∈ V.prod J, m p = T p ∧ T p = radialMass ψ T r₀ r₁ p := by
  have hU (v : ℝ) (hv : v ∈ V) (r : ℝ) (hr : r ∈ J) : (v,r) ∈ U := hsub ⟨hv,hr⟩
  have hposJ (r : ℝ) (hr : r ∈ J) : 0 < r := hpos (v₀,r) (hU v₀ hv₀ r hr)
  have hn (r : ℝ) (hr : r ∈ J) : r ≠ 0 := (hposJ r hr).ne'
  have hden : 1 / r₀ - 1 / r₁ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    field_simp [hn r₀ hr₀, hn r₁ hr₁] at he
    exact hlt.ne he.symm
  have hd {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U) (h1 : n ≠ 0)
      {p : ℝ × ℝ} (hp : p ∈ U) : DifferentiableAt ℝ f p :=
    (hf.differentiableOn h1 p hp).differentiableAt (ho.mem_nhds hp)
  have hmdr := (qPartials ho (n := 1) hm).2
  have hψd := qPartials ho (n := 0) hψ
  have hP := hψd.1.continuousOn
  have hQ := hψd.2.continuousOn
  have hcv (r : ℝ) (hr : r ∈ J) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f U) :
      ContinuousOn (fun t => f (t,r)) V :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun v hv => hU v hv r hr)
  have hcr (v : ℝ) (hv : v ∈ V) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f U) :
      ContinuousOn (fun t => f (v,t)) J :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => hU v hv r hr)
  have htime (r : ℝ) (hr : r ∈ J) (a b : ℝ) :
      (∀ v ∈ V, m (v,r) = timeMass ψ v₀ r₀ a b (v,r)) ↔
      m (v₀,r) = a + b * (1 / r₀ - 1 / r) + radialIntegral ψ v₀ r₀ r ∧
      ∀ v ∈ V, 2 * dv m (v,r) / r^2 =
        (dv ψ (v,r))^2 + (1 - 2 * m (v,r) / r) * dv ψ (v,r) * dr ψ (v,r) := by
    have hc : ContinuousOn (fun t => cross ψ t r) V := (hcv r hr hP).mul (hcv r hr hQ)
    have hα : ContinuousOn (fun t => r * cross ψ t r) V := continuousOn_const.mul hc
    have hβ : ContinuousOn (fun t => (r^2 / 2) * ((dv ψ (t,r))^2 + cross ψ t r)) V :=
      continuousOn_const.mul (((hcv r hr hP).pow 2).add hc)
    have hD (v : ℝ) (hv : v ∈ V) : DifferentiableAt ℝ (fun t => m (t,r)) v :=
      (qVDeriv (hd hm (by norm_num) (hU v hv r hr))).differentiableAt
    have ht := qTime hV cV hα hβ hD hv₀
      (a + b * (1 / r₀ - 1 / r) + radialIntegral ψ v₀ r₀ r)
    simp only [timeMass, timeFactor, mul_assoc] at ht ⊢
    refine ht.trans (and_congr_right fun _ => forall_congr' fun v => forall_congr' fun _ => ?_)
    simpa only [cross, dv, mul_assoc] using (qTimeAlg (D := dv m (v,r)) (P := dv ψ (v,r))
      (Q := dr ψ (v,r)) (M := m (v,r)) (hn r hr)).symm
  have hrad (v : ℝ) (hv : v ∈ V) (b : ℝ) :
      (∀ r ∈ J, m (v,r) = m (v,r₀) + b * (1 / r₀ - 1 / r) + radialIntegral ψ v r₀ r) ↔
      r₀^2 * dr m (v,r₀) = b ∧
      ∀ r ∈ J, dr (dr m) (v,r) / r = dv ψ (v,r) * dr ψ (v,r) - 2 * dr m (v,r) / r^2 := by
    have hk : ContinuousOn (fun t => t^3 * cross ψ v t) J :=
      (continuous_id.pow 3).continuousOn.mul ((hcr v hv hP).mul (hcr v hv hQ))
    have hD (r : ℝ) (hr : r ∈ J) : DifferentiableAt ℝ (fun t => m (v,t)) r :=
      (qRDeriv (hd hm (by norm_num) (hU v hv r hr))).differentiableAt
    refine (qRadial hJ cJ hk hn hD hr₀ (b := b)).trans
      (and_congr_right fun _ => forall_congr' fun r => forall_congr' fun hr => ?_)
    have hD₂ : HasDerivAt (fun s => dr m (v,s)) (dr (dr m) (v,r)) r :=
      (qRDeriv (hd hmdr one_ne_zero (hU v hv r hr))).differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun s => s^2 * dr m (v,s))
        (2 * r * dr m (v,r) + r^2 * dr (dr m) (v,r)) r := by
      have H := ((hasDerivAt_id r).pow 2).mul hD₂
      change HasDerivAt (fun s => s^2 * dr m (v,s))
        (2 * r^(2-1) * 1 * dr m (v,r) + r^2 * dr (dr m) (v,r)) r at H
      norm_num at H
      exact H
    change (HasDerivAt (fun s => s^2 * dr m (v,s)) (r^3 * (dv ψ (v,r) * dr ψ (v,r))) r ↔ _)
    exact ⟨fun h => (qRadAlg (hn r hr)).mp (hprod.unique h), fun h => by
      rw [← (qRadAlg (hn r hr)).mpr h]
      exact hprod⟩
  constructor
  · intro h
    have hrow (v : ℝ) (hv : v ∈ V) := (hrad v hv (r₀^2 * dr m (v,r₀))).mpr
      ⟨rfl, fun r hr => (h (v,r) ⟨hv,hr⟩).2⟩
    let a := m (v₀,r₀)
    let b := r₀^2 * dr m (v₀,r₀)
    let T := timeMass ψ v₀ r₀ a b
    have hT (v : ℝ) (hv : v ∈ V) (r : ℝ) (hr : r ∈ J) : m (v,r) = T (v,r) :=
      (htime r hr a b).mpr ⟨hrow v₀ hv₀ r hr, fun t ht => (h (t,r) ⟨ht,hr⟩).1⟩ v hv
    refine ⟨a,b,?_⟩
    change ∀ p ∈ V.prod J, m p = T p ∧ T p = radialMass ψ T r₀ r₁ p
    rintro ⟨v,r⟩ ⟨hv,hr⟩
    refine ⟨hT v hv r hr, ?_⟩
    have hb : (T (v,r₁) - T (v,r₀) - radialIntegral ψ v r₀ r₁) / (1 / r₀ - 1 / r₁) =
        r₀^2 * dr m (v,r₀) := by
      rw [← hT v hv r₁ hr₁, ← hT v hv r₀ hr₀]
      apply (div_eq_iff hden).mpr
      linear_combination hrow v hv r₁ hr₁
    change T (v,r) = T (v,r₀) + _ * (1 / r₀ - 1 / r) + radialIntegral ψ v r₀ r
    rw [hb, ← hT v hv r₀ hr₀, ← hT v hv r hr]
    exact hrow v hv r hr
  · rintro ⟨a,b,h⟩ ⟨v,r⟩ ⟨hv,hr⟩
    let T := timeMass ψ v₀ r₀ a b
    change ∀ p ∈ V.prod J, m p = T p ∧ T p = radialMass ψ T r₀ r₁ p at h
    refine ⟨((htime r hr a b).mp (fun t ht => (h (t,r) ⟨ht,hr⟩).1)).2 v hv, ?_⟩
    let B := (T (v,r₁) - T (v,r₀) - radialIntegral ψ v r₀ r₁) / (1 / r₀ - 1 / r₁)
    apply ((hrad v hv B).mp ?_).2 r hr
    intro s hs
    have he := (h (v,s) ⟨hv,hs⟩).1.trans (h (v,s) ⟨hv,hs⟩).2
    change m (v,s) = T (v,r₀) + B * (1 / r₀ - 1 / s) + radialIntegral ψ v r₀ s at he
    rw [← (h (v,r₀) ⟨hv,hr₀⟩).1] at he
    exact he

end OMA.S_mo_279463

open OMA.S_mo_279463

theorem OMA.solution : type_of% @OMA.S_mo_279463.main := by
  intro U hU _ hp
  refine ⟨qParticular hp, fun m ψ => ?_⟩
  constructor
  · rintro ⟨hm,hψ,h⟩
    refine ⟨hm,hψ,?_⟩
    intro vl vh rl rh v₀ r₀ r₁ R hsub hv₀ hr₀ hr₁ hlt
    exact (qLocal hU hp hm hψ isOpen_Ioo isOpen_Ioo inferInstance inferInstance hsub hv₀ hr₀ hr₁ hlt).mp
      (fun p hR => h p (hsub hR))
  · rintro ⟨hm,hψ,h⟩
    refine ⟨hm,hψ,?_⟩
    rintro ⟨v,r⟩ hvr
    obtain ⟨vl,vh,rl,rh,hv,hr,hsub⟩ := qRectangle hU hvr
    obtain ⟨r₁,hlt,h₁⟩ := exists_between hr.2
    have hr₁ : r₁ ∈ Ioo rl rh := ⟨hr.1.trans hlt,h₁⟩
    exact (qLocal hU hp hm hψ isOpen_Ioo isOpen_Ioo inferInstance inferInstance hsub hv hr hr₁ hlt).mpr
      (h vl vh rl rh v r r₁ hsub hv hr hr₁ hlt) (v,r) ⟨hv,hr⟩
