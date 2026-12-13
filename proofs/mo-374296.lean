import OMAStatements.S_mo_374296

namespace OMA.S_mo_374296

open MeasureTheory Set
open scoped ENNReal

private theorem mul_bound_left {x y : ℝ≥0∞} (h : x ≤ y) (z : ℝ≥0∞) :
    z * x ≤ z * y := by gcongr

private theorem mul_bound_right {x y : ℝ≥0∞} (h : x ≤ y) (z : ℝ≥0∞) :
    x * z ≤ y * z := by gcongr

private theorem prefix_mono (f : ℝ → ℝ≥0∞) : Monotone (headIntegral f) :=
  fun _ _ h => lintegral_mono_set (fun _ hx => ⟨hx.1, hx.2.trans h⟩)

private theorem measurable_hardy (f : ℝ → ℝ≥0∞) : Measurable (hardy f) :=
  (prefix_mono f).measurable.div (by fun_prop)

private theorem prefix_le_mass (k : ℝ → ℝ≥0∞) (t : ℝ) :
    headIntegral k t ≤ ∫⁻ s in Ioi 0, k s :=
  lintegral_mono_set (fun _ hx => hx.1)

private theorem prefix_le_bound {k : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : ∀ s > 0, k s ≤ B) (t : ℝ) :
    headIntegral k t ≤ B * ENNReal.ofReal t := by
  calc
    _ ≤ ∫⁻ s in Ioc 0 t, B :=
      setLIntegral_mono measurable_const (fun s hs => hB s hs.1)
    _ = _ := by simp [Measure.restrict_apply, Real.volume_Ioc]

private theorem first_le {k : ℝ → ℝ≥0∞} (hk : Measurable k) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    firstHead k f t ≤ headIntegral k t * hardy f t := by
  have h : headIntegral (fun s => k s * headIntegral f s) t ≤ headIntegral k t * headIntegral f t := by
    calc
      _ ≤ ∫⁻ s in Ioc 0 t, k s * headIntegral f t :=
        setLIntegral_mono (hk.mul_const _) (fun s hs =>
          mul_bound_left (prefix_mono f hs.2) (k s))
      _ = _ := lintegral_mul_const _ hk
  simpa only [firstHead, hardy, div_eq_mul_inv, mul_assoc] using
    mul_bound_right h (ENNReal.ofReal t)⁻¹

private theorem second_le (k : ℝ → ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    secondHead k f t ≤ headIntegral k t * hardy f t := by
  have h : headIntegral (fun s => f s * headIntegral k s) t ≤ headIntegral k t * headIntegral f t := by
    calc
      _ ≤ ∫⁻ s in Ioc 0 t, f s * headIntegral k t :=
        setLIntegral_mono (hf.mul_const _) (fun s hs =>
          mul_bound_left (prefix_mono k hs.2) (f s))
      _ = _ := (lintegral_mul_const _ hf).trans (mul_comm _ _)
  simpa only [secondHead, hardy, div_eq_mul_inv, mul_assoc] using
    mul_bound_right h (ENNReal.ofReal t)⁻¹

private theorem tail_le {k f : ℝ → ℝ≥0∞} (hk : Measurable k)
    (hfm : Measurable f) (hf : AntitoneOn f (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    tail k f t ≤ (∫⁻ s in Ioi 0, k s) * hardy f t := by
  have h0 : ENNReal.ofReal t ≠ 0 := by simp [ht]
  have havg : f t ≤ hardy f t := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).2
    calc
      f t * ENNReal.ofReal t = ∫⁻ s in Ioc 0 t, f t := by
        simp [Measure.restrict_apply, Real.volume_Ioc]
      _ ≤ headIntegral f t := by
        apply setLIntegral_mono (by assumption)
        exact fun s hs => hf hs.1 ht hs.2
  calc
    _ ≤ ∫⁻ s in Ioi t, k s * hardy f t :=
      setLIntegral_mono (hk.mul_const _) (fun s hs =>
        mul_bound_left ((hf ht (ht.trans hs) hs.le).trans havg) (k s))
    _ ≤ ∫⁻ s in Ioi 0, k s * hardy f t :=
      lintegral_mono_set (fun s hs => ht.trans hs)
    _ = _ := lintegral_mul_const _ hk

private theorem prefix_growth {Φ : ℝ≥0∞ → ℝ≥0∞} {D : ℝ≥0∞}
    (hΦ : Measurable Φ) (hD : ∀ x, x ≤ D * (1 + Φ x))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hmod : modular Φ g ≤ 1) (t : ℝ) :
    headIntegral g t ≤ D * (ENNReal.ofReal t + 1) := by
  calc
    _ ≤ ∫⁻ s in Ioc 0 t, D * (1 + Φ (g s)) :=
      lintegral_mono (fun s => hD (g s))
    _ = D * (ENNReal.ofReal t + ∫⁻ s in Ioc 0 t, Φ (g s)) := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const]
      simp [Measure.restrict_apply, Real.volume_Ioc]
    _ ≤ _ := by
      gcongr
      exact (lintegral_mono_set (fun _ hs => hs.1)).trans hmod

private theorem head_cap {k g : ℝ → ℝ≥0∞} {B D : ℝ≥0∞}
    (hB : ∀ s > 0, k s ≤ B) {t : ℝ} (ht : 0 < t)
    (hF : headIntegral g t ≤ D * (ENNReal.ofReal t + 1)) :
    headIntegral k t * hardy g t ≤ D * ((∫⁻ s in Ioi 0, k s) + B) := by
  let r := ENNReal.ofReal t
  have hr : r ≠ 0 := by simp [r, ht]
  have hrt : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hk : headIntegral k t / r ≤ B :=
    (ENNReal.div_le_iff_le_mul (Or.inl hr) (Or.inl hrt)).2 (prefix_le_bound hB t)
  calc
    _ ≤ headIntegral k t * (D * (r + 1) / r) :=
      mul_bound_left (mul_bound_right hF r⁻¹) _
    _ = D * (headIntegral k t + headIntegral k t / r) := by
      have hinv : r * r⁻¹ = 1 := ENNReal.mul_inv_cancel hr hrt
      simp only [div_eq_mul_inv, mul_add, mul_one, add_mul]
      congr 1
      · calc
          headIntegral k t * (D * r * r⁻¹) = headIntegral k t * (D * (r * r⁻¹)) := by ac_rfl
          _ = D * headIntegral k t := by rw [hinv, mul_one, mul_comm]
      · ac_rfl
    _ ≤ _ := mul_bound_left (add_le_add (prefix_le_mass k t) hk) _

private theorem tail_cap {k g : ℝ → ℝ≥0∞} {Φ : ℝ≥0∞ → ℝ≥0∞} {B D : ℝ≥0∞}
    (hk : Measurable k) (hg : Measurable g) (hΦ : Measurable Φ)
    (hB : ∀ s > 0, k s ≤ B) (hD : ∀ x, x ≤ D * (1 + Φ x))
    (hmod : modular Φ g ≤ 1) {t : ℝ} (ht : 0 < t) :
    tail k g t ≤ D * ((∫⁻ s in Ioi 0, k s) + B) := by
  calc
    _ ≤ ∫⁻ s in Ioi t, D * (k s + B * Φ (g s)) := by
      apply setLIntegral_mono (by fun_prop)
      intro s hs
      calc
        k s * g s ≤ k s * (D * (1 + Φ (g s))) := mul_bound_left (hD _) _
        _ = D * (k s + k s * Φ (g s)) := by
          rw [mul_left_comm, mul_add, mul_one]
        _ ≤ _ := by gcongr; exact hB s (ht.trans hs)
    _ ≤ ∫⁻ s in Ioi 0, D * (k s + B * Φ (g s)) :=
      lintegral_mono_set (fun s hs => ht.trans hs)
    _ = D * ((∫⁻ s in Ioi 0, k s) + B * modular Φ g) := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hk]
      congr 2
      exact lintegral_const_mul B (show Measurable (fun s => Φ (g s)) from hΦ.comp hg)
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_bound_left (add_le_add (le_refl _) (mul_bound_left hmod B)) D

private theorem head_scale {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    headIntegral (fun s => c * f s) t = c * headIntegral f t :=
  lintegral_const_mul' _ _ hc

private theorem hardy_scale {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    hardy (fun s => c * f s) t = c * hardy f t := by
  simp only [hardy, head_scale hc, div_eq_mul_inv, mul_assoc]

private theorem first_scale (k f : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) (t : ℝ) :
    firstHead k (fun s => c * f s) t = c * firstHead k f t := by
  unfold firstHead
  simp only [head_scale hc]
  simp only [mul_left_comm (k _) c]
  exact hardy_scale hc _ t

private theorem second_scale (k f : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) (t : ℝ) :
    secondHead k (fun s => c * f s) t = c * secondHead k f t := by
  unfold secondHead
  simp only [mul_assoc]
  exact hardy_scale hc _ t

private theorem tail_scale (k f : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) (t : ℝ) :
    tail k (fun s => c * f s) t = c * tail k f t := by
  unfold tail
  simp only [mul_left_comm (k _) c]
  exact lintegral_const_mul' _ _ hc

private theorem gauge_bound {Φ Ψ : ℝ≥0∞ → ℝ≥0∞} {f u : ℝ → ℝ≥0∞}
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (step : ∀ a : ℝ≥0∞, a ≠ 0 → a ≠ ⊤ → modular Ψ (fun t => a⁻¹ * f t) ≤ 1 →
      modular Φ (fun t => (C * a)⁻¹ * u t) ≤ 1) :
    gauge Φ u ≤ C * gauge Ψ f := by
  unfold gauge
  let Scales := {a : ℝ≥0∞ // a ≠ 0 ∧ a ≠ ⊤ ∧ modular Ψ (fun t => a⁻¹ * f t) ≤ 1}
  change _ ≤ C * ⨅ a : Scales, a.val
  by_cases h : Nonempty Scales
  · let _ : Nonempty Scales := h
    rw [ENNReal.mul_iInf (fun ht _ => (hCtop ht).elim)]
    refine le_iInf fun a => ?_
    obtain ⟨ha0, hat, hmod⟩ := a.property
    let target : {z : ℝ≥0∞ // z ≠ 0 ∧ z ≠ ⊤ ∧ modular Φ (fun t => z⁻¹ * u t) ≤ 1} :=
      ⟨C * a.val, mul_ne_zero hC0 ha0, ENNReal.mul_ne_top hCtop hat,
        step a.val ha0 hat hmod⟩
    exact iInf_le (fun x => x.val) target
  · let _ : IsEmpty Scales := not_nonempty_iff.mp h
    have ht : (⨅ a : Scales, a.val) = ⊤ := iInf_of_empty _
    rw [ht, ENNReal.mul_top hC0]
    exact le_top

private theorem constants_exist {M B b δ D P : ℝ≥0∞}
    (hM : M ≠ ⊤) (hb : b ≠ ⊤) (hD : D ≠ ⊤) (hP : P ≠ ⊤)
    (hδ : δ ≠ 0) (hcase : δ = ⊤ ∨ B ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ b * M * P ≤ C ∧
      (δ = ⊤ ∨ D * (M + B) ≤ δ * C) := by
  let base := 1 + b * M * P
  have hbase : b * M * P ≤ base := le_add_self
  have hbase0 : base ≠ 0 := by simp [base]
  have hbaset : base ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top (ENNReal.mul_ne_top hb hM) hP⟩
  by_cases hδt : δ = ⊤
  · exact ⟨base, hbase0, hbaset, hbase, Or.inl hδt⟩
  · have hB := hcase.resolve_left hδt
    let extra := D * (M + B) / δ
    have het : extra ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hD (ENNReal.add_ne_top.mpr ⟨hM, hB⟩))
        (by simpa using hδ)
    refine ⟨base + extra, by simp [hbase0], ENNReal.add_ne_top.mpr ⟨hbaset, het⟩,
      hbase.trans le_self_add, Or.inr ?_⟩
    exact (ENNReal.div_le_iff_le_mul (Or.inl hδ) (Or.inl hδt)).1
      (show extra ≤ base + extra from le_add_self) |>.trans_eq (mul_comm _ _)

private theorem integrable_criterion : IntegrableCriterion := by
  intro Φ₁ Φ₂ k B b δ D P hk _ hM hB hcase hδ hb hD hP0 hPt hMono hΦ hgrowth hcomp hHardy
  let M := ∫⁻ s in Ioi 0, k s
  obtain ⟨C, hC0, hCt, hC, hCut⟩ := constants_exist hM hb hD hPt hδ hcase
  refine ⟨C, hC0, hCt, ?_⟩
  have hfactor : b * M / C ≤ P⁻¹ := by
    apply (ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCt)).2
    have h : b * M ≤ C / P :=
      (ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPt)).2 hC
    simpa only [div_eq_mul_inv, mul_comm C] using h
  intro f hf hfa
  have bound (A : (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞)
      (scale : ∀ {c : ℝ≥0∞}, c ≠ ⊤ → ∀ t, A (fun s => c * f s) t = c * A f t)
      (hardyDom : ∀ g, Measurable g → AntitoneOn g (Ioi 0) → ∀ t > 0,
        A g t ≤ M * hardy g t)
      (cap : ∀ g, Measurable g → modular Φ₂ g ≤ 1 → ∀ t > 0,
        A g t ≤ D * (M + B)) :
      gauge Φ₁ (A f) ≤ C * gauge Φ₂ f := by
    apply gauge_bound hC0 hCt
    intro a ha0 hat hmod
    let g := fun t => a⁻¹ * f t
    have hg : Measurable g := hf.const_mul _
    have hga : AntitoneOn g (Ioi 0) :=
      fun _ hx _ hy hxy => mul_bound_left (hfa hx hy hxy) _
    have hmodg : modular Φ₂ g ≤ 1 := hmod
    have hph := measurable_hardy g
    have hupper := hHardy g hg hga hmodg
    apply le_trans _ hupper
    apply setLIntegral_mono (hΦ.comp (hph.const_mul _))
    intro t ht
    have hscaled : (C * a)⁻¹ * A f t = C⁻¹ * A g t := by
      rw [ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), mul_assoc,
        scale (by simpa using ha0) t]
    change Φ₁ ((C * a)⁻¹ * A f t) ≤ Φ₂ (P⁻¹ * hardy g t)
    rw [hscaled]
    have hsmall : C⁻¹ * A g t ≤ δ := by
      rcases hCut with htop | hcut
      · exact htop ▸ le_top
      · have h := (ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCt)).2
          ((cap g hg hmodg t ht).trans hcut)
        simpa only [div_eq_mul_inv, mul_comm] using h
    apply (hcomp _ hsmall).trans
    apply hMono
    calc
      b * (C⁻¹ * A g t) ≤ b * (C⁻¹ * (M * hardy g t)) :=
        mul_bound_left (mul_bound_left (hardyDom g hg hga t ht) _) _
      _ = (b * M / C) * hardy g t := by rw [div_eq_mul_inv]; ac_rfl
      _ ≤ _ := mul_bound_right hfactor _
  refine ⟨bound (firstHead k) (first_scale k f) ?_ ?_,
    bound (secondHead k) (second_scale k f) ?_ ?_,
    bound (tail k) (tail_scale k f) ?_ ?_⟩
  · intro g _ _ t _
    exact (first_le hk g t).trans (mul_bound_right (prefix_le_mass k t) _)
  · intro g hg hm t ht
    exact (first_le hk g t).trans (head_cap hB ht (prefix_growth hΦ hgrowth hg hm t))
  · intro g hg _ t _
    exact (second_le k hg t).trans (mul_bound_right (prefix_le_mass k t) _)
  · intro g hg hm t ht
    exact (second_le k hg t).trans (head_cap hB ht (prefix_growth hΦ hgrowth hg hm t))
  · intro g hg hga t ht
    exact tail_le hk hg hga ht
  · intro g hg hm t ht
    exact tail_cap hk hg hΦ hB hgrowth hm ht

private theorem envelope_antitone (Φ : ℝ≥0∞ → ℝ≥0∞) :
    Antitone (unitEnvelope Φ) := by
  intro x y hxy
  apply sSup_le_sSup
  intro z hz
  exact (mul_bound_left (ENNReal.ofReal_le_ofReal hxy) (Φ z)).trans hz

private theorem unit_le_envelope {Φ : ℝ≥0∞ → ℝ≥0∞}
    (hΦ : Monotone Φ) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hga : AntitoneOn g (Ioi 0)) (hmod : modular Φ g ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    g t ≤ unitEnvelope Φ t := by
  apply le_sSup
  calc
    Φ (g t) * ENNReal.ofReal t = ∫⁻ s in Ioc 0 t, Φ (g t) := by
      simp [Measure.restrict_apply, Real.volume_Ioc]
    _ ≤ ∫⁻ s in Ioc 0 t, Φ (g s) :=
      setLIntegral_mono (hΦ.measurable.comp hg)
        (fun s hs => hΦ (hga hs.1 ht hs.2))
    _ ≤ modular Φ g := lintegral_mono_set (fun _ hs => hs.1)
    _ ≤ 1 := hmod

private theorem envelope_criterion : EnvelopeCriterion := by
  intro Φ₁ Φ₂ k hΦ₁ hΦ₂ hk hcertificate
  obtain ⟨C, hC0, hCt, hcert⟩ := hcertificate
  refine ⟨C, hC0, hCt, ?_⟩
  let e := unitEnvelope Φ₂
  have he : Measurable e := (envelope_antitone Φ₂).measurable
  have htail : Antitone (tail k e) :=
    fun _ _ h => lintegral_mono_set (fun _ hs => h.trans_lt hs)
  have hweight : Measurable (kernelWeight Φ₂ k) :=
    ((prefix_mono k).measurable.mul (measurable_hardy e)).add htail.measurable
  intro f hf hfa
  have bound (A : (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞)
      (scale : ∀ {c : ℝ≥0∞}, c ≠ ⊤ → ∀ t, A (fun s => c * f s) t = c * A f t)
      (dom : ∀ g, Measurable g → (∀ s > 0, g s ≤ e s) → ∀ t > 0,
        A g t ≤ kernelWeight Φ₂ k t) :
      gauge Φ₁ (A f) ≤ C * gauge Φ₂ f := by
    apply gauge_bound hC0 hCt
    intro a ha0 hat hmod
    let g := fun t => a⁻¹ * f t
    have hg : Measurable g := hf.const_mul _
    have hga : AntitoneOn g (Ioi 0) :=
      fun _ hx _ hy hxy => mul_bound_left (hfa hx hy hxy) _
    apply le_trans _ hcert
    apply setLIntegral_mono (hΦ₁.measurable.comp (hweight.const_mul _))
    intro t ht
    change Φ₁ ((C * a)⁻¹ * A f t) ≤ Φ₁ (C⁻¹ * kernelWeight Φ₂ k t)
    rw [ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), mul_assoc,
      ← scale (c := a⁻¹) (by simpa using ha0) t]
    exact hΦ₁ (mul_bound_left (dom g hg
      (fun _ hs => unit_le_envelope hΦ₂ hg hga hmod hs) t ht) _)
  have headDom (g : ℝ → ℝ≥0∞) (h : ∀ s > 0, g s ≤ e s) (t : ℝ) :
      headIntegral k t * hardy g t ≤ kernelWeight Φ₂ k t := by
    have hhead : headIntegral g t ≤ headIntegral e t :=
      setLIntegral_mono he (fun s hs => h s hs.1)
    exact (mul_bound_left (mul_bound_right hhead _) _).trans le_self_add
  refine ⟨bound (firstHead k) (first_scale k f) ?_,
    bound (secondHead k) (second_scale k f) ?_,
    bound (tail k) (tail_scale k f) ?_⟩
  · intro g _ h t _
    exact (first_le hk g t).trans (headDom g h t)
  · intro g hg h t _
    exact (second_le k hg t).trans (headDom g h t)
  · intro g _ h t ht
    have hte : tail k g t ≤ tail k e t :=
      setLIntegral_mono (hk.mul he) (fun s hs => mul_bound_left (h s (ht.trans hs)) _)
    exact hte.trans le_add_self

end OMA.S_mo_374296

theorem OMA.solution : type_of% @OMA.S_mo_374296.main :=
  ⟨OMA.S_mo_374296.integrable_criterion, OMA.S_mo_374296.envelope_criterion⟩
