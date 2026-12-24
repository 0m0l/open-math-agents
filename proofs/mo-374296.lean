import OMAStatements.S_mo_374296
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open OMA.S_mo_374296
open MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_374296

lemma head_mono (g : ℝ → ℝ≥0∞) {s t : ℝ} (h : s ≤ t) :
    headIntegral g s ≤ headIntegral g t :=
  lintegral_mono_set (fun _ hx => ⟨hx.1, hx.2.trans h⟩)

lemma head_bound (g : ℝ → ℝ≥0∞) (t : ℝ) :
    headIntegral g t ≤ ∫⁻ s in Ioi 0, g s :=
  lintegral_mono_set (fun _ hx => hx.1)

lemma head_lower {g : ℝ → ℝ≥0∞} (hg : AntitoneOn g (Ioi 0)) {t : ℝ}
    (ht : 0 < t) : g t * ENNReal.ofReal t ≤ headIntegral g t := by
  calc
    g t * ENNReal.ofReal t = ∫⁻ s in Ioc 0 t, g t := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ headIntegral g t := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      exact hg hs.1 ht hs.2

lemma hardy_lower {g : ℝ → ℝ≥0∞} (hg : AntitoneOn g (Ioi 0)) {t : ℝ}
    (ht : 0 < t) : g t ≤ hardy g t := by
  unfold hardy
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by simp [ht])) (Or.inl ENNReal.ofReal_ne_top)).2
    (head_lower hg ht)

lemma head_ops (k g : ℝ → ℝ≥0∞) (hk : Measurable k) (hg : Measurable g) (t : ℝ) :
    firstHead k g t ≤ headIntegral k t * hardy g t ∧
    secondHead k g t ≤ headIntegral k t * hardy g t := by
  have h₁ : headIntegral (fun s => k s * headIntegral g s) t ≤
      headIntegral k t * headIntegral g t := by
    calc
      _ ≤ ∫⁻ s in Ioc 0 t, k s * headIntegral g t :=
        setLIntegral_mono' measurableSet_Ioc (fun s hs => mul_le_mul_right (head_mono g hs.2) _)
      _ = _ := lintegral_mul_const _ hk
  have h₂ : headIntegral (fun s => g s * headIntegral k s) t ≤
      headIntegral g t * headIntegral k t := by
    calc
      _ ≤ ∫⁻ s in Ioc 0 t, g s * headIntegral k t :=
        setLIntegral_mono' measurableSet_Ioc (fun s hs => mul_le_mul_right (head_mono k hs.2) _)
      _ = _ := lintegral_mul_const _ hg
  constructor
  · unfold firstHead hardy
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right h₁ _
  · unfold secondHead hardy
    rw [← mul_div_assoc, mul_comm (headIntegral k t)]
    exact ENNReal.div_le_div_right h₂ _

lemma normalized_gauge {Φ Ψ : ℝ≥0∞ → ℝ≥0∞} {T : (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞}
    {C : ℝ≥0∞} (hC : C ≠ 0) (hCt : C ≠ ⊤)
    (hscale : ∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ f : ℝ → ℝ≥0∞,
      T (fun t => a * f t) = fun t => a * T f t)
    (hunit : ∀ g : ℝ → ℝ≥0∞, Measurable g → AntitoneOn g (Ioi 0) →
      modular Ψ g ≤ 1 → modular Φ (fun t => C⁻¹ * T g t) ≤ 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (ha : AntitoneOn f (Ioi 0)) :
    gauge Φ (T f) ≤ C * gauge Ψ f := by
  unfold gauge
  rw [ENNReal.mul_iInf_of_ne hC hCt]
  apply le_iInf
  intro a
  have h := hunit (fun t => a.val⁻¹ * f t) (measurable_const.mul hf)
    (fun x hx y hy hxy => mul_le_mul_right (ha hx hy hxy) _) a.property.2.2
  rw [hscale _ (ENNReal.inv_ne_top.mpr a.property.1) _] at h
  have he : (fun t => (C * a.val)⁻¹ * T f t) = fun t => C⁻¹ * (a.val⁻¹ * T f t) := by
    funext t
    rw [ENNReal.mul_inv (Or.inl hC) (Or.inl hCt), mul_assoc]
  let a' : {r : ℝ≥0∞ // r ≠ 0 ∧ r ≠ ⊤ ∧ modular Φ (fun t => r⁻¹ * T f t) ≤ 1} :=
    ⟨C * a.val, mul_ne_zero hC a.property.1, ENNReal.mul_ne_top hCt a.property.2.1, by rw [he]; exact h⟩
  exact iInf_le (fun r => r.val) a'

lemma first_scale (k : ℝ → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (f : ℝ → ℝ≥0∞) :
    firstHead k (fun t => a * f t) = fun t => a * firstHead k f t := by
  funext t
  unfold firstHead hardy headIntegral
  simp_rw [lintegral_const_mul' a _ ha, mul_left_comm (k _), lintegral_const_mul' a _ ha,
    mul_div_assoc]

lemma second_scale (k : ℝ → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (f : ℝ → ℝ≥0∞) :
    secondHead k (fun t => a * f t) = fun t => a * secondHead k f t := by
  funext t
  unfold secondHead hardy headIntegral
  simp_rw [mul_assoc, lintegral_const_mul' a _ ha, mul_div_assoc]

lemma tail_scale (k : ℝ → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (f : ℝ → ℝ≥0∞) :
    tail k (fun t => a * f t) = fun t => a * tail k f t := by
  funext t
  unfold tail
  simp_rw [mul_left_comm (k _), lintegral_const_mul' a _ ha]

lemma three_of_unit {Φ Ψ : ℝ≥0∞ → ℝ≥0∞} {k : ℝ → ℝ≥0∞}
    (C : ℝ≥0∞) (hC : C ≠ 0) (hCt : C ≠ ⊤)
    (hunit : ∀ g : ℝ → ℝ≥0∞, Measurable g → AntitoneOn g (Ioi 0) →
      modular Ψ g ≤ 1 →
      modular Φ (fun t => C⁻¹ * firstHead k g t) ≤ 1 ∧
      modular Φ (fun t => C⁻¹ * secondHead k g t) ≤ 1 ∧
      modular Φ (fun t => C⁻¹ * tail k g t) ≤ 1) :
    ThreeEstimates Φ Ψ k := by
  refine ⟨C, hC, hCt, fun f hf ha => ⟨?_, ?_, ?_⟩⟩
  · exact normalized_gauge hC hCt (first_scale k) (fun g hg hga hu => (hunit g hg hga hu).1) hf ha
  · exact normalized_gauge hC hCt (second_scale k) (fun g hg hga hu => (hunit g hg hga hu).2.1) hf ha
  · exact normalized_gauge hC hCt (tail_scale k) (fun g hg hga hu => (hunit g hg hga hu).2.2) hf ha

lemma envelope_bound {Ψ : ℝ≥0∞ → ℝ≥0∞} (hΨ : Monotone Ψ) {g : ℝ → ℝ≥0∞}
    (hg : AntitoneOn g (Ioi 0)) (hu : modular Ψ g ≤ 1) {t : ℝ} (ht : 0 < t) :
    g t ≤ unitEnvelope Ψ t := by
  apply le_sSup
  exact (head_lower (fun _ hx _ hy hxy => hΨ (hg hx hy hxy)) ht).trans
    ((head_bound (Ψ ∘ g) t).trans hu)

lemma envelope : EnvelopeCriterion := by
  intro Φ Ψ k hΦ hΨ hk ⟨C,hC,hCt,hW⟩
  apply three_of_unit C hC hCt
  intro g hg ha hu
  have H : ∀ t > 0, g t ≤ unitEnvelope Ψ t := fun t ht => envelope_bound hΨ ha hu ht
  have hh : ∀ t, hardy g t ≤ hardy (unitEnvelope Ψ) t := by
    intro t
    unfold hardy headIntegral
    exact ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_Ioc (fun s hs => H s hs.1)) _
  have htai : ∀ t > 0, tail k g t ≤ tail k (unitEnvelope Ψ) t := by
    intro t ht
    exact setLIntegral_mono' measurableSet_Ioi (fun s hs => mul_le_mul_right (H s (ht.trans hs)) _)
  have hmod (y : ℝ → ℝ≥0∞) (hy : ∀ t > 0, y t ≤ kernelWeight Ψ k t) :
      modular Φ (fun t => C⁻¹ * y t) ≤ 1 :=
    (setLIntegral_mono' measurableSet_Ioi (fun t ht => hΦ (mul_le_mul_right (hy t ht) _))).trans hW
  refine ⟨hmod _ (fun t ht => ?_), hmod _ (fun t ht => ?_), hmod _ (fun t ht => ?_)⟩
  · exact (head_ops k g hk hg t).1.trans ((mul_le_mul_right (hh t) _).trans le_self_add)
  · exact (head_ops k g hk hg t).2.trans ((mul_le_mul_right (hh t) _).trans le_self_add)
  · exact (htai t ht).trans le_add_self


lemma const_head {g : ℝ → ℝ≥0∞} {M : ℝ≥0∞} {t : ℝ}
    (h : ∀ s ∈ Ioc 0 t, g s ≤ M) :
    headIntegral g t ≤ M * ENNReal.ofReal t := by
  calc
    _ ≤ ∫⁻ s in Ioc 0 t, M := setLIntegral_mono' measurableSet_Ioc h
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

lemma const_hardy {g : ℝ → ℝ≥0∞} {M : ℝ≥0∞} {t : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Ioc 0 t, g s ≤ M) : hardy g t ≤ M := by
  exact (ENNReal.div_le_iff (by simp [ht]) ENNReal.ofReal_ne_top).2 (const_head h)

lemma local_bounds (Ψ : ℝ≥0∞ → ℝ≥0∞) (k g : ℝ → ℝ≥0∞) (B D : ℝ≥0∞)
    (hk : Measurable k) (hΨ : Monotone Ψ) (hm : Measurable Ψ) (hg : Measurable g)
    (hka : AntitoneOn k (Ioi 0)) (hga : AntitoneOn g (Ioi 0))
    (hB : ∀ t > 0, k t ≤ B) (hD : ∀ x, x ≤ D * (1 + Ψ x))
    (hDt : D ≠ ⊤) (hu : modular Ψ g ≤ 1) :
    ∀ t > 0, firstHead k g t ≤ D * ((∫⁻ s in Ioi 0, k s) + B) ∧
      secondHead k g t ≤ D * ((∫⁻ s in Ioi 0, k s) + B) ∧
      tail k g t ≤ D * ((∫⁻ s in Ioi 0, k s) + B) := by
  let K := ∫⁻ s in Ioi 0, k s
  have hghead (t : ℝ) : headIntegral g t ≤ D * (ENNReal.ofReal t + 1) := by
    calc
      _ ≤ ∫⁻ s in Ioc 0 t, D * (1 + Ψ (g s)) :=
        lintegral_mono (fun s => hD (g s))
      _ = D * (ENNReal.ofReal t + headIntegral (Ψ ∘ g) t) := by
        rw [lintegral_const_mul' D _ hDt, lintegral_add_left measurable_const]
        simp [headIntegral, Real.volume_Ioc, Function.comp_def]
      _ ≤ _ := by gcongr; exact (head_bound (Ψ ∘ g) t).trans hu
  have hpg (t : ℝ) (ht : 0 < t) : Ψ (g t) * ENNReal.ofReal t ≤ 1 :=
    (head_lower (fun _ hx _ hy hxy => hΨ (hga hx hy hxy)) ht).trans
      ((head_bound (Ψ ∘ g) t).trans hu)
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · apply const_hardy ht
    intro s hs
    calc
      k s * headIntegral g s ≤ k s * (D * (ENNReal.ofReal s + 1)) :=
        mul_le_mul_right (hghead s) _
      _ = D * (k s * ENNReal.ofReal s + k s) := by rw [mul_left_comm, mul_add, mul_one]
      _ ≤ _ := by
        gcongr
        · exact (head_lower hka hs.1).trans (head_bound k s)
        · exact hB s hs.1
  · apply const_hardy ht
    intro s hs
    calc
      g s * headIntegral k s ≤ (D * (1 + Ψ (g s))) * headIntegral k s :=
        mul_le_mul_left (hD (g s)) _
      _ = D * (headIntegral k s + Ψ (g s) * headIntegral k s) := by rw [mul_assoc, add_mul, one_mul]
      _ ≤ D * (K + B) := by
        gcongr
        · exact head_bound k s
        · calc
            Ψ (g s) * headIntegral k s ≤ Ψ (g s) * (B * ENNReal.ofReal s) :=
              mul_le_mul_right (const_head (fun x hx => hB x hx.1)) _
            _ = B * (Ψ (g s) * ENNReal.ofReal s) := by rw [mul_left_comm]
            _ ≤ B * 1 := mul_le_mul_right (hpg s hs.1) _
            _ = B := mul_one _
  · calc
      tail k g t ≤ ∫⁻ s in Ioi 0, k s * g s := lintegral_mono_set (fun s hs => ht.trans hs)
      _ ≤ ∫⁻ s in Ioi 0, D * (k s + B * Ψ (g s)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro s hs
        calc
          k s * g s ≤ k s * (D * (1 + Ψ (g s))) := mul_le_mul_right (hD (g s)) _
          _ = D * (k s + k s * Ψ (g s)) := by rw [mul_left_comm, mul_add, mul_one]
          _ ≤ _ := by gcongr; exact hB s hs
      _ = D * (K + B * modular Ψ g) := by
        rw [lintegral_const_mul' D _ hDt, lintegral_add_left hk, lintegral_const_mul B (show Measurable (fun s => Ψ (g s)) from hm.comp hg)]
        rfl
      _ ≤ _ := by
        gcongr
        simpa using mul_le_mul_right hu B

lemma integrable : IntegrableCriterion := by
  intro Φ Ψ k B b δ D P hk hka hK hB hδB hδ hb hD hP hPt hΨ hm hgrowth hcompare hhardy
  let K := ∫⁻ s in Ioi 0, k s
  let M := if δ = ⊤ then 0 else D * (K + B)
  let C := 1 + b * K * P + M * δ⁻¹
  have hMt : M ≠ ⊤ := by
    dsimp [M]
    split
    · simp
    · exact ENNReal.mul_ne_top hD (ENNReal.add_ne_top.mpr ⟨hK, hδB.resolve_left ‹δ ≠ ⊤›⟩)
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨by simp, ENNReal.mul_ne_top (ENNReal.mul_ne_top hb hK) hPt⟩,
    ENNReal.mul_ne_top hMt (ENNReal.inv_ne_top.mpr hδ)⟩
  have hC : C ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1)
    (show 1 ≤ C by dsimp [C]; exact le_self_add.trans le_self_add))
  apply three_of_unit C hC hCt
  intro g hg hga hu
  have H := hhardy g hg hga hu
  have hglobal (t : ℝ) (ht : 0 < t) :
      firstHead k g t ≤ K * hardy g t ∧ secondHead k g t ≤ K * hardy g t ∧
      tail k g t ≤ K * hardy g t := by
    have hk' : headIntegral k t * hardy g t ≤ K * hardy g t :=
      mul_le_mul_left (head_bound k t) _
    refine ⟨(head_ops k g hk hg t).1.trans hk', (head_ops k g hk hg t).2.trans hk', ?_⟩
    calc
      tail k g t ≤ ∫⁻ s in Ioi t, k s * hardy g t := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro s hs
        exact mul_le_mul_right ((hga ht (ht.trans hs) hs.le).trans (hardy_lower hga ht)) _
      _ = (∫⁻ s in Ioi t, k s) * hardy g t := lintegral_mul_const _ hk
      _ ≤ _ := mul_le_mul_left (lintegral_mono_set (fun s hs => ht.trans hs)) _
  have hlocal := local_bounds Ψ k g B D hk hΨ hm hg hka hga hB hgrowth hD hu
  have hmod (y : ℝ → ℝ≥0∞) (hy : ∀ t > 0, y t ≤ K * hardy g t)
      (hy' : ∀ t > 0, y t ≤ D * (K + B)) :
      modular Φ (fun t => C⁻¹ * y t) ≤ 1 := by
    refine (setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)).trans H
    have hδ' : C⁻¹ * y t ≤ δ := by
      by_cases hd : δ = ⊤
      · simp [hd]
      · apply (ENNReal.inv_mul_le_iff hC hCt).2
        have hmc : M * δ⁻¹ ≤ C := by dsimp [C]; exact le_add_self
        have hh := mul_le_mul_left hmc δ
        rw [mul_assoc, ENNReal.inv_mul_cancel hδ hd, mul_one] at hh
        exact (by simpa [M, hd] using hy' t ht : y t ≤ M).trans (by simpa [mul_comm] using hh)
    apply (hcompare _ hδ').trans
    apply hΨ
    have hc' : b * K * P ≤ C := by dsimp [C]; exact le_add_self.trans le_self_add
    have hx : b * (C⁻¹ * y t) ≤ C⁻¹ * (b * K * hardy g t) := by
      rw [mul_left_comm b, mul_assoc b K]
      exact mul_le_mul_right (mul_le_mul_right (hy t ht) b) _
    refine hx.trans ?_
    apply (ENNReal.inv_mul_le_iff hC hCt).2
    calc
      b * K * hardy g t = (b * K * P) * (P⁻¹ * hardy g t) := by
        rw [mul_assoc (b * K), ENNReal.mul_inv_cancel_left hP hPt]
      _ ≤ _ := mul_le_mul_left hc' _
  exact ⟨hmod _ (fun t ht => (hglobal t ht).1) (fun t ht => (hlocal t ht).1),
    hmod _ (fun t ht => (hglobal t ht).2.1) (fun t ht => (hlocal t ht).2.1),
    hmod _ (fun t ht => (hglobal t ht).2.2) (fun t ht => (hlocal t ht).2.2)⟩

end OMA.P_mo_374296

theorem OMA.solution : type_of% @OMA.S_mo_374296.main :=
  ⟨OMA.P_mo_374296.integrable, OMA.P_mo_374296.envelope⟩
