import OMAStatements.S_finance_default_contagion_initial_jumps
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FC

/-! ### Part A: Gaussian averages -/

/-- Bounded measurable functions are integrable for a finite measure. -/
lemma integrable_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun x => by simpa using hK x)

/-- The error made by averaging the kink `max w 0`. -/
noncomputable def psi (v : ℝ≥0) (w : ℝ) : ℝ :=
  ∫ z, max (w - z) 0 ∂(gaussianReal 0 v) - max w 0

lemma integrable_id' (v : ℝ≥0) : Integrable (fun z : ℝ => z) (gaussianReal 0 v) := by
  exact (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable (by simp)

lemma integrable_kink (v : ℝ≥0) (w : ℝ) :
    Integrable (fun z : ℝ => max (w - z) 0) (gaussianReal 0 v) := by
  have h : Integrable (fun z : ℝ => w - z) (gaussianReal 0 v) :=
    (integrable_const w).sub (integrable_id' v)
  exact h.pos_part

lemma integral_kink (v : ℝ≥0) (w : ℝ) :
    ∫ z, max (w - z) 0 ∂(gaussianReal 0 v) = psi v w + max w 0 := by
  simp [psi]

lemma integral_lin (v : ℝ≥0) (w : ℝ) : ∫ z, (w - z) ∂(gaussianReal 0 v) = w := by
  rw [integral_sub (integrable_const w) (integrable_id' v), integral_id_gaussianReal]
  simp

lemma psi_nonneg (v : ℝ≥0) (w : ℝ) : 0 ≤ psi v w := by
  have h1 : w ≤ ∫ z, max (w - z) 0 ∂(gaussianReal 0 v) := by
    conv_lhs => rw [← integral_lin v w]
    exact integral_mono ((integrable_const w).sub (integrable_id' v)) (integrable_kink v w)
      fun z => le_max_left _ _
  have h2 : 0 ≤ ∫ z, max (w - z) 0 ∂(gaussianReal 0 v) :=
    integral_nonneg fun z => le_max_right _ _
  unfold psi
  have := max_le h1 h2
  linarith

lemma pos_part_le_exp {s : ℝ} (hs : 0 < s) (x : ℝ) : max x 0 ≤ s * Real.exp (2 / s * x) := by
  have h1 := Real.add_one_le_exp (2 / s * x)
  have h2 := Real.exp_pos (2 / s * x)
  have h3 : s * (2 / s * x) = 2 * x := by field_simp
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h]
    nlinarith

lemma integral_exp_gauss {v : ℝ≥0} (hv : 0 < v) (e : ℝ) (he : e ^ 2 = 1) :
    ∫ z, Real.exp (2 * e / √v * z) ∂(gaussianReal 0 v) = Real.exp 2 := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (2 * e / √v)
  rw [mgf] at h
  rw [h]
  congr 1
  have h1 : (√(v : ℝ)) ^ 2 = v := Real.sq_sqrt v.2
  have h2 : (0 : ℝ) < v := hv
  rw [div_pow, h1, mul_pow, he]
  field_simp
  ring

lemma psi_le {v : ℝ≥0} (hv : 0 < v) (w : ℝ) :
    psi v w ≤ √v * Real.exp 2 * Real.exp (-(2 / √v * |w|)) := by
  have hs : (0 : ℝ) < √v := Real.sqrt_pos.2 hv
  rcases le_total 0 w with h | h
  · have h1 : psi v w = ∫ z, max (z - w) 0 ∂(gaussianReal 0 v) := by
      have : ∀ z : ℝ, max (w - z) 0 = max (z - w) 0 + (w - z) := by
        intro z
        rcases le_total z w with h' | h'
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      have hi : Integrable (fun z : ℝ => max (z - w) 0) (gaussianReal 0 v) :=
        ((integrable_id' v).sub (integrable_const w)).pos_part
      have hj : Integrable (fun z : ℝ => w - z) (gaussianReal 0 v) :=
        (integrable_const w).sub (integrable_id' v)
      unfold psi
      simp_rw [this]
      rw [integral_add hi hj, integral_lin,
        max_eq_left h]
      ring
    rw [h1, abs_of_nonneg h]
    have hi : Integrable (fun z : ℝ => √v * Real.exp (-(2 / √v * w)) *
        Real.exp (2 * 1 / √v * z)) (gaussianReal 0 v) :=
      (integrable_exp_mul_gaussianReal _).const_mul _
    calc ∫ z, max (z - w) 0 ∂(gaussianReal 0 v)
        ≤ ∫ z, √v * Real.exp (-(2 / √v * w)) * Real.exp (2 * 1 / √v * z) ∂(gaussianReal 0 v) := by
          refine integral_mono (((integrable_id' v).sub (integrable_const w)).pos_part) hi ?_
          intro z
          refine (pos_part_le_exp hs (z - w)).trans (le_of_eq ?_)
          simp only
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ = _ := by
          rw [integral_const_mul, integral_exp_gauss hv 1 (by norm_num)]; ring
  · have h1 : psi v w = ∫ z, max (w - z) 0 ∂(gaussianReal 0 v) := by
      unfold psi; rw [max_eq_right h]; ring
    rw [h1, abs_of_nonpos h]
    have hi : Integrable (fun z : ℝ => √v * Real.exp (2 / √v * w) *
        Real.exp (2 * (-1) / √v * z)) (gaussianReal 0 v) :=
      (integrable_exp_mul_gaussianReal _).const_mul _
    calc ∫ z, max (w - z) 0 ∂(gaussianReal 0 v)
        ≤ ∫ z, √v * Real.exp (2 / √v * w) * Real.exp (2 * (-1) / √v * z) ∂(gaussianReal 0 v) := by
          refine integral_mono (integrable_kink v w) hi ?_
          intro z
          refine (pos_part_le_exp hs (w - z)).trans (le_of_eq ?_)
          simp only
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ = _ := by
          rw [integral_const_mul, integral_exp_gauss hv (-1) (by norm_num)]
          rw [show -(2 / √(v : ℝ) * -w) = 2 / √v * w by ring]; ring

/-- The comparison function between a lagging profile `HL` and an advanced one `HA`. -/
noncomputable def cmp (a : ℝ) (HA HL : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ a then max (y - HL y) 0 else max (HA y - HL y) 0

lemma cmp_nonneg (a : ℝ) (HA HL : ℝ → ℝ) (y : ℝ) : 0 ≤ cmp a HA HL y := by
  unfold cmp; split_ifs <;> exact le_max_right _ _

lemma cmp_measurable (a : ℝ) {HA HL : ℝ → ℝ} (hA : Measurable HA) (hL : Measurable HL) :
    Measurable (cmp a HA HL) := by
  unfold cmp
  exact Measurable.ite measurableSet_Iic ((measurable_id.sub hL).max measurable_const)
    ((hA.sub hL).max measurable_const)

lemma cmp_le {a m : ℝ} {HA HL : ℝ → ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hL : ∀ y, 0 ≤ HL y)
    (hA : ∀ y, HA y ≤ m) (y : ℝ) : cmp a HA HL y ≤ a + m := by
  unfold cmp
  have := hL y; have := hA y
  split_ifs with h
  · exact max_le (by linarith) (by linarith)
  · exact max_le (by linarith) (by linarith)

/-- Data of a profile: `H = l` up to the front `l`, monotone, bounded by `m`. -/
structure Prof (m l : ℝ) (H : ℝ → ℝ) : Prop where
  mono : Monotone H
  front : ∀ y ≤ l, H y = l
  ge : ∀ y, l ≤ H y
  le : ∀ y, H y ≤ m
  l0 : 0 ≤ l

lemma Prof.meas {m l : ℝ} {H : ℝ → ℝ} (h : Prof m l H) : Measurable H := h.mono.measurable

lemma Prof.abs {m l : ℝ} {H : ℝ → ℝ} (h : Prof m l H) (y : ℝ) : |H y| ≤ m := by
  rw [abs_of_nonneg (h.l0.trans (h.ge y))]; exact h.le y

/-- Gaussian average. -/
noncomputable def av (v : ℝ≥0) (H : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z, H (y - z) ∂(gaussianReal 0 v)

lemma Prof.int {m l : ℝ} {H : ℝ → ℝ} (h : Prof m l H) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun z => H (y - z)) (gaussianReal 0 v) :=
  integrable_bdd (h.meas.comp (measurable_const.sub measurable_id)) m fun _ => h.abs _

lemma cmp_int {m l a : ℝ} {HA HL : ℝ → ℝ} (hA : Prof m a HA) (hL : Prof m l HL) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun z => cmp a HA HL (y - z)) (gaussianReal 0 v) := by
  refine integrable_bdd ((cmp_measurable a hA.meas hL.meas).comp
    (measurable_const.sub measurable_id)) (a + m) fun z => ?_
  rw [abs_of_nonneg (cmp_nonneg _ _ _ _)]
  exact cmp_le hA.l0 (hA.l0.trans ((hA.ge 0).trans (hA.le 0))) (fun y => hL.l0.trans (hL.ge y)) hA.le _

section step
variable {m l a : ℝ} {HA HL : ℝ → ℝ} (hA : Prof m a HA) (hL : Prof m l HL) (hla : l ≤ a) (v : ℝ≥0)
include hA hL hla

lemma pt1 (x : ℝ) :
    HA x - HL x ≤ cmp a HA HL x + max (x - a) 0 - max (x - l) 0 + (a - l) := by
  unfold cmp
  split_ifs with h
  · rw [hA.front x h, max_eq_right (by linarith : x - a ≤ 0)]
    rcases le_total x l with h' | h'
    · rw [hL.front x h', max_eq_right (by linarith : x - l ≤ 0)]
      have := le_max_right (x - l) 0
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ x - l)]
      have := le_max_left (x - HL x) 0
      linarith
  · push Not at h
    rw [max_eq_left (by linarith : 0 ≤ x - a), max_eq_left (by linarith : 0 ≤ x - l)]
    have := le_max_left (HA x - HL x) 0
    linarith

lemma av_sub_le (y : ℝ) :
    av v HA y - av v HL y ≤ av v (cmp a HA HL) y + psi v (y - a) + max (y - a) 0
      - psi v (y - l) - max (y - l) 0 + (a - l) := by
  have i1 := cmp_int hA hL v y
  have i2 := integrable_kink v (y - a)
  have i3 := integrable_kink v (y - l)
  have e : ∫ z, (cmp a HA HL (y - z) + max (y - a - z) 0 - max (y - l - z) 0 + (a - l))
      ∂(gaussianReal 0 v) = av v (cmp a HA HL) y + psi v (y - a) + max (y - a) 0
      - psi v (y - l) - max (y - l) 0 + (a - l) := by
    have j1 : Integrable (fun z => cmp a HA HL (y - z) + max (y - a - z) 0) (gaussianReal 0 v) :=
      i1.add i2
    have j2 : Integrable (fun z => cmp a HA HL (y - z) + max (y - a - z) 0 - max (y - l - z) 0)
      (gaussianReal 0 v) := j1.sub i3
    rw [integral_add j2 (integrable_const _), integral_sub j1 i3,
      integral_add i1 i2, integral_kink, integral_kink]
    simp [av]; ring
  rw [← e]
  unfold av
  rw [← integral_sub (hA.int v y) (hL.int v y)]
  refine integral_mono ((hA.int v y).sub (hL.int v y)) (((i1.add i2).sub i3).add
    (integrable_const _)) fun z => ?_
  have := pt1 hA hL hla (y - z)
  simp only
  rw [show y - a - z = y - z - a by ring, show y - l - z = y - z - l by ring]
  exact this

lemma R_le (y : ℝ) :
    psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y ≤ av v HL y - l := by
  have i1 := cmp_int hA hL v y
  have i2 := integrable_kink v (y - a)
  have i3 := integrable_kink v (y - l)
  have e : ∫ z, (max (y - l - z) 0 - max (y - a - z) 0 - cmp a HA HL (y - z))
      ∂(gaussianReal 0 v) = psi v (y - l) + max (y - l) 0 - (psi v (y - a) + max (y - a) 0)
      - av v (cmp a HA HL) y := by
    have j1 : Integrable (fun z => max (y - l - z) 0 - max (y - a - z) 0) (gaussianReal 0 v) :=
      i3.sub i2
    rw [integral_sub j1 i1, integral_sub i3 i2, integral_kink, integral_kink]
    simp [av]
  have e2 : ∫ z, (HL (y - z) - l) ∂(gaussianReal 0 v) = av v HL y - l := by
    rw [integral_sub (hL.int v y) (integrable_const _)]; simp [av]
  have h : ∫ z, (max (y - l - z) 0 - max (y - a - z) 0 - cmp a HA HL (y - z)) ∂(gaussianReal 0 v)
      ≤ ∫ z, (HL (y - z) - l) ∂(gaussianReal 0 v) := by
    refine integral_mono ((i3.sub i2).sub i1) ((hL.int v y).sub (integrable_const _)) fun z => ?_
    simp only
    rw [show y - a - z = y - z - a by ring, show y - l - z = y - z - l by ring]
    generalize y - z = x
    unfold cmp
    have hx := hL.ge x
    split_ifs with h
    · rw [max_eq_right (by linarith : x - a ≤ 0)]
      have h1 := le_max_left (x - HL x) 0
      have h2 := le_max_right (x - HL x) 0
      rcases max_cases (x - l) 0 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> linarith
    · push Not at h
      rw [max_eq_left (by linarith : 0 ≤ x - a), max_eq_left (by linarith : 0 ≤ x - l)]
      have h1 := le_max_left (HA x - HL x) 0
      have := hA.ge x
      linarith
  rw [e, e2] at h
  have : max (y - a) 0 ≤ max (y - l) 0 := max_le_max (by linarith) le_rfl
  linarith

/-- The pointwise one-step inequality. -/
lemma step_pt {a' : ℝ} {HA' HL' : ℝ → ℝ} (haa : a ≤ a') (hL' : ∀ y, av v HL y ≤ HL' y)
    (y : ℝ) :
    cmp a' HA' HL' y + psi v (y - l) ≤ av v (cmp a HA HL) y + psi v (y - a)
      + max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
      + (if a' < y then max (HA' y - av v HA y) 0 else 0)
      + (if a < y ∧ y ≤ a' then max (y - av v HA y) 0 else 0) := by
  have h1 := av_sub_le hA hL hla v y
  have h2 := hL' y
  have h3 : a ≤ av v HA y := by
    have : ∫ z, a ∂(gaussianReal 0 v) ≤ av v HA y :=
      integral_mono (integrable_const _) (hA.int v y) fun z => hA.ge _
    simpa using this
  have h4 : l ≤ av v HL y := by
    have : ∫ z, l ∂(gaussianReal 0 v) ≤ av v HL y :=
      integral_mono (integrable_const _) (hL.int v y) fun z => hL.ge _
    simpa using this
  have h5 := le_max_left (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
  have h6 := le_max_right (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
  have h7 : 0 ≤ av v (cmp a HA HL) y := integral_nonneg fun z => cmp_nonneg _ _ _ _
  have h8 := psi_nonneg v (y - a)
  have h9 := psi_nonneg v (y - l)
  unfold cmp at *
  rcases le_or_gt y a' with hy | hy
  · rw [if_pos hy, if_neg (not_lt.2 hy)]
    rcases le_or_gt y a with hya | hya
    · rw [if_neg (by intro h; exact absurd h.1 (not_lt.2 hya))]
      rw [max_eq_right (by linarith : y - a ≤ 0)] at h1
      rcases le_or_gt y l with hyl | hyl
      · rw [max_eq_right (by linarith : y - HL' y ≤ 0)]
        linarith
      · rw [max_eq_left (by linarith : 0 ≤ y - l)] at h1
        have : max (y - HL' y) 0 ≤ (av v (cmp a HA HL) y + psi v (y - a) - psi v (y - l))
            + max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0 := by
          refine max_le ?_ ?_
          · unfold cmp; linarith
          · unfold cmp; linarith
        unfold cmp at this
        linarith
    · rw [if_pos ⟨hya, hy⟩]
      rw [max_eq_left (by linarith : 0 ≤ y - a), max_eq_left (by linarith : 0 ≤ y - l)] at h1
      have h10 := le_max_left (y - av v HA y) 0
      have h11 := le_max_right (y - av v HA y) 0
      have : max (y - HL' y) 0 ≤ (av v (cmp a HA HL) y + psi v (y - a) - psi v (y - l))
          + max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
          + max (y - av v HA y) 0 := by
        refine max_le ?_ ?_
        · unfold cmp; linarith
        · unfold cmp; linarith
      unfold cmp at this
      linarith
  · rw [if_neg (not_le.2 hy), if_pos hy, if_neg (by intro h; exact absurd h.2 (not_le.2 hy))]
    rw [max_eq_left (by linarith : 0 ≤ y - a), max_eq_left (by linarith : 0 ≤ y - l)] at h1
    have h10 := le_max_left (HA' y - av v HA y) 0
    have h11 := le_max_right (HA' y - av v HA y) 0
    have : max (HA' y - HL' y) 0 ≤ (av v (cmp a HA HL) y + psi v (y - a) - psi v (y - l))
        + max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
        + max (HA' y - av v HA y) 0 := by
      refine max_le ?_ ?_
      · unfold cmp; linarith
      · unfold cmp; linarith
    unfold cmp at this
    linarith

end step


/-! ### Part B: the integrated one-step inequality -/

lemma psi_meas (v : ℝ≥0) : Measurable (psi v) := by
  have h : Monotone fun w : ℝ => ∫ z, max (w - z) 0 ∂(gaussianReal 0 v) := fun w w' hw =>
    integral_mono (integrable_kink v w) (integrable_kink v w') fun z =>
      max_le_max (by linarith) le_rfl
  exact h.measurable.sub (measurable_id.max measurable_const)

lemma av_meas (v : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) : Measurable (av v f) := by
  have : StronglyMeasurable (Function.uncurry fun y z : ℝ => f (y - z)) :=
    (hf.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (this.integral_prod_right (ν := gaussianReal 0 v)).measurable

lemma lint_exp_abs {b : ℝ} (hb : 0 < b) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(b * |y|))) ≤ ENNReal.ofReal (2 / b) := by
  have h1 : ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-(b * |y|))) = ENNReal.ofReal (1 / b) := by
    have : ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-(b * |y|)))
        = ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (b * y)) := by
      refine setLIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      rw [abs_of_nonpos hy]; congr 2; ring
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hb 0)
      (ae_of_all _ fun y => (Real.exp_pos _).le), integral_exp_mul_Iic hb]
    simp
  have h2 : ∫⁻ y in (Iic (0 : ℝ))ᶜ, ENNReal.ofReal (Real.exp (-(b * |y|)))
      = ENNReal.ofReal (1 / b) := by
    have : ∫⁻ y in (Iic (0 : ℝ))ᶜ, ENNReal.ofReal (Real.exp (-(b * |y|)))
        = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * y)) := by
      rw [compl_Iic]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [abs_of_pos hy]; congr 2; ring
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
      (ae_of_all _ fun y => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith)]
    simp
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), h1, h2,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- Weighted size of a nonnegative function. -/
noncomputable def I (u : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (Real.exp (-y) * u y)

lemma lint_exp_gauss (v : ℝ≥0) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂(gaussianReal 0 v) = ENNReal.ofReal (Real.exp (v / 2)) := by
  have hi : Integrable (fun z : ℝ => Real.exp (-z)) (gaussianReal 0 v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (Real.exp_pos _).le)]
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (-1)
  rw [mgf] at h
  simp only [neg_mul, one_mul] at h
  rw [h]
  congr 2; ring

lemma I_av (v : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) {K : ℝ}
    (hK : ∀ y, f y ≤ K) : I (av v f) = ENNReal.ofReal (Real.exp (v / 2)) * I f := by
  have hm : ∀ y, Measurable fun z : ℝ => f (y - z) := fun y =>
    hf.comp (measurable_const.sub measurable_id)
  calc I (av v f) = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal (f (y - z))
        ∂(gaussianReal 0 v) := by
        unfold I av
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_integral_eq_lintegral_ofReal
          (integrable_bdd (hm y) K fun z => by rw [abs_of_nonneg (h0 _)]; exact hK _)
          (ae_of_all _ fun z => h0 _), lintegral_const_mul _ (hm y).ennreal_ofReal]
    _ = ∫⁻ z, (∫⁻ y, ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal (f (y - z)))
        ∂(gaussianReal 0 v) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal.mul
          (hf.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    _ = ∫⁻ z, ENNReal.ofReal (Real.exp (-z)) * I f ∂(gaussianReal 0 v) := by
        refine lintegral_congr fun z => ?_
        have hF : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * f x) :=
          ((Real.measurable_exp.comp measurable_neg).mul hf).ennreal_ofReal
        unfold I
        rw [← lintegral_const_mul _ hF,
          ← lintegral_sub_right_eq_self
            (fun x => ENNReal.ofReal (Real.exp (-z)) * ENNReal.ofReal (Real.exp (-x) * f x)) z]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← mul_assoc, ← Real.exp_add]
        congr 3; ring
    _ = _ := by
        rw [lintegral_mul_const _ (by fun_prop :
          Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-z))), lint_exp_gauss]

lemma I_psi (v : ℝ≥0) (c : ℝ) :
    I (fun y => psi v (y - c)) = ENNReal.ofReal (Real.exp (-c)) * I (psi v) := by
  have hF : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * psi v x) :=
    ((Real.measurable_exp.comp measurable_neg).mul (psi_meas v)).ennreal_ofReal
  unfold I
  rw [← lintegral_const_mul _ hF, ← lintegral_sub_right_eq_self
    (fun x => ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp (-x) * psi v x)) c]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  congr 3; ring

lemma I_psi_ne_top {v : ℝ≥0} (hv : 0 < v) (hs : √(v : ℝ) ≤ 1 / 2) : I (psi v) ≠ ⊤ := by
  have hs0 : (0 : ℝ) < √v := Real.sqrt_pos.2 hv
  have h2 : (2 : ℝ) ≤ 2 / √v := by rw [le_div_iff₀ hs0]; linarith
  have : I (psi v) ≤ ∫⁻ y : ℝ, ENNReal.ofReal (√v * Real.exp 2) *
      ENNReal.ofReal (Real.exp (-(1 * |y|))) := by
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-y) * psi v y
        ≤ Real.exp (-y) * (√v * Real.exp 2 * Real.exp (-(2 / √v * |y|))) :=
          mul_le_mul_of_nonneg_left (psi_le hv y) (Real.exp_pos _).le
      _ = √v * Real.exp 2 * Real.exp (-y + -(2 / √v * |y|)) := by rw [Real.exp_add]; ring
      _ ≤ √v * Real.exp 2 * Real.exp (-(1 * |y|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have := neg_abs_le y
          nlinarith [abs_nonneg y]
  refine ne_top_of_le_ne_top ?_ this
  rw [lintegral_const_mul _ (by fun_prop)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lint_exp_abs one_pos))

section step2
variable {m l a : ℝ} {HA HL : ℝ → ℝ} (hA : Prof m a HA) (hL : Prof m l HL) (hla : l ≤ a)
  {v : ℝ≥0} (hv : 0 < v) (hs : √(v : ℝ) ≤ 1 / 2)
include hA hL hla hv hs

omit hA hL hla hv hs in
lemma av_mono {H : ℝ → ℝ} {m l : ℝ} (hH : Prof m l H) (v : ℝ≥0) : Monotone (av v H) :=
  fun y y' hy => integral_mono (hH.int v y) (hH.int v y') fun z => hH.mono (by linarith)

/-- The front-layer error. -/
lemma I_R {K : ℝ} (hK : 0 < K) :
    I (fun y => max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0) ≤
      ENNReal.ofReal (2 * (K * √v) * Real.exp (K * √v) * (av v HL (l + K * √v) - l)
        + 4 * v * Real.exp 2 * Real.exp (-K)) := by
  have hs0 : (0 : ℝ) < √v := Real.sqrt_pos.2 hv
  have hvv : √(v : ℝ) * √v = v := Real.mul_self_sqrt v.2
  set h := K * √v with hh
  have hh0 : 0 < h := by positivity
  set ρ := av v HL (l + h) - l with hρ
  have hρ0 : 0 ≤ ρ := by
    have : ∫ z, l ∂(gaussianReal 0 v) ≤ av v HL (l + h) :=
      integral_mono (integrable_const _) (hL.int v _) fun z => hL.ge _
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith
  have key : ∀ y, Real.exp (-y) * max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0 ≤
      (Icc (l - h) (l + h)).indicator (fun _ => Real.exp h * ρ) y +
      √v * Real.exp 2 * Real.exp (-K) * Real.exp (-(1 / (2 * √v) * |y - l|)) := by
    intro y
    have hey := Real.exp_pos (-y)
    by_cases hy : y ∈ Icc (l - h) (l + h)
    · rw [indicator_of_mem hy]
      have h1 : max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0 ≤ ρ := by
        refine max_le ((R_le hA hL hla v y).trans ?_) hρ0
        have := av_mono hL v hy.2
        linarith
      have h2 : Real.exp (-y) ≤ Real.exp h := Real.exp_le_exp.2 (by linarith [hy.1, hL.l0])
      have h3 : Real.exp (-y) * max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
          ≤ Real.exp h * ρ := mul_le_mul h2 h1 (le_max_right _ _) (Real.exp_pos _).le
      have h4 : 0 ≤ √v * Real.exp 2 * Real.exp (-K) * Real.exp (-(1 / (2 * √v) * |y - l|)) := by
        positivity
      linarith
    · rw [indicator_of_notMem hy, zero_add]
      have hw : h ≤ |y - l| := by
        by_contra hc
        push Not at hc
        rw [abs_lt] at hc
        exact hy ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have h1 : max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0 ≤ psi v (y - l) := by
        refine max_le ?_ (psi_nonneg _ _)
        have h7 : 0 ≤ av v (cmp a HA HL) y := integral_nonneg fun z => cmp_nonneg _ _ _ _
        have := psi_nonneg v (y - a)
        linarith
      calc Real.exp (-y) * max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
          ≤ Real.exp (-y) * (√v * Real.exp 2 * Real.exp (-(2 / √v * |y - l|))) :=
            mul_le_mul_of_nonneg_left (h1.trans (psi_le hv _)) hey.le
        _ = √v * Real.exp 2 * Real.exp (-y + -(2 / √v * |y - l|)) := by rw [Real.exp_add]; ring
        _ ≤ √v * Real.exp 2 * Real.exp (-K + -(1 / (2 * √v) * |y - l|)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            have a1 : K ≤ 1 / √v * |y - l| := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hs0]; exact hw
            have a2 : -y ≤ |y - l| := by
              have := neg_abs_le (y - l); linarith [hL.l0]
            have a3 : (1 : ℝ) ≤ 1 / (2 * √v) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have a4 : |y - l| ≤ 1 / (2 * √v) * |y - l| := by
              nlinarith [abs_nonneg (y - l)]
            have a5 : 2 / √v * |y - l| = 1 / √v * |y - l| + 1 / (2 * √v) * |y - l|
                + 1 / (2 * √v) * |y - l| := by field_simp; ring
            linarith
        _ = _ := by rw [Real.exp_add]; ring
  have hm2 : Measurable fun y : ℝ =>
      ENNReal.ofReal (√v * Real.exp 2 * Real.exp (-K) * Real.exp (-(1 / (2 * √v) * |y - l|))) := by
    fun_prop
  calc I (fun y => max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0)
      ≤ ∫⁻ y, ((Icc (l - h) (l + h)).indicator (fun _ => ENNReal.ofReal (Real.exp h * ρ)) y +
        ENNReal.ofReal (√v * Real.exp 2 * Real.exp (-K) *
          Real.exp (-(1 / (2 * √v) * |y - l|)))) := by
        refine lintegral_mono fun y => ?_
        refine (ENNReal.ofReal_le_ofReal (key y)).trans (ENNReal.ofReal_add_le.trans ?_)
        gcongr
        by_cases hy : y ∈ Icc (l - h) (l + h)
        · rw [indicator_of_mem hy, indicator_of_mem hy]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
    _ = ENNReal.ofReal (Real.exp h * ρ) * ENNReal.ofReal (2 * h) +
        ENNReal.ofReal (√v * Real.exp 2 * Real.exp (-K)) *
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(1 / (2 * √v) * |y|))) := by
        rw [lintegral_add_right _ hm2, lintegral_indicator_const measurableSet_Icc,
          Real.volume_Icc]
        congr 2
        · congr 1; ring
        · rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_sub_right_eq_self
            (fun x => ENNReal.ofReal (√v * Real.exp 2 * Real.exp (-K)) *
              ENNReal.ofReal (Real.exp (-(1 / (2 * √v) * |x|)))) l]
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp h * ρ) * ENNReal.ofReal (2 * h) +
        ENNReal.ofReal (√v * Real.exp 2 * Real.exp (-K)) * ENNReal.ofReal (2 / (1 / (2 * √v))) := by
        gcongr
        exact lint_exp_abs (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have : (2 : ℝ) / (1 / (2 * √v)) = 4 * √v := by field_simp; ring
        rw [this]
        linear_combination (4 * Real.exp 2 * Real.exp (-K)) * hvv

/-- The integrated one-step inequality. -/
lemma step_int {a' : ℝ} {HA' HL' : ℝ → ℝ} (haa : a ≤ a') (hL' : ∀ y, av v HL y ≤ HL' y)
    (hAm : Measurable HA') {K : ℝ} (hK : 0 < K) :
    I (cmp a' HA' HL') ≤ ENNReal.ofReal (Real.exp (v / 2)) * I (cmp a HA HL)
      + ENNReal.ofReal (2 * (K * √v) * Real.exp (K * √v) * (av v HL (l + K * √v) - l)
        + 4 * v * Real.exp 2 * Real.exp (-K))
      + I (fun y => if a' < y then max (HA' y - av v HA y) 0 else 0)
      + I (fun y => if a < y ∧ y ≤ a' then max (y - av v HA y) 0 else 0) := by
  have hcm := cmp_measurable a hA.meas hL.meas
  have he : Measurable fun y : ℝ => Real.exp (-y) := by fun_prop
  have mpsi : ∀ c, Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * psi v (y - c)) :=
    fun c => (he.mul ((psi_meas v).comp (measurable_id.sub measurable_const))).ennreal_ofReal
  have mav := av_meas v hcm
  have mR : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) *
      max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0) :=
    (he.mul ((((psi_meas v).comp (measurable_id.sub measurable_const)).sub
      ((psi_meas v).comp (measurable_id.sub measurable_const))).sub mav |>.max
        measurable_const)).ennreal_ofReal
  have mE1 : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) *
      (if a' < y then max (HA' y - av v HA y) 0 else 0)) :=
    (he.mul (Measurable.ite measurableSet_Ioi ((hAm.sub (av_meas v hA.meas)).max measurable_const)
      measurable_const)).ennreal_ofReal
  have main : I (cmp a' HA' HL') + I (fun y => psi v (y - l)) ≤
      I (av v (cmp a HA HL)) + I (fun y => psi v (y - a))
      + I (fun y => max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0)
      + I (fun y => if a' < y then max (HA' y - av v HA y) 0 else 0)
      + I (fun y => if a < y ∧ y ≤ a' then max (y - av v HA y) 0 else 0) := by
    have mpf : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * av v (cmp a HA HL) y) :=
      (he.mul mav).ennreal_ofReal
    simp only [I]
    rw [← lintegral_add_right _ (mpsi l), ← lintegral_add_left mpf,
      ← lintegral_add_right _ mR, ← lintegral_add_right _ mE1]
    have mall : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * av v (cmp a HA HL) y) +
        ENNReal.ofReal (Real.exp (-y) * psi v (y - a)) + ENNReal.ofReal (Real.exp (-y) *
        max (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0) +
        ENNReal.ofReal (Real.exp (-y) * (if a' < y then max (HA' y - av v HA y) 0 else 0)) :=
      (((he.mul mav).ennreal_ofReal.add (mpsi a)).add mR).add mE1
    rw [← lintegral_add_left mall]
    refine lintegral_mono fun y => ?_
    have hey := (Real.exp_pos (-y)).le
    have n1 := cmp_nonneg a' HA' HL' y
    have n2 := psi_nonneg v (y - l)
    have n3 := psi_nonneg v (y - a)
    have n4 : 0 ≤ av v (cmp a HA HL) y := integral_nonneg fun z => cmp_nonneg _ _ _ _
    have n5 := le_max_right (psi v (y - l) - psi v (y - a) - av v (cmp a HA HL) y) 0
    have n6 : 0 ≤ (if a' < y then max (HA' y - av v HA y) 0 else 0) := by
      split_ifs <;> simp
    have n7 : 0 ≤ (if a < y ∧ y ≤ a' then max (y - av v HA y) 0 else 0) := by
      split_ifs <;> simp
    simp only
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (step_pt hA hL hla v haa hL' (HA' := HA') y) hey
    linarith
  rw [I_av v hcm (cmp_nonneg _ _ _) (cmp_le hA.l0 (hA.l0.trans ((hA.ge 0).trans (hA.le 0)))
    (fun y => hL.l0.trans (hL.ge y)) hA.le), I_psi, I_psi] at main
  have hfin : ENNReal.ofReal (Real.exp (-l)) * I (psi v) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (I_psi_ne_top hv hs)
  have hle : ENNReal.ofReal (Real.exp (-a)) * I (psi v) ≤
      ENNReal.ofReal (Real.exp (-l)) * I (psi v) := by
    gcongr
  refine (ENNReal.add_le_add_iff_right hfin).1 (main.trans ?_)
  have hR := I_R hA hL hla hv hs hK
  calc _ ≤ ENNReal.ofReal (Real.exp (v / 2)) * I (cmp a HA HL)
      + ENNReal.ofReal (Real.exp (-l)) * I (psi v)
      + ENNReal.ofReal (2 * (K * √v) * Real.exp (K * √v) * (av v HL (l + K * √v) - l)
        + 4 * v * Real.exp 2 * Real.exp (-K))
      + I (fun y => if a' < y then max (HA' y - av v HA y) 0 else 0)
      + I (fun y => if a < y ∧ y ≤ a' then max (y - av v HA y) 0 else 0) := by gcongr
    _ = _ := by ring

end step2

/-! ### Part C: summing over the time steps -/

/-- Probability that a standard normal variable is at most `-K`. -/
noncomputable def cK (K : ℝ) : ℝ := (gaussianReal 0 1).real (Iic (-K))

lemma cK_pos (K : ℝ) : 0 < cK K := by
  unfold cK
  rw [Measure.real, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  rw [pos_iff_ne_zero]
  intro h
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h
  simp at this

lemma gauss_scale (v : ℝ≥0) (hv : 0 < v) (K : ℝ) :
    (gaussianReal 0 v).real (Iic (-(K * √v))) = cK K := by
  have hs0 : (0 : ℝ) < √v := Real.sqrt_pos.2 hv
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have h2 : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
    rw [mul_one]; ext; simp
  rw [mul_zero, h2] at h
  unfold cK
  rw [← h, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext z
  simp only [mem_preimage, mem_Iic]
  constructor
  · intro h3
    by_contra h4
    push Not at h4
    nlinarith
  · intro h3; nlinarith

lemma layer {m l l' : ℝ} {H H' : ℝ → ℝ} (hH : Prof m l H) (hH' : Prof m l' H') (hll : l ≤ l')
    {v : ℝ≥0} (hv : 0 < v) (hav : ∀ y, av v H y ≤ H' y) (K : ℝ) :
    cK K * (H (l + K * √v) - l) ≤ l' - l := by
  have h1 : av v H l ≤ l' := by
    have := hav l; rwa [hH'.front l hll] at this
  have h2 : ∫ z, (l + (Iic (-(K * √v))).indicator (fun _ => H (l + K * √v) - l) z)
      ∂(gaussianReal 0 v) ≤ av v H l := by
    refine integral_mono ((integrable_const _).add
      ((integrable_const _).indicator measurableSet_Iic)) (hH.int v l) fun z => ?_
    simp only
    by_cases hz : z ∈ Iic (-(K * √(v : ℝ)))
    · rw [indicator_of_mem hz]
      have : H (l + K * √v) ≤ H (l - z) := hH.mono (by have := mem_Iic.1 hz; linarith)
      linarith
    · rw [indicator_of_notMem hz]
      have := hH.ge (l - z); linarith
  rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iic),
    integral_indicator measurableSet_Iic] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, measureReal_restrict_apply_univ,
    gauss_scale v hv K] at h2
  linarith

/-- The error terms coming from the advanced solution. -/
noncomputable def E1 (v : ℝ≥0) (a' : ℝ) (HA HA' : ℝ → ℝ) (y : ℝ) : ℝ :=
  if a' < y then max (HA' y - av v HA y) 0 else 0

noncomputable def E2 (v : ℝ≥0) (a a' : ℝ) (HA : ℝ → ℝ) (y : ℝ) : ℝ :=
  if a < y ∧ y ≤ a' then max (y - av v HA y) 0 else 0

theorem chain {m : ℝ} {v : ℝ≥0} (hv : 0 < v) (hs : √(v : ℝ) ≤ 1 / 2) {l a : ℕ → ℝ}
    {HL HA : ℕ → ℝ → ℝ} (hA : ∀ n, Prof m (a n) (HA n)) (hL : ∀ n, Prof m (l n) (HL n))
    (hla : ∀ n, l n ≤ a n) (ham : Monotone a) (hlm : Monotone l)
    (hLs : ∀ n y, av v (HL n) y ≤ HL (n + 1) y) (N : ℕ) {K : ℝ} (hK : 0 < K) {β ε : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hE1 : ∑ k ∈ Finset.range N, I (E1 v (a (k + 1)) (HA k) (HA (k + 1))) ≤ ENNReal.ofReal ε)
    (hE2 : ∀ k < N, I (E2 v (a k) (a (k + 1)) (HA k)) ≤ ENNReal.ofReal (β * (a (k + 1) - a k)))
    (h0 : I (cmp (a 0) (HA 0) (HL 0)) = 0) :
    I (cmp (a N) (HA N) (HL N)) ≤ ENNReal.ofReal (Real.exp (N * v / 2)) *
      ENNReal.ofReal (2 * (K * √v) * Real.exp (K * √v) * (m + m / cK K)
        + 4 * (N * v) * Real.exp 2 * Real.exp (-K) + ε + β * m) := by
  have hc := cK_pos K
  set ρ : ℕ → ℝ := fun n => av v (HL n) (l n + K * √v) - l n with hρ
  set eR : ℕ → ℝ := fun n => 2 * (K * √v) * Real.exp (K * √v) * ρ n
    + 4 * v * Real.exp 2 * Real.exp (-K) with heR
  set Er : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (eR n) + I (E1 v (a (n + 1)) (HA n) (HA (n + 1)))
    + I (E2 v (a n) (a (n + 1)) (HA n)) with hEr
  have hm0 : 0 ≤ m := (hA 0).l0.trans (((hA 0).ge 0).trans ((hA 0).le 0))
  have hρ0 : ∀ n, 0 ≤ ρ n := by
    intro n
    have : ∫ z, l n ∂(gaussianReal 0 v) ≤ av v (HL n) (l n + K * √v) :=
      integral_mono (integrable_const _) ((hL n).int v _) fun z => (hL n).ge _
    simp only [integral_const, probReal_univ, one_smul] at this
    simp only [hρ]; linarith
  have heR0 : ∀ n, 0 ≤ eR n := fun n => by
    have := hρ0 n
    simp only [heR]; positivity
  have hstep : ∀ n, I (cmp (a (n + 1)) (HA (n + 1)) (HL (n + 1))) ≤
      ENNReal.ofReal (Real.exp (v / 2)) * I (cmp (a n) (HA n) (HL n)) + Er n := by
    intro n
    have := step_int (hA n) (hL n) (hla n) hv hs (ham n.le_succ) (hLs n) (hA (n + 1)).meas hK
    have e : ∀ p q r s : ℝ≥0∞, p + q + r + s = p + (q + r + s) := by intros; ring
    exact this.trans (le_of_eq (e _ _ _ _))
  have hind : ∀ n, I (cmp (a n) (HA n) (HL n)) ≤ ENNReal.ofReal (Real.exp (n * v / 2)) *
      ∑ k ∈ Finset.range n, Er k := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      refine (hstep n).trans (add_le_add ?_ ?_)
      · calc _ ≤ ENNReal.ofReal (Real.exp (v / 2)) * (ENNReal.ofReal (Real.exp (n * v / 2)) *
            ∑ k ∈ Finset.range n, Er k) := by gcongr
          _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3; push_cast; ring
      · have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * v / 2)) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
        calc Er n = 1 * Er n := (one_mul _).symm
          _ ≤ _ := by gcongr
  refine (hind N).trans ?_
  gcongr
  -- the total error
  have hsumρ : ∑ k ∈ Finset.range N, ρ k ≤ m + m / cK K := by
    have b1 : ∀ k, ρ k ≤ (l (k + 1) - l k) + (l (k + 2) - l (k + 1)) / cK K := by
      intro k
      have h1 : av v (HL k) (l k + K * √v) ≤ HL (k + 1) (l (k + 1) + K * √v) :=
        (hLs k _).trans ((hL (k + 1)).mono (by have := hlm k.le_succ; linarith))
      have h2 := layer (hL (k + 1)) (hL (k + 2)) (hlm (k + 1).le_succ) hv (hLs (k + 1)) K
      have h3 : HL (k + 1) (l (k + 1) + K * √v) - l (k + 1) ≤ (l (k + 2) - l (k + 1)) / cK K := by
        rw [le_div_iff₀ hc]; linarith
      simp only [hρ]; linarith
    calc ∑ k ∈ Finset.range N, ρ k
        ≤ ∑ k ∈ Finset.range N, ((l (k + 1) - l k) + (l (k + 2) - l (k + 1)) / cK K) :=
          Finset.sum_le_sum fun k _ => b1 k
      _ = (l N - l 0) + (l (N + 1) - l 1) / cK K := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.sum_div,
            Finset.sum_range_sub (fun k => l (k + 1))]
      _ ≤ m + m / cK K := by
          have h1 : l N ≤ m := ((hL N).ge 0).trans ((hL N).le 0)
          have h2 : l (N + 1) ≤ m := ((hL (N + 1)).ge 0).trans ((hL (N + 1)).le 0)
          have h3 := (hL 0).l0
          have h4 := (hL 1).l0
          gcongr <;> linarith
  have hsuma : ∑ k ∈ Finset.range N, β * (a (k + 1) - a k) ≤ β * m := by
    rw [← Finset.mul_sum, Finset.sum_range_sub]
    have h1 : a N ≤ m := ((hA N).ge 0).trans ((hA N).le 0)
    have h3 := (hA 0).l0
    gcongr; linarith
  have hsa : ∀ k, 0 ≤ β * (a (k + 1) - a k) := fun k =>
    mul_nonneg hβ (by have := ham k.le_succ; linarith)
  calc ∑ k ∈ Finset.range N, Er k
      = ∑ k ∈ Finset.range N, ENNReal.ofReal (eR k)
        + ∑ k ∈ Finset.range N, I (E1 v (a (k + 1)) (HA k) (HA (k + 1)))
        + ∑ k ∈ Finset.range N, I (E2 v (a k) (a (k + 1)) (HA k)) := by
        simp only [hEr, Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal (2 * (K * √v) * Real.exp (K * √v) * (m + m / cK K)
        + 4 * (N * v) * Real.exp 2 * Real.exp (-K)) + ENNReal.ofReal ε
        + ENNReal.ofReal (β * m) := by
        refine add_le_add (add_le_add ?_ hE1) ?_
        · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => heR0 k]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [heR, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          have : 2 * (K * √v) * Real.exp (K * √v) * ∑ k ∈ Finset.range N, ρ k ≤
              2 * (K * √v) * Real.exp (K * √v) * (m + m / cK K) :=
            mul_le_mul_of_nonneg_left hsumρ (by positivity)
          linarith
        · calc _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (β * (a (k + 1) - a k)) :=
                Finset.sum_le_sum fun k hk => hE2 k (Finset.mem_range.1 hk)
            _ = ENNReal.ofReal (∑ k ∈ Finset.range N, β * (a (k + 1) - a k)) :=
                (ENNReal.ofReal_sum_of_nonneg fun k _ => hsa k).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal hsuma
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) hε, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]

/-! ### Part D: the probabilistic profiles -/

section prob
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A Brownian motion with everywhere regular paths. -/
structure NiceBM (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  meas : ∀ t, Measurable (W t)
  cont : ∀ ω, Continuous (W · ω)
  zero : ∀ ω, W 0 ω = 0
  bm : IsPreBrownianReal W P

/-- The primitive of the datum. -/
structure Pri (m C : ℝ) (G : ℝ → ℝ) : Prop where
  mono : Monotone G
  nonpos : ∀ z ≤ 0, G z = 0
  le : ∀ z, G z ≤ m
  lip : ∀ u v, u ≤ v → G v - G u ≤ C * (v - u)
  C0 : 0 ≤ C

lemma Pri.nonneg {m C : ℝ} {G : ℝ → ℝ} (h : Pri m C G) (z : ℝ) : 0 ≤ G z := by
  rcases le_total z 0 with hz | hz
  · rw [h.nonpos z hz]
  · rw [← h.nonpos 0 le_rfl]; exact h.mono hz

lemma Pri.m0 {m C : ℝ} {G : ℝ → ℝ} (h : Pri m C G) : 0 ≤ m := (h.nonneg 0).trans (h.le 0)

lemma Pri.int {m C : ℝ} {G : ℝ → ℝ} (h : Pri m C G) [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) : Integrable (fun ω => G (X ω)) P :=
  integrable_bdd (h.mono.measurable.comp hX) m fun ω => by
    rw [abs_of_nonneg (h.nonneg _)]; exact h.le _

/-- Nondecreasing right-continuous loss functions. -/
structure Fr (lam : ℝ≥0 → ℝ≥0) : Prop where
  mono : Monotone lam
  rc : ∀ t, ContinuousWithinAt lam (Ici t) t

/-- Rational times up to `t`, together with `t`. -/
noncomputable def gt (t : ℝ≥0) (q : ℚ) : ℝ≥0 := min (Real.toNNReal q) t

lemma gt_le (t : ℝ≥0) (q : ℚ) : gt t q ≤ t := min_le_right _ _

/-- Running supremum `sup_{s ≤ t} (Λ_s - W_s)`. -/
noncomputable def M (W : ℝ≥0 → Ω → ℝ) (lam : ℝ≥0 → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ⨆ q : ℚ, ((lam (gt t q) : ℝ) - W (gt t q) ω)

variable {W : ℝ≥0 → Ω → ℝ} {lam : ℝ≥0 → ℝ≥0}

omit [MeasurableSpace Ω] in
lemma M_le {t : ℝ≥0} {ω : Ω} {c : ℝ} (h : ∀ s ≤ t, (lam s : ℝ) - W s ω ≤ c) : M W lam t ω ≤ c :=
  ciSup_le fun _ => h _ (gt_le t _)

lemma le_M (hW : NiceBM W P) (hl : Fr lam) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    (lam s : ℝ) - W s ω ≤ M W lam t ω := by
  have hb : BddAbove (range fun q : ℚ => (lam (gt t q) : ℝ) - W (gt t q) ω) := by
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddBelow_image
      (hW.cont ω).continuousOn
    refine ⟨lam t - c, ?_⟩
    rintro _ ⟨q, rfl⟩
    have h1 : c ≤ W (gt t q) ω := hc ⟨gt t q, ⟨zero_le, gt_le t q⟩, rfl⟩
    have h2 : (lam (gt t q) : ℝ) ≤ lam t := NNReal.coe_le_coe.2 (hl.mono (gt_le t q))
    simp only; linarith
  rcases hst.eq_or_lt with rfl | hlt
  · obtain ⟨q, hq⟩ := exists_rat_gt (s : ℝ)
    have : gt s q = s := by
      unfold gt
      refine min_eq_right ?_
      rw [Real.le_toNNReal_iff_coe_le (le_trans s.2 hq.le)]; exact hq.le
    have h := le_ciSup hb q
    simp only [this] at h
    exact h
  · by_contra hc
    push Not at hc
    have hcw : ContinuousWithinAt (fun r : ℝ≥0 => (lam r : ℝ) - W r ω) (Ici s) s :=
      (NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hl.rc s)).sub
        (hW.cont ω).continuousWithinAt
    have hev := hcw.eventually (lt_mem_nhds hc)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hlt).1 hev
    obtain ⟨q, -, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn s (min u t)).1 (lt_min hu hlt)
    have hg : gt t q = Real.toNNReal q := min_eq_left (h2.le.trans (min_le_right _ _))
    have h3 : M W lam t ω < (lam (gt t q) : ℝ) - W (gt t q) ω := by
      rw [hg]; exact hsub ⟨h1.le, h2.trans_le (min_le_left _ _)⟩
    exact absurd (le_ciSup hb q) (not_le.2 h3)

lemma M_meas (hW : NiceBM W P) (t : ℝ≥0) : Measurable (M W lam t) :=
  Measurable.iSup fun q => measurable_const.sub (hW.meas _)

lemma M_mono (hW : NiceBM W P) (hl : Fr lam) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    M W lam s ω ≤ M W lam t ω :=
  M_le fun _ hr => le_M hW hl (hr.trans hst) ω

/-- Mass at or below the level `y` at time `t` (defaulted or alive). -/
noncomputable def Hf (P : Measure Ω) (G : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (lam : ℝ≥0 → ℝ≥0) (t : ℝ≥0)
    (y : ℝ) : ℝ := ∫ ω, G (max (M W lam t ω) (y - W t ω)) ∂P

variable [IsProbabilityMeasure P] {m C : ℝ} {G : ℝ → ℝ}

lemma prof (hG : Pri m C G) (hW : NiceBM W P) (hl : Fr lam)
    (hlo : ∀ t, (lam t : ℝ) = ∫ ω, G (M W lam t ω) ∂P) (t : ℝ≥0) :
    Prof m (lam t) (Hf P G W lam t) := by
  have hm := M_meas (lam := lam) hW t
  have hi : ∀ y, Integrable (fun ω => G (max (M W lam t ω) (y - W t ω))) P := fun y =>
    hG.int (hm.max (measurable_const.sub (hW.meas t)))
  refine ⟨fun y y' hy => integral_mono (hi y) (hi y') fun ω => hG.mono
    (max_le_max le_rfl (by linarith)), fun y hy => ?_, fun y => ?_, fun y => ?_, (lam t).2⟩
  · rw [hlo t]
    unfold Hf
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := le_M hW hl (le_refl t) ω
    simp only
    rw [max_eq_left (by linarith)]
  · rw [hlo t]
    exact integral_mono (hG.int hm) (hi y) fun ω => hG.mono (le_max_left _ _)
  · have : Hf P G W lam t y ≤ ∫ _, m ∂P :=
      integral_mono (hi y) (integrable_const _) fun ω => hG.le _
    simpa using this

lemma evolve (hG : Pri m C G) (hW : NiceBM W P) (t v : ℝ≥0) (y : ℝ) :
    av v (Hf P G W lam t) y = ∫ ω, G (max (M W lam t ω) (y - W (t + v) ω)) ∂P := by
  have hind := hW.bm.indepFun_shift t
  have hφ : Measurable fun p : ℝ≥0 → ℝ => p v := measurable_pi_apply v
  have hψ : Measurable fun p : Iic t → ℝ =>
      ((⨆ q : ℚ, ((lam (gt t q) : ℝ) - p ⟨gt t q, gt_le t q⟩)), p ⟨t, le_refl t⟩) := by
    refine Measurable.prodMk (Measurable.iSup fun q => ?_)
      (measurable_pi_apply (⟨t, le_refl t⟩ : Iic t))
    exact measurable_const.sub (measurable_pi_apply (⟨gt t q, gt_le t q⟩ : Iic t))
  have h1 := hind.comp hφ hψ
  have hD : Measurable fun ω => W (t + v) ω - W t ω := (hW.meas _).sub (hW.meas _)
  have hY : Measurable fun ω => (M W lam t ω, W t ω) := (M_meas hW t).prodMk (hW.meas t)
  have h2 : IndepFun (fun ω => W (t + v) ω - W t ω) (fun ω => (M W lam t ω, W t ω)) P := h1
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hY.aemeasurable).1 h2
  have h4 : P.map (fun ω => W (t + v) ω - W t ω) = gaussianReal 0 v := by
    have := (hW.bm.shift t).hasLaw_eval v
    exact this.map_eq
  rw [h4] at h3
  set F : ℝ × (ℝ × ℝ) → ℝ := fun p => G (max p.2.1 (y - p.1 - p.2.2)) with hF
  have hFm : Measurable F := hG.mono.measurable.comp
    ((measurable_snd.fst).max ((measurable_const.sub measurable_fst).sub measurable_snd.snd))
  have hFb : ∀ p, |F p| ≤ m := fun p => by
    rw [abs_of_nonneg (hG.nonneg _)]; exact hG.le _
  have e1 : ∫ ω, G (max (M W lam t ω) (y - W (t + v) ω)) ∂P
      = ∫ p, F p ∂(P.map fun ω => (W (t + v) ω - W t ω, (M W lam t ω, W t ω))) := by
    rw [integral_map (hD.prodMk hY).aemeasurable hFm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hF]
    congr 2; ring
  have : IsProbabilityMeasure (P.map fun ω => (M W lam t ω, W t ω)) :=
    Measure.isProbabilityMeasure_map hY.aemeasurable
  rw [e1, h3, integral_prod _ (integrable_bdd hFm m hFb)]
  unfold av Hf
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hFz : Measurable fun q : ℝ × ℝ => F (z, q) := hFm.comp measurable_prodMk_left
  simp only
  rw [integral_map hY.aemeasurable hFz.aestronglyMeasurable]

lemma evol_le (hG : Pri m C G) (hW : NiceBM W P) (hl : Fr lam) (t v : ℝ≥0) (y : ℝ) :
    av v (Hf P G W lam t) y ≤ Hf P G W lam (t + v) y := by
  rw [evolve hG hW]
  exact integral_mono (hG.int ((M_meas hW t).max (measurable_const.sub (hW.meas _))))
    (hG.int ((M_meas hW _).max (measurable_const.sub (hW.meas _)))) fun ω =>
      hG.mono (max_le_max (M_mono hW hl le_self_add ω) le_rfl)

/-- The consequence of the physical jump rule that is used in the proof. -/
def Phys (P : Measure Ω) (G : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (lam : ℝ≥0 → ℝ≥0) : Prop :=
  ∀ (y : ℝ) (t t' : ℝ≥0), (lam t : ℝ) < y → y ≤ lam t' → ∃ s, t < s ∧ s ≤ t' ∧
    (∀ r < s, (lam r : ℝ) ≤ y) ∧ ∀ X : Ω → ℝ, Measurable X →
      (∀ ω, ∀ r < s, (lam r : ℝ) - W r ω ≤ X ω) → y ≤ ∫ ω, G (max (X ω) (y - W s ω)) ∂P

/-- On `S` the path moves by at most `η` within time `v` before time `T`. -/
def Mod (W : ℝ≥0 → Ω → ℝ) (T v : ℝ≥0) (η : ℝ) (S : Set Ω) : Prop :=
  ∀ ω ∈ S, ∀ s ≤ T, ∀ r ≤ T, s ≤ r → r ≤ s + v → |W s ω - W r ω| ≤ η

lemma E2_le (hG : Pri m C G) (hW : NiceBM W P) (hl : Fr lam) (hph : Phys P G W lam)
    {T v : ℝ≥0} {η : ℝ} (hη : 0 ≤ η) {S : Set Ω} (hS : MeasurableSet S) (hmod : Mod W T v η S)
    {t : ℝ≥0} (ht : t + v ≤ T) {y : ℝ} (h1 : (lam t : ℝ) < y) (h2 : y ≤ lam (t + v)) :
    y - av v (Hf P G W lam t) y ≤ C * η + m * P.real Sᶜ := by
  classical
  obtain ⟨s, hts, hst, hr, hX⟩ := hph y t (t + v) h1 h2
  set Z : Ω → ℝ := fun ω => max (M W lam t ω) (y - W (t + v) ω) with hZ
  have hZm : Measurable Z := (M_meas hW t).max (measurable_const.sub (hW.meas _))
  set X : Ω → ℝ := fun ω => if ω ∈ S then Z ω + η else M W lam (t + v) ω with hXdef
  have hXm : Measurable X := Measurable.ite hS (hZm.add_const _) (M_meas hW _)
  have hXle : ∀ ω, ∀ r < s, (lam r : ℝ) - W r ω ≤ X ω := by
    intro ω r hrs
    simp only [hXdef]
    split_ifs with hω
    · rcases le_total r t with hrt | hrt
      · have a1 := le_M hW hl hrt ω
        have a2 := le_max_left (M W lam t ω) (y - W (t + v) ω)
        simp only [hZ]; linarith
      · have a1 := hr r hrs
        have a2 := le_max_right (M W lam t ω) (y - W (t + v) ω)
        have a3 := (abs_le.1 (hmod ω hω r ((hrs.le.trans hst).trans ht) (t + v) ht
          (hrs.le.trans hst) (by gcongr))).1
        simp only [hZ]; linarith
    · exact le_M hW hl (hrs.le.trans hst) ω
  have hy := hX X hXm hXle
  rw [evolve hG hW]
  have hb : ∀ ω, G (max (X ω) (y - W s ω)) ≤ G (Z ω) + C * η + Sᶜ.indicator (fun _ => m) ω := by
    intro ω
    have hCη : 0 ≤ C * η := mul_nonneg hG.C0 hη
    by_cases hω : ω ∈ S
    · rw [indicator_of_notMem (by simpa using hω)]
      have a3 := (abs_le.1 (hmod ω hω s (hst.trans ht) (t + v) ht hst (by gcongr))).1
      have a2 := le_max_right (M W lam t ω) (y - W (t + v) ω)
      have a4 : max (X ω) (y - W s ω) ≤ Z ω + η := by
        refine max_le ?_ ?_
        · simp only [hXdef, if_pos hω]; exact le_rfl
        · simp only [hZ]; linarith
      have a5 := hG.mono a4
      have a6 := hG.lip (Z ω) (Z ω + η) (by linarith)
      have a7 : C * (Z ω + η - Z ω) = C * η := by ring
      linarith
    · rw [indicator_of_mem (by simpa using hω)]
      have := hG.le (max (X ω) (y - W s ω))
      have := hG.nonneg (Z ω)
      linarith
  have i1 : Integrable (fun ω => G (Z ω)) P := hG.int hZm
  have i2 : Integrable (fun ω => G (Z ω) + C * η) P := i1.add (integrable_const _)
  have i3 : Integrable (Sᶜ.indicator fun _ => m) P := (integrable_const m).indicator hS.compl
  have h5 : ∫ ω, G (max (X ω) (y - W s ω)) ∂P ≤ ∫ ω, (G (Z ω) + C * η
      + Sᶜ.indicator (fun _ => m) ω) ∂P :=
    integral_mono (hG.int (hXm.max (measurable_const.sub (hW.meas _)))) (i2.add i3) hb
  rw [integral_add i2 i3, integral_add i1 (integrable_const _), integral_indicator hS.compl] at h5
  simp only [integral_const, probReal_univ, smul_eq_mul, measureReal_restrict_apply_univ,
    one_mul] at h5
  linarith

lemma E1_le (hG : Pri m C G) (hW : NiceBM W P) (hl : Fr lam)
    (hlo : ∀ t, (lam t : ℝ) = ∫ ω, G (M W lam t ω) ∂P)
    {T v : ℝ≥0} {η : ℝ} {S : Set Ω} (hS : MeasurableSet S) (hmod : Mod W T v η S)
    {t : ℝ≥0} (ht : t + v ≤ T) {y : ℝ} :
    Hf P G W lam (t + v) y - av v (Hf P G W lam t) y ≤
      (if y ≤ lam (t + v) + η then (lam (t + v) : ℝ) - lam t else 0) +
      ∫ ω in Sᶜ, (G (M W lam (t + v) ω) - G (M W lam t ω)) ∂P := by
  rw [evolve hG hW]
  have im : ∀ r, Integrable (fun ω => G (M W lam r ω)) P := fun r => hG.int (M_meas hW r)
  have i1 : Integrable (fun ω => G (M W lam (t + v) ω) - G (M W lam t ω)) P := (im _).sub (im _)
  have ia : ∀ r, Integrable (fun ω => G (max (M W lam r ω) (y - W (t + v) ω))) P := fun r =>
    hG.int ((M_meas hW _).max (measurable_const.sub (hW.meas _)))
  have hMM := fun ω => M_mono hW hl (le_self_add : t ≤ t + v) ω
  have hd0 : ∀ ω, 0 ≤ G (M W lam (t + v) ω) - G (M W lam t ω) := fun ω =>
    sub_nonneg.2 (hG.mono (hMM ω))
  have gen : ∀ ω, G (max (M W lam (t + v) ω) (y - W (t + v) ω)) -
      G (max (M W lam t ω) (y - W (t + v) ω)) ≤ G (M W lam (t + v) ω) - G (M W lam t ω) := by
    intro ω
    have h3 := hMM ω
    rcases le_total (M W lam (t + v) ω) (y - W (t + v) ω) with h | h
    · rw [max_eq_right h, max_eq_right (h3.trans h)]
      have := hd0 ω; linarith
    · rw [max_eq_left h]
      have := hG.mono (le_max_left (M W lam t ω) (y - W (t + v) ω))
      linarith
  unfold Hf
  rw [← integral_sub (ia _) (ia _)]
  split_ifs with hy
  · have h5 : ∫ ω, (G (max (M W lam (t + v) ω) (y - W (t + v) ω)) -
        G (max (M W lam t ω) (y - W (t + v) ω))) ∂P ≤
        ∫ ω, (G (M W lam (t + v) ω) - G (M W lam t ω)) ∂P :=
      integral_mono ((ia _).sub (ia _)) i1 gen
    rw [integral_sub (im _) (im _), ← hlo, ← hlo] at h5
    have h6 : 0 ≤ ∫ ω in Sᶜ, (G (M W lam (t + v) ω) - G (M W lam t ω)) ∂P :=
      integral_nonneg hd0
    linarith
  · push Not at hy
    rw [zero_add, ← integral_indicator hS.compl]
    refine integral_mono ((ia _).sub (ia _)) (i1.indicator hS.compl) fun ω => ?_
    by_cases hω : ω ∈ S
    · rw [indicator_of_notMem (by simpa using hω)]
      have h7 : max (M W lam (t + v) ω) (y - W (t + v) ω) ≤
          max (M W lam t ω) (y - W (t + v) ω) := by
        refine max_le (M_le fun s hs => ?_) (le_max_right _ _)
        rcases le_total s t with hst | hst
        · exact (le_M hW hl hst ω).trans (le_max_left _ _)
        · refine le_trans ?_ (le_max_right _ _)
          have a1 : (lam s : ℝ) ≤ lam (t + v) := NNReal.coe_le_coe.2 (hl.mono hs)
          have a3 := (abs_le.1 (hmod ω hω s (hs.trans ht) (t + v) ht hs (by gcongr))).1
          linarith
      have := hG.mono h7
      simp only; linarith
    · rw [indicator_of_mem (by simpa using hω)]
      exact gen ω

end prob

/-! ### Part E: passing to the limit and comparing the two solutions -/

section limit
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {m C : ℝ} {G : ℝ → ℝ}

/-- Paths are uniformly continuous outside a small measurable set. -/
lemma exists_mod (hW : NiceBM W P) (T : ℝ≥0) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ v₀ : ℝ≥0, 0 < v₀ ∧ ∀ v ≤ v₀, ∃ S : Set Ω, MeasurableSet S ∧ Mod W T v η S ∧
      P.real Sᶜ ≤ ε := by
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  set S : ℕ → Set Ω := fun n => {ω | ∀ i j : ℕ, (d i < T + 1 ∧ d j < T + 1 ∧
    dist (d i) (d j) < 2 / ((n : ℝ) + 1)) → |W (d i) ω - W (d j) ω| ≤ η} with hS
  have hSm : ∀ n, MeasurableSet (S n) := by
    intro n
    simp only [hS, ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => ?_
    exact measurableSet_le (((hW.meas _).sub (hW.meas _)).abs) measurable_const
  have hmono : Monotone S := by
    intro n n' hn ω hω i j hij
    refine hω i j ⟨hij.1, hij.2.1, hij.2.2.trans_le ?_⟩
    have : (n : ℝ) ≤ n' := Nat.cast_le.2 hn
    gcongr
  have hU : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun ω => ?_
    have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1)).uniformContinuousOn_of_continuous
      (hW.cont ω).continuousOn
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
    refine mem_iUnion.2 ⟨n, fun i j hij => ?_⟩
    have h1 := h (d i) ⟨zero_le, hij.1.le⟩ (d j) ⟨zero_le, hij.2.1.le⟩ (hij.2.2.trans (by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hn
      nlinarith))
    rw [Real.dist_eq] at h1
    exact h1.le
  have hlim : Tendsto (fun n => P (S n)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hU, measure_univ] at this
    exact this
  have hlim2 : Tendsto (fun n => P.real (S n)) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
    rw [ENNReal.toReal_one] at this
    exact this
  obtain ⟨n, hn⟩ := (hlim2.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))).exists
  refine ⟨1 / ((n : ℝ≥0) + 1), by positivity, fun v hv => ⟨S n, hSm n, ?_, ?_⟩⟩
  · intro ω hω s hs r hr hsr hrs
    have hv' : (v : ℝ) ≤ 1 / ((n : ℝ) + 1) := by exact_mod_cast hv
    have hopen : IsOpen {p : ℝ≥0 × ℝ≥0 | p.1 < T + 1 ∧ p.2 < T + 1 ∧
        dist p.1 p.2 < 2 / ((n : ℝ) + 1)} :=
      (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const))
    have hdense : DenseRange (Prod.map d d) :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).prodMap
        (TopologicalSpace.denseRange_denseSeq ℝ≥0)
    have hclosed : IsClosed {p : ℝ≥0 × ℝ≥0 | |W p.1 ω - W p.2 ω| ≤ η} :=
      isClosed_le (((hW.cont ω).comp continuous_fst).sub
        ((hW.cont ω).comp continuous_snd)).abs continuous_const
    have hsub := hdense.open_subset_closure_inter hopen
    have hmem : (s, r) ∈ {p : ℝ≥0 × ℝ≥0 | p.1 < T + 1 ∧ p.2 < T + 1 ∧
        dist p.1 p.2 < 2 / ((n : ℝ) + 1)} := by
      refine ⟨hs.trans_lt (lt_add_one T), hr.trans_lt (lt_add_one T), ?_⟩
      simp only
      have h1 : (s : ℝ) ≤ r := hsr
      have h2 : (r : ℝ) ≤ s + v := by exact_mod_cast hrs
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h4 : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
      linarith
    refine (closure_minimal ?_ hclosed) (hsub hmem)
    rintro _ ⟨hp, ⟨⟨i, j⟩, rfl⟩⟩
    exact hω i j hp
  · rw [probReal_compl_eq_one_sub (hSm n)]; linarith

lemma I_E2 {v : ℝ≥0} {a a' β : ℝ} {H : ℝ → ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (h : ∀ y, a < y → y ≤ a' → y - av v H y ≤ β) :
    I (E2 v a a' H) ≤ ENNReal.ofReal (β * (a' - a)) := by
  calc I (E2 v a a' H) ≤ ∫⁻ y, (Ioc a a').indicator (fun _ => ENNReal.ofReal β) y := by
        refine lintegral_mono fun y => ?_
        unfold E2
        by_cases hy : y ∈ Ioc a a'
        · rw [indicator_of_mem hy, if_pos (⟨hy.1, hy.2⟩ : a < y ∧ y ≤ a')]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy.1])
          have h2 := max_le (h y hy.1 hy.2) hβ
          calc _ ≤ 1 * β := mul_le_mul h1 h2 (le_max_right _ _) zero_le_one
            _ = β := one_mul _
        · rw [indicator_of_notMem hy, if_neg (fun h' : a < y ∧ y ≤ a' => hy ⟨h'.1, h'.2⟩)]; simp
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
          ENNReal.ofReal_mul hβ]

lemma I_E1 {v : ℝ≥0} {a' η D B : ℝ} {H H' : ℝ → ℝ} (ha : 0 ≤ a') (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (h : ∀ y, H' y - av v H y ≤ (if y ≤ a' + η then D else 0) + B) :
    I (E1 v a' H H') ≤ ENNReal.ofReal (η * D + B) := by
  have hexp : ∫⁻ y in Ioi a', ENNReal.ofReal (Real.exp (-1 * y)) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by norm_num) a')
      (ae_of_all _ fun y => (Real.exp_pos _).le), integral_exp_mul_Ioi (by norm_num)]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (-1 * a') ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simpa using this
  calc I (E1 v a' H H') ≤ ∫⁻ y, ((Ioc a' (a' + η)).indicator (fun _ => ENNReal.ofReal D) y +
        (Ioi a').indicator (fun y => ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-1 * y))) y) := by
        refine lintegral_mono fun y => ?_
        unfold E1
        by_cases hy : a' < y
        · rw [if_pos hy, indicator_of_mem (show y ∈ Ioi a' from hy)]
          have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have h0 := Real.exp_pos (-y)
          have h2 : max (H' y - av v H y) 0 ≤ (if y ≤ a' + η then D else 0) + B :=
            max_le (h y) (by split_ifs <;> positivity)
          have h3 : Real.exp (-y) * max (H' y - av v H y) 0 ≤
              (if y ≤ a' + η then D else 0) + B * Real.exp (-1 * y) := by
            calc _ ≤ Real.exp (-y) * ((if y ≤ a' + η then D else 0) + B) :=
                  mul_le_mul_of_nonneg_left h2 h0.le
              _ = Real.exp (-y) * (if y ≤ a' + η then D else 0) + B * Real.exp (-1 * y) := by
                  rw [neg_one_mul]; ring
              _ ≤ _ := by
                  gcongr
                  refine mul_le_of_le_one_left ?_ h1
                  split_ifs <;> [exact hD; exact le_rfl]
          refine (ENNReal.ofReal_le_ofReal h3).trans (ENNReal.ofReal_add_le.trans ?_)
          rw [ENNReal.ofReal_mul hB]
          gcongr
          by_cases hy2 : y ≤ a' + η
          · rw [if_pos hy2, indicator_of_mem (show y ∈ Ioc a' (a' + η) from ⟨hy, hy2⟩)]
          · rw [if_neg hy2]; simp
        · rw [if_neg hy]; simp
    _ = ENNReal.ofReal D * ENNReal.ofReal η + ENNReal.ofReal B *
        ∫⁻ y in Ioi a', ENNReal.ofReal (Real.exp (-1 * y)) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
          lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
          lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop)]
        congr 3; ring
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal η + ENNReal.ofReal B * 1 := by gcongr
    _ = _ := by
        rw [mul_one, ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_add (by positivity) hB]
        congr 1; ring

variable {lL lA : ℝ≥0 → ℝ≥0}

/-- The bound for a fixed time grid. -/
lemma grid_bound (hG : Pri m C G) (hW : NiceBM W P) (hL : Fr lL) (hA : Fr lA)
    (hloL : ∀ t, (lL t : ℝ) = ∫ ω, G (M W lL t ω) ∂P)
    (hloA : ∀ t, (lA t : ℝ) = ∫ ω, G (M W lA t ω) ∂P)
    (hle : ∀ t, lL t ≤ lA t) (hph : Phys P G W lA) (h0 : lA 0 = 0)
    {v : ℝ≥0} (hv : 0 < v) (hs : √(v : ℝ) ≤ 1 / 2) (N : ℕ) {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η)
    {S : Set Ω} (hS : MeasurableSet S) (hmod : Mod W (N * v) v η S) :
    I (cmp (lA (N * v)) (Hf P G W lA (N * v)) (Hf P G W lL (N * v))) ≤
      ENNReal.ofReal (Real.exp (N * v / 2)) *
      ENNReal.ofReal (2 * (K * √v) * Real.exp (K * √v) * (m + m / cK K)
        + 4 * (N * v) * Real.exp 2 * Real.exp (-K) + (η * m + m * P.real Sᶜ)
        + (C * η + m * P.real Sᶜ) * m) := by
  have hm0 := hG.m0
  have hπ : 0 ≤ P.real Sᶜ := measureReal_nonneg
  have hC := hG.C0
  set τ : ℕ → ℝ≥0 := fun k => k * v with hτ
  have hτs : ∀ k, τ (k + 1) = τ k + v := fun k => by simp only [hτ]; push_cast; ring
  have hτm : Monotone τ := fun i j hij => by
    simp only [hτ]; have : (i : ℝ≥0) ≤ j := Nat.cast_le.2 hij
    gcongr
  have hτN : ∀ k < N, τ k + v ≤ N * v := fun k hk => by rw [← hτs]; exact hτm hk
  have pA : ∀ n, Prof m (lA (τ n)) (Hf P G W lA (τ n)) := fun n => prof hG hW hA hloA _
  have pL : ∀ n, Prof m (lL (τ n)) (Hf P G W lL (τ n)) := fun n => prof hG hW hL hloL _
  have ham : Monotone fun n => (lA (τ n) : ℝ) := fun i j hij =>
    NNReal.coe_le_coe.2 (hA.mono (hτm hij))
  have hlm : Monotone fun n => (lL (τ n) : ℝ) := fun i j hij =>
    NNReal.coe_le_coe.2 (hL.mono (hτm hij))
  refine chain (l := fun n => (lL (τ n) : ℝ)) (a := fun n => (lA (τ n) : ℝ))
    (HL := fun n => Hf P G W lL (τ n)) (HA := fun n => Hf P G W lA (τ n)) hv hs pA pL
    (fun n => NNReal.coe_le_coe.2 (hle _)) ham hlm (fun n y => ?_) N hK (by positivity)
    (by positivity) ?_ (fun k hk => ?_) ?_
  · simp only [hτs]; exact evol_le hG hW hL _ _ _
  · set b : ℕ → ℝ := fun k => ∫ ω in Sᶜ, G (M W lA (τ k) ω) ∂P with hb
    have im : ∀ r, Integrable (fun ω => G (M W lA r ω)) P := fun r => hG.int (M_meas hW r)
    have hbs : ∀ k, ∫ ω in Sᶜ, (G (M W lA (τ (k + 1)) ω) - G (M W lA (τ k) ω)) ∂P
        = b (k + 1) - b k := fun k =>
      integral_sub (im _).integrableOn (im _).integrableOn
    have hb0 : ∀ k, 0 ≤ b (k + 1) - b k := fun k => by
      rw [← hbs]
      exact integral_nonneg fun ω => sub_nonneg.2 (hG.mono (M_mono hW hA (hτm k.le_succ) ω))
    have hd0 : ∀ k, 0 ≤ (lA (τ (k + 1)) : ℝ) - lA (τ k) := fun k =>
      sub_nonneg.2 (ham k.le_succ)
    have hk : ∀ k ∈ Finset.range N, I (E1 v (lA (τ (k + 1))) (Hf P G W lA (τ k))
        (Hf P G W lA (τ (k + 1)))) ≤ ENNReal.ofReal
          (η * ((lA (τ (k + 1)) : ℝ) - lA (τ k)) + (b (k + 1) - b k)) := by
      intro k hk
      refine I_E1 (lA _).2 hη (hd0 k) (hb0 k) fun y => ?_
      rw [← hbs]
      have := E1_le hG hW hA hloA hS hmod (hτN k (Finset.mem_range.1 hk)) (y := y)
      rw [← hτs] at this
      exact this
    refine (Finset.sum_le_sum hk).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => add_nonneg (mul_nonneg hη (hd0 k)) (hb0 k)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun k => (lA (τ k) : ℝ)),
      Finset.sum_range_sub]
    have h1 : (lA (τ N) : ℝ) ≤ m := ((pA N).ge 0).trans ((pA N).le 0)
    have h2 : (0 : ℝ) ≤ lA (τ 0) := (lA _).2
    have h3 : b N ≤ m * P.real Sᶜ := by
      have : b N ≤ ∫ _ in Sᶜ, m ∂P :=
        integral_mono (im _).integrableOn (integrable_const _) fun ω => hG.le _
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at this
      linarith
    have h4 : 0 ≤ b 0 := integral_nonneg fun ω => hG.nonneg _
    have h5 : η * ((lA (τ N) : ℝ) - lA (τ 0)) ≤ η * m := by gcongr; linarith
    linarith
  · refine I_E2 (lA _).2 (by positivity) fun y h1 h2 => ?_
    refine E2_le hG hW hA hph hη hS hmod (hτN k hk) h1 ?_
    rw [← hτs]; exact h2
  · have hL0 : lL 0 = 0 := le_antisymm ((hle 0).trans h0.le) zero_le
    have hτ0 : τ 0 = 0 := by simp [hτ]
    have hM : M W lL 0 = M W lA 0 := by
      funext ω
      have hg : ∀ q, gt 0 q = 0 := fun q => le_antisymm (gt_le 0 q) zero_le
      unfold M; simp [hg, h0, hL0]
    have hz : ∀ y, cmp (lA (τ 0)) (Hf P G W lA (τ 0)) (Hf P G W lL (τ 0)) y = 0 := by
      intro y
      have hHe : Hf P G W lL (τ 0) y = Hf P G W lA (τ 0) y := by
        unfold Hf; rw [hτ0, hM]
      unfold cmp
      split_ifs with hy
      · have h2 := (pL 0).l0.trans ((pL 0).ge y)
        have h3 : y ≤ 0 := by rw [hτ0, h0] at hy; simpa using hy
        exact max_eq_right (by linarith)
      · rw [hHe]; simp
    unfold I; simp [hz]

/-- The weighted distance vanishes at every time. -/
theorem size_zero (hG : Pri m C G) (hW : NiceBM W P) (hL : Fr lL) (hA : Fr lA)
    (hloL : ∀ t, (lL t : ℝ) = ∫ ω, G (M W lL t ω) ∂P)
    (hloA : ∀ t, (lA t : ℝ) = ∫ ω, G (M W lA t ω) ∂P)
    (hle : ∀ t, lL t ≤ lA t) (hph : Phys P G W lA) (h0 : lA 0 = 0) {T : ℝ≥0} (hT : 0 < T) :
    I (cmp (lA T) (Hf P G W lA T) (Hf P G W lL T)) = 0 := by
  have hm0 := hG.m0
  have hC := hG.C0
  have hTr : (0 : ℝ) < T := hT
  have key : ∀ ε : ℝ, 0 < ε → I (cmp (lA T) (Hf P G W lA T) (Hf P G W lL T)) ≤
      ENNReal.ofReal (Real.exp (T / 2)) * ENNReal.ofReal ε := by
    intro ε hε
    -- choose K
    obtain ⟨K, hK, hKε⟩ : ∃ K : ℝ, 0 < K ∧ 4 * T * Real.exp 2 * Real.exp (-K) ≤ ε / 4 := by
      have h1 : Tendsto (fun K : ℝ => 4 * T * Real.exp 2 * Real.exp (-K)) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (4 * (T : ℝ) * Real.exp 2)
      obtain ⟨K, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).and
        (eventually_gt_atTop 0)).exists
      exact ⟨K, h3, h2.le⟩
    set η : ℝ := ε / (4 * (m + C * m + 1)) with hη
    have hη0 : 0 < η := by positivity
    have hηε : η * (m + C * m) ≤ ε / 4 := by
      rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hC hm0]
    set π₀ : ℝ := ε / (4 * (m + m * m + 1)) with hπ
    have hπ0 : 0 < π₀ := by positivity
    have hπε : π₀ * (m + m * m) ≤ ε / 4 := by
      rw [hπ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hm0 hm0]
    obtain ⟨v₀, hv₀, hmod⟩ := exists_mod hW T hη0 hπ0
    have hvt : Tendsto (fun N : ℕ => (T : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hst : Tendsto (fun N : ℕ => √((T : ℝ) / N)) atTop (𝓝 0) := by
      simpa using hvt.sqrt
    have hlayer : Tendsto (fun N : ℕ => 2 * (K * √((T : ℝ) / N)) * Real.exp (K * √((T : ℝ) / N)) *
        (m + m / cK K)) atTop (𝓝 0) := by
      have hc : Continuous fun x : ℝ => 2 * (K * x) * Real.exp (K * x) * (m + m / cK K) := by
        fun_prop
      have h9 : Tendsto (fun x : ℝ => 2 * (K * x) * Real.exp (K * x) * (m + m / cK K))
          (𝓝 0) (𝓝 0) := by
        have := hc.tendsto 0
        simpa using this
      exact h9.comp hst
    obtain ⟨N, ⟨⟨hN1, hN2⟩, hN3⟩, hN4⟩ := (((hst.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))).and (hlayer.eventually (gt_mem_nhds
      (by positivity : (0 : ℝ) < ε / 4)))).and (hvt.eventually (gt_mem_nhds
      (NNReal.coe_pos.2 hv₀)))).and (eventually_gt_atTop 0) |>.exists
    set v : ℝ≥0 := T / N with hv
    have hNr : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN4
    have hvc : (v : ℝ) = (T : ℝ) / N := by simp [hv]
    have hv0 : 0 < v := div_pos hT hNr
    have hNv : (N : ℝ≥0) * v = T := by rw [hv]; field_simp
    have hNvr : (N : ℝ) * (v : ℝ) = T := by exact_mod_cast hNv
    obtain ⟨S, hS, hSm, hSπ⟩ := hmod v (by
      rw [← NNReal.coe_le_coe, hvc]; exact hN3.le)
    rw [← hvc] at hN1 hN2
    have hb := grid_bound hG hW hL hA hloL hloA hle hph h0 hv0 hN1.le N hK hη0.le hS
      (by rw [hNv]; exact hSm)
    rw [hNv, hNvr] at hb
    refine hb.trans ?_
    gcongr
    have hπ' : 0 ≤ P.real Sᶜ := measureReal_nonneg
    have h5 : P.real Sᶜ * (m + m * m) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right hSπ (by positivity)).trans hπε
    have h6 : η * m + m * P.real Sᶜ + (C * η + m * P.real Sᶜ) * m
        = η * (m + C * m) + P.real Sᶜ * (m + m * m) := by ring
    linarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  rw [zero_add]
  by_cases hεt : ε = ⊤
  · rw [hεt]; exact le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  refine (key (ε.toReal * Real.exp (-(T / 2))) (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have : Real.exp ((T : ℝ) / 2) * (ε.toReal * Real.exp (-((T : ℝ) / 2))) = ε.toReal := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  rw [this, ENNReal.ofReal_toReal hεt]

/-- Comparison: a solution below a physical solution coincides with it. -/
theorem front_eq (hG : Pri m C G) (hW : NiceBM W P) (hL : Fr lL) (hA : Fr lA)
    (hloL : ∀ t, (lL t : ℝ) = ∫ ω, G (M W lL t ω) ∂P)
    (hloA : ∀ t, (lA t : ℝ) = ∫ ω, G (M W lA t ω) ∂P)
    (hle : ∀ t, lL t ≤ lA t) (hph : Phys P G W lA) (h0 : lA 0 = 0) : lL = lA := by
  have pL : ∀ t, Prof m (lL t) (Hf P G W lL t) := fun t => prof hG hW hL hloL _
  have pA : ∀ t, Prof m (lA t) (Hf P G W lA t) := fun t => prof hG hW hA hloA _
  have hdip : ∀ t y, y < (lA t : ℝ) → y ≤ Hf P G W lL t y := by
    intro t y hy
    by_contra hc
    push Not at hc
    have ht : 0 < t := by
      rcases eq_or_ne t 0 with rfl | h
      · exfalso
        rw [h0] at hy
        have := (pL 0).l0.trans ((pL 0).ge y)
        simp only [NNReal.coe_zero] at hy
        linarith
      · exact pos_iff_ne_zero.2 h
    have hz := size_zero hG hW hL hA hloL hloA hle hph h0 ht
    unfold I at hz
    have hme : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) *
        cmp (lA t) (Hf P G W lA t) (Hf P G W lL t) y) :=
      ((by fun_prop : Measurable fun y : ℝ => Real.exp (-y)).mul
        (cmp_measurable _ (pA t).meas (pL t).meas)).ennreal_ofReal
    rw [lintegral_eq_zero_iff hme] at hz
    have hsub : Ioo (Hf P G W lL t y) y ⊆ {x | ¬ ENNReal.ofReal (Real.exp (-x) *
        cmp (lA t) (Hf P G W lA t) (Hf P G W lL t) x) = (0 : ℝ → ℝ≥0∞) x} := by
      intro x hx
      simp only [mem_ofPred_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le]
      refine mul_pos (Real.exp_pos _) ?_
      unfold cmp
      rw [if_pos (hx.2.le.trans hy.le)]
      have := (pL t).mono hx.2.le
      exact lt_max_of_lt_left (by linarith [hx.1])
    have hnull := measure_mono_null hsub (ae_iff.1 hz)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  by_contra hne
  obtain ⟨t₀, ht₀⟩ : ∃ t, lL t < lA t := by
    by_contra h
    push Not at h
    exact hne (funext fun t => le_antisymm (hle t) (h t))
  set μ : ℝ := ((lL t₀ : ℝ) + lA t₀) / 2 with hμ
  have ht₀r : (lL t₀ : ℝ) < lA t₀ := ht₀
  set g₀ : ℝ := lA t₀ - μ with hg₀
  have hg0 : 0 < g₀ := by simp only [hg₀, hμ]; linarith
  have hcw : ContinuousWithinAt (fun r : ℝ≥0 => (lL r : ℝ)) (Ici t₀) t₀ :=
    NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hL.rc t₀)
  have hev := hcw.eventually (gt_mem_nhds (by simp only [hμ]; linarith : (lL t₀ : ℝ) < μ))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one t₀)).1 hev
  have hu' : (t₀ : ℝ) < u := hu
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ≥0, 0 < d ∧ t₀ + d < u := by
    obtain ⟨w, hw1, hw2⟩ := exists_between (show t₀ < u from hu)
    exact ⟨w - t₀, tsub_pos_of_lt hw1, by rw [add_tsub_cancel_of_le hw1.le]; exact hw2⟩
  have hdr : (0 : ℝ) < d := hd0
  have hc1 := cK_pos 1
  have hvt : Tendsto (fun N : ℕ => (d : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hst : Tendsto (fun N : ℕ => √((d : ℝ) / N)) atTop (𝓝 0) := by simpa using hvt.sqrt
  obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := ((hst.eventually (gt_mem_nhds hg0)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((m / cK 1) ^ 2 / (d : ℝ))))).and
    (eventually_gt_atTop 0) |>.exists
  set v : ℝ≥0 := d / N with hv
  have hNr : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN3
  have hNr' : (0 : ℝ) < N := Nat.cast_pos.2 hN3
  have hvc : (v : ℝ) = (d : ℝ) / N := by simp [hv]
  have hv0 : 0 < v := div_pos hd0 hNr
  have hNv : (N : ℝ≥0) * v = d := by rw [hv]; field_simp
  rw [← hvc] at hN1
  have hstep : ∀ k ∈ Finset.range N, cK 1 * √(v : ℝ) ≤
      (lL (t₀ + ((k + 1 : ℕ) : ℝ≥0) * v) : ℝ) - lL (t₀ + (k : ℝ≥0) * v) := by
    intro k hk
    have hkN : (k : ℝ≥0) * v ≤ d := by
      rw [← hNv]
      have : (k : ℝ≥0) ≤ N := Nat.cast_le.2 (Finset.mem_range.1 hk).le
      gcongr
    set t := t₀ + (k : ℝ≥0) * v with ht
    have htu : t < u := lt_of_le_of_lt (by simp only [ht]; gcongr) hd
    have h1 : (lL t : ℝ) < μ := hsub ⟨le_self_add, htu⟩
    have h2 : (lA t₀ : ℝ) ≤ lA t := NNReal.coe_le_coe.2 (hA.mono le_self_add)
    have h3 := hdip t (lL t + √(v : ℝ)) (by simp only [hg₀] at hN1; linarith)
    have h4 := layer (pL t) (pL (t + v)) (NNReal.coe_le_coe.2 (hL.mono le_self_add)) hv0
      (evol_le hG hW hL t v) 1
    rw [one_mul] at h4
    have h5 : t₀ + ((k + 1 : ℕ) : ℝ≥0) * v = t + v := by simp only [ht]; push_cast; ring
    rw [h5]
    have h6 : cK 1 * √(v : ℝ) ≤ cK 1 * (Hf P G W lL t (lL t + √(v : ℝ)) - lL t) := by
      gcongr; linarith
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k : ℕ => (lL (t₀ + (k : ℝ≥0) * v) : ℝ)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have h7 : (lL (t₀ + (N : ℝ≥0) * v) : ℝ) ≤ m := ((pL _).ge 0).trans ((pL _).le 0)
  have h8 : (0 : ℝ) ≤ lL (t₀ + ((0 : ℕ) : ℝ≥0) * v) := (lL _).2
  have h9 : (N : ℝ) * √(v : ℝ) ≤ m / cK 1 := by
    rw [le_div_iff₀ hc1]; linarith
  have h10 : ((N : ℝ) * √(v : ℝ)) ^ 2 = N * d := by
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v), hvc]; field_simp
  have h11 : (N : ℝ) * d ≤ (m / cK 1) ^ 2 := by
    rw [← h10]; exact pow_le_pow_left₀ (by positivity) h9 2
  rw [div_lt_iff₀ hdr] at hN2
  linarith

end limit

/-! ### Part F: from the source definitions to the abstract setting -/

section source
open OMA.S_finance_default_contagion_initial_jumps
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A Brownian motion has a version with everywhere regular paths. -/
lemma exists_nice {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ W, NiceBM W P ∧ ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
  classical
  have hpre := hB.toIsPreBrownianReal
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  have hae : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ (∀ n, B (d n) ω = (hpre.aemeasurable (d n)).mk _ ω) ∧
      B 0 ω = 0 := by
    filter_upwards [hB.cont, ae_all_iff.2 fun n => (hpre.aemeasurable (d n)).ae_eq_mk,
      hpre.eval_zero_ae_eq_zero] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set N := toMeasurable P {ω | ¬ (Continuous (B · ω) ∧
    (∀ n, B (d n) ω = (hpre.aemeasurable (d n)).mk _ ω) ∧ B 0 ω = 0)} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hae
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hgood : ∀ ω ∉ N, Continuous (B · ω) ∧
      (∀ n, B (d n) ω = (hpre.aemeasurable (d n)).mk _ ω) ∧ B 0 ω = 0 := by
    intro ω hω
    by_contra hc
    exact hω (subset_toMeasurable P _ hc)
  set W : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else B t ω with hW
  have hWB : ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
    have : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hN0
    filter_upwards [this] with ω hω t
    simp only [hW, if_neg hω]
  refine ⟨W, ⟨fun t => ?_, fun ω => ?_, fun ω => ?_, ?_⟩, hWB⟩
  · have ht : t ∈ closure (range d) := (TopologicalSpace.denseRange_denseSeq ℝ≥0) t
    obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 ht
    choose k hk using hx
    refine measurable_of_tendsto_metrizable (f := fun j ω => if ω ∈ N then (0 : ℝ) else
      (hpre.aemeasurable (d (k j))).mk _ ω) (fun j => Measurable.ite hNm measurable_const
        (hpre.aemeasurable (d (k j))).measurable_mk) ?_
    rw [tendsto_pi_nhds]
    intro ω
    simp only [hW]
    by_cases hω : ω ∈ N
    · simp only [if_pos hω]; exact tendsto_const_nhds
    · simp only [if_neg hω]
      have h1 := (hgood ω hω).1.continuousAt.tendsto.comp hxt
      refine h1.congr fun j => ?_
      simp only [Function.comp]
      rw [← hk j]; exact (hgood ω hω).2.1 _
  · by_cases hω : ω ∈ N
    · simp only [hW, if_pos hω]; exact continuous_const
    · simp only [hW, if_neg hω]; exact (hgood ω hω).1
  · by_cases hω : ω ∈ N
    · simp only [hW, if_pos hω]
    · simp only [hW, if_neg hω]; exact (hgood ω hω).2.2
  · refine hpre.congr fun t => ?_
    filter_upwards [hWB] with ω hω using (hω t).symm

/-- The initial distribution of the particles. -/
noncomputable def nu (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (g x)

lemma nu_finite {g : ℝ → ℝ} (hgi : IntegrableOn g (Ioi 0)) : IsFiniteMeasure (nu g) := by
  refine ⟨?_⟩
  rw [nu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact Integrable.lintegral_lt_top hgi

instance nu_noAtoms (g : ℝ → ℝ) : NullSingletonClass (nu g) := by
  refine ⟨fun x => ?_⟩
  refine withDensity_absolutelyContinuous _ _ ?_
  exact measure_singleton x

lemma nu_Ioc {g : ℝ → ℝ} {C : ℝ} (hgC : ∀ x ∈ Ioi (0 : ℝ), g x ≤ C) (u v : ℝ) :
    nu g (Ioc u v) ≤ ENNReal.ofReal C * ENNReal.ofReal (v - u) := by
  rw [nu, withDensity_apply _ measurableSet_Ioc]
  calc ∫⁻ x in Ioc u v, ENNReal.ofReal (g x) ∂(volume.restrict (Ioi 0))
      ≤ ∫⁻ _ in Ioc u v, ENNReal.ofReal C ∂(volume.restrict (Ioi 0)) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact ENNReal.ofReal_le_ofReal (hgC x hx)
    _ = ENNReal.ofReal C * (volume.restrict (Ioi 0)) (Ioc u v) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal C * volume (Ioc u v) := by gcongr; exact Measure.restrict_le_self
    _ = _ := by rw [Real.volume_Ioc]

lemma nu_pri {g : ℝ → ℝ} {C : ℝ} (hgC : ∀ x ∈ Ioi (0 : ℝ), g x ≤ C)
    (hgi : IntegrableOn g (Ioi 0)) :
    Pri ((nu g).real univ) (max C 0) (fun z => (nu g).real (Iic z)) := by
  have := nu_finite hgi
  refine ⟨fun a b hab => measureReal_mono (Iic_subset_Iic.2 hab), fun z hz => ?_,
    fun z => measureReal_mono (subset_univ _), fun u v huv => ?_, le_max_right _ _⟩
  · rw [Measure.real, nu, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have : Iic z ∩ Ioi (0 : ℝ) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro h; linarith
    rw [this]; simp
  · have h1 : (nu g).real (Iic v) - (nu g).real (Iic u) = (nu g).real (Ioc u v) := by
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 huv) measurableSet_Iic]
    rw [h1, Measure.real]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) (by linarith)) ?_
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    exact nu_Ioc (fun x hx => (hgC x hx).trans (le_max_left _ _)) u v

/-- Tonelli in the form used for the loss functional. -/
lemma tonelli [SFinite P] {g : ℝ → ℝ} (hgm : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hgi : IntegrableOn g (Ioi 0)) {A : Set (ℝ × Ω)} (hA : MeasurableSet A) :
    ∫⁻ x in Ioi (0 : ℝ), P {ω | (x, ω) ∈ A} * ENNReal.ofReal (g x)
      = ∫⁻ ω, nu g {x | (x, ω) ∈ A} ∂P := by
  have := nu_finite hgi
  have hm : AEMeasurable (fun x => ENNReal.ofReal (g x)) (volume.restrict (Ioi 0)) :=
    hgm.ennreal_ofReal
  have h1 : Measurable fun x => P {ω | (x, ω) ∈ A} := measurable_measure_prodMk_left hA
  calc ∫⁻ x in Ioi (0 : ℝ), P {ω | (x, ω) ∈ A} * ENNReal.ofReal (g x)
      = ∫⁻ x, P {ω | (x, ω) ∈ A} ∂(nu g) := by
        rw [nu, lintegral_withDensity_eq_lintegral_mul₀ hm h1.aemeasurable]
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply]; rw [mul_comm]
    _ = ((nu g).prod P) A := (Measure.prod_apply hA).symm
    _ = _ := Measure.prod_apply_symm hA

variable {W B : ℝ≥0 → Ω → ℝ} {lam : ℝ≥0 → ℝ≥0}

omit [MeasurableSpace Ω] in
lemma tau_le {x : ℝ} {ω : Ω} {s : ℝ≥0} (h : x ≤ (lam s : ℝ) - B s ω) :
    tau B lam x ω ≤ s := by
  unfold tau pos
  exact iInf₂_le s (by linarith)

lemma tau_iff (hW : NiceBM W P) (hl : Fr lam) {ω : Ω} (hω : ∀ t, W t ω = B t ω) (x : ℝ) (t : ℝ≥0) :
    (x < M W lam t ω → tau B lam x ω ≤ t) ∧ (tau B lam x ω ≤ t → x ≤ M W lam t ω) := by
  constructor
  · intro h
    by_contra hc
    have : M W lam t ω ≤ x := M_le fun s hs => by
      by_contra h2
      push Not at h2
      rw [hω] at h2
      exact hc ((tau_le h2.le).trans (ENNReal.coe_le_coe.2 hs))
    linarith
  · intro h
    by_contra hc
    push Not at hc
    have hcw : ContinuousWithinAt (fun r : ℝ≥0 => (lam r : ℝ) - W r ω) (Ici t) t :=
      (NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hl.rc t)).sub
        (hW.cont ω).continuousWithinAt
    have hev := hcw.eventually (gt_mem_nhds ((le_M hW hl le_rfl ω).trans_lt hc))
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one t)).1 hev
    have h2 : (u : ℝ≥0∞) ≤ tau B lam x ω := by
      unfold tau
      refine le_iInf₂ fun r hr => ?_
      rw [ENNReal.coe_le_coe]
      by_contra hru
      push Not at hru
      unfold pos at hr
      rw [← hω] at hr
      rcases le_total r t with hrt | hrt
      · have := le_M hW hl hrt ω; linarith
      · have h3 : (lam r : ℝ) - W r ω < x := hsub ⟨hrt, hru⟩
        linarith
    exact absurd (h2.trans h) (not_le.2 (ENNReal.coe_lt_coe.2 hu))

/-- The loss functional as an expectation. -/
lemma loss_eq [IsProbabilityMeasure P] {g : ℝ → ℝ} {C : ℝ}
    (hgC : ∀ x ∈ Ioi (0 : ℝ), g x ≤ C)
    (hgm : AEMeasurable g (volume.restrict (Ioi (0 : ℝ)))) (hgi : IntegrableOn g (Ioi 0))
    (hW : NiceBM W P) (hWB : ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω) (hl : Fr lam) (t : ℝ≥0) :
    ∫⁻ x in Ioi (0 : ℝ), P {ω | tau B lam x ω ≤ t} * ENNReal.ofReal (g x)
      = ENNReal.ofReal (∫ ω, (nu g).real (Iic (M W lam t ω)) ∂P) := by
  have := nu_finite hgi
  have hm := M_meas (lam := lam) hW t
  have hA1 : MeasurableSet {p : ℝ × Ω | p.1 < M W lam t p.2} :=
    measurableSet_lt measurable_fst (hm.comp measurable_snd)
  have hA2 : MeasurableSet {p : ℝ × Ω | p.1 ≤ M W lam t p.2} :=
    measurableSet_le measurable_fst (hm.comp measurable_snd)
  have e : ENNReal.ofReal (∫ ω, (nu g).real (Iic (M W lam t ω)) ∂P)
      = ∫⁻ ω, nu g (Iic (M W lam t ω)) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal ((nu_pri hgC hgi).int hm)
      (ae_of_all _ fun ω => measureReal_nonneg)]
    refine lintegral_congr fun ω => ?_
    rw [ofReal_measureReal]
  rw [e]
  refine le_antisymm ?_ ?_
  · calc _ ≤ ∫⁻ x in Ioi (0 : ℝ), P {ω | (x, ω) ∈ {p : ℝ × Ω | p.1 ≤ M W lam t p.2}} *
          ENNReal.ofReal (g x) := by
          refine lintegral_mono fun x => ?_
          gcongr ?_ * _
          refine measure_mono_ae ?_
          filter_upwards [hWB] with ω hω h
          exact (tau_iff hW hl hω x t).2 h
      _ = _ := tonelli hgm hgi hA2
  · calc ∫⁻ ω, nu g (Iic (M W lam t ω)) ∂P = ∫⁻ ω, nu g (Iio (M W lam t ω)) ∂P :=
          lintegral_congr fun ω => (measure_congr Iio_ae_eq_Iic).symm
      _ = ∫⁻ x in Ioi (0 : ℝ), P {ω | (x, ω) ∈ {p : ℝ × Ω | p.1 < M W lam t p.2}} *
          ENNReal.ofReal (g x) := (tonelli hgm hgi hA1).symm
      _ ≤ _ := by
          refine lintegral_mono fun x => ?_
          gcongr ?_ * _
          refine measure_mono_ae ?_
          filter_upwards [hWB] with ω hω h
          exact (tau_iff hW hl hω x t).1 h

/-- The physical jump rule gives the property used in the comparison. -/
lemma phys_of_jump [IsProbabilityMeasure P] {g : ℝ → ℝ} {C : ℝ}
    (hgC : ∀ x ∈ Ioi (0 : ℝ), g x ≤ C)
    (hgm : AEMeasurable g (volume.restrict (Ioi (0 : ℝ)))) (hgi : IntegrableOn g (Ioi 0))
    (hW : NiceBM W P) (hWB : ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω) (hl : Fr lam)
    (hlo : ∀ t, (lam t : ℝ) = ∫ ω, (nu g).real (Iic (M W lam t ω)) ∂P)
    (hj : ∀ t : ℝ≥0, 0 < t → (lam t : ℝ) - Function.leftLim lam t = physicalJump P B g lam t) :
    Phys P (fun z => (nu g).real (Iic z)) W lam := by
  have := nu_finite hgi
  have hG := nu_pri hgC hgi
  set G : ℝ → ℝ := fun z => (nu g).real (Iic z) with hGdef
  intro y t t' hty hyt'
  set D : Set ℝ≥0 := {r | y ≤ lam r} with hD
  have hDn : D.Nonempty := ⟨t', hyt'⟩
  have hDb : BddBelow D := OrderBot.bddBelow D
  set s := sInf D with hs
  have hlt : ∀ r < s, (lam r : ℝ) < y := by
    intro r hr
    by_contra hc
    push Not at hc
    exact absurd (csInf_le hDb hc) (not_le.2 hr)
  have hys : y ≤ lam s := by
    by_contra hc
    push Not at hc
    have hcw : ContinuousWithinAt (fun r : ℝ≥0 => (lam r : ℝ)) (Ici s) s :=
      NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hl.rc s)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one s)).1
      (hcw.eventually (gt_mem_nhds hc))
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt hDn hu
    have h1 : (lam r : ℝ) < y := hsub ⟨csInf_le hDb hr, hru⟩
    exact absurd hr (not_le.2 h1)
  have hts : t < s := by
    by_contra hc
    push Not at hc
    have : (lam s : ℝ) ≤ lam t := NNReal.coe_le_coe.2 (hl.mono hc)
    linarith
  have hs0 : 0 < s := lt_of_le_of_lt zero_le hts
  refine ⟨s, hts, csInf_le hDb hyt', fun r hr => (hlt r hr).le, fun X hXm hX => ?_⟩
  -- running supremum strictly before `s`
  obtain ⟨r, -, hrs, hrt⟩ := exists_seq_strictMono_tendsto' hs0
  have hrs' : ∀ n, r n < s := fun n => (hrs n).2
  set Ms : Ω → ℝ := fun ω => ⨆ n, M W lam (r n) ω with hMs
  have hMsm : Measurable Ms := Measurable.iSup fun n => M_meas hW _
  have hbdd : ∀ ω, BddAbove (range fun n => M W lam (r n) ω) := fun ω =>
    ⟨M W lam s ω, by rintro _ ⟨n, rfl⟩; exact M_mono hW hl (hrs' n).le ω⟩
  have hMsX : ∀ ω, Ms ω ≤ X ω := fun ω => ciSup_le fun n => M_le fun q hq =>
    hX ω q (hq.trans_lt (hrs' n))
  have hMr : ∀ q < s, ∀ ω, M W lam q ω ≤ Ms ω := by
    intro q hq ω
    obtain ⟨n, hn⟩ := (hrt.eventually (lt_mem_nhds hq)).exists
    exact (M_mono hW hl hn.le ω).trans (le_ciSup (hbdd ω) n)
  set ℓ : ℝ := ((Function.leftLim lam s : ℝ≥0) : ℝ) with hℓ
  have hneb : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  have hℓt : Tendsto (fun q => (lam q : ℝ)) (𝓝[<] s) (𝓝 ℓ) :=
    (NNReal.continuous_coe.tendsto _).comp (hl.mono.tendsto_leftLim s)
  have hiMs : Integrable (fun ω => G (Ms ω)) P := hG.int hMsm
  have hℓM : ℓ ≤ ∫ ω, G (Ms ω) ∂P := by
    refine le_of_tendsto hℓt ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hlo q]
    exact integral_mono (hG.int (M_meas hW q)) hiMs fun ω => hG.mono (hMr q hq ω)
  have hYm : Measurable fun ω => y - W s ω := measurable_const.sub (hW.meas s)
  have hiY : Integrable (fun ω => G (max (Ms ω) (y - W s ω))) P := hG.int (hMsm.max hYm)
  have hdiff0 : ∀ ω, 0 ≤ G (max (Ms ω) (y - W s ω)) - G (Ms ω) := fun ω =>
    sub_nonneg.2 (hG.mono (le_max_left _ _))
  have hz : y - ℓ ≤ ∫ ω, (G (max (Ms ω) (y - W s ω)) - G (Ms ω)) ∂P := by
    refine le_of_forall_lt fun z hzlt => ?_
    rcases lt_or_ge z 0 with hz0 | hz0
    · exact hz0.trans_le (integral_nonneg hdiff0)
    obtain ⟨z', hzz', hz'⟩ := exists_between hzlt
    refine hzz'.trans_le ?_
    have hz'0 : 0 < z' := hz0.trans_lt hzz'
    have hnot : z' ∉ {z : ℝ | 0 < z ∧ ∫⁻ x in Ioi (0 : ℝ),
        P {ω | (s : ℝ≥0∞) ≤ tau B lam x ω ∧ posLeft B lam x s ω ∈ Ioc 0 z} * ENNReal.ofReal (g x)
        < ENNReal.ofReal z} := by
      intro hmem
      have h1 : physicalJump P B g lam s ≤ z' := csInf_le ⟨0, fun z hz => hz.1.le⟩ hmem
      rw [← hj s hs0] at h1
      linarith
    simp only [mem_ofPred_eq, not_and, not_lt] at hnot
    have h2 := hnot hz'0
    have hA : MeasurableSet {p : ℝ × Ω | Ms p.2 ≤ p.1 ∧ p.1 ≤ y - W s p.2} :=
      (measurableSet_le (hMsm.comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst (hYm.comp measurable_snd))
    have h3 : ENNReal.ofReal z' ≤ ENNReal.ofReal
        (∫ ω, (G (max (Ms ω) (y - W s ω)) - G (Ms ω)) ∂P) := by
      calc ENNReal.ofReal z' ≤ _ := h2
        _ ≤ ∫⁻ x in Ioi (0 : ℝ), P {ω | (x, ω) ∈ {p : ℝ × Ω | Ms p.2 ≤ p.1 ∧ p.1 ≤ y - W s p.2}} *
          ENNReal.ofReal (g x) := by
            refine lintegral_mono fun x => ?_
            gcongr ?_ * _
            refine measure_mono_ae ?_
            filter_upwards [hWB] with ω hω h
            obtain ⟨h4, h5⟩ := h
            refine ⟨ciSup_le fun n => M_le fun q hq => ?_, ?_⟩
            · by_contra hc
              push Not at hc
              rw [hω] at hc
              have h6 := h4.trans (tau_le hc.le)
              exact absurd (ENNReal.coe_le_coe.1 h6) (not_le.2 (hq.trans_lt (hrs' n)))
            · have h6 := h5.2
              unfold posLeft at h6
              rw [← hω] at h6
              change x ≤ y - W s ω
              linarith
        _ = ∫⁻ ω, nu g {x | (x, ω) ∈ {p : ℝ × Ω | Ms p.2 ≤ p.1 ∧ p.1 ≤ y - W s p.2}} ∂P :=
            tonelli hgm hgi hA
        _ ≤ ∫⁻ ω, ENNReal.ofReal (G (max (Ms ω) (y - W s ω)) - G (Ms ω)) ∂P := by
            refine lintegral_mono fun ω => ?_
            calc nu g (Icc (Ms ω) (y - W s ω)) = nu g (Ioc (Ms ω) (y - W s ω)) :=
                  (measure_congr Ioc_ae_eq_Icc).symm
              _ ≤ nu g (Ioc (Ms ω) (max (Ms ω) (y - W s ω))) :=
                  measure_mono (Ioc_subset_Ioc_right (le_max_right _ _))
              _ = _ := by
                  simp only [hGdef]
                  rw [← measureReal_sdiff (Iic_subset_Iic.2 (le_max_left _ _)) measurableSet_Iic,
                    Iic_sdiff_Iic, ofReal_measureReal]
        _ = _ := (ofReal_integral_eq_lintegral_ofReal (hiY.sub hiMs) (ae_of_all _ hdiff0)).symm
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hdiff0)).1 h3
  rw [integral_sub hiY hiMs] at hz
  have hfin : ∫ ω, G (max (Ms ω) (y - W s ω)) ∂P ≤ ∫ ω, G (max (X ω) (y - W s ω)) ∂P :=
    integral_mono hiY (hG.int (hXm.max hYm)) fun ω => hG.mono (max_le_max (hMsX ω) le_rfl)
  linarith

/-- Right continuity of the loss functional. -/
lemma gamma_rc [IsProbabilityMeasure P] {m C : ℝ} {G : ℝ → ℝ} (hG : Pri m C G) (hW : NiceBM W P)
    (hl : Fr lam) (t : ℝ≥0) :
    ContinuousWithinAt (fun t => ∫ ω, G (M W lam t ω) ∂P) (Ici t) t := by
  have hGc : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun a b => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hG.C0]
    rcases le_total a b with h | h
    · have h1 := hG.lip a b h
      have h2 := hG.mono h
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm a b, abs_of_nonneg (by linarith)]
      exact h1
    · have h1 := hG.lip b a h
      have h2 := hG.mono h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact h1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => m)
    (Eventually.of_forall fun r => (hG.int (M_meas hW r)).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ fun ω => ?_) (integrable_const _)
    (ae_of_all _ fun ω => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (hG.nonneg _)]; exact hG.le _
  · refine (hGc.tendsto _).comp ?_
    rw [tendsto_order]
    constructor
    · intro c hc
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hc.trans_le (M_mono hW hl hr ω)
    · intro c hc
      obtain ⟨c', hc1, hc2⟩ := exists_between hc
      have hcw : ContinuousWithinAt (fun r : ℝ≥0 => (lam r : ℝ) - W r ω) (Ici t) t :=
        (NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hl.rc t)).sub
          (hW.cont ω).continuousWithinAt
      have hev := hcw.eventually (gt_mem_nhds ((le_M hW hl le_rfl ω).trans_lt hc1))
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one t)).1 hev
      filter_upwards [Ico_mem_nhdsGE hu] with r hr
      refine lt_of_le_of_lt (M_le fun q hq => ?_) hc2
      rcases le_total q t with hqt | hqt
      · exact (le_M hW hl hqt ω).trans hc1.le
      · have h3 : (lam q : ℝ) - W q ω < c' := hsub ⟨hqt, hq.trans_lt hr.2⟩
        exact h3.le

/-- Knaster-Tarski: there is a solution of the loss equation below any two solutions. -/
lemma exists_min [IsProbabilityMeasure P] {m C : ℝ} {G : ℝ → ℝ} (hG : Pri m C G)
    (hW : NiceBM W P) {l₁ l₂ : ℝ≥0 → ℝ≥0} (h₁ : Fr l₁) (h₂ : Fr l₂)
    (hlo₁ : ∀ t, (l₁ t : ℝ) = ∫ ω, G (M W l₁ t ω) ∂P)
    (hlo₂ : ∀ t, (l₂ t : ℝ) = ∫ ω, G (M W l₂ t ω) ∂P) :
    ∃ L : ℝ≥0 → ℝ≥0, Fr L ∧ (∀ t, (L t : ℝ) = ∫ ω, G (M W L t ω) ∂P) ∧
      (∀ t, L t ≤ l₁ t) ∧ ∀ t, L t ≤ l₂ t := by
  set Sup : Set (ℝ≥0 → ℝ≥0) := {l | Fr l ∧ ∀ t, ∫ ω, G (M W l t ω) ∂P ≤ l t} with hSup
  have m1 : l₁ ∈ Sup := ⟨h₁, fun t => (hlo₁ t).ge⟩
  have m2 : l₂ ∈ Sup := ⟨h₂, fun t => (hlo₂ t).ge⟩
  have : Nonempty Sup := ⟨⟨l₁, m1⟩⟩
  set L : ℝ≥0 → ℝ≥0 := fun t => ⨅ l : Sup, l.1 t with hL
  have hLle : ∀ l ∈ Sup, ∀ t, L t ≤ l t := fun l hl t =>
    ciInf_le (OrderBot.bddBelow (range fun l : Sup => l.1 t)) (⟨l, hl⟩ : Sup)
  have hLmono : Monotone L := fun s t hst =>
    le_ciInf fun l => (hLle l.1 l.2 s).trans (l.2.1.mono hst)
  have hLF : Fr L := by
    refine ⟨hLmono, fun t => ?_⟩
    rw [ContinuousWithinAt, tendsto_order]
    constructor
    · intro c hc
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hc.trans_le (hLmono hr)
    · intro c hc
      obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt hc
      filter_upwards [(l.2.1.rc t).eventually (gt_mem_nhds hl)] with r hr
      exact (hLle l.1 l.2 r).trans_lt hr
  have gm : ∀ {l l' : ℝ≥0 → ℝ≥0}, Fr l' → (∀ t, l t ≤ l' t) → ∀ t,
      ∫ ω, G (M W l t ω) ∂P ≤ ∫ ω, G (M W l' t ω) ∂P := by
    intro l l' hl' hle t
    refine integral_mono (hG.int (M_meas hW t)) (hG.int (M_meas hW t)) fun ω => hG.mono
      (M_le fun s hs => ?_)
    have h1 := le_M hW hl' hs ω
    have h2 : (l s : ℝ) ≤ l' s := NNReal.coe_le_coe.2 (hle s)
    linarith
  set Gam : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal (∫ ω, G (M W L t ω) ∂P) with hGam
  have hGamc : ∀ t, (Gam t : ℝ) = ∫ ω, G (M W L t ω) ∂P := fun t =>
    Real.coe_toNNReal _ (integral_nonneg fun ω => hG.nonneg _)
  have hGamL : ∀ t, Gam t ≤ L t := fun t => le_ciInf fun l => by
    rw [← NNReal.coe_le_coe, hGamc]
    exact (gm l.2.1 (hLle l.1 l.2) t).trans (l.2.2 t)
  have hGamF : Fr Gam := by
    refine ⟨fun s t hst => Real.toNNReal_le_toNNReal ?_, fun t => ?_⟩
    · exact integral_mono (hG.int (M_meas hW s)) (hG.int (M_meas hW t)) fun ω =>
        hG.mono (M_mono hW hLF hst ω)
    · exact continuous_real_toNNReal.continuousAt.comp_continuousWithinAt (gamma_rc hG hW hLF t)
  have hGamS : Gam ∈ Sup := ⟨hGamF, fun t => by rw [hGamc]; exact gm hLF hGamL t⟩
  have hEq : ∀ t, L t = Gam t := fun t => le_antisymm (hLle Gam hGamS t) (hGamL t)
  exact ⟨L, hLF, fun t => by rw [← hGamc, hEq], hLle l₁ m1, hLle l₂ m2⟩

end source

end FC

open OMA.S_finance_default_contagion_initial_jumps in
theorem OMA.solution : type_of% @OMA.S_finance_default_contagion_initial_jumps.main := by
  intro Ω _ P B hB g _ hgC hgm hgi hinit Λ₁ Λ₂ h₁ h₂
  obtain ⟨C, hgC⟩ := hgC
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hW, hWB⟩ := FC.exists_nice hB
  have hG := FC.nu_pri hgC hgi
  have conv : ∀ Λ : ℝ≥0 → ℝ≥0, IsPhysicalSolution P B g Λ → FC.Fr Λ ∧
      (∀ t, (Λ t : ℝ) = ∫ ω, (FC.nu g).real (Iic (FC.M W Λ t ω)) ∂P) ∧
      FC.Phys P (fun z => (FC.nu g).real (Iic z)) W Λ ∧ Λ 0 = 0 := by
    intro Λ h
    have hF : FC.Fr Λ := ⟨h.monotone, h.rightCts⟩
    have hlo : ∀ t, (Λ t : ℝ) = ∫ ω, (FC.nu g).real (Iic (FC.M W Λ t ω)) ∂P := by
      intro t
      have h1 := h.loss t
      rw [FC.loss_eq hgC hgm hgi hW hWB hF t] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal
        (integral_nonneg fun ω => measureReal_nonneg)] at h2
    refine ⟨hF, hlo, FC.phys_of_jump hgC hgm hgi hW hWB hF hlo h.jump, ?_⟩
    have h3 := h.initial
    rw [hinit] at h3
    exact_mod_cast h3
  obtain ⟨f₁, e₁, p₁, z₁⟩ := conv Λ₁ h₁
  obtain ⟨f₂, e₂, p₂, z₂⟩ := conv Λ₂ h₂
  obtain ⟨L, hL, hLe, hL₁, hL₂⟩ := FC.exists_min hG hW f₁ f₂ e₁ e₂
  rw [← FC.front_eq hG hW hL f₁ hLe e₁ hL₁ p₁ z₁, ← FC.front_eq hG hW hL f₂ hLe e₂ hL₂ p₂ z₂]
