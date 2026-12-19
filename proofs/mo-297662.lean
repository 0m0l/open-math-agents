import OMAStatements.S_mo_297662
import Mathlib

open MeasureTheory Set Filter
open scoped Topology Convolution NNReal

namespace OMA.S_mo_297662

open MeasureTheory Set Filter in
lemma key12 (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) (hf1 : ∫ x, f x = 1)
    (hg1 : ∫ x, g x = 1) (hff : Integrable (fun x => f x * Real.log (f x)))
    (hgg : Integrable (fun x => g x * Real.log (g x)))
    (hfg : Integrable (fun x => f x * Real.log (g x)))
    (hchi : Integrable (fun x => (f x - g x)^2 / g x))
    (hpos : ∀ᵐ x, (f x = 0 ∧ g x = 0) ∨ (0 ≤ f x ∧ 0 < g x)) :
    remainder volume f g = -kl volume f g ∧
      |remainder volume f g| ≤ ∫ x, (f x - g x)^2 / g x := by
  have hklae : (fun x => f x * Real.log (f x / g x)) =ᵐ[volume]
      (fun x => f x * Real.log (f x) - f x * Real.log (g x)) := by
    filter_upwards [hpos] with x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1]
    · rcases eq_or_lt_of_le h1 with h3 | h3
      · simp [← h3]
      · rw [Real.log_div h3.ne' h2.ne']; ring
  have hklint : Integrable (fun x => f x * Real.log (f x / g x)) :=
    (hff.sub hfg).congr hklae.symm
  have hkl : kl volume f g = (∫ x, f x * Real.log (f x)) - ∫ x, f x * Real.log (g x) := by
    unfold kl; rw [integral_congr_ae hklae, integral_sub hff hfg]
  have hlin : linearTerm volume f g = (∫ x, g x * Real.log (g x)) + (∫ x, g x)
      - (∫ x, f x * Real.log (g x)) - ∫ x, f x := by
    unfold linearTerm
    have : (fun x => (Real.log (g x) + 1) * (g x - f x)) =
        (fun x => g x * Real.log (g x) + g x - f x * Real.log (g x) - f x) := by
      funext x; ring
    have i1 : Integrable (fun x => g x * Real.log (g x) + g x) := hgg.add hg
    have i2 : Integrable (fun x => g x * Real.log (g x) + g x - f x * Real.log (g x)) := i1.sub hfg
    rw [this, integral_sub i2 hf, integral_sub i1 hfg, integral_add hgg hg]
  have hrem : remainder volume f g = -kl volume f g := by
    unfold remainder entropy
    rw [hlin, hkl, hf1, hg1]; ring
  refine ⟨hrem, ?_⟩
  have hlow : ∀ᵐ x, f x - g x ≤ f x * Real.log (f x / g x) := by
    filter_upwards [hpos] with x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · rcases eq_or_lt_of_le h1 with h3 | h3
      · simp [← h3]; linarith
      · have := Real.one_sub_inv_le_log_of_pos (div_pos h3 h2)
        rw [inv_div] at this
        have h4 : f x * (1 - g x / f x) ≤ f x * Real.log (f x / g x) :=
          mul_le_mul_of_nonneg_left this h3.le
        have h5 : f x * (1 - g x / f x) = f x - g x := by field_simp
        linarith
  have hup : ∀ᵐ x, f x * Real.log (f x / g x) ≤ (f x - g x)^2 / g x + (f x - g x) := by
    filter_upwards [hpos] with x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · rcases eq_or_lt_of_le h1 with h3 | h3
      · rw [← h3]
        have : (0 - g x) ^ 2 / g x + (0 - g x) = 0 := by field_simp; ring
        rw [this]; simp
      · have := Real.log_le_sub_one_of_pos (div_pos h3 h2)
        have h4 : f x * Real.log (f x / g x) ≤ f x * (f x / g x - 1) :=
          mul_le_mul_of_nonneg_left this h3.le
        have h5 : f x * (f x / g x - 1) = (f x - g x)^2 / g x + (f x - g x) := by
          field_simp; ring
        linarith
  have hfgi : Integrable (fun x => f x - g x) := hf.sub hg
  have hfgint : ∫ x, (f x - g x) = 0 := by rw [integral_sub hf hg, hf1, hg1]; ring
  have hkl0 : 0 ≤ kl volume f g := by
    unfold kl
    have := integral_mono_ae hfgi hklint hlow
    linarith
  have hkl1 : kl volume f g ≤ ∫ x, (f x - g x)^2 / g x := by
    unfold kl
    have hsum : Integrable (fun x => (f x - g x)^2 / g x + (f x - g x)) := hchi.add hfgi
    have := integral_mono_ae hklint hsum hup
    rw [integral_add hchi hfgi, hfgint] at this
    linarith
  rw [hrem, abs_neg, abs_of_nonneg hkl0]
  exact hkl1

open MeasureTheory Set Filter in
lemma part2 (f g : ℝ → ℝ) (m : ℝ) (hm : 0 < m) (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1) (hff : Integrable (fun x => f x * Real.log (f x)))
    (hgg : Integrable (fun x => g x * Real.log (g x)))
    (hfg : Integrable (fun x => f x * Real.log (g x)))
    (hsq : Integrable (fun x => (f x - g x)^2))
    (hpos : ∀ᵐ x, (f x = 0 ∧ g x = 0) ∨ (0 ≤ f x ∧ m ≤ g x)) :
    |remainder volume f g| ≤ sqdist volume f g / m := by
  have hb : ∀ᵐ x, ‖(f x - g x)^2 / g x‖ ≤ (f x - g x)^2 / m := by
    filter_upwards [hpos] with x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hm h2
  have hchi : Integrable (fun x => (f x - g x)^2 / g x) := by
    refine Integrable.mono' (hsq.div_const m) ?_ hb
    exact (((hf.aemeasurable.sub hg.aemeasurable).pow_const 2).div
      hg.aemeasurable).aestronglyMeasurable
  have hpos' : ∀ᵐ x, (f x = 0 ∧ g x = 0) ∨ (0 ≤ f x ∧ 0 < g x) := by
    filter_upwards [hpos] with x hx
    rcases hx with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by linarith⟩
  have := (key12 f g hf hg hf1 hg1 hff hgg hfg hchi hpos').2
  refine this.trans ?_
  unfold sqdist
  rw [← integral_div]
  refine integral_mono_ae hchi (hsq.div_const m) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans hx


open MeasureTheory Set Filter Classical in
lemma int_ite {s : Set ℝ} (hs : MeasurableSet s) {A B : ℝ → ℝ} (hA : Integrable A)
    (hB : Integrable B) : Integrable (fun x => if x ∈ s then A x else B x) := by
  have : (fun x => if x ∈ s then A x else B x) = s.indicator A + sᶜ.indicator B := by
    funext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [this]; exact (hA.indicator hs).add (hB.indicator hs.compl)

open MeasureTheory Set Filter Classical in
lemma integral_ite' {s : Set ℝ} (hs : MeasurableSet s) {A B : ℝ → ℝ} (hA : Integrable A)
    (hB : Integrable B) :
    ∫ x, (if x ∈ s then A x else B x) = (∫ x in s, A x) + ∫ x in sᶜ, B x := by
  have : (fun x => if x ∈ s then A x else B x) = fun x => s.indicator A x + sᶜ.indicator B x := by
    funext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [this, integral_add (hA.indicator hs) (hB.indicator hs.compl), integral_indicator hs,
    integral_indicator hs.compl]

lemma exp_neg_two_le : Real.exp (-2) ≤ 1/3 := by
  have h := Real.add_one_le_exp 2
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
  norm_num at h ⊢; linarith

open MeasureTheory Set Filter Classical in
lemma one_step (f : ℝ → ℝ) (B ε : ℝ) (hfi : Integrable f) (hpos : ∀ x, 0 < f x)
    (hB : ∀ x, f x ≤ B) (h1 : ∫ x, f x = 1)
    (hlog : Integrable (fun x => f x * Real.log (f x))) (I : Set ℝ) (hI : MeasurableSet I)
    (hIε : ∀ x ∈ I, f x ≤ ε) (ha0 : 0 < ∫ x in I, f x) (ha3 : (∫ x in I, f x) ≤ 1/3) :
    let g := fun x => (if x ∈ I then Real.exp (-2) * f x else f x) /
      (1 - (1 - Real.exp (-2)) * ∫ x in I, f x)
    Comparison f g ∧ (∫ x in I, f x) / 2 ≤ |remainder volume f g| ∧
      sqdist volume f g ≤ ε * (∫ x in I, f x) + 3 * (∫ x in I, f x)^2 * B ∧
      0 ≤ sqdist volume f g := by
  intro g
  set a := ∫ x in I, f x with ha
  set e := Real.exp (-2) with he
  set Z := 1 - (1 - e) * a with hZ
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1/3 := exp_neg_two_le
  have hZ1 : 1 - a ≤ Z := by nlinarith
  have hZ2 : Z ≤ 1 := by nlinarith
  have hZ0 : 0 < Z := by linarith
  have hcompl : ∫ x in Iᶜ, f x = 1 - a := by
    have := integral_add_compl hI hfi; rw [h1] at this; linarith
  have hB0 : 0 ≤ B := (hpos 0).le.trans (hB 0)
  have hff : Integrable (fun x => f x * f x) := by
    refine Integrable.mono' (hfi.const_mul B) (hfi.1.mul hfi.1) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos x).le (hpos x).le)]
    exact mul_le_mul_of_nonneg_right (hB x) (hpos x).le
  have hgx : ∀ x, g x = (if x ∈ I then e * f x else f x) / Z := fun x => rfl
  have hgpos : ∀ x, 0 < g x := by
    intro x; rw [hgx]; by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false]
    · exact div_pos (mul_pos he0 (hpos x)) hZ0
    · exact div_pos (hpos x) hZ0
  have hlogg : ∀ x, Real.log (g x) = Real.log (f x) + (if x ∈ I then -2 else 0) - Real.log Z := by
    intro x; rw [hgx]; have := hpos x
    by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false]
    · rw [Real.log_div (by positivity) hZ0.ne', Real.log_mul he0.ne' this.ne', he, Real.log_exp]
      ring
    · rw [Real.log_div this.ne' hZ0.ne']; ring
  have hgint : Integrable g := by
    have := (int_ite hI (hfi.const_mul e) hfi).div_const Z
    exact this
  have hg1 : ∫ x, g x = 1 := by
    show ∫ x, (if x ∈ I then e * f x else f x) / Z = 1
    rw [integral_div, integral_ite' hI (hfi.const_mul e) hfi, integral_const_mul, hcompl]
    rw [div_eq_one_iff_eq hZ0.ne']; ring
  have hglog : (fun x => g x * Real.log (g x)) = fun x => if x ∈ I then
      (e / Z) * (f x * Real.log (f x)) + (e * (-2 - Real.log Z) / Z) * f x
      else (1 / Z) * (f x * Real.log (f x)) + (-Real.log Z / Z) * f x := by
    funext x; rw [hlogg, hgx]; by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false]
    · field_simp; ring
    · field_simp; ring
  have hflog : (fun x => f x * Real.log (g x)) = fun x => if x ∈ I then
      f x * Real.log (f x) + (-2 - Real.log Z) * f x
      else f x * Real.log (f x) + (- Real.log Z) * f x := by
    funext x; rw [hlogg]; by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false] <;> ring
  have hkl : (fun x => f x * Real.log (f x / g x)) = fun x => if x ∈ I then
      (2 + Real.log Z) * f x else Real.log Z * f x := by
    funext x; rw [Real.log_div (hpos x).ne' (hgpos x).ne', hlogg]
    by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false] <;> ring
  have hsq : (fun x => (f x - g x)^2) = fun x => if x ∈ I then
      (1 - e / Z)^2 * (f x * f x) else (1 - 1 / Z)^2 * (f x * f x) := by
    funext x; rw [hgx]; by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false]
    · field_simp
    · field_simp
  have hchi : (fun x => (f x - g x)^2 / g x) = fun x => if x ∈ I then
      ((1 - e / Z)^2 * Z / e) * f x else ((1 - 1 / Z)^2 * Z) * f x := by
    funext x; have := hpos x; rw [hgx]; by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false]
    · field_simp
    · field_simp
  have i1 : Integrable (fun x => g x * Real.log (g x)) := by
    rw [hglog]
    exact int_ite hI ((hlog.const_mul _).add (hfi.const_mul _)) ((hlog.const_mul _).add (hfi.const_mul _))
  have i2 : Integrable (fun x => f x * Real.log (g x)) := by
    rw [hflog]
    exact int_ite hI (hlog.add (hfi.const_mul _)) (hlog.add (hfi.const_mul _))
  have i3 : Integrable (fun x => f x * Real.log (f x / g x)) := by
    rw [hkl]; exact int_ite hI (hfi.const_mul _) (hfi.const_mul _)
  have i4 : Integrable (fun x => (f x - g x)^2) := by
    rw [hsq]; exact int_ite hI (hff.const_mul _) (hff.const_mul _)
  have i5 : Integrable (fun x => (f x - g x)^2 / g x) := by
    rw [hchi]; exact int_ite hI (hfi.const_mul _) (hfi.const_mul _)
  refine ⟨⟨hgint, hgpos, hg1, i1, i2, i3, i4⟩, ?_, ?_, ?_⟩
  · have hk := key12 f g hfi hgint h1 hg1 hlog i1 i2 i5
      (Eventually.of_forall fun x => Or.inr ⟨(hpos x).le, hgpos x⟩)
    have hklv : kl volume f g = 2 * a + Real.log Z := by
      unfold kl; rw [hkl, integral_ite' hI (hfi.const_mul _) (hfi.const_mul _),
        integral_const_mul, integral_const_mul, hcompl]; ring
    have hlogZ : -(3/2) * a ≤ Real.log Z := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hZ0)
      have : Z⁻¹ ≤ 1 + 3/2 * a := by
        rw [inv_le_iff_one_le_mul₀ hZ0]; nlinarith
      linarith
    rw [hk.1, abs_neg, hklv, abs_of_nonneg (by linarith)]; linarith
  · unfold sqdist
    have hbd : ∀ x, (f x - g x)^2 ≤ if x ∈ I then ε * f x else (3 * a^2 * B) * f x := by
      intro x; have h := congrFun hsq x; rw [h]
      have hfx := hpos x
      by_cases hx : x ∈ I <;> simp only [hx, if_true, if_false]
      · have q1 : (1 - e / Z)^2 ≤ 1 := by
          have : e / Z ≤ 1 := by rw [div_le_one hZ0]; linarith
          have : 0 ≤ e / Z := by positivity
          nlinarith
        have q2 : f x * f x ≤ ε * f x := mul_le_mul_of_nonneg_right (hIε x hx) hfx.le
        nlinarith [sq_nonneg (1 - e / Z), mul_pos hfx hfx]
      · have q1 : (1 - 1 / Z)^2 ≤ 3 * a^2 := by
          have r1 : 1 / Z - 1 ≤ 3/2 * a := by
            rw [div_sub_one hZ0.ne', div_le_iff₀ hZ0]; nlinarith
          have r2 : 0 ≤ 1 / Z - 1 := by
            rw [div_sub_one hZ0.ne']; exact div_nonneg (by linarith) hZ0.le
          nlinarith
        have q2 : f x * f x ≤ B * f x := mul_le_mul_of_nonneg_right (hB x) hfx.le
        have q3 : 0 ≤ (1 - 1 / Z)^2 := sq_nonneg _
        calc (1 - 1 / Z)^2 * (f x * f x) ≤ (3 * a^2) * (B * f x) :=
              mul_le_mul q1 q2 (by positivity) (by positivity)
          _ = 3 * a ^ 2 * B * f x := by ring
    have := integral_mono i4 (int_ite hI (hfi.const_mul ε) (hfi.const_mul (3 * a^2 * B))) hbd
    rw [integral_ite' hI (hfi.const_mul _) (hfi.const_mul _), integral_const_mul,
      integral_const_mul, hcompl] at this
    have : 0 ≤ 3 * a^2 * B * a := by positivity
    nlinarith
  · unfold sqdist; exact integral_nonneg fun x => sq_nonneg _

open MeasureTheory Set Filter Classical in
lemma partA (f : ℝ → ℝ) (B : ℝ) (hfc : Continuous f) (hfi : Integrable f)
    (hpos : ∀ x, 0 < f x) (hB : ∀ x, f x ≤ B) (h1 : ∫ x, f x = 1)
    (hlog : Integrable (fun x => f x * Real.log (f x))) :
    ∃ g : ℕ → ℝ → ℝ,
        (∀ n, Comparison f (g n)) ∧
        Tendsto (fun n => sqdist volume f (g n)) atTop (𝓝 0) ∧
        ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
          C * sqdist volume f (g n) < |remainder volume f (g n)| := by
  set ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hεd
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set I : ℕ → Set ℝ := fun m => {x | f x ≤ ε m} with hId
  have hI : ∀ m, MeasurableSet (I m) := fun m => measurableSet_le hfc.measurable measurable_const
  set a : ℕ → ℝ := fun m => ∫ x in I m, f x with had
  have ha0 : ∀ m, 0 < a m := by
    intro m
    show 0 < ∫ x in I m, f x
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x => (hpos x).le) hfi.integrableOn]
    have hs : Function.support f ∩ I m = I m := by
      ext x; simp [(hpos x).ne']
    rw [hs, pos_iff_ne_zero]
    intro h0
    have hεm : 0 < ε m := by simp only [hεd]; positivity
    have hfin := hfi.measure_norm_ge_lt_top hεm
    have hsub : (I m)ᶜ ⊆ {x | ε m ≤ ‖f x‖} := by
      intro x hx
      simp only [hId, mem_compl_iff, mem_ofPred_eq, not_le] at hx
      simp only [mem_ofPred_eq, Real.norm_eq_abs]
      exact hx.le.trans (le_abs_self _)
    have h2 : volume (univ : Set ℝ) ≤ volume (I m) + volume (I m)ᶜ := by
      rw [← union_compl_self (I m)]; exact measure_union_le _ _
    rw [h0, zero_add, Real.volume_univ] at h2
    exact absurd ((top_le_iff.1 h2) ▸ (measure_mono hsub).trans_lt hfin) (lt_irrefl _)
  have ha_t : Tendsto a atTop (𝓝 0) := by
    have hconv : Tendsto (fun m => ∫ x, (I m).indicator f x) atTop (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun m => (hfi.indicator (hI m)).1) hfi.norm ?_ ?_
      · intro m; filter_upwards with x
        rw [norm_indicator_eq_indicator_norm]
        exact indicator_le_self' (fun y _ => norm_nonneg (f y)) x
      · filter_upwards with x
        have hev : ∀ᶠ m in atTop, ε m < f x := (tendsto_order.1 hε).2 (f x) (hpos x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with m hm
        have : x ∉ I m := by simp only [hId, mem_ofPred_eq, not_le]; exact hm
        simp [this]
    simp only [integral_zero] at hconv
    refine hconv.congr fun m => ?_
    exact integral_indicator (hI m)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((tendsto_order.1 ha_t).2 (1/3) (by norm_num))
  have hstep := fun n : ℕ => one_step f B (ε (n + N0)) hfi hpos hB h1 hlog (I (n + N0))
    (hI _) (fun x hx => hx) (ha0 _) (hN0 (n + N0) (by omega)).le
  refine ⟨fun n => fun x => (if x ∈ I (n + N0) then Real.exp (-2) * f x else f x) /
      (1 - (1 - Real.exp (-2)) * ∫ x in I (n + N0), f x), fun n => (hstep n).1, ?_, ?_⟩
  · have hε' := hε.comp (tendsto_add_atTop_nat N0)
    have ha' := ha_t.comp (tendsto_add_atTop_nat N0)
    have hu : Tendsto (fun n => ε (n + N0) * a (n + N0) + 3 * a (n + N0) ^ 2 * B) atTop (𝓝 0) := by
      have := (hε'.mul ha').add (((ha'.pow 2).const_mul 3).mul_const B)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (hstep n).2.2.2) (fun n => (hstep n).2.2.1)
  · intro C N
    have hε' := hε.comp (tendsto_add_atTop_nat N0)
    have ha' := ha_t.comp (tendsto_add_atTop_nat N0)
    have hv : Tendsto (fun n => |C| * (ε (n + N0) + 3 * a (n + N0) * B)) atTop (𝓝 0) := by
      have := ((hε'.add ((ha'.const_mul 3).mul_const B))).const_mul |C|
      simpa using this
    obtain ⟨n, hn1, hn2⟩ := (((tendsto_order.1 hv).2 (1/2) (by norm_num)).and
      (eventually_ge_atTop N)).exists
    refine ⟨n, hn2, ?_⟩
    have hsq0 := (hstep n).2.2.2
    have hsq1 := (hstep n).2.2.1
    have hrem := (hstep n).2.1
    have hapos := ha0 (n + N0)
    calc C * sqdist volume f _ ≤ |C| * sqdist volume f _ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hsq0
      _ ≤ |C| * (ε (n + N0) * a (n + N0) + 3 * a (n + N0) ^ 2 * B) :=
          mul_le_mul_of_nonneg_left hsq1 (abs_nonneg C)
      _ = a (n + N0) * (|C| * (ε (n + N0) + 3 * a (n + N0) * B)) := by ring
      _ < a (n + N0) * (1/2) := mul_lt_mul_of_pos_left hn1 hapos
      _ ≤ _ := by linarith

lemma gauss_aux (y w c : ℝ) (hw : 0 < w) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    Real.exp (-y / (2 * w)) * (2 * y + c) ≤ (8 * w + c) * Real.exp (-y / (4 * w)) := by
  set u := y / (4 * w) with hu
  have hu0 : 0 ≤ u := by positivity
  have e1 : Real.exp (-y / (2 * w)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; rw [hu]; field_simp; ring
  have e2 : Real.exp (-y / (4 * w)) = Real.exp (-u) := by congr 1; rw [hu]; ring
  have hy' : y = 4 * w * u := by rw [hu]; field_simp
  rw [e1, e2, hy']
  set E := Real.exp (-u)
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hEu : E * u ≤ 1 := by
    have h1 := Real.add_one_le_exp u
    have h2 : E * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have : E * (2 * (4 * w * u) + c) ≤ 8 * w + c := by nlinarith
  nlinarith

open MeasureTheory Set Filter in
lemma partB (p : ℝ → ℝ) (R : ℝ) (v : ℝ≥0) (m : ℝ)
    (hp : Integrable p) (hp0 : ∀ᵐ x, 0 ≤ p x) (hp1 : ∫ x, p x = 1)
    (hsupp : ∀ᵐ x, R < |x| → p x = 0) (hv : v ≠ 0) :
    let f := p ⋆ ProbabilityTheory.gaussianPDFReal m v
    Continuous f ∧ Integrable f ∧ (∀ x, 0 < f x) ∧
      (∀ x, f x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹) ∧ (∫ x, f x = 1) ∧
      Integrable (fun x => f x * Real.log (f x)) := by
  intro f
  set G := ProbabilityTheory.gaussianPDFReal m v with hGd
  set Bv := (Real.sqrt (2 * Real.pi * v))⁻¹ with hBv
  have hv0 : (0 : ℝ) < v := by positivity
  have hBv0 : 0 < Bv := by positivity
  have hGf : ∀ z, G z = Bv * Real.exp (-(z - m) ^ 2 / (2 * v)) := fun z => rfl
  have hGpos : ∀ z, 0 < G z := fun z => ProbabilityTheory.gaussianPDFReal_pos m v z hv
  have hGle : ∀ z, G z ≤ Bv := by
    intro z; rw [hGf]
    have : Real.exp (-(z - m) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (z - m) ^ 2 / (2 * v) := by positivity
      rw [neg_div]; linarith
    nlinarith
  have hGc : Continuous G := by rw [hGd, ProbabilityTheory.gaussianPDFReal_def]; fun_prop
  have hGi : Integrable G := ProbabilityTheory.integrable_gaussianPDFReal m v
  have hconv : ∀ (Φ : ℝ → ℝ) x, (p ⋆ Φ) x = ∫ t, p t * Φ (x - t) := by
    intro Φ x; rw [convolution_def]; simp [ContinuousLinearMap.lsmul_apply]
  have hint_t : ∀ (Φ : ℝ → ℝ) (M : ℝ), Continuous Φ → (∀ z, |Φ z| ≤ M) → ∀ x,
      Integrable (fun t => p t * Φ (x - t)) := by
    intro Φ M hΦ hM x
    refine Integrable.mono' (hp.norm.mul_const M)
      (hp.1.mul (hΦ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have hGM : ∀ z, |G z| ≤ Bv := fun z => by rw [abs_of_pos (hGpos z)]; exact hGle z
  have hfx : ∀ x, f x = ∫ t, p t * G (x - t) := hconv G
  have hfc : Continuous f := by
    refine BddAbove.continuous_convolution_right_of_integrable _ ?_ hp hGc
    refine ⟨Bv, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [Real.norm_eq_abs]; exact hGM z
  have hfi : Integrable f := hp.integrable_convolution _ hGi
  have hf1 : ∫ x, f x = 1 := by
    have := integral_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hp hGi
    rw [this, hp1, ProbabilityTheory.integral_gaussianPDFReal_eq_one m hv]; simp
  have hsuppP : 0 < volume (Function.support p) := by
    have := (integral_pos_iff_support_of_nonneg_ae hp0 hp).1 (by rw [hp1]; norm_num)
    exact this
  have hpos : ∀ x, 0 < f x := by
    intro x
    rw [hfx, integral_pos_iff_support_of_nonneg_ae _ (hint_t G Bv hGc hGM x)]
    · have : Function.support (fun t => p t * G (x - t)) = Function.support p := by
        ext t; simp [(hGpos (x - t)).ne']
      rw [this]; exact hsuppP
    · filter_upwards [hp0] with t ht
      exact mul_nonneg ht (hGpos _).le
  have hle : ∀ x, f x ≤ Bv := by
    intro x
    rw [hfx]
    have := integral_mono_ae (hint_t G Bv hGc hGM x) (hp.mul_const Bv)
      (by filter_upwards [hp0] with t ht; exact mul_le_mul_of_nonneg_left (hGle _) ht)
    rw [integral_mul_const, hp1, one_mul] at this
    exact this
  refine ⟨hfc, hfi, hpos, hle, hf1, ?_⟩
  set K := |R| + |m| with hK
  have hK0 : 0 ≤ K := by positivity
  have habs : ∀ x t, |t| ≤ R → |x - t - m| ≤ |x| + K := by
    intro x t ht
    have h1 : |x - t - m| ≤ |x - t| + |m| := abs_sub _ _
    have h2 : |x - t| ≤ |x| + |t| := abs_sub _ _
    have h3 : R ≤ |R| := le_abs_self R
    linarith
  have habs2 : ∀ x t, |t| ≤ R → |x| ≤ |x - t - m| + K := by
    intro x t ht
    have h1 : |x| ≤ |x - t - m| + |t + m| := by
      have := abs_add_le (x - t - m) (t + m)
      have e : x - t - m + (t + m) = x := by ring
      rw [e] at this; exact this
    have h2 : |t + m| ≤ |t| + |m| := abs_add_le _ _
    have h3 : R ≤ |R| := le_abs_self R
    linarith
  -- lower bound
  have hlow : ∀ x, Bv * Real.exp (-(|x| + K) ^ 2 / (2 * v)) ≤ f x := by
    intro x
    rw [hfx]
    have hc : Continuous (fun z : ℝ => Bv * Real.exp (-(|x| + K) ^ 2 / (2 * v))) := continuous_const
    have := integral_mono_ae (hp.mul_const (Bv * Real.exp (-(|x| + K) ^ 2 / (2 * v))))
      (hint_t G Bv hGc hGM x) (by
        filter_upwards [hp0, hsupp] with t ht hts
        by_cases hpt : p t = 0
        · simp [hpt]
        · have htR : |t| ≤ R := by
            by_contra hc; exact hpt (hts (lt_of_not_ge hc))
          refine mul_le_mul_of_nonneg_left ?_ ht
          rw [hGf]
          refine mul_le_mul_of_nonneg_left ?_ hBv0.le
          apply Real.exp_le_exp.2
          have h1 := habs x t htR
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          rw [neg_div, neg_div, neg_le_neg_iff, sub_sub]
          have e : x - (t + m) = x - t - m := by ring
          rw [e]
          exact div_le_div_of_nonneg_right h2 (by positivity))
    rw [integral_mul_const, hp1, one_mul] at this
    exact this
  -- the dominating kernel
  set H : ℝ → ℝ := fun z => Bv * (8 * v + 8 * K ^ 2) * Real.exp (-(z - m) ^ 2 / (4 * v)) with hHd
  have hHc : Continuous H := by rw [hHd]; fun_prop
  have hHM : ∀ z, |H z| ≤ Bv * (8 * v + 8 * K ^ 2) := by
    intro z
    have e1 : Real.exp (-(z - m) ^ 2 / (4 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (z - m) ^ 2 / (4 * v) := by positivity
      rw [neg_div]; linarith
    rw [abs_of_nonneg (by positivity)]
    have : 0 ≤ Bv * (8 * v + 8 * K ^ 2) := by positivity
    calc Bv * (8 * v + 8 * K ^ 2) * Real.exp (-(z - m) ^ 2 / (4 * v))
        ≤ Bv * (8 * v + 8 * K ^ 2) * 1 := mul_le_mul_of_nonneg_left e1 this
      _ = _ := by ring
  have hHi : Integrable H := by
    have h0 := (integrable_exp_neg_mul_sq (b := 1 / (4 * v)) (by positivity)).comp_sub_right m
    have : (fun z => Real.exp (-(z - m) ^ 2 / (4 * v))) =
        (fun z => Real.exp (-(1 / (4 * v)) * (z - m) ^ 2)) := by
      funext z; congr 1; ring
    rw [hHd]
    have h1 := h0.const_mul (Bv * (8 * v + 8 * K ^ 2))
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp only
    congr 2; ring
  have hmom : ∀ x, f x * (|x| + K) ^ 2 ≤ (p ⋆ H) x := by
    intro x
    rw [hfx, hconv H, ← integral_mul_const]
    refine integral_mono_ae ((hint_t G Bv hGc hGM x).mul_const _)
      (hint_t H _ hHc hHM x) ?_
    filter_upwards [hp0, hsupp] with t ht hts
    by_cases hpt : p t = 0
    · simp [hpt]
    · have htR : |t| ≤ R := by
        by_contra hc; exact hpt (hts (lt_of_not_ge hc))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht
      have h1 := habs2 x t htR
      set a := |x - t - m|
      have ha0 : 0 ≤ a := abs_nonneg _
      have hsq : (|x| + K) ^ 2 ≤ 2 * a ^ 2 + 8 * K ^ 2 := by
        have : |x| + K ≤ a + 2 * K := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) this 2
        nlinarith [sq_nonneg (a - 2 * K)]
      have ha2 : a ^ 2 = (x - t - m) ^ 2 := sq_abs _
      rw [hGf]
      simp only [hHd]
      have hg := gauss_aux ((x - t - m) ^ 2) v (8 * K ^ 2) hv0 (sq_nonneg _) (by positivity)
      have e : x - t - m = x - t - m := rfl
      calc Bv * Real.exp (-(x - t - m) ^ 2 / (2 * v)) * (|x| + K) ^ 2
          ≤ Bv * Real.exp (-(x - t - m) ^ 2 / (2 * v)) * (2 * (x - t - m) ^ 2 + 8 * K ^ 2) := by
            rw [← ha2]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = Bv * (Real.exp (-(x - t - m) ^ 2 / (2 * v)) * (2 * (x - t - m) ^ 2 + 8 * K ^ 2)) := by
            ring
        _ ≤ Bv * ((8 * v + 8 * K ^ 2) * Real.exp (-(x - t - m) ^ 2 / (4 * v))) := by
            refine mul_le_mul_of_nonneg_left ?_ hBv0.le
            have e1 : -(x - t - m) ^ 2 / (2 * v) = -((x - t - m) ^ 2) / (2 * ↑v) := by ring
            have e2 : -(x - t - m) ^ 2 / (4 * v) = -((x - t - m) ^ 2) / (4 * ↑v) := by ring
            rw [e1, e2]; exact hg
        _ = Bv * (8 * ↑v + 8 * K ^ 2) * Real.exp (-(x - t - m) ^ 2 / (4 * ↑v)) := by ring
  have hpH : Integrable (p ⋆ H) := hp.integrable_convolution _ hHi
  refine Integrable.mono' ((hfi.const_mul |Real.log Bv|).add (hpH.div_const (2 * v)))
    (hfc.mul (hfc.log fun x => (hpos x).ne')).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hfx0 := hpos x
  have l1 : Real.log (f x) ≤ Real.log Bv := Real.log_le_log hfx0 (hle x)
  have l2 : Real.log Bv - (|x| + K) ^ 2 / (2 * v) ≤ Real.log (f x) := by
    have := Real.log_le_log (by positivity) (hlow x)
    rw [Real.log_mul hBv0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [neg_div] at this; linarith
  have l3 : |Real.log (f x)| ≤ |Real.log Bv| + (|x| + K) ^ 2 / (2 * v) := by
    have : 0 ≤ (|x| + K) ^ 2 / (2 * v) := by positivity
    rw [abs_le]; constructor
    · have := neg_abs_le (Real.log Bv); linarith
    · have := le_abs_self (Real.log Bv); linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfx0]
  have h4 := hmom x
  calc f x * |Real.log (f x)| ≤ f x * (|Real.log Bv| + (|x| + K) ^ 2 / (2 * v)) :=
        mul_le_mul_of_nonneg_left l3 hfx0.le
    _ = |Real.log Bv| * f x + f x * (|x| + K) ^ 2 / (2 * v) := by ring
    _ ≤ |Real.log Bv| * f x + (p ⋆ H) x / (2 * v) := by
        gcongr


end OMA.S_mo_297662

open OMA.S_mo_297662

theorem OMA.solution : type_of% @OMA.S_mo_297662.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg hf1 hg1 hff hgg hfg hchi hpos
    exact key12 f g hf hg hf1 hg1 hff hgg hfg hchi
      (by filter_upwards [hpos] with x hx; exact Or.inr hx)
  · intro f g m hm hf hg hf1 hg1 hff hgg hfg hsq hpos
    exact part2 f g m hm hf hg hf1 hg1 hff hgg hfg hsq hpos
  · intro p R v m hp hp0 hp1 hsupp hv f
    obtain ⟨hfc, hfi, hpos, hle, hf1, hlog⟩ := partB p R v m hp hp0 hp1 hsupp hv
    exact partA f _ hfc hfi hpos hle hf1 hlog
