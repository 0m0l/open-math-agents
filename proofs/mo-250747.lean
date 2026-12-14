import OMAStatements.S_mo_250747
import Mathlib

open Filter Topology OMA.S_mo_250747

namespace P_mo_250747

/-- `(x - c) / |x - c|^3`. -/
noncomputable def T (c x : ℝ) : ℝ := (x - c) / |x - c| ^ 3

lemma T_right {c x : ℝ} (hx : c < x) : T c x = ((x - c) ^ 2)⁻¹ := by
  have h : 0 < x - c := sub_pos.2 hx
  rw [T, abs_of_pos h]
  field_simp

lemma T_left {c x : ℝ} (hx : x < c) : T c x = -((x - c) ^ 2)⁻¹ := by
  have h : x - c < 0 := sub_neg.2 hx
  rw [T, abs_of_neg h]
  have h' : x - c ≠ 0 := h.ne
  field_simp

lemma T_anti {c x y : ℝ} (hxy : x < y) (h : y < c ∨ c < x) : T c y ≤ T c x := by
  rcases h with h | h
  · rw [T_left h, T_left (hxy.trans h)]
    have h1 : 0 < (y - c) ^ 2 := by nlinarith
    have h2 : (y - c) ^ 2 ≤ (x - c) ^ 2 := by nlinarith
    have := inv_anti₀ h1 h2
    linarith
  · rw [T_right h, T_right (h.trans hxy)]
    have h1 : 0 < (x - c) ^ 2 := by nlinarith
    have h2 : (x - c) ^ 2 ≤ (y - c) ^ 2 := by nlinarith
    exact inv_anti₀ h1 h2

lemma T_ge {c x : ℝ} (hx : x ≤ c - 1) : -1 ≤ T c x := by
  rw [T_left (by linarith)]
  have h1 : 1 ≤ (x - c) ^ 2 := by nlinarith
  have := inv_le_one_of_one_le₀ h1
  linarith

lemma T_le {c x : ℝ} (hx : c + 1 ≤ x) : T c x ≤ 1 := by
  rw [T_right (by linarith)]
  have h1 : 1 ≤ (x - c) ^ 2 := by nlinarith
  exact inv_le_one_of_one_le₀ h1

lemma T_contAt {c x : ℝ} (hx : x ≠ c) : ContinuousAt (T c) x := by
  unfold T
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  have : 0 < |x - c| := abs_pos.2 (sub_ne_zero.2 hx)
  positivity

lemma inv_sq_tendsto (c : ℝ) : Tendsto (fun x : ℝ => ((x - c) ^ 2)⁻¹) (𝓝[≠] c) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun x : ℝ => (x - c) ^ 2) (𝓝 c) (𝓝 ((c - c) ^ 2)) :=
      ((continuous_id.sub continuous_const).pow 2).tendsto c
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : x - c ≠ 0 := sub_ne_zero.2 hx
    show 0 < (x - c) ^ 2
    positivity

lemma T_tendsto_right (c : ℝ) : Tendsto (T c) (𝓝[>] c) atTop := by
  have h := (inv_sq_tendsto c).mono_left (nhdsWithin_mono c (fun x (hx : c < x) => hx.ne'))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (T_right hx).symm

lemma T_tendsto_left (c : ℝ) : Tendsto (T c) (𝓝[<] c) atBot := by
  have h := (inv_sq_tendsto c).mono_left (nhdsWithin_mono c (fun x (hx : x < c) => hx.ne))
  refine (tendsto_neg_atTop_atBot.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (T_left hx).symm

end P_mo_250747

open P_mo_250747 in
theorem OMA.solution : type_of% @OMA.S_mo_250747.main := by
  intro μ h0 h1
  set a : ℝ := -μ with ha
  set b : ℝ := 1 - μ with hb
  have hab : a < b := by rw [ha, hb]; linarith
  set F : ℝ → ℝ := fun x => x - (1 - μ) * T a x - μ * T b x with hF
  have hforce : ∀ x, force μ x = F x := by
    intro x
    simp only [force, hF, T, ha, hb, sub_neg_eq_add]
    ring
  -- continuity away from the masses
  have hcont : ∀ x, x ≠ a → x ≠ b → ContinuousAt F x := by
    intro x hxa hxb
    exact (continuousAt_id.sub (continuousAt_const.mul (T_contAt hxa))).sub
      (continuousAt_const.mul (T_contAt hxb))
  have hcontOn : ∀ s : Set ℝ, (∀ x ∈ s, x ≠ a ∧ x ≠ b) → ContinuousOn F s := by
    intro s hs x hx
    exact (hcont x (hs x hx).1 (hs x hx).2).continuousWithinAt
  -- strict monotonicity on each side
  have hmono : ∀ x y, x < y → (y < a ∨ a < x) → (y < b ∨ b < x) → F x < F y := by
    intro x y hxy h1' h2'
    have e1 := T_anti hxy h1'
    have e2 := T_anti hxy h2'
    simp only [hF]
    nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 - μ),
      mul_le_mul_of_nonneg_left e2 h0.le]
  -- limits at the masses
  have lim_a_left : Tendsto F (𝓝[<] a) atTop := by
    have hc : Tendsto (fun x => x - μ * T b x) (𝓝[<] a) (𝓝 (a - μ * T b a)) :=
      ((continuousAt_id.sub (continuousAt_const.mul (T_contAt hab.ne))).tendsto).mono_left
        nhdsWithin_le_nhds
    have ht := (T_tendsto_left a).const_mul_atBot_of_neg (show -(1 - μ) < 0 by linarith)
    refine (hc.add_atTop ht).congr' (Eventually.of_forall fun x => ?_)
    simp only [hF]; ring
  have lim_a_right : Tendsto F (𝓝[>] a) atBot := by
    have hc : Tendsto (fun x => x - μ * T b x) (𝓝[>] a) (𝓝 (a - μ * T b a)) :=
      ((continuousAt_id.sub (continuousAt_const.mul (T_contAt hab.ne))).tendsto).mono_left
        nhdsWithin_le_nhds
    have ht := (T_tendsto_right a).const_mul_atTop_of_neg (show -(1 - μ) < 0 by linarith)
    refine (hc.add_atBot ht).congr' (Eventually.of_forall fun x => ?_)
    simp only [hF]; ring
  have lim_b_left : Tendsto F (𝓝[<] b) atTop := by
    have hc : Tendsto (fun x => x - (1 - μ) * T a x) (𝓝[<] b) (𝓝 (b - (1 - μ) * T a b)) :=
      ((continuousAt_id.sub (continuousAt_const.mul (T_contAt hab.ne'))).tendsto).mono_left
        nhdsWithin_le_nhds
    have ht := (T_tendsto_left b).const_mul_atBot_of_neg (show -μ < 0 by linarith)
    refine (hc.add_atTop ht).congr' (Eventually.of_forall fun x => ?_)
    simp only [hF]; ring
  have lim_b_right : Tendsto F (𝓝[>] b) atBot := by
    have hc : Tendsto (fun x => x - (1 - μ) * T a x) (𝓝[>] b) (𝓝 (b - (1 - μ) * T a b)) :=
      ((continuousAt_id.sub (continuousAt_const.mul (T_contAt hab.ne'))).tendsto).mono_left
        nhdsWithin_le_nhds
    have ht := (T_tendsto_right b).const_mul_atTop_of_neg (show -μ < 0 by linarith)
    refine (hc.add_atBot ht).congr' (Eventually.of_forall fun x => ?_)
    simp only [hF]; ring
  -- a zero between two points of opposite sign
  have ivt : ∀ l r : ℝ, l ≤ r → (∀ x ∈ Set.Icc l r, x ≠ a ∧ x ≠ b) → F l ≤ 0 → 0 ≤ F r →
      ∃ x ∈ Set.Icc l r, F x = 0 := by
    intro l r hlr hs hl hr
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hlr (hcontOn _ hs) ⟨hl, hr⟩
    exact ⟨x, hx, hfx⟩
  -- the zero left of a
  obtain ⟨p2, hFp2, hp2⟩ := ((lim_a_left.eventually (eventually_gt_atTop 0)).and
    (Ioo_mem_nhdsLT (show a - 1 < a by linarith))).exists
  have hFl : F (a - 2) ≤ 0 := by
    have t1 := T_ge (show a - 2 ≤ a - 1 by linarith)
    have t2 := T_ge (show a - 2 ≤ b - 1 by linarith)
    simp only [hF]
    nlinarith [mul_le_mul_of_nonneg_left t1 (by linarith : (0 : ℝ) ≤ 1 - μ),
      mul_le_mul_of_nonneg_left t2 h0.le]
  obtain ⟨r1, hr1, hFr1⟩ := ivt (a - 2) p2 (by linarith [hp2.1]) (fun x hx =>
    ⟨by linarith [hx.2, hp2.2], by linarith [hx.2, hp2.2]⟩) hFl hFp2.le
  have hr1a : r1 < a := by linarith [hr1.2, hp2.2]
  -- the zero between a and b
  set m := (a + b) / 2 with hm
  obtain ⟨q1, hFq1, hq1⟩ := ((lim_a_right.eventually (eventually_lt_atBot 0)).and
    (Ioo_mem_nhdsGT (show a < m by rw [hm]; linarith))).exists
  obtain ⟨q2, hFq2, hq2⟩ := ((lim_b_left.eventually (eventually_gt_atTop 0)).and
    (Ioo_mem_nhdsLT (show m < b by rw [hm]; linarith))).exists
  obtain ⟨r2, hr2, hFr2⟩ := ivt q1 q2 (by linarith [hq1.2, hq2.1]) (fun x hx =>
    ⟨by linarith [hx.1, hq1.1], by linarith [hx.2, hq2.2]⟩) hFq1.le hFq2.le
  have hr2a : a < r2 := by linarith [hr2.1, hq1.1]
  have hr2b : r2 < b := by linarith [hr2.2, hq2.2]
  -- the zero right of b
  obtain ⟨s1, hFs1, hs1⟩ := ((lim_b_right.eventually (eventually_lt_atBot 0)).and
    (Ioo_mem_nhdsGT (show b < b + 1 by linarith))).exists
  have hFr : 0 ≤ F (b + 2) := by
    have t1 := T_le (show a + 1 ≤ b + 2 by linarith)
    have t2 := T_le (show b + 1 ≤ b + 2 by linarith)
    simp only [hF]
    nlinarith [mul_le_mul_of_nonneg_left t1 (by linarith : (0 : ℝ) ≤ 1 - μ),
      mul_le_mul_of_nonneg_left t2 h0.le]
  obtain ⟨r3, hr3, hFr3⟩ := ivt s1 (b + 2) (by linarith [hs1.2]) (fun x hx =>
    ⟨by linarith [hx.1, hs1.1], by linarith [hx.1, hs1.1]⟩) hFs1.le hFr
  have hr3b : b < r3 := by linarith [hr3.1, hs1.1]
  -- the set is {r1, r2, r3}
  have hset : {x : ℝ | x ≠ -μ ∧ x ≠ 1 - μ ∧ force μ x = 0} = {r1, r2, r3} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hforce]
    constructor
    · rintro ⟨hxa, hxb, hFx⟩
      have hxa' : x ≠ a := hxa
      have hxb' : x ≠ b := hxb
      by_contra hne
      push Not at hne
      obtain ⟨n1, n2, n3⟩ := hne
      rcases lt_or_gt_of_ne hxa' with h | h
      · -- x < a: compare with r1
        rcases lt_or_gt_of_ne n1 with h' | h'
        · have := hmono x r1 h' (Or.inl hr1a) (Or.inl (hr1a.trans hab)); linarith
        · have := hmono r1 x h' (Or.inl h) (Or.inl (h.trans hab)); linarith
      · rcases lt_or_gt_of_ne hxb' with h2 | h2
        · rcases lt_or_gt_of_ne n2 with h' | h'
          · have := hmono x r2 h' (Or.inr h) (Or.inl hr2b); linarith
          · have := hmono r2 x h' (Or.inr hr2a) (Or.inl h2); linarith
        · rcases lt_or_gt_of_ne n3 with h' | h'
          · have := hmono x r3 h' (Or.inr h) (Or.inr h2); linarith
          · have := hmono r3 x h' (Or.inr (hab.trans hr3b)) (Or.inr hr3b); linarith
    · rintro (rfl | rfl | rfl)
      · exact ⟨hr1a.ne, (hr1a.trans hab).ne, hFr1⟩
      · exact ⟨hr2a.ne', hr2b.ne, hFr2⟩
      · exact ⟨(hab.trans hr3b).ne', hr3b.ne', hFr3⟩
  rw [hset, Set.ncard_eq_three]
  exact ⟨r1, r2, r3, (hr1a.trans hr2a).ne, (hr1a.trans (hab.trans hr3b)).ne,
    (hr2b.trans hr3b).ne, rfl⟩
