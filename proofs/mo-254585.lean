import OMAStatements.S_mo_254585

namespace MO254585Proof
open Set MeasureTheory Filter Topology OMA.S_mo_254585
open scoped unitInterval

noncomputable section

lemma mink (a b d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Real.sqrt ((a + d) ^ 2 + b ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + d := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)
  have h2 : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨by positivity, ?_⟩
  nlinarith

def v0 : H1Data := ⟨(0, 0), fun φ _ _ _ => by
  have h1 : (∫ t : I, ((0 : L2) : I → ℝ) t * deriv φ t) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with t ht
      simp [ht]
  have h2 : (∫ t : I, ((0 : L2) : I → ℝ) t * φ t) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with t ht
      simp [ht]
  simp only [h1, h2, neg_zero]⟩

lemma residual_nonneg (l : ℝ) (f : L2) (v : H1Data) : 0 ≤ residual l f v := Real.sqrt_nonneg _

lemma bdd (l : ℝ) (f : L2) : BddBelow (range (residual l f)) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact residual_nonneg l f v⟩

lemma side_le (l : ℝ) (f : L2) (v : H1Data) : side l f ≤ residual l f v :=
  csInf_le (bdd l f) ⟨v, rfl⟩

lemma side_nonneg (l : ℝ) (f : L2) : 0 ≤ side l f :=
  le_csInf ⟨_, ⟨v0, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact residual_nonneg l f v)

lemma le_side {l c : ℝ} {f : L2} (h : ∀ v, c ≤ residual l f v) : c ≤ side l f :=
  le_csInf ⟨_, ⟨v0, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact h v)

lemma residual_shift (l : ℝ) (hl : 0 ≤ l) (f g : L2) (v : H1Data) :
    residual l g v ≤ residual l f v + Real.sqrt l * ‖f - g‖ := by
  unfold OMA.S_mo_254585.residual
  have hA : Real.sqrt l * ‖v.1.1 - g‖ ≤ Real.sqrt l * ‖v.1.1 - f‖ + Real.sqrt l * ‖f - g‖ := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc ‖v.1.1 - g‖ = ‖(v.1.1 - f) + (f - g)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  calc Real.sqrt ((Real.sqrt l * ‖v.1.1 - g‖) ^ 2 + ((Real.sqrt l)⁻¹ * ‖v.1.2‖) ^ 2)
      ≤ Real.sqrt ((Real.sqrt l * ‖v.1.1 - f‖ + Real.sqrt l * ‖f - g‖) ^ 2 +
          ((Real.sqrt l)⁻¹ * ‖v.1.2‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : 0 ≤ Real.sqrt l * ‖v.1.1 - g‖ := by positivity
        nlinarith
    _ ≤ _ := mink _ _ _ (by positivity) (by positivity)

lemma side_shift (l : ℝ) (hl : 0 ≤ l) (f g : L2) :
    side l g ≤ side l f + Real.sqrt l * ‖f - g‖ := by
  have : side l g - Real.sqrt l * ‖f - g‖ ≤ side l f :=
    le_side fun v => by linarith [side_le l g v, residual_shift l hl f g v]
  linarith

/-- the scaling factor between two lengths -/
def K (l l' : ℝ) : ℝ := max (l' / l) (l / l')

lemma residual_scale {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (f : L2) (v : H1Data) :
    residual l' f v ≤ Real.sqrt (K l l') * residual l f v := by
  unfold OMA.S_mo_254585.residual
  rw [← Real.sqrt_mul (show (0 : ℝ) ≤ K l l' from le_max_of_le_left (by positivity))]
  apply Real.sqrt_le_sqrt
  set a := ‖v.1.1 - f‖
  set b := ‖v.1.2‖
  have e1 : ∀ m : ℝ, 0 < m → (Real.sqrt m * a) ^ 2 + ((Real.sqrt m)⁻¹ * b) ^ 2 = m * a ^ 2 + b ^ 2 / m := by
    intro m hm
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hm.le]; ring
  rw [e1 l' hl', e1 l hl]
  have k1 : l' / l ≤ K l l' := le_max_left _ _
  have k2 : l / l' ≤ K l l' := le_max_right _ _
  have k1' : l' ≤ K l l' * l := by rwa [div_le_iff₀ hl] at k1
  have k2' : 1 / l' ≤ K l l' / l := by
    rw [div_le_div_iff₀ hl' hl]; rw [div_le_iff₀ hl'] at k2; linarith
  have ha : 0 ≤ a ^ 2 := sq_nonneg _
  have hb : 0 ≤ b ^ 2 := sq_nonneg _
  have : b ^ 2 / l' ≤ K l l' * (b ^ 2 / l) := by
    have := mul_le_mul_of_nonneg_left k2' hb
    calc b ^ 2 / l' = b ^ 2 * (1 / l') := by ring
      _ ≤ b ^ 2 * (K l l' / l) := this
      _ = _ := by ring
  nlinarith

lemma side_scale {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (f : L2) :
    side l' f ≤ Real.sqrt (K l l') * side l f := by
  have hK : 0 < Real.sqrt (K l l') :=
    Real.sqrt_pos.2 (lt_max_of_lt_left (div_pos hl' hl))
  have : side l' f / Real.sqrt (K l l') ≤ side l f :=
    le_side fun v => by
      rw [div_le_iff₀ hK]
      linarith [side_le l' f v, residual_scale hl hl' f v, mul_comm (Real.sqrt (K l l')) (residual l f v)]
  rwa [div_le_iff₀ hK, mul_comm] at this

lemma K_tendsto {α : Type*} {F : Filter α} {l0 : ℝ} (hl0 : 0 < l0) {l : α → ℝ}
    (hl : Tendsto l F (𝓝 l0)) : Tendsto (fun a => Real.sqrt (K l0 (l a))) F (𝓝 1) := by
  have h := ((hl.div_const l0).max ((tendsto_const_nhds (x := l0)).div hl hl0.ne')).sqrt
  simpa [K, div_self hl0.ne'] using h

lemma side_tendsto {α : Type*} {F : Filter α} {l0 : ℝ} (hl0 : 0 < l0) {g0 : L2}
    {l : α → ℝ} {g : α → L2} (hl : Tendsto l F (𝓝 l0)) (hg : Tendsto g F (𝓝 g0))
    (hpos : ∀ᶠ a in F, 0 < l a) :
    Tendsto (fun a => side (l a) (g a)) F (𝓝 (side l0 g0)) := by
  have hK := K_tendsto hl0 hl
  have hn : Tendsto (fun a => ‖g0 - g a‖) F (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hg)
    simpa [norm_sub_rev] using this
  -- upper bound
  have hU : Tendsto (fun a => Real.sqrt (K l0 (l a)) * (side l0 g0 + Real.sqrt l0 * ‖g0 - g a‖))
      F (𝓝 (side l0 g0)) := by
    simpa using hK.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hn))
  have hL : Tendsto (fun a => side l0 g0 / Real.sqrt (K l0 (l a)) - Real.sqrt (l a) * ‖g0 - g a‖)
      F (𝓝 (side l0 g0)) := by
    simpa using (tendsto_const_nhds.div hK one_ne_zero).sub (hl.sqrt.mul hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [hpos] with a ha
    -- side l0 g0 ≤ √K (side (l a) g0) ≤ √K (side (l a) (g a) + √(l a) ‖g a - g0‖)
    have hK' : 0 < Real.sqrt (K (l a) l0) := Real.sqrt_pos.2 (lt_max_of_lt_left (div_pos hl0 ha))
    have hKeq : K (l a) l0 = K l0 (l a) := by unfold K; rw [max_comm]
    have s1 := side_scale ha hl0 g0
    have s2 := side_shift (l a) ha.le (g a) g0
    rw [hKeq] at s1 hK'
    rw [norm_sub_rev] at s2
    rw [sub_le_iff_le_add, div_le_iff₀ hK']
    nlinarith [side_nonneg (l a) (g a), Real.sqrt_nonneg (l a), norm_nonneg (g0 - g a)]
  · filter_upwards [hpos] with a ha
    have s1 := side_scale hl0 ha (g a)
    have s2 := side_shift l0 hl0.le g0 (g a)
    have hK0 : 0 ≤ Real.sqrt (K l0 (l a)) := Real.sqrt_nonneg _
    nlinarith

lemma left_cont (f : C(I, ℝ)) : Continuous (leftDatum f) := by
  let G : C(Split × I, ℝ) := ⟨fun p => f (Set.Icc.convexComb 0 (unitPoint p.1) p.2), by
    refine f.continuous.comp (Continuous.subtype_mk ?_ _)
    simp only [Set.Icc.coe_convexComb, unitPoint, Set.Icc.coe_zero]
    fun_prop⟩
  have : leftDatum f = (ContinuousMap.toLp 2 volume ℝ) ∘ G.curry := by funext x; rfl
  rw [this]
  exact (ContinuousMap.toLp 2 volume ℝ).continuous.comp G.curry.continuous

lemma right_cont (f : C(I, ℝ)) : Continuous (rightDatum f) := by
  let G : C(Split × I, ℝ) := ⟨fun p => f (Set.Icc.convexComb (unitPoint p.1) 1 p.2), by
    refine f.continuous.comp (Continuous.subtype_mk ?_ _)
    simp only [Set.Icc.coe_convexComb, unitPoint, Set.Icc.coe_one]
    fun_prop⟩
  have : rightDatum f = (ContinuousMap.toLp 2 volume ℝ) ∘ G.curry := by funext x; rfl
  rw [this]
  exact (ContinuousMap.toLp 2 volume ℝ).continuous.comp G.curry.continuous

end

end MO254585Proof

open MO254585Proof in
theorem OMA.solution : type_of% @OMA.S_mo_254585.main := by
  intro f _
  unfold OMA.S_mo_254585.minimumEnergy
  rw [continuous_iff_continuousAt]
  intro x
  have hx0 : (0 : ℝ) < x := x.2.1
  have hx1 : (0 : ℝ) < 1 - x := by have := x.2.2; linarith
  have hc : Continuous (fun y : OMA.S_mo_254585.Split => (y : ℝ)) := continuous_subtype_val
  have t1 := side_tendsto hx0 (hc.tendsto x) ((left_cont f).tendsto x)
    (Filter.Eventually.of_forall fun y => y.2.1)
  have t2 := side_tendsto hx1 ((continuous_const.sub hc).tendsto x) ((right_cont f).tendsto x)
    (Filter.Eventually.of_forall fun y => by
      have := y.2.2; show (0 : ℝ) < 1 - (y : ℝ); linarith)
  exact (t1.pow 2).add (t2.pow 2)
