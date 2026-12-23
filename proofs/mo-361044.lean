import OMAStatements.S_mo_361044

/-!
# Smoothing by interval constraints

At each point, minimize the slope needed for a cone to meet
every interval [f(a)-η,f(a)+η]. The lower cone envelope realizes all of these
pointwise minima simultaneously. In the pair formula for the minimum, a
positive numerator forces a total distance of at least 2η/L, where L bounds
the original slope at the center. This gives the variation estimate.
-/

-- Credit: @er3s56
namespace MetricIntervalSmoothing

open scoped ENNReal
open OMA.S_mo_361044

noncomputable section

variable {X : Type} [MetricSpace X]

structure Data (X : Type) [MetricSpace X] where
  f : X → ℝ
  cont : Continuous f
  bounds : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1
  eta : ℝ
  pos : 0 < eta

private def span (x : X) (p : X × X) : ℝ := dist x p.1 + dist x p.2

private lemma span_nonneg (x : X) (p : X × X) : 0 ≤ span x p :=
  add_nonneg dist_nonneg dist_nonneg

namespace Data

variable (D : Data X)

private def gap (p : X × X) : ℝ := D.f p.1 - D.f p.2 - 2 * D.eta

private def rate (x : X) : ℝ := ⨆ p : X × X, D.gap p / span x p

private lemma gap_le_one (p : X × X) : D.gap p ≤ 1 := by
  unfold gap
  linarith [(D.bounds p.1).2, (D.bounds p.2).1, D.pos]

/-- Continuity is needed only to bound the positive quotients near x. -/
private lemma quotient_bdd (x : X) :
    BddAbove (Set.range (fun p : X × X => D.gap p / span x p)) := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (D.cont.continuousAt (x := x)) D.eta D.pos
  refine ⟨1 / δ, ?_⟩
  rintro _ ⟨p, rfl⟩
  apply div_le_of_le_mul₀ (span_nonneg x p) (by positivity)
  by_cases h : span x p < δ
  · have ha : dist p.1 x < δ := by
      rw [dist_comm]
      dsimp [span] at h
      linarith [dist_nonneg (x := x) (y := p.2)]
    have hb : dist p.2 x < δ := by
      rw [dist_comm]
      dsimp [span] at h
      linarith [dist_nonneg (x := x) (y := p.1)]
    have h₁ := hnear ha
    have h₂ := hnear hb
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    exact (show D.gap p ≤ 0 by unfold gap; linarith [h₁.2, h₂.1]).trans
      (mul_nonneg (by positivity) (span_nonneg x p))
  · have hs : 1 / δ * δ ≤ 1 / δ * span x p :=
      mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)
    exact (D.gap_le_one p).trans (by simpa [ne_of_gt hδ] using hs)

private lemma rate_nonneg (x : X) : 0 ≤ D.rate x := by
  have h := le_ciSup (D.quotient_bdd x) (x,x)
  simpa [rate, span, gap] using h

private lemma gap_le_rate (x : X) (p : X × X) : D.gap p ≤ D.rate x * span x p := by
  rcases (span_nonneg x p).eq_or_lt with hz | hp
  · have ha : dist x p.1 = 0 := by
      dsimp [span] at hz
      linarith [dist_nonneg (x := x) (y := p.1), dist_nonneg (x := x) (y := p.2)]
    have hb : dist x p.2 = 0 := by
      dsimp [span] at hz
      linarith [dist_nonneg (x := x) (y := p.1), dist_nonneg (x := x) (y := p.2)]
    rw [← hz, mul_zero]
    simp only [gap, ← dist_eq_zero.mp ha, ← dist_eq_zero.mp hb, sub_self]
    linarith [D.pos]
  · exact (div_le_iff₀ hp).mp (le_ciSup (D.quotient_bdd x) p)

variable [Nonempty X]

private lemma rate_le (x : X) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ p, D.gap p ≤ k * span x p) : D.rate x ≤ k :=
  ciSup_le fun p => div_le_of_le_mul₀ (span_nonneg x p) hk (h p)

private def envelope (x : X) : ℝ := ⨆ a, D.f a - D.eta - D.rate x * dist x a

omit [Nonempty X] in
private lemma lower_le (x a : X) :
    D.f a - D.eta - D.rate x * dist x a ≤ D.envelope x := by
  apply le_ciSup (c := a)
  refine ⟨1, ?_⟩
  rintro _ ⟨b, rfl⟩
  linarith [(D.bounds b).2, D.pos, mul_nonneg (D.rate_nonneg x) (dist_nonneg (x := x) (y := b))]

private lemma le_upper (x b : X) :
    D.envelope x ≤ D.f b + D.eta + D.rate x * dist x b := by
  apply ciSup_le
  intro a
  have h := D.gap_le_rate x (a,b)
  dsimp [gap, span] at h
  linarith

private lemma in_interval (x : X) :
    D.f x - D.eta ≤ D.envelope x ∧ D.envelope x ≤ D.f x + D.eta := by
  constructor
  · simpa using D.lower_le x x
  · simpa using D.le_upper x x

/-- For positive rate, the two bounding envelopes meet, including on a
noncompact space where the supremum of pair quotients need not be attained. -/
private lemma le_envelope (x : X) (hr : 0 < D.rate x) (z : ℝ)
    (hz : ∀ b, z ≤ D.f b + D.eta + D.rate x * dist x b) : z ≤ D.envelope x := by
  by_contra! h
  -- A uniform slack lets us scale down the rate because every gap is at most one.
  have hs : 0 < z - D.envelope x := sub_pos.mpr h
  have hp : 0 < 1 + (z - D.envelope x) := by positivity
  have hsmall : D.rate x ≤ D.rate x / (1 + (z - D.envelope x)) := by
    apply D.rate_le x _ (by positivity)
    intro p
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    have slack : D.gap p + (z - D.envelope x) ≤ D.rate x * span x p := by
      have ha := D.lower_le x p.1
      have hb := hz p.2
      dsimp [gap, span]
      linarith
    rw [mul_add, mul_one]
    exact le_trans (add_le_add_right (mul_le_of_le_one_left hs.le (D.gap_le_one p)) _) slack
  rw [le_div_iff₀ hp, mul_add, mul_one] at hsmall
  linarith [mul_pos hr hs]

private lemma pair_abs (x y : X) (hxy : D.rate x ≤ D.rate y) :
    |D.envelope x - D.envelope y| ≤ D.rate x * dist x y := by
  have move (a : X) : D.rate x * dist x a ≤
      D.rate x * dist x y + D.rate y * dist y a := by
    calc
      _ ≤ D.rate x * (dist x y + dist y a) :=
        mul_le_mul_of_nonneg_left (dist_triangle x y a) (D.rate_nonneg x)
      _ ≤ _ := by
        rw [mul_add]
        linarith [mul_le_mul_of_nonneg_right hxy (dist_nonneg (x := y) (y := a))]
  have hy : D.envelope y ≤ D.envelope x + D.rate x * dist x y := by
    apply ciSup_le
    intro a
    linarith [D.lower_le x a, move a]
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  by_cases hp : 0 < D.rate y
  · have hz : D.envelope x - D.rate x * dist x y ≤ D.envelope y := by
      apply D.le_envelope y hp
      intro b
      linarith [D.le_upper x b, move b]
    linarith
  · have hz : D.rate y = 0 := le_antisymm (le_of_not_gt hp) (D.rate_nonneg y)
    have hx : D.rate x = 0 := le_antisymm (hxy.trans hz.le) (D.rate_nonneg x)
    simp [envelope, hx, hz]

private lemma abs_envelope (x y : X) :
    |D.envelope x - D.envelope y| ≤ D.rate x * dist x y := by
  rcases le_total (D.rate x) (D.rate y) with h | h
  · exact D.pair_abs x y h
  · calc
      _ = |D.envelope y - D.envelope x| := abs_sub_comm _ _
      _ ≤ D.rate y * dist y x := D.pair_abs y x h
      _ ≤ _ := by rw [dist_comm y x]; exact mul_le_mul_of_nonneg_right h dist_nonneg

omit [Nonempty X] in
/-- A finite extended-real slope bounds every secant, including its center. -/
private lemma secant (u : X → ℝ) (x : X) (hu : lipConst u x ≠ ⊤) (a : X) :
    |u x - u a| ≤ (lipConst u x).toReal * dist x a := by
  by_cases h : a = x
  · simp [h]
  · have he : ENNReal.ofReal (|u x - u a| / dist x a) ≤ lipConst u x := by
      exact le_iSup_of_le a (le_iSup_of_le h le_rfl)
    exact (div_le_iff₀ (dist_pos.mpr (Ne.symm h))).mp
      ((ENNReal.ofReal_le_iff_le_toReal hu).mp he)

omit [Nonempty X] in
private lemma through_center {u : X → ℝ} {k : ℝ} (x : X)
    (hc : ∀ a, |u x - u a| ≤ k * dist x a) (p : X × X) :
    u p.1 - u p.2 ≤ k * span x p := by
  have h₁ := (abs_le.mp (hc p.1)).1
  have h₂ := (abs_le.mp (hc p.2)).2
  dsimp [span]
  linarith

private lemma realizes (x : X) : lipConst D.envelope x = ENNReal.ofReal (D.rate x) := by
  have hi : lipConst D.envelope x ≤ ENNReal.ofReal (D.rate x) := by
    apply iSup_le
    intro a
    apply iSup_le
    intro _
    apply ENNReal.ofReal_le_ofReal
    exact div_le_of_le_mul₀ dist_nonneg (D.rate_nonneg x) (D.abs_envelope x a)
  have hfin : lipConst D.envelope x ≠ ⊤ := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  apply le_antisymm hi
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mpr
  apply D.rate_le x _ ENNReal.toReal_nonneg
  intro p
  have h := through_center x (secant D.envelope x hfin) p
  have ha := (D.in_interval p.1).1
  have hb := (D.in_interval p.2).2
  unfold gap
  linarith

private lemma rate_le_original (x : X) (h : lipConst D.f x ≠ ⊤) :
    D.rate x ≤ (lipConst D.f x).toReal := by
  apply D.rate_le x _ ENNReal.toReal_nonneg
  intro p
  have hp := through_center x (secant D.f x h) p
  unfold gap
  linarith [D.pos]

private lemma dominated (x : X) : lipConst D.envelope x ≤ lipConst D.f x := by
  rw [D.realizes]
  by_cases h : lipConst D.f x = ⊤
  · simp [h]
  · exact (ENNReal.ofReal_le_iff_le_toReal h).mpr (D.rate_le_original x h)

/-- With a positive numerator, the two arms from x have total length
at least 2η/k. Shift the center to y in the same pair of constraints. -/
private lemma rate_variation (x y : X) (k : ℝ) (hk : 0 ≤ k) (hy : D.rate y ≤ k)
    (hx : ∀ a, |D.f x - D.f a| ≤ k * dist x a) :
    D.rate x - D.rate y ≤ D.eta⁻¹ * dist x y * k ^ 2 := by
  suffices h : D.rate x ≤ D.rate y + D.eta⁻¹ * dist x y * k ^ 2 by linarith
  have heta := D.pos
  apply D.rate_le x _ (add_nonneg (D.rate_nonneg y) (by positivity))
  intro p
  by_cases hg : 0 < D.gap p
  · have hn := through_center x hx p
    have hcut : 2 * D.eta ≤ k * span x p := by
      dsimp [gap] at hg
      linarith
    have hbase : 2 * k * D.eta ≤ k ^ 2 * span x p := by
      nlinarith [mul_le_mul_of_nonneg_left hcut hk]
    have hscale : 2 * D.rate y ≤ D.eta⁻¹ * k ^ 2 * span x p := calc
      _ ≤ 2 * k := by linarith
      _ ≤ k ^ 2 * span x p / D.eta := (le_div_iff₀ heta).mpr hbase
      _ = _ := by ring
    have hdist : span y p ≤ span x p + 2 * dist x y := by
      dsimp [span]
      linarith [dist_triangle_left y p.1 x, dist_triangle_left y p.2 x]
    have hc := mul_le_mul_of_nonneg_left hdist (D.rate_nonneg y)
    have hs := mul_le_mul_of_nonneg_right hscale (dist_nonneg (x := x) (y := y))
    nlinarith [D.gap_le_rate y p]
  · exact (le_of_not_gt hg).trans
      (mul_nonneg (add_nonneg (D.rate_nonneg y) (by positivity)) (span_nonneg x p))

private lemma smooth (x y : X) :
    max (lipConst D.envelope x - lipConst D.envelope y)
        (lipConst D.envelope y - lipConst D.envelope x) ≤
      ENNReal.ofReal (D.eta⁻¹ * dist x y) * (max (lipConst D.f x) (lipConst D.f y)) ^ 2 := by
  by_cases heq : x = y
  · subst y
    simp
  have hd : 0 < D.eta⁻¹ * dist x y := mul_pos (inv_pos.mpr D.pos) (dist_pos.mpr heq)
  let M := max (lipConst D.f x) (lipConst D.f y)
  change _ ≤ ENNReal.ofReal (D.eta⁻¹ * dist x y) * M ^ 2
  by_cases htop : M = ⊤
  · simp [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne']
  have hx : lipConst D.f x ≤ M := le_max_left _ _
  have hy : lipConst D.f y ≤ M := le_max_right _ _
  have hxf : lipConst D.f x ≠ ⊤ := (hx.trans_lt (lt_top_iff_ne_top.mpr htop)).ne
  have hyf : lipConst D.f y ≠ ⊤ := (hy.trans_lt (lt_top_iff_ne_top.mpr htop)).ne
  have hxr := ENNReal.toReal_mono htop hx
  have hyr := ENNReal.toReal_mono htop hy
  have hp (z : X) (hf : lipConst D.f z ≠ ⊤) (hz : (lipConst D.f z).toReal ≤ M.toReal) (a : X) :
      |D.f z - D.f a| ≤ M.toReal * dist z a :=
    (secant D.f z hf a).trans (mul_le_mul_of_nonneg_right hz dist_nonneg)
  have hvxy := D.rate_variation x y M.toReal ENNReal.toReal_nonneg
    ((D.rate_le_original y hyf).trans hyr) (hp x hxf hxr)
  have hvyx := D.rate_variation y x M.toReal ENNReal.toReal_nonneg
    ((D.rate_le_original x hxf).trans hxr) (hp y hyf hyr)
  rw [dist_comm y x] at hvyx
  rw [D.realizes x, D.realizes y, ← ENNReal.ofReal_sub _ (D.rate_nonneg y),
    ← ENNReal.ofReal_sub _ (D.rate_nonneg x)]
  have hR : ENNReal.ofReal (D.eta⁻¹ * dist x y * M.toReal ^ 2) =
      ENNReal.ofReal (D.eta⁻¹ * dist x y) * M ^ 2 := by
    rw [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htop]
  rw [← hR]
  exact max_le (ENNReal.ofReal_le_ofReal hvxy) (ENNReal.ofReal_le_ofReal hvyx)

end Data

end
end MetricIntervalSmoothing

/-- The interval envelope solves the metric smoothing problem. -/
theorem OMA.solution : type_of% @OMA.S_mo_361044.main := by
  intro X inst f hf hfI η hη
  classical
  by_cases hX : Nonempty X
  · let _ := hX
    let D : MetricIntervalSmoothing.Data X := ⟨f, hf, hfI, η, hη⟩
    let h : X → ℝ := fun x => (D.envelope x - f x) / η
    have identify : (fun x => f x + η * h x) = D.envelope := by
      funext x
      dsimp [h]
      field_simp [hη.ne']
      ring
    refine ⟨h, ?_, ?_, ?_⟩
    · intro x
      have hi : f x - η ≤ D.envelope x ∧ D.envelope x ≤ f x + η := D.in_interval x
      exact ⟨(le_div_iff₀ hη).mpr (by linarith [hi.1]),
        (div_le_iff₀ hη).mpr (by linarith [hi.2])⟩
    · rw [identify]
      exact D.dominated
    · rw [identify]
      exact fun x y _ => D.smooth x y
  · exact ⟨fun _ => 0, fun x => (hX ⟨x⟩).elim, fun x => (hX ⟨x⟩).elim,
      fun x => (hX ⟨x⟩).elim⟩
