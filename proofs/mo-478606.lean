import OMAStatements.S_mo_478606
import Mathlib

/-!
A finite part of the curve is extended by closely following a previous arc and inserting
one additional turn. A limiting turn is detected by alternating visits near two points
while staying near the arc between them. The turns are placed so that this relation
recovers the integer parameters and then the midpoint of each dyadic interval.
-/

open Set Filter Function
open scoped Topology

namespace OMA.RigidCurve

private abbrev Plane := ℝ × ℝ

private def axis (t : ℝ) : Plane := (t, 0)

private theorem continuous_axis : Continuous axis := continuous_id.prodMk continuous_const

private def Witness (g : ℝ → Plane) (A B U : Set Plane) : Prop :=
  ∃ u v w : ℝ, u < v ∧ v < w ∧ g u ∈ A ∧ g v ∈ B ∧ g w ∈ A ∧ MapsTo g (Icc u w) U

private def Fold (g : ℝ → Plane) (a b : ℝ) : Prop :=
  ∀ A B U : Set Plane, IsOpen A → IsOpen B → IsOpen U →
    g a ∈ A → g b ∈ B → g '' Icc a b ⊆ U → Witness g A B U

private theorem witness_mono {g : ℝ → Plane} {A B U A' B' U' : Set Plane}
    (h : Witness g A B U) (ha : A ⊆ A') (hb : B ⊆ B') (hu : U ⊆ U') :
    Witness g A' B' U' := by
  obtain ⟨u,v,w,huv,hvw,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨u,v,w,huv,hvw,ha h₁,hb h₂,ha h₃,fun _ ht => hu (h₄ ht)⟩

private def clip (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem continuous_clip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)

private theorem clip_zero {t : ℝ} (h : t ≤ 0) : clip t = 0 := by
  unfold clip
  rw [max_eq_left ((min_le_right _ _).trans h)]

private theorem clip_one {t : ℝ} (h : 1 ≤ t) : clip t = 1 := by
  unfold clip
  rw [min_eq_left h, max_eq_right zero_le_one]

private theorem clip_self {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) : clip t = t := by
  unfold clip
  rw [min_eq_right h', max_eq_right h]

/-- The extension walks back to `L`, proceeds to `b`, repeats the interval from `l`
to `b` in reverse, and then continues forward. -/
private def walk (T L l b t : ℝ) : ℝ :=
  min t T + (L-T)*clip (t-T) + (b-L)*clip (t-T-1) +
    (l-b)*clip (t-T-2) + (T+4-l)*clip (t-T-3) + max 0 (t-T-4)

private theorem continuous_walk (T L l b : ℝ) : Continuous (walk T L l b) := by
  unfold walk clip
  fun_prop

private theorem walk_before {T L l b t : ℝ} (h : t ≤ T) : walk T L l b t = t := by
  unfold walk
  rw [min_eq_left h, clip_zero (by linarith), clip_zero (by linarith),
    clip_zero (by linarith), clip_zero (by linarith), max_eq_left (by linarith)]
  ring

private theorem walk_first {T L l b t : ℝ} (h : T ≤ t) (h' : t ≤ T+1) :
    walk T L l b t = T + (L-T)*(t-T) := by
  unfold walk
  rw [min_eq_right h, clip_self (by linarith) (by linarith), clip_zero (by linarith),
    clip_zero (by linarith), clip_zero (by linarith), max_eq_left (by linarith)]
  ring

private theorem walk_second {T L l b t : ℝ} (h : T+1 ≤ t) (h' : t ≤ T+2) :
    walk T L l b t = L + (b-L)*(t-T-1) := by
  unfold walk
  rw [min_eq_right (by linarith), clip_one (by linarith), clip_self (by linarith) (by linarith),
    clip_zero (by linarith), clip_zero (by linarith), max_eq_left (by linarith)]
  ring

private theorem walk_third {T L l b t : ℝ} (h : T+2 ≤ t) (h' : t ≤ T+3) :
    walk T L l b t = b + (l-b)*(t-T-2) := by
  unfold walk
  rw [min_eq_right (by linarith), clip_one (by linarith), clip_one (by linarith),
    clip_self (by linarith) (by linarith), clip_zero (by linarith), max_eq_left (by linarith)]
  ring

private theorem walk_fourth {T L l b t : ℝ} (h : T+3 ≤ t) (h' : t ≤ T+4) :
    walk T L l b t = l + (T+4-l)*(t-T-3) := by
  unfold walk
  rw [min_eq_right (by linarith), clip_one (by linarith), clip_one (by linarith),
    clip_one (by linarith), clip_self (by linarith) (by linarith), max_eq_left (by linarith)]
  ring

private theorem walk_after {T L l b t : ℝ} (h : T+4 ≤ t) : walk T L l b t = t := by
  unfold walk
  rw [min_eq_right (by linarith), clip_one (by linarith), clip_one (by linarith),
    clip_one (by linarith), clip_one (by linarith), max_eq_right (by linarith)]
  ring

private def moveUp (g : ℝ → ℝ) (hg : Continuous g) : Plane ≃ₜ Plane where
  toFun p := (p.1, p.2 + g p.1)
  invFun p := (p.1, p.2 - g p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

private def moveRight (g : ℝ → ℝ) (hg : Continuous g) : Plane ≃ₜ Plane where
  toFun p := (p.1 + g p.2, p.2)
  invFun p := (p.1 - g p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hg.comp continuous_snd)).prodMk continuous_snd

private theorem axis_near (E : Plane ≃ₜ Plane) {L R ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc L R, ∀ y, |y| ≤ δ →
      dist (E (x,y)) (E (axis x)) ≤ ε := by
  have hu := ((isCompact_Icc (a := L) (b := R)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
    E.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨d,hd,h⟩ := hu ε hε
  refine ⟨min 1 (d/2), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro x hx y hy
  have hy₁ : |y| ≤ 1 := hy.trans (min_le_left _ _)
  apply le_of_lt (h (x,y) ⟨hx, abs_le.mp hy₁⟩ (axis x) ⟨hx, by simp [axis]⟩ ?_)
  change max (dist x x) (dist y 0) < d
  rw [dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
  exact hy.trans_lt ((min_le_right _ _).trans_lt (by linarith))

private theorem realize_walk (E : Plane ≃ₜ Plane) {T L l b ε : ℝ}
    (hL : L ≤ l) (hl : l < b) (hb : b ≤ T) (hε : 0 < ε) :
    ∃ E' : Plane ≃ₜ Plane,
      (∀ t ≤ T, E' (axis t) = E (axis t)) ∧
      (∀ t ≥ T+5, E' (axis t) = E (axis t)) ∧
      (∀ t, dist (E' (axis t)) (E (axis (walk T L l b t))) ≤ ε) := by
  obtain ⟨d,hd,_,hnear⟩ := axis_near E (L := L) (R := T+5) hε
  let p := walk T L l b
  let up : ℝ → ℝ := fun t => d * clip ((t-T)/4)
  let shift : ℝ → ℝ := fun y => p (T+4*y/d) - (T+4*y/d)
  let down : ℝ → ℝ := fun x => -(d * clip (x-T-4))
  have cu : Continuous up := continuous_const.mul (continuous_clip.comp (by fun_prop))
  have cs : Continuous shift := by
    have hc : Continuous (fun y : ℝ => T+4*y/d) := by fun_prop
    exact ((continuous_walk T L l b).comp hc).sub hc
  have cd : Continuous down := (continuous_const.mul (continuous_clip.comp (by fun_prop))).neg
  let E' := ((moveUp up cu).trans (moveRight shift cs)).trans ((moveUp down cd).trans E)
  have hform (t : ℝ) : E' (axis t) = E (t+shift (up t), up t+down (t+shift (up t))) := by
    change E (t + shift (0 + up t), 0 + up t + down (t + shift (0 + up t))) = _
    simp
  have hu0 (t : ℝ) (ht : t ≤ T) : up t = 0 := by
    dsimp [up]
    rw [clip_zero (by linarith), mul_zero]
  have hu1 (t : ℝ) (ht : T+4 ≤ t) : up t = d := by
    dsimp [up]
    rw [clip_one (by linarith), mul_one]
  have hs0 : shift 0 = 0 := by
    dsimp [shift, p]
    rw [mul_zero, zero_div, add_zero, walk_before le_rfl, sub_self]
  have hs1 : shift d = 0 := by
    dsimp [shift, p]
    rw [show 4*d/d = 4 by field_simp, walk_after le_rfl, sub_self]
  have hx (t : ℝ) : t+shift (up t) = p t := by
    by_cases h : t ≤ T
    · rw [hu0 t h, hs0, add_zero]
      exact (walk_before (L := L) (l := l) (b := b) h).symm
    by_cases h' : T+4 ≤ t
    · rw [hu1 t h', hs1, add_zero]
      exact (walk_after (L := L) (l := l) (b := b) h').symm
    dsimp [up, shift]
    rw [clip_self (by linarith) (by linarith)]
    have he : T + 4*(d*((t-T)/4))/d = t := by field_simp; ring
    rw [he]
    ring
  refine ⟨E', ?_, ?_, ?_⟩
  · intro t ht
    rw [hform, hx, show p t = t from walk_before ht, hu0 t ht]
    dsimp [down, axis]
    rw [clip_zero (by linarith), mul_zero, neg_zero, add_zero]
  · intro t ht
    rw [hform, hx, show p t = t from walk_after (by linarith), hu1 t (by linarith)]
    dsimp [down, axis]
    rw [clip_one (by linarith), mul_one, add_neg_cancel]
  · intro t
    by_cases ht : t ≤ T
    · rw [hform, hx, show p t = t from walk_before ht, hu0 t ht]
      dsimp [down, axis]
      rw [clip_zero (by linarith), mul_zero, neg_zero, add_zero, walk_before ht, dist_self]
      exact hε.le
    by_cases ht' : T+5 ≤ t
    · rw [hform, hx, show p t = t from walk_after (by linarith), hu1 t (by linarith)]
      dsimp [down, axis]
      rw [clip_one (by linarith), mul_one, add_neg_cancel, walk_after (show T+4 ≤ t by linarith), dist_self]
      exact hε.le
    rw [hform, hx]
    apply hnear
    · by_cases h₁ : t ≤ T+1
      · rw [show p t = T+(L-T)*(t-T) from walk_first (by linarith) h₁]
        constructor <;> nlinarith [mul_nonneg (show 0 ≤ T-L by linarith) (show 0 ≤ t-T by linarith),
          mul_nonneg (show 0 ≤ T-L by linarith) (show 0 ≤ 1-(t-T) by linarith)]
      by_cases h₂ : t ≤ T+2
      · rw [show p t = L+(b-L)*(t-T-1) from walk_second (by linarith) h₂]
        constructor <;> nlinarith [mul_nonneg (show 0 ≤ b-L by linarith) (show 0 ≤ t-T-1 by linarith),
          mul_nonneg (show 0 ≤ b-L by linarith) (show 0 ≤ 1-(t-T-1) by linarith)]
      by_cases h₃ : t ≤ T+3
      · rw [show p t = b+(l-b)*(t-T-2) from walk_third (by linarith) h₃]
        constructor <;> nlinarith [mul_nonneg (show 0 ≤ b-l by linarith) (show 0 ≤ t-T-2 by linarith),
          mul_nonneg (show 0 ≤ b-l by linarith) (show 0 ≤ 1-(t-T-2) by linarith)]
      by_cases h₄ : t ≤ T+4
      · rw [show p t = l+(T+4-l)*(t-T-3) from walk_fourth (by linarith) h₄]
        constructor <;> nlinarith [mul_nonneg (show 0 ≤ T+4-l by linarith) (show 0 ≤ t-T-3 by linarith),
          mul_nonneg (show 0 ≤ T+4-l by linarith) (show 0 ≤ 1-(t-T-3) by linarith)]
      · rw [show p t = t from walk_after (by linarith)]
        exact ⟨by linarith, by linarith⟩
    · have hclip (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      obtain ⟨h₁,h₂⟩ := hclip ((t-T)/4)
      obtain ⟨h₃,h₄⟩ := hclip (p t-T-4)
      change |d * clip ((t-T)/4) + -(d * clip (p t-T-4))| ≤ d
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hd.le h₁, mul_nonneg hd.le h₃,
        mul_nonneg hd.le (sub_nonneg.mpr h₂), mul_nonneg hd.le (sub_nonneg.mpr h₄)]

private theorem walk_geometry {T L l b : ℝ} (hL : L ≤ l) (hl : l < b) (hb : b ≤ T) :
    let p := walk T L l b
    MonotoneOn p (Iic T) ∧ AntitoneOn p (Icc T (T+1)) ∧
    MonotoneOn p (Icc (T+1) (T+2)) ∧ AntitoneOn p (Icc (T+2) (T+3)) ∧
    MonotoneOn p (Ici (T+3)) ∧ p T = T ∧ p (T+1) = L ∧ p (T+2) = b ∧ p (T+3) = l := by
  dsimp
  have h₄ : MonotoneOn (walk T L l b) (Icc (T+3) (T+4)) := by
    intro x hx y hy hxy
    rw [walk_fourth hx.1 hx.2, walk_fourth hy.1 hy.2]
    gcongr; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, walk_before le_rfl, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rwa [walk_before hx, walk_before hy]
  · intro x hx y hy hxy
    rw [walk_first hx.1 hx.2, walk_first hy.1 hy.2]
    nlinarith [mul_nonneg (show 0 ≤ T-L by linarith) (sub_nonneg.mpr hxy)]
  · intro x hx y hy hxy
    rw [walk_second hx.1 hx.2, walk_second hy.1 hy.2]
    gcongr; linarith
  · intro x hx y hy hxy
    rw [walk_third hx.1 hx.2, walk_third hy.1 hy.2]
    nlinarith [mul_nonneg (show 0 ≤ b-l by linarith) (sub_nonneg.mpr hxy)]
  · intro x hx y hy hxy
    by_cases h : y ≤ T+4
    · exact h₄ ⟨hx,hxy.trans h⟩ ⟨hy,h⟩ hxy
    rw [walk_after (le_of_not_ge h)]
    by_cases hx' : T+4 ≤ x
    · rwa [walk_after hx']
    · have h' := h₄ ⟨hx,le_of_not_ge hx'⟩ ⟨by linarith,le_rfl⟩ (le_of_not_ge hx')
      rw [walk_after le_rfl] at h'
      linarith
  · rw [walk_first (by linarith) le_rfl]; ring
  · rw [walk_second (by linarith) le_rfl]; ring
  · rw [walk_third (by linarith) le_rfl]; ring

/-- An alternating visit either descends to an earlier alternating visit or uses a turn
of the newly inserted interval. -/
private theorem descend_walk {T L l b u v w : ℝ} (hL : L ≤ l) (hl : l < b) (hb : b ≤ T)
    (huv : u < v) (hvw : v < w) (hT : T ∉ Icc u w) (hL' : T+1 ∉ Icc u w)
    (h₁ : walk T L l b u ≠ walk T L l b v) (h₂ : walk T L l b w ≠ walk T L l b v) :
    let p := walk T L l b
    (p u < p v ∧ p v < p w) ∨ (p w < p v ∧ p v < p u) ∨
    (b ∈ p '' Icc u w ∧ p v ∈ Icc l b ∧ p w ∈ Icc l b ∧ p w < p v) ∨
    (l ∈ p '' Icc u w ∧ p u ∈ Icc l b ∧ p v ∈ Icc l b ∧ p v < p u) := by
  let p := walk T L l b
  change (p u < p v ∧ p v < p w) ∨ (p w < p v ∧ p v < p u) ∨ _
  obtain ⟨m₀,m₁,m₂,m₃,m₄,e₀,e₁,e₂,e₃⟩ := walk_geometry hL hl hb
  change p u ≠ p v at h₁
  change p w ≠ p v at h₂
  have hym (m : MonotoneOn p (Icc u w)) : p u < p v ∧ p v < p w := by
    exact ⟨lt_of_le_of_ne (m ⟨le_rfl,by linarith⟩ ⟨huv.le,hvw.le⟩ huv.le) h₁,
      lt_of_le_of_ne (m ⟨huv.le,hvw.le⟩ ⟨by linarith,le_rfl⟩ hvw.le) h₂.symm⟩
  have hya (m : AntitoneOn p (Icc u w)) : p w < p v ∧ p v < p u := by
    exact ⟨lt_of_le_of_ne (m ⟨huv.le,hvw.le⟩ ⟨by linarith,le_rfl⟩ hvw.le) h₂,
      lt_of_le_of_ne (m ⟨le_rfl,by linarith⟩ ⟨huv.le,hvw.le⟩ huv.le) h₁.symm⟩
  have hT' : w < T ∨ T < u := by
    simp only [mem_Icc, not_and_or, not_le] at hT
    tauto
  have hL'' : w < T+1 ∨ T+1 < u := by
    simp only [mem_Icc, not_and_or, not_le] at hL'
    tauto
  rcases hT' with h | h
  · exact Or.inl (hym (m₀.mono (fun _ hx => hx.2.trans h.le)))
  rcases hL'' with h' | h'
  · exact Or.inr (Or.inl (hya (m₁.mono (fun _ hx => ⟨h.le.trans hx.1,hx.2.trans h'.le⟩))))
  have geL (t : ℝ) (ht : T+2 ≤ t) : l ≤ p t := by
    by_cases h₅ : t ≤ T+3
    · rw [← e₃]; exact m₃ ⟨ht,h₅⟩ ⟨by linarith,le_rfl⟩ h₅
    · rw [← e₃]; exact m₄ self_mem_Ici (le_of_not_ge h₅) (le_of_not_ge h₅)
  have leB (t : ℝ) (ht : T+1 ≤ t) (ht' : t ≤ T+3) : p t ≤ b := by
    rw [← e₂]
    by_cases h₅ : t ≤ T+2
    · exact m₂ ⟨ht,h₅⟩ ⟨by linarith,le_rfl⟩ h₅
    · exact m₃ ⟨le_rfl,by linarith⟩ ⟨le_of_not_ge h₅,ht'⟩ (le_of_not_ge h₅)
  by_cases h₃ : p u < p v
  · by_cases h₄ : p v < p w
    · exact Or.inl ⟨h₃,h₄⟩
    have hpw : p w < p v := lt_of_le_of_ne (le_of_not_gt h₄) h₂
    have hw : T+2 < w := by
      by_contra! h₅
      exact hpw.not_ge (m₂ ⟨by linarith,hvw.le.trans h₅⟩ ⟨by linarith,h₅⟩ hvw.le)
    have hv : v < T+3 := by
      by_contra! h₅
      exact hpw.not_ge (m₄ h₅ (h₅.trans hvw.le) hvw.le)
    have hu : u < T+2 := by
      by_contra! h₅
      exact h₃.not_ge (m₃ ⟨h₅,by linarith⟩ ⟨h₅.trans huv.le,hv.le⟩ huv.le)
    have hwl := geL w hw.le
    have hvb := leB v (by linarith) hv.le
    exact Or.inr (Or.inr (Or.inl ⟨⟨T+2,⟨hu.le,hw.le⟩,e₂⟩,
      ⟨hwl.trans hpw.le,hvb⟩,⟨hwl,hpw.le.trans hvb⟩,hpw⟩))
  · have hpu : p v < p u := lt_of_le_of_ne (le_of_not_gt h₃) h₁.symm
    by_cases h₄ : p w < p v
    · exact Or.inr (Or.inl ⟨h₄,hpu⟩)
    have hpw : p v < p w := lt_of_le_of_ne (le_of_not_gt h₄) h₂.symm
    have hv : T+2 < v := by
      by_contra! h₅
      exact hpu.not_ge (m₂ ⟨h'.le,huv.le.trans h₅⟩ ⟨by linarith,h₅⟩ huv.le)
    have hw : T+3 < w := by
      by_contra! h₅
      exact hpw.not_ge (m₃ ⟨hv.le,hvw.le.trans h₅⟩ ⟨by linarith,h₅⟩ hvw.le)
    have hu : u < T+3 := by
      by_contra! h₅
      exact hpu.not_ge (m₄ h₅ (h₅.trans huv.le) huv.le)
    have hvl := geL v hv.le
    have hub := leB u h'.le hu.le
    exact Or.inr (Or.inr (Or.inr ⟨⟨T+3,⟨hu.le,hw.le⟩,e₃⟩,
      ⟨hvl.trans hpu.le,hub⟩,⟨hvl,hpu.le.trans hub⟩,hpu⟩))

private theorem ascend_walk {T L l b a : ℝ} (hL : L ≤ l) (hl : l < b) (hb : b ≤ T)
    (ha : l ≤ a) (hab : a < b) :
    ∃ u v w, T+1 ≤ u ∧ u < v ∧ v < w ∧ w ≤ T+3 ∧
      walk T L l b u = a ∧ walk T L l b v = b ∧ walk T L l b w = a ∧
      MapsTo (walk T L l b) (Icc u w) (Icc a b) := by
  obtain ⟨_,_,m₂,m₃,_,_,e₁,e₂,e₃⟩ := walk_geometry hL hl hb
  have hc := continuous_walk T L l b
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc (by linarith : T+1 ≤ T+2) hc.continuousOn
    (show a ∈ Icc (walk T L l b (T+1)) (walk T L l b (T+2)) by rw [e₁,e₂]; exact ⟨hL.trans ha,hab.le⟩)
  obtain ⟨w,hw,hew⟩ := intermediate_value_Icc' (by linarith : T+2 ≤ T+3) hc.continuousOn
    (show a ∈ Icc (walk T L l b (T+3)) (walk T L l b (T+2)) by rw [e₂,e₃]; exact ⟨ha,hab.le⟩)
  have huv : u < T+2 := lt_of_le_of_ne hu.2 (by intro h; rw [h,e₂] at heu; linarith)
  have hvw : T+2 < w := lt_of_le_of_ne hw.1 (by intro h; rw [← h,e₂] at hew; linarith)
  refine ⟨u,T+2,w,hu.1,huv,hvw,hw.2,heu,e₂,hew,?_⟩
  intro t ht
  by_cases h : t ≤ T+2
  · have ht' : t ∈ Icc (T+1) (T+2) := ⟨hu.1.trans ht.1,h⟩
    constructor
    · simpa only [heu] using m₂ hu ht' ht.1
    · simpa only [e₂] using m₂ ht' ⟨by linarith,le_rfl⟩ h
  · have ht' : t ∈ Icc (T+2) (T+3) := ⟨le_of_not_ge h,ht.2.trans hw.2⟩
    constructor
    · simpa only [hew] using m₃ ht' hw ht.2
    · simpa only [e₂] using m₃ ⟨le_rfl,by linarith⟩ ht' ht'.1


private noncomputable def slowFn (T K t : ℝ) : ℝ := min t T + max 0 (t-T)/K

private theorem slow_left {T K t : ℝ} (h : t ≤ T) : slowFn T K t = t := by
  simp [slowFn, min_eq_left h, max_eq_left (sub_nonpos.mpr h)]

private theorem slow_right {T K t : ℝ} (h : T ≤ t) : slowFn T K t = T+(t-T)/K := by
  simp [slowFn, min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

private theorem slow_strict {T K : ℝ} (hK : 0 < K) : StrictMono (slowFn T K) := by
  intro x y hxy
  by_cases hy : y ≤ T
  · rwa [slow_left (hxy.le.trans hy), slow_left hy]
  rw [slow_right (le_of_not_ge hy)]
  by_cases hx : x ≤ T
  · rw [slow_left hx]
    exact hx.trans_lt (lt_add_of_pos_right _ (div_pos (by linarith) hK))
  · rw [slow_right (le_of_not_ge hx)]
    gcongr

private noncomputable def slow (T K : ℝ) (hK : 0 < K) : ℝ ≃ₜ ℝ where
  toFun := slowFn T K
  invFun := slowFn T K⁻¹
  left_inv t := by
    by_cases h : t ≤ T
    · rw [slow_left h, slow_left h]
    · rw [slow_right (le_of_not_ge h), slow_right (le_add_of_nonneg_right (div_nonneg (by linarith) hK.le))]
      field_simp
      ring
  right_inv t := by
    by_cases h : t ≤ T
    · rw [slow_left h, slow_left h]
    · rw [slow_right (le_of_not_ge h), slow_right (le_add_of_nonneg_right (div_nonneg (by linarith) (inv_nonneg.mpr hK.le)))]
      field_simp
      ring
  continuous_toFun := by unfold slowFn; fun_prop
  continuous_invFun := by unfold slowFn; fun_prop

private structure Stage (n : ℕ) (b : ℝ) where
  chart : Plane ≃ₜ Plane
  stop : ℝ
  time : (n : ℝ) ≤ stop
  ready : b ≤ stop
  far : (n : ℝ) ≤ (chart (axis stop)).1
  left : ∀ t ≤ 0, chart (axis t) = axis t
  right : Tendsto (fun t => (chart (axis t)).1) atTop atTop
  budget : ℝ
  pos : 0 < budget
  bound : budget ≤ 1 / (n+1 : ℝ)
  separate : ∀ x ∈ Metric.closedBall (axis 0) (n+1 : ℝ),
    ∀ y ∈ Metric.closedBall (axis 0) (n+1 : ℝ),
    dist x y ≤ budget → dist (chart.symm x) (chart.symm y) < 1 / (n+1 : ℝ)

private def Stage.curve {n : ℕ} {b : ℝ} (s : Stage n b) (t : ℝ) : Plane := s.chart (axis t)

private theorem Stage.cont {n : ℕ} {b : ℝ} (s : Stage n b) : Continuous s.curve :=
  s.chart.continuous.comp continuous_axis

private theorem Stage.inj {n : ℕ} {b : ℝ} (s : Stage n b) : Function.Injective s.curve :=
  s.chart.injective.comp (fun {_ _} h => congrArg Prod.fst h)

private def pivot (n : ℕ) (l : ℝ) : ℝ := min (-(n:ℝ)) l

private structure Step {n : ℕ} {l b b' : ℝ} (s : Stage n b) (s' : Stage (n+1) b') where
  speed : ℝ ≃ₜ ℝ
  mono : StrictMono speed
  begins : speed s.stop = s.stop
  ends : s.stop+4 ≤ speed s'.stop
  advance : s.stop+2 ≤ s'.stop
  fixed : ∀ t ≤ s.stop, s'.curve t = s.curve t
  half : s'.budget ≤ s.budget / 2
  near : ∀ t, dist (s'.curve t) (s.curve (walk s.stop (pivot n l) l b (speed t))) ≤ s.budget / 4
  small : ∀ x ∈ Icc s.stop s'.stop, ∀ y ∈ Icc s.stop s'.stop,
    |x-y| ≤ 1 → dist (s'.curve x) (s'.curve y) ≤ 1 / (n+1 : ℝ)

private theorem budget_exists (E : Plane ≃ₜ Plane) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ d > 0, d ≤ c ∧ d ≤ 1 / (n+1 : ℝ) ∧
      ∀ x ∈ Metric.closedBall (axis 0) (n+1 : ℝ), ∀ y ∈ Metric.closedBall (axis 0) (n+1 : ℝ),
      dist x y ≤ d → dist (E.symm x) (E.symm y) < 1 / (n+1 : ℝ) := by
  have hu := (isCompact_closedBall (axis 0) (n+1 : ℝ)).uniformContinuousOn_of_continuous
    E.symm.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨d,hd,h⟩ := hu (1/(n+1 : ℝ)) (by positivity)
  let r := min (min c (1/(n+1 : ℝ))) (d/2)
  refine ⟨r, by dsimp [r]; positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro x hx y hy hxy
  exact h x hx y hy (hxy.trans_lt ((min_le_right _ _).trans_lt (by linarith)))

private theorem initial (b : ℝ) : Nonempty (Stage 0 b) := by
  obtain ⟨d,hd,_,hbound,hsep⟩ := budget_exists (Homeomorph.refl Plane) 0 zero_lt_one
  exact ⟨⟨Homeomorph.refl Plane, max 0 b, by simp, le_max_right _ _,
    by simp [axis], fun _ _ => rfl, tendsto_id, d,hd,hbound,hsep⟩⟩

private theorem next_stage {n : ℕ} {l b b' : ℝ} (hl : l < b) (s : Stage n b) :
    ∃ s' : Stage (n+1) b', Nonempty (Step (l := l) s s') := by
  obtain ⟨E',hfix,hend,hnear⟩ := realize_walk s.chart (min_le_right _ _ : pivot n l ≤ l)
    hl s.ready (show 0 < s.budget / 4 by positivity [s.pos])
  let g : ℝ → Plane := fun t => E' (axis t)
  have cg : Continuous g := E'.continuous.comp continuous_axis
  obtain ⟨V,hV⟩ := eventually_atTop.1 (tendsto_atTop.1 s.right (n+1 : ℝ))
  let S := max V (max b' (s.stop+5))
  have hS : s.stop+5 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hSb : b' ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSfar : (n+1 : ℝ) ≤ (g S).1 := by
    change (n+1 : ℝ) ≤ (E' (axis S)).1
    rw [hend S hS]
    exact hV S (le_max_left _ _)
  have hc := (isCompact_Icc (a := s.stop) (b := S)).uniformContinuousOn_of_continuous cg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hc
  obtain ⟨d,hd,hsmall⟩ := hc (1/(n+1 : ℝ)) (by positivity)
  let K := max 1 (2/d)
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hKd : 1/K < d := by
    rw [div_lt_iff₀ hK]
    have he := (div_le_iff₀ hd).mp (le_max_right 1 (2/d))
    nlinarith
  let r := slow s.stop K hK
  have hr : StrictMono r := slow_strict hK
  have hrl (t : ℝ) (ht : t ≤ s.stop) : r t = t := slow_left ht
  have hrr (t : ℝ) (ht : s.stop ≤ t) : r t = s.stop+(t-s.stop)/K := slow_right ht
  let T' := s.stop+K*(S-s.stop)
  have hT' : S ≤ T' := by
    dsimp [T']
    nlinarith [mul_nonneg (sub_nonneg.mpr hK₁) (show 0 ≤ S-s.stop by linarith)]
  have hrT : r T' = S := by
    rw [hrr _ (by linarith)]
    dsimp [T']
    field_simp
    ring
  let E'' := (r.prodCongr (Homeomorph.refl ℝ)).trans E'
  have he (t : ℝ) : E'' (axis t) = g (r t) := rfl
  obtain ⟨e,hepos,hehalf,hebound,hesep⟩ := budget_exists E'' (n+1)
    (show 0 < s.budget / 2 by positivity [s.pos])
  let s' : Stage (n+1) b' := {
    chart := E''
    stop := T'
    time := by push_cast; linarith [s.time]
    ready := hSb.trans hT'
    far := by push_cast; simpa only [he,hrT] using hSfar
    left := by
      intro t ht
      have ht' : t ≤ s.stop := ht.trans ((Nat.cast_nonneg n).trans s.time)
      rw [he,hrl t ht']
      exact (hfix t ht').trans (s.left t ht)
    right := by
      apply tendsto_atTop.2
      intro y
      obtain ⟨Y,hY⟩ := eventually_atTop.1 (tendsto_atTop.1 s.right y)
      let Z := max Y (s.stop+5)
      apply eventually_atTop.2
      refine ⟨r.symm Z, fun t ht => ?_⟩
      have hz : Z ≤ r t := by simpa using hr.monotone ht
      rw [he]
      change y ≤ (E' (axis (r t))).1
      rw [hend _ ((le_max_right _ _).trans hz)]
      exact hY _ ((le_max_left _ _).trans hz)
    budget := e
    pos := hepos
    bound := hebound
    separate := hesep }
  refine ⟨s', ⟨⟨r,hr,hrl _ le_rfl,by rw [show r s'.stop = S from hrT]; linarith,
    by change s.stop+2 ≤ T'; linarith,?_,hehalf,?_,?_⟩⟩⟩
  · intro t ht
    change E'' (axis t) = s.curve t
    rw [he,hrl t ht]
    exact hfix t ht
  · intro t
    change dist (g (r t)) _ ≤ _
    exact hnear (r t)
  · intro x hx y hy hxy
    change dist (g (r x)) (g (r y)) ≤ _
    have hm (t : ℝ) (ht : t ∈ Icc s.stop s'.stop) : r t ∈ Icc s.stop S :=
      ⟨by simpa only [hrl _ le_rfl] using hr.monotone ht.1,
        by simpa only [hrT] using hr.monotone (show t ≤ T' from ht.2)⟩
    apply le_of_lt (hsmall _ (hm x hx) _ (hm y hy) ?_)
    rw [Real.dist_eq,hrr x hx.1,hrr y hy.1,show s.stop + (x-s.stop)/K - (s.stop+(y-s.stop)/K) = (x-y)/K by ring,
      abs_div,abs_of_pos hK]
    exact (div_le_div_of_nonneg_right hxy hK.le).trans_lt hKd

private noncomputable def stages (l b : ℕ → ℝ) (h : ∀ n, l n < b n) : (n : ℕ) → Stage n (b n)
  | 0 => Classical.choice (initial (b 0))
  | n+1 => Classical.choose (next_stage (b' := b (n+1)) (h n) (stages l b h n))

private noncomputable def steps (l b : ℕ → ℝ) (h : ∀ n, l n < b n) (n : ℕ) :
    Step (l := l n) (stages l b h n) (stages l b h (n+1)) :=
  Classical.choice (Classical.choose_spec (next_stage (b' := b (n+1)) (h n) (stages l b h n)))


section Limit

variable {l b : ℕ → ℝ} (h : ∀ n, l n < b n)

private theorem stop_strict : StrictMono (fun n => (stages l b h n).stop) :=
  strictMono_nat_of_lt_succ fun n => by linarith [(steps l b h n).advance]

private theorem budget_anti : Antitone (fun n => (stages l b h n).budget) :=
  antitone_nat_of_succ_le fun n => by linarith [(steps l b h n).half, (stages l b h n).pos]

private theorem stable {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : t ≤ (stages l b h n).stop) :
    (stages l b h m).curve t = (stages l b h n).curve t := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    exact ((steps l b h k).fixed t (ht.trans ((stop_strict h).monotone hnk))).trans ih

private theorem stop_unbounded (t : ℝ) : ∃ n, t < (stages l b h n).stop := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ⟨n, hn.trans_le (stages l b h n).time⟩

private theorem stop_exists (t : ℝ) : ∃ n, t ≤ (stages l b h n).stop :=
  (stop_unbounded h t).imp fun _ hn => hn.le

private noncomputable def limitCurve (t : ℝ) : Plane :=
  (stages l b h (Nat.find (stop_exists h t))).curve t

private theorem limit_eq {n : ℕ} {t : ℝ} (ht : t ≤ (stages l b h n).stop) :
    limitCurve h t = (stages l b h n).curve t := by
  unfold limitCurve
  apply Eq.symm
  exact stable h (Nat.find_min' _ ht) (Nat.find_spec (stop_exists h t))

private theorem limit_cont : Continuous (limitCurve h) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n,hn⟩ := stop_unbounded h t
  apply ((stages l b h n).cont.continuousAt (x := t)).congr
  filter_upwards [Iio_mem_nhds hn] with y hy
  exact (limit_eq h (show y ≤ _ from hy.le)).symm

private theorem limit_inj : Function.Injective (limitCurve h) := by
  intro a c hac
  obtain ⟨n,hn⟩ := stop_unbounded h (max a c)
  exact (stages l b h n).inj ((limit_eq h ((le_max_left _ _).trans hn.le)).symm.trans
    (hac.trans (limit_eq h ((le_max_right _ _).trans hn.le))))

private theorem limit_left {t : ℝ} (ht : t ≤ 0) : limitCurve h t = axis t := by
  rw [limit_eq h (n := 0) (ht.trans (by simpa using (stages l b h 0).time))]
  exact (stages l b h 0).left t ht

private theorem limit_small {N : ℕ} {x y : ℝ} (hx : (stages l b h N).stop ≤ x) (hxy : x ≤ y)
    (hxy' : y-x ≤ 1) : dist (limitCurve h x) (limitCurve h y) ≤ 2/(N+1 : ℝ) := by
  have hex : ∃ k : ℕ, x ≤ (stages l b h (N+k+1)).stop := by
    obtain ⟨j,hj⟩ := stop_unbounded h x
    exact ⟨j,hj.le.trans ((stop_strict h).monotone (by omega))⟩
  let k := Nat.find hex
  let n := N+k
  have hxu : x ≤ (stages l b h (n+1)).stop := Nat.find_spec hex
  have hxl : (stages l b h n).stop ≤ x := by
    by_cases hz : k = 0
    · have he : n = N := by dsimp only [n]; rw [hz, Nat.add_zero]
      rwa [he]
    have hk : k-1 < k := by omega
    have hh := Nat.find_min hex hk
    have he : N+(k-1)+1 = n := by dsimp [n]; omega
    rw [he] at hh
    exact (lt_of_not_ge hh).le
  have hn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by dsimp [n]; omega)
  have hbound : 1/(n+1 : ℝ) ≤ 1/(N+1 : ℝ) := by gcongr
  by_cases hy : y ≤ (stages l b h (n+1)).stop
  · rw [limit_eq h hxu, limit_eq h hy]
    have he := (steps l b h n).small x ⟨hxl,hxu⟩ y ⟨hxl.trans hxy,hy⟩
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [show 2/(N+1 : ℝ) = 2*(1/(N+1 : ℝ)) by ring]
    linarith [show 0 ≤ 1/(N+1 : ℝ) by positivity]
  have hy' : y ≤ (stages l b h ((n+1)+1)).stop := by
    linarith [(steps l b h (n+1)).advance]
  let z := (stages l b h (n+1)).stop
  have hz : z ≤ y := (lt_of_not_ge hy).le
  have h₁ : dist (limitCurve h x) (limitCurve h z) ≤ 1/(n+1 : ℝ) := by
    rw [limit_eq h hxu, limit_eq h (n := n+1) (show z ≤ _ from le_rfl)]
    exact (steps l b h n).small x ⟨hxl,hxu⟩ z ⟨(stop_strict h).monotone (by omega),le_rfl⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ : dist (limitCurve h z) (limitCurve h y) ≤ 1/((n+1 : ℕ)+1 : ℝ) := by
    rw [limit_eq h (n := (n+1)+1) (hz.trans hy'), limit_eq h hy']
    exact (steps l b h (n+1)).small z ⟨le_rfl,hz.trans hy'⟩ y ⟨hz,hy'⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hbound' : 1/((n+1 : ℕ)+1 : ℝ) ≤ 1/(N+1 : ℝ) := by push_cast; gcongr; linarith
  rw [show 2/(N+1 : ℝ) = 2*(1/(N+1 : ℝ)) by ring]
  linarith [dist_triangle (limitCurve h x) (limitCurve h z) (limitCurve h y)]

private def NearWitness (g : ℝ → Plane) (A B : Plane) (K : Set Plane) (r : ℝ) : Prop :=
  Witness g (Metric.ball A r) (Metric.ball B r) (Metric.thickening r K)

private theorem fold_iff_near {g : ℝ → Plane} (hg : Continuous g) {a b : ℝ} :
    Fold g a b ↔ ∀ r > 0, NearWitness g (g a) (g b) (g '' Icc a b) r := by
  constructor
  · intro h r hr
    exact h _ _ _ Metric.isOpen_ball Metric.isOpen_ball Metric.isOpen_thickening
      (Metric.mem_ball_self hr) (Metric.mem_ball_self hr) (Metric.self_subset_thickening hr _)
  · intro h A B U ha hb hu hA hB hU
    obtain ⟨ra,hra,hra'⟩ := Metric.isOpen_iff.1 ha _ hA
    obtain ⟨rb,hrb,hrb'⟩ := Metric.isOpen_iff.1 hb _ hB
    obtain ⟨ru,hru,hru'⟩ := (isCompact_Icc.image hg).exists_thickening_subset_open hu hU
    let r := min (min ra rb) ru
    have hr : 0 < r := by dsimp [r]; positivity
    exact witness_mono (h r hr)
      ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hra')
      ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hrb')
      ((Metric.thickening_mono (min_le_right _ _) _).trans hru')

private theorem fold_supplied {a c : ℝ} (hac : a < c)
    (hrepeat : ∀ N, ∃ n ≥ N, l n ≤ a ∧ b n = c) : Fold (limitCurve h) a c := by
  apply (fold_iff_near (limit_cont h)).mpr
  intro r hr
  obtain ⟨N,hN⟩ := exists_nat_gt (1/r)
  obtain ⟨n,hn,hla,hbc⟩ := hrepeat N
  let s := stages l b h n
  let s' := stages l b h (n+1)
  let p := steps l b h n
  have hsmall : s.budget / 4 < r := by
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1/(n+1 : ℝ) < r := by
      apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      have hh := (div_lt_iff₀ hr).mp hN
      nlinarith [mul_nonneg hr.le (show 0 ≤ (n:ℝ)+1-N by linarith)]
    linarith [s.bound, s.pos]
  have hab : a < b n := hbc ▸ hac
  obtain ⟨u,v,w,hu,huv,hvw,hw,eu,ev,ew,hwmap⟩ :=
    ascend_walk (show pivot n (l n) ≤ l n from min_le_right _ _) (h n) s.ready hla hab
  let U := p.speed.symm u
  let V := p.speed.symm v
  let W := p.speed.symm w
  have eu' : p.speed U = u := p.speed.apply_symm_apply _
  have ev' : p.speed V = v := p.speed.apply_symm_apply _
  have ew' : p.speed W = w := p.speed.apply_symm_apply _
  have hUV : U < V := p.mono.lt_iff_lt.mp (by simpa only [eu',ev'] using huv)
  have hVW : V < W := p.mono.lt_iff_lt.mp (by simpa only [ev',ew'] using hvw)
  have hW : W ≤ s'.stop := p.mono.le_iff_le.mp (by rw [ew']; linarith [p.ends])
  have hnear (t : ℝ) (ht : t ∈ Icc U W) :
      ∃ q ∈ Icc a c, dist (limitCurve h t) (limitCurve h q) < r := by
    let q := walk s.stop (pivot n (l n)) (l n) (b n) (p.speed t)
    have hq : q ∈ Icc a (b n) := hwmap ⟨by simpa only [eu'] using p.mono.monotone ht.1,
      by simpa only [ew'] using p.mono.monotone ht.2⟩
    refine ⟨q,hbc ▸ hq,?_⟩
    rw [limit_eq h (ht.2.trans hW), limit_eq h (hq.2.trans s.ready)]
    exact (p.near t).trans_lt hsmall
  have eU : dist (limitCurve h U) (limitCurve h a) < r := by
    rw [limit_eq h (hUV.le.trans (hVW.le.trans hW)), limit_eq h (hab.le.trans s.ready)]
    have hh := (p.near U).trans_lt hsmall
    rwa [eu',eu] at hh
  have eV : dist (limitCurve h V) (limitCurve h c) < r := by
    rw [limit_eq h (hVW.le.trans hW), ← hbc, limit_eq h s.ready]
    have hh := (p.near V).trans_lt hsmall
    rwa [ev',ev] at hh
  have eW : dist (limitCurve h W) (limitCurve h a) < r := by
    rw [limit_eq h hW, limit_eq h (hab.le.trans s.ready)]
    have hh := (p.near W).trans_lt hsmall
    rwa [ew',ew] at hh
  exact ⟨U,V,W,hUV,hVW,eU,eV,eW,fun t ht => by
    obtain ⟨q,hq,hq'⟩ := hnear t ht
    exact Metric.mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hq,hq'⟩⟩

end Limit


section UpperBound

variable {l b : ℕ → ℝ} (h : ∀ n, l n < b n)

private def Turn (n : ℕ) (A B : Plane) (K : Set Plane) (r : ℝ) : Prop :=
  ∃ x ∈ Icc (l n) (b n), ∃ y ∈ Icc (l n) (b n),
    dist (limitCurve h x) A < r ∧ dist (limitCurve h y) B < r ∧
    ((x < y ∧ limitCurve h (b n) ∈ Metric.thickening r K) ∨ y < x)

private theorem descend_stage {n : ℕ} {A B : Plane} {K : Set Plane} {r r' : ℝ}
    (hr : r + (stages l b h n).budget/4 ≤ r') (hAB : 2*r' ≤ dist A B)
    (hfar : ∀ z ∈ Metric.thickening r' K, |z.1| < n)
    (hw : NearWitness (stages l b h (n+1)).curve A B K r) :
    NearWitness (stages l b h n).curve A B K r' ∨ Turn h n A B K r' := by
  let s := stages l b h n
  let p := steps l b h n
  let q := walk s.stop (pivot n (l n)) (l n) (b n)
  obtain ⟨u,v,w,huv,hvw,hu,hv,hw,hm⟩ := hw
  let u' := p.speed u
  let v' := p.speed v
  let w' := p.speed w
  have ha : u' < v' := p.mono huv
  have hb : v' < w' := p.mono hvw
  have hdist (t : ℝ) (Z : Plane) (ht : dist ((stages l b h (n+1)).curve t) Z < r) :
      dist (s.curve (q (p.speed t))) Z < r' := by
    have ht' := p.near t
    have he := dist_triangle (s.curve (q (p.speed t))) ((stages l b h (n+1)).curve t) Z
    rw [dist_comm _ ((stages l b h (n+1)).curve t)] at he
    linarith
  have eU : dist (s.curve (q u')) A < r' := hdist u A hu
  have eV : dist (s.curve (q v')) B < r' := hdist v B hv
  have eW : dist (s.curve (q w')) A < r' := hdist w A hw
  have himg : MapsTo s.curve (q '' Icc u' w') (Metric.thickening r' K) := by
    rintro z ⟨t,ht,rfl⟩
    let t' := p.speed.symm t
    have et : p.speed t' = t := p.speed.apply_symm_apply _
    have ht' : t' ∈ Icc u w := ⟨p.mono.le_iff_le.mp (by simpa only [et] using ht.1),
      p.mono.le_iff_le.mp (by simpa only [et] using ht.2)⟩
    obtain ⟨Z,hZ,eZ⟩ := Metric.mem_thickening_iff.mp (hm ht')
    exact Metric.mem_thickening_iff.mpr ⟨Z,hZ,by simpa only [et] using hdist t' Z eZ⟩
  have he (t : ℝ) (hf : (n:ℝ) ≤ |(s.curve (q t)).1|) : t ∉ Icc u' w' := by
    intro ht
    exact (hfar _ (himg (mem_image_of_mem q ht))).not_ge hf
  have hT : s.stop ∉ Icc u' w' := by
    apply he
    rw [show q s.stop = s.stop from walk_before le_rfl]
    exact s.far.trans (le_abs_self _)
  have hL : s.stop+1 ∉ Icc u' w' := by
    have e : q (s.stop+1) = pivot n (l n) := (walk_geometry (min_le_right _ _) (h n) s.ready).2.2.2.2.2.2.1
    apply he
    rw [e]
    have hn : pivot n (l n) ≤ -(n:ℝ) := min_le_left _ _
    change (n:ℝ) ≤ |(s.chart (axis (pivot n (l n)))).1|
    rw [s.left _ (hn.trans (neg_nonpos.mpr (Nat.cast_nonneg n)))]
    simpa [axis] using (neg_le_neg hn).trans (neg_le_abs (pivot n (l n)))
  have hne (x : ℝ) (hx : dist (s.curve (q x)) A < r') : q x ≠ q v' := by
    intro heq
    rw [heq] at hx
    linarith [dist_triangle A (s.curve (q v')) B, dist_comm A (s.curve (q v'))]
  have hq := (continuous_walk s.stop (pivot n (l n)) (l n) (b n)).continuousOn (s := Icc u' w')
  rcases descend_walk (min_le_right _ _) (h n) s.ready ha hb hT hL (hne _ eU) (hne _ eW) with H|H|H|H
  · exact Or.inl ⟨_,_,_,H.1,H.2,eU,eV,eW,fun _ ht => himg (intermediate_value_Icc (ha.le.trans hb.le) hq ht)⟩
  · exact Or.inl ⟨_,_,_,H.1,H.2,eW,eV,eU,fun _ ht => himg (intermediate_value_Icc' (ha.le.trans hb.le) hq ht)⟩
  · obtain ⟨hp,hy,hx,hxy⟩ := H
    exact Or.inr ⟨_,hx,_,hy,by rw [limit_eq h (hx.2.trans s.ready)]; exact eW,
      by rw [limit_eq h (hy.2.trans s.ready)]; exact eV,
      Or.inl ⟨hxy,by simpa only [limit_eq h s.ready] using himg hp⟩⟩
  · obtain ⟨_,hx,hy,hyx⟩ := H
    exact Or.inr ⟨_,hx,_,hy,by rw [limit_eq h (hx.2.trans s.ready)]; exact eU,
      by rw [limit_eq h (hy.2.trans s.ready)]; exact eV,Or.inr hyx⟩

private theorem turn_mono {n : ℕ} {A B : Plane} {K : Set Plane} {r r' : ℝ}
    (ht : Turn h n A B K r) (hr : r ≤ r') : Turn h n A B K r' := by
  obtain ⟨x,hx,y,hy,ex,ey,H⟩ := ht
  exact ⟨x,hx,y,hy,ex.trans_le hr,ey.trans_le hr,H.imp
    (fun z => ⟨z.1,Metric.thickening_mono hr _ z.2⟩) id⟩

private theorem fold_detected (hshort : ∀ n, 0 < b n → b n-l n ≤ 1) {a c : ℝ}
    (hac : a < c) (hf : Fold (limitCurve h) a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, l n < a+ε ∧ |b n-c| < ε := by
  let f := limitCurve h
  let K := f '' Icc a c
  have hdist : 0 < dist (f a) (f c) := dist_pos.mpr (fun e => hac.ne (limit_inj h e))
  obtain ⟨D,hD⟩ := ((isCompact_Icc.image (limit_cont h)).isBounded.subset_closedBall (axis 0) :
    ∃ D, K ⊆ Metric.closedBall (axis 0) D)
  have hsmalln (r : ℝ) (hr : 0 < r) : ∃ n : ℕ, 1/(n+1 : ℝ) < r := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
    refine ⟨n,(div_lt_iff₀ (by positivity)).mpr ?_⟩
    have he := (div_lt_iff₀ hr).mp hn
    nlinarith
  obtain ⟨P,hP⟩ := hsmalln (dist (f a) (f c)/4) (by positivity)
  let M := (stages l b h P).stop + 1
  have hM : 0 < M := by dsimp [M]; linarith [(stages l b h P).time, Nat.cast_nonneg (α := ℝ) P]
  obtain ⟨N,hN⟩ := hsmalln (min ε (min ((c-a)/3) (dist (f a) (f c)/4))) (by positivity [sub_pos.mpr hac])
  obtain ⟨j,hj⟩ := exists_nat_gt (max (max M c) (D+2))
  let m := N+j
  let s := stages l b h m
  let d := s.budget
  let r (n : ℕ) := d/2+(stages l b h n).budget/2
  have hmj : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m by dsimp [m]; omega)
  have hmN : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by dsimp [m]; omega)
  have hMm : M ≤ s.stop := (le_max_left _ _).trans ((le_max_left _ _).trans (hj.le.trans (hmj.trans s.time)))
  have hDm : D+2 < (m:ℝ) := (le_max_right _ _).trans_lt (hj.trans_le hmj)
  have hacc := (show 1/(m+1 : ℝ) ≤ 1/(N+1 : ℝ) by gcongr).trans_lt hN
  have hε' := hacc.trans_le (min_le_left _ _)
  have hgap := hacc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdsmall : d ≤ dist (f a) (f c)/4 := s.bound.trans (hacc.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd₁ : d ≤ 1 := s.bound.trans (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hmK (Z : Plane) (hZ : Z ∈ Metric.thickening d K) : Z ∈ Metric.closedBall (axis 0) (m+1 : ℝ) ∧ |Z.1| < m := by
    obtain ⟨Y,hY,eY⟩ := Metric.mem_thickening_iff.mp hZ
    have hY' : dist Y (axis 0) ≤ D := hD hY
    have hz : dist Z (axis 0) < m := by linarith [dist_triangle Z Y (axis 0)]
    exact ⟨by change dist Z (axis 0) ≤ _; linarith,
      (show |Z.1| ≤ dist Z (axis 0) from by
        change |Z.1| ≤ max (dist Z.1 0) (dist Z.2 0)
        rw [Real.dist_eq,sub_zero]
        exact le_max_left _ _).trans_lt hz⟩
  have hclose (t z : ℝ) (hz : z ∈ Icc a c) (hstable : z ≤ s.stop)
      (ht : dist (s.curve t) (f z) < d) : |t-z| < 1/(m+1 : ℝ) := by
    have ht' := (hmK _ (Metric.mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hz,ht⟩)).1
    have hz' := (hmK _ (Metric.self_subset_thickening s.pos _ (mem_image_of_mem _ hz))).1
    have hs := s.separate _ ht' _ hz' ht.le
    change dist (s.chart.symm (s.chart (axis t))) (s.chart.symm (f z)) < _ at hs
    have he : f z = s.chart (axis z) := limit_eq h hstable
    rw [he, s.chart.symm_apply_apply, s.chart.symm_apply_apply] at hs
    simpa [axis,dist_prod_same_right,Real.dist_eq] using hs
  have hcs : c ≤ s.stop := (le_max_right _ _).trans
    ((le_max_left _ _).trans (hj.le.trans (hmj.trans s.time)))
  have hbbase : ¬ NearWitness s.curve (f a) (f c) K d := by
    rintro ⟨u,v,w,huv,hvw,hu,hv,hw,_⟩
    have h₁ := abs_lt.mp (hclose w a ⟨le_rfl,hac.le⟩ (hac.le.trans hcs) hw)
    have h₂ := abs_lt.mp (hclose v c ⟨hac.le,le_rfl⟩ hcs hv)
    linarith
  have hdown (n : ℕ) (hn : m ≤ n) (hw : NearWitness (stages l b h n).curve (f a) (f c) K (r n)) :
      ∃ i ≥ m, Turn h i (f a) (f c) K d := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact (hbbase (by simpa [r,d,s,add_halves] using hw)).elim
    | succ i hi ih =>
      have hr : r (i+1)+(stages l b h i).budget/4 ≤ r i := by
        dsimp [r]; linarith [(steps l b h i).half]
      have hrd : r i ≤ d := by dsimp [r,d,s]; linarith [budget_anti h hi]
      have hfar (Z : Plane) (hZ : Z ∈ Metric.thickening (r i) K) : |Z.1| < i :=
        ((hmK Z (Metric.thickening_mono hrd _ hZ)).2).trans_le (by exact_mod_cast hi)
      rcases descend_stage h hr (show 2*r i ≤ dist (f a) (f c) by linarith) hfar hw with hn|hn
      · exact ih hn
      · exact ⟨i,hi,turn_mono h hn hrd⟩
  obtain ⟨u,v,w,huv,hvw,hu,hv,hw,hmap⟩ := (fold_iff_near (limit_cont h)).mp hf (d/2) (by positivity [s.pos])
  obtain ⟨k,hk⟩ := stop_unbounded h w
  let n := m+k
  have hn : m ≤ n := by dsimp [n]; omega
  have hnk : k ≤ n := by dsimp [n]; omega
  have hws : w ≤ (stages l b h n).stop := hk.le.trans ((stop_strict h).monotone hnk)
  have hnr : d/2 ≤ r n := by dsimp [r]; linarith [(stages l b h n).pos]
  obtain ⟨i,hi,x,hx,y,hy,ex,ey,hturn⟩ := hdown n hn (witness_mono
    (show NearWitness (stages l b h n).curve (f a) (f c) K (d/2) from
      ⟨u,v,w,huv,hvw,by rwa [← limit_eq h (huv.le.trans (hvw.le.trans hws))],
      by rwa [← limit_eq h (hvw.le.trans hws)],by rwa [← limit_eq h hws],
      fun t ht => by rw [← limit_eq h (ht.2.trans hws)]; exact hmap ht⟩)
    (Metric.ball_subset_ball hnr) (Metric.ball_subset_ball hnr) (Metric.thickening_mono hnr _))
  have hbM : b i ≤ M := by
    by_contra! hbi
    have hlen := hshort i (hM.trans hbi)
    have hxl : (stages l b h P).stop ≤ x := by dsimp [M] at hbi; linarith [hx.1]
    have hyl : (stages l b h P).stop ≤ y := by dsimp [M] at hbi; linarith [hy.1]
    have hxy : dist (f x) (f y) ≤ 2/(P+1 : ℝ) := by
      rcases le_total x y with hxy|hyx
      · exact limit_small h hxl hxy (by linarith [hx.1,hy.2])
      · rw [dist_comm]; exact limit_small h hyl hyx (by linarith [hy.1,hx.2])
    change dist (f x) (f a) < d at ex
    change dist (f y) (f c) < d at ey
    rw [show 2/(P+1 : ℝ) = 2*(1/(P+1 : ℝ)) by ring] at hxy
    linarith [dist_triangle (f a) (f x) (f c),dist_triangle (f x) (f y) (f c),dist_comm (f a) (f x)]
  have ex' := abs_lt.mp (hclose x a ⟨le_rfl,hac.le⟩ (hac.le.trans hcs)
    (by rwa [← limit_eq h (hx.2.trans (hbM.trans hMm))]))
  have ey' := abs_lt.mp (hclose y c ⟨hac.le,le_rfl⟩ hcs
    (by rwa [← limit_eq h (hy.2.trans (hbM.trans hMm))]))
  have hep := hturn.resolve_right (by linarith)
  obtain ⟨Z,hZ,eZ⟩ := Metric.mem_thickening_iff.mp hep.2
  obtain ⟨z,hz,rfl⟩ := hZ
  have ez := abs_lt.mp (hclose (b i) z hz (hz.2.trans hcs) (by rwa [← limit_eq h (hbM.trans hMm)]))
  exact ⟨i,by linarith [hx.1],abs_lt.mpr ⟨by linarith [hy.2],by linarith [hz.2]⟩⟩

end UpperBound


section ClosedPartition

private def Mixed (C : ℕ → Set ℝ) (I : Set ℝ) : Prop :=
  ∃ x ∈ I, ∃ y ∈ I, ∃ n, x ∈ C n ∧ y ∉ C n

private theorem mixed_avoid {C : ℕ → Set ℝ} (hc : ∀ n, IsClosed (C n)) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    {a b : ℝ} (hcover : Icc a b ⊆ ⋃ n, C n) (hm : Mixed C (Icc a b)) (n : ℕ) :
    ∃ c d : ℝ, Icc c d ⊆ Icc a b ∧ Disjoint (Icc c d) (C n) ∧ Mixed C (Icc c d) := by
  by_cases h : Disjoint (Icc a b) (C n)
  · exact ⟨a,b,Subset.rfl,h,hm⟩
  obtain ⟨y,hy,hyn⟩ : ∃ y ∈ Icc a b, y ∈ C n := by
    by_contra hn
    apply h
    apply Set.disjoint_left.mpr
    intro t ht htn
    exact hn ⟨t,ht,htn⟩
  obtain ⟨x,hx,hxn⟩ : ∃ x ∈ Icc a b, x ∉ C n := by
    obtain ⟨v,hv,w,hw,i,hvi,hwi⟩ := hm
    by_cases hn : v ∈ C n
    · have he : i = n := by by_contra hne; exact Set.disjoint_left.mp (hd hne) hvi hn
      exact ⟨w,hw,he ▸ hwi⟩
    · exact ⟨v,hv,hn⟩
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (hcover hx)
  have hin : i ≠ n := fun he => hxn (he ▸ hxi)
  let p : ℝ → ℝ := fun t => (1-t)*x+t*y
  have cp : Continuous p := by unfold p; fun_prop
  have p0 : p 0 = x := by simp [p]
  have p1 : p 1 = y := by simp [p]
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ Icc a b := by
    simpa only [p,smul_eq_mul] using (convex_Icc a b) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let T := Icc (0:ℝ) 1 ∩ p ⁻¹' C n
  have hT : IsClosed T := isClosed_Icc.inter ((hc n).preimage cp)
  have hmin := hT.isLeast_csInf (show T.Nonempty from ⟨1,⟨by norm_num,le_rfl⟩,by simpa only [mem_preimage,p1]⟩)
    (show BddBelow T from ⟨0,fun _ ht => ht.1.1⟩)
  let t := sInf T
  have ht0 : 0 < t := by
    apply lt_of_le_of_ne hmin.1.1.1
    intro he
    have ht' : p t ∈ C n := hmin.1.2
    change 0 = t at he
    rw [← he,p0] at ht'
    exact hxn ht'
  have hti : p t ∉ C i := fun hi => Set.disjoint_left.mp (hd hin) hi hmin.1.2
  have hmem : p ⁻¹' (C i)ᶜ ∈ 𝓝 t := ((hc i).isOpen_compl.preimage cp).mem_nhds hti
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ht0 (by linarith : t-r < t))
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hs.le
  have hs1 : s ≤ 1 := hs'.le.trans hmin.1.1.2
  have hsi : p s ∉ C i := hr' (by
    change dist s t < r
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [(le_max_right 0 (t-r)).trans_lt hs],by linarith⟩)
  let c := min x (p s)
  let d := max x (p s)
  have hsI := hp s ⟨hs0,hs1⟩
  refine ⟨c,d,Icc_subset_Icc (le_min hx.1 hsI.1) (max_le hx.2 hsI.2), ?_,
    ⟨x,⟨min_le_left _ _,le_max_left _ _⟩,p s,⟨min_le_right _ _,le_max_right _ _⟩,i,hxi,hsi⟩⟩
  apply Set.disjoint_left.mpr
  intro z hz hzn
  have hz' : z ∈ p '' Icc 0 s := by
    change min x (p s) ≤ z ∧ z ≤ max x (p s) at hz
    rcases le_total x (p s) with hxs|hsx
    · rw [min_eq_left hxs,max_eq_right hxs] at hz
      apply intermediate_value_Icc hs0 cp.continuousOn
      rw [p0]
      exact hz
    · rw [min_eq_right hsx,max_eq_left hsx] at hz
      apply intermediate_value_Icc' hs0 cp.continuousOn
      rw [p0]
      exact hz
  obtain ⟨q,hq,rfl⟩ := hz'
  exact hs'.not_ge ((hmin.2 (show q ∈ T from ⟨⟨hq.1,hq.2.trans hs1⟩,hzn⟩)).trans hq.2)

/-- A compact interval cannot be partitioned into countably many nonempty closed pieces. -/
private theorem closed_partition {C : ℕ → Set ℝ} (hc : ∀ n, IsClosed (C n))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) {a b : ℝ} (hab : a ≤ b) (hcover : Icc a b ⊆ ⋃ n, C n) :
    ∃ n, Icc a b ⊆ C n := by
  classical
  by_contra! hfail
  have hm : Mixed C (Icc a b) := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hcover (left_mem_Icc.mpr hab))
    obtain ⟨y,hy,hyn⟩ := Set.not_subset.mp (hfail n)
    exact ⟨a,left_mem_Icc.mpr hab,y,hy,n,hn,hyn⟩
  let P := {p : ℝ×ℝ // Icc p.1 p.2 ⊆ Icc a b ∧ Mixed C (Icc p.1 p.2)}
  have ha (p : P) (n : ℕ) : ∃ q : P, Icc q.1.1 q.1.2 ⊆ Icc p.1.1 p.1.2 ∧
      Disjoint (Icc q.1.1 q.1.2) (C n) := by
    obtain ⟨c,d,hcd,hdn,hm⟩ := mixed_avoid hc hd (p.2.1.trans hcover) p.2.2 n
    exact ⟨⟨(c,d),hcd.trans p.2.1,hm⟩,hcd,hdn⟩
  let seq : ℕ → P := Nat.rec ⟨(a,b),Subset.rfl,hm⟩ (fun n p => Classical.choose (ha p n))
  let J (n : ℕ) := Icc (seq n).1.1 (seq n).1.2
  have hs (n : ℕ) : J (n+1) ⊆ J n ∧ Disjoint (J (n+1)) (C n) := Classical.choose_spec (ha (seq n) n)
  have hne (n : ℕ) : (J n).Nonempty := by
    obtain ⟨x,hx,_⟩ := (seq n).2.2
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed J
    (fun n => (hs n).1) hne isCompact_Icc (fun _ => isClosed_Icc)
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hcover ((seq 0).2.1 (mem_iInter.mp hx 0)))
  exact Set.disjoint_left.mp (hs n).2 (mem_iInter.mp hx (n+1)) hn

end ClosedPartition


section Parametrization

variable {l b : ℕ → ℝ} (h : ∀ n, l n < b n)

private theorem cut_cover {cuts : ℕ → ℝ} (hc : StrictMono cuts) (hu : ∀ t, ∃ n, t < cuts n)
    {t : ℝ} (ht : cuts 0 ≤ t) : ∃ n, t ∈ Icc (cuts n) (cuts (n+1)) := by
  have hex : ∃ n, t < cuts (n+1) := by
    obtain ⟨n,hn⟩ := hu t
    exact ⟨n,hn.trans (hc (Nat.lt_succ_self _))⟩
  let n := Nat.find hex
  have hn : t < cuts (n+1) := Nat.find_spec hex
  refine ⟨n,?_,hn.le⟩
  by_cases he : n = 0
  · rwa [he]
  have he' : n-1+1 = n := by omega
  have hn' := Nat.find_min hex (show n-1 < n by omega)
  rwa [he',not_lt] at hn'

private theorem path_bounded {g : ℝ → Plane} (hg : Continuous g) {p : ℝ → ℝ}
    (hp : ∀ t, limitCurve h (p t) = g t) {a c : ℝ} (hac : a ≤ c) :
    ∃ B, ∀ t ∈ Icc a c, p t ≤ B := by
  obtain ⟨D,hD⟩ := (isCompact_Icc.image hg).isBounded.subset_closedBall (axis 0)
  have hD' (x : ℝ) (hx : x ∈ Icc a c) : |(g x).1| ≤ D := by
    have hb : dist (g x) (axis 0) ≤ D := hD (mem_image_of_mem _ hx)
    exact (show |(g x).1| ≤ dist (g x) (axis 0) by
      change |(g x).1| ≤ max (dist (g x).1 0) (dist (g x).2 0)
      rw [Real.dist_eq,sub_zero]
      exact le_max_left _ _).trans hb
  obtain ⟨N,hN⟩ := exists_nat_gt (max D 0)
  let cuts : ℕ → ℝ
    | 0 => -(N:ℝ)
    | n+1 => (stages l b h (N+n)).stop
  have hcuts : StrictMono cuts := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero =>
      change -(N:ℝ) < (stages l b h (N+0)).stop
      have hn : 0 < (N:ℝ) := (le_max_right _ _).trans_lt hN
      simpa only [Nat.add_zero] using (show -(N:ℝ) < (stages l b h N).stop by linarith [(stages l b h N).time])
    | succ n =>
      exact (stop_strict h) (by omega : N+n < N+(n+1))
  have hunbounded (t : ℝ) : ∃ n, t < cuts n := by
    obtain ⟨n,hn⟩ := stop_unbounded h t
    exact ⟨n+1,hn.trans_le ((stop_strict h).monotone (by omega : n ≤ N+n))⟩
  have hfars (n : ℕ) : D < |(limitCurve h (cuts n)).1| := by
    cases n with
    | zero =>
      change D < |(limitCurve h (-(N:ℝ))).1|
      rw [limit_left h (neg_nonpos.mpr (Nat.cast_nonneg N))]
      simpa [axis] using (le_max_left D (0:ℝ)).trans_lt hN
    | succ n =>
      change D < |(limitCurve h (stages l b h (N+n)).stop).1|
      rw [limit_eq h (n := N+n) le_rfl]
      exact ((le_max_left _ _).trans_lt hN).trans_le
        ((show (N:ℝ) ≤ (N+n : ℕ) by exact_mod_cast (show N ≤ N+n by omega)).trans
          ((stages l b h (N+n)).far.trans (le_abs_self _)))
  have hbl (t : ℝ) (ht : t ∈ Icc a c) : cuts 0 ≤ p t := by
    by_contra! hbad
    have hneg : p t ≤ 0 := hbad.le.trans (neg_nonpos.mpr (Nat.cast_nonneg N))
    have he := hp t
    rw [limit_left h hneg] at he
    have he' : p t = (g t).1 := congrArg Prod.fst he
    change p t < -(N:ℝ) at hbad
    linarith [hD' t ht,neg_le_abs ((g t).1), (le_max_left D (0:ℝ)).trans_lt hN]
  let C (n : ℕ) := Icc a c ∩ g ⁻¹' (limitCurve h '' Icc (cuts n) (cuts (n+1)))
  have hc (n : ℕ) : IsClosed (C n) :=
    isClosed_Icc.inter (((isCompact_Icc.image (limit_cont h)).isClosed).preimage hg)
  have hm (n : ℕ) (t : ℝ) (ht : t ∈ C n) : p t ∈ Icc (cuts n) (cuts (n+1)) := by
    obtain ⟨z,hz,he⟩ := ht.2
    exact (limit_inj h ((hp t).trans he.symm)).symm ▸ hz
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    apply Pairwise.of_lt
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t hti htj
    have e : p t = cuts (i+1) := le_antisymm (hm i t hti).2
      (((hcuts.monotone (by omega : i+1 ≤ j))).trans (hm j t htj).1)
    have he := hp t
    rw [e] at he
    exact (hfars (i+1)).not_ge (he ▸ hD' t hti.1)
  have hcover : Icc a c ⊆ ⋃ n, C n := by
    intro t ht
    obtain ⟨n,hn⟩ := cut_cover hcuts hunbounded (hbl t ht)
    exact mem_iUnion.mpr ⟨n,ht,p t,hn,hp t⟩
  obtain ⟨n,hn⟩ := closed_partition hc hd hac hcover
  exact ⟨cuts (n+1),fun t ht => (hm n t (hn ht)).2⟩

private theorem lift_continuous {g : ℝ → Plane} {p : ℝ → ℝ} (hg : Continuous g)
    (hp : ∀ t, limitCurve h (p t) = g t) : Continuous p := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨B,hB⟩ := path_bounded h hg hp (show t-1 ≤ t+1 by linarith)
  obtain ⟨n,hn⟩ := stop_unbounded h B
  let E := (stages l b h n).chart
  apply ((continuous_fst.comp (E.symm.continuous.comp hg)).continuousAt (x := t)).congr
  filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)] with u hu
  have hu' := limit_eq h ((hB u ⟨hu.1.le,hu.2.le⟩).trans hn.le)
  have he : g u = E (axis (p u)) := (hp u).symm.trans hu'
  change (E.symm (g u)).1 = p u
  rw [he,E.symm_apply_apply]
  rfl

private theorem positive_returns (B r : ℝ) (hr : 0 < r) :
    ∃ t ≥ B, dist (limitCurve h t) (limitCurve h 0) < r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max B (1/r))
  let s := stages l b h n
  let p := steps l b h n
  let q := walk s.stop (pivot n (l n)) (l n) (b n)
  have hs : B ≤ s.stop := (le_max_left _ _).trans (hn.le.trans s.time)
  have hs₀ : 0 ≤ s.stop := (Nat.cast_nonneg n).trans s.time
  have he₀ : q s.stop = s.stop := walk_before le_rfl
  have he₁ : q (s.stop+1) = pivot n (l n) :=
    (walk_geometry (min_le_right _ _) (h n) s.ready).2.2.2.2.2.2.1
  have hn₀ : pivot n (l n) ≤ 0 := (min_le_left _ _).trans (neg_nonpos.mpr (Nat.cast_nonneg n))
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc' (show s.stop ≤ s.stop+1 by linarith)
    (continuous_walk s.stop (pivot n (l n)) (l n) (b n)).continuousOn
    (show (0:ℝ) ∈ Icc (q (s.stop+1)) (q s.stop) by rw [he₀,he₁]; exact ⟨hn₀,hs₀⟩)
  let t := p.speed.symm u
  have ht : p.speed t = u := p.speed.apply_symm_apply _
  have ht₀ : s.stop ≤ t := p.mono.le_iff_le.mp (by rw [ht,show p.speed s.stop = s.stop from p.begins]; exact hu.1)
  have ht₁ : t ≤ (stages l b h (n+1)).stop := p.mono.le_iff_le.mp (by rw [ht]; linarith [hu.2,p.ends])
  refine ⟨t,hs.trans ht₀,?_⟩
  rw [limit_eq h ht₁,limit_eq h hs₀]
  have he := p.near t
  rw [ht,show walk s.stop (pivot n (l n)) (l n) (b n) u = 0 from heu] at he
  have hh : 1/(n+1 : ℝ) < r := by
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    have he := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hn)
    nlinarith
  exact he.trans_lt (by linarith [s.bound,s.pos])

private noncomputable def paramEquiv : ℝ ≃ Set.range (limitCurve h) :=
  Equiv.ofInjective _ (limit_inj h)

private theorem paramEquiv_cont : Continuous (paramEquiv h) :=
  (limit_cont h).subtype_mk _

private theorem induced_mono (H : Set.range (limitCurve h) ≃ₜ Set.range (limitCurve h)) :
    StrictMono (fun t => (paramEquiv h).symm (H (paramEquiv h t))) := by
  let e := paramEquiv h
  let p := fun t => e.symm (H (e t))
  let g : ℝ → Plane := fun t => (H (e t)).1
  have hg : Continuous g := continuous_subtype_val.comp (H.continuous.comp (paramEquiv_cont h))
  have he (t : ℝ) : e (p t) = H (e t) := e.apply_symm_apply _
  have hp (t : ℝ) : limitCurve h (p t) = g t := congrArg Subtype.val (he t)
  have hpinj : Function.Injective p := e.symm.injective.comp (H.injective.comp e.injective)
  rcases (lift_continuous h hg hp).strictMono_of_inj hpinj with HM|HA
  · exact HM
  exfalso
  let G : Set.range (limitCurve h) → Plane := fun z => (H z).1
  have hG : Continuous G := continuous_subtype_val.comp H.continuous
  have hc : ContinuousAt G (e 0) := hG.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨r,hr,hclose⟩ := hc 1 zero_lt_one
  let low := min 0 ((g 0).1-2)
  obtain ⟨B,hB⟩ := (e.symm.surjective.comp (H.surjective.comp e.surjective)) low
  obtain ⟨t,ht,ht'⟩ := positive_returns h B r hr
  have hpt : p t ≤ low := (HA.antitone ht).trans (le_of_eq hB)
  have hh : dist (g t) (g 0) < 1 := hclose (show dist (e t) (e 0) < r from ht')
  have he' : p t = (g t).1 := by
    have h := hp t
    rw [limit_left ‹∀ n, l n < b n› (hpt.trans (min_le_left _ _))] at h
    exact congrArg Prod.fst h
  change max (dist (g t).1 (g 0).1) (dist (g t).2 (g 0).2) < 1 at hh
  have hb := (le_max_left _ _).trans_lt hh
  rw [Real.dist_eq,abs_lt] at hb
  linarith [hpt.trans (min_le_right 0 ((g 0).1-2)),hb.1]

private theorem transport_fold (H : Set.range (limitCurve h) ≃ₜ Set.range (limitCurve h))
    (q : ℝ ≃o ℝ) (hq : ∀ t, paramEquiv h (q t) = H (paramEquiv h t)) {a c : ℝ}
    (hf : Fold (limitCurve h) a c) : Fold (limitCurve h) (q a) (q c) := by
  let f := limitCurve h
  let e := paramEquiv h
  let G : Set.range f → Plane := fun z => (H z).1
  have hG : Continuous G := continuous_subtype_val.comp H.continuous
  have he (Z : Set Plane) (hZ : IsOpen Z) : ∃ V : Set Plane, IsOpen V ∧
      ∀ t, f t ∈ V ↔ f (q t) ∈ Z := by
    obtain ⟨V,hV,eV⟩ := isOpen_induced_iff.mp (hZ.preimage hG)
    refine ⟨V,hV,fun t => ?_⟩
    change e t ∈ Subtype.val ⁻¹' V ↔ _
    rw [eV]
    change (H (e t)).1 ∈ Z ↔ _
    rw [← hq t]
    rfl
  intro A B U hA hB hU ha hc hK
  obtain ⟨A',hA',eA⟩ := he A hA
  obtain ⟨B',hB',eB⟩ := he B hB
  obtain ⟨U',hU',eU⟩ := he U hU
  have hK' : f '' Icc a c ⊆ U' := by
    rintro _ ⟨t,ht,rfl⟩
    exact (eU t).mpr (hK (mem_image_of_mem _ ⟨q.monotone ht.1,q.monotone ht.2⟩))
  obtain ⟨u,v,w,huv,hvw,eu,ev,ew,hw⟩ := hf _ _ _ hA' hB' hU' ((eA a).mpr ha) ((eB c).mpr hc) hK'
  refine ⟨q u,q v,q w,q.strictMono huv,q.strictMono hvw,(eA u).mp eu,(eB v).mp ev,(eA w).mp ew,?_⟩
  intro t ht
  have ht' : q.symm t ∈ Icc u w := ⟨by simpa using q.symm.monotone ht.1,by simpa using q.symm.monotone ht.2⟩
  simpa using (eU _).mp (hw ht')

end Parametrization


section Markers

private noncomputable def grid (n : ℕ) (k : ℤ) : ℝ := (k:ℝ) / (2:ℝ)^n

private theorem grid_strict (n : ℕ) : StrictMono (grid n) := by
  intro i j h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

private theorem grid_double (n : ℕ) (k : ℤ) : grid (n+1) (2*k) = grid n k := by
  simp [grid,pow_succ]
  ring

private theorem grid_refine {m n : ℕ} (hmn : m ≤ n) (k : ℤ) : ∃ j, grid m k = grid n j := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨k,rfl⟩
  | succ n _ ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨2*j,hj.trans (grid_double n j).symm⟩

private theorem grid_next {m n : ℕ} (hmn : m ≤ n) {i j : ℤ}
    (h : grid n i < grid m j) : grid n (i+1) ≤ grid m j := by
  obtain ⟨k,hk⟩ := grid_refine hmn j
  rw [hk] at h ⊢
  exact (grid_strict n).monotone (by have hi := (grid_strict n).lt_iff_lt.mp h; omega)

private theorem grid_left {n : ℕ} {k : ℤ} : grid n k < grid (n+1) (2*k+1) := by
  rw [← grid_double n k]
  exact grid_strict _ (by omega)

private theorem grid_right {n : ℕ} {k : ℤ} : grid (n+1) (2*k+1) < grid n (k+1) := by
  rw [← grid_double n (k+1)]
  exact grid_strict _ (by omega)

private theorem grid_width (n : ℕ) (k : ℤ) : grid n (k+1)-grid n k ≤ 1 := by
  have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  simp only [grid,Int.cast_add,Int.cast_one,← sub_div,add_sub_cancel_left]
  exact (div_le_one (by positivity)).mpr h

private theorem grid_dense {x y : ℝ} (hxy : x < y) : ∃ n k, grid n k ∈ Ioo x y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(y-x))
  have he : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast n.lt_two_pow_self
  have hε : 1 < (y-x)*(2:ℝ)^n := by
    have h₁ := (div_lt_iff₀ (sub_pos.mpr hxy)).mp (hn.trans he)
    simpa [mul_comm] using h₁
  let k := ⌊x*(2:ℝ)^n⌋ + 1
  have hk₁ : x*(2:ℝ)^n < (k:ℝ) := by
    dsimp [k]; push_cast; exact Int.lt_floor_add_one _
  have hk₂ : (k:ℝ) ≤ x*(2:ℝ)^n+1 := by
    dsimp [k]; push_cast; linarith [Int.floor_le (x*(2:ℝ)^n)]
  refine ⟨n,k,?_,?_⟩
  · exact (lt_div_iff₀ (by positivity)).mpr hk₁
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

private abbrev Code := (ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ × ℤ))

private noncomputable def window : Code → ℝ × ℝ
  | .inl (k,j) => (-(k:ℝ)-(j:ℝ)-1, -(k:ℝ))
  | .inr (.inl k) => (k,(k:ℝ)+1)
  | .inr (.inr (n,k)) => (grid n k,grid (n+1) (2*k+1))

private theorem window_lt (s : Code) : (window s).1 < (window s).2 := by
  rcases s with ⟨k,j⟩|k|⟨n,k⟩
  · simp only [window]; linarith [Nat.cast_nonneg (α := ℝ) j]
  · simp [window]
  · exact grid_left

private theorem window_short_or_root (s : Code) :
    (window s).2-(window s).1 ≤ 1 ∨ (window s).2 ∈ range (fun k : ℕ => -(k:ℝ)) := by
  rcases s with ⟨k,j⟩|k|⟨n,k⟩
  · exact Or.inr ⟨k,rfl⟩
  · left; simp [window]
  · exact Or.inl ((sub_le_sub_right grid_right.le _).trans (grid_width _ _))

private theorem window_short (s : Code) (hs : 0 < (window s).2) : (window s).2-(window s).1 ≤ 1 := by
  rcases window_short_or_root s with h|⟨k,hk⟩
  · exact h
  · rw [← hk] at hs
    linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem window_int_gap (s : Code) (k : ℕ) (hs : (k:ℝ)+1 < (window s).2) :
    (k:ℝ)+1 ≤ (window s).1 := by
  rcases s with ⟨i,j⟩|i|⟨n,i⟩
  · simp only [window] at hs
    linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) i]
  · simp only [window] at hs ⊢
    have he : k < i := by exact_mod_cast (show (k:ℝ) < i by linarith)
    exact_mod_cast (show k+1 ≤ i by omega)
  · change (k:ℝ)+1 < grid (n+1) (2*i+1) at hs
    change (k:ℝ)+1 ≤ grid n i
    by_contra! hbad
    have e : grid 0 ((k:ℤ)+1) = (k:ℝ)+1 := by simp [grid]
    have hh := grid_next (Nat.zero_le n) (show grid n i < grid 0 ((k:ℤ)+1) by rwa [e])
    rw [e] at hh
    exact (hh.trans_lt hs).not_ge (grid_right (n := n) (k := i)).le

private theorem window_mid_gap (s : Code) (n : ℕ) (k : ℤ)
    (hs : (window s).2 ∈ Ioo (grid (n+1) (2*k+1)) (grid n (k+1))) :
    grid (n+1) (2*k+1) ≤ (window s).1 := by
  have hnone {m : ℕ} {j : ℤ} (hm : m ≤ n+1)
      (h : grid m j ∈ Ioo (grid (n+1) (2*k+1)) (grid n (k+1))) : False := by
    have hh := grid_next hm h.1
    have e : 2*k+1+1 = 2*(k+1) := by ring
    rw [e, grid_double] at hh
    exact h.2.not_ge hh
  rcases s with ⟨i,j⟩|i|⟨m,j⟩
  · exfalso
    apply hnone (j := -(i:ℤ)) (Nat.zero_le _)
    simpa [grid,window] using hs
  · exfalso
    apply hnone (j := (i:ℤ)+1) (Nat.zero_le _)
    simpa [grid,window] using hs
  · change grid (m+1) (2*j+1) ∈ Ioo _ _ at hs
    change _ ≤ grid m j
    by_contra! hbad
    have hm : n+1 ≤ m := by by_contra! hh; exact hnone (by omega) hs
    have hh := grid_next hm hbad
    exact (hh.trans_lt hs.1).not_ge (grid_right (n := m) (k := j)).le

private noncomputable def index : ℕ → Code := Classical.choose (exists_surjective_nat Code)

private theorem index_surj : Surjective index := Classical.choose_spec (exists_surjective_nat Code)

private noncomputable def schedule (n : ℕ) : Code := index (Nat.unpair n).1

private theorem schedule_repeat (s : Code) (N : ℕ) : ∃ n ≥ N, schedule n = s := by
  obtain ⟨i,hi⟩ := index_surj s
  exact ⟨Nat.pair i N,Nat.right_le_pair _ _,by simp [schedule,hi]⟩

private noncomputable def lower (n : ℕ) : ℝ := (window (schedule n)).1

private noncomputable def upper (n : ℕ) : ℝ := (window (schedule n)).2

private theorem marker_lt (n : ℕ) : lower n < upper n := window_lt _

private noncomputable def curve : ℝ → Plane := limitCurve marker_lt

private theorem fold_window (s : Code) {a c : ℝ} (hac : a < c)
    (hlo : (window s).1 ≤ a) (hhi : (window s).2 = c) : Fold curve a c := by
  apply fold_supplied marker_lt hac
  intro N
  obtain ⟨n,hn,hs⟩ := schedule_repeat s N
  exact ⟨n,hn,by simpa only [lower,hs] using hlo,by simpa only [upper,hs] using hhi⟩

private theorem fold_window_near {a c ε : ℝ} (hac : a < c) (hf : Fold curve a c) (hε : 0 < ε) :
    ∃ s : Code, (window s).1 < a+ε ∧ |(window s).2-c| < ε := by
  obtain ⟨n,hn⟩ := fold_detected marker_lt (fun n => window_short (schedule n)) hac hf hε
  exact ⟨schedule n,hn⟩

private def Root (c : ℝ) : Prop := ∀ a < c, Fold curve a c

private theorem root_iff (c : ℝ) : Root c ↔ ∃ k : ℕ, c = -(k:ℝ) := by
  constructor
  · intro hc
    let R := range ((↑) : ℤ → ℝ) ∩ Iic 0
    have hR : IsClosed R := Real.isClosed_range_intCast.inter isClosed_Iic
    have hm : c ∈ closure R := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨s,hs,hs'⟩ := fold_window_near (show c-3 < c by linarith) (hc (c-3) (by linarith))
        (show 0 < min ε 1 by positivity)
      have he := abs_lt.mp hs'
      rcases window_short_or_root s with H|⟨k,hk⟩
      · exfalso
        linarith [min_le_right ε (1:ℝ)]
      · refine ⟨(window s).2,⟨⟨-(k:ℤ),by simpa only [Int.cast_neg,Int.cast_natCast] using hk⟩,?_⟩,?_⟩
        · change (window s).2 ≤ 0
          rw [← hk]
          exact neg_nonpos.mpr (Nat.cast_nonneg _)
        · rw [dist_comm,Real.dist_eq]; exact hs'.trans_le (min_le_left _ _)
    rw [hR.closure_eq] at hm
    obtain ⟨⟨k,hk⟩,hkc⟩ := hm
    have hki : k ≤ 0 := by exact_mod_cast (show (k:ℝ) ≤ 0 by rw [hk]; exact hkc)
    refine ⟨(-k).toNat,?_⟩
    have he : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have he' : ((-k).toNat : ℝ) = -(k:ℝ) := by exact_mod_cast he
    rw [he',neg_neg,hk]
  · rintro ⟨k,rfl⟩ a ha
    obtain ⟨j,hj⟩ := exists_nat_gt (-(k:ℝ)-a)
    exact fold_window (.inl (k,j)) ha (by simp only [window]; linarith) rfl

private theorem int_peak (k : ℕ) : IsGreatest {c : ℝ | (k:ℝ) < c ∧ Fold curve k c} ((k:ℝ)+1) := by
  refine ⟨⟨by linarith,fold_window (.inr (.inl k)) (by linarith) le_rfl rfl⟩,?_⟩
  intro x hx
  change (k:ℝ) < x ∧ Fold curve k x at hx
  by_contra! hbad
  let ε := min 1 (x-((k:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity [sub_pos.mpr hbad]
  obtain ⟨s,hs,hs'⟩ := fold_window_near hx.1 hx.2 hε
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ x-((k:ℝ)+1) := min_le_right _ _
  have hh := window_int_gap s k (by linarith [(abs_lt.mp hs').1])
  linarith

private theorem mid_peak (n : ℕ) (k : ℤ) : IsGreatest
    {c : ℝ | c ∈ Ioo (grid n k) (grid n (k+1)) ∧ Fold curve (grid n k) c}
    (grid (n+1) (2*k+1)) := by
  refine ⟨⟨⟨grid_left,grid_right⟩,fold_window (.inr (.inr (n,k))) grid_left le_rfl rfl⟩,?_⟩
  intro x hx
  change x ∈ Ioo (grid n k) (grid n (k+1)) ∧ Fold curve (grid n k) x at hx
  by_contra! hbad
  let m := grid (n+1) (2*k+1)
  let a := grid n k
  let b := grid n (k+1)
  let ε := min (m-a) (min (x-m) (b-x))
  have hε : 0 < ε := lt_min (sub_pos.mpr grid_left) (lt_min (sub_pos.mpr hbad) (sub_pos.mpr hx.1.2))
  obtain ⟨s,hs,hs'⟩ := fold_window_near hx.1.1 hx.2 hε
  have h1 : ε ≤ m-a := min_le_left _ _
  have h2 : ε ≤ x-m := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε ≤ b-x := (min_le_right _ _).trans (min_le_right _ _)
  have he := abs_lt.mp hs'
  have hh := window_mid_gap s n k ⟨by linarith,by linarith⟩
  change m ≤ (window s).1 at hh
  change (window s).1 < a+ε at hs
  linarith

private theorem greatest_fixed {q : ℝ ≃o ℝ} {S : Set ℝ} {x : ℝ} (hx : IsGreatest S x)
    (h : ∀ t, t ∈ S ↔ q t ∈ S) : q x = x := by
  apply le_antisymm (hx.2 ((h x).mp hx.1))
  have he : q.symm x ∈ S := (h _).mpr (by simpa using hx.1)
  simpa using q.monotone (hx.2 he)

private theorem fixing (q : ℝ ≃o ℝ) (hq : ∀ a c, Fold curve a c ↔ Fold curve (q a) (q c)) :
    ∀ x, q x = x := by
  have hr (c : ℝ) : Root c ↔ Root (q c) := by
    constructor
    · intro h a ha
      have ha' : q.symm a < c := by simpa using q.symm.strictMono ha
      simpa using (hq (q.symm a) c).mp (h _ ha')
    · intro h a ha
      exact (hq a c).mpr (h _ (q.strictMono ha))
  have hzero : q 0 = 0 := by
    apply greatest_fixed (S := {c | Root c}) _ hr
    refine ⟨(root_iff 0).mpr ⟨0,by norm_num⟩,?_⟩
    intro c hc
    obtain ⟨k,rfl⟩ := (root_iff c).mp hc
    exact neg_nonpos.mpr (Nat.cast_nonneg k)
  have hneg (k : ℕ) : q (-(k:ℝ)) = -(k:ℝ) := by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      apply greatest_fixed (S := {c | Root c ∧ c < -(k:ℝ)})
      · refine ⟨⟨(root_iff _).mpr ⟨k+1,rfl⟩,by push_cast; linarith⟩,?_⟩
        intro c hc
        change Root c ∧ c < -(k:ℝ) at hc
        obtain ⟨j,rfl⟩ := (root_iff c).mp hc.1
        have hj : k < j := by exact_mod_cast (show (k:ℝ) < j by linarith [hc.2])
        exact neg_le_neg (by exact_mod_cast (show k+1 ≤ j by omega))
      · intro t
        change (Root t ∧ t < -(k:ℝ)) ↔ (Root (q t) ∧ q t < -(k:ℝ))
        rw [← ih, q.lt_iff_lt, ih, hr]
  have hpos (k : ℕ) : q k = k := by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      push_cast
      apply greatest_fixed (int_peak k)
      intro t
      change ((k:ℝ) < t ∧ Fold curve k t) ↔ ((k:ℝ) < q t ∧ Fold curve k (q t))
      constructor
      · rintro ⟨ht,hf⟩
        simpa only [ih] using And.intro (q.strictMono ht) ((hq _ _).mp hf)
      · rintro ⟨ht,hf⟩
        rw [← ih] at ht hf
        exact ⟨q.lt_iff_lt.mp ht,(hq _ _).mpr hf⟩
  have hgrid (n : ℕ) (k : ℤ) : q (grid n k) = grid n k := by
    induction n generalizing k with
    | zero =>
      cases k with
      | ofNat k => simpa [grid] using hpos k
      | negSucc k => simpa [grid,Int.negSucc_eq] using hneg (k+1)
    | succ n ih =>
      let j := k/2
      have he : k = 2*j ∨ k = 2*j+1 := by dsimp [j]; omega
      rcases he with hk|hk
      · rw [hk,grid_double,ih]
      · rw [hk]
        apply greatest_fixed (mid_peak n j)
        intro t
        let a := grid n j
        let b := grid n (j+1)
        have ha : q a = a := ih j
        have hb : q b = b := ih (j+1)
        change (t ∈ Ioo a b ∧ Fold curve a t) ↔ (q t ∈ Ioo a b ∧ Fold curve a (q t))
        constructor
        · rintro ⟨ht,hf⟩
          exact ⟨⟨by simpa only [ha] using q.strictMono ht.1,by simpa only [hb] using q.strictMono ht.2⟩,
            by simpa only [ha] using (hq _ _).mp hf⟩
        · rintro ⟨ht,hf⟩
          exact ⟨⟨q.lt_iff_lt.mp (by simpa only [ha] using ht.1),
              q.lt_iff_lt.mp (by simpa only [hb] using ht.2)⟩,
            (hq _ _).mpr (by simpa only [ha] using hf)⟩
  intro x
  rcases lt_trichotomy (q x) x with h|h|h
  · obtain ⟨n,k,hg⟩ := grid_dense h
    exact False.elim (hg.1.not_ge (by simpa only [hgrid n k] using q.monotone hg.2.le))
  · exact h
  · obtain ⟨n,k,hg⟩ := grid_dense h
    exact False.elim (hg.2.not_ge (by simpa only [hgrid n k] using q.monotone hg.1.le))

end Markers

private theorem curve_rigid : OMA.S_mo_478606.IsRigid (Set.range curve) := by
  change OMA.S_mo_478606.IsRigid (Set.range (limitCurve marker_lt))
  intro H x
  let e := paramEquiv marker_lt
  let p : ℝ → ℝ := fun t => e.symm (H (e t))
  have hp := induced_mono marker_lt H
  have hps : Surjective p := e.symm.surjective.comp (H.surjective.comp e.surjective)
  let q : ℝ ≃o ℝ := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono p hp) hps
  have he (t : ℝ) : e (q t) = H (e t) := e.apply_symm_apply _
  have he' (t : ℝ) : e (q.symm t) = H.symm (e t) := by
    apply H.injective
    rw [H.apply_symm_apply, ← he, q.apply_symm_apply]
  have hq (a b : ℝ) : Fold (limitCurve marker_lt) a b ↔ Fold (limitCurve marker_lt) (q a) (q b) := by
    constructor
    · exact transport_fold marker_lt H q he
    · intro hf
      simpa only [q.symm_apply_apply] using transport_fold marker_lt H.symm q.symm he' hf
  obtain ⟨t,rfl⟩ := e.surjective x
  rw [← he,fixing q hq t]

end OMA.RigidCurve

open OMA.RigidCurve in
theorem OMA.solution : type_of% @OMA.S_mo_478606.main :=
  ⟨curve, limit_cont marker_lt, limit_inj marker_lt, curve_rigid⟩
