import OMAStatements.S_mse_1911440
import Mathlib

/-! Flatten the successive rational points while fixing the earlier values.
The Lipschitz constants of the modifications have bounded products, so the
quadratic bound obtained at a point persists through later stages. -/

-- Original Lean proof by @kofls, Left to Solve PR #17657.
-- Asier Calbet describes the quadratic-control approach at https://math.stackexchange.com/questions/1911440.

namespace OMA.RationalFlattening

open Filter Asymptotics
open scoped Topology

private def ramp (r L x : ℚ) : ℚ := if x ≤ r then x^2 / (2*r) else r/2 + L*(x-r)

private def capped (r L x : ℚ) : ℚ := min x (ramp r L x)

private def flat (r L x : ℚ) : ℚ := if 0 ≤ x then capped r L x else -capped r L (-x)

private lemma quad_bounds {r x y : ℚ} (hr : 0 < r) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ r) :
    0 ≤ y^2 / (2*r) - x^2 / (2*r) ∧ y^2 / (2*r) - x^2 / (2*r) ≤ y - x := by
  have hr₂ : 0 < 2*r := by positivity
  rw [← sub_div]
  refine ⟨div_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hx (hx.trans hxy)).mpr hxy)) hr₂.le, ?_⟩
  rw [div_le_iff₀ hr₂]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2*r - y - x by linarith)]

private lemma ramp_control {r L x y : ℚ} (hr : 0 < r) (hL : 1 ≤ L)
    (hx : 0 ≤ x) (hxy : x < y) :
    ramp r L x < ramp r L y ∧ ramp r L y - ramp r L x ≤ L*(y-x) := by
  have hscale {t : ℚ} (ht : 0 ≤ t) : t ≤ L*t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL ht
  by_cases hy : y ≤ r
  · rw [ramp, ramp, if_pos (hxy.le.trans hy), if_pos hy]
    exact ⟨div_lt_div_of_pos_right ((sq_lt_sq₀ hx (hx.trans hxy.le)).mpr hxy) (by positivity),
      (quad_bounds hr hx hxy.le hy).2.trans (hscale (sub_nonneg.mpr hxy.le))⟩
  · have hyr := lt_of_not_ge hy
    have hpos : 0 < L*(y-r) := mul_pos (zero_lt_one.trans_le hL) (sub_pos.mpr hyr)
    by_cases hxr : x ≤ r
    · have h := quad_bounds hr hx hxr le_rfl
      have he : r^2/(2*r) = r/2 := by field_simp [hr.ne']
      rw [he] at h
      have hle := h.2.trans (hscale (sub_nonneg.mpr hxr))
      rw [ramp, ramp, if_pos hxr, if_neg hy]
      exact ⟨by linarith [h.1], by nlinarith⟩
    · rw [ramp, ramp, if_neg hxr, if_neg hy]
      exact ⟨by nlinarith [mul_pos (zero_lt_one.trans_le hL) (sub_pos.mpr hxy)], by nlinarith⟩

private lemma capped_control {r L x y : ℚ} (hr : 0 < r) (hL : 1 ≤ L)
    (hx : 0 ≤ x) (hxy : x < y) :
    capped r L x < capped r L y ∧ capped r L y - capped r L x ≤ L*(y-x) := by
  obtain ⟨hm, hb⟩ := ramp_control hr hL hx hxy
  refine ⟨lt_min ((min_le_left _ _).trans_lt hxy) ((min_le_right _ _).trans_lt hm), ?_⟩
  unfold capped
  by_cases h : x ≤ ramp r L x
  · rw [min_eq_left h]
    exact (sub_le_sub_right (min_le_left y _) _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hxy.le))
  · rw [min_eq_right (lt_of_not_ge h).le]
    exact (sub_le_sub_right (min_le_right y _) _).trans hb

private lemma capped_nonneg {r L x : ℚ} (hr : 0 < r) (hL : 1 ≤ L) (hx : 0 ≤ x) :
    0 ≤ capped r L x := by
  apply le_min hx
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  unfold ramp
  split
  · positivity
  · rename_i h
    have := sub_nonneg.mpr (lt_of_not_ge h).le
    positivity

private lemma flat_control {r L : ℚ} (hr : 0 < r) (hL : 1 ≤ L) {x y : ℚ} (hxy : x < y) :
    flat r L x < flat r L y ∧ flat r L y - flat r L x ≤ L*(y-x) := by
  by_cases hx : 0 ≤ x
  · simpa only [flat, if_pos hx, if_pos (hx.trans hxy.le)] using capped_control hr hL hx hxy
  · by_cases hy : 0 ≤ y
    · have hc : capped r L 0 = 0 := by simp [capped, ramp, hr.le]
      have hneg : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
      have hpx := (capped_control hr hL (le_refl (0 : ℚ)) hneg).1
      rw [hc] at hpx
      have hpy := capped_nonneg hr hL hy
      have hsum : capped r L y + capped r L (-x) ≤ y - x :=
        (add_le_add (min_le_left y (ramp r L y)) (min_le_left (-x) (ramp r L (-x)))).trans_eq (sub_eq_add_neg _ _).symm
      rw [flat, flat, if_neg hx, if_pos hy]
      refine ⟨by linarith, ?_⟩
      exact (by linarith : capped r L y - -capped r L (-x) ≤ y - x).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hxy.le))
    · obtain ⟨hm, hb⟩ := capped_control hr hL (neg_nonneg.mpr (lt_of_not_ge hy).le) (neg_lt_neg hxy)
      rw [flat, flat, if_neg hx, if_neg hy]
      exact ⟨neg_lt_neg hm, by nlinarith⟩

private lemma flat_quad {r L x : ℚ} (hr : 0 < r) (hL : 1 ≤ L) :
    |flat r L x| ≤ r⁻¹ * |x|^2 := by
  have hc (z : ℚ) (hz : 0 ≤ z) : capped r L z ≤ r⁻¹ * z^2 := by
    by_cases h : z ≤ r
    · apply (min_le_right z _).trans
      rw [ramp, if_pos h, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg z) hr (by linarith)
    · apply (min_le_left z _).trans
      rw [← div_eq_inv_mul, le_div_iff₀ hr]
      nlinarith [mul_nonneg hz (sub_nonneg.mpr (lt_of_not_ge h).le)]
  by_cases hx : 0 ≤ x
  · rw [flat, if_pos hx, abs_of_nonneg (capped_nonneg hr hL hx), abs_of_nonneg hx]
    exact hc x hx
  · have hn := neg_nonneg.mpr (lt_of_not_ge hx).le
    rw [flat, if_neg hx, abs_neg, abs_of_nonneg (capped_nonneg hr hL hn), abs_of_neg (lt_of_not_ge hx)]
    exact hc (-x) hn

private lemma exists_flattening (a R L : ℚ) (hR : 0 < R) (hL : 1 < L) :
    ∃ G : ℚ → ℚ, StrictMono G ∧ (∀ x y, |G x-G y| ≤ L*|x-y|) ∧ G a = a ∧
      (∀ x, R ≤ |x-a| → G x = x) ∧ ∃ D : ℚ, 0 < D ∧ ∀ x, |G x-a| ≤ D*|x-a|^2 := by
  let r := (L-1)*R/L
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hr : 0 < r := div_pos (mul_pos (sub_pos.mpr hL) hR) hL₀
  have hrel : r*L = (L-1)*R := div_mul_cancel₀ _ hL₀.ne'
  have hrR : r < R := (div_lt_iff₀ hL₀).mpr (by nlinarith)
  have hcap (t : ℚ) (ht : R ≤ t) : capped r L t = t := by
    unfold capped
    apply min_eq_left
    rw [ramp, if_neg (not_le_of_gt (hrR.trans_le ht))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hL.le) (sub_nonneg.mpr ht)]
  let G (x : ℚ) := a + flat r L (x-a)
  have hm : StrictMono G := fun x y h => add_lt_add_right (flat_control hr hL.le (sub_lt_sub_right h a)).1 a
  have hbound {x y : ℚ} (hxy : x < y) : |G y-G x| ≤ L*|y-x| := by
    rw [abs_of_pos (sub_pos.mpr (hm hxy)), abs_of_pos (sub_pos.mpr hxy)]
    have h := (flat_control hr hL.le (sub_lt_sub_right hxy a)).2
    dsimp only [G]
    nlinarith
  refine ⟨G, hm, ?_, ?_, ?_, r⁻¹, inv_pos.mpr hr, ?_⟩
  · intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · simpa only [abs_sub_comm] using hbound h
    · simp
    · exact hbound h
  · simp [G, flat, capped, ramp, hr.le]
  · intro x hx
    by_cases h : 0 ≤ x-a
    · rw [abs_of_nonneg h] at hx
      change a + flat r L (x-a) = x
      rw [flat, if_pos h, hcap _ hx]
      ring
    · have hn := lt_of_not_ge h
      rw [abs_of_neg hn] at hx
      change a + flat r L (x-a) = x
      rw [flat, if_neg h, hcap _ hx]
      ring
  · intro x
    change |a + flat r L (x-a) - a| ≤ _
    rw [show a + flat r L (x-a) - a = flat r L (x-a) by ring]
    exact flat_quad hr hL.le

private def scale (n : ℕ) : ℚ := 1 + ((n : ℚ)+1)⁻¹

private lemma scale_one_le (n : ℕ) : 1 ≤ scale n :=
  le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))

private lemma scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_one_le n)

private lemma scale_le_two (n : ℕ) : scale n ≤ 2 := by
  have hp : (0 : ℚ) < (n : ℚ)+1 := by positivity
  have h : ((n : ℚ)+1)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hp, one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  unfold scale
  linarith

private lemma scale_succ_lt (n : ℕ) : scale (n+1) < scale n := by
  unfold scale
  apply add_lt_add_right
  apply (inv_lt_inv₀ (by positivity) (by positivity)).2
  push_cast
  linarith

private lemma positive_bound (s : Finset ℕ) (g : ℕ → ℚ) (hg : ∀ i ∈ s, 0 < g i) :
    ∃ r : ℚ, 0 < r ∧ ∀ i ∈ s, r ≤ g i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr, h⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    refine ⟨min r (g i), lt_min hr (hg i (Finset.mem_insert_self _ _)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h j hj)

private structure Step (e : ℕ ≃ ℚ) (n : ℕ) (f : ℚ → ℚ) where
  g : ℚ → ℚ
  strict : StrictMono g
  fixed : ∀ i ≤ n, g (f (e i)) = f (e i)
  bound : ∀ x y, scale (n+1) * |g x-g y| ≤ scale n * |x-y|
  quadratic : ∃ D : ℚ, 0 < D ∧ ∀ x, |g x-g (f (e n))| ≤ D*|x-f (e n)|^2

private theorem step_exists (e : ℕ ≃ ℚ) (n : ℕ) (f : ℚ → ℚ) (hf : StrictMono f) :
    Nonempty (Step e n f) := by
  obtain ⟨R, hR, hRadius⟩ := positive_bound (Finset.range n) (fun i => |f (e i) - f (e n)|) (by
    intro i hi
    refine abs_pos.mpr (sub_ne_zero.mpr fun h => ?_)
    exact (ne_of_lt (Finset.mem_range.mp hi)) (e.injective (hf.injective h)))
  let L := scale n / scale (n+1)
  have hL : 1 < L := (lt_div_iff₀ (scale_pos _)).mpr (by simpa using scale_succ_lt n)
  obtain ⟨G, hG, hLip, hcenter, hfix, D, hD, hquad⟩ := exists_flattening (f (e n)) R L hR hL
  refine ⟨⟨G, hG, ?_, ?_, D, hD, ?_⟩⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | hi
    · exact hcenter
    · exact hfix _ (hRadius i (Finset.mem_range.mpr hi))
  · intro x y
    calc
      _ ≤ scale (n+1) * (L*|x-y|) := mul_le_mul_of_nonneg_left (hLip x y) (scale_pos _).le
      _ = _ := by
        dsimp only [L]
        field_simp [(scale_pos (n+1)).ne']
  · intro x
    rw [hcenter]
    exact hquad x

private noncomputable def nextStep (e : ℕ ≃ ℚ) (n : ℕ) (f : {f : ℚ → ℚ // StrictMono f}) :
    Step e n f.1 := Classical.choice (step_exists e n f.1 f.2)

private noncomputable def stages (e : ℕ ≃ ℚ) : ℕ → {f : ℚ → ℚ // StrictMono f}
  | 0 => ⟨id, by intro x y h; exact h⟩
  | n+1 =>
    let f := stages e n
    let s := nextStep e n f
    ⟨s.g ∘ f.1, s.strict.comp f.2⟩

private lemma stage_fixed (e : ℕ ≃ ℚ) {i n : ℕ} (hi : i ≤ n) :
    (stages e n).1 (e i) = (stages e i).1 (e i) := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    exact ((nextStep e n (stages e n)).fixed i hi).trans ih

private lemma stage_bound (e : ℕ ≃ ℚ) {m n : ℕ} (h : m ≤ n) (x y : ℚ) :
    scale n * |(stages e n).1 x - (stages e n).1 y| ≤
      scale m * |(stages e m).1 x - (stages e m).1 y| := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    exact ((nextStep e n (stages e n)).bound ((stages e n).1 x) ((stages e n).1 y)).trans ih

private lemma stage_relative (e : ℕ ≃ ℚ) {m n : ℕ} (h : m ≤ n) (x y : ℚ) :
    |(stages e n).1 x - (stages e n).1 y| ≤ 2*|(stages e m).1 x - (stages e m).1 y| := by
  have hm := mul_le_mul_of_nonneg_right (scale_le_two m) (abs_nonneg ((stages e m).1 x - (stages e m).1 y))
  have hn := mul_le_mul_of_nonneg_right (scale_one_le n) (abs_nonneg ((stages e n).1 x - (stages e n).1 y))
  simpa only [one_mul] using hn.trans ((stage_bound e h x y).trans hm)

private lemma stage_quadratic (e : ℕ ≃ ℚ) (i : ℕ) :
    ∃ B : ℚ, 0 < B ∧ ∀ x, |(stages e (i+1)).1 x - (stages e (i+1)).1 (e i)| ≤ B*|x-e i|^2 := by
  let f := stages e i
  obtain ⟨D, hD, hquad⟩ := (nextStep e i f).quadratic
  refine ⟨4*D, by positivity, fun x => ?_⟩
  have h : |f.1 x - f.1 (e i)| ≤ 2*|x-e i| := stage_relative e (Nat.zero_le i) x (e i)
  have hsq := (sq_le_sq₀ (abs_nonneg (f.1 x-f.1 (e i))) (by positivity)).mpr h
  calc
    _ ≤ D*|f.1 x-f.1 (e i)|^2 := hquad (f.1 x)
    _ ≤ D*(2*|x-e i|)^2 := mul_le_mul_of_nonneg_left hsq hD.le
    _ = _ := by ring

private lemma rat_norm (x : ℚ) : ‖x‖ = (|x| : ℝ) := by
  rw [← Rat.norm_cast_real, Real.norm_eq_abs]

private theorem increasing_flat : ∃ f : ℚ → ℚ, StrictMono f ∧ ∀ q : ℚ, HasDerivAt f 0 q := by
  let e := (Denumerable.eqv ℚ).symm
  let f (x : ℚ) := (stages e (e.symm x)).1 x
  have agree (x : ℚ) (n : ℕ) (h : e.symm x ≤ n) : f x = (stages e n).1 x := by
    simpa only [e.apply_symm_apply] using (stage_fixed e h).symm
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    let m := max (e.symm x) (e.symm y)
    rw [agree x m (le_max_left _ _), agree y m (le_max_right _ _)]
    exact (stages e m).2 h
  · intro q
    let i := e.symm q
    have hqi : e i = q := e.apply_symm_apply q
    obtain ⟨B, hB, hquad⟩ := stage_quadratic e i
    have hbound (x : ℚ) : |f x-f q| ≤ (2*B)*|x-q|^2 := by
      let m := max (i+1) (e.symm x)
      have hqm : e.symm q ≤ m := (Nat.le_succ i).trans (le_max_left _ _)
      calc
        _ = |(stages e m).1 x - (stages e m).1 q| := by rw [agree x m (le_max_right _ _), agree q m hqm]
        _ ≤ 2*|(stages e (i+1)).1 x - (stages e (i+1)).1 q| := stage_relative e (le_max_left _ _) x q
        _ ≤ 2*(B*|x-q|^2) := mul_le_mul_of_nonneg_left (by simpa only [hqi] using hquad x) (by norm_num)
        _ = _ := by ring
    have hO : (fun x : ℚ => f x-f q) =O[𝓝 q] (fun x => (x-q)^2) := by
      apply Asymptotics.IsBigO.of_bound (2*(B : ℝ))
      filter_upwards with x
      rw [norm_pow, rat_norm, rat_norm]
      exact_mod_cast hbound x
    have ht : Tendsto (fun x : ℚ => x-q) (𝓝 q) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℚ => x-q) q := (continuous_id.sub continuous_const).continuousAt
      simpa only [sub_self] using hc.tendsto
    have hp : (fun x : ℚ => x^2) =o[𝓝 0] (fun x => x^1) := isLittleO_pow_pow (by decide)
    have ho : (fun x : ℚ => (x-q)^2) =o[𝓝 q] (fun x => x-q) := by
      simpa only [Function.comp_def, pow_one] using hp.comp_tendsto ht
    rw [hasDerivAt_iff_isLittleO]
    simpa only [smul_zero, sub_zero] using hO.trans_isLittleO ho

end OMA.RationalFlattening

theorem OMA.solution : type_of% @OMA.S_mse_1911440.main := by
  exact OMA.RationalFlattening.increasing_flat
