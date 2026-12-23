import OMAStatements.S_mo_459996
import Mathlib

-- Credit: @pankajarm
/-
The normalizer of Diff([0,1]) in Homeo([0,1]) is Diff([0,1]) (Takens rigidity in dimension one).
Outline.
1. A smooth contraction f of an interval with fixed point x0 and derivative l there is linearised
   by a smooth m with m (f y) = l * m y (Sternberg), including the one-sided case.
2. If h normalises Diff, then h is differentiable at some interior point (monotone function), hence
   at all of them by transitivity, with non-zero derivative as the same holds for the inverse.
   Linearising g and h g h^-1 at a fixed point shows that h is smooth in the interior.
3. At an end point there are g and h g h^-1 which both have derivative less than 1. In linearising
   coordinates h becomes H with H (nu t) = mu H t. Conjugating x + x^2 (1 - x) / 4 and comparing
   second order terms gives nu = mu and H' t * t^2 = c * (H t)^2, so H t = t / (c + C t).
-/
open Set Filter Topology
open scoped ContDiff

namespace Tk

lemma antider {a b x0 : ℝ} (hab : a < b) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    ∃ W : ℝ → ℝ, W x0 = 0 ∧ ∀ y ∈ Icc a b, HasDerivWithinAt W (w y) (Icc a b) y := by
  have hc : Continuous (IccExtend hab.le (Set.domRestrict (Icc a b) w)) :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.1 hw)
  refine ⟨fun y => ∫ t in x0..y, IccExtend hab.le (Set.domRestrict (Icc a b) w) t, by simp, ?_⟩
  intro y hy
  have h := (Continuous.integral_hasStrictDerivAt hc x0 y).hasDerivAt.hasDerivWithinAt (s := Icc a b)
  rwa [IccExtend_of_mem hab.le _ hy] at h

lemma eq_of_deriv {a b x0 : ℝ} (hx : x0 ∈ Icc a b) {U V u v : ℝ → ℝ}
    (hU : ∀ y ∈ Icc a b, HasDerivWithinAt U (u y) (Icc a b) y)
    (hV : ∀ y ∈ Icc a b, HasDerivWithinAt V (v y) (Icc a b) y)
    (huv : ∀ y ∈ Icc a b, u y = v y) (h0 : U x0 = V x0) : ∀ y ∈ Icc a b, U y = V y := by
  intro y hy
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f := fun y => U y - V y) (f' := fun y => u y - v y)
    (fun z hz => (hU z hz).sub (hV z hz)) (fun z hz => by simp [huv z hz]) hx hy
  have h2 : (U y - V y) - (U x0 - V x0) = 0 := by
    rw [← norm_le_zero_iff]; simpa using h
  linarith

lemma smooth_succ {a b : ℝ} (hab : a < b) {W w : ℝ → ℝ} {k : ℕ}
    (hw : ContDiffOn ℝ k w (Icc a b))
    (hW : ∀ y ∈ Icc a b, HasDerivWithinAt W (w y) (Icc a b) y) :
    ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) W (Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  have : ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 := by push_cast; rfl
  rw [this, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨fun y hy => (hW y hy).differentiableWithinAt, ?_, ?_⟩
  · intro h; exact absurd h (by simp)
  · exact hw.congr fun y hy => (hW y hy).derivWithin (hu y hy)

lemma smooth_inf {a b : ℝ} (hab : a < b) {W w : ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Icc a b))
    (hW : ∀ y ∈ Icc a b, HasDerivWithinAt W (w y) (Icc a b) y) :
    ContDiffOn ℝ ∞ W (Icc a b) := by
  rw [contDiffOn_infty]
  intro n
  exact (smooth_succ hab ((contDiffOn_infty.1 hw) n) hW).of_le (by exact_mod_cast Nat.le_succ n)

lemma smooth_deriv {a b : ℝ} (hab : a < b) {W : ℝ → ℝ} {k : ℕ}
    (hW : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) W (Icc a b)) :
    ContDiffOn ℝ k (derivWithin W (Icc a b)) (Icc a b) ∧
    ∀ y ∈ Icc a b, HasDerivWithinAt W (derivWithin W (Icc a b) y) (Icc a b) y := by
  have hu := uniqueDiffOn_Icc hab
  have h1 : ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 := by push_cast; rfl
  rw [h1, contDiffOn_succ_iff_derivWithin hu] at hW
  exact ⟨hW.2.2, fun y hy => (hW.1 y hy).hasDerivWithinAt⟩

lemma smooth_deriv_inf {a b : ℝ} (hab : a < b) {W : ℝ → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Icc a b)) :
    ContDiffOn ℝ ∞ (derivWithin W (Icc a b)) (Icc a b) ∧
    ∀ y ∈ Icc a b, HasDerivWithinAt W (derivWithin W (Icc a b) y) (Icc a b) y := by
  constructor
  · rw [contDiffOn_infty] at hW ⊢
    intro n
    exact (smooth_deriv hab (hW (n+1))).1
  · exact (smooth_deriv (k := 0) hab ((contDiffOn_infty.1 hW) 1)).2

lemma exists_sol {a b θ : ℝ} (hab : a ≤ b) (hθ : θ < 1) (hθ0 : 0 ≤ θ) {f A B : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hm : MapsTo f (Icc a b) (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hAθ : ∀ y ∈ Icc a b, |A y| ≤ θ)
    (hB : ContinuousOn B (Icc a b)) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧ ∀ y ∈ Icc a b, v y = A y * v (f y) + B y := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  let f' : C(Icc a b, Icc a b) := ⟨fun y => ⟨f y, hm y.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩
  let A' : C(Icc a b, ℝ) := ⟨fun y => A y, continuousOn_iff_continuous_domRestrict.1 hA⟩
  let B' : C(Icc a b, ℝ) := ⟨fun y => B y, continuousOn_iff_continuous_domRestrict.1 hB⟩
  let T : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun v => A' * v.comp f' + B'
  have hT : ContractingWith ⟨θ, hθ0⟩ T := by
    refine ⟨by exact_mod_cast hθ, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro y
    have h1 : dist (T u y) (T v y) = |A y| * dist (u (f' y)) (v (f' y)) := by
      simp only [T, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
        Real.dist_eq]
      rw [← abs_mul]; congr 1; change A y * _ + _ - (A y * _ + _) = _; ring
    rw [h1]
    exact mul_le_mul (hAθ y y.2) (ContinuousMap.dist_apply_le_dist _) dist_nonneg hθ0
  let v := ContractingWith.fixedPoint T hT
  have hv : T v = v := hT.fixedPoint_isFixedPt
  refine ⟨IccExtend hab v, (Continuous.Icc_extend' v.continuous).continuousOn, ?_⟩
  intro y hy
  rw [IccExtend_of_mem hab _ hy, IccExtend_of_mem hab _ (hm hy)]
  have := congrArg (fun w : C(Icc a b, ℝ) => w ⟨y, hy⟩) hv
  exact this.symm

lemma zero_sol {a b c : ℝ} (hab : a ≤ b) (hc : c < 1) (hc0 : 0 ≤ c) {f D : ℝ → ℝ}
    (hm : MapsTo f (Icc a b) (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (h : ∀ y ∈ Icc a b, D y = c * D (f y)) : ∀ y ∈ Icc a b, D y = 0 := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hD.abs
  have h1 : |D x| ≤ c * |D x| := by
    calc |D x| = c * |D (f x)| := by rw [h x hx, abs_mul, abs_of_nonneg hc0]
      _ ≤ c * |D x| := mul_le_mul_of_nonneg_left (hmax (hm hx)) hc0
  have h2 : |D x| = 0 := by nlinarith [abs_nonneg (D x)]
  intro y hy
  have h3 : |D y| ≤ |D x| := hmax hy
  exact abs_eq_zero.1 (le_antisymm (h3.trans h2.le) (abs_nonneg _))

/-- a contraction with fixed point maps the interval to itself -/
lemma contr_maps {a b x0 θ : ℝ} (hx : x0 ∈ Icc a b) (hθ : θ < 1)
    {f f1 : ℝ → ℝ} (hf : ∀ y ∈ Icc a b, HasDerivWithinAt f (f1 y) (Icc a b) y)
    (hpos : ∀ y ∈ Icc a b, 0 < f1 y) (hle : ∀ y ∈ Icc a b, f1 y ≤ θ) (hfx : f x0 = x0) :
    (∀ y ∈ Icc a b, |f y - x0| ≤ θ * |y - x0|) ∧ MapsTo f (Icc a b) (Icc a b) ∧
    StrictMonoOn f (Icc a b) := by
  have hmono : StrictMonoOn f (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      (fun y hy => (hf y hy).continuousWithinAt) (f' := f1) ?_ ?_
    · intro y hy; exact (hf y (interior_subset hy)).mono interior_subset
    · intro y hy; exact hpos y (interior_subset hy)
  have h1 : ∀ y ∈ Icc a b, |f y - x0| ≤ θ * |y - x0| := by
    intro y hy
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := θ)
      hf (fun z hz => by rw [Real.norm_eq_abs, abs_of_pos (hpos z hz)]; exact hle z hz) hx hy
    rwa [hfx, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hθ0 : 0 < θ := (hpos x0 hx).trans_le (hle x0 hx)
  refine ⟨h1, ?_, hmono⟩
  intro y hy
  have h2 := h1 y hy
  rcases le_total x0 y with h | h
  · have h3 : x0 ≤ f y := by rw [← hfx]; exact hmono.monotoneOn hx hy h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h2
    exact ⟨hx.1.trans h3, by nlinarith [hy.2]⟩
  · have h3 : f y ≤ x0 := by rw [← hfx]; exact hmono.monotoneOn hy hx h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2
    exact ⟨by nlinarith [hy.1], h3.trans hx.2⟩

lemma sternberg {a b x0 θ : ℝ} (hab : a < b) (hx : x0 ∈ Icc a b) (hθ : θ < 1)
    {f f1 : ℝ → ℝ} (hf : ∀ y ∈ Icc a b, HasDerivWithinAt f (f1 y) (Icc a b) y)
    (hs : ContDiffOn ℝ ∞ f1 (Icc a b))
    (hpos : ∀ y ∈ Icc a b, 0 < f1 y) (hle : ∀ y ∈ Icc a b, f1 y ≤ θ) (hfx : f x0 = x0) :
    ∃ m m1 : ℝ → ℝ, ContDiffOn ℝ ∞ m1 (Icc a b) ∧
      (∀ y ∈ Icc a b, HasDerivWithinAt m (m1 y) (Icc a b) y) ∧ (∀ y ∈ Icc a b, 0 < m1 y) ∧
      m x0 = 0 ∧ m1 x0 = 1 ∧ ∀ y ∈ Icc a b, m (f y) = f1 x0 * m y := by
  obtain ⟨-, hm, -⟩ := contr_maps hx hθ hf hpos hle hfx
  have hθ0 : 0 < θ := (hpos x0 hx).trans_le (hle x0 hx)
  have hfc : ContinuousOn f (Icc a b) := fun y hy => (hf y hy).continuousWithinAt
  have hfs : ContDiffOn ℝ ∞ f (Icc a b) := smooth_inf hab hs hf
  obtain ⟨hs2, hf2⟩ := smooth_deriv_inf hab hs
  set f2 := derivWithin f1 (Icc a b) with hf2def
  have hq : ContDiffOn ℝ ∞ (fun y => f2 y / f1 y) (Icc a b) :=
    hs2.div hs fun y hy => (hpos y hy).ne'
  set l := f1 x0 with hl
  have hl0 : 0 < l := hpos x0 hx
  have hl1 : l < 1 := (hle x0 hx).trans_lt hθ
  obtain ⟨w1, hw1c, hw1⟩ := exists_sol hab.le hθ hθ0.le hfc hm hs.continuousOn
    (fun y hy => by rw [abs_of_pos (hpos y hy)]; exact hle y hy) hq.continuousOn
  obtain ⟨u, hu0, hu⟩ := antider (x0 := x0) hab hw1c
  have hcomp : ∀ {W w : ℝ → ℝ}, (∀ y ∈ Icc a b, HasDerivWithinAt W (w y) (Icc a b) y) →
      ∀ y ∈ Icc a b, HasDerivWithinAt (fun y => W (f y)) (w (f y) * f1 y) (Icc a b) y :=
    fun hW y hy => HasDerivWithinAt.comp y (hW (f y) (hm hy)) (hf y hy) hm
  have hueq : ∀ y ∈ Icc a b, u y = u (f y) + (Real.log (f1 y) - Real.log l) := by
    refine eq_of_deriv hx hu (v := fun y => w1 (f y) * f1 y + f2 y / f1 y) ?_ ?_ ?_
    · intro y hy
      exact (hcomp hu y hy).add (((hf2 y hy).log (hpos y hy).ne').sub_const _)
    · intro y hy; rw [hw1 y hy]; ring
    · rw [hfx, hu0]; simp [hl]
  let E : ℝ → ℝ := fun y => Real.exp (u y)
  have hE0 : ∀ y, 0 < E y := fun y => Real.exp_pos _
  have hEeq : ∀ y ∈ Icc a b, l * E y = E (f y) * f1 y := by
    intro y hy
    simp only [E]
    rw [hueq y hy, Real.exp_add, Real.exp_sub, Real.exp_log (hpos y hy), Real.exp_log hl0]
    field_simp
  have key : ∀ k : ℕ, ContDiffOn ℝ k E (Icc a b) ∧ ∀ (c : ℝ) (β v : ℝ → ℝ), 0 ≤ c → c < 1 →
      ContDiffOn ℝ k β (Icc a b) → ContinuousOn v (Icc a b) →
      (∀ y ∈ Icc a b, v y = c * v (f y) + β y) → ContDiffOn ℝ k v (Icc a b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, fun c β v _ _ _ hv _ => ?_⟩
      · have : ContinuousOn u (Icc a b) := fun y hy => (hu y hy).continuousWithinAt
        exact contDiffOn_zero.2 (Real.continuous_exp.comp_continuousOn this)
      · exact contDiffOn_zero.2 hv
    | succ k ih =>
      obtain ⟨hE, hL⟩ := ih
      have hwE : ContDiffOn ℝ k w1 (Icc a b) := by
        have h1 : ContDiffOn ℝ k (fun y => w1 y / E y) (Icc a b) := by
          refine hL l (fun y => f2 y / f1 y / E y) _ hl0.le hl1 ?_ ?_ ?_
          · exact ((contDiffOn_infty.1 hq) k).div hE fun y _ => (hE0 y).ne'
          · exact hw1c.div hE.continuousOn fun y _ => (hE0 y).ne'
          · intro y hy
            have e1 := hEeq y hy
            have e2 := (hE0 y).ne'
            have e3 := (hE0 (f y)).ne'
            have e4 := (hpos y hy).ne'
            rw [hw1 y hy]
            field_simp
            have : l * E y * w1 (f y) = E (f y) * f1 y * w1 (f y) := by rw [e1]
            linear_combination (-f1 y) * this
        refine (h1.mul hE).congr fun y _ => ?_
        have e2 := (hE0 y).ne'
        field_simp
      refine ⟨Real.contDiff_exp.comp_contDiffOn (smooth_succ hab hwE hu), ?_⟩
      intro c β v hc0 hc1 hβ hv hveq
      obtain ⟨hβ1, hβd⟩ := smooth_deriv hab hβ
      set β1 := derivWithin β (Icc a b)
      have hcl : c * l < 1 := by nlinarith
      have hB : ContDiffOn ℝ k (fun y => β1 y / E y) (Icc a b) :=
        hβ1.div hE fun y _ => (hE0 y).ne'
      obtain ⟨w2, hw2c, hw2⟩ := exists_sol (A := fun _ => c * l) hab.le hcl (by positivity) hfc hm
        continuousOn_const (fun y _ => by rw [abs_of_nonneg (by positivity)]) hB.continuousOn
      have hw2s := hL (c * l) _ w2 (by positivity) hcl hB hw2c hw2
      have hEw : ContDiffOn ℝ k (fun y => E y * w2 y) (Icc a b) := hE.mul hw2s
      obtain ⟨V, hV0, hV⟩ := antider (x0 := x0) hab hEw.continuousOn
      have hVs := smooth_succ hab hEw hV
      have hveq0 := hveq x0 hx
      rw [hfx] at hveq0
      have hVeq : ∀ y ∈ Icc a b, V y + v x0 = c * (V (f y) + v x0) + β y := by
        refine eq_of_deriv hx (fun y hy => (hV y hy).add_const _)
          (v := fun y => c * (E (f y) * w2 (f y) * f1 y) + β1 y) ?_ ?_ ?_
        · intro y hy
          exact (((hcomp hV y hy).add_const _).const_mul c).add (hβd y hy)
        · intro y hy
          have e1 := hEeq y hy
          have e2 := (hE0 y).ne'
          rw [hw2 y hy]
          field_simp
          linear_combination (c * w2 (f y)) * e1
        · rw [hfx, hV0]; linarith
      have hD := zero_sol (D := fun y => v y - (V y + v x0)) hab.le hc1 hc0 hm
        (hv.sub (hVs.continuousOn.add continuousOn_const)) (fun y hy => by
          have e1 := hveq y hy
          have e2 := hVeq y hy
          linear_combination e1 - e2)
      refine (hVs.add (contDiffOn_const (c := v x0))).congr fun y hy => ?_
      have := hD y hy
      linarith
  have hEs : ContDiffOn ℝ ∞ E (Icc a b) := contDiffOn_infty.2 fun k => (key k).1
  obtain ⟨m, hm0, hmd⟩ := antider (x0 := x0) hab hEs.continuousOn
  refine ⟨m, E, hEs, hmd, fun y _ => hE0 y, hm0, by simp [E, hu0], ?_⟩
  refine eq_of_deriv hx (hcomp hmd) (fun y hy => (hmd y hy).const_mul l) ?_ ?_
  · intro y hy; exact (hEeq y hy).symm
  · rw [hfx, hm0]; ring

end Tk
namespace Tk
open OMA.S_mo_459996

lemma inv_smooth {a b : ℝ} (hab : a < b) {F F1 : ℝ → ℝ} (hF1 : ContDiffOn ℝ ∞ F1 (Icc a b))
    (hF : ∀ y ∈ Icc a b, HasDerivWithinAt F (F1 y) (Icc a b) y) (hpos : ∀ y ∈ Icc a b, 0 < F1 y) :
    ∃ G : ℝ → ℝ, F a < F b ∧ StrictMonoOn F (Icc a b) ∧ MapsTo F (Icc a b) (Icc (F a) (F b)) ∧
      ContDiffOn ℝ ∞ G (Icc (F a) (F b)) ∧ MapsTo G (Icc (F a) (F b)) (Icc a b) ∧
      (∀ y ∈ Icc a b, G (F y) = y) ∧ (∀ z ∈ Icc (F a) (F b), F (G z) = z) ∧
      ∀ z ∈ Icc (F a) (F b), HasDerivWithinAt G (1 / F1 (G z)) (Icc (F a) (F b)) z := by
  have hc : ContinuousOn F (Icc a b) := fun y hy => (hF y hy).continuousWithinAt
  have hmono : StrictMonoOn F (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hc (f' := F1) ?_ ?_
    · intro y hy; exact (hF y (interior_subset hy)).mono interior_subset
    · intro y hy; exact hpos y (interior_subset hy)
  have hla := left_mem_Icc.2 hab.le
  have hlb := right_mem_Icc.2 hab.le
  have hFab : F a < F b := hmono hla hlb hab
  have hmaps : MapsTo F (Icc a b) (Icc (F a) (F b)) := fun y hy =>
    ⟨hmono.monotoneOn hla hy hy.1, hmono.monotoneOn hy hlb hy.2⟩
  let φ : Icc a b → Icc (F a) (F b) := fun y => ⟨F y, hmaps y.2⟩
  have hφc : Continuous φ := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  have hφb : Function.Bijective φ := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hmono.injOn x.2 y.2 (congrArg Subtype.val hxy))
    · intro z
      obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc hab.le hc z.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
  let H : Icc a b ≃ₜ Icc (F a) (F b) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb) hφc
  have hH : ∀ y, H y = φ y := fun y => rfl
  let G : ℝ → ℝ := IccExtend hFab.le (fun z => (H.symm z : ℝ))
  have hGc : ContinuousOn G (Icc (F a) (F b)) :=
    (Continuous.Icc_extend' (continuous_subtype_val.comp H.symm.continuous)).continuousOn
  have hGm : MapsTo G (Icc (F a) (F b)) (Icc a b) := fun z hz => by
    simp only [G]; rw [IccExtend_of_mem hFab.le _ hz]; exact (H.symm _).2
  have hGF : ∀ y ∈ Icc a b, G (F y) = y := by
    intro y hy
    simp only [G]; rw [IccExtend_of_mem hFab.le _ (hmaps hy)]
    have : H.symm (H ⟨y, hy⟩) = ⟨y, hy⟩ := H.symm_apply_apply _
    exact congrArg Subtype.val this
  have hFG : ∀ z ∈ Icc (F a) (F b), F (G z) = z := by
    intro z hz
    simp only [G]; rw [IccExtend_of_mem hFab.le _ hz]
    have : H (H.symm ⟨z, hz⟩) = ⟨z, hz⟩ := H.apply_symm_apply _
    exact congrArg Subtype.val this
  have hGd : ∀ z ∈ Icc (F a) (F b), HasDerivWithinAt G (1 / F1 (G z)) (Icc (F a) (F b)) z := by
    intro z hz
    have hy := hGm hz
    have h0 := (hpos _ hy).ne'
    have ht : Tendsto G (𝓝[Icc (F a) (F b)] z) (𝓝[Icc a b] (G z)) :=
      tendsto_nhdsWithin_iff.2 ⟨hGc z hz, eventually_mem_nhdsWithin.mono fun w hw => hGm hw⟩
    have h1 : HasFDerivWithinAt F ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h0)) :
        ℝ →L[ℝ] ℝ) (Icc a b) (G z) := by
      exact (hF _ hy).hasFDerivWithinAt.congr_fderiv (by ext; simp)
    have h2 := HasFDerivWithinAt.of_local_left_inverse ht h1 hz
      (eventually_mem_nhdsWithin.mono fun w hw => hFG w hw)
    exact h2.hasDerivWithinAt.congr_deriv (by simp)
  refine ⟨G, hFab, hmono, hmaps, ?_, hGm, hGF, hFG, hGd⟩
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.2 hGc
  | succ n ih =>
    refine smooth_succ hFab ?_ hGd
    exact contDiffOn_const.div (((contDiffOn_infty.1 hF1) n).comp ih hGm)
      fun z hz => (hpos _ (hGm hz)).ne'

/-- real extension -/
noncomputable def hat (e : I01 ≃ₜ I01) (x : ℝ) : ℝ := (e (projIcc 0 1 zero_le_one x) : ℝ)

lemma hat_mem (e : I01 ≃ₜ I01) (x : ℝ) : hat e x ∈ Icc (0 : ℝ) 1 := (e _).2

lemma hat_val (e : I01 ≃ₜ I01) (x : I01) : hat e x = e x := by
  unfold hat; rw [projIcc_val]

lemma hat_trans (e e' : I01 ≃ₜ I01) (x : ℝ) : hat (e.trans e') x = hat e' (hat e x) := by
  unfold hat; rw [projIcc_val]; rfl

lemma hat_symm (e : I01 ≃ₜ I01) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : hat e.symm (hat e x) = x := by
  unfold hat; rw [projIcc_val, e.symm_apply_apply, projIcc_of_mem _ hx]

lemma hat_symm' (e : I01 ≃ₜ I01) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : hat e (hat e.symm x) = x :=
  hat_symm e.symm hx

lemma hat_cont (e : I01 ≃ₜ I01) : Continuous (hat e) :=
  continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)

lemma hat_mono {e : I01 ≃ₜ I01} (he : StrictMono e) : Monotone (hat e) := fun _ _ h =>
  he.monotone (monotone_projIcc _ h)

lemma hat_smono {e : I01 ≃ₜ I01} (he : StrictMono e) : StrictMonoOn (hat e) (Icc 0 1) := by
  intro x hx y hy h
  unfold hat
  rw [projIcc_of_mem _ hx, projIcc_of_mem _ hy]
  exact he h

lemma hat_zero {e : I01 ≃ₜ I01} (he : StrictMono e) : hat e 0 = 0 := by
  refine le_antisymm ?_ (hat_mem e 0).1
  calc hat e 0 ≤ hat e (hat e.symm 0) := hat_mono he (hat_mem _ _).1
    _ = 0 := hat_symm' e (by simp)

lemma hat_one {e : I01 ≃ₜ I01} (he : StrictMono e) : hat e 1 = 1 := by
  refine le_antisymm (hat_mem e 1).2 ?_
  calc (1 : ℝ) = hat e (hat e.symm 1) := (hat_symm' e (by simp)).symm
    _ ≤ hat e 1 := hat_mono he (hat_mem _ _).2

lemma hat_mem_Ioo {e : I01 ≃ₜ I01} (he : StrictMono e) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hat e x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := hat_smono he (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hx) hx.1
  have h2 := hat_smono he (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2
  rw [hat_zero he] at h1; rw [hat_one he] at h2
  exact ⟨h1, h2⟩

lemma symm_smono {e : I01 ≃ₜ I01} (he : StrictMono e) : StrictMono e.symm := by
  intro x y h
  rw [← he.lt_iff_lt]; simpa using h

lemma diff_iff (e : I01 ≃ₜ I01) : e ∈ Diff ↔
    ContDiffOn ℝ ∞ (hat e) (Icc 0 1) ∧ ContDiffOn ℝ ∞ (hat e.symm) (Icc 0 1) := Iff.rfl

lemma diff_symm {e : I01 ≃ₜ I01} (he : e ∈ Diff) : e.symm ∈ Diff := ⟨he.2, he.1⟩

lemma diff_trans {e e' : I01 ≃ₜ I01} (he : e ∈ Diff) (he' : e' ∈ Diff) : e.trans e' ∈ Diff := by
  rw [diff_iff] at *
  constructor
  · exact (he'.1.comp he.1 fun x _ => hat_mem e x).congr fun x _ => hat_trans e e' x
  · exact (he.2.comp he'.2 fun x _ => hat_mem e'.symm x).congr fun x _ =>
      hat_trans e'.symm e.symm x

/-- normaliser predicate -/
def Nm (h : I01 ≃ₜ I01) : Prop := ∀ g : I01 ≃ₜ I01, g ∈ Diff ↔ (h.symm.trans g).trans h ∈ Diff

/-- conjugate -/
def cj (h g : I01 ≃ₜ I01) : I01 ≃ₜ I01 := (h.symm.trans g).trans h

lemma cj_symm_cj (h g : I01 ≃ₜ I01) : cj h (cj h.symm g) = g := by
  ext x; simp [cj]

lemma cj_cj_symm (h g : I01 ≃ₜ I01) : cj h.symm (cj h g) = g := by
  ext x; simp [cj]

lemma nm_symm {h : I01 ≃ₜ I01} (hh : Nm h) : Nm h.symm := by
  intro g
  have := hh (cj h.symm g)
  change _ ↔ cj h (cj h.symm g) ∈ Diff at this
  rw [cj_symm_cj] at this
  exact this.symm

lemma nm_of_diff {h : I01 ≃ₜ I01} (hh : h ∈ Diff) : Nm h := by
  have h1 : ∀ {k g : I01 ≃ₜ I01}, k ∈ Diff → g ∈ Diff → cj k g ∈ Diff := fun hk hg =>
    diff_trans (diff_trans (diff_symm hk) hg) hk
  intro g
  refine ⟨h1 hh, fun hg => ?_⟩
  have := h1 (diff_symm hh) hg
  change cj h.symm (cj h g) ∈ Diff at this
  rwa [cj_cj_symm] at this

lemma nm_trans {h k : I01 ≃ₜ I01} (hh : Nm h) (hk : Nm k) : Nm (h.trans k) := by
  intro g
  rw [hh g, hk]
  have : ((k.symm.trans ((h.symm.trans g).trans h)).trans k) =
      ((h.trans k).symm.trans g).trans (h.trans k) := by ext x; simp
  rw [this]

lemma cj_diff {h g : I01 ≃ₜ I01} (hh : Nm h) (hg : g ∈ Diff) : cj h g ∈ Diff := (hh g).1 hg

lemma cj_smono {h g : I01 ≃ₜ I01} (hh : StrictMono h) (hg : StrictMono g) : StrictMono (cj h g) :=
  hh.comp (hg.comp (symm_smono hh))

lemma hat_cj (h g : I01 ≃ₜ I01) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hat (cj h g) (hat h x) = hat h (hat g x) := by
  unfold cj; rw [hat_trans, hat_trans, hat_symm h hx]

lemma diff_deriv {g : I01 ≃ₜ I01} (hg : g ∈ Diff) (hm : StrictMono g) :
    ∃ g1 : ℝ → ℝ, ContDiffOn ℝ ∞ g1 (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (hat g) (g1 x) (Icc 0 1) x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < g1 x := by
  rw [diff_iff] at hg
  obtain ⟨h1, h2⟩ := smooth_deriv_inf zero_lt_one hg.1
  obtain ⟨-, h3⟩ := smooth_deriv_inf zero_lt_one hg.2
  refine ⟨_, h1, h2, fun x hx => ?_⟩
  refine lt_of_le_of_ne ((hat_mono hm).monotoneOn _).derivWithin_nonneg fun h0 => ?_
  have h4 := HasDerivWithinAt.comp x (h3 _ (hat_mem g x)) (h2 x hx) (fun y _ => hat_mem g y)
  rw [← h0, mul_zero] at h4
  have h5 : HasDerivWithinAt (hat g.symm ∘ hat g) 1 (Icc 0 1) x :=
    (hasDerivWithinAt_id x _).congr (fun y hy => hat_symm g hy) (hat_symm g hx)
  exact zero_ne_one ((uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ h4 h5)

lemma mk_diffeo {F F1 : ℝ → ℝ} (hF1 : ContDiffOn ℝ ∞ F1 (Icc 0 1))
    (hF : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F1 y) (Icc 0 1) y)
    (hpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < F1 y) (h0 : F 0 = 0) (h1 : F 1 = 1) :
    ∃ g ∈ Diff, StrictMono g ∧ ∀ x ∈ Icc (0 : ℝ) 1, hat g x = F x := by
  obtain ⟨G, -, hmono, hmaps, hGs, hGm, hGF, hFG, hGd⟩ := inv_smooth zero_lt_one hF1 hF hpos
  rw [h0, h1] at hmaps hGs hGm hFG hGd
  have hFs := smooth_inf zero_lt_one hF1 hF
  let g : I01 ≃ₜ I01 :=
    { toFun := fun x => ⟨F x, hmaps x.2⟩
      invFun := fun x => ⟨G x, hGm x.2⟩
      left_inv := fun x => Subtype.ext (hGF x x.2)
      right_inv := fun x => Subtype.ext (hFG x x.2)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hFs.continuousOn).subtype_mk _
      continuous_invFun :=
        (continuousOn_iff_continuous_domRestrict.1 hGs.continuousOn).subtype_mk _ }
  have e1 : ∀ x ∈ Icc (0 : ℝ) 1, hat g x = F x := by
    intro x hx; unfold hat; rw [projIcc_of_mem _ hx]; rfl
  have e2 : ∀ x ∈ Icc (0 : ℝ) 1, hat g.symm x = G x := by
    intro x hx; unfold hat; rw [projIcc_of_mem _ hx]; rfl
  exact ⟨g, (diff_iff g).2 ⟨hFs.congr e1, hGs.congr e2⟩, fun x y h => hmono x.2 y.2 h, e1⟩

end Tk
namespace Tk
open OMA.S_mo_459996

structure Lin (f : ℝ → ℝ) (a b x0 l : ℝ) (m m1 : ℝ → ℝ) : Prop where
  hab : a < b
  hx : x0 ∈ Icc a b
  hl0 : 0 < l
  hl1 : l < 1
  sm : ContDiffOn ℝ ∞ m1 (Icc a b)
  hd : ∀ y ∈ Icc a b, HasDerivWithinAt m (m1 y) (Icc a b) y
  pos : ∀ y ∈ Icc a b, 0 < m1 y
  m0 : m x0 = 0
  m10 : m1 x0 = 1
  eq : ∀ y ∈ Icc a b, m (f y) = l * m y
  maps : MapsTo f (Icc a b) (Icc a b)
  itt : ∀ y ∈ Icc a b, Tendsto (fun n => f^[n] y) atTop (𝓝 x0)

lemma Lin.iter_mem {f : ℝ → ℝ} {a b x0 l : ℝ} {m m1 : ℝ → ℝ} (L : Lin f a b x0 l m m1)
    {y : ℝ} (hy : y ∈ Icc a b) (n : ℕ) : f^[n] y ∈ Icc a b := L.maps.iterate n hy

lemma Lin.iter_eq {f : ℝ → ℝ} {a b x0 l : ℝ} {m m1 : ℝ → ℝ} (L : Lin f a b x0 l m m1)
    {R : ℝ → ℝ} {c : ℝ} (hR : ∀ y ∈ Icc a b, R (f y) = c * R y)
    {y : ℝ} (hy : y ∈ Icc a b) (n : ℕ) : R (f^[n] y) = c ^ n * R y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hR _ (L.iter_mem hy n), ih]; ring

lemma Lin.rig {f : ℝ → ℝ} {a b x0 l : ℝ} {m m1 : ℝ → ℝ} (L : Lin f a b x0 l m m1)
    {R : ℝ → ℝ} (hR : ∀ y ∈ Icc a b, R (f y) = l * R y) (h0 : R x0 = 0)
    (hd : HasDerivWithinAt R 0 (Icc a b) x0) : ∀ y ∈ Icc a b, R y = 0 := by
  intro z hz
  have hsm := (inv_smooth L.hab L.sm L.hd L.pos).choose_spec.2.1
  by_cases hzx : z = x0
  · rw [hzx, h0]
  have hmz : m z ≠ 0 := by
    rw [← L.m0]; exact fun h => hzx (hsm.injOn hz L.hx h)
  have hw : Tendsto (fun n => f^[n] z) atTop (𝓝[Icc a b] x0) :=
    tendsto_nhdsWithin_iff.2 ⟨L.itt z hz, Eventually.of_forall (L.iter_mem hz)⟩
  have h1 : (fun w => R w) =o[𝓝[Icc a b] x0] fun w => w - x0 := by
    have := hasDerivWithinAt_iff_isLittleO.1 hd
    simpa [h0] using this
  have h2 : (fun w => w - x0) =O[𝓝[Icc a b] x0] fun w => m w := by
    have := ((L.hd x0 L.hx).isTheta_sub (by rw [L.m10]; exact one_ne_zero)).2
    simpa [L.m0, Function.comp_def] using this
  have h3 := ((h1.trans_isBigO h2).comp_tendsto hw).tendsto_div_nhds_zero
  have h4 : ∀ n, ((fun w => R w) ∘ fun n => f^[n] z) n / ((fun w => m w) ∘ fun n => f^[n] z) n
      = R z / m z := by
    intro n
    have := (pow_pos L.hl0 n).ne'
    simp only [Function.comp]
    rw [L.iter_eq hR hz n, L.iter_eq L.eq hz n]
    field_simp
  simp only [h4] at h3
  have h5 := tendsto_nhds_unique tendsto_const_nhds h3
  exact (div_eq_zero_iff.1 h5).resolve_right hmz

lemma loc {g : I01 ≃ₜ I01} (hg : g ∈ Diff) (hm : StrictMono g) {x0 l : ℝ}
    (hx0 : x0 ∈ Icc (0 : ℝ) 1) (hfix : hat g x0 = x0)
    (hl : HasDerivWithinAt (hat g) l (Icc 0 1) x0) (hl1 : l < 1) :
    ∃ δ > 0, ∀ a b : ℝ, a < b → x0 ∈ Icc a b → Icc a b ⊆ Icc 0 1 → x0 - δ < a → b < x0 + δ →
      ∃ m m1, Lin (hat g) a b x0 l m m1 := by
  obtain ⟨g1, hs, hd, hpos⟩ := diff_deriv hg hm
  have e : g1 x0 = l := (uniqueDiffOn_Icc zero_lt_one x0 hx0).eq_deriv _ (hd x0 hx0) hl
  have hcont := hs.continuousOn x0 hx0
  have hlt : g1 x0 < (1 + l) / 2 := by rw [e]; linarith
  have hev : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x0, g1 y < (1 + l) / 2 := hcont.eventually_lt_const hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ, hδ, fun a b hab hx hsub ha hb => ?_⟩
  have hle : ∀ y ∈ Icc a b, g1 y ≤ (1 + l) / 2 := by
    intro y hy
    refine le_of_lt (hball ⟨?_, hsub hy⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hd' : ∀ y ∈ Icc a b, HasDerivWithinAt (hat g) (g1 y) (Icc a b) y :=
    fun y hy => (hd y (hsub hy)).mono hsub
  have hpos' : ∀ y ∈ Icc a b, 0 < g1 y := fun y hy => hpos y (hsub hy)
  have hθ : (1 + l) / 2 < 1 := by linarith
  obtain ⟨m, m1, h1, h2, h3, h4, h5, h6⟩ :=
    sternberg hab hx hθ hd' (hs.mono hsub) hpos' hle hfix
  obtain ⟨c1, c2, -⟩ := contr_maps hx hθ hd' hpos' hle hfix
  have hl0 : 0 < l := e ▸ hpos x0 hx0
  refine ⟨m, m1, hab, hx, hl0, hl1, h1, h2, h3, h4, h5, by rwa [e] at h6, c2, ?_⟩
  intro y hy
  have hb : ∀ n : ℕ, |(hat g)^[n] y - x0| ≤ ((1 + l) / 2) ^ n * |y - x0| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc _ ≤ (1 + l) / 2 * |(hat g)^[n] y - x0| := c1 _ (c2.iterate n hy)
        _ ≤ (1 + l) / 2 * (((1 + l) / 2) ^ n * |y - x0|) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hθ).mul_const |y - x0|
  simpa using this

lemma diff_at {g : I01 ≃ₜ I01} (hg : g ∈ Diff) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (hat g) x := by
  have h := ((diff_iff g).1 hg).1 x (Ioo_subset_Icc_self hx)
  exact (h.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)

lemma mover {x0 x1 : ℝ} (h0 : x0 ∈ Ioo (0 : ℝ) 1) (h1 : x1 ∈ Ioo (0 : ℝ) 1) :
    ∃ g ∈ Diff, StrictMono g ∧ hat g x0 = x1 := by
  obtain ⟨a0, b0⟩ := h0
  obtain ⟨a1, b1⟩ := h1
  have c0 : 0 < 1 - x0 := by linarith
  have c1 : 0 < 1 - x1 := by linarith
  set t := x1 * (1 - x0) / (x0 * (1 - x1)) with ht
  have ht0 : 0 < t := by positivity
  have hden : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 - y + t * y := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h]; norm_num
    · have := mul_pos ht0 h; linarith [hy.2]
  have hder : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y => t * y / (1 - y + t * y))
      (t / (1 - y + t * y) ^ 2) (Icc 0 1) y := by
    intro y hy
    have h2 := (hden y hy).ne'
    have h := (((hasDerivAt_id y).const_mul t).div
      (((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_id y).const_mul t)) h2).hasDerivWithinAt
      (s := Icc 0 1)
    refine h.congr_deriv ?_
    simp only [id, Pi.add_apply]
    congr 1
    ring
  have hsm : ContDiffOn ℝ ∞ (fun y => t / (1 - y + t * y) ^ 2) (Icc (0 : ℝ) 1) :=
    contDiffOn_const.div (by fun_prop) fun y hy => (pow_pos (hden y hy) 2).ne'
  obtain ⟨g, hg, hm, hF⟩ := mk_diffeo hsm hder
    (fun y hy => div_pos ht0 (pow_pos (hden y hy) 2)) (by simp) (by simp [ht0.ne'])
  refine ⟨g, hg, hm, ?_⟩
  rw [hF x0 ⟨a0.le, b0.le⟩]
  have := (hden x0 ⟨a0.le, b0.le⟩).ne'
  rw [div_eq_iff this, ht]
  field_simp
  ring

lemma h_diff {h : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (hat h) x := by
  have hd := MeasureTheory.Measure.dense_of_ae (hat_mono hm).ae_differentiableAt
  obtain ⟨x0, hx0, hdx⟩ := hd.inter_open_nonempty (Ioo 0 1) isOpen_Ioo (nonempty_Ioo.2 zero_lt_one)
  obtain ⟨g, hg, hgm, hgx⟩ := mover hx hx0
  have hK := cj_diff hh hg
  have e : (fun z => hat (cj h g).symm (hat h (hat g z))) =ᶠ[𝓝 x] hat h := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
    rw [← hat_cj h g hz, hat_symm _ (hat_mem _ _)]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e.symm
  have h1 := diff_at hg hx
  have h2 : DifferentiableAt ℝ (hat h) (hat g x) := by rw [hgx]; exact hdx
  have h3 : DifferentiableAt ℝ (hat (cj h g).symm) (hat h (hat g x)) :=
    diff_at (diff_symm hK) (hat_mem_Ioo hm (hat_mem_Ioo hgm hx))
  exact DifferentiableAt.comp (g := hat (cj h g).symm) x h3
    (DifferentiableAt.comp (g := hat h) x h2 h1)

lemma h_deriv {h : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ c, 0 < c ∧ HasDerivAt (hat h) c x := by
  have h1 := (h_diff hh hm hx).hasDerivAt
  refine ⟨_, lt_of_le_of_ne (hat_mono hm).deriv_nonneg fun h0 => ?_, h1⟩
  have h2 := (h_diff (nm_symm hh) (symm_smono hm) (hat_mem_Ioo hm hx)).hasDerivAt
  have h3 := h2.comp x h1
  rw [← h0, mul_zero] at h3
  have h5 : HasDerivAt (hat h.symm ∘ hat h) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq (by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
      exact hat_symm h hz)
  exact zero_ne_one (h3.unique h5)

lemma contractor {x0 : ℝ} (h0 : x0 ∈ Ioo (0 : ℝ) 1) :
    ∃ g ∈ Diff, StrictMono g ∧ hat g x0 = x0 ∧ ∃ l, l < 1 ∧
      HasDerivWithinAt (hat g) l (Icc 0 1) x0 := by
  obtain ⟨a0, b0⟩ := h0
  have hI : x0 ∈ Icc (0 : ℝ) 1 := ⟨a0.le, b0.le⟩
  have hder : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y => y - y * (1 - y) * (y - x0) / 4)
      (1 - ((1 - 2 * y) * (y - x0) + y * (1 - y)) / 4) (Icc 0 1) y := by
    intro y hy
    have h := ((hasDerivAt_id y).sub (((((hasDerivAt_id y).mul ((hasDerivAt_id y).const_sub 1))).mul
      ((hasDerivAt_id y).sub_const x0)).div_const 4)).hasDerivWithinAt (s := Icc 0 1)
    refine h.congr_deriv ?_
    simp only [id, Pi.mul_apply]
    ring
  have hpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 - ((1 - 2 * y) * (y - x0) + y * (1 - y)) / 4 := by
    intro y hy
    nlinarith [hy.1, hy.2, mul_nonneg hy.1 (sub_nonneg.2 hy.2), mul_nonneg hy.1 a0.le,
      mul_nonneg hy.1 (sub_nonneg.2 b0.le), sq_nonneg (y - 1/2)]
  obtain ⟨g, hg, hm, hF⟩ := mk_diffeo (by fun_prop) hder hpos (by simp) (by simp)
  refine ⟨g, hg, hm, ?_, _, ?_, (hder x0 hI).congr hF (hF x0 hI)⟩
  · rw [hF x0 hI]; ring
  · have := mul_pos a0 (sub_pos.2 b0)
    nlinarith

lemma interior_smooth {h : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) {x0 : ℝ}
    (hx : x0 ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ (hat h) x0 := by
  obtain ⟨g, hg, hgm, hgx, l, hl1, hgd⟩ := contractor hx
  obtain ⟨c, hc, hcd⟩ := h_deriv hh hm hx
  have hxI := Ioo_subset_Icc_self hx
  set y0 := hat h x0 with hy0
  have hy : y0 ∈ Ioo (0 : ℝ) 1 := hat_mem_Ioo hm hx
  have hG := cj_diff hh hg
  have hGm := cj_smono hm hgm
  have hGy : hat (cj h g) y0 = y0 := by rw [hy0, hat_cj h g hxI, hgx]
  have hGd : HasDerivWithinAt (hat (cj h g)) l (Icc 0 1) y0 := by
    have h1 := (diff_at hG hy).hasDerivAt
    have h2 := h1.comp x0 hcd
    have hgd' := hgd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have h3 : HasDerivAt (hat h ∘ hat g) (c * l) x0 := by
      refine HasDerivAt.comp x0 ?_ hgd'
      rw [hgx]; exact hcd
    have h4 : HasDerivAt (hat (cj h g) ∘ hat h) (c * l) x0 :=
      h3.congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
        exact hat_cj h g hz)
    have h5 := h2.unique h4
    have h6 : deriv (hat (cj h g)) y0 = l := by
      have : c * (deriv (hat (cj h g)) y0 - l) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hc.ne'
      linarith
    rw [h6] at h1
    exact h1.hasDerivWithinAt
  obtain ⟨δ', hδ', hL'⟩ := loc hG hGm (Ioo_subset_Icc_self hy) hGy hGd hl1
  obtain ⟨δ, hδ, hL⟩ := loc hg hgm hxI hgx hgd hl1
  obtain ⟨r', hr'0, hr'⟩ : ∃ r' > 0, r' < δ' ∧ r' < y0 ∧ r' < 1 - y0 := by
    refine ⟨min δ' (min y0 (1 - y0)) / 2, ?_, ?_⟩
    · have := lt_min hδ' (lt_min hy.1 (sub_pos.2 hy.2)); linarith
    · have h1 := lt_min hδ' (lt_min hy.1 (sub_pos.2 hy.2))
      have h2 := min_le_left δ' (min y0 (1 - y0))
      have h3 := min_le_right δ' (min y0 (1 - y0))
      have h4 := min_le_left y0 (1 - y0)
      have h5 := min_le_right y0 (1 - y0)
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨M, M1, LM⟩ := hL' (y0 - r') (y0 + r') (by linarith) ⟨by linarith, by linarith⟩
    (Icc_subset_Icc (by linarith) (by linarith)) (by linarith) (by linarith)
  have hnb : hat h ⁻¹' Icc (y0 - r') (y0 + r') ∈ 𝓝 x0 :=
    (hat_cont h).continuousAt.preimage_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨r1, hr1, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnb
  rw [Real.closedBall_eq_Icc] at hball
  obtain ⟨r, hr0, hr⟩ : ∃ r > 0, r < δ ∧ r < x0 ∧ r < 1 - x0 ∧ r ≤ r1 := by
    have h1 := lt_min (lt_min hδ hr1) (lt_min hx.1 (sub_pos.2 hx.2))
    refine ⟨min (min δ r1) (min x0 (1 - x0)) / 2, by linarith, ?_⟩
    have h2 := min_le_left (min δ r1) (min x0 (1 - x0))
    have h3 := min_le_right (min δ r1) (min x0 (1 - x0))
    have h4 := min_le_left x0 (1 - x0)
    have h5 := min_le_right x0 (1 - x0)
    have h6 := min_le_left δ r1
    have h7 := min_le_right δ r1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hsub : Icc (x0 - r) (x0 + r) ⊆ Icc 0 1 := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨m, m1, Lm⟩ := hL (x0 - r) (x0 + r) (by linarith) ⟨by linarith, by linarith⟩
    hsub (by linarith) (by linarith)
  have hmap : MapsTo (hat h) (Icc (x0 - r) (x0 + r)) (Icc (y0 - r') (y0 + r')) := fun z hz =>
    hball ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have key := Lm.rig (R := fun z => M (hat h z) - c * m z) ?_ ?_ ?_
  · obtain ⟨Mi, -, -, hMm, hMis, -, hMi, -, -⟩ := inv_smooth LM.hab LM.sm LM.hd LM.pos
    have hms := smooth_inf Lm.hab Lm.sm Lm.hd
    have e1 : ∀ z ∈ Icc (x0 - r) (x0 + r), c * m z = M (hat h z) := by
      intro z hz; have := key z hz; linarith
    have e2 : ContDiffOn ℝ ∞ (hat h) (Icc (x0 - r) (x0 + r)) := by
      refine (hMis.comp (contDiffOn_const.mul hms) ?_).congr (f := fun z => Mi (c * m z)) ?_
      · intro z hz; change c * m z ∈ _; rw [e1 z hz]; exact hMm (hmap hz)
      · intro z hz; rw [e1 z hz, hMi _ (hmap hz)]
    exact e2.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  · intro z hz
    rw [Lm.eq z hz, ← hat_cj h g (hsub hz), LM.eq _ (hmap hz)]; ring
  · rw [Lm.m0, ← hy0, LM.m0]; ring
  · have h1 := HasDerivWithinAt.comp x0 (LM.hd y0 LM.hx) hcd.hasDerivWithinAt hmap
    have h2 := h1.sub ((Lm.hd x0 Lm.hx).const_mul c)
    refine h2.congr_deriv ?_
    rw [LM.m10, Lm.m10]; ring

end Tk
namespace Tk
open OMA.S_mo_459996

lemma nhds_aux {e : ℝ} (he : 0 < e) : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 e] 0 := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT he]
  exact nhdsWithin_mono _ Ioo_subset_Icc_self

lemma Lin.slope {f : ℝ → ℝ} {e l : ℝ} {m m1 : ℝ → ℝ} (L : Lin f 0 e 0 l m m1) :
    Tendsto (fun w => m w / w) (𝓝[>] 0) (𝓝 1) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (L.hd 0 L.hx)
  rw [L.m10] at h
  have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 e \ {0}] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT L.hab]
    exact nhdsWithin_mono _ fun x hx => ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩
  refine (h.mono_left h2).congr fun w => ?_
  rw [slope_def_field, L.m0]; simp

lemma Lin.quad {f : ℝ → ℝ} {e l : ℝ} {m m1 : ℝ → ℝ} (L : Lin f 0 e 0 l m m1) {k : ℝ → ℝ}
    (hk : Continuous k) (hk1 : ∀ w ∈ Icc (0 : ℝ) 1, k w = w + w ^ 2 * (1 - w) / 4) :
    Tendsto (fun w => (m (k w) - m w) / w ^ 2) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have hk0 : k 0 = 0 := by rw [hk1 0 (by simp)]; simp
  have hkt : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have := hk.tendsto 0; rw [hk0] at this; exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ x, w < x ∧ x < k w ∧ k w < e ∧ 0 < w ∧
      (m (k w) - m w) / w ^ 2 = m1 x * ((1 - w) / 4) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), hkt.eventually_lt_const L.hab] with w hw hkw
    have hkeq := hk1 w (Ioo_subset_Icc_self hw)
    have hd : 0 < k w - w := by
      rw [hkeq]; have := mul_pos (pow_pos hw.1 2) (sub_pos.2 hw.2); linarith
    have hsub : Icc w (k w) ⊆ Icc 0 e := Icc_subset_Icc hw.1.le hkw.le
    obtain ⟨x, hx, hxe⟩ := exists_hasDerivAt_eq_slope m m1 (sub_pos.1 hd)
      (fun y hy => ((L.hd y (hsub hy)).continuousWithinAt).mono hsub)
      (fun y hy => (L.hd y (hsub (Ioo_subset_Icc_self hy))).hasDerivAt
        (Icc_mem_nhds (hw.1.trans hy.1) (hy.2.trans hkw)))
    refine ⟨x, hx.1, hx.2, hkw, hw.1, ?_⟩
    rw [hxe]
    have e1 : k w - w = w ^ 2 * (1 - w) / 4 := by rw [hkeq]; ring
    have e2 : (1 - w) ≠ 0 := (sub_pos.2 hw.2).ne'
    have e3 := hw.1.ne'
    rw [e1]
    field_simp
  obtain ⟨x, hx⟩ := Filter.skolem.1 hev
  have hxt : Tendsto x (𝓝[>] 0) (𝓝[Icc 0 e] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hid hkt
        (hx.mono fun w hw => hw.1.le) (hx.mono fun w hw => hw.2.1.le)
    · exact hx.mono fun w hw => ⟨by linarith [hw.1, hw.2.2.2.1], by linarith [hw.2.1, hw.2.2.1]⟩
  have h1 : Tendsto (fun w => m1 (x w)) (𝓝[>] 0) (𝓝 1) := by
    have := L.sm.continuousOn 0 L.hx
    rw [ContinuousWithinAt, L.m10] at this
    exact this.comp hxt
  have h2 : Tendsto (fun w : ℝ => (1 - w) / 4) (𝓝[>] 0) (𝓝 ((1 - 0) / 4)) :=
    (hid.const_sub 1).div_const 4
  have h3 := h1.mul h2
  rw [sub_zero, one_mul] at h3
  exact h3.congr' (hx.mono fun w hw => hw.2.2.2.2.symm)

lemma taylor2 {e : ℝ} (he : 0 < e) {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Icc 0 e)) (h0 : F 0 = 0) :
    ∃ β1 β2 : ℝ, Tendsto (fun y => (F y - β1 * y) / y ^ 2) (𝓝[>] 0) (𝓝 β2) := by
  have h := taylor_tendsto (n := 2) (convex_Icc 0 e) (left_mem_Icc.2 he.le)
    ((contDiffOn_infty.1 hF) 2)
  refine ⟨iteratedDerivWithin 1 F (Icc 0 e) 0, iteratedDerivWithin 2 F (Icc 0 e) 0 / 2, ?_⟩
  have h1 := (h.mono_left (nhds_aux he)).add_const (iteratedDerivWithin 2 F (Icc 0 e) 0 / 2)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ 0 := ne_of_gt hy
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h0]
  simp only [smul_eq_mul, sub_zero, zero_add, Nat.factorial, Nat.cast_zero, Nat.cast_one,
    Nat.reduceAdd]
  field_simp
  norm_num
  ring

lemma seq_core {ν μ t H1 Y β1 β2 Q : ℝ} {H Δ : ℝ → ℝ} {q y : ℕ → ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hμ0 : 0 < μ) (hH : HasDerivAt H H1 t) (hH1 : 0 < H1) (hQ : 0 < Q)
    (hq : Tendsto q atTop (𝓝 Q)) (hy0 : ∀ n, 0 < y n) (hy : Tendsto y atTop (𝓝 0))
    (hyY : Tendsto (fun n => y n / μ ^ n) atTop (𝓝 Y)) (hY : 0 < Y)
    (hΔ : ∀ᶠ n in atTop, Δ (y n) = μ ^ n * (H (t + ν ^ n * q n) - H t))
    (hT : Tendsto (fun y => (Δ y - β1 * y) / y ^ 2) (𝓝[>] 0) (𝓝 β2)) :
    ν ≤ μ ∧ (ν = μ → H1 * Q = β2 * Y ^ 2) := by
  have hνn : Tendsto (fun n => ν ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hν0.le hν1
  let a : ℕ → ℝ := fun n => q n * dslope H t (t + ν ^ n * q n)
  have ha : Tendsto a atTop (𝓝 (Q * H1)) := by
    refine hq.mul ?_
    have h1 : ContinuousAt (dslope H t) t := continuousAt_dslope_same.2 hH.differentiableAt
    have h2 : Tendsto (dslope H t) (𝓝 t) (𝓝 H1) := by
      have := h1.tendsto; rwa [dslope_same, hH.deriv] at this
    refine h2.comp ?_
    have := (hνn.mul hq).const_add t
    simpa using this
  have hΔ' : ∀ᶠ n in atTop, Δ (y n) = μ ^ n * ν ^ n * a n := by
    filter_upwards [hΔ] with n hn
    have := sub_smul_dslope H t (t + ν ^ n * q n)
    rw [hn, ← this]; simp only [a, smul_eq_mul]; ring
  have hr : Tendsto (fun n => (Δ (y n) - β1 * y n) / y n ^ 2) atTop (𝓝 β2) :=
    hT.comp (tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall hy0⟩)
  have hb : β1 = 0 := by
    have h1 : Tendsto (fun n => ν ^ n * a n) atTop (𝓝 (0 * (Q * H1))) := hνn.mul ha
    have h2 := ((hr.mul hy).mul hyY).add (hyY.const_mul β1)
    have h3 : (fun n => ν ^ n * a n) =ᶠ[atTop]
        fun n => (Δ (y n) - β1 * y n) / y n ^ 2 * y n * (y n / μ ^ n) + β1 * (y n / μ ^ n) := by
      filter_upwards [hΔ'] with n hn
      have e1 := (hy0 n).ne'
      have e2 := (pow_pos hμ0 n).ne'
      rw [hn]; field_simp; ring
    have h4 := tendsto_nhds_unique (h1.congr' h3) h2
    have h5 : β1 * Y = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right hY.ne'
  subst hb
  have h6 : Tendsto (fun n => (ν / μ) ^ n * a n) atTop (𝓝 (β2 * Y ^ 2)) := by
    refine (hr.mul (hyY.pow 2)).congr' ?_
    filter_upwards [hΔ'] with n hn
    have e1 := (hy0 n).ne'
    have e2 := (pow_pos hμ0 n).ne'
    rw [hn, zero_mul, sub_zero, div_pow ν μ n]; field_simp
  constructor
  · by_contra hlt
    push Not at hlt
    have h7 : Tendsto (fun n => (ν / μ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hμ0).2 hlt)
    exact not_tendsto_nhds_of_tendsto_atTop (h7.atTop_mul_pos (mul_pos hQ hH1) ha) _ h6
  · intro h
    have h8 : ν / μ = 1 := by rw [h]; exact div_self hμ0.ne'
    simp only [h8, one_pow, one_mul] at h6
    rw [mul_comm]; exact tendsto_nhds_unique ha h6

lemma pusher : ∃ k ∈ Diff, StrictMono k ∧
    ∀ w ∈ Icc (0 : ℝ) 1, hat k w = w + w ^ 2 * (1 - w) / 4 := by
  have hder : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y => y + y ^ 2 * (1 - y) / 4)
      (1 + (2 * y - 3 * y ^ 2) / 4) (Icc 0 1) y := by
    intro y hy
    have h := ((hasDerivAt_id y).add ((((hasDerivAt_id y).pow 2).mul
      ((hasDerivAt_id y).const_sub 1)).div_const 4)).hasDerivWithinAt (s := Icc 0 1)
    refine h.congr_deriv ?_
    simp only [id, Pi.pow_apply]
    push_cast
    ring
  exact mk_diffeo (by fun_prop) hder (fun y hy => by nlinarith [hy.1, hy.2]) (by simp) (by simp)

/-- if a continuous function is zero at zero, it maps a small interval to a given one -/
lemma small {F : ℝ → ℝ} (hF : Continuous F) (h0 : F 0 = 0) (hpos : ∀ x, 0 ≤ F x) {e d : ℝ}
    (he : 0 < e) (hd : 0 < d) : ∃ r, 0 < r ∧ r < d ∧ MapsTo F (Icc 0 r) (Icc 0 e) := by
  have h1 : F ⁻¹' Iio e ∈ 𝓝 0 := hF.continuousAt.preimage_mem_nhds (by
    rw [h0]; exact Iio_mem_nhds he)
  obtain ⟨r1, hr1, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc] at hball
  refine ⟨min r1 (d / 2), lt_min hr1 (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro x hx
  exact ⟨hpos x, le_of_lt (hball ⟨by linarith [hx.1], by linarith [hx.2.trans (min_le_left _ _)]⟩)⟩

end Tk
namespace Tk
open OMA.S_mo_459996

lemma endpt {h g : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) (hg : g ∈ Diff)
    (hgm : StrictMono g) {ν μ : ℝ} (hν : HasDerivWithinAt (hat g) ν (Icc 0 1) 0) (hν1 : ν < 1)
    (hμ : HasDerivWithinAt (hat (cj h g)) μ (Icc 0 1) 0) (hμ1 : μ < 1) :
    ν ≤ μ ∧ (ν = μ → ∃ ε, 0 < ε ∧ ε < 1 ∧ ContDiffOn ℝ ∞ (hat h) (Icc 0 ε)) := by
  have hG := cj_diff hh hg
  have hGm := cj_smono hm hgm
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨δ', hδ', hL'⟩ := loc hG hGm h0I (hat_zero hGm) hμ hμ1
  obtain ⟨δ, hδ, hL⟩ := loc hg hgm h0I (hat_zero hgm) hν hν1
  obtain ⟨e', he'0, he'δ, he'1⟩ : ∃ e' > 0, e' < δ' ∧ e' < 1 :=
    ⟨min δ' 1 / 2, by have := lt_min hδ' one_pos; linarith,
      by have := lt_min hδ' one_pos; linarith [min_le_left δ' 1],
      by have := lt_min hδ' one_pos; linarith [min_le_right δ' 1]⟩
  have hsub' : Icc 0 e' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl he'1.le
  obtain ⟨M, M1, LM⟩ := hL' 0 e' he'0 (left_mem_Icc.2 he'0.le) hsub' (by linarith) (by linarith)
  obtain ⟨e, he0, hed, hmap⟩ := small (hat_cont h) (hat_zero hm) (fun x => (hat_mem h x).1) he'0
    (lt_min hδ one_pos)
  have heδ : e < δ := hed.trans_le (min_le_left _ _)
  have he1 : e < 1 := hed.trans_le (min_le_right _ _)
  have hsub : Icc 0 e ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl he1.le
  obtain ⟨m, m1, Lm⟩ := hL 0 e he0 (left_mem_Icc.2 he0.le) hsub (by linarith) (by linarith)
  obtain ⟨k, hk, hkm, hkeq⟩ := pusher
  have hK := cj_diff hh hk
  have hKm := cj_smono hm hkm
  obtain ⟨e2, he20, he2, hmapK⟩ := small (hat_cont (cj h k)) (hat_zero hKm)
    (fun x => (hat_mem _ x).1) he'0 he'0
  have hMs := smooth_inf LM.hab LM.sm LM.hd
  have hms := smooth_inf Lm.hab Lm.sm Lm.hd
  have hsub2 : Icc 0 e2 ⊆ Icc 0 e' := Icc_subset_Icc le_rfl he2.le
  obtain ⟨β1, β2, hT⟩ := taylor2 he20 (F := fun y => M (hat (cj h k) y) - M y)
    ((hMs.comp ((((diff_iff _).1 hK).1).mono (hsub2.trans hsub')) hmapK).sub (hMs.mono hsub2))
    (by simp only [hat_zero hKm, sub_self])
  obtain ⟨mi, hD, hmm, hmmap, -, himap, him, hmi, hid⟩ := inv_smooth Lm.hab Lm.sm Lm.hd Lm.pos
  obtain ⟨Mi, hD', hMm, hMmap, hMis, -, hiM, -, -⟩ := inv_smooth LM.hab LM.sm LM.hd LM.pos
  rw [Lm.m0] at hD hmmap himap hmi hid
  rw [LM.m0] at hD' hMmap hMis
  set D := m e with hDdef
  set H : ℝ → ℝ := fun t => M (hat h (mi t)) with hHdef
  have hconj : ∀ y ∈ Icc 0 e, (fun z => M (hat h z)) (hat g y) = μ * (fun z => M (hat h z)) y := by
    intro y hy
    simp only
    rw [← hat_cj h g (hsub hy), LM.eq _ (hmap hy)]
  have h0e : (0 : ℝ) ∈ Icc 0 e := left_mem_Icc.2 he0.le
  have h0e' : (0 : ℝ) ∈ Icc 0 e' := left_mem_Icc.2 he'0.le
  have claim1 : ∀ t ∈ Ioo 0 D, ∃ H1, 0 < H1 ∧ HasDerivAt H H1 t ∧ 0 < H t ∧ ν ≤ μ ∧
      (ν = μ → H1 * (t ^ 2 / 4) = β2 * H t ^ 2) := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hz := himap htI
    have hmz : m (mi t) = t := hmi t htI
    have hz0 : 0 < mi t := lt_of_le_of_ne hz.1 fun h => by
      rw [← h, Lm.m0] at hmz; exact ht.1.ne hmz
    have hze : mi t < e := lt_of_le_of_ne hz.2 fun h => by
      rw [h] at hmz; exact ht.2.ne' hmz
    have hz1 : mi t ∈ Ioo (0 : ℝ) 1 := ⟨hz0, hze.trans he1⟩
    have hhz := hmap hz
    have hhz0 : 0 < hat h (mi t) := (hat_mem_Ioo hm hz1).1
    have hhze : hat h (mi t) < e' := by
      have := hat_smono hm (hsub hz) (hsub (right_mem_Icc.2 he0.le)) hze
      exact this.trans_le (hmap (right_mem_Icc.2 he0.le)).2
    obtain ⟨c, hc, hcd⟩ := h_deriv hh hm hz1
    have hHt : 0 < H t := by
      have := hMm h0e' hhz hhz0
      rwa [LM.m0] at this
    have hd1 : HasDerivAt H (M1 (hat h (mi t)) * (c * (1 / m1 (mi t)))) t := by
      have a1 := (hid t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have a2 := (LM.hd _ hhz).hasDerivAt (Icc_mem_nhds hhz0 hhze)
      exact HasDerivAt.comp t a2 (HasDerivAt.comp t hcd a1)
    have hH1 : 0 < M1 (hat h (mi t)) * (c * (1 / m1 (mi t))) :=
      mul_pos (LM.pos _ hhz) (mul_pos hc (one_div_pos.2 (Lm.pos _ hz)))
    refine ⟨_, hH1, hd1, hHt, ?_⟩
    -- the sequences
    let z : ℕ → ℝ := fun n => (hat g)^[n] (mi t)
    have hzI : ∀ n, z n ∈ Icc 0 e := fun n => Lm.iter_mem hz n
    have hzm : ∀ n, m (z n) = ν ^ n * t := fun n => by
      have := Lm.iter_eq Lm.eq hz n; rwa [hmz] at this
    have hνp : ∀ n, 0 < ν ^ n := fun n => pow_pos Lm.hl0 n
    have hμp : ∀ n, 0 < μ ^ n := fun n => pow_pos LM.hl0 n
    have hz0' : ∀ n, 0 < z n := fun n => lt_of_le_of_ne (hzI n).1 fun h => by
      have h1 := hzm n
      rw [← h, Lm.m0] at h1
      exact (mul_pos (hνp n) ht.1).ne h1
    have hzt : Tendsto z atTop (𝓝 0) := Lm.itt _ hz
    have hztw : Tendsto z atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hzt, Eventually.of_forall hz0'⟩
    have hyM : ∀ n, M (hat h (z n)) = μ ^ n * H t := fun n =>
      Lm.iter_eq (R := fun z => M (hat h z)) hconj hz n
    have hy0 : ∀ n, 0 < hat h (z n) := fun n =>
      (hat_mem_Ioo hm ⟨hz0' n, (hzI n).2.trans_lt he1⟩).1
    have hyt : Tendsto (fun n => hat h (z n)) atTop (𝓝 0) := by
      have := ((hat_cont h).tendsto 0).comp hzt
      rwa [hat_zero hm] at this
    have hyY : Tendsto (fun n => hat h (z n) / μ ^ n) atTop (𝓝 (H t)) := by
      have h1 := LM.slope.comp (tendsto_nhdsWithin_iff.2 ⟨hyt, Eventually.of_forall hy0⟩)
      have h2 := (tendsto_const_nhds (x := H t)).div h1 one_ne_zero
      rw [div_one] at h2
      refine h2.congr fun n => ?_
      have e1 := (hy0 n).ne'
      have e2 := (hμp n).ne'
      have e3 := hHt.ne'
      simp only [Pi.div_apply, Function.comp]
      rw [hyM n]; field_simp
    have hzν : Tendsto (fun n => z n / ν ^ n) atTop (𝓝 t) := by
      have h1 := Lm.slope.comp hztw
      have h2 := (tendsto_const_nhds (x := t)).div h1 one_ne_zero
      rw [div_one] at h2
      refine h2.congr fun n => ?_
      have e1 := (hz0' n).ne'
      have e2 := (hνp n).ne'
      have e3 := ht.1.ne'
      simp only [Pi.div_apply, Function.comp]
      rw [hzm n]; field_simp
    let q : ℕ → ℝ := fun n => (m (hat k (z n)) - m (z n)) / z n ^ 2 * (z n / ν ^ n) ^ 2
    have hq : Tendsto q atTop (𝓝 (t ^ 2 / 4)) := by
      have h1 := ((Lm.quad (hat_cont k) hkeq).comp hztw).mul (hzν.pow 2)
      have h2 : 1 / 4 * t ^ 2 = t ^ 2 / 4 := by ring
      rw [h2] at h1
      exact h1
    have htn : ∀ n, t + ν ^ n * q n = m (hat k (z n)) / ν ^ n := by
      intro n
      have e1 := (hz0' n).ne'
      have e2 := (hνp n).ne'
      simp only [q]
      rw [hzm n]; field_simp; ring
    have htt : Tendsto (fun n => t + ν ^ n * q n) atTop (𝓝 t) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one Lm.hl0.le hν1).mul hq).const_add t
      simpa using this
    have hkz : Tendsto (fun n => hat k (z n)) atTop (𝓝 0) := by
      have := ((hat_cont k).tendsto 0).comp hzt
      rwa [hat_zero hkm] at this
    refine seq_core Lm.hl0 hν1 LM.hl0 hd1 hH1 (by have := ht.1; positivity) hq hy0 hyt hyY hHt
      ?_ hT
    filter_upwards [htt.eventually (Icc_mem_nhds ht.1 ht.2), hkz.eventually_lt_const he0]
      with n hn hkn
    have hkI : hat k (z n) ∈ Icc 0 e := ⟨(hat_mem k _).1, hkn.le⟩
    have hw := himap hn
    have e1 : (hat g)^[n] (mi (t + ν ^ n * q n)) = hat k (z n) := by
      refine hmm.injOn (Lm.iter_mem hw n) hkI ?_
      rw [Lm.iter_eq Lm.eq hw n, hmi _ hn, htn]
      have := (hνp n).ne'
      field_simp
    have e2 := Lm.iter_eq (R := fun z => M (hat h z)) hconj hw n
    rw [e1] at e2
    rw [hat_cj h k (hsub (hzI n)), hyM n, e2]
    ring
  have hD2 : D / 2 ∈ Ioo 0 D := ⟨by linarith, by linarith⟩
  refine ⟨(claim1 _ hD2).choose_spec.2.2.2.1, fun heq => ?_⟩
  -- the ODE
  have hode : ∀ t ∈ Ioo 0 D, HasDerivAt (fun t => 1 / H t - 4 * β2 / t) 0 t := by
    intro t ht
    obtain ⟨H1, -, a2, a3, -, a5⟩ := claim1 t ht
    have h1 := ((hasDerivAt_const t (1 : ℝ)).div a2 a3.ne').sub
      ((hasDerivAt_const t (4 * β2)).div (hasDerivAt_id t) ht.1.ne')
    refine h1.congr_deriv ?_
    have h2 := a5 heq
    have h3 := ht.1.ne'
    have h4 := a3.ne'
    simp only [id]
    field_simp
    linear_combination (-4) * h2
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ Ioo 0 D, 1 / H t - 4 * β2 / t = C := by
    refine ⟨1 / H (D / 2) - 4 * β2 / (D / 2), fun t ht => ?_⟩
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hode y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hode y hy).deriv) ht hD2
  have hβ2 : 0 < β2 := by
    obtain ⟨H1, a1, -, a3, -, a5⟩ := claim1 _ hD2
    have h1 := a5 heq
    have h2 : 0 < β2 * H (D / 2) ^ 2 := by
      rw [← h1]; have := hD2.1; positivity
    exact pos_of_mul_pos_left h2 (by positivity)
  have hform : ∀ t ∈ Ico 0 D, 0 < 4 * β2 + C * t ∧ H t = t / (4 * β2 + C * t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      refine ⟨by linarith, ?_⟩
      have : mi 0 = 0 := by have := him 0 h0e; rwa [Lm.m0] at this
      simp only [hHdef]
      rw [this, hat_zero hm, LM.m0]; simp
    · obtain ⟨H1, -, -, a3, -, -⟩ := claim1 t ⟨h, ht.2⟩
      have h1 := hC t ⟨h, ht.2⟩
      have h2 : 4 * β2 + C * t = t / H t := by
        rw [← h1]
        have := h.ne'
        have := a3.ne'
        field_simp
        ring
      have h3 : 0 < t / H t := div_pos h a3
      refine ⟨by rw [h2]; exact h3, ?_⟩
      rw [h2]
      have := a3.ne'
      field_simp
  have hee : ∀ x ∈ Icc 0 (e / 2), x ∈ Icc 0 e ∧ m x ∈ Ico 0 D := by
    intro x hx
    have hxI : x ∈ Icc 0 e := ⟨hx.1, by linarith [hx.2]⟩
    exact ⟨hxI, (hmmap hxI).1, hmm hxI (right_mem_Icc.2 he0.le) (by linarith [hx.2])⟩
  have hval : ∀ x ∈ Icc 0 (e / 2), m x / (4 * β2 + C * m x) = M (hat h x) := by
    intro x hx
    obtain ⟨a1, a2⟩ := hee x hx
    rw [← (hform _ a2).2]
    simp only [hHdef]
    rw [him x a1]
  refine ⟨e / 2, by linarith, by linarith, ?_⟩
  have hmse : ContDiffOn ℝ ∞ m (Icc 0 (e / 2)) := hms.mono fun x hx => (hee x hx).1
  have hfs : ContDiffOn ℝ ∞ (fun x => m x / (4 * β2 + C * m x)) (Icc 0 (e / 2)) :=
    hmse.div (contDiffOn_const.add (contDiffOn_const.mul hmse))
      fun x hx => (hform _ (hee x hx).2).1.ne'
  refine (hMis.comp hfs ?_).congr (f := fun x => Mi (m x / (4 * β2 + C * m x))) ?_
  · intro x hx
    change m x / (4 * β2 + C * m x) ∈ _
    rw [hval x hx]; exact hMmap (hmap (hee x hx).1)
  · intro x hx
    rw [hval x hx, hiM _ (hmap (hee x hx).1)]

end Tk
namespace Tk
open OMA.S_mo_459996

lemma half : ∃ f ∈ Diff, StrictMono f ∧ (∀ x ∈ Icc (0 : ℝ) 1, hat f x ≤ x) ∧
    HasDerivWithinAt (hat f) (1 / 2) (Icc 0 1) 0 := by
  have hden : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 2 - y := fun y hy => by linarith [hy.2]
  have hder : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y => y / (2 - y))
      (2 / (2 - y) ^ 2) (Icc 0 1) y := by
    intro y hy
    have h := ((hasDerivAt_id y).div ((hasDerivAt_id y).const_sub 2)
      (hden y hy).ne').hasDerivWithinAt (s := Icc 0 1)
    refine h.congr_deriv ?_
    simp only [id]
    congr 1
    ring
  have hsm : ContDiffOn ℝ ∞ (fun y : ℝ => 2 / (2 - y) ^ 2) (Icc (0 : ℝ) 1) :=
    contDiffOn_const.div (by fun_prop) fun y hy => (pow_pos (hden y hy) 2).ne'
  obtain ⟨g, hg, hm, hF⟩ := mk_diffeo hsm hder
    (fun y hy => div_pos two_pos (pow_pos (hden y hy) 2)) (by simp) (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨g, hg, hm, fun x hx => ?_, ?_⟩
  · rw [hF x hx, div_le_iff₀ (hden x hx)]
    nlinarith [hx.1, hx.2]
  · exact ((hder 0 h0).congr hF (hF 0 h0)).congr_deriv (by norm_num)

lemma d0 {g : I01 ≃ₜ I01} (hg : g ∈ Diff) (hm : StrictMono g)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1, hat g x ≤ x) :
    ∃ l, l ≤ 1 ∧ HasDerivWithinAt (hat g) l (Icc 0 1) 0 := by
  obtain ⟨g1, -, hd, -⟩ := diff_deriv hg hm
  have h := hd 0 (by simp)
  refine ⟨_, ?_, h⟩
  have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one' ℝ)]
    exact nhdsWithin_mono _ fun x hx => ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 h).mono_left h2) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with w hw
  rw [slope_def_field, hat_zero hm, sub_zero, sub_zero, div_le_one hw.1]
  exact hle w (Ioo_subset_Icc_self hw)

lemma cj_le {h f : I01 ≃ₜ I01} (hm : StrictMono h) (hle : ∀ x ∈ Icc (0 : ℝ) 1, hat f x ≤ x) :
    ∀ x ∈ Icc (0 : ℝ) 1, hat (cj h f) x ≤ x := by
  intro x hx
  have h1 := hat_cj h f (hat_mem h.symm x)
  rw [hat_symm' h hx] at h1
  rw [h1]
  calc hat h (hat f (hat h.symm x)) ≤ hat h (hat h.symm x) := hat_mono hm (hle _ (hat_mem _ _))
    _ = x := hat_symm' h hx

lemma pair {h : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) :
    ∃ g ∈ Diff, StrictMono g ∧ ∃ ν μ, ν < 1 ∧ μ < 1 ∧ HasDerivWithinAt (hat g) ν (Icc 0 1) 0 ∧
      HasDerivWithinAt (hat (cj h g)) μ (Icc 0 1) 0 := by
  obtain ⟨f, hf, hfm, hfle, hfd⟩ := half
  have hms := symm_smono hm
  have hF := cj_diff hh hf
  have hFm := cj_smono hm hfm
  obtain ⟨l, hl, hld⟩ := d0 hF hFm (cj_le hm hfle)
  rcases lt_or_eq_of_le hl with h1 | h1
  · exact ⟨f, hf, hfm, _, _, by norm_num, h1, hfd, hld⟩
  have hg := cj_diff (nm_symm hh) hf
  have hgm := cj_smono hms hfm
  obtain ⟨l', hl', hld'⟩ := d0 hg hgm (cj_le hms hfle)
  have e1 : cj h (cj h.symm f) = f := cj_symm_cj h f
  rcases lt_or_eq_of_le hl' with h2 | h2
  · exact ⟨cj h.symm f, hg, hgm, _, 1 / 2, h2, by norm_num, hld', by rw [e1]; exact hfd⟩
  have hcomp : ∀ {a b : I01 ≃ₜ I01} {p q : ℝ}, StrictMono a →
      HasDerivWithinAt (hat a) p (Icc 0 1) 0 → HasDerivWithinAt (hat b) q (Icc 0 1) 0 →
      HasDerivWithinAt (hat (a.trans b)) (q * p) (Icc 0 1) 0 := by
    intro a b p q ha hp hq
    have h3 : HasDerivWithinAt (hat b ∘ hat a) (q * p) (Icc 0 1) 0 := by
      refine HasDerivWithinAt.comp 0 ?_ hp (fun x _ => hat_mem a x)
      rw [hat_zero ha]; exact hq
    exact h3.congr (fun x _ => hat_trans a b x) (hat_trans a b 0)
  refine ⟨f.trans (cj h.symm f), diff_trans hf hg, hgm.comp hfm, _, 1 / 2 * l, ?_, ?_,
    hcomp hfm hfd hld', ?_⟩
  · rw [h2]; norm_num
  · rw [h1]; norm_num
  · have e2 : cj h (f.trans (cj h.symm f)) = (cj h f).trans f := by
      ext x; simp [cj]
    rw [e2]
    exact hcomp hFm hld hfd

lemma end0 {h : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) :
    ∃ ε, 0 < ε ∧ ε < 1 ∧ ContDiffOn ℝ ∞ (hat h) (Icc 0 ε) := by
  obtain ⟨g, hg, hgm, ν, μ, hν1, hμ1, hν, hμ⟩ := pair hh hm
  obtain ⟨h1, h2⟩ := endpt hh hm hg hgm hν hν1 hμ hμ1
  have h3 := (endpt (nm_symm hh) (symm_smono hm) (cj_diff hh hg) (cj_smono hm hgm) hμ hμ1
    (by rw [cj_cj_symm]; exact hν) hν1).1
  exact h2 (le_antisymm h1 h3)

/-- the reflection -/
def rho : I01 ≃ₜ I01 where
  toFun x := ⟨1 - x, by constructor <;> linarith [x.2.1, x.2.2]⟩
  invFun x := ⟨1 - x, by constructor <;> linarith [x.2.1, x.2.2]⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma hat_rho {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : hat rho x = 1 - x := by
  unfold hat; rw [projIcc_of_mem _ hx]; rfl

lemma rho_symm : rho.symm = rho := rfl

lemma rho_diff : rho ∈ Diff := by
  have h1 : ContDiffOn ℝ ∞ (hat rho) (Icc 0 1) :=
    ContDiffOn.congr (f := fun x => 1 - x) (by fun_prop) fun x hx => hat_rho hx
  exact ⟨h1, h1⟩

lemma rho_anti : StrictAnti rho := by
  intro x y h
  change (1 : ℝ) - y < 1 - x
  have : (x : ℝ) < y := h
  linarith

lemma rho_rho (x : I01) : rho (rho x) = x := rho.left_inv x

lemma smooth_all {h : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) : IsSmooth h := by
  change ContDiffOn ℝ ∞ (hat h) (Icc 0 1)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    obtain ⟨ε, hε, hε1, hs⟩ := end0 hh hm
    refine (hs 0 (left_mem_Icc.2 hε.le)).mono_of_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε), self_mem_nhdsWithin] with y hy hy'
    exact ⟨hy'.1, le_of_lt hy⟩
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · subst h1
    have hn : Nm ((rho.trans h).trans rho) :=
      nm_trans (nm_trans (nm_of_diff rho_diff) hh) (nm_of_diff rho_diff)
    have hnm : StrictMono ((rho.trans h).trans rho) :=
      rho_anti.comp (hm.comp_strictAnti rho_anti)
    obtain ⟨ε, hε, hε1, hs⟩ := end0 hn hnm
    have hs' : ContDiffOn ℝ ∞ (hat h) (Icc (1 - ε) 1) := by
      have h2 : ContDiffOn ℝ ∞ (fun x => 1 - hat ((rho.trans h).trans rho) (1 - x))
          (Icc (1 - ε) 1) :=
        contDiffOn_const.sub (hs.comp (contDiffOn_const.sub contDiffOn_id) fun y hy =>
          ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      refine h2.congr fun y hy => ?_
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
      have hyI' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hyI.2], by linarith [hyI.1]⟩
      rw [hat_trans, hat_trans, hat_rho hyI', hat_rho (hat_mem _ _)]
      ring_nf
    refine (hs' 1 (right_mem_Icc.2 (by linarith))).mono_of_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 - ε < 1 by linarith)),
      self_mem_nhdsWithin] with y hy hy'
    exact ⟨le_of_lt hy, hy'.2⟩
  · exact (interior_smooth hh hm ⟨h0, h1⟩).contDiffWithinAt

lemma mono_case {h : I01 ≃ₜ I01} (hh : Nm h) (hm : StrictMono h) : h ∈ Diff :=
  ⟨smooth_all hh hm, smooth_all (nm_symm hh) (symm_smono hm)⟩

lemma normalizer_eq :
    {h : I01 ≃ₜ I01 | ∀ g : I01 ≃ₜ I01, g ∈ Diff ↔ (h.symm.trans g).trans h ∈ Diff} = Diff := by
  ext h
  constructor
  · intro hh
    have hN : Nm h := hh
    rcases Continuous.strictMono_of_inj_boundedOrder' h.continuous h.injective with hm | hm
    · exact mono_case hN hm
    · have h1 : h.trans rho ∈ Diff :=
        mono_case (nm_trans hN (nm_of_diff rho_diff)) (rho_anti.comp hm)
      have h2 := diff_trans h1 rho_diff
      have h3 : (h.trans rho).trans rho = h := by
        ext x; simp [rho_rho]
      rwa [h3] at h2
  · intro hh
    exact nm_of_diff hh

end Tk

theorem OMA.solution : type_of% @OMA.S_mo_459996.main := Tk.normalizer_eq
