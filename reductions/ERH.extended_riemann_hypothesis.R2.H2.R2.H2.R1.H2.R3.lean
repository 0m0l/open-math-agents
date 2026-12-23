import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1
import Mathlib

/-!
# Recovering a reciprocal from every fourth logarithmic moment

At a large real center R, average the reciprocal at the four quarter turns of
a displacement z. Only coefficients of degree divisible by four survive.
For z = R - s, the other three arguments all have real part greater than one
once R is large relative to the height of s. Their reciprocals can thus be
subtracted without a hypothesis on zeros. A continuation through the lower
half disk and then across the real axis avoids the possible pole at one.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3

open Filter Topology Set Metric Complex

/-- Local expansion, wholly within absolute convergence. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q = 1 ∨ χ.IsPrimitive) →
    ∀ R : ℕ, 3 ≤ R → ∀ z : ℂ, ‖z‖ < 1 / 2 →
      HasSum (fun j : ℕ =>
        ((∑' n : ℕ, (ArithmeticFunction.moebius (n+1) : ℂ) * χ ((n+1 : ℕ) : ZMod q) *
          (Real.log (n+1 : ℝ) : ℂ) ^ j / (n+1 : ℂ) ^ R) / (j.factorial : ℂ)) * z ^ j)
        (χ.LFunction (R - z))⁻¹

/-- Bounds at arbitrarily large integer centers. Only orders divisible by four enter. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q = 1 ∨ χ.IsPrimitive) →
    ∀ b : ℝ, 1/2 < b → b < 1 → ∀ N : ℕ, ∃ R : ℕ, N ≤ R ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        ‖(∑' n : ℕ, (ArithmeticFunction.moebius (n+1) : ℂ) * χ ((n+1 : ℕ) : ZMod q) *
          (Real.log (n+1 : ℝ) : ℂ) ^ (4*k) / (n+1 : ℂ) ^ R) /
            ((4*k).factorial : ℂ)‖ * ((R : ℝ) - b) ^ (4*k) ≤ C

lemma pair {a : ℕ → ℂ} {z x y : ℂ}
    (hx : HasSum (fun k => a k * z ^ k) x)
    (hy : HasSum (fun k => a k * (-z) ^ k) y) :
    HasSum (fun k => 2 * a (2*k) * (z^2) ^ k) (x+y) := by
  let f := fun k : ℕ => a k * z ^ k + a k * (-z) ^ k
  have hf : HasSum f (x+y) := hx.add hy
  have he : Summable (fun k => f (2*k)) :=
    hf.summable.comp_injective (i := fun k => 2*k) (by intro i j h; dsimp at h; omega)
  have ho : HasSum (fun k => f (2*k+1)) 0 := by
    refine hasSum_zero.congr_fun fun k => ?_
    simp only [f, pow_succ, pow_mul]
    ring
  have hh : HasSum (fun k => f (2*k)) (x+y) := by
    have e := (HasSum.even_add_odd (f := f) he.hasSum ho).unique hf
    rw [add_zero] at e
    exact e ▸ he.hasSum
  refine hh.congr_fun fun k => ?_
  simp only [f, pow_mul, neg_sq]
  ring

private lemma four {a : ℕ → ℂ} {g : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ < 1/2 → HasSum (fun k => a k * z ^ k) (g z))
    (z : ℂ) (hz : ‖z‖ < 1/2) :
    (∑' k : ℕ, 4 * a (4*k) * (z^4) ^ k) =
      g z + g (-z) + (g (I*z) + g (-(I*z))) := by
  have h₁ := pair (h z hz) (h (-z) (by simpa using hz))
  have h₂ := pair (h (I*z) (by simpa [norm_mul] using hz))
    (h (-(I*z)) (by simpa [norm_mul] using hz))
  rw [mul_pow, I_sq, neg_one_mul] at h₂
  refine ((pair (a := fun k => 2 * a (2*k)) h₁ h₂).congr_fun ?_).tsum_eq
  intro k
  rw [show 2*(2*k) = 4*k by omega, show (z^2)^2 = z^4 by ring]
  ring

private lemma series_diff (a : ℕ → ℂ) {r d C : ℝ} (hr : 0 < r) (hd : r < d)
    (hC : 0 < C) (ha : ∀ k, ‖a (4*k)‖ * d ^ (4*k) ≤ C) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, 4 * a (4*k) * (z^4) ^ k) (ball 0 r) := by
  have hd0 := hr.trans hd
  have hq : r^4 / d^4 < 1 := (div_lt_one (by positivity)).mpr (by gcongr)
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k (z : ℂ) => 4 * a (4*k) * (z^4) ^ k)
    ((summable_geometric_of_lt_one (by positivity) hq).mul_left (4*C))
    (fun _ => by fun_prop) isOpen_ball ?_
  intro k z hz
  have hz' : ‖z‖ < r := by simpa using hz
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, div_pow,
    ← pow_mul, ← pow_mul, ← pow_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = 4 * (‖a (4*k)‖ * d ^ (4*k)) * ‖z‖ ^ (4*k) := by ring
    _ ≤ 4 * C * r ^ (4*k) := by gcongr; exact ha k

private lemma below {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) (hi : z.im ≤ 0) :
    ∃ w ∈ U, w.im < 0 := by
  have hc : Continuous (fun t : ℝ => z - (t : ℂ)*I) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, z - (t : ℂ)*I ∈ U :=
    ((hc.continuousWithinAt : ContinuousWithinAt _ (Ioi (0 : ℝ)) 0).tendsto).eventually
      (ho.eventually_mem (by simpa using hz))
  obtain ⟨t, ht, ht'⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨_, ht, ?_⟩
  change 0 < t at ht'
  simp
  linarith

/-- Propagate an identity past a single possible pole on the real axis. -/
private lemma across {V : Set ℂ} (ho : IsOpen V) (hc : Convex ℝ V) (h0 : 0 ∈ V)
    (R : ℝ) (f : ℂ → ℂ) (hd : ∀ w ∈ V, w ≠ (R : ℂ) → DifferentiableAt ℂ f w)
    (he : ∀ᶠ w in 𝓝 (0 : ℂ), f w = 1)
    (z : ℂ) (hz : z ∈ V) (hi : z.im ≤ 0) (hr : R < z.re) : f z = 1 := by
  have extn (U : Set ℂ) (ou : IsOpen U) (cu : Convex ℝ U) (sub : U ⊆ V)
      (hn : (R : ℂ) ∉ U) (w : ℂ) (hw : w ∈ U) (hw' : ∀ᶠ x in 𝓝 w, f x = 1) :
      EqOn f (fun _ => 1) U := by
    have df : DifferentiableOn ℂ f U :=
      fun x hx => (hd x (sub hx) (fun e => hn (e ▸ hx))).differentiableWithinAt
    exact (df.analyticOnNhd ou).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const cu.isPreconnected hw hw'
  let A := V ∩ {w : ℂ | w.im < 0}
  let B := V ∩ {w : ℂ | R < w.re}
  have oa : IsOpen A := ho.inter (isOpen_im_lt _)
  have ob : IsOpen B := ho.inter (isOpen_re_gt _)
  obtain ⟨S, hS, os, hS0⟩ := _root_.mem_nhds_iff.mp he
  obtain ⟨u, hu, hui⟩ := below (ho.inter os) ⟨h0, hS0⟩ (by simp)
  have ea : EqOn f (fun _ => 1) A :=
    extn A oa (hc.inter (convex_halfSpace_lt imLm.isLinear _)) inter_subset_left
      (by simp [A]) u ⟨hu.1, hui⟩ ((os.eventually_mem hu.2).mono fun _ h => hS h)
  have hzB : z ∈ B := ⟨hz, hr⟩
  obtain ⟨v, hv, hvi⟩ := below ob hzB hi
  exact extn B ob (hc.inter (convex_halfSpace_gt reLm.isLinear _)) inter_subset_left
    (by simp [B]) v hv ((oa.eventually_mem ⟨hv.1, hvi⟩).mono fun _ h => ea h) hzB

private lemma recover {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (R : ℝ) (hR : 3 ≤ R)
    (h : ∀ z : ℂ, ‖z‖ < 1/2 → HasSum (fun k => a k * z ^ k) (χ.LFunction (R-z))⁻¹)
    (r : ℝ) (hr : 0 < r)
    (hd : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, 4 * a (4*k) * (z^4)^k) (ball 0 r))
    (z : ℂ) (hz : ‖z‖ < r) (hi : z.im ≤ 0) (hl : 1-R < z.im) (hu : R-1 < z.re) :
    χ.LFunction (R-z) ≠ 0 := by
  let V := ball (0 : ℂ) r ∩ {w : ℂ | -1 < w.re} ∩ {w : ℂ | 1-R < w.im} ∩
    {w : ℂ | w.im < R-1}
  have ho : IsOpen V :=
    ((isOpen_ball.inter (isOpen_re_gt _)).inter (isOpen_im_gt _)).inter (isOpen_im_lt _)
  have hc : Convex ℝ V :=
    (((convex_ball (0 : ℂ) r).inter (convex_halfSpace_gt reLm.isLinear _)).inter
      (convex_halfSpace_gt imLm.isLinear _)).inter (convex_halfSpace_lt imLm.isLinear _)
  have h0 : (0 : ℂ) ∈ V := by simp [V, hr]; linarith
  have hzV : z ∈ V := ⟨⟨⟨by simpa using hz, by change -1 < z.re; linarith⟩, hl⟩,
    by change z.im < R-1; linarith⟩
  let F := fun w : ℂ => ∑' k : ℕ, 4 * a (4*k) * (w^4)^k
  let g := fun w : ℂ => (χ.LFunction (R-w))⁻¹
  let f := fun w : ℂ => χ.LFunction (R-w) *
    (F w - (g (-w) + (g (I*w) + g (-(I*w)))))
  have dg (p : ℂ → ℂ) (w : ℂ) (dp : DifferentiableAt ℂ p w) (hp : (p w).re < R-1) :
      DifferentiableAt ℂ (fun x => g (p x)) w := by
    have hp' : 1 < ((R : ℂ)-p w).re := by simp; linarith
    have hn : (R : ℂ)-p w ≠ 1 := by intro e; rw [e] at hp'; norm_num at hp'
    exact ((χ.differentiableAt_LFunction _ (Or.inl hn)).comp w
      ((differentiableAt_const (R : ℂ)).sub dp)).inv
        (χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) hp'.le)
  have df (w : ℂ) (hw : w ∈ V) (hn : w ≠ ((R-1 : ℝ) : ℂ)) : DifferentiableAt ℂ f w := by
    obtain ⟨⟨⟨hb, hw₁⟩, hw₂⟩, hw₃⟩ := hw
    change -1 < w.re at hw₁
    change 1-R < w.im at hw₂
    change w.im < R-1 at hw₃
    have hn' : (R : ℂ)-w ≠ 1 := by
      intro e
      apply hn
      push_cast
      linear_combination -e
    have dl := (χ.differentiableAt_LFunction _ (Or.inl hn')).comp w
      (show DifferentiableAt ℂ (fun x : ℂ => R-x) w by fun_prop)
    have dfw : DifferentiableAt ℂ F w := hd.differentiableAt (isOpen_ball.mem_nhds hb)
    exact dl.mul (dfw.sub ((dg (fun x => -x) w (by fun_prop) (by simp; linarith)).add
      ((dg (fun x => I*x) w (by fun_prop) (by simp; linarith)).add
       (dg (fun x => -(I*x)) w (by fun_prop) (by simpa using hw₃)))))
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), f w = 1 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2)] with w hw
    have hw' : ‖w‖ < 1/2 := by simpa using hw
    have hp : 1 < ((R : ℂ)-w).re := by simp; linarith [re_le_norm w]
    have hn : (R : ℂ)-w ≠ 1 := by intro e; rw [e] at hp; norm_num at hp
    have e : F w = g w + g (-w) + (g (I*w) + g (-(I*w))) := four (g := g) h w hw'
    unfold f
    rw [e, add_assoc (g w), add_sub_cancel_right]
    exact mul_inv_cancel₀ (χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) hp.le)
  have e := across ho hc h0 (R-1) f df he z hzV hi hu
  intro hzero
  unfold f at e
  rw [hzero, zero_mul] at e
  exact zero_ne_one e

private lemma strip (h₁ : H1) (h₂ : H2) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q = 1 ∨ χ.IsPrimitive) (s : ℂ) (hs : 1/2 < s.re) (hu : s.re < 1) (hi : 0 ≤ s.im) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  obtain ⟨N, hN⟩ := exists_nat_gt (max (3 : ℝ)
    (max (1+s.im) ((s.re^2+s.im^2) / (2*(s.re-b)))))
  obtain ⟨R, hR, C, hC, ha⟩ := h₂ q χ hq b hb (hbs.trans hu) N
  have hl := hN.trans_le (show (N : ℝ) ≤ R by exact_mod_cast hR)
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ (by linarith : 0 < 2*(s.re-b))] at hl
  obtain ⟨h3, hheight, hsize⟩ := hl
  let z : ℂ := R-s
  have hz : ‖z‖ < (R : ℝ)-b := by
    have hz2 : ‖z‖^2 < ((R : ℝ)-b)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z, sub_re, sub_im, natCast_re, natCast_im]
      nlinarith [sq_nonneg b]
    nlinarith [norm_nonneg z]
  obtain ⟨r, hrz, hrd⟩ := exists_between hz
  have hr := (norm_nonneg z).trans_lt hrz
  let a := fun j : ℕ =>
    (∑' n : ℕ, (ArithmeticFunction.moebius (n+1) : ℂ) * χ ((n+1 : ℕ) : ZMod q) *
      (Real.log (n+1 : ℝ) : ℂ) ^ j / (n+1 : ℂ) ^ R) / (j.factorial : ℂ)
  have hlocal : ∀ w : ℂ, ‖w‖ < 1/2 →
      HasSum (fun k => a k * w^k) (χ.LFunction (((R : ℝ) : ℂ)-w))⁻¹ := by
    intro w hw
    rw [ofReal_natCast]
    exact h₁ q χ hq R (by exact_mod_cast h3.le) w hw
  have h := recover χ a R h3.le hlocal r hr (series_diff a hr hrd hC ha)
    z hrz (by simpa [z] using hi) (by simp [z]; linarith) (by simp [z]; linarith)
  simpa [z] using h

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1.H2 := by
  intro h₁ h₂
  constructor
  · intro s hs hu hi
    rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
    exact strip h₁ h₂ 1 1 (Or.inl rfl) s hs hu hi
  · intro q _ _ χ hχ
    exact strip h₁ h₂ q χ (Or.inr hχ)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3
