import OMAStatements.S_mo_282833
import Mathlib

namespace OMA_H_S
open Filter Topology

lemma d1 (f : ℂ → ℂ → ℂ) (x : ℂ × ℂ) (hf : AnalyticAt ℂ (Function.uncurry f) x) :
    HasDerivAt (fun z => f z x.2) (fderiv ℂ (Function.uncurry f) x (1, 0)) x.1 := by
  have h1 : HasDerivAt (fun z : ℂ => (z, x.2)) ((1 : ℂ), (0:ℂ)) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 h1

lemma d2 (f : ℂ → ℂ → ℂ) (x : ℂ × ℂ) (hf : AnalyticAt ℂ (Function.uncurry f) x) :
    HasDerivAt (fun w => f x.1 w) (fderiv ℂ (Function.uncurry f) x (0, 1)) x.2 := by
  have h1 : HasDerivAt (fun w : ℂ => (x.1, w)) ((0 : ℂ), (1:ℂ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x.2 h1

lemma an (f : ℂ → ℂ → ℂ) (x : ℂ × ℂ) (v : ℂ × ℂ) (hf : AnalyticAt ℂ (Function.uncurry f) x) :
    AnalyticAt ℂ (fun y => fderiv ℂ (Function.uncurry f) y v) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

lemma sl1 (x : ℂ × ℂ) {P : ℂ × ℂ → Prop} (h : ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ z in 𝓝 x.1, P (z, x.2) := by
  have : Tendsto (fun z : ℂ => (z, x.2)) (𝓝 x.1) (𝓝 x) :=
    (Continuous.prodMk_left x.2).tendsto x.1
  exact this.eventually h

lemma sl2 (x : ℂ × ℂ) {P : ℂ × ℂ → Prop} (h : ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ w in 𝓝 x.2, P (x.1, w) := by
  have : Tendsto (fun w : ℂ => (x.1, w)) (𝓝 x.2) (𝓝 x) :=
    (Continuous.prodMk_right x.1).tendsto x.2
  exact this.eventually h

lemma key (g : ℂ → ℂ → ℂ) (x0 : ℂ × ℂ) (hg : AnalyticAt ℂ (Function.uncurry g) x0)
    (h0 : g x0.1 x0.2 ≠ 0) :
    ∃ h : ℂ → ℂ → ℂ, AnalyticAt ℂ (Function.uncurry h) x0 ∧
      ∀ᶠ x in 𝓝 x0, AnalyticAt ℂ (Function.uncurry g) x ∧ g x.1 x.2 ≠ 0 ∧
        AnalyticAt ℂ (Function.uncurry h) x ∧ logDeriv (fun z => g z x.2) x.1 = h x.1 x.2 := by
  refine ⟨fun p q => fderiv ℂ (Function.uncurry g) (p, q) (1, 0) / g p q, ?_, ?_⟩
  · exact (an g x0 (1,0) hg).div hg h0
  · have hne : ∀ᶠ x in 𝓝 x0, Function.uncurry g x ≠ 0 := hg.continuousAt.eventually_ne h0
    filter_upwards [hg.eventually_analyticAt, hne] with x hx hx0
    refine ⟨hx, hx0, (an g x (1,0) hx).div hx hx0, ?_⟩
    rw [logDeriv_apply, (d1 g x hx).deriv]

lemma shift (f g : ℂ → ℂ) (p a k : ℂ) (hk : k ≠ 0) (hf : DifferentiableAt ℂ f p) (h0 : f p ≠ 0)
    (he : g =ᶠ[𝓝 p] fun z => k * Complex.exp (a * z) * f z) : logDeriv g p = a + logDeriv f p := by
  have h1 : HasDerivAt (fun z => k * Complex.exp (a * z) * f z)
      (k * (Complex.exp (a * p) * a) * f p + k * Complex.exp (a * p) * deriv f p) p := by
    exact ((((hasDerivAt_id p).const_mul a).cexp.const_mul k).mul hf.hasDerivAt).congr_deriv (by simp)
  rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.eq_of_nhds, h1.deriv]
  have := Complex.exp_ne_zero (a * p)
  field_simp

end OMA_H_S

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_282833.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ g p₀ q₀ m hg h0 hθ
    obtain ⟨h, hh, hev⟩ := OMA_H_S.key g (p₀, q₀) hg h0
    have main : ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, q₀), x.1 ≠ p₀ →
        logDeriv (fun z ↦ θ z x.2) x.1 = (m : ℂ) / (x.1 - p₀) + h x.1 x.2 := by
      filter_upwards [hev, hθ.eventually_nhds] with x hx ht hne
      obtain ⟨ha, hg0, _, hl⟩ := hx
      have he : (fun z => θ z x.2) =ᶠ[𝓝 x.1] fun z => (z - p₀) ^ m * g z x.2 :=
        OMA_H_S.sl1 x ht
      have hs : x.1 - p₀ ≠ 0 := sub_ne_zero.2 hne
      have hd : DifferentiableAt ℂ (fun z => g z x.2) x.1 := (OMA_H_S.d1 g x ha).differentiableAt
      have e1 : logDeriv (fun z => θ z x.2) x.1 = logDeriv (fun z => (z - p₀) ^ m * g z x.2) x.1 := by
        rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.eq_of_nhds]
      rw [e1, logDeriv_mul (f := fun z => (z - p₀) ^ m) (g := fun z => g z x.2) x.1
        (pow_ne_zero _ hs) hg0 (by fun_prop) hd, hl]
      congr 1
      have h2 : HasDerivAt (fun z => (z - p₀) ^ m) ((m:ℂ) * (x.1 - p₀) ^ (m-1) * 1) x.1 :=
        ((hasDerivAt_id x.1).sub_const p₀).pow m
      rw [logDeriv_apply, h2.deriv]
      cases m with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp
    refine ⟨⟨h, hh, main⟩, fun p q => fderiv ℂ (Function.uncurry h) (p, q) (0, 1),
      OMA_H_S.an h _ _ hh, ?_⟩
    filter_upwards [hev, main.eventually_nhds] with x hx hm hne
    have he : (fun w => logDeriv (fun z ↦ θ z w) x.1) =ᶠ[𝓝 x.2]
        fun w => (m : ℂ) / (x.1 - p₀) + h x.1 w := by
      filter_upwards [OMA_H_S.sl2 x hm] with w hw
      exact hw hne
    rw [he.deriv_eq, deriv_const_add, (OMA_H_S.d2 h x hx.2.2.1).deriv]
  · intro θ g p₀ hg h0 hθ
    obtain ⟨h, hh, hev⟩ := OMA_H_S.key g (p₀, p₀) hg h0
    refine ⟨fun p q => fderiv ℂ (Function.uncurry h) (p, q) (0, 1), OMA_H_S.an h _ _ hh, ?_⟩
    have main : ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, p₀), x.1 ≠ x.2 →
        logDeriv (fun z ↦ θ z x.2) x.1 = (x.1 - x.2)⁻¹ + h x.1 x.2 := by
      filter_upwards [hev, hθ.eventually_nhds] with x hx ht hne
      obtain ⟨ha, hg0, _, hl⟩ := hx
      have he : (fun z => θ z x.2) =ᶠ[𝓝 x.1] fun z => (z - x.2) * g z x.2 :=
        OMA_H_S.sl1 x ht
      have hs : x.1 - x.2 ≠ 0 := sub_ne_zero.2 hne
      have hd : DifferentiableAt ℂ (fun z => g z x.2) x.1 := (OMA_H_S.d1 g x ha).differentiableAt
      have e1 : logDeriv (fun z => θ z x.2) x.1 = logDeriv (fun z => (z - x.2) * g z x.2) x.1 := by
        rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.eq_of_nhds]
      rw [e1, logDeriv_mul (f := fun z => z - x.2) (g := fun z => g z x.2) x.1 hs hg0 (by fun_prop) hd, hl]
      congr 1
      rw [logDeriv_apply, ((hasDerivAt_id' x.1).sub_const x.2).deriv, one_div]
    filter_upwards [hev, main.eventually_nhds] with x hx hm hne
    have hne' : ∀ᶠ w in 𝓝 x.2, x.1 ≠ w := by
      filter_upwards [isOpen_ne.mem_nhds (Ne.symm hne)] with w hw
      exact Ne.symm hw
    have he : (fun w => logDeriv (fun z ↦ θ z w) x.1) =ᶠ[𝓝 x.2]
        fun w => (x.1 - w)⁻¹ + h x.1 w := by
      filter_upwards [OMA_H_S.sl2 x hm, hne'] with w hw hw'
      exact hw hw'
    have hs : x.1 - x.2 ≠ 0 := sub_ne_zero.2 hne
    have h3 : HasDerivAt (fun w => (x.1 - w)⁻¹) (((x.1 - x.2) ^ 2)⁻¹) x.2 := by
      have := ((hasDerivAt_id' x.2).const_sub x.1).inv hs
      exact this.congr_deriv (by simp [one_div])
    have h4 := h3.add (OMA_H_S.d2 h x hx.2.2.1)
    rw [he.deriv_eq]
    exact h4.deriv
  · intro θ p q ω a c hc hθ hd
    have he : (fun w => logDeriv (fun z ↦ θ z w) (p + ω)) =ᶠ[𝓝 q]
        fun w => a + logDeriv (fun z ↦ θ z w) p := by
      filter_upwards [OMA_H_S.sl2 (p, q) hθ.eventually_nhds, hd] with w hw hw'
      have h1 := OMA_H_S.sl1 (p, w) hw
      have h2 : logDeriv (fun z => θ (z + ω) w) p = a + logDeriv (fun z ↦ θ z w) p :=
        OMA_H_S.shift (fun z => θ z w) _ p a (c w) (hc w) hw'.1 hw'.2 h1
      rw [← h2, logDeriv_apply, logDeriv_apply, deriv_comp_add_const (f := fun z => θ z w)]
    rw [he.deriv_eq, deriv_const_add]
  · intro θ p q ω a c hc hθ hd
    have he : (fun w => logDeriv (fun z ↦ θ z (w + ω)) p) =ᶠ[𝓝 q]
        fun w => a + logDeriv (fun z ↦ θ z w) p := by
      filter_upwards [OMA_H_S.sl2 (p, q) hθ.eventually_nhds, hd] with w hw hw'
      exact OMA_H_S.shift (fun z => θ z w) _ p a (c w) (hc w) hw'.1 hw'.2 (OMA_H_S.sl1 (p, w) hw)
    rw [← deriv_comp_add_const (f := fun w => logDeriv (fun z ↦ θ z w) p), he.deriv_eq, deriv_const_add]
