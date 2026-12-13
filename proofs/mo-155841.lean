import OMAStatements.S_mo_155841
import Mathlib

namespace OMA.W293

open Topology in
theorem factor (s : ℂ → ℂ) (r : ℝ → ℝ) (x : ℝ) (hs : AnalyticAt ℂ s (x:ℂ)) (h0 : s (x:ℂ) = 0)
    (hsr : ∀ y : ℝ, s (y:ℂ) = ((r y : ℝ) : ℂ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (x:ℂ) ∧ (g (x:ℂ)).im = 0 ∧ HasDerivAt s (g (x:ℂ)) (x:ℂ) ∧
      ∀ᶠ z in 𝓝 (x:ℂ), s z = (z - (x:ℂ)) * g z := by
  have h1 : ((1:ℕ) : ℕ∞) ≤ analyticOrderAt s (x:ℂ) := by
    have := hs.analyticOrderAt_ne_zero.mpr h0
    exact_mod_cast Order.one_le_iff_ne_zero.mpr this
  obtain ⟨g, hg, hev⟩ := (natCast_le_analyticOrderAt hs).mp h1
  have hev' : ∀ᶠ z in 𝓝 (x:ℂ), s z = (z - (x:ℂ)) * g z := by
    filter_upwards [hev] with z hz
    simpa using hz
  have hd : HasDerivAt s (g (x:ℂ)) (x:ℂ) := by
    have h2 : HasDerivAt (fun z : ℂ => (z - (x:ℂ)) * g z)
        (1 * g (x:ℂ) + ((x:ℂ) - (x:ℂ)) * deriv g (x:ℂ)) (x:ℂ) :=
      ((hasDerivAt_id (x:ℂ)).sub_const (x:ℂ)).mul hg.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => (z - (x:ℂ)) * g z) (g (x:ℂ)) (x:ℂ) := by simpa using h2
    exact h3.congr_of_eventuallyEq hev'
  refine ⟨g, hg, ?_, hd, hev'⟩
  have h4 : HasDerivAt (fun y : ℝ => s (y:ℂ)) (g (x:ℂ)) x := hd.comp_ofReal
  have h5 : HasDerivAt (fun y : ℝ => (s (y:ℂ)).im) (g (x:ℂ)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h4
  have h6 : (fun y : ℝ => (s (y:ℂ)).im) = fun _ => (0:ℝ) := by
    funext y
    rw [hsr]
    exact Complex.ofReal_im _
  rw [h6] at h5
  exact h5.unique (hasDerivAt_const x 0)

theorem gammaAnalytic (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ Complex.Gamma z := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    refine (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hm
    have : w.re = -(m:ℝ) := by rw [hm]; simp
    have hw' : 0 < w.re := hw
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact hd.analyticAt (hopen.mem_nhds hz)

open Nat in
theorem main' (q : ℕ) (hp : Nat.Prime (q + 1)) :
    analyticOrderAt OMA.S_mo_155841.P (((q + 1 : ℕ) : ℝ) : ℂ) = ((2:ℕ) : ℕ∞) := by
  set x : ℝ := ((q + 1 : ℕ) : ℝ) with hx
  have hxc : (x:ℂ) = (q:ℂ) + 1 := by rw [hx]; push_cast; rfl
  have hx0 : (x:ℂ) ≠ 0 := by
    rw [hx]; exact_mod_cast Nat.succ_ne_zero q
  have hxre : 0 < (x:ℂ).re := by
    rw [Complex.ofReal_re, hx]; exact_mod_cast Nat.succ_pos q
  let s1 : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * z)
  let v : ℂ → ℂ := fun z => (Real.pi : ℂ) * (Complex.Gamma z + 1) / z
  let s2 : ℂ → ℂ := fun z => Complex.sin (v z)
  have hs1 : AnalyticAt ℂ s1 (x:ℂ) :=
    Complex.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)
  have hv : AnalyticAt ℂ v (x:ℂ) :=
    (analyticAt_const.mul ((gammaAnalytic _ hxre).add analyticAt_const)).div analyticAt_id hx0
  have hs2 : AnalyticAt ℂ s2 (x:ℂ) := Complex.analyticAt_sin.comp hv
  have h10 : s1 (x:ℂ) = 0 := by
    show Complex.sin ((Real.pi : ℂ) * (x:ℂ)) = 0
    have := Complex.sin_nat_mul_pi (q + 1)
    rw [mul_comm, hx]
    exact_mod_cast this
  have h20 : s2 (x:ℂ) = 0 := by
    have : Fact (Nat.Prime (q + 1)) := ⟨hp⟩
    have hw : (((q + 1 - 1)! : ℕ) : ZMod (q + 1)) = -1 := ZMod.wilsons_lemma (q + 1)
    rw [Nat.add_sub_cancel] at hw
    have hdvd : (q + 1) ∣ q ! + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hw]; ring
    obtain ⟨N, hN⟩ := hdvd
    have hN' : ((q ! : ℕ) : ℂ) + 1 = ((q:ℂ) + 1) * (N:ℂ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) hN
    show Complex.sin ((Real.pi : ℂ) * (Complex.Gamma (x:ℂ) + 1) / (x:ℂ)) = 0
    rw [hxc, Complex.Gamma_nat_eq_factorial, hN']
    have hq : (q:ℂ) + 1 ≠ 0 := by rw [← hxc]; exact hx0
    have e : (Real.pi : ℂ) * (((q:ℂ) + 1) * (N:ℂ)) / ((q:ℂ) + 1) = (N:ℂ) * (Real.pi : ℂ) := by
      field_simp
    rw [e]
    exact Complex.sin_nat_mul_pi N
  obtain ⟨g1, hg1, him1, hd1, hev1⟩ := factor s1 (fun y => Real.sin (Real.pi * y)) x hs1 h10
    (by intro y; show Complex.sin ((Real.pi : ℂ) * (y:ℂ)) = _; push_cast; rfl)
  obtain ⟨g2, hg2, him2, hd2, hev2⟩ := factor s2
    (fun y => Real.sin (Real.pi * (Real.Gamma y + 1) / y)) x hs2 h20
    (by
      intro y
      show Complex.sin ((Real.pi : ℂ) * (Complex.Gamma (y:ℂ) + 1) / (y:ℂ)) = _
      rw [Complex.Gamma_ofReal]; push_cast; rfl)
  have hg1ne : g1 (x:ℂ) ≠ 0 := by
    have h : HasDerivAt s1 (Complex.cos ((Real.pi : ℂ) * (x:ℂ)) * ((Real.pi : ℂ) * 1)) (x:ℂ) :=
      (Complex.hasDerivAt_sin _).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).const_mul (Real.pi : ℂ))
    rw [hd1.unique h]
    have hc : Complex.cos ((Real.pi : ℂ) * (x:ℂ)) ≠ 0 := by
      intro hc
      have := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (x:ℂ))
      have h10' : Complex.sin ((Real.pi : ℂ) * (x:ℂ)) = 0 := h10
      rw [hc, h10'] at this
      norm_num at this
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simpa using mul_ne_zero hc hpi
  have ha : g1 (x:ℂ) = (((g1 (x:ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him1]
  have hb : g2 (x:ℂ) = (((g2 (x:ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him2]
  have hane : (g1 (x:ℂ)).re ≠ 0 := by
    intro h
    apply hg1ne
    rw [ha, h]; simp
  have hsum : g1 (x:ℂ) ^ 2 + g2 (x:ℂ) ^ 2 ≠ 0 := by
    rw [ha, hb]
    have hpos : 0 < (g1 (x:ℂ)).re ^ 2 + (g2 (x:ℂ)).re ^ 2 := by positivity
    have : (((g1 (x:ℂ)).re : ℝ) : ℂ) ^ 2 + (((g2 (x:ℂ)).re : ℝ) : ℂ) ^ 2
        = (((g1 (x:ℂ)).re ^ 2 + (g2 (x:ℂ)).re ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hP : AnalyticAt ℂ OMA.S_mo_155841.P (x:ℂ) := (hs1.pow 2).add (hs2.pow 2)
  rw [hP.analyticOrderAt_eq_natCast]
  refine ⟨fun z => g1 z ^ 2 + g2 z ^ 2, (hg1.pow 2).add (hg2.pow 2), hsum, ?_⟩
  filter_upwards [hev1, hev2] with z h1 h2
  have h1' : Complex.sin ((Real.pi : ℂ) * z) = (z - (x:ℂ)) * g1 z := h1
  have h2' : Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z) = (z - (x:ℂ)) * g2 z := h2
  show Complex.sin ((Real.pi : ℂ) * z) ^ 2 +
    Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z) ^ 2 = _
  rw [h1', h2', smul_eq_mul]
  ring

end OMA.W293

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have := OMA.W293.main' q hp
  rw [Complex.ofReal_natCast] at this
  exact_mod_cast this
