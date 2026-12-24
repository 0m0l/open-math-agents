import OMAStatements.S_mo_482961
import Mathlib

open OMA.S_mo_482961

namespace P482961

variable {E : Type} [AddCommGroup E] [Module ℂ E]

lemma nrm_sq (d : InnerProductSpace.Core ℂ E) (x : E) :
    nrm d x ^ 2 = RCLike.re (d.inner x x) :=
  Real.sq_sqrt (d.re_inner_nonneg x)

lemma re_nonneg (d : InnerProductSpace.Core ℂ E) (x : E) : 0 ≤ RCLike.re (d.inner x x) :=
  d.re_inner_nonneg x

lemma sub_left (d : InnerProductSpace.Core ℂ E) (x y z : E) :
    d.inner (x - y) z = d.inner x z - d.inner y z := by
  let _ := d
  exact InnerProductSpace.Core.inner_sub_left (𝕜 := ℂ) x y z

lemma add_add (d : InnerProductSpace.Core ℂ E) (x y : E) :
    RCLike.re (d.inner (x + y) (x + y)) = RCLike.re (d.inner x x) + 2 * RCLike.re (d.inner x y)
      + RCLike.re (d.inner y y) := by
  let _ := d
  have h1 := InnerProductSpace.Core.inner_add_add_self (𝕜 := ℂ) x y
  have h3 := InnerProductSpace.Core.inner_re_symm (𝕜 := ℂ) x y
  have h1' : d.inner (x + y) (x + y) = d.inner x x + d.inner x y + d.inner y x + d.inner y y := h1
  have h3' : RCLike.re (d.inner x y) = RCLike.re (d.inner y x) := h3
  rw [h1']; simp only [map_add]; rw [h3']; ring

lemma sub_sub (d : InnerProductSpace.Core ℂ E) (x y : E) :
    RCLike.re (d.inner (x - y) (x - y)) = RCLike.re (d.inner x x) - 2 * RCLike.re (d.inner x y)
      + RCLike.re (d.inner y y) := by
  let _ := d
  have h1 := InnerProductSpace.Core.inner_sub_sub_self (𝕜 := ℂ) x y
  have h3 := InnerProductSpace.Core.inner_re_symm (𝕜 := ℂ) x y
  have h1' : d.inner (x - y) (x - y) = d.inner x x - d.inner x y - d.inner y x + d.inner y y := h1
  have h3' : RCLike.re (d.inner x y) = RCLike.re (d.inner y x) := h3
  rw [h1']; simp only [map_add, map_sub]; rw [h3']; ring

lemma cs (d : InnerProductSpace.Core ℂ E) (x y : E) :
    ‖d.inner x y‖ ≤ nrm d x * nrm d y := by
  let _ := d
  exact InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℂ) x y

/-- Polarization bound for the difference of two inner products. -/
lemma polar_bound (c d0 d1 : InnerProductSpace.Core ℂ E) (e : ℝ)
    (h : ∀ v, |RCLike.re (d1.inner v v) - RCLike.re (d0.inner v v)| ≤ e * RCLike.re (c.inner v v))
    (x y : E) :
    RCLike.re (d0.inner x y) - RCLike.re (d1.inner x y) ≤
      e / 2 * (RCLike.re (c.inner x x) + RCLike.re (c.inner y y)) := by
  have a0 := add_add d0 x y
  have a1 := add_add d1 x y
  have ac := add_add c x y
  have s0 := sub_sub d0 x y
  have s1 := sub_sub d1 x y
  have sc := sub_sub c x y
  have hp := h (x + y)
  have hm := h (x - y)
  rw [abs_le, a0, a1, ac] at hp
  rw [abs_le, s0, s1, sc] at hm
  linarith [hp.1, hp.2, hm.1, hm.2]


end P482961

open P482961 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_482961.main := by
  intro X H c cn k kn ε _hcomp hk hkn hequiv hε hεlim z w
  obtain ⟨a0, b0, ha0, -, hab⟩ := hequiv 0
  have hbd : ∀ n v, |RCLike.re ((cn n).inner v v) - RCLike.re ((cn 0).inner v v)| ≤
      ε n * RCLike.re (c.inner v v) := by
    intro n v
    have := hε n v
    rwa [nrm_sq, nrm_sq, nrm_sq] at this
  have ha0' : ∀ v, a0 ^ 2 * RCLike.re (c.inner v v) ≤ RCLike.re ((cn 0).inner v v) := by
    intro v
    have h1 := (hab v).1
    have h2 : 0 ≤ a0 * nrm c v := mul_nonneg ha0.le (Real.sqrt_nonneg _)
    have := pow_le_pow_left₀ h2 h1 2
    rwa [mul_pow, nrm_sq, nrm_sq] at this
  have key1 : ∀ n, (cn n).inner (kn n w - kn 0 w) (kn n w - kn 0 w) =
      (cn 0).inner (kn 0 w) (kn n w - kn 0 w) - (cn n).inner (kn 0 w) (kn n w - kn 0 w) := by
    intro n
    rw [sub_left, hkn n w, hkn 0 w]
  set M := RCLike.re (c.inner (kn 0 w) (kn 0 w)) with hMdef
  have hM : 0 ≤ M := re_nonneg c _
  have bound : ∀ n, ε n ≤ a0 ^ 2 / 3 →
      RCLike.re (c.inner (kn n w - kn 0 w) (kn n w - kn 0 w)) ≤ |ε n| * M / a0 ^ 2 := by
    intro n hn
    have hN := re_nonneg c (kn n w - kn 0 w)
    have hP := polar_bound c (cn 0) (cn n) (ε n) (hbd n) (kn 0 w) (kn n w - kn 0 w)
    have hk1 := congrArg RCLike.re (key1 n)
    rw [map_sub] at hk1
    have hb := hbd n (kn n w - kn 0 w)
    rw [abs_le] at hb
    have hq := ha0' (kn n w - kn 0 w)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hn) hN, mul_nonneg (sub_nonneg.2 (le_abs_self (ε n))) hM]
  have hev : ∀ᶠ n in atTop, ε n ≤ a0 ^ 2 / 3 :=
    (hεlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a0 ^ 2 / 3))).mono
      (fun n hn => hn.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => nrm c (k z) * Real.sqrt (|ε n| * M / a0 ^ 2)) atTop
      (𝓝 (nrm c (k z) * Real.sqrt (|(0 : ℝ)| * M / a0 ^ 2))) :=
    (((hεlim.abs).mul_const M).div_const _).sqrt.const_mul _
  simp only [abs_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (hev.mono fun n hn => ?_) hlim
  have he : ((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z =
      c.inner (k z) (kn n w - kn 0 w) := by
    rw [hk z]; rfl
  rw [he]
  refine (cs c _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact Real.sqrt_le_sqrt (bound n hn)


