import OMAStatements.S_mo_309087
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
-- Credit: @NotAnonymous33

namespace Sasaki
open OMA.S_mo_309087 MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma area (a b : ℝ) (h : a^2+b^2 = 1) (u v : V) :
    det (rot a b u) (rot a b v) = det u v := by
  unfold rot det
  dsimp
  linear_combination (u.1 * v.2 - u.2 * v.1) * h

lemma norm (a b : ℝ) (h : a^2+b^2 = 1) (u : V) :
    len (rot a b u) = len u := by
  unfold rot len
  dsimp
  linear_combination (u.1^2+u.2^2) * h

lemma saddle (K Kx Ky : ℝ) (A B : V) (h : K * q K Kx Ky 0 A B < 0) :
    det A B < -(1/3:ℝ) := by
  have eq : q K Kx Ky 0 A B =
      K * (1 + 3 * det A B) / (1 + len A + len B + (det A B)^2) := by
    simp [q,det,len]
    ring
  rw [eq,← mul_div_assoc,← mul_assoc] at h
  by_contra! ha
  have hpos : 0 ≤ 1 + 3 * det A B := by linarith
  exact (not_le.mpr h) (div_nonneg (mul_nonneg (mul_self_nonneg _) hpos)
    (by unfold len; positivity))

lemma noReturn (a : ℝ) (ha : 0 < a) (z : ℝ → ℝ) (hz : z 0 = 0)
    (hb : ∀ t, |z t| ≤ 1) (hd : ∀ t, HasDerivAt z (a*(1-(z t)^2)) t)
    (T : ℝ) (hT : 0 < T) : 0 < z T := by
  have hm : Monotone z := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    apply mul_nonneg ha.le
    have h := abs_le.mp (hb t)
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1+z t by linarith [h.1])]
  by_contra! hn
  have hc : z =ᶠ[𝓝 (T/2)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (show 0 < T/2 by linarith) (show T/2 < T by linarith)]
      with t ht
    exact le_antisymm ((hm ht.2.le).trans hn) (hz ▸ hm ht.1.le)
  have hx := hc.deriv_eq
  rw [(hd _).deriv,hc.eq_of_nhds,deriv_const'] at hx
  simp [ha.ne'] at hx

lemma sphere (t z r : ℝ) (hr : r^2 = 1-z^2) :
    q 1 0 0 (t*r,0) (-t*z,0) (0,-t*z) = latitude (t^2) z := by
  simp only [q,det,len,latitude]
  ring_nf
  simp only [hr]
  field_simp
  ring

end
end Sasaki

namespace Sasaki
open OMA.S_mo_309087 MeasureTheory Filter Set
noncomputable section

def major (s z : ℝ) := (1 - 3*s/4 + 2*s^2) + (7*s/4)*z^2

lemma upper (s z : ℝ) (hs : 0 ≤ s) (hz : z ∈ Icc (-1:ℝ) 1) :
    latitude s z ≤ major s z := by
  unfold latitude major
  apply (le_sub_iff_add_le').mp
  apply (div_le_iff₀ (by positivity : 0 < 4 * (1+s*z^2)^2)).mpr
  have hz2 : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
  have hA : 0 ≤ 19*z^4 - 7*z^2 + 8 := by nlinarith [sq_nonneg (z^2)]
  have hB : 0 ≤ 7*z^6 - 3*z^4 + 16*z^2 := by
    have hC : 0 ≤ 7*z^4 - 3*z^2 + 16 := by nlinarith [sq_nonneg (z^2)]
    nlinarith only [mul_nonneg (sq_nonneg z) hC]
  linarith only [mul_nonneg (sq_nonneg s) hA,
    mul_nonneg (pow_nonneg hs 3) hB, show 0 ≤ 8*s^4*z^4 by positivity]

lemma less (s : ℝ) (hs : 0 < s) (hs' : s < 1/12) :
    (∫ z in (-1:ℝ)..1, latitude s z) < ∫ z in (-1:ℝ)..1, latitude 0 z := by
  have h₁ : Continuous (latitude s) := by
    unfold latitude
    have hp : ∀ z : ℝ, 4*(1+s*z^2)^2 ≠ 0 := fun z => by positivity
    fun_prop (disch := exact hp _)
  have h₂ : Continuous (major s) := by unfold major; fun_prop
  apply lt_of_le_of_lt (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _) (upper s · hs.le))
  have h0 : latitude 0 = fun _ => 1 := by funext z; simp [latitude]
  have h3 : Continuous (fun z : ℝ => (7*s/4) * z^2) := by fun_prop
  rw [h0,intervalIntegral.integral_const]
  unfold major
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (h3.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  nlinarith

end
end Sasaki

open Sasaki OMA.S_mo_309087 in
theorem OMA.solution : type_of% @OMA.S_mo_309087.main := by
  refine ⟨saddle,?_,noReturn,sphere,fun t => less (t^2)⟩
  intro a b h K Kx Ky u A B
  simp only [q, Sasaki.norm a b h, Sasaki.area a b h]
