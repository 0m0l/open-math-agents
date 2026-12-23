import OMAStatements.S_mo_456545
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Neumann456545

private def Solves (a : ℝ) (u : ℝ → ℝ) : Prop :=
  deriv u 0 = 0 ∧ ∀ x : ℝ, HasDerivAt u (deriv u x) x ∧
    HasDerivAt (deriv u) (-a * u x) x

private lemma constant_of_zero {f : ℝ → ℝ} (h : ∀ x, HasDerivAt f 0 x) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x y

private lemma zero_of_data {a r : ℝ} {u : ℝ → ℝ} (ha : 0 < a) (hu : Solves a u)
    (hr : u r = 0) (hd : deriv u r = 0) (x : ℝ) : u x = 0 := by
  let E := fun t => deriv u t * deriv u t + a * (u t * u t)
  have he : ∀ t, HasDerivAt E 0 t := by
    intro t
    obtain ⟨h, h'⟩ := hu.2 t
    exact ((h'.mul h').add ((h.mul h).const_mul a)).congr_deriv (by ring)
  have h := constant_of_zero he x r
  dsimp [E] at h
  rw [hr, hd] at h
  by_contra hx
  nlinarith [mul_self_nonneg (deriv u x), mul_pos ha (mul_self_pos.mpr hx)]

private lemma wronskian {a : ℝ} {u v : ℝ → ℝ} (hu : Solves a u) (hv : Solves a v)
    (r : ℝ) : u r * deriv v r - deriv u r * v r = 0 := by
  let W := fun t => u t * deriv v t - deriv u t * v t
  have hw : ∀ t, HasDerivAt W 0 t := by
    intro t
    obtain ⟨h, h'⟩ := hu.2 t
    obtain ⟨g, g'⟩ := hv.2 t
    exact ((h.mul g').sub (h'.mul g)).congr_deriv (by ring)
  change W r = 0
  rw [constant_of_zero hw r 0]
  simp [W, hu.1, hv.1]

end Neumann456545

open Neumann456545

theorem OMA.solution : type_of% @OMA.S_mo_456545.main := by
  constructor
  · intro μ a R ha
    have hc : ({r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = a}).Countable := by
      apply (Set.countable_range (fun k => Real.sqrt (μ k / a))).mono
      rintro r ⟨hr, k, hk⟩
      have he : μ k / a = r ^ 2 := by
        rw [div_eq_iff ha.ne', (div_eq_iff (pow_ne_zero 2 hr.ne')).mp hk, mul_comm]
      exact ⟨k, (congrArg Real.sqrt he).trans (Real.sqrt_sq hr.le)⟩
    obtain ⟨r, hr, h⟩ := (hc.dense_compl ℝ).exists_gt (max R 0)
    obtain ⟨hR, h0⟩ := max_lt_iff.mp h
    exact ⟨hc, r, hR, h0, fun k hk => hr ⟨h0, k, hk⟩⟩
  · intro a R ha
    have sol : ∀ u : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ (deriv u) →
        (∀ x, deriv (deriv u) x = -a * u x) → deriv u 0 = 0 → Solves a u := by
      intro u hu hd he h0
      exact ⟨h0, fun t => ⟨(hu t).hasDerivAt, (hd t).hasDerivAt.congr_deriv (he t)⟩⟩
    by_cases h : ∃ r : ℝ, max R 0 < r ∧ ∃ v : ℝ → ℝ, Solves a v ∧ deriv v r ≠ 0
    · obtain ⟨r, hr, v, hv, hn⟩ := h
      obtain ⟨hR, hpos⟩ := max_lt_iff.mp hr
      refine ⟨r, hR, hpos, ?_⟩
      intro u hu hd he h0 hr'
      have hs := sol u hu hd he h0
      have hw := wronskian hs hv r
      rw [hr', zero_mul, sub_zero] at hw
      exact zero_of_data ha hs ((mul_eq_zero.mp hw).resolve_right hn) hr'
    · obtain ⟨r, hr⟩ := exists_gt (max R 0)
      obtain ⟨hR, hpos⟩ := max_lt_iff.mp hr
      refine ⟨r, hR, hpos, ?_⟩
      intro u hu hd he h0 hr'
      have hs := sol u hu hd he h0
      have hz : Filter.EventuallyEq (nhds r) (deriv u) (fun _ => 0) := by
        apply Filter.eventually_of_mem (lt_mem_nhds hr)
        intro t ht
        by_contra hn
        exact h ⟨t, ht, u, hs, hn⟩
      have heq := hz.deriv_eq
      rw [deriv_const, he] at heq
      exact zero_of_data ha hs ((mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr ha.ne')) hr'
