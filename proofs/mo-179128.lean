import OMAStatements.S_mo_179128
import Mathlib

/-!
Nonexistence: a complete archimedean field contains a square root a of 2.
x = 1 + a and y = 1 - a satisfy z * z = 2 * z + 1 and x * y = -1, so every
nonarchimedean place gives them the value 1; the product formula then forces
‖x‖ = ‖y‖ = 1, but x * x + y * y = 6 has norm 6 > 2.
-/

namespace OMA.P_mo_179128

open Filter Topology

/-- A complete normed field whose norm restricts to the usual one on ℚ has a square root of 2. -/
lemma exists_sq_two {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    (hn : ∀ q : ℚ, ‖(q : K)‖ = ‖(q : ℝ)‖) : ∃ a : K, a * a = 2 := by
  obtain ⟨u, -, -, hu⟩ := Real.exists_seq_rat_strictMono_tendsto (Real.sqrt 2)
  have hc : CauchySeq (fun n => ((u n : ℚ) : K)) := by
    have hcr : CauchySeq (fun n => ((u n : ℚ) : ℝ)) := hu.cauchySeq
    rw [Metric.cauchySeq_iff] at hcr ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcr ε hε
    refine ⟨N, fun m hm n hn' => ?_⟩
    have h1 := hN m hm n hn'
    rw [dist_eq_norm] at h1 ⊢
    have h2 := hn (u m - u n)
    rw [Rat.cast_sub, Rat.cast_sub] at h2
    rw [h2]
    exact h1
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ?_⟩
  have hsq : Tendsto (fun n => ((u n : ℚ) : K) * ((u n : ℚ) : K)) atTop (𝓝 (a * a)) :=
    ha.mul ha
  have hsqr : Tendsto (fun n => ((u n : ℚ) : ℝ) * ((u n : ℚ) : ℝ)) atTop (𝓝 2) := by
    have h := hu.mul hu
    rwa [Real.mul_self_sqrt (by norm_num)] at h
  have h2 : Tendsto (fun n => ((u n : ℚ) : K) * ((u n : ℚ) : K)) atTop (𝓝 2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hsqr ⊢
    refine hsqr.congr (fun n => ?_)
    have h3 := hn (u n * u n - 2)
    rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_ofNat] at h3
    exact h3.symm
  exact tendsto_nhds_unique hsq h2

/-- Roots of z * z = 2 * z + 1 have value at most 1 at an ultrametric place with v 2 ≤ 1. -/
lemma le_one_of_root {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    (hu : ∀ x y : K, w (x + y) ≤ max (w x) (w y)) (h2 : w 2 ≤ 1)
    (z : K) (hz : z * z = 2 * z + 1) : w z ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  have h0 : 0 ≤ w z := w.nonneg z
  have h1 : w z * w z ≤ max (w 2 * w z) 1 := by
    have h := hu (2 * z) 1
    rw [← hz, map_mul, map_mul, map_one] at h
    exact h
  have h3 : max (w 2 * w z) 1 ≤ w z := by
    apply max_le
    · nlinarith
    · exact hlt.le
  nlinarith

end OMA.P_mo_179128

open OMA.P_mo_179128 in
theorem OMA.solution : type_of% @OMA.S_mo_179128.main := by
  rintro ⟨K, hK, h₀, v, hcomp, hn, hv, hult, -, hprod⟩
  letI : NormedField K := hK
  letI : CharZero K := h₀
  obtain ⟨a, ha⟩ := exists_sq_two (K := K) hn
  have hx : (1 + a) * (1 + a) = 2 * (1 + a) + 1 := by linear_combination ha
  have hy : (1 - a) * (1 - a) = 2 * (1 - a) + 1 := by linear_combination ha
  have hxy : (1 + a) * (1 - a) = -1 := by linear_combination -ha
  have hx0 : (1 + a) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hxy
    norm_num at hxy
  have hy0 : (1 - a) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hxy
    norm_num at hxy
  have hv2 : ∀ p, v p 2 ≤ 1 := by
    intro p
    haveI : Fact (Nat.Prime p.val) := ⟨p.property⟩
    have h := hv p 2
    push_cast at h
    rw [h]
    exact_mod_cast Padic.norm_int_le_one (p := p.val) 2
  have hone : ∀ p, v p (1 + a) = 1 ∧ v p (1 - a) = 1 := by
    intro p
    have h1 := le_one_of_root (v p) (hult p) (hv2 p) _ hx
    have h2 := le_one_of_root (v p) (hult p) (hv2 p) _ hy
    have h3 : v p (1 + a) * v p (1 - a) = 1 := by
      rw [← map_mul, hxy, AbsoluteValue.map_neg, map_one]
    have h4 : 0 ≤ v p (1 + a) := (v p).nonneg _
    have h5 : 0 ≤ v p (1 - a) := (v p).nonneg _
    constructor <;> nlinarith
  have key : ∀ z : K, z ≠ 0 → (∀ p, v p z = 1) → ‖z‖ = 1 := by
    intro z hz hz1
    have h := hprod z hz
    have h' : (fun p => v p z) = fun _ => (1 : ℝ) := funext hz1
    rw [h'] at h
    have := h.unique hasProd_one
    exact inv_eq_one.mp this
  have nx : ‖1 + a‖ = 1 := key _ hx0 (fun p => (hone p).1)
  have ny : ‖1 - a‖ = 1 := key _ hy0 (fun p => (hone p).2)
  have h6 : (1 + a) * (1 + a) + (1 - a) * (1 - a) = ((6 : ℚ) : K) := by
    push_cast
    linear_combination 2 * ha
  have n6 : ‖(1 + a) * (1 + a) + (1 - a) * (1 - a)‖ = 6 := by
    rw [h6, hn 6]
    norm_num
  have hle := norm_add_le ((1 + a) * (1 + a)) ((1 - a) * (1 - a))
  rw [n6, norm_mul, norm_mul, nx, ny] at hle
  norm_num at hle
