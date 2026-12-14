import OMAStatements.S_mo_255132
import Mathlib
open Finset Real

-- Problem: On Fourier coefficients of nonnegative function
-- Upstream: formal-conjectures statements/mo-255132.lean:0 (declaration OMA.S_mo_255132.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Aux255132

open MeasureTheory

theorem trig {ι : Type} (s : Finset ι) (u : ι → ℝ) (φ : ℝ) :
    ∑ k ∈ s, ∑ j ∈ s, cos (u j - u k + φ) =
      cos φ * ((∑ j ∈ s, cos (u j)) ^ 2 + (∑ j ∈ s, sin (u j)) ^ 2) := by
  have h : ∀ j k, cos (u j - u k + φ) =
      cos φ * (cos (u j) * cos (u k)) + cos φ * (sin (u j) * sin (u k))
        - sin φ * (sin (u j) * cos (u k)) + sin φ * (cos (u j) * sin (u k)) := by
    intro j k
    rw [cos_add, cos_sub, sin_sub]; ring
  have inner : ∀ k, ∑ j ∈ s, cos (u j - u k + φ) =
      cos φ * ((∑ j ∈ s, cos (u j)) * cos (u k))
        + cos φ * ((∑ j ∈ s, sin (u j)) * sin (u k))
        - sin φ * ((∑ j ∈ s, sin (u j)) * cos (u k))
        + sin φ * ((∑ j ∈ s, cos (u j)) * sin (u k)) := by
    intro k
    simp only [h, sum_add_distrib, sum_sub_distrib, mul_sum, sum_mul]
  simp only [inner, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

theorem trig_le {ι : Type} (s : Finset ι) (u : ι → ℝ) (φ : ℝ) :
    ∑ k ∈ s, ∑ j ∈ s, cos (u j - u k + φ) ≤ ∑ k ∈ s, ∑ j ∈ s, cos (u j - u k + 0) := by
  rw [trig, trig, cos_zero, one_mul]
  have hP : 0 ≤ (∑ j ∈ s, cos (u j)) ^ 2 + (∑ j ∈ s, sin (u j)) ^ 2 := by positivity
  nlinarith [cos_le_one φ]

theorem range_shift (f : ℤ → ℝ) (M : ℕ) (b : ℤ) :
    ∑ j ∈ range M, f ((j : ℤ) + b) = ∑ x ∈ Finset.Ico b (b + M), f x := by
  refine sum_nbij' (fun j => (j : ℤ) + b) (fun x => (x - b).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
  · intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_range]; omega
  · intro j hj; simp
  · intro x hx; simp only [Finset.mem_Ico] at hx; show ((x - b).toNat : ℤ) + b = x; omega
  · intro j hj; rfl

theorem key (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 1) (hpos : ∀ x, 0 ≤ F x)
    (g : ℤ → ℝ) (hg : ∀ m : ℤ, g m = ∫ x in (0:ℝ)..1, F x * Real.cos (2 * Real.pi * m * x))
    (hg0 : ∀ m, 0 ≤ g m) (N : ℕ) (μ : ℤ) :
    ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) ≤ 3 * ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g l := by
  set M : ℕ := N + 1 with hM
  have hint : ∀ m : ℤ, IntervalIntegrable (fun x => F x * Real.cos (2 * Real.pi * m * x)) volume 0 1 := by
    intro m
    exact hF.mul_continuousOn (by fun_prop)
  -- analytic inequality
  have hint2 : ∀ (a : ℤ) (k : ℕ), IntervalIntegrable (fun x => ∑ j ∈ range M,
      F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) volume 0 1 := by
    intro a k
    have h2 : (fun x => ∑ j ∈ range M,
        F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) =
        ∑ j ∈ Finset.range M, (fun x => F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) := by
      ext x; rw [Finset.sum_apply]
    rw [h2]
    exact IntervalIntegrable.sum _ (fun j _ => hint _)
  have hint3 : ∀ (a : ℤ), IntervalIntegrable (fun x => ∑ k ∈ range M, ∑ j ∈ range M,
      F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) volume 0 1 := by
    intro a
    have h2 : (fun x => ∑ k ∈ range M, ∑ j ∈ range M,
        F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) =
        ∑ k ∈ range M, (fun x => ∑ j ∈ range M,
          F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x)) := by
      ext x; rw [Finset.sum_apply]
    rw [h2]
    exact IntervalIntegrable.sum _ (fun k _ => hint2 a k)
  have hU : ∀ a : ℤ, ∑ k ∈ range M, ∑ j ∈ range M, g ((j:ℤ) - k + a) =
      ∫ x in (0:ℝ)..1, ∑ k ∈ range M, ∑ j ∈ range M,
        F x * Real.cos (2 * Real.pi * (((j:ℤ) - k + a : ℤ) : ℝ) * x) := by
    intro a
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint2 a k)]
    refine sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint _)]
    exact sum_congr rfl (fun j _ => hg _)
  have hA : ∀ a : ℤ, ∑ k ∈ range M, ∑ j ∈ range M, g ((j:ℤ) - k + a) ≤
      ∑ k ∈ range M, ∑ j ∈ range M, g ((j:ℤ) - k + 0) := by
    intro a
    rw [hU, hU]
    refine intervalIntegral.integral_mono_on zero_le_one (hint3 a) (hint3 0) (fun x _ => ?_)
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hpos x)
    have t := trig_le (Finset.range M) (fun j : ℕ => 2 * Real.pi * (j:ℝ) * x) (2 * Real.pi * (a:ℝ) * x)
    have e1 : ∀ (k j : ℕ) (b : ℤ), Real.cos (2 * Real.pi * (((j:ℤ) - k + b : ℤ) : ℝ) * x) =
        Real.cos (2 * Real.pi * (j:ℝ) * x - 2 * Real.pi * (k:ℝ) * x + 2 * Real.pi * (b:ℝ) * x) := by
      intro k j b; congr 1; push_cast; ring
    simp only [e1, Int.cast_zero, mul_zero, zero_mul]
    exact t
  have hsh : ∀ (k : ℕ) (a : ℤ), ∑ j ∈ range M, g ((j:ℤ) - k + a) =
      ∑ x ∈ Finset.Ico (a - k) (a - k + M), g x := by
    intro k a
    rw [← range_shift]
    refine sum_congr rfl (fun j _ => ?_)
    congr 1; ring
  have hS : ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) = ∑ x ∈ Finset.Icc (μ - N) (μ + N), g x := by
    refine sum_nbij' (fun l => l + μ) (fun x => x - μ) ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [mem_Icc] at hl ⊢; omega
    · intro l hl; simp only [mem_Icc] at hl ⊢; omega
    · intro l hl; simp
    · intro l hl; simp
    · intro l hl; rfl
  have hB : ∀ k ∈ range M, ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) ≤
      ∑ j ∈ range M, g ((j:ℤ) - k + (μ - N)) + ∑ j ∈ range M, g ((j:ℤ) - k + (μ - N + M))
        + ∑ j ∈ range M, g ((j:ℤ) - k + (μ - N + 2 * M)) := by
    intro k hk
    simp only [mem_range] at hk
    rw [hS, hsh, hsh, hsh, ← sum_union, ← sum_union]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [mem_Icc, mem_union, mem_Ico] at hx ⊢
        omega
      · exact fun _ _ _ => hg0 _
    · refine disjoint_left.mpr ?_
      intro x
      simp only [mem_union, mem_Ico]
      omega
    · refine disjoint_left.mpr ?_
      intro x
      simp only [mem_Ico]
      omega
  have hC : ∀ k ∈ range M, ∑ j ∈ range M, g ((j:ℤ) - k + 0) ≤
      ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g l := by
    intro k hk
    simp only [mem_range] at hk
    rw [hsh]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_Icc, mem_Ico] at hx ⊢
      omega
    · exact fun _ _ _ => hg0 _
  have h1 := sum_le_sum hB
  have h2 := sum_le_sum hC
  rw [sum_const, card_range, nsmul_eq_mul] at h1 h2
  simp only [sum_add_distrib] at h1
  have a1 := hA (μ - N)
  have a2 := hA (μ - N + M)
  have a3 := hA (μ - N + 2 * M)
  have hMpos : (0:ℝ) < (M:ℝ) := by rw [hM]; positivity
  have h3 : (M:ℝ) * ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g (l + μ) ≤
      (M:ℝ) * (3 * ∑ l ∈ Finset.Icc (-(N:ℤ)) N, g l) := by linarith
  exact le_of_mul_le_mul_left h3 hMpos

end OMA.Aux255132

theorem OMA.solution : type_of% @OMA.S_mo_255132.main := by
  refine ⟨3, by norm_num, ?_⟩
  intro N μ F hF hpos hc
  have hF' : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hF
  have hre : ∀ m : ℤ, (OMA.S_mo_255132.c F m).re
      = ∫ x in (0:ℝ)..1, F x * Real.cos (2 * Real.pi * m * x) := by
    intro m
    unfold OMA.S_mo_255132.c
    have hi : IntervalIntegrable (fun x : ℝ => (F x : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))) MeasureTheory.volume 0 1 := by
      exact IntervalIntegrable.mul_continuousOn (f := fun x : ℝ => (F x : ℂ)) ⟨hF'.1.ofReal, hF'.2.ofReal⟩ (by fun_prop)
    have := intervalIntegral.intervalIntegral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    congr 1
    funext x
    rw [Complex.re_ofReal_mul, Complex.exp_re]
    simp
  exact OMA.Aux255132.key F hF' hpos (fun l => (OMA.S_mo_255132.c F l).re) hre (fun m => (hc m).2) N μ
