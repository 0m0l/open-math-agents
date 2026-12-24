import Mathlib

/-! # Linear interpolation in weighted Sobolev spaces
https://mathoverflow.net/questions/180292

Use the one-dimensional integral Taylor representation of a function with locally
integrable second weak derivative k, based at an interior point b. -/
namespace OMA.S_mo_180292
open MeasureTheory Set
noncomputable def W (a : ℝ) (f : ℝ → ℝ) : Prop := ∃ b ∈ Ioo 0 a, ∃ u v : ℝ, ∃ k : ℝ → ℝ,
  MemLp f 2 (volume.restrict (Ioo 0 a)) ∧
  MemLp (fun x => x * (v + ∫ t in b..x, k t)) 2 (volume.restrict (Ioo 0 a)) ∧
  MemLp (fun x => x * k x) 2 (volume.restrict (Ioo 0 a)) ∧
  ∀ᵐ x ∂volume.restrict (Ioo 0 a), f x = u + (x-b)*v + ∫ t in b..x, (x-t)*k t

theorem main : ∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, W a f → ∃ F : ℝ → ℝ,
  ContinuousOn F (Icc 0 a) ∧ f =ᵐ[volume.restrict (Ioo 0 a)] F := by sorry
end OMA.S_mo_180292
