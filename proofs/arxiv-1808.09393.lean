import OMAStatements.S_arxiv_1808_09393
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_arxiv_1808_09393
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_09393.main := by
  intro N hN β c hc r hr
  have hn : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnm : (N : ℝ) - 1 ≠ 0 := by linarith
  have hnp : (N : ℝ) + 1 ≠ 0 := by linarith
  have hprod : c ^ 4 * (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1)) = 1 := by
    rw [hc]
    field_simp
  have hpoly : (fun s : ℝ => (c * s) ^ 3) = (fun s => c ^ 3 * s ^ 3) := by
    funext s
    ring
  have d1 : deriv (fun s : ℝ => (c * s) ^ 3) =
      (fun s => (3 * c ^ 3) * s ^ 2) := by
    rw [hpoly]
    funext s
    rw [deriv_const_mul_field, deriv_pow_field]
    norm_num
    ring
  have d2 : deriv (deriv (fun s : ℝ => (c * s) ^ 3)) =
      (fun s => (6 * c ^ 3) * s) := by
    rw [d1]
    funext s
    rw [deriv_const_mul_field, deriv_pow_field]
    norm_num
    ring
  have heq : radialLap N (fun s : ℝ => (c * s) ^ 3) =ᶠ[𝓝 r]
      (fun s => (3 * c ^ 3 * ((N : ℝ) + 1)) * s) := by
    filter_upwards [eventually_ne_nhds hr.ne'] with s hs
    unfold radialLap
    rw [d2, d1]
    dsimp
    field_simp
    ring
  have hd : deriv (fun s : ℝ => (3 * c ^ 3 * ((N : ℝ) + 1)) * s) =
      (fun _ => 3 * c ^ 3 * ((N : ℝ) + 1)) := deriv_const_mul_id' _
  unfold radialLap at ⊢
  change (c * r) ^ 2 *
    (deriv (deriv (radialLap N (fun s : ℝ => (c * s) ^ 3))) r +
      ((N : ℝ) - 1) / r * deriv (radialLap N (fun s : ℝ => (c * s) ^ 3)) r) -
      β * (r * c) + (4 * β - 1) / 4 * (c * r) = 0
  rw [heq.deriv.deriv_eq, heq.deriv_eq, hd, deriv_const]
  calc
    _ = (c * r / 4) * (c ^ 4 * (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1)) - 1) := by
      field_simp [hr.ne']
      ring
    _ = 0 := by rw [hprod]; ring
