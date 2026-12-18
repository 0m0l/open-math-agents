import OMAStatements.S_arxiv_1808_09393
import Mathlib

open OMA.S_arxiv_1808_09393

private lemma d1 (c : ℝ) : deriv (fun s : ℝ => (c * s) ^ 3) = fun s => 3 * c ^ 3 * s ^ 2 := by
  funext s
  have : (fun s : ℝ => (c * s) ^ 3) = fun s => c ^ 3 * s ^ 3 := by funext s; ring
  rw [this, deriv_const_mul_field']
  beta_reduce
  rw [deriv_pow_field]
  push_cast
  ring

private lemma d2 (c : ℝ) : deriv (fun s : ℝ => 3 * c ^ 3 * s ^ 2) = fun s => 6 * c ^ 3 * s := by
  funext s
  rw [deriv_const_mul_field']
  beta_reduce
  rw [deriv_pow_field]
  push_cast
  ring

private lemma lapF (N : ℕ) (c : ℝ) :
    radialLap N (fun s => (c * s) ^ 3) = fun s => 3 * c ^ 3 * ((N : ℝ) + 1) * s := by
  funext s
  simp only [radialLap, d1, d2]
  rcases eq_or_ne s 0 with h | h
  · subst h; simp
  · field_simp
    ring

private lemma lin (k : ℝ) : deriv (fun s : ℝ => k * s) = fun _ => k := by
  funext s
  rw [deriv_const_mul_field']
  beta_reduce
  rw [deriv_id'']
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_09393.main := by
  intro N hN β c hc r hr
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hr0 : r ≠ 0 := hr.ne'
  have hd : (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1)) ≠ 0 := by
    have : (0 : ℝ) < 12 * ((N : ℝ) - 1) * ((N : ℝ) + 1) := by
      apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    exact this.ne'
  have key : radialLap N (radialLap N (fun s => (c * s) ^ 3)) r =
      ((N : ℝ) - 1) / r * (3 * c ^ 3 * ((N : ℝ) + 1)) := by
    rw [lapF]
    simp only [radialLap, lin, deriv_const]
    simp
  rw [key]
  have hc' : c ^ 4 * (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1)) = 1 := by
    rw [hc, one_div, inv_mul_cancel₀ hd]
  have e : (c * r) ^ 2 * (((N : ℝ) - 1) / r * (3 * c ^ 3 * ((N : ℝ) + 1))) =
      c ^ 2 * r * ((N : ℝ) - 1) * (3 * c ^ 3 * ((N : ℝ) + 1)) := by
    field_simp
  rw [e]
  linear_combination (c * r / 4) * hc'
