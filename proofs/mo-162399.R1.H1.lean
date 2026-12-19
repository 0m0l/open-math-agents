import OMAReductions.R_mo_162399_R1
import Mathlib

/-!
MathOverflow 162399. Write a product of transfer matrices as `[[p, q], [r, s]]`. Multiplying on
the left by `transfer t` with `|t| > 2` turns the first column `(p, r)` into `(t p - r, p)`, so the
inequality `|p| ≥ |r| + 1` (true for the identity) is preserved; multiplying on the right turns the
first row `(p, q)` into `(p t + q, -p)`, so `|p| ≥ |q| + 1` is preserved as well. For a nonempty
product `transfer t * P` the trace is `t p - r + q`, and
`|t p - r + q| ≥ |t| |p| - |r| - |q| > 2 |p| - |r| - |q| ≥ 2`.
-/

namespace OMA.MO162399

open OMA.S_mo_162399 Matrix

lemma transfer_mul (t : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    transfer t * P = !![t * P 0 0 - P 1 0, t * P 0 1 - P 1 1; P 0 0, P 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mul_transfer (t : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    P * transfer t = !![P 0 0 * t + P 0 1, -P 0 0; P 1 0 * t + P 1 1, -P 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer, Matrix.mul_apply, Fin.sum_univ_two]

private lemma grow (t p q : ℂ) (ht : 2 < ‖t‖) (hp : ‖q‖ + 1 ≤ ‖p‖) :
    ‖p‖ + 1 ≤ ‖t * p - q‖ := by
  have h := norm_sub_norm_le (t * p) q
  rw [norm_mul] at h
  nlinarith [norm_nonneg p, norm_nonneg q]

/-- First column: `|p| ≥ |r| + 1`. -/
lemma col (ts : List ℂ) (h : ∀ t ∈ ts, 2 < ‖t‖) :
    ‖transferProduct ts 1 0‖ + 1 ≤ ‖transferProduct ts 0 0‖ := by
  induction ts with
  | nil => simp [transferProduct]
  | cons t ts ih =>
    have ht : 2 < ‖t‖ := h t (List.mem_cons_self)
    have ih' := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have e : transferProduct (t :: ts) = transfer t * transferProduct ts := by
      simp [transferProduct]
    rw [e, transfer_mul]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact grow t _ _ ht ih'

/-- First row: `|p| ≥ |q| + 1`. -/
lemma row (ts : List ℂ) (h : ∀ t ∈ ts, 2 < ‖t‖) :
    ‖transferProduct ts 0 1‖ + 1 ≤ ‖transferProduct ts 0 0‖ := by
  induction ts using List.reverseRecOn with
  | nil => simp [transferProduct]
  | append_singleton ts t ih =>
    have ht : 2 < ‖t‖ := h t (by simp)
    have ih' := ih (fun s hs => h s (by simp [hs]))
    have e : transferProduct (ts ++ [t]) = transferProduct ts * transfer t := by
      simp [transferProduct]
    rw [e, mul_transfer]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg]
    simpa only [mul_comm t, sub_neg_eq_add] using
      grow t (transferProduct ts 0 0) (-transferProduct ts 0 1) ht (by simpa using ih')

end OMA.MO162399

open OMA.S_mo_162399 OMA.MO162399 Matrix in
theorem vend_root_main : type_of% @OMA.S_mo_162399.main := by
  constructor
  · intro t
    simp [transfer, Matrix.det_fin_two]
  · intro ts hne hts
    obtain ⟨t, ts', rfl⟩ := List.exists_cons_of_ne_nil hne
    have ht : 2 < ‖t‖ := hts t (List.mem_cons_self)
    have hrest : ∀ s ∈ ts', 2 < ‖s‖ := fun s hs => hts s (List.mem_cons_of_mem _ hs)
    let P := transferProduct ts'
    have hc : ‖P 1 0‖ + 1 ≤ ‖P 0 0‖ := col ts' hrest
    have hr : ‖P 0 1‖ + 1 ≤ ‖P 0 0‖ := row ts' hrest
    change 2 < ‖(transfer t * P).trace‖
    rw [transfer_mul, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h1 := norm_sub_norm_le (t * P 0 0) (P 1 0 - P 0 1)
    rw [norm_mul] at h1
    have h2 := norm_sub_le (P 1 0) (P 0 1)
    rw [show t * P 0 0 - P 1 0 + P 0 1 = t * P 0 0 - (P 1 0 - P 0 1) by ring]
    nlinarith [norm_nonneg (P 1 0), norm_nonneg (P 0 1)]

-- Step H1 of the merged reduction reductions/mo-162399.R1.lean: conjunct 1 of 2 of the
-- root statement; the vendored root above proves the whole conjunction.
theorem OMA.solution : OMA.R_mo_162399_R1.H1 := by
  unfold OMA.R_mo_162399_R1.H1
  exact vend_root_main.1
