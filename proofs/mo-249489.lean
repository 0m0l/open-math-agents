import OMAStatements.S_mo_249489
import Mathlib

/-!
Put `r_k = f (E^[k+1] x) / f (E^[k] x)`. Then `f (E^[n] x) / l ^ n = f x * ∏_{k<n} (r_k / l)`, and
`‖r_k / l - 1‖ = ‖r_k - l‖ / ‖l‖` is summable, so the infinite product of the nonzero factors
`1 + (r_k / l - 1)` converges to a nonzero limit. Take `ψ x = f x * ∏' k, r_k / l`. The sequence
for `E x` is `l` times the shifted sequence for `x`, so uniqueness of limits gives `ψ (E x) = l ψ x`.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_249489.main := by
  intro X E f l hl hf hs
  have hu : ∀ x, Summable (fun k : ℕ => ‖f (E^[k + 1] x) / f (E^[k] x) / l - 1‖) := by
    intro x
    refine ((hs x).div_const ‖l‖).congr (fun k => ?_)
    rw [← norm_div, sub_div, div_self hl]
  have hseq : ∀ x n, f (E^[n] x) / l ^ n =
      f x * ∏ k ∈ Finset.range n, (1 + (f (E^[k + 1] x) / f (E^[k] x) / l - 1)) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih, add_sub_cancel]
      have h1 := hf (E^[n] x)
      have h2 := pow_ne_zero n hl
      field_simp
      ring
  have hT : ∀ x, Tendsto (fun n : ℕ => f (E^[n] x) / l ^ n) atTop
      (nhds (f x * ∏' k : ℕ, (1 + (f (E^[k + 1] x) / f (E^[k] x) / l - 1)))) := by
    intro x
    have hm := multipliable_one_add_of_summable (hu x)
    exact (hm.hasProd.tendsto_prod_nat.const_mul (f x)).congr (fun n => (hseq x n).symm)
  have hne : ∀ x, f x * ∏' k : ℕ, (1 + (f (E^[k + 1] x) / f (E^[k] x) / l - 1)) ≠ 0 := by
    intro x
    refine mul_ne_zero (hf x) (tprod_one_add_ne_zero_of_summable (fun k => ?_) (hu x))
    rw [add_sub_cancel]
    exact div_ne_zero (div_ne_zero (hf _) (hf _)) hl
  refine ⟨fun x => f x * ∏' k : ℕ, (1 + (f (E^[k + 1] x) / f (E^[k] x) / l - 1)),
    fun x => ⟨hne x, hT x⟩, fun x => ?_⟩
  refine tendsto_nhds_unique (hT (E x))
    (Tendsto.congr (fun n => ?_) (((tendsto_add_atTop_iff_nat 1).2 (hT x)).const_mul l))
  show l * (f (E^[n + 1] x) / l ^ (n + 1)) = f (E^[n] (E x)) / l ^ n
  rw [show E^[n] (E x) = E^[n + 1] x from (Function.iterate_succ_apply E n x).symm]
  have h2 := pow_ne_zero n hl
  field_simp
  ring
