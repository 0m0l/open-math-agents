import OMAReductions.R_oeis_a000961_R2_H2_R1
import Mathlib

/-!
Step oeis-a000961.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a000961.R2.H2.R1 (the mass bound `n ≤ b`).

For a finite set `T` of positive integers with `n = ∏ r`, `a = ∏ (r - 1)` and
`s = ∑_r ∏_{q ≠ r} q`, the claim is `n ≤ a + s`. Dividing by `n`, this is the
Weierstrass product inequality `∏ (1 - 1/r) ≥ 1 - ∑ 1/r`.

Proof by induction on `T`. The empty set gives `1 ≤ 1 + 0`. Inserting a new
element `p ≥ 1` replaces `n, a, s` by `p n, (p - 1) a, n + p s`, and
`(p - 1) a + n + p s - p n = (p - 1) (a + s - n) + s ≥ 0`
because `p - 1 ≥ 0`, `a + s - n ≥ 0` (induction hypothesis) and `s ≥ 0`.
Primality and oddness of the elements are not needed, only `1 ≤ r`.
-/

namespace OMA.A961R2H2R1H2Proof

open Finset

/-- The sum of the products over all elements but one, after inserting a new element `p`
(the same computation as `dsi` in the proof of step oeis-a000961.R2.H1). -/
theorem sum_erase_prod_insert (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    (∑ r ∈ insert p s, ∏ a ∈ (insert p s).erase r, (a : ℤ)) =
      (∏ a ∈ s, (a : ℤ)) + p * ∑ r ∈ s, ∏ a ∈ s.erase r, (a : ℤ) := by
  rw [sum_insert hp, erase_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have ne : p ≠ r := fun e => hp (e.symm ▸ hr)
  rw [erase_insert_of_ne ne, prod_insert (fun h => hp (mem_of_mem_erase h))]

/-- The Weierstrass product inequality with denominators cleared: for a finite set `T` of
positive integers, `∏ r ≤ ∏ (r - 1) + ∑_r ∏_{q ≠ r} q` in `ℤ`. -/
theorem prod_le_prod_sub_one_add_sum (T : Finset ℕ) (hT : ∀ r ∈ T, 1 ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have ih' := ih (fun r hr => hT r (mem_insert_of_mem hr))
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hT p (mem_insert_self p s)
    have hsum : 0 ≤ ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) :=
      sum_nonneg fun r _ => prod_nonneg fun q _ => by positivity
    have key := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr ih')
    rw [prod_insert hp, prod_insert hp, sum_erase_prod_insert s p hp]
    nlinarith [key, hsum, ih', hp1]

end OMA.A961R2H2R1H2Proof

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hT
  exact OMA.A961R2H2R1H2Proof.prod_le_prod_sub_one_add_sum T
    (fun r hr => (hT r hr).1.one_lt.le)
