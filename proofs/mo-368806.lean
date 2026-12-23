import OMAStatements.S_mo_368806
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by
  intro A _ _ p _ _ n l w
  let T : ℕ → Finset (Fin n → A) := fun k =>
    univ.filter (fun x => ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i)
  have hU : (univ.filter (fun x : Fin n → A => ∃ k ∈ OMA.S_mo_368806.starts n l,
      ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i)) =
      (OMA.S_mo_368806.starts n l).biUnion T := by
    ext x; simp [T]
  have hI : ∀ (S : Finset ℕ) (hS : S.Nonempty),
      S.inf' hS T = Fintype.piFinset (fun j => OMA.S_mo_368806.allowed w S j) := by
    intro S hS
    ext x
    rw [Finset.inf'_eq_inf, Finset.mem_inf, Fintype.mem_piFinset]
    simp only [T, OMA.S_mo_368806.allowed, mem_filter, mem_univ, true_and]
    constructor
    · intro h j k hk i hij
      exact h k hk j i hij
    · intro h k hk j i hij
      exact h j k hk i hij
  rw [hU, Finset.inclusion_exclusion_sum_biUnion]
  rw [← Finset.sum_coe_sort ((OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty))
    (fun S => (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ OMA.S_mo_368806.allowed w S j, p a)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [hI, ← Finset.prod_univ_sum, zsmul_eq_mul]
  push_cast
  rfl
