import FormalConjectures.Wikipedia.LeinsterGroup

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/LeinsterGroup.cyclic_of_perfect_is_leinster.lean (via LTS Wiki)
-- Based on the kernel bijection of savioxavier and subsequent contributors.
open Nat IsMulCommutative

theorem OMA.solution : type_of% @LeinsterGroup.cyclic_of_perfect_is_leinster := by
  intro G _ _ _ h
  change _ = _
  rw [← (perfect_iff_sum_divisors_eq_two_mul h.2).1 h]
  -- The order map has inverse d ↦ ker (x ↦ x ^ d). Rewrite its cardinality
  -- before simp unfolds the kernel, using divisibility in each direction.
  refine Finset.sum_nbij' (Nat.card ·.1) (fun d ↦ ⟨(powMonoidHom d).ker, inferInstance⟩)
    ?_ ?_ (fun H _ ↦ Subtype.ext (.symm (Subgroup.eq_of_le_of_card_ge ?_ ?_))) ?_ ?_ <;>
    simp +contextual [mem_divisors, ← card_eq_fintype_card, Subgroup.card_subgroup_dvd_card,
      ↓IsCyclic.card_powMonoidHom_ker G, gcd_eq_right, NeZero.ne]
  exact fun _ hx ↦ orderOf_dvd_iff_pow_eq_one.1 (H.1.orderOf_dvd_natCard hx)
