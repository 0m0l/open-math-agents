import OMAStatements.S_mo_218180
import Mathlib

namespace OMA.Aux218180
open OMA.S_mo_218180

theorem run_of_not_mem {V : Type} [DecidableEq V] (hidden : V) :
    ∀ t : QueryTree V, hidden ∉ t.misses.1 → t.run hidden = t.misses.2
  | .answer v, _ => rfl
  | .query v hit miss, h => by
    have h' : v ≠ hidden ∧ hidden ∉ miss.misses.1 := by
      simp only [QueryTree.misses, List.mem_cons, not_or] at h
      exact ⟨fun e => h.1 e.symm, h.2⟩
    simp only [QueryTree.run, QueryTree.misses, if_neg h'.1]
    exact run_of_not_mem hidden miss h'.2

end OMA.Aux218180

open OMA.S_mo_218180 OMA.Aux218180 in
theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  constructor
  · intro v
    constructor
    · have hobj : objective v = fun x => dist x (vertex v) := by
        funext x
        simp [objective, dist_eq_norm]
      rw [hobj]
      exact convexOn_dist (vertex v) convex_univ
    · intro w
      by_cases hwv : w = v
      · subst hwv
        simp [objective]
      · rw [if_neg hwv]
        obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
          by_contra h
          push_neg at h
          exact hwv (funext h)
        unfold objective
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
          intro j
          simp only [Pi.sub_apply, vertex]
          cases w j <;> cases v j <;> norm_num [Real.norm_eq_abs]
        · have h := norm_le_pi_norm (vertex w - vertex v) i
          have h2 : ‖(vertex w - vertex v) i‖ = 2 := by
            simp only [Pi.sub_apply, vertex]
            rcases hw : w i with _ | _ <;> rcases hv : v i with _ | _ <;>
              simp [hw, hv] at hi ⊢ <;> norm_num [Real.norm_eq_abs]
          linarith
  · intro t ht
    have hcov : ∀ v : Fin n → Bool, v ∈ insert t.misses.2 t.misses.1.toFinset := by
      intro v
      by_cases hv : v ∈ t.misses.1
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)
      · have h := run_of_not_mem v t hv
        rw [ht v] at h
        rw [h]
        exact Finset.mem_insert_self _ _
    have hcard : Fintype.card (Fin n → Bool) ≤ (insert t.misses.2 t.misses.1.toFinset).card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (fun v _ => hcov v)
    have h1 := Finset.card_insert_le t.misses.2 t.misses.1.toFinset
    have h2 := List.toFinset_card_le t.misses.1
    have h3 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    omega
