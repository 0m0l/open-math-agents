import OMAStatements.S_mo_321121
import Mathlib
open Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321121.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 3 !![1, 2, -2; 1, 1, 1; 2, 2, 1] 0 1 (by simp [Fin.forall_fin_succ]) (fun x hx => ⟨0,
    tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨3, fun k hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have := hx m; have := hx (m + 1); have := hx (m + 2)
      simp [Finset.sum_filter, Fin.sum_univ_three, Fin.forall_fin_succ, add_assoc] at *
      funext i; fin_cases i <;> simp <;> linarith⟩)⟩) (fun k => ![2 ^ k, -2 ^ k, 0]) (fun k i => by
      fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_three, pow_succ] <;> ring)
  exact not_tendsto_nhds_of_tendsto_atTop (by simpa using tendsto_pow_atTop_atTop_of_one_lt one_lt_two) _ (tendsto_pi_nhds.1 hy 0)
