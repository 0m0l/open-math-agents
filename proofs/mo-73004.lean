import OMAStatements.S_mo_73004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  refine ⟨fun n hn perms => ?_, fun n => ?_⟩
  · refine ⟨fun _ => 0, fun s => ∑ i, if s i then (1:ℝ) else 0, fun p _ s => rfl,
      fun p _ s => ?_, fun _ => false, fun _ => true, rfl, ?_⟩
    · exact Equiv.sum_comp p (fun i => if s i then (1:ℝ) else 0)
    · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simpa using hn'.symm
  · refine ⟨fun s => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ), fun p hp s => ?_,
      fun reps h => ?_⟩
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · have hu : reps = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro s
        obtain ⟨t, ht, hts⟩ := h s
        have hst : t = s := by
          apply (Fintype.equivFin (Fin n → Bool)).injective
          have hts' : (((Fintype.equivFin (Fin n → Bool) t : ℕ)) : ℝ) =
              ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ) := hts
          exact Fin.ext (by exact_mod_cast hts')
        exact hst ▸ ht
      rw [hu, Finset.card_univ]
      simp
