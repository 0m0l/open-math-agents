import OMAStatements.S_mo_451241
import Mathlib
open OMA.S_mo_451241

theorem k {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (p : X) (h : SigmaProd p ≃ₜ ℚ × X) : False := by
  let t (N : ℕ) (x : ℕ → X) : SigmaProd p := ⟨fun n => if n < N then x n else p, N, fun _ h => if_neg h.not_gt⟩
  have : PreconnectedSpace (SigmaProd p) := ⟨by
    convert isPreconnected_iUnion (s := fun N => Set.range (t N)) ⟨⟨_, 0, fun _ _ => rfl⟩, Set.mem_iInter.2 fun N => ⟨fun _ => p, by simp [t]⟩⟩
      fun N => isPreconnected_range (f := t N) ((continuous_pi fun n => by split_ifs <;> fun_prop).subtype_mk _)
    exact (Set.iUnion_eq_univ_iff.2 fun ⟨x, N, hN⟩ => ⟨N, x, Subtype.ext (funext fun n => by simp only [t]; split_ifs with h; rfl; exact (hN n (not_lt.1 h)).symm)⟩).symm⟩
  exact zero_ne_one ((isPreconnected_range (continuous_fst.comp h.continuous)).subsingleton ⟨h.symm (0, p), by simp⟩ ⟨h.symm (1, p), by simp⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451241.main) := by
  rintro (⟨p, ⟨h⟩⟩ | ⟨p, ⟨h⟩⟩) <;> exact k p h
