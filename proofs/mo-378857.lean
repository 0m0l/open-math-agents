import OMAStatements.S_mo_378857
import Mathlib

open Matrix OMA.S_mo_378857

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  classical
  refine ⟨fun ι R _ _ _ U => ?_, ⟨!![2, 2; -2, 2], by decide, ?_, by decide⟩⟩
  · have h1 : U.permanent = ∑ σ : Equiv.Perm ι, ∏ j, U (σ j) j := by
      rw [Matrix.permanent]
    rw [h1, matchings]
    convert (Finset.sum_filter_of_ne (s := Finset.univ) (f := fun σ : Equiv.Perm ι => ∏ j, U (σ j) j)
      (p := fun σ => ∀ j, U (σ j) j ≠ 0) ?_).symm
    intro σ _ hne j hj
    exact hne (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  · rw [matchings]; convert (by decide : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 2) => ∀ j, (!![2, 2; -2, 2] : Matrix (Fin 2) (Fin 2) (ZMod 7)) (σ j) j ≠ 0)).card = 2)
