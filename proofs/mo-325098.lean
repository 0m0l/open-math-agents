import OMAStatements.S_mo_325098
import Mathlib.Topology.Separation.Basic

theorem OMA.solution : type_of% @OMA.S_mo_325098.main := by
  refine ⟨fun x _ => x 0, continuous_pi fun _ => continuous_apply 0, ?_, ?_⟩
  · have : Finite (Set.range fun (x : ℕ → Bool) (_ : ℕ) => x 0) :=
      ((Set.finite_range fun (b : Bool) (_ : ℕ) => b).subset
        (Set.range_comp_subset_range (fun x : ℕ → Bool => x 0) _)).to_subtype
    exact fun U _ => isOpen_discrete _
  · intro h
    refine Set.infinite_univ ((h 0).subset fun i _ => ?_)
    exact ⟨fun _ => false, fun k => decide (k = 0), fun k hk => by simp [hk], by simp⟩
