import OMAStatements.S_mo_489531
import Mathlib

open Set Filter OMA.S_mo_489531
open scoped Topology

private theorem map_solves {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (D : V →L[ℝ] V) (D' : W →L[ℝ] W) (L : V →L[ℝ] W)
    (comm : ∀ x, L (D x) = D' (L x)) {a : V} {u : ℝ → V}
    (h : Solves D a u) : Solves D' (L a) (fun t => L (u t)) :=
  ⟨congrArg L h.1, fun t ht => by
    simpa only [TimeDeriv, Function.comp_def, map_smul, map_sub, map_neg, comm] using
      (L.continuous.tendsto _).comp (h.2 t ht)⟩

theorem OMA.solution : type_of% @OMA.S_mo_489531.main := by
  intro E _ _ _ _ d δ dd H heat unique k a t ht
  exact ⟨unique _ _ _ _ (map_solves _ _ _ (by cases k <;> simp [lap, dd]) (heat k a)) (heat _ _) ht,
    unique _ _ _ _ (map_solves _ _ _ (fun _ => rfl) (heat k a)) (heat _ _) ht⟩
