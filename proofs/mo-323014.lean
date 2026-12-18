import OMAStatements.S_mo_323014
import Mathlib
open OMA.S_mo_323014
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323014.main) := by
  intro h
  obtain ⟨E, F, _, _, _, _, -, hF, L, -⟩ := h 1 (Sn 1 → ℤ) (permRep _ _) ⟨1, LinearMap.pi fun _ => LinearMap.id, LinearMap.proj 0, by intros; rfl, by intros; rfl, by intros; rfl⟩
  have : IsEmpty F := ⟨fun f => hF f (by ext g; simp [Subsingleton.elim g 1])⟩
  simpa using congrFun (congrArg Prod.fst (L.injective (Subsingleton.elim (L (1, 0)) (L 0)))) 1
