import OMAStatements.S_mo_42850
import Mathlib

open OMA.S_mo_42850

private lemma constant_min (a b x : Plane) (hx : fits (n := 1) (fun _ => a) (fun _ => b) (fun _ => x)) :
    minimax (n := 1) (fun _ => a) (fun _ => b) ((fun _ => x), 0) := by
  refine ⟨⟨hx, ?_⟩, ?_⟩
  · intro i; simp [edgeLength]
  · intro p t ht
    exact (dist_nonneg).trans (ht.2 0)

private lemma const_fit (a b : Plane) : fits (n := 1) (fun _ => a) (fun _ => b) (fun _ => a) ∧ fits (n := 1) (fun _ => a) (fun _ => b) (fun _ => b) := by
  constructor
  · intro i; exact ⟨0, by simp, by simp⟩
  · intro i; exact ⟨1, by simp, by simp⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro H
  obtain ⟨b, hb⟩ := exists_ne (0 : Plane)
  obtain ⟨hf, hg⟩ := const_fit 0 b
  have h := H 1 (by decide) (fun _ => 0) (fun _ => b) (by intro i hi hj; fin_cases i <;> contradiction)
  obtain ⟨q, _, hu⟩ := h.mpr ⟨(fun _ => 0), 0, hf, by intro i; simp [edgeLength], by
    intro p hp i; exact le_antisymm (hp.2 i) dist_nonneg⟩
  have he := (hu _ (constant_min 0 b b hg)).trans (hu _ (constant_min 0 b 0 hf)).symm
  exact hb (congrArg (fun u : (Fin 2 → Plane) × ℝ => u.1 0) he)
