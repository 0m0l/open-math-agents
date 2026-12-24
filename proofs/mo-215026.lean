import OMAStatements.S_mo_215026
import Mathlib

open MeasureTheory Set
open scoped ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215026.main) := by
  intro h
  have key := h ℝ ℝ ℝ ℝ ℝ ℝ ℝ (fun _ => ⊥) (fun x => x.2)
    (fun y => ⟨univ, id, isOpen_univ, mem_univ _, contMDiffOn_id, fun z _ => by
      refine ⟨?_, ?_⟩
      · rw [mfderiv_id]; exact fun v => ⟨v, rfl⟩
      · rw [mfderiv_id]; exact LinearMap.ker_eq_bot.mpr fun a b hab => hab⟩)
    contMDiff_snd
    (fun x => by
      rw [mfderiv_snd]
      rw [eq_top_iff]
      intro v _
      apply Submodule.mem_sup_left
      exact ⟨(0, v), rfl⟩)
    0
  clear h
  have hset : {s : ℝ | ¬ ∀ m : ℝ, LinearMap.range
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (fun x : ℝ × ℝ => x.2) (x, s)) m).toLinearMap ⊔
            (⊥ : Submodule ℝ ℝ) = ⊤} = univ := by
    ext s
    simp only [mem_setOf_eq, mem_univ, iff_true, not_forall]
    refine ⟨0, ?_⟩
    rw [mfderiv_const]
    simp
    intro hh
    exact (bot_ne_top (α := Submodule ℝ ℝ)) ((sup_idem (⊥ : Submodule ℝ ℝ)).symm.trans hh)
  rw [hset] at key
  simp [chartAt_self_eq] at key
