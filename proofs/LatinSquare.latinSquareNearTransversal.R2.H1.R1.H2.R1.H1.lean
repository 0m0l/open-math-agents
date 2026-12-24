import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1

-- Credit: @pankajarm, following the construction in @MBimrose's PR #288263.
-- Discard the row indexed by the identity, and transport the complete mapping
-- to a bijection between rows and columns using the given isotopy.

open Finset

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1.H1 := by
  classical
  rintro n T _ _ ⟨G, inst, f, g, h, hT, σ, hσ⟩
  let col : Fin n ≃ Fin n := (f.trans σ).trans g.symm
  let cell : Fin n → Fin n × Fin n := fun i => (i, col i)
  have hinj : Function.Injective cell := fun _ _ e => congrArg Prod.fst e
  have symbol (i : Fin n) : h (T.mat i (col i)) = f i * σ (f i) := by
    rw [hT]
    simp [col]
  let rows := (univ : Finset (Fin n)).erase (f.symm 1)
  refine ⟨rows.image cell, ?_, ?_, ?_, ?_⟩
  · unfold rows
    rw [card_image_of_injective _ hinj,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    intro e
    exact Subtype.ext (congrArg cell (show i = j from e))
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    intro e
    exact Subtype.ext (congrArg cell (col.injective (show col i = col j from e)))
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    intro e
    have he := congrArg h (show T.mat i (col i) = T.mat j (col j) from e)
    rw [symbol, symbol] at he
    exact Subtype.ext (congrArg cell (f.injective (hσ he)))
