import OMAStatements.S_mo_398253
import Mathlib

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_398253.main := by
  classical
  intro F _ V _ _ _ k α ha hd
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega : 0 < Module.finrank F V)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let T : V →ₗ[F] (Fin k → F) := LinearMap.pi fun i => α i u
  have hr := T.finrank_range_add_finrank_ker
  have hb := Submodule.finrank_le (LinearMap.range T)
  simp at hb
  have hs := finrank_span_singleton (K := F) hu
  have hn : ¬ LinearMap.ker T ≤ F ∙ u := by
    intro h
    have := Submodule.finrank_mono h
    omega
  obtain ⟨v, hv, hvs⟩ := Set.not_subset.mp hn
  have huv (i) : α i u v = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  have hvu (i) : α i v u = 0 := by
    have h := ha i (u + v)
    simpa [map_add, ha, huv] using h
  let W := Submodule.span F ({u,v} : Set V)
  refine ⟨W, ?_, ?_⟩
  · have he : W = (F ∙ u) ⊔ (F ∙ v) := by simp [W, Submodule.span_insert]
    have hv0 : v ≠ 0 := by rintro rfl; exact hvs (zero_mem _)
    have hlt : F ∙ u < W := by
      rw [he]; apply lt_of_le_of_ne le_sup_left
      intro h; apply hvs; rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hl := Submodule.finrank_lt_finrank_of_lt hlt
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ u) (F ∙ v)
    rw [← he, hs, finrank_span_singleton hv0] at hh
    omega
  · intro i x hx y hy
    have aux (a b : V) (hab : α i a b = 0) (hac : α i a v = 0) (hb' : b = u) : α i a y = 0 := by
      subst b
      induction hy using Submodule.span_induction with
      | mem z hz => rcases hz with h | h <;> simp_all
      | zero => simp
      | add a b _ _ h j => simp [map_add,h,j]
      | smul r a _ h => simp [h]
    induction hx using Submodule.span_induction with
    | mem z hz => rcases hz with h | h
                  · subst z; exact aux u u (ha i u) (huv i) rfl
                  · have he : z = v := h; subst z; exact aux v u (hvu i) (ha i v) rfl
    | zero => simp
    | add a b _ _ h j => simp [map_add,h,j]
    | smul r a _ h => simp [h]
