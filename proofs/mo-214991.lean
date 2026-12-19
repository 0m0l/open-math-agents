import OMAStatements.S_mo_214991
import Mathlib

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214991.main) := by
  intro h
  obtain ⟨n, P, hP⟩ := h (ℤ × ℤ)
  obtain ⟨x, hx⟩ := (hP (1, 0)).1 (by simp)
  obtain ⟨y, hy⟩ := (hP (0, 1)).1 (by simp)
  have k (f : ℤ × ℤ →+* ℤ) v w (h : f ∘ v = f ∘ w) : f (eval v P) = f (eval w P) := by
    simp only [eval, coe_eval₂Hom, eval₂_comp_left, h]
  refine (hP 0).2 ⟨fun j => ((y j).1, (x j).2), ?_⟩ rfl
  ext
  · exact (k (RingHom.fst ℤ ℤ) _ _ (funext fun j => by cases j using Fin.cases <;> simp)).trans (congrArg _ hy)
  · exact (k (RingHom.snd ℤ ℤ) _ _ (funext fun j => by cases j using Fin.cases <;> simp)).trans (congrArg _ hx)
