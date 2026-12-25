import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-! A coloring extension for the triangle-free branch of Reed’s conjecture. -/
-- Credit: @pankajarm
open SimpleGraph Finset
open scoped BigOperators ENat

/-- A coloring of the deleted graph omits some color on the neighbors
of a vertex whose degree is smaller than the palette. -/
private theorem extendLow {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V)
    (h : G.edegree v < k) (hc : (G.induce ({v}ᶜ : Set V)).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨C⟩ := hc
  let _ := Fintype.ofFinite (G.neighborSet v)
  have hcard : Fintype.card (G.neighborSet v) < Fintype.card (Fin k) := by
    rw [Fintype.card_fin, ← ENat.natCast_lt_natCast, Set.coe_fintypeCard]
    exact h
  let f : G.neighborSet v → Fin k :=
    fun w => C ⟨w.val, (show G.Adj v w.val from w.property).ne.symm⟩
  have hmiss : ¬ Function.Surjective f :=
    fun hs => hcard.not_ge (Fintype.card_le_of_surjective f hs)
  obtain ⟨c, hfree⟩ := not_forall.mp hmiss
  let paint : V → Fin k := fun w => if hw : w = v then c else C ⟨w, hw⟩
  refine ⟨Coloring.mk paint ?_⟩
  intro a b hab
  dsimp only [paint]
  by_cases ha : a = v
  · subst a
    rw [dif_pos rfl, dif_neg hab.ne.symm]
    exact fun he => hfree ⟨⟨b, hab⟩, he.symm⟩
  rw [dif_neg ha]
  by_cases hb : b = v
  · subst b
    rw [dif_pos rfl]
    exact fun he => hfree ⟨⟨a, hab.symm⟩, he⟩
  rw [dif_neg hb]
  exact C.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1.H1 :=
  @extendLow
