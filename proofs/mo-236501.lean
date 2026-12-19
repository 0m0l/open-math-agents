import OMAStatements.S_mo_236501
import Mathlib


open OMA.S_mo_236501 in
theorem disc236 (R : W → W → Prop) (hR : Intrinsic R) (a b : Index) :
    onIndices R a b ↔ a = b := by
  obtain ⟨hrefl, htrans, hanti, hconj⟩ := hR
  have hc : ∀ x, conjugate (reflection x) = reflection (x + 1) := by decide
  have hmem : ∀ x, reflection x ∈ refls := by decide
  have hinj : Function.Injective reflection := by decide
  have h3 : ∀ x : Index, x + 1 + 1 + 1 = x := by decide
  have hne : ∀ x y : Index, x ≠ y → y = x + 1 ∨ y = x + 1 + 1 := by decide
  have hne1 : ∀ x : Index, x ≠ x + 1 := by decide
  have hne2 : ∀ x : Index, x ≠ x + 1 + 1 := by decide
  have step : ∀ x y, R (reflection x) (reflection y) → R (reflection (x + 1)) (reflection (y + 1)) := by
    intro x y h
    have := hconj _ (hmem x) _ (hmem y) h
    rwa [hc, hc] at this
  constructor
  · intro h
    by_contra hab
    unfold onIndices at h
    have s1 := step _ _ h
    have s2 := step _ _ s1
    rcases hne a b hab with rfl | rfl
    · rw [h3] at s2
      have := htrans _ (hmem _) _ (hmem _) _ (hmem _) s1 s2
      exact hne1 a (hinj (hanti _ (hmem _) _ (hmem _) h this))
    · rw [h3] at s1 s2
      have := htrans _ (hmem _) _ (hmem _) _ (hmem _) s2 s1
      exact hne2 a (hinj (hanti _ (hmem _) _ (hmem _) h this))
  · rintro rfl
    exact hrefl _ (hmem a)

open OMA.S_mo_236501 in
theorem OMA.solution : type_of% @OMA.S_mo_236501.main := by
  have h4 : ∀ i j, onIndices labeled i j ↔ rootLE i j := by decide
  refine ⟨by decide, ?_, ?_, h4, ?_⟩
  · intro R hR
    have hEq : onIndices R = fun a b => a = b := by
      funext a b; exact propext (disc236 R hR a b)
    unfold idealCount
    rw [hEq]
    have : ∀ s : Finset Index, Ideal (fun a b => a = b) s := by
      intro s a b hab hb; rw [hab]; exact hb
    have h8 : (@ideals (fun a b : Index => a = b) (fun a b => instDecidableEqFin 3 a b)).card = 8 := by
      decide
    convert h8
  · have h : (ideals rootLE).card = 5 := by decide
    unfold idealCount
    convert h
  · intro h
    have h1 := (disc236 labeled h 0 2).mp ((h4 0 2).mpr (by decide))
    exact absurd h1 (by decide)
