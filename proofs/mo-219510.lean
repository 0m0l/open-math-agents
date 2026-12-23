import OMAStatements.S_mo_219510
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

set_option synthInstance.maxHeartbeats 400000 in
open CommRing in
theorem OMA.solution : type_of% @OMA.S_mo_219510.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _ L
  have h1 : Algebra.FiniteType k (A ⊗[k] B) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing k _
  have h2 : IsNoetherianRing (FractionRing (A ⊗[k] B)) :=
    IsLocalization.isNoetherianRing (nonZeroDivisors (A ⊗[k] B)) _ inferInstance
  have h3 : Finite (MaximalSpectrum (FractionRing (A ⊗[k] B))) := inferInstance
  have h4 : Subsingleton (Pic (FractionRing (A ⊗[k] B))) := inferInstance
  have hL : L ∈ relPic (A ⊗[k] B) (FractionRing (A ⊗[k] B)) := by
    rw [relPic_eq_top]; trivial
  rw [← Submodule.range_unitsToPic] at hL
  obtain ⟨D, hD⟩ := hL
  exact ⟨D, hD⟩
