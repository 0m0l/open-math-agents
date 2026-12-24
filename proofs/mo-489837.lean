import OMAStatements.S_mo_489837
import Mathlib
open OMA.S_mo_489837

theorem OMA.solution : type_of% @OMA.S_mo_489837.main := by
  classical
  intro A _ I _ X _ _ η h
  let e := η 1
  let ev : (X →ₗ[A] X) →ₗ[A] X := LinearMap.applyₗ e
  have hinj : Function.Injective ev := by
    intro f g he
    have hh : g.comp η = f.comp η := LinearMap.ext_ring he.symm
    obtain ⟨k, _, hk⟩ := h.2 X h.1 (f.comp η)
    grind
  have hsur : Function.Surjective ev := by
    intro x
    let g : A →ₗ[A] X := (LinearMap.id : A →ₗ[A] A).smulRight x
    obtain ⟨f, hf, _⟩ := h.2 X h.1 g
    refine ⟨f, ?_⟩
    change f (η 1) = x
    simpa [g] using LinearMap.congr_fun hf 1
  let m := (LinearEquiv.ofBijective ev ⟨hinj, hsur⟩).symm.toLinearMap
  have right (x : X) : m x e = x := (LinearEquiv.ofBijective ev ⟨hinj, hsur⟩).apply_symm_apply x
  have un : m e = LinearMap.id := hinj (right e)
  refine ⟨m, fun x => by change m e x = x; rw [un]; rfl, ?_, ?_⟩
  · intro x y
    have eq : m x = m.flip x := by aesop
    simp_all
  · intro x y z
    have eq : m (m x y) = (m x).comp (m y) := by aesop
    simp_all
