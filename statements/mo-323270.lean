import Mathlib

/-! # Finite-dimensionality of global sections of holomorphic vector bundles on CP^n
Source: https://mathoverflow.net/questions/323270

A holomorphic vector bundle of rank `r` over `CP^n` is represented by holomorphic
transition maps `g i j` on the standard `(n + 1)` affine charts `U_i ≃ ℂ^n`
satisfying the cocycle condition. We state that the `ℂ`-vector space of global
holomorphic sections is finite-dimensional.
-/
namespace OMA.S_mo_323270

def liftChart (n : ℕ) (i : Fin (n + 1)) (x : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  i.insertNth (α := fun _ => ℂ) 1 x

noncomputable def chartTransition (n : ℕ) (i j : Fin (n + 1)) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun m => liftChart n i x (j.succAbove m) / liftChart n i x j

noncomputable def globalSections (n r : ℕ)
    (g : Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))) :
    Submodule ℂ (Fin (n + 1) → (Fin n → ℂ) → (Fin r → ℂ)) where
  carrier := { s | (∀ i, Differentiable ℂ (s i)) ∧
    ∀ i j x, liftChart n i x j ≠ 0 → s j (chartTransition n i j x) = g i j x (s i x) }
  add_mem' ha hb := ⟨fun i => (ha.1 i).add (hb.1 i), fun i j x hx => by
    simp [Pi.add_apply, ha.2 i j x hx, hb.2 i j x hx]⟩
  zero_mem' := ⟨fun _ => differentiable_const 0, fun i j x _ => by simp⟩
  smul_mem' c _ ha := ⟨fun i => (ha.1 i).const_smul c, fun i j x hx => by
    simp [Pi.smul_apply, ha.2 i j x hx]⟩

theorem main :
    ∀ (n r : ℕ)
      (g : Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))),
      (∀ i j, DifferentiableOn ℂ (g i j) { x | liftChart n i x j ≠ 0 }) →
      (∀ i x, g i i x = ContinuousLinearMap.id ℂ (Fin r → ℂ)) →
      (∀ i j k x, liftChart n i x j ≠ 0 → liftChart n i x k ≠ 0 →
        g i k x = (g j k (chartTransition n i j x)).comp (g i j x)) →
      FiniteDimensional ℂ (globalSections n r g) := by
  sorry

end OMA.S_mo_323270
