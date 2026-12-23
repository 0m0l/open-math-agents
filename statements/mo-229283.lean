import Mathlib

/-!
# Analogue of Bass's Lemma 2.4 on when inverse images of free modules are free

Source: https://mathoverflow.net/questions/229283
Credit: @marcusbuffett
-/

namespace OMA.S_mo_229283

open scoped BigOperators

open scoped Pointwise

def liftSpan {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    {m : ℕ} (u : Fin m → P) : Submodule R P := Submodule.span R (Set.range u)

/-- Lifts of a basis generate exactly when their span is saturated. The
spanning hypothesis on the images follows from the quotient-ring basis,
since the scalar action on P/xP factors through R/(x). -/
theorem main : ∀ {R P : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (x : R) (m : ℕ) (u : Fin m → P), Prime x →
    Submodule.span R (Set.range (fun i => (Ideal.span {x} • (⊤ : Submodule R P)).mkQ (u i))) = ⊤ →
    let C : Submodule R P := liftSpan u
    (C = ⊤ ↔ ∀ (r : R) (p : P), r ≠ 0 → r • p ∈ C → p ∈ C) ∧
    (C = ⊤ ↔ ∃ (ι : Type) (f : (P ⧸ C) →ₗ[R] (ι →₀ R)), Function.Injective f) := by
  sorry

end OMA.S_mo_229283
