import Mathlib

/-!
# Existence of an invariant distribution on a punctured p-adic space
Source: https://mathoverflow.net/questions/279930

Question 1 asks whether there is an invariant distribution on the punctured space whose
restriction to the locus with all three coordinates nonzero is nonzero. There is one:
pull the test function back to the two orbits `z = x*y` and `z = 2*x*y` and integrate the
difference of the two pullbacks against multiplicative Haar measure in `(x,y)`. The two
orbital integrals cannot be taken separately (each can diverge for a test function that is
nonzero near a point such as `(1,0,0)`); the difference of the pullbacks vanishes near the
coordinate axes, so its integral converges. A test function on the punctured space is identified with its extension
by zero to the whole space. Invariance is under `(x,y,z) ↦ (a*x,b*y,(a*b)*z)` for all
nonzero `a,b`, and a test function supported where all coordinates are nonzero witnesses
nonzero restriction. The question about possible supports and Question 1′ about extending
an additive-character density remain open in this formalization. The page has no answer.
-/

namespace OMA.S_mo_279930

abbrev Space (F : Type*) := F × F × F

def testFunctions (Y : Type*) [TopologicalSpace Y] (excluded : Set Y) :
    Submodule ℂ (LocallyConstant Y ℂ) where
  carrier := {f | HasCompactSupport (f : Y → ℂ) ∧ ∀ x ∈ excluded, f x = 0}
  zero_mem' := by
    refine ⟨?_, fun x _ => rfl⟩
    exact HasCompactSupport.zero
  add_mem' := by
    rintro f g ⟨hf, hf₀⟩ ⟨hg, hg₀⟩
    exact ⟨hf.add hg, fun x hx => by simp [hf₀ x hx, hg₀ x hx]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf₀⟩
    refine ⟨?_, ?_⟩
    · change HasCompactSupport ((fun _ : Y => c) • (f : Y → ℂ))
      exact hf.smul_left
    · intro x hx
      change c * f x = 0
      rw [hf₀ x hx, mul_zero]

abbrev PuncturedTests (F : Type*) [Field F] [TopologicalSpace F] :=
  testFunctions (Space F) ({0} : Set (Space F))

def scale {F : Type*} [Field F] (a b : Fˣ) (v : Space F) : Space F :=
  (a.val * v.1, b.val * v.2.1, (a.val * b.val) * v.2.2)

theorem main :
    ∀ (F : Type) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
      [IsNonarchimedeanLocalField F],
    ∃ T : PuncturedTests F →ₗ[ℂ] ℂ,
      (∀ (a b : Fˣ) (f g : PuncturedTests F),
        (∀ v, (g : LocallyConstant (Space F) ℂ) v =
          (f : LocallyConstant (Space F) ℂ) (scale a b v)) → T g = T f) ∧
      ∃ f : PuncturedTests F,
        Function.support ((f : LocallyConstant (Space F) ℂ) : Space F → ℂ) ⊆
          {v | v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0} ∧ T f ≠ 0 := by
  sorry

end OMA.S_mo_279930
