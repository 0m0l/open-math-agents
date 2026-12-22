import Mathlib

/-! # h-principle for pairs
Source: https://mathoverflow.net/questions/316932
-/
namespace OMA.S_mo_316932

def Joins (H : ℂ × Set.Icc (0 : ℝ) 1 → ℂ) (f g : ℂ → ℂ) : Prop :=
  Continuous H ∧ (∀ x, H (x, ⟨0, by simp⟩) = f x) ∧
    (∀ x, H (x, ⟨1, by simp⟩) = g x)

def strip : Set ℂ := {z | |z.im| < 1}
def realAxis : Set ℂ := Set.range Complex.ofReal

/-- The absolute h-principle holds for the complex plane, but it does not
imply the relative h-principle, even for an open strip and the real axis
(both real submanifolds of the complex plane). -/
theorem main :
    (∀ f : ℂ → ℂ, Continuous f → ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∃ H, Joins H f g) ∧
    (∃ f : ℂ → ℂ, Continuous f ∧ f '' strip = realAxis ∧
      ¬ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∃ H, Joins H f g ∧
        ∀ s, (fun x => H (x, s)) '' strip = realAxis) := by
  sorry

end OMA.S_mo_316932
