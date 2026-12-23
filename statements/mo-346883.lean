import Mathlib

/-!
# Smooth direct-limit coordinates on the Graev free group of the interval

Source: https://mathoverflow.net/questions/346883
Question of Mykhailo Zarichnyi (Lviv Scottish Book, volume 3, page 33).
Credit: @EHRobinson

Use 0 as the basepoint. The Graev topology is the finest group topology
making the based generator map continuous. A smooth direct-limit operation
on real coordinate sequences restricts on every finite input stage to a
smooth map into some finite output stage, which may depend on the input stage.
-/

namespace OMA.S_mo_346883

open scoped ContDiff

abbrev Graev := FreeGroup {t : unitInterval // t ≠ 0}

noncomputable def generator (t : unitInterval) : Graev := by
  classical
  exact if ht : t = 0 then 1 else FreeGroup.of ⟨t, ht⟩

noncomputable instance graevTopology : TopologicalSpace Graev :=
  (GroupTopology.coinduced generator).toTopologicalSpace

/-- The union of the coordinate spaces under the zero-padding inclusions. -/
structure RInfinity where
  coord : ℕ → ℝ
  finiteStage : ∃ n, ∀ k, n ≤ k → coord k = 0

abbrev Stage (n : ℕ) := Fin n → ℝ

def inclusion (n : ℕ) (x : Stage n) : RInfinity where
  coord k := if h : k < n then x ⟨k, h⟩ else 0
  finiteStage := ⟨n, fun k hk => dif_neg (Nat.not_lt_of_ge hk)⟩

noncomputable instance limitTopology : TopologicalSpace RInfinity :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (inclusion n) inferInstance

def SmoothUnary (f : RInfinity → RInfinity) : Prop :=
  ∀ n, ∃ (m : ℕ) (g : Stage n → Stage m), ContDiff ℝ ∞ g ∧
    ∀ x, f (inclusion n x) = inclusion m (g x)

def SmoothBinary (f : RInfinity → RInfinity → RInfinity) : Prop :=
  ∀ n k, ∃ (m : ℕ) (g : Stage n × Stage k → Stage m), ContDiff ℝ ∞ g ∧
    ∀ x y, f (inclusion n x) (inclusion k y) = inclusion m (g (x, y))

theorem main :
    ∃ h : Graev ≃ₜ RInfinity,
      SmoothBinary (fun x y => h (h.symm x * h.symm y)) ∧
      SmoothUnary (fun x => h (h.symm x)⁻¹) := by
  sorry

end OMA.S_mo_346883
