import Mathlib

/-!
# First-return walks on subgroups

Source: https://mathoverflow.net/questions/234400
Credit: @romechenko

The trace kernel records the first positive return, with its original
probability. Conditioning on return divides by the total first-return mass.
Consequently the restricted ambient Green function is the Green function
of the conditioned walk with this mass as a weight per step.
-/

namespace OMA.S_mo_234400

open Filter
open scoped ENNReal

noncomputable def convolution {G : Type*} [Group G]
    (a b : G → ℝ≥0∞) (y : G) : ℝ≥0∞ :=
  ∑' x : G, a x * b (x⁻¹ * y)

noncomputable def identityMass {G : Type*} [Group G] (y : G) : ℝ≥0∞ := by
  classical
  exact if y = 1 then 1 else 0

noncomputable def walkMass {G : Type*} [Group G] (μ : G → ℝ≥0∞) : ℕ → G → ℝ≥0∞
  | 0 => identityMass
  | n + 1 => convolution μ (walkMass μ n)

def IsWalkLaw {G : Type*} [Group G] (μ : G → ℝ≥0∞) : Prop :=
  (∑' y : G, μ y) = 1 ∧ (Function.support μ).Finite ∧
  (∀ y : G, μ y⁻¹ = μ y) ∧ Subgroup.closure (Function.support μ) = ⊤

/-- First positive return to H at y, with no intervening visits to H. -/
noncomputable def firstReturn {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ, ∑' a : Fin (n + 1) → G,
    if (List.ofFn a).prod = (y : G) ∧
        (∀ j : ℕ, 0 < j → j < n + 1 → ((List.ofFn a).take j).prod ∉ H) then
      ∏ i : Fin (n + 1), μ (a i)
    else 0

noncomputable def returnMass {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' y : H, firstReturn H μ y

noncomputable def conditionedStep {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) : ℝ≥0∞ :=
  firstReturn H μ y / returnMass H μ

abbrev ExampleGroup := Multiplicative (ZMod 2) × FreeGroup (Fin 2)

def exampleSubgroup : Subgroup ExampleGroup :=
  (MonoidHom.snd (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))).ker

/-- Flip a two-state coordinate at every step. In the free group, hold or
take one of its four generator steps, each with probability 1/5. -/
noncomputable def exampleLaw (y : ExampleGroup) : ℝ≥0∞ := by
  classical
  exact if y.1 = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (y.2 = 1 ∨ ∃ i : Fin 2, y.2 = FreeGroup.of i ∨ y.2 = (FreeGroup.of i)⁻¹) then
    1 / 5
  else 0

/-- The restricted Green function is the return-mass-weighted Green function.
The example distinguishes iteration after conditioning on first return from
conditioning at a fixed time. Its conditioned walk is recurrent, although
the ambient walk is transient. -/
theorem main :
    (∀ {G : Type*} [Group G] [Countable G] (H : Subgroup G)
      (μ : G → ℝ≥0∞), IsWalkLaw μ →
      0 < returnMass H μ ∧ returnMass H μ ≤ 1 ∧
      ∀ y : H,
        (∑' n : ℕ, walkMass μ n (y : G)) =
          ∑' n : ℕ, returnMass H μ ^ n * walkMass (conditionedStep H μ) n y) ∧
    (IsWalkLaw exampleLaw ∧ Infinite (ExampleGroup ⧸ exampleSubgroup) ∧
      (∑' n : ℕ, walkMass exampleLaw n 1) ≠ ⊤ ∧
      (∑' n : ℕ, walkMass (conditionedStep exampleSubgroup exampleLaw) n 1) = ⊤ ∧
      Tendsto (fun n : ℕ => walkMass (conditionedStep exampleSubgroup exampleLaw) n 1)
        atTop (nhds (1 / 2 : ℝ≥0∞)) ∧
      ∀ n : ℕ,
        0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) ∧
        walkMass exampleLaw n 1 /
          (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
          (if n % 2 = 0 then 1 else 0)) := by
  sorry

end OMA.S_mo_234400
