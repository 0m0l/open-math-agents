import OMAStatements.S_mo_338437

/-!
# Reduce distinguished toggling to a rigidity question for irregular colorings

Failure to toggle the root means that a single Boolean function of the satellite
pattern determines its color in every congruent copy. The first hypothesis
extracts necessary geometric and regularity constraints from such a recovery rule.
In particular one radius and one positive outer-measure bound work simultaneously
for all nonempty disagreements with relative isometries. The second hypothesis
rules out recovery under those additional constraints.
-/

namespace OMA.R_mo_338437_R1

open OMA.S_mo_338437
open Set MeasureTheory
open scoped ENNReal symmDiff

/-- A nonconstant coloring with a recovery rule must be irregular, and every
nonempty disagreement with an isometry must obey a common local lower bound. -/
def H1 : Prop :=
  ∀ (S : Set Plane), S.Finite → ∀ s ∈ S, ∀ (A : Set Plane),
    A.Nonempty → Aᶜ.Nonempty →
    (∃ F : Set ↥(S \ {s}) → Prop,
      ∀ e : Plane ≃ᵢ Plane, e s ∈ A ↔ F {z | e z.val ∈ A}) →
    ¬ NullMeasurableSet A volume ∧ ¬ BaireMeasurableSet A ∧
      ∃ (c : ℝ≥0∞) (r : ℝ), 0 < c ∧ 0 < r ∧
        ∀ (g : Plane ≃ᵢ Plane) (x : Plane), x ∈ A ∆ (g ⁻¹' A) →
          c ≤ volume ((A ∆ (g ⁻¹' A)) ∩ Metric.ball x r)

/-- The outstanding case is to exclude Boolean recovery for irregular colorings
whose disagreements satisfy the given uniform geometric constraint. -/
def H2 : Prop :=
  ∀ (S : Set Plane), S.Finite → ∀ s ∈ S, ∀ (A : Set Plane),
    A.Nonempty → Aᶜ.Nonempty → ¬ NullMeasurableSet A volume → ¬ BaireMeasurableSet A →
    (∃ (c : ℝ≥0∞) (r : ℝ), 0 < c ∧ 0 < r ∧
      ∀ (g : Plane ≃ᵢ Plane) (x : Plane), x ∈ A ∆ (g ⁻¹' A) →
        c ≤ volume ((A ∆ (g ⁻¹' A)) ∩ Metric.ball x r)) →
    ¬ ∃ F : Set ↥(S \ {s}) → Prop,
      ∀ e : Plane ≃ᵢ Plane, e s ∈ A ↔ F {z | e z.val ∈ A}

private theorem recover_of_no_toggle {S A : Set Plane} {s : Plane} (hs : s ∈ S)
    (h : ¬ ∃ e₁ e₂ : Plane ≃ᵢ Plane,
      (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) = {s}) :
    ∃ F : Set ↥(S \ {s}) → Prop,
      ∀ e : Plane ≃ᵢ Plane, e s ∈ A ↔ F {z | e z.val ∈ A} := by
  classical
  let F := fun p : Set ↥(S \ {s}) ↦
    ∃ e : Plane ≃ᵢ Plane, e s ∈ A ∧ {z : ↥(S \ {s}) | e z.val ∈ A} = p
  refine ⟨F, fun e ↦ ⟨fun he ↦ ⟨e, he, rfl⟩, ?_⟩⟩
  rintro ⟨e', he', hp⟩
  by_contra he
  apply h
  refine ⟨e', e, ?_⟩
  ext z
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hz : z = s
  · subst z
    simp [hs, he', he]
  · by_cases hS : z ∈ S
    · have hzs : z ∈ S \ {s} := ⟨hS, by simpa using hz⟩
      have heq : e' z ∈ A ↔ e z ∈ A := Set.ext_iff.mp hp ⟨z, hzs⟩
      simp only [hS, true_and, hz]
      tauto
    · simp [hS, hz]

theorem main : H1 → H2 → type_of% @OMA.S_mo_338437.main := by
  classical
  intro h₁ h₂ S hS s hs A hvol hvolc
  have hA : A.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hvol
  have hAc : Aᶜ.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hvolc
  by_contra hbad
  have hRule := recover_of_no_toggle hs hbad
  obtain ⟨hn, hb, hD⟩ := h₁ S hS s hs A hA hAc hRule
  exact h₂ S hS s hs A hA hAc hn hb hD hRule

end OMA.R_mo_338437_R1
