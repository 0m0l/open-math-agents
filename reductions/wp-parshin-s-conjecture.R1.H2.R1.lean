import OMAReductions.R_wp_parshin_s_conjecture_R1

namespace OMA.R_wp_parshin_s_conjecture_R1_H2_R1

open AlgebraicGeometry OMA.S_wp_parshin_s_conjecture

/-- Surface case of Parshin's conjecture: rational higher Chow exactness for smooth projective
algebraic surfaces (`topologicalKrullDim X = 2`) over finite fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Nonempty X → topologicalKrullDim X = (2 : WithBot ℕ∞) →
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
      0 ≤ r + (n + 1 : ℤ) → a ≠ 0 →
      SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) →
      ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w

/-- Higher-dimensional Parshin conjecture: rational higher Chow exactness for smooth projective
varieties of Krull dimension at least `3` over finite fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Nonempty X → (3 : WithBot ℕ∞) ≤ topologicalKrullDim X →
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
      0 ≤ r + (n + 1 : ℤ) → a ≠ 0 →
      SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) →
      ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w

theorem main : H1 → H2 → OMA.R_wp_parshin_s_conjecture_R1.H2 := by
  intro hSurf hHigh K _ _ X f hne hdim2 hsm hproj r n a hnn ha0 hsupp hbdry
  by_cases h2 : topologicalKrullDim X = (2 : WithBot ℕ∞)
  · exact hSurf K X f hne h2 hsm hproj r n a hnn ha0 hsupp hbdry
  · have h3 : (3 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
      cases hd : topologicalKrullDim X with
      | bot =>
        rw [hd] at hdim2
        exact absurd hdim2 (by decide)
      | coe d =>
        cases d with
        | top => simp
        | coe m =>
          rw [hd] at hdim2 h2
          have hm2 : 2 ≤ m := by
            have h' : ((2 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := WithBot.coe_le_coe.mp hdim2
            exact Nat.cast_le.mp h'
          have hm_ne : m ≠ 2 := by
            intro hm
            subst hm
            exact h2 rfl
          have hm3 : 3 ≤ m := by omega
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hm3)
    exact hHigh K X f hne h3 hsm hproj r n a hnn ha0 hsupp hbdry

end OMA.R_wp_parshin_s_conjecture_R1_H2_R1
