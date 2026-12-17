import FormalConjectures.ErdosProblems.«949»
import Mathlib.SetTheory.Cardinal.Regular

open Set Cardinal
open scoped Cardinal Pointwise

namespace OMA.R_Erdos949_erdos_949_R3

-- A counterexample must be covered by translates of its red set using a
-- single rational subspace of cardinality strictly below the continuum.
def H1 : Prop :=
  ∀ S : Set ℝ, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) →
    (∀ A : Set ℝ, A ⊆ Sᶜ → (∀ a ∈ A, ∀ b ∈ A, a+b ∉ S) → #A < 𝔠) →
    ∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H, x+h ∈ S

-- The regular-cardinal subspace result gives witnesses at every
-- uncountable regular size up to the continuum.
def H2 : Prop :=
  ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) →
    (∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H, x+h ∈ S) →
    (∀ d : ℝ, #({z : ℝ | z-d ∈ S ∧ z+d ∈ S ∧ z ∉ S} : Set ℝ) < 𝔠) →
    ∀ k : Cardinal.{0}, ℵ₀ < k → k.IsRegular → k ≤ 𝔠 →
      ∃ A ⊆ Sᶜ, k ≤ #A ∧ A + A ⊆ Sᶜ

-- At singular continuum, the remaining question is simultaneous
-- attainment once all smaller uncountable regular sizes are available.
def H3 : Prop :=
  ¬ (𝔠 : Cardinal.{0}).IsRegular →
  ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) →
    (∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H, x+h ∈ S) →
    (∀ d : ℝ, #({z : ℝ | z-d ∈ S ∧ z+d ∈ S ∧ z ∉ S} : Set ℝ) < 𝔠) →
    (∀ k : Cardinal.{0}, ℵ₀ < k → k.IsRegular → k < 𝔠 →
      ∃ B ⊆ Sᶜ, k ≤ #B ∧ B + B ⊆ Sᶜ) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

theorem main : H1 → H2 → H3 → type_of% @Erdos949.erdos_949 := by
  intro ht hr hl S hs
  classical
  by_contra hn
  have small (A : Set ℝ) (hA : A ⊆ Sᶜ) (hp : ∀ a ∈ A, ∀ b ∈ A, a+b ∉ S) : #A < 𝔠 := by
    apply lt_of_le_of_ne (by simpa only [← mk_real] using mk_set_le A)
    intro he
    exact hn ⟨A,hA,he,Set.add_subset_iff.mpr hp⟩
  obtain hempty | hne := S.eq_empty_or_nonempty
  · subst S
    exact hn ⟨univ,by simp,by simp,by simp⟩
  have hH := ht S hne hs small
  have herr (d : ℝ) : #({z : ℝ | z-d ∈ S ∧ z+d ∈ S ∧ z ∉ S} : Set ℝ) < 𝔠 := by
    apply small
    · intro a ha
      exact ha.2.2
    · intro a ha b hb
      have h := hs _ ha.1 _ hb.2.1
      convert h using 1; ring
  by_cases hreg : (𝔠 : Cardinal.{0}).IsRegular
  · obtain ⟨A,hA,ha,hp⟩ := hr S hs hH herr 𝔠 aleph0_lt_continuum hreg le_rfl
    exact (small A hA (Set.add_subset_iff.mp hp)).not_ge ha
  · apply hn
    exact hl hreg S hs hH herr (fun k h₀ hk hlt => hr S hs hH herr k h₀ hk hlt.le)

end OMA.R_Erdos949_erdos_949_R3
