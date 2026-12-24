import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the Landau-Page zero-free region into its two classical parts.
H1 is the de la Vallee Poussin region: a zero of a primitive L-function of
conductor at most Q in the region can only be a real zero below 1 of a real
character. H2 is Landau's repulsion: two real primitive characters of
conductor at most Q that both have a real zero in the region have the same
conductor. The main theorem picks the exceptional conductor by choice.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- de la Vallee Poussin zero-free region for primitive characters of conductor
-- at most Q: only a real character can have a zero there, and it is real and below 1.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∀ (d : ℕ) [NeZero d], 1 < d → (d : ℝ) ≤ Q →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
            χ.LFunction s = 0 → χ ^ 2 = 1 ∧ s.im = 0 ∧ s.re < 1

-- Landau repulsion: at most one conductor up to Q carries a real primitive
-- character with a real zero in (1 - c / log (2 Q), 1).
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∀ (d₁ : ℕ) [NeZero d₁] (d₂ : ℕ) [NeZero d₂],
        1 < d₁ → 1 < d₂ → (d₁ : ℝ) ≤ Q → (d₂ : ℝ) ≤ Q →
        ∀ (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂),
          χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
          ∀ β₁ β₂ : ℝ, 1 - c / Real.log (2 * Q) < β₁ → β₁ < 1 →
            1 - c / Real.log (2 * Q) < β₂ → β₂ < 1 →
            χ₁.LFunction (β₁ : ℂ) = 0 → χ₂.LFunction (β₂ : ℂ) = 0 → d₁ = d₂

lemma ne_one_of_primitive {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at h1
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨c1, hc1, Z⟩ := h1
  obtain ⟨c2, hc2, L⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro Q hQ
  classical
  set c := min c1 c2 with hcdef
  have hcpos : 0 < c := lt_min hc1 hc2
  have hc1le : c ≤ c1 := min_le_left _ _
  have hc2le : c ≤ c2 := min_le_right _ _
  have hlog2 : 0 < Real.log (2 * Q) := Real.log_pos (by linarith)
  -- E d : d carries an exceptional real primitive character
  let E : ℕ → Prop := fun d => (1 < d ∧ (d : ℝ) ≤ Q) ∧
    ∃ (_ : NeZero d) (χ₀ : DirichletCharacter ℂ d),
      χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
      ∃ β₀ : ℝ, 1 - c / Real.log (2 * Q) < β₀ ∧ β₀ < 1 ∧
        χ₀.LFunction (β₀ : ℂ) = 0
  have key : ∀ (d : ℕ) [NeZero d], 1 < d → (d : ℝ) ≤ Q →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
          χ.LFunction s ≠ 0 ∨ E d := by
    intro d _ hd hdQ χ hχ s hs
    by_cases hL : χ.LFunction s = 0
    · right
      have hlogs : 0 < Real.log (Q * (|s.im| + 2)) :=
        Real.log_pos (by nlinarith [abs_nonneg s.im])
      have hs1 : 1 - c1 / Real.log (Q * (|s.im| + 2)) < s.re := by
        have : c / Real.log (Q * (|s.im| + 2)) ≤ c1 / Real.log (Q * (|s.im| + 2)) :=
          div_le_div_of_nonneg_right hc1le hlogs.le
        linarith
      obtain ⟨hsq, him, hre⟩ := Z Q hQ d hd hdQ χ hχ s hs1 hL
      have hseq : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      refine ⟨⟨hd, hdQ⟩, inferInstance, χ, hχ, ne_one_of_primitive hd χ hχ, hsq, s.re, ?_, hre, ?_⟩
      · have hQ2 : Q * (|s.im| + 2) = 2 * Q := by rw [him]; simp; ring
        rw [hQ2] at hs
        exact hs
      · rw [← hseq]; exact hL
    · left; exact hL
  have hEL : ∀ d₁ d₂ : ℕ, E d₁ → E d₂ → d₁ = d₂ := by
    rintro d₁ d₂ ⟨⟨hd₁, hdQ₁⟩, hn₁, χ₁, hp₁, -, hs₁, β₁, hb₁, hb₁', hz₁⟩
      ⟨⟨hd₂, hdQ₂⟩, hn₂, χ₂, hp₂, -, hs₂, β₂, hb₂, hb₂', hz₂⟩
    have hle : c / Real.log (2 * Q) ≤ c2 / Real.log (2 * Q) :=
      div_le_div_of_nonneg_right hc2le hlog2.le
    exact @L Q hQ d₁ hn₁ d₂ hn₂ hd₁ hd₂ hdQ₁ hdQ₂ χ₁ χ₂ hp₁ hp₂ hs₁ hs₂ β₁ β₂
      (by linarith) hb₁' (by linarith) hb₂' hz₁ hz₂
  by_cases hE : ∃ d, E d
  · obtain ⟨d₀, hd₀⟩ := hE
    obtain ⟨⟨hd₀1, _⟩, hex⟩ := id hd₀
    refine ⟨d₀, Or.inr hex, ?_⟩
    intro d _ hd hdQ hdiv χ hχ s hs
    rcases key d hd hdQ χ hχ s hs with h | h
    · exact h
    · exfalso
      have heq := hEL d₀ d hd₀ h
      rcases hdiv with h' | h'
      · omega
      · exact h' (heq ▸ dvd_refl d₀)
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro d _ hd hdQ _ χ hχ s hs
    rcases key d hd hdQ χ hχ s hs with h | h
    · exact h
    · exact absurd ⟨d, h⟩ hE

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
