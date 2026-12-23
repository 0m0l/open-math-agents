import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the de la Vallee Poussin zero-free region by the type of the character.
H1: a non-real primitive character of conductor d has no zero in the strip
1 - c / log (d (|t| + 2)) < Re s < 1 (the classical 3-4-1 argument).
H2: a real primitive character of conductor d has no non-real zero in the same
strip (zeros there are real). The main theorem uses the Mathlib nonvanishing of
L-functions on Re s ≥ 1 and the monotonicity of the strip in the conductor
bound Q ≥ d.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- Zero-free strip for non-real primitive characters.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d], 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s ≠ 0

-- Zeros of real primitive characters in the strip are real.
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d], 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s = 0 → s.im = 0

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- Shrinking the strip: Q ≥ d and c ≤ c₁ give the d-strip with constant c₁.
lemma strip {c c₁ Q : ℝ} (hc₁ : 0 < c₁) (hcc : c ≤ c₁) {d : ℕ} (hd : 1 < d)
    (hdQ : (d : ℝ) ≤ Q) (s : ℂ) (hs : 1 - c / Real.log (Q * (|s.im| + 2)) < s.re) :
    1 - c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re := by
  have hdpos : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ht : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hA : 1 < (d : ℝ) * (|s.im| + 2) := by nlinarith
  have hAB : (d : ℝ) * (|s.im| + 2) ≤ Q * (|s.im| + 2) :=
    mul_le_mul_of_nonneg_right hdQ (by linarith)
  have hlA : 0 < Real.log ((d : ℝ) * (|s.im| + 2)) := Real.log_pos hA
  have hlAB : Real.log ((d : ℝ) * (|s.im| + 2)) ≤ Real.log (Q * (|s.im| + 2)) :=
    Real.log_le_log (by linarith) hAB
  have hlQ : 0 < Real.log (Q * (|s.im| + 2)) := lt_of_lt_of_le hlA hlAB
  have hstep : c₁ / Real.log (Q * (|s.im| + 2)) ≤ c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    div_le_div_of_nonneg_left hc₁.le hlA hlAB
  have hstep2 : c / Real.log (Q * (|s.im| + 2)) ≤ c₁ / Real.log (Q * (|s.im| + 2)) :=
    div_le_div_of_nonneg_right hcc hlQ.le
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨c₁, hc₁, hz1⟩ ⟨c₂, hc₂, hz2⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro Q _ d _ hd hdQ χ hχ s hs hL
  have hre1 : s.re < 1 := by
    by_contra hge
    push_neg at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (prim_ne_one hd χ hχ)) hge hL
  by_cases hsq : χ ^ 2 = 1
  · exact ⟨hsq, hz2 d hd χ hχ hsq s (strip hc₂ (min_le_right _ _) hd hdQ s hs) hre1 hL, hre1⟩
  · exact absurd hL (hz1 d hd χ hχ hsq s (strip hc₁ (min_le_left _ _) hd hdQ s hs) hre1)

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
