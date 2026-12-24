import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Classical split of the de la Vallee Poussin zero-free region by character type
(Davenport, Multiplicative Number Theory, Chapter 14).
H1: a primitive complex character (χ ^ 2 ≠ 1) has no zero at all in the region
1 - c / log (d (|t| + 2)) < Re s < 1.
H2: a primitive real character (χ ^ 2 = 1) has no non-real zero in that region.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

/-- Zero-free region for primitive complex characters. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (_ : NeZero d), 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 ≠ 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s ≠ 0

/-- For primitive real characters, zeros in the region lie on the real axis. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (_ : NeZero d), 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s = 0 → s.im = 0

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro d hd hd1 χ hχ s hs hs1 hL
  have hlog : 0 < Real.log ((d : ℝ) * (|s.im| + 2)) := by
    apply Real.log_pos
    have h1d : (1 : ℝ) < d := by exact_mod_cast hd1
    nlinarith [abs_nonneg s.im]
  have hle₁ : min c₁ c₂ / Real.log ((d : ℝ) * (|s.im| + 2)) ≤
      c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    div_le_div_of_nonneg_right (min_le_left _ _) hlog.le
  have hle₂ : min c₁ c₂ / Real.log ((d : ℝ) * (|s.im| + 2)) ≤
      c₂ / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    div_le_div_of_nonneg_right (min_le_right _ _) hlog.le
  by_cases hsq : χ ^ 2 = 1
  · exact ⟨hsq, h2 d hd hd1 χ hχ hsq s (by linarith) hs1 hL⟩
  · exact absurd hL (h1 d hd hd1 χ hχ hsq s (by linarith) hs1)

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
