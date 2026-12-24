import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Classical split of the Landau-Page zero-free region.
H1 is the de la Vallee Poussin zero-free region for one primitive character
of conductor d: a zero in the strip 1 - c / log (d (|t| + 2)) < Re s < 1 can
only be a real zero of a real character.
H2 is Landau's repulsion theorem: two real primitive characters of different
conductors at most Q cannot both have a real zero above 1 - c / log (2 Q).
The proof picks the exceptional conductor d₀ (if any), uses the Mathlib
nonvanishing of L-functions on Re s ≥ 1, and the monotonicity of the region in
the conductor.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- de la Vallee Poussin zero-free region for a single primitive character:
-- zeros close to the line Re s = 1 are real zeros of real characters.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (_ : NeZero d), 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s = 0 → χ ^ 2 = 1 ∧ s.im = 0

-- Landau repulsion: real primitive characters of different conductors at most Q
-- cannot both have a real zero above 1 - c / log (2 Q).
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∀ (d₁ d₂ : ℕ) (_ : NeZero d₁) (_ : NeZero d₂), 1 < d₁ → 1 < d₂ →
        (d₁ : ℝ) ≤ Q → (d₂ : ℝ) ≤ Q → d₁ ≠ d₂ →
        ∀ (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂),
          χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
          ∀ β₁ β₂ : ℝ, β₁ < 1 → β₂ < 1 →
            χ₁.LFunction (β₁ : ℂ) = 0 → χ₂.LFunction (β₂ : ℂ) = 0 →
            β₁ ≤ 1 - c / Real.log (2 * Q) ∨ β₂ ≤ 1 - c / Real.log (2 * Q)

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

lemma zero_real {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hz : ∀ (d : ℕ) (_ : NeZero d), 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 1 - c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s = 0 → χ ^ 2 = 1 ∧ s.im = 0)
    {c : ℝ} (hcc : c ≤ c₁) (Q : ℝ) (d : ℕ) (hNZ : NeZero d) (hd : 1 < d)
    (hdQ : (d : ℝ) ≤ Q) (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs : 1 - c / Real.log (Q * (|s.im| + 2)) < s.re) (hL : χ.LFunction s = 0) :
    χ ^ 2 = 1 ∧ χ.LFunction (s.re : ℂ) = 0 ∧
      1 - c / Real.log (2 * Q) < s.re ∧ s.re < 1 := by
  have hre1 : s.re < 1 := by
    by_contra hge
    push_neg at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (prim_ne_one hd χ hχ)) hge hL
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
  obtain ⟨hsq, him⟩ := hz d hNZ hd χ hχ s (by linarith) hre1 hL
  have hsre : ((s.re : ℝ) : ℂ) = s := Complex.ext (by simp) (by simp [him])
  refine ⟨hsq, by rw [hsre]; exact hL, ?_, hre1⟩
  rw [him, abs_zero, zero_add, mul_comm] at hs
  exact hs

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨c₁, hc₁, hz⟩ ⟨c₂, hc₂, hl⟩
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  refine ⟨min c₁ c₂, hc, fun Q hQ => ?_⟩
  by_cases hex : ∃ (d : ℕ) (_ : NeZero d), 1 < d ∧ (d : ℝ) ≤ Q ∧
      ∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧ χ ^ 2 = 1 ∧
        ∃ β : ℝ, 1 - min c₁ c₂ / Real.log (2 * Q) < β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0
  · obtain ⟨d₀, hNZ, hd₀1, hd₀Q, χ₀, hp, hsq, β₀, hβlo, hβlt, hL⟩ := hex
    refine ⟨d₀, Or.inr ⟨hNZ, χ₀, hp, prim_ne_one hd₀1 χ₀ hp, hsq, β₀, hβlo, hβlt, hL⟩, ?_⟩
    intro d hd hd1 hdQ hdd χ hχ s hs hLs
    obtain ⟨hsq', hL', hlo, hlt⟩ :=
      zero_real hc₁ hz (min_le_left _ _) Q d hd hd1 hdQ χ hχ s hs hLs
    have hne : d₀ ≠ d := by
      rintro rfl
      rcases hdd with h | h
      · omega
      · exact h dvd_rfl
    have hlog : 0 < Real.log (2 * Q) := Real.log_pos (by linarith)
    have hcc : min c₁ c₂ / Real.log (2 * Q) ≤ c₂ / Real.log (2 * Q) :=
      div_le_div_of_nonneg_right (min_le_right _ _) hlog.le
    rcases hl Q hQ d₀ d hNZ hd hd₀1 hd1 hd₀Q hdQ hne χ₀ χ hp hχ hsq hsq' β₀ s.re
        hβlt hlt hL hL' with h | h <;> linarith
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro d hd hd1 hdQ _ χ hχ s hs hLs
    obtain ⟨hsq', hL', hlo, hlt⟩ :=
      zero_real hc₁ hz (min_le_left _ _) Q d hd hd1 hdQ χ hχ s hs hLs
    exact hex ⟨d, hd, hd1, hdQ, χ, hχ, hsq', s.re, hlo, hlt, hL'⟩

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1
