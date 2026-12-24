import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction to primitive characters. Every nonprincipal character modulo q is
induced by a primitive character modulo its conductor d, with d dividing q,
1 < d, and d ≤ q. H1 is the Landau-Page bound for primitive characters only
(with a factor one half). H2 is the elementary comparison: the von Mangoldt sums
of a character and of its primitive character differ only on the prime powers
whose prime divides q.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- Landau-Page bound for primitive nonprincipal characters of conductor d,
-- outside at most one exceptional real primitive conductor d₀.
def H1 : Prop :=
  ∃ c₁ c₂ A : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < A ∧
    ∀ᶠ X : ℕ in Filter.atTop,
      ∃ d₀ : ℕ,
        (d₀ = 1 ∨ ∃ (_ : NeZero d₀) (χ₀ : DirichletCharacter ℂ d₀),
          χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
          ∃ β₀ : ℝ, 1 - A / Real.sqrt (Real.log (X : ℝ)) ≤ β₀ ∧ β₀ < 1 ∧
            χ₀.LFunction (β₀ : ℂ) = 0) ∧
        ∀ d : ℕ, 1 < d → (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) →
          (d₀ = 1 ∨ ¬ d₀ ∣ d) →
          ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
            ∀ n : ℕ, (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) → n ≤ 3 * X →
              ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤
                (n : ℝ) / 2 * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))

-- A character and its primitive character have von Mangoldt sums that differ by
-- at most the prime powers of primes dividing q (elementary, polylogarithmic).
def H2 : Prop :=
  ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) →
        ∀ χ : DirichletCharacter ℂ q,
          ∀ n : ℕ, (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) → n ≤ 3 * X →
            ‖(∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) -
              ∑ k ∈ Finset.Icc 1 n, χ.primitiveCharacter (k : ZMod χ.conductor) *
                (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤
              (n : ℝ) / 2 * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨c₁, c₂, A, hc₁, hc₁₂, hA, h1ev⟩ := h1
  refine ⟨c₁, c₂, A, hc₁, hc₁₂, hA, ?_⟩
  have hc₂ : 0 < c₂ := lt_trans hc₁ hc₁₂
  filter_upwards [h1ev, h2 c₁ c₂ hc₁ hc₂] with X hX h2X
  obtain ⟨d₀, hd₀, hbound⟩ := hX
  refine ⟨d₀, hd₀, ?_⟩
  intro q hq hqle hdq χ hχ n hnlo hnhi
  have : NeZero q := ⟨by omega⟩
  have hdvd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hd0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have hd1 : χ.conductor ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)
  have hdgt : 1 < χ.conductor := by omega
  have hdle : χ.conductor ≤ q := Nat.le_of_dvd (by omega) hdvd
  have hdleR : (χ.conductor : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) :=
    le_trans (by exact_mod_cast hdle) hqle
  have hd₀d : d₀ = 1 ∨ ¬ d₀ ∣ χ.conductor := by
    rcases hdq with h | h
    · exact Or.inl h
    · exact Or.inr fun h' => h (h'.trans hdvd)
  have hP := hbound χ.conductor hdgt hdleR hd₀d χ.primitiveCharacter
    (DirichletCharacter.primitiveCharacter_isPrimitive χ) n hnlo hnhi
  have hD := h2X q hq hqle χ n hnlo hnhi
  set a : ℂ := ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)
  set b : ℂ := ∑ k ∈ Finset.Icc 1 n, χ.primitiveCharacter (k : ZMod χ.conductor) *
    (ArithmeticFunction.vonMangoldt k : ℂ)
  set E : ℝ := Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))
  calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ (n : ℝ) / 2 * E + (n : ℝ) / 2 * E := add_le_add hD hP
    _ = (n : ℝ) * E := by ring

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1
