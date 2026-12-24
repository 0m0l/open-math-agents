import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Character decomposition of the Landau-Page progression discrepancy. By the
orthogonality of Dirichlet characters, the von Mangoldt sum in a residue class
splits into the principal character part and the nonprincipal character sums.
H1 bounds every nonprincipal character sum (the analytic Landau-Page input).
H2 compares the principal character sum with Chebyshev psi (elementary).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- Landau-Page bound for nonprincipal character sums of the von Mangoldt function,
-- outside at most one exceptional real primitive conductor.
def H1 : Prop :=
  ∃ c₁ c₂ A : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < A ∧
    ∀ᶠ X : ℕ in Filter.atTop,
      ∃ d₀ : ℕ,
        (d₀ = 1 ∨ ∃ (_ : NeZero d₀) (χ₀ : DirichletCharacter ℂ d₀),
          χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
          ∃ β₀ : ℝ, 1 - A / Real.sqrt (Real.log (X : ℝ)) ≤ β₀ ∧ β₀ < 1 ∧
            χ₀.LFunction (β₀ : ℂ) = 0) ∧
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) →
          (d₀ = 1 ∨ ¬ d₀ ∣ q) →
          ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
            ∀ n : ℕ, (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) → n ≤ 3 * X →
              ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤
                (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))

-- The principal character sum differs from Chebyshev psi only by prime powers dividing q.
def H2 : Prop :=
  ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) →
        ∀ n : ℕ, (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) → n ≤ 3 * X →
          |(∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k q),
              ArithmeticFunction.vonMangoldt k) - Chebyshev.psi (n : ℝ)| ≤
            (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))

lemma orth (q : ℕ) [NeZero q] (a n : ℕ) (ha : Nat.Coprime a q) :
    ((q.totient : ℂ) *
      ((∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q))⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q))⁻¹ *
        (χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ))) =
      (if k % q = a % q then (q.totient : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ)
        else 0) := by
    intro k _
    have h1 : (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q))⁻¹ *
        (χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ))) =
        (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q))⁻¹ * χ (k : ZMod q)) *
          (ArithmeticFunction.vonMangoldt k : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    rw [h1, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    have hiff : ((a : ZMod q) = (k : ZMod q)) ↔ k % q = a % q := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact eq_comm
    by_cases hk : k % q = a % q
    · rw [if_pos (hiff.mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk (hiff.mp h)), if_neg hk, zero_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  push_cast
  rfl

lemma principal (q : ℕ) [NeZero q] (a n : ℕ) (ha : Nat.Coprime a q) :
    (1 : DirichletCharacter ℂ q) ((a : ZMod q))⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, (1 : DirichletCharacter ℂ q) (k : ZMod q) *
          (ArithmeticFunction.vonMangoldt k : ℂ) =
      ((∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hinv : IsUnit ((a : ZMod q))⁻¹ :=
    isUnit_iff_exists_inv.mpr ⟨(a : ZMod q), (ZMod.inv_mul_eq_one_of_isUnit hu _).mpr rfl⟩
  rw [MulChar.one_apply hinv, one_mul]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : Nat.Coprime k q
  · rw [if_pos hk, MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hk), one_mul]
  · rw [if_neg hk, MulChar.map_nonunit _ (fun h => hk ((ZMod.isUnit_iff_coprime k q).mp h)),
      zero_mul]

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2
  obtain ⟨c₁, c₂, A, hc₁, hc₁₂, hA, h1ev⟩ := h1
  refine ⟨c₁, c₂, A, hc₁, hc₁₂, hA, ?_⟩
  have hc₂ : 0 < c₂ := lt_trans hc₁ hc₁₂
  filter_upwards [h1ev, h2 c₁ c₂ hc₁ hc₂] with X hX h2X
  obtain ⟨d₀, hd₀, hbound⟩ := hX
  refine ⟨d₀, hd₀, ?_⟩
  intro q hq hqle hdq a ha n hnlo hnhi
  have : NeZero q := ⟨by omega⟩
  set E : ℝ := (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ))) with hE
  have hE0 : 0 ≤ E := by positivity
  set Sa : ℝ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k
  set P : ℝ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k q),
    ArithmeticFunction.vonMangoldt k
  set ψn : ℝ := Chebyshev.psi (n : ℝ)
  set f : DirichletCharacter ℂ q → ℂ := fun χ => χ ((a : ZMod q))⁻¹ *
    ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)
  set R : ℂ := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, f χ
  have hsplit : ((q.totient : ℂ) * (Sa : ℂ)) = (P : ℂ) + R := by
    rw [orth q a n ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    rw [principal q a n ha]
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = (q.totient : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hR : ‖R‖ ≤ (q.totient : ℝ) * E := by
    have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖f χ‖ ≤ E := by
      intro χ hχ
      have hne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
      have hb := hbound q hq hqle hdq χ hne n hnlo hnhi
      have hχa : ‖χ ((a : ZMod q))⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      calc ‖f χ‖ = ‖χ ((a : ZMod q))⁻¹‖ *
            ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ :=
            norm_mul _ _
        _ ≤ 1 * E := mul_le_mul hχa hb (norm_nonneg _) zero_le_one
        _ = E := one_mul E
    calc ‖R‖ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖f χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, E :=
          Finset.sum_le_sum hterm
      _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) * E := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) * E := by
          apply mul_le_mul_of_nonneg_right _ hE0
          exact_mod_cast Finset.card_erase_le
      _ = (q.totient : ℝ) * E := by rw [hcard]
  have hP : |P - ψn| ≤ E := h2X q hq hqle n hnlo hnhi
  have hkey : (((q.totient : ℝ) * Sa - ψn : ℝ) : ℂ) = ((P - ψn : ℝ) : ℂ) + R := by
    push_cast
    rw [hsplit]
    ring
  have hnorm : |(q.totient : ℝ) * Sa - ψn| ≤ E + (q.totient : ℝ) * E := by
    have := congrArg (fun z : ℂ => ‖z‖) hkey
    simp only [Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    calc ‖((P - ψn : ℝ) : ℂ) + R‖ ≤ ‖((P - ψn : ℝ) : ℂ)‖ + ‖R‖ := norm_add_le _ _
      _ = |P - ψn| + ‖R‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ E + (q.totient : ℝ) * E := add_le_add hP hR
  have hdiv : Sa - ψn / (q.totient : ℝ) = ((q.totient : ℝ) * Sa - ψn) / (q.totient : ℝ) := by
    field_simp
  change |Sa - ψn / (q.totient : ℝ)| ≤ 2 * (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))
  rw [hdiv, abs_div, abs_of_pos hφpos, div_le_iff₀ hφpos]
  have h2E : 2 * (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ))) = 2 * E := by
    rw [hE]; ring
  rw [h2E]
  nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hφ1)]

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1
