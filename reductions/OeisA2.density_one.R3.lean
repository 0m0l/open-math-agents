import FormalConjectures.OEIS.«2»
import Mathlib

/-! Half density follows from control by the parity of the count of twos
and cancellation in the resulting sign sequence. -/

-- Credit: @mrnavrc

namespace OMA.R_OeisA2_density_one_R3

open scoped BigOperators

/-- Every prefix discrepancy is controlled by a shorter prefix parity sum. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ m ≤ b,
    |2 * ((({n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b).ncard : ℕ) : ℤ) - (b : ℤ)| ≤
      |∑ j ∈ Finset.range m, (-1 : ℤ) ^
        ((Finset.range j).filter (fun i => OeisA2.a (i + 1) = 2)).card| + 10

/-- The sign determined by the number of preceding twos has sublinear partial sums.
The constant absorbs the initial segment for each choice of slope. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ m : ℕ,
    ((k : ℤ) + 1) * |∑ j ∈ Finset.range m, (-1 : ℤ) ^
      ((Finset.range j).filter (fun i => OeisA2.a (i + 1) = 2)).card| ≤ (m : ℤ) + C

-- The conversion from integer discrepancy to partial density adapts the proof
-- of OeisA2.density_one.R2.H1 by @PhantasticUniverse, pull request 211374.
theorem main : H1 → H2 → type_of% @OeisA2.density_one := by
  intro hprefix hcancel
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC⟩ := hcancel k
  refine ⟨C + 10 * (k + 1) + 1, fun b hb => ?_⟩
  obtain ⟨m, hm, hprefix⟩ := hprefix b
  set c : ℕ := ({n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b).ncard
  have hthreshold : (C : ℤ) + 10 * ((k : ℤ) + 1) + 1 ≤ (b : ℤ) := by
    exact_mod_cast hb
  have hmb : (m : ℤ) ≤ b := by exact_mod_cast hm
  have hbound := mul_le_mul_of_nonneg_left hprefix (show 0 ≤ (k : ℤ) + 1 by positivity)
  have hint : ((k : ℤ) + 1) * |2 * (c : ℤ) - (b : ℤ)| < 2 * (b : ℤ) := by
    change ((k : ℤ) + 1) * |2 * (c : ℤ) - (b : ℤ)| ≤ _ at hbound
    rw [mul_add] at hbound
    linarith [hC m]
  have hreal : ((k : ℝ) + 1) * |2 * (c : ℝ) - (b : ℝ)| < 2 * (b : ℝ) := by
    have hcast : ((((k : ℤ) + 1) * |2 * (c : ℤ) - (b : ℤ)| : ℤ) : ℝ) <
        ((2 * (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast hint
    push_cast at hcast
    exact hcast
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
    have hset : (Set.univ : Set ℕ) ∩ Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext n
      simp
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  unfold Set.partialDensity
  rw [Set.inter_univ, hden, Real.dist_eq]
  change |(c : ℝ) / b - 1 / 2| < ε
  have heq : (c : ℝ) / b - 1 / 2 = (2 * (c : ℝ) - b) / (2 * b) := by
    field_simp [hbpos.ne']
  rw [heq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (b : ℝ))]
  refine lt_trans ?_ hk
  rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (b : ℝ)) hkpos]
  linarith

end OMA.R_OeisA2_density_one_R3
