import OMAStatements.S_oeis_a284156

/-!
# Reduction to the even 4-untouchable numbers

The odd contribution is controlled by Erdős, Granville, Pomerance and
Spiro, On the normal behavior of the iterates of some arithmetic
functions (1990), Theorem 5.3, which bounds odd numbers not in the
range of an aliquot iterate. The remaining issue is the even image
difference, not the density of untouchables of all parities.
-/

namespace OMA.R_oeis_a284156_R1

open OMA.S_oeis_a284156
open Filter

/-- The known zero-density theorem for odd numbers outside the fourth iterate image. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | m ≤ x ∧ Odd m ∧ ¬ ∃ n : ℕ, s^[4] n = m} : ℝ) / (x : ℝ))
    atTop (nhds 0)

/-- Existence of the asymptotic density of the even fourth-layer difference. -/
def H2 : Prop :=
  ∃ d : ℝ, Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} : ℝ) / (x : ℝ))
    atTop (nhds d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284156.main := by
  intro hodd ⟨d, heven⟩
  let A (x : ℕ) := {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m}
  let B (x : ℕ) := {m : ℕ | m ≤ x ∧ Odd m ∧ IsUntouchable4 m}
  let C (x : ℕ) := {m : ℕ | m ≤ x ∧ Odd m ∧ ¬ ∃ n : ℕ, s^[4] n = m}
  have hA (x : ℕ) : (A x).Finite :=
    (Set.finite_le_nat x).subset fun m hm => hm.1
  have hB (x : ℕ) : (B x).Finite :=
    (Set.finite_le_nat x).subset fun m hm => hm.1
  have hC (x : ℕ) : (C x).Finite :=
    (Set.finite_le_nat x).subset fun m hm => hm.1
  have hdis (x : ℕ) : Disjoint (A x) (B x) :=
    Set.disjoint_left.mpr fun m ha hb => (Nat.not_even_iff_odd.mpr hb.2.1) ha.2.1
  have hun (x : ℕ) : {m : ℕ | m ≤ x ∧ IsUntouchable4 m} = A x ∪ B x := by
    ext m
    constructor
    · rintro ⟨hm, hu⟩
      by_cases he : Even m
      · exact Or.inl ⟨hm, he, hu⟩
      · exact Or.inr ⟨hm, Nat.not_even_iff_odd.mp he, hu⟩
    · rintro (⟨hm, _, hu⟩ | ⟨hm, _, hu⟩) <;> exact ⟨hm, hu⟩
  have hsub (x : ℕ) : B x ⊆ C x :=
    fun m hm => ⟨hm.1, hm.2.1, hm.2.2.2⟩
  have hsmall : Tendsto (fun x : ℕ => ((B x).ncard : ℝ) / (x : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hodd ?_ ?_
    · intro x
      positivity
    · intro x
      apply div_le_div_of_nonneg_right _ (by positivity)
      change ((B x).ncard : ℝ) ≤ ((C x).ncard : ℝ)
      exact_mod_cast Set.ncard_le_ncard (hsub x) (hC x)
  refine ⟨d, ?_⟩
  have hadd : Tendsto (fun x : ℕ =>
      ((A x).ncard : ℝ) / (x : ℝ) + ((B x).ncard : ℝ) / (x : ℝ)) atTop (nhds d) := by
    simpa only [add_zero] using heven.add hsmall
  convert hadd using 1
  ext x
  rw [hun x, Set.ncard_union_eq (hdis x) (hA x) (hB x), Nat.cast_add, add_div]

end OMA.R_oeis_a284156_R1
