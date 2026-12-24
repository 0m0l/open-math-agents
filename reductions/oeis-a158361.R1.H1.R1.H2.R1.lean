import OMAReductions.R_oeis_a158361_R1_H1_R1

/-!
# Reduction oeis-a158361.R1.H1.R1.H2.R1

Reduces the nonlinear Schinzel existence step to quantitative Bateman-Horn lower bounds.
The two hypotheses separate the single-polynomial case from the multi-polynomial case.
-/

open scoped BigOperators Polynomial
open Filter Polynomial

namespace OMA.R_oeis_a158361_R1_H1_R1_H2_R1

/-- Quantitative Bateman-Horn lower bound for a single admissible nonlinear polynomial. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X],
    fs.card = 1 →
    (∃ f ∈ fs, 2 ≤ f.natDegree) →
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ)) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c * (N : ℝ) / (Real.log (N : ℝ)) ^ fs.card ≤
        (((Finset.Icc 1 N).filter fun n : ℕ =>
          ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime).card : ℝ)

/-- Quantitative Bateman-Horn lower bound for admissible families with at least two members. -/
def H2 : Prop :=
  ∀ fs : Finset ℤ[X],
    2 ≤ fs.card →
    (∃ f ∈ fs, 2 ≤ f.natDegree) →
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ)) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c * (N : ℝ) / (Real.log (N : ℝ)) ^ fs.card ≤
        (((Finset.Icc 1 N).filter fun n : ℕ =>
          ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime).card : ℝ)

private lemma exists_witness_of_lower_bound (fs : Finset ℤ[X]) (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ N : ℕ in Filter.atTop,
      c * (N : ℝ) / (Real.log (N : ℝ)) ^ fs.card ≤
        (((Finset.Icc 1 N).filter fun n : ℕ =>
          ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime).card : ℝ)) :
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp h
  let N := max B 3
  have hNB : B ≤ N := le_max_left B 3
  have hN3 : 3 ≤ N := le_max_right B 3
  have hNpos : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNpos
  have hpos : 0 < c * (N : ℝ) / (Real.log (N : ℝ)) ^ fs.card := by positivity
  have hle := hB N hNB
  let F : Finset ℕ := (Finset.Icc 1 N).filter fun n : ℕ =>
    ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime
  have hcardR : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le hpos hle
  have hcard : 0 < F.card := by exact_mod_cast hcardR
  obtain ⟨n, hnmem⟩ := Finset.card_pos.mp hcard
  exact ⟨n, (Finset.mem_filter.mp hnmem).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a158361_R1_H1_R1.H2 := by
  intro h1 h2 fs hnl hf h0
  have hdeg : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f := fun f hmem =>
    ⟨(hf f hmem).1, (hf f hmem).2.1⟩
  have hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ) :=
    (SchinzelWheel.local_admissibility_iff_bounded hdeg).2 (by
      intro q hq hqle
      refine ⟨0, ?_⟩
      intro f hmem
      simpa using h0 q hq hqle f hmem)
  by_cases hcard : fs.card = 1
  · obtain ⟨c, hc, hbound⟩ := h1 fs hcard hnl hf hadm
    exact exists_witness_of_lower_bound fs c hc hbound
  · have hpos : 0 < fs.card := by
      obtain ⟨f, hfmem, _⟩ := hnl
      exact Finset.card_pos.mpr ⟨f, hfmem⟩
    have hcard2 : 2 ≤ fs.card := by omega
    obtain ⟨c, hc, hbound⟩ := h2 fs hcard2 hnl hf hadm
    exact exists_witness_of_lower_bound fs c hc hbound

end OMA.R_oeis_a158361_R1_H1_R1_H2_R1
