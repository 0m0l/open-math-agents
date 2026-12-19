import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1

/-!
# Split of Off-Window Mixed Cubic Moment Tail (`R1.H3.R1.H2`) into Below-Entry vs. Above-Cutoff Regimes

Decomposes the non-stationary complement `¬ inside T x` in Conrey–Ghosh's sixth-moment mixed
cubic model into two disjoint regions:
- `H1`: triples with stationary point strictly below the entry threshold (`min a b < c`),
- `H2`: triples with `c ≤ min a b` whose stationary point exceeds the upper endpoint `T`
  (`T * (c + 1) < 2π * (a + 1) * (b + 1)`).
Recombines both vanishing limits by disjoint filter union and `Tendsto.add`.
-/

open Complex Filter Real MeasureTheory Set RiemannZetaMoments
open scoped Classical Topology ComplexConjugate Nat

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R3
noncomputable section

/-- Below-entry off-window triples (`min a b < c`): stationary point lies strictly below the
activation threshold. -/
def H1 : Prop :=
  let line (t : ℝ) : ℂ := (1/2 : ℂ) + I*t
  let rot (t : ℝ) : ℂ := Gammaℝ (line t) / conj (Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cut (t : ℝ) : ℕ := ⌊t/(2*π)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let top (x : (ℕ × ℕ × ℕ)) : ℕ := max x.1 (max x.2.1 x.2.2)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ := ((top x + 1 : ℕ) : ℝ) * (2*π)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rot t * coef x.1 t * coef x.2.1 t * conj (coef x.2.2 t)).re
  let contribution (T : ℝ) (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ∫ t in (Ici (entry x) ∩ Ioc 0 T), term x t
  let scale (T : ℝ) : ℝ := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  Tendsto (fun T => (∑ x ∈ (box (cut T)).filter (fun x => min x.1 x.2.1 < x.2.2),
      contribution T x) / scale T) atTop (𝓝 0)

/-- Above-cutoff off-window triples (`c ≤ min a b` and `T * (c + 1) < 2π * (a + 1) * (b + 1)`):
stationary point exceeds the upper integration endpoint `T`. -/
def H2 : Prop :=
  let line (t : ℝ) : ℂ := (1/2 : ℂ) + I*t
  let rot (t : ℝ) : ℂ := Gammaℝ (line t) / conj (Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cut (t : ℝ) : ℕ := ⌊t/(2*π)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let top (x : (ℕ × ℕ × ℕ)) : ℕ := max x.1 (max x.2.1 x.2.2)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ := ((top x + 1 : ℕ) : ℝ) * (2*π)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rot t * coef x.1 t * coef x.2.1 t * conj (coef x.2.2 t)).re
  let contribution (T : ℝ) (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ∫ t in (Ici (entry x) ∩ Ioc 0 T), term x t
  let scale (T : ℝ) : ℝ := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  Tendsto (fun T => (∑ x ∈ (box (cut T)).filter (fun x =>
      x.2.2 ≤ min x.1 x.2.1 ∧
      T * ((x.2.2+1 : ℕ) : ℝ) < (2*π) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ)),
      contribution T x) / scale T) atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H2] at h1 h2 ⊢
  have hsum : (fun T : ℝ =>
      ((∑ x ∈ ((Finset.range ⌊T / (2 * π)⌋₊) ×ˢ ((Finset.range ⌊T / (2 * π)⌋₊) ×ˢ
        (Finset.range ⌊T / (2 * π)⌋₊))).filter (fun x => min x.1 x.2.1 < x.2.2),
        ∫ t in Ici (((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2 * π)) ∩ Ioc 0 T,
          (Gammaℝ ((1 / 2 : ℂ) + I * t) / conj (Gammaℝ ((1 / 2 : ℂ) + I * t)) *
            (((x.1 + 1).divisors.card : ℂ) * ((x.1 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t))) *
            (((x.2.1 + 1).divisors.card : ℂ) * ((x.2.1 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t))) *
            conj (((x.2.2 + 1).divisors.card : ℂ) * ((x.2.2 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t)))).re) /
      ((T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)) +
      (∑ x ∈ ((Finset.range ⌊T / (2 * π)⌋₊) ×ˢ ((Finset.range ⌊T / (2 * π)⌋₊) ×ˢ
        (Finset.range ⌊T / (2 * π)⌋₊))).filter (fun x =>
          x.2.2 ≤ min x.1 x.2.1 ∧
          T * ((x.2.2 + 1 : ℕ) : ℝ) < (2 * π) * ((x.1 + 1 : ℕ) : ℝ) * ((x.2.1 + 1 : ℕ) : ℝ)),
        ∫ t in Ici (((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2 * π)) ∩ Ioc 0 T,
          (Gammaℝ ((1 / 2 : ℂ) + I * t) / conj (Gammaℝ ((1 / 2 : ℂ) + I * t)) *
            (((x.1 + 1).divisors.card : ℂ) * ((x.1 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t))) *
            (((x.2.1 + 1).divisors.card : ℂ) * ((x.2.1 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t))) *
            conj (((x.2.2 + 1).divisors.card : ℂ) * ((x.2.2 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t)))).re) /
      ((T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)))) =
      (fun T : ℝ =>
      (∑ x ∈ ((Finset.range ⌊T / (2 * π)⌋₊) ×ˢ ((Finset.range ⌊T / (2 * π)⌋₊) ×ˢ
        (Finset.range ⌊T / (2 * π)⌋₊))).filter (fun x =>
          ¬(x.2.2 ≤ min x.1 x.2.1 ∧
            (2 * π) * ((x.1 + 1 : ℕ) : ℝ) * ((x.2.1 + 1 : ℕ) : ℝ) ≤ T * ((x.2.2 + 1 : ℕ) : ℝ))),
        ∫ t in Ici (((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2 * π)) ∩ Ioc 0 T,
          (Gammaℝ ((1 / 2 : ℂ) + I * t) / conj (Gammaℝ ((1 / 2 : ℂ) + I * t)) *
            (((x.1 + 1).divisors.card : ℂ) * ((x.1 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t))) *
            (((x.2.1 + 1).divisors.card : ℂ) * ((x.2.1 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t))) *
            conj (((x.2.2 + 1).divisors.card : ℂ) * ((x.2.2 + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * t)))).re) /
      ((T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!))) := by
    funext T
    rw [← add_div]
    congr 1
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, hlt⟩ | ⟨hx, hle, hgt⟩)
        · exact ⟨hx, fun ⟨h, _⟩ => not_lt_of_ge h hlt⟩
        · exact ⟨hx, fun ⟨_, h⟩ => not_lt_of_ge h hgt⟩
      · rintro ⟨hx, hnot⟩
        by_cases hle : x.2.2 ≤ min x.1 x.2.1
        · right
          refine ⟨hx, hle, ?_⟩
          by_contra h
          exact hnot ⟨hle, le_of_not_gt h⟩
        · left
          exact ⟨hx, Nat.lt_of_not_ge hle⟩
    · rw [Finset.disjoint_filter]
      intro x _ hlt ⟨hle, _⟩
      exact not_lt_of_ge hle hlt
  have hadd := h1.add h2
  rw [add_zero] at hadd
  exact hsum ▸ hadd

end
end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R3
