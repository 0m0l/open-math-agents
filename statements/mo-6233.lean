import Mathlib

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace OMA.S_mo_6233

noncomputable section

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def exceeds (d : ℕ) (u : Ambient d) (x : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin d => x < |u i|).card

def cdf (d k : ℕ) (x : ℝ) : ℝ :=
  let σ := (volume : Measure (Ambient d)).toSphere
  σ.real {u : sphere (0 : Ambient d) 1 | exceeds d u.val x < k} / σ.real univ

def rising (a : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (a + i)

def momentFactor (j : ℕ) (a : ℝ) (m : Fin j → ℕ) : ℝ :=
  ∑ b : (i : Fin j) → Fin (m i + 1),
    (-1 : ℝ) ^ (∑ i : Fin j, (b i).val) *
      (∏ i : Fin j, ((m i).choose (b i).val : ℝ) * ((b i).val.factorial : ℝ)) /
        rising a (∑ i : Fin j, (b i).val)

def jointPartial (d j M : ℕ) (p : ℝ) : ℝ :=
  if j = 0 ∨ p = 0 then 1
  else if (j : ℝ) * p ≥ 1 then 0
  else
    let a : ℝ := ((d : ℝ) + (j : ℝ)) / 2
    let q : ℝ := 1 - (j : ℝ) * p
    let h : ℝ := p + q
    let r : ℝ := q / h
    let c : ℝ := Real.Gamma ((d : ℝ) / 2) / ((Real.sqrt Real.pi) ^ j * Real.Gamma a)
    c * q ^ (a - 1) * h ^ (-((j : ℝ) / 2)) *
      ∑ m : Fin j → Fin (M + 1),
        (∏ i : Fin j, ((2 * (m i).val).choose (m i).val : ℝ) * (r / 4) ^ (m i).val) *
          momentFactor j a (fun i => (m i).val)

def cdfPartial (d k M : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.Icc k d,
    (-1 : ℝ) ^ (j + k - 1) * ((j - 1).choose (k - 1) : ℝ) *
      (d.choose j : ℝ) * jointPartial d j M (x ^ 2)

theorem main :
    ∀ (d k : ℕ), 1 ≤ k ∧ k ≤ d → ∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun M => cdfPartial d k M x) atTop (𝓝 (cdf d k x)) := by
  sorry

end

end OMA.S_mo_6233
