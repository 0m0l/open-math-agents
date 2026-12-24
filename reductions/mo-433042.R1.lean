import OMAStatements.S_mo_433042

-- Reduction mo-433042.R1 of Sufficient conditions for the weight function to have compact embedding of a weighted Sobolev space
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_433042_R1

open Filter MeasureTheory OMA.S_mo_433042
open scoped BigOperators ContDiff ENNReal

/-- Uniform smallness of the tails outside large balls (the weighted Hardy-type step,
using that the negative logarithmic derivatives of the densities tend to infinity). -/
def H1 : Prop :=
  ∀ (d k : ℕ) (p : ℝ), 0 < d → 1 ≤ k → 1 ≤ p →
    ∀ ρ : Fin d → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ t, 0 < ρ i t) ∧ Function.Even (ρ i) ∧
        Integrable (ρ i) ∧ (∫ t, ρ i t) = 1 ∧
        Tendsto (fun t => -deriv (Real.log ∘ ρ i) t) atTop atTop) →
      ∀ (u : ℕ → Space d → ℝ) (g : ℕ → (Fin k → Fin d) → Space d → ℝ),
        (∀ j, IsWeightedSobolev p (productDensity ρ) (u j) (g j)) →
        (∃ C : ℝ, ∀ j,
          lpNorm (u j) (ENNReal.ofReal p) (productDensity ρ) ≤ C ∧
            ∀ a, lpNorm (g j a) (ENNReal.ofReal p) (productDensity ρ) ≤ C) →
        ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ j,
          lpNorm ((Metric.closedBall (0 : Space d) R)ᶜ.indicator (u j))
            (ENNReal.ofReal p) (productDensity ρ) < ε

/-- Local compactness on balls (a weighted Rellich–Kondrachov step: on a ball the
weight is bounded above and below), stated as a finite ε-net. -/
def H2 : Prop :=
  ∀ (d k : ℕ) (p : ℝ), 0 < d → 1 ≤ k → 1 ≤ p →
    ∀ ρ : Fin d → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ t, 0 < ρ i t) ∧ Function.Even (ρ i) ∧
        Integrable (ρ i) ∧ (∫ t, ρ i t) = 1) →
      ∀ (u : ℕ → Space d → ℝ) (g : ℕ → (Fin k → Fin d) → Space d → ℝ),
        (∀ j, IsWeightedSobolev p (productDensity ρ) (u j) (g j)) →
        (∃ C : ℝ, ∀ j,
          lpNorm (u j) (ENNReal.ofReal p) (productDensity ρ) ≤ C ∧
            ∀ a, lpNorm (g j a) (ENNReal.ofReal p) (productDensity ρ) ≤ C) →
        ∀ R ε : ℝ, 0 < ε → ∃ (m : ℕ) (f : Fin m → Space d → ℝ),
          (∀ i, MemLp (f i) (ENNReal.ofReal p) (productDensity ρ)) ∧
          ∀ j, ∃ i, lpNorm ((Metric.closedBall (0 : Space d) R).indicator (u j - f i))
            (ENNReal.ofReal p) (productDensity ρ) < ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_433042.main := by
  intro h1 h2 d k p hd hk hp ρ hρ μ u g hS hC
  set q := ENNReal.ofReal p with hqdef
  have hq : 1 ≤ q := by
    rw [hqdef]; simpa using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hm : ∀ j, MemLp (u j) q μ := fun j => (hS j).1
  have hnorm : ∀ (v : Space d → ℝ) (hv : MemLp v q μ), ‖hv.toLp v‖ = lpNorm v q μ := by
    intro v hv
    rw [Lp.norm_toLp, toReal_eLpNorm hv.aestronglyMeasurable]
  have hdist : ∀ (v w : Space d → ℝ) (hv : MemLp v q μ) (hw : MemLp w q μ),
      dist (hv.toLp v) (hw.toLp w) = lpNorm (v - w) q μ := by
    intro v w hv hw
    rw [dist_eq_norm, ← MemLp.toLp_sub hv hw, hnorm]
  let F : ℕ → Lp ℝ q μ := fun j => (hm j).toLp (u j)
  have htb : TotallyBounded (Set.range F) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := h1 d k p hd hk hp ρ hρ u g hS hC (ε / 2) (by linarith)
    obtain ⟨m, f, hf, hnet⟩ := h2 d k p hd hk hp ρ
      (fun i => ⟨(hρ i).1, (hρ i).2.1, (hρ i).2.2.1, (hρ i).2.2.2.1, (hρ i).2.2.2.2.1⟩)
      u g hS hC R (ε / 2) (by linarith)
    set B := Metric.closedBall (0 : Space d) R
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hfi : ∀ i, MemLp (B.indicator (f i)) q μ := fun i => (hf i).indicator hB
    refine ⟨Set.range (fun i => (hfi i).toLp (B.indicator (f i))), Set.finite_range _, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hnet j
    refine Set.mem_iUnion₂.2 ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [Metric.mem_ball, hdist]
    have hsplit : u j - B.indicator (f i) = B.indicator (u j - f i) + Bᶜ.indicator (u j) := by
      funext x
      by_cases hx : x ∈ B <;> simp [hx]
    rw [hsplit]
    have h1m : MemLp (B.indicator (u j - f i)) q μ := ((hm j).sub (hf i)).indicator hB
    calc lpNorm (B.indicator (u j - f i) + Bᶜ.indicator (u j)) q μ
        ≤ lpNorm (B.indicator (u j - f i)) q μ + lpNorm (Bᶜ.indicator (u j)) q μ :=
          lpNorm_add_le h1m hq
      _ < ε / 2 + ε / 2 := add_lt_add hi (hR j)
      _ = ε := by ring
  have hcpt : IsCompact (closure (Set.range F)) :=
    TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure htb) isClosed_closure
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    hcpt.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨φ, hφ, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
  refine ⟨N, fun i j hi hj => ?_⟩
  have := hN i hi j hj
  simp only [Function.comp, F] at this
  rwa [hdist] at this

end OMA.R_mo_433042_R1
