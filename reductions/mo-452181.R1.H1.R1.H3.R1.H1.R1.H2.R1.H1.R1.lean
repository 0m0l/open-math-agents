import OMAReductions.R_mo_452181_R1_H1_R1_H3_R1_H1_R1_H2_R1
/- Adapted from the public wp-rokhlin-s.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1 result and the OpenAI Rokhlin formalization
   at commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
/- Finite character blocks in the joining proof of OpenAI, openai/math,
3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open MeasureTheory Filter Set
open scoped BigOperators Topology ComplexConjugate
namespace OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-- A stationary positive average of finite Fourier blocks witnesses a nonzero joining correlation. -/
def H1 : Prop :=
  ∀ (X I : Type) [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [Fintype I] [DecidableEq I] (S : X ≃ᵐ X), 3 ≤ Fintype.card I →
    let plane := fun n (k : Fin (n+1)) (i : I) (y : (Fin (n+1) → I) → X) (v : Fin n → I) =>
      y (k.insertNth i v)
    ∀ L : (n : ℕ) → ProbabilityMeasure ((Fin n → I) → X),
    (∀ n, MeasurePreserving (fun y v => S (y v)) (L n).toMeasure (L n).toMeasure) →
    (∀ n k i, (L (n+1)).toMeasure.map (plane n k i) = (L n).toMeasure) →
    (∀ n (J : Finset I), J ≠ Finset.univ →
      (L (n+1)).toMeasure.map (fun y (j : J) => plane n (Fin.last n) j y) =
        Measure.pi (fun _ : J => (L n).toMeasure)) →
    ∀ (f : I → X → ℝ), (∀ j, Measurable (f j)) → (∀ j x, |f j x| ≤ 1) →
    (∫ y, ∏ i, f i (y (fun _ => i)) ∂(L 1).toMeasure) ≠ 0 → ∀ i : I,
    ∃ (U : Type) (_ : MeasurableSpace U) (ν : Measure U), IsProbabilityMeasure ν ∧
    ∃ (b : ℕ → U → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n, AEStronglyMeasurable (b n) ν) ∧
      (∀ n, ∀ᵐ a ∂ν, 0 ≤ b n a ∧ b n a ≤ C) ∧ (∀ n, ∫ a, b n a ∂ν = ∫ a, b 0 a ∂ν) ∧
      (0 < ∫ a, b 0 a ∂ν) ∧ ∀ᵐ a ∂ν,
    ∃ (Y K : Type) (_ : MeasurableSpace Y) (_ : AddCommGroup K) (η : Measure Y),
      IsProbabilityMeasure η ∧ ∃ (p : Y → X) (G : K ≃ₗ[ℤ] K) (χ : K → Y → ℂ) (B : Finset K),
      MeasurePreserving p η ((L 0).toMeasure.map (fun y => y Fin.elim0)) ∧
      (∀ k, AEStronglyMeasurable (χ k) η) ∧ (∀ k, ∀ᵐ y ∂η, ‖χ k y‖ = 1) ∧
      (χ 0 =ᵐ[η] fun _ => 1) ∧ (∀ k l, ∃ c : ℂ, ‖c‖ = 1 ∧
        (fun y => χ k y * χ l y) =ᵐ[η] fun y => c * χ (k+l) y) ∧
      (∀ k ≠ 0, ∫ y, χ k y ∂η = 0) ∧
      ∀ n, b n a = ∑ l ∈ B, ‖∫ y, (f i ((S^[n]) (p y)) : ℂ) * conj (χ ((G^n) l) y) ∂η‖

/-- Bounded Cesaro averages with constant integral retain that integral in the limit. -/
def H2 : Prop :=
  ∀ (U : Type) [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (b : ℕ → U → ℝ) (C c : ℝ), 0 ≤ C → (∀ n, AEStronglyMeasurable (b n) ν) →
    (∀ n, ∀ᵐ a ∂ν, 0 ≤ b n a ∧ b n a ≤ C) → (∀ n, ∫ a, b n a ∂ν = c) →
    (∀ᵐ a ∂ν, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, b n a) atTop (𝓝 0)) →
    c = 0

theorem main : H1 → H2 → OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro blocks average X I _ _ _ _ _ S hk plane L hS hc hp f hf hb hne i
  obtain ⟨U,mU,ν,hν,b,C,hC,hm,hb',hI,hpos,hfib⟩ :=
    blocks X I S hk L hS hc hp f hf hb hne i
  letI := mU
  letI := hν
  by_contra hn
  apply (ne_of_gt hpos)
  apply average U ν b C _ hC hm hb' hI
  filter_upwards [hfib] with a ha
  obtain ⟨Y,K,mY,gK,η,hη,p,G,χ,B,hp,h1,h2,h3,h4,h5,he⟩ := ha
  letI := mY
  letI := gK
  letI := hη
  have hall (l : K) : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      ‖∫ y, (f i ((S^[n]) (p y)) : ℂ) * conj (χ ((G^n) l) y) ∂η‖) atTop (𝓝 0) := by
    by_contra hbad
    exact hn ⟨Y,K,mY,gK,η,hη,p,G,χ,l,hp,h1,h2,h3,h4,h5,hbad⟩
  have h := tendsto_finsetSum B (fun l _ => hall l)
  simp only [Finset.sum_const_zero] at h
  convert h using 1
  funext N
  simp_rw [he]
  rw [←Finset.mul_sum,Finset.sum_comm]

end OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
