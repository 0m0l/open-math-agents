import OMAReductions.R_mo_452181_R1_H1_R1_H3_R1_H1_R1
/- Adapted from the public wp-rokhlin-s.R1.H2.R1.H3.R1.H1.R1.H2.R1 result and the OpenAI Rokhlin formalization
   at commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
/- Adapted from OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6,
Apache-2.0. See MultipleMixing.Foundations and OrbitCancellation. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped BigOperators Topology ComplexConjugate

namespace OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-- A nonzero array correlation detects an orbit of projective characters on
a probability extension. The character coefficients have a nonvanishing Cesaro mean. -/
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
    ∃ (Y K : Type) (_ : MeasurableSpace Y) (_ : AddCommGroup K) (η : Measure Y),
      IsProbabilityMeasure η ∧ ∃ (p : Y → X) (G : K ≃ₗ[ℤ] K) (χ : K → Y → ℂ) (l : K),
      MeasurePreserving p η ((L 0).toMeasure.map (fun y => y Fin.elim0)) ∧
      (∀ k, AEStronglyMeasurable (χ k) η) ∧ (∀ k, ∀ᵐ y ∂η, ‖χ k y‖ = 1) ∧
      (χ 0 =ᵐ[η] fun _ => 1) ∧ (∀ k l, ∃ c : ℂ, ‖c‖ = 1 ∧
        (fun y => χ k y * χ l y) =ᵐ[η] fun y => c * χ (k+l) y) ∧
      (∀ k ≠ 0, ∫ y, χ k y ∂η = 0) ∧
      ¬ Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖∫ y, (f i ((S^[n]) (p y)) : ℂ) * conj (χ ((G^n) l) y) ∂η‖) atTop (𝓝 0)

/-- A centered finite observable of entropy rate zero has vanishing mean
absolute coefficient along every orbit of a group of projective characters. -/
def H2 : Prop :=
  ∀ (X Y K B : Type) [MeasurableSpace X] [MeasurableSpace Y] [AddCommGroup K]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure Y) [IsProbabilityMeasure η]
    (p : Y → X), MeasurePreserving p η μ → ∀ (S : X ≃ᵐ X), MeasurePreserving S μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t → Tendsto
      (fun n : ℕ => μ (s ∩ (S^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    ∀ (α : X → B), Measurable α → ∀ v : B → ℝ, (∫ x, v (α x) ∂μ) = 0 →
    Tendsto (fun n : ℕ => (∑ w : Fin n → B,
      let q := μ.real {x | (fun i : Fin n => α ((S^[i.val]) x)) = w}; -q * Real.log q) / n) atTop (𝓝 0) →
    ∀ (G : K ≃ₗ[ℤ] K) (χ : K → Y → ℂ) (l : K),
      (∀ k, AEStronglyMeasurable (χ k) η) ∧ (∀ k, ∀ᵐ y ∂η, ‖χ k y‖ = 1) ∧
      (χ 0 =ᵐ[η] fun _ => 1) ∧ (∀ k l, ∃ c : ℂ, ‖c‖ = 1 ∧
        (fun y => χ k y * χ l y) =ᵐ[η] fun y => c * χ (k+l) y) ∧
      (∀ k ≠ 0, ∫ y, χ k y ∂η = 0) →
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖∫ y, (v (α ((S^[n]) (p y))) : ℂ) * conj (χ ((G^n) l) y) ∂η‖) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  intro detect cancel X I _ _ _ _ _ _ _ _ μ _ S hp hm hk B _ _ _ α hα v hctr hH plane L hl i f hf hi
  obtain ⟨hl0,hI,hcon,hpr⟩ := hl
  by_contra hn
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  haveI : StandardBorelSpace X := inferInstance
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨Y,K,mY,gK,η,hη,p,G,χ,l,hp',ha,hb,hc,hd,he,hbad⟩ :=
    detect X I S.toMeasurableEquiv hk L hI hcon hpr (fun j => f j)
      (fun j => (f j).continuous.measurable) hf hn i
  letI := mY
  letI := gK
  letI := hη
  rw [hl0] at hp'
  apply hbad
  have h := cancel X Y K B μ η p hp' S.toMeasurableEquiv hp hm α hα v hctr hH G χ l ⟨ha,hb,hc,hd,he⟩
  simpa only [hi] using h

end OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1_H2_R1
