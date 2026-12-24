import OMAReductions.R_mo_452181_R1_H1_R1
/- Adapted from the public wp-rokhlin-s.R1.H2.R1.H3.R1 result and the OpenAI Rokhlin formalization
   at commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
/- Adapted from OpenAI, openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
Apache-2.0. The mathematical construction and previously published Lean proof are in
OAI.Dynamics.MultipleMixing.Tail and WeakLimits. The factor and correlation interfaces
below use only the site prerequisite and Mathlib. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology

namespace OMA.R_mo_452181_R1_H1_R1_H3_R1

/-- The compact-model correlation theorem for continuous observables, with one
centered observable factoring through a finite partition of entropy rate zero. -/
def H1 : Prop :=
  ∀ (X I : Type) [TopologicalSpace X] [T2Space X] [MetrizableSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype I] [DecidableEq I] (μ : Measure X) [IsProbabilityMeasure μ] (S : X ≃ₜ X),
    MeasurePreserving S μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t → Tendsto
      (fun n : ℕ => μ (s ∩ (S^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    3 ≤ Fintype.card I → ∀ d : ℕ → I → ℕ,
    (∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto (fun r => μ (⋂ j : J, (S^[d r j]) ⁻¹' s j))
        atTop (𝓝 (∏ j : J, μ (s j)))) →
    ∀ (B : Type) [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      (α : X → B), Measurable α → ∀ v : B → ℝ, (∫ x, v (α x) ∂μ) = 0 →
    Tendsto (fun n : ℕ => (∑ w : Fin n → B,
      let p := μ.real {x | (fun i : Fin n => α ((S^[i.val]) x)) = w}; -p * Real.log p) / n) atTop (𝓝 0) →
    ∀ (i : I) (f : I → C(X,ℝ)), (∀ j x, |f j x| ≤ 1) → (∀ x, f i x = v (α x)) →
    Tendsto (fun r => ∫ x, ∏ j, f j ((S^[d r j]) x) ∂μ) atTop (𝓝 0)

/-- Symbolic coding of a finite measurable process by a compact two-sided shift,
intertwining all forward iterates and recovering the letter at time zero. -/
def H2 : Prop :=
  ∀ (Ω A : Type) [MeasurableSpace Ω] [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    (T : Ω ≃ᵐ Ω) (a : Ω → A), Measurable a →
    ∃ (S : (ℤ → A) ≃ₜ (ℤ → A)) (C : Ω → ℤ → A), Measurable C ∧
      (∀ x, C x 0 = a x) ∧ (∀ n : ℕ, ∀ x, C ((T^[n]) x) = (S^[n]) (C x)) ∧
      ∀ x k, S x k = x (k+1)

theorem main : H1 → H2 → OMA.R_mo_452181_R1_H1_R1.H3 := by
  classical
  intro compactModel coding Ω I _ _ _ μ _ T hT hm hk d hr A B _ _ _ _ _ _ _ _ _ _ a ha b v hv hH i f hf hi
  obtain ⟨S,C,hC,h0,ht,_⟩ := coding Ω A T a ha
  let X := ℤ → A
  let ν := μ.map C
  have hpC : MeasurePreserving C μ ν := ⟨hC,rfl⟩
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr inferInstance
  have eq1 : S ∘ C = C ∘ T := by funext x; simpa using (ht 1 x).symm
  have hpS : MeasurePreserving S ν ν := by
    refine ⟨S.continuous.measurable,?_⟩
    change (μ.map C).map S = μ.map C
    rw [Measure.map_map S.continuous.measurable hC,eq1,←Measure.map_map hC T.measurable,hT.map_eq]
  have pull (n : ℕ) (s : Set X) : C ⁻¹' ((S^[n]) ⁻¹' s) = (T^[n]) ⁻¹' (C ⁻¹' s) := by
    ext x; exact (congrArg (fun z => z ∈ s) (ht n x).symm).to_iff
  have mix (s t : Set X) (hs : MeasurableSet s) (ht' : MeasurableSet t) :
      Tendsto (fun n : ℕ => ν (s ∩ (S^[n]) ⁻¹' t)) atTop (𝓝 (ν s * ν t)) := by
    have hh := hm (C ⁻¹' s) (C ⁻¹' t) (hC hs) (hC ht')
    simpa only [ν,Measure.map_apply hC hs,Measure.map_apply hC ht',
      Measure.map_apply hC (hs.inter ((S.continuous.iterate _).measurable ht')),
      preimage_inter,pull] using hh
  have rect (J : Finset I) (hJ : J ≠ Finset.univ) (s : J → Set X) (hs : ∀ j, MeasurableSet (s j)) :
      Tendsto (fun r => ν (⋂ j : J, (S^[d r j]) ⁻¹' s j)) atTop (𝓝 (∏ j : J, ν (s j))) := by
    have hh := hr J hJ (fun j => C ⁻¹' s j) (fun j => hC (hs j))
    convert hh using 1
    · funext r
      change μ.map C _ = _
      rw [Measure.map_apply hC (MeasurableSet.iInter fun j => (S.continuous.iterate _).measurable (hs j)), preimage_iInter]
      simp only [pull]
    · congr 1; apply Finset.prod_congr rfl; intro j _; exact Measure.map_apply hC (hs j)
  let α : X → B := fun z => b (z 0)
  have hα : Measurable α := (measurable_of_finite b).comp (measurable_pi_apply 0)
  have hctr : (∫ x, v (α x) ∂ν) = 0 := by
    change (∫ x, (v ∘ α) x ∂μ.map C) = 0
    rw [integral_map hC.aemeasurable ((measurable_of_finite v).comp hα).aestronglyMeasurable]
    simpa only [Function.comp_apply,α,h0] using hv
  have hword (n : ℕ) (w : Fin n → B) :
      ν.real {x | (fun j : Fin n => α ((S^[j.val]) x)) = w} =
      μ.real {x | (fun j : Fin n => b (a ((T^[j.val]) x))) = w} := by
    let word : X → Fin n → B := fun x j => α ((S^[j.val]) x)
    have hmword : Measurable word := measurable_pi_iff.mpr fun j => hα.comp (S.continuous.iterate _).measurable
    have h := hpC.measureReal_preimage (hmword (measurableSet_singleton w)).nullMeasurableSet
    change ν.real (word ⁻¹' {w}) = _
    rw [← h]
    congr 1
    ext x
    change ((fun j : Fin n => b (((S^[j.val]) (C x)) 0)) = w) ↔ _
    simp only [← ht,h0,mem_setOf_eq]
  let F : I → C(X,ℝ) := fun j => ⟨fun z => f j (z 0), (continuous_of_discreteTopology (f := f j)).comp (continuous_apply 0)⟩
  have hc := compactModel X I ν S hpS mix hk d rect B α hα v hctr
    (by
      convert hH using 1
      funext n
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      dsimp only
      rw [hword n w]) i F (fun j x => hf j (x 0)) (fun x => hi (x 0))
  convert hc using 1
  funext r
  change _ = ∫ x, ∏ j, F j ((S^[d r j]) x) ∂μ.map C
  have hmeas : AEStronglyMeasurable (fun x : X => ∏ j, F j ((S^[d r j]) x)) (μ.map C) :=
    (continuous_finsetProd Finset.univ (fun j _ => (F j).continuous.comp (S.continuous.iterate (d r j)))).aestronglyMeasurable
  rw [integral_map hC.aemeasurable hmeas]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,ContinuousMap.coe_mk,← ht,h0]

end OMA.R_mo_452181_R1_H1_R1_H3_R1
