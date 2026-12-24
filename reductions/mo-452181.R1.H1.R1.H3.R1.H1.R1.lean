import OMAReductions.R_mo_452181_R1_H1_R1_H3_R1
/- Adapted from the public wp-rokhlin-s.R1.H2.R1.H3.R1.H1.R1 result and the OpenAI Rokhlin formalization
   at commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
/- Adapted from OpenAI, openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
Apache-2.0. See OAI.Dynamics.MultipleMixing.WeakLimits, Arrays and Tail. -/

open Filter Set MeasureTheory TopologicalSpace
open scoped BigOperators Topology

namespace OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1

/-- Iterated weak limits of off-diagonal measures produce consistent array
laws. They preserve any uniform lower bound on a continuous product test. -/
def H1 : Prop :=
  ∀ (X I : Type) [TopologicalSpace X] [T2Space X] [MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : X ≃ₜ X), MeasurePreserving S μ μ →
    ∀ d : ℕ → I → ℕ,
    (∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto (fun r => μ (⋂ j : J, (S^[d r j]) ⁻¹' s j))
        atTop (𝓝 (∏ j : J, μ (s j)))) →
    ∀ (f : I → C(X,ℝ)) (δ : ℝ), (∀ r, δ ≤ ∫ x, ∏ i, f i ((S^[d r i]) x) ∂μ) →
    let plane := fun n (k : Fin (n+1)) (i : I) (y : (Fin (n+1) → I) → X) (v : Fin n → I) =>
      y (k.insertNth i v)
    ∃ L : (n : ℕ) → ProbabilityMeasure ((Fin n → I) → X),
      (L 0).toMeasure.map (fun y => y Fin.elim0) = μ ∧
      (∀ n, MeasurePreserving (fun y v => S (y v)) (L n).toMeasure (L n).toMeasure) ∧
      (∀ n k i, (L (n+1)).toMeasure.map (plane n k i) = (L n).toMeasure) ∧
      (∀ n (J : Finset I), J ≠ Finset.univ →
        (L (n+1)).toMeasure.map (fun y (j : J) => plane n (Fin.last n) j y) =
          Measure.pi (fun _ : J => (L n).toMeasure)) ∧ δ ≤ ∫ y, ∏ i, f i (y (fun _ => i)) ∂(L 1).toMeasure

/-- In a consistent hierarchy with independent proper faces, a centered
finite observable of zero entropy kills the level-one product correlation. -/
def H2 : Prop :=
  ∀ (X I : Type) [TopologicalSpace X] [T2Space X] [MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : X ≃ₜ X), MeasurePreserving S μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t → Tendsto
      (fun n : ℕ => μ (s ∩ (S^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    3 ≤ Fintype.card I →
    ∀ (B : Type) [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      (α : X → B), Measurable α → ∀ v : B → ℝ, (∫ x, v (α x) ∂μ) = 0 →
    Tendsto (fun n : ℕ => (∑ w : Fin n → B,
      let p := μ.real {x | (fun i : Fin n => α ((S^[i.val]) x)) = w}; -p * Real.log p) / n) atTop (𝓝 0) →
    let plane := fun n (k : Fin (n+1)) (i : I) (y : (Fin (n+1) → I) → X) (v : Fin n → I) =>
      y (k.insertNth i v)
    ∀ L : (n : ℕ) → ProbabilityMeasure ((Fin n → I) → X),
      (L 0).toMeasure.map (fun y => y Fin.elim0) = μ ∧
      (∀ n, MeasurePreserving (fun y v => S (y v)) (L n).toMeasure (L n).toMeasure) ∧
      (∀ n k i, (L (n+1)).toMeasure.map (plane n k i) = (L n).toMeasure) ∧
      (∀ n (J : Finset I), J ≠ Finset.univ →
        (L (n+1)).toMeasure.map (fun y (j : J) => plane n (Fin.last n) j y) =
          Measure.pi (fun _ : J => (L n).toMeasure)) →
      ∀ (i : I) (f : I → C(X,ℝ)), (∀ j x, |f j x| ≤ 1) → (∀ x, f i x = v (α x)) →
        (∫ y, ∏ i, f i (y (fun _ => i)) ∂(L 1).toMeasure) = 0

lemma exists_signed_subsequence {x : ℕ → ℝ} (hx : ¬Tendsto x atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ σ : ℝ, |σ| = 1 ∧ ∃ u : ℕ → ℕ,
      StrictMono u ∧ ∀ n, ε ≤ σ*x (u n) := by
  have hh : ¬∀ ε > (0:ℝ), ∀ᶠ n in atTop, |x n| < ε := by
    intro h
    apply hx
    exact Metric.tendsto_nhds.mpr (by simpa only [Real.dist_eq,sub_zero] using h)
  push Not at hh
  obtain ⟨ε,hε,he⟩ := hh
  have hf : ∃ᶠ n in atTop, ε ≤ x n ∨ x n ≤ -ε := by
    simpa only [not_lt,le_abs,le_neg] using he
  rcases frequently_or_distrib.mp hf with hp | hn
  · obtain ⟨u,hu,hp⟩ := extraction_of_frequently_atTop hp
    exact ⟨ε,hε,1,by norm_num,u,hu,fun n => by simpa using hp n⟩
  · obtain ⟨u,hu,hn⟩ := extraction_of_frequently_atTop hn
    exact ⟨ε,hε,-1,by norm_num,u,hu,fun n => by have := hn n; linarith⟩

theorem main : H1 → H2 → OMA.R_mo_452181_R1_H1_R1_H3_R1.H1 := by
  classical
  intro weak cancel X I _ _ _ _ _ _ _ _ μ _ S hp hm hk d hr B _ _ _ α hα v hctr hH i f hf hi
  by_contra hn
  obtain ⟨δ,hδ,σ,hσ,u,hu,hpos⟩ := exists_signed_subsequence hn
  let F : I → C(X,ℝ) := fun j => (if j=i then σ else 1) • f j
  have hpF (r : ℕ) : δ ≤ ∫ x, ∏ j, F j ((S^[d (u r) j]) x) ∂μ := by
    have hh (x : X) : (∏ j, F j ((S^[d (u r) j]) x)) = σ * ∏ j, f j ((S^[d (u r) j]) x) := by
      change (∏ j, (if j=i then σ else 1)*f j ((S^[d (u r) j]) x)) = _
      rw [Finset.prod_mul_distrib]
      simp
    simp_rw [hh]
    rw [integral_const_mul]
    exact hpos r
  obtain ⟨L,h0,hI,hcon,hprop,hcor⟩ := weak X I μ S hp (fun r => d (u r))
    (fun J hJ s hs => (hr J hJ s hs).comp hu.tendsto_atTop) F δ hpF
  have hz := cancel X I μ S hp hm hk B α hα (fun z => σ*v z)
    (by rw [integral_const_mul,hctr,mul_zero]) hH L ⟨h0,hI,hcon,hprop⟩ i F
    (by
      intro j x
      change |(if j=i then σ else 1)*f j x| ≤ 1
      rw [abs_mul]
      split_ifs <;> simpa only [hσ,abs_one,one_mul] using hf j x)
    (by intro x; simp [F,hi])
  rw [hz] at hcor
  exact hδ.not_ge hcor

end OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1
