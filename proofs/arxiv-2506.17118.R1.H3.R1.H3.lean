import OMAReductions.R_arxiv_2506_17118_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1_H3_R1.H3 := by
  intro n k T d ε σ S
  let e := σ.prodCongr (Equiv.refl (Fin n))
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ) e
  have hp : MeasurePreserving p (standardLaw n) (standardLaw n) :=
    measurePreserving_piCongrLeft (α := fun _ => ℝ)
      (fun _ => gaussianReal 0 1) e
  let W (A : GaussianMatrix n) (I J : Finset (Fin n)) :=
    Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2)))
  have eq (A : GaussianMatrix n) :
      (∑ I ∈ S, ∑ J ∈ S,
        if (I.image σ ∩ J).card = k * k / n then W A I J else 0) =
      (∑ I ∈ S, ∑ J ∈ S,
        if (I ∩ J).card = k * k / n then W (p A) I J else 0) := by
    refine sum_bij' (fun I _ => I.image σ) (fun I _ => I.image σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      exact mem_powersetCard.mpr ⟨subset_univ _,
        (card_image_of_injective _ σ.injective).trans (mem_powersetCard.mp hI).2⟩
    · intro I hI
      exact mem_powersetCard.mpr ⟨subset_univ _,
        (card_image_of_injective _ σ.symm.injective).trans (mem_powersetCard.mp hI).2⟩
    · intro I _
      simp [image_image,Function.comp_def]
    · intro I _
      simp [image_image,Function.comp_def]
    · intro I _
      apply sum_congr rfl
      intro J _
      have sumEq : (∑ i ∈ I.image σ, ∑ j ∈ J, p A (i,j)) =
          ∑ i ∈ I, ∑ j ∈ J, A (i,j) := by
        rw [sum_image σ.injective.injOn]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e A (i,j)
      simp only [W,sumEq]
  refine Eq.trans ?_ (hp.measure_preimage_equiv _)
  congr 1
  ext A
  simp only [Set.mem_preimage,Set.mem_ofPred_eq]
  unfold W at eq
  rw [eq A]
