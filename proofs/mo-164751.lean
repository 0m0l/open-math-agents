import OMAStatements.S_mo_164751

/-!
Proof of `OMA.S_mo_164751.main`:
For any finite measure `ν` on `Y`, finite measure `μ` on `Y × X` (`X` standard Borel and
nonempty), and Markov kernel `κ : Kernel Y X`:
1. The first marginal of `ν ⊗ₘ κ` is `ν` (`MeasureTheory.Measure.fst_compProd`).
2. `ν ⊗ₘ κ = μ` iff `μ.fst = ν` and `condDistrib Prod.snd Prod.fst μ =ᵐ[ν] κ`, by
   `ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd` since `(fun p : Y × X => (p.1, p.2)) = id`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  have hfst : (ν ⊗ₘ κ).fst = ν := Measure.fst_compProd ν κ
  refine ⟨hfst, ?_⟩
  have heq :
      ⇑(condDistrib (Prod.snd : Y × X → X) Prod.fst μ) =ᵐ[μ.fst] ⇑κ ↔
        μ = μ.fst ⊗ₘ κ := by
    have hiff := condDistrib_ae_eq_iff_measure_eq_compProd
      (μ := μ) (Y := (Prod.snd : Y × X → X)) (Prod.fst : Y × X → Y)
      measurable_snd.aemeasurable κ
    simpa [Measure.fst, Measure.map_id] using hiff
  constructor
  · intro h
    have hm : μ.fst = ν := by rw [← h, hfst]
    refine ⟨hm, ?_⟩
    rw [← hm]
    exact heq.mpr (by rw [hm, h])
  · rintro ⟨hm, hcd⟩
    have hcd' : ⇑(condDistrib (Prod.snd : Y × X → X) Prod.fst μ) =ᵐ[μ.fst] ⇑κ := by
      simpa [hm] using hcd
    exact (show μ = ν ⊗ₘ κ by simpa [hm] using heq.mp hcd').symm
