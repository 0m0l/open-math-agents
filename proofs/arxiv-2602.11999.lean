import OMAStatements.S_arxiv_2602_11999

open MeasureTheory

private lemma integral_prod_antisym {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (α : Measure X) (β : Measure Y) [SFinite α] [SFinite β]
    (f : X × Y → ℝ) (g : Y × X → ℝ) (hfg : ∀ z, f z = -g z.swap) :
    (∫ z, f z ∂α.prod β) = -(∫ w, g w ∂β.prod α) := by
  have h1 : (fun z => f z) = fun z => -g z.swap := funext hfg
  rw [h1, integral_neg]
  congr 1
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) (α.prod β) (β.prod α) :=
    Measure.measurePreserving_swap
  exact hmp.integral_comp' g

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := by
  intro I _ X _ μ μ' _ _ k hanti _
  let A : I → I → ℝ := fun i j =>
    OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)
  have hskew : ∀ i j, A i j = -A j i := by
    intro i j
    dsimp only [A, OMA.S_arxiv_2602_11999.differencePairing]
    rw [integral_prod_antisym (μ i) (μ j) (k i j) (k j i) (hanti i j),
      integral_prod_antisym (μ i) (μ' j) (k i j) (k j i) (hanti i j),
      integral_prod_antisym (μ' i) (μ j) (k i j) (k j i) (hanti i j),
      integral_prod_antisym (μ' i) (μ' j) (k i j) (k j i) (hanti i j)]
    ring
  have hsum : (∑ i : I, ∑ j : I, A i j) = -(∑ i : I, ∑ j : I, A i j) := by
    calc (∑ i : I, ∑ j : I, A i j)
        = ∑ i : I, ∑ j : I, -A j i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hskew i j
      _ = -(∑ i : I, ∑ j : I, A j i) := by
          simp only [Finset.sum_neg_distrib]
      _ = -(∑ j : I, ∑ i : I, A j i) := by
          rw [Finset.sum_comm]
  linarith
