import OMAStatements.S_arxiv_2607_14837
import Mathlib
open MvPolynomial OMA.S_arxiv_2607_14837 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  classical
  intro n G t ht C L hL
  have hhom : (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
    unfold graphPolynomial
    have := MvPolynomial.IsHomogeneous.prod (orderedEdges G) (fun e => (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)) (fun _ => 1)
      (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2))
    simpa using this
  have hne : graphPolynomial G ≠ 0 := by
    intro h; apply ht; simp [h]
  have hdeg : (graphPolynomial G).totalDegree = t.degree := by
    rw [hhom.totalDegree hne]
    have := hhom ht
    rw [Finsupp.degree_eq_weight_one]; exact this.symm
  let U : Finset C := Finset.univ.biUnion L
  let g : C → ℚ := fun c => if h : c ∈ U then ((U.equivFin ⟨c, h⟩ : ℕ) : ℚ) else 0
  have ginj : Set.InjOn g U := by
    intro a ha b hb hab
    have ha' : a ∈ U := ha
    have hb' : b ∈ U := hb
    simp only [g, dif_pos ha', dif_pos hb'] at hab
    have := Nat.cast_injective (R := ℚ) hab
    have := U.equivFin.injective (Fin.ext this)
    simpa using this
  have hsub : ∀ i, L i ⊆ U := fun i => Finset.subset_biUnion_of_mem L (Finset.mem_univ i)
  obtain ⟨s, hs, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (graphPolynomial G) t ht hdeg
    (fun i => (L i).image g) (fun i => by
      rw [Finset.card_image_of_injOn (ginj.mono (hsub i))]; exact hL i)
  have hex : ∀ i, ∃ a ∈ L i, g a = s i := fun i => by
    simpa using hs i
  choose c hc hgc using hex
  refine ⟨SimpleGraph.Coloring.mk c ?_, hc⟩
  intro a b hab heq
  have hne2 : s a ≠ s b := by
    intro h
    apply hev
    unfold graphPolynomial
    rw [map_prod]
    rcases lt_or_gt_of_ne hab.ne with hlt | hlt
    · apply Finset.prod_eq_zero (i := (a, b))
      · simp [orderedEdges, hlt, hab]
      · simp [h]
    · apply Finset.prod_eq_zero (i := (b, a))
      · simp [orderedEdges, hlt, hab.symm]
      · simp [h]
  apply hne2
  rw [← hgc a, ← hgc b]
  simp only [heq]
