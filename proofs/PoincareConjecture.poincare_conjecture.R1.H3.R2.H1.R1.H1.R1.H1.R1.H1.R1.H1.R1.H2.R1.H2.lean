import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Set Filter Topology Metric

namespace ChartApprox

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

private def Cell (s : Set A) := IsCompact s ∧
  ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), s = {y | ∀ j, l j y ≤ c j}

private def Pieces (f : A → B) (s : Set A) (x : A) :=
  ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
    (∀ i, Cell (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

variable [FiniteDimensional ℝ A]

private theorem refineCell {s : Set A} {t : Set B} (hs : Cell s) (ht : Cell t)
    (F : A →ᵃ[ℝ] B) : Cell (s ∩ F ⁻¹' t) := by
  refine ⟨hs.1.inter_right (ht.1.isClosed.preimage F.continuous_of_finiteDimensional), ?_⟩
  obtain ⟨m, l, c, h⟩ := hs.2
  obtain ⟨n, k, d, h'⟩ := ht.2
  let e := (Fintype.equivFin (Fin m ⊕ Fin n)).symm
  refine ⟨_, (Sum.elim l (fun j => (k j).comp F.linear)) ∘ e,
    (Sum.elim c (fun j => d j - k j (F 0))) ∘ e, ?_⟩
  ext y
  rw [h, h']
  have hF : F y = F.linear y + F 0 := congrFun F.decomp y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Function.comp_apply, hF, map_add]
  constructor
  · rintro ⟨hl, hk⟩ i
    cases e i with
    | inl j => exact hl j
    | inr j => exact le_sub_iff_add_le.mpr (hk j)
  · intro hboth
    constructor
    · intro j
      simpa using hboth (e.symm (.inl j))
    · intro j
      apply le_sub_iff_add_le.mp
      simpa using hboth (e.symm (.inr j))

-- Refine each affine piece by pulling back the cells of the transition map.
private theorem compose {s : Set A} {t : Set B} {x : A} {f : A → B} {g : B → D}
    (hf : Pieces f s x) (hg : Pieces g t (f x)) (hc : ContinuousWithinAt f s x)
    (ht : t ∈ 𝓝 (f x)) : Pieces (g ∘ f) s x := by
  obtain ⟨m, C, F, hC, hU⟩ := hf
  obtain ⟨n, K, G, hK, hV⟩ := hg
  rw [nhdsWithin_eq_nhds.mpr ht] at hV
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_, fun i => C (e.symm i).1 ∩ F (e.symm i).1 ⁻¹' K (e.symm i).2,
    fun i => (G (e.symm i).2).comp (F (e.symm i).1), ?_, ?_⟩
  · intro i
    refine ⟨refineCell (hC _).1 (hK _).1 _, inter_subset_left.trans (hC _).2.1, ?_⟩
    intro y hy
    rw [Function.comp_apply, (hC _).2.2 hy.1]
    exact (hK _).2.2 hy.2
  · apply mem_of_superset (inter_mem hU (hc.preimage_mem_nhdsWithin hV))
    rintro y ⟨hy, hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show f y ∈ ⋃ j, K j from hz)
    refine mem_iUnion.mpr ⟨e (i, j), ?_⟩
    simpa only [e.symm_apply_apply, mem_inter_iff, mem_preimage, ← (hC i).2.2 hi] using
      And.intro hi hj

end ChartApprox

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  intro E V Δ PA pl FE approx M _ a ha e he g hg hgi hge ε hε
  let _ : ChartedSpace E M := a
  have hmap : MapsTo g Δ e.source := mapsTo_iff_image_subset.mpr hge
  have hc := e.continuousOn.comp hg hmap
  have hi := e.injOn.comp hgi hmap
  have hK : IsCompact ((e ∘ g) '' Δ) := (isCompact_stdSimplex ℝ (Fin 4)).image_of_continuousOn hc
  -- A compact buffer keeps the approximation inside the chart and controls its inverse.
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open e.open_target
    (e.mapsTo.comp hmap).image_subset
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous (e.continuousOn_symm.mono hsub)) ε hε
  obtain ⟨f, hf, hfi, hp, hd⟩ := approx _ hc hi (min r δ) (lt_min hr hδ)
  have hnear (x) (hx : x ∈ Δ) := mem_cthickening_of_dist_le (f x) ((e ∘ g) x) r _
    (mem_image_of_mem _ hx) (le_trans (hd x hx).le (min_le_left _ _))
  have hfmap : MapsTo f Δ e.target := fun x hx => hsub (hnear x hx)
  refine ⟨e.symm ∘ f, ⟨e.continuousOn_symm.comp hf hfmap, e.symm.injOn.comp hfi hfmap, ?_⟩,
    (e.symm.mapsTo.comp hfmap).image_subset, ?_⟩
  · intro x hx
    let b := chartAt E (e.symm (f x))
    have hsrc : f x ∈ (e.symm.trans b).source := ⟨hfmap hx, mem_chart_source E _⟩
    exact ChartApprox.compose (f := f) (g := e.symm.trans b) (s := Δ) (x := x)
      (hp x hx) (ha e he b (chart_mem_atlas E _) (f x) hsrc) (hf x hx)
      ((e.symm.trans b).open_source.mem_nhds hsrc)
  · intro x hx
    have h := hu _ (hnear x hx) ((e ∘ g) x)
      (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx) (by simpa using hr.le))
      ((hd x hx).trans_le (min_le_right _ _))
    simpa only [Function.comp_apply, e.left_inv (hmap hx)] using h
