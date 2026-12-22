import OMAReductions.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1

/-!
# Proof of ReedOmegaDeltaChi.reed_conjecture_-_6_-_2.R1.H1

De Bruijn–Erdős compactness theorem for 5-colorability: endow `V → Fin 5` with the product
topology of the discrete topology on `Fin 5` (compact by Tychonoff). Each edge `e = (u, v)`
imposes the closed condition `c u ≠ c v`, and every finite family of edges is simultaneously
satisfiable by extending a 5-coloring of their finite vertex set. By the finite intersection
property for compact spaces, a global 5-coloring of `G` exists.
-/

open scoped Classical

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1.H1 := by
  intro V G hfin
  letI : TopologicalSpace (Fin 5) := ⊥
  haveI : DiscreteTopology (Fin 5) := ⟨rfl⟩
  let E := {p : V × V // G.Adj p.1 p.2}
  let C : E → Set (V → Fin 5) := fun e => {c | c e.1.1 ≠ c e.1.2}
  have hclosed : ∀ e : E, IsClosed (C e) := by
    intro e
    have hcont : Continuous (fun c : V → Fin 5 => (c e.1.1, c e.1.2)) :=
      (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
    have hdiag : IsClosed {p : Fin 5 × Fin 5 | p.1 ≠ p.2} := isClosed_discrete _
    exact hdiag.preimage hcont
  have hfip : ∀ t : Finset E, (⋂ e ∈ t, C e).Nonempty := by
    intro t
    let s : Finset V := t.image (fun e => e.1.1) ∪ t.image (fun e => e.1.2)
    obtain ⟨col⟩ := hfin s
    let c : V → Fin 5 := fun v => if hv : v ∈ s then col ⟨v, hv⟩ else 0
    refine ⟨c, Set.mem_iInter₂.mpr fun e he => ?_⟩
    have h1 : e.1.1 ∈ s := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    have h2 : e.1.2 ∈ s := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    change c e.1.1 ≠ c e.1.2
    simp only [c, dif_pos h1, dif_pos h2]
    exact col.valid e.2
  have hne : (Set.univ ∩ ⋂ e : E, C e).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨t, ht⟩ := (isCompact_univ (X := V → Fin 5)).elim_finite_subfamily_closed C hclosed hempty
    obtain ⟨c, hc⟩ := hfip t
    have hmem : c ∈ Set.univ ∩ ⋂ e ∈ t, C e := Set.mem_inter (Set.mem_univ c) hc
    rw [ht] at hmem
    exact hmem
  obtain ⟨c, hc⟩ := hne
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv
  exact Set.mem_iInter.mp hc.2 ⟨(u, v), huv⟩
