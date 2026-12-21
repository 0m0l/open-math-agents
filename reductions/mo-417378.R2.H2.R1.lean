import OMAReductions.R_mo_417378_R2

-- Credit: @qixingyiguan
/-!
A dual approach to the lower bound in MO 417378, independent of vertex coloring.
The edge labels are kept throughout, so a dual loop contributes to no cut
and parallel edges remain distinct. The two inputs are plane duality and
the uniform fractional bound for a minimum T-join, with T the odd vertices.
For the latter, weight 1/k on each edge meets every odd cut constraint.
See also the planar Max-Cut / T-join correspondence in arXiv:2606.28478.
-/

namespace OMA.R_mo_417378_R2_H2_R1

open OMA.S_mo_417378 (HasPlanarDrawing edges cutSize)

/-- A planar drawing admits dual endpoints for each edge. Primal cuts
are precisely the edge sets meeting every dual cut evenly. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G →
    ∃ (m : ℕ) (a b : Fin n × Fin n → Fin m),
      ∀ S ⊆ edges G,
        (∃ c : Fin n → Bool, S = (edges G).filter fun e => c e.1 ≠ c e.2) ↔
        ∀ u : Fin m → Bool, (S.filter fun e => u (a e) ≠ u (b e)).card % 2 = 0

/-- Uniform T-join bound for finite multigraphs. If every odd cut has
at least k edges, the full edge set has a parity representative J of
size at most |E|/k. There is no planarity assumption here. -/
def H2 : Prop :=
  ∀ (α : Type) (E : Finset α) (m : ℕ) (a b : α → Fin m) (k : ℕ), 0 < k →
    (∀ u : Fin m → Bool, (E.filter fun e => u (a e) ≠ u (b e)).card % 2 = 1 →
      k ≤ (E.filter fun e => u (a e) ≠ u (b e)).card) →
    ∃ J ⊆ E, k * J.card ≤ E.card ∧
      ∀ u : Fin m → Bool, (J.filter fun e => u (a e) ≠ u (b e)).card % 2 =
        (E.filter fun e => u (a e) ≠ u (b e)).card % 2

/-- No singleton can be orthogonal to all primal cuts. The star of
its first endpoint witnesses this, since the edge has distinct ends. -/
private theorem odd_cut_lower {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n × Fin n → Prop) [DecidablePred p]
    (h : ∀ c : Fin n → Bool,
      (((edges G).filter fun e => c e.1 ≠ c e.2).filter p).card % 2 = 0)
    (ho : ((edges G).filter p).card % 2 = 1) :
    3 ≤ ((edges G).filter p).card := by
  classical
  by_contra hlt
  have one : ((edges G).filter p).card = 1 := by omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp one
  have hem : e ∈ (edges G).filter p := by rw [he]; exact Finset.mem_singleton_self _
  obtain ⟨heG, hp⟩ := Finset.mem_filter.mp hem
  have hlt' : e.1 < e.2 := (Finset.mem_filter.mp heG).2.1
  let c : Fin n → Bool := fun v => decide (v = e.1)
  have sep : c e.1 ≠ c e.2 := by simp [c, hlt'.ne']
  have eq : ((edges G).filter fun f => c f.1 ≠ c f.2).filter p = (edges G).filter p := by
    apply Finset.Subset.antisymm (Finset.filter_subset_filter p (Finset.filter_subset _ _))
    intro f hf
    rw [he, Finset.mem_singleton] at hf
    subst f
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heG, sep⟩, hp⟩
  have hz := h c
  rw [eq] at hz
  omega

/-- Matching cut parities make the complementary edge set even on each cut. -/
private theorem even_remainder {α : Type} [DecidableEq α] {J E : Finset α}
    (hJ : J ⊆ E) (p : α → Prop) [DecidablePred p]
    (hp : (J.filter p).card % 2 = (E.filter p).card % 2) :
    ((E \ J).filter p).card % 2 = 0 := by
  have eq : (E \ J).filter p = E.filter p \ J.filter p := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [eq]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter p hJ)
  omega

theorem main : H1 → H2 → OMA.R_mo_417378_R2.H2 := by
  intro dual joinBound n G drawing _hnc
  obtain ⟨m, a, b, duality⟩ := dual n G drawing
  have lower (u : Fin m → Bool) :
      ((edges G).filter fun e => u (a e) ≠ u (b e)).card % 2 = 1 →
      3 ≤ ((edges G).filter fun e => u (a e) ≠ u (b e)).card := by
    apply odd_cut_lower G
    intro c
    exact (duality _ (Finset.filter_subset (fun e => c e.1 ≠ c e.2) (edges G))).mp ⟨c, rfl⟩ u
  obtain ⟨J, hJ, small, par⟩ := joinBound _ (edges G) m a b 3 (by decide) lower
  have evenCut (u : Fin m → Bool) :
      (((edges G) \ J).filter fun e => u (a e) ≠ u (b e)).card % 2 = 0 :=
    even_remainder hJ _ (par u)
  obtain ⟨c, hc⟩ := (duality (edges G \ J) Finset.sdiff_subset).mpr evenCut
  refine ⟨c, ?_⟩
  unfold cutSize
  rw [← hc]
  have size := Finset.card_sdiff_add_card_eq_card hJ
  omega

end OMA.R_mo_417378_R2_H2_R1

