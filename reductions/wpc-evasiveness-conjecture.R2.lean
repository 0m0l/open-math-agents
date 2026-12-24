import OMAStatements.S_wpc_evasiveness_conjecture

-- Credit: @KOTATOYADA
/- An ordered matching obstruction on the two faces of the graph cube.
A direction d G selects the edge to flip. Constancy of d along this
flip makes it a matching. The rank is constant on matched pairs and
strictly increases on every inclusion that adds an unmatched edge.
H1 is a sufficient combinatorial obstruction, not an asserted equivalence.
H2 is independent of monotonicity and graph symmetry. -/

namespace OMA.R_wpc_evasiveness_conjecture_R2
open OMA.S_wpc_evasiveness_conjecture SimpleGraph Finset
open scoped Classical

/-- For each potential first edge, one of its faces obstructs every
ordered matching: some matched pair disagrees on the property.
This statement contains no algorithms or decision trees. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : SimpleGraph (Fin n) → Prop), NontrivialMonotoneProperty n P →
    ∀ s ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, ∃ b : Prop,
      let face := fun G : SimpleGraph (Fin n) => (s ∈ G.edgeSet ↔ b)
      ∀ (d : SimpleGraph (Fin n) → Sym2 (Fin n)) (r : SimpleGraph (Fin n) → ℕ),
        (∀ G, face G → d G ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset ∧ d G ≠ s) →
        (∀ G H, face G → face H →
          (∀ e, e ≠ d G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
          d G = d H ∧ r G = r H) →
        (∀ G H, face G → face H → G ≤ H →
          ∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ≠ d G → r G < r H) →
        ∃ G H, face G ∧ face H ∧
          (∀ e, e ≠ d G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) ∧ ¬ (P G ↔ P H)

/-- Given more candidate directions than the tree depth, a monochromatic
ordered matching can use only those directions. No restriction on the
queries themselves, including repeats and diagonal queries. -/
def H2 : Prop :=
  ∀ (n : ℕ) (t : DTree n) (U : Finset (Sym2 (Fin n))),
    U ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset → t.depth < U.card →
    ∃ (d : SimpleGraph (Fin n) → Sym2 (Fin n)) (r : SimpleGraph (Fin n) → ℕ),
      (∀ G, d G ∈ U) ∧
      (∀ G H, (∀ e, e ≠ d G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
        d G = d H ∧ r G = r H ∧ t.eval G = t.eval H) ∧
      ∀ G H, G ≤ H → ∀ e ∈ H.edgeSet, e ∉ G.edgeSet → e ≠ d G → r G < r H

theorem main : H1 → H2 → type_of% @OMA.S_wpc_evasiveness_conjecture.main := by
  intro obstruct pair n P hp t good
  classical
  let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have card : U.card = n.choose 2 := by
    simp only [U,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  by_contra! low
  rw [← card] at low
  cases t with
  | leaf v =>
    obtain ⟨x,hx⟩ := hp.2.2.1
    obtain ⟨y,hy⟩ := hp.2.2.2
    exact hy ((good y).mp (show v = true from (good x).mpr hx))
  | node q l r =>
    rw [DTree.depth] at low
    obtain ⟨s,hs,hq⟩ : ∃ s ∈ U, q = s ∨ q ∉ U := by
      by_cases h : q ∈ U
      · exact ⟨q,h,Or.inl rfl⟩
      obtain ⟨s,hs⟩ := card_pos.mp (show 0 < U.card by omega)
      exact ⟨s,hs,Or.inr h⟩
    obtain ⟨b,block⟩ := obstruct n P hp s hs
    let child := if q = s ∧ b then r else l
    have agree : ∀ G : SimpleGraph (Fin n), (s ∈ G.edgeSet ↔ b) →
        (child.eval G = true ↔ P G) := by
      intro G face
      have same : q ∈ G.edgeSet ↔ q = s ∧ b := by
        rcases hq with h|h
        · rw [h]; simp [face]
        have out : q ∉ G.edgeSet := fun h' => h (mem_edgeFinset.mpr (edgeSet_mono le_top h'))
        have ne : q ≠ s := by rintro rfl; contradiction
        simp [out,ne]
      rw [← good G,DTree.eval]
      by_cases a : q = s ∧ b
      · rw [if_pos (same.mpr a)]
        simp [child,a]
      rw [if_neg (mt same.mp a)]
      simp [child,a]
    have depth : child.depth < (U.erase s).card := by
      have := card_erase_add_one hs
      unfold child
      split <;> omega
    obtain ⟨d,k,mem,flat,inc⟩ := pair n child (U.erase s) (erase_subset _ _) depth
    obtain ⟨G,H,g,h,eq,ne⟩ := block d k
      (fun X _ => ⟨(mem_erase.mp (mem X)).2,(mem_erase.mp (mem X)).1⟩)
      (fun X Y _ _ e => ⟨(flat X Y e).1,(flat X Y e).2.1⟩)
      (fun X Y _ _ => inc X Y)
    apply ne
    rw [← agree G g,← agree H h,(flat G H eq).2.2]

end OMA.R_wpc_evasiveness_conjecture_R2
