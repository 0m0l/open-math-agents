import OMAStatements.S_mo_330734

namespace OMA.R_mo_330734_R1
open OMA.S_mo_330734

/-- Linear families of induced edge sets surviving the two deletion rules. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    2*m-1 ≤ G.edgeFinset.card → ∀ F : Finset (Finset (Sym2 (Fin (2*m-1)))), F.Nonempty →
    (∀ E ∈ F, m ≤ E.card ∧ ∃ S, E = inducedEdges G S) →
    (∀ E ∈ F, ∀ D ∈ F, E ⊆ D → E = D) →
    (∀ E ∈ F, ∀ e ∈ E, ∃ D ∈ F, D ≠ E ∧ E ∩ D = {e}) →
    (∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y

/-- Surviving families with a pair of members sharing at least two graph edges. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    2*m-1 ≤ G.edgeFinset.card → ∀ F : Finset (Finset (Sym2 (Fin (2*m-1)))), F.Nonempty →
    (∀ E ∈ F, m ≤ E.card ∧ ∃ S, E = inducedEdges G S) →
    (∀ E ∈ F, ∀ D ∈ F, E ⊆ D → E = D) →
    (∀ E ∈ F, ∀ e ∈ E, ∃ D ∈ F, D ≠ E ∧ E ∩ D = {e}) →
    (∃ E ∈ F, ∃ D ∈ F, E ≠ D ∧ 2 ≤ (E ∩ D).card) →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y

/-- Repair a monochromatic member by flipping one edge, unless another member
meets it in exactly that edge. -/
lemma repair {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {E : Finset α} {e : α}
    (he : e ∈ E) (size : 1 < E.card)
    (missing : ∀ D ∈ F, D ≠ E → E ∩ D ≠ {e})
    (c : α → Bool) (good : ∀ D ∈ F.erase E, ∃ x ∈ D, ∃ y ∈ D, c x ≠ c y) :
    ∃ c' : α → Bool, ∀ D ∈ F, ∃ x ∈ D, ∃ y ∈ D, c' x ≠ c' y := by
  classical
  by_cases mixed : ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y
  · refine ⟨c,fun D hD => ?_⟩
    by_cases same : D=E
    · simpa [same] using mixed
    · exact good D (Finset.mem_erase.mpr ⟨same,hD⟩)
  push Not at mixed
  let c' (x : α) := if x=e then !(c e) else c x
  have flip : c' e ≠ c e := by simp [c']
  refine ⟨c',fun D hD => ?_⟩
  by_cases same : D=E
  · subst D
    obtain ⟨y,hy,ne⟩ := E.exists_mem_ne size e
    exact ⟨e,he,y,hy,by simp [c',ne,mixed y hy e he]⟩
  obtain ⟨x,hx,y,hy,ne⟩ := good D (Finset.mem_erase.mpr ⟨same,hD⟩)
  by_cases member : e ∈ D
  · by_contra! mono
    apply missing D hD same
    ext w
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hw,hd⟩
      by_contra different
      have eqn := mono e member w hd
      rw [show c' w = c w by simp [c',different],mixed w hw e he] at eqn
      exact flip eqn
    · rintro rfl
      exact ⟨he,member⟩
  · have xne : x ≠ e := fun h => member (h ▸ hx)
    have yne : y ≠ e := fun h => member (h ▸ hy)
    exact ⟨x,hx,y,hy,by simpa [c',xne,yne] using ne⟩

lemma induced_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdges G S ⊆ G.edgeFinset := by
  unfold inducedEdges
  exact Finset.filter_subset _ _

theorem main : H1 → H2 → type_of% @OMA.S_mo_330734.main := by
  classical
  intro linear nonlinear m hm G _
  by_cases one : m=1
  · subst m
    refine ⟨fun _ => false,fun S h => False.elim ?_⟩
    have bound : G.edgeFinset.card ≤ 0 := G.card_edgeFinset_le_card_choose_two.trans (by decide)
    have sm := Finset.card_le_card (induced_subset G S)
    omega
  have two : 2 ≤ m := by omega
  let V := Fin (2*m-1)
  let mixed (c : Sym2 V → Bool) (E : Finset (Sym2 V)) := ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y
  have solve (F : Finset (Finset (Sym2 V)))
      (valid : ∀ E ∈ F, m ≤ E.card ∧ ∃ S, E=inducedEdges G S) :
      ∃ c : Sym2 V → Bool, ∀ E ∈ F, mixed c E := by
    induction F using Finset.strongInductionOn with | _ F ih
    by_cases nonempty : F.Nonempty
    swap
    · exact ⟨fun _ => false,fun E hE => (nonempty ⟨E,hE⟩).elim⟩
    by_cases anti : ∀ E ∈ F, ∀ D ∈ F, E ⊆ D → E=D
    swap
    · push Not at anti
      obtain ⟨E,hE,D,hD,sub,ne⟩ := anti
      obtain ⟨c,hc⟩ := ih _ (Finset.erase_ssubset hD) fun X hX => valid X (Finset.mem_of_mem_erase hX)
      refine ⟨c,fun X hX => ?_⟩
      by_cases eqn : X=D
      · subst X
        obtain ⟨x,hx,y,hy,diff⟩ := hc E (Finset.mem_erase.mpr ⟨ne,hE⟩)
        exact ⟨x,sub hx,y,sub hy,diff⟩
      · exact hc X (Finset.mem_erase.mpr ⟨eqn,hX⟩)
    by_cases supported : ∀ E ∈ F, ∀ e ∈ E, ∃ D ∈ F, D ≠ E ∧ E ∩ D = {e}
    swap
    · push Not at supported
      obtain ⟨E,hE,e,he,missing⟩ := supported
      obtain ⟨c,hc⟩ := ih _ (Finset.erase_ssubset hE) fun X hX => valid X (Finset.mem_of_mem_erase hX)
      exact repair he (two.trans (valid E hE).1) missing c hc
    obtain ⟨E,hE⟩ := nonempty
    obtain ⟨size,S,hs⟩ := valid E hE
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    obtain ⟨D,hD,_,single⟩ := supported E hE e he
    obtain ⟨dsize,T,ht⟩ := valid D hD
    have sub : E ∪ D ⊆ G.edgeFinset := Finset.union_subset
      (hs ▸ induced_subset G S) (ht ▸ induced_subset G T)
    have total := Finset.card_le_card sub
    have count := Finset.card_union_add_card_inter E D
    rw [single,Finset.card_singleton] at count
    have dense : 2*m-1 ≤ G.edgeFinset.card := by omega
    by_cases lin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1
    · exact linear m two G dense F ⟨E,hE⟩ valid anti supported lin
    · push Not at lin
      exact nonlinear m two G dense F ⟨E,hE⟩ valid anti supported lin
  let F := (Finset.univ.filter fun S : Finset V => m ≤ (inducedEdges G S).card).image (inducedEdges G)
  obtain ⟨c,hc⟩ := solve F (by
    intro E he
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp he
    exact ⟨(Finset.mem_filter.mp hs).2,S,rfl⟩)
  exact ⟨c,fun S h => hc _ (Finset.mem_image.mpr ⟨S,by simp [h],rfl⟩)⟩

end OMA.R_mo_330734_R1
