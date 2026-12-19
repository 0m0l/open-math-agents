import OMAReductions.R_gillibert_fair_traversal_R1
import Mathlib

/-!
Gillibert's fair traversal conjecture, complete joins and the connected-complement case.
For a vertex-transitive graph, the components of the complement have isomorphic induced
graphs. After fixing one component, its internal graph is itself vertex-transitive.
The first step is a construction on explicit product coordinates, for arbitrary such
fibers, whether or not they admit Hamiltonian paths. The second retains only graphs
with connected complement.
-/

namespace OMA.R_gillibert_fair_traversal_R1_H2_R1

open SimpleGraph OMA.S_gillibert_fair_traversal

/-- Fair traversal of the complete join of at least two copies of any nonempty finite
vertex-transitive graph. No traceability hypothesis is required of the fiber. -/
def H1 : Prop :=
  ∀ {F W : Type} [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W] [Nonempty W],
    2 ≤ Fintype.card F → ∀ (H : SimpleGraph W), IsVertexTransitive H →
    ∀ (J : SimpleGraph (F × W)),
      (∀ (f g : F) (x y : W), J.Adj (f,x) (g,y) ↔ (f ≠ g ∨ (f = g ∧ H.Adj x y))) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → _) (P : ∀ i, J.Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ J.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- The co-connected residual part of the open fair traversal step. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    ¬ ((∀ e ∈ G.edgeSet, ∀ d ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = d) ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) →
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → _) (P : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

variable {V W : Type}

theorem fair_map [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (h : ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → _) (P : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k) : ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → _) (P : ∀ i, H.Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ H.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  obtain ⟨r,k,hr,hk,a,b,P,hP,hfreq⟩ := h
  refine ⟨r,k,hr,hk,fun i => φ (a i),fun i => φ (b i),fun i => (P i).map φ.toHom,
    fun i => Walk.IsHamiltonian.map φ.toHom φ.toEquiv.bijective (hP i), ?_⟩
  intro e he
  let d := Sym2.map φ.symm e
  have hd : d∈G.edgeSet := φ.symm.map_mem_edgeSet_iff.2 he
  have hφ : Sym2.map φ d=e := by
    change Sym2.map φ (Sym2.map φ.symm e)=e
    rw [Sym2.map_map]
    have hid : (φ : V → W) ∘ (φ.symm : W → V)=id := funext φ.apply_symm_apply
    rw [hid, Sym2.map_id, id_eq]
  apply Eq.trans _ (hfreq d hd)
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  rw [Walk.edges_map]
  change e∈(P i).edges.map (Sym2.map φ) ↔ d∈(P i).edges
  rw [← hφ]
  exact List.mem_map_of_injective (Sym2.map.injective φ.toEquiv.injective)

theorem component_image (G : SimpleGraph V) (φ : G ≃g G) (x y : V) :
    Gᶜ.connectedComponentMk (φ x) = Gᶜ.connectedComponentMk (φ y) ↔
      Gᶜ.connectedComponentMk x = Gᶜ.connectedComponentMk y := by
  rw [ConnectedComponent.eq,ConnectedComponent.eq]
  let ψ : Gᶜ ≃g Gᶜ :=
    { φ.toEquiv with
      map_rel_iff' := by
        intro x y
        change (φ x ≠ φ y ∧ ¬G.Adj (φ x) (φ y)) ↔ (x ≠ y ∧ ¬G.Adj x y)
        rw [φ.injective.ne_iff,φ.map_rel_iff] }
  exact Iso.reachable_iff (φ := ψ)

theorem main : H1 → H2 → OMA.R_gillibert_fair_traversal_R1.H2 := by
  classical
  intro h1 h2 V _ _ G hg hvt hV hrest
  by_cases hdisc : Gᶜ.Connected
  · exact h2 G hg hdisc hvt hV hrest
  have : Nonempty V := hg.nonempty
  let D := Gᶜ
  let F := D.ConnectedComponent
  let : Fintype F := Fintype.ofFinite F
  let comp : V → F := D.connectedComponentMk
  let z := Classical.arbitrary V
  let W₀ := {v : V // comp v = comp z}
  let : Fintype W₀ := Fintype.ofFinite W₀
  let : Nonempty W₀ := ⟨⟨z,rfl⟩⟩
  let H : SimpleGraph W₀ := G.induce {v | comp v = comp z}
  have onto (c : F) : ∃ v : V, comp v=c := by
    induction c using ConnectedComponent.ind with
    | _ v => exact ⟨v,rfl⟩
  choose rep hrep using onto
  choose φ hφ using fun c => hvt z (rep c)
  have block (c : F) (v : V) : comp (φ c v)=c ↔ comp v=comp z := by
    have h : comp (φ c z)=c := (congrArg comp (hφ c)).trans (hrep c)
    calc
      _ ↔ comp (φ c v) = comp (φ c z) := by rw [h]
      _ ↔ _ := component_image G (φ c) v z
  have hH : IsVertexTransitive H := by
    intro a b
    obtain ⟨π,hπ⟩ := hvt a.1 b.1
    have hπ₀ : comp (π a.1)=comp z := (congrArg comp hπ).trans b.2
    have pres (x : V) : comp x=comp z ↔ comp (π x)=comp z := by
      calc
        _ ↔ comp x=comp a.1 := by rw [a.2]
        _ ↔ comp (π x)=comp (π a.1) := (component_image G π x a.1).symm
        _ ↔ _ := by rw [hπ₀]
    let ρ : W₀ ≃ W₀ := π.toEquiv.subtypeEquiv pres
    let π' : H ≃g H := { ρ with map_rel_iff' := fun {x y} => π.map_rel_iff }
    exact ⟨π',Subtype.ext hπ⟩
  let enc (p : F × W₀) := φ p.1 p.2.1
  have atBlock (p : F × W₀) : comp (enc p)=p.1 := (block p.1 _).2 p.2.2
  have hbij : Function.Bijective enc := by
    constructor
    · rintro ⟨c,x⟩ ⟨d,y⟩ he
      have hcd := (atBlock (c,x)).symm.trans ((congrArg comp he).trans (atBlock (d,y)))
      change c=d at hcd
      subst d
      exact congrArg (Prod.mk c) (Subtype.ext ((φ c).injective he))
    · intro v
      let c := comp v
      let x := (φ c).symm v
      have hx : comp x=comp z := (block c x).1 (by rw [show φ c x=v from (φ c).apply_symm_apply _])
      exact ⟨(c,⟨x,hx⟩),(φ c).apply_symm_apply _⟩
  let J : SimpleGraph (F × W₀) :=
    { Adj := fun a b => a.1 ≠ b.1 ∨ (a.1 = b.1 ∧ H.Adj a.2 b.2)
      symm := ⟨by rintro a b (h|⟨e,h⟩); exact Or.inl h.symm; exact Or.inr ⟨e.symm,h.symm⟩⟩
      loopless := ⟨by simp⟩ }
  let iso : J ≃g G :=
    { Equiv.ofBijective enc hbij with
      map_rel_iff' := by
        rintro ⟨c,x⟩ ⟨d,y⟩
        change G.Adj (φ c x.1) (φ d y.1) ↔ (c≠d ∨ (c=d ∧ G.Adj x.1 y.1))
        by_cases hcd : c=d
        · subst d; simpa using (φ c).map_rel_iff (a := x.1) (b := y.1)
        · have hfar : comp (φ c x.1) ≠ comp (φ d y.1) := by
            simpa only [(block c x.1).2 x.2,(block d y.1).2 y.2] using hcd
          refine ⟨fun _ => Or.inl hcd,fun _ => ?_⟩
          by_contra nh
          exact hfar (ConnectedComponent.connectedComponentMk_eq_of_adj (G := D)
            ⟨fun he => hfar (congrArg comp he), nh⟩) }
  have hcF : 2≤Fintype.card F := by
    apply Fintype.one_lt_card_iff_nontrivial.2
    by_contra hn
    have : Subsingleton F := not_nontrivial_iff_subsingleton.1 hn
    exact hdisc ⟨fun x y => ConnectedComponent.exact (Subsingleton.elim (comp x) (comp y))⟩
  exact fair_map iso (h1 hcF H hH J (fun _ _ _ _ => Iff.rfl))

end OMA.R_gillibert_fair_traversal_R1_H2_R1
