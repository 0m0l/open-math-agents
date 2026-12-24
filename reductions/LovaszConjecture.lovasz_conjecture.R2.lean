import FormalConjectures.Wikipedia.LovaszConjecture

-- Credit: @KOTATOYADA
/- Minimize under spanning deletion, then separate one undirected edge
orbit from the rest. In the mixed case every edge crosses components
of the other colour, and each component is itself traceable by induction.
Neither outstanding assertion prescribes the endpoints of the local paths. -/

open SimpleGraph LovaszConjecture

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R2

/-- Edge-transitive case, restricted to minimal transitive spanning graphs. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    (∀ a b c d : V, G.Adj a b → G.Adj c d →
      ∃ e : G ≃g G, (e a = c ∧ e b = d) ∨ (e a = d ∧ e b = c)) →
    HasHamiltonianPath G

/-- Transverse assembly. The edge partition is invariant even under the
full automorphism group. Both colours occur and each gives a partition
into smaller connected graphs with spanning paths already available. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G A B : SimpleGraph V),
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    (∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y) →
    (∀ e : G ≃g G, ∀ x y, A.Adj (e x) (e y) ↔ A.Adj x y) →
    (∀ e : G ≃g G, ∀ x y, B.Adj (e x) (e y) ↔ B.Adj x y) →
    (∃ x y, A.Adj x y) → (∃ x y, B.Adj x y) →
    (∀ x y, A.Adj x y → ¬ B.Reachable x y) →
    (∀ x y, B.Adj x y → ¬ A.Reachable x y) →
    (∀ C : A.ConnectedComponent, HasHamiltonianPath C.toSimpleGraph) →
    (∀ C : B.ConnectedComponent, HasHamiltonianPath C.toSimpleGraph) →
    HasHamiltonianPath G

variable {V : Type} {G A : SimpleGraph V}

private lemma inherit (tr : IsVertexTransitive G)
    (inv : ∀ e : G ≃g G, ∀ x y, A.Adj (e x) (e y) ↔ A.Adj x y) :
    IsVertexTransitive A := by
  intro u v
  obtain ⟨e,he⟩ := tr u v
  exact ⟨⟨e.toEquiv, fun {x y} => inv e x y⟩,he⟩

private lemma component_trans (tr : IsVertexTransitive A) (C : A.ConnectedComponent) :
    IsVertexTransitive C.toSimpleGraph := by
  intro u v
  obtain ⟨e,he⟩ := tr u.val v.val
  have iffmem : ∀ w : V, e w ∈ C.supp ↔ w ∈ C.supp := by
    intro w
    have hu := (C.mem_supp_iff u.val).mp u.property
    have hv := (C.mem_supp_iff v.val).mp v.property
    calc
      e w ∈ C.supp ↔ A.connectedComponentMk (e w) = A.connectedComponentMk (e u.val) := by
        rw [he,hv,C.mem_supp_iff]
      _ ↔ A.Reachable (e w) (e u.val) := ConnectedComponent.eq
      _ ↔ A.Reachable w u.val := Iso.reachable_iff
      _ ↔ w ∈ C.supp := by rw [← ConnectedComponent.eq,hu,C.mem_supp_iff]
  have bij : Set.BijOn e C.supp C.supp := by
    refine ⟨fun w hw => (iffmem w).mpr hw, e.injective.injOn, ?_⟩
    intro w hw
    obtain ⟨z,rfl⟩ := e.surjective w
    exact ⟨z,(iffmem z).mp hw,rfl⟩
  exact ⟨e.induce bij,Subtype.ext he⟩


/-- In a minimal spanning graph no omitted edge may be shortcut by an
invariant subgraph: deleting all such shortcuts preserves reachability. -/
private lemma shortcuts (conn : G.Connected) (tr : IsVertexTransitive G)
    (mini : ∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K)
    (sub : A ≤ G) (inv : ∀ e : G ≃g G, ∀ x y, A.Adj (e x) (e y) ↔ A.Adj x y)
    {x y : V} (edge : G.Adj x y) (reach : A.Reachable x y) : A.Adj x y := by
  let K : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (A.Adj u v ∨ ¬ A.Reachable u v)
    symm := ⟨fun u v h => ⟨h.1.symm,h.2.imp (fun a => a.symm) (fun f a => f a.symm)⟩⟩
    loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have ak : A ≤ K := fun _ _ h => ⟨sub h,Or.inl h⟩
  have kt : IsVertexTransitive K := by
    apply inherit tr
    intro e u v
    let f : A ≃g A := ⟨e.toEquiv, fun {w z} => inv e w z⟩
    have hr : A.Reachable (e u) (e v) ↔ A.Reachable u v := Iso.reachable_iff (φ := f)
    change (G.Adj (e u) (e v) ∧ (A.Adj (e u) (e v) ∨ ¬ A.Reachable (e u) (e v))) ↔
      (G.Adj u v ∧ (A.Adj u v ∨ ¬ A.Reachable u v))
    rw [e.map_rel_iff,inv,hr]
  have kc : K.Connected := by
    refine @Connected.mk V K ?_ conn.nonempty
    intro u v
    obtain ⟨p⟩ := conn.preconnected u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c h p ih =>
      have r : K.Reachable a b := by
        by_cases z : A.Reachable a b
        · exact z.mono ak
        · exact (show K.Adj a b from ⟨h,Or.inr z⟩).reachable
      exact r.trans ih
  have found : K.Adj x y := mini K (fun _ _ h => h.1) kc kt edge
  exact found.2.resolve_right (fun f => f reach)

private lemma smaller [Fintype V] [DecidableEq V] (C : A.ConnectedComponent)
    (sep : ∃ x y, ¬ A.Reachable x y)
    (tr : IsVertexTransitive A)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W < Fintype.card V →
      ∀ L : SimpleGraph W, L.Connected → IsVertexTransitive L → HasHamiltonianPath L) :
    HasHamiltonianPath C.toSimpleGraph := by
  classical
  letI : Fintype C := Fintype.ofFinite _
  have lt : Fintype.card C < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective (fun v : C => v.val) Subtype.val_injective
    intro all
    obtain ⟨x,y,h⟩ := sep
    obtain ⟨u,rfl⟩ := all x
    obtain ⟨v,rfl⟩ := all y
    exact h (C.reachable_of_mem_supp u.property v.property)
  exact ih lt C.toSimpleGraph C.connected_toSimpleGraph (component_trans tr C)

private lemma mixed [Fintype V] [DecidableEq V] (h₂ : H2)
    (conn : G.Connected) (tr : IsVertexTransitive G)
    (mini : ∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W < Fintype.card V →
      ∀ L : SimpleGraph W, L.Connected → IsVertexTransitive L → HasHamiltonianPath L)
    (a b c d : V) (ab : G.Adj a b) (cd : G.Adj c d)
    (diff : ¬ ∃ e : G ≃g G, (e a = c ∧ e b = d) ∨ (e a = d ∧ e b = c)) :
    HasHamiltonianPath G := by
  classical
  let A : SimpleGraph V := {
    Adj := fun x y => ∃ e : G ≃g G, (e a = x ∧ e b = y) ∨ (e a = y ∧ e b = x)
    symm := ⟨by
      rintro x y ⟨e,h⟩
      exact ⟨e,h.symm⟩⟩
    loopless := ⟨by
      rintro x ⟨e,h⟩
      obtain ⟨h₁,h₂⟩ := h.elim id id
      exact ab.ne (e.injective (h₁.trans h₂.symm))⟩ }
  have sub : A ≤ G := by
    rintro x y ⟨e,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact e.map_rel_iff.mpr ab
    · exact (e.map_rel_iff.mpr ab).symm
  have step : ∀ e : G ≃g G, ∀ x y, A.Adj x y → A.Adj (e x) (e y) := by
    rintro e x y ⟨f,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact ⟨f.trans e,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨f.trans e,Or.inr ⟨rfl,rfl⟩⟩
  have inv : ∀ e : G ≃g G, ∀ x y, A.Adj (e x) (e y) ↔ A.Adj x y := by
    intro e x y
    exact ⟨fun h => by simpa using step e.symm _ _ h,step e x y⟩
  let B := G \ A
  have invB : ∀ e : G ≃g G, ∀ x y, B.Adj (e x) (e y) ↔ B.Adj x y := by
    intro e x y
    simp only [B,sdiff_adj,e.map_rel_iff,inv]
  have red : A.Adj a b := ⟨RelIso.refl _,Or.inl ⟨rfl,rfl⟩⟩
  have blue : B.Adj c d := (sdiff_adj ..).mpr ⟨cd,diff⟩
  have subB : B ≤ G := fun _ _ h => ((sdiff_adj ..).mp h).1
  have crossA : ∀ x y, A.Adj x y → ¬ B.Reachable x y := by
    intro x y h r
    exact ((sdiff_adj ..).mp (shortcuts conn tr mini subB invB (sub h) r)).2 h
  have crossB : ∀ x y, B.Adj x y → ¬ A.Reachable x y := by
    intro x y h r
    exact ((sdiff_adj ..).mp h).2 (shortcuts conn tr mini sub inv (subB h) r)
  refine h₂ G A B conn tr mini ?_ inv invB ⟨a,b,red⟩ ⟨c,d,blue⟩ crossA crossB
    (fun C => smaller C ⟨c,d,crossB c d blue⟩ (inherit tr inv) ih)
    (fun C => smaller C ⟨a,b,crossA a b red⟩ (inherit tr invB) ih)
  intro x y
  exact ⟨fun h => or_iff_not_imp_left.mpr fun hn => (sdiff_adj ..).mpr ⟨h,hn⟩,
    fun h => h.elim (fun z => sub z) (fun z => subB z)⟩

theorem main : H1 → H2 → type_of% @LovaszConjecture.lovasz_conjecture := by
  intro h₁ h₂
  suffices aux : ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ L : SimpleGraph W, L.Connected → IsVertexTransitive L → HasHamiltonianPath L by
    intro W _ _ L _ hc ht
    exact aux _ rfl L hc ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hn L lc lt
    obtain ⟨K,sub,⟨kc,kt⟩,km⟩ := exists_minimal_le_of_wellFoundedLT
      (fun J : SimpleGraph W => J.Connected ∧ IsVertexTransitive J) L ⟨lc,lt⟩
    have mini : ∀ J : SimpleGraph W, J ≤ K → J.Connected → IsVertexTransitive J → K ≤ J :=
      fun _ le c t => km ⟨c,t⟩ le
    have path : HasHamiltonianPath K := by
      by_cases et : ∀ a b c d : W, K.Adj a b → K.Adj c d →
          ∃ e : K ≃g K, (e a = c ∧ e b = d) ∨ (e a = d ∧ e b = c)
      · exact h₁ K kc kt mini et
      simp only [not_forall] at et
      obtain ⟨a,b,c,d,ab,cd,diff⟩ := et
      apply mixed h₂ kc kt mini _ a b c d ab cd diff
      intro U _ _ hU
      exact ih _ (hU.trans_eq hn) rfl
    obtain ⟨u,v,p,hp⟩ := path
    exact ⟨u,v,p.map (Hom.ofLE sub),hp.map (Hom.ofLE sub) Function.bijective_id⟩

end OMA.R_LovaszConjecture_lovasz_conjecture_R2
