import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R2

/-!
# All-packing and component-local link cores

The K4-free induction can remove a local packing of any positive size.
A matching in a vertex link and a spoke cover for link edges touching
its matched endpoints give such a packing, even when other link
components are present. In the remaining core each supported edge has
at least two incident triangles, and all such local link certificates
fail. The two hypotheses separate small and large support links.

Credit: @pRizz. The removal proof follows @Aryan-Poonacha's parent
reduction, retaining the subgraph witness for K4-freeness.
The matching-and-cover method is due to Puleo's reducible-set framework.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2

/-! A matching and a local spoke cover give a removable triangle packing. -/

open Finset

namespace TuzaLinkRemoval

theorem link_remove {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    (M : Finset (V × V)) (C : Finset V) (hm : M.Nonempty) (hc : C.card ≤ M.card)
    (hM : ∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2)
    (hdis : ∀ a ∈ M, ∀ b ∈ M, a ≠ b →
      Disjoint ({a.1,a.2} : Finset V) {b.1,b.2})
    (hcover : ∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
      (∃ p ∈ M, a ∈ ({p.1,p.2} : Finset V) ∨ b ∈ ({p.1,p.2} : Finset V)) →
      a ∈ C ∨ b ∈ C ∨ s(a,b) ∈ M.image (fun p => s(p.1,p.2))) :
    ∃ (P : Finset (Finset V)) (X : Finset (Sym2 V)), P.Nonempty ∧
      (∀ t ∈ P, G.IsNClique 3 t) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      X.card ≤ 2*P.card ∧
      (∀ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u →
        ∀ t ∈ P, (t ∩ u).card ≤ 1) := by
  classical
  let tri : V × V → Finset V := fun p => insert v {p.1,p.2}
  let base : V × V → Sym2 V := fun p => s(p.1,p.2)
  let spoke : V → Sym2 V := fun a => s(v,a)
  let P := M.image tri
  let X := M.image base ∪ C.image spoke
  have hpCard : P.card = M.card := by
    apply card_image_of_injOn
    intro p hp q hq hEq
    by_contra hpq
    have hmem : p.1 ∈ tri q := hEq ▸ mem_insert_of_mem (by simp)
    exact disjoint_left.mp (hdis p hp q hq hpq) (by simp)
      ((mem_insert.mp hmem).resolve_left (hM p hp).1.ne.symm)
  have htri (p : V × V) (hp : p ∈ M) : G.IsNClique 3 (tri p) := by
    obtain ⟨ha,hb,hab⟩ := hM p hp
    refine ⟨?_,?_⟩
    · intro x hx y hy hne
      change x ∈ insert v ({p.1,p.2} : Finset V) at hx
      change y ∈ insert v ({p.1,p.2} : Finset V) at hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      all_goals first | exact (hne rfl).elim | exact ha | exact hb | exact hab |
        exact ha.symm | exact hb.symm | exact hab.symm
    · change (insert v ({p.1,p.2} : Finset V)).card = 3
      rw [card_insert_of_notMem (by simp [ha.ne,hb.ne]), card_pair hab.ne]
  have hpack (t : Finset V) (ht : t ∈ P) (u : Finset V) (hu : u ∈ P) (hne : t ≠ u) :
      (t ∩ u).card ≤ 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    have hpq : p ≠ q := fun h => hne (congrArg tri h)
    have hsingle (x : V) (hx : x ∈ tri p ∩ tri q) : x = v := by
      by_contra hne
      obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
      exact disjoint_left.mp (hdis p hp q hq hpq) ((mem_insert.mp hx1).resolve_left hne)
        ((mem_insert.mp hx2).resolve_left hne)
    exact card_le_one_iff.mpr fun {a b} ha hb => (hsingle a ha).trans (hsingle b hb).symm
  refine ⟨P,X,hm.image tri,?_,hpack,?_,?_⟩
  · rintro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact htri p hp
  · rw [hpCard]
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  · intro u hu t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    apply card_le_one_iff.mpr
    intro a b ha hb
    by_contra hab
    obtain ⟨hat,hau⟩ := mem_inter.mp ha
    obtain ⟨hbt,hbu⟩ := mem_inter.mp hb
    have hadj (x : V) (hx : x ∈ u) (y : V) (hy : y ∈ u) (hxy : x ≠ y) :
        G.Adj x y ∧ s(x,y) ∉ X := SimpleGraph.deleteEdges_adj.mp (hu.1 hx hy hxy)
    by_cases hv : v ∈ u
    · have hmemb : ∃ w ∈ u.erase v, w ∈ ({p.1,p.2} : Finset V) := by
        by_cases hav : a = v
        · have hbv : b ≠ v := fun he => hab (hav.trans he.symm)
          exact ⟨b,mem_erase.mpr ⟨hbv,hbu⟩,(mem_insert.mp hbt).resolve_left hbv⟩
        · exact ⟨a,mem_erase.mpr ⟨hav,hau⟩,(mem_insert.mp hat).resolve_left hav⟩
      obtain ⟨w,hw,hwp⟩ := hmemb
      have hcard : (u.erase v).card = 2 := by rw [card_erase_of_mem hv,hu.2]
      have hpos : 0 < ((u.erase v).erase w).card := by rw [card_erase_of_mem hw,hcard]; decide
      obtain ⟨z,hz⟩ := card_pos.mp hpos
      obtain ⟨hzv,hzu⟩ := mem_erase.mp (mem_erase.mp hz).2
      obtain ⟨hwv,hwu⟩ := mem_erase.mp hw
      have hzw := (mem_erase.mp hz).1
      have hvw := hadj v hv w hwu hwv.symm
      have hvz := hadj v hv z hzu hzv.symm
      have hwz := hadj w hwu z hzu hzw.symm
      rcases hcover w z hvw.1 hvz.1 hwz.1 ⟨p,hp,Or.inl hwp⟩ with h | h | h
      · exact hvw.2 (mem_union_right _ (mem_image.mpr ⟨w,h,rfl⟩))
      · exact hvz.2 (mem_union_right _ (mem_image.mpr ⟨z,h,rfl⟩))
      · exact hwz.2 (mem_union_left _ h)
    · have hav : a ≠ v := fun h => hv (h ▸ hau)
      have hbv : b ≠ v := fun h => hv (h ▸ hbu)
      rcases mem_insert.mp ((mem_insert.mp hat).resolve_left hav) with ha' | ha' <;>
        rcases mem_insert.mp ((mem_insert.mp hbt).resolve_left hbv) with hb' | hb'
      · exact hab (ha'.trans hb'.symm)
      · subst a
        have hb' := mem_singleton.mp hb'
        subst b
        exact (hadj _ hau _ hbu hab).2 (mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩))
      · have ha' := mem_singleton.mp ha'
        subst a
        subst b
        apply (hadj _ hau _ hbu hab).2
        apply mem_union_left
        exact mem_image.mpr ⟨p,hp,Sym2.eq_swap⟩
      · exact hab ((mem_singleton.mp ha').trans (mem_singleton.mp hb').symm)

theorem unique_common_neighbor_removal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {v w z : V} (hvw : G.Adj v w) (hvz : G.Adj v z)
    (hwz : G.Adj w z) (hunique : ∀ q, G.Adj v q → G.Adj w q → q = z) :
    ∃ (P : Finset (Finset V)) (X : Finset (Sym2 V)), P.Nonempty ∧
      (∀ t ∈ P, G.IsNClique 3 t) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      X.card ≤ 2*P.card ∧
      (∀ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u →
        ∀ t ∈ P, (t ∩ u).card ≤ 1) := by
  apply link_remove G v ({(w,z)} : Finset (V × V)) {z} (by simp) (by simp)
  · simpa using And.intro hvw (And.intro hvz hwz)
  · simp
  · intro a b hva hvb hab hmeet
    obtain ⟨p,hp,hincident⟩ := hmeet
    obtain rfl := mem_singleton.mp hp
    simp only [mem_insert, mem_singleton] at hincident
    rcases hincident with (rfl | rfl) | (rfl | rfl)
    · exact Or.inr (Or.inl (mem_singleton.mpr (hunique b hvb hab)))
    · exact Or.inl (mem_singleton_self _)
    · exact Or.inl (mem_singleton.mpr (hunique a hva hab.symm))
    · exact Or.inr (Or.inl (mem_singleton_self _))

end TuzaLinkRemoval

/-! The parent packing removal with its subgraph witness retained. -/

namespace TuzaLinkRemoval

theorem removePackingLE {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (P : Finset (Finset V)) (X : Finset (Sym2 V))
    (hp : P.Nonempty) (ht : ∀ t ∈ P, G.IsNClique 3 t)
    (hd : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
    (hx : X.card ≤ 2 * P.card)
    (hloc : ∀ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u →
      ∀ t ∈ P, (t ∩ u).card ≤ 1)
    (hk : ∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ k - P.card < k ∧
      (∀ T : Finset (Finset V), (∀ t ∈ T, H.IsNClique 3 t) →
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k - P.card) ∧
      (∀ S : Finset (Sym2 V), S.card ≤ 2 * (k - P.card) →
        (H.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 →
        ∃ Y : Finset (Sym2 V), Y.card ≤ 2 * k ∧
          (G.deleteEdges (Y : Set (Sym2 V))).CliqueFree 3) := by
  classical
  let D : Set (Sym2 V) := {e | ∃ t ∈ P, ∀ x ∈ e, x ∈ t}
  let H := G.deleteEdges D
  have hpk := hk P ht hd
  have hpos := hp.card_pos
  have hcross {u : Finset V} (hu : H.IsNClique 3 u) {t : Finset V} (h : t ∈ P) :
      (t ∩ u).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨hat, hau⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbt, hbu⟩ := Finset.mem_inter.mp hb
    by_contra hn
    exact (SimpleGraph.deleteEdges_adj.mp (hu.1 hau hbu hn)).2
      ⟨t, h, Sym2.ball.mpr ⟨hat, hbt⟩⟩
  refine ⟨H, G.deleteEdges_le D, by omega, ?_, ?_⟩
  · intro T hT dT
    have dis : Disjoint P T := by
      apply Finset.disjoint_left.mpr
      intro t hp' ht'
      have h := hcross (hT t ht') hp'
      simp [(ht t hp').card_eq] at h
    have bound := hk (P ∪ T) (by
      intro t hm
      rcases Finset.mem_union.mp hm with h | h
      · exact ht t h
      · exact (hT t h).mono (G.deleteEdges_le D)) (by
      intro t tm u um ne
      rcases Finset.mem_union.mp tm with tP | tT <;>
        rcases Finset.mem_union.mp um with uP | uT
      · exact hd t tP u uP ne
      · exact hcross (hT u uT) tP
      · simpa only [Finset.inter_comm] using hcross (hT t tT) uP
      · exact dT t tT u uT ne)
    rw [Finset.card_union_of_disjoint dis] at bound
    omega
  · intro S hs hfree
    refine ⟨X ∪ S, (Finset.card_union_le _ _).trans (by omega), ?_⟩
    intro u hu
    have hX : (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u := by
      refine ⟨?_, hu.2⟩
      intro a ha b hb hn
      obtain ⟨hG, hY⟩ := SimpleGraph.deleteEdges_adj.mp (hu.1 ha hb hn)
      exact SimpleGraph.deleteEdges_adj.mpr ⟨hG, fun hx' => hY (Finset.mem_union_left S hx')⟩
    apply hfree u
    refine ⟨?_, hu.2⟩
    intro a ha b hb hn
    obtain ⟨hG, hY⟩ := SimpleGraph.deleteEdges_adj.mp (hu.1 ha hb hn)
    refine SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hG, ?_⟩,
      fun hs' => hY (Finset.mem_union_right X hs')⟩
    rintro ⟨t, htp, he⟩
    obtain ⟨hat, hbt⟩ := Sym2.ball.mp he
    exact hn (Finset.card_le_one_iff.mp (hloc u hX t htp)
      (Finset.mem_inter.mpr ⟨hat, ha⟩) (Finset.mem_inter.mpr ⟨hbt, hb⟩))

end TuzaLinkRemoval

/-! Induct over all local packings and retain the component matching obstruction. -/

open TuzaLinkRemoval Finset

/-- The all-packing core with a triangle-support link of size at most ten. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
  G.CliqueFree 4 →
  (∀ P : Finset (Finset V), P.Nonempty →
    (∀ t ∈ P, G.IsNClique 3 t) →
    (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
    ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
      ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
        ∃ t ∈ P, 1 < (t ∩ u).card) →
  (¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
    (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
    (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1,a.2} : Finset V) {b.1,b.2}) ∧
    (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
      (∃ p ∈ M, a ∈ ({p.1,p.2} : Finset V) ∨ b ∈ ({p.1,p.2} : Finset V)) →
      a ∈ C ∨ b ∈ C ∨ s(a,b) ∈ M.image (fun p => s(p.1,p.2)))) →
  (∀ v w, G.Adj v w → (∃ z, G.Adj v z ∧ G.Adj w z) →
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj w a ∧ G.Adj v b ∧ G.Adj w b) →
  (∃ (v : V) (A : Finset V), A.Nonempty ∧ A.card ≤ 10 ∧ ∀ w,
    w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z) →
  (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
  ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- The all-packing core in which every nonempty triangle-support link has size at least eleven. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
  G.CliqueFree 4 →
  (∀ P : Finset (Finset V), P.Nonempty →
    (∀ t ∈ P, G.IsNClique 3 t) →
    (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
    ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
      ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
        ∃ t ∈ P, 1 < (t ∩ u).card) →
  (¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
    (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
    (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1,a.2} : Finset V) {b.1,b.2}) ∧
    (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
      (∃ p ∈ M, a ∈ ({p.1,p.2} : Finset V) ∨ b ∈ ({p.1,p.2} : Finset V)) →
      a ∈ C ∨ b ∈ C ∨ s(a,b) ∈ M.image (fun p => s(p.1,p.2)))) →
  (∀ v w, G.Adj v w → (∃ z, G.Adj v z ∧ G.Adj w z) →
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj w a ∧ G.Adj v b ∧ G.Adj w b) →
  (∀ (v : V) (A : Finset V), A.Nonempty →
    (∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z) → 11 ≤ A.card) →
  (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
  ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem allK4Free (hsmall : H1) (hlarge : H2)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.CliqueFree 4 →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  induction k using Nat.strong_induction_on generalizing G with
  | h k ih =>
    intro hfree hpack
    by_cases hcore : ∀ P : Finset (Finset V), P.Nonempty →
        (∀ t ∈ P, G.IsNClique 3 t) →
        (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
        ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
          ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
            ∃ t ∈ P, 1 < (t ∩ u).card
    · have hno : ¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V),
          M.Nonempty ∧ C.card ≤ M.card ∧
          (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
          (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1,a.2} : Finset V) {b.1,b.2}) ∧
          (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
            (∃ p ∈ M, a ∈ ({p.1,p.2} : Finset V) ∨ b ∈ ({p.1,p.2} : Finset V)) →
            a ∈ C ∨ b ∈ C ∨ s(a,b) ∈ M.image (fun p => s(p.1,p.2))) := by
        rintro ⟨v,M,C,hm,hc,hM,hdis,hcov⟩
        obtain ⟨P,X,hp,ht,hd,hx,hloc⟩ := link_remove G v M C hm hc hM hdis hcov
        obtain ⟨u,hu,t,htp,hbig⟩ := hcore P hp ht hd X hx
        exact (not_lt_of_ge (hloc u hu t htp)) hbig
      have hsecond (v w : V) (hvw : G.Adj v w) (hfirst : ∃ z, G.Adj v z ∧ G.Adj w z) :
          ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj w a ∧ G.Adj v b ∧ G.Adj w b := by
        obtain ⟨z,hvz,hwz⟩ := hfirst
        by_contra hbad
        have huniq (q : V) (hvq : G.Adj v q) (hwq : G.Adj w q) : q = z := by
          by_contra hneq
          exact hbad ⟨q,z,hneq,hvq,hwq,hvz,hwz⟩
        obtain ⟨P,X,hp,ht,hd,hx,hloc⟩ := unique_common_neighbor_removal G hvw hvz hwz huniq
        obtain ⟨u,hu,t,htp,hbig⟩ := hcore P hp ht hd X hx
        exact (not_lt_of_ge (hloc u hu t htp)) hbig
      by_cases hs : ∃ (v : V) (A : Finset V), A.Nonempty ∧ A.card ≤ 10 ∧ ∀ w,
          w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z
      · exact hsmall V G k hfree hcore hno hsecond hs hpack
      · apply hlarge V G k hfree hcore hno hsecond _ hpack
        intro v A hA hlink
        by_contra! hle
        exact hs ⟨v,A,hA,by omega,hlink⟩
    · push Not at hcore
      obtain ⟨P,hp,ht,hd,X,hx,hloc⟩ := hcore
      obtain ⟨H,hHG,hlt,hnext,hlift⟩ :=
        removePackingLE G k P X hp ht hd hx hloc hpack
      have hH : H.CliqueFree 4 := fun K hK => hfree K (hK.mono hHG)
      obtain ⟨S,hs,hS⟩ := ih _ hlt H hH hnext
      exact hlift S hs hS

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2.H1 := by
  intro hsmall hlarge V _ _ G k hfree _ hpack
  exact allK4Free hsmall hlarge V G k hfree hpack

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2
