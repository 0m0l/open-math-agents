import FormalConjectures.WrittenOnTheWallII.GraphConjecture5

/-! A shortest-path parent at every vertex gives a connected subgraph in
which the last distance layer consists of leaves. Original formalization: @Deldor14; later shortening by others (first-edge case split).
This version: `choose!` for the parent function, merged tree and leaf-count lemmas. -/
open SimpleGraph

namespace OMA.Spheres
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V}

private lemma descend (hc : G.Connected) (a x : V) (hx : x ≠ a) :
    ∃ y, G.Adj x y ∧ G.dist a y + 1 = G.dist a x := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x a
  cases p with
  | nil => exact (hx rfl).elim
  | cons h p =>
    refine ⟨_, h, ?_⟩
    simpa only [Walk.length_cons, length_eq_dist_of_subwalk hp (p.isSubwalk_cons h), G.dist_comm] using hp

open scoped Classical in
private lemma tree_layer (hc : G.Connected) (a : V) (r : ℕ)
    (hr : 0 < r) (hmax : ∀ x, G.dist a x ≤ r) :
    ∃ T : SimpleGraph V, ∃ ht : T ≤ G, T.IsTree ∧
      ∀ x, G.dist a x = r → (G.toSubgraph T ht).degree x = 1 := by
  choose! parent hpar using descend hc a
  let H : SimpleGraph V := .fromRel (fun x y => x ≠ a ∧ y = parent x)
  have hHG : H ≤ G := by
    rintro x y ⟨_, ⟨h,rfl⟩ | ⟨h,rfl⟩⟩
    exacts [(hpar _ h).1, (hpar _ h).1.symm]
  let rec reach (x : V) : H.Reachable x a := by
    by_cases hx : x = a
    · rw [hx]
    · have he : H.Adj x (parent x) := ⟨(hpar x hx).1.ne,.inl ⟨hx,rfl⟩⟩
      exact he.reachable.trans (reach (parent x))
  termination_by G.dist a x
  decreasing_by have := (hpar x hx).2; omega
  obtain ⟨T, hTH, htree⟩ := (⟨fun u v => (reach u).trans (reach v).symm⟩ : H.Connected).exists_isTree_le
  refine ⟨T, hTH.trans hHG, htree, fun x hx => ?_⟩
  rw [degree_toSubgraph]
  have hpos := htree.connected.preconnected.degree_pos_of_nontrivial x
  have hsub : T.neighborFinset x ⊆ {parent x} := by
    intro y hy
    obtain ⟨-, h | ⟨hy',h⟩⟩ := hTH ((T.mem_neighborFinset x y).mp hy)
    · simpa using h.2
    · have := (hpar y hy').2
      rw [← h, hx] at this
      have := hmax y
      omega
  have := Finset.card_le_card hsub
  simp only [card_neighborFinset_eq_degree, Finset.card_singleton] at this
  omega

open scoped Classical in
private lemma leaves_bound [DecidableRel G.Adj] (T : SimpleGraph V) (ht : T ≤ G)
    (hT : T.IsTree) (s : Finset V) (hs : ∀ v ∈ s, (G.toSubgraph T ht).degree v = 1) :
    (s.card : ℝ) ≤ Ls G := by
  have iso : (G.toSubgraph T ht).coe ≃g T :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := by intros; rfl }
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_))
    (le_csSup ⟨(Fintype.card V : ℝ), ?_⟩ ⟨_, ⟨toSubgraph.isSpanning T ht, iso.isTree_iff.mpr hT⟩, rfl⟩)
  · exact Finset.mem_filter.mpr ⟨by simp, hs v hv⟩
  · rintro _ ⟨Z, _,rfl⟩
    exact Nat.cast_le.mpr (Finset.card_le_univ _)

end OMA.Spheres

open OMA.Spheres in
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture5.conjecture5 := by
  intro V _ _ _ G hc
  classical
  apply csSup_le
  · obtain ⟨u,hu⟩ := G.exists_eccent_eq_radius
    exact ⟨_,u,hu,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    change G.eccent v = G.radius at hv
    have htop := G.radius_ne_top_iff.mpr hc
    obtain ⟨T, ht, htree, hleaves⟩ := tree_layer hc v G.radius.toNat
      (Nat.pos_of_ne_zero (by simp [htop, hv ▸ G.eccent_ne_zero v]))
      fun w => ENat.toNat_le_toNat (hv ▸ G.edist_le_eccent) htop
    exact leaves_bound T ht htree _ fun x hx => hleaves x (Finset.mem_filter.mp hx).2
