import OMAReductions.R_arxiv_2602_07331_R1

open SimpleGraph OMA.S_arxiv_2602_07331

-- Reuse proved auxiliaries of the imported R1 reduction by reference.
open private through_two_survivors first_touch path_join high_shore_path
  four_cut_shore_balance isolated_path_mismatch canonical_four_connected
  cut_of_disconnected mono_cut
  from OMAReductions.R_arxiv_2602_07331_R1

namespace H1Proof

private theorem toHalfEnd {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v z y : V} {p : G.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support) (hzy : z ≠ y) :
    ∃ t, (t = u ∨ t = v) ∧ ∃ q : G.Walk z t,
      ∀ w ∈ q.support, w ∈ p.support ∧ w ≠ y := by
  let l := p.takeUntil z hz
  let r := p.dropUntil z hz
  have hlr : (l.append r).IsPath := by simpa [l, r] using hp
  by_cases hyl : y ∈ l.support
  · have hyr : y ∉ r.support := fun h =>
      (hlr.ne_of_mem_support_of_append hzy.symm hyl h) rfl
    exact ⟨v, Or.inr rfl, r, fun w hw =>
      ⟨p.support_dropUntil_subset_support hz hw, fun e => hyr (e ▸ hw)⟩⟩
  · refine ⟨u, Or.inl rfl, l.reverse, fun w hw => ?_⟩
    have hm : w ∈ l.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hw
    exact ⟨p.support_takeUntil_subset_support hz hm, fun e => hyl (e ▸ hm)⟩

-- A failed reroute on a half of the path gives a single blocking vertex.
private theorem halfOrBlock {V : Type} [Fintype V] {G : SimpleGraph V}
    {S : Set V} {u v c : V} {p : G.Walk u v}
    (hp : p.IsPath) (hUV : u ≠ v) (hCU : c ≠ u) (hCV : c ≠ v)
    (hc : c ∈ S) (hS : ∀ z ∈ p.support, z ∈ S) :
    (∃ q : G.Walk u v, q.IsPath ∧ c ∈ q.support ∧ ∀ z ∈ q.support, z ∈ S) ∨
      (∃ y, c ≠ y ∧ ∀ z ∈ p.support, ∀ q : G.Walk c z,
        (∀ w ∈ q.support, w ∈ S ∧ w ≠ y) → False) := by
  classical
  let H := G.induce S
  let a : S := ⟨u, hS _ p.start_mem_support⟩
  let b : S := ⟨v, hS _ p.end_mem_support⟩
  let x : S := ⟨c, hc⟩
  by_cases h : ∀ (y : S) (hxy : x ≠ y), ∃ t : {z : S // z ≠ y},
      (t.val = a ∨ t.val = b) ∧ (H.induce {z | z ≠ y}).Reachable ⟨x, hxy⟩ t
  · obtain ⟨q, hq, hx⟩ := through_two_survivors (G := H)
      (mt (congrArg Subtype.val) hCU) (mt (congrArg Subtype.val) hCV)
      (mt (congrArg Subtype.val) hUV) h
    let f : H →g G := (SimpleGraph.Embedding.induce S).toHom
    have hm (z : V) : z ∈ (q.map f).support ↔ ∃ w ∈ q.support, f w = z := by
      rw [Walk.support_map]
      exact List.mem_map
    refine Or.inl ⟨q.map f, hq.map Subtype.val_injective, (hm c).2 ⟨x, hx, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨w, _, rfl⟩ := (hm z).1 hz
    exact w.property
  · obtain ⟨y, hy⟩ := not_forall.mp h
    obtain ⟨hxy, hblock⟩ := not_forall.mp hy
    have cny : c ≠ y.val := fun e => hxy (Subtype.ext e)
    refine Or.inr ⟨y.val, cny, fun z hz q hq => ?_⟩
    obtain ⟨t, ht, r, hr⟩ := toHalfEnd hp hz (hq _ q.end_mem_support).2
    have hqr : ∀ w ∈ (q.append r).support, w ∈ S ∧ w ≠ y.val := by
      intro w hw
      rcases (Walk.mem_support_append_iff _ _).mp hw with hw | hw
      · exact hq _ hw
      · exact ⟨hS _ (hr _ hw).1, (hr _ hw).2⟩
    let T : Set V := {w | w ∈ S ∧ w ≠ y.val}
    let f : (G.induce T) →g (H.induce {w : S | w ≠ y}) :=
      ⟨fun w => ⟨⟨w.val, w.property.1⟩, fun e => w.property.2 (congrArg Subtype.val e)⟩,
        fun {_ _} e => e⟩
    let dest := f ⟨t, hqr _ (q.append r).end_mem_support⟩
    refine hblock ⟨dest, ?_, ⟨((q.append r).induce T hqr).map f⟩⟩
    rcases ht with rfl | rfl
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)

-- Two single-vertex blockers would give a two-vertex cut from c to the whole path.
private theorem extendMarked {V : Type} [Fintype V] {G : SimpleGraph V}
    {S : Set V} {u v b c : V} {p : G.Walk u v}
    (hp : p.IsPath) (hb : b ∈ p.support) (hub : u ≠ b) (hbv : b ≠ v)
    (hpc : c ∉ p.support) (hc : c ∈ S) (hS : ∀ z ∈ p.support, z ∈ S)
    (reach : ∀ y z, c ≠ y → c ≠ z →
      ∃ t ∈ p.support, ∃ q : G.Walk c t,
        ∀ w ∈ q.support, w ∈ S ∧ w ≠ y ∧ w ≠ z) :
    ∃ q : G.Walk u v, q.IsPath ∧ b ∈ q.support ∧ c ∈ q.support ∧
      ∀ z ∈ q.support, z ∈ S := by
  classical
  let l := p.takeUntil b hb
  let r := p.dropUntil b hb
  have eqp : l.append r = p := p.take_spec hb
  have hp' : (l.append r).IsPath := eqp ▸ hp
  have lin : ∀ z ∈ l.support, z ∈ p.support :=
    fun z hz => p.support_takeUntil_subset_support hb hz
  have rin : ∀ z ∈ r.support, z ∈ p.support :=
    fun z hz => p.support_dropUntil_subset_support hb hz
  have meet : ∀ z ∈ l.support, z ∈ r.support → z = b := fun z hl hr =>
    by_contra fun hz => (hp'.ne_of_mem_support_of_append hz hl hr) rfl
  let L : Set V := {z | z ∈ S ∧ (z ∉ p.support ∨ z ∈ l.support)}
  let R : Set V := {z | z ∈ S ∧ (z ∉ p.support ∨ z ∈ r.support)}
  have cl : c ∈ L := ⟨hc, Or.inl hpc⟩
  have cr : c ∈ R := ⟨hc, Or.inl hpc⟩
  have hl : ∀ z ∈ l.support, z ∈ L := fun z hz => ⟨hS _ (lin _ hz), Or.inr hz⟩
  have hr : ∀ z ∈ r.support, z ∈ R := fun z hz => ⟨hS _ (rin _ hz), Or.inr hz⟩
  have hcu : c ≠ u := fun e => hpc (e.symm ▸ p.start_mem_support)
  have hcb : c ≠ b := fun e => hpc (e.symm ▸ hb)
  have hcv : c ≠ v := fun e => hpc (e.symm ▸ p.end_mem_support)
  rcases halfOrBlock (S := L) hp'.of_append_left hub hcu hcb cl hl with
    ⟨q, hq, hqc, hqL⟩ | ⟨yl, hyl, blockL⟩
  · have hd : ∀ z ∈ q.support, z ∈ r.support → z = b := fun z h1 h2 =>
      meet z ((hqL z h1).2.resolve_left fun h => h (rin z h2)) h2
    refine ⟨q.append r, path_join q r hq hp'.of_append_right hd,
      (Walk.mem_support_append_iff _ _).mpr (Or.inl q.end_mem_support),
      (Walk.mem_support_append_iff _ _).mpr (Or.inl hqc), ?_⟩
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · exact (hqL _ h).1
    · exact hS _ (rin _ h)
  rcases halfOrBlock (S := R) hp'.of_append_right hbv hcb hcv cr hr with
    ⟨q, hq, hqc, hqR⟩ | ⟨yr, hyr, blockR⟩
  · have hd : ∀ z ∈ l.support, z ∈ q.support → z = b := fun z h1 h2 =>
      meet z h1 ((hqR z h2).2.resolve_left fun h => h (lin z h1))
    refine ⟨l.append q, path_join l q hp'.of_append_left hq hd,
      (Walk.mem_support_append_iff _ _).mpr (Or.inl l.end_mem_support),
      (Walk.mem_support_append_iff _ _).mpr (Or.inr hqc), ?_⟩
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · exact hS _ (lin _ h)
    · exact (hqR _ h).1
  · obtain ⟨t, ht, q, hq⟩ := reach yl yr hyl hyr
    obtain ⟨w, hw, q', _, hsub, hfirst⟩ := first_touch q (fun z => z ∈ p.support) ht
    have hwn : w ∈ l.support ∨ w ∈ r.support := by
      apply (Walk.mem_support_append_iff l r).mp
      simpa only [eqp] using hw
    exfalso
    rcases hwn with hwl | hwr
    · refine blockL w hwl q' (fun z hz => ⟨⟨(hq _ (hsub _ hz)).1, ?_⟩, (hq _ (hsub _ hz)).2.1⟩)
      by_cases hz' : z ∈ p.support
      · exact Or.inr (hfirst z hz hz' ▸ hwl)
      · exact Or.inl hz'
    · refine blockR w hwr q' (fun z hz => ⟨⟨(hq _ (hsub _ hz)).1, ?_⟩, (hq _ (hsub _ hz)).2.2⟩)
      by_cases hz' : z ∈ p.support
      · exact Or.inr (hfirst z hz hz' ▸ hwr)
      · exact Or.inl hz'

private theorem pickOutsidePair {V : Type} [DecidableEq V] {I : Finset V}
    (hI : 3 ≤ I.card) (y z : V) : ∃ x ∈ I, x ≠ y ∧ x ≠ z := by
  have hpair : ({y, z} : Finset V).card ≤ 2 := Finset.card_le_two
  obtain ⟨x, hx, hxy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({y, z} : Finset V).card < I.card by omega)
  exact ⟨x, hx, by simpa using hxy⟩

private theorem walkAvoiding {V : Type} {G : SimpleGraph V} {Z : Finset V} {a b : V}
    (h : (G.induce {z | z ∉ Z}).Connected) (ha : a ∉ Z) (hb : b ∉ Z) :
    ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∉ Z := by
  let S : Set V := {z | z ∉ Z}
  obtain ⟨p⟩ := h.preconnected (⟨a, ha⟩ : S) (⟨b, hb⟩ : S)
  let f : (G.induce S) →g G := (SimpleGraph.Embedding.induce S).toHom
  have hs (z : V) (hz : z ∈ (p.map f).support) : z ∉ Z := by
    rw [Walk.support_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.property
  exact ⟨p.map f, hs⟩

private theorem shoreExit {V : Type} {G : SimpleGraph V} {I W : Finset V}
    (boundary : ∀ x ∈ I, ∀ y ∉ I, G.Adj x y → y ∈ W)
    {a b : V} (ha : a ∈ I) (hb : b ∉ I) (p : G.Walk a b) :
    ∃ t ∈ W, ∃ q : G.Walk a t, (∀ z ∈ q.support, z ∈ p.support) ∧
      ∀ z ∈ q.support, z ∈ I ∨ z = t := by
  classical
  obtain ⟨t, ht, q, _, hsub, hfirst⟩ := first_touch p (fun z => z ∉ I) hb
  obtain ⟨d, hd, hdI, hdO⟩ := q.exists_boundary_dart (↑I : Set V) ha ht
  have e : d.snd = t := hfirst _ (q.dart_snd_mem_support_of_mem_darts hd) hdO
  refine ⟨t, e ▸ boundary _ hdI _ hdO d.adj, q, hsub, ?_⟩
  intro z hz
  exact or_iff_not_imp_left.mpr (hfirst z hz)

private theorem shoreArm {n : ℕ} {G : SimpleGraph (Fin n)} {I W : Finset (Fin n)}
    (conn : ∀ Z : Finset (Fin n), Z.card ≤ 3 → (G.induce {z | z ∉ Z}).Connected)
    (size : W.card = 4) (dis : Disjoint I W)
    (boundary : ∀ x ∈ I, ∀ y ∉ I, G.Adj x y → y ∈ W)
    {a t : Fin n} (ha : a ∈ I) (ht : t ∈ W) :
    ∃ p : G.Walk a t, ∀ z ∈ p.support, z ∈ I ∨ z = t := by
  classical
  have hsmall : (W.erase t).card ≤ 3 := by simp [Finset.card_erase_of_mem ht, size]
  obtain ⟨p, hp⟩ := walkAvoiding (conn (W.erase t) hsmall)
    (fun h => Finset.disjoint_left.mp dis ha (Finset.mem_erase.mp h).2)
    (Finset.notMem_erase t W)
  obtain ⟨u, hu, q, hsub, hq⟩ := shoreExit boundary ha
    (fun h => Finset.disjoint_left.mp dis h ht) p
  have eq : u = t := by
    by_contra h
    exact hp _ (hsub _ q.end_mem_support) (Finset.mem_erase.mpr ⟨h, hu⟩)
  subst u
  exact ⟨q, hq⟩

private noncomputable def contacts {V : Type} (G : SimpleGraph V) (I : Finset V) (t : V) :
    Finset V := by
  classical
  exact I.filter (G.Adj t)

private theorem memContacts {V : Type} {G : SimpleGraph V} {I : Finset V} {t x : V} :
    x ∈ contacts G I t ↔ x ∈ I ∧ G.Adj t x := by
  classical
  simp [contacts]

private abbrev Separation {V : Type} (G : SimpleGraph V) (C D W : Finset V) : Prop :=
  C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧
    (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)

private theorem Separation.swap {V : Type} {G : SimpleGraph V} {C D W : Finset V}
    (h : Separation G C D W) : Separation G D C W := by
  obtain ⟨hc, hd, hcd, hcw, hdw, hcover, hsep⟩ := h
  refine ⟨hd, hc, hcd.symm, hdw, hcw, ?_, fun z hz t ht e => hsep t ht z hz e.symm⟩
  intro z
  rcases hcover z with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

private theorem noTwoHighOnShore {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (hconf : IsCycleConformal G) (hdeg : ∀ z, 5 ≤ (G.neighborSet z).ncard)
    (conn : ∀ Z : Finset (Fin n), Z.card ≤ 3 → (G.induce {z | z ∉ Z}).Connected)
    {C D W A B : Finset (Fin n)} (side : Separation G C D W)
    (hW : W.card = 4) (hab : G.IsBipartiteWith A B) (mono : W ⊆ A)
    {b c : Fin n} (hbW : b ∈ W) (hcW : c ∈ W) (hbc : b ≠ c)
    (hb : 3 ≤ (contacts G C b).card) (hc : 3 ≤ (contacts G C c).card) : False := by
  classical
  have balance := (four_cut_shore_balance hG side hW hdeg hab).1
  obtain ⟨_, hD, hCD, hCW, hDW, hcover, hsep⟩ := side
  have outC : ∀ t ∈ W, t ∉ C := fun _ ht h => Finset.disjoint_left.mp hCW h ht
  have bdC : ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → y ∈ W := by
    intro x hx y hy e
    rcases hcover y with h | h | h
    · exact (hy h).elim
    · exact (hsep x hx y h e).elim
    · exact h
  have bdD : ∀ x ∈ D, ∀ y ∉ D, G.Adj x y → y ∈ W := by
    intro x hx y hy e
    rcases hcover y with h | h | h
    · exact (hsep y h x hx e.symm).elim
    · exact (hy h).elim
    · exact h
  -- The endpoints are the other two cut vertices.
  let R := (W.erase b).erase c
  have hcE : c ∈ W.erase b := Finset.mem_erase.mpr ⟨hbc.symm, hcW⟩
  have hRcard : R.card = 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hcE, Finset.card_erase_of_mem hbW, hW]
  obtain ⟨u, v, huv, hR⟩ := Finset.card_eq_two.mp hRcard
  have rem {z} (hz : z ∈ ({u, v} : Finset (Fin n))) : z ≠ c ∧ z ≠ b ∧ z ∈ W := by
    rw [← hR] at hz
    simpa only [R, Finset.mem_erase, and_assoc] using hz
  obtain ⟨huc, hub, huW⟩ := rem (by simp : u ∈ ({u, v} : Finset (Fin n)))
  obtain ⟨hvc, hvb, hvW⟩ := rem (by simp : v ∈ ({u, v} : Finset (Fin n)))
  have cutCases (z) (hz : z ∈ W) : z = b ∨ z = c ∨ z = u ∨ z = v := by
    by_cases hzb : z = b
    · exact Or.inl hzb
    by_cases hzc : z = c
    · exact Or.inr (Or.inl hzc)
    have hzR : z ∈ R := Finset.mem_erase.mpr ⟨hzc, Finset.mem_erase.mpr ⟨hzb, hz⟩⟩
    exact Or.inr (Or.inr (by simpa [hR] using hzR))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card_iff_nontrivial.mp
    (show 1 < (contacts G C b).card by omega)
  obtain ⟨p, hp, hbp, hinside⟩ := high_shore_path conn hW outC bdC
    hbW huW hvW hub.symm hvb.symm huv
    ⟨x, (memContacts.mp hx).1, y, (memContacts.mp hy).1, hxy,
      (memContacts.mp hx).2, (memContacts.mp hy).2⟩
  let I : Finset (Fin n) := C ∪ W
  have cp : c ∉ p.support := by
    intro h
    rcases hinside c h with h | h | h | h
    · exact outC c hcW h
    · exact huc h.symm
    · exact hvc h.symm
    · exact hbc h.symm
  have hpI : ∀ z ∈ p.support, z ∈ (I : Set (Fin n)) := by
    intro z hz
    rcases hinside z hz with h | rfl | rfl | rfl
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ huW
    · exact Finset.mem_union_right _ hvW
    · exact Finset.mem_union_right _ hbW
  have hit (z) (hz : z ∈ W) (hzc : z ≠ c) : z ∈ p.support := by
    rcases cutCases z hz with rfl | e | rfl | rfl
    · exact hbp
    · exact (hzc e).elim
    · exact p.start_mem_support
    · exact p.end_mem_support
  -- Start at a surviving shore neighbor and stop at the first exit from C.
  have reach (y z : Fin n) (hcy : c ≠ y) (hcz : c ≠ z) :
      ∃ t ∈ p.support, ∃ q : G.Walk c t,
        ∀ w ∈ q.support, w ∈ (I : Set (Fin n)) ∧ w ≠ y ∧ w ≠ z := by
    obtain ⟨x, hx, hxy, hxz⟩ := pickOutsidePair hc y z
    obtain ⟨hxC, he⟩ := memContacts.mp hx
    have hxc : x ≠ c := fun e => outC c hcW (e ▸ hxC)
    have hwE : 3 ≤ (W.erase c).card := by simp [Finset.card_erase_of_mem hcW, hW]
    obtain ⟨w, hw, hwy, hwz⟩ := pickOutsidePair hwE y z
    obtain ⟨hwc, hwW⟩ := Finset.mem_erase.mp hw
    let Z : Finset (Fin n) := {c, y, z}
    obtain ⟨q, hq⟩ := walkAvoiding (conn Z Finset.card_le_three)
      (show x ∉ Z by simp [Z, hxc, hxy, hxz])
      (show w ∉ Z by simp [Z, hwc, hwy, hwz])
    obtain ⟨t, ht, r, hsub, hr⟩ := shoreExit bdC hxC (outC w hwW) q
    have avoids (a) (ha : a ∈ r.support) : a ≠ c ∧ a ≠ y ∧ a ≠ z := by
      simpa [Z] using hq _ (hsub _ ha)
    refine ⟨t, hit t ht (avoids _ r.end_mem_support).1, .cons he r, ?_⟩
    intro a ha
    simp only [Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨Finset.mem_union_right _ hcW, hcy, hcz⟩
    · refine ⟨?_, (avoids _ ha).2⟩
      rcases hr _ ha with hi | rfl
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ ht
  obtain ⟨P, hP, hbP, hcP, hPI⟩ :=
    extendMarked hp hbp hub hvb.symm cp (Finset.mem_union_right C hcW) hpI reach
  have allW (z) (hz : z ∈ W) : z ∈ P.support := by
    rcases cutCases z hz with rfl | rfl | rfl | rfl
    · exact hbP
    · exact hcP
    · exact P.start_mem_support
    · exact P.end_mem_support
  obtain ⟨d, hd⟩ := hD
  obtain ⟨qU, hqU⟩ := shoreArm conn hW hDW bdD hd huW
  obtain ⟨qV, hqV⟩ := shoreArm conn hW hDW bdD hd hvW
  let back := (qV.reverse.append qU).toPath
  let Q := back.val
  have hQ : Q.IsPath := back.property
  have hQD (z) (hz : z ∈ Q.support) : z ∈ D ∨ z = u ∨ z = v := by
    have hz' := (qV.reverse.append qU).support_toPath_subset_support hz
    rcases (Walk.mem_support_append_iff _ _).mp hz' with hzV | hzU
    · have : z ∈ qV.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hzV
      rcases hqV z this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases hqU z hzU with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hDI : ∀ z ∈ D, z ∉ I := by
    intro z hz h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hCD h hz
    · exact Finset.disjoint_left.mp hDW hz h
  have long : 1 < P.length := by
    obtain ⟨p₁, p₂, he⟩ := P.mem_support_iff_exists_append.mp hbP
    have h₁ : 0 < p₁.length := Nat.pos_of_ne_zero (fun h =>
      Walk.not_nil_of_ne hub (Walk.length_eq_zero_iff.mp h))
    have h₂ : 0 < p₂.length := Nat.pos_of_ne_zero (fun h =>
      Walk.not_nil_of_ne hvb.symm (Walk.length_eq_zero_iff.mp h))
    rw [he, Walk.length_append]
    omega
  have notFirst {a b : Fin n} (p : G.Walk a b) (hp : p.IsPath) : a ∉ p.support.tail := by
    have hn := hp.support_nodup
    rw [← p.cons_tail_support] at hn
    exact (List.nodup_cons.mp hn).1
  have dis : P.support.tail.Disjoint Q.support.tail := by
    rw [List.disjoint_left]
    intro z hp hq
    rcases hQD z (List.mem_of_mem_tail hq) with h | rfl | rfl
    · exact hDI z h (hPI z (List.mem_of_mem_tail hp))
    · exact notFirst P hP hp
    · exact notFirst Q hQ hq
  have cycle : (P.append Q).IsCycle := hP.isCycle_append hQ dis (Or.inl long)
  have inside : I ∩ (P.append Q).support.toFinset = P.support.toFinset := by
    ext z
    simp only [Finset.mem_inter, List.mem_toFinset, Walk.mem_support_append_iff]
    constructor
    · rintro ⟨hi, hp | hq⟩
      · exact hp
      rcases hQD z hq with h | rfl | rfl
      · exact (hDI z h hi).elim
      · exact P.start_mem_support
      · exact P.end_mem_support
    · exact fun hp => ⟨hPI z hp, Or.inl hp⟩
  have closed : ∀ x ∈ I, x ∉ (P.append Q).support →
      ∀ y ∉ (P.append Q).support, G.Adj x y → y ∈ I := by
    intro x hx hn y _ he
    have hxC : x ∈ C := (Finset.mem_union.mp hx).resolve_right
      (fun h => hn ((Walk.mem_support_append_iff _ _).mpr (Or.inl (allW _ h))))
    by_cases hy : y ∈ C
    · exact Finset.mem_union_left _ hy
    · exact Finset.mem_union_right _ (bdC x hxC y hy he)
  have AW : A ∩ W = W := Finset.inter_eq_right.mpr mono
  have BW : B ∩ W = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_left.mpr fun _ hb hw => Set.disjoint_left.mp hab.disjoint (mono hw) hb)
  have hs : Disjoint (A ∩ C) W := hCW.mono_left Finset.inter_subset_right
  -- Adding the four cut vertices to C reverses the color surplus.
  have diff : ((A ∩ I).card : ℤ) - (B ∩ I).card = 2 := by
    rw [BW, Finset.card_empty, Nat.add_zero] at balance
    dsimp [I]
    rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left B, AW, BW,
      Finset.union_empty, Finset.card_union_of_disjoint hs, hW]
    omega
  have uB : u ∉ B := fun h => Set.disjoint_left.mp hab.disjoint (mono huW) h
  have vB : v ∉ B := fun h => Set.disjoint_left.mp hab.disjoint (mono hvW) h
  refine isolated_path_mismatch hG hab (I := I) ?_ P hP (P.append Q) cycle inside closed hconf
  rw [diff]
  norm_num [mono huW, mono hvW, uB, vB]

-- On each shore at most one terminal has three neighbors. Every terminal
-- would have to have three neighbors on some shore, since W is independent.
private theorem noMonoCut {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (hconf : IsCycleConformal G) (hdeg : ∀ z, 5 ≤ (G.neighborSet z).ncard)
    (conn : ∀ Z : Finset (Fin n), Z.card ≤ 3 → (G.induce {z | z ∉ Z}).Connected)
    {C D W A B : Finset (Fin n)} (side : Separation G C D W)
    (hW : W.card = 4) (hab : G.IsBipartiteWith A B) (mono : W ⊆ A) : False := by
  classical
  let X := W.filter (fun w => 3 ≤ (contacts G C w).card)
  let Y := W.filter (fun w => 3 ≤ (contacts G D w).card)
  have hX : X.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    by_contra hbc
    exact noTwoHighOnShore hG hconf hdeg conn side hW hab mono
      (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hbc
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
  have hY : Y.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    by_contra hbc
    exact noTwoHighOnShore hG hconf hdeg conn side.swap hW hab mono
      (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hbc
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
  have hsub : W ⊆ X ∪ Y := by
    intro w hw
    have hn : (G.neighborSet w).toFinset ⊆ contacts G C w ∪ contacts G D w := by
      intro t ht
      have he : G.Adj w t := Set.mem_toFinset.mp ht
      rcases side.2.2.2.2.2.1 t with ht | ht | ht
      · exact Finset.mem_union_left _ (memContacts.mpr ⟨ht, he⟩)
      · exact Finset.mem_union_right _ (memContacts.mpr ⟨ht, he⟩)
      · exact (Set.disjoint_left.mp hab.disjoint (mono ht)
          (hab.mem_of_mem_adj (mono hw) he)).elim
    have h := (Finset.card_le_card hn).trans (Finset.card_union_le _ _)
    rw [← Set.ncard_eq_toFinset_card'] at h
    have hwdeg := hdeg w
    by_cases hC : 3 ≤ (contacts G C w).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hC⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, by omega⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le X Y)
  omega

end H1Proof

-- In fact such a four-vertex cut cannot exist.
theorem OMA.solution : OMA.R_arxiv_2602_07331_R1.H1 := by
  classical
  intro n G hG hconf hdeg hcut
  obtain ⟨W, hW, hdisc⟩ := hcut
  let v : Fin n := ⟨0, by have h := hG.1; omega⟩
  have horder : 5 ≤ n := by
    have h := (hdeg v).trans (Set.ncard_le_ncard (Set.subset_univ (G.neighborSet v)))
    simpa using h
  obtain ⟨C, D, hside⟩ := cut_of_disconnected (by omega : W.card < n) hdisc
  have conn := canonical_four_connected hG (fun z => (by decide : 4 ≤ 5).trans (hdeg z))
  obtain ⟨A, B, hab⟩ := hG.2.1.exists_isBipartiteWith
  have hab' : G.IsBipartiteWith A.toFinset B.toFinset := by simpa using hab
  exfalso
  rcases mono_cut hG hconf hdeg A B hab W hW hdisc with h | h
  · exact H1Proof.noMonoCut hG hconf hdeg conn hside hW hab'
      (fun _ hw => Set.mem_toFinset.mpr (h hw))
  · exact H1Proof.noMonoCut hG hconf hdeg conn hside hW hab'.symm
      (fun _ hw => Set.mem_toFinset.mpr (h hw))
