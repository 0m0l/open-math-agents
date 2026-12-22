import OMAStatements.S_mo_380218

/-!
The size bound follows by suppressing subdivision vertices away from the split edge. The proof
tracks the retained vertices and shows that two eligible suppressions can be reordered.

The line-graph characterization matches each admissible suppression with a contraction in the
underlying graph. Separate subcubic and claw-free hosts prove the degree and triangle conditions.
-/

namespace Mo380218Degree


open SimpleGraph hiding degree
open OMA.S_mo_380218
open scoped BigOperators

/-- An induced copy can only shrink the neighbor set. -/
theorem degree_le_of_copy {G H : FiniteGraph} (f : G.graph ↪g H.graph) (u : Fin G.order) :
    degree G u ≤ degree H (f u) := by
  unfold degree
  exact Nat.card_le_card_of_injective
    (fun v : G.graph.neighborSet u => (⟨f v.val, f.map_adj_iff.2 v.property⟩ :
      H.graph.neighborSet (f u)))
    (fun v w h => Subtype.ext (f.injective (congrArg Subtype.val h)))

theorem degree_le_of_iso {G H : FiniteGraph} (f : G.graph ≃g H.graph) (u : Fin G.order) :
    degree G u ≤ degree H (f u) :=
  degree_le_of_copy f.toEmbedding u

private def ClawFreeAt {V : Type*} (G : SimpleGraph V) (u : V) : Prop :=
  ∀ x y z : V, G.Adj u x → G.Adj u y → G.Adj u z →
    x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

private def ClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u, ClawFreeAt G u

/-- Suppression preserves the neighbor count of each remaining vertex. -/
private theorem suppression_degree_eq {G H : FiniteGraph}
    {z x y : Fin G.order} (hxy : x ≠ y) (hnotxy : ¬ G.graph.Adj x y)
    (hz : ∀ w, G.graph.Adj z w ↔ w = x ∨ w = y)
    (f : Fin H.order ↪ Fin G.order) (hrange : Set.range f = {w | w ≠ z})
    (hAdj : ∀ a b, H.graph.Adj a b ↔ a ≠ b ∧
      (G.graph.Adj (f a) (f b) ∨ (G.graph.Adj (f a) z ∧ G.graph.Adj (f b) z)))
    (u : Fin H.order) : degree H u = degree G (f u) ∧
      (ClawFreeAt G.graph (f u) → ClawFreeAt H.graph u) := by
  classical
  have hnz (w : Fin H.order) : f w ≠ z := by
    have hw : f w ∈ Set.range f := ⟨w, rfl⟩
    rwa [hrange] at hw
  have preimage (w : Fin G.order) (hw : w ≠ z) : ∃ v, f v = w := by
    change w ∈ Set.range f
    rw [hrange]
    exact hw
  let mapNbr : H.graph.neighborSet u → G.graph.neighborSet (f u) := fun v =>
    if hreal : G.graph.Adj (f u) (f v.val) then ⟨f v.val, hreal⟩ else
      ⟨z, by
        rcases ((hAdj u v.val).1 v.property).2 with hg | ⟨hg, _⟩
        · exact (hreal hg).elim
        · exact hg⟩
  have neighbor_ne_u (a : H.graph.neighborSet u) : f u ≠ f a.val :=
    fun h => ((hAdj u a.val).1 a.property).1 (f.injective h)
  have other_endpoint (a b : H.graph.neighborSet u)
      (hu : G.graph.Adj (f u) z) (ha : G.graph.Adj (f a.val) z)
      (hb : G.graph.Adj (f b.val) z) : a = b := by
    have huEnd := (hz _).1 hu.symm
    have haEnd := (hz _).1 ha.symm
    have hbEnd := (hz _).1 hb.symm
    apply Subtype.ext
    apply f.injective
    rcases huEnd with hu | hu
    · exact (haEnd.resolve_left (fun hax => neighbor_ne_u a (hu.trans hax.symm))).trans
        (hbEnd.resolve_left (fun hbx => neighbor_ne_u b (hu.trans hbx.symm))).symm
    · exact (haEnd.resolve_right (fun hay => neighbor_ne_u a (hu.trans hay.symm))).trans
        (hbEnd.resolve_right (fun hby => neighbor_ne_u b (hu.trans hby.symm))).symm
  have virtual (a : H.graph.neighborSet u) (hn : ¬ G.graph.Adj (f u) (f a.val)) :
      G.graph.Adj (f u) z ∧ G.graph.Adj (f a.val) z :=
    ((hAdj u a.val).1 a.property).2.resolve_left hn
  have hinj : Function.Injective mapNbr := by
    intro v w he
    have he' := congrArg Subtype.val he
    by_cases hv : G.graph.Adj (f u) (f v.val) <;>
      by_cases hw : G.graph.Adj (f u) (f w.val)
    · exact Subtype.ext (f.injective (by simpa [mapNbr, hv, hw] using he'))
    · exact (hnz _ (by simpa [mapNbr, hv, hw] using he')).elim
    · exact (hnz _ (by simpa [mapNbr, hv, hw] using he'.symm)).elim
    · exact other_endpoint v w (virtual v hv).1 (virtual v hv).2 (virtual w hw).2
  have hsurj : Function.Surjective mapNbr := by
    intro w
    by_cases hw : w.val = z
    · have hu : G.graph.Adj (f u) z := hw ▸ w.property
      have hx : G.graph.Adj z x := (hz x).2 (Or.inl rfl)
      have hy : G.graph.Adj z y := (hz y).2 (Or.inr rfl)
      have get (a : Fin G.order) (ha : G.graph.Adj z a)
          (hua : f u ≠ a) (hn : ¬ G.graph.Adj (f u) a) :
          ∃ v, mapNbr v = w := by
        obtain ⟨v, hv⟩ := preimage a ha.ne.symm
        have hvu : u ≠ v := fun h => hua ((congrArg f h).trans hv)
        have hvz : G.graph.Adj (f v) z := hv.symm ▸ ha.symm
        let k : H.graph.neighborSet u := ⟨v, (hAdj u v).2 ⟨hvu, Or.inr ⟨hu, hvz⟩⟩⟩
        refine ⟨k, Subtype.ext ?_⟩
        have hno : ¬ G.graph.Adj (f u) (f v) := fun h => hn (hv ▸ h)
        simp [mapNbr, k, hno, hw]
      rcases (hz _).1 hu.symm with hux | huy
      · exact get y hy (hux.symm ▸ hxy) (by simpa [hux] using hnotxy)
      · exact get x hx (huy.symm ▸ hxy.symm) (by
          intro h
          exact hnotxy (huy ▸ h.symm))
    · obtain ⟨v, hv⟩ := preimage w.val hw
      have hreal : G.graph.Adj (f u) (f v) := hv.symm ▸ w.property
      have huv : u ≠ v := fun h => hreal.ne (congrArg f h)
      let k : H.graph.neighborSet u := ⟨v, (hAdj u v).2 ⟨huv, Or.inl hreal⟩⟩
      refine ⟨k, Subtype.ext ?_⟩
      dsimp only [mapNbr, k]
      rw [dif_pos hreal]
      exact hv
  refine ⟨Nat.card_eq_of_bijective mapNbr ⟨hinj, hsurj⟩, ?_⟩
  have reflect_adj (a b : H.graph.neighborSet u)
      (hab : G.graph.Adj (mapNbr a).val (mapNbr b).val) : H.graph.Adj a.val b.val := by
    have hs : a ≠ b := fun h => hab.ne (congrArg (fun t => (mapNbr t).val) h)
    have hne : a.val ≠ b.val := fun h => hs (Subtype.ext h)
    by_cases ha : G.graph.Adj (f u) (f a.val) <;>
      by_cases hb : G.graph.Adj (f u) (f b.val)
    · exact (hAdj _ _).2 ⟨hne, Or.inl (by simpa [mapNbr, ha, hb] using hab)⟩
    · have hab' : G.graph.Adj (f a.val) z := by simpa [mapNbr, ha, hb] using hab
      exact (hs (other_endpoint a b (virtual b hb).1 hab' (virtual b hb).2)).elim
    · have hab' : G.graph.Adj (f b.val) z := by simpa [mapNbr, ha, hb] using hab.symm
      exact (hs (other_endpoint a b (virtual a ha).1 (virtual a ha).2 hab')).elim
    · have hab' : G.graph.Adj z z := by simpa only [mapNbr, dif_neg ha, dif_neg hb] using hab
      exact (hab'.ne rfl).elim
  intro hcl a b c ha hb hc hab hac hbc
  let a' : H.graph.neighborSet u := ⟨a, ha⟩
  let b' : H.graph.neighborSet u := ⟨b, hb⟩
  let c' : H.graph.neighborSet u := ⟨c, hc⟩
  have separate (v w : H.graph.neighborSet u) (h : v.val ≠ w.val) :
      (mapNbr v).val ≠ (mapNbr w).val :=
    fun he => h (congrArg Subtype.val (hinj (Subtype.ext he)))
  rcases hcl (mapNbr a').val (mapNbr b').val (mapNbr c').val
      (mapNbr a').property (mapNbr b').property (mapNbr c').property
      (separate _ _ hab) (separate _ _ hac) (separate _ _ hbc) with h | h | h
  · exact Or.inl (reflect_adj a' b' h)
  · exact Or.inr (Or.inl (reflect_adj a' c' h))
  · exact Or.inr (Or.inr (reflect_adj b' c' h))

theorem degree_le_of_suppression {G H : FiniteGraph} (h : Suppression G H) :
    ∀ u : Fin H.order, ∃ v : Fin G.order, degree H u ≤ degree G v := by
  obtain ⟨z, x, y, hxy, hnotxy, hz, f, hrange, hAdj⟩ := h
  intro u
  exact ⟨f u, (suppression_degree_eq hxy hnotxy hz f hrange hAdj u).1.le⟩

private theorem degree_bound_lifts_suppression {G H : FiniteGraph} (h : Suppression G H)
    {d : ℕ} (hd : 2 ≤ d) (hH : ∀ u, degree H u ≤ d) :
    ∀ v, degree G v ≤ d := by
  obtain ⟨z, x, y, hxy, hnotxy, hz, f, hrange, hAdj⟩ := h
  intro v
  by_cases hv : v = z
  · subst v
    let a : G.graph.neighborSet z := ⟨x, (hz x).2 (Or.inl rfl)⟩
    let b : G.graph.neighborSet z := ⟨y, (hz y).2 (Or.inr rfl)⟩
    let g : Fin 2 → G.graph.neighborSet z := ![a,b]
    have hg : Function.Surjective g := by
      rintro ⟨w, hw⟩
      rcases (hz w).1 hw with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hb : degree G z ≤ 2 := by
      simpa only [degree, Nat.card_fin] using Nat.card_le_card_of_surjective g hg
    exact hb.trans hd
  · have hf : v ∈ Set.range f := by
      rw [hrange]
      exact hv
    obtain ⟨a, rfl⟩ := hf
    rw [← (suppression_degree_eq hxy hnotxy hz f hrange hAdj a).1]
    exact hH a

theorem degree_bound_lifts_subdivision {H S : FiniteGraph} (h : IsSubdivision H S)
    {d : ℕ} (hd : 2 ≤ d) (hH : ∀ u, degree H u ≤ d) :
    ∀ v, degree S v ≤ d := by
  induction h with
  | refl => exact hH
  | tail _ step ih =>
    apply ih
    rcases step with hs | he
    · exact degree_bound_lifts_suppression hs hd hH
    · obtain ⟨e⟩ := he
      exact fun v => (degree_le_of_iso e v).trans (hH (e v))

theorem degree_bound_of_subdivision {H S : FiniteGraph} (h : IsSubdivision H S) (d : ℕ)
    (hS : ∀ v, degree S v ≤ d) : ∀ u, degree H u ≤ d := by
  induction h with
  | refl => exact hS
  | tail _ hstep ih =>
    intro u
    rcases hstep with hs | hi
    · obtain ⟨v, hv⟩ := degree_le_of_suppression hs u
      exact hv.trans (ih v)
    · obtain ⟨f⟩ := hi
      exact (degree_le_of_iso f.symm u).trans (ih (f.symm u))

theorem degree_bound_of_topological_minor {G H : FiniteGraph}
    (h : IsInducedTopologicalMinor H G.graph) (d : ℕ) (hd : ∀ u, degree G u ≤ d) :
    ∀ u, degree H u ≤ d := by
  obtain ⟨S, hS, ⟨f⟩⟩ := h
  exact degree_bound_of_subdivision hS d fun v => (degree_le_of_copy f v).trans (hd (f v))


private def moves {n : ℕ} (p q : Fin n) (v : Fin n) : Prop := v = p ∨ v = q

/-- Split off the edges to two neighbors. The additional vertex is 0. -/
private def splitAdj (G : FiniteGraph) (u p q : Fin G.order) :
    Fin (G.order + 1) → Fin (G.order + 1) → Prop :=
  Fin.cases (Fin.cases False (fun j => j = u ∨ moves p q j))
    (fun i => Fin.cases (i = u ∨ moves p q i)
      (fun j => G.graph.Adj i j ∧ ¬ ((i = u ∧ moves p q j) ∨ (j = u ∧ moves p q i))))

private abbrev splitGraph (G : FiniteGraph) (u p q : Fin G.order) : FiniteGraph where
  order := G.order + 1
  graph := {
    Adj := splitAdj G u p q
    symm := by
      constructor
      intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact hij
      · exact hij
      · exact hij
      · exact ⟨hij.1.symm, fun h => hij.2 h.symm⟩
    loopless := by
      constructor
      intro i
      cases i using Fin.cases
      · exact id
      · exact fun h => h.1.ne rfl }

@[simp] private theorem split_zero_zero (G : FiniteGraph) (u p q : Fin G.order) :
    ¬ (splitGraph G u p q).graph.Adj 0 0 := id

@[simp] private theorem split_zero_succ (G : FiniteGraph) (u p q j : Fin G.order) :
    (splitGraph G u p q).graph.Adj 0 j.succ ↔ j = u ∨ moves p q j := Iff.rfl

@[simp] private theorem split_succ_zero (G : FiniteGraph) (u p q i : Fin G.order) :
    (splitGraph G u p q).graph.Adj i.succ 0 ↔ i = u ∨ moves p q i := Iff.rfl

@[simp] private theorem split_succ_succ (G : FiniteGraph) (u p q i j : Fin G.order) :
    (splitGraph G u p q).graph.Adj i.succ j.succ ↔
      G.graph.Adj i j ∧ ¬ ((i = u ∧ moves p q j) ∨ (j = u ∧ moves p q i)) := Iff.rfl

private def collapseAt {n : ℕ} (u : Fin n) : Fin (n + 1) → Fin n := Fin.cases u id

/-- Identifies the new vertex with one old vertex and only that vertex. -/
private theorem finCases_fiber {n : ℕ} (u : Fin n) (i j : Fin (n + 1)) :
    collapseAt u i = collapseAt u j ↔
      i = j ∨ (i = 0 ∧ j = u.succ) ∨ (i = u.succ ∧ j = 0) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [collapseAt, eq_comm]

private theorem split_contraction {G : FiniteGraph} {u p q : Fin G.order}
    (hp : G.graph.Adj u p) (hq : G.graph.Adj u q) :
    Contraction (splitGraph G u p q) G := by
  let f : Fin (G.order + 1) → Fin G.order := collapseAt u
  have hmove (i : Fin G.order) (h : moves p q i) : G.graph.Adj u i := by
    rcases h with rfl | rfl
    · exact hp
    · exact hq
  refine ⟨0, u.succ, (split_zero_succ G u p q u).2 (Or.inl rfl),
    f, fun i => ⟨i.succ, rfl⟩, finCases_fiber u, ?_⟩
  intro i j
  refine ⟨fun hij => ⟨hij.ne, ?_⟩, ?_⟩
  · by_cases hm : (i = u ∧ moves p q j) ∨ (j = u ∧ moves p q i)
    · rcases hm with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
      · exact ⟨0, j.succ, rfl, rfl, (split_zero_succ ..).2 (Or.inr hj)⟩
      · exact ⟨i.succ, 0, rfl, rfl, (split_succ_zero ..).2 (Or.inr hi)⟩
    · exact ⟨i.succ, j.succ, rfl, rfl, (split_succ_succ ..).2 ⟨hij, hm⟩⟩
  · rintro ⟨hne, a, b, rfl, rfl, hab⟩
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (split_zero_zero G u p q hab).elim
    · exact hmove _ (((split_zero_succ ..).1 hab).resolve_left fun h => hne h.symm)
    · exact (hmove _ (((split_succ_zero ..).1 hab).resolve_left hne)).symm
    · exact ((split_succ_succ ..).1 hab).1

private theorem split_degree_new (G : FiniteGraph) (u p q : Fin G.order) :
    degree (splitGraph G u p q) 0 ≤ 3 := by
  let S := splitGraph G u p q
  let a : S.graph.neighborSet 0 := ⟨u.succ, (split_zero_succ G u p q u).2 (Or.inl rfl)⟩
  let b : S.graph.neighborSet 0 := ⟨p.succ, (split_zero_succ G u p q p).2 (Or.inr (Or.inl rfl))⟩
  let c : S.graph.neighborSet 0 := ⟨q.succ, (split_zero_succ G u p q q).2 (Or.inr (Or.inr rfl))⟩
  let f : Fin 3 → S.graph.neighborSet 0 := ![a,b,c]
  have hf : Function.Surjective f := by
    rintro ⟨v, hv⟩
    cases v using Fin.cases with
    | zero => exact (split_zero_zero G u p q hv).elim
    | succ j =>
      rcases (split_zero_succ G u p q j).1 hv with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  simpa [degree, S] using Nat.card_le_card_of_surjective f hf

private theorem split_degree_other {G : FiniteGraph} {u p q i : Fin G.order}
    (hp : G.graph.Adj u p) (hq : G.graph.Adj u q) (hi : i ≠ u) :
    degree (splitGraph G u p q) i.succ ≤ degree G i := by
  let S := splitGraph G u p q
  let collapse : Fin (G.order + 1) → Fin G.order := collapseAt u
  have hto (t : S.graph.neighborSet i.succ) : G.graph.Adj i (collapse t.val) := by
    rcases t with ⟨j, hj⟩
    cases j using Fin.cases with
    | zero =>
      rcases ((split_succ_zero G u p q i).1 hj).resolve_left hi with h | h
      · simpa [collapse, collapseAt, h] using hp.symm
      · simpa [collapse, collapseAt, h] using hq.symm
    | succ j => exact ((split_succ_succ ..).1 hj).1
  let f : S.graph.neighborSet i.succ → G.graph.neighborSet i := fun t => ⟨collapse t.val, hto t⟩
  have incompatible (x y : S.graph.neighborSet i.succ)
      (hx : x.val = 0) (hy : y.val = u.succ) : False := by
    have hzero : S.graph.Adj i.succ 0 := hx ▸ x.property
    have hsucc : S.graph.Adj i.succ u.succ := hy ▸ y.property
    exact ((split_succ_succ ..).1 hsucc).2
      (Or.inr ⟨rfl, ((split_succ_zero ..).1 hzero).resolve_left hi⟩)
  apply Nat.card_le_card_of_injective f
  intro x y hxy
  rcases (finCases_fiber u x.val y.val).1 (congrArg Subtype.val hxy) with h | h | h
  · exact Subtype.ext h
  · exact (incompatible x y h.1 h.2).elim
  · exact (incompatible y x h.2 h.1).elim

private theorem split_degree_less {G : FiniteGraph} {u p q : Fin G.order}
    (hp : G.graph.Adj u p) (hq : G.graph.Adj u q) (hpq : p ≠ q) :
    degree (splitGraph G u p q) u.succ < degree G u := by
  classical
  let S := splitGraph G u p q
  let collapse : Fin (G.order + 1) → Fin G.order := collapseAt p
  have hto (t : S.graph.neighborSet u.succ) : G.graph.Adj u (collapse t.val) := by
    rcases t with ⟨j, hj⟩
    cases j using Fin.cases with
    | zero => exact hp
    | succ j => exact ((split_succ_succ ..).1 hj).1
  let f : S.graph.neighborSet u.succ → G.graph.neighborSet u := fun t => ⟨collapse t.val, hto t⟩
  have forbidden (j : Fin G.order) (hj : moves p q j) :
      ¬ S.graph.Adj u.succ j.succ := by
    intro ha
    exact ((split_succ_succ ..).1 ha).2 (Or.inl ⟨rfl, hj⟩)
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases (finCases_fiber p x.val y.val).1 (congrArg Subtype.val hxy) with h | h | h
    · exact Subtype.ext h
    · exact (forbidden p (Or.inl rfl) (h.2 ▸ y.property)).elim
    · exact (forbidden p (Or.inl rfl) (h.1 ▸ x.property)).elim
  have hnotsurj : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨⟨j, hj⟩, heq⟩ := hs ⟨q, hq⟩
    have h : collapse j = q := congrArg Subtype.val heq
    cases j using Fin.cases with
    | zero => exact hpq h
    | succ j => exact forbidden q (Or.inr rfl) (h ▸ hj)
  let _ := Fintype.ofFinite (S.graph.neighborSet u.succ)
  let _ := Fintype.ofFinite (G.graph.neighborSet u)
  simpa only [degree, Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective f hinj hnotsurj

private noncomputable def degreeExcess (G : FiniteGraph) : ℕ :=
  ∑ i : Fin G.order, (degree G i - 3)

private theorem split_excess_less {G : FiniteGraph} {u p q : Fin G.order}
    (hd : 3 < degree G u) (hp : G.graph.Adj u p) (hq : G.graph.Adj u q) (hpq : p ≠ q) :
    degreeExcess (splitGraph G u p q) < degreeExcess G := by
  have hu := split_degree_less hp hq hpq
  have hnew := split_degree_new G u p q
  change (∑ i : Fin (G.order + 1), (degree (splitGraph G u p q) i - 3)) <
    ∑ i : Fin G.order, (degree G i - 3)
  rw [Fin.sum_univ_succ]
  simp only [Nat.sub_eq_zero_of_le hnew, zero_add]
  apply Finset.sum_lt_sum
  · intro i _
    apply Nat.sub_le_sub_right
    by_cases he : i = u
    · subst i
      exact hu.le
    · exact split_degree_other hp hq he
  · exact ⟨u, Finset.mem_univ u, by omega⟩

theorem exists_subcubic_induced_minor_host (H : FiniteGraph) :
    ∃ G : FiniteGraph, IsInducedMinor H G ∧ ∀ u, degree G u ≤ 3 := by
  classical
  let P (k : ℕ) : Prop := ∀ J : FiniteGraph, degreeExcess J = k →
    ∃ G : FiniteGraph, IsInducedMinor J G ∧ ∀ u, degree G u ≤ 3
  suffices h : ∀ k, P k from h (degreeExcess H) H rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro J hk
    by_cases hb : ∀ u, degree J u ≤ 3
    · exact ⟨J, .refl, hb⟩
    push Not at hb
    obtain ⟨u, hu⟩ := hb
    have htwo : 1 < Nat.card (J.graph.neighborSet u) := by
      change 1 < degree J u
      omega
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq⟩ := (Finite.one_lt_card_iff_nontrivial.1 htwo).exists_pair_ne
    have hpq' : p ≠ q := fun h => hpq (Subtype.ext h)
    have hsm : degreeExcess (splitGraph J u p q) < k := by
      rw [← hk]
      exact split_excess_less hu hp hq hpq'
    obtain ⟨G, hG, hdeg⟩ := ih _ hsm _ rfl
    exact ⟨G, hG.tail (Or.inl (split_contraction hp hq)), hdeg⟩

theorem universal_has_degree_le_three {H : FiniteGraph} (hH : HasUniversalImplication H) :
    ∀ u, degree H u ≤ 3 := by
  obtain ⟨G, hG, hdeg⟩ := exists_subcubic_induced_minor_host H
  exact degree_bound_of_topological_minor (hH G hG) 3 hdeg


/-- A suppression is the contraction of either edge incident to the removed vertex. -/
theorem contraction_of_suppression {G H : FiniteGraph} (hs : Suppression G H) :
    Contraction G H := by
  classical
  obtain ⟨z, x, y, hxy, _, hz, f, hRange, hAdj⟩ := hs
  have hzx : G.graph.Adj z x := (hz x).2 (Or.inl rfl)
  have hzy : G.graph.Adj z y := (hz y).2 (Or.inr rfl)
  have hxz : x ≠ z := hzx.ne.symm
  have hfz (a : Fin H.order) : f a ≠ z := by
    have hh : f a ∈ Set.range f := ⟨a, rfl⟩
    rwa [hRange] at hh
  have preimage (v : Fin G.order) (hv : v ≠ z) : ∃ a, f a = v := by
    change v ∈ Set.range f
    rw [hRange]
    exact hv
  let g (v : Fin G.order) (hv : v ≠ z) := (preimage v hv).choose
  have hgf (v : Fin G.order) (hv : v ≠ z) : f (g v hv) = v := (preimage v hv).choose_spec
  let c (v : Fin G.order) : Fin H.order := if hv : v = z then g x hxz else g v hv
  have hcf {v : Fin G.order} (hv : v ≠ z) : f (c v) = v := by
    rw [show c v = g v hv from dif_neg hv, hgf v hv]
  have hcz : f (c z) = x := by
    rw [show c z = g x hxz from dif_pos rfl, hgf x hxz]
  have hcx : c z = c x := f.injective (hcz.trans (hcf hxz).symm)
  have hf (a : Fin H.order) : c (f a) = a := f.injective (hcf (hfz a))
  refine ⟨z, x, hzx, c, fun a => ⟨f a, hf a⟩, ?_, ?_⟩
  · intro a b
    constructor
    · intro hab
      have hab' : f (c a) = f (c b) := congrArg f hab
      by_cases ha : a = z
      · subst a
        by_cases hb : b = z
        · exact Or.inl hb.symm
        · exact Or.inr (Or.inl ⟨rfl, (hcz.symm.trans (hab'.trans (hcf hb))).symm⟩)
      · by_cases hb : b = z
        · subst b
          exact Or.inr (Or.inr ⟨(hcf ha).symm.trans (hab'.trans hcz), rfl⟩)
        · exact Or.inl ((hcf ha).symm.trans (hab'.trans (hcf hb)))
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hcx
      · exact hcx.symm
  · intro a b
    constructor
    · intro hab
      obtain ⟨hn, h⟩ := (hAdj a b).1 hab
      refine ⟨hn, ?_⟩
      rcases h with h | ⟨haz, hbz⟩
      · exact ⟨f a, f b, hf a, hf b, h⟩
      have hn' : f a ≠ f b := fun he => hn (f.injective he)
      rcases (hz _).1 haz.symm with hax | hay
      · exact ⟨z, f b, f.injective (hcz.trans hax.symm), hf b, hbz.symm⟩
      · rcases (hz _).1 hbz.symm with hbx | hby
        · exact ⟨f a, z, hf a, f.injective (hcz.trans hbx.symm), haz⟩
        · exact (hn' (hay.trans hby.symm)).elim
    · rintro ⟨hn, v, w, hv, hw, h⟩
      refine (hAdj a b).2 ⟨hn, ?_⟩
      by_cases hvz : v = z
      · subst v
        have hwz : w ≠ z := h.ne.symm
        have ha : f a = x := (congrArg f hv).symm.trans hcz
        have hb : f b = w := (congrArg f hw).symm.trans (hcf hwz)
        exact Or.inr ⟨by simpa [ha] using hzx.symm, by simpa [hb] using h.symm⟩
      · by_cases hwz : w = z
        · subst w
          have ha : f a = v := (congrArg f hv).symm.trans (hcf hvz)
          have hb : f b = x := (congrArg f hw).symm.trans hcz
          exact Or.inr ⟨by simpa [ha] using h, by simpa [hb] using hzx.symm⟩
        · have ha : f a = v := (congrArg f hv).symm.trans (hcf hvz)
          have hb : f b = w := (congrArg f hw).symm.trans (hcf hwz)
          exact Or.inl (by simpa [ha, hb] using h)

theorem induced_minor_of_subdivision {H S : FiniteGraph} (hs : IsSubdivision H S) :
    IsInducedMinor H S := by
  induction hs with
  | refl => exact .refl
  | tail _ step ih =>
    apply ih.tail
    rcases step with hs | hi
    · exact Or.inl (contraction_of_suppression hs)
    · obtain ⟨iso⟩ := hi
      exact Or.inr ⟨iso.symm.toEmbedding⟩

theorem bounded_test_necessary {H : FiniteGraph} (h : HasUniversalImplication H)
    {G S : FiniteGraph} (hc : Contraction G S) (hs : IsSubdivision H S) :
    IsInducedTopologicalMinor H G.graph :=
  h G ((show IsInducedMinor S G from Relation.ReflTransGen.single (Or.inl hc)).trans
    (induced_minor_of_subdivision hs))


private theorem suppression_split_one {S : FiniteGraph} {s x : Fin S.order}
    (hsx : S.graph.Adj s x) : Suppression (splitGraph S s x x) S := by
  refine ⟨0, s.succ, x.succ, fun h => hsx.ne (Fin.succ_inj.1 h), ?_, ?_,
    Fin.succEmb _, ?_, ?_⟩
  · intro h
    exact ((split_succ_succ S s x x s x).1 h).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
  · intro w
    cases w using Fin.cases with
    | zero =>
      change False ↔ 0 = s.succ ∨ 0 = x.succ
      simp [Fin.succ_ne_zero, eq_comm]
    | succ j =>
      change (j = s ∨ moves x x j) ↔ j.succ = s.succ ∨ j.succ = x.succ
      simp [moves]
  · ext w
    cases w using Fin.cases with
    | zero =>
      constructor
      · rintro ⟨j, hj⟩
        exact (Fin.succ_ne_zero j hj).elim
      · intro hn
        exact (hn rfl).elim
    | succ j =>
      exact ⟨fun _ => Fin.succ_ne_zero j, fun _ => ⟨j, rfl⟩⟩
  · intro a b
    change S.graph.Adj a b ↔ a ≠ b ∧
      ((S.graph.Adj a b ∧ ¬ ((a = s ∧ (b = x ∨ b = x)) ∨
        (b = s ∧ (a = x ∨ a = x)))) ∨
        ((a = s ∨ (a = x ∨ a = x)) ∧ (b = s ∨ (b = x ∨ b = x))))
    simp only [or_self]
    constructor
    · intro hab
      refine ⟨hab.ne, ?_⟩
      by_cases he : (a = s ∧ b = x) ∨ (b = s ∧ a = x)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
        · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
      · exact Or.inl ⟨hab, he⟩
    · rintro ⟨hab, (⟨h, _⟩ | ⟨ha, hb⟩)⟩
      · exact h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hsx
      · exact hsx.symm
      · exact (hab rfl).elim

private theorem all_neighbors_of_two {S : FiniteGraph} {s x y : Fin S.order}
    (hbound : degree S s ≤ 2) (hx : S.graph.Adj s x) (hy : S.graph.Adj s y) (hxy : x ≠ y) :
    ∀ i, S.graph.Adj s i → i = x ∨ i = y := by
  let f : Fin 2 → S.graph.neighborSet s := ![⟨x,hx⟩, ⟨y,hy⟩]
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy (congrArg Subtype.val h)).elim
    · exact (hxy.symm (congrArg Subtype.val h)).elim
    · rfl
  have hc : Nat.card (S.graph.neighborSet s) ≤ Nat.card (Fin 2) := by
    simpa only [degree, Nat.card_fin] using hbound
  have surj := (hinj.bijective_of_nat_card_le hc).2
  intro i hi
  obtain ⟨j, hj⟩ := surj ⟨i, hi⟩
  fin_cases j
  · exact Or.inl (congrArg Subtype.val hj).symm
  · exact Or.inr (congrArg Subtype.val hj).symm

/-- A contraction can be lifted on an induced copy of maximum degree two. -/
theorem lift_degree_two_copy {G K S : FiniteGraph} {u v : Fin G.order}
    (hc : ContractEdge G K u v) (e : S.graph ↪g K.graph)
    (hS : ∀ i, degree S i ≤ 2) :
    ∃ T : FiniteGraph, IsSubdivision S T ∧ Nonempty (T.graph ↪g G.graph) := by
  classical
  obtain ⟨huv, f, hf, hfiber, hAdj⟩ := hc
  let c := f u
  have hfv : f v = c := (hfiber v u).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hinv {w : Fin G.order} (hw : f w = c) : w = u ∨ w = v := by
    rcases (hfiber w u).1 hw with h | h | h
    · exact Or.inl h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hout {a b : Fin G.order} (ha : f a ≠ c) (hab : f a = f b) : a = b := by
    rcases (hfiber a b).1 hab with h | h | h
    · exact h
    · exact (ha (congrArg f h.1)).elim
    · exact (ha ((congrArg f h.1).trans hfv)).elim
  choose pick hpick using hf
  let lift (p : Fin G.order) (i : Fin S.order) : Fin G.order :=
    if e i = c then p else pick (e i)
  have hsection {p : Fin G.order} (hp : f p = c) (i : Fin S.order) : f (lift p i) = e i := by
    by_cases hi : e i = c
    · simpa [lift, hi] using hp
    · simpa [lift, hi] using hpick (e i)
  have hiᵤ : Function.Injective (lift u) :=
    fun i j h => e.injective ((hsection rfl i).symm.trans ((congrArg f h).trans (hsection rfl j)))
  have hnotroot {i j : Fin S.order} (hi : e i = c) (h : S.graph.Adj i j) :
      e j ≠ c := fun h' => h.ne (e.injective (hi.trans h'.symm))
  have hneighbor (i j : Fin S.order) (hi : e i = c) (hij : S.graph.Adj i j) :
      G.graph.Adj u (lift u j) ∨ G.graph.Adj v (lift u j) := by
    obtain ⟨_, a, b, ha, hb, hab⟩ := (hAdj (e i) (e j)).1 (e.map_adj_iff.2 hij)
    have hb' : b = lift u j := hout (hb.symm ▸ hnotroot hi hij) (hb.trans (hsection rfl j).symm)
    rcases hinv (ha.trans hi) with h | h
    · rw [h, hb'] at hab
      exact Or.inl hab
    · rw [h, hb'] at hab
      exact Or.inr hab
  have hproj {a b : Fin G.order} {i j : Fin S.order}
      (ha : f a = e i) (hb : f b = e j) (hij : i ≠ j) (hab : G.graph.Adj a b) :
      S.graph.Adj i j :=
    e.map_adj_iff.1 ((hAdj (e i) (e j)).2 ⟨fun h => hij (e.injective h), a, b, ha, hb, hab⟩)
  have hcopyOut {i j : Fin S.order} (hi : e i ≠ c) (hj : e j ≠ c) :
      G.graph.Adj (lift u i) (lift u j) ↔ S.graph.Adj i j := by
    constructor
    · intro hab
      exact hproj (hsection rfl i) (hsection rfl j) (fun h => hab.ne (congrArg (lift u) h)) hab
    · intro hab
      obtain ⟨_, a, b, ha, hb, h⟩ := (hAdj (e i) (e j)).1 (e.map_adj_iff.2 hab)
      have ha' := hout (ha.symm ▸ hi) (ha.trans (hsection rfl i).symm)
      have hb' := hout (hb.symm ▸ hj) (hb.trans (hsection rfl j).symm)
      exact ha' ▸ hb' ▸ h
  have common (p : Fin G.order) (j : Fin S.order) (hj : e j ≠ c) :
      lift p j = lift u j := by simp [lift, hj]
  have covered (p : Fin G.order) (hp : f p = c)
      (hcov : ∀ i j, e i = c → S.graph.Adj i j → G.graph.Adj p (lift u j)) :
      S.graph ↪g G.graph := by
    refine ⟨⟨lift p, fun i j h =>
      e.injective ((hsection hp i).symm.trans ((congrArg f h).trans (hsection hp j)))⟩, ?_⟩
    intro i j
    change G.graph.Adj (lift p i) (lift p j) ↔ S.graph.Adj i j
    constructor
    · intro hab
      exact hproj (hsection hp i) (hsection hp j) (fun h => hab.ne (congrArg (lift p) h)) hab
    · intro hab
      by_cases hi : e i = c
      · have hj := hnotroot hi hab
        rw [common p j hj, show lift p i = p by simp [lift, hi]]
        exact hcov i j hi hab
      · by_cases hj : e j = c
        · rw [common p i hi, show lift p j = p by simp [lift, hj]]
          exact (hcov j i hj hab.symm).symm
        · rw [common p i hi, common p j hj]
          exact (hcopyOut hi hj).2 hab
  by_cases hs : ∃ i, e i = c
  · obtain ⟨s, hs⟩ := hs
    by_cases hU : ∀ i, S.graph.Adj s i → G.graph.Adj u (lift u i)
    · refine ⟨S, .refl, ⟨covered u rfl ?_⟩⟩
      intro i j hi hj
      exact hU j (e.injective (hi.trans hs.symm) ▸ hj)
    by_cases hV : ∀ i, S.graph.Adj s i → G.graph.Adj v (lift u i)
    · refine ⟨S, .refl, ⟨covered v hfv ?_⟩⟩
      intro i j hi hj
      exact hV j (e.injective (hi.trans hs.symm) ▸ hj)
    push Not at hU hV
    obtain ⟨x, hx, hxu⟩ := hU
    obtain ⟨y, hy, hyv⟩ := hV
    have hxv : G.graph.Adj v (lift u x) := (hneighbor s x hs hx).resolve_left hxu
    have hyu : G.graph.Adj u (lift u y) := (hneighbor s y hs hy).resolve_right hyv
    have hxy : x ≠ y := fun h => hyv (h ▸ hxv)
    have hsx := hx.ne
    have hall := all_neighbors_of_two (hS s) hx hy hxy
    have root (i : Fin S.order) : e i = c ↔ i = s :=
      ⟨fun hi => e.injective (hi.trans hs.symm), fun hi => hi.symm ▸ hs⟩
    have huRoot : lift u s = u := by simp [lift, hs]
    have huExact {i : Fin S.order} (hi : i ≠ s) : G.graph.Adj u (lift u i) ↔ i = y :=
      ⟨fun h => (hall i (hproj hs.symm (hsection rfl i) hi.symm h)).resolve_left
        (fun he => hxu (he ▸ h)), fun he => he.symm ▸ hyu⟩
    have hvExact {i : Fin S.order} (hi : i ≠ s) : G.graph.Adj v (lift u i) ↔ i = x :=
      ⟨fun h => (hall i (hproj (hfv.trans hs.symm) (hsection rfl i) hi.symm h)).resolve_right
        (fun he => hyv (he ▸ h)), fun he => he.symm ▸ hxv⟩
    let T := splitGraph S s x x
    let F : Fin (S.order + 1) → Fin G.order := Fin.cases v (lift u)
    have hsep (i : Fin S.order) : lift u i ≠ v := by
      intro he
      have hi : i = s := (root i).1 ((hsection rfl i).symm.trans ((congrArg f he).trans hfv))
      exact huv.ne (huRoot.symm.trans (hi ▸ he))
    have hFinj : Function.Injective F := by
      intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact (hsep _ h.symm).elim
      · exact (hsep _ h).elim
      · exact congrArg Fin.succ (hiᵤ h)
    have hcopy : T.graph ↪g G.graph := by
      refine ⟨⟨F, hFinj⟩, ?_⟩
      intro i j
      change G.graph.Adj (F i) (F j) ↔ T.graph.Adj i j
      have new_old (i : Fin S.order) :
          G.graph.Adj v (lift u i) ↔ i = s ∨ i = x := by
        by_cases hi : i = s
        · subst i
          simp [huRoot, huv.symm]
        · simp [hi, hvExact hi]
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact iff_of_false (fun h => h.ne rfl) (split_zero_zero _ _ _ _)
      · rename_i j
        change G.graph.Adj v (lift u j) ↔ j = s ∨ moves x x j
        simpa only [moves, or_self] using new_old j
      · rename_i i
        change G.graph.Adj (lift u i) v ↔ i = s ∨ moves x x i
        rw [G.graph.adj_comm (lift u i) v]
        simpa only [moves, or_self] using new_old i
      · rename_i i j
        change G.graph.Adj (lift u i) (lift u j) ↔
          S.graph.Adj i j ∧ ¬ ((i = s ∧ (j = x ∨ j = x)) ∨
            (j = s ∧ (i = x ∨ i = x)))
        simp only [or_self]
        have old_root (i : Fin S.order) (hi : i ≠ s) :
            G.graph.Adj u (lift u i) ↔ S.graph.Adj s i ∧ i ≠ x := by
          rw [huExact hi]
          exact ⟨fun h => h.symm ▸ ⟨hy, hxy.symm⟩,
            fun h => (hall _ h.1).resolve_left h.2⟩
        by_cases hi : i = s
        · subst i
          by_cases hj : j = s
          · subst j
            simp
          · rw [huRoot]
            simpa [hj] using old_root j hj
        · by_cases hj : j = s
          · subst j
            rw [huRoot, G.graph.adj_comm (lift u i) u, S.graph.adj_comm i s]
            simpa [hi] using old_root i hi
          · simpa [hi, hj] using hcopyOut (mt (root i).1 hi) (mt (root j).1 hj)
    exact ⟨T, Relation.ReflTransGen.single (Or.inl (suppression_split_one hx)), ⟨hcopy⟩⟩
  · exact ⟨S, .refl, ⟨covered u rfl (fun i _ hi _ => (hs ⟨i, hi⟩).elim)⟩⟩

theorem degree_two_universal {H : FiniteGraph} (hd : ∀ i, degree H i ≤ 2) :
    HasUniversalImplication H := by
  intro G hm
  induction hm using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨H, .refl, ⟨⟨Function.Embedding.refl _, fun {_ _} => Iff.rfl⟩⟩⟩
  | head hstep _ ih =>
    obtain ⟨S, hS, ⟨e⟩⟩ := ih
    rcases hstep with hc | hc
    · obtain ⟨u, v, huv⟩ := hc
      obtain ⟨T, hT, hcopy⟩ := lift_degree_two_copy huv e
        (degree_bound_lifts_subdivision hS le_rfl hd)
      exact ⟨T, hT.trans hS, hcopy⟩
    · obtain ⟨g⟩ := hc
      exact ⟨S, hS, ⟨g.comp e⟩⟩


private noncomputable abbrev packGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : FiniteGraph :=
  ⟨Fintype.card V, G.comap (Fintype.equivFin V).symm⟩

private def CliqueProjection (G H : FiniteGraph) (f : Fin G.order → Fin H.order) : Prop :=
  Function.Surjective f ∧
    (∀ a b, H.graph.Adj a b ↔ a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ G.graph.Adj x y) ∧
    ∀ x y, f x = f y → x ≠ y → G.graph.Adj x y

/-- The quotient by one edge is represented on a finite type with one fewer vertex. -/
private theorem exists_contraction_of_edge {G : FiniteGraph} {u v : Fin G.order}
    (hEdge : G.graph.Adj u v) :
    ∃ K : FiniteGraph, K.order < G.order ∧ ContractEdge G K u v := by
  have huv := hEdge.ne
  classical
  let V := {w : Fin G.order // w ≠ v}
  let q (w : Fin G.order) : V := if hw : w = v then ⟨u, huv⟩ else ⟨w, hw⟩
  have hq (w : V) : q w.val = w := by
    exact (dif_neg w.property)
  have hqv : q v = ⟨u, huv⟩ := dif_pos rfl
  let L : SimpleGraph V := {
    Adj := fun a b => a ≠ b ∧ ∃ x y, q x = a ∧ q y = b ∧ G.graph.Adj x y
    symm := by
      constructor
      rintro a b ⟨hne, x, y, hx, hy, hxy⟩
      exact ⟨hne.symm, y, x, hy, hx, hxy.symm⟩
    loopless := by
      constructor
      rintro a ⟨hne, _⟩
      exact hne rfl }
  let K := packGraph L
  let E : V ≃ Fin K.order := Fintype.equivFin V
  let collapse : Fin G.order → Fin K.order := fun w => E (q w)
  let lift : Fin K.order → Fin G.order := fun a => (E.symm a).val
  have hsec (a : Fin K.order) : collapse (lift a) = a := by
    change E (q (E.symm a).val) = a
    rw [hq, E.apply_symm_apply]
  have hK (a b : Fin K.order) : K.graph.Adj a b ↔ a ≠ b ∧
      ∃ x y, collapse x = a ∧ collapse y = b ∧ G.graph.Adj x y := by
    change (E.symm a ≠ E.symm b ∧
      ∃ x y, q x = E.symm a ∧ q y = E.symm b ∧ G.graph.Adj x y) ↔ _
    have eq_iff (w : Fin G.order) (c : Fin K.order) : q w = E.symm c ↔ collapse w = c := by
      constructor
      · intro hw
        change E (q w) = c
        rw [hw, E.apply_symm_apply]
      · intro hw
        change E (q w) = c at hw
        rw [← hw, E.symm_apply_apply]
    rw [show E.symm a ≠ E.symm b ↔ a ≠ b from not_congr E.symm.injective.eq_iff]
    simp only [eq_iff]
  have hlt : K.order < G.order := by
    have hi : Function.Injective (fun x : V => x.val) := Subtype.val_injective
    have hns : ¬ Function.Surjective (fun x : V => x.val) := by
      intro hs
      obtain ⟨w, hw⟩ := hs v
      exact w.property hw
    change Fintype.card V < G.order
    simpa only [Fintype.card_fin] using Fintype.card_lt_of_injective_not_surjective _ hi hns
  refine ⟨K, hlt, ⟨hEdge, collapse, fun a => ⟨lift a, hsec a⟩, ?_, hK⟩⟩
  intro a b
  change E (q a) = E (q b) ↔ _
  rw [E.injective.eq_iff]
  by_cases ha : a = v
  · subst a
    by_cases hb : b = v
    · subst b
      simp
    · rw [hqv, show q b = ⟨b, hb⟩ from dif_neg hb]
      simp [hb, Ne.symm hb]
      exact ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩
  · by_cases hb : b = v
    · subst b
      rw [hqv, show q a = ⟨a, ha⟩ from dif_neg ha]
      simp [ha]
      exact ⟨congrArg Subtype.val, fun h => by cases h; rfl⟩
    · rw [show q a = ⟨a, ha⟩ from dif_neg ha, show q b = ⟨b, hb⟩ from dif_neg hb]
      simp [ha, hb]
      exact ⟨congrArg Subtype.val, fun h => by cases h; rfl⟩

/-- A fiber of a clique projection can be shortened by one contraction. -/
private theorem shorten_clique_projection {G H : FiniteGraph} {f : Fin G.order → Fin H.order}
    (hf : CliqueProjection G H f) {u v : Fin G.order} (huv : u ≠ v) (he : f u = f v) :
    ∃ K : FiniteGraph, K.order < G.order ∧ ContractEdge G K u v ∧
      ∃ f' : Fin K.order → Fin H.order, CliqueProjection K H f' := by
  classical
  obtain ⟨K, hlt, hk⟩ := exists_contraction_of_edge (hf.2.2 u v he huv)
  obtain ⟨hEdge, collapse, hsurj, hfiber, hK⟩ := hk
  have hsurj' := hsurj
  choose lift hsec using hsurj'
  let f' : Fin K.order → Fin H.order := f ∘ lift
  have hcomp (w : Fin G.order) : f' (collapse w) = f w := by
    change f (lift (collapse w)) = f w
    have h := (hfiber (lift (collapse w)) w).1 (hsec (collapse w))
    rcases h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact congrArg f h
    · rw [h₁,h₂,he]
    · rw [h₁,h₂,he]
  refine ⟨K, hlt, ⟨hEdge, collapse, hsurj, hfiber, hK⟩, f', ?_⟩
  refine ⟨fun a => ?_, fun a b => ?_, fun a b hab hn => ?_⟩
  · obtain ⟨w, hw⟩ := hf.1 a
    exact ⟨collapse w, (hcomp w).trans hw⟩
  · constructor
    · intro h
      obtain ⟨hab, x, y, hx, hy, hxy⟩ := (hf.2.1 a b).1 h
      have hne : collapse x ≠ collapse y := fun h' => hab
        (hx.symm.trans ((hcomp x).symm.trans
          ((congrArg f' h').trans ((hcomp y).trans hy))))
      exact ⟨hab, collapse x, collapse y, (hcomp x).trans hx,
        (hcomp y).trans hy, (hK _ _).2 ⟨hne, x, y, rfl, rfl, hxy⟩⟩
    · rintro ⟨hab, x, y, hx, hy, hxy⟩
      obtain ⟨_, s, t, hs, ht, hst⟩ := (hK x y).1 hxy
      exact (hf.2.1 a b).2 ⟨hab, s, t,
        (hcomp s).symm.trans ((congrArg f' hs).trans hx),
        (hcomp t).symm.trans ((congrArg f' ht).trans hy), hst⟩
  · refine (hK a b).2 ⟨hn, lift a, lift b, hsec a, hsec b, ?_⟩
    exact hf.2.2 _ _ hab (fun h => hn ((hsec a).symm.trans ((congrArg collapse h).trans (hsec b))))

private theorem induced_minor_of_clique_projection {G H : FiniteGraph}
    {f : Fin G.order → Fin H.order} (hf : CliqueProjection G H f) :
    IsInducedMinor H G := by
  classical
  let P (n : ℕ) : Prop := ∀ J : FiniteGraph, J.order = n →
    ∀ g : Fin J.order → Fin H.order, CliqueProjection J H g → IsInducedMinor H J
  suffices h : ∀ n, P n from h G.order G rfl f hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hn g hg
    by_cases hi : Function.Injective g
    · let e : Fin J.order ≃ Fin H.order := Equiv.ofBijective g ⟨hi, hg.1⟩
      have he (a : Fin H.order) : g (e.symm a) = a := e.apply_symm_apply a
      have hcopy : H.graph ↪g J.graph := by
        refine ⟨e.symm.toEmbedding, ?_⟩
        intro a b
        change J.graph.Adj (e.symm a) (e.symm b) ↔ H.graph.Adj a b
        constructor
        · intro h
          have hne : a ≠ b := fun h' => h.ne (congrArg e.symm h')
          exact (hg.2.1 a b).2 ⟨hne, e.symm a, e.symm b, he a, he b, h⟩
        · intro h
          obtain ⟨_, x, y, hx, hy, hxy⟩ := (hg.2.1 a b).1 h
          have hx' := hi (hx.trans (he a).symm)
          have hy' := hi (hy.trans (he b).symm)
          exact hx' ▸ hy' ▸ hxy
      exact Relation.ReflTransGen.single (Or.inr ⟨hcopy⟩)
    · have hbad : ∃ u v, u ≠ v ∧ g u = g v := by
        by_contra hh
        exact hi (fun u v he => by
          by_contra hn
          exact hh ⟨u, v, hn, he⟩)
      obtain ⟨u, v, huv, he⟩ := hbad
      obtain ⟨K, hlt, hK, g', hg'⟩ := shorten_clique_projection hg huv he
      have hlt' := hlt.trans_le hn.le
      exact (show IsInducedMinor H K from ih K.order hlt' K rfl g' hg').head (Or.inl ⟨u,v,hK⟩)


private theorem claw_free_of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ↪g H) (hH : ClawFree H) : ClawFree G := by
  intro u a b c ha hb hc hab hac hbc
  have lift_ne {x y : V} (h : x ≠ y) : e x ≠ e y := fun he => h (e.injective he)
  rcases hH (e u) (e a) (e b) (e c)
    (e.map_adj_iff.2 ha) (e.map_adj_iff.2 hb) (e.map_adj_iff.2 hc)
    (lift_ne hab) (lift_ne hac) (lift_ne hbc) with h | h | h
  · exact Or.inl (e.map_adj_iff.1 h)
  · exact Or.inr (Or.inl (e.map_adj_iff.1 h))
  · exact Or.inr (Or.inr (e.map_adj_iff.1 h))

private theorem claw_free_of_subdivision {G H : FiniteGraph} (h : IsSubdivision H G)
    (hf : ClawFree G.graph) : ClawFree H.graph := by
  induction h with
  | refl => exact hf
  | tail _ hh ih =>
    rcases hh with hs | hi
    · obtain ⟨z, x, y, hxy, hnotxy, hz, f, hrange, hadj⟩ := hs
      intro u
      exact (suppression_degree_eq hxy hnotxy hz f hrange hadj u).2 (ih (f u))
    · obtain ⟨e⟩ := hi
      exact claw_free_of_embedding e.symm.toEmbedding ih

private def portGraph (H : FiniteGraph) : SimpleGraph ((Fin H.order) × (Fin H.order)) where
  Adj a b := (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    (H.graph.Adj a.1 b.1 ∧ a.2 = b.1 ∧ b.2 = a.1)
  symm := by
    constructor
    intro a b hab
    rcases hab with ⟨h₁, h₂⟩ | ⟨h, h₁, h₂⟩
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h.symm, h₂, h₁⟩
  loopless := by
    constructor
    intro a ha
    rcases ha with ⟨_, h⟩ | ⟨h, _, _⟩
    · exact h rfl
    · exact h.ne rfl

private theorem port_graph_claw_free (H : FiniteGraph) : ClawFree (portGraph H) := by
  intro u a b c ha hb hc hab hac hbc
  have outside_unique {x y : Fin H.order × Fin H.order} (hx : (portGraph H).Adj u x)
      (hy : (portGraph H).Adj u y) (hxo : x.1 ≠ u.1) (hyo : y.1 ≠ u.1) : x = y := by
    have hx' := hx.resolve_left fun h => hxo h.1.symm
    have hy' := hy.resolve_left fun h => hyo h.1.symm
    exact Prod.ext (hx'.2.1.symm.trans hy'.2.1) (hx'.2.2.trans hy'.2.2.symm)
  have inside_adj {x y : Fin H.order × Fin H.order} (hx : x.1 = u.1)
      (hy : y.1 = u.1) (hxy : x ≠ y) : (portGraph H).Adj x y :=
    Or.inl ⟨hx.trans hy.symm, fun h => hxy (Prod.ext (hx.trans hy.symm) h)⟩
  by_cases h₁ : a.1 = u.1
  · by_cases h₂ : b.1 = u.1
    · exact Or.inl (inside_adj h₁ h₂ hab)
    · by_cases h₃ : c.1 = u.1
      · exact Or.inr (Or.inl (inside_adj h₁ h₃ hac))
      · exact (hbc (outside_unique hb hc h₂ h₃)).elim
  · have h₂ : b.1 = u.1 := by
      by_contra hn
      exact hab (outside_unique ha hb h₁ hn)
    have h₃ : c.1 = u.1 := by
      by_contra hn
      exact hac (outside_unique ha hc h₁ hn)
    exact Or.inr (Or.inr (inside_adj h₂ h₃ hbc))

/-- Replacing each vertex by a clique of ports gives a claw-free induced-minor host. -/
theorem exists_claw_free_induced_minor_host (H : FiniteGraph) :
    ∃ G : FiniteGraph, IsInducedMinor H G ∧ ClawFree G.graph := by
  classical
  let G := packGraph (portGraph H)
  let E := Fintype.equivFin (Fin H.order × Fin H.order)
  let f : Fin G.order → Fin H.order := fun a => (E.symm a).1
  have hp : CliqueProjection G H f := by
    refine ⟨fun a => ⟨E (a,a), ?_⟩, ?_, ?_⟩
    · simp [f]
    · intro a b
      constructor
      · intro h
        refine ⟨h.ne, E (a,b), E (b,a), by simp [f], by simp [f], ?_⟩
        change (portGraph H).Adj (E.symm (E (a,b))) (E.symm (E (b,a)))
        simpa only [E.symm_apply_apply] using
          (show (portGraph H).Adj (a,b) (b,a) from Or.inr ⟨h,rfl,rfl⟩)
      · rintro ⟨hne, x, y, hx, hy, h⟩
        change (portGraph H).Adj (E.symm x) (E.symm y) at h
        rcases h with ⟨he, _⟩ | ⟨hh, _, _⟩
        · exact (hne (hx.symm.trans (he.trans hy))).elim
        · exact hx ▸ hy ▸ hh
    · intro a b hab hne
      change (portGraph H).Adj (E.symm a) (E.symm b)
      exact Or.inl ⟨hab, fun h => hne (E.symm.injective (Prod.ext hab h))⟩
  have dec : G.graph ↪g portGraph H := ⟨E.symm.toEmbedding, fun {_ _} => Iff.rfl⟩
  exact ⟨G, induced_minor_of_clique_projection hp,
    claw_free_of_embedding dec (port_graph_claw_free H)⟩

theorem universal_degree_three_in_triangle {H : FiniteGraph} (hH : HasUniversalImplication H)
    (u : Fin H.order) (hu : degree H u = 3) :
    ∃ v w, H.graph.Adj u v ∧ H.graph.Adj u w ∧ H.graph.Adj v w := by
  classical
  obtain ⟨G, hG, hcf⟩ := exists_claw_free_induced_minor_host H
  obtain ⟨S, hS, ⟨e⟩⟩ := hH G hG
  have hfree := claw_free_of_subdivision hS (claw_free_of_embedding e hcf) u
  let _ := Fintype.ofFinite (H.graph.neighborSet u)
  have hu' : Fintype.card (H.graph.neighborSet u) = 3 := by
    simpa only [degree, Nat.card_eq_fintype_card] using hu
  let E := Fintype.equivFinOfCardEq hu'
  let x := E.symm (0 : Fin 3)
  let y := E.symm (1 : Fin 3)
  let z := E.symm (2 : Fin 3)
  have hx : x.val ≠ y.val := fun h =>
    (show (0 : Fin 3) ≠ 1 by decide) (E.symm.injective (Subtype.ext h))
  have hy : x.val ≠ z.val := fun h =>
    (show (0 : Fin 3) ≠ 2 by decide) (E.symm.injective (Subtype.ext h))
  have hz : y.val ≠ z.val := fun h =>
    (show (1 : Fin 3) ≠ 2 by decide) (E.symm.injective (Subtype.ext h))
  rcases hfree x.val y.val z.val x.property y.property z.property hx hy hz with h | h | h
  · exact ⟨x.val, y.val, x.property, y.property, h⟩
  · exact ⟨x.val, z.val, x.property, z.property, h⟩
  · exact ⟨y.val, z.val, y.property, z.property, h⟩


private noncomputable def packGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (packGraph G).graph ≃g G :=
  ⟨(Fintype.equivFin V).symm, fun {_ _} => Iff.rfl⟩

/-- Choosing vertices of a line graph is equivalent to choosing edges of its source graph. -/
theorem line_graph_induced_copy_from_edges {V W : Type*} [Finite V]
    {G : SimpleGraph V} {S : SimpleGraph W} (e : S ↪g G.lineGraph) :
    ∃ F : FiniteGraph, Nonempty (SimpleGraph.Copy F.graph G) ∧ Nonempty (S ≃g F.graph.lineGraph) := by
  classical
  let _ := Fintype.ofFinite V
  let A : Set (Sym2 V) := Set.range (fun w : W => (e w).val)
  let J : SimpleGraph V := SimpleGraph.fromEdgeSet A
  have hsubset : A ⊆ G.edgeSet := by
    rintro _ ⟨w, rfl⟩
    exact (e w).property
  have hJ : J.edgeSet = A := by
    ext a
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1, fun ha => ⟨ha, G.not_isDiag_of_mem_edgeSet (hsubset ha)⟩⟩
  let f : W → J.edgeSet := fun w => ⟨(e w).val, hJ.symm ▸ (show (e w).val ∈ A from ⟨w,rfl⟩)⟩
  have hinj : Function.Injective f := fun a b h =>
    e.injective (Subtype.ext (congrArg (fun t : J.edgeSet => t.val) h))
  have hsurj : Function.Surjective f := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ A := hJ ▸ ha
    obtain ⟨w, hw⟩ := ha'
    exact ⟨w, Subtype.ext hw⟩
  let E := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hE : S ≃g J.lineGraph := by
    refine ⟨E, ?_⟩
    intro a b
    change J.lineGraph.Adj (f a) (f b) ↔ S.Adj a b
    rw [← e.map_adj_iff]
    rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
    exact and_congr (not_congr ⟨
      fun h => Subtype.ext (congrArg (fun t : J.edgeSet => t.val) h),
      fun h => Subtype.ext (congrArg (fun t : G.edgeSet => t.val) h)⟩) Iff.rfl
  let F := packGraph J
  have jle : J ≤ G := SimpleGraph.edgeSet_subset_edgeSet.1 (hJ.symm ▸ hsubset)
  have hCopy : SimpleGraph.Copy F.graph G :=
    ⟨⟨(packGraphIso J), fun h => jle ((packGraphIso J).map_adj_iff.2 h)⟩, (packGraphIso J).injective⟩
  exact ⟨F, ⟨hCopy⟩, ⟨hE.trans (packGraphIso J).lineGraph.symm⟩⟩

/-- A suppressible vertex of a line graph corresponds to an edge joining two
degree-two vertices with distinct other neighbors in the original graph. -/
theorem line_graph_two_endpoints_of_suppressible {G : FiniteGraph} {e a b : G.graph.edgeSet}
    (hab : a ≠ b) (habAdj : ¬ G.graph.lineGraph.Adj a b)
    (hE : ∀ w, G.graph.lineGraph.Adj e w ↔ w = a ∨ w = b) :
    ∃ u v : Fin G.order, e.val = s(u,v) ∧ G.graph.Adj u v ∧
      degree G u = 2 ∧ degree G v = 2 ∧ ¬ ∃ w, G.graph.Adj u w ∧ G.graph.Adj v w := by
  classical
  have hae : G.graph.lineGraph.Adj e a := (hE a).2 (Or.inl rfl)
  have hbe : G.graph.lineGraph.Adj e b := (hE b).2 (Or.inr rfl)
  obtain ⟨_, u, hue, hua⟩ := lineGraph_adj_iff_exists.1 hae
  obtain ⟨_, v, hve, hvb⟩ := lineGraph_adj_iff_exists.1 hbe
  have disjoint : ∀ w, w ∈ a.val → w ∈ b.val → False :=
    fun w ha hb => habAdj (lineGraph_adj_iff_exists.2 ⟨hab,w,ha,hb⟩)
  have huv : u ≠ v := fun h => disjoint u hua (h.symm ▸ hvb)
  have he : e.val = s(u,v) := (Sym2.mem_and_mem_iff huv).1 ⟨hue,hve⟩
  have hEdge : G.graph.Adj u v := by
    rw [← SimpleGraph.mem_edgeSet, ← he]
    exact e.property
  have hnor (w : Fin G.order) (hw : G.graph.Adj u w) :
      w = v ∨ (w ∈ a.val ∧ w ≠ u) := by
    by_cases hwv : w = v
    · exact Or.inl hwv
    let d : G.graph.edgeSet := ⟨s(u,w), hw⟩
    have hde : e ≠ d := by
      intro h
      have hw' : w ∈ e.val := by
        rw [show e.val = s(u,w) from congrArg Subtype.val h]
        exact Sym2.mem_mk_right _ _
      rw [he, Sym2.mem_iff] at hw'
      exact hw'.elim (fun hwu => hw.ne hwu.symm) hwv
    have hda : d = a := ((hE _).1 (lineGraph_adj_iff_exists.2
      ⟨hde, u, hue, Sym2.mem_mk_left _ _⟩)).resolve_right (fun hb =>
        disjoint u hua (hb ▸ (show u ∈ d.val from Sym2.mem_mk_left _ _)))
    exact Or.inr ⟨hda ▸ (show w ∈ d.val from Sym2.mem_mk_right _ _), hw.ne.symm⟩
  have hnor' (w : Fin G.order) (hw : G.graph.Adj v w) :
      w = u ∨ (w ∈ b.val ∧ w ≠ v) := by
    by_cases hwu : w = u
    · exact Or.inl hwu
    let d : G.graph.edgeSet := ⟨s(v,w), hw⟩
    have hde : e ≠ d := by
      intro h
      have hw' : w ∈ e.val := by
        rw [show e.val = s(v,w) from congrArg Subtype.val h]
        exact Sym2.mem_mk_right _ _
      rw [he, Sym2.mem_iff] at hw'
      exact hw'.elim hwu (fun hwv => hw.ne hwv.symm)
    have hdb : d = b := ((hE _).1 (lineGraph_adj_iff_exists.2
      ⟨hde, v, hve, Sym2.mem_mk_left _ _⟩)).resolve_left (fun ha =>
        disjoint v (ha ▸ (show v ∈ d.val from Sym2.mem_mk_left _ _)) hvb)
    exact Or.inr ⟨hdb ▸ (show w ∈ d.val from Sym2.mem_mk_right _ _), hw.ne.symm⟩
  let x := Sym2.Mem.other hua
  let y := Sym2.Mem.other hvb
  have ha : a.val = s(u,x) := (Sym2.other_spec hua).symm
  have hb : b.val = s(v,y) := (Sym2.other_spec hvb).symm
  have hxv : x ≠ v := fun h => disjoint v (h ▸ Sym2.other_mem hua) hvb
  have hyu : y ≠ u := fun h => disjoint u hua (h ▸ Sym2.other_mem hvb)
  have hux : G.graph.Adj u x := by
    have h := a.property
    rw [ha] at h
    exact h
  have hvy : G.graph.Adj v y := by
    have h := b.property
    rw [hb] at h
    exact h
  have hset_u : G.graph.neighborSet u = {v, x} := by
    ext w
    change G.graph.Adj u w ↔ w = v ∨ w = x
    refine ⟨fun hw => ?_, fun h => h.elim (fun h => h.symm ▸ hEdge) (fun h => h.symm ▸ hux)⟩
    rcases hnor w hw with h | ⟨hm, hn⟩
    · exact Or.inl h
    · rw [ha, Sym2.mem_iff] at hm
      exact Or.inr (hm.resolve_left hn)
  have hset_v : G.graph.neighborSet v = {u, y} := by
    ext w
    change G.graph.Adj v w ↔ w = u ∨ w = y
    refine ⟨fun hw => ?_, fun h => h.elim (fun h => h.symm ▸ hEdge.symm) (fun h => h.symm ▸ hvy)⟩
    rcases hnor' w hw with h | ⟨hm, hn⟩
    · exact Or.inl h
    · rw [hb, Sym2.mem_iff] at hm
      exact Or.inr (hm.resolve_left hn)
  have card_pair {p q : Fin G.order} (h : p ≠ q) : Nat.card ({p,q} : Set (Fin G.order)) = 2 := by
    change ({p,q} : Set (Fin G.order)).ncard = 2
    exact Set.ncard_pair h
  refine ⟨u,v,he,hEdge,?_,?_,?_⟩
  · rw [degree, hset_u]
    exact card_pair hxv.symm
  · rw [degree, hset_v]
    exact card_pair hyu.symm
  · rintro ⟨w, hw, hw'⟩
    have hn₁ : w ≠ v := fun h => hw'.ne h.symm
    have hn₂ : w ≠ u := fun h => hw.ne h.symm
    exact disjoint w ((hnor w hw).resolve_left hn₁).1 ((hnor' w hw').resolve_left hn₂).1


private theorem sym2_endpoints {V : Type*} (e : Sym2 V) : ∃ a b, e = s(a,b) :=
  e.inductionOn (fun a b => ⟨a,b,rfl⟩)

/-- The edges other than a contracted edge correspond exactly to the edges
after contracting it, provided its endpoints have no common neighbor. -/
theorem line_edges_after_contraction {G K : FiniteGraph} {u v : Fin G.order}
    (h : ContractEdge G K u v) (hn : ¬ ∃ w, G.graph.Adj u w ∧ G.graph.Adj v w) :
    ∃ z : G.graph.edgeSet, z.val = s(u,v) ∧
      ∃ E : {e : G.graph.edgeSet // e ≠ z} ≃ K.graph.edgeSet,
        ∀ a b, K.graph.lineGraph.Adj (E a) (E b) ↔
          a ≠ b ∧ (G.graph.lineGraph.Adj a.val b.val ∨
            (G.graph.lineGraph.Adj a.val z ∧ G.graph.lineGraph.Adj b.val z)) := by
  classical
  obtain ⟨huv, f, _, hfiber, hAdj⟩ := h
  let z : G.graph.edgeSet := ⟨s(u,v), huv⟩
  have hfuv : f u = f v := (hfiber u v).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have outside {x y : Fin G.order} (hxu : x ≠ u) (hxv : x ≠ v) (hf : f x = f y) : x = y := by
    rcases (hfiber x y).1 hf with he | he | he
    · exact he
    · exact (hxu he.1).elim
    · exact (hxv he.1).elim
  have hnotz {x y : Fin G.order} (hxy : G.graph.Adj x y)
      (hx : s(x,y) ≠ z.val) : f x ≠ f y := by
    intro he
    apply hx
    exact Sym2.eq_iff.2 (((hfiber x y).1 he).resolve_left hxy.ne)
  have hmem (a : {e : G.graph.edgeSet // e ≠ z}) :
      Sym2.map f a.val.val ∈ K.graph.edgeSet := by
    obtain ⟨x,y,hxy⟩ := sym2_endpoints a.val.val
    have ha : G.graph.Adj x y := by
      have h := a.val.property
      rw [hxy] at h
      exact h
    have hz : s(x,y) ≠ z.val := fun h => a.property (Subtype.ext (hxy.trans h))
    rw [hxy, Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact (hAdj _ _).2 ⟨hnotz ha hz, x,y,rfl,rfl,ha⟩
  let m (a : {e : G.graph.edgeSet // e ≠ z}) : K.graph.edgeSet := ⟨_, hmem a⟩
  have outside_exists (a : {e : G.graph.edgeSet // e ≠ z}) :
      ∃ x ∈ a.val.val, x ≠ u ∧ x ≠ v := by
    obtain ⟨x,y,hxy⟩ := sym2_endpoints a.val.val
    have ha : G.graph.Adj x y := by
      have h := a.val.property
      rw [hxy] at h
      exact h
    have hx : x ∈ a.val.val := hxy.symm ▸ Sym2.mem_mk_left x y
    have hy : y ∈ a.val.val := hxy.symm ▸ Sym2.mem_mk_right x y
    by_cases hex : x = u ∨ x = v
    · by_cases hey : y = u ∨ y = v
      · rcases hex with hx' | hx' <;> rcases hey with hy' | hy'
        · exact (ha.ne (hx'.trans hy'.symm)).elim
        · exact (a.property (Subtype.ext (hxy.trans (Sym2.eq_iff.2 (Or.inl ⟨hx',hy'⟩))))).elim
        · exact (a.property (Subtype.ext (hxy.trans (Sym2.eq_iff.2 (Or.inr ⟨hx',hy'⟩))))).elim
        · exact (ha.ne (hx'.trans hy'.symm)).elim
      · exact ⟨y,hy,fun h => hey (Or.inl h),fun h => hey (Or.inr h)⟩
    · exact ⟨x,hx,fun h => hex (Or.inl h),fun h => hex (Or.inr h)⟩
  have hinj : Function.Injective m := by
    intro a b he
    have he' : Sym2.map f a.val.val = Sym2.map f b.val.val := congrArg Subtype.val he
    obtain ⟨x,hx,hxu,hxv⟩ := outside_exists a
    have hxf : f x ∈ Sym2.map f b.val.val := he' ▸ Sym2.mem_map.2 ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyf⟩ := Sym2.mem_map.1 hxf
    have hyx := outside hxu hxv hyf.symm
    have hx' : x ∈ b.val.val := hyx ▸ hy
    obtain ⟨r,hr⟩ := Sym2.mem_iff_exists.1 hx
    obtain ⟨s,hs⟩ := Sym2.mem_iff_exists.1 hx'
    have hfrs : f r = f s := by
      rw [hr, hs, Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at he'
      exact he'.elim And.right (fun h => h.2.trans h.1)
    have hrs : r = s := by
      have hrx : G.graph.Adj r x := by
        have h := a.val.property
        rw [hr] at h
        exact h.symm
      have hsx : G.graph.Adj s x := by
        have h := b.val.property
        rw [hs] at h
        exact h.symm
      rcases (hfiber r s).1 hfrs with h | ⟨hr,hs⟩ | ⟨hr,hs⟩
      · exact h
      · exact (hn ⟨x,hr ▸ hrx,hs ▸ hsx⟩).elim
      · exact (hn ⟨x,hs ▸ hsx,hr ▸ hrx⟩).elim
    exact Subtype.ext (Subtype.ext (hr.trans (by rw [hrs, ← hs])))
  have hsurj : Function.Surjective m := by
    intro a
    obtain ⟨i,j,hij⟩ := sym2_endpoints a.val
    have ha : K.graph.Adj i j := by
      have h := a.property
      rw [hij] at h
      exact h
    obtain ⟨hne,x,y,hx,hy,hxy⟩ := (hAdj i j).1 ha
    let b : G.graph.edgeSet := ⟨s(x,y),hxy⟩
    have hbz : b ≠ z := by
      intro he
      have ht := Sym2.eq_iff.1 (show s(x,y) = s(u,v) from congrArg Subtype.val he)
      apply hne
      rcases ht with ⟨hr,hs⟩ | ⟨hr,hs⟩
      · exact hx.symm.trans ((congrArg f hr).trans (hfuv.trans ((congrArg f hs).symm.trans hy)))
      · exact hx.symm.trans ((congrArg f hr).trans (hfuv.symm.trans ((congrArg f hs).symm.trans hy)))
    exact ⟨⟨b,hbz⟩, Subtype.ext (by
      change s(f x,f y) = a.val
      rw [hij,hx,hy])⟩
  let E := Equiv.ofBijective m ⟨hinj,hsurj⟩
  refine ⟨z,rfl,E,?_⟩
  intro a b
  rw [lineGraph_adj_iff_exists]
  change (m a ≠ m b ∧ (∃ x, x ∈ Sym2.map f a.val.val ∧ x ∈ Sym2.map f b.val.val)) ↔ _
  constructor
  · rintro ⟨hne,x,hxa,hxb⟩
    have hne' : a ≠ b := fun he => hne (congrArg m he)
    have hnab : a.val ≠ b.val := fun he => hne' (Subtype.ext he)
    obtain ⟨i,hi,hif⟩ := Sym2.mem_map.1 hxa
    obtain ⟨j,hj,hjf⟩ := Sym2.mem_map.1 hxb
    refine ⟨hne',?_⟩
    have h := (hfiber i j).1 (hif.trans hjf.symm)
    rcases h with he | ⟨hiu,hjv⟩ | ⟨hiv,hju⟩
    · exact Or.inl (lineGraph_adj_iff_exists.2 ⟨hnab,i,hi,he.symm ▸ hj⟩)
    · exact Or.inr ⟨lineGraph_adj_iff_exists.2 ⟨a.property,i,hi,hiu.symm ▸ Sym2.mem_mk_left u v⟩,
        lineGraph_adj_iff_exists.2 ⟨b.property,j,hj,hjv.symm ▸ Sym2.mem_mk_right u v⟩⟩
    · exact Or.inr ⟨lineGraph_adj_iff_exists.2 ⟨a.property,i,hi,hiv.symm ▸ Sym2.mem_mk_right u v⟩,
        lineGraph_adj_iff_exists.2 ⟨b.property,j,hj,hju.symm ▸ Sym2.mem_mk_left u v⟩⟩
  · rintro ⟨hne,ha | ⟨ha,hb⟩⟩
    · obtain ⟨_,i,h₁,h₂⟩ := lineGraph_adj_iff_exists.1 ha
      exact ⟨fun he => hne (hinj he), f i, Sym2.mem_map.2 ⟨i,h₁,rfl⟩,
        Sym2.mem_map.2 ⟨i,h₂,rfl⟩⟩
    · obtain ⟨_,i,h₁,hi⟩ := lineGraph_adj_iff_exists.1 ha
      obtain ⟨_,j,h₂,hj⟩ := lineGraph_adj_iff_exists.1 hb
      have hf_eq : f i = f j := by
        change i ∈ s(u,v) at hi
        change j ∈ s(u,v) at hj
        rw [Sym2.mem_iff] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · rfl
        · exact hfuv
        · exact hfuv.symm
        · rfl
      exact ⟨fun he => hne (hinj he), f i, Sym2.mem_map.2 ⟨i,h₁,rfl⟩,
        Sym2.mem_map.2 ⟨j,h₂,hf_eq.symm⟩⟩


private theorem line_graph_suppressible_of_degree_two {G : FiniteGraph} {u v : Fin G.order}
    (huv : G.graph.Adj u v) (hu : degree G u = 2) (hv : degree G v = 2)
    (hn : ¬ ∃ w, G.graph.Adj u w ∧ G.graph.Adj v w) :
    ∃ (z a b : G.graph.edgeSet), z.val = s(u,v) ∧ a ≠ b ∧
      ¬ G.graph.lineGraph.Adj a b ∧
      ∀ w, G.graph.lineGraph.Adj z w ↔ w = a ∨ w = b := by
  classical
  let Nu := G.graph.neighborSet u
  let Nv := G.graph.neighborSet v
  let vu : Nu := ⟨v,huv⟩
  let uv : Nv := ⟨u,huv.symm⟩
  obtain ⟨x,hx,hxu⟩ := (Nat.card_eq_two_iff' vu).1 hu
  obtain ⟨y,hy,hyv⟩ := (Nat.card_eq_two_iff' uv).1 hv
  have hxv : x.val ≠ v := fun h => hx (Subtype.ext h)
  have hyu : y.val ≠ u := fun h => hy (Subtype.ext h)
  have hxy : x.val ≠ y.val := fun h => hn ⟨x.val,x.property,h.symm ▸ y.property⟩
  let z : G.graph.edgeSet := ⟨s(u,v),huv⟩
  let a : G.graph.edgeSet := ⟨s(u,x.val),x.property⟩
  let b : G.graph.edgeSet := ⟨s(v,y.val),y.property⟩
  have hza : z ≠ a := by
    intro h
    have he : s(u,v) = s(u,x.val) := congrArg Subtype.val h
    exact hxv ((Sym2.eq_iff.1 he).elim (fun h => h.2.symm)
      (fun h => h.1.symm.trans (h.2.symm)))
  have hzb : z ≠ b := by
    intro h
    have he : s(u,v) = s(v,y.val) := congrArg Subtype.val h
    exact (Sym2.eq_iff.1 he).elim (fun h => huv.ne h.1) (fun h => hyu h.1.symm)
  have hd (w : Fin G.order) (ha : w ∈ a.val) (hb : w ∈ b.val) : False := by
    change w ∈ s(u,x.val) at ha
    change w ∈ s(v,y.val) at hb
    rw [Sym2.mem_iff] at ha hb
    rcases ha with h | h <;> rcases hb with h' | h'
    · exact huv.ne (h.symm.trans h')
    · exact hyu (h'.symm.trans h)
    · exact hxv (h.symm.trans h')
    · exact hxy (h.symm.trans h')
  have hab : a ≠ b := by
    intro h
    apply hd u (Sym2.mem_mk_left _ _)
    rw [← h]
    exact Sym2.mem_mk_left _ _
  refine ⟨z,a,b,rfl,hab,fun h => ?_,?_⟩
  · obtain ⟨_,w,hw,hw'⟩ := lineGraph_adj_iff_exists.1 h
    exact hd w hw hw'
  · intro w
    constructor
    · intro hw
      obtain ⟨hwz,i,hiZ,hiW⟩ := lineGraph_adj_iff_exists.1 hw
      change i ∈ s(u,v) at hiZ
      rcases Sym2.mem_iff.1 hiZ with hiu | hiv
      · subst i
        obtain ⟨t,ht⟩ := Sym2.mem_iff_exists.1 hiW
        have htAdj : G.graph.Adj u t := by
          have hq := w.property
          rw [ht] at hq
          exact hq
        have htv : t ≠ v := by
          intro h
          apply hwz
          apply Subtype.ext
          change s(u,v) = w.val
          rw [ht,h]
        have eq : (⟨t, htAdj⟩ : Nu) = x := hxu _ (fun h => htv (congrArg Subtype.val h))
        exact Or.inl (Subtype.ext (ht.trans (congrArg (fun p => s(u,p)) (congrArg Subtype.val eq))))
      · subst i
        obtain ⟨t,ht⟩ := Sym2.mem_iff_exists.1 hiW
        have htAdj : G.graph.Adj v t := by
          have hq := w.property
          rw [ht] at hq
          exact hq
        have htu : t ≠ u := by
          intro h
          apply hwz
          apply Subtype.ext
          change s(u,v) = w.val
          rw [ht,h,Sym2.eq_swap]
        have eq : (⟨t, htAdj⟩ : Nv) = y := hyv _ (fun h => htu (congrArg Subtype.val h))
        exact Or.inr (Subtype.ext (ht.trans (congrArg (fun p => s(v,p)) (congrArg Subtype.val eq))))
    · rintro (rfl | rfl)
      · exact lineGraph_adj_iff_exists.2 ⟨hza,u,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩
      · exact lineGraph_adj_iff_exists.2 ⟨hzb,v,Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _⟩

private noncomputable abbrev linePack (G : FiniteGraph) : FiniteGraph :=
  letI := Fintype.ofFinite G.graph.edgeSet
  packGraph G.graph.lineGraph

private noncomputable def linePackIso (G : FiniteGraph) : (linePack G).graph ≃g G.graph.lineGraph :=
  letI := Fintype.ofFinite G.graph.edgeSet
  packGraphIso G.graph.lineGraph

private theorem line_suppression_of_degree_two_contraction {G K : FiniteGraph}
    (h : DegreeTwoContraction G K) : Suppression (linePack G) (linePack K) := by
  obtain ⟨u,v,hc,hu,hv,hn⟩ := h
  obtain ⟨z,hz,E,hE⟩ := line_edges_after_contraction hc hn
  obtain ⟨z',x,y,hz',hxy,hnxy,hNbr⟩ := line_graph_suppressible_of_degree_two hc.1 hu hv hn
  have heq : z' = z := Subtype.ext (hz'.trans hz.symm)
  subst z'
  let eG := linePackIso G
  let eK := linePackIso K
  let lift (i : Fin (linePack K).order) : Fin (linePack G).order :=
    eG.symm (E.symm (eK i)).val
  have hinj : Function.Injective lift := fun i j h =>
    eK.injective (E.symm.injective (Subtype.ext (eG.symm.injective h)))
  have hs (i : Fin (linePack K).order) : eG (lift i) = (E.symm (eK i)).val :=
    eG.apply_symm_apply _
  have hz_i (i : Fin (linePack K).order) : lift i ≠ eG.symm z := by
    intro h
    exact (E.symm (eK i)).property ((hs i).symm.trans ((congrArg eG h).trans (eG.apply_symm_apply z)))
  refine ⟨eG.symm z,eG.symm x,eG.symm y,fun h => hxy (eG.symm.injective h),
    fun h => hnxy (eG.symm.map_adj_iff.1 h), ?_,⟨lift,hinj⟩,?_ ,?_⟩
  · intro w
    rw [← eG.map_adj_iff, eG.apply_symm_apply, hNbr]
    exact or_congr ⟨fun h => eG.injective (h.trans (eG.apply_symm_apply x).symm),
      fun h => (congrArg eG h).trans (eG.apply_symm_apply x)⟩
      ⟨fun h => eG.injective (h.trans (eG.apply_symm_apply y).symm),
      fun h => (congrArg eG h).trans (eG.apply_symm_apply y)⟩
  · ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact hz_i i
    · intro hw
      have hn : eG w ≠ z := fun h => hw (eG.injective (h.trans (eG.apply_symm_apply z).symm))
      refine ⟨eK.symm (E ⟨eG w,hn⟩),?_⟩
      change eG.symm (E.symm (eK (eK.symm (E ⟨eG w,hn⟩)))).val = w
      rw [eK.apply_symm_apply, E.symm_apply_apply, eG.symm_apply_apply]
  · intro a b
    let a' := E.symm (eK a)
    let b' := E.symm (eK b)
    have hL : (linePack K).graph.Adj a b ↔ K.graph.lineGraph.Adj (E a') (E b') := by
      rw [show E a' = eK a from E.apply_symm_apply _, show E b' = eK b from E.apply_symm_apply _]
      exact eK.map_adj_iff.symm
    rw [hL, hE]
    have hne : a' ≠ b' ↔ a ≠ b := not_congr (E.symm.injective.comp eK.injective).eq_iff
    change (a' ≠ b' ∧ (G.graph.lineGraph.Adj a'.val b'.val ∨
      G.graph.lineGraph.Adj a'.val z ∧ G.graph.lineGraph.Adj b'.val z)) ↔
      a ≠ b ∧ ((linePack G).graph.Adj (lift a) (lift b) ∨
        (linePack G).graph.Adj (lift a) (eG.symm z) ∧
        (linePack G).graph.Adj (lift b) (eG.symm z))
    rw [← eG.map_adj_iff, ← eG.map_adj_iff (v := lift a) (w := eG.symm z),
      ← eG.map_adj_iff (v := lift b) (w := eG.symm z), hs, hs, eG.apply_symm_apply]
    exact and_congr hne Iff.rfl


private theorem line_contraction_of_suppression {G S S' : FiniteGraph}
    (e : S.graph ≃g G.graph.lineGraph) (hs : Suppression S S') :
    ∃ K : FiniteGraph, DegreeTwoContraction G K ∧ Nonempty (S'.graph ≃g K.graph.lineGraph) := by
  obtain ⟨z,x,y,hxy,hnxy,hNbr,f,hrange,hAdj⟩ := hs
  have hnxy' : ¬ G.graph.lineGraph.Adj (e x) (e y) := (not_congr e.map_adj_iff).2 hnxy
  have hxy' : e x ≠ e y := fun h => hxy (e.injective h)
  have hNbr' (w : G.graph.edgeSet) :
      G.graph.lineGraph.Adj (e z) w ↔ w = e x ∨ w = e y := by
    have hh := (hNbr (e.symm w))
    rw [← e.map_adj_iff, e.apply_symm_apply] at hh
    exact hh.trans (or_congr ⟨fun h => (e.apply_symm_apply w).symm.trans (congrArg e h),
      fun h => e.injective ((e.apply_symm_apply w).trans h)⟩
      ⟨fun h => (e.apply_symm_apply w).symm.trans (congrArg e h),
      fun h => e.injective ((e.apply_symm_apply w).trans h)⟩)
  obtain ⟨u,v,hz,huv,hu,hv,hn⟩ := line_graph_two_endpoints_of_suppressible hxy' hnxy' hNbr'
  obtain ⟨K,_,hc⟩ := exists_contraction_of_edge huv
  have hStep : DegreeTwoContraction G K := ⟨u,v,hc,hu,hv,hn⟩
  obtain ⟨z',hz',E,hE⟩ := line_edges_after_contraction hc hn
  have heq : z' = e z := Subtype.ext (hz'.trans hz.symm)
  subst z'
  have hf (i : Fin S'.order) : f i ≠ z := by
    have hh : f i ∈ Set.range f := ⟨i,rfl⟩
    rwa [hrange] at hh
  let q (i : Fin S'.order) : {a : G.graph.edgeSet // a ≠ e z} :=
    ⟨e (f i),fun h => hf i (e.injective h)⟩
  have hi : Function.Injective q := fun i j h =>
    f.injective (e.injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective q := by
    intro a
    have hs' : e.symm a.val ≠ z :=
      fun h => a.property ((e.apply_symm_apply a.val).symm.trans (congrArg e h))
    have hr : e.symm a.val ∈ Set.range f := by rw [hrange]; exact hs'
    obtain ⟨i,hf⟩ := hr
    exact ⟨i,Subtype.ext ((congrArg e hf).trans (e.apply_symm_apply a.val))⟩
  let iIso := (Equiv.ofBijective q ⟨hi,hsurj⟩).trans E
  refine ⟨K,hStep,⟨⟨iIso,?_⟩⟩⟩
  intro i j
  change K.graph.lineGraph.Adj (E (q i)) (E (q j)) ↔ S'.graph.Adj i j
  rw [hE, hAdj]
  have hn' : q i ≠ q j ↔ i ≠ j := not_congr (hi.eq_iff)
  change (q i ≠ q j ∧
    (G.graph.lineGraph.Adj (e (f i)) (e (f j)) ∨
      (G.graph.lineGraph.Adj (e (f i)) (e z) ∧ G.graph.lineGraph.Adj (e (f j)) (e z)))) ↔ _
  simp only [hn', e.map_adj_iff]

private theorem contraction_chain_of_line_subdivision {H S F : FiniteGraph}
    (h : IsSubdivision H S) (e : S.graph ≃g F.graph.lineGraph) :
    ∃ T : FiniteGraph, Relation.ReflTransGen DegreeTwoContraction F T ∧
      Nonempty (T.graph.lineGraph ≃g H.graph) := by
  induction h with
  | refl => exact ⟨F,.refl,⟨e.symm⟩⟩
  | tail _ hStep ih =>
    obtain ⟨T,hT,⟨eT⟩⟩ := ih
    rcases hStep with hs | hi
    · obtain ⟨K,hK,⟨eK⟩⟩ := line_contraction_of_suppression eT.symm hs
      exact ⟨K,hT.tail hK,⟨eK.symm⟩⟩
    · obtain ⟨iso⟩ := hi
      exact ⟨T,hT,⟨eT.trans iso⟩⟩

private theorem line_subdivision_of_contraction_chain {F T : FiniteGraph}
    (h : Relation.ReflTransGen DegreeTwoContraction F T) :
    IsSubdivision (linePack T) (linePack F) := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih =>
    exact ih.tail (Or.inl (line_suppression_of_degree_two_contraction hStep))

theorem line_graph_characterization (H : FiniteGraph) :
    IsInducedTopologicalMinor H (oneSubdivision H).lineGraph ↔
      ∃ F T : FiniteGraph, Nonempty (SimpleGraph.Copy F.graph (oneSubdivision H)) ∧
        Relation.ReflTransGen DegreeTwoContraction F T ∧ Nonempty (T.graph.lineGraph ≃g H.graph) := by
  constructor
  · rintro ⟨S, hS, ⟨e⟩⟩
    obtain ⟨F,hF,⟨eF⟩⟩ := line_graph_induced_copy_from_edges e
    obtain ⟨T, hT, hIso⟩ := contraction_chain_of_line_subdivision hS eF
    exact ⟨F,T,hF,hT,hIso⟩
  · rintro ⟨F,T,⟨f⟩,h,⟨i⟩⟩
    have hS := line_subdivision_of_contraction_chain h
    have h' : IsSubdivision H (linePack F) := hS.tail (Or.inr ⟨(linePackIso T).trans i⟩)
    exact ⟨linePack F,h',⟨f.toLineGraphEmbedding.comp (linePackIso F).toEmbedding⟩⟩


/-- An induced copy lifts through a suppression, subdividing at most one of its edges. -/
private theorem lift_copy_through_suppression {G K S : FiniteGraph}
    (h : Suppression G K) (e : S.graph ↪g K.graph) :
    ∃ T : FiniteGraph, IsSubdivision S T ∧ Nonempty (T.graph ↪g G.graph) := by
  classical
  obtain ⟨z,x,y,hxy,hnotxy,hz,f,hrange,hAdj⟩ := h
  let g (i : Fin S.order) : Fin G.order := f (e i)
  have hginj : Function.Injective g := f.injective.comp e.injective
  have hg (i : Fin S.order) : g i ≠ z := by
    have hm : g i ∈ Set.range f := ⟨e i,rfl⟩
    rwa [hrange] at hm
  have hS (i j : Fin S.order) : S.graph.Adj i j ↔
      i ≠ j ∧ (G.graph.Adj (g i) (g j) ∨ G.graph.Adj (g i) z ∧ G.graph.Adj (g j) z) := by
    rw [← e.map_adj_iff, hAdj]
    exact and_congr (not_congr e.injective.eq_iff) Iff.rfl
  have incident (i : Fin S.order) : G.graph.Adj (g i) z ↔ g i = x ∨ g i = y :=
    (G.graph.adj_comm (g i) z).trans (hz (g i))
  have virtual (i j : Fin S.order) (hne : i ≠ j) :
      G.graph.Adj (g i) z ∧ G.graph.Adj (g j) z ↔
        (g i = x ∧ g j = y) ∨ (g i = y ∧ g j = x) := by
    rw [incident, incident]
    constructor
    · rintro ⟨hi | hi, hj | hj⟩
      · exact (hne (hginj (hi.trans hj.symm))).elim
      · exact Or.inl ⟨hi,hj⟩
      · exact Or.inr ⟨hi,hj⟩
      · exact (hne (hginj (hi.trans hj.symm))).elim
    · rintro (⟨hi,hj⟩ | ⟨hi,hj⟩)
      · exact ⟨Or.inl hi,Or.inr hj⟩
      · exact ⟨Or.inr hi,Or.inl hj⟩
  by_cases hboth : x ∈ Set.range g ∧ y ∈ Set.range g
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hboth
    have hij : i ≠ j := fun h => hxy (hi.symm.trans ((congrArg g h).trans hj))
    have hadj : S.graph.Adj i j := (hS i j).2 ⟨hij,
      Or.inr ((virtual i j hij).2 (Or.inl ⟨hi,hj⟩))⟩
    let F : Fin (S.order + 1) → Fin G.order := Fin.cases z g
    have hFinj : Function.Injective F := by
      intro a b he
      cases a using Fin.cases <;> cases b using Fin.cases
      · rfl
      · exact (hg _ he.symm).elim
      · exact (hg _ he).elim
      · exact congrArg Fin.succ (hginj he)
    let T := splitGraph S i j j
    have hcopy : T.graph ↪g G.graph := by
      refine ⟨⟨F,hFinj⟩,?_⟩
      intro a b
      change G.graph.Adj (F a) (F b) ↔ T.graph.Adj a b
      have new_old (a : Fin S.order) : G.graph.Adj z (g a) ↔ a = i ∨ a = j := by
        rw [hz, ← hi, ← hj, hginj.eq_iff, hginj.eq_iff]
      cases a using Fin.cases <;> cases b using Fin.cases
      · exact iff_of_false (fun h => h.ne rfl) (split_zero_zero S i j j)
      · rename_i b
        change G.graph.Adj z (g b) ↔ b = i ∨ moves j j b
        simpa only [moves,or_self] using new_old b
      · rename_i a
        change G.graph.Adj (g a) z ↔ a = i ∨ moves j j a
        rw [G.graph.adj_comm (g a) z]
        simpa only [moves,or_self] using new_old a
      · rename_i a b
        change G.graph.Adj (g a) (g b) ↔
          S.graph.Adj a b ∧ ¬ ((a = i ∧ moves j j b) ∨ (b = i ∧ moves j j a))
        simp only [moves,or_self]
        constructor
        · intro h
          have hab : a ≠ b := fun he => h.ne (congrArg g he)
          refine ⟨(hS a b).2 ⟨hab,Or.inl h⟩, ?_⟩
          rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
          · exact hnotxy (by simpa [hi,hj] using h)
          · exact hnotxy (by simpa [hi,hj] using h.symm)
        · rintro ⟨h,hn⟩
          rcases ((hS a b).1 h).2 with hr | hr
          · exact hr
          · rcases (virtual a b h.ne).1 hr with ⟨ha,hb⟩ | ⟨ha,hb⟩
            · exact (hn (Or.inl ⟨hginj (ha.trans hi.symm),hginj (hb.trans hj.symm)⟩)).elim
            · exact (hn (Or.inr ⟨hginj (hb.trans hi.symm),hginj (ha.trans hj.symm)⟩)).elim
    exact ⟨T, Relation.ReflTransGen.single (Or.inl (suppression_split_one hadj)), ⟨hcopy⟩⟩
  · suffices hc : S.graph ↪g G.graph from ⟨S,.refl,⟨hc⟩⟩
    refine ⟨⟨g,hginj⟩,?_⟩
    intro a b
    change G.graph.Adj (g a) (g b) ↔ S.graph.Adj a b
    constructor
    · intro h
      exact (hS a b).2 ⟨fun he => h.ne (congrArg g he),Or.inl h⟩
    · intro h
      refine ((hS a b).1 h).2.resolve_right fun hv => ?_
      rcases (virtual a b h.ne).1 hv with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact hboth ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      · exact hboth ⟨⟨b,hb⟩,⟨a,ha⟩⟩

theorem topological_minor_lifts_through_subdivision {G K H : FiniteGraph}
    (hk : IsSubdivision K G) (hh : IsInducedTopologicalMinor H K.graph) :
    IsInducedTopologicalMinor H G.graph := by
  induction hk using Relation.ReflTransGen.head_induction_on with
  | refl => exact hh
  | head hstep _ ih =>
    obtain ⟨S, hS, ⟨e⟩⟩ := ih
    rcases hstep with hs | hi
    · obtain ⟨T, hT, hcopy⟩ := lift_copy_through_suppression hs e
      exact ⟨T,hT.trans hS,hcopy⟩
    · obtain ⟨e'⟩ := hi
      exact ⟨S,hS,⟨e'.symm.toEmbedding.comp e⟩⟩


/-- Restrict a contraction to the full inverse image of an induced subgraph. -/
theorem pullback_induced_copy_through_contraction {G K S : FiniteGraph}
    (hc : Contraction G K) (e : S.graph ↪g K.graph) :
    Nonempty (S.graph ↪g G.graph) ∨
      ∃ G' : FiniteGraph, Contraction G' S ∧ Nonempty (G'.graph ↪g G.graph) := by
  classical
  obtain ⟨u,v,huv,f,hf,hfiber,hAdj⟩ := hc
  let c := f u
  have hfv : f v = c := (hfiber v u).2 (Or.inr (Or.inr ⟨rfl,rfl⟩))
  let A : Set (Fin G.order) := f ⁻¹' Set.range e
  let _ := Fintype.ofFinite A
  let G' := packGraph (G.graph.induce A)
  let E : A ≃ Fin G'.order := Fintype.equivFin A
  let go (a : Fin G'.order) : Fin G.order := (E.symm a).val
  have hgo : Function.Injective go := Subtype.val_injective.comp E.symm.injective
  have hcopy : G'.graph ↪g G.graph := ⟨⟨go,hgo⟩,fun {_ _} => Iff.rfl⟩
  have hmap (a : Fin G'.order) : ∃ i, e i = f (go a) := (E.symm a).property
  choose p hp using hmap
  have hp_inj_eq {a b : Fin G'.order} : p a = p b ↔ f (go a) = f (go b) := by
    rw [← hp a, ← hp b]
    exact e.injective.eq_iff.symm
  have lift (a : Fin G.order) (i : Fin S.order) (h : f a = e i) :
      ∃ b, go b = a ∧ p b = i := by
    let b := E ⟨a, ⟨i, h.symm⟩⟩
    have hb : go b = a := congrArg Subtype.val (E.symm_apply_apply _)
    exact ⟨b,hb,e.injective ((hp b).trans (hb ▸ h))⟩
  have hsurj : Function.Surjective p := by
    intro i
    obtain ⟨a,ha⟩ := hf (e i)
    obtain ⟨b,_,hb⟩ := lift a i ha
    exact ⟨b,hb⟩
  have hquot (i j : Fin S.order) : S.graph.Adj i j ↔ i ≠ j ∧
      ∃ a b, p a = i ∧ p b = j ∧ G'.graph.Adj a b := by
    constructor
    · intro h
      obtain ⟨_,a,b,ha,hb,hab⟩ := (hAdj _ _).1 (e.map_adj_iff.2 h)
      obtain ⟨a', h₁, h₂⟩ := lift a i ha
      obtain ⟨b', h₃, h₄⟩ := lift b j hb
      refine ⟨h.ne,a',b',h₂,h₄,?_⟩
      change G.graph.Adj (go a') (go b')
      rwa [h₁,h₃]
    · rintro ⟨hn,a,b,ha,hb,hab⟩
      exact e.map_adj_iff.1 ((hAdj _ _).2
        ⟨fun h => hn (e.injective h), go a, go b,
          (hp a).symm.trans (congrArg e ha), (hp b).symm.trans (congrArg e hb), hab⟩)
  by_cases hcenter : c ∈ Set.range e
  · right
    obtain ⟨i,hi⟩ := hcenter
    obtain ⟨u',hu',_⟩ := lift u i hi.symm
    obtain ⟨v',hv',_⟩ := lift v i (hfv.trans hi.symm)
    refine ⟨G',⟨u',v',?_,p,hsurj,?_,hquot⟩,⟨hcopy⟩⟩
    · change G.graph.Adj (go u') (go v')
      rwa [hu',hv']
    · intro a b
      rw [hp_inj_eq, hfiber, ← hu', ← hv']
      simp only [hgo.eq_iff]
  · left
    have hpinj : Function.Injective p := by
      intro a b hab
      have hn : ∀ x : Fin G'.order, f (go x) ≠ c :=
        fun x he => hcenter ⟨p x, (hp x).trans he⟩
      rcases (hfiber _ _).1 (hp_inj_eq.1 hab) with h | h | h
      · exact hgo h
      · exact (hn a (congrArg f h.1)).elim
      · exact (hn a ((congrArg f h.1).trans hfv)).elim
    let iso := Equiv.ofBijective p ⟨hpinj,hsurj⟩
    have hiso (i : Fin S.order) : p (iso.symm i) = i := iso.apply_symm_apply i
    have hE : S.graph ↪g G'.graph := by
      refine ⟨iso.symm.toEmbedding,?_⟩
      intro i j
      change G'.graph.Adj (iso.symm i) (iso.symm j) ↔ S.graph.Adj i j
      constructor
      · intro h
        exact (hquot i j).2 ⟨fun he => h.ne (congrArg iso.symm he), _, _, hiso i, hiso j, h⟩
      · intro h
        obtain ⟨_,a,b,ha,hb,hab⟩ := (hquot i j).1 h
        have h₁ := hpinj (ha.trans (hiso i).symm)
        have h₂ := hpinj (hb.trans (hiso j).symm)
        rwa [← h₁, ← h₂]
    exact ⟨hcopy.comp hE⟩

/-- The remaining finite normalization lemma for contractions of subdivisions. -/
def ShortenSplit : Prop :=
  ∀ H : FiniteGraph, (∀ i, degree H i ≤ 3) →
    ∀ G S : FiniteGraph, Contraction G S → IsSubdivision H S →
      ∃ G₀ S₀ : FiniteGraph, G₀.order ≤ H.order + 4 ∧ Contraction G₀ S₀ ∧
        IsSubdivision H S₀ ∧ IsSubdivision G₀ G

theorem bounded_test_sufficient_of_shortening (hshort : ShortenSplit) {H : FiniteGraph}
    (hd : ∀ i, degree H i ≤ 3)
    (htest : ∀ G S : FiniteGraph, G.order ≤ H.order + 4 → Contraction G S →
      IsSubdivision H S → IsInducedTopologicalMinor H G.graph) :
    HasUniversalImplication H := by
  intro G h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨H,.refl,⟨⟨Function.Embedding.refl _,fun {_ _} => Iff.rfl⟩⟩⟩
  | head hStep _ ih =>
    obtain ⟨S,hS,⟨e⟩⟩ := ih
    rcases hStep with h | h
    · rcases pullback_induced_copy_through_contraction h e with hn | ht
      · exact ⟨S,hS,hn⟩
      · obtain ⟨G',hG',⟨e'⟩⟩ := ht
        obtain ⟨G₀,S₀,hsize,hc,hS₀,hG₀⟩ := hshort H hd G' S hG' hS
        obtain ⟨T,hT,⟨et⟩⟩ := topological_minor_lifts_through_subdivision hG₀
          (htest G₀ S₀ hsize hc hS₀)
        exact ⟨T,hT,⟨e'.comp et⟩⟩
    · obtain ⟨e'⟩ := h
      exact ⟨S,hS,⟨e'.comp e⟩⟩

theorem main_of_shortening (hshort : ShortenSplit) : type_of% @OMA.S_mo_380218.main := by
  refine ⟨?_, fun _ => degree_two_universal, fun _ => universal_degree_three_in_triangle,
    line_graph_characterization⟩
  intro H
  constructor
  · intro h
    exact ⟨universal_has_degree_le_three h, fun _ _ _ => bounded_test_necessary h⟩
  · rintro ⟨hd,htest⟩
    exact bounded_test_sufficient_of_shortening hshort hd htest


theorem contraction_order {G S : FiniteGraph} (h : Contraction G S) :
    G.order = S.order + 1 := by
  classical
  obtain ⟨u,v,huv,f,hf,hfiber,_⟩ := h
  let A := ({v} : Set (Fin G.order))ᶜ
  let g (a : A) := f a.val
  have hinj : Function.Injective g := by
    intro a b hab
    rcases (hfiber a.val b.val).1 hab with h | h | h
    · exact Subtype.ext h
    · exact (b.property h.2).elim
    · exact (a.property h.1).elim
  have hsurj : Function.Surjective g := by
    intro i
    obtain ⟨x,hx⟩ := hf i
    by_cases h : x = v
    · refine ⟨⟨u,huv.ne⟩,?_⟩
      change f u = i
      exact ((hfiber u v).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))).trans (h ▸ hx)
    · exact ⟨⟨x,h⟩,hx⟩
  have hcard : A.ncard = S.order := by
    change Nat.card A = S.order
    rw [Nat.card_eq_of_bijective g ⟨hinj,hsurj⟩, Nat.card_fin]
  have hc := Set.ncard_compl_add_ncard ({v} : Set (Fin G.order))
  rw [show ({v} : Set (Fin G.order))ᶜ = A from rfl, hcard, Set.ncard_singleton, Nat.card_fin] at hc
  exact hc.symm

/-- A subdivision retains one vertex for every original vertex, and all new
vertices have degree two. -/
theorem subdivision_has_branch_markers {H S : FiniteGraph} (hs : IsSubdivision H S) :
    ∃ f : Fin H.order ↪ Fin S.order,
      (∀ u, degree S (f u) = degree H u) ∧
      ∀ v ∉ Set.range f, degree S v = 2 := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨Function.Embedding.refl _,fun _ => rfl,?_⟩
    intro v hv
    exact (hv ⟨v,rfl⟩).elim
  | @head G K step _ ih =>
    obtain ⟨f,hf,hdeg⟩ := ih
    rcases step with hs | he
    · obtain ⟨z,x,y,hxy,hnxy,hz,e,hrange,hAdj⟩ := hs
      refine ⟨f.trans e,fun u => ?_,?_⟩
      · change degree G (e (f u)) = degree H u
        rw [← (suppression_degree_eq hxy hnxy hz e hrange hAdj (f u)).1,hf]
      · intro v hv
        by_cases hvz : v = z
        · subst v
          have he : G.graph.neighborSet z = {x,y} := by
            ext w
            exact hz w
          rw [degree,he]
          change ({x,y} : Set (Fin G.order)).ncard = 2
          exact Set.ncard_pair hxy
        · have hr : v ∈ Set.range e := by rw [hrange]; exact hvz
          obtain ⟨a,rfl⟩ := hr
          have ha : a ∉ Set.range f := by
            rintro ⟨u,rfl⟩
            exact hv ⟨u,rfl⟩
          rw [← (suppression_degree_eq hxy hnxy hz e hrange hAdj a).1, hdeg a ha]
    · obtain ⟨e⟩ := he
      refine ⟨f.trans e.symm.toEquiv.toEmbedding,fun u => ?_,?_⟩
      · change degree G (e.symm (f u)) = degree H u
        rw [← hf u]
        exact le_antisymm
          (by simpa only [e.apply_symm_apply] using degree_le_of_iso e (e.symm (f u)))
          (degree_le_of_iso e.symm (f u))
      · intro v hv
        have hn : e v ∉ Set.range f := by
          intro h
          obtain ⟨u,hu⟩ := h
          exact hv ⟨u,by change e.symm (f u) = v; rw [hu,e.symm_apply_apply]⟩
        have heq : degree G v = degree K (e v) :=
          le_antisymm (degree_le_of_iso e v)
            (by simpa only [e.symm_apply_apply] using degree_le_of_iso e.symm (e v))
        rw [heq,hdeg _ hn]

/-- If all subdivision vertices lie at the split vertex or directly beside it,
the original host is within the size bound of the target statement. -/
theorem order_bound_of_local_subdivision_vertices
    {H G S : FiniteGraph} (h : Contraction G S) (hd : ∀ u, degree H u ≤ 3)
    (f : Fin H.order ↪ Fin S.order) (p : Fin S.order)
    (hmark : ∀ u, degree S (f u) = degree H u)
    (hnew : ∀ v ∉ Set.range f, degree S v = 2)
    (hnear : ∀ v ∉ Set.range f, v = p ∨ S.graph.Adj p v) :
    G.order ≤ H.order + 4 := by
  classical
  let A := Set.range f
  have hmarkCard : A.ncard = H.order := by
    rw [Set.ncard_range_of_injective f.injective,Nat.card_fin]
  have htotal := Set.ncard_add_ncard_compl A
  rw [hmarkCard,Nat.card_fin] at htotal
  suffices hextra : Aᶜ.ncard ≤ 3 by
    have hc := contraction_order h
    omega
  by_cases hp : p ∈ A
  · have hsubset : Aᶜ ⊆ S.graph.neighborSet p := by
      intro v hv
      exact (hnear v hv).resolve_left (fun h => hv (h.symm ▸ hp))
    have hcount := Set.ncard_le_ncard hsubset
    obtain ⟨u,hu⟩ := hp
    have hm : degree S p ≤ 3 := hu ▸ ((hmark u).trans_le (hd u))
    exact hcount.trans hm
  · have hsubset : Aᶜ ⊆ insert p (S.graph.neighborSet p) := by
      intro v hv
      exact hnear v hv
    have hcount := (Set.ncard_le_ncard hsubset).trans (Set.ncard_insert_le p (S.graph.neighborSet p))
    have hm : (S.graph.neighborSet p).ncard = 2 := hnew p hp
    linarith


private def InTriangle (G : FiniteGraph) (v : Fin G.order) : Prop :=
  ∃ a b, G.graph.Adj v a ∧ G.graph.Adj v b ∧ G.graph.Adj a b

private theorem not_in_triangle_of_two_neighbors {G : FiniteGraph} {z x y : Fin G.order}
    (hxy : ¬ G.graph.Adj x y)
    (hz : ∀ w, G.graph.Adj z w ↔ w = x ∨ w = y) : ¬ InTriangle G z := by
  rintro ⟨a,b,ha,hb,hab⟩
  rcases (hz a).1 ha with ha' | ha' <;> rcases (hz b).1 hb with hb' | hb'
  · apply hab.ne
    exact ha'.trans hb'.symm
  · apply hxy
    rwa [← ha',← hb']
  · apply hxy
    rw [← hb',← ha']
    exact hab.symm
  · apply hab.ne
    exact ha'.trans hb'.symm

private theorem triangle_of_embedding {G H : FiniteGraph} (f : G.graph ↪g H.graph) {u : Fin G.order}
    (h : InTriangle G u) : InTriangle H (f u) := by
  obtain ⟨a,b,ha,hb,hab⟩ := h
  exact ⟨f a,f b,f.map_adj_iff.2 ha,f.map_adj_iff.2 hb,f.map_adj_iff.2 hab⟩

theorem subdivision_unmarked_vertices_avoid_triangles {H S : FiniteGraph}
    (hs : IsSubdivision H S) :
    ∃ f : Fin H.order ↪ Fin S.order,
      (∀ u, degree S (f u) = degree H u) ∧
      ∀ v ∉ Set.range f, degree S v = 2 ∧ ¬ InTriangle S v := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨Function.Embedding.refl _,fun _ => rfl,
      fun v hv => (hv ⟨v,rfl⟩).elim⟩
  | @head G K step _ ih =>
    obtain ⟨f, hf, hdeg⟩ := ih
    rcases step with h | hi
    · obtain ⟨z,x,y,hxy,hnxy,hz,e,hrange,hAdj⟩ := h
      have hno := not_in_triangle_of_two_neighbors hnxy hz
      have get (v : Fin G.order) (hv : v ≠ z) : ∃ a, e a = v := by
        change v ∈ Set.range e
        rw [hrange]
        exact hv
      refine ⟨f.trans e, fun u => ?_,?_⟩
      · change degree G (e (f u)) = degree H u
        rw [← (suppression_degree_eq hxy hnxy hz e hrange hAdj (f u)).1, hf]
      · intro v hv
        by_cases hvz : v = z
        · subst v
          refine ⟨?_,hno⟩
          have he : G.graph.neighborSet z = {x,y} := by
            ext w
            exact hz w
          rw [degree,he]
          change ({x,y} : Set (Fin G.order)).ncard = 2
          exact Set.ncard_pair hxy
        · obtain ⟨i,rfl⟩ := get v hvz
          have hn : i ∉ Set.range f := by
            rintro ⟨j,rfl⟩
            exact hv ⟨j,rfl⟩
          have hQ := hdeg i hn
          refine ⟨(suppression_degree_eq hxy hnxy hz e hrange hAdj i).1.symm.trans hQ.1,?_⟩
          intro hT
          apply hQ.2
          obtain ⟨a,b,ha,hb,hab⟩ := hT
          have haz : a ≠ z := fun he => hno ⟨e i,b,he ▸ ha.symm,he ▸ hab,hb⟩
          have hbz : b ≠ z := fun he => hno ⟨e i,a,he ▸ hb.symm,he ▸ hab.symm,ha⟩
          obtain ⟨j,hj⟩ := get a haz
          obtain ⟨k,hk⟩ := get b hbz
          have real_adj (a b : Fin K.order) (h : G.graph.Adj (e a) (e b)) :
              K.graph.Adj a b := (hAdj a b).2 ⟨fun he => h.ne (congrArg e he),Or.inl h⟩
          exact ⟨j,k,real_adj i j (hj.symm ▸ ha),real_adj i k (hk.symm ▸ hb),
            real_adj j k (hj.symm ▸ hk.symm ▸ hab)⟩
    · obtain ⟨e⟩ := hi
      have heq (v : Fin G.order) : degree G v = degree K (e v) :=
        le_antisymm (degree_le_of_iso e v)
          (by simpa only [e.symm_apply_apply] using degree_le_of_iso e.symm (e v))
      refine ⟨f.trans e.symm.toEquiv.toEmbedding,fun u => ?_,?_⟩
      · change degree G (e.symm (f u)) = degree H u
        rw [heq,e.apply_symm_apply,hf]
      · intro v hv
        have hn : e v ∉ Set.range f := by
          rintro ⟨u,hu⟩
          exact hv ⟨u,by change e.symm (f u) = v; rw [hu,e.symm_apply_apply]⟩
        have hQ := hdeg _ hn
        exact ⟨(heq v).trans hQ.1,
          fun hT => hQ.2 (triangle_of_embedding e.toEmbedding hT)⟩

private theorem two_nonadjacent_neighbors {G : FiniteGraph} {v : Fin G.order}
    (hd : degree G v = 2) (ht : ¬ InTriangle G v) :
    ∃ a b, a ≠ b ∧ ¬ G.graph.Adj a b ∧ ∀ w, G.graph.Adj v w ↔ w = a ∨ w = b := by
  obtain ⟨a,b,hab,hcover⟩ := Nat.card_eq_two_iff.1 hd
  have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  refine ⟨a.val,b.val,hab',fun h => ht ⟨a.val,b.val,a.property,b.property,h⟩,?_⟩
  intro w
  constructor
  · intro hw
    let ww : G.graph.neighborSet v := ⟨w,hw⟩
    have h : ww ∈ ({a,b} : Set (G.graph.neighborSet v)) := by
      rw [hcover]
      exact Set.mem_univ _
    rcases h with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (rfl | rfl)
    · exact a.property
    · exact b.property

theorem subdivision_unmarked_vertices_suppressible {H S : FiniteGraph}
    (hs : IsSubdivision H S) :
    ∃ f : Fin H.order ↪ Fin S.order,
      (∀ u, degree S (f u) = degree H u) ∧
      ∀ v ∉ Set.range f, ∃ a b,
        a ≠ b ∧ ¬ S.graph.Adj a b ∧ ∀ w, S.graph.Adj v w ↔ w = a ∨ w = b := by
  obtain ⟨f,hf,h⟩ := subdivision_unmarked_vertices_avoid_triangles hs
  exact ⟨f,hf,fun v hv => two_nonadjacent_neighbors (h v hv).1 (h v hv).2⟩


private def spliceAdj {V : Type*} (R : V → V → Prop) (z : V) (a b : V) : Prop :=
  a ≠ b ∧ (R a b ∨ R a z ∧ R b z)

/-- On vertices retained in both graphs, the adjacency relation obtained
by splicing out two vertices is independent of their order. -/
theorem splice_adjacency_commutes {V : Type*} {R : V → V → Prop}
    (hs : ∀ a b, R a b ↔ R b a) {a b z w : V}
    (haz : a ≠ z) (hbz : b ≠ z) (haw : a ≠ w) (hbw : b ≠ w) :
    spliceAdj (spliceAdj R z) w a b ↔ spliceAdj (spliceAdj R w) z a b := by
  simp only [spliceAdj]
  rw [hs w z]
  tauto

private def spliceGraph {V : Type*} (G : SimpleGraph V) (z : V) :
    SimpleGraph {v : V // v ≠ z} where
  Adj a b := spliceAdj G.Adj z a.val b.val
  symm := by
    constructor
    rintro a b ⟨hne, h | ⟨ha,hb⟩⟩
    · exact ⟨hne.symm,Or.inl h.symm⟩
    · exact ⟨hne.symm,Or.inr ⟨hb,ha⟩⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

private noncomputable abbrev splicedFiniteGraph (G : FiniteGraph) (z : Fin G.order) : FiniteGraph :=
  letI := Fintype.ofFinite {v : Fin G.order // v ≠ z}
  packGraph (spliceGraph G.graph z)

theorem suppression_at (G : FiniteGraph) (z x y : Fin G.order) (hxy : x ≠ y)
    (hnxy : ¬ G.graph.Adj x y) (hz : ∀ w, G.graph.Adj z w ↔ w = x ∨ w = y) :
    Suppression G (splicedFiniteGraph G z) := by
  classical
  let _ := Fintype.ofFinite {v : Fin G.order // v ≠ z}
  let E := Fintype.equivFin {v : Fin G.order // v ≠ z}
  let f : Fin (splicedFiniteGraph G z).order ↪ Fin G.order :=
    ⟨fun a => (E.symm a).val,Subtype.val_injective.comp E.symm.injective⟩
  refine ⟨z,x,y,hxy,hnxy,hz,f,?_,?_⟩
  · ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact (E.symm i).property
    · intro hw
      refine ⟨E ⟨w,hw⟩,?_⟩
      change (E.symm (E ⟨w,hw⟩)).val = w
      rw [E.symm_apply_apply]
  · intro a b
    change spliceAdj G.graph.Adj z (f a) (f b) ↔
      a ≠ b ∧ (G.graph.Adj (f a) (f b) ∨ G.graph.Adj (f a) z ∧ G.graph.Adj (f b) z)
    unfold spliceAdj
    exact and_congr (not_congr f.injective.eq_iff) Iff.rfl


/-- A degree-two vertex away from a contracted edge can be suppressed on both
sides of the contraction. -/
theorem prune_away_from_split {G S : FiniteGraph} {u v : Fin G.order}
    (huv : G.graph.Adj u v) (z x y : Fin S.order)
    (hxy : x ≠ y) (hnxy : ¬ S.graph.Adj x y)
    (hz : ∀ q, S.graph.Adj z q ↔ q = x ∨ q = y)
    (hfar : ∃ f : Fin G.order → Fin S.order,
      Function.Surjective f ∧
      (∀ a b, f a = f b ↔ a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
      (∀ a b, S.graph.Adj a b ↔ a ≠ b ∧ ∃ s t, f s = a ∧ f t = b ∧ G.graph.Adj s t) ∧
      z ≠ f u ∧ ¬ S.graph.Adj z (f u)) :
    ∃ G' : FiniteGraph, Suppression G G' ∧ Contraction G' (splicedFiniteGraph S z) := by
  classical
  obtain ⟨f,hsurj,hfiber,hAdj,hzc,hznc⟩ := hfar
  let c := f u
  have hfv : f v = c := (hfiber v u).2 (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have outside {a b : Fin G.order} (ha : f a ≠ c) (h : f a = f b) : a = b := by
    rcases (hfiber a b).1 h with h | h | h
    · exact h
    · exact (ha (congrArg f h.1)).elim
    · exact (ha ((congrArg f h.1).trans hfv)).elim
  obtain ⟨w,hw⟩ := hsurj z
  obtain ⟨a,ha⟩ := hsurj x
  obtain ⟨b,hb⟩ := hsurj y
  have hx : x ≠ c := by
    intro h
    apply hznc
    change S.graph.Adj z c
    rw [← h]
    exact (hz x).2 (Or.inl rfl)
  have hy : y ≠ c := by
    intro h
    apply hznc
    change S.graph.Adj z c
    rw [← h]
    exact (hz y).2 (Or.inr rfl)
  have hu : u ≠ w := fun h => hzc (hw.symm.trans (congrArg f h).symm)
  have hv : v ≠ w := fun h => hzc (hw.symm.trans ((congrArg f h).symm.trans hfv))
  have hab : a ≠ b := fun h => hxy (ha.symm.trans ((congrArg f h).trans hb))
  have hunique : ∀ t : Fin G.order, f t = z ↔ t = w := by
    intro t
    exact ⟨fun h => outside (h.symm ▸ hzc) (h.trans hw.symm), fun h => h.symm ▸ hw⟩
  have hnowrap (s t : Fin G.order) (he : f s ≠ f t) (h : G.graph.Adj s t) :
      S.graph.Adj (f s) (f t) := (hAdj _ _).2 ⟨he,s,t,rfl,rfl,h⟩
  have hexact (s t : Fin G.order) (hs : f s ≠ c) (ht : f t ≠ c) :
      S.graph.Adj (f s) (f t) ↔ G.graph.Adj s t := by
    constructor
    · intro h
      obtain ⟨_,a',b',ha',hb',hh⟩ := (hAdj ..).1 h
      have e₁ := outside (ha'.symm ▸ hs) ha'
      have e₂ := outside (hb'.symm ▸ ht) hb'
      rwa [e₁,e₂] at hh
    · intro h
      exact hnowrap _ _ (fun he => h.ne (outside hs he)) h
  have hNbr (t : Fin G.order) : G.graph.Adj w t ↔ t = a ∨ t = b := by
    constructor
    · intro h
      have hn : f w ≠ f t := fun he => h.ne (outside (hw.symm ▸ hzc) he)
      have hs : S.graph.Adj z (f t) := hw ▸ hnowrap _ _ hn h
      rcases (hz _).1 hs with h | h
      · exact Or.inl (outside (h.symm ▸ hx) (h.trans ha.symm))
      · exact Or.inr (outside (h.symm ▸ hy) (h.trans hb.symm))
    · intro he
      rcases he with he | he
      · subst t
        apply (hexact w a (hw.symm ▸ hzc) (ha.symm ▸ hx)).1
        rw [hw,ha]
        exact (hz _).2 (Or.inl rfl)
      · subst t
        apply (hexact w b (hw.symm ▸ hzc) (hb.symm ▸ hy)).1
        rw [hw,hb]
        exact (hz _).2 (Or.inr rfl)
  have hnab : ¬ G.graph.Adj a b := by
    intro h
    apply hnxy
    rw [← ha,← hb]
    exact (hexact a b (ha.symm ▸ hx) (hb.symm ▸ hy)).2 h
  let P := {t : Fin G.order // t ≠ w}
  let Q := {t : Fin S.order // t ≠ z}
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite Q
  let G' := splicedFiniteGraph G w
  let S' := splicedFiniteGraph S z
  let EG : P ≃ Fin G'.order := Fintype.equivFin P
  let ES : Q ≃ Fin S'.order := Fintype.equivFin Q
  let F (t : P) : Q := ⟨f t.val,fun h => t.property ((hunique _).1 h)⟩
  let φ (i : Fin G'.order) : Fin S'.order := ES (F (EG.symm i))
  have hφ : Function.Surjective φ := by
    intro k
    obtain ⟨t,ht⟩ := hsurj (ES.symm k).val
    have hw' : t ≠ w := fun he => (ES.symm k).property (ht.symm.trans ((congrArg f he).trans hw))
    refine ⟨EG ⟨t,hw'⟩,?_⟩
    change ES (F (EG.symm (EG ⟨t,hw'⟩))) = k
    rw [EG.symm_apply_apply]
    exact (congrArg ES (Subtype.ext ht)).trans (ES.apply_symm_apply k)
  let iu := EG ⟨u,hu⟩
  let iv := EG ⟨v,hv⟩
  have hiu : (EG.symm iu).val = u := congrArg Subtype.val (EG.symm_apply_apply _)
  have hiv : (EG.symm iv).val = v := congrArg Subtype.val (EG.symm_apply_apply _)
  refine ⟨G', suppression_at G w a b hab hnab hNbr, iu, iv, ?_, φ, hφ, ?_, ?_⟩
  · change spliceAdj G.graph.Adj w (EG.symm iu).val (EG.symm iv).val
    rw [hiu,hiv]
    exact ⟨huv.ne,Or.inl huv⟩
  · intro i j
    have hquot : φ i = φ j ↔ f (EG.symm i).val = f (EG.symm j).val :=
      ⟨fun he => congrArg Subtype.val (ES.injective he),
        fun he => congrArg ES (Subtype.ext he)⟩
    have hi : Function.Injective (fun x => (EG.symm x).val) :=
      Subtype.val_injective.comp EG.symm.injective
    rw [hquot,hfiber,← hiu,← hiv,hi.eq_iff,hi.eq_iff,hi.eq_iff,hi.eq_iff,hi.eq_iff]
  · intro i j
    let i' := ES.symm i
    let j' := ES.symm j
    have lift (t : Fin G.order) (s : Q) (ht : f t = s.val) :
        ∃ r : Fin G'.order, (EG.symm r).val = t ∧ φ r = ES s := by
      have hw' : t ≠ w := fun he => s.property (ht.symm.trans ((congrArg f he).trans hw))
      refine ⟨EG ⟨t,hw'⟩,congrArg Subtype.val (EG.symm_apply_apply _),?_⟩
      change ES (F (EG.symm (EG ⟨t,hw'⟩))) = ES s
      rw [EG.symm_apply_apply]
      exact congrArg ES (Subtype.ext ht)
    change spliceAdj S.graph.Adj z i'.val j'.val ↔ _
    constructor
    · intro h
      obtain ⟨hij,h⟩ := h
      have hn : i ≠ j := fun he => hij (congrArg (fun k => (ES.symm k).val) he)
      rcases h with h | ⟨hi,hj⟩
      · obtain ⟨_,a,b,ha,hb,hab⟩ := (hAdj _ _).1 h
        obtain ⟨r,hr,hr'⟩ := lift a i' ha
        obtain ⟨s,hs,hs'⟩ := lift b j' hb
        refine ⟨hn,r,s,hr'.trans (ES.apply_symm_apply i),hs'.trans (ES.apply_symm_apply j),?_⟩
        change spliceAdj G.graph.Adj w (EG.symm r).val (EG.symm s).val
        rw [hr,hs]
        exact ⟨hab.ne,Or.inl hab⟩
      · obtain ⟨_,a,a',ha,ha',haa'⟩ := (hAdj _ _).1 hi
        obtain ⟨_,b,b',hb,hb',hbb'⟩ := (hAdj _ _).1 hj
        have he₁ := (hunique a').1 ha'
        have he₂ := (hunique b').1 hb'
        obtain ⟨r,hr,hr'⟩ := lift a i' ha
        obtain ⟨s,hs,hs'⟩ := lift b j' hb
        refine ⟨hn,r,s,hr'.trans (ES.apply_symm_apply i),hs'.trans (ES.apply_symm_apply j),?_⟩
        change spliceAdj G.graph.Adj w (EG.symm r).val (EG.symm s).val
        rw [hr,hs]
        exact ⟨fun he => hij (ha.symm.trans ((congrArg f he).trans hb)),
          Or.inr ⟨he₁ ▸ haa',he₂ ▸ hbb'⟩⟩
    · rintro ⟨hne,r,s,hr,hs,h⟩
      have hr' : f (EG.symm r).val = i'.val := congrArg Subtype.val
        (ES.injective (hr.trans (ES.apply_symm_apply i).symm))
      have hs' : f (EG.symm s).val = j'.val := congrArg Subtype.val
        (ES.injective (hs.trans (ES.apply_symm_apply j).symm))
      refine ⟨fun he => hne (ES.symm.injective (Subtype.ext he)),?_⟩
      have hn : i'.val ≠ j'.val := fun he => hne (ES.symm.injective (Subtype.ext he))
      change spliceAdj G.graph.Adj w (EG.symm r).val (EG.symm s).val at h
      rcases h.2 with h | ⟨h₁,h₂⟩
      · exact Or.inl (hr' ▸ hs' ▸ hnowrap _ _ (hr'.symm ▸ hs'.symm ▸ hn) h)
      · have h₁' := hnowrap _ _ (hr'.symm ▸ hw.symm ▸ i'.property) h₁
        have h₂' := hnowrap _ _ (hs'.symm ▸ hw.symm ▸ j'.property) h₂
        exact Or.inr ⟨hr' ▸ hw ▸ h₁',hs' ▸ hw ▸ h₂'⟩


/-- For two suppressible vertices, if suppressing one creates a triangle at
the other, the reverse order creates the corresponding triangle as well. -/
theorem triangle_after_splice_is_symmetric {G : FiniteGraph} {w z : Fin G.order}
    (_hwz : w ≠ z)
    (hw : ∃ a b, a ≠ b ∧ ¬ G.graph.Adj a b ∧
      ∀ v, G.graph.Adj w v ↔ v = a ∨ v = b)
    (hz : ∃ a b, a ≠ b ∧ ¬ G.graph.Adj a b ∧
      ∀ v, G.graph.Adj z v ↔ v = a ∨ v = b)
    (h : ∃ i j, i ≠ z ∧ j ≠ z ∧ spliceAdj G.graph.Adj z w i ∧
      spliceAdj G.graph.Adj z w j ∧ spliceAdj G.graph.Adj z i j) :
    ∃ i j, i ≠ w ∧ j ≠ w ∧ spliceAdj G.graph.Adj w z i ∧
      spliceAdj G.graph.Adj w z j ∧ spliceAdj G.graph.Adj w i j := by
  classical
  obtain ⟨i,j,hiz,hjz,hi,hj,hij⟩ := h
  have symmetric (v a b : Fin G.order) :
      spliceAdj G.graph.Adj v a b → spliceAdj G.graph.Adj v b a := by
    rintro ⟨hne,h | ⟨ha,hb⟩⟩
    · exact ⟨hne.symm,Or.inl h.symm⟩
    · exact ⟨hne.symm,Or.inr ⟨hb,ha⟩⟩
  by_cases ha : G.graph.Adj w z
  · have other (a b : Fin G.order)
        (he : ∃ p q, p ≠ q ∧ ¬ G.graph.Adj p q ∧
          ∀ v, G.graph.Adj a v ↔ v = p ∨ v = q) (hab : G.graph.Adj a b) :
        ∃ p, p ≠ b ∧ ¬ G.graph.Adj b p ∧
          ∀ v, G.graph.Adj a v ↔ v = b ∨ v = p := by
      obtain ⟨p,q,hpq,hn,he⟩ := he
      rcases (he b).1 hab with h | h
      · subst b
        exact ⟨q,hpq.symm,hn,he⟩
      · subst b
        exact ⟨p,hpq,fun h => hn h.symm,fun v => (he v).trans or_comm⟩
    obtain ⟨a,haz,hnza,hwa⟩ := other w z hw ha
    obtain ⟨b,hbw,_,hzb⟩ := other z w hz ha.symm
    have hwa' : G.graph.Adj w a := (hwa _).2 (Or.inr rfl)
    have hzb' : G.graph.Adj z b := (hzb _).2 (Or.inr rfl)
    have hab : a ≠ b := fun h => hnza (h.symm ▸ hzb')
    have displaced {t : Fin G.order} (htz : t ≠ z) (ht : spliceAdj G.graph.Adj z w t) :
        t = a ∨ t = b := by
      rcases ht.2 with h | ⟨_,h⟩
      · exact Or.inl (((hwa t).1 h).resolve_left htz)
      · exact Or.inr (((hzb t).1 h.symm).resolve_left ht.1.symm)
    have hsplice : spliceAdj G.graph.Adj z a b := by
      rcases displaced hiz hi with h | h <;> rcases displaced hjz hj with h' | h'
      · exact (hij.1 (h.trans h'.symm)).elim
      · exact h ▸ h' ▸ hij
      · exact h' ▸ h ▸ symmetric z i j hij
      · exact (hij.1 (h.trans h'.symm)).elim
    have hbase : G.graph.Adj a b := hsplice.2.resolve_right (fun h => hnza h.1.symm)
    exact ⟨a,b,hwa'.ne.symm,hbw,
      ⟨haz.symm,Or.inr ⟨ha.symm,hwa'.symm⟩⟩,⟨hzb'.ne,Or.inl hzb'⟩,⟨hab,Or.inl hbase⟩⟩
  · obtain ⟨a,b,hab,hnab,hw'⟩ := hw
    have hwa : G.graph.Adj w a := (hw' _).2 (Or.inl rfl)
    have hwb : G.graph.Adj w b := (hw' _).2 (Or.inr rfl)
    have hs : spliceAdj G.graph.Adj z a b := by
      have hi' := (hw' i).1 (hi.2.resolve_right fun h => ha h.1)
      have hj' := (hw' j).1 (hj.2.resolve_right fun h => ha h.1)
      rcases hi' with h | h <;> rcases hj' with h' | h'
      · exact (hij.1 (h.trans h'.symm)).elim
      · exact h ▸ h' ▸ hij
      · exact h' ▸ h ▸ symmetric z i j hij
      · exact (hij.1 (h.trans h'.symm)).elim
    have hza : G.graph.Adj z a := (hs.2.resolve_left hnab).1.symm
    have hzb : G.graph.Adj z b := (hs.2.resolve_left hnab).2.symm
    exact ⟨a,b,hwa.ne.symm,hwb.ne.symm,⟨hza.ne,Or.inl hza⟩,⟨hzb.ne,Or.inl hzb⟩,
      ⟨hab,Or.inr ⟨hwa.symm,hwb.symm⟩⟩⟩


/-- The canonical splice graphs for the two orders are isomorphic by keeping
the labels of all retained vertices. -/
theorem splice_graphs_commute {V : Type*} (G : SimpleGraph V) {z w : V} (hzw : z ≠ w) :
    Nonempty
      (spliceGraph (spliceGraph G z) ⟨w,hzw.symm⟩ ≃g
        spliceGraph (spliceGraph G w) ⟨z,hzw⟩) := by
  let A := {a : {v : V // v ≠ z} // a ≠ ⟨w,hzw.symm⟩}
  let B := {a : {v : V // v ≠ w} // a ≠ ⟨z,hzw⟩}
  let move (a : A) : B :=
    ⟨⟨a.val.val,fun h => a.property (Subtype.ext h)⟩,
      fun h => a.val.property (congrArg Subtype.val h)⟩
  let back (b : B) : A :=
    ⟨⟨b.val.val,fun h => b.property (Subtype.ext h)⟩,
      fun h => b.val.property (congrArg Subtype.val h)⟩
  let E : A ≃ B :=
    ⟨move,back,fun a => Subtype.ext (Subtype.ext rfl),fun b => Subtype.ext (Subtype.ext rfl)⟩
  have labelAdj {z w : V} (h : z ≠ w)
      (a b : {v : {u : V // u ≠ z} // v ≠ ⟨w,h.symm⟩}) :
      (spliceGraph (spliceGraph G z) ⟨w,h.symm⟩).Adj a b ↔
        spliceAdj (spliceAdj G.Adj z) w a.val.val b.val.val := by
    change (a.val ≠ b.val ∧
      (spliceAdj G.Adj z a.val.val b.val.val ∨
        spliceAdj G.Adj z a.val.val w ∧ spliceAdj G.Adj z b.val.val w)) ↔ _
    unfold spliceAdj
    have hne : a.val ≠ b.val ↔ a.val.val ≠ b.val.val :=
      ⟨fun h he => h (Subtype.ext he), fun h he => h (congrArg Subtype.val he)⟩
    rw [hne]
  refine ⟨⟨E,?_⟩⟩
  intro a b
  change (spliceGraph (spliceGraph G w) ⟨z,hzw⟩).Adj (move a) (move b) ↔
    (spliceGraph (spliceGraph G z) ⟨w,hzw.symm⟩).Adj a b
  rw [labelAdj hzw.symm (move a) (move b), labelAdj hzw a b]
  exact (splice_adjacency_commutes (fun a b => G.adj_comm a b) a.val.property b.val.property
    (fun h => a.property (Subtype.ext h)) (fun h => b.property (Subtype.ext h))).symm


/-- The graph obtained by suppressing a vertex is determined up to isomorphism. -/
theorem labeling_after_suppression {G H : FiniteGraph} {z : Fin G.order}
    (f : Fin H.order ↪ Fin G.order) (hr : Set.range f = {w | w ≠ z})
    (hAdj : ∀ a b, H.graph.Adj a b ↔
      a ≠ b ∧ (G.graph.Adj (f a) (f b) ∨ G.graph.Adj (f a) z ∧ G.graph.Adj (f b) z)) :
    ∃ e : H.graph ≃g spliceGraph G.graph z, ∀ a, (e a).val = f a := by
  let g (a : Fin H.order) : {w : Fin G.order // w ≠ z} := ⟨f a,by
    have h : f a ∈ Set.range f := ⟨a,rfl⟩
    rwa [hr] at h⟩
  have hi : Function.Injective g := fun i j h => f.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective g := by
    intro v
    have hh : v.val ∈ Set.range f := by rw [hr]; exact v.property
    obtain ⟨a,ha⟩ := hh
    exact ⟨a,Subtype.ext ha⟩
  let E := Equiv.ofBijective g ⟨hi,hsurj⟩
  refine ⟨⟨E,?_⟩,fun _ => rfl⟩
  intro a b
  change spliceAdj G.graph.Adj z (f a) (f b) ↔ H.graph.Adj a b
  rw [hAdj]
  exact and_congr (not_congr f.injective.eq_iff) Iff.rfl

/-- Canonical splicing commutes with changes of vertex labels. -/
theorem splice_preserves_iso {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) (z : V) :
    Nonempty (spliceGraph G z ≃g spliceGraph K (e z)) := by
  let g (v : {v : V // v ≠ z}) : {w : W // w ≠ e z} :=
    ⟨e v.val,fun h => v.property (e.injective h)⟩
  have hi : Function.Injective g := fun a b h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective g := by
    intro y
    have hne : e.symm y.val ≠ z := fun h => y.property
      ((e.apply_symm_apply y.val).symm.trans (congrArg e h))
    exact ⟨⟨e.symm y.val,hne⟩,Subtype.ext (e.apply_symm_apply y.val)⟩
  refine ⟨⟨Equiv.ofBijective g ⟨hi,hsurj⟩,?_⟩⟩
  intro a b
  change spliceAdj K.Adj (e z) (e a.val) (e b.val) ↔
    spliceAdj G.Adj z a.val b.val
  unfold spliceAdj
  exact and_congr (not_congr e.injective.eq_iff)
    (or_congr e.map_adj_iff (and_congr e.map_adj_iff e.map_adj_iff))


/-- A valid sequence of suppressions can start with any of its unmarked
vertices. The embedding marks the vertices retained at the end. -/
def ReorderSubdivision : Prop :=
  ∀ H S : FiniteGraph, IsSubdivision H S →
    ∃ f : Fin H.order ↪ Fin S.order,
      (∀ u, degree S (f u) = degree H u) ∧
      ∀ v ∉ Set.range f, degree S v = 2 ∧ ¬ InTriangle S v ∧
        IsSubdivision H (splicedFiniteGraph S v)

theorem shorten_split_of_reordering (hreorder : ReorderSubdivision) : ShortenSplit := by
  classical
  intro H hd G S hc hs
  let P (n : ℕ) : Prop := ∀ A B : FiniteGraph, A.order = n →
    Contraction A B → IsSubdivision H B →
      ∃ A₀ B₀ : FiniteGraph, A₀.order ≤ H.order + 4 ∧ Contraction A₀ B₀ ∧
        IsSubdivision H B₀ ∧ IsSubdivision A₀ A
  suffices h : ∀ n, P n from h G.order G S rfl hc hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B hAn hc hs
    obtain ⟨mark,hmark,hv⟩ := hreorder H B hs
    obtain ⟨u,v,huv,f,hsurj,hfib,hadj⟩ := hc
    have hc : Contraction A B := ⟨u,v,huv,f,hsurj,hfib,hadj⟩
    let p := f u
    by_cases hnear : ∀ z ∉ Set.range mark, z = p ∨ B.graph.Adj p z
    · have hsized := order_bound_of_local_subdivision_vertices hc hd mark p hmark
          (fun z hz => (hv z hz).1) hnear
      exact ⟨A,B,hsized,hc,hs,.refl⟩
    · push Not at hnear
      obtain ⟨z,hz,hn⟩ := hnear
      obtain ⟨x,y,hxy,hnxy,hNbr⟩ := two_nonadjacent_neighbors (hv z hz).1 (hv z hz).2.1
      obtain ⟨A',hA',hB'⟩ := prune_away_from_split huv z x y hxy hnxy hNbr
        ⟨f,hsurj,hfib,hadj,hn.1,fun h => hn.2 h.symm⟩
      have hsize : A.order = A'.order + 1 := contraction_order (contraction_of_suppression hA')
      obtain ⟨A₀,B₀,hsmall,hc₀,hs₀,hprev⟩ :=
        ih A'.order (by omega) A' (splicedFiniteGraph B z) rfl hB' (hv z hz).2.2
      exact ⟨A₀,B₀,hsmall,hc₀,hs₀,hprev.head (Or.inl hA')⟩

theorem main_of_reordering (hreorder : ReorderSubdivision) : type_of% @OMA.S_mo_380218.main :=
  main_of_shortening (shorten_split_of_reordering hreorder)


private noncomputable def spliceIso (G : FiniteGraph) (z : Fin G.order) :
    (splicedFiniteGraph G z).graph ≃g spliceGraph G.graph z :=
  letI := Fintype.ofFinite {v : Fin G.order // v ≠ z}
  packGraphIso (spliceGraph G.graph z)

private theorem degree_after_splice {G : FiniteGraph} {z x y v : Fin G.order}
    (hxy : x ≠ y) (hnxy : ¬ G.graph.Adj x y)
    (hz : ∀ w, G.graph.Adj z w ↔ w = x ∨ w = y) (hv : v ≠ z) :
    degree (splicedFiniteGraph G z) ((spliceIso G z).symm ⟨v,hv⟩) = degree G v := by
  let e := spliceIso G z
  let f : Fin (splicedFiniteGraph G z).order ↪ Fin G.order :=
    ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have hr : Set.range f = {w | w ≠ z} := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hw
      exact ⟨e.symm ⟨w,hw⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hAdj (a b : Fin (splicedFiniteGraph G z).order) :
      (splicedFiniteGraph G z).graph.Adj a b ↔
        a ≠ b ∧ (G.graph.Adj (f a) (f b) ∨ G.graph.Adj (f a) z ∧ G.graph.Adj (f b) z) := by
    rw [← e.map_adj_iff]
    change spliceAdj G.graph.Adj z (f a) (f b) ↔ _
    unfold spliceAdj
    exact and_congr (not_congr f.injective.eq_iff) Iff.rfl
  have ht := (suppression_degree_eq hxy hnxy hz f hr hAdj (e.symm ⟨v,hv⟩)).1
  rw [show f (e.symm ⟨v,hv⟩) = v from congrArg Subtype.val (e.apply_symm_apply _)] at ht
  exact ht

private theorem triangle_after_splice {G : FiniteGraph} {z v : Fin G.order} (hv : v ≠ z) :
    InTriangle (splicedFiniteGraph G z) ((spliceIso G z).symm ⟨v,hv⟩) ↔
      ∃ a b, a ≠ z ∧ b ≠ z ∧ spliceAdj G.graph.Adj z v a ∧
        spliceAdj G.graph.Adj z v b ∧ spliceAdj G.graph.Adj z a b := by
  let e := spliceIso G z
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    have ha' := e.map_adj_iff.2 ha
    have hb' := e.map_adj_iff.2 hb
    rw [e.apply_symm_apply] at ha' hb'
    exact ⟨(e a).val,(e b).val,(e a).property,(e b).property,ha',hb',e.map_adj_iff.2 hab⟩
  · rintro ⟨a,b,ha,hb,hva,hvb,hab⟩
    exact ⟨e.symm ⟨a,ha⟩,e.symm ⟨b,hb⟩,e.symm.map_adj_iff.2 hva,
      e.symm.map_adj_iff.2 hvb,e.symm.map_adj_iff.2 hab⟩


private theorem reorder_one_suppression {H G K : FiniteGraph} {z x y v : Fin G.order}
    (hxy : x ≠ y) (hnxy : ¬ G.graph.Adj x y)
    (hz : ∀ w, G.graph.Adj z w ↔ w = x ∨ w = y)
    (e : K.graph ≃g spliceGraph G.graph z)
    {a : Fin K.order} (hv : v ≠ z) (hea : e a = ⟨v,hv⟩)
    (hno : ¬ InTriangle K a)
    (hHv : IsSubdivision H (splicedFiniteGraph K a))
    (hV : ∃ p q, p ≠ q ∧ ¬ G.graph.Adj p q ∧
      ∀ w, G.graph.Adj v w ↔ w = p ∨ w = q) :
    IsSubdivision H (splicedFiniteGraph G v) := by
  obtain ⟨p,q,hpq,hnpq,hvNbr⟩ := hV
  let E := spliceIso G v
  let z' := E.symm ⟨z,hv.symm⟩
  have hzDeg : degree G z = 2 := by
    have he : G.graph.neighborSet z = {x,y} := by
      ext w
      exact hz w
    rw [degree, he]
    change ({x,y} : Set (Fin G.order)).ncard = 2
    exact Set.ncard_pair hxy
  have hd : degree (splicedFiniteGraph G v) z' = 2 :=
    (degree_after_splice hpq hnpq hvNbr hv.symm).trans hzDeg
  have hno' : ¬ InTriangle (splicedFiniteGraph G v) z' := by
    intro hT
    have hT' := (triangle_after_splice hv.symm).1 hT
    have hSwap := triangle_after_splice_is_symmetric hv.symm
      ⟨x,y,hxy,hnxy,hz⟩ ⟨p,q,hpq,hnpq,hvNbr⟩ hT'
    have hOrig := (triangle_after_splice hv).2 hSwap
    let I : (splicedFiniteGraph G z).graph ≃g K.graph := (spliceIso G z).trans e.symm
    have hI : I ((spliceIso G z).symm ⟨v,hv⟩) = a := by
      change e.symm ((spliceIso G z) ((spliceIso G z).symm ⟨v,hv⟩)) = a
      rw [(spliceIso G z).apply_symm_apply, ← hea, e.symm_apply_apply]
    have ht := triangle_of_embedding (SimpleGraph.Iso.toEmbedding I) hOrig
    change InTriangle K (I ((spliceIso G z).symm ⟨v,hv⟩)) at ht
    rw [hI] at ht
    exact hno ht
  obtain ⟨r,s,hrs,hnrs,hzNbr⟩ := two_nonadjacent_neighbors hd hno'
  have hsupp := suppression_at (splicedFiniteGraph G v) z' r s hrs hnrs hzNbr
  obtain ⟨J⟩ := splice_preserves_iso E z'
  have hz' : E z' = ⟨z,hv.symm⟩ := E.apply_symm_apply _
  rw [hz'] at J
  obtain ⟨K₁⟩ := splice_graphs_commute G.graph hv
  obtain ⟨K₂⟩ := splice_preserves_iso e a
  rw [hea] at K₂
  let L : (splicedFiniteGraph (splicedFiniteGraph G v) z').graph ≃g
      (splicedFiniteGraph K a).graph := (spliceIso (splicedFiniteGraph G v) z').trans
    (J.trans (K₁.trans (K₂.symm.trans (spliceIso K a).symm)))
  have hnext : IsSubdivision H (splicedFiniteGraph (splicedFiniteGraph G v) z') :=
    hHv.head (Or.inr ⟨L⟩)
  exact hnext.head (Or.inl hsupp)

theorem subdivision_reorders : ReorderSubdivision := by
  intro H S hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨Function.Embedding.refl _,fun _ => rfl,
      fun v hv => (hv ⟨v,rfl⟩).elim⟩
  | @head G K hStep hK ih =>
    obtain ⟨f,hf,hbranch⟩ := ih
    rcases hStep with h | hi
    · obtain ⟨z,x,y,hxy,hnxy,hz,e,hrange,hAdj⟩ := h
      obtain ⟨L,hL⟩ := labeling_after_suppression e hrange hAdj
      have hno := not_in_triangle_of_two_neighbors hnxy hz
      have get (v : Fin G.order) (hv : v ≠ z) : ∃ a, e a = v := by
        change v ∈ Set.range e
        rw [hrange]
        exact hv
      refine ⟨f.trans e,fun u => ?_,?_⟩
      · change degree G (e (f u)) = degree H u
        rw [← (suppression_degree_eq hxy hnxy hz e hrange hAdj (f u)).1,hf]
      · intro v hv
        by_cases hvz : v = z
        · subst v
          refine ⟨?_,hno,hK.head (Or.inr ⟨(spliceIso G z).trans L.symm⟩)⟩
          have he : G.graph.neighborSet z = {x,y} := by
            ext w
            exact hz w
          rw [degree,he]
          change ({x,y} : Set (Fin G.order)).ncard = 2
          exact Set.ncard_pair hxy
        · obtain ⟨a,rfl⟩ := get v hvz
          have hn : a ∉ Set.range f := by
            rintro ⟨j,rfl⟩
            exact hv ⟨j,rfl⟩
          obtain ⟨ha,hno',hHa⟩ := hbranch a hn
          have hd : degree G (e a) = 2 :=
            (suppression_degree_eq hxy hnxy hz e hrange hAdj a).1.symm.trans ha
          have hnt : ¬ InTriangle G (e a) := by
            intro hT
            apply hno'
            obtain ⟨b,c,hb,hc,hbc⟩ := hT
            have hbz : b ≠ z := fun he => hno ⟨e a,c,he ▸ hb.symm,he ▸ hbc,hc⟩
            have hcz : c ≠ z := fun he => hno ⟨e a,b,he ▸ hc.symm,he ▸ hbc.symm,hb⟩
            obtain ⟨j,hj⟩ := get b hbz
            obtain ⟨k,hk⟩ := get c hcz
            have real_adj (a b : Fin K.order) (h : G.graph.Adj (e a) (e b)) :
                K.graph.Adj a b :=
              (hAdj a b).2 ⟨fun he => h.ne (congrArg e he),Or.inl h⟩
            exact ⟨j,k,real_adj a j (hj.symm ▸ hb),real_adj a k (hk.symm ▸ hc),
              real_adj j k (hj.symm ▸ hk.symm ▸ hbc)⟩
          exact ⟨hd,hnt,reorder_one_suppression hxy hnxy hz L hvz
            (Subtype.ext (hL a)) hno' hHa (two_nonadjacent_neighbors hd hnt)⟩
    · obtain ⟨e⟩ := hi
      have heq (v : Fin G.order) : degree G v = degree K (e v) :=
        le_antisymm (degree_le_of_iso e v)
          (by simpa only [e.symm_apply_apply] using degree_le_of_iso e.symm (e v))
      refine ⟨f.trans e.symm.toEquiv.toEmbedding,fun u => ?_,?_⟩
      · change degree G (e.symm (f u)) = degree H u
        rw [heq,e.apply_symm_apply,hf]
      · intro v hv
        have hn : e v ∉ Set.range f := by
          rintro ⟨u,hu⟩
          exact hv ⟨u,by change e.symm (f u) = v; rw [hu,e.symm_apply_apply]⟩
        obtain ⟨hd,hno,hprev⟩ := hbranch _ hn
        obtain ⟨L⟩ := splice_preserves_iso e v
        exact ⟨(heq v).trans hd,fun h => hno (triangle_of_embedding e.toEmbedding h),
          hprev.head (Or.inr ⟨(spliceIso G v).trans (L.trans (spliceIso K (e v)).symm)⟩)⟩


end Mo380218Degree

theorem OMA.solution : type_of% @OMA.S_mo_380218.main :=
  Mo380218Degree.main_of_reordering Mo380218Degree.subdivision_reorders

