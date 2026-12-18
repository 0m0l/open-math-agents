-- Credit: @MBimrose
import OMAReductions.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1
import Mathlib

/-!
Proof for the step `opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle.R1.H1`

`H1` is the implication: any 4-vertex-connected toroidal graph lying in one of
five explicit families is Hamiltonian.  Families 1 and 2 are proved from
scratch (longest-path and longest-cycle arguments); families 3, 4, 5 have
explicit Hamilton cycles.
-/

open SimpleGraph

namespace IndepCE

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting fewer than `k` vertices leaves the induced graph preconnected. -/
def Survives (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ T : Set V, T.ncard < k → (G.induce Tᶜ).Preconnected

lemma walk_propagate {W : Type*} {H : SimpleGraph W} {P : W → Prop}
    {x y : W} (p : H.Walk x y)
    (step : ∀ u v, H.Adj u v → P u → P v) (hx : P x) : P y := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (step _ _ h hx)

/-- Attachments of an exterior connected component `C` to `S`. -/
def Attachments (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {v | v ∈ S ∧ ∃ x : ↥(Sᶜ : Set V), x ∈ C.supp ∧ G.Adj v x}

lemma card_attachments_or_full {k : ℕ} (hk : Survives G k)
    (S : Set V) (C : (G.induce Sᶜ).ConnectedComponent) :
    k ≤ (Attachments G S C).ncard ∨ S ⊆ Attachments G S C := by
  classical
  by_contra hbad
  rw [not_or, not_le] at hbad
  obtain ⟨hlt, hnotSub⟩ := hbad
  obtain ⟨v, hvS, hvnot⟩ := Set.not_subset.mp hnotSub
  let A := Attachments G S C
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hxnot : x.val ∉ A := by
    rintro ⟨hxS, _⟩
    exact x.property hxS
  let P : ↥(Aᶜ : Set V) → Prop := fun y =>
    ∃ hy : y.val ∈ Sᶜ, (⟨y.val, hy⟩ : ↥(Sᶜ : Set V)) ∈ C.supp
  have hstep : ∀ y z : ↥(Aᶜ : Set V),
      (G.induce Aᶜ).Adj y z → P y → P z := by
    intro y z hyz hyP
    change G.Adj y.val z.val at hyz
    obtain ⟨hyS, hyC⟩ := hyP
    have hzS : z.val ∈ Sᶜ := by
      intro hzS'
      apply z.property
      refine ⟨hzS', ⟨y.val, hyS⟩, hyC, ?_⟩
      exact hyz.symm
    have hzC : (⟨z.val, hzS⟩ : ↥(Sᶜ : Set V)) ∈ C.supp := by
      have hadj : (G.induce Sᶜ).Adj (⟨y.val, hyS⟩ : ↥(Sᶜ : Set V))
          (⟨z.val, hzS⟩ : ↥(Sᶜ : Set V)) := hyz
      exact (C.mem_supp_congr_adj hadj).mp hyC
    exact ⟨hzS, hzC⟩
  have hvnotA : v ∈ Aᶜ := hvnot
  obtain ⟨walk⟩ := hk A hlt ⟨x.val, hxnot⟩ ⟨v, hvnotA⟩
  have hprop := walk_propagate walk hstep ⟨x.property, hx⟩
  obtain ⟨hvS', _⟩ := hprop
  exact hvS' hvS

/-- Two distinct attachments have a simple exterior ear between them. -/
lemma ear_of_attachments {S : Set V} (C : (G.induce Sᶜ).ConnectedComponent)
    {a b : V} (ha : a ∈ Attachments G S C) (hb : b ∈ Attachments G S C) (hab : a ≠ b) :
    ∃ ear : G.Walk a b, ear.IsPath ∧ 1 < ear.length ∧
      ∀ x ∈ ear.support, x ∈ S → x = a ∨ x = b := by
  obtain ⟨aS, x, hx, hax⟩ := ha
  obtain ⟨bS, y, hy, hby⟩ := hb
  have hreach : (G.induce Sᶜ).Reachable x y :=
    ConnectedComponent.exact ((C.mem_supp_iff x).mp hx |>.trans ((C.mem_supp_iff y).mp hy).symm)
  obtain ⟨t, ht⟩ := hreach.exists_isPath
  let f := Embedding.induce (G := G) Sᶜ
  let s : G.Walk x.val y.val := t.map f.toHom
  have hs : s.IsPath :=
    (Walk.isPath_map_iff_of_injective (f := f.toHom) (p := t) f.injective).mpr ht
  have hout : ∀ v : V, v ∈ s.support → v ∉ S := by
    intro v hv
    rw [show s.support = t.support.map f from Walk.support_map _ _] at hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.property
  let ear := (Walk.cons hax s).concat hby.symm
  refine ⟨ear, ?_, ?_, ?_⟩
  · apply (Walk.concat_isPath_iff _).mpr
    refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hs, ?_⟩, ?_⟩
    · intro h
      exact hout a h aS
    · intro h
      rcases List.mem_cons.mp h with h' | h'
      · exact hab.symm h'
      · exact hout b h' bS
  · dsimp only [ear]
    rw [Walk.length_concat, Walk.length_cons]
    omega
  · intro z hz hzS
    dsimp only [ear] at hz
    rw [Walk.support_concat, Walk.support_cons] at hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | hz) | rfl
    · exact Or.inl rfl
    · exact (hout z hz hzS).elim
    · exact Or.inr rfl

lemma start_not_mem_tail {W : Type*} {H : SimpleGraph W} {u v : W}
    {t : H.Walk u v} (ht : t.IsPath) : u ∉ t.support.tail := by
  have h := ht.support_nodup
  rw [← t.cons_tail_support, List.nodup_cons] at h
  exact h.1

lemma cycle_edge_ear_extends {a a' : V} (aa : G.Adj a a') (p : G.Walk a' a)
    (hc : (Walk.cons aa p).IsCycle)
    {ear : G.Walk a a'} (he : ear.IsPath) (hl : 1 < ear.length)
    (hout : ∀ x ∈ ear.support, x ∈ p.support → x = a ∨ x = a') :
    ∃ c : G.Walk a' a', c.IsCycle ∧
      (Walk.cons aa p).length < c.length := by
  have hp := ((Walk.cons_isCycle_iff _ _).mp hc).1
  refine ⟨p.append ear, hp.isCycle_append he ?_ (Or.inr hl), ?_⟩
  · intro x hx hy
    have hx' := List.mem_of_mem_tail hx
    have hy' := List.mem_of_mem_tail hy
    rcases hout x hy' hx' with rfl | rfl
    · exact start_not_mem_tail he hy
    · exact start_not_mem_tail hp hx
  · simp [Walk.length_append]
    omega

lemma cycle_chord_ear_extends {a a' b b' : V}
    (aa : G.Adj a a') (bb : G.Adj b b')
    (p : G.Walk a' b) (q : G.Walk b' a)
    (hc : (Walk.cons aa (p.append (Walk.cons bb q))).IsCycle)
    {ear : G.Walk a b} (he : ear.IsPath) (hl : 1 < ear.length)
    (hout : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support → x = a ∨ x = b)
    (chord : G.Adj a' b') :
    ∃ c : G.Walk b b, c.IsCycle ∧
      (Walk.cons aa (p.append (Walk.cons bb q))).length < c.length := by
  let r := p.reverse.append (Walk.cons chord q)
  have hold : (p.support ++ q.support).Nodup := by
    have h := ((Walk.cons_isCycle_iff _ _).mp hc).1.support_nodup
    simpa [Walk.support_append] using h
  obtain ⟨hp, hq, hd⟩ := List.nodup_append'.mp hold
  have rs : r.support = p.support.reverse ++ q.support := by
    simp [r, Walk.support_append]
  have hr : r.IsPath := by
    rw [Walk.isPath_def, rs, List.nodup_append']
    exact ⟨by simpa using hp, hq, fun x hx hy => hd (by simpa using hx) hy⟩
  refine ⟨r.append ear, hr.isCycle_append he ?_ (Or.inr hl), ?_⟩
  · intro x hx hy
    have hx' := List.mem_of_mem_tail hx
    have hy' := List.mem_of_mem_tail hy
    rw [rs] at hx'
    have both : x ∈ p.support ∨ x ∈ q.support := by simpa using hx'
    rcases hout x hy' both with rfl | rfl
    · exact start_not_mem_tail he hy
    · exact start_not_mem_tail hr hx
  · simp [r, Walk.length_append, Walk.length_cons]
    omega

lemma root_at_first {a b : V} (c : G.Walk a a) (hc : c.IsCycle)
    (ab : G.Adj a b) (hd : (⟨⟨a, b⟩, ab⟩ : G.Dart) ∈ c.darts) :
    ∃ tail : G.Walk b a, c = Walk.cons ab tail := by
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons h t =>
    have H := hc.nodup_dropLast_support
    rw [← Walk.map_fst_darts] at H
    have heq := List.inj_on_of_nodup_map H List.mem_cons_self hd rfl
    have hsnd := congrArg (fun D : G.Dart => D.snd) heq
    subst_vars
    exact ⟨_, rfl⟩

lemma cycle_split_darts [DecidableEq V] {v : V} (w : G.Walk v v) (hc : w.IsCycle)
    (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts) (hne : d.fst ≠ e.fst) :
    ∃ (p : G.Walk d.snd e.fst) (q : G.Walk e.snd d.fst),
      w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd) =
        Walk.cons d.adj (p.append (Walk.cons e.adj q)) := by
  let s := w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd)
  have hmem : ∀ x : G.Dart, x ∈ s.darts ↔ x ∈ w.darts :=
    fun x => (w.rotate_darts _ _).mem_iff
  obtain ⟨t, ht⟩ := root_at_first s (hc.rotate _) d.adj ((hmem d).mpr hd)
  have he' : e ∈ (Walk.cons d.adj t).darts := by
    rw [← ht]; exact (hmem e).mpr he
  rw [Walk.darts_cons, List.mem_cons] at he'
  rcases he' with h | h
  · exact absurd (congrArg (fun D : G.Dart => D.fst) h).symm hne
  obtain ⟨p, q, hpq⟩ := (Walk.isSubwalk_toWalk_adj_iff_mem_darts t).mpr h
  refine ⟨p, q, ?_⟩
  change s = _
  rw [ht, hpq, ← Walk.append_assoc]
  rfl

lemma exists_cons_of_isCycle {v : V} (w : G.Walk v v) (hc : w.IsCycle) :
    ∃ (b : V) (aa : G.Adj v b) (p : G.Walk b v), w = Walk.cons aa p := by
  cases w with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons aa p => exact ⟨_, aa, p, rfl⟩

lemma longest_cycle_attachment_bound {k : ℕ} (hk : Survives G k) {v : V}
    (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent) :
    k ≤ (Attachments G {x | x ∈ w.support} C).ncard := by
  let S : Set V := {x | x ∈ w.support}
  rcases card_attachments_or_full hk S C with h | hfull
  · exact h
  obtain ⟨b, aa, p, rfl⟩ := exists_cons_of_isCycle w hc
  have ha : v ∈ Attachments G S C :=
    hfull (show v ∈ S from (Walk.cons aa p).start_mem_support)
  have hb : b ∈ Attachments G S C :=
    hfull (show b ∈ S from List.mem_cons_of_mem _ p.start_mem_support)
  obtain ⟨ear, he, hl, hout⟩ := ear_of_attachments C ha hb aa.ne
  have hout' : ∀ x ∈ ear.support, x ∈ p.support → x = v ∨ x = b := by
    intro x hx hxp
    exact hout x hx (List.mem_cons_of_mem _ hxp)
  obtain ⟨c, hc', hlt⟩ := cycle_edge_ear_extends aa p hc he hl hout'
  exfalso
  exact (not_lt_of_ge (hmax b c hc')) hlt

lemma successor_not_attachment [DecidableEq V] {v : V}
    (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent)
    (d : G.Dart) (hd : d ∈ w.darts)
    (ha : d.fst ∈ Attachments G {x | x ∈ w.support} C) :
    d.snd ∉ Attachments G {x | x ∈ w.support} C := by
  intro hb
  let S : Set V := {x | x ∈ w.support}
  obtain ⟨ear, he, hl, hout⟩ := ear_of_attachments C ha hb d.adj.ne
  let s := w.rotate d.fst ha.1
  obtain ⟨p, hp⟩ := root_at_first s (hc.rotate _) d.adj ((w.rotate_darts _ _).mem_iff.mpr hd)
  have hc' : (Walk.cons d.adj p).IsCycle := hp ▸ hc.rotate _
  have hout' : ∀ x ∈ ear.support, x ∈ p.support → x = d.fst ∨ x = d.snd := by
    intro x hx hxp
    apply hout x hx
    apply (w.mem_support_rotate_iff d.fst ha.1).mp
    rw [show w.rotate d.fst ha.1 = Walk.cons d.adj p from hp]
    exact List.mem_cons_of_mem _ hxp
  obtain ⟨c, hc2, hlt⟩ := cycle_edge_ear_extends d.adj p hc' he hl hout'
  have hlen : (Walk.cons d.adj p).length = w.length := by
    rw [← hp]
    exact Walk.length_rotate _ _ _
  exact (not_lt_of_ge (hmax _ c hc2)) (hlen ▸ hlt)

lemma successor_pair_nonadjacent [DecidableEq V] {v : V}
    (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent)
    (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts)
    (ha : d.fst ∈ Attachments G {x | x ∈ w.support} C)
    (hb : e.fst ∈ Attachments G {x | x ∈ w.support} C)
    (hne : d.fst ≠ e.fst) : ¬ G.Adj d.snd e.snd := by
  intro chord
  let S : Set V := {x | x ∈ w.support}
  obtain ⟨p, q, hs⟩ := cycle_split_darts w hc d e hd he hne
  obtain ⟨ear, hep, hl, hout⟩ := ear_of_attachments C ha hb hne
  have hc' : (Walk.cons d.adj (p.append (Walk.cons e.adj q))).IsCycle := by
    rw [← hs]
    exact hc.rotate _
  have hout' : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support →
      x = d.fst ∨ x = e.fst := by
    intro x hx hxp
    apply hout x hx
    apply (w.mem_support_rotate_iff d.fst ha.1).mp
    rw [hs]
    simp [Walk.support_append]
    tauto
  obtain ⟨c, hc2, hlt⟩ :=
    cycle_chord_ear_extends d.adj e.adj p q hc' hep hl hout' chord
  have hlen : (Walk.cons d.adj (p.append (Walk.cons e.adj q))).length = w.length := by
    rw [← hs]
    exact Walk.length_rotate _ _ _
  exact (not_lt_of_ge (hmax _ c hc2)) (hlen ▸ hlt)

lemma indepNum_gt_of_external [Fintype V] [DecidableEq V] {k : ℕ} {v : V}
    (hk : Survives G k) (w : G.Walk v v) (hc : w.IsCycle)
    (hmax : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent) :
    k < G.indepNum := by
  classical
  let S : Set V := {x | x ∈ w.support}
  have starting (x : V) (hx : x ∈ w.support) : ∃ d ∈ w.darts, d.fst = x := by
    have h : x ∈ w.support.dropLast := by
      by_cases hv : x = v
      · rw [hv, ← w.support_dropLast hc.not_nil]
        exact w.dropLast.start_mem_support
      · rw [← w.map_fst_darts_append, List.mem_append, List.mem_singleton] at hx
        rw [← w.map_fst_darts]
        exact hx.resolve_right hv
    rw [← w.map_fst_darts, List.mem_map] at h
    exact h
  have dart_exists (a : Attachments G S C) := starting a.val a.property.1
  choose d hd hfst using dart_exists
  let f (x : Attachments G S C) := (d x).snd
  have hinj : Function.Injective f := by
    intro x y hxy
    have H := hc.support_nodup
    rw [← w.map_snd_darts] at H
    have eq := List.inj_on_of_nodup_map H (hd x) (hd y) hxy
    exact Subtype.ext ((hfst x).symm.trans (eq ▸ hfst y))
  let T := Finset.univ.image f
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have inS (z : Attachments G S C) : f z ∈ w.support :=
    w.dart_snd_mem_support_of_mem_darts (hd z)
  have xT : x.val ∉ T := by
    intro hxT
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hxT
    exact x.property (hz ▸ inS z)
  have nonadj (z : Attachments G S C) : ¬ G.Adj x.val (f z) := by
    intro h
    have hA := z.property
    rw [← hfst z] at hA
    exact successor_not_attachment w hc hmax C (d z) (hd z) hA
      ⟨inS z, x, hx, h.symm⟩
  have pairwise (i j : Attachments G S C) (h : f i ≠ f j) : ¬ G.Adj (f i) (f j) := by
    apply successor_pair_nonadjacent w hc hmax C (d i) (d j) (hd i) (hd j)
    · rw [hfst i]; exact i.property
    · rw [hfst j]; exact j.property
    · rw [hfst i, hfst j]
      exact fun e => h (congrArg f (Subtype.ext e))
  have indep : G.IsIndepSet (insert x.val T : Finset V) := by
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu <;>
      rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (huv rfl).elim
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact nonadj j
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact fun h => nonadj i h.symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact pairwise i j huv
  have lower := indep.card_le_indepNum
  rw [Finset.card_insert_of_notMem xT,
      show T.card = Fintype.card (Attachments G S C) from
        (Finset.card_image_of_injective _ hinj).trans Finset.card_univ] at lower
  have count := longest_cycle_attachment_bound hk w hc hmax C
  change k ≤ (Attachments G S C).ncard at count
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at count
  omega

lemma exists_cycle_of_survives [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : 2 < Fintype.card V) (h2 : 2 ≤ k) (hk : Survives G k) :
    ∃ (z : V) (w : G.Walk z z), w.IsCycle := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra hnone
  have noCycle : ∀ (z : V) (w : G.Walk z z), ¬ w.IsCycle := by
    intro z w hw
    exact hnone ⟨z, w, hw⟩
  have pre : G.Preconnected := by
    intro x y
    have hh := hk ∅ (by simp; omega) ⟨x, by simp⟩ ⟨y, by simp⟩
    exact hh.map (Embedding.induce (G := G) _).toHom
  have tree : G.IsTree :=
    ⟨⟨pre⟩, fun _ w => noCycle _ w⟩
  obtain ⟨x, hx⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨y, hxy, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  have third : ∃ z : V, z ≠ x ∧ z ≠ y := by
    obtain ⟨i, j, l, hij, hil, hjl⟩ := Fintype.two_lt_card_iff.mp hcard
    by_contra hno
    have hxy_or : ∀ z : V, z = x ∨ z = y := by
      intro z
      by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hzy : z = y
        · exact Or.inr hzy
        · exact absurd ⟨z, hzx, hzy⟩ hno
    have hi := hxy_or i
    have hj := hxy_or j
    have hl := hxy_or l
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hl with rfl | rfl <;> simp_all
  obtain ⟨z, hzx, hzy⟩ := third
  let T : Set V := {y}
  have xT : x ∈ Tᶜ := hxy.ne
  have zT : z ∈ Tᶜ := hzy
  obtain ⟨t, ht⟩ := (hk T (by simp [T]; omega) ⟨x, xT⟩ ⟨z, zT⟩).nonempty_neighborSet_left
    (fun e => hzx (congrArg Subtype.val e).symm)
  exact t.property (show t.val = y from unique _ ht)

theorem chvatal_erdos_k4 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 2 < Fintype.card V) (hk : Survives G 4) (hi : G.indepNum ≤ 4) :
    G.IsHamiltonian := by
  classical
  obtain ⟨a, c, hc⟩ := exists_cycle_of_survives (G := G) hcard (by omega) hk
  let L : Set ℕ := {n | ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length = n}
  have finite : L.Finite :=
    Set.Finite.subset (Set.finite_le_nat G.edgeFinset.card)
      (fun n ⟨_, _, hw, hn⟩ => hn ▸ hw.isTrail.length_le_card_edgeFinset)
  obtain ⟨_, ⟨⟨v, w, hw, rfl⟩, maximal⟩⟩ :=
    finite.exists_maximal ⟨c.length, a, c, hc, rfl⟩
  have hmax (z : V) (u : G.Walk z z) (hu : u.IsCycle) : u.length ≤ w.length := by
    have hh := maximal (show u.length ∈ L from ⟨z, u, hu, rfl⟩)
    omega
  have all (x : V) : x ∈ w.support := by
    by_contra hx
    let S : Set V := {y | y ∈ w.support}
    let C := (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩
    exact (not_lt_of_ge hi) (indepNum_gt_of_external hk w hw hmax C)
  intro _
  refine ⟨v, w, hw, hw.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro x
  rw [w.support_tail_of_not_nil hw.not_nil]
  rcases (w.mem_support_iff.mp (all x)) with rfl | h
  · exact w.end_mem_tail_support hw.not_nil
  · exact h

end IndepCE

open SimpleGraph OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1
open OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle
open scoped Classical

namespace OMA

private lemma Walk.exists_crossing {V : Type} {G : SimpleGraph V} {S : Set V}
    {x y : V} (q : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a b : V, G.Adj a b ∧ a ∈ S ∧ b ∉ S := by
  induction q with
  | nil => exact (hy hx).elim
  | cons h q' ih =>
      rename_i x z y
      by_cases hz : z ∈ S
      · exact ih hz hy
      · exact ⟨x, z, h, hx, hz⟩


private lemma Walk.mem_support_tail_iff {V : Type} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {x : V} :
    x ∈ p.support.tail ↔ ∃ r : ℕ, 1 ≤ r ∧ r ≤ p.length ∧ p.getVert r = x := by
  cases p with
  | nil => simp [Walk.support_nil]
  | cons h' q =>
      simp only [Walk.support_cons, List.tail_cons]
      constructor
      · intro hx
        obtain ⟨m, hget, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
        refine ⟨m + 1, by omega, ?_, ?_⟩
        · simp only [Walk.length_cons]; omega
        · rw [Walk.getVert_cons_succ]; exact hget
      · rintro ⟨r, hr1, hrle, hget⟩
        refine Walk.mem_support_iff_exists_getVert.mpr ⟨r - 1, ?_, ?_⟩
        · rw [show r = (r - 1) + 1 by omega, Walk.getVert_cons_succ] at hget
          exact hget
        · simp only [Walk.length_cons] at hrle
          omega

lemma H1_ore (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v)
    (hconn : IsKVertexConnected G 4) (htor : IsToroidal G) :
    G.IsHamiltonian := by
  classical
  have _ := htor
  intro hcard1
  -- derive n ≥ 5 and nonempty
  have hn4 : 4 < Fintype.card V := hconn.1
  have hn1 : 1 < Fintype.card V := by omega
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- connectedness from hconn
  have hGconn : G.Connected := by
    have hset : ((↑(∅ : Finset V) : Set V)ᶜ) = Set.univ := by
      ext x; simp
    have h0 : (G.induce (Set.univ : Set V)).Connected := by
      rw [← hset]
      exact hconn.2 ∅ (by simp)
    exact (induceUnivIso G).connected_iff.mp h0
  -- longest path
  obtain ⟨u, v, p, hp_path, hp_max⟩ :=
    Walk.exists_isPath_forall_isPath_length_le_length (N := hnonempty) G
  have hkpos : 0 < p.length := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hn1
    obtain ⟨q, hq⟩ := hGconn.exists_isPath a b
    have hqpos : 0 < q.length := by
      rcases Nat.eq_zero_or_pos q.length with h0 | hpos
      · exact absurd (Walk.eq_of_length_eq_zero h0) hab
      · exact hpos
    exact lt_of_lt_of_le hqpos (hp_max a b q hq)
  have huv_ne : u ≠ v := by
    intro huv
    subst huv
    have hnil : p.Nil := Walk.isPath_iff_nil.mp hp_path
    have : p.length = 0 := hnil.length_eq_zero
    omega
  have hklt : p.length < Fintype.card V := hp_path.length_lt
  have hk2 : 2 ≤ p.length := by
    by_contra hlt2
    have hk1 : p.length = 1 := by omega
    have hcardlt : p.support.toFinset.card < (Finset.univ : Finset V).card := by
      rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support,
        Finset.card_univ]
      omega
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardlt
    have hw' : w ∉ p.support := by simpa using hw
    obtain ⟨q, -⟩ := hGconn.exists_isPath u w
    have huS : u ∈ {x : V | x ∈ p.support} := p.start_mem_support
    have hwS : w ∉ {x : V | x ∈ p.support} := hw'
    obtain ⟨a, b, hab, haS, hbS⟩ := Walk.exists_crossing q huS hwS
    have ha_cases : a = u ∨ a = v := by
      obtain ⟨r, hget, hrle⟩ := Walk.mem_support_iff_exists_getVert.mp haS
      have hrle1 : r ≤ 1 := by omega
      interval_cases r
      · left; rw [← hget, p.getVert_zero]
      · right
        rw [← hget, show 1 = p.length by omega, p.getVert_length]
    rcases ha_cases with rfl | rfl
    · have hpath : (Walk.cons hab.symm p).IsPath :=
        (Walk.cons_isPath_iff hab.symm p).mpr ⟨hp_path, hbS⟩
      have hle := hp_max b v (Walk.cons hab.symm p) hpath
      simp only [Walk.length_cons] at hle
      omega
    · have hpath : (p.concat hab).IsPath := hp_path.concat hbS hab
      have hle := hp_max u b (p.concat hab) hpath
      simp only [Walk.length_concat] at hle
      omega
  let k := p.length
  -- maximal path endpoint neighbor containment
  have hu_mem_support : ∀ x : V, G.Adj u x → x ∈ p.support := by
    intro x hx
    by_contra hxnot
    have hpath : (Walk.cons hx.symm p).IsPath :=
      (Walk.cons_isPath_iff hx.symm p).mpr ⟨hp_path, hxnot⟩
    have hle := hp_max x v (Walk.cons hx.symm p) hpath
    simp only [Walk.length_cons] at hle
    omega
  have hv_mem_support : ∀ x : V, G.Adj v x → x ∈ p.support := by
    intro x hx
    by_contra hxnot
    have hpath : (p.concat hx).IsPath := hp_path.concat hxnot hx
    have hle := hp_max u x (p.concat hx) hpath
    simp only [Walk.length_concat] at hle
    omega
  let S : Finset (Fin p.length) :=
    Finset.univ.filter fun j => G.Adj u (p.getVert (j.val + 1))
  let T : Finset (Fin p.length) :=
    Finset.univ.filter fun j => G.Adj v (p.getVert j.val)
  have hcardS : S.card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (j : Fin p.length) _ => p.getVert (j.val + 1)) ?_ ?_ ?_
    · intro j hj
      have hj' : G.Adj u (p.getVert (j.val + 1)) := by
        simpa [S] using hj
      exact (G.mem_neighborFinset u _).mpr hj'
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.val + 1 ≤ p.length := by have := j₁.isLt; omega
      have h2 : j₂.val + 1 ≤ p.length := by have := j₂.isLt; omega
      have := hp_path.getVert_injOn (show j₁.val + 1 ≤ p.length by omega) (show j₂.val + 1 ≤ p.length by omega) heq
      ext
      omega
    · intro b hb
      have hbadj : G.Adj u b := (G.mem_neighborFinset u b).mp hb
      have hbne : b ≠ u := hbadj.ne.symm
      have hbsupp : b ∈ p.support := hu_mem_support b hbadj
      obtain ⟨n, hget, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hbsupp
      have hn0 : n ≠ 0 := by
        intro hn
        apply hbne
        rw [← hget, hn, p.getVert_zero]
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show n - 1 + 1 = n by omega, hget]
        exact hbadj
      · rw [show n - 1 + 1 = n by omega, hget]
  have hcardT : T.card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (j : Fin p.length) _ => p.getVert j.val) ?_ ?_ ?_
    · intro j hj
      have hj' : G.Adj v (p.getVert j.val) := by
        simpa [T] using hj
      exact (G.mem_neighborFinset v _).mpr hj'
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.val ≤ p.length := by have := j₁.isLt; omega
      have h2 : j₂.val ≤ p.length := by have := j₂.isLt; omega
      have := hp_path.getVert_injOn (show j₁.val ≤ p.length by omega) (show j₂.val ≤ p.length by omega) heq
      ext
      omega
    · intro b hb
      have hbadj : G.Adj v b := (G.mem_neighborFinset v b).mp hb
      have hbne : b ≠ v := hbadj.ne.symm
      have hbsupp : b ∈ p.support := hv_mem_support b hbadj
      obtain ⟨n, hget, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hbsupp
      have hnk : n ≠ p.length := by
        intro hn
        apply hbne
        rw [← hget, hn, p.getVert_length]
      have hnlt : n < p.length := by omega
      refine ⟨⟨n, hnlt⟩, ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hget]
        exact hbadj
      · exact hget
  -- finish once we have a cycle of length p.length + 1 starting at u
  have hfinish : ∀ (c : G.Walk u u), c.IsCycle → c.length = p.length + 1 →
      G.IsHamiltonian := by
    intro c hc hclen hcard1'
    have hcspan : ∀ w : V, w ∈ c.support := by
      intro w
      by_contra hw
      obtain ⟨q, -⟩ := hGconn.exists_isPath u w
      have huS : u ∈ {x : V | x ∈ c.support} := c.start_mem_support
      have hwS : w ∉ {x : V | x ∈ c.support} := hw
      obtain ⟨x, y, hxy, hxS, hyS⟩ := Walk.exists_crossing q huS hwS
      let r : G.Walk x x := c.rotate x hxS
      have hrc : r.IsCycle := (Walk.isCycle_rotate hxS).mpr hc
      have hrlen : r.length = c.length := Walk.length_rotate c x hxS
      have hy_not_r : y ∉ r.support := by
        intro hyr
        exact hyS ((Walk.mem_support_rotate_iff c x hxS).mp hyr)
      have hy_not_drop : y ∉ r.dropLast.support := by
        rw [Walk.support_dropLast hrc.not_nil]
        intro hmem
        exact hy_not_r (List.mem_of_mem_dropLast hmem)
      have hpath_long : (Walk.cons hxy.symm r.dropLast).IsPath :=
        (Walk.cons_isPath_iff hxy.symm r.dropLast).mpr ⟨hrc.isPath_dropLast, hy_not_drop⟩
      have hlen_long : (Walk.cons hxy.symm r.dropLast).length = p.length + 1 := by
        rw [Walk.length_cons, Walk.length_dropLast, hrlen, hclen]
        omega
      have hle := hp_max y r.penultimate (Walk.cons hxy.symm r.dropLast) hpath_long
      omega
    have htail_ham : c.tail.IsHamiltonian := by
      refine hc.isPath_tail.isHamiltonian_of_mem ?_
      intro w
      have hw : w ∈ c.support := hcspan w
      rw [← Walk.cons_support_tail hc.not_nil] at hw
      rcases List.mem_cons.mp hw with rfl | hwtail
      · exact c.tail.end_mem_support
      · exact hwtail
    have hlenV : c.length = Fintype.card V := by
      have h1 := htail_ham.length_eq
      have h2 := c.length_tail_add_one hc.not_nil
      omega
    have hcyc_ham : c.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlenV⟩
    exact ⟨u, c, hcyc_ham⟩
  by_cases huv : G.Adj u v
  · let q : G.Walk v u := Walk.cons huv.symm Walk.nil
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      simp [q, Walk.support_cons, Walk.support_nil, huv.ne.symm]
    have hp_not_nil : ¬ p.Nil := by
      intro hnil
      have := hnil.length_eq_zero
      omega
    have hu_not_tail : u ∉ p.support.tail := by
      have hnd : (u :: p.support.tail).Nodup := by
        rw [Walk.cons_tail_support]
        exact hp_path.support_nodup
      exact (List.nodup_cons.mp hnd).1
    have hdisj : p.support.tail.Disjoint q.support.tail := by
      rw [List.disjoint_left]
      intro x hx hxq
      have hxu : x = u := by simpa [q, Walk.support_cons, Walk.support_nil] using hxq
      subst hxu
      exact hu_not_tail hx
    let c : G.Walk u u := p.append q
    have hc : c.IsCycle :=
      hp_path.isCycle_append hq_path hdisj (Or.inl (by omega))
    have hclen : c.length = p.length + 1 := by
      simp [c, q, Walk.length_append]
    exact hfinish c hc hclen hcard1
  · -- Ore non-adjacent case
    have hSTpos : 0 < (S ∩ T).card := by
      have hunion : (S ∪ T).card ≤ p.length := by
        calc (S ∪ T).card ≤ Fintype.card (Fin p.length) := Finset.card_le_univ _
          _ = p.length := Fintype.card_fin _
      have hsum : S.card + T.card = (S ∪ T).card + (S ∩ T).card := by
        rw [Finset.card_union_add_card_inter]
      have hore := h u v huv_ne huv
      omega
    obtain ⟨j, hjST⟩ := Finset.card_pos.mp hSTpos
    have hjS : G.Adj u (p.getVert (j.val + 1)) := by
      have : j ∈ S := (Finset.mem_inter.mp hjST).1
      simpa [S] using this
    have hjT : G.Adj v (p.getVert j.val) := by
      have : j ∈ T := (Finset.mem_inter.mp hjST).2
      simpa [T] using this
    set i := j.val with hi_def
    have hi_lt : i < p.length := j.isLt
    let p1 : G.Walk u v := (p.take i).concat hjT.symm
    have htake_path : (p.take i).IsPath := hp_path.take i
    have hv_not_take : v ∉ (p.take i).support := by
      rw [Walk.support_take, List.mem_iff_getElem]
      rintro ⟨n, hn, hnv⟩
      have hnlt : n < i + 1 := by
        have := hn
        simp only [List.length_take] at this
        omega
      have hnlt_supp : n < p.support.length := by
        rw [Walk.length_support]; omega
      have hlen_supp : p.length < p.support.length := by
        rw [Walk.length_support]; omega
      rw [List.getElem_take] at hnv
      have hgetv : p.support[p.length] = v := by
        rw [← p.getVert_eq_support_getElem (le_refl p.length), p.getVert_length]
      have heq : n = p.length :=
        (hp_path.support_nodup.getElem_inj_iff (hi := hnlt_supp) (hj := hlen_supp)).mp
          (by rw [hnv, hgetv])
      omega
    have hp1 : p1.IsPath := htake_path.concat hv_not_take hjT.symm
    let D : G.Walk (p.getVert (i + 1)) v := p.drop (i + 1)
    have hD_path : D.IsPath := hp_path.drop (i + 1)
    let p2 : G.Walk v u := D.reverse.concat hjS.symm
    have hu_not_Drev : u ∉ D.reverse.support := by
      intro hmem
      have huD : u ∈ D.support := by
        have h1 := hmem
        rw [Walk.support_reverse] at h1
        simpa using h1
      obtain ⟨m, hget, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp huD
      have hDlen : D.length = p.length - (i + 1) := by
        simp [D, Walk.drop_length]
      have hgetp : p.getVert (i + 1 + m) = u := by
        have hg := hget
        dsimp [D] at hg
        rw [Walk.drop_getVert] at hg
        exact hg
      have hinj := hp_path.getVert_injOn (x₁ := 0) (x₂ := i + 1 + m)
        (by simp) (show i + 1 + m ≤ p.length by omega)
        (by rw [p.getVert_zero]; exact hgetp.symm)
      omega
    have hp2 : p2.IsPath := hD_path.reverse.concat hu_not_Drev hjS.symm
    have hp1_supp : p1.support = (p.take i).support ++ [v] := by
      simp [p1, Walk.support_concat]
    have hp1_tail : p1.support.tail = (p.take i).support.tail ++ [v] := by
      rw [hp1_supp]
      exact List.tail_append_of_ne_nil (Walk.support_ne_nil _)
    have hp2_supp : p2.support = D.reverse.support ++ [u] := by
      simp [p2, Walk.support_concat]
    have hp2_tail : p2.support.tail = D.reverse.support.tail ++ [u] := by
      rw [hp2_supp]
      exact List.tail_append_of_ne_nil (Walk.support_ne_nil _)
    have hp1_tail_mem : ∀ x : V, x ∈ p1.support.tail →
        ∃ r : ℕ, p.getVert r = x ∧ ((1 ≤ r ∧ r ≤ i) ∨ r = p.length) := by
      intro x hx
      rw [hp1_tail, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨r, hr1, hrle, hget⟩ :=
          (Walk.mem_support_tail_iff (p := p.take i) (x := x)).mp hx
        rw [Walk.take_length] at hrle
        have hrle_i : r ≤ i := le_trans hrle (Nat.min_le_left _ _)
        have hgetp : p.getVert r = x := by
          rw [Walk.take_getVert] at hget
          rwa [Nat.min_eq_right hrle_i] at hget
        exact ⟨r, hgetp, Or.inl ⟨hr1, hrle_i⟩⟩
      · exact ⟨p.length, by rw [p.getVert_length], Or.inr rfl⟩
    have hp2_tail_mem : ∀ x : V, x ∈ p2.support.tail →
        ∃ r : ℕ, p.getVert r = x ∧ (r = 0 ∨ (i + 1 ≤ r ∧ r < p.length)) := by
      intro x hx
      rw [hp2_tail, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨m, hm1, hmle, hget⟩ :=
          (Walk.mem_support_tail_iff (p := D.reverse) (x := x)).mp hx
        rw [Walk.getVert_reverse] at hget
        rw [Walk.length_reverse] at hmle
        have hDlen : D.length = p.length - (i + 1) := by
          simp [D, Walk.drop_length]
        let r := i + 1 + (D.length - m)
        have hr_ge : i + 1 ≤ r := by omega
        have hr_lt : r < p.length := by dsimp [r]; omega
        have hgetp : p.getVert r = x := by
          have hDget : D.getVert (D.length - m) =
              p.getVert (i + 1 + (D.length - m)) := by
            dsimp [D]
            rw [Walk.drop_getVert]
          exact hDget.symm.trans hget
        exact ⟨r, hgetp, Or.inr ⟨hr_ge, hr_lt⟩⟩
      · exact ⟨0, by rw [p.getVert_zero], Or.inl rfl⟩
    have hdisj : p1.support.tail.Disjoint p2.support.tail := by
      rw [List.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r1, hget1, hr1cases⟩ := hp1_tail_mem x hx1
      obtain ⟨r2, hget2, hr2cases⟩ := hp2_tail_mem x hx2
      have h1le : r1 ≤ p.length := by
        rcases hr1cases with ⟨_, hle⟩ | rfl <;> omega
      have h2le : r2 ≤ p.length := by
        rcases hr2cases with rfl | ⟨_, hlt⟩ <;> omega
      have hr_eq : r1 = r2 := hp_path.getVert_injOn
        (show r1 ≤ p.length by omega)
        (show r2 ≤ p.length by omega)
        (by rw [hget1, hget2])
      rcases hr1cases with ⟨hr1ge, hr1le⟩ | hr1eq <;>
        rcases hr2cases with hr2eq | ⟨hr2ge, hr2lt⟩ <;> omega
    let c : G.Walk u u := p1.append p2
    have hlen_p1 : p1.length = i + 1 := by
      simp [p1, Walk.take_length, Nat.min_eq_left (le_of_lt hi_lt)]
    have hlen_p2 : p2.length = p.length - i := by
      simp [p2, D, Walk.drop_length, Walk.length_concat]
      omega
    have hc : c.IsCycle := hp1.isCycle_append hp2 hdisj (by omega)
    have hclen : c.length = p.length + 1 := by
      rw [show c = p1.append p2 by rfl, Walk.length_append, hlen_p1, hlen_p2]
      omega
    exact hfinish c hc hclen hcard1

/-! ### Family 2: independence number at most 4 (longest-cycle argument). -/
private lemma survives_of_hconn (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : IsKVertexConnected G 4) :
    IndepCE.Survives G 4 := by
  intro T hT
  classical
  let X : Finset V := T.toFinset
  have hX : X.card < 4 := by
    have hcard : X.card = T.ncard := by
      simpa [X] using (Set.ncard_eq_toFinset_card' T).symm
    omega
  have hc := (hconn.2 X hX).preconnected
  have hset : ((X : Set V)ᶜ) = Tᶜ := by
    dsimp [X]
    rw [Set.coe_toFinset]
  rwa [hset] at hc

private lemma indepNum_le_four (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hfree : G.IndepSetFree 5) : G.indepNum ≤ 4 := by
  classical
  by_contra h
  have hge : 5 ≤ G.indepNum := by omega
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hscard : 5 ≤ s.card := by rw [hs.card_eq]; exact hge
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (s := s) (n := 5) hscard
  have hset : G.IsIndepSet (s : Set V) := hs.isIndepSet
  have hpair := (SimpleGraph.isIndepSet_iff G).mp hset
  have hsub : (t : Set V) ⊆ (s : Set V) := Finset.coe_subset.mpr hts
  have htind : G.IsIndepSet (t : Set V) :=
    (SimpleGraph.isIndepSet_iff G).mpr (hpair.mono hsub)
  exact hfree t ⟨htind, htcard⟩

lemma H1_indep (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hfree : G.IndepSetFree 5)
    (hconn : IsKVertexConnected G 4) (htor : IsToroidal G) :
    G.IsHamiltonian := by
  classical
  have hV : 2 < Fintype.card V := by
    have := hconn.1
    omega
  exact IndepCE.chvatal_erdos_k4 G hV
    (survives_of_hconn V G hconn) (indepNum_le_four V G hfree)

namespace H1Cart

/-- Coordinate-level adjacency for the `ZMod a × ZMod b` toroidal grid. -/
def CoordAdj (a b : ℕ) (p q : ZMod a × ZMod b) : Prop :=
  (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
  (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1))

/-- First row: `(x, 0)` for `x = 0, ..., a-1`. -/
def row0 (a b : ℕ) : List (ZMod a × ZMod b) :=
  (List.range a).map (fun x : ℕ => ((x : ZMod a), ((0 : ℕ) : ZMod b)))

/-- The `x`-coordinate used for column-segment `k`, namely `a - 1 - k`. -/
def colX (a k : ℕ) : ZMod a :=
  ((a - 1 - k : ℕ) : ZMod a)

/-- Column segment `k`, visiting `b - 1` vertices in alternating directions. -/
def colSeg (a b k : ℕ) : List (ZMod a × ZMod b) :=
  (List.range (b - 1)).map (fun j : ℕ =>
    (colX a k, ((if k % 2 = 0 then j + 1 else b - 1 - j : ℕ) : ZMod b)))

/-- All column segments, for `k = 0, ..., a-1`. -/
def colSegs (a b : ℕ) : List (List (ZMod a × ZMod b)) :=
  (List.range a).map (colSeg a b)

/-- The open snake list (all `a * b` vertices). -/
def coordsBody (a b : ℕ) : List (ZMod a × ZMod b) :=
  row0 a b ++ (colSegs a b).flatten

/-- The closed snake list, returning to `(0, 0)`. -/
def coordsClosed (a b : ℕ) : List (ZMod a × ZMod b) :=
  coordsBody a b ++ [(((0 : ℕ) : ZMod a), ((0 : ℕ) : ZMod b))]

lemma length_row0 (a b : ℕ) : (row0 a b).length = a := by
  simp [row0]

lemma length_colSeg (a b k : ℕ) : (colSeg a b k).length = b - 1 := by
  simp [colSeg]

lemma length_colSegs (a b : ℕ) : (colSegs a b).length = a := by
  simp [colSegs]

lemma length_colSegs_flatten (a b : ℕ) :
    (colSegs a b).flatten.length = a * (b - 1) := by
  rw [List.length_flatten]
  have hfun : List.length ∘ colSeg a b = fun _ : ℕ => b - 1 := by
    funext k
    simp [length_colSeg]
  rw [colSegs, List.map_map, hfun, List.map_const', List.length_range,
    List.sum_replicate]
  simp

lemma length_coordsBody (a b : ℕ) (hb : 1 ≤ b) :
    (coordsBody a b).length = a * b := by
  rw [coordsBody, List.length_append, length_row0, length_colSegs_flatten]
  calc
    a + a * (b - 1) = a * 1 + a * (b - 1) := by rw [Nat.mul_one]
    _ = a * (1 + (b - 1)) := (Nat.mul_add a 1 (b - 1)).symm
    _ = a * b := by rw [show 1 + (b - 1) = b by omega]

lemma length_coordsClosed (a b : ℕ) (hb : 1 ≤ b) :
    (coordsClosed a b).length = a * b + 1 := by
  simp [coordsClosed, length_coordsBody a b hb]

lemma row0_head? (a b : ℕ) (ha : 0 < a) :
    (row0 a b).head? = some (((0 : ℕ) : ZMod a), ((0 : ℕ) : ZMod b)) := by
  rw [row0, List.head?_map, List.head?_range]
  have ha' : a ≠ 0 := by omega
  simp [ha']

lemma row0_getLast? (a b : ℕ) (ha : 0 < a) :
    (row0 a b).getLast? = some (((a - 1 : ℕ) : ZMod a), ((0 : ℕ) : ZMod b)) := by
  rw [row0, List.getLast?_map, List.getLast?_range]
  have ha' : a ≠ 0 := by omega
  simp [ha']

lemma colSeg_head? (a b k : ℕ) (hb : 0 < b - 1) :
    (colSeg a b k).head? =
      some (colX a k, ((if k % 2 = 0 then 1 else b - 1 : ℕ) : ZMod b)) := by
  rw [colSeg, List.head?_map, List.head?_range]
  have hbne : b - 1 ≠ 0 := by omega
  simp [hbne, colX]

lemma colSeg_getLast? (a b k : ℕ) (hb : 0 < b - 1) :
    (colSeg a b k).getLast? =
      some (colX a k, ((if k % 2 = 0 then b - 1 else 1 : ℕ) : ZMod b)) := by
  rw [colSeg, List.getLast?_map, List.getLast?_range]
  have hbne : b - 1 ≠ 0 := by omega
  have h1 : b - 1 - 1 + 1 = b - 1 := by omega
  have h2 : b - 1 - (b - 1 - 1) = 1 := by omega
  simp only [hbne, if_false, Option.map_some]
  by_cases hk : k % 2 = 0
  · simp [hk, h1]
  · simp [hk, h2]

lemma row0_isChain (a b : ℕ) : List.IsChain (CoordAdj a b) (row0 a b) := by
  rw [row0, List.isChain_map, List.isChain_range]
  intro m hm
  right
  constructor
  · simp
  · left
    push_cast
    ring

lemma colSeg_isChain (a b k : ℕ) :
    List.IsChain (CoordAdj a b) (colSeg a b k) := by
  rw [colSeg, List.isChain_map, List.isChain_range]
  intro j hj
  have hjb : j + 1 < b - 1 := by omega
  by_cases hk : k % 2 = 0
  · left
    constructor
    · rfl
    · left
      simp only [hk, ↓reduceIte]
      push_cast
      ring
  · left
    constructor
    · rfl
    · right
      have harith : b - 1 - j = (b - 1 - (j + 1)) + 1 := by omega
      simp only [hk, ↓reduceIte]
      rw [harith]
      push_cast
      ring

def SegRel (a b : ℕ) (l₁ l₂ : List (ZMod a × ZMod b)) : Prop :=
  ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, CoordAdj a b x y

lemma colSegs_isChain (a b : ℕ) (hb : 0 < b - 1) :
    List.IsChain (SegRel a b) (colSegs a b) := by
  rw [colSegs, List.isChain_map, List.isChain_range]
  intro k hk x hx y hy
  rw [colSeg_getLast? a b k hb] at hx
  rw [colSeg_head? a b (k + 1) hb] at hy
  simp only [Option.mem_some_iff] at hx hy
  rw [← hx, ← hy]
  have hxstep : colX a k = colX a (k + 1) + 1 := by
    have harith : a - 1 - k = (a - 1 - (k + 1)) + 1 := by omega
    simp only [colX]
    rw [harith]
    push_cast
    ring
  right
  constructor
  · by_cases hk2 : k % 2 = 0
    · have hnext : (k + 1) % 2 ≠ 0 := by omega
      simp [hk2, hnext]
    · have hnext : (k + 1) % 2 = 0 := by omega
      simp [hk2, hnext]
  · right
    exact hxstep

lemma colSegs_flatten_isChain (a b : ℕ) (hb : 2 ≤ b) :
    List.IsChain (CoordAdj a b) (colSegs a b).flatten := by
  have hb' : 0 < b - 1 := by omega
  refine (List.isChain_flatten ?_).mpr ⟨?_, ?_⟩
  · intro hnil
    rw [colSegs, List.mem_map] at hnil
    rcases hnil with ⟨k, hk, hkseg⟩
    have hlen := length_colSeg a b k
    rw [hkseg] at hlen
    simp at hlen
    omega
  · intro l hl
    rw [colSegs, List.mem_map] at hl
    rcases hl with ⟨k, hk, rfl⟩
    exact colSeg_isChain a b k
  · exact colSegs_isChain a b hb'

lemma colSegs_flatten_head? (a b : ℕ) (ha : 0 < a) (hb : 0 < b - 1) :
    (colSegs a b).flatten.head? =
      some (colX a 0, ((1 : ℕ) : ZMod b)) := by
  have haeq : a = (a - 1) + 1 := by omega
  have hrange : List.range a = 0 :: (List.range (a - 1)).map (fun k => k + 1) := by
    rw [haeq, List.range_succ_eq_map]
    simp
  have hsplit : colSegs a b =
      colSeg a b 0 :: (List.range (a - 1)).map (fun k => colSeg a b (k + 1)) := by
    rw [colSegs, hrange, List.map_cons, List.map_map]
    rfl
  have hflat : (colSegs a b).flatten =
      colSeg a b 0 ++ ((List.range (a - 1)).map (fun k => colSeg a b (k + 1))).flatten := by
    rw [hsplit, List.flatten_cons]
  have hseg0_ne : colSeg a b 0 ≠ [] := by
    intro h
    have hlen := length_colSeg a b 0
    rw [h] at hlen
    simp at hlen
    omega
  rw [hflat, List.head?_append_of_ne_nil _ hseg0_ne, colSeg_head? a b 0 hb]
  simp

lemma colSegs_flatten_getLast? (a b : ℕ) (ha : 0 < a) (hb : 0 < b - 1) :
    (colSegs a b).flatten.getLast? =
      some (colX a (a - 1),
        ((if (a - 1) % 2 = 0 then b - 1 else 1 : ℕ) : ZMod b)) := by
  have haeq : a = (a - 1) + 1 := by omega
  have hrange : List.range a = List.range (a - 1) ++ [a - 1] := by
    conv_lhs => rw [haeq]
    exact List.range_succ
  have hsplit : colSegs a b =
      (List.range (a - 1)).map (colSeg a b) ++ [colSeg a b (a - 1)] := by
    rw [colSegs, hrange, List.map_append]
    simp
  have hflat : (colSegs a b).flatten =
      ((List.range (a - 1)).map (colSeg a b)).flatten ++ colSeg a b (a - 1) := by
    rw [hsplit, List.flatten_append]
    simp
  have hseg_ne : colSeg a b (a - 1) ≠ [] := by
    intro h
    have hlen := length_colSeg a b (a - 1)
    rw [h] at hlen
    simp at hlen
    omega
  rw [hflat, List.getLast?_append_of_ne_nil _ hseg_ne,
    colSeg_getLast? a b (a - 1) hb]

lemma coordsBody_isChain (a b : ℕ) (ha : 0 < a) (hb : 2 ≤ b) :
    List.IsChain (CoordAdj a b) (coordsBody a b) := by
  have hb' : 0 < b - 1 := by omega
  rw [coordsBody, List.isChain_append]
  refine ⟨row0_isChain a b, colSegs_flatten_isChain a b hb, ?_⟩
  intro x hx y hy
  rw [row0_getLast? a b ha] at hx
  rw [colSegs_flatten_head? a b ha hb'] at hy
  simp only [Option.mem_some_iff] at hx hy
  rw [← hx, ← hy]
  left
  constructor
  · simp [colX]
  · left
    simp

lemma coordsClosed_isChain (a b : ℕ) (ha : 0 < a) (hb : 2 ≤ b) :
    List.IsChain (CoordAdj a b) (coordsClosed a b) := by
  have hb' : 0 < b - 1 := by omega
  have hflat_ne : (colSegs a b).flatten ≠ [] := by
    intro h
    have hlen := length_colSegs_flatten a b
    rw [h] at hlen
    simp at hlen
    have hpos : 0 < a * (b - 1) := Nat.mul_pos ha (by omega)
    omega
  rw [coordsClosed, List.isChain_append]
  refine ⟨coordsBody_isChain a b ha hb, ?_, ?_⟩
  · simp
  · intro x hx y hy
    rw [coordsBody, List.getLast?_append_of_ne_nil _ hflat_ne] at hx
    rw [colSegs_flatten_getLast? a b ha hb'] at hx
    simp only [List.head?_singleton, Option.mem_some_iff] at hx hy
    rw [← hx, ← hy]
    left
    constructor
    · simp [colX]
    · by_cases hk : (a - 1) % 2 = 0
      · left
        rw [if_pos hk]
        have hcast : (((b - 1 : ℕ) : ZMod b) + 1) = ((0 : ℕ) : ZMod b) := by
          calc
            ((b - 1 : ℕ) : ZMod b) + 1
                = ((b - 1 : ℕ) : ZMod b) + ((1 : ℕ) : ZMod b) := by rw [Nat.cast_one]
            _ = ((((b - 1) + 1 : ℕ)) : ZMod b) := by rw [← Nat.cast_add]
            _ = ((b : ℕ) : ZMod b) := by rw [show b - 1 + 1 = b by omega]
            _ = ((0 : ℕ) : ZMod b) := by rw [ZMod.natCast_self]; simp
        rw [hcast]
      · right
        simp [hk]

lemma nodup_tail {α : Type*} {l : List α} (h : l.Nodup) : l.tail.Nodup := by
  cases l with
  | nil => simp
  | cons x xs => exact (List.nodup_cons.mp h).2

lemma row0_nodup (a b : ℕ) : (row0 a b).Nodup := by
  rw [row0, List.nodup_map_iff_inj_on List.nodup_range]
  intro x hx y hy hxy
  simp only [List.mem_range] at hx hy
  have hxval : (((x : ℕ) : ZMod a)).val = x := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have hyval : (((y : ℕ) : ZMod a)).val = y := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]
  have hv := congrArg ZMod.val (congrArg Prod.fst hxy)
  rw [hxval, hyval] at hv
  exact hv

lemma colSeg_y_val (a b k j : ℕ) (hj : j < b - 1) :
    (((if k % 2 = 0 then j + 1 else b - 1 - j : ℕ) : ZMod b)).val =
      (if k % 2 = 0 then j + 1 else b - 1 - j : ℕ) := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  split_ifs <;> omega

lemma colSeg_nodup (a b k : ℕ) : (colSeg a b k).Nodup := by
  rw [colSeg, List.nodup_map_iff_inj_on List.nodup_range]
  intro j hj j' hj' hjj
  simp only [List.mem_range] at hj hj'
  have hv := congrArg ZMod.val (congrArg Prod.snd hjj)
  rw [colSeg_y_val a b k j hj, colSeg_y_val a b k j' hj'] at hv
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at hv
    omega
  · simp only [hk, ↓reduceIte] at hv
    omega

lemma colSegs_pairwise_disjoint (a b : ℕ) :
    List.Pairwise List.Disjoint (colSegs a b) := by
  rw [colSegs, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hri : (List.range a)[i] = i := List.getElem_range hi
  have hrj : (List.range a)[j] = j := List.getElem_range hj
  rw [hri, hrj]
  rw [List.length_range] at hi hj
  rw [List.disjoint_left]
  intro p hp hq
  rw [colSeg, List.mem_map] at hp hq
  rcases hp with ⟨u, hu, hpu⟩
  rcases hq with ⟨v, hv, hqv⟩
  have hxi : colX a i = p.1 := congrArg Prod.fst hpu
  have hxj : colX a j = p.1 := congrArg Prod.fst hqv
  have heq : colX a i = colX a j := hxi.trans hxj.symm
  have hival : (colX a i).val = a - 1 - i := by
    rw [colX, ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  have hjval : (colX a j).val = a - 1 - j := by
    rw [colX, ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  have hv := congrArg ZMod.val heq
  rw [hival, hjval] at hv
  omega

lemma colSegs_flatten_nodup (a b : ℕ) : (colSegs a b).flatten.Nodup := by
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    rw [colSegs, List.mem_map] at hl
    rcases hl with ⟨k, hk, rfl⟩
    exact colSeg_nodup a b k
  · exact colSegs_pairwise_disjoint a b

lemma colSeg_mem_snd_ne_zero (a b k j : ℕ) (hj : j ∈ List.range (b - 1)) :
    (((if k % 2 = 0 then j + 1 else b - 1 - j : ℕ) : ZMod b)) ≠
      ((0 : ℕ) : ZMod b) := by
  rw [List.mem_range] at hj
  intro hzero
  have hv := congrArg ZMod.val hzero
  rw [colSeg_y_val a b k j hj] at hv
  have h0val : (((0 : ℕ) : ZMod b)).val = 0 := by simp
  rw [h0val] at hv
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at hv
    omega
  · simp only [hk, ↓reduceIte] at hv
    omega

lemma coordsBody_nodup (a b : ℕ) (hb : 2 ≤ b) : (coordsBody a b).Nodup := by
  rw [coordsBody, List.nodup_append]
  refine ⟨row0_nodup a b, colSegs_flatten_nodup a b, ?_⟩
  intro p hp q hq
  rw [row0, List.mem_map] at hp
  rcases hp with ⟨x, hx, hpx⟩
  have hp2 : p.2 = ((0 : ℕ) : ZMod b) := (congrArg Prod.snd hpx).symm
  rw [List.mem_flatten] at hq
  rcases hq with ⟨seg, hseg, hqseg⟩
  rw [colSegs, List.mem_map] at hseg
  rcases hseg with ⟨k, hk, rfl⟩
  rw [colSeg, List.mem_map] at hqseg
  rcases hqseg with ⟨j, hj, hjq⟩
  have hq2 : q.2 = ((if k % 2 = 0 then j + 1 else b - 1 - j : ℕ) : ZMod b) :=
    (congrArg Prod.snd hjq).symm
  intro hpq
  apply colSeg_mem_snd_ne_zero a b k j hj
  rw [← hq2, ← hp2, hpq]

lemma coordsBody_head? (a b : ℕ) (ha : 0 < a) :
    (coordsBody a b).head? = some (((0 : ℕ) : ZMod a), ((0 : ℕ) : ZMod b)) := by
  have hrow_ne : row0 a b ≠ [] := by
    intro h
    have hlen := length_row0 a b
    rw [h] at hlen
    simp at hlen
    omega
  rw [coordsBody, List.head?_append_of_ne_nil _ hrow_ne, row0_head? a b ha]

lemma zero_not_mem_coordsBody_tail (a b : ℕ) (ha : 0 < a) (hb : 2 ≤ b) :
    (((0 : ℕ) : ZMod a), ((0 : ℕ) : ZMod b)) ∉ (coordsBody a b).tail := by
  have hnodup := coordsBody_nodup a b hb
  have hhead := coordsBody_head? a b ha
  cases hbody : coordsBody a b with
  | nil =>
      rw [hbody] at hhead
      simp at hhead
  | cons p ps =>
      rw [hbody] at hhead hnodup
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [List.tail_cons, ← hhead]
      exact (List.nodup_cons.mp hnodup).1

lemma coordsClosed_tail_nodup (a b : ℕ) (ha : 0 < a) (hb : 2 ≤ b) :
    (coordsClosed a b).tail.Nodup := by
  have hbody_ne : coordsBody a b ≠ [] := by
    intro h
    have hlen := length_coordsBody a b (by omega)
    rw [h] at hlen
    simp at hlen
    have hpos : 0 < a * b := Nat.mul_pos ha (by omega)
    omega
  rw [coordsClosed, List.tail_append_of_ne_nil hbody_ne, List.nodup_append]
  refine ⟨nodup_tail (coordsBody_nodup a b hb), ?_, ?_⟩
  · simp
  · intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    intro hxy
    rw [hxy] at hx
    exact zero_not_mem_coordsBody_tail a b ha hb hx

end H1Cart

open H1Cart

/-- Family 3: 4-regular toroidal grid `C_a □ C_b` (`a,b ≥ 3`). -/
lemma H1_cart (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
      ∀ u v, G.Adj u v ↔
        ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
        ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)))
    (hconn : IsKVertexConnected G 4) (htor : IsToroidal G) :
    G.IsHamiltonian := by
  rcases h with ⟨a, b, ha3, hb3, e, hadj⟩
  have ha : 0 < a := by omega
  have hb : 2 ≤ b := by omega
  have h9 : 9 ≤ a * b := by
    have hmul : 3 * 3 ≤ a * b := Nat.mul_le_mul ha3 hb3
    simpa using hmul
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  have hcardV : Fintype.card V = a * b := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, ZMod.card]
  let pt : ZMod a × ZMod b := (((0 : ℕ) : ZMod a), ((0 : ℕ) : ZMod b))
  let start : V := e.symm pt
  let lV : List V := (coordsClosed a b).map (fun p => e.symm p)
  have hcoordsClosed_def : coordsClosed a b = coordsBody a b ++ [pt] := rfl
  have hbody_ne : coordsBody a b ≠ [] := by
    intro hnil
    have hlen := length_coordsBody a b (by omega)
    rw [hnil] at hlen
    simp at hlen
    omega
  have hchainV : List.IsChain G.Adj lV := by
    refine List.isChain_map_of_isChain (R := CoordAdj a b) (S := G.Adj)
      (f := fun p : ZMod a × ZMod b => e.symm p) ?_ (coordsClosed_isChain a b ha hb)
    intro p q hpq
    rw [hadj (e.symm p) (e.symm q)]
    simpa [CoordAdj] using hpq
  have hcoords_head? : (coordsClosed a b).head? = some pt := by
    rw [hcoordsClosed_def, List.head?_append_of_ne_nil _ hbody_ne,
      coordsBody_head? a b ha]
  have hcoords_last? : (coordsClosed a b).getLast? = some pt := by
    rw [hcoordsClosed_def, List.getLast?_concat]
  have hlV_len : lV.length = a * b + 1 := by
    dsimp [lV]
    rw [List.length_map, length_coordsClosed a b (by omega)]
  have hlV_ne : lV ≠ [] := by
    intro hnil
    rw [hnil] at hlV_len
    simp at hlV_len
  have hlV_head? : lV.head? = some start := by
    dsimp [lV]
    rw [List.head?_map, hcoords_head?]
    simp [start]
  have hlV_last? : lV.getLast? = some start := by
    dsimp [lV]
    rw [List.getLast?_map, hcoords_last?]
    simp [start]
  have hlV_head : lV.head hlV_ne = start := by
    have h := List.head?_eq_some_head hlV_ne
    rw [hlV_head?] at h
    exact (Option.some.inj h).symm
  have hlV_last : lV.getLast hlV_ne = start := by
    have h := List.getLast?_eq_some_getLast hlV_ne
    rw [hlV_last?] at h
    exact (Option.some.inj h).symm
  let p0 : G.Walk (lV.head hlV_ne) (lV.getLast hlV_ne) :=
    Walk.ofSupport lV hlV_ne hchainV
  let p : G.Walk start start := p0.copy hlV_head hlV_last
  have hp_support : p.support = lV := by
    dsimp [p, p0]
    rw [Walk.support_copy, Walk.support_ofSupport]
  have hp_len : p.length = a * b := by
    dsimp [p, p0]
    rw [Walk.length_copy, Walk.length_ofSupport, hlV_len]
    omega
  have hlV_tail_nodup : lV.tail.Nodup := by
    dsimp [lV]
    rw [← List.map_tail]
    exact List.Nodup.map (Equiv.injective e.symm)
      (coordsClosed_tail_nodup a b ha hb)
  have hp_not_nil : ¬ p.Nil := by
    rw [← Walk.length_eq_zero_iff, hp_len]
    omega
  have hp_tail_path : p.tail.IsPath := by
    rw [Walk.isPath_def, Walk.support_tail_of_not_nil p hp_not_nil, hp_support]
    exact hlV_tail_nodup
  have hp_cycle : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨hp_tail_path, by rw [hp_len]; omega⟩
  have hp_ham_cycle : p.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    exact ⟨hp_cycle, by rw [hp_len, hcardV]⟩
  intro _
  exact ⟨start, p, hp_ham_cycle⟩

/-! ### Family 4: triangular toroidal grid T_{a,b}. -/
private noncomputable def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := ((i.val : ℕ) : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := by
    apply Fin.ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv x := by
    simp

private noncomputable def triPsi (a b : ℕ) [NeZero a] [NeZero b] :
    Fin (a * b) ≃ ZMod a × ZMod b :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (finZModEquiv a) (finZModEquiv b))

private lemma triPsi_finProdFinEquiv (a b : ℕ) [NeZero a] [NeZero b]
    (i : Fin a) (j : Fin b) :
    triPsi a b (finProdFinEquiv (i, j)) =
      (((i.val : ℕ) : ZMod a), ((j.val : ℕ) : ZMod b)) := by
  simp [triPsi, finZModEquiv]

private lemma finProdFinEquiv_add_one_of_lt (a b : ℕ) [NeZero a] [NeZero b]
    (i : Fin a) (j : Fin b) (h : j.val + 1 < b) :
    finProdFinEquiv (i, j) + 1 = finProdFinEquiv (i, ⟨j.val + 1, h⟩) := by
  apply Fin.ext
  simp [Fin.val_add, finProdFinEquiv]
  have hi := i.isLt
  have hj := j.isLt
  have hbpos : 0 < b := Nat.pos_of_neZero b
  have hlt : j.val + b * i.val + 1 < a * b := by
    calc j.val + b * i.val + 1 = (j.val + 1) + b * i.val := by omega
      _ < b + b * i.val := by omega
      _ = b * (i.val + 1) := by ring
      _ ≤ b * a := by
        apply Nat.mul_le_mul_left
        omega
      _ = a * b := by ring
  rw [Nat.mod_eq_of_lt hlt]
  omega

private lemma finProdFinEquiv_add_one_of_eq_lt (a b : ℕ) [NeZero a] [NeZero b]
    (i : Fin a) (j : Fin b) (h : j.val + 1 = b) (hi : i.val + 1 < a) :
    finProdFinEquiv (i, j) + 1 =
      finProdFinEquiv (i + 1, (⟨0, Nat.pos_of_neZero b⟩ : Fin b)) := by
  apply Fin.ext
  simp [Fin.val_add, finProdFinEquiv]
  rw [Nat.mod_eq_of_lt hi]
  have hsum : j.val + b * i.val + 1 = b * (i.val + 1) := by
    calc j.val + b * i.val + 1 = (j.val + 1) + b * i.val := by omega
      _ = b + b * i.val := by rw [h]
      _ = b * (i.val + 1) := by ring
  rw [hsum]
  rw [Nat.mod_eq_of_lt (by
    rw [mul_comm a b]
    exact Nat.mul_lt_mul_of_pos_left hi (Nat.pos_of_neZero b))]

private lemma finProdFinEquiv_add_one_of_eq_last (a b : ℕ) [NeZero a] [NeZero b]
    (i : Fin a) (j : Fin b) (h : j.val + 1 = b) (hi : i.val + 1 = a) :
    finProdFinEquiv (i, j) + 1 =
      finProdFinEquiv ((0 : Fin a), (⟨0, Nat.pos_of_neZero b⟩ : Fin b)) := by
  apply Fin.ext
  simp [Fin.val_add, finProdFinEquiv]
  have hsum : j.val + b * i.val + 1 = a * b := by
    calc j.val + b * i.val + 1 = (j.val + 1) + b * i.val := by omega
      _ = b + b * i.val := by rw [h]
      _ = b * (i.val + 1) := by ring
      _ = b * a := by rw [hi]
      _ = a * b := by ring
  rw [hsum, Nat.mod_self]

private lemma triPsi_succ_adj (a b : ℕ) [NeZero a] [NeZero b]
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : V ≃ ZMod a × ZMod b)
    (hadj : ∀ u v, G.Adj u v ↔
        ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
        ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)) ∨
        ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2 + 1) ∨
        ((e u).1 = (e v).1 + 1 ∧ (e u).2 = (e v).2 + 1))
    (i : Fin a) (j : Fin b) :
    G.Adj (e.symm (triPsi a b (finProdFinEquiv (i, j))))
          (e.symm (triPsi a b (finProdFinEquiv (i, j) + 1))) := by
  rw [triPsi_finProdFinEquiv]
  by_cases hj : j.val + 1 < b
  · rw [finProdFinEquiv_add_one_of_lt a b i j hj]
    rw [triPsi_finProdFinEquiv]
    rw [hadj]
    simp only [Equiv.apply_symm_apply]
    left
    constructor
    · trivial
    · left
      push_cast
      ring
  · have hj' : j.val + 1 = b := by have := j.isLt; omega
    by_cases hi : i.val + 1 < a
    · rw [finProdFinEquiv_add_one_of_eq_lt a b i j hj' hi]
      rw [triPsi_finProdFinEquiv]
      rw [hadj]
      simp only [Equiv.apply_symm_apply]
      right; right; left
      constructor
      · have hv : (i + 1).val = i.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt hi]
        rw [hv]
        push_cast
        ring
      · push_cast
        have hcast : ((j.val + 1 : ℕ) : ZMod b) = 0 := by
          rw [hj']
          exact ZMod.natCast_self b
        rw [← hcast]
        push_cast
        ring
    · have hi' : i.val + 1 = a := by have := i.isLt; omega
      rw [finProdFinEquiv_add_one_of_eq_last a b i j hj' hi']
      rw [triPsi_finProdFinEquiv]
      rw [hadj]
      simp only [Equiv.apply_symm_apply]
      right; right; left
      constructor
      · have h1 : (((i.val : ℕ) : ZMod a) + 1) = 0 := by
          have : ((i.val + 1 : ℕ) : ZMod a) = 0 := by rw [hi']; exact ZMod.natCast_self a
          push_cast at this
          exact this
        simpa using h1.symm
      · have h1 : (((j.val : ℕ) : ZMod b) + 1) = 0 := by
          have : ((j.val + 1 : ℕ) : ZMod b) = 0 := by rw [hj']; exact ZMod.natCast_self b
          push_cast at this
          exact this
        simpa using h1.symm

private lemma cycleGraph_isHamiltonian (n : ℕ) (h : 3 ≤ n) :
    (cycleGraph n).IsHamiltonian := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h
  subst hm
  intro _
  refine ⟨0, cycleGraph.cycle m, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨cycleGraph.isCycle_cycle, by simp [cycleGraph.length_cycle]⟩

lemma H1_tri (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
      ∀ u v, G.Adj u v ↔
        ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
        ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)) ∨
        ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2 + 1) ∨
        ((e u).1 = (e v).1 + 1 ∧ (e u).2 = (e v).2 + 1))
    (hconn : IsKVertexConnected G 4) (htor : IsToroidal G) :
    G.IsHamiltonian := by
  obtain ⟨a, b, ha, hb, e, hadj⟩ := h
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have h3ab : 3 ≤ a * b := by
    calc 3 ≤ 9 := by norm_num
      _ = 3 * 3 := by norm_num
      _ ≤ a * b := Nat.mul_le_mul ha hb
  have hv1 : (1 : Fin (a * b)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < a * b)]
  let φ : Fin (a * b) → V := fun x => e.symm (triPsi a b x)
  have hφ : Function.Bijective φ := e.symm.bijective.comp (triPsi a b).bijective
  have hsucc : ∀ x : Fin (a * b), G.Adj (φ x) (φ (x + 1)) := by
    intro x
    let i : Fin a := (finProdFinEquiv.symm x).1
    let j : Fin b := (finProdFinEquiv.symm x).2
    have hx : finProdFinEquiv (i, j) = x := by
      dsimp [i, j]
      exact finProdFinEquiv.apply_symm_apply x
    have h := triPsi_succ_adj a b G e hadj i j
    simpa [φ, hx] using h
  have hhom : ∀ x y : Fin (a * b), (cycleGraph (a * b)).Adj x y → G.Adj (φ x) (φ y) := by
    intro x y hxy
    rw [cycleGraph_adj'] at hxy
    rcases hxy with h | h
    · have hxy1 : x - y = (1 : Fin (a * b)) := by
        apply Fin.ext
        rw [hv1, h]
      have hxy_eq : x = y + 1 := by
        have heq := congrArg (fun z => z + y) hxy1
        rw [sub_add_cancel] at heq
        rw [add_comm] at heq
        exact heq
      rw [hxy_eq]
      exact (hsucc y).symm
    · have hxy1 : y - x = (1 : Fin (a * b)) := by
        apply Fin.ext
        rw [hv1, h]
      have hxy_eq : y = x + 1 := by
        have heq := congrArg (fun z => z + x) hxy1
        rw [sub_add_cancel] at heq
        rw [add_comm] at heq
        exact heq
      rw [hxy_eq]
      exact hsucc x
  let f : (cycleGraph (a * b)) →g G := ⟨φ, fun {x y} hxy => hhom x y hxy⟩
  have hcycle : (cycleGraph (a * b)).IsHamiltonian := cycleGraph_isHamiltonian (a * b) h3ab
  intro _
  have hcard : Fintype.card (Fin (a * b)) ≠ 1 := by
    simp
    omega
  obtain ⟨v0, p, hp⟩ := hcycle hcard
  exact ⟨f v0, p.map f, hp.map hφ⟩

/-- Family 5: 4-regular circulant square `C_n²` (`n ≥ 5`). -/
lemma H1_circ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : ∃ n : ℕ, 5 ≤ n ∧ ∃ e : V ≃ ZMod n,
      ∀ u v, G.Adj u v ↔
        e v = e u + 1 ∨ e u = e v + 1 ∨ e v = e u + 2 ∨ e u = e v + 2)
    (hconn : IsKVertexConnected G 4) (htor : IsToroidal G) :
    G.IsHamiltonian := by
  rcases h with ⟨n, hn5, e, he⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have : NeZero (m + 5) := ⟨by omega⟩
  let φ : Fin (m + 5) → V := fun i => e.symm (ZMod.finEquiv (m + 5) i)
  have hφ : ∀ i, e (φ i) = ZMod.finEquiv (m + 5) i := fun i => e.apply_symm_apply _
  have hφinj : Function.Injective φ := by
    intro i j hij
    have h1 : ZMod.finEquiv (m + 5) i = ZMod.finEquiv (m + 5) j := by
      rw [← hφ i, ← hφ j]
      exact congrArg e hij
    exact (ZMod.finEquiv (m + 5)).injective h1
  have hcycle : ∀ i j : Fin (m + 5),
      (cycleGraph (m + 5)).Adj i j → G.Adj (φ i) (φ j) := by
    intro i j hij
    rw [cycleGraph_adj] at hij
    rcases hij with hij | hij
    · have hsub : ZMod.finEquiv (m + 5) i - ZMod.finEquiv (m + 5) j = 1 := by
        simpa using congrArg (ZMod.finEquiv (m + 5)) hij
      have h' : ZMod.finEquiv (m + 5) i = ZMod.finEquiv (m + 5) j + 1 :=
        eq_add_of_sub_eq' hsub
      have h'V : e (φ i) = e (φ j) + 1 := by rw [hφ i, hφ j]; exact h'
      exact (he (φ i) (φ j)).mpr (Or.inr (Or.inl h'V))
    · have hsub : ZMod.finEquiv (m + 5) j - ZMod.finEquiv (m + 5) i = 1 := by
        simpa using congrArg (ZMod.finEquiv (m + 5)) hij
      have h' : ZMod.finEquiv (m + 5) j = ZMod.finEquiv (m + 5) i + 1 :=
        eq_add_of_sub_eq' hsub
      have h'V : e (φ j) = e (φ i) + 1 := by rw [hφ i, hφ j]; exact h'
      exact (he (φ i) (φ j)).mpr (Or.inl h'V)
  let f : cycleGraph (m + 5) →g G := {
    toFun := φ
    map_rel' := by
      intro i j hij
      exact hcycle i j hij
  }
  have finj : Function.Injective f := hφinj
  let p : (cycleGraph (m + 5)).Walk 0 0 := cycleGraph.cycle (m + 2)
  let q : G.Walk (f 0) (f 0) := p.map f
  have hqcycle : q.IsCycle := by
    change (p.map f).IsCycle
    exact (SimpleGraph.Walk.isCycle_map_iff_of_injective finj).mpr cycleGraph.isCycle_cycle
  have hcard : Fintype.card V = m + 5 := by
    rw [Fintype.card_congr e, ZMod.card]
  have hqlen : q.length = Fintype.card V := by
    rw [hcard]
    simp [q, p]
  have hqham : q.IsHamiltonianCycle :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hqcycle, hqlen⟩
  intro _
  exact ⟨f 0, q, hqham⟩

end OMA

theorem OMA.solution : OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1.H1 := by
  intro V _ _ G hcases hconn htor
  rcases hcases with h | h | h | h | h
  · exact OMA.H1_ore V G h hconn htor
  · exact OMA.H1_indep V G h hconn htor
  · exact OMA.H1_cart V G h hconn htor
  · exact OMA.H1_tri V G h hconn htor
  · exact OMA.H1_circ V G h hconn htor
