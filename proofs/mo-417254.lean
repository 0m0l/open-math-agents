import OMAStatements.S_mo_417254
import Mathlib

namespace E8A
open SimpleGraph OMA.S_mo_417254

lemma cost_one {S : Type*} {T : SimpleGraph S} {x y : S} (p : T.Walk x y) :
    realEdgeCost (fun _ _ => (1:ℝ)) p = p.length := by
  induction p with
  | nil => simp [realEdgeCost]
  | cons h p ih => simp [realEdgeCost, ih]; ring

lemma lemA {V : Type*} [DecidableEq V] {G : SimpleGraph V} (L : ℕ)
    (hL : G.IsAcyclic ∨ 2 * L ≤ G.girth)
    {x y : V} (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length ≤ L) :
    P.length ≤ G.dist x y := by
  by_contra hlt
  push Not at hlt
  have hr : G.Reachable x y := ⟨P⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  let s : Set (Sym2 V) := {e | e ∈ P.edges} ∪ {e | e ∈ q.edges}
  let H := SimpleGraph.fromEdgeSet s
  have hmem : ∀ e, e ∈ s → e ∈ G.edgeSet := by
    rintro e (he | he)
    · exact P.edges_subset_edgeSet he
    · exact q.edges_subset_edgeSet he
  have hle : H ≤ G := by
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    exact hmem _ hab.1
  have hPe : ∀ e, e ∈ P.edges → e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, G.not_isDiag_of_mem_edgeSet (P.edges_subset_edgeSet he)⟩
  have hqe : ∀ e, e ∈ q.edges → e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  have hHac : H.IsAcyclic := by
    intro z cyc hcyc
    have hG := hcyc.mapLe hle
    rcases hL with hac | hgir
    · exact hac _ hG
    · have h1 := girth_le_length hG
      rw [Walk.length_mapLe] at h1
      have h2 : cyc.length = cyc.edges.toFinset.card := by
        rw [List.toFinset_card_of_nodup hcyc.edges_nodup, Walk.length_edges]
      have h3 : cyc.edges.toFinset ⊆ (P.edges ++ q.edges).toFinset := by
        intro e he
        rw [List.mem_toFinset] at he
        have := cyc.edges_subset_edgeSet he
        rw [edgeSet_fromEdgeSet] at this
        rw [List.mem_toFinset, List.mem_append]
        exact this.1
      have h4 := Finset.card_le_card h3
      have h5 := List.toFinset_card_le (P.edges ++ q.edges)
      rw [List.length_append, Walk.length_edges, Walk.length_edges] at h5
      omega
  have hP' := hP.transfer hPe
  have hq' := (q.transfer H hqe).bypass_isPath
  have heq := hHac.path_unique ⟨_, hP'⟩ ⟨_, hq'⟩
  have hl := congrArg (fun p : H.Path x y => p.1.length) heq
  simp only [Walk.length_transfer] at hl
  have := (q.transfer H hqe).length_bypass_le_length
  rw [Walk.length_transfer] at this
  omega

lemma forced_adj {S : Type*} {D : S → S → ℕ} (T : SimpleGraph S) (w : S → S → ℝ)
    (hT : T.IsTree)
    (hc : ∀ {x y : S} (p : T.Walk x y), p.IsPath → realEdgeCost w p = (D x y : ℝ))
    (hpos : ∀ x y, x ≠ y → 1 ≤ D x y) {x y : S} (hxy : x ≠ y) (h1 : D x y = 1) :
    T.Adj x y := by
  classical
  obtain ⟨p⟩ := hT.connected x y
  obtain ⟨q, hq⟩ : ∃ q : T.Walk x y, q.IsPath := ⟨p.bypass, p.bypass_isPath⟩
  cases q with
  | nil => exact absurd rfl hxy
  | @cons _ v _ h q' =>
    cases q' with
    | nil => exact h
    | @cons _ z _ h' q'' =>
      exfalso
      have hp2 : (Walk.cons h' q'').IsPath := hq.of_cons
      have hc1 : w x v + realEdgeCost w (Walk.cons h' q'') = D x y := hc _ hq
      have hc2 := hc _ hp2
      have hc3 : w x v + 0 = D x v := hc (Walk.cons h Walk.nil) (by simp [h.ne])
      have hz : v ∉ q''.support := ((Walk.cons_isPath_iff _ _).mp hp2).2
      have hzy : v ≠ y := fun e => hz (e ▸ q''.end_mem_support)
      have a1 := hpos _ _ h.ne
      have a2 := hpos _ _ hzy
      rw [hc2, h1] at hc1
      have : (D x v : ℝ) + D v y = 1 := by push_cast at hc1; linarith
      have : D x v + D v y = 1 := by exact_mod_cast this
      omega

lemma build {S : Type*} (T : SimpleGraph S) (w : S → S → ℝ) : ∀ (n : ℕ) (f : ℕ → S),
    (∀ i < n, T.Adj (f i) (f (i+1))) →
    ∃ p : T.Walk (f 0) (f n), p.support = (List.range (n+1)).map f ∧
      realEdgeCost w p = ∑ i ∈ Finset.range n, w (f i) (f (i+1)) := by
  intro n
  induction n with
  | zero => intro f _; exact ⟨Walk.nil, by simp, by simp [realEdgeCost]⟩
  | succ n ih =>
    intro f hf
    obtain ⟨p, hp1, hp2⟩ := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    refine ⟨Walk.cons (hf 0 (by omega)) p, ?_, ?_⟩
    · rw [Walk.support_cons, hp1]
      conv_rhs => rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def]
    · simp only [realEdgeCost, hp2]
      rw [Finset.sum_range_succ' _ n]
      ring

lemma getVert_dist {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {a : V} (w : G.Walk a a) :
    ∀ i j, i ≤ j → j ≤ w.length → G.dist (w.getVert i) (w.getVert j) ≤ j - i := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have hadj := w.adj_getVert_succ (show j < w.length by omega)
    have h2 : G.dist (w.getVert j) (w.getVert (j+1)) ≤ 1 := by
      have := dist_le (Walk.cons hadj Walk.nil); simpa using this
    have := hG.dist_triangle (u := w.getVert i) (v := w.getVert j) (w := w.getVert (j+1))
    omega

lemma obstruct {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (r : ℕ)
    (hac : ¬ G.IsAcyclic) (hr : G.girth < 4 * r) :
    ∃ c : Fin n, ¬ RealWeightedTree
      (fun a b : {x : Fin n // G.dist c x ≤ r} => G.dist a.val b.val) := by
  obtain ⟨a, w, hw, hg⟩ := exists_girth_eq_length.mpr hac
  have h3 := three_le_girth hac
  set g := G.girth with hgdef
  set m := min (2 * r) (g - 1) with hm
  have hmg : m + 1 ≤ w.length := by omega
  have hmr : m ≤ 2 * r := min_le_left _ _
  have hd := getVert_dist hG w
  have hball : ∀ i ≤ m, G.dist (w.getVert (1 + m / 2)) (w.getVert (i+1)) ≤ r := by
    intro i hi
    rcases le_total (1 + m/2) (i+1) with h | h
    · have := hd _ _ h (by omega); omega
    · have := hd _ _ h (by omega); rw [SimpleGraph.dist_comm]; omega
  refine ⟨w.getVert (1 + m / 2), ?_⟩
  rintro ⟨T, wt, hT, hpos, hcost⟩
  let f : ℕ → {x : Fin n // G.dist (w.getVert (1 + m / 2)) x ≤ r} :=
    fun i => ⟨w.getVert (min i m + 1), hball _ (min_le_right _ _)⟩
  have hfv : ∀ i ≤ m, (f i).val = w.getVert (i+1) := by
    intro i hi; simp [f, min_eq_left hi]
  have hDpos : ∀ x y : {x : Fin n // G.dist (w.getVert (1 + m / 2)) x ≤ r}, x ≠ y → 1 ≤ G.dist x.val y.val := by
    intro x y hxy; exact hG.pos_dist_of_ne (fun e => hxy (Subtype.ext e))
  have hinj : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j := by
    intro i hi j hj e
    have := congrArg Subtype.val e
    rw [hfv i hi, hfv j hj] at this
    have := hw.getVert_injOn (⟨by omega, by omega⟩ : 1 ≤ i + 1 ∧ i + 1 ≤ w.length)
      (⟨by omega, by omega⟩ : 1 ≤ j + 1 ∧ j + 1 ≤ w.length) this
    omega
  have hadjG : ∀ i < m, G.Adj (f i).val (f (i+1)).val := by
    intro i hi; rw [hfv i (by omega), hfv (i+1) (by omega)]
    exact w.adj_getVert_succ (by omega)
  have hadjT : ∀ i < m, T.Adj (f i) (f (i+1)) := by
    intro i hi
    exact forced_adj T wt hT hcost hDpos
      (fun e => by have := hinj i (by omega) (i+1) (by omega) e; omega)
      (dist_eq_one_iff_adj.mpr (hadjG i hi))
  have hw1 : ∀ i < m, wt (f i) (f (i+1)) = 1 := by
    intro i hi
    have := hcost (Walk.cons (hadjT i hi) Walk.nil) (by simp [(hadjT i hi).ne])
    simp only [realEdgeCost] at this
    rw [dist_eq_one_iff_adj.mpr (hadjG i hi)] at this
    simpa using this
  obtain ⟨p, hp1, hp2⟩ := build T wt m f hadjT
  have hpath : p.IsPath := by
    rw [Walk.isPath_def, hp1]
    exact List.Nodup.map_on (fun i hi j hj e => hinj i (by simp at hi; omega) j
      (by simp at hj; omega) e) List.nodup_range
  have hcp := hcost p hpath
  rw [hp2, Finset.sum_congr rfl (fun i hi => hw1 i (Finset.mem_range.mp hi))] at hcp
  simp at hcp
  have hcp' : m = G.dist (f 0).val (f m).val := by exact_mod_cast hcp
  rw [hfv 0 (by omega), hfv m le_rfl] at hcp'
  have e1 := hd (m+1) w.length hmg le_rfl
  have e2 := hd 0 1 (by omega) (by omega)
  rw [Walk.getVert_length] at e1
  rw [Walk.getVert_zero] at e2
  have e3 := hG.dist_triangle (u := w.getVert (m+1)) (v := a) (w := w.getVert 1)
  rw [SimpleGraph.dist_comm] at hcp'
  simp only [Nat.zero_add] at hcp'
  omega

section BFS
variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma exists_par (hG : G.Connected) (c x : Fin n) (hx : x ≠ c) :
    ∃ y, G.Adj x y ∧ G.dist c y + 1 = G.dist c x := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x c
  cases q with
  | nil => exact absurd rfl hx
  | @cons _ y _ h q' =>
    refine ⟨y, h, ?_⟩
    have h1 := dist_le q'
    have h2 := hG.dist_triangle (u := x) (v := y) (w := c)
    have h3 : G.dist x y ≤ 1 := by simpa using dist_le (Walk.cons h Walk.nil)
    simp only [Walk.length_cons] at hq
    rw [SimpleGraph.dist_comm (u := c), SimpleGraph.dist_comm (u := c)]
    omega

noncomputable def par (hG : G.Connected) (c x : Fin n) : Fin n :=
  if h : x = c then c else Classical.choose (exists_par hG c x h)

lemma par_spec (hG : G.Connected) (c x : Fin n) (h : x ≠ c) :
    G.Adj x (par hG c x) ∧ G.dist c (par hG c x) + 1 = G.dist c x := by
  unfold par; rw [dif_neg h]; exact Classical.choose_spec (exists_par hG c x h)

lemma par_le (hG : G.Connected) (c x : Fin n) : G.dist c (par hG c x) ≤ G.dist c x := by
  by_cases h : x = c
  · unfold par; rw [dif_pos h]; simp
  · have := (par_spec hG c x h).2; omega

def Tb (hG : G.Connected) (c : Fin n) (r : ℕ) : SimpleGraph {x : Fin n // G.dist c x ≤ r} :=
  SimpleGraph.fromRel (fun a b => b.val = par hG c a.val ∧ a.val ≠ c)

lemma Tb_adj_G (hG : G.Connected) (c : Fin n) (r : ℕ) {a b : {x : Fin n // G.dist c x ≤ r}}
    (h : (Tb hG c r).Adj a b) : G.Adj a.val b.val := by
  rw [Tb, fromRel_adj] at h
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; exact (par_spec hG c _ h2).1
  · rw [h1]; exact (par_spec hG c _ h2).1.symm

lemma root_walk (hG : G.Connected) (c : Fin n) (r : ℕ) : ∀ k,
    ∀ x : {x : Fin n // G.dist c x ≤ r}, G.dist c x.val = k →
    ∃ q : (Tb hG c r).Walk ⟨c, by simp⟩ x, q.length = k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have : c = x.val := (hG.dist_eq_zero_iff).mp hx
    obtain ⟨xv, hxv⟩ := x
    simp only at this
    subst this
    exact ⟨Walk.nil, rfl⟩
  | succ k ih =>
    intro x hx
    have hxc : x.val ≠ c := by
      intro e; rw [e] at hx; simp at hx
    have hs := par_spec hG c x.val hxc
    let p : {x : Fin n // G.dist c x ≤ r} := ⟨par hG c x.val, by have := x.2; omega⟩
    obtain ⟨q, hq⟩ := ih p (by simp only [p]; omega)
    have hadj : (Tb hG c r).Adj p x := by
      rw [Tb, fromRel_adj]
      refine ⟨fun e => ?_, Or.inr ⟨rfl, hxc⟩⟩
      have := congrArg (fun z : {x : Fin n // G.dist c x ≤ r} => G.dist c z.val) e
      simp only [p] at this
      omega
    exact ⟨q.concat hadj, by rw [Walk.length_concat, hq]⟩

lemma Tb_connected (hG : G.Connected) (c : Fin n) (r : ℕ) : (Tb hG c r).Connected := by
  have hr : ∀ x, (Tb hG c r).Reachable ⟨c, by simp⟩ x := by
    intro x
    obtain ⟨q, _⟩ := root_walk hG c r _ x rfl
    exact ⟨q⟩
  have : Nonempty {x : Fin n // G.dist c x ≤ r} := ⟨⟨c, by simp⟩⟩
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

lemma Tb_tree (hG : G.Connected) (c : Fin n) (r : ℕ) : (Tb hG c r).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨Tb_connected hG c r, ?_⟩
  let B := {x : Fin n // G.dist c x ≤ r}
  let c0 : B := ⟨c, by simp⟩
  let pB : B → B := fun a => ⟨par hG c a.val, le_trans (par_le hG c a.val) a.2⟩
  have hadj : ∀ a : B, a ≠ c0 → (Tb hG c r).Adj a (pB a) := by
    intro a ha
    have hac : a.val ≠ c := fun e => ha (Subtype.ext e)
    rw [Tb, fromRel_adj]
    refine ⟨fun e => ?_, Or.inl ⟨rfl, hac⟩⟩
    have := congrArg (fun z : B => G.dist c z.val) e
    have := (par_spec hG c a.val hac).2
    simp only [pB] at *
    omega
  let e : {a : B // a ≠ c0} → (Tb hG c r).edgeSet :=
    fun a => ⟨s(a.1, pB a.1), hadj a.1 a.2⟩
  have hbij : Function.Bijective e := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' := congrArg Subtype.val hab
      simp only [e] at hab'
      rw [Sym2.eq_iff] at hab'
      rcases hab' with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have hac : a.val ≠ c := fun e => ha (Subtype.ext e)
        have hbc : b.val ≠ c := fun e => hb (Subtype.ext e)
        have s1 := (par_spec hG c a.val hac).2
        have s2 := (par_spec hG c b.val hbc).2
        have t1 := congrArg (fun z : B => G.dist c z.val) h1
        have t2 := congrArg (fun z : B => G.dist c z.val) h2
        simp only [pB] at t1 t2
        omega
    · rintro ⟨ed, hed⟩
      induction ed using Sym2.ind with
      | _ u v =>
      rw [mem_edgeSet, Tb, fromRel_adj] at hed
      rcases hed.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨u, fun e => h2 (congrArg Subtype.val e)⟩, ?_⟩
        apply Subtype.ext
        show s(u, pB u) = s(u, v)
        rw [show pB u = v from Subtype.ext h1.symm]
      · refine ⟨⟨v, fun e => h2 (congrArg Subtype.val e)⟩, ?_⟩
        apply Subtype.ext
        show s(v, pB v) = s(u, v)
        rw [show pB v = u from Subtype.ext h1.symm, Sym2.eq_swap]
  rw [← Nat.card_congr (Equiv.ofBijective e hbij)]
  have hcard : Fintype.card {a : B // a ≠ c0} = Fintype.card B - 1 := by
    convert Set.card_ne_eq c0
  rw [Nat.card_eq_fintype_card (α := {a : B // a ≠ c0}), hcard, ← Nat.card_eq_fintype_card]
  have : Nonempty B := ⟨c0⟩
  have : 0 < Nat.card B := Nat.card_pos
  simp only [B] at this ⊢
  omega

lemma realize (hG : G.Connected) (c : Fin n) (r : ℕ)
    (hL : G.IsAcyclic ∨ 2 * (2 * r) ≤ G.girth) :
    RealWeightedTree (fun a b : {x : Fin n // G.dist c x ≤ r} => G.dist a.val b.val) := by
  classical
  refine ⟨Tb hG c r, fun _ _ => 1, Tb_tree hG c r, fun a b _ => ⟨one_pos, rfl⟩, ?_⟩
  intro x y p hp
  rw [cost_one]
  norm_cast
  let φ : Tb hG c r →g G := ⟨Subtype.val, fun h => Tb_adj_G hG c r h⟩
  have hPm : (p.map φ).IsPath := hp.map Subtype.val_injective
  apply le_antisymm
  · obtain ⟨qx, hqx⟩ := root_walk hG c r _ x rfl
    obtain ⟨qy, hqy⟩ := root_walk hG c r _ y rfl
    let W := qx.reverse.append qy
    have hW : W.length ≤ 2 * r := by
      simp only [W, Walk.length_append, Walk.length_reverse, hqx, hqy]
      have := x.2; have := y.2; omega
    have heq := (Tb_tree hG c r).IsAcyclic.path_unique ⟨p, hp⟩ ⟨W.bypass, W.bypass_isPath⟩
    have hl := congrArg (fun q : (Tb hG c r).Path x y => q.1.length) heq
    simp only at hl
    have hb := W.length_bypass_le_length
    have hlen : p.length ≤ 2 * r := by omega
    have := lemA (2*r) hL (p.map φ) hPm (by rw [Walk.length_map]; exact hlen)
    rwa [Walk.length_map] at this
  · have := dist_le (p.map φ); rwa [Walk.length_map] at this

end BFS

end E8A

theorem OMA.solution : type_of% @OMA.S_mo_417254.main := by
  intro n G hG r
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨c, hc⟩ := E8A.obstruct G hG r hne.1 (by omega)
    exact hc (h c)
  · intro h c
    apply E8A.realize hG c r
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
