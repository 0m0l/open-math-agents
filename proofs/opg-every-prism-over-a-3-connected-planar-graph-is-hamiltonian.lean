import OMAStatements.S_opg_every_prism_over_a_3_connected_planar_graph_is_hamiltonian
import Mathlib

/-!
An explicit disproof of prism Hamiltonicity for 3-connected planar graphs.
The graph is Špacapan's construction in Theorem 2.6 of
*A counterexample to prism-hamiltonicity of 3-connected planar graphs*
(arXiv:1906.06683, doi:10.1016/j.jctb.2020.09.012).
The connectivity routes, straight-line drawing and finite obstruction
certificates are checked by the Lean kernel.
-/


namespace PrismCounterexample

open SimpleGraph

abbrev Local := Fin 39
abbrev Line := Fin 989
abbrev X42 := Fin 2 ⊕ Line
abbrev X25 := Fin 77

def hub (h : Fin 2) : X42 := .inl h

def block (i : Fin 26) (j : Local) : Line :=
  ⟨38 * i.val + j.val, by omega⟩

def X9 (i : Fin 26) (j : Local) : X42 := .inr (block i j)

def jSide : List (Local × Local) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (3, 5), (5, 6), (6, 7), (7, 8), (8, 3),
   (4, 17), (7, 17), (8, 17)]

def upJ (j : Local) : Local :=
  if 1 ≤ j.val ∧ j.val ≤ 8 then j + 8 else j

def reflectJ (j : Local) : Local := 34 - j

def jEdges : List (Local × Local) :=
  jSide ++ jSide.map fun (u, v) => (upJ u, upJ v)

def X13 : List (Local × Local) :=
  jEdges ++ (jEdges.map fun (u, v) => (reflectJ u, reflectJ v)) ++
    [(34, 35), (35, 38), (38, 37), (37, 36), (36, 34)]

def upper : List Local := [0, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 34, 35, 38]

def lower : List Local := [0, 1, 2, 3, 5, 6, 7, 17, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38]

def X48 {V : Type} (edges : List (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphOfEdgesDecidable {V : Type} [DecidableEq V] (edges : List (V × V)) :
    DecidableRel (X48 edges).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

def localG : SimpleGraph Local := X48 X13

instance : DecidableRel localG.Adj := graphOfEdgesDecidable _

def Y2 (i : Fin 26) : List (X42 × X42) :=
  (X13.map fun (u, v) => (X9 i u, X9 i v)) ++
  (upper.map fun j => (hub 0, X9 i j)) ++
  (lower.map fun j => (hub 1, X9 i j))

def X96 : List (X42 × X42) := (List.finRange 26).flatMap Y2

def G : SimpleGraph X42 := X48 X96

instance : DecidableRel G.Adj := graphOfEdgesDecidable _

def pairEdges : List (X25 × X25) :=
  (X13.map fun (u, v) => (⟨u.val, by omega⟩, ⟨v.val, by omega⟩)) ++
  (X13.map fun (u, v) => (⟨38 + u.val, by omega⟩, ⟨38 + v.val, by omega⟩))

def pairG : SimpleGraph X25 := X48 pairEdges

instance : DecidableRel pairG.Adj := graphOfEdgesDecidable _

abbrev X26 : SimpleGraph (X25 × Fin 2) := pairG □ (⊤ : SimpleGraph (Fin 2))

abbrev prism : SimpleGraph (X42 × Fin 2) := G □ (⊤ : SimpleGraph (Fin 2))

theorem edge_at {i : Fin 26} {u v : X42} (h : (u, v) ∈ Y2 i) :
    (u, v) ∈ X96 :=
  List.mem_flatMap.mpr ⟨i, by simp, h⟩

theorem atBlock_ne_hub (i : Fin 26) (j : Local) (h : Fin 2) :
    X9 i j ≠ hub h := by simp [X9, hub]

theorem atBlock_injective (i : Fin 26) : Function.Injective (X9 i) := by
  intro j k h
  have h' : (block i j).val = (block i k).val :=
    congrArg Fin.val (Sum.inr.inj h)
  exact Fin.ext (by simpa [block] using h')

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

private theorem not_mem_of_card_lt {V : Type*} [DecidableEq V]
    {S T : Finset V} (h : S.card < T.card) : ∃ x ∈ T, x ∉ S := by
  by_contra! hs
  exact (not_le_of_gt h) (Finset.card_le_card hs)

private theorem connectCover {W V : Type*} [Fintype W] [DecidableEq V]
    (H : SimpleGraph W) (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (e : Fin n → W ↪ V)
    (edge : ∀ i, ∀ ⦃u v⦄, H.Adj u v → G.Adj (e i u) (e i v))
    (cover : ∀ x : V, ∃ i w, e i w = x)
    (overlap : ∀ k (hk : k+1<n), ∃ T : Finset V, 2 < T.card ∧
      ∀ x ∈ T, (∃ w, e ⟨k, by omega⟩ w = x) ∧ (∃ w, e ⟨k+1,hk⟩ w = x))
    (hH : ∀ S : Finset W, S.card ≤ 2 → (H.induce ((S : Set W)ᶜ)).Connected)
    (S : Finset V) (hS : S.card ≤ 2) : (G.induce ((S : Set V)ᶜ)).Connected := by
  classical
  let R := fun (i : Fin n) => Finset.univ.filter (fun w => e i w ∈ S)
  have rmem (i : Fin n) (w : W) : w ∈ R i ↔ e i w ∈ S := by simp [R]
  have rcard (i : Fin n) : (R i).card ≤ 2 := by
    have hsub : (R i).map (e i) ⊆ S := by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
      exact (rmem i w).mp hw
    have := Finset.card_le_card hsub
    simpa using this.trans hS
  let mapR (i : Fin n) : (H.induce ((R i : Set W)ᶜ)) →g (G.induce ((S : Set V)ᶜ)) :=
    ⟨fun w => ⟨e i w, fun h => w.property ((rmem i w).mpr h)⟩,
      fun h => edge i h⟩
  let Z := (S : Set V)ᶜ
  have inside (i : Fin n) (x y : Z)
      (hx : ∃ w, e i w = x.val) (hy : ∃ w, e i w = y.val) :
      (G.induce Z).Reachable x y := by
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    let u' : ↥((R i : Set W)ᶜ) := ⟨u, fun h => x.property (hu ▸ (rmem i u).mp h)⟩
    let v' : ↥((R i : Set W)ᶜ) := ⟨v, fun h => y.property (hv ▸ (rmem i v).mp h)⟩
    have eqx : mapR i u' = x := Subtype.ext hu
    have eqy : mapR i v' = y := Subtype.ext hv
    simpa only [eqx, eqy] using ((hH (R i) (rcard i)) u' v').map (mapR i)
  have nz : Nonempty ↥((R ⟨0,hn⟩ : Set W)ᶜ) := (hH _ (rcard _)).nonempty
  let startR := Classical.choice nz
  let start : Z := mapR ⟨0,hn⟩ startR
  rw [connected_iff_exists_forall_reachable]
  refine ⟨start, ?_⟩
  have along : ∀ (k : ℕ) (hk : k < n) (x : Z), (∃ w, e ⟨k,hk⟩ w = x.val) →
      (G.induce Z).Reachable start x := by
    intro k
    induction k with
    | zero =>
        intro hk x hx
        exact inside ⟨0,hk⟩ start x ⟨startR.val,rfl⟩ hx
    | succ k ih =>
        intro hk x hx
        obtain ⟨T,hT,hboth⟩ := overlap k hk
        obtain ⟨z,hz,hzs⟩ := not_mem_of_card_lt (hS.trans_lt hT)
        exact (ih (by omega) ⟨z,hzs⟩ (hboth z hz).1).trans
          (inside ⟨k+1,hk⟩ ⟨z,hzs⟩ x (hboth z hz).2 hx)
  intro x
  obtain ⟨i,w,hw⟩ := cover x
  exact along i i.isLt x ⟨w,hw⟩

private abbrev X36 := Fin 41

private def X60 (j : Local) : X36 := ⟨j.val, by omega⟩

private def hubEdges : List (X36 × X36) :=
  (X13.map fun (u,v) => (X60 u, X60 v)) ++
  (upper.map fun u => (39, X60 u)) ++ (lower.map fun u => (40, X60 u))

private def X69 : SimpleGraph X36 := X48 hubEdges

private instance : DecidableRel X69.Adj := graphOfEdgesDecidable _

private def routes (v : X36) : List X36 × List X36 × List X36 :=
  match v.val with
  | 1 => ([0], [2, 3, 4, 17, 39], [40])
  | 2 => ([1, 0], [3, 4, 17, 39], [40])
  | 3 => ([4, 0], [8, 17, 39], [40])
  | 4 => ([0], [17, 39], [3, 40])
  | 5 => ([3, 4, 0], [6, 7, 17, 39], [40])
  | 6 => ([5, 3, 4, 0], [7, 17, 39], [40])
  | 7 => ([8, 3, 4, 0], [17, 39], [40])
  | 8 => ([3, 4, 0], [17, 39], [7, 40])
  | 9 => ([0], [39], [10, 11, 12, 17, 40])
  | 10 => ([9, 0], [39], [11, 12, 17, 40])
  | 11 => ([12, 0], [39], [16, 17, 40])
  | 12 => ([0], [11, 39], [17, 40])
  | 13 => ([11, 12, 0], [39], [14, 15, 17, 40])
  | 14 => ([13, 11, 12, 0], [39], [15, 17, 40])
  | 15 => ([16, 11, 12, 0], [39], [17, 40])
  | 16 => ([11, 12, 0], [15, 39], [17, 40])
  | 17 => ([4, 0], [39], [40])
  | 18 => ([17, 4, 0], [19, 39], [23, 22, 34, 40])
  | 19 => ([17, 4, 0], [39], [18, 23, 22, 34, 40])
  | 20 => ([19, 17, 4, 0], [39], [21, 23, 22, 34, 40])
  | 21 => ([20, 19, 17, 4, 0], [39], [23, 22, 34, 40])
  | 22 => ([17, 4, 0], [23, 39], [34, 40])
  | 23 => ([18, 17, 4, 0], [39], [22, 34, 40])
  | 24 => ([23, 22, 17, 4, 0], [39], [25, 34, 40])
  | 25 => ([24, 23, 22, 17, 4, 0], [39], [34, 40])
  | 26 => ([17, 4, 0], [31, 30, 34, 39], [27, 40])
  | 27 => ([17, 4, 0], [26, 31, 30, 34, 39], [40])
  | 28 => ([27, 17, 4, 0], [29, 31, 30, 34, 39], [40])
  | 29 => ([28, 27, 17, 4, 0], [31, 30, 34, 39], [40])
  | 30 => ([17, 4, 0], [34, 39], [31, 40])
  | 31 => ([26, 17, 4, 0], [30, 34, 39], [40])
  | 32 => ([31, 30, 17, 4, 0], [33, 34, 39], [40])
  | 33 => ([32, 31, 30, 17, 4, 0], [34, 39], [40])
  | 34 => ([30, 17, 4, 0], [39], [40])
  | 35 => ([34, 30, 17, 4, 0], [39], [38, 40])
  | 36 => ([34, 30, 17, 4, 0], [37, 38, 39], [40])
  | 37 => ([36, 34, 30, 17, 4, 0], [38, 39], [40])
  | 38 => ([35, 34, 30, 17, 4, 0], [39], [40])
  | _ => ([], [], [])

private def Y3 (v r : X36) (l : List X36) : Prop :=
  l.getLastD v = r ∧ (v :: l).IsChain X69.Adj

private instance (v r : X36) (l : List X36) : Decidable (Y3 v r l) :=
  inferInstanceAs (Decidable (_ ∧ _))

private lemma routeCertificate (v : X36) :
    v ∈ ({0,39,40} : Finset X36) ∨
      (let a := (routes v).1
       let b := (routes v).2.1
       let c := (routes v).2.2
       Y3 v 0 a ∧ Y3 v 39 b ∧ Y3 v 40 c ∧
       Disjoint a.toFinset b.toFinset ∧ Disjoint a.toFinset c.toFinset ∧
       Disjoint b.toFinset c.toFinset) := by
  fin_cases v <;> decide

private theorem someRouteSurvives {V : Type*} [DecidableEq V] {S A B C : Finset V}
    (hs : S.card ≤ 2) (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    Disjoint S A ∨ Disjoint S B ∨ Disjoint S C := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨b, hb, hb'⟩ := Finset.not_disjoint_iff.mp h.2.1
  obtain ⟨c, hc, hc'⟩ := Finset.not_disjoint_iff.mp h.2.2
  have h₁ : a ≠ b := fun e => (Finset.disjoint_left.mp ab) ha' (e ▸ hb')
  have h₂ : a ≠ c := fun e => (Finset.disjoint_left.mp ac) ha' (e ▸ hc')
  have h₃ : b ≠ c := fun e => (Finset.disjoint_left.mp bc) hb' (e ▸ hc')
  have hsub : ({a,b,c} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hc' := Finset.card_le_card hsub
  simp [h₁,h₂,h₃] at hc'
  omega

private theorem followRoute {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (S : Finset V) (v : ↥((S : Set V)ᶜ)) (l : List V)
    (h : (v.val :: l).IsChain H.Adj) (hl : ∀ q ∈ l, q ∉ S) :
    ∃ w : ↥((S : Set V)ᶜ), w.val = l.getLastD v.val ∧ (H.induce ((S : Set V)ᶜ)).Reachable v w := by
  induction l generalizing v with
  | nil => exact ⟨v,rfl,SimpleGraph.Reachable.refl _⟩
  | cons u l ih =>
      obtain ⟨hvu, ht⟩ := List.isChain_cons_cons.mp h
      let u' : ↥((S : Set V)ᶜ) := ⟨u, hl u (by simp)⟩
      obtain ⟨w, hw, huw⟩ := ih u' ht (fun q hq => hl q (by simp [hq]))
      exact ⟨w, by simpa only [List.getLastD_cons] using hw,
        (SimpleGraph.Adj.reachable (G := H.induce ((S : Set V)ᶜ)) (u := v) (v := u') hvu).trans huw⟩

private theorem localHubConnected (S : Finset X36) (hS : S.card ≤ 2) :
    (X69.induce ((S : Set X36)ᶜ)).Connected := by
  let Z := (S : Set X36)ᶜ
  let K := X69.induce Z
  let anchors : Finset X36 := {0,39,40}
  have anc : ∀ v : Z, ∃ r : Z, r.val ∈ anchors ∧ K.Reachable v r := by
    intro v
    rcases routeCertificate v.val with hv | cert
    · exact ⟨v,hv,SimpleGraph.Reachable.refl _⟩
    · rcases cert with ⟨ha,hb,hc,ab,ac,bc⟩
      have follow {r : X36} {l : List X36}
          (hr : r ∈ anchors) (hroute : Y3 v.val r l) (hsafe : Disjoint S l.toFinset) :
          ∃ w : Z, w.val ∈ anchors ∧ K.Reachable v w := by
        obtain ⟨w,hw,hvw⟩ := followRoute X69 S v l hroute.2
          (fun q hq hs => (Finset.disjoint_left.mp hsafe) hs (by simpa using hq))
        exact ⟨w, by rw [hw, hroute.1]; exact hr, hvw⟩
      rcases someRouteSurvives hS ab ac bc with ha' | hb' | hc'
      · exact follow (by decide) ha ha'
      · exact follow (by decide) hb hb'
      · exact follow (by decide) hc hc'
  have hubsJoined (u v : Z) (h₁ : u.val = 39) (h₂ : v.val = 40) : K.Reachable u v := by
    have hcard : S.card < ({0,17,34} : Finset X36).card := hS.trans_lt (by decide)
    obtain ⟨w,hw,hwS⟩ := not_mem_of_card_lt hcard
    let w' : Z := ⟨w,hwS⟩
    have h₃ : X69.Adj 39 w ∧ X69.Adj w 40 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h <;> subst w <;> decide
    have hu' : K.Adj u w' := by change X69.Adj u.val w; rw [h₁]; exact h₃.1
    have hv' : K.Adj w' v := by change X69.Adj w v.val; rw [h₂]; exact h₃.2
    exact hu'.reachable.trans hv'.reachable
  have anchorsJoined (u v : Z) (hu : u.val ∈ anchors) (hv : v.val ∈ anchors) :
      K.Reachable u v := by
    have eqReach (h : u.val = v.val) : K.Reachable u v := by
      have e : u = v := Subtype.ext h
      subst v
      exact SimpleGraph.Reachable.refl _
    have edgeReach {p q : X36} (h : X69.Adj p q) (hu : u.val = p) (hv : v.val = q) :
        K.Reachable u v := by
      apply SimpleGraph.Adj.reachable
      change X69.Adj u.val v.val
      rwa [hu,hv]
    simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · exact eqReach (hu.trans hv.symm)
    · exact edgeReach (by decide) hu hv
    · exact edgeReach (by decide) hu hv
    · exact edgeReach (by decide) hu hv
    · exact eqReach (hu.trans hv.symm)
    · exact hubsJoined u v hu hv
    · exact edgeReach (by decide) hu hv
    · exact (hubsJoined v u hv hu).symm
    · exact eqReach (hu.trans hv.symm)
  have hcard : S.card < anchors.card := hS.trans_lt (by decide)
  obtain ⟨r, hr, hrS⟩ := not_mem_of_card_lt hcard
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨r,hrS⟩,fun v => ?_⟩
  obtain ⟨w,hw,hvw⟩ := anc v
  exact (anchorsJoined ⟨r,hrS⟩ w hr hw).trans hvw.symm
private def connEmbedFun (i : Fin 26) (j : X36) : X42 :=
  if h : j.val < 39 then X9 i ⟨j.val,h⟩ else hub ⟨j.val-39,by omega⟩

private def X37 (i : Fin 26) : X36 ↪ X42 where
  toFun := connEmbedFun i
  inj' := by
    intro u v h
    unfold connEmbedFun at h
    split at h <;> split at h
    · have h' := congrArg Fin.val (atBlock_injective i h)
      exact Fin.ext h'
    · exact ((atBlock_ne_hub _ _ _) h).elim
    · exact ((atBlock_ne_hub _ _ _) h.symm).elim
    · have h' := congrArg Fin.val (Sum.inl.inj h)
      apply Fin.ext
      change u.val - 39 = v.val - 39 at h'
      omega

private theorem embedLocal (i : Fin 26) (j : Local) :
    X37 i (X60 j) = X9 i j := by
  change connEmbedFun i (X60 j) = _
  simp [connEmbedFun, X60, j.isLt]

private theorem embedTop (i : Fin 26) : X37 i 39 = hub 0 := rfl

private theorem embedBottom (i : Fin 26) : X37 i 40 = hub 1 := rfl

private theorem connEdge (i : Fin 26) {u v : X36} (h : X69.Adj u v) :
    G.Adj (X37 i u) (X37 i v) := by
  have heq : hubEdges.map (fun (u,v) => (X37 i u,X37 i v)) = Y2 i := by
    simp [hubEdges, Y2, List.map_append, List.map_map, Function.comp_def,
      embedLocal, embedTop, embedBottom]
  have edgeMap {a b : X36} (h : (a,b) ∈ hubEdges) :
      (X37 i a, X37 i b) ∈ X96 := by
    apply edge_at (i := i)
    rw [← heq]
    exact List.mem_map.mpr ⟨(a,b),h,rfl⟩
  refine ⟨fun h' => h.1 ((X37 i).injective h'), ?_⟩
  exact h.2.imp edgeMap edgeMap

private theorem connCover : ∀ v : X42, ∃ i w, X37 i w = v := by
  intro v
  rcases v with h | x
  · fin_cases h
    · exact ⟨0,39,embedTop 0⟩
    · exact ⟨0,40,embedBottom 0⟩
  · let i : Fin 26 := ⟨(x.val - 1) / 38, by omega⟩
    let j : Local := ⟨x.val - 38 * i.val, by dsimp [i]; omega⟩
    refine ⟨i,X60 j,?_⟩
    rw [embedLocal]
    apply congrArg Sum.inr
    apply Fin.ext
    dsimp [block, i, j]
    omega

private theorem connOverlap (k : ℕ) (hk : k+1 < 26) : ∃ T : Finset X42, 2 < T.card ∧
    ∀ x ∈ T, (∃ w, X37 ⟨k, by omega⟩ w = x) ∧
      (∃ w, X37 ⟨k+1,hk⟩ w = x) := by
  let i : Fin 26 := ⟨k, by omega⟩
  let j : Fin 26 := ⟨k+1,hk⟩
  have h : X9 i 38 = X9 j 0 := by
    apply congrArg Sum.inr
    apply Fin.ext
    simp [block, i, j]
    omega
  refine ⟨{hub 0,hub 1,X9 i 38},?_,?_⟩
  · have diff : hub 0 ≠ hub 1 := by decide
    simp [diff, Ne.symm (atBlock_ne_hub _ _ _)]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨⟨39, embedTop _⟩, ⟨39, embedTop _⟩⟩
    · exact ⟨⟨40, embedBottom _⟩, ⟨40, embedBottom _⟩⟩
    · exact ⟨⟨X60 38, embedLocal _ _⟩, ⟨X60 0, (embedLocal _ _).trans h.symm⟩⟩

/-- Deleting any two vertices of the chain of gadgets leaves a connected graph. -/
theorem counterexampleConnected (S : Finset X42) (hs : S.card ≤ 2) :
    (G.induce ((S : Set X42)ᶜ)).Connected :=
  connectCover X69 G 26 (by decide) X37 connEdge connCover connOverlap
    localHubConnected S hs

end PrismCounterexample

/-!
The two fans in Špacapan's construction can be drawn with rational coordinates.
Start with copies of the 39-vertex gadget inside adjacent vertical strips.
The upper half-plane is projected by `(x,y) ↦ (x/(1+y),y/(1+y))` and the lower
half-plane by reflection. Vertical rays therefore become spokes to `(0,1)` and
`(0,-1)`. The finite orientation checks verify the drawing inside one gadget.
-/

namespace PrismCounterexample

open Set SimpleGraph

noncomputable section

private abbrev Point := ℤ × ℤ

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def X72 (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def X10 (p : Point) : Plane := X72 p.1 p.2

@[simp] private theorem actual_x (x y : ℝ) : X72 x y 0 = x := rfl
@[simp] private theorem actual_y (x y : ℝ) : X72 x y 1 = y := rfl

private theorem plane_ext {u v : Plane} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem euclid_injective : Function.Injective X10 := by
  intro p q h
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  change (p.1 : ℝ) = (q.1 : ℝ) at hx
  change (p.2 : ℝ) = (q.2 : ℝ) at hy
  exact Prod.ext (Int.cast_injective hx) (Int.cast_injective hy)

private theorem point_on_segment_real {p q z : Plane} (hz : z ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      z 0 = p 0 + t * (q 0 - p 0) ∧
      z 1 = p 1 + t * (q 1 - p 1) := by
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hz
  refine ⟨b, hb, by linarith, ?_, ?_⟩
  · have h := congrArg (fun v : Plane => v 0) hz
    change a * p 0 + b * q 0 = z 0 at h
    rw [show a = 1 - b by linarith] at h
    linarith
  · have h := congrArg (fun v : Plane => v 1) hz
    change a * p 1 + b * q 1 = z 1 at h
    rw [show a = 1 - b by linarith] at h
    linarith

private theorem point_on_segment {p q : Point} {z : Plane}
    (hz : z ∈ segment ℝ (X10 p) (X10 q)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      z 0 = (p.1 : ℝ) + t * ((q.1 : ℝ) - p.1) ∧
      z 1 = (p.2 : ℝ) + t * ((q.2 : ℝ) - p.2) := by
  simpa [X10] using point_on_segment_real hz

private theorem segment_of_weights {p q z : Plane} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : z 0 = a * p 0 + b * q 0) (hy : z 1 = a * p 1 + b * q 1) :
    z ∈ segment ℝ p q := by
  refine ⟨a, b, ha, hb, hab, plane_ext ?_ ?_⟩
  · exact hx.symm
  · exact hy.symm

private def X98 (a b c : Point) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def Y1 (a b c d : Point) : Prop :=
  0 < X98 a b c * X98 a b d

private def apart (a b d : Point) : Prop :=
  X98 a b d ≠ 0 ∨ (b.1 - a.1) * (d.1 - a.1) < 0 ∨
    (b.2 - a.2) * (d.2 - a.2) < 0

private theorem apart_meet {a b d : Point} {z : EuclideanSpace ℝ (Fin 2)}
    (hgood : apart a b d)
    (h₁ : z ∈ segment ℝ (X10 a) (X10 b))
    (h₂ : z ∈ segment ℝ (X10 a) (X10 d)) : z = X10 a := by
  obtain ⟨s, hs, _, sx, sy⟩ := point_on_segment h₁
  obtain ⟨t, ht, _, tx, ty⟩ := point_on_segment h₂
  have hX : s * ((b.1 : ℝ) - a.1) = t * ((d.1 : ℝ) - a.1) := by linarith
  have hY : s * ((b.2 : ℝ) - a.2) = t * ((d.2 : ℝ) - a.2) := by linarith
  have hz : s = 0 := by
    rcases hgood with h | h | h
    · have hne : ((b.1 : ℝ) - a.1) * ((d.2 : ℝ) - a.2) -
          ((b.2 : ℝ) - a.2) * ((d.1 : ℝ) - a.1) ≠ 0 := by
        unfold X98 at h
        exact_mod_cast h
      apply (mul_eq_zero.mp ?_).resolve_right hne
      calc
        _ = (s * ((b.1 : ℝ) - a.1)) * ((d.2 : ℝ) - a.2) -
            (s * ((b.2 : ℝ) - a.2)) * ((d.1 : ℝ) - a.1) := by ring
        _ = 0 := by rw [hX, hY]; ring
    · have hlt : ((b.1 : ℝ) - a.1) * ((d.1 : ℝ) - a.1) < 0 := by exact_mod_cast h
      by_contra hne
      have hneg := mul_neg_of_pos_of_neg (lt_of_le_of_ne hs (Ne.symm hne)) hlt
      have hpos := mul_nonneg ht (sq_nonneg ((d.1 : ℝ) - a.1))
      have hid := congrArg (fun r : ℝ => r * ((d.1 : ℝ) - a.1)) hX
      apply (not_lt_of_ge hpos)
      calc
        _ = _ := by nlinarith [hid]
        _ < 0 := hneg
    · have hlt : ((b.2 : ℝ) - a.2) * ((d.2 : ℝ) - a.2) < 0 := by exact_mod_cast h
      by_contra hne
      have hneg := mul_neg_of_pos_of_neg (lt_of_le_of_ne hs (Ne.symm hne)) hlt
      have hpos := mul_nonneg ht (sq_nonneg ((d.2 : ℝ) - a.2))
      have hid := congrArg (fun r : ℝ => r * ((d.2 : ℝ) - a.2)) hY
      apply (not_lt_of_ge hpos)
      calc
        _ = _ := by nlinarith [hid]
        _ < 0 := hneg
  ext i
  fin_cases i
  · simpa [X10, hz] using sx
  · simpa [X10, hz] using sy

private theorem sameSide_separate {a b c d : Point} {z : EuclideanSpace ℝ (Fin 2)}
    (hgood : Y1 a b c d) (h₁ : z ∈ segment ℝ (X10 a) (X10 b))
    (h₂ : z ∈ segment ℝ (X10 c) (X10 d)) : False := by
  obtain ⟨s, _, _, sx, sy⟩ := point_on_segment h₁
  obtain ⟨t, ht, ht', tx, ty⟩ := point_on_segment h₂
  set C : ℝ := (X98 a b c : ℝ)
  set D : ℝ := (X98 a b d : ℝ)
  have hcases : 0 < C * D := by
    dsimp [C, D]
    unfold Y1 at hgood
    exact_mod_cast hgood
  have hzero : (1 - t) * C + t * D = 0 := by
    calc
      _ = ((b.1 : ℝ) - a.1) * (z 1 - a.2) - ((b.2 : ℝ) - a.2) * (z 0 - a.1) := by
        rw [tx, ty]
        simp only [C, D, X98, Int.cast_sub, Int.cast_mul]
        ring
      _ = 0 := by rw [sx, sy]; ring
  rcases mul_pos_iff.mp hcases with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rcases eq_or_lt_of_le ht with h | h
    · simp [← h, ne_of_gt hc] at hzero
    · have h1 := mul_nonneg (sub_nonneg.mpr ht') (le_of_lt hc)
      have h2 := mul_pos h hd
      linarith
  · rcases eq_or_lt_of_le ht with h | h
    · simp [← h, ne_of_lt hc] at hzero
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (le_of_lt hc)
      have h2 := mul_neg_of_pos_of_neg h hd
      linarith

private def warp (s : ℝ) (p : Point) : Plane :=
  X72 ((p.1 : ℝ) / (1 + s * p.2)) ((p.2 : ℝ) / (1 + s * p.2))

private def X55 (s : ℝ) (z : Plane) : Plane :=
  X72 (z 0 / (1 - s * z 1)) (z 1 / (1 - s * z 1))

private theorem unwarp_segment {s : ℝ} {p q : Point} {z : Plane}
    (hp : 0 < 1 + s * (p.2 : ℝ)) (hq : 0 < 1 + s * (q.2 : ℝ))
    (hz : z ∈ segment ℝ (warp s p) (warp s q)) :
    0 < 1 - s * z 1 ∧ X55 s z ∈ segment ℝ (X10 p) (X10 q) := by
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hz
  have hx := congrArg (fun v : Plane => v 0) hz
  have hy := congrArg (fun v : Plane => v 1) hz
  change a * ((p.1 : ℝ) / (1 + s * p.2)) +
    b * ((q.1 : ℝ) / (1 + s * q.2)) = z 0 at hx
  change a * ((p.2 : ℝ) / (1 + s * p.2)) +
    b * ((q.2 : ℝ) / (1 + s * q.2)) = z 1 at hy
  let U : ℝ := 1 + s * (p.2 : ℝ)
  let V : ℝ := 1 + s * (q.2 : ℝ)
  let D : ℝ := 1 - s * z 1
  change 0 < U at hp
  change 0 < V at hq
  have hD : D = a / U + b / V := by
    unfold D
    rw [← hy]
    change 1 - s * (a * ((p.2 : ℝ) / U) + b * ((q.2 : ℝ) / V)) = _
    have hU : 1 - s * ((p.2 : ℝ) / U) = 1 / U := by
      field_simp [hp.ne']
      dsimp [U]
      ring
    have hV : 1 - s * ((q.2 : ℝ) / V) = 1 / V := by
      field_simp [hq.ne']
      dsimp [V]
      ring
    calc
      _ = a * (1 - s * ((p.2 : ℝ) / U)) + b * (1 - s * ((q.2 : ℝ) / V)) := by
        linarith [hab]
      _ = _ := by rw [hU, hV]; simp [div_eq_mul_inv]
  have hd : 0 < D := by
    rw [hD]
    by_cases hap : 0 < a
    · exact add_pos_of_pos_of_nonneg (div_pos hap hp) (div_nonneg hb hq.le)
    · exact add_pos_of_nonneg_of_pos (div_nonneg ha hp.le) (div_pos (by linarith) hq)
  refine ⟨hd, segment_of_weights (a / U / D) (b / V / D)
    (div_nonneg (div_nonneg ha hp.le) hd.le) (div_nonneg (div_nonneg hb hq.le) hd.le) ?_ ?_ ?_⟩
  · rw [← add_div, ← hD, div_self hd.ne']
  · change z 0 / D = (a / U / D) * (p.1 : ℝ) + (b / V / D) * q.1
    change a * ((p.1 : ℝ) / U) + b * ((q.1 : ℝ) / V) = z 0 at hx
    rw [← hx]
    ring
  · change z 1 / D = (a / U / D) * (p.2 : ℝ) + (b / V / D) * q.2
    change a * ((p.2 : ℝ) / U) + b * ((q.2 : ℝ) / V) = z 1 at hy
    rw [← hy]
    ring

private theorem warp_of_unwarp_eq {s : ℝ} {p : Point} {z : Plane}
    (hz : 1 - s * z 1 ≠ 0) (h : X55 s z = X10 p) : z = warp s p := by
  have hx := congrArg (fun v : Plane => v 0) h
  have hy := congrArg (fun v : Plane => v 1) h
  change z 0 / (1 - s * z 1) = (p.1 : ℝ) at hx
  change z 1 / (1 - s * z 1) = (p.2 : ℝ) at hy
  rw [div_eq_iff hz] at hx hy
  have hd : (1 - s * z 1) * (1 + s * (p.2 : ℝ)) = 1 := by nlinarith [congrArg (s * ·) hy]
  have hd' : 1 + s * (p.2 : ℝ) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hd
    norm_num at hd
  apply plane_ext
  · simp only [warp, actual_x]
    apply (eq_div_iff hd').mpr
    rw [hx, mul_assoc, hd, mul_one]
  · simp only [warp, actual_y]
    apply (eq_div_iff hd').mpr
    rw [hy, mul_assoc, hd, mul_one]

private theorem unwarp_on_axis {s t : ℝ} {z : Plane} (hz : z 1 = 0) :
    X55 s z = X55 t z := by simp [X55, hz]

private def X0 (j : Local) : Point :=
  ![(0,0),(1,-2),(2,-2),(4,-2),(2,-1),(5,-2),(6,-2),(9,-2),(7,-1),
    (1,2),(2,2),(4,2),(2,1),(5,2),(6,2),(9,2),(7,1),(10,0),
    (13,1),(11,2),(14,2),(15,2),(18,1),(16,2),(18,2),(19,2),
    (13,-1),(11,-2),(14,-2),(15,-2),(18,-1),(16,-2),(18,-2),(19,-2),
    (20,0),(22,2),(21,-2),(23,-2),(24,0)] j

private def X90 (h : ℤ) (p : Point) : Point := (h + p.1, p.2)

private def X1 (i : Fin 26) (j : Local) : Point :=
  X90 (24 * (i.val : ℤ)) (X0 j)

private def X94 (v : Line) : Point :=
  if h : v.val < 988 then
    X1 ⟨v.val / 38, by omega⟩ ⟨v.val % 38, by omega⟩
  else (624, 0)

private theorem linePoint_block (i : Fin 26) (j : Local) :
    X94 (block i j) = X1 i j := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hj' : j.val < 38
  · have hb : (block i j).val < 988 := by simp only [block]; omega
    rw [X94, dif_pos hb]
    congr 1
    · apply Fin.ext
      simp only [block]
      omega
    · apply Fin.ext
      simp only [block]
      omega
  · have hj38 : j = 38 := by apply Fin.ext; simpa using (show j.val = 38 by omega)
    subst j
    by_cases hi' : i.val < 25
    · have hb : (block i 38).val < 988 := by simp only [block]; omega
      have hdiv : (block i 38).val / 38 = i.val + 1 := by simp only [block]; omega
      have hmod : (block i 38).val % 38 = 0 := by simp only [block]; omega
      rw [X94, dif_pos hb]
      apply Prod.ext
      · simp only [X1, X90, hdiv]
        have e : (⟨(block i 38).val % 38, by omega⟩ : Local) = 0 := Fin.ext hmod
        rw [e]
        change 24 * ((i.val + 1 : ℕ) : ℤ) + 0 = 24 * (i.val : ℤ) + 24
        push_cast
        ring
      · change (X0 ⟨(block i 38).val % 38, by omega⟩).2 = (X0 38).2
        have e : (⟨(block i 38).val % 38, by omega⟩ : Local) = 0 := Fin.ext hmod
        rw [e]
        rfl
    · have hb : ¬ (block i 38).val < 988 := by simp only [block]; omega
      have hi25 : i = 25 := by apply Fin.ext; simpa using (show i.val = 25 by omega)
      subst i
      rfl

private def coord (k : Fin 2) (p : Point) : ℤ := if k = 0 then p.1 else p.2

private theorem coordinate_bounds {p q : Point} {z : Plane} (k : Fin 2)
    (hz : z ∈ segment ℝ (X10 p) (X10 q)) :
    ((min (coord k p) (coord k q) : ℤ) : ℝ) ≤ z k ∧ z k ≤ ((max (coord k p) (coord k q) : ℤ) : ℝ) := by
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hz
  have h := congrArg (fun v : Plane => v k) hz
  have hc (u : Point) : X10 u k = (coord k u : ℝ) := by fin_cases k <;> rfl
  change a * (X10 p k) + b * (X10 q k) = z k at h
  rw [hc, hc] at h
  have hp : ((min (coord k p) (coord k q) : ℤ) : ℝ) ≤ coord k p := Int.cast_le.mpr (min_le_left _ _)
  have hq : ((min (coord k p) (coord k q) : ℤ) : ℝ) ≤ coord k q := Int.cast_le.mpr (min_le_right _ _)
  have gp : (coord k p : ℝ) ≤ ((max (coord k p) (coord k q) : ℤ) : ℝ) := Int.cast_le.mpr (le_max_left _ _)
  have gq : (coord k q : ℝ) ≤ ((max (coord k p) (coord k q) : ℤ) : ℝ) := Int.cast_le.mpr (le_max_right _ _)
  constructor
  · linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb,
      congrArg (fun v : ℝ => v * ((min (coord k p) (coord k q) : ℤ) : ℝ)) hab]
  · linarith [mul_le_mul_of_nonneg_left gp ha, mul_le_mul_of_nonneg_left gq hb,
      congrArg (fun v : ℝ => v * ((max (coord k p) (coord k q) : ℤ) : ℝ)) hab]

private def strictAxis (a b c d : Point) : Prop :=
  ∃ k : Fin 2, max (coord k a) (coord k b) < min (coord k c) (coord k d)

private theorem strictAxis_separate {a b c d : Point} {z : Plane}
    (hgood : strictAxis a b c d)
    (h₁ : z ∈ segment ℝ (X10 a) (X10 b))
    (h₂ : z ∈ segment ℝ (X10 c) (X10 d)) : False := by
  obtain ⟨k, hk⟩ := hgood
  exact (not_le_of_gt (Int.cast_lt.mpr hk))
    ((coordinate_bounds k h₂).1.trans (coordinate_bounds k h₁).2)

private def X82 (a b c d : Point) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
  (a = c ∧ apart a b d) ∨ (a = d ∧ apart a b c) ∨
  (b = c ∧ apart b a d) ∨ (b = d ∧ apart b a c) ∨
  Y1 a b c d ∨ Y1 c d a b ∨
  strictAxis a b c d ∨ strictAxis c d a b

private instance (a b c d : Point) : Decidable (X82 a b c d) := by
  unfold X82 apart Y1 strictAxis
  infer_instance

private def shareEndpoint (z : Plane) (a b c d : Point) : Prop :=
  ∃ p : Point, (p = a ∨ p = b) ∧ (p = c ∨ p = d) ∧ z = X10 p

private theorem certify_edges {a b c d : Point} {z : Plane}
    (hc : X82 a b c d) (hne : ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c))
    (h₁ : z ∈ segment ℝ (X10 a) (X10 b))
    (h₂ : z ∈ segment ℝ (X10 c) (X10 d)) : shareEndpoint z a b c d := by
  rcases hc with hc | hc | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
    hc | hc | hc | hc
  · exact (hne.1 hc).elim
  · exact (hne.2 hc).elim
  · exact ⟨a, Or.inl rfl, Or.inl rfl, apart_meet hc h₁ h₂⟩
  · rw [segment_symm] at h₂
    exact ⟨a, Or.inl rfl, Or.inr rfl, apart_meet hc h₁ h₂⟩
  · rw [segment_symm] at h₁
    exact ⟨b, Or.inr rfl, Or.inl rfl, apart_meet hc h₁ h₂⟩
  · rw [segment_symm] at h₁ h₂
    exact ⟨b, Or.inr rfl, Or.inr rfl, apart_meet hc h₁ h₂⟩
  · exact (sameSide_separate hc h₁ h₂).elim
  · exact (sameSide_separate hc h₂ h₁).elim
  · exact (strictAxis_separate hc h₁ h₂).elim
  · exact (strictAxis_separate hc h₂ h₁).elim

private theorem local_pair_certificate :
    ∀ e ∈ X13, ∀ f ∈ X13,
      X82 (X0 e.1) (X0 e.2) (X0 f.1) (X0 f.2) := by
  have h : X13.all (fun e => X13.all (fun f =>
    decide (X82 (X0 e.1) (X0 e.2) (X0 f.1) (X0 f.2)))) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem point_x_interval (j : Local) :
    0 ≤ (X0 j).1 ∧ (X0 j).1 ≤ 24 := by
  have h : ∀ j : Local, 0 ≤ (X0 j).1 ∧ (X0 j).1 ≤ 24 := by decide
  exact h j

private theorem point_y_interval (j : Local) :
    -2 ≤ (X0 j).2 ∧ (X0 j).2 ≤ 2 := by
  have h : ∀ j : Local, -2 ≤ (X0 j).2 ∧ (X0 j).2 ≤ 2 := by decide
  exact h j

private theorem left_coordinate (j : Local) : (X0 j).1 = 0 ↔ j = 0 := by
  have h : ∀ j : Local, (X0 j).1 = 0 ↔ j = 0 := by decide
  exact h j

private theorem right_coordinate (j : Local) : (X0 j).1 = 24 ↔ j = 38 := by
  have h : ∀ j : Local, (X0 j).1 = 24 ↔ j = 38 := by decide
  exact h j

private theorem local_injective : Function.Injective X0 := by
  have h : ∀ i j : Local, X0 i = X0 j → i = j := by decide +kernel
  exact h

private theorem local_edge_dx :
    ∀ e ∈ X13, (X0 e.1).1 ≠ (X0 e.2).1 := by
  have h : X13.all (fun e => decide ((X0 e.1).1 ≠ (X0 e.2).1)) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem local_edge_y :
    ∀ e ∈ X13, (0 ≤ (X0 e.1).2 ∧ 0 ≤ (X0 e.2).2) ∨
      ((X0 e.1).2 ≤ 0 ∧ (X0 e.2).2 ≤ 0) := by
  have h : X13.all (fun e => decide (
    (0 ≤ (X0 e.1).2 ∧ 0 ≤ (X0 e.2).2) ∨
    ((X0 e.1).2 ≤ 0 ∧ (X0 e.2).2 ≤ 0))) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private def Y0 (a b p : Point) : Prop :=
  p = a ∨ p = b ∨ X98 a b p ≠ 0 ∨
    ∃ k : Fin 2, coord k p < min (coord k a) (coord k b) ∨
      max (coord k a) (coord k b) < coord k p

private instance (a b p : Point) : Decidable (Y0 a b p) := by
  unfold Y0
  infer_instance

private theorem local_point_cert :
    ∀ e ∈ X13, ∀ p : Local, Y0 (X0 e.1) (X0 e.2) (X0 p) := by
  have h : X13.all (fun e => (List.finRange 39).all (fun p =>
    decide (Y0 (X0 e.1) (X0 e.2) (X0 p)))) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, forall_true_left] using h

private theorem certify_point {a b p : Point} (h : Y0 a b p)
    (hm : X10 p ∈ segment ℝ (X10 a) (X10 b)) : p = a ∨ p = b := by
  rcases h with h | h | h | ⟨k, hk⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    apply h
    obtain ⟨t, _, _, hx, hy⟩ := point_on_segment hm
    change (p.1 : ℝ) = (a.1 : ℝ) + t * ((b.1 : ℝ) - a.1) at hx
    change (p.2 : ℝ) = (a.2 : ℝ) + t * ((b.2 : ℝ) - a.2) at hy
    have hdet : (X98 a b p : ℝ) = 0 := by
      simp only [X98, Int.cast_sub, Int.cast_mul]
      rw [hx, hy]
      ring
    exact_mod_cast hdet
  · obtain ⟨hl, hu⟩ := coordinate_bounds k hm
    have hcoord : X10 p k = (coord k p : ℝ) := by fin_cases k <;> rfl
    rw [hcoord] at hl hu
    rcases hk with hk | hk
    · exact (not_le_of_gt (Int.cast_lt.mpr hk) hl).elim
    · exact (not_le_of_gt (Int.cast_lt.mpr hk) hu).elim

private theorem point_of_x_eq {p q : Point} {z : Plane}
    (hneq : p.1 ≠ q.1) (hz : z ∈ segment ℝ (X10 p) (X10 q))
    (hx : z 0 = (p.1 : ℝ)) : z = X10 p := by
  obtain ⟨t, _, _, htx, hty⟩ := point_on_segment hz
  have hmul : t * ((q.1 : ℝ) - p.1) = 0 := by rw [hx] at htx; linarith
  have hd : (q.1 : ℝ) - p.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hneq.symm)
  have ht := (mul_eq_zero.mp hmul).resolve_right hd
  exact plane_ext hx (by simpa [X10, ht] using hty)

private theorem local_x_bounds (i : Fin 26) {a b : Local} {z : Plane}
    (h : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b))) :
    24 * (i.val : ℝ) ≤ z 0 ∧ z 0 ≤ 24 * (i.val : ℝ) + 24 := by
  have ⟨h₁, h₂⟩ := coordinate_bounds 0 h
  have ha := point_x_interval a
  have hb := point_x_interval b
  change ((min (24 * (i.val : ℤ) + (X0 a).1)
    (24 * (i.val : ℤ) + (X0 b).1) : ℤ) : ℝ) ≤ z 0 at h₁
  change z 0 ≤ ((max (24 * (i.val : ℤ) + (X0 a).1)
    (24 * (i.val : ℤ) + (X0 b).1) : ℤ) : ℝ) at h₂
  constructor
  · apply le_trans ?_ h₁
    have hlow : 24 * (i.val : ℤ) ≤ min (24 * (i.val : ℤ) + (X0 a).1)
        (24 * (i.val : ℤ) + (X0 b).1) := by omega
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      (Int.cast_le.mpr hlow : (_ : ℝ) ≤ _)
  · apply h₂.trans
    have hupp : max (24 * (i.val : ℤ) + (X0 a).1)
        (24 * (i.val : ℤ) + (X0 b).1) ≤ 24 * (i.val : ℤ) + 24 := by omega
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      (Int.cast_le.mpr hupp : (_ : ℝ) ≤ _)

private theorem basePoint_dx (i : Fin 26) {a b : Local}
    (h : (a,b) ∈ X13) : (X1 i a).1 ≠ (X1 i b).1 := by
  have hh := local_edge_dx (a,b) h
  change (X0 a).1 ≠ (X0 b).1 at hh
  simp [X1, X90, hh]

private theorem local_left_touch (i : Fin 26) {a b : Local} {z : Plane}
    (he : (a,b) ∈ X13)
    (hz : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b)))
    (hx : z 0 = 24 * (i.val : ℝ)) :
    (a = 0 ∨ b = 0) ∧ z = X10 (X1 i 0) := by
  have hl := (coordinate_bounds 0 hz).1
  change ((min (24 * (i.val : ℤ) + (X0 a).1)
    (24 * (i.val : ℤ) + (X0 b).1) : ℤ) : ℝ) ≤ z 0 at hl
  rw [hx] at hl
  have hl' : min (24 * (i.val : ℤ) + (X0 a).1)
    (24 * (i.val : ℤ) + (X0 b).1) ≤ 24 * (i.val : ℤ) := by
    apply (Int.cast_le (R := ℝ)).mp
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hl
  have ha := point_x_interval a
  have hb := point_x_interval b
  have heither : (X0 a).1 = 0 ∨ (X0 b).1 = 0 := by omega
  have ha' := (left_coordinate a).mp
  have hb' := (left_coordinate b).mp
  refine ⟨heither.imp ha' hb', ?_⟩
  rcases heither with ha0 | hb0
  · have hpt : z 0 = ((X1 i a).1 : ℝ) := by
      change z 0 = ((24 * (i.val : ℤ) + (X0 a).1 : ℤ) : ℝ)
      rw [ha0]; simpa using hx
    rw [← ha' ha0]
    exact point_of_x_eq (basePoint_dx i he) hz hpt
  · have hpt : z 0 = ((X1 i b).1 : ℝ) := by
      change z 0 = ((24 * (i.val : ℤ) + (X0 b).1 : ℤ) : ℝ)
      rw [hb0]; simpa using hx
    rw [segment_symm] at hz
    rw [← hb' hb0]
    exact point_of_x_eq (basePoint_dx i he).symm hz hpt

private theorem local_right_touch (i : Fin 26) {a b : Local} {z : Plane}
    (he : (a,b) ∈ X13)
    (hz : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b)))
    (hx : z 0 = 24 * (i.val : ℝ) + 24) :
    (a = 38 ∨ b = 38) ∧ z = X10 (X1 i 38) := by
  have hu := (coordinate_bounds 0 hz).2
  change z 0 ≤ ((max (24 * (i.val : ℤ) + (X0 a).1)
    (24 * (i.val : ℤ) + (X0 b).1) : ℤ) : ℝ) at hu
  rw [hx] at hu
  have hu' : 24 * (i.val : ℤ) + 24 ≤ max (24 * (i.val : ℤ) + (X0 a).1)
    (24 * (i.val : ℤ) + (X0 b).1) := by
    apply (Int.cast_le (R := ℝ)).mp
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hu
  have ha := point_x_interval a
  have hb := point_x_interval b
  have heither : (X0 a).1 = 24 ∨ (X0 b).1 = 24 := by omega
  have ha' := (right_coordinate a).mp
  have hb' := (right_coordinate b).mp
  refine ⟨heither.imp ha' hb', ?_⟩
  rcases heither with ha24 | hb24
  · have hpt : z 0 = ((X1 i a).1 : ℝ) := by
      change z 0 = ((24 * (i.val : ℤ) + (X0 a).1 : ℤ) : ℝ)
      rw [ha24]; simpa using hx
    rw [← ha' ha24]
    exact point_of_x_eq (basePoint_dx i he) hz hpt
  · have hpt : z 0 = ((X1 i b).1 : ℝ) := by
      change z 0 = ((24 * (i.val : ℤ) + (X0 b).1 : ℤ) : ℝ)
      rw [hb24]; simpa using hx
    rw [segment_symm] at hz
    rw [← hb' hb24]
    exact point_of_x_eq (basePoint_dx i he).symm hz hpt

private theorem basePoint_euclid (i : Fin 26) (j : Local) :
    X10 (X1 i j) = X72 (24 * (i.val : ℝ)) 0 + X10 (X0 j) := by
  apply plane_ext
  · change ((24 * (i.val : ℤ) + (X0 j).1 : ℤ) : ℝ) =
      24 * (i.val : ℝ) + (X0 j).1
    push_cast
    norm_num
  · change ((X0 j).2 : ℝ) = 0 + (X0 j).2
    ring

private theorem unshift_segment (i : Fin 26) {a b : Local} {z : Plane}
    (h : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b))) :
    z - X72 (24 * (i.val : ℝ)) 0 ∈ segment ℝ (X10 (X0 a)) (X10 (X0 b)) := by
  rw [basePoint_euclid, basePoint_euclid] at h
  apply (mem_segment_translate ℝ (X72 (24 * (i.val : ℝ)) 0)).mp
  rwa [show X72 (24 * (i.val : ℝ)) 0 + (z - X72 (24 * (i.val : ℝ)) 0) = z by abel]

private theorem basePoint_bounds (i : Fin 26) (a : Local) :
    24 * (i.val : ℤ) ≤ (X1 i a).1 ∧ (X1 i a).1 ≤ 24 * (i.val : ℤ) + 24 := by
  have h := point_x_interval a
  change 24 * (i.val : ℤ) ≤ 24 * (i.val : ℤ) + (X0 a).1 ∧ _
  change _ ∧ 24 * (i.val : ℤ) + (X0 a).1 ≤ 24 * (i.val : ℤ) + 24
  omega

private theorem adjacent_block_endpoint (i j : Fin 26) (h : j.val = i.val + 1) :
    X9 i 38 = X9 j 0 := by
  apply congrArg Sum.inr
  apply Fin.ext
  change 38 * i.val + 38 = 38 * j.val + 0
  omega

private theorem basePoint_inj {i j : Fin 26} {a b : Local}
    (h : X1 i a = X1 j b) : X9 i a = X9 j b := by
  have hx := congrArg Prod.fst h
  have ⟨hal, har⟩ := basePoint_bounds i a
  have ⟨hbl, hbr⟩ := basePoint_bounds j b
  change 24 * (i.val : ℤ) ≤ 24 * (i.val : ℤ) + (X0 a).1 at hal
  change 24 * (i.val : ℤ) + (X0 a).1 ≤ 24 * (i.val : ℤ) + 24 at har
  change 24 * (j.val : ℤ) ≤ 24 * (j.val : ℤ) + (X0 b).1 at hbl
  change 24 * (j.val : ℤ) + (X0 b).1 ≤ 24 * (j.val : ℤ) + 24 at hbr
  change 24 * (i.val : ℤ) + (X0 a).1 =
    24 * (j.val : ℤ) + (X0 b).1 at hx
  by_cases hij : i = j
  · subst j
    have hp : X0 a = X0 b := by
      apply Prod.ext
      · change 24 * (i.val : ℤ) + (X0 a).1 =
          24 * (i.val : ℤ) + (X0 b).1 at hx
        omega
      · have hy := congrArg Prod.snd h
        exact hy
    rw [local_injective hp]
  · have hval : i.val ≠ j.val := fun he => hij (Fin.ext he)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hj : j.val = i.val + 1 := by omega
      have ha : (X0 a).1 = 24 := by
        change 24 * (i.val : ℤ) + (X0 a).1 =
          24 * (j.val : ℤ) + (X0 b).1 at hx
        have hb := point_x_interval b
        omega
      have hb : (X0 b).1 = 0 := by
        change 24 * (i.val : ℤ) + (X0 a).1 =
          24 * (j.val : ℤ) + (X0 b).1 at hx
        omega
      rw [(right_coordinate a).mp ha, (left_coordinate b).mp hb]
      exact adjacent_block_endpoint i j hj
    · have hi : i.val = j.val + 1 := by omega
      have hb : (X0 b).1 = 24 := by
        change 24 * (i.val : ℤ) + (X0 a).1 =
          24 * (j.val : ℤ) + (X0 b).1 at hx
        have ha := point_x_interval a
        omega
      have ha : (X0 a).1 = 0 := by
        change 24 * (i.val : ℤ) + (X0 a).1 =
          24 * (j.val : ℤ) + (X0 b).1 at hx
        omega
      rw [(left_coordinate a).mp ha, (right_coordinate b).mp hb]
      exact (adjacent_block_endpoint j i hi).symm

private theorem every_line_point (v : Line) : ∃ i j, block i j = v := by
  by_cases hv : v.val < 988
  · refine ⟨⟨v.val / 38, by omega⟩, ⟨v.val % 38, by omega⟩, ?_⟩
    exact Fin.ext (by change 38 * (v.val / 38) + v.val % 38 = v.val; omega)
  · exact ⟨25, 38, Fin.ext (by change 988 = v.val; have := v.isLt; omega)⟩

private theorem local_intersection_ordered {i j : Fin 26} {a b c d : Local} {z : Plane}
    (hij : i.val < j.val) (he : (a,b) ∈ X13) (hf : (c,d) ∈ X13)
    (ha : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b)))
    (hb : z ∈ segment ℝ (X10 (X1 j c)) (X10 (X1 j d))) :
    (a = 38 ∨ b = 38) ∧ (c = 0 ∨ d = 0) ∧ i.val + 1 = j.val ∧ z = X10 (X1 i 38) := by
  have h₁ := (local_x_bounds i ha).2
  have h₂ := (local_x_bounds j hb).1
  have hn : i.val + 1 ≤ j.val := by omega
  have hn' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hn
  have hxi : z 0 = 24 * (i.val : ℝ) + 24 := by linarith
  have hxj : z 0 = 24 * (j.val : ℝ) := by linarith
  have hc : (i.val : ℝ) + 1 = (j.val : ℝ) := by linarith
  have hval : i.val + 1 = j.val := by exact_mod_cast hc
  have hui := local_right_touch i he ha hxi
  have huj := local_left_touch j hf hb hxj
  exact ⟨hui.1, huj.1, hval, hui.2⟩

private theorem local_point_on_edge {i j : Fin 26} {a b c : Local}
    (he : (a,b) ∈ X13)
    (h : X10 (X1 j c) ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b))) :
    X9 j c = X9 i a ∨ X9 j c = X9 i b := by
  by_cases hij : i = j
  · subst j
    have ht := unshift_segment i h
    rw [basePoint_euclid] at ht
    rw [add_sub_cancel_left] at ht
    rcases certify_point (local_point_cert (a,b) he c) ht with hold | hold
    · exact Or.inl (congrArg (X9 i) (local_injective hold))
    · exact Or.inr (congrArg (X9 i) (local_injective hold))
  · have hn : i.val ≠ j.val := fun hs => hij (Fin.ext hs)
    have ⟨ha, hb⟩ := local_x_bounds i h
    have ⟨hc, hd⟩ := basePoint_bounds j c
    have hc' : 24 * (j.val : ℝ) ≤ ((X1 j c).1 : ℝ) := by exact_mod_cast hc
    have hd' : ((X1 j c).1 : ℝ) ≤ 24 * (j.val : ℝ) + 24 := by exact_mod_cast hd
    change 24 * (i.val : ℝ) ≤ ((X1 j c).1 : ℝ) at ha
    change ((X1 j c).1 : ℝ) ≤ 24 * (i.val : ℝ) + 24 at hb
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have ht : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      have hxe : (X10 (X1 j c)) 0 = 24 * (i.val : ℝ) + 24 := by
        change ((X1 j c).1 : ℝ) = _
        linarith
      obtain ⟨ha', hb'⟩ := local_right_touch i he h hxe
      have hbase := basePoint_inj (euclid_injective hb')
      rcases ha' with ha' | hb'
      · exact Or.inl (by rw [ha']; exact hbase)
      · exact Or.inr (by rw [hb']; exact hbase)
    · have ht : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
        exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      have hxe : (X10 (X1 j c)) 0 = 24 * (i.val : ℝ) := by
        change ((X1 j c).1 : ℝ) = _
        linarith
      obtain ⟨ha', hb'⟩ := local_left_touch i he h hxe
      have hbase := basePoint_inj (euclid_injective hb')
      rcases ha' with ha' | hb'
      · exact Or.inl (by rw [ha']; exact hbase)
      · exact Or.inr (by rw [hb']; exact hbase)

private theorem local_intersection {i j : Fin 26} {a b c d : Local} {z : Plane}
    (he : (a,b) ∈ X13) (hf : (c,d) ∈ X13)
    (hne : s(X9 i a, X9 i b) ≠ s(X9 j c, X9 j d))
    (ha : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b)))
    (hb : z ∈ segment ℝ (X10 (X1 j c)) (X10 (X1 j d))) :
    ∃ p : Local, (p = a ∨ p = b) ∧ (X9 i p = X9 j c ∨ X9 i p = X9 j d) ∧
      z = X10 (X1 i p) := by
  by_cases hij : i = j
  · subst j
    have h₀ : ¬ (X0 a = X0 c ∧ X0 b = X0 d) := by
      intro ⟨h₁,h₂⟩
      exact hne (by rw [local_injective h₁, local_injective h₂])
    have h₁ : ¬ (X0 a = X0 d ∧ X0 b = X0 c) := by
      intro ⟨h₁,h₂⟩
      exact hne (by rw [local_injective h₁, local_injective h₂, Sym2.eq_swap])
    obtain ⟨p, hpab, hpcd, hEq⟩ :=
      certify_edges (local_pair_certificate (a,b) he (c,d) hf) ⟨h₀,h₁⟩
        (unshift_segment i ha) (unshift_segment i hb)
    have solve (u : Local) (hu : p = X0 u) :
        (X9 i u = X9 i c ∨ X9 i u = X9 i d) ∧
          z = X10 (X1 i u) := by
      rw [hu] at hpcd hEq
      refine ⟨hpcd.imp (fun h => congrArg (X9 i) (local_injective h))
        (fun h => congrArg (X9 i) (local_injective h)), ?_⟩
      rw [basePoint_euclid, ← hEq]
      abel
    rcases hpab with hp | hp
    · exact ⟨a, Or.inl rfl, (solve a hp).1, (solve a hp).2⟩
    · exact ⟨b, Or.inr rfl, (solve b hp).1, (solve b hp).2⟩
  · have hn : i.val ≠ j.val := fun hs => hij (Fin.ext hs)
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · obtain ⟨hs, ht, hi, hz⟩ := local_intersection_ordered hlt he hf ha hb
      have hh := adjacent_block_endpoint i j hi.symm
      refine ⟨38, hs.imp Eq.symm Eq.symm, ?_, hz⟩
      rcases ht with ht | ht
      · exact Or.inl (by rw [ht]; exact hh)
      · exact Or.inr (by rw [ht]; exact hh)
    · obtain ⟨hs, ht, hi, hz⟩ := local_intersection_ordered hgt hf he hb ha
      have hh := adjacent_block_endpoint j i hi.symm
      refine ⟨0, ht.imp Eq.symm Eq.symm, ?_, ?_⟩
      · rcases hs with hs | hs
        · exact Or.inl (by rw [hs]; exact hh.symm)
        · exact Or.inr (by rw [hs]; exact hh.symm)
      · rw [hz, ← linePoint_block, ← linePoint_block]
        exact congrArg (X10 ∘ X94) (Sum.inr.inj hh)

private theorem upper_point (j : Local) (hj : j ∈ upper) :
    (X0 j).2 = 0 ∨ (X0 j).2 = 2 := by
  have h : ∀ j ∈ upper, (X0 j).2 = 0 ∨ (X0 j).2 = 2 := by decide
  exact h j hj

private theorem lower_point (j : Local) (hj : j ∈ lower) :
    (X0 j).2 = 0 ∨ (X0 j).2 = -2 := by
  have h : ∀ j ∈ lower, (X0 j).2 = 0 ∨ (X0 j).2 = -2 := by decide
  exact h j hj

private theorem upper_unique :
    ∀ a ∈ upper, ∀ b ∈ upper, (X0 a).1 = (X0 b).1 → a = b := by decide +kernel

private theorem lower_unique :
    ∀ a ∈ lower, ∀ b ∈ lower, (X0 a).1 = (X0 b).1 → a = b := by decide +kernel

private theorem local_cut :
    ∀ p : Local, (X0 p).2 = 0 → ∀ e ∈ X13,
      (X0 p).1 ≤ min (X0 e.1).1 (X0 e.2).1 ∨
      max (X0 e.1).1 (X0 e.2).1 ≤ (X0 p).1 := by
  have h : (List.finRange 39).all (fun p => X13.all (fun e => decide (
      (X0 p).2 = 0 →
      (X0 p).1 ≤ min (X0 e.1).1 (X0 e.2).1 ∨
      max (X0 e.1).1 (X0 e.2).1 ≤ (X0 p).1))) = true := by
    decide +kernel
  have hh := h
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, forall_true_left] at hh
  exact fun p hp e he => hh p e he hp

private theorem local_y_bounds (i : Fin 26) {a b : Local} {z : Plane}
    (h : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b))) :
    -2 ≤ z 1 ∧ z 1 ≤ 2 := by
  obtain ⟨hl, hu⟩ := coordinate_bounds 1 h
  have ha := point_y_interval a
  have hb := point_y_interval b
  change ((min (X0 a).2 (X0 b).2 : ℤ) : ℝ) ≤ z 1 at hl
  change z 1 ≤ ((max (X0 a).2 (X0 b).2 : ℤ) : ℝ) at hu
  have hlo : (-2 : ℤ) ≤ min (X0 a).2 (X0 b).2 := by omega
  have hhi : max (X0 a).2 (X0 b).2 ≤ 2 := by omega
  exact ⟨le_trans (by simpa only [Int.cast_neg, Int.cast_ofNat] using
    (Int.cast_le.mpr hlo : (_ : ℝ) ≤ _)) hl,
    hu.trans (by simpa only [Int.cast_ofNat] using (Int.cast_le.mpr hhi : (_ : ℝ) ≤ _))⟩

private theorem cut_x_bounds {i j : Fin 26} {a b c : Local}
    (he : (a,b) ∈ X13) (hc : (X0 c).2 = 0) :
    (X1 j c).1 ≤ min (X1 i a).1 (X1 i b).1 ∨
      max (X1 i a).1 (X1 i b).1 ≤ (X1 j c).1 := by
  by_cases h : i = j
  · subst j
    have hh := local_cut c hc (a,b) he
    unfold X1 X90
    dsimp at *
    omega
  · have hn : i.val ≠ j.val := fun hs => h (Fin.ext hs)
    have ⟨hal, har⟩ := basePoint_bounds i a
    have ⟨hbl, hbr⟩ := basePoint_bounds i b
    have ⟨hcl, hcr⟩ := basePoint_bounds j c
    omega

private theorem old_cut_touch {i j : Fin 26} {a b c : Local} {z : Plane}
    (he : (a,b) ∈ X13) (hc : (X0 c).2 = 0)
    (hz : z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b)))
    (hx : z 0 = ((X1 j c).1 : ℝ)) :
    ∃ p : Local, (p = a ∨ p = b) ∧ z = X10 (X1 i p) := by
  have hh := cut_x_bounds (i := i) (j := j) he hc
  have ⟨hl, hu⟩ := coordinate_bounds 0 hz
  change ((min (X1 i a).1 (X1 i b).1 : ℤ) : ℝ) ≤ z 0 at hl
  change z 0 ≤ ((max (X1 i a).1 (X1 i b).1 : ℤ) : ℝ) at hu
  rw [hx] at hl hu
  have hl' : min (X1 i a).1 (X1 i b).1 ≤ (X1 j c).1 := Int.cast_le.mp hl
  have hu' : (X1 j c).1 ≤ max (X1 i a).1 (X1 i b).1 := Int.cast_le.mp hu
  have heither : (X1 j c).1 = (X1 i a).1 ∨
      (X1 j c).1 = (X1 i b).1 := by omega
  rcases heither with hal | hbl
  · rw [hal] at hx
    exact ⟨a, Or.inl rfl, point_of_x_eq (basePoint_dx i he) hz hx⟩
  · rw [hbl] at hx
    rw [segment_symm] at hz
    exact ⟨b, Or.inr rfl, point_of_x_eq (basePoint_dx i he).symm hz hx⟩

private def X88 (s : ℝ) : Prop := s = 1 ∨ s = -1

private theorem sign_sq {s : ℝ} (hs : X88 s) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private def projected (p : Point) : Plane :=
  if p.2 < 0 then warp (-1) p else warp 1 p

private theorem projection_sign {s : ℝ} {p : Point} (hs : X88 s)
    (hp : 0 ≤ s * (p.2 : ℝ)) : projected p = warp s p := by
  rcases hs with rfl | rfl
  · have h : ¬ p.2 < 0 := by
      have h' : (0 : ℝ) ≤ p.2 := by simpa using hp
      exact not_lt_of_ge (by exact_mod_cast h')
    simp [projected, h]
  · have hh : (p.2 : ℝ) ≤ 0 := by linarith
    have h : p.2 ≤ 0 := by exact_mod_cast hh
    rcases lt_or_eq_of_le h with h | h
    · simp [projected, h]
    · simp [projected, warp, h]

private theorem project_unwarp (p : Point) {s : ℝ} (hp : 0 < 1 + s * (p.2 : ℝ)) :
    X55 s (warp s p) = X10 p := by
  have hpos : 1 - s * ((p.2 : ℝ) / (1 + s * p.2)) = 1 / (1 + s * p.2) := by
    field_simp [hp.ne']
    ring
  apply plane_ext <;> simp only [X55, warp, X10, actual_x, actual_y, hpos] <;>
    rw [div_div_eq_mul_div] <;> simp [hp.ne']

private def place : X42 → Plane
  | .inl h => X72 0 (if h = 0 then 1 else -1)
  | .inr v => projected (X94 v)

private theorem place_atBlock (i : Fin 26) (j : Local) :
    place (X9 i j) = projected (X1 i j) := by
  simp [place, X9, linePoint_block]

private theorem segment_half_plane {p q z : Plane} {s : ℝ}
    (hp : 0 ≤ s * p 1) (hq : 0 ≤ s * q 1)
    (hz : z ∈ segment ℝ p q) : 0 ≤ s * z 1 := by
  obtain ⟨a,b,ha,hb,_,he⟩ := hz
  have hy := congrArg (fun v : Plane => v 1) he
  change a * p 1 + b * q 1 = z 1 at hy
  rw [← hy]
  calc
    0 ≤ a * (s * p 1) + b * (s * q 1) :=
      add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
    _ = _ := by ring

private theorem warp_sign {s : ℝ} {p : Point} (hp : 0 ≤ s * (p.2 : ℝ)) :
    0 ≤ s * warp s p 1 := by
  change 0 ≤ s * ((p.2 : ℝ) / (1 + s * p.2))
  rw [← mul_div_assoc]
  exact div_nonneg hp (by linarith)

private theorem warp_lt_hub {s : ℝ} {p : Point} (hp : 0 ≤ s * (p.2 : ℝ)) :
    s * warp s p 1 < 1 := by
  change s * ((p.2 : ℝ) / (1 + s * p.2)) < 1
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

private theorem projected_local_edge {i : Fin 26} {a b : Local} {z : Plane}
    (he : (a,b) ∈ X13) (hz : z ∈ segment ℝ (place (X9 i a)) (place (X9 i b))) :
    ∃ s : ℝ, X88 s ∧ 0 ≤ s * z 1 ∧ 0 < 1 - s * z 1 ∧
      X55 s z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b)) := by
  have choose (s : ℝ) (hs : X88 s) (ha : 0 ≤ s * ((X1 i a).2 : ℝ))
      (hb : 0 ≤ s * ((X1 i b).2 : ℝ)) :
      X88 s ∧ 0 ≤ s * z 1 ∧ 0 < 1 - s * z 1 ∧
        X55 s z ∈ segment ℝ (X10 (X1 i a)) (X10 (X1 i b)) := by
    rw [place_atBlock, place_atBlock, projection_sign hs ha, projection_sign hs hb] at hz
    have hs' := segment_half_plane (warp_sign ha) (warp_sign hb) hz
    exact ⟨hs, hs', unwarp_segment (by linarith) (by linarith) hz⟩
  rcases local_edge_y (a,b) he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨1, choose 1 (Or.inl rfl) (by simpa [X1, X90] using (show (0 : ℝ) ≤ (X0 a).2 by exact_mod_cast ha))
      (by simpa [X1, X90] using (show (0 : ℝ) ≤ (X0 b).2 by exact_mod_cast hb))⟩
  · exact ⟨-1, choose (-1) (Or.inr rfl)
      (by simpa [X1, X90] using neg_nonneg.mpr (show ((X0 a).2 : ℝ) ≤ 0 from by exact_mod_cast ha))
      (by simpa [X1, X90] using neg_nonneg.mpr (show ((X0 b).2 : ℝ) ≤ 0 from by exact_mod_cast hb))⟩

private theorem normalize_compatible {s t : ℝ} {z : Plane} (hs : X88 s) (ht : X88 t)
    (h₁ : 0 ≤ s * z 1) (h₂ : 0 ≤ t * z 1) :
    X55 s z = X55 t z := by
  by_cases hh : s = t
  · rw [hh]
  · apply unwarp_on_axis
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact (hh (hs.trans ht.symm)).elim
    · rw [hs, one_mul] at h₁
      rw [ht, neg_one_mul] at h₂
      linarith
    · rw [hs, neg_one_mul] at h₁
      rw [ht, one_mul] at h₂
      linarith
    · exact (hh (hs.trans ht.symm)).elim

private theorem projected_eq_of_unwarp {s : ℝ} {p : Point} {z : Plane}
    (hs : X88 s) (hz : 0 < 1 - s * z 1) (hside : 0 ≤ s * z 1)
    (he : X55 s z = X10 p) : z = projected p := by
  have h := congrArg (fun v : Plane => v 1) he
  change z 1 / (1 - s * z 1) = (p.2 : ℝ) at h
  have hnonneg : 0 ≤ s * (p.2 : ℝ) := by
    rw [← h, ← mul_div_assoc]
    exact div_nonneg hside hz.le
  rw [projection_sign hs hnonneg]
  exact warp_of_unwarp_eq hz.ne' he

private theorem projected_local_intersection {i j : Fin 26} {a b c d : Local} {z : Plane}
    (he : (a,b) ∈ X13) (hf : (c,d) ∈ X13)
    (hne : s(X9 i a, X9 i b) ≠ s(X9 j c, X9 j d))
    (ha : z ∈ segment ℝ (place (X9 i a)) (place (X9 i b)))
    (hb : z ∈ segment ℝ (place (X9 j c)) (place (X9 j d))) :
    ∃ p : X42, (p = X9 i a ∨ p = X9 i b) ∧
      (p = X9 j c ∨ p = X9 j d) ∧ z = place p := by
  obtain ⟨s, hs, hside, hd, h₁⟩ := projected_local_edge he ha
  obtain ⟨t, ht, hside', _, h₂⟩ := projected_local_edge hf hb
  rw [← normalize_compatible hs ht hside hside'] at h₂
  obtain ⟨p, hpab, hpcd, hp⟩ := local_intersection he hf hne h₁ h₂
  refine ⟨X9 i p, hpab.imp (congrArg (X9 i)) (congrArg (X9 i)), hpcd, ?_⟩
  rw [place_atBlock]
  exact projected_eq_of_unwarp hs hd hside hp

private theorem cut_x_unique :
    ∀ a b : Local, (X0 a).2 = 0 → (X0 a).1 = (X0 b).1 → a = b := by
  have h : (List.finRange 39).all (fun a => (List.finRange 39).all (fun b =>
    decide ((X0 a).2 = 0 → (X0 a).1 = (X0 b).1 → a = b))) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, forall_true_left] using h

private theorem base_x_eq_of_local_x_eq {i j : Fin 26} {a b : Local}
    (h : (X1 i a).1 = (X1 j b).1)
    (hlocal : (X0 a).1 = (X0 b).1 → a = b) :
    X9 i a = X9 j b := by
  by_cases hh : i = j
  · subst j
    apply congrArg (X9 i)
    apply hlocal
    change 24 * (i.val : ℤ) + (X0 a).1 = 24 * (i.val : ℤ) + (X0 b).1 at h
    omega
  · apply basePoint_inj
    refine Prod.ext h ?_
    have ⟨hal, har⟩ := basePoint_bounds i a
    have ⟨hbl, hbr⟩ := basePoint_bounds j b
    have hn : i.val ≠ j.val := fun e => hh (Fin.ext e)
    have ha := point_x_interval a
    have hb := point_x_interval b
    change 24 * (i.val : ℤ) + (X0 a).1 = 24 * (j.val : ℤ) + (X0 b).1 at h
    change 24 * (i.val : ℤ) ≤ 24 * (i.val : ℤ) + (X0 a).1 at hal
    change 24 * (i.val : ℤ) + (X0 a).1 ≤ 24 * (i.val : ℤ) + 24 at har
    change 24 * (j.val : ℤ) ≤ 24 * (j.val : ℤ) + (X0 b).1 at hbl
    change 24 * (j.val : ℤ) + (X0 b).1 ≤ 24 * (j.val : ℤ) + 24 at hbr
    change (X0 a).2 = (X0 b).2
    rcases lt_or_gt_of_ne hn with hn | hn
    · rw [(right_coordinate a).mp (by omega), (left_coordinate b).mp (by omega)]
      rfl
    · rw [(left_coordinate a).mp (by omega), (right_coordinate b).mp (by omega)]
      rfl

private def X39 (h : Fin 2) : ℝ := if h = 0 then 1 else -1

private def X38 (h : Fin 2) (j : Local) : Prop :=
  if h = 0 then j ∈ upper else j ∈ lower

private theorem hub_sign (h : Fin 2) : X88 (X39 h) := by
  fin_cases h <;> simp [X39, X88]

private theorem place_hub (h : Fin 2) : place (hub h) = X72 0 (X39 h) := rfl

private theorem boundary_pos {h : Fin 2} {n : Fin 26} {j : Local}
    (hb : X38 h j) : 0 ≤ X39 h * ((X1 n j).2 : ℝ) := by
  fin_cases h
  · have hb' : j ∈ upper := by simpa [X38] using hb
    rcases upper_point j hb' with h | h <;> simp [X39, X1, X90, h]
  · have hb' : j ∈ lower := by simpa [X38] using hb
    rcases lower_point j hb' with h | h <;> simp [X39, X1, X90, h]

private theorem boundary_height {h : Fin 2} {n : Fin 26} {j : Local}
    (hb : X38 h j) : (X0 j).2 = 0 ∨ X39 h * ((X1 n j).2 : ℝ) = 2 := by
  fin_cases h
  · have hb' : j ∈ upper := by simpa [X38] using hb
    exact (upper_point j hb').imp id (fun h => by simp [X39, X1, X90, h])
  · have hb' : j ∈ lower := by simpa [X38] using hb
    exact (lower_point j hb').imp id (fun h => by simp [X39, X1, X90, h])

private theorem boundary_x_eq {h : Fin 2} {i j : Fin 26} {a b : Local}
    (ha : X38 h a) (hb : X38 h b) (hx : (X1 i a).1 = (X1 j b).1) :
    X9 i a = X9 j b := by
  apply base_x_eq_of_local_x_eq hx
  fin_cases h
  · exact upper_unique a (by simpa [X38] using ha) b (by simpa [X38] using hb)
  · exact lower_unique a (by simpa [X38] using ha) b (by simpa [X38] using hb)

private theorem ray_half_plane {s : ℝ} {p : Point} {z : Plane}
    (hs : X88 s) (hp : 0 ≤ s * (p.2 : ℝ))
    (hz : z ∈ segment ℝ (warp s p) (X72 0 s)) : 0 ≤ s * z 1 := by
  refine segment_half_plane (warp_sign hp) ?_ hz
  change 0 ≤ s * s
  rw [sign_sq hs]
  exact zero_le_one

private theorem ray_coordinates {s : ℝ} {p : Point} {z : Plane}
    (hs : X88 s) (hp : 0 ≤ s * (p.2 : ℝ))
    (hz : z ∈ segment ℝ (warp s p) (X72 0 s)) :
    z = X72 0 s ∨
      (0 < 1 - s * z 1 ∧ (X55 s z) 0 = p.1 ∧ s * (p.2 : ℝ) ≤ s * (X55 s z) 1) := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hz
  have hx := congrArg (fun v : Plane => v 0) he
  have hy := congrArg (fun v : Plane => v 1) he
  change a * ((p.1 : ℝ) / (1 + s * p.2)) + b * 0 = z 0 at hx
  change a * ((p.2 : ℝ) / (1 + s * p.2)) + b * s = z 1 at hy
  by_cases h0 : a = 0
  · have h1 : b = 1 := by linarith
    exact Or.inl (plane_ext (by simpa [h0] using hx.symm) (by simpa [h0,h1] using hy.symm))
  · let U : ℝ := 1 + s * (p.2 : ℝ)
    let D : ℝ := 1 - s * z 1
    have hu : 0 < U := by dsimp [U]; linarith
    have hnorm : 1 - s * ((p.2 : ℝ) / U) = 1 / U := by
      field_simp [hu.ne']
      dsimp [U]
      ring
    have hd : D = a / U := by
      change 1 - s * z 1 = _
      rw [← hy]
      change 1 - s * (a * ((p.2 : ℝ) / U) + b * s) = _
      calc
        _ = a * (1 - s * ((p.2 : ℝ) / U)) := by
          nlinarith [congrArg (b * ·) (sign_sq hs)]
        _ = _ := by rw [hnorm]; ring
    have hD : 0 < D := by
      rw [hd]
      exact div_pos (lt_of_le_of_ne ha (Ne.symm h0)) hu
    right
    refine ⟨hD, ?_, ?_⟩
    · change z 0 / D = _
      apply (div_eq_iff hD.ne').mpr
      rw [hd, ← hx]
      change a * ((p.1 : ℝ) / U) + b * 0 = _
      ring
    · change _ ≤ s * (z 1 / D)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hD).mpr
      calc
        s * (p.2 : ℝ) * D = s * (a * ((p.2 : ℝ) / U)) := by rw [hd]; ring
        _ ≤ s * (a * ((p.2 : ℝ) / U)) + b := by linarith
        _ = s * z 1 := by
          rw [← hy]
          change _ = s * (a * ((p.2 : ℝ) / U) + b * s)
          nlinarith [congrArg (b * ·) (sign_sq hs)]

private theorem boundary_ray {h : Fin 2} {i : Fin 26} {j : Local} {z : Plane}
    (hj : X38 h j)
    (hz : z ∈ segment ℝ (place (hub h)) (place (X9 i j))) :
    0 ≤ X39 h * z 1 ∧
    (z = place (hub h) ∨ (0 < 1 - X39 h * z 1 ∧
      (X55 (X39 h) z) 0 = (X1 i j).1 ∧
      X39 h * ((X1 i j).2 : ℝ) ≤ X39 h * (X55 (X39 h) z) 1)) := by
  have hp := boundary_pos (n := i) hj
  rw [segment_symm, place_hub, place_atBlock, projection_sign (hub_sign h) hp] at hz
  exact ⟨ray_half_plane (hub_sign h) hp hz, ray_coordinates (hub_sign h) hp hz⟩

private theorem cast_x_eq {a b : Point} (h : (a.1 : ℝ) = (b.1 : ℝ)) : a.1 = b.1 :=
  Int.cast_injective h

private theorem local_ray_intersection {i j : Fin 26} {a b c : Local} {h : Fin 2} {z : Plane}
    (he : (a,b) ∈ X13) (hc : X38 h c)
    (h₁ : z ∈ segment ℝ (place (X9 i a)) (place (X9 i b)))
    (h₂ : z ∈ segment ℝ (place (hub h)) (place (X9 j c))) :
    ∃ p : X42, (p = X9 i a ∨ p = X9 i b) ∧
      (p = hub h ∨ p = X9 j c) ∧ z = place p := by
  obtain ⟨s, hs, hside, hden, hOld⟩ := projected_local_edge he h₁
  obtain ⟨hside', hhub | ⟨hd, hx, hy⟩⟩ := boundary_ray hc h₂
  · rw [hhub, place_hub] at hside hden
    change 0 ≤ s * X39 h at hside
    change 0 < 1 - s * X39 h at hden
    have hh := hub_sign h
    rcases hs with rfl | rfl <;> rcases hh with hh | hh <;>
      rw [hh] at hside hden
    all_goals norm_num at hside
    all_goals norm_num at hden
  · rw [normalize_compatible hs (hub_sign h) hside hside'] at hOld
    have hEq : X55 (X39 h) z = X10 (X1 j c) := by
      rcases boundary_height (n := j) hc with hcut | houter
      · obtain ⟨u, _, hu⟩ := old_cut_touch he hcut hOld hx
        have heqX : ((X1 j c).1 : ℝ) = ((X1 i u).1 : ℝ) := by
          rw [← hx, hu]
          rfl
        have hpt : X9 j c = X9 i u :=
          base_x_eq_of_local_x_eq (cast_x_eq heqX) (cut_x_unique c u hcut)
        have heq : X1 j c = X1 i u := by
          rw [← linePoint_block, ← linePoint_block]
          exact congrArg X94 (Sum.inr.inj hpt)
        rw [hu, heq]
      · rw [houter] at hy
        have ⟨hmin, hmax⟩ := local_y_bounds i hOld
        have hyEq : (X55 (X39 h) z) 1 = ((X1 j c).2 : ℝ) := by
          rcases hub_sign h with hsgn | hsgn <;> rw [hsgn] at houter hy hmin hmax ⊢ <;> linarith
        exact plane_ext hx hyEq
    rw [hEq] at hOld
    refine ⟨X9 j c, local_point_on_edge he hOld, Or.inr rfl, ?_⟩
    rw [place_atBlock]
    exact projected_eq_of_unwarp (hub_sign h) hd hside' hEq

private theorem ray_intersection {i j : Fin 26} {a b : Local} {h k : Fin 2} {z : Plane}
    (ha : X38 h a) (hb : X38 k b)
    (hne : s(hub h, X9 i a) ≠ s(hub k, X9 j b))
    (h₁ : z ∈ segment ℝ (place (hub h)) (place (X9 i a)))
    (h₂ : z ∈ segment ℝ (place (hub k)) (place (X9 j b))) :
    ∃ p : X42, (p = hub h ∨ p = X9 i a) ∧
      (p = hub k ∨ p = X9 j b) ∧ z = place p := by
  obtain ⟨hs, ha'⟩ := boundary_ray ha h₁
  obtain ⟨ht, hb'⟩ := boundary_ray hb h₂
  by_cases he : h = k
  · subst k
    rcases ha' with ha' | ⟨_, hax, _⟩
    · exact ⟨hub h, Or.inl rfl, Or.inl rfl, ha'⟩
    rcases hb' with hb' | ⟨_, hbx, _⟩
    · exact ⟨hub h, Or.inl rfl, Or.inl rfl, hb'⟩
    have hEq := boundary_x_eq ha hb (cast_x_eq (hax.symm.trans hbx))
    exact (hne (by rw [hEq])).elim
  · have haxis : z 1 = 0 := by
      fin_cases h <;> fin_cases k <;> simp [X39] at hs ht he <;> linarith
    have hnot (t : Fin 2) : z ≠ place (hub t) := by
      intro hh
      have ht' := congrArg (fun v : Plane => v 1) hh
      change z 1 = X39 t at ht'
      rw [haxis] at ht'
      rcases hub_sign t with h | h <;> rw [h] at ht' <;> norm_num at ht'
    obtain ⟨hd, hx, hy⟩ := ha'.resolve_left (hnot h)
    obtain ⟨hd', hx', hy'⟩ := hb'.resolve_left (hnot k)
    have hu (t : Fin 2) : (X55 (X39 t) z) 1 = 0 := by simp [X55,haxis]
    rw [hu h, mul_zero] at hy
    rw [hu k, mul_zero] at hy'
    have hzeroa : (X55 (X39 h) z) 1 = ((X1 i a).2 : ℝ) := by
      rw [hu]
      have haP := boundary_pos (n := i) ha
      rcases hub_sign h with h | h <;> rw [h] at hy haP <;> linarith
    have hzerob : (X55 (X39 k) z) 1 = ((X1 j b).2 : ℝ) := by
      rw [hu]
      have hbP := boundary_pos (n := j) hb
      rcases hub_sign k with k | k <;> rw [k] at hy' hbP <;> linarith
    have haBase : X55 (X39 h) z = X10 (X1 i a) := plane_ext hx hzeroa
    have hbBase : X55 (X39 k) z = X10 (X1 j b) := plane_ext hx' hzerob
    have hEq : X1 i a = X1 j b :=
      euclid_injective (haBase.symm.trans ((unwarp_on_axis haxis).trans hbBase))
    refine ⟨X9 i a, Or.inr rfl, Or.inr (basePoint_inj hEq), ?_⟩
    rw [place_atBlock]
    exact projected_eq_of_unwarp (hub_sign h) hd hs haBase

private theorem point_sign (p : Point) :
    ∃ s : ℝ, X88 s ∧ 0 ≤ s * (p.2 : ℝ) ∧ projected p = warp s p := by
  by_cases hp : p.2 < 0
  · have hp0 : (p.2 : ℝ) ≤ 0 := by exact_mod_cast hp.le
    have hs : 0 ≤ (-1 : ℝ) * p.2 := by linarith
    exact ⟨-1, Or.inr rfl, hs, projection_sign (Or.inr rfl) hs⟩
  · have hs : 0 ≤ (1 : ℝ) * p.2 := by
      rw [one_mul]
      exact_mod_cast not_lt.mp hp
    exact ⟨1, Or.inl rfl, hs, projection_sign (Or.inl rfl) hs⟩

private theorem place_injective : Function.Injective place := by
  have noTouch (h : Fin 2) (i : Fin 26) (j : Local) :
      place (hub h) ≠ place (X9 i j) := by
    intro he
    obtain ⟨s, hs, hside, hpr⟩ := point_sign (X1 i j)
    rw [place_hub, place_atBlock, hpr] at he
    have hy := congrArg (fun v : Plane => v 1) he
    change X39 h = (warp s (X1 i j)) 1 at hy
    have hn := warp_sign hside
    have hp := warp_lt_hub hside
    rw [← hy] at hn hp
    rcases hub_sign h with hh | hh <;> rcases hs with rfl | rfl <;>
      rw [hh] at hn hp
    all_goals norm_num at hn
    all_goals norm_num at hp
  intro u v he
  rcases u with h | u <;> rcases v with k | v
  · have hy := congrArg (fun w : Plane => w 1) he
    change X39 h = X39 k at hy
    congr 1
    fin_cases h <;> fin_cases k <;> simp [X39] at hy ⊢ <;> linarith
  · obtain ⟨i,j,rfl⟩ := every_line_point v
    exact (noTouch h i j he).elim
  · obtain ⟨i,j,rfl⟩ := every_line_point u
    exact (noTouch k i j he.symm).elim
  · obtain ⟨i,a,rfl⟩ := every_line_point u
    obtain ⟨j,b,rfl⟩ := every_line_point v
    change place (X9 i a) = place (X9 j b) at he
    rw [place_atBlock, place_atBlock] at he
    obtain ⟨s, hs, hside, hpr⟩ := point_sign (X1 i a)
    obtain ⟨t, ht, hside', hpr'⟩ := point_sign (X1 j b)
    rw [hpr,hpr'] at he
    have hh := normalize_compatible hs ht (warp_sign hside) (he ▸ warp_sign hside')
    have heq : X10 (X1 i a) = X10 (X1 j b) := by
      rw [project_unwarp _ (by linarith)] at hh
      rw [he, project_unwarp _ (by linarith)] at hh
      exact hh
    exact basePoint_inj (euclid_injective heq)

private inductive X89 : X42 → X42 → Prop
  | localEdge (i : Fin 26) (a b : Local) (he : (a,b) ∈ X13) :
      X89 (X9 i a) (X9 i b)
  | ray (h : Fin 2) (i : Fin 26) (a : Local) (he : X38 h a) :
      X89 (hub h) (X9 i a)

private theorem graph_segment {u v : X42} (h : (u,v) ∈ X96) : X89 u v := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  simp only [Y2, List.mem_append, List.mem_map] at hi
  rcases hi with (⟨⟨a,b⟩, ha, hp⟩ | ⟨a, ha, hp⟩) | ⟨a, ha, hp⟩
  · injection hp with hu hv
    subst u v
    exact .localEdge i a b ha
  · injection hp with hu hv
    subst u v
    exact .ray 0 i a (by simpa [X38] using ha)
  · injection hp with hu hv
    subst u v
    exact .ray 1 i a (by simpa [X38] using ha)

private theorem graph_segments_meet {a b c d : X42} {z : Plane}
    (h₁ : X89 a b) (h₂ : X89 c d)
    (hne : s(a,b) ≠ s(c,d))
    (ha : z ∈ segment ℝ (place a) (place b)) (hb : z ∈ segment ℝ (place c) (place d)) :
    ∃ p : X42, (p = a ∨ p = b) ∧ (p = c ∨ p = d) ∧ z = place p := by
  cases h₁ with
  | localEdge i a b he =>
    cases h₂ with
    | localEdge j c d hf => exact projected_local_intersection he hf hne ha hb
    | ray h j c hf => exact local_ray_intersection he hf ha hb
  | ray h i a he =>
    cases h₂ with
    | localEdge j c d hf =>
      obtain ⟨p,hp,hq,hz⟩ := local_ray_intersection hf he hb ha
      exact ⟨p,hq,hp,hz⟩
    | ray k j c hf => exact ray_intersection he hf hne ha hb

/-- A straight-line realization of the chain and its two fans, by projecting the two half-planes
so their vertical rays converge to their respective hubs. -/
theorem rational_planarity :
    ∃ pos : X42 → EuclideanSpace ℝ (Fin 2), Function.Injective pos ∧
      ∀ u v x y : X42, G.Adj u v → G.Adj x y → s(u,v) ≠ s(x,y) →
        segment ℝ (pos u) (pos v) ∩ segment ℝ (pos x) (pos y) ⊆
          pos '' (({u,v} : Set X42) ∩ {x,y}) := by
  refine ⟨place, place_injective, ?_⟩
  intro u v x y huv hxy hne z ⟨hz₁,hz₂⟩
  have build (a b c d : X42) (ha : (a,b) ∈ X96) (hb : (c,d) ∈ X96)
      (hn : s(a,b) ≠ s(c,d))
      (h₁ : z ∈ segment ℝ (place a) (place b)) (h₂ : z ∈ segment ℝ (place c) (place d)) :
      z ∈ place '' (({a,b} : Set X42) ∩ {c,d}) := by
    obtain ⟨p,hp,hq,he⟩ := graph_segments_meet (graph_segment ha) (graph_segment hb) hn h₁ h₂
    exact ⟨p, by simpa only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      using And.intro hp hq, he.symm⟩
  rcases huv.2 with ha | ha <;> rcases hxy.2 with hb | hb
  · exact build u v x y ha hb hne hz₁ hz₂
  · rw [segment_symm] at hz₂
    have hh := build u v y x ha hb (by rwa [(Sym2.eq_swap : s(y,x) = s(x,y))]) hz₁ hz₂
    simpa only [Set.pair_comm y x] using hh
  · rw [segment_symm] at hz₁
    have hh := build v u x y ha hb (by rwa [(Sym2.eq_swap : s(v,u) = s(u,v))]) hz₁ hz₂
    simpa only [Set.pair_comm v u] using hh
  · rw [segment_symm] at hz₁ hz₂
    have hh := build v u y x ha hb (by rwa [(Sym2.eq_swap : s(v,u) = s(u,v)), (Sym2.eq_swap : s(y,x) = s(x,y))]) hz₁ hz₂
    simpa only [Set.pair_comm v u, Set.pair_comm y x] using hh

end

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

section

variable {V W : Type*} [Fintype V] [Fintype W]
variable (C : SimpleGraph V) [DecidableRel C.Adj] (e : W ↪ V)

private theorem comapNeighbors_subset (v : W) :
    ((C.comap e).neighborFinset v).map e ⊆ C.neighborFinset (e v) := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hw
  exact (C.mem_neighborFinset (e v) (e z)).mpr ((C.comap e).mem_neighborFinset v z |>.mp hz)

/-- An induced restriction cannot increase any degree. -/
theorem comapDegree_le (v : W) : (C.comap e).degree v ≤ C.degree (e v) := by
  simpa only [Finset.card_map, card_neighborFinset_eq_degree] using
    Finset.card_le_card (comapNeighbors_subset C e v)

/-- A vertex of an induced restriction preserves its degree when all its neighbors are retained. -/
theorem comapDegree_eq_of_range (v : W)
    (hv : ∀ z, C.Adj (e v) z → z ∈ Set.range e) :
    (C.comap e).degree v = C.degree (e v) := by
  have hrev : C.neighborFinset (e v) ⊆ ((C.comap e).neighborFinset v).map e := by
    intro z hz
    have hadj := (C.mem_neighborFinset (e v) z).mp hz
    obtain ⟨w,rfl⟩ := hv z hadj
    exact Finset.mem_map.mpr ⟨w, ((C.comap e).mem_neighborFinset v w).mpr hadj, rfl⟩
  simpa only [Finset.card_map, card_neighborFinset_eq_degree] using
    congrArg Finset.card (Finset.Subset.antisymm (comapNeighbors_subset C e v) hrev)

omit [Fintype V] [DecidableRel C.Adj] in
private theorem stays {T : Finset V} {u v : V} (w : C.Walk u v)
    (closed : ∀ x ∈ T, ∀ y, C.Adj x y → y ∈ T) : u ∈ T → v ∈ T := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (closed _ hu _ h)

/-- In a proper induced restriction of a connected 2-regular graph, a nonempty set closed
under restricted adjacency contains a vertex of restricted degree less than two. -/
theorem comapDegree_lt_two_of_closed (hC : C.Connected) (degC : ∀ x, C.degree x = 2)
    (out : V) (hout : out ∉ Set.range e) (S : Finset W) (hS : S.Nonempty)
    (closed : ∀ v ∈ S, ∀ w, (C.comap e).Adj v w → w ∈ S) :
    ∃ v ∈ S, (C.comap e).degree v < 2 := by
  by_contra! hdeg
  have edgeImage (v : W) (hv : v ∈ S) :
      ((C.comap e).neighborFinset v).map e = C.neighborFinset (e v) := by
    apply Finset.eq_of_subset_of_card_le (comapNeighbors_subset C e v)
    simpa only [Finset.card_map, card_neighborFinset_eq_degree, degC] using hdeg v hv
  have imageClosed : ∀ x ∈ S.map e, ∀ y, C.Adj x y → y ∈ S.map e := by
    intro x hx y hadj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    have h : y ∈ ((C.comap e).neighborFinset v).map e := by
      rw [edgeImage v hv]
      exact (C.mem_neighborFinset (e v) y).mpr hadj
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨w,closed v hv w (((C.comap e).mem_neighborFinset v w).mp hw),rfl⟩
  obtain ⟨v,hv⟩ := hS
  obtain ⟨walk⟩ := hC (e v) out
  have hout' := stays C walk imageClosed (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
  obtain ⟨w,_,hw⟩ := Finset.mem_map.mp hout'
  exact hout ⟨w,hw⟩

end

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph Finset


abbrev X75 := X42 × Fin 2
abbrev X49 := X25 × Fin 2

theorem cycleSubgraph (h : prism.IsHamiltonian) :
    ∃ C : SimpleGraph X75, C ≤ prism ∧ C.Connected ∧
      ∀ v, (C.neighborSet v).ncard = 2 := by
  have size : Fintype.card X75 ≠ 1 := by simp [Fintype.card_prod, Fintype.card_sum]
  obtain ⟨v, p, hp⟩ := h size
  have spanning : p.toSubgraph.IsSpanning := fun w =>
    p.mem_verts_toSubgraph.mpr (hp.mem_support w)
  use p.toSubgraph.spanningCoe
  exact ⟨p.toSubgraph.spanningCoe_le,
    (p.toSubgraph.spanningCoeEquivCoeOfSpanning spanning).symm.connected_iff.mp
      p.toSubgraph_connected,
    fun w => hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)⟩

def pairLine (i : Fin 9) (v : X25) : Line :=
  ⟨114 * i.val + v.val, by omega⟩

def X91 (i : Fin 9) (v : X25) : X42 := .inr (pairLine i v)

def X65 (i : Fin 9) (v : X49) : X75 :=
  (X91 i v.1, v.2)

theorem pair_base_injective (i : Fin 9) : Function.Injective (X91 i) := by
  intro v w eq
  have ev := congrArg Fin.val (Sum.inr.inj eq)
  exact Fin.ext (by simpa [pairLine] using ev)

theorem pair_injective (i : Fin 9) : Function.Injective (X65 i) := by
  intro v w eq
  exact Prod.ext (pair_base_injective i (congrArg Prod.fst eq)) (congrArg (Prod.snd : X75 → Fin 2) eq)

theorem pair_disjoint {i j : Fin 9} {v w : X49}
    (h : X65 i v = X65 j w) : i = j := by
  have h' := congrArg Fin.val (Sum.inr.inj (congrArg Prod.fst h))
  change 114 * i.val + v.1.val = 114 * j.val + w.1.val at h'
  exact Fin.ext (by omega)

def hubSet : Finset X75 :=
  Finset.univ.image (fun v : Fin 2 × Fin 2 => (hub v.1, v.2))

theorem hubSet_card : hubSet.card = 4 := by decide

theorem hub_mem (a b : Fin 2) : (hub a, b) ∈ hubSet :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

theorem no_adj_to_four {V W : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (two : ∀ v, C.degree v = 2)
    (H : Finset V) (four : H.card = 4) (embed : Fin 9 → W → V)
    (separate : ∀ {i j v w}, embed i v = embed j w → i = j) :
    ∃ i : Fin 9, ∀ v : W, ∀ z ∈ H, ¬ C.Adj (embed i v) z := by
  classical
  let used := H.biUnion (fun v => C.neighborFinset v)
  have usedSize : used.card ≤ 8 := by
    calc
      used.card ≤ ∑ v ∈ H, (C.neighborFinset v).card := Finset.card_biUnion_le
      _ = 8 := by simp [two, four]
  by_contra! hit
  choose v z hz edge using hit
  let f : Fin 9 → V := fun i => embed i (v i)
  have hf : Function.Injective f := fun _ _ e => separate e
  have member (i : Fin 9) : f i ∈ used := by
    change f i ∈ H.biUnion (fun v => C.neighborFinset v)
    rw [Finset.mem_biUnion]
    use z i
    exact ⟨hz i, (C.mem_neighborFinset (z i) (f i)).mpr (edge i).symm⟩
  have subset : Finset.univ.image f ⊆ used := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact member i
  have tooMany := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ hf] at tooMany
  simp only [Finset.card_univ, Fintype.card_fin] at tooMany
  omega

set_option maxRecDepth 6000 in
theorem hub_free_pair (C : SimpleGraph X75) [DecidableRel C.Adj]
    (two : ∀ v, C.degree v = 2) :
    ∃ i : Fin 9, ∀ v : X49, ∀ a b : Fin 2,
      ¬ C.Adj (X65 i v) (hub a, b) := by
  obtain ⟨i, hi⟩ := no_adj_to_four C two hubSet hubSet_card X65 (fun e => pair_disjoint e)
  exact ⟨i, fun v a b => hi v (hub a, b) (hub_mem a b)⟩

theorem line_edge {r s : Line} (h : (.inr r, .inr s) ∈ X96) :
    ∃ (i : Fin 26) (u v : Local), r = block i u ∧ s = block i v ∧ (u, v) ∈ X13 := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  simp only [Y2, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · obtain ⟨⟨u, v⟩, huv, eq⟩ := List.mem_map.mp hi
    exact ⟨i, u, v, (Sum.inr.inj (congrArg Prod.fst eq)).symm,
      (Sum.inr.inj (congrArg Prod.snd eq)).symm, huv⟩
  · obtain ⟨u, _, eq⟩ := List.mem_map.mp hi
    have neq : hub 0 ≠ Sum.inr r := by simp [hub]
    exact (neq (congrArg Prod.fst eq)).elim
  · obtain ⟨u, _, eq⟩ := List.mem_map.mp hi
    have neq : hub 1 ≠ Sum.inr r := by simp [hub]
    exact (neq (congrArg Prod.fst eq)).elim

theorem line_adj {r s : Line} (h : G.Adj (.inr r) (.inr s)) :
    ∃ (i : Fin 26) (u v : Local), r = block i u ∧ s = block i v ∧ localG.Adj u v := by
  rcases h.2 with h0 | h0
  · obtain ⟨i, u, v, hr, hs, huv⟩ := line_edge h0
    refine ⟨i, u, v, hr, hs, ?_, Or.inl huv⟩
    rintro rfl
    exact h.1 (congrArg Sum.inr (hr.trans hs.symm))
  · obtain ⟨i, u, v, hs, hr, huv⟩ := line_edge h0
    refine ⟨i, v, u, hr, hs, ?_, Or.inr huv⟩
    rintro rfl
    exact h.1 (congrArg Sum.inr (hr.trans hs.symm))

def X64 (side : Fin 2) (j : Local) : X25 :=
  ⟨38 * side.val + j.val, by omega⟩

theorem pair_adj_of_local (side : Fin 2) {u v : Local} (h : localG.Adj u v) :
    pairG.Adj (X64 side u) (X64 side v) := by
  have member (a b : Local) (hab : (a, b) ∈ X13) :
      (X64 side a, X64 side b) ∈ pairEdges := by
    fin_cases side
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(a, b), hab, by simp [X64]⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(a, b), hab, by simp [X64]⟩))
  have ne : X64 side u ≠ X64 side v := by
    intro e
    apply h.1
    have e' := congrArg Fin.val e
    exact Fin.ext (by simpa [X64] using e')
  exact ⟨ne, h.2.imp (member u v) (member v u)⟩

theorem pair_adj_in {i : Fin 9} {u v : X25}
    (h : G.Adj (X91 i u) (X91 i v)) : pairG.Adj u v := by
  obtain ⟨t, a, b, ht, hw, hab⟩ := line_adj h
  have ht' := congrArg Fin.val ht
  have hw' := congrArg Fin.val hw
  change 114 * i.val + u.val = 38 * t.val + a.val at ht'
  change 114 * i.val + v.val = 38 * t.val + b.val at hw'
  have uv : u.val ≠ v.val := fun e => h.1 (congrArg (X91 i) (Fin.ext e))
  have htlo : 3 * i.val ≤ t.val := by omega
  have hthi : t.val ≤ 3 * i.val + 1 := by omega
  let side : Fin 2 := ⟨t.val - 3 * i.val, by omega⟩
  have ueq : u = X64 side a := Fin.ext (by change u.val = 38 * (t.val - 3 * i.val) + a.val; omega)
  have veq : v = X64 side b := Fin.ext (by change v.val = 38 * (t.val - 3 * i.val) + b.val; omega)
  rw [ueq, veq]
  exact pair_adj_of_local side hab

theorem pair_interior_neighbor {i : Fin 9} {u : X25} {v : Line}
    (h0 : u ≠ 0) (h76 : u ≠ 76) (h : G.Adj (X91 i u) (.inr v)) :
    ∃ w : X25, .inr v = X91 i w := by
  obtain ⟨t, a, b, ht, hv, _⟩ := line_adj h
  have ht' := congrArg Fin.val ht
  have hv' := congrArg Fin.val hv
  change 114 * i.val + u.val = 38 * t.val + a.val at ht'
  change v.val = 38 * t.val + b.val at hv'
  have h0' : u.val ≠ 0 := fun e => h0 (Fin.ext e)
  have h76' : u.val ≠ 76 := fun e => h76 (Fin.ext e)
  have htlo : 3 * i.val ≤ t.val := by omega
  have hthi : t.val ≤ 3 * i.val + 1 := by omega
  let side : Fin 2 := ⟨t.val - 3 * i.val, by omega⟩
  use X64 side b
  apply congrArg Sum.inr
  apply Fin.ext
  change v.val = 114 * i.val + (38 * (t.val - 3 * i.val) + b.val)
  omega

theorem pair_prism_adj_in {i : Fin 9} {u v : X49}
    (h : prism.Adj (X65 i u) (X65 i v)) : X26.Adj u v := by
  rw [boxProd_adj] at h ⊢
  rcases h with ⟨hadj, e⟩ | ⟨hadj, e⟩
  · exact Or.inl ⟨pair_adj_in hadj, e⟩
  · exact Or.inr ⟨hadj, pair_base_injective i e⟩


theorem covered_prism_neighbor (C : SimpleGraph X75) (hC : C ≤ prism)
    {i : Fin 9} (safe : ∀ v : X49, ∀ a b : Fin 2,
      ¬ C.Adj (X65 i v) (hub a, b))
    (v : X49) (h0 : v.1 ≠ 0) (h76 : v.1 ≠ 76) :
    ∀ w, C.Adj (X65 i v) w → w ∈ Set.range (X65 i) := by
  rintro ⟨a, b⟩ edge
  cases a with
  | inl a => exact (safe v a b edge).elim
  | inr a =>
    have hadj := hC edge
    rw [boxProd_adj] at hadj
    rcases hadj with ⟨hab, _⟩ | ⟨_, hab⟩
    · obtain ⟨w, hw⟩ := pair_interior_neighbor h0 h76 hab
      exact ⟨(w, b), Prod.ext hw.symm rfl⟩
    · exact ⟨(v.1, b), Prod.ext hab rfl⟩

def localObstruction : Prop :=
    ∀ (A : SimpleGraph X49) [DecidableRel A.Adj],
      A ≤ X26 →
      (∀ v, A.degree v ≤ 2) →
      (∀ v, v.1 ≠ 0 → v.1 ≠ 76 → A.degree v = 2) →
      (∀ S : Finset X49, S.Nonempty →
        (∀ v ∈ S, ∀ w, A.Adj v w → w ∈ S) → ∃ v ∈ S, A.degree v < 2) →
      False

set_option maxRecDepth 6000 in
theorem counterexample_not_hamiltonian (impossible : localObstruction) :
    ¬ prism.IsHamiltonian := by
  classical
  intro hypothetical
  obtain ⟨C, sub, connected, degree⟩ := cycleSubgraph hypothetical
  have degC (v) : C.degree v = 2 := by
    rw [← C.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, C.coe_neighborFinset]
    exact degree v
  obtain ⟨i, safe⟩ := hub_free_pair C degC
  let e : X49 ↪ X75 := ⟨X65 i, pair_injective i⟩
  have out : (hub 0, 0) ∉ Set.range e := by
    rintro ⟨w, hw⟩
    have h' := congrArg Prod.fst hw
    simp [e, X65, X91, hub] at h'
  apply impossible (C.comap e)
  · intro u v edge
    exact pair_prism_adj_in (sub edge)
  · intro v
    simpa [degC] using comapDegree_le C e v
  · intro v h0 h76
    rw [comapDegree_eq_of_range C e v (covered_prism_neighbor C sub safe v h0 h76)]
    exact degC (e v)
  · intro S hS hClosed
    exact comapDegree_lt_two_of_closed C e connected degC (hub 0, 0) out S hS hClosed

end PrismCounterexample

namespace PrismCounterexample

theorem exact_disproof_of (impossible : localObstruction) :
    ¬ (type_of% @OMA.S_opg_every_prism_over_a_3_connected_planar_graph_is_hamiltonian.main) := by
  intro assertion
  apply counterexample_not_hamiltonian impossible
  exact assertion X42 G ⟨by simp [Fintype.card_sum], counterexampleConnected⟩ rational_planarity

end PrismCounterexample

namespace PrismCounterexample.Gadget

/-- Merge two label classes by replacing every occurrence of `b` by `a`. -/
def X85 (ds : Array ℕ) (a b : ℕ) : Array ℕ :=
  if a = b then ds else ds.map (fun t => if t = b then a else t)

def X30 (ds : Array ℕ) (e : ℕ × ℕ) : Array ℕ :=
  X85 ds ds[e.1]! ds[e.2]!

/-- Labels obtained by processing the selected edges in order. -/
def X99 (n : ℕ) (es : List (ℕ × ℕ)) : Array ℕ :=
  es.foldl X30 (Array.range n)

@[simp] theorem labelUnion_size (ds : Array ℕ) (a b : ℕ) :
    (X85 ds a b).size = ds.size := by
  unfold X85
  split <;> simp

@[simp] theorem mergeLabelEdge_size (ds : Array ℕ) (e : ℕ × ℕ) :
    (X30 ds e).size = ds.size := labelUnion_size _ _ _

theorem labelUnion_at (ds : Array ℕ) (a b i : ℕ) (hi : i < ds.size) :
    (X85 ds a b)[i]! = if ds[i]! = b then a else ds[i]! := by
  unfold X85
  split
  · rename_i h
    simp [h]
  · have hi' : i < (ds.map fun t => if t = b then a else t).size := by simpa using hi
    rw [getElem!_pos (ds.map (fun t : ℕ => if t = b then a else t)) i hi',
      getElem!_pos ds i hi, Array.getElem_map]

theorem labelUnion_preserves (ds : Array ℕ) (a b i j : ℕ)
    (hi : i < ds.size) (hj : j < ds.size) (h : ds[i]! = ds[j]!) :
    (X85 ds a b)[i]! = (X85 ds a b)[j]! := by
  rw [labelUnion_at _ _ _ _ hi, labelUnion_at _ _ _ _ hj, h]

theorem mergeLabelEdge_identifies (ds : Array ℕ) (e : ℕ × ℕ)
    (hi : e.1 < ds.size) (hj : e.2 < ds.size) :
    (X30 ds e)[e.1]! = (X30 ds e)[e.2]! := by
  unfold X30
  rw [labelUnion_at _ _ _ _ hi, labelUnion_at _ _ _ _ hj]
  split <;> simp

private theorem foldLabel_size (ds : Array ℕ) (es : List (ℕ × ℕ)) :
    (es.foldl X30 ds).size = ds.size := by
  induction es generalizing ds with
  | nil => rfl
  | cons e es ih => simp [List.foldl_cons, ih]

@[simp] theorem labels_size (n : ℕ) (es : List (ℕ × ℕ)) : (X99 n es).size = n := by
  simp [X99, foldLabel_size]

private theorem foldLabel_preserves (ds : Array ℕ) (es : List (ℕ × ℕ)) (i j : ℕ)
    (hi : i < ds.size) (hj : j < ds.size) (h : ds[i]! = ds[j]!) :
    (es.foldl X30 ds)[i]! = (es.foldl X30 ds)[j]! := by
  induction es generalizing ds with
  | nil => exact h
  | cons e es ih =>
    rw [List.foldl_cons]
    exact ih (X30 ds e) (by simpa using hi) (by simpa using hj)
      (labelUnion_preserves _ _ _ _ _ hi hj h)

private theorem foldLabel_compatible (ds : Array ℕ) (es : List (ℕ × ℕ))
    (hbound : ∀ e ∈ es, e.1 < ds.size ∧ e.2 < ds.size) (e : ℕ × ℕ) (he : e ∈ es) :
    (es.foldl X30 ds)[e.1]! = (es.foldl X30 ds)[e.2]! := by
  induction es generalizing ds with
  | nil => exact (List.not_mem_nil he).elim
  | cons a as ih =>
    have htail (f : ℕ × ℕ) (hf : f ∈ as) :
        f.1 < (X30 ds a).size ∧ f.2 < (X30 ds a).size := by
      simpa using hbound f (List.mem_cons_of_mem _ hf)
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · obtain ⟨h₁,h₂⟩ := hbound e (List.mem_cons_self)
      exact foldLabel_preserves _ _ _ _ (by simpa using h₁) (by simpa using h₂)
        (mergeLabelEdge_identifies _ _ h₁ h₂)
    · exact ih (X30 ds a) htail he'

/-- Every checked edge has endpoints in the same label class. -/
theorem labels_eq_of_mem (n : ℕ) (es : List (ℕ × ℕ))
    (hbound : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (e : ℕ × ℕ) (he : e ∈ es) :
    (X99 n es)[e.1]! = (X99 n es)[e.2]! :=
  foldLabel_compatible _ _ (by simpa using hbound) _ he

end PrismCounterexample.Gadget

/-!
Local transfer certificates for the prism obstruction in Špacapan,
*A counterexample to prism-hamiltonicity of 3-connected planar graphs*,
arXiv:1906.06683, Figure 1 and Theorem 2.6.

An elementary piece has four ports, two at either end.  The two sides of a
large block are treated independently, with no vertical edge at their ports.
-/

namespace PrismCounterexample.Gadget

abbrev Edge := ℕ × ℕ

def incidence (v : ℕ) (e : Edge) : Bool := e.1 == v || e.2 == v

def deg (es : List Edge) (v : ℕ) : ℕ := es.countP (incidence v)

def row (allowed : List Edge) (v : ℕ) : List Edge :=
  allowed.filter fun e => e.1 == v

def kept (allowed : List Edge) (f : Edge → Bool) (i : ℕ) : ℕ → List Edge
  | 0 => []
  | n + 1 => ((row allowed i).filter f) ++ kept allowed f (i + 1) n

def X70 (port : ℕ → Bool) (v : ℕ) (es : List Edge) : Bool :=
  if port v then deg es v ≤ 2 else deg es v = 2

def X71 (allowed : List Edge) (port : ℕ → Bool) (i : ℕ)
    (prior : List Edge) : ℕ → List (List Edge)
  | 0 => [prior]
  | n + 1 =>
    (row allowed i).sublists.flatMap fun selected =>
      let next := prior ++ selected
      if X70 port i next then X71 allowed port (i+1) next n else []

private theorem kept_mem {allowed : List Edge} {f : Edge → Bool}
    {i n : ℕ} {e : Edge} (he : e ∈ kept allowed f i n) :
    e ∈ allowed ∧ i ≤ e.1 := by
  induction n generalizing i with
  | zero => simp [kept] at he
  | succ n ih =>
    rw [kept] at he
    rcases List.mem_append.mp he with h | h
    · have hh := List.mem_filter.mp (List.mem_filter.mp h).1
      exact ⟨hh.1, by simpa using (eq_of_beq hh.2).ge⟩
    · obtain ⟨he, hle⟩ := ih h
      exact ⟨he, by omega⟩

theorem kept_mem_iff {allowed : List Edge} {f : Edge → Bool}
    {i n : ℕ} {e : Edge} :
    e ∈ kept allowed f i n ↔ e ∈ allowed ∧ f e = true ∧ i ≤ e.1 ∧ e.1 < i+n := by
  induction n generalizing i with
  | zero =>
    simp only [kept, List.not_mem_nil, add_zero, false_iff]
    exact fun h => Nat.not_lt_of_ge h.2.2.1 h.2.2.2
  | succ n ih =>
    rw [kept, List.mem_append, List.mem_filter, row, List.mem_filter, ih]
    simp only [beq_iff_eq]
    constructor
    · rintro (⟨⟨he, hf⟩, hb⟩ | ⟨he, hb, hlo, hhi⟩)
      · exact ⟨he, hb, by omega, by omega⟩
      · exact ⟨he, hb, by omega, by omega⟩
    · rintro ⟨he, hb, hlo, hhi⟩
      by_cases hf : e.1 = i
      · exact Or.inl ⟨⟨he, hf⟩, hb⟩
      · exact Or.inr ⟨he, hb, by omega, by omega⟩

theorem kept_nodup {allowed : List Edge} (h : allowed.Nodup) (f : Edge → Bool) (i n : ℕ) :
    (kept allowed f i n).Nodup := by
  induction n generalizing i with
  | zero => simp [kept]
  | succ n ih =>
    rw [kept, List.nodup_append]
    refine ⟨(h.filter _).filter _, ih _, ?_⟩
    intro e he e' he' h
    subst e'
    have hrow := (List.mem_filter.mp (List.mem_filter.mp he).1).2
    have hf := (kept_mem_iff.mp he').2.2.1
    have hEq := eq_of_beq hrow
    omega

private theorem deg_late_zero {allowed : List Edge} {f : Edge → Bool}
    (horder : ∀ e ∈ allowed, e.1 < e.2) (i n : ℕ) :
    deg (kept allowed f (i+1) n) i = 0 := by
  unfold deg
  rw [List.countP_eq_length_filter]
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e h
  obtain ⟨hm, hp⟩ := kept_mem (List.mem_filter.mp h).1
  have hq := horder e hm
  simp [incidence, show e.1 ≠ i by omega, show e.2 ≠ i by omega] at h

private theorem enumerate_complete (allowed : List Edge) (port : ℕ → Bool)
    (horder : ∀ e ∈ allowed, e.1 < e.2) (f : Edge → Bool) (n i : ℕ)
    (prior : List Edge)
    (hdeg : ∀ v, i ≤ v → v < i+n →
      X70 port v (prior ++ kept allowed f i n) = true) :
    prior ++ kept allowed f i n ∈ X71 allowed port i prior n := by
  induction n generalizing i prior with
  | zero => simp [kept, X71]
  | succ n ih =>
    rw [X71, List.mem_flatMap]
    let q := (row allowed i).filter f
    refine ⟨q, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    have hz := deg_late_zero (f := f) horder i n
    have hd := hdeg i le_rfl (by omega)
    have he : prior ++ kept allowed f i (n+1) =
        (prior ++ q) ++ kept allowed f (i+1) n := by
      simp only [kept, List.append_assoc, q]
    have hcopy : deg ((prior ++ q) ++ kept allowed f (i+1) n) i =
        deg (prior ++ q) i := by
      simp only [deg] at *
      simp only [List.countP_append, hz, add_zero]
    rw [he] at hd
    unfold X70 at hd
    rw [hcopy] at hd
    change X70 port i (prior ++ q) = true at hd
    change _ ∈ (if X70 port i (prior ++ q) then _ else [])
    rw [if_pos hd]
    rw [he]
    exact ih (i+1) (prior ++ q) (fun v hv hw => by
      rw [← he]
      exact hdeg v (by omega) (by omega))

private def prismEdges (n : ℕ) (base : List Edge) : List Edge :=
  (base.flatMap fun e =>
    let lo := min e.1 e.2
    let hi := max e.1 e.2
    [(2*lo,2*hi), (2*lo+1,2*hi+1)]) ++
  ((List.range' 1 (n-2)).map fun k => (2*k,2*k+1))

def sideEdges : List Edge :=
  prismEdges 10 [(0,1),(1,2),(2,3),(3,4),(4,0),(3,5),(5,6),(6,7),(7,8),
    (8,3),(4,9),(7,9),(8,9)]

def cycleEdges : List Edge :=
  prismEdges 5 [(0,1),(1,4),(4,3),(3,2),(2,0)]

def ports (n : ℕ) : List ℕ := [0,1,n-2,n-1]

def isPort (n : ℕ) (v : ℕ) : Bool := (ports n).contains v

abbrev Signature := List ℕ × List ℕ

def status (n : ℕ) (es : List Edge) : Signature × Bool :=
  let ds := X99 n es
  let d := (ports n).map (deg es)
  let c := (ports n).map fun v => ds[v]!
  let free := ((ports n).filter fun p => deg es p < 2).map fun p => ds[p]!
  let valid := ds.toList.all free.contains
  ((d,c),valid)

def normalized (p : Signature) : Signature :=
  (p.1, p.2.map fun x => p.2.idxOf x)

/-- Fused traversal, retaining one branch at a time. -/
def check (allowed : List Edge) (port : ℕ → Bool) (test : List Edge → Bool)
    (i : ℕ) (prior : List Edge) : ℕ → Bool
  | 0 => test prior
  | n + 1 =>
    (row allowed i).sublists.all fun selected =>
      let next := prior ++ selected
      if X70 port i next then check allowed port test (i+1) next n else true

theorem check_sound (allowed : List Edge) (port : ℕ → Bool) (test : List Edge → Bool)
    (n i : ℕ) (prior X72 : List Edge)
    (hcheck : check allowed port test i prior n = true)
    (hmem : X72 ∈ X71 allowed port i prior n) : test X72 = true := by
  induction n generalizing i prior with
  | zero =>
    have : X72 = prior := by simpa [X71] using hmem
    simpa [check, this] using hcheck
  | succ n ih =>
    rw [X71, List.mem_flatMap] at hmem
    obtain ⟨selected, hselected, hmem⟩ := hmem
    rw [check, List.all_eq_true] at hcheck
    specialize hcheck selected hselected
    by_cases h : X70 port i (prior ++ selected) = true
    · exact ih (i+1) (prior ++ selected) (by simpa only [if_pos h] using hcheck)
        (by simpa only [if_pos h] using hmem)
    · simp only [if_neg h, List.not_mem_nil] at hmem

theorem exhaustive (allowed : List Edge) (horder : ∀ e ∈ allowed, e.1 < e.2)
    (port : ℕ → Bool) (test : List Edge → Bool) (n : ℕ) (f : Edge → Bool)
    (hcheck : check allowed port test 0 [] n = true)
    (hdeg : ∀ v, v < n → X70 port v (kept allowed f 0 n) = true) :
    test (kept allowed f 0 n) = true := by
  apply check_sound _ _ _ n 0 [] _ hcheck
  simpa using enumerate_complete allowed port horder f n 0 [] (by simpa using hdeg)

def sideStates : List Signature := [
  ([0, 0, 1, 1], [0, 1, 2, 2]),
  ([0, 1, 0, 1], [0, 1, 2, 1]),
  ([0, 1, 1, 0], [0, 1, 1, 3]),
  ([0, 1, 1, 2], [0, 1, 1, 1]),
  ([0, 1, 2, 1], [0, 1, 1, 1]),
  ([0, 2, 1, 1], [0, 1, 1, 1]),
  ([1, 0, 0, 1], [0, 1, 2, 0]),
  ([1, 0, 1, 0], [0, 1, 0, 3]),
  ([1, 0, 1, 2], [0, 1, 0, 0]),
  ([1, 0, 2, 1], [0, 1, 0, 0]),
  ([1, 1, 0, 2], [0, 0, 2, 0]),
  ([1, 1, 1, 1], [0, 0, 2, 2]),
  ([1, 1, 1, 1], [0, 1, 0, 1]),
  ([1, 1, 1, 1], [0, 1, 1, 0]),
  ([1, 1, 2, 0], [0, 0, 0, 3]),
  ([1, 1, 2, 2], [0, 0, 0, 0]),
  ([1, 2, 0, 1], [0, 0, 2, 0]),
  ([1, 2, 1, 0], [0, 0, 0, 3]),
  ([1, 2, 1, 2], [0, 0, 0, 0]),
  ([1, 2, 2, 1], [0, 0, 0, 0]),
  ([2, 0, 1, 1], [0, 1, 0, 0]),
  ([2, 1, 0, 1], [0, 0, 2, 0]),
  ([2, 1, 1, 0], [0, 0, 0, 3]),
  ([2, 1, 1, 2], [0, 0, 0, 0]),
  ([2, 1, 2, 1], [0, 0, 0, 0]),
  ([2, 2, 1, 1], [0, 0, 0, 0])]

def cycleStates : List Signature := [
  ([0, 1, 1, 2], [0, 1, 1, 1]),
  ([0, 1, 2, 1], [0, 1, 1, 1]),
  ([0, 2, 1, 1], [0, 1, 1, 1]),
  ([1, 0, 1, 2], [0, 1, 0, 0]),
  ([1, 0, 2, 1], [0, 1, 0, 0]),
  ([1, 1, 0, 2], [0, 0, 2, 0]),
  ([1, 1, 1, 1], [0, 0, 2, 2]),
  ([1, 1, 2, 0], [0, 0, 0, 3]),
  ([1, 1, 2, 2], [0, 0, 0, 0]),
  ([1, 2, 0, 1], [0, 0, 2, 0]),
  ([1, 2, 1, 0], [0, 0, 0, 3]),
  ([1, 2, 2, 1], [0, 0, 0, 0]),
  ([2, 0, 1, 1], [0, 1, 0, 0]),
  ([2, 1, 0, 1], [0, 0, 2, 0]),
  ([2, 1, 1, 0], [0, 0, 0, 3]),
  ([2, 1, 1, 2], [0, 0, 0, 0]),
  ([2, 2, 1, 1], [0, 0, 0, 0])]

theorem check_append (allowed : List Edge) (port : ℕ → Bool) (test : List Edge → Bool)
    (a b i : ℕ) (prior : List Edge) :
    check allowed port test i prior (a+b) =
      (X71 allowed port i prior a).all
        (fun next => check allowed port test (i+a) next b) := by
  induction a generalizing i prior with
  | zero => simp [X71]
  | succ a ih =>
    rw [Nat.succ_add, check, X71, List.all_flatMap]
    refine List.all_congr rfl fun selected => ?_
    dsimp only
    by_cases h : X70 port i (prior ++ selected) = true
    · rw [if_pos h, if_pos h, ih]
      congr 1
      funext p
      congr 1
      omega
    · simp [if_neg h]

end PrismCounterexample.Gadget

namespace PrismCounterexample

open SimpleGraph

abbrev Piece := Fin 10
abbrev X2 := X25 × Fin 2

def X5 (p : Piece) : ℕ :=
  if p.val % 5 = 4 then 10 else 20

abbrev X8 (p : Piece) := Fin (X5 p)

def pieceBaseLabel (p : Piece) (v : ℕ) : ℕ :=
  let a := v / 2
  let side := if a = 9 then 17 else a
  let up := if 1 ≤ side ∧ side ≤ 8 then side + 8 else side
  let base := match p.val % 5 with
    | 0 => side
    | 1 => up
    | 2 => 34 - side
    | 3 => 34 - up
    | _ => 34 + a
  38 * (p.val / 5) + base

def X78 (p : Piece) (v : X8 p) : X2 :=
  (⟨pieceBaseLabel p v.val % 77, Nat.mod_lt _ (by decide)⟩,
    ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩)

def X15 (p : Piece) (i : Fin 4) : X8 p :=
  ⟨if i.val < 2 then i.val else X5 p - 4 + i.val, by
    have hp : 10 ≤ X5 p := by unfold X5; split <;> decide
    split <;> omega⟩

def X43 (p : Piece) (v : X8 p) : Prop :=
  v.val < 2 ∨ X5 p - 2 ≤ v.val

instance (p : Piece) : DecidablePred (X43 p) :=
  fun v => inferInstanceAs (Decidable (v.val < 2 ∨ X5 p - 2 ≤ v.val))

theorem piecePort_isPort (p : Piece) (q : Fin 4) : X43 p (X15 p q) := by
  unfold X43 X15
  have hp : 10 ≤ X5 p := by unfold X5; split <;> decide
  simp only
  split <;> omega

theorem piecePort_exists (p : Piece) (v : X8 p) (h : X43 p v) :
    ∃ q : Fin 4, X15 p q = v := by
  have hp : 10 ≤ X5 p := by unfold X5; split <;> decide
  rcases h with h | h
  · use ⟨v.val, by omega⟩
    apply Fin.ext
    simp [X15, h]
  · have hi := v.isLt
    use ⟨v.val + 4 - X5 p, by omega⟩
    apply Fin.ext
    have hge : ¬ v.val + 4 - X5 p < 2 := by omega
    simp only [X15, hge, if_false]
    omega

def X16 (p : Piece) (v : ℕ) : X8 p :=
  ⟨v % X5 p, Nat.mod_lt _ (by unfold X5; split <;> decide)⟩

private theorem piece_injective_table :
    ∀ (p : Piece) (u v : X8 p), X78 p u = X78 p v → u = v := by
  decide +kernel

def X7 (p : Piece) : X8 p ↪ X2 where
  toFun := X78 p
  inj' := fun u v => piece_injective_table p u v

set_option maxRecDepth 20000 in
theorem piece_cover (w : X2) : ∃ (p : Piece) (v : X8 p), X7 p v = w := by
  have h : ∀ w : X2, ∃ (p : Piece) (v : X8 p), X78 p v = w := by
    decide +kernel
  exact h w

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem piece_overlap_table :
    ∀ (p q : Piece), p ≠ q → ∀ (v : X8 p) (w : X8 q),
      X78 p v = X78 q w → X43 p v ∧ X43 q w := by
  decide +kernel

theorem piece_overlap {p q : Piece} (hpq : p ≠ q) {v : X8 p} {w : X8 q}
    (h : X7 p v = X7 q w) :
    ∃ (a b : Fin 4), X15 p a = v ∧ X15 q b = w := by
  obtain ⟨hv, hw⟩ := piece_overlap_table p q hpq v w h
  obtain ⟨a, ha⟩ := piecePort_exists p v hv
  obtain ⟨b, hb⟩ := piecePort_exists q w hw
  exact ⟨a, b, ha, hb⟩

def X34 : List X25 := [0,17,34,38,55,72,76]

def jointRungs : List (X2 × X2) :=
  X34.map fun p => ((p,0), (p,1))

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

/-- The degree of a vertex is the count of incident pairs in a duplicate-free
edge list whose orientation follows a fixed linear order. -/
theorem degree_graphOfEdges {V : Type} [Fintype V] [LinearOrder V]
    (edges : List (V × V)) (hn : edges.Nodup) (ho : ∀ e ∈ edges, e.1 < e.2) (v : V) :
    (X48 edges).degree v = edges.countP (fun e => e.1 == v || e.2 == v) := by
  let incident : V × V → Bool := fun e => e.1 == v || e.2 == v
  let picked := edges.filter incident
  let f : V → V × V := fun w => if v < w then (v,w) else (w,v)
  let g : V × V → V := fun e => if e.1 = v then e.2 else e.1
  rw [← card_neighborFinset_eq_degree, List.countP_eq_length_filter]
  change ((X48 edges).neighborFinset v).card = picked.length
  rw [← List.toFinset_card_of_nodup (hn.filter incident)]
  have picked_iff (e : V × V) : e ∈ picked.toFinset ↔ e ∈ edges ∧ (e.1 = v ∨ e.2 = v) := by
    simp [picked, incident]
  have neigh (w : V) : w ∈ (X48 edges).neighborFinset v ↔
      v ≠ w ∧ ((v,w) ∈ edges ∨ (w,v) ∈ edges) :=
    (X48 edges).mem_neighborFinset v w
  refine Finset.card_nbij' f g ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hne,hmem⟩ := (neigh w).mp hw
    apply (picked_iff (f w)).mpr
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hab : (v,w) ∈ edges := hmem.resolve_right (fun h => asymm hlt (ho (w,v) h))
      simpa [f,hlt] using hab
    · have hab : (w,v) ∈ edges := hmem.resolve_left (fun h => asymm hlt (ho (v,w) h))
      simpa [f,not_lt_of_gt hlt] using hab
  · rintro ⟨a,b⟩ hb
    obtain ⟨hmem,ha | hb'⟩ := (picked_iff (a,b)).mp hb
    · change a = v at ha
      subst a
      have hlt : v < b := ho (v,b) hmem
      exact (neigh (g (v,b))).mpr (by simp [g,hlt.ne,hmem])
    · change b = v at hb'
      subst b
      have hlt : a < v := ho (a,v) hmem
      exact (neigh (g (a,v))).mpr (by simp [g,hlt.ne,hlt.ne.symm,hmem])
  · intro w hw
    obtain ⟨hne,_⟩ := (neigh w).mp hw
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp [f,g,hlt]
    · simp [f,g,not_lt_of_gt hlt,hlt.ne]
  · rintro ⟨a,b⟩ hb
    obtain ⟨hmem,ha | hb'⟩ := (picked_iff (a,b)).mp hb
    · change a = v at ha
      subst a
      have hlt : v < b := ho (v,b) hmem
      simp [f,g,hlt]
    · change b = v at hb'
      subst b
      have hlt : a < v := ho (a,v) hmem
      simp [f,g,hlt.ne,not_lt_of_gt hlt]

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

abbrev Index := Fin 154
abbrev X77 := Index × Index
abbrev X29 := ℕ × ℕ

def X11 (w : X2) : Index := ⟨2 * w.1.val + w.2.val, by omega⟩

def X50 (i : Index) : X2 :=
  (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)

theorem point_index (v : X2) : X50 (X11 v) = v := by
  apply Prod.ext
  · exact Fin.ext (by change (2 * v.1.val + v.2.val) / 2 = v.1.val; omega)
  · exact Fin.ext (by change (2 * v.1.val + v.2.val) % 2 = v.2.val; omega)

theorem index_point (i : Index) : X11 (X50 i) = i := by
  exact Fin.ext (by change 2 * (i.val / 2) + i.val % 2 = i.val; omega)

def X41 : X2 ≃ Index where
  toFun := X11
  invFun := X50
  left_inv := point_index
  right_inv := index_point

def X33 (u v : Index) : X77 :=
  if u < v then (u, v) else (v, u)

theorem oriented_comm (u v : Index) : X33 u v = X33 v u := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [X33, h, not_lt_of_ge h.le]
  · rfl
  · simp [X33, h, not_lt_of_ge h.le]

theorem oriented_mem_rel {V : Type*} (A : SimpleGraph V) (f : Index → V) (u v : Index) :
    A.Adj (f (X33 u v).1) (f (X33 u v).2) ↔ A.Adj (f u) (f v) := by
  unfold X33
  split
  · rfl
  · exact A.adj_comm _ _

def X95 (u : X25) : X77 :=
  (X11 (u, 0), X11 (u, 1))

def X81 : List X77 :=
  (pairEdges.flatMap fun (u, v) =>
    (List.finRange 2).map fun j => X33 (X11 (u, j)) (X11 (v, j))) ++
  (List.finRange 77).map X95

theorem adjacent_index_edge {u v : X2} (h : X26.Adj u v) :
    X33 (X11 u) (X11 v) ∈ X81 := by
  obtain ⟨u, j⟩ := u
  obtain ⟨v, k⟩ := v
  rw [boxProd_adj] at h
  rcases h with ⟨edge, rfl⟩ | ⟨edge, eq⟩
  · apply List.mem_append.mpr
    left
    rcases edge.2 with last | first
    · exact List.mem_flatMap.mpr ⟨(u,v), last, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩
    · exact List.mem_flatMap.mpr ⟨(v,u), first,
        List.mem_map.mpr ⟨j, by simp, oriented_comm _ _⟩⟩
  · change u = v at eq
    subst v
    apply List.mem_append.mpr
    right
    refine List.mem_map.mpr ⟨u, by simp, ?_⟩
    have ne : j ≠ k := edge.ne
    fin_cases j <;> fin_cases k
    · exact (ne rfl).elim
    · change (X11 (u,0), X11 (u,1)) = X33 (X11 (u,0)) (X11 (u,1))
      have lt : X11 (u, 0) < X11 (u, 1) := by
        change 2 * u.val + 0 < 2 * u.val + 1
        omega
      simp [X33, lt]
    · rw [oriented_comm]
      have lt : X11 (u, 0) < X11 (u, 1) := by
        change 2 * u.val + 0 < 2 * u.val + 1
        omega
      simp [X33, X95, lt]
    · exact (ne rfl).elim

def X47 (p : Piece) (e : X29) : X77 :=
  X33 (X11 (X7 p (X16 p e.1)))
    (X11 (X7 p (X16 p e.2)))

def pieceIndexEdges (es : Piece → List X29) (p : Piece) : List X77 :=
  (es p).map (X47 p)

def jointIndexEdges : List X77 := X34.map X95

def X20 (es : Piece → List X29) : List X77 :=
  ((List.finRange 10).flatMap (pieceIndexEdges es)) ++ jointIndexEdges

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

def X83 (A : SimpleGraph X2) [DecidableRel A.Adj] (e : X77) : Bool :=
  decide (A.Adj (X50 e.1) (X50 e.2))

def X74 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (es : Piece → List X29) : List X77 :=
  (X20 es).filter (X83 A)

theorem represented_edges (A : SimpleGraph X2) [DecidableRel A.Adj] (sub : A ≤ X26)
    (es : Piece → List X29) (cover : ∀ e ∈ X81, e ∈ X20 es) :
    X48 (X74 A es) = A.comap X50 := by
  ext u v
  constructor
  · rintro ⟨_, h | h⟩
    · exact of_decide_eq_true (List.mem_filter.mp h).2
    · exact (of_decide_eq_true (List.mem_filter.mp h).2 : A.Adj (X50 v) (X50 u)).symm
  · intro hadj
    have h : A.Adj (X50 u) (X50 v) := hadj
    have ne : u ≠ v := fun eq => h.ne (congrArg X50 eq)
    have both : X33 u v ∈ X74 A es := by
      apply List.mem_filter.mpr
      refine ⟨cover _ ?_, decide_eq_true ((oriented_mem_rel A X50 u v).mpr h)⟩
      simpa only [index_point] using adjacent_index_edge (sub h)
    refine ⟨ne, ?_⟩
    by_cases huv : u < v
    · exact Or.inl (by simpa [X33, huv] using both)
    · exact Or.inr (by simpa [X33, huv] using both)

def X79 (v : Index) (e : X77) : Bool := e.1 == v || e.2 == v

theorem represented_degree (A : SimpleGraph X2) [DecidableRel A.Adj] (sub : A ≤ X26)
    (es : Piece → List X29) (cover : ∀ e ∈ X81, e ∈ X20 es)
    (unique : (X20 es).Nodup)
    (ordered : ∀ e ∈ X20 es, e.1 < e.2) (w : X2) :
    A.degree w = (X74 A es).countP (X79 (X11 w)) := by
  let emb : Index ↪ X2 := X41.symm.toEmbedding
  have hr : ∀ z, A.Adj (emb (X11 w)) z → z ∈ Set.range emb :=
    fun z _ => ⟨X11 z, point_index z⟩
  have degree := comapDegree_eq_of_range A emb (X11 w) hr
  change (A.comap X50).degree (X11 w) = A.degree (X50 (X11 w)) at degree
  rw [point_index] at degree
  rw [← degree]
  have hd := degree_graphOfEdges (X74 A es) (List.Nodup.filter _ unique)
    (fun e he => ordered e (List.mem_filter.mp he).1) (X11 w)
  have sets := congrArg (fun C : SimpleGraph Index => C.neighborSet (X11 w))
    (represented_edges A sub es cover)
  have fins : (X48 (X74 A es)).neighborFinset (X11 w) =
      (A.comap X50).neighborFinset (X11 w) :=
    Finset.coe_injective (by simpa only [coe_neighborFinset] using sets)
  exact (congrArg Finset.card fins.symm).trans hd

def X92 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (es : Piece → List X29) (p : Piece) : List X29 :=
  (es p).filter (fun e => X83 A (X47 p e))

def X57 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (es : Piece → List X29) (p : Piece) (w : X2) : ℕ :=
  (X92 A es p).countP (fun e => X79 (X11 w) (X47 p e))

theorem degree_decompose (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (es : Piece → List X29)
    (cover : ∀ e ∈ X81, e ∈ X20 es)
    (unique : (X20 es).Nodup)
    (ordered : ∀ e ∈ X20 es, e.1 < e.2) (w : X2) :
    A.degree w =
      ((List.finRange 10).map (fun p => X57 A es p w)).sum +
        (jointIndexEdges.filter (X83 A)).countP (X79 (X11 w)) := by
  rw [represented_degree A sub es cover unique ordered]
  simp only [X74, X20, List.filter_append, List.countP_append,
    List.filter_flatMap, List.countP_flatMap, Function.comp_def, add_left_inj]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [pieceIndexEdges, List.filter_map, List.countP_map, X57,
    X92, Function.comp_def]

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

def X24 (p : Piece) : List X29 :=
  if p.val % 5 = 4 then Gadget.cycleEdges else Gadget.sideEdges

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem exact_cover : ∀ e ∈ X81, e ∈ X20 X24 := by
  have certificate : X81.all (X20 X24).contains = true := by
    decide +kernel
  intro e he
  exact List.contains_iff_mem.mp (List.all_eq_true.mp certificate _ he)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem exact_unique : (X20 X24).Nodup := by decide +kernel

set_option maxRecDepth 30000 in
theorem exact_ordered : ∀ e ∈ X20 X24, e.1 < e.2 := by
  have certificate : (X20 X24).all (fun e => decide (e.1 < e.2)) = true := by
    decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp certificate _ he)

set_option maxRecDepth 30000 in
theorem raw_bounds (p : Piece) (e : X29) (he : e ∈ X24 p) :
    e.1 < e.2 ∧ e.2 < X5 p := by
  have certificate : ∀ q : Piece,
      (X24 q).all (fun e => decide (e.1 < e.2 ∧ e.2 < X5 q)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (certificate p) e he)

theorem raw_nodup (p : Piece) : (X24 p).Nodup := by
  have h : ∀ q : Piece, (X24 q).Nodup := by decide +kernel
  exact h p

def X63 (p : Piece) (e : X29) : X8 p × X8 p :=
  (X16 p e.1, X16 p e.2)

theorem point_index_inj (p : Piece) : Function.Injective (fun v => X11 (X7 p v)) :=
  X41.injective.comp (X7 p).injective

theorem rawPoint_val (p : Piece) {i : ℕ} (h : i < X5 p) : (X16 p i).val = i :=
  Nat.mod_eq_of_lt h

theorem pointPair_inj_on (p : Piece) {e f : X29}
    (he : e ∈ X24 p) (hf : f ∈ X24 p) (eq : X63 p e = X63 p f) :
    e = f := by
  have be := raw_bounds p e he
  have bf := raw_bounds p f hf
  apply Prod.ext
  · have hv := congrArg (fun x : X8 p × X8 p => x.1.val) eq
    simpa only [X63, rawPoint_val p (be.1.trans be.2), rawPoint_val p (bf.1.trans bf.2)] using hv
  · have hv := congrArg (fun x : X8 p × X8 p => x.2.val) eq
    simpa only [X63, rawPoint_val p be.2, rawPoint_val p bf.2] using hv

theorem indexed_occurrence (p : Piece) (e : X29) (he : e ∈ X24 p) (v : X8 p) :
    X79 (X11 (X7 p v)) (X47 p e) = Gadget.incidence v.val e := by
  have bounds := raw_bounds p e he
  have hleft :
      X11 (X7 p (X16 p e.1)) = X11 (X7 p v) ↔ e.1 = v.val := by
    rw [(point_index_inj p).eq_iff]
    constructor
    · intro h
      simpa only [rawPoint_val p (bounds.1.trans bounds.2)] using congrArg Fin.val h
    · intro h
      exact Fin.ext ((rawPoint_val p (bounds.1.trans bounds.2)).trans h)
  have hright :
      X11 (X7 p (X16 p e.2)) = X11 (X7 p v) ↔ e.2 = v.val := by
    rw [(point_index_inj p).eq_iff]
    constructor
    · intro h
      simpa only [rawPoint_val p bounds.2] using congrArg Fin.val h
    · intro h
      exact Fin.ext ((rawPoint_val p bounds.2).trans h)
  apply Bool.eq_iff_iff.mpr
  unfold X79 X47 X33 Gadget.incidence
  split <;> simp only [Bool.or_eq_true, beq_iff_eq, hleft, hright, or_comm]

theorem indexed_no_occurrence (p : Piece) (e : X29) (w : X2)
    (hw : w ∉ Set.range (X7 p)) :
    X79 (X11 w) (X47 p e) = false := by
  have left : X11 (X7 p (X16 p e.1)) ≠ X11 w := by
    intro h
    exact hw ⟨_, X41.injective h⟩
  have right : X11 (X7 p (X16 p e.2)) ≠ X11 w := by
    intro h
    exact hw ⟨_, X41.injective h⟩
  unfold X79 X47 X33
  split <;> simp [left, right]

def pickRaw (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) (e : X29) : Bool :=
  X83 A (X47 p e)

def X3 (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) : List X29 :=
  Gadget.kept (X24 p) (pickRaw A p) 0 (X5 p)


theorem rawSelected_mem (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) (e : X29) :
    e ∈ X3 A p ↔ e ∈ X24 p ∧ pickRaw A p e = true := by
  rw [X3, Gadget.kept_mem_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, Nat.zero_le _, ?_⟩
    simpa only [Nat.zero_add] using (raw_bounds p e h.1).1.trans (raw_bounds p e h.1).2

theorem rawSelected_picked (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) :
    (X3 A p).Perm (X92 A X24 p) := by
  apply (List.perm_ext_iff_of_nodup (Gadget.kept_nodup (raw_nodup p) _ _ _)
    ((raw_nodup p).filter _)).mpr
  intro e
  change e ∈ X3 A p ↔ e ∈ X92 A X24 p
  rw [rawSelected_mem, X92, List.mem_filter]
  rfl

theorem contribution_at (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece)
    (v : X8 p) :
    X57 A X24 p (X7 p v) = Gadget.deg (X3 A p) v.val := by
  unfold X57 Gadget.deg
  rw [(rawSelected_picked A p).countP_eq]
  apply List.countP_congr
  intro e he
  have h := indexed_occurrence p e (List.mem_filter.mp he).1 v
  rw [h]

theorem contribution_absent (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece)
    (v : X2) (h : v ∉ Set.range (X7 p)) :
    X57 A X24 p v = 0 := by
  apply List.countP_eq_zero.mpr
  intro e _
  rw [indexed_no_occurrence p e v h]
  decide

def X31 (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) :
    SimpleGraph (X8 p) :=
  X48 ((X3 A p).map (X63 p))

instance (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) :
    DecidableRel (X31 A p).Adj := graphOfEdgesDecidable _

theorem rawPieceGraph_le (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) :
    X31 A p ≤ A.comap (X7 p) := by
  intro u v h
  change u ≠ v ∧ ((u,v) ∈ (X3 A p).map (X63 p) ∨
    (v,u) ∈ (X3 A p).map (X63 p)) at h
  have lift {x y : X8 p} (he : (x,y) ∈ (X3 A p).map (X63 p)) :
      A.Adj (X7 p x) (X7 p y) := by
    obtain ⟨e, he, hxy⟩ := List.mem_map.mp he
    change (X16 p e.1, X16 p e.2) = (x,y) at hxy
    have hx : X16 p e.1 = x := congrArg Prod.fst hxy
    have hy : X16 p e.2 = y := congrArg Prod.snd hxy
    rw [← hx, ← hy]
    have chosen := (rawSelected_mem A p e).mp he
    have hsort : A.Adj (X50 (X47 p e).1) (X50 (X47 p e).2) :=
      of_decide_eq_true chosen.2
    have map := (oriented_mem_rel A X50
      (X11 (X7 p (X16 p e.1)))
      (X11 (X7 p (X16 p e.2)))).mp hsort
    simpa only [point_index] using map
  rcases h.2 with h | h
  · exact lift h
  · exact (lift h).symm

theorem rawPieceGraph_degree (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece)
    (v : X8 p) :
    (X31 A p).degree v = Gadget.deg (X3 A p) v.val := by
  unfold X31
  have nodup : ((X3 A p).map (X63 p)).Nodup := by
    apply List.Nodup.map_on _ (Gadget.kept_nodup (raw_nodup p) _ _ _)
    intro a ha b hb eq
    exact pointPair_inj_on p ((rawSelected_mem A p a).mp ha).1 ((rawSelected_mem A p b).mp hb).1 eq
  have sorted : ∀ e ∈ (X3 A p).map (X63 p), e.1 < e.2 := by
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have b := raw_bounds p r ((rawSelected_mem A p r).mp hr).1
    change (X16 p r.1).val < (X16 p r.2).val
    rw [rawPoint_val p (b.1.trans b.2), rawPoint_val p b.2]
    exact b.1
  rw [degree_graphOfEdges _ nodup sorted]
  simp only [List.countP_map, Gadget.deg]
  apply List.countP_congr
  intro e he
  have b := raw_bounds p e ((rawSelected_mem A p e).mp he).1
  simp only [Function.comp_def, X63, Gadget.incidence, Bool.or_eq_true, beq_iff_eq,
    Fin.ext_iff, rawPoint_val p (b.1.trans b.2), rawPoint_val p b.2]


theorem finRange_sum (f : Piece → ℕ) :
    ((List.finRange 10).map f).sum = ∑ p : Piece, f p := by
  rw [← List.sum_toFinset _ (List.nodup_finRange 10), List.toFinset_finRange]

set_option maxRecDepth 20000 in
theorem joint_is_port (p : Piece) (v : X8 p)
    (h : (X7 p v).1 ∈ X34) : X43 p v := by
  have table : ∀ (p : Piece) (v : X8 p), (X78 p v).1 ∈ X34 →
      X43 p v := by decide +kernel
  exact table p v h

theorem occurs_rung (w : X2) (u : X25) :
    X79 (X11 w) (X95 u) = decide (u = w.1) := by
  obtain ⟨v,l⟩ := w
  have h0 : X11 (u, 0) = X11 (v, l) ↔ u = v ∧ 0 = l := by
    constructor
    · intro h
      have e : (u,(0 : Fin 2)) = (v,l) := X41.injective h
      exact ⟨congrArg (Prod.fst : X2 → X25) e, congrArg (Prod.snd : X2 → Fin 2) e⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have h1 : X11 (u, 1) = X11 (v, l) ↔ u = v ∧ 1 = l := by
    constructor
    · intro h
      have e : (u,(1 : Fin 2)) = (v,l) := X41.injective h
      exact ⟨congrArg (Prod.fst : X2 → X25) e, congrArg (Prod.snd : X2 → Fin 2) e⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  apply Bool.eq_iff_iff.mpr
  unfold X79 X95
  simp only [Bool.or_eq_true, beq_iff_eq, h0, h1, decide_eq_true_eq]
  fin_cases l <;> simp

theorem no_joint_contribution (A : SimpleGraph X2) [DecidableRel A.Adj]
    (w : X2) (h : w.1 ∉ X34) :
    (jointIndexEdges.filter (X83 A)).countP (X79 (X11 w)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro e he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  rw [occurs_rung]
  intro hu'
  exact h ((of_decide_eq_true hu' : u = w.1) ▸ hu)

theorem degree_piece_interior (A : SimpleGraph X2) [DecidableRel A.Adj] (sub : A ≤ X26)
    (p : Piece) (v : X8 p) (interior : ¬ X43 p v) :
    A.degree (X7 p v) = (X31 A p).degree v := by
  rw [degree_decompose A sub X24 exact_cover exact_unique exact_ordered, finRange_sum,
    no_joint_contribution A _ (fun h => interior (joint_is_port p v h)), add_zero,
    rawPieceGraph_degree]
  rw [Finset.sum_eq_single p]
  · exact contribution_at A p v
  · intro q _ hqp
    apply contribution_absent
    rintro ⟨w, hw⟩
    obtain ⟨_, b, _, hp⟩ := piece_overlap hqp hw
    rw [← hp] at interior
    exact interior (piecePort_isPort p b)
  · simp


theorem ordered_pair_eq_of_oriented {u v x y : Index} (h : X33 u v = X33 x y) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  unfold X33 at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> tauto

theorem index_rung_ordered (p : X25) :
    X11 (p, 0) < X11 (p, 1) := by
  change 2 * p.val + 0 < 2 * p.val + 1
  omega

theorem chosen_edge_source (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) {u v : X2} (edge : A.Adj u v) :
    (∃ (p : Piece) (x y : X8 p),
      X7 p x = u ∧ X7 p y = v ∧ (X31 A p).Adj x y) ∨
    (∃ p ∈ X34, (u = (p,0) ∧ v = (p,1)) ∨ (u = (p,1) ∧ v = (p,0))) := by
  have member := exact_cover _ (adjacent_index_edge (sub edge))
  unfold X20 at member
  rcases List.mem_append.mp member with part | vertical
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp part
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp hp
    let x := X16 p r.1
    let y := X16 p r.2
    have pairEq : X33 (X11 (X7 p x)) (X11 (X7 p y)) =
        X33 (X11 u) (X11 v) := eq
    have he : A.Adj (X7 p x) (X7 p y) := by
      have left := oriented_mem_rel A X50 (X11 (X7 p x)) (X11 (X7 p y))
      have right := oriented_mem_rel A X50 (X11 u) (X11 v)
      rw [pairEq] at left
      simpa only [point_index] using left.mp (right.mpr (by simpa only [point_index] using edge))
    have selected : r ∈ X3 A p := by
      apply (rawSelected_mem A p r).mpr
      refine ⟨hr, ?_⟩
      exact decide_eq_true ((oriented_mem_rel A X50 _ _).mpr (by simpa only [point_index] using he))
    have localEdge : (X31 A p).Adj x y :=
      ⟨fun eq => he.ne (congrArg (X7 p) eq),
        Or.inl (List.mem_map.mpr ⟨r, selected, rfl⟩)⟩
    left
    rcases ordered_pair_eq_of_oriented pairEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨p, x, y, X41.injective hx, X41.injective hy, localEdge⟩
    · exact ⟨p, y, x, X41.injective hy, X41.injective hx, localEdge.symm⟩
  · obtain ⟨p, hp, eq⟩ := List.mem_map.mp vertical
    have pairEq : X33 (X11 (p,0)) (X11 (p,1)) = X33 (X11 u) (X11 v) := by
      simpa only [X95, X33, index_rung_ordered p, if_true] using eq
    right
    refine ⟨p, hp, ?_⟩
    rcases ordered_pair_eq_of_oriented pairEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨(X41.injective hx).symm, (X41.injective hy).symm⟩
    · exact Or.inr ⟨(X41.injective hy).symm, (X41.injective hx).symm⟩

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

section

variable {V W : Type*} [Fintype V] [Fintype W]
variable (C : SimpleGraph V) [DecidableRel C.Adj] (e : W ↪ V)
variable (A : SimpleGraph W) [DecidableRel A.Adj]

private theorem smallNeighbors_subset (hA : A ≤ C.comap e) (v : W) :
    (A.neighborFinset v).map e ⊆ C.neighborFinset (e v) := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hw
  exact (C.mem_neighborFinset (e v) (e z)).mpr (hA ((A.mem_neighborFinset v z).mp hz))

private theorem degree_lt_two_transfer (hA : A ≤ C.comap e)
    (degC : ∀ x, C.degree x ≤ 2)
    (openInRange : ∀ T : Finset V, T.Nonempty → (T : Set V) ⊆ Set.range e →
      (∀ x ∈ T, ∀ y, C.Adj x y → y ∈ T) → ∃ x ∈ T, C.degree x < 2)
    (S : Finset W) (hS : S.Nonempty)
    (closed : ∀ v ∈ S, ∀ w, A.Adj v w → w ∈ S) : ∃ v ∈ S, A.degree v < 2 := by
  by_contra! hdeg
  have edgeImage (v : W) (hv : v ∈ S) :
      (A.neighborFinset v).map e = C.neighborFinset (e v) := by
    apply Finset.eq_of_subset_of_card_le (smallNeighbors_subset C e A hA v)
    simpa only [Finset.card_map, card_neighborFinset_eq_degree] using (degC (e v)).trans (hdeg v hv)
  have imageClosed : ∀ x ∈ S.map e, ∀ y, C.Adj x y → y ∈ S.map e := by
    intro x hx y hadj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    have h : y ∈ (A.neighborFinset v).map e := by
      rw [edgeImage v hv]
      exact (C.mem_neighborFinset (e v) y).mpr hadj
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨w,closed v hv w ((A.mem_neighborFinset v w).mp hw),rfl⟩
  have within : (S.map e : Set V) ⊆ Set.range e := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    exact ⟨w,rfl⟩
  obtain ⟨x,hx,hlt⟩ := openInRange (S.map e) hS.map within imageClosed
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
  have hcard := congrArg Finset.card (edgeImage w hw)
  simp only [Finset.card_map, card_neighborFinset_eq_degree] at hcard
  have := hdeg w hw
  omega

private theorem color_has_open_port_aux {T : Type*} [DecidableEq T]
    (openColor : ∀ S : Finset W, S.Nonempty →
      (∀ u ∈ S, ∀ v, A.Adj u v → v ∈ S) → ∃ v ∈ S, A.degree v < 2)
    (ports : Finset W) (degreeInterior : ∀ v, v ∉ ports → A.degree v = 2)
    (color : W → T) (colorAdj : ∀ ⦃u v⦄, A.Adj u v → color u = color v) (v : W) :
    ∃ p ∈ ports, color p = color v ∧ A.degree p < 2 := by
  let S := Finset.univ.filter (fun w => color w = color v)
  have hs (w : W) : w ∈ S ↔ color w = color v := by simp [S]
  have closed (u : W) (hu : u ∈ S) (w : W) (huw : A.Adj u w) : w ∈ S :=
    (hs w).mpr ((colorAdj huw).symm.trans ((hs u).mp hu))
  obtain ⟨p,hp,hdeg⟩ := openColor S ⟨v,(hs v).mpr rfl⟩ closed
  have hport : p ∈ ports := by
    by_contra h
    rw [degreeInterior p h] at hdeg
    omega
  exact ⟨p,hport,(hs p).mp hp,hdeg⟩

/-- The same property holds across a restriction when the ambient graph already has a
low-degree vertex in every nonempty closed set. -/
theorem color_has_open_port_of_no_full_closed {T : Type*} [DecidableEq T]
    (hA : A ≤ C.comap e) (degC : ∀ x, C.degree x ≤ 2)
    (openAmbient : ∀ S : Finset V, S.Nonempty →
      (∀ u ∈ S, ∀ v, C.Adj u v → v ∈ S) → ∃ v ∈ S, C.degree v < 2)
    (ports : Finset W) (degreeInterior : ∀ v, v ∉ ports → A.degree v = 2)
    (color : W → T) (colorAdj : ∀ ⦃u v⦄, A.Adj u v → color u = color v) (v : W) :
    ∃ p ∈ ports, color p = color v ∧ A.degree p < 2 :=
  color_has_open_port_aux A
    (degree_lt_two_transfer C e A hA degC (fun S hs _ => openAmbient S hs))
    ports degreeInterior color colorAdj v

end
/-- Local colors together with the tags assigned to their ports after gluing. -/
structure ColorPatch (W : Type*) where
  Local : Type
  embed : Local ↪ W
  color : Local → ℕ
  port : Fin 4 → Local
  tag : Fin 4 → ℕ
  representative : ∀ v, ∃ p, color v = color (port p)
  tag_compatible : ∀ p q, color (port p) = color (port q) → tag p = tag q

/-- A family of colored patches gives one coloring when their tags agree at shared ports. -/
theorem gluePortColors {W I : Type*} (patch : I → ColorPatch W)
    (cover : ∀ x, ∃ (i : I) (v : (patch i).Local), (patch i).embed v = x)
    (overlap : ∀ (i j : I), i ≠ j → ∀ (u : (patch i).Local) (v : (patch j).Local),
      (patch i).embed u = (patch j).embed v →
      ∃ p q, u = (patch i).port p ∧ v = (patch j).port q ∧ (patch i).tag p = (patch j).tag q) :
    ∃ color : W → ℕ,
      (∀ (i : I) (u v : (patch i).Local), (patch i).color u = (patch i).color v →
        color ((patch i).embed u) = color ((patch i).embed v)) ∧
      ∀ (i : I) (p : Fin 4), color ((patch i).embed ((patch i).port p)) = (patch i).tag p := by
  classical
  let rep (i : I) (v : (patch i).Local) : Fin 4 :=
    Classical.choose ((patch i).representative v)
  let ext (i : I) (v : (patch i).Local) : ℕ := (patch i).tag (rep i v)
  have repSpec (i : I) (v : (patch i).Local) :
      (patch i).color v = (patch i).color ((patch i).port (rep i v)) :=
    Classical.choose_spec ((patch i).representative v)
  have extColor (i : I) (u v : (patch i).Local) (h : (patch i).color u = (patch i).color v) :
      ext i u = ext i v :=
    (patch i).tag_compatible _ _ ((repSpec i u).symm.trans (h.trans (repSpec i v)))
  have extPort (i : I) (p : Fin 4) : ext i ((patch i).port p) = (patch i).tag p :=
    (patch i).tag_compatible _ _ (repSpec i ((patch i).port p)).symm
  have extOverlap (i j : I) (u : (patch i).Local) (v : (patch j).Local)
      (h : (patch i).embed u = (patch j).embed v) : ext i u = ext j v := by
    by_cases e : i = j
    · subst j
      rw [(patch i).embed.injective h]
    · obtain ⟨p,q,hu,hv,htag⟩ := overlap i j e u v h
      rw [hu,hv,extPort,extPort]
      exact htag
  let piece (x : W) : I := Classical.choose (cover x)
  let lift (x : W) : (patch (piece x)).Local := Classical.choose (Classical.choose_spec (cover x))
  let color (x : W) : ℕ := ext (piece x) (lift x)
  have chooseSpec (x : W) : (patch (piece x)).embed (lift x) = x :=
    Classical.choose_spec (Classical.choose_spec (cover x))
  have colorAt (i : I) (v : (patch i).Local) : color ((patch i).embed v) = ext i v :=
    extOverlap _ _ _ _ (chooseSpec ((patch i).embed v))
  refine ⟨color, ?_, ?_⟩
  · intro i u v h
    rw [colorAt, colorAt, extColor i u v h]
  · intro i p
    rw [colorAt, extPort]

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

def physicalPorts (p : Piece) : Finset (X8 p) :=
  Finset.univ.image (X15 p)

theorem physicalPorts_spec (p : Piece) (v : X8 p) :
    v ∈ physicalPorts p ↔ X43 p v := by
  constructor
  · intro h
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
    exact piecePort_isPort p q
  · intro h
    obtain ⟨q, rfl⟩ := piecePort_exists p v h
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩

theorem physicalPort_values (p : Piece) :
    (List.finRange 4).map (fun i => (X15 p i).val) = Gadget.ports (X5 p) := by
  fin_cases p <;> decide

theorem gadgetPort_index (p : Piece) (q : Fin 4) :
    (Gadget.ports (X5 p))[q.val]! = (X15 p q).val := by
  fin_cases p <;> fin_cases q <;> decide

theorem gadgetPort_pred (p : Piece) (v : X8 p) :
    Gadget.isPort (X5 p) v.val = true ↔ X43 p v := by
  constructor
  · intro hv
    obtain ⟨q, _, h⟩ := List.mem_map.mp (by
      rw [physicalPort_values]
      exact List.contains_iff_mem.mp hv)
    have eq : X15 p q = v := Fin.ext h
    exact eq ▸ piecePort_isPort p q
  · intro hv
    obtain ⟨q, rfl⟩ := piecePort_exists p v hv
    apply List.contains_iff_mem.mpr
    rw [← physicalPort_values]
    exact List.mem_map.mpr ⟨q, by simp, rfl⟩

theorem local_full_degree (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (full : ∀ v, v.1 ≠ 0 → v.1 ≠ 76 → A.degree v = 2)
    (p : Piece) (v : X8 p) (hv : ¬ X43 p v) :
    (X31 A p).degree v = 2 := by
  rw [← degree_piece_interior A sub p v hv]
  apply full
  · intro hz
    exact hv (joint_is_port p v (hz.symm ▸ (by decide : (0 : X25) ∈ X34)))
  · intro hz
    exact hv (joint_is_port p v (hz.symm ▸ (by decide : (76 : X25) ∈ X34)))

theorem local_degree_bound (A : SimpleGraph X2) [DecidableRel A.Adj]
    (degree : ∀ v, A.degree v ≤ 2) (p : Piece) (v : X8 p) :
    (X31 A p).degree v ≤ 2 := by
  have hb : (X31 A p).degree v ≤ (A.comap (X7 p)).degree v :=
    (X31 A p).degree_le_of_le (rawPieceGraph_le A p)
  exact hb.trans ((comapDegree_le A (X7 p) v).trans (degree _))

def actualSignature (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) :
    Gadget.Signature :=
  Gadget.normalized (Gadget.status (X5 p) (X3 A p)).1

theorem actualSig_degree (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) (q : Fin 4) :
    (actualSignature A p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val := by
  have h : q.val < (Gadget.ports (X5 p)).length := by simp [Gadget.ports]
  change ((Gadget.ports (X5 p)).map (Gadget.deg (X3 A p)))[q.val]! = _
  rw [getElem!_pos _ _ (by simpa only [List.length_map] using h), List.getElem_map,
    ← getElem!_pos (Gadget.ports (X5 p)) q.val h, gadgetPort_index]

def X44 (p : Piece) : List Gadget.Signature :=
  if p.val % 5 = 4 then Gadget.cycleStates else Gadget.sideStates

end PrismCounterexample

namespace PrismCounterexample

def X6 (i : Fin 7) (l : Fin 2) : X2 :=
  (![0, 17, 34, 38, 55, 72, 76] i, l)

def X59 (p : Piece) (w : X2) : Option (X8 p) :=
  (List.finRange (X5 p)).find? fun v => decide (X78 p v = w)

@[simp] theorem lookupPiece_eq_some {p : Piece} {w : X2} {v : X8 p} :
    X59 p w = some v ↔ X7 p v = w := by
  constructor
  · intro h
    have h' := List.find?_some (p := fun x : X8 p => decide (X78 p x = w)) h
    exact of_decide_eq_true h'
  · intro h
    cases he : X59 p w with
    | none =>
      have hno := List.find?_eq_none.mp he v (List.mem_finRange v)
      exact (hno (decide_eq_true h)).elim
    | some u =>
      have hu : X7 p u = w := by
        have h' := List.find?_some (p := fun x : X8 p => decide (X78 p x = w)) he
        exact of_decide_eq_true h'
      exact congrArg some ((X7 p).injective (hu.trans h.symm))

@[simp] theorem lookupPiece_eq_none {p : Piece} {w : X2} :
    X59 p w = none ↔ w ∉ Set.range (X7 p) := by
  constructor
  · rintro h ⟨v, hv⟩
    rw [lookupPiece_eq_some.mpr hv] at h
    cases h
  · intro h
    cases he : X59 p w with
    | none => rfl
    | some v => exact (h ⟨v, lookupPiece_eq_some.mp he⟩).elim

/-- For each joint, record the incident pieces and the offset of the port for layer zero. -/
def X35 (i : Fin 7) : List (Piece × ℕ) :=
  ![[(0,0),(1,0)],
    [(0,18),(1,18),(2,18),(3,18)],
    [(2,0),(3,0),(4,0)],
    [(4,8),(5,0),(6,0)],
    [(5,18),(6,18),(7,18),(8,18)],
    [(7,0),(8,0),(9,0)],
    [(9,8)]] i

private def incidences (ps : List Piece) (w : X2) :
    List (Σ p : Piece, X8 p) :=
  ps.filterMap fun p => (X59 p w).map fun v => ⟨p, v⟩

private theorem joint_incidences (i : Fin 7) (l : Fin 2) :
    incidences (List.finRange 10) (X6 i l) =
      (X35 i).map (fun e => ⟨e.1, X16 e.1 (e.2 + l.val)⟩) := by
  fin_cases i <;> fin_cases l <;> rfl

private theorem incidences_sum (f : (p : Piece) → X8 p → ℕ)
    (ps : List Piece) (w : X2) :
    (ps.map fun p => ((X59 p w).map (f p)).getD 0).sum =
      ((incidences ps w).map fun e => f e.1 e.2).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [incidences] at ih
    cases he : X59 p w <;> simp [incidences, he, ih]

theorem joint_contribution_sum (f : (p : Piece) → X8 p → ℕ)
    (i : Fin 7) (l : Fin 2) :
    ((List.finRange 10).map (fun p => ((X59 p (X6 i l)).map (f p)).getD 0)).sum =
      ((X35 i).map (fun e => f e.1 (X16 e.1 (e.2 + l.val)))).sum := by
  rw [incidences_sum, joint_incidences]
  simp [List.map_map, Function.comp_def]

theorem contribution_via_lookup
    (d : Piece → X2 → ℕ) (f : (p : Piece) → X8 p → ℕ)
    (at_piece : ∀ p v, d p (X7 p v) = f p v)
    (absent : ∀ p w, w ∉ Set.range (X7 p) → d p w = 0)
    (p : Piece) (w : X2) :
    d p w = ((X59 p w).map (f p)).getD 0 := by
  cases he : X59 p w with
  | none => exact absent p w (lookupPiece_eq_none.mp he)
  | some v => rw [← lookupPiece_eq_some.mp he]; exact at_piece p v

theorem joint_contribution_of
    (d : Piece → X2 → ℕ) (f : (p : Piece) → X8 p → ℕ)
    (at_piece : ∀ p v, d p (X7 p v) = f p v)
    (absent : ∀ p w, w ∉ Set.range (X7 p) → d p w = 0)
    (i : Fin 7) (l : Fin 2) :
    ((List.finRange 10).map (fun p => d p (X6 i l))).sum =
      ((X35 i).map (fun e => f e.1 (X16 e.1 (e.2 + l.val)))).sum := by
  simp only [contribution_via_lookup d f at_piece absent]
  exact joint_contribution_sum f i l

/-- Exactly one of the seven possible joining rungs can be incident at a fixed joint. -/
theorem joint_positions_count (i : Fin 7) (f : X25 → Bool) :
    X34.countP (fun x => (x == (X6 i 0).1) && f x) =
      (f (X6 i 0).1).toNat := by
  fin_cases i <;> simp [X34, X6, List.countP_cons, Bool.toNat]

theorem joint_rung_count {V : Type} [DecidableEq V] (encode : X2 ↪ V)
    (pick : (V × V) → Bool) (i : Fin 7) (l : Fin 2) :
    (((jointRungs.map fun e => (encode e.1, encode e.2)).filter pick).countP (fun e =>
      e.1 == encode (X6 i l) || e.2 == encode (X6 i l))) =
        (pick (encode (X6 i 0), encode (X6 i 1))).toNat := by
  rw [List.countP_filter, List.countP_map, jointRungs, List.countP_map]
  change _ = (pick (encode ((X6 i 0).1, 0), encode ((X6 i 0).1, 1))).toNat
  rw [← joint_positions_count i (fun x => pick (encode (x, 0), encode (x, 1)))]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply]
  have h : (encode (x, 0) == encode (X6 i l) ||
      encode (x, 1) == encode (X6 i l)) = (x == (X6 i 0).1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq, encode.injective.eq_iff]
    fin_cases l <;> simp [X6, Prod.ext_iff]
  rw [h]

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph

def X12 (A : SimpleGraph X2) [DecidableRel A.Adj] (i : Fin 7) : Bool :=
  decide (A.Adj (X6 i 0) (X6 i 1))

@[simp] theorem jointRungSelected_eq_true (A : SimpleGraph X2) [DecidableRel A.Adj]
    (i : Fin 7) : X12 A i = true ↔ A.Adj (X6 i 0) (X6 i 1) := by
  simp [X12]

private theorem joint_port_bound (i : Fin 7) (l : Fin 2) :
    ∀ e ∈ X35 i, e.2 + l.val < X5 e.1 := by
  have h : (X35 i).all (fun e => decide (e.2 + l.val < X5 e.1)) = true := by
    fin_cases i <;> fin_cases l <;> rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

theorem joint_index_rung_count (A : SimpleGraph X2) [DecidableRel A.Adj]
    (i : Fin 7) (l : Fin 2) :
    (jointIndexEdges.filter (X83 A)).countP (X79 (X11 (X6 i l))) =
      (X12 A i).toNat := by
  change ((X34.map fun x => (X11 (x,0), X11 (x,1))).filter
    (X83 A)).countP (fun e => e.1 == X11 (X6 i l) ||
      e.2 == X11 (X6 i l)) = (X12 A i).toNat
  have h := joint_rung_count X41.toEmbedding (X83 A) i l
  simpa only [jointRungs, List.map_map, Function.comp_def, Equiv.coe_toEmbedding, X41,
    Equiv.coe_fn_mk, X83, point_index, X12] using h

theorem joint_degree_eq (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (i : Fin 7) (l : Fin 2) :
    A.degree (X6 i l) =
      ((X35 i).map (fun e =>
        Gadget.deg (X3 A e.1) (e.2 + l.val))).sum + (X12 A i).toNat := by
  rw [degree_decompose A sub X24 exact_cover exact_unique exact_ordered]
  rw [joint_contribution_of _ _ (contribution_at A) (contribution_absent A) i l]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    rw [rawPoint_val _ (joint_port_bound i l e he)]
  · exact joint_index_rung_count A i l

theorem degree_joint0 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (l : Fin 2) :
    A.degree (X6 0 l) =
      Gadget.deg (X3 A 0) l.val +
      Gadget.deg (X3 A 1) l.val +
      (X12 A 0).toNat := by
  simpa [X35, add_assoc] using joint_degree_eq A sub 0 l

theorem degree_joint1 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (l : Fin 2) :
    A.degree (X6 1 l) =
      Gadget.deg (X3 A 0) (18 + l.val) +
      Gadget.deg (X3 A 1) (18 + l.val) +
      Gadget.deg (X3 A 2) (18 + l.val) +
      Gadget.deg (X3 A 3) (18 + l.val) +
      (X12 A 1).toNat := by
  simpa [X35, add_assoc] using joint_degree_eq A sub 1 l

theorem degree_joint2 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (l : Fin 2) :
    A.degree (X6 2 l) =
      Gadget.deg (X3 A 2) l.val +
      Gadget.deg (X3 A 3) l.val +
      Gadget.deg (X3 A 4) l.val +
      (X12 A 2).toNat := by
  simpa [X35, add_assoc] using joint_degree_eq A sub 2 l

theorem degree_joint3 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (l : Fin 2) :
    A.degree (X6 3 l) =
      Gadget.deg (X3 A 4) (8 + l.val) +
      Gadget.deg (X3 A 5) l.val +
      Gadget.deg (X3 A 6) l.val +
      (X12 A 3).toNat := by
  simpa [X35, add_assoc] using joint_degree_eq A sub 3 l

theorem degree_joint4 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (l : Fin 2) :
    A.degree (X6 4 l) =
      Gadget.deg (X3 A 5) (18 + l.val) +
      Gadget.deg (X3 A 6) (18 + l.val) +
      Gadget.deg (X3 A 7) (18 + l.val) +
      Gadget.deg (X3 A 8) (18 + l.val) +
      (X12 A 4).toNat := by
  simpa [X35, add_assoc] using joint_degree_eq A sub 4 l

theorem degree_joint5 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (l : Fin 2) :
    A.degree (X6 5 l) =
      Gadget.deg (X3 A 7) l.val +
      Gadget.deg (X3 A 8) l.val +
      Gadget.deg (X3 A 9) l.val +
      (X12 A 5).toNat := by
  simpa [X35, add_assoc] using joint_degree_eq A sub 5 l

theorem degree_joint6 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (l : Fin 2) :
    A.degree (X6 6 l) =
      Gadget.deg (X3 A 9) (8 + l.val) +
      (X12 A 6).toNat := by
  simpa [X35] using joint_degree_eq A sub 6 l

end PrismCounterexample

namespace PrismCounterexample.Gadget

def X40 (offset : ℕ) (tagList : List ℕ) : List Edge :=
  (List.range 4).flatMap fun i =>
    ((List.range 4).filter fun j => i < j && tagList[i]! == tagList[j]!).map fun j => (offset+i, offset+j)

def projected (d : List ℕ) (tagArray : Array ℕ) (outer : List ℕ) : Option Signature :=
  let tags := outer.map fun o => tagArray[o]!
  let free := (d.zip tags).filterMap fun (v,a) => if v < 2 then some a else none
  if tagArray.toList.all free.contains then some (normalized (d,tags)) else none

def X52 (s t : Signature) : Array ℕ :=
  X99 4 (X40 0 s.2 ++ X40 0 t.2)

def X84 (s : Signature) : Signature :=
  normalized (s.1.drop 2 ++ s.1.take 2, s.2.drop 2 ++ s.2.take 2)

end PrismCounterexample.Gadget

namespace PrismCounterexample.Gadget

/-- Numbering of the two copies of all seven articulation or endpoint vertices. -/
def X68 (p : Fin 10) (q : Fin 4) : Fin 14 :=
  ![![0,1,2,3], ![0,1,2,3], ![4,5,2,3], ![4,5,2,3], ![4,5,6,7],
    ![6,7,8,9], ![6,7,8,9], ![10,11,8,9], ![10,11,8,9], ![10,11,12,13]] p q

def X62 (i : Fin 5) : Fin 14 := ⟨2*(i.val+1), by omega⟩

def X53 (i : Fin 5) : Fin 14 := ⟨2*(i.val+1)+1, by omega⟩

def X93 (i : Fin 4) : Fin 14 := ![0,1,12,13] i

private def slotEdge (p : Fin 10) (e : Edge) : Edge :=
  ((X68 p ⟨e.1 % 4, by omega⟩).val, (X68 p ⟨e.2 % 4, by omega⟩).val)

def wholeTagEdges (states : Fin 10 → Signature) (rungs : Fin 5 → Bool) : List Edge :=
  ((List.finRange 10).flatMap fun p => ((X40 0 (states p).2).map (slotEdge p))) ++
    (((List.finRange 5).filter rungs).map fun i => ((X62 i).val, (X53 i).val))

/-- The label array of the entire two-block restriction on its fourteen physical slots. -/
def wholeTags (states : Fin 10 → Signature) (rungs : Fin 5 → Bool) : Array ℕ :=
  X99 14 (wholeTagEdges states rungs)

@[simp] theorem wholeTags_size (states : Fin 10 → Signature) (rungs : Fin 5 → Bool) :
    (wholeTags states rungs).size = 14 := by simp [wholeTags]

end PrismCounterexample.Gadget

namespace PrismCounterexample.Gadget

theorem mem_sameLabelEdges_iff (offset : ℕ) (cs : List ℕ) (a b : ℕ) :
    (a,b) ∈ X40 offset cs ↔
      ∃ (i j : ℕ), i < 4 ∧ j < 4 ∧ i < j ∧ cs[i]! = cs[j]! ∧
        a = offset + i ∧ b = offset + j := by
  simp only [X40, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,⟨hj,hh,he⟩,ha,hb⟩
    exact ⟨i,j,hi,hj,hh,he,ha.symm,hb.symm⟩
  · rintro ⟨i,j,hi,hj,hh,he,ha,hb⟩
    exact ⟨i,hi,j,⟨hj,hh,he⟩,ha.symm,hb.symm⟩

private theorem sameLabelEdges_bounds (offset : ℕ) (cs : List ℕ) {n : ℕ}
    (h : offset + 4 ≤ n) (e : Edge) (he : e ∈ X40 offset cs) :
    e.1 < n ∧ e.2 < n := by
  obtain ⟨i,j,hi,hj,_,_,h₁,h₂⟩ := (mem_sameLabelEdges_iff offset cs e.1 e.2).mp he
  omega

private theorem tags_identify (n off : ℕ) (cs : List ℕ) (es : List Edge)
    (contained : ∀ e ∈ X40 off cs, e ∈ es)
    (bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (i j : Fin 4) (h : cs[i.val]! = cs[j.val]!) :
    (X99 n es)[off + i.val]! = (X99 n es)[off + j.val]! := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hlt
  · have ht := (mem_sameLabelEdges_iff off cs (off+i.val) (off+j.val)).mpr
      ⟨i.val,j.val,i.isLt,j.isLt,hlt,h,rfl,rfl⟩
    exact labels_eq_of_mem n es bounds _ (contained _ ht)
  · rw [heq]
  · have ht := (mem_sameLabelEdges_iff off cs (off+j.val) (off+i.val)).mpr
      ⟨j.val,i.val,j.isLt,i.isLt,hlt,h.symm,rfl,rfl⟩
    exact (labels_eq_of_mem n es bounds _ (contained _ ht)).symm

private theorem parallelEdgeBounds (s t : Signature) (e : Edge)
    (h : e ∈ X40 0 s.2 ++ X40 0 t.2) : e.1 < 4 ∧ e.2 < 4 := by
  rcases List.mem_append.mp h with h | h
  · exact sameLabelEdges_bounds 0 s.2 (by decide) _ h
  · exact sameLabelEdges_bounds 0 t.2 (by decide) _ h

theorem parallelTags_left (s t : Signature) (i j : Fin 4) (h : s.2[i.val]! = s.2[j.val]!) :
    (X52 s t)[i.val]! = (X52 s t)[j.val]! := by
  simpa [X52] using tags_identify 4 0 s.2 _
    (fun e he => List.mem_append.mpr (Or.inl he)) (parallelEdgeBounds s t) i j h

theorem parallelTags_right (s t : Signature) (i j : Fin 4) (h : t.2[i.val]! = t.2[j.val]!) :
    (X52 s t)[i.val]! = (X52 s t)[j.val]! := by
  simpa [X52] using tags_identify 4 0 t.2 _
    (fun e he => List.mem_append.mpr (Or.inr he)) (parallelEdgeBounds s t) i j h

/-- Normalization preserves the equality relation of any two in-range labels. -/
theorem normalized_eq_iff (d cs : List ℕ) (i j : Fin cs.length) :
    (normalized (d,cs)).2[i.val]! = (normalized (d,cs)).2[j.val]! ↔ cs[i.val]! = cs[j.val]! := by
  let m := cs.map fun x => cs.idxOf x
  have hi : i.val < m.length := by simp [m, i.isLt]
  have hj : j.val < m.length := by simp [m, j.isLt]
  change m[i.val]! = m[j.val]! ↔ _
  rw [getElem!_pos m _ hi, getElem!_pos m _ hj,
    getElem!_pos cs _ i.isLt, getElem!_pos cs _ j.isLt]
  simp only [m, List.getElem_map]
  exact List.idxOf_inj (List.getElem_mem i.isLt)

/-- The projection succeeds whenever every input tag occurs at an outer port with degree below two. -/
theorem projected_of_open (d : List ℕ) (cs : Array ℕ) (outer : List ℕ)
    (length : d.length = outer.length)
    (h : ∀ i : Fin cs.size, ∃ j : Fin outer.length,
      d[j.val]! < 2 ∧ cs[outer[j.val]!]! = cs[i.val]!) :
    projected d cs outer = some (normalized (d, outer.map fun o => cs[o]!)) := by
  let tags := outer.map fun o => cs[o]!
  let free := (d.zip tags).filterMap fun (v,a) => if v < 2 then some a else none
  have hfree : cs.toList.all free.contains = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < cs.size := by simpa using hi
    obtain ⟨j,hj,hj'⟩ := h ⟨i,hi'⟩
    have hjd : j.val < d.length := by simp [length, j.isLt]
    have hjt : j.val < tags.length := by simp [tags, j.isLt]
    have hjz : j.val < (d.zip tags).length := by simp [List.length_zip,hjd,hjt]
    apply List.elem_iff.mpr
    apply List.mem_filterMap.mpr
    refine ⟨(d.zip tags)[j.val], List.getElem_mem hjz, ?_⟩
    rw [List.getElem_zip, ← getElem!_pos d _ hjd, ← getElem!_pos tags _ hjt]
    simp only [hj, if_true, Option.some.injEq]
    rw [getElem!_pos tags _ hjt]
    simp only [tags, List.getElem_map]
    rw [← getElem!_pos outer _ j.isLt, hj', getElem!_pos cs _ hi']
    exact he
  change (if cs.toList.all free.contains then some (normalized (d,tags)) else none) = _
  rw [if_pos hfree]

/-- A glued edge-invariant coloring of the actual restricted graph certifies its projected state. -/
theorem projected_from_coloring {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (C : SimpleGraph V) [DecidableRel C.Adj] (e : W ↪ V)
    (A : SimpleGraph W) [DecidableRel A.Adj] (hA : A ≤ C.comap e)
    (degC : ∀ x, C.degree x ≤ 2)
    (openAmbient : ∀ S : Finset V, S.Nonempty →
       (∀ u ∈ S, ∀ v, C.Adj u v → v ∈ S) → ∃ v ∈ S, C.degree v < 2)
    (d : List ℕ) (tags : Array ℕ) (outer : List ℕ) (length : d.length = outer.length)
    (site : Fin tags.size → W) (pick : Fin outer.length → W)
    (degreeInterior : ∀ v, (∀ j, v ≠ pick j) → A.degree v = 2)
    (color : W → ℕ) (colorAdj : ∀ ⦃u v⦄, A.Adj u v → color u = color v)
    (matchSite : ∀ i, color (site i) = tags[i.val]!)
    (matchPick : ∀ j, color (pick j) = tags[outer[j.val]!]! ∧ A.degree (pick j) = d[j.val]!) :
    projected d tags outer = some (normalized (d, outer.map fun o => tags[o]!)) := by
  apply projected_of_open _ _ _ length
  intro i
  let ports : Finset W := Finset.univ.image pick
  have hInterior (v : W) (hv : v ∉ ports) : A.degree v = 2 := by
    apply degreeInterior v
    intro j h
    exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
  obtain ⟨p,hp,hcolor,hdeg⟩ := color_has_open_port_of_no_full_closed C e A hA degC
    openAmbient ports hInterior color colorAdj (site i)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  rw [(matchPick j).1, matchSite i] at hcolor
  rw [(matchPick j).2] at hdeg
  exact ⟨j,hdeg,hcolor⟩

/-- A patch cover with numbered port sites gives a coloring of the glued graph. -/
theorem glueColorFromTags {W I : Type*} (A : SimpleGraph W) (tags : Array ℕ)
    (site : Fin tags.size → W) (siteInj : Function.Injective site)
    (patch : I → ColorPatch W) (slot : I → Fin 4 → Fin tags.size)
    (portSite : ∀ i p, (patch i).embed ((patch i).port p) = site (slot i p))
    (portTag : ∀ i p, (patch i).tag p = tags[(slot i p).val]!)
    (siteCover : ∀ j, ∃ i p, slot i p = j)
    (cover : ∀ x, ∃ (i : I) (v : (patch i).Local), (patch i).embed v = x)
    (overlap : ∀ (i j : I), i ≠ j → ∀ (u : (patch i).Local) (v : (patch j).Local),
      (patch i).embed u = (patch j).embed v → ∃ p q, u = (patch i).port p ∧ v = (patch j).port q)
    (edgeSource : ∀ u v, A.Adj u v →
      (∃ (i : I) (a b : (patch i).Local), (patch i).embed a = u ∧ (patch i).embed b = v ∧
        (patch i).color a = (patch i).color b) ∨
      (∃ a b : Fin tags.size, site a = u ∧ site b = v ∧ tags[a.val]! = tags[b.val]!)) :
    ∃ color : W → ℕ, (∀ ⦃u v⦄, A.Adj u v → color u = color v) ∧
      ∀ j, color (site j) = tags[j.val]! := by
  have inter (i j : I) (hij : i ≠ j) (u : (patch i).Local) (v : (patch j).Local)
      (h : (patch i).embed u = (patch j).embed v) :
      ∃ p q, u = (patch i).port p ∧ v = (patch j).port q ∧ (patch i).tag p = (patch j).tag q := by
    obtain ⟨p,q,rfl,rfl⟩ := overlap i j hij u v h
    have eqSlot : slot i p = slot j q := siteInj ((portSite i p).symm.trans (h.trans (portSite j q)))
    exact ⟨p,q,rfl,rfl,by rw [portTag,portTag,eqSlot]⟩
  obtain ⟨color,sourceColor,colorPort⟩ := gluePortColors patch cover inter
  have siteColor (j : Fin tags.size) : color (site j) = tags[j.val]! := by
    obtain ⟨i,p,rfl⟩ := siteCover j
    rw [← portSite, colorPort, portTag]
  exact ⟨color, fun u v h => by
    rcases edgeSource u v h with ⟨i,a,b,rfl,rfl,e⟩ | ⟨a,b,rfl,rfl,e⟩
    · exact sourceColor i a b e
    · rw [siteColor, siteColor, e], siteColor⟩

end PrismCounterexample.Gadget

namespace PrismCounterexample.Gadget

def X28 (s t : Signature) : List ℕ :=
  (List.range 4).map fun i => s.1[i]! + t.1[i]!

def X18 (s t : Signature) : Signature :=
  normalized (X28 s t, (List.range 4).map fun i => (X52 s t)[i]!)

def X58 : List Signature := [
  ([0, 0, 2, 2], [0, 1, 2, 2]),
  ([0, 1, 1, 2], [0, 1, 1, 1]),
  ([0, 1, 2, 1], [0, 1, 1, 1]),
  ([0, 2, 0, 2], [0, 1, 2, 1]),
  ([0, 2, 1, 1], [0, 1, 1, 1]),
  ([0, 2, 2, 0], [0, 1, 1, 3]),
  ([0, 2, 2, 2], [0, 1, 1, 1]),
  ([1, 0, 1, 2], [0, 1, 0, 0]),
  ([1, 0, 2, 1], [0, 1, 0, 0]),
  ([1, 1, 0, 2], [0, 0, 2, 0]),
  ([1, 1, 1, 1], [0, 1, 0, 1]),
  ([1, 1, 1, 1], [0, 1, 1, 0]),
  ([1, 1, 2, 0], [0, 0, 0, 3]),
  ([1, 1, 2, 2], [0, 0, 0, 0]),
  ([1, 1, 2, 2], [0, 0, 2, 2]),
  ([1, 2, 1, 2], [0, 0, 0, 0]),
  ([1, 2, 1, 2], [0, 1, 0, 1]),
  ([1, 2, 2, 1], [0, 0, 0, 0]),
  ([1, 2, 2, 1], [0, 1, 1, 0]),
  ([2, 0, 0, 2], [0, 1, 2, 0]),
  ([2, 0, 1, 1], [0, 1, 0, 0]),
  ([2, 0, 2, 0], [0, 1, 0, 3]),
  ([2, 0, 2, 2], [0, 1, 0, 0]),
  ([2, 1, 1, 2], [0, 0, 0, 0]),
  ([2, 1, 1, 2], [0, 1, 1, 0]),
  ([2, 1, 2, 1], [0, 0, 0, 0]),
  ([2, 1, 2, 1], [0, 1, 0, 1]),
  ([2, 2, 0, 2], [0, 0, 2, 0]),
  ([2, 2, 1, 1], [0, 0, 0, 0]),
  ([2, 2, 2, 0], [0, 0, 0, 3]),
  ([2, 2, 2, 2], [0, 0, 0, 0]),
  ([2, 2, 2, 2], [0, 0, 2, 2]),
  ([2, 2, 2, 2], [0, 1, 0, 1]),
  ([2, 2, 2, 2], [0, 1, 1, 0])]

def X46 : List Signature := X58.map X84

def X51 : List ℕ := [0,1,12,13]

def lineEdges (blocks : List Signature) (rungs : List Bool) : List Edge :=
  ((List.range 6).flatMap fun i => X40 (2*i) (blocks[i]!.2)) ++
    (((List.range 5).filter fun i => rungs[i]!).map fun i => (2*i+2,2*i+3))

def X56 (blocks : List Signature) (rungs : List Bool) : Array ℕ :=
  X99 14 (lineEdges blocks rungs)

def X45 (blocks : List Signature) : List ℕ :=
  [blocks[0]!.1[0]!, blocks[0]!.1[1]!, blocks[5]!.1[2]!, blocks[5]!.1[3]!]

def X73 (a b : Signature) (rung : Bool) : Bool :=
  let r := if rung then 1 else 0
  decide (a.1[2]! + b.1[0]! + r = 2 ∧ a.1[3]! + b.1[1]! + r = 2)

def X87 (previous : Signature) (possible : List Signature) : List (Signature × Bool) :=
  possible.flatMap fun s =>
    [false,true].filterMap fun r => if X73 previous s r then some (s,r) else none

theorem allowedNext_mem {previous state : Signature} {possible : List Signature} {rung : Bool}
    (hs : state ∈ possible) (hr : X73 previous state rung = true) :
    (state,rung) ∈ X87 previous possible := by
  refine List.mem_flatMap.mpr ⟨state, hs, List.mem_filterMap.mpr ⟨rung, by cases rung <;> simp, ?_⟩⟩
  rw [if_pos hr]

def rejectLine (blocks : List Signature) (rungs : List Bool) : Bool :=
  (projected (X45 blocks) (X56 blocks rungs) X51).isNone

def X19 (j₁ : Signature) : Bool :=
  (X87 j₁ X46).all fun (l₁,a) =>
  (X87 l₁ cycleStates).all fun (r₁,b) =>
  (X87 r₁ X58).all fun (j₂,c) =>
  (X87 j₂ X46).all fun (l₂,d) =>
  (X87 l₂ cycleStates).all fun (r₂,e) =>
    rejectLine [j₁,l₁,r₁,j₂,l₂,r₂] [a,b,c,d,e]

end PrismCounterexample.Gadget

namespace PrismCounterexample.Gadget

open SimpleGraph

/-- The physical vertex indicated by each of the fourteen numbered port slots. -/
def X21 (j : Fin 14) : X2 :=
  X6 ⟨j.val / 2, by omega⟩ ⟨j.val % 2, by omega⟩

private theorem physicalSite_table :
    ∀ i j : Fin 14, X21 i = X21 j → i = j := by decide +kernel

private theorem siteCover_table : ∀ j : Fin 14, ∃ p : Piece, ∃ q : Fin 4,
    X68 p q = j := by decide +kernel

theorem port_is_physical (p : Piece) (q : Fin 4) :
    X7 p (X15 p q) = X21 (X68 p q) := by
  have h : ∀ (p : Piece) (q : Fin 4), X78 p (X15 p q) = X21 (X68 p q) := by
    decide +kernel
  exact h p q

@[simp] theorem physical_rung_left (i : Fin 5) :
    X21 (X62 i) = X6 ⟨i.val+1,by omega⟩ 0 := by
  fin_cases i <;> rfl

@[simp] theorem physical_rung_right (i : Fin 5) :
    X21 (X53 i) = X6 ⟨i.val+1,by omega⟩ 1 := by
  fin_cases i <;> rfl

private theorem outerPort_index (i : Fin 4) : X51[i.val]! = (X93 i).val := by
  fin_cases i <;> rfl

/-- An actual graph with no closed 2-regular component gives an accepting physical-port state. -/
theorem projectedPhysical_some (A : SimpleGraph X2) [DecidableRel A.Adj]
    (degA : ∀ x, A.degree x ≤ 2)
    (openA : ∀ S : Finset X2, S.Nonempty →
      (∀ u ∈ S, ∀ v, A.Adj u v → v ∈ S) → ∃ v ∈ S, A.degree v < 2)
    (tags : Array ℕ) (tagSize : tags.size = 14)
    (localColor : ∀ p : Piece, X8 p → ℕ)
    (representative : ∀ p v, ∃ q, localColor p v = localColor p (X15 p q))
    (tagEq : ∀ p q q', localColor p (X15 p q) = localColor p (X15 p q') →
      tags[(X68 p q).val]! = tags[(X68 p q').val]!)
    (rungs : Fin 5 → Bool)
    (tagRung : ∀ i, rungs i = true → tags[(X62 i).val]! = tags[(X53 i).val]!)
    (edgeSource : ∀ u v, A.Adj u v →
      (∃ (p : Piece) (a b : X8 p), X7 p a = u ∧ X7 p b = v ∧
        localColor p a = localColor p b) ∨
      (∃ i, rungs i = true ∧
        ((X21 (X62 i) = u ∧ X21 (X53 i) = v) ∨
        (X21 (X53 i) = u ∧ X21 (X62 i) = v))))
    (d : List ℕ) (dLength : d.length = 4)
    (dSpec : ∀ i : Fin 4, A.degree (X21 (X93 i)) = d[i.val]!)
    (interior : ∀ v : X2, v.1 ≠ 0 → v.1 ≠ 76 → A.degree v = 2) :
    projected d tags X51 = some (normalized (d, X51.map fun o => tags[o]!)) := by
  let site (i : Fin tags.size) : X2 := X21 (i.cast tagSize)
  have siteInj : Function.Injective site := by
    intro i j hij
    have h := physicalSite_table (i.cast tagSize) (j.cast tagSize) hij
    exact Fin.ext (congrArg (fun a : Fin 14 => a.val) h)
  let patch (p : Piece) : ColorPatch X2 :=
    ⟨X8 p, X7 p, localColor p, X15 p,
      fun q => tags[(X68 p q).val]!, representative p, tagEq p⟩
  let slot (p : Piece) (q : Fin 4) : Fin tags.size := (X68 p q).cast tagSize.symm
  have hSiteCover (j : Fin tags.size) : ∃ p q, slot p q = j := by
    obtain ⟨p,q,h⟩ := siteCover_table (j.cast tagSize)
    exact ⟨p,q,Fin.ext (congrArg (fun a : Fin 14 => a.val) h)⟩
  have hEdges (u v : X2) (h : A.Adj u v) :
      (∃ (p : Piece) (a b : (patch p).Local), (patch p).embed a = u ∧ (patch p).embed b = v ∧
        (patch p).color a = (patch p).color b) ∨
      (∃ a b : Fin tags.size, site a = u ∧ site b = v ∧ tags[a.val]! = tags[b.val]!) := by
    rcases edgeSource u v h with he | ⟨i,hi,he | he⟩
    · exact Or.inl he
    · exact Or.inr ⟨(X62 i).cast tagSize.symm,(X53 i).cast tagSize.symm,
        he.1,he.2,tagRung i hi⟩
    · exact Or.inr ⟨(X53 i).cast tagSize.symm,(X62 i).cast tagSize.symm,
        he.1,he.2,(tagRung i hi).symm⟩
  obtain ⟨color,colorAdj,matchSite⟩ := glueColorFromTags A tags site siteInj patch slot
    (fun p q => port_is_physical p q) (fun _ _ => rfl) hSiteCover piece_cover
    (fun _ _ hij _ _ h => by
      obtain ⟨p,q,hp,hq⟩ := piece_overlap hij h
      exact ⟨p,q,hp.symm,hq.symm⟩) hEdges
  let pick (i : Fin X51.length) : X2 := X21 (X93 i)
  have dEq : d.length = X51.length := dLength
  have hInterior (v : X2) (avoid : ∀ j, v ≠ pick j) : A.degree v = 2 := by
    apply interior
    · intro h
      obtain ⟨p,k⟩ := v
      change p = 0 at h
      subst p
      fin_cases k
      · exact avoid ⟨0,by decide⟩ rfl
      · exact avoid ⟨1,by decide⟩ rfl
    · intro h
      obtain ⟨p,k⟩ := v
      change p = 76 at h
      subst p
      fin_cases k
      · exact avoid ⟨2,by decide⟩ rfl
      · exact avoid ⟨3,by decide⟩ rfl
  have hPick (i : Fin X51.length) :
      color (pick i) = tags[X51[i.val]!]! ∧ A.degree (pick i) = d[i.val]! := by
    refine ⟨?_,dSpec i⟩
    rw [outerPort_index i]
    exact matchSite ((X93 i).cast tagSize.symm)
  exact projected_from_coloring A (Function.Embedding.refl _) A (fun _ _ h => h)
    degA openA d tags X51 dEq site pick hInterior color colorAdj matchSite hPick

end PrismCounterexample.Gadget

namespace PrismCounterexample.Gadget

def X17 (states : Fin 10 → Signature) : List Signature :=
  [X18 (states 0) (states 1), X84 (X18 (states 2) (states 3)), states 4,
   X18 (states 5) (states 6), X84 (X18 (states 7) (states 8)), states 9]

private def X97 (p : Fin 10) : Fin 6 := ![0,0,1,1,2,3,3,4,4,5] p

private def withinBlock (p : Fin 10) (q : Fin 4) : Fin 4 :=
  if p.val = 2 ∨ p.val = 3 ∨ p.val = 7 ∨ p.val = 8 then q + 2 else q

private theorem slot_value (p : Fin 10) (i : Fin 4) :
    (X68 p i).val = 2*(X97 p).val + (withinBlock p i).val := by
  have h : ∀ (p : Fin 10) (i : Fin 4),
      (X68 p i).val = 2*(X97 p).val + (withinBlock p i).val := by decide +kernel
  exact h p i

private theorem range4_map_at (f : ℕ → ℕ) (i : Fin 4) :
    ((List.range 4).map f)[i.val]! = f i.val := by fin_cases i <;> rfl

private theorem rawParallel_label_eq_iff (s t : Signature) (i j : Fin 4) :
    (X18 s t).2[i.val]! = (X18 s t).2[j.val]! ↔
      (X52 s t)[i.val]! = (X52 s t)[j.val]! := by
  let tags := (List.range 4).map fun k => (X52 s t)[k]!
  have hlen : tags.length = 4 := by simp [tags]
  change (normalized (X28 s t,tags)).2[i.val]! =
    (normalized (X28 s t,tags)).2[j.val]! ↔ _
  rw [normalized_eq_iff _ tags ⟨i.val,by rw [hlen]; exact i.isLt⟩
    ⟨j.val,by rw [hlen]; exact j.isLt⟩]
  exact iff_of_eq (congrArg₂ Eq (range4_map_at _ i) (range4_map_at _ j))

private theorem rawParallel_left (s t : Signature) (i j : Fin 4)
    (h : s.2[i.val]! = s.2[j.val]!) :
    (X18 s t).2[i.val]! = (X18 s t).2[j.val]! :=
  (rawParallel_label_eq_iff s t i j).mpr (parallelTags_left s t i j h)

private theorem rawParallel_right (s t : Signature) (i j : Fin 4)
    (h : t.2[i.val]! = t.2[j.val]!) :
    (X18 s t).2[i.val]! = (X18 s t).2[j.val]! :=
  (rawParallel_label_eq_iff s t i j).mpr (parallelTags_right s t i j h)

private theorem rotate_at (cs : List ℕ) (h : cs.length = 4) (i : Fin 4) :
    (cs.drop 2 ++ cs.take 2)[(i+2 : Fin 4).val]! = cs[i.val]! := by
  rcases cs with _ | ⟨a, cs⟩
  · simp at h
  rcases cs with _ | ⟨b, cs⟩
  · simp at h
  rcases cs with _ | ⟨cc, cs⟩
  · simp at h
  rcases cs with _ | ⟨d, cs⟩
  · simp at h
  cases cs with
  | nil => fin_cases i <;> rfl
  | cons e cs => simp at h

private theorem rawParallel_labs_len (s t : Signature) : (X18 s t).2.length = 4 := by
  simp [X18, normalized]

private theorem mirror_label_eq (s t : Signature) (i j : Fin 4)
    (h : (X18 s t).2[i.val]! = (X18 s t).2[j.val]!) :
    (X84 (X18 s t)).2[(i+2 : Fin 4).val]! =
      (X84 (X18 s t)).2[(j+2 : Fin 4).val]! := by
  let src := (X18 s t).2
  let dst := src.drop 2 ++ src.take 2
  have hsrc : src.length = 4 := rawParallel_labs_len _ _
  have hdst : dst.length = 4 := by simp [dst, hsrc]
  change (normalized ((X18 s t).1.drop 2 ++ (X18 s t).1.take 2, dst)).2[
    (i+2 : Fin 4).val]! = _
  apply (normalized_eq_iff _ dst
    ⟨(i+2 : Fin 4).val,by rw [hdst]; exact Fin.isLt _⟩
    ⟨(j+2 : Fin 4).val,by rw [hdst]; exact Fin.isLt _⟩).mpr
  rw [rotate_at _ hsrc,rotate_at _ hsrc]
  exact h

private theorem grouped_tag_eq (states : Fin 10 → Signature) (p : Fin 10) (i j : Fin 4)
    (h : (states p).2[i.val]! = (states p).2[j.val]!) :
    (X17 states)[(X97 p).val]!.2[(withinBlock p i).val]! =
      (X17 states)[(X97 p).val]!.2[(withinBlock p j).val]! := by
  fin_cases p
  · exact rawParallel_left _ _ i j h
  · exact rawParallel_right _ _ i j h
  · exact mirror_label_eq _ _ i j (rawParallel_left _ _ i j h)
  · exact mirror_label_eq _ _ i j (rawParallel_right _ _ i j h)
  · exact h
  · exact rawParallel_left _ _ i j h
  · exact rawParallel_right _ _ i j h
  · exact mirror_label_eq _ _ i j (rawParallel_left _ _ i j h)
  · exact mirror_label_eq _ _ i j (rawParallel_right _ _ i j h)
  · exact h

private theorem lineBounds (blocks : List Signature) (rungs : List Bool) (e : Edge)
    (he : e ∈ lineEdges blocks rungs) : e.1 < 14 ∧ e.2 < 14 := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp he
    have hp' : p < 6 := List.mem_range.mp hp
    obtain ⟨i,j,hi,hj,_,_,ha,hb⟩ := (mem_sameLabelEdges_iff (2*p) (blocks[p]!.2) e.1 e.2).mp hm
    omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
    simp only
    omega

private theorem lineTags_block_eq (blocks : List Signature) (rungs : List Bool)
    (p : Fin 6) (i j : Fin 4) (h : blocks[p.val]!.2[i.val]! = blocks[p.val]!.2[j.val]!) :
    (X56 blocks rungs)[2*p.val+i.val]! = (X56 blocks rungs)[2*p.val+j.val]! := by
  have step (u v : Fin 4) (hlt : u.val < v.val)
      (eq : blocks[p.val]!.2[u.val]! = blocks[p.val]!.2[v.val]!) :
      (X56 blocks rungs)[2*p.val+u.val]! = (X56 blocks rungs)[2*p.val+v.val]! := by
    have hEdge : (2*p.val+u.val,2*p.val+v.val) ∈ X40 (2*p.val) (blocks[p.val]!.2) :=
      (mem_sameLabelEdges_iff _ _ _ _).mpr ⟨u.val,v.val,u.isLt,v.isLt,hlt,eq,rfl,rfl⟩
    apply labels_eq_of_mem 14 _ (lineBounds blocks rungs) (2*p.val+u.val,2*p.val+v.val)
    apply List.mem_append.mpr
    exact Or.inl (List.mem_flatMap.mpr ⟨p.val,List.mem_range.mpr p.isLt,hEdge⟩)
  rcases lt_trichotomy i.val j.val with hlt | heq | hlt
  · exact step _ _ hlt h
  · rw [heq]
  · exact (step _ _ hlt h.symm).symm

@[simp] theorem lineTags_size (blocks : List Signature) (rungs : List Bool) :
    (X56 blocks rungs).size = 14 := by simp [X56]

theorem lineTags_piece_eq (states : Fin 10 → Signature) (rungs : List Bool)
    (p : Fin 10) (i j : Fin 4) (h : (states p).2[i.val]! = (states p).2[j.val]!) :
    (X56 (X17 states) rungs)[(X68 p i).val]! =
      (X56 (X17 states) rungs)[(X68 p j).val]! := by
  rw [slot_value p i,slot_value p j]
  exact lineTags_block_eq _ _ (X97 p) _ _ (grouped_tag_eq states p i j h)

theorem lineTags_rung_eq (blocks : List Signature) (rungs : List Bool) (i : Fin 5)
    (h : rungs[i.val]! = true) :
    (X56 blocks rungs)[(X62 i).val]! = (X56 blocks rungs)[(X53 i).val]! := by
  have h₁ : (X62 i).val = 2*i.val+2 := by simp [X62]; omega
  have h₂ : (X53 i).val = 2*i.val+3 := by simp [X53]; omega
  rw [h₁,h₂]
  apply labels_eq_of_mem 14 _ (lineBounds blocks rungs) (2*i.val+2,2*i.val+3)
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨i.val,List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,h⟩,rfl⟩

end PrismCounterexample.Gadget

namespace PrismCounterexample

open SimpleGraph


private abbrev X54 := X25 × Fin 2

def X86 (v w : X54) : Prop :=
  v.1 = w.1 ∧ (v.1 = 0 ∨ v.1 = 76)

theorem extremeRung_symm {v w : X54} : X86 v w → X86 w v := by
  rintro ⟨h, hw⟩
  exact ⟨h.symm, h ▸ hw⟩

def X32 (A : SimpleGraph X54) : SimpleGraph X54 where
  Adj v w := A.Adj v w ∧ ¬ X86 v w
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun bad => h.2 (extremeRung_symm bad)⟩⟩
  loopless := ⟨fun _ h => A.irrefl h.1⟩

instance (A : SimpleGraph X54) [DecidableRel A.Adj] :
    DecidableRel (X32 A).Adj := fun v w =>
  inferInstanceAs (Decidable (A.Adj v w ∧ ¬ (v.1 = w.1 ∧ (v.1 = 0 ∨ v.1 = 76))))

theorem trimOuterRungs_le (A : SimpleGraph X54) : X32 A ≤ A :=
  fun _ _ h => h.1

set_option maxRecDepth 60000 in
theorem trimOuterRungs_degree_le (A : SimpleGraph X54) [DecidableRel A.Adj] (v : X54) :
    (X32 A).degree v ≤ A.degree v := by
  exact Finset.card_le_card (fun w h => (A.mem_neighborFinset v w).mpr
    (((X32 A).mem_neighborFinset v w).mp h).1)

set_option maxRecDepth 60000 in
theorem trimOuterRungs_degree_of_interior (A : SimpleGraph X54) [DecidableRel A.Adj]
    (v : X54) (h0 : v.1 ≠ 0) (h76 : v.1 ≠ 76) :
    (X32 A).degree v = A.degree v := by
  have neighbors : (X32 A).neighborFinset v = A.neighborFinset v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨And.left, fun h => ⟨h, fun hr => hr.2.elim h0 h76⟩⟩
  exact congrArg Finset.card neighbors

set_option maxRecDepth 60000 in
theorem trimOuterRungs_not_closed_full
    (A : SimpleGraph X54) [DecidableRel A.Adj]
    (degree : ∀ v, A.degree v ≤ 2)
    (base : ∀ S : Finset X54, S.Nonempty →
      (∀ v ∈ S, ∀ w, A.Adj v w → w ∈ S) → ∃ v ∈ S, A.degree v < 2)
    (S : Finset X54) (hn : S.Nonempty)
    (closed : ∀ v ∈ S, ∀ w, (X32 A).Adj v w → w ∈ S) :
    ∃ v ∈ S, (X32 A).degree v < 2 := by
  by_contra! h
  have forced (v : X54) (hv : v ∈ S) :
      (X32 A).neighborFinset v = A.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun w h => (A.mem_neighborFinset v w).mpr (((X32 A).mem_neighborFinset v w).mp h).1
    · exact (degree v).trans (h v hv)
  have closedA : ∀ v ∈ S, ∀ w, A.Adj v w → w ∈ S := by
    intro v hv w h
    have mem : w ∈ (X32 A).neighborFinset v := forced v hv ▸ (A.mem_neighborFinset v w).mpr h
    exact closed v hv w (((X32 A).mem_neighborFinset v w).mp mem)
  obtain ⟨v, hv, hdeg⟩ := base S hn closedA
  exact (Nat.not_lt_of_ge ((h v hv).trans (trimOuterRungs_degree_le A v))) hdeg

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph Gadget

def X80 (i : Fin 5) : Fin 7 := ⟨i.val + 1, by omega⟩

def X67 (A : SimpleGraph X2) [DecidableRel A.Adj] (i : Fin 5) : Bool :=
  X12 A (X80 i)

def rungList (A : SimpleGraph X2) [DecidableRel A.Adj] : List Bool :=
  [X67 A 0,X67 A 1,X67 A 2,X67 A 3,X67 A 4]

theorem rungList_value (A : SimpleGraph X2) [DecidableRel A.Adj] (i : Fin 5) :
    (rungList A)[i.val]! = X67 A i := by
  fin_cases i <;> rfl

theorem rungSite_left (i : Fin 5) :
    X21 (X62 i) = X6 (X80 i) 0 := by
  fin_cases i <;> rfl

theorem rungSite_right (i : Fin 5) :
    X21 (X53 i) = X6 (X80 i) 1 := by
  fin_cases i <;> rfl

theorem internal_rung_pos (p : X25) (h : p ∈ X34) :
    p = 0 ∨ p = 76 ∨ ∃ i : Fin 5, (X6 (X80 i) 0).1 = p := by
  have table : ∀ p : X25, p ∈ X34 →
    p = 0 ∨ p = 76 ∨ ∃ i : Fin 5, (X6 (X80 i) 0).1 = p := by decide +kernel
  exact table p h

theorem two_port_degrees_le (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) {p q : Piece} (hne : p ≠ q)
    {v : X8 p} {w : X8 q} (h : X7 p v = X7 q w) :
    Gadget.deg (X3 A p) v.val + Gadget.deg (X3 A q) w.val ≤
      A.degree (X7 p v) := by
  rw [← contribution_at A p v, ← contribution_at A q w, ← h,
    degree_decompose A sub X24 exact_cover exact_unique exact_ordered, finRange_sum]
  apply le_trans ?_ (Nat.le_add_right _ _)
  let f (r : Piece) := X57 A X24 r (X7 p v)
  have sum := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ ({p,q} : Finset Piece))
  rw [Finset.sum_pair hne] at sum
  exact sum

end PrismCounterexample

namespace PrismCounterexample.Gadget

/-- Six bits per vertex store a small label and leave one guard bit. -/
def X61 (code i : ℕ) : ℕ := (code >>> (6*i)) &&& 31

def repeatedBits (n : ℕ) : ℕ := ((1 : ℕ) <<< (6*n)) / 63

def packedMerge (lanes code : ℕ) (e : Edge) : ℕ :=
  let a := X61 code e.1
  let b := X61 code e.2
  let highBits := lanes <<< 5
  let difference := code ^^^ (lanes * b)
  let nonMatches := ((difference ||| highBits) - lanes) &&& highBits
  let matchingLanes := (highBits ^^^ nonMatches) >>> 5
  code ^^^ (matchingLanes * (a ^^^ b))

def X66 (n : ℕ) (es : List Edge) : ℕ :=
  let init := (List.range n).foldl (fun acc i => acc + (i <<< (6*i))) 0
  es.foldl (packedMerge (repeatedBits n)) init

def X76 (n : ℕ) (es : List Edge) : Signature × Bool :=
  let code := X66 n es
  let read := X61 code
  let d := (ports n).map (deg es)
  let tagList := (ports n).map read
  let free := ((ports n).filter fun p => deg es p < 2).map read
  ((d,tagList), (List.range n).all fun i => free.contains (read i))

def X4 (n : ℕ) (table : List Signature) (es : List Edge) : Bool :=
  let code := X66 n es
  let value := X76 n es
  (es.all fun e => X61 code e.1 == X61 code e.2) &&
    (!value.2 || table.contains (normalized value.1))

theorem packed_labels_eq_of_mem {n : ℕ} {table : List Signature} {es : List Edge}
    (hcheck : X4 n table es = true) (e : Edge) (he : e ∈ es) :
    X61 (X66 n es) e.1 = X61 (X66 n es) e.2 := by
  unfold X4 at hcheck
  exact eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).1 e he)

theorem packed_status_good {n : ℕ} {es : List Edge}
    (h : ∀ v, v < n → ∃ p ∈ ports n, deg es p < 2 ∧
      X61 (X66 n es) v = X61 (X66 n es) p) :
    (X76 n es).2 = true := by
  simp only [X76, List.all_eq_true]
  intro v hv
  obtain ⟨p, hp, hdegree, hsame⟩ := h v (List.mem_range.mp hv)
  apply List.contains_iff_mem.mpr
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using hdegree⟩, hsame.symm⟩

theorem packed_state_mem {n : ℕ} {table : List Signature} {es : List Edge}
    (hcheck : X4 n table es = true) (hgood : (X76 n es).2 = true) :
    normalized (X76 n es).1 ∈ table := by
  unfold X4 at hcheck
  simpa [hgood, List.contains_iff_mem] using (Bool.and_eq_true_iff.mp hcheck).2

end PrismCounterexample.Gadget

namespace PrismCounterexample

open SimpleGraph Gadget

abbrev PackedSideCertificate : Prop :=
  check sideEdges (isPort 20) (X4 20 sideStates) 0 [] 20 = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem packed_cycle_certificate :
    check cycleEdges (isPort 10) (X4 10 cycleStates) 0 [] 10 = true := by
  decide +kernel

/-- An independently checked small integer label assigned to each local vertex. -/
def X27 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (p : Piece) (v : X8 p) : ℕ :=
  X61 (X66 (X5 p) (X3 A p)) v.val

theorem packedLocal_check (A : SimpleGraph X2) [DecidableRel A.Adj]
    (p : Piece) (degree : ∀ v, (X31 A p).degree v ≤ 2)
    (interior : ∀ v, ¬ X43 p v → (X31 A p).degree v = 2)
    (sideCert : PackedSideCertificate) :
    X4 (X5 p) (X44 p) (X3 A p) = true := by
  have degrees (v : ℕ) (hv : v < X5 p) :
      X70 (isPort (X5 p)) v (X3 A p) = true := by
    let w : X8 p := ⟨v,hv⟩
    have bound := degree w
    rw [rawPieceGraph_degree] at bound
    by_cases h : X43 p w
    · have yes : isPort (X5 p) v = true := (gadgetPort_pred p w).mpr h
      rw [X70, if_pos yes]
      exact decide_eq_true bound
    · have no : isPort (X5 p) v = false := Bool.eq_false_iff.mpr
        (fun yes => h ((gadgetPort_pred p w).mp yes))
      have exactDegree := interior w h
      rw [rawPieceGraph_degree] at exactDegree
      simpa only [X70, no, Bool.false_eq_true, if_false, decide_eq_true_eq] using exactDegree
  have cert : check (X24 p) (isPort (X5 p))
      (X4 (X5 p) (X44 p)) 0 [] (X5 p) = true := by
    by_cases hp : p.val % 5 = 4
    · simpa only [X44, X5, X24, if_pos hp] using packed_cycle_certificate
    · simpa only [X44, X5, X24, if_neg hp] using sideCert
  exact exhaustive (X24 p) (fun e mem => (raw_bounds p e mem).1)
    (isPort (X5 p)) (X4 (X5 p) (X44 p))
    (X5 p) (pickRaw A p) cert degrees

theorem packedLocal_edge (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece)
    (cert : X4 (X5 p) (X44 p) (X3 A p) = true)
    {u v : X8 p} (h : (X31 A p).Adj u v) :
    X27 A p u = X27 A p v := by
  have carry {a b : X8 p} (he : (a,b) ∈ (X3 A p).map (X63 p)) :
      X27 A p a = X27 A p b := by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp he
    have rb := raw_bounds p r ((rawSelected_mem A p r).mp hr).1
    have hl := packed_labels_eq_of_mem cert r hr
    change (X16 p r.1, X16 p r.2) = (a,b) at heq
    simp only [Prod.mk.injEq] at heq
    rw [← heq.1, ← heq.2]
    simpa only [X27, rawPoint_val p (rb.1.trans rb.2), rawPoint_val p rb.2] using hl
  rcases h.2 with h | h
  · exact carry h
  · exact (carry h).symm

theorem packedLocal_open (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (degree : ∀ v, A.degree v ≤ 2)
    (full : ∀ v, v.1 ≠ 0 → v.1 ≠ 76 → A.degree v = 2)
    (closed : ∀ S : Finset X2, S.Nonempty →
       (∀ u ∈ S, ∀ v, A.Adj u v → v ∈ S) → ∃ v ∈ S, A.degree v < 2)
    (p : Piece) (cert : X4 (X5 p) (X44 p) (X3 A p) = true)
    (v : X8 p) :
    ∃ q : Fin 4, X27 A p v = X27 A p (X15 p q) ∧
      deg (X3 A p) (X15 p q).val < 2 := by
  obtain ⟨w, hw, color, deg⟩ := color_has_open_port_of_no_full_closed A (X7 p)
    (X31 A p) (rawPieceGraph_le A p) degree closed (physicalPorts p)
    (fun w hw => local_full_degree A sub full p w (fun h => hw ((physicalPorts_spec p w).mpr h)))
    (X27 A p) (by intro u v h; exact packedLocal_edge A p cert h) v
  obtain ⟨q, rfl⟩ := piecePort_exists p w ((physicalPorts_spec p w).mp hw)
  rw [rawPieceGraph_degree] at deg
  exact ⟨q, color.symm, deg⟩

def X23 (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) :
    Signature := normalized (X76 (X5 p) (X3 A p)).1

theorem packedActual_degree (A : SimpleGraph X2) [DecidableRel A.Adj] (p : Piece) :
    (X23 A p).1 = (actualSignature A p).1 := rfl

theorem packedActual_tag_eq (A : SimpleGraph X2) [DecidableRel A.Adj]
    (p : Piece) (i j : Fin 4)
    (h : X27 A p (X15 p i) = X27 A p (X15 p j)) :
    (X23 A p).2[i.val]! = (X23 A p).2[j.val]! := by
  let code := X66 (X5 p) (X3 A p)
  let tagList := (ports (X5 p)).map (X61 code)
  have hi : i.val < tagList.length := by simp [tagList, ports]
  have hj : j.val < tagList.length := by simp [tagList, ports]
  change (normalized ((X76 (X5 p) (X3 A p)).1.1,tagList)).2[i.val]! = _
  apply (normalized_eq_iff _ tagList ⟨i.val,hi⟩ ⟨j.val,hj⟩).mpr
  have hit : i.val < (ports (X5 p)).length := by simp [ports]
  have hjt : j.val < (ports (X5 p)).length := by simp [ports]
  change tagList[i.val]! = tagList[j.val]!
  rw [getElem!_pos tagList i.val hi, getElem!_pos tagList j.val hj]
  simp only [tagList,List.getElem_map]
  rw [← getElem!_pos (ports (X5 p)) i.val hit,
    ← getElem!_pos (ports (X5 p)) j.val hjt, gadgetPort_index, gadgetPort_index]
  exact h

theorem packedActual_mem (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (degree : ∀ v, A.degree v ≤ 2)
    (full : ∀ v, v.1 ≠ 0 → v.1 ≠ 76 → A.degree v = 2)
    (closed : ∀ S : Finset X2, S.Nonempty →
       (∀ u ∈ S, ∀ v, A.Adj u v → v ∈ S) → ∃ v ∈ S, A.degree v < 2)
    (p : Piece) (cert : X4 (X5 p) (X44 p) (X3 A p) = true) :
    X23 A p ∈ X44 p := by
  apply packed_state_mem cert
  apply packed_status_good
  intro i hi
  obtain ⟨q,hcolor,hdeg⟩ := packedLocal_open A sub degree full closed p cert ⟨i,hi⟩
  refine ⟨(X15 p q).val, ?_, hdeg, hcolor⟩
  rw [← physicalPort_values]
  exact List.mem_map.mpr ⟨q,by simp,rfl⟩

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph Gadget

theorem packed_trimmed_edge_sources (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26)
    (cert : ∀ p : Piece, X4 (X5 p) (X44 p) (X3 A p) = true)
    (noOuter : ∀ u v, A.Adj u v → ¬ X86 u v) (u v : X2) (h : A.Adj u v) :
      (∃ (p : Piece) (a b : X8 p), X7 p a = u ∧ X7 p b = v ∧
        X27 A p a = X27 A p b) ∨
      (∃ i, X67 A i = true ∧
        ((X21 (X62 i) = u ∧ X21 (X53 i) = v) ∨
        (X21 (X53 i) = u ∧ X21 (X62 i) = v))) := by
  rcases chosen_edge_source A sub h with ⟨p,a,b,ha,hb,he⟩ | ⟨w,hw,hends⟩
  · exact Or.inl ⟨p, a, b, ha, hb, packedLocal_edge A p (cert p) he⟩
  · rcases internal_rung_pos w hw with rfl | rfl | ⟨i,hi⟩
    · rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact (noOuter _ _ h ⟨rfl, Or.inl rfl⟩).elim
    · rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact (noOuter _ _ h ⟨rfl, Or.inr rfl⟩).elim
    · have h0 : X21 (X62 i) = (w,0) := by
        rw [rungSite_left]
        exact Prod.ext hi rfl
      have h1 : X21 (X53 i) = (w,1) := by
        rw [rungSite_right]
        exact Prod.ext hi rfl
      have hselected : A.Adj (w,0) (w,1) := by
        rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact h
        · exact h.symm
      have hr : X67 A i = true := by
        apply (jointRungSelected_eq_true A (X80 i)).mpr
        rw [← rungSite_left, ← rungSite_right, h0, h1]
        exact hselected
      exact Or.inr ⟨i, hr, hends.imp (fun h => ⟨h0.trans h.1.symm,h1.trans h.2.symm⟩)
        (fun h => ⟨h1.trans h.1.symm,h0.trans h.2.symm⟩)⟩

theorem packed_projected_some (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (bound : ∀ v, A.degree v ≤ 2)
    (full : ∀ v, v.1 ≠ 0 → v.1 ≠ 76 → A.degree v = 2)
    (closed : ∀ S : Finset X2, S.Nonempty →
      (∀ u ∈ S, ∀ v, A.Adj u v → v ∈ S) → ∃ v ∈ S, A.degree v < 2)
    (noOuter : ∀ u v, A.Adj u v → ¬ X86 u v)
    (dSpec : ∀ i : Fin 4, A.degree (X21 (X93 i)) =
      (X45 (X17 (X23 A)))[i.val]!)
    (cert : ∀ p : Piece, X4 (X5 p) (X44 p) (X3 A p) = true) :
    (Gadget.projected (X45 (X17 (X23 A)))
      (X56 (X17 (X23 A)) (rungList A)) X51).isSome = true := by
  have h := projectedPhysical_some A bound closed
    (X56 (X17 (X23 A)) (rungList A)) (lineTags_size _ _)
    (X27 A)
    (fun p v => by
      obtain ⟨q, eq, _⟩ := packedLocal_open A sub bound full closed p (cert p) v
      exact ⟨q, eq⟩)
    (fun p i j eq => lineTags_piece_eq _ _ p i j (packedActual_tag_eq A p i j eq))
    (X67 A)
    (fun i hr => lineTags_rung_eq _ _ i ((rungList_value A i).trans hr))
    (packed_trimmed_edge_sources A sub cert noOuter)
    (X45 (X17 (X23 A))) rfl
    dSpec full
  rw [h]
  rfl

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph Gadget

@[local simp] private theorem parallel_degree_list (s t : Signature) :
    (X18 s t).1 =
      [s.1[0]! + t.1[0]!, s.1[1]! + t.1[1]!, s.1[2]! + t.1[2]!, s.1[3]! + t.1[3]!] := rfl

@[local simp] private theorem mirrored_degree_list (s t : Signature) :
    (X84 (X18 s t)).1 =
      [s.1[2]! + t.1[2]!, s.1[3]! + t.1[3]!, s.1[0]! + t.1[0]!, s.1[1]! + t.1[1]!] := rfl

private theorem sig_at0 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (states : Piece → Signature)
    (degrees : ∀ (p : Piece) (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val) (p : Piece) :
    (states p).1[0]?.getD 0 = Gadget.deg (X3 A p) 0 := by
  simpa [X15] using degrees p 0

private theorem sig_at1 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (states : Piece → Signature)
    (degrees : ∀ (p : Piece) (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val) (p : Piece) :
    (states p).1[1]?.getD 0 = Gadget.deg (X3 A p) 1 := by
  simpa [X15] using degrees p 1

private theorem size_at_least_ten (p : Piece) : 10 ≤ X5 p := by
  unfold X5
  split <;> decide

private theorem sig_at2 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (states : Piece → Signature)
    (degrees : ∀ (p : Piece) (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val) (p : Piece) :
    (states p).1[2]?.getD 0 = Gadget.deg (X3 A p) (X5 p - 2) := by
  have h : (X15 p 2).val = X5 p - 2 := by
    change (if 2 < (2 : ℕ) then 2 else X5 p - 4 + 2) = _
    have := size_at_least_ten p
    norm_num
    omega
  simpa [h] using degrees p 2

private theorem sig_at3 (A : SimpleGraph X2) [DecidableRel A.Adj]
    (states : Piece → Signature)
    (degrees : ∀ (p : Piece) (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val) (p : Piece) :
    (states p).1[3]?.getD 0 = Gadget.deg (X3 A p) (X5 p - 1) := by
  have h : (X15 p 3).val = X5 p - 1 := by
    change (if 3 < (2 : ℕ) then 3 else X5 p - 4 + 3) = _
    have := size_at_least_ten p
    norm_num
    omega
  simpa [h] using degrees p 3

private theorem incoming_joint_degree (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (states : Piece → Signature)
    (degrees : ∀ (p : Piece) (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val) (i : Fin 5) (l : Fin 2) :
    A.degree (X6 ⟨i.val+1, by omega⟩ l) =
      ((X17 states)[i.val]!).1[2 + l.val]! +
      ((X17 states)[i.val+1]!).1[l.val]! +
      (X12 A ⟨i.val+1, by omega⟩).toNat := by
  fin_cases i <;> fin_cases l
  · simpa [X17, X5, Nat.add_assoc, sig_at2 A states degrees] using degree_joint1 A sub 0
  · simpa [X17, X5, Nat.add_assoc, sig_at3 A states degrees] using degree_joint1 A sub 1
  · simpa [X17, Nat.add_assoc, sig_at0 A states degrees] using degree_joint2 A sub 0
  · simpa [X17, Nat.add_assoc, sig_at1 A states degrees] using degree_joint2 A sub 1
  · simpa [X17, X5, Nat.add_assoc, sig_at2 A states degrees, sig_at0 A states degrees] using degree_joint3 A sub 0
  · simpa [X17, X5, Nat.add_assoc, sig_at3 A states degrees, sig_at1 A states degrees] using degree_joint3 A sub 1
  · simpa [X17, X5, Nat.add_assoc, sig_at2 A states degrees] using degree_joint4 A sub 0
  · simpa [X17, X5, Nat.add_assoc, sig_at3 A states degrees] using degree_joint4 A sub 1
  · simpa [X17, Nat.add_assoc, sig_at0 A states degrees] using degree_joint5 A sub 0
  · simpa [X17, Nat.add_assoc, sig_at1 A states degrees] using degree_joint5 A sub 1

private theorem joint_inner (i : Fin 5) (l : Fin 2) :
    (X6 ⟨i.val+1, by omega⟩ l).1 ≠ 0 ∧
      (X6 ⟨i.val+1, by omega⟩ l).1 ≠ 76 := by
  fin_cases i <;> fin_cases l <;> decide

private theorem bool_to_rung (r : Bool) : r.toNat = if r then 1 else 0 := by
  cases r <;> rfl

theorem jointOK_for (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26)
    (full : ∀ v : X2, v.1 ≠ 0 → v.1 ≠ 76 → A.degree v = 2)
    (states : Piece → Signature)
    (degrees : ∀ (p : Piece) (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val) (i : Fin 5) :
    X73 (X17 states)[i.val]!
      (X17 states)[i.val + 1]!
      (X12 A ⟨i.val+1, by omega⟩) = true := by
  unfold X73
  apply decide_eq_true
  have d (l : Fin 2) :
      A.degree (X6 ⟨i.val+1, by omega⟩ l) = 2 :=
    full _ (joint_inner i l).1 (joint_inner i l).2
  constructor
  · have h := incoming_joint_degree A sub states degrees i 0
    rw [d 0, bool_to_rung] at h
    exact h.symm
  · have h := incoming_joint_degree A sub states degrees i 1
    rw [d 1, bool_to_rung] at h
    exact h.symm

theorem outer_degrees_for (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (states : Piece → Signature)
    (degrees : ∀ (p : Piece) (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val)
    (noRung0 : ¬ A.Adj (X6 0 0) (X6 0 1))
    (noRung6 : ¬ A.Adj (X6 6 0) (X6 6 1))
    (i : Fin 4) :
    A.degree (X21 (X93 i)) =
      (X45 (X17 states))[i.val]! := by
  have off0 : X12 A 0 = false := by simp [X12, noRung0]
  have off6 : X12 A 6 = false := by simp [X12, noRung6]
  fin_cases i
  · change A.degree (X6 0 0) = _
    simpa [X45, X17, off0, sig_at0 A states degrees] using degree_joint0 A sub 0
  · change A.degree (X6 0 1) = _
    simpa [X45, X17, off0, sig_at1 A states degrees] using degree_joint0 A sub 1
  · change A.degree (X6 6 0) = _
    simpa [X45, X17, X5, off6, sig_at2 A states degrees] using degree_joint6 A sub 0
  · change A.degree (X6 6 1) = _
    simpa [X45, X17, X5, off6, sig_at3 A states degrees] using degree_joint6 A sub 1

end PrismCounterexample

namespace PrismCounterexample

open SimpleGraph Gadget

def ParallelCertificate : Prop :=
  ∀ {s t : Signature}, s ∈ sideStates → t ∈ sideStates →
    (X28 s t).all (· ≤ 2) = true → X18 s t ∈ X58

def LineCertificate : Prop :=
  ∀ {j₁ l₁ r₁ j₂ l₂ r₂ : Signature} {a b c d e : Bool},
    j₁ ∈ X58 → l₁ ∈ X46 → r₁ ∈ cycleStates →
    j₂ ∈ X58 → l₂ ∈ X46 → r₂ ∈ cycleStates →
    X73 j₁ l₁ a = true → X73 l₁ r₁ b = true →
    X73 r₁ j₂ c = true → X73 j₂ l₂ d = true → X73 l₂ r₂ e = true →
    Gadget.projected (X45 [j₁,l₁,r₁,j₂,l₂,r₂])
      (X56 [j₁,l₁,r₁,j₂,l₂,r₂] [a,b,c,d,e]) X51 = none

theorem parallel_degree_bound_for (A : SimpleGraph X2) [DecidableRel A.Adj]
    (sub : A ≤ X26) (bound : ∀ v, A.degree v ≤ 2) (states : Piece → Signature)
    (degrees : ∀ p (q : Fin 4),
      (states p).1[q.val]! = Gadget.deg (X3 A p) (X15 p q).val)
    {p q : Piece} (hne : p ≠ q)
    (same : ∀ i : Fin 4, X7 p (X15 p i) = X7 q (X15 q i)) :
    (X28 (states p) (states q)).all (· ≤ 2) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  let slot : Fin 4 := ⟨i, List.mem_range.mp hi⟩
  change decide ((states p).1[slot.val]! + (states q).1[slot.val]! ≤ 2) = true
  rw [degrees p slot, degrees q slot]
  exact decide_eq_true ((two_port_degrees_le A sub hne (same slot)).trans (bound _))

set_option maxRecDepth 3000 in
private theorem finite_profiles_rejected
    (parallelMem : ParallelCertificate) (reject : LineCertificate)
    (states : Piece → Signature) (rung : Fin 5 → Bool)
    (mem : ∀ p, states p ∈ X44 p)
    (port01 : (X28 (states 0) (states 1)).all (· ≤ 2) = true)
    (port23 : (X28 (states 2) (states 3)).all (· ≤ 2) = true)
    (port56 : (X28 (states 5) (states 6)).all (· ≤ 2) = true)
    (port78 : (X28 (states 7) (states 8)).all (· ≤ 2) = true)
    (inner : ∀ j : Fin 5, X73 (X17 states)[j.val]!
      (X17 states)[j.val+1]! (rung j) = true) :
    Gadget.projected (X45 (X17 states))
      (X56 (X17 states) [rung 0,rung 1,rung 2,rung 3,rung 4]) X51 = none := by
  have j₁ : X18 (states 0) (states 1) ∈ X58 :=
    parallelMem (mem 0) (mem 1) port01
  have l₁ : X84 (X18 (states 2) (states 3)) ∈ X46 :=
    List.mem_map.mpr ⟨_, parallelMem (mem 2) (mem 3) port23, rfl⟩
  have r₁ : states 4 ∈ cycleStates := mem 4
  have j₂ : X18 (states 5) (states 6) ∈ X58 :=
    parallelMem (mem 5) (mem 6) port56
  have l₂ : X84 (X18 (states 7) (states 8)) ∈ X46 :=
    List.mem_map.mpr ⟨_, parallelMem (mem 7) (mem 8) port78, rfl⟩
  have r₂ : states 9 ∈ cycleStates := mem 9
  exact reject j₁ l₁ r₁ j₂ l₂ r₂ (inner 0) (inner 1) (inner 2) (inner 3) (inner 4)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in

theorem local_obstruction_from_certificates
    (sideCert : PackedSideCertificate)
    (parallelMem : ParallelCertificate) (reject : LineCertificate) : localObstruction := by
  intro A _ sub degree full openA
  let B := X32 A
  have subB : B ≤ X26 := (trimOuterRungs_le A).trans sub
  have degreeB (v : X2) : B.degree v ≤ 2 :=
    (trimOuterRungs_degree_le A v).trans (degree v)
  have fullB (v : X2) (h0 : v.1 ≠ 0) (h76 : v.1 ≠ 76) : B.degree v = 2 :=
    (trimOuterRungs_degree_of_interior A v h0 h76).trans (full v h0 h76)
  have openB : ∀ S : Finset X2, S.Nonempty →
      (∀ u ∈ S, ∀ v, B.Adj u v → v ∈ S) → ∃ v ∈ S, B.degree v < 2 :=
    trimOuterRungs_not_closed_full A degree openA
  have noOuter (u v : X2) (h : B.Adj u v) : ¬ X86 u v := h.2
  let states := X23 B
  have degs (p : Piece) (q : Fin 4) :
      (states p).1[q.val]! = Gadget.deg (X3 B p) (X15 p q).val := by
    change (X23 B p).1[q.val]! = _
    rw [packedActual_degree B p]
    exact actualSig_degree B p q
  have cert (p : Piece) : X4 (X5 p) (X44 p) (X3 B p) = true :=
    packedLocal_check B p (local_degree_bound B degreeB p) (local_full_degree B subB fullB p) sideCert
  have mem (p : Piece) : states p ∈ X44 p :=
    packedActual_mem B subB degreeB fullB openB p (cert p)
  have outerLeft : ¬ B.Adj (X6 0 0) (X6 0 1) :=
    fun chosen => noOuter _ _ chosen ⟨rfl, Or.inl rfl⟩
  have outerRight : ¬ B.Adj (X6 6 0) (X6 6 1) :=
    fun chosen => noOuter _ _ chosen ⟨rfl, Or.inr rfl⟩
  have innerEquations := jointOK_for B subB fullB states degs
  have outerEquations := outer_degrees_for B subB states degs
    outerLeft outerRight
  have yes := packed_projected_some B subB degreeB fullB openB noOuter outerEquations cert
  have h01 := parallel_degree_bound_for B subB degreeB states degs (p := 0) (q := 1)
    (by decide) (by intro i; fin_cases i <;> rfl)
  have h23 := parallel_degree_bound_for B subB degreeB states degs (p := 2) (q := 3)
    (by decide) (by intro i; fin_cases i <;> rfl)
  have h56 := parallel_degree_bound_for B subB degreeB states degs (p := 5) (q := 6)
    (by decide) (by intro i; fin_cases i <;> rfl)
  have h78 := parallel_degree_bound_for B subB degreeB states degs (p := 7) (q := 8)
    (by decide) (by intro i; fin_cases i <;> rfl)
  have no := finite_profiles_rejected parallelMem reject states (X67 B) mem
    h01 h23 h56 h78 innerEquations
  exact Bool.false_ne_true ((congrArg Option.isSome no).symm.trans yes)

end PrismCounterexample

namespace PrismCounterexample.Gadget

/-- The same check with row choices materialized once as finite data. -/
def X22 (choices : ℕ → List (List Edge)) (port : ℕ → Bool) (test : List Edge → Bool)
    (i : ℕ) (prior : List Edge) : ℕ → Bool
  | 0 => test prior
  | n + 1 =>
    (choices i).all fun selected =>
      let next := prior ++ selected
      if X70 port i next then X22 choices port test (i+1) next n else true

theorem checkRows_eq (choices : ℕ → List (List Edge)) (allowed : List Edge)
    (port : ℕ → Bool) (test : List Edge → Bool) (n i : ℕ) (prior : List Edge)
    (hchoices : ∀ j, i ≤ j → j < i+n → choices j = (row allowed j).sublists) :
    X22 choices port test i prior n = check allowed port test i prior n := by
  induction n generalizing i prior with
  | zero => rfl
  | succ n ih =>
    rw [X22, check, hchoices i le_rfl (by omega)]
    apply List.all_congr rfl
    intro selected
    dsimp only
    rw [ih (i+1) (prior ++ selected) (fun j hlo hhi => hchoices j (by omega) (by omega))]

private def sideRowCache : Array (List (List Edge)) := #[
  [[], [(0, 2)], [(0, 8)], [(0, 2), (0, 8)]],
  [[], [(1, 3)], [(1, 9)], [(1, 3), (1, 9)]],
  [[], [(2, 4)], [(2, 3)], [(2, 4), (2, 3)]],
  [[], [(3, 5)]],
  [[], [(4, 6)], [(4, 5)], [(4, 6), (4, 5)]],
  [[], [(5, 7)]],
  [[], [(6, 8)], [(6, 10)], [(6, 8), (6, 10)], [(6, 16)], [(6, 8), (6, 16)], [(6, 10), (6, 16)], [(6, 8), (6, 10), (6, 16)], [(6, 7)], [(6, 8), (6, 7)], [(6, 10), (6, 7)], [(6, 8), (6, 10), (6, 7)], [(6, 16), (6, 7)], [(6, 8), (6, 16), (6, 7)], [(6, 10), (6, 16), (6, 7)], [(6, 8), (6, 10), (6, 16), (6, 7)]],
  [[], [(7, 9)], [(7, 11)], [(7, 9), (7, 11)], [(7, 17)], [(7, 9), (7, 17)], [(7, 11), (7, 17)], [(7, 9), (7, 11), (7, 17)]],
  [[], [(8, 18)], [(8, 9)], [(8, 18), (8, 9)]],
  [[], [(9, 19)]],
  [[], [(10, 12)], [(10, 11)], [(10, 12), (10, 11)]],
  [[], [(11, 13)]],
  [[], [(12, 14)], [(12, 13)], [(12, 14), (12, 13)]],
  [[], [(13, 15)]],
  [[], [(14, 16)], [(14, 18)], [(14, 16), (14, 18)], [(14, 15)], [(14, 16), (14, 15)], [(14, 18), (14, 15)], [(14, 16), (14, 18), (14, 15)]],
  [[], [(15, 17)], [(15, 19)], [(15, 17), (15, 19)]],
  [[], [(16, 18)], [(16, 17)], [(16, 18), (16, 17)]],
  [[], [(17, 19)]],
  [[]],
  [[]]]

def X14 (i : ℕ) : List (List Edge) := sideRowCache[i]!

private theorem sideChoices_complete (i : Fin 20) :
    X14 i.val = (row sideEdges i.val).sublists := by
  fin_cases i <;> decide +kernel

theorem sideCheckRows (test : List Edge → Bool) (n i : ℕ) (prior : List Edge) (hi : i+n ≤ 20) :
    X22 X14 (isPort 20) test i prior n = check sideEdges (isPort 20) test i prior n :=
  checkRows_eq _ _ _ _ _ _ _ fun j _ hj => sideChoices_complete ⟨j,by omega⟩

end PrismCounterexample.Gadget

namespace PrismCounterexample.Gadget

private def initial0 : List Edge := [(2, 4), (2, 3), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk0 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial0 14 = true := by
  decide +kernel

private def initial1 : List Edge := [(2, 4), (2, 3), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk1 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial1 14 = true := by
  decide +kernel

private def initial2 : List Edge := [(1, 3), (2, 4), (2, 3), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk2 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial2 14 = true := by
  decide +kernel

private def initial3 : List Edge := [(1, 9), (2, 4), (2, 3), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk3 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial3 14 = true := by
  decide +kernel

private def initial4 : List Edge := [(1, 9), (2, 4), (2, 3), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk4 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial4 14 = true := by
  decide +kernel

private def initial5 : List Edge := [(1, 3), (1, 9), (2, 4), (2, 3), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk5 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial5 14 = true := by
  decide +kernel

private def initial6 : List Edge := [(0, 2), (2, 3), (3, 5), (4, 6), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk6 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial6 14 = true := by
  decide +kernel

private def initial7 : List Edge := [(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk7 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial7 14 = true := by
  decide +kernel

private def initial8 : List Edge := [(0, 2), (1, 3), (2, 4), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk8 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial8 14 = true := by
  decide +kernel

private def initial9 : List Edge := [(0, 2), (1, 3), (2, 3), (4, 6), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk9 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial9 14 = true := by
  decide +kernel

private def initial10 : List Edge := [(0, 2), (1, 9), (2, 3), (3, 5), (4, 6), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk10 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial10 14 = true := by
  decide +kernel

private def initial11 : List Edge := [(0, 2), (1, 3), (1, 9), (2, 4), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk11 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial11 14 = true := by
  decide +kernel

private def initial12 : List Edge := [(0, 2), (1, 3), (1, 9), (2, 4), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk12 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial12 14 = true := by
  decide +kernel

private def initial13 : List Edge := [(0, 2), (1, 3), (1, 9), (2, 3), (4, 6), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk13 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial13 14 = true := by
  decide +kernel

private def initial14 : List Edge := [(0, 8), (2, 4), (2, 3), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk14 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial14 14 = true := by
  decide +kernel

private def initial15 : List Edge := [(0, 8), (2, 4), (2, 3), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk15 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial15 14 = true := by
  decide +kernel

private def initial16 : List Edge := [(0, 8), (1, 3), (2, 4), (2, 3), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk16 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial16 14 = true := by
  decide +kernel

private def initial17 : List Edge := [(0, 8), (1, 9), (2, 4), (2, 3), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk17 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial17 14 = true := by
  decide +kernel

private def initial18 : List Edge := [(0, 8), (1, 9), (2, 4), (2, 3), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk18 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial18 14 = true := by
  decide +kernel

private def initial19 : List Edge := [(0, 8), (1, 3), (1, 9), (2, 4), (2, 3), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk19 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial19 14 = true := by
  decide +kernel

private def initial20 : List Edge := [(0, 2), (0, 8), (2, 3), (3, 5), (4, 6), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk20 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial20 14 = true := by
  decide +kernel

private def initial21 : List Edge := [(0, 2), (0, 8), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk21 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial21 14 = true := by
  decide +kernel

private def initial22 : List Edge := [(0, 2), (0, 8), (1, 3), (2, 4), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk22 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial22 14 = true := by
  decide +kernel

private def initial23 : List Edge := [(0, 2), (0, 8), (1, 3), (2, 3), (4, 6), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk23 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial23 14 = true := by
  decide +kernel

private def initial24 : List Edge := [(0, 2), (0, 8), (1, 9), (2, 3), (3, 5), (4, 6), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk24 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial24 14 = true := by
  decide +kernel

private def initial25 : List Edge := [(0, 2), (0, 8), (1, 3), (1, 9), (2, 4), (3, 5), (4, 6), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk25 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial25 14 = true := by
  decide +kernel

private def initial26 : List Edge := [(0, 2), (0, 8), (1, 3), (1, 9), (2, 4), (3, 5), (4, 5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk26 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial26 14 = true := by
  decide +kernel

private def initial27 : List Edge := [(0, 2), (0, 8), (1, 3), (1, 9), (2, 3), (4, 6), (4, 5), (5, 7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sideChunk27 :
    X22 X14 (isPort 20) (X4 20 sideStates) 6 initial27 14 = true := by
  decide +kernel

private def sideInitials : List (List Edge) :=
 [initial0, initial1, initial2, initial3, initial4, initial5, initial6, initial7, initial8, initial9, initial10, initial11, initial12, initial13, initial14, initial15, initial16, initial17, initial18, initial19, initial20, initial21, initial22, initial23, initial24, initial25, initial26, initial27]

private theorem initials_complete :
    (X71 sideEdges (isPort 20) 0 [] 6).all sideInitials.contains = true := by
  decide +kernel

theorem side_packed_certificate :
    check sideEdges (isPort 20) (X4 20 sideStates) 0 [] 20 = true := by
  rw [show 20 = 6+14 by decide, check_append, List.all_eq_true]
  intro first hf
  rw [← sideCheckRows (X4 20 sideStates) 14 6 first (by decide)]
  have ht := List.all_eq_true.mp initials_complete first hf
  have hm : first ∈ sideInitials := List.contains_iff_mem.mp ht
  simp only [sideInitials, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sideChunk0
  · exact sideChunk1
  · exact sideChunk2
  · exact sideChunk3
  · exact sideChunk4
  · exact sideChunk5
  · exact sideChunk6
  · exact sideChunk7
  · exact sideChunk8
  · exact sideChunk9
  · exact sideChunk10
  · exact sideChunk11
  · exact sideChunk12
  · exact sideChunk13
  · exact sideChunk14
  · exact sideChunk15
  · exact sideChunk16
  · exact sideChunk17
  · exact sideChunk18
  · exact sideChunk19
  · exact sideChunk20
  · exact sideChunk21
  · exact sideChunk22
  · exact sideChunk23
  · exact sideChunk24
  · exact sideChunk25
  · exact sideChunk26
  · exact sideChunk27

end PrismCounterexample.Gadget

namespace PrismCounterexample.Gadget

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem raw_parallel_check :
    sideStates.all (fun s => sideStates.all fun t =>
      if (X28 s t).all (· ≤ 2) then X58.contains (X18 s t) else true) = true := by
  decide +kernel

theorem raw_parallel_mem {s t : Signature} (hs : s ∈ sideStates) (ht : t ∈ sideStates)
    (hd : (X28 s t).all (· ≤ 2) = true) : X18 s t ∈ X58 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp raw_parallel_check s hs) t ht
  simp only [if_pos hd] at h
  exact List.contains_iff_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk0 : X19 ([0, 0, 2, 2], [0, 1, 2, 2]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk1 : X19 ([0, 1, 1, 2], [0, 1, 1, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk2 : X19 ([0, 1, 2, 1], [0, 1, 1, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk3 : X19 ([0, 2, 0, 2], [0, 1, 2, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk4 : X19 ([0, 2, 1, 1], [0, 1, 1, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk5 : X19 ([0, 2, 2, 0], [0, 1, 1, 3]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk6 : X19 ([0, 2, 2, 2], [0, 1, 1, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk7 : X19 ([1, 0, 1, 2], [0, 1, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk8 : X19 ([1, 0, 2, 1], [0, 1, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk9 : X19 ([1, 1, 0, 2], [0, 0, 2, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk10 : X19 ([1, 1, 1, 1], [0, 1, 0, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk11 : X19 ([1, 1, 1, 1], [0, 1, 1, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk12 : X19 ([1, 1, 2, 0], [0, 0, 0, 3]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk13 : X19 ([1, 1, 2, 2], [0, 0, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk14 : X19 ([1, 1, 2, 2], [0, 0, 2, 2]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk15 : X19 ([1, 2, 1, 2], [0, 0, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk16 : X19 ([1, 2, 1, 2], [0, 1, 0, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk17 : X19 ([1, 2, 2, 1], [0, 0, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk18 : X19 ([1, 2, 2, 1], [0, 1, 1, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk19 : X19 ([2, 0, 0, 2], [0, 1, 2, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk20 : X19 ([2, 0, 1, 1], [0, 1, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk21 : X19 ([2, 0, 2, 0], [0, 1, 0, 3]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk22 : X19 ([2, 0, 2, 2], [0, 1, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk23 : X19 ([2, 1, 1, 2], [0, 0, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk24 : X19 ([2, 1, 1, 2], [0, 1, 1, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk25 : X19 ([2, 1, 2, 1], [0, 0, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk26 : X19 ([2, 1, 2, 1], [0, 1, 0, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk27 : X19 ([2, 2, 0, 2], [0, 0, 2, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk28 : X19 ([2, 2, 1, 1], [0, 0, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk29 : X19 ([2, 2, 2, 0], [0, 0, 0, 3]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk30 : X19 ([2, 2, 2, 2], [0, 0, 0, 0]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk31 : X19 ([2, 2, 2, 2], [0, 0, 2, 2]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk32 : X19 ([2, 2, 2, 2], [0, 1, 0, 1]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lineChunk33 : X19 ([2, 2, 2, 2], [0, 1, 1, 0]) = true := by
  decide +kernel

theorem checkLine_of_raw {j : Signature} (hj : j ∈ X58) : X19 j = true := by
  simp only [X58, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lineChunk0
  · exact lineChunk1
  · exact lineChunk2
  · exact lineChunk3
  · exact lineChunk4
  · exact lineChunk5
  · exact lineChunk6
  · exact lineChunk7
  · exact lineChunk8
  · exact lineChunk9
  · exact lineChunk10
  · exact lineChunk11
  · exact lineChunk12
  · exact lineChunk13
  · exact lineChunk14
  · exact lineChunk15
  · exact lineChunk16
  · exact lineChunk17
  · exact lineChunk18
  · exact lineChunk19
  · exact lineChunk20
  · exact lineChunk21
  · exact lineChunk22
  · exact lineChunk23
  · exact lineChunk24
  · exact lineChunk25
  · exact lineChunk26
  · exact lineChunk27
  · exact lineChunk28
  · exact lineChunk29
  · exact lineChunk30
  · exact lineChunk31
  · exact lineChunk32
  · exact lineChunk33

theorem line_rejected {j₁ l₁ r₁ j₂ l₂ r₂ : Signature} {a b c d e : Bool}
    (hj₁ : j₁ ∈ X58) (hl₁ : l₁ ∈ X46) (hr₁ : r₁ ∈ cycleStates)
    (hj₂ : j₂ ∈ X58) (hl₂ : l₂ ∈ X46) (hr₂ : r₂ ∈ cycleStates)
    (ha : X73 j₁ l₁ a = true) (hb : X73 l₁ r₁ b = true)
    (hc : X73 r₁ j₂ c = true) (hd : X73 j₂ l₂ d = true) (he : X73 l₂ r₂ e = true) :
    projected (X45 [j₁,l₁,r₁,j₂,l₂,r₂])
      (X56 [j₁,l₁,r₁,j₂,l₂,r₂] [a,b,c,d,e]) X51 = none := by
  have h0 := checkLine_of_raw hj₁
  have h1 := List.all_eq_true.mp h0 (l₁,a) (allowedNext_mem hl₁ ha)
  have h2 := List.all_eq_true.mp h1 (r₁,b) (allowedNext_mem hr₁ hb)
  have h3 := List.all_eq_true.mp h2 (j₂,c) (allowedNext_mem hj₂ hc)
  have h4 := List.all_eq_true.mp h3 (l₂,d) (allowedNext_mem hl₂ hd)
  have h5 := List.all_eq_true.mp h4 (r₂,e) (allowedNext_mem hr₂ he)
  simpa only [rejectLine, Option.isNone_iff_eq_none] using h5

end PrismCounterexample.Gadget

namespace PrismCounterexample

open SimpleGraph Gadget

theorem all_local_cases : localObstruction :=
  local_obstruction_from_certificates side_packed_certificate
    (fun hs ht hd => raw_parallel_mem hs ht hd)
    (fun hj₁ hl₁ hr₁ hj₂ hl₂ hr₂ ha hb hc hd he =>
      line_rejected hj₁ hl₁ hr₁ hj₂ hl₂ hr₂ ha hb hc hd he)

end PrismCounterexample

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_every_prism_over_a_3_connected_planar_graph_is_hamiltonian.main) :=
  PrismCounterexample.exact_disproof_of PrismCounterexample.all_local_cases
