import OMAStatements.S_mo_180299

open OMA.S_mo_180299
namespace OMA.Mo180299

private abbrev X := Fin 58

private def nbr : X → List X := ![
  [22,23,54],
  [21,23,26],
  [20,22,25],
  [20,21,24],
  [18,19,55],
  [17,19,26],
  [16,17,25],
  [16,18,24],
  [13,15,22],
  [13,14,18],
  [12,15,17],
  [12,14,21],
  [10,11,56],
  [8,9,26],
  [9,11,25],
  [8,10,24],
  [6,7,23],
  [5,6,10],
  [4,7,9],
  [4,5,20],
  [2,3,19],
  [1,3,11],
  [0,2,8],
  [0,1,16],
  [3,7,15],
  [2,6,14],
  [1,5,13],
  [49,50,54],
  [48,50,53],
  [47,49,52],
  [47,48,51],
  [45,46,55],
  [44,46,53],
  [43,44,52],
  [43,45,51],
  [40,42,49],
  [40,41,45],
  [39,42,44],
  [39,41,48],
  [37,38,56],
  [35,36,53],
  [36,38,52],
  [35,37,51],
  [33,34,50],
  [32,33,37],
  [31,34,36],
  [31,32,47],
  [29,30,46],
  [28,30,38],
  [27,29,35],
  [27,28,43],
  [30,34,42],
  [29,33,41],
  [28,32,40],
  [0,27,57],
  [4,31,57],
  [12,39,57],
  [54,55,56]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem symCert : ∀ u v : X, v ∈ nbr u → u ∈ nbr v := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem loopCert : ∀ u : X, u ∉ nbr u := by decide +kernel
private def G : SimpleGraph X where
  Adj a b := b ∈ nbr a
  symm := ⟨symCert⟩
  loopless := ⟨loopCert⟩
private instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (b ∈ nbr a))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem degree_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (v : Fin n) :
    degree H v = ((Finset.univ : Finset (Fin n)).filter (H.Adj v)).card := by
  unfold degree
  congr 1
  ext j
  simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem deg : ∀ v, degree G v = 3 := by
  intro v
  rw [degree_eq]
  exact (by decide +kernel : ∀ v : X, ((Finset.univ : Finset X).filter (fun x => x ∈ nbr v)).card = 3) v

private def vertices : List X := List.finRange 58
private def order : List X := [57,54,55,56] ++ List.ofFn (fun i : Fin 54 => (⟨i.val, by omega⟩ : X))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem order_C : ∀ x : X, x ∈ order := by decide +kernel

private abbrev Deletion (a b : X) := {v : X // v ≠ a ∧ v ≠ b}
private def root (a b : X) : X := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rootOK : ∀ a b : X, root a b ≠ a ∧ root a b ≠ b := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rootSpec : ∀ a b : X, root a b = 0 ∨ root a b = 1 ∨ root a b = 2 := by decide +kernel

private def fanTable : X → (List X × List X × List X) := ![
  ([], [], []),
  ([], [], []),
  ([], [], []),
  ([24, 15, 8, 22, 0], [21, 1], [20, 2]),
  ([55, 57, 54, 0], [18, 7, 16, 23, 1], [19, 20, 2]),
  ([17, 6, 16, 23, 0], [26, 1], [19, 20, 2]),
  ([16, 23, 0], [17, 5, 26, 1], [25, 2]),
  ([16, 23, 0], [24, 3, 21, 1], [18, 4, 19, 20, 2]),
  ([22, 0], [13, 26, 1], [15, 24, 3, 20, 2]),
  ([18, 7, 16, 23, 0], [13, 26, 1], [14, 25, 2]),
  ([15, 8, 22, 0], [12, 11, 21, 1], [17, 6, 25, 2]),
  ([12, 56, 57, 54, 0], [21, 1], [14, 25, 2]),
  ([56, 57, 54, 0], [11, 21, 1], [10, 15, 8, 22, 2]),
  ([8, 22, 0], [26, 1], [9, 14, 25, 2]),
  ([9, 13, 8, 22, 0], [11, 21, 1], [25, 2]),
  ([8, 22, 0], [24, 3, 21, 1], [10, 17, 6, 25, 2]),
  ([23, 0], [7, 24, 3, 21, 1], [6, 25, 2]),
  ([10, 15, 8, 22, 0], [5, 26, 1], [6, 25, 2]),
  ([7, 16, 23, 0], [9, 13, 26, 1], [4, 19, 20, 2]),
  ([4, 55, 57, 54, 0], [5, 26, 1], [20, 2]),
  ([19, 4, 55, 57, 54, 0], [3, 21, 1], [2]),
  ([11, 12, 56, 57, 54, 0], [1], [3, 20, 2]),
  ([0], [8, 13, 26, 1], [2]),
  ([0], [1], [16, 6, 25, 2]),
  ([7, 16, 23, 0], [3, 21, 1], [15, 8, 22, 2]),
  ([6, 16, 23, 0], [14, 11, 21, 1], [2]),
  ([13, 8, 22, 0], [1], [5, 19, 20, 2]),
  ([54, 0], [50, 28, 48, 38, 39, 56, 12, 11, 21, 1], [49, 29, 47, 46, 31, 55, 4, 19, 20, 2]),
  ([50, 27, 54, 0], [48, 38, 39, 56, 12, 11, 21, 1], [53, 32, 46, 31, 55, 4, 19, 20, 2]),
  ([49, 27, 54, 0], [52, 41, 38, 39, 56, 12, 11, 21, 1], [47, 46, 31, 55, 4, 19, 20, 2]),
  ([47, 29, 49, 27, 54, 0], [48, 38, 39, 56, 12, 11, 21, 1], [51, 34, 45, 31, 55, 4, 19, 20, 2]),
  ([46, 47, 29, 49, 27, 54, 0], [45, 36, 41, 38, 39, 56, 12, 11, 21, 1], [55, 4, 19, 20, 2]),
  ([53, 28, 50, 27, 54, 0], [44, 37, 39, 56, 12, 11, 21, 1], [46, 31, 55, 4, 19, 20, 2]),
  ([43, 50, 27, 54, 0], [44, 37, 39, 56, 12, 11, 21, 1], [52, 29, 47, 46, 31, 55, 4, 19, 20, 2]),
  ([43, 50, 27, 54, 0], [51, 42, 37, 39, 56, 12, 11, 21, 1], [45, 31, 55, 4, 19, 20, 2]),
  ([49, 27, 54, 0], [42, 37, 39, 56, 12, 11, 21, 1], [40, 36, 45, 31, 55, 4, 19, 20, 2]),
  ([40, 35, 49, 27, 54, 0], [41, 38, 39, 56, 12, 11, 21, 1], [45, 31, 55, 4, 19, 20, 2]),
  ([42, 35, 49, 27, 54, 0], [39, 56, 12, 11, 21, 1], [44, 32, 46, 31, 55, 4, 19, 20, 2]),
  ([48, 28, 50, 27, 54, 0], [39, 56, 12, 11, 21, 1], [41, 36, 45, 31, 55, 4, 19, 20, 2]),
  ([38, 48, 28, 50, 27, 54, 0], [56, 12, 11, 21, 1], [37, 44, 32, 46, 31, 55, 4, 19, 20, 2]),
  ([35, 49, 27, 54, 0], [53, 28, 48, 38, 39, 56, 12, 11, 21, 1], [36, 45, 31, 55, 4, 19, 20, 2]),
  ([52, 29, 49, 27, 54, 0], [38, 39, 56, 12, 11, 21, 1], [36, 45, 31, 55, 4, 19, 20, 2]),
  ([35, 49, 27, 54, 0], [37, 39, 56, 12, 11, 21, 1], [51, 34, 45, 31, 55, 4, 19, 20, 2]),
  ([50, 27, 54, 0], [33, 44, 37, 39, 56, 12, 11, 21, 1], [34, 45, 31, 55, 4, 19, 20, 2]),
  ([33, 43, 50, 27, 54, 0], [37, 39, 56, 12, 11, 21, 1], [32, 46, 31, 55, 4, 19, 20, 2]),
  ([34, 43, 50, 27, 54, 0], [36, 41, 38, 39, 56, 12, 11, 21, 1], [31, 55, 4, 19, 20, 2]),
  ([47, 29, 49, 27, 54, 0], [32, 44, 37, 39, 56, 12, 11, 21, 1], [31, 55, 4, 19, 20, 2]),
  ([29, 49, 27, 54, 0], [30, 48, 38, 39, 56, 12, 11, 21, 1], [46, 31, 55, 4, 19, 20, 2]),
  ([28, 50, 27, 54, 0], [38, 39, 56, 12, 11, 21, 1], [30, 47, 46, 31, 55, 4, 19, 20, 2]),
  ([27, 54, 0], [35, 42, 37, 39, 56, 12, 11, 21, 1], [29, 47, 46, 31, 55, 4, 19, 20, 2]),
  ([27, 54, 0], [28, 48, 38, 39, 56, 12, 11, 21, 1], [43, 34, 45, 31, 55, 4, 19, 20, 2]),
  ([42, 35, 49, 27, 54, 0], [30, 48, 38, 39, 56, 12, 11, 21, 1], [34, 45, 31, 55, 4, 19, 20, 2]),
  ([29, 49, 27, 54, 0], [41, 38, 39, 56, 12, 11, 21, 1], [33, 44, 32, 46, 31, 55, 4, 19, 20, 2]),
  ([28, 50, 27, 54, 0], [40, 35, 42, 37, 39, 56, 12, 11, 21, 1], [32, 46, 31, 55, 4, 19, 20, 2]),
  ([0], [57, 56, 12, 11, 21, 1], [27, 49, 29, 47, 46, 31, 55, 4, 19, 20, 2]),
  ([57, 54, 0], [31, 45, 36, 41, 38, 39, 56, 12, 11, 21, 1], [4, 19, 20, 2]),
  ([57, 54, 0], [12, 11, 21, 1], [39, 37, 44, 32, 46, 31, 55, 4, 19, 20, 2]),
  ([54, 0], [56, 12, 11, 21, 1], [55, 4, 19, 20, 2])]

private def apart (U V : List X) : Prop := ∀ x ∈ U, x ∉ V
private instance (U V : List X) : Decidable (apart U V) := by unfold apart; infer_instance
private def free (U V W : List X) : Prop := apart U V ∧ apart U W ∧ apart V W
private instance (U V W : List X) : Decidable (free U V W) := by unfold free; infer_instance
private def safe (a b : X) (L : List X) : Prop := a ∉ L ∧ b ∉ L

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem avoid (a b : X) (U V W : List X) (h : free U V W) :
    safe a b U ∨ safe a b V ∨ safe a b W := by
  classical
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
    by_cases ha' : a ∈ V <;> by_cases hb' : b ∈ V <;>
    by_cases ha'' : a ∈ W <;> by_cases hb'' : b ∈ W
  all_goals first
    | exact Or.inl ⟨ha,hb⟩
    | exact Or.inr (Or.inl ⟨ha',hb'⟩)
    | exact Or.inr (Or.inr ⟨ha'',hb''⟩)
    | exact (h.1 _ ha ha').elim
    | exact (h.1 _ hb hb').elim
    | exact (h.2.1 _ ha ha'').elim
    | exact (h.2.1 _ hb hb'').elim
    | exact (h.2.2 _ ha' ha'').elim
    | exact (h.2.2 _ hb' hb'').elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chainReach {a b x y : X} {hx : x ≠ a ∧ x ≠ b} {hy : y ≠ a ∧ y ≠ b}
    (L : List X) (hL : (x :: (L ++ [y])).IsChain G.Adj) (hs : safe a b L) :
      (G.induce {v | v ≠ a ∧ v ≠ b}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction L generalizing x with
  | nil => exact SimpleGraph.Adj.reachable (List.isChain_cons_cons.mp hL).1
  | cons z zs ih =>
    have he := List.isChain_cons_cons.mp hL
    have hz : z ≠ a ∧ z ≠ b :=
      ⟨fun h => hs.1 (by simp [h]), fun h => hs.2 (by simp [h])⟩
    have hh : safe a b zs := ⟨fun h => hs.1 (by simp [h]), fun h => hs.2 (by simp [h])⟩
    exact (SimpleGraph.Adj.reachable (G := G.induce {v | v ≠ a ∧ v ≠ b})
      (u := ⟨x,hx⟩) (v := ⟨z,hz⟩) he.1).trans (ih he.2 hh)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fanOK : ∀ x : X, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 →
    let (U,V,W) := fanTable x
    free U V W ∧ U.getLast? = some 0 ∧ V.getLast? = some 1 ∧ W.getLast? = some 2 ∧
      (x::U).IsChain G.Adj ∧ (x::V).IsChain G.Adj ∧ (x::W).IsChain G.Adj := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem tailDecomp {s : List X} {y : X} (h : s.getLast? = some y) : ∃ L, s = L ++ [y] := by
  induction s with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => simp at h; exact ⟨[], by simp [h]⟩
    | cons u us =>
      have h' : (u::us).getLast? = some y := by simpa using h
      obtain ⟨L,hL⟩ := ih h'
      exact ⟨x::L, congrArg (x::·) hL⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem reachRoot {a b x : X} (hx : x ≠ a ∧ x ≠ b) :
    ∃ y : Deletion a b, (y.val = 0 ∨ y.val = 1 ∨ y.val = 2) ∧
      (G.induce {v | v ≠ a ∧ v ≠ b}).Reachable ⟨x,hx⟩ y := by
  by_cases h : x = 0 ∨ x = 1 ∨ x = 2
  · exact ⟨⟨x,hx⟩,h,SimpleGraph.Reachable.rfl⟩
  have h' : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 := by push_neg at h; exact h
  have hc := fanOK x h'
  cases ht : fanTable x with
  | mk U rest =>
    rcases rest with ⟨V,W⟩
    rw [ht] at hc
    obtain ⟨hd,h₀,h₁,h₂,hu,hv,hw⟩ := hc
    have reach (L : List X) (z : X) (hr : z = 0 ∨ z = 1 ∨ z = 2) (hl : L.getLast? = some z)
        (he : (x::L).IsChain G.Adj) (hs : safe a b L) :
        ∃ y : Deletion a b, (y.val = 0 ∨ y.val = 1 ∨ y.val = 2) ∧
          (G.induce {v | v ≠ a ∧ v ≠ b}).Reachable ⟨x,hx⟩ y := by
      obtain ⟨M, rfl⟩ := tailDecomp hl
      have hz : z ≠ a ∧ z ≠ b := 
        ⟨fun h => hs.1 (by simp [h]),fun h => hs.2 (by simp [h])⟩
      exact ⟨⟨z,hz⟩,hr,chainReach M he ⟨fun h => hs.1 (by simp [h]),fun h => hs.2 (by simp [h])⟩⟩
    rcases avoid a b U V W hd with hs | hs | hs
    · exact reach U 0 (Or.inl rfl) h₀ hu hs
    · exact reach V 1 (Or.inr (Or.inl rfl)) h₁ hv hs
    · exact reach W 2 (Or.inr (Or.inr rfl)) h₂ hw hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem join {a b x y : X} {hx : x ≠ a ∧ x ≠ b} {hy : y ≠ a ∧ y ≠ b}
    (U V W : List X) (hd : free U V W)
    (hu : (x::(U++[y])).IsChain G.Adj) (hv : (x::(V++[y])).IsChain G.Adj)
    (hw : (x::(W++[y])).IsChain G.Adj) :
    (G.induce {v | v ≠ a ∧ v ≠ b}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  rcases avoid a b U V W hd with h | h | h
  · exact chainReach U hu h
  · exact chainReach V hv h
  · exact chainReach W hw h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem joined01 (c d : X) (ha : (0 : X) ≠ c ∧ (0 : X) ≠ d)
    (hb : (1 : X) ≠ c ∧ (1 : X) ≠ d) :
    (G.induce {v | v ≠ c ∧ v ≠ d}).Reachable ⟨0,ha⟩ ⟨1,hb⟩ :=
  join [22, 8, 13, 26] [23] [54, 57, 56, 12, 11, 21] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem joined02 (c d : X) (ha : (0 : X) ≠ c ∧ (0 : X) ≠ d)
    (hb : (2 : X) ≠ c ∧ (2 : X) ≠ d) :
    (G.induce {v | v ≠ c ∧ v ≠ d}).Reachable ⟨0,ha⟩ ⟨2,hb⟩ :=
  join [22] [23, 16, 6, 25] [54, 57, 55, 4, 19, 20] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem joined12 (c d : X) (ha : (1 : X) ≠ c ∧ (1 : X) ≠ d)
    (hb : (2 : X) ≠ c ∧ (2 : X) ≠ d) :
    (G.induce {v | v ≠ c ∧ v ≠ d}).Reachable ⟨1,ha⟩ ⟨2,hb⟩ :=
  join [23, 0, 22] [21, 3, 20] [26, 5, 17, 6, 25] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem allRootReach {a b : X} (x y : Deletion a b)
    (hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) (hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2) :
      (G.induce {v | v ≠ a ∧ v ≠ b}).Reachable x y := by
  obtain ⟨x,hx'⟩ := x
  obtain ⟨y,hy'⟩ := y
  change x = 0 ∨ x = 1 ∨ x = 2 at hx
  change y = 0 ∨ y = 1 ∨ y = 2 at hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | exact SimpleGraph.Reachable.rfl
    | exact joined01 a b hx' hy'
    | exact joined02 a b hx' hy'
    | exact joined12 a b hx' hy'
    | exact (joined01 a b hy' hx').symm
    | exact (joined02 a b hy' hx').symm
    | exact (joined12 a b hy' hx').symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem three : vertexThreeConnected G := by
  refine ⟨by decide, fun a b => (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨root a b, rootOK a b⟩⟩⟩⟩
  intro x y
  obtain ⟨u, hu, hxu⟩ := reachRoot x.property
  obtain ⟨v, hv, hyv⟩ := reachRoot y.property
  exact hxu.trans ((allRootReach u v hu hv).trans hyv.symm)

private abbrev Edges := List (X × X)

private def matchList : ℕ → List X → List Edges
  | _, [] => [[]]
  | 0, _::_ => []
  | fuel+1, x::xs => ((nbr x).filter xs.contains).flatMap fun y =>
      (matchList fuel (xs.erase y)).map ((x,y)::·)

private def cut (L : Edges) (x y : X) : Prop := (x,y) ∈ L ∨ (y,x) ∈ L
private instance (L : Edges) : DecidableRel (cut L) := fun x y => by unfold cut; infer_instance
private def factor (L : Edges) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ ¬cut L x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hh => h.2 (hh.elim Or.inr Or.inl)⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩
private instance (L : Edges) : DecidableRel (factor L).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ ¬cut L x y))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem matSound (m : X → X) (mi : Function.Involutive m)
    (ma : ∀ x, G.Adj x (m x)) (fuel : ℕ) (s : List X)
    (hlen : s.length ≤ fuel) (hn : s.Nodup) (hm : ∀ x ∈ s, m x ∈ s) :
    ∃ L ∈ matchList fuel s, ∀ x y, cut L x y ↔ (x ∈ s ∧ m x = y) := by
  induction fuel generalizing s with
  | zero => cases s with
    | nil => exact ⟨[], by simp [matchList], by simp [cut]⟩
    | cons x xs => simp at hlen
  | succ fuel ih =>
    cases s with
    | nil => exact ⟨[], by simp [matchList], by simp [cut]⟩
    | cons a as =>
      have hne (x : X) : m x ≠ x := fun h => G.irrefl (h ▸ ma x)
      have hmA : m a ∈ as := by
        simpa [List.mem_cons, hne a] using hm a (by simp)
      have hpart := List.nodup_cons.mp hn
      obtain ⟨L, hL, hcut⟩ := ih (as.erase (m a)) (by
          rw [List.length_erase_of_mem hmA]; simp at hlen; omega)
        (hpart.2.sublist (List.erase_sublist ..)) (by
          intro x hx
          have hxmem := List.mem_of_mem_erase hx
          have hxA : x ≠ a := fun h => hpart.1 (h ▸ hxmem)
          have hxM : x ≠ m a := fun h => (List.Nodup.not_mem_erase hpart.2) (h ▸ hx)
          have hxm : m x ≠ m a := fun h => hxA (mi.injective h)
          have hx0 : m x ≠ a := fun h => hxM (by rw [← h, mi])
          apply (List.mem_erase_of_ne hxm).2
          simpa [List.mem_cons, hx0] using hm x (by simp [hxmem]))
      refine ⟨(a,m a)::L, ?_, ?_⟩
      · simp only [matchList, List.mem_flatMap, List.mem_filter, List.contains_iff_mem, List.mem_map]
        exact ⟨m a, ⟨ma a, hmA⟩, L, hL, rfl⟩
      · intro x y
        have e : cut ((a,m a)::L) x y ↔ (x = a ∧ y = m a) ∨ (x = m a ∧ y = a) ∨ cut L x y := by
          simp only [cut, List.mem_cons, Prod.mk.injEq]; tauto
        rw [e, hcut]
        constructor
        · rintro (⟨ha,hy⟩ | ⟨hmx,hy⟩ | ⟨hx,hy⟩)
          · exact ⟨List.mem_cons.mpr (Or.inl ha), (congrArg m ha).trans hy.symm⟩
          · exact ⟨List.mem_cons.mpr (Or.inr (hmx.symm ▸ hmA)), (congrArg m hmx).trans ((mi a).trans hy.symm)⟩
          · exact ⟨List.mem_cons.mpr (Or.inr (List.mem_of_mem_erase hx)), hy⟩
        · rintro ⟨hx,rfl⟩
          by_cases ha : x = a
          · exact Or.inl ⟨ha, congrArg m ha⟩
          by_cases hb : x = m a
          · exact Or.inr (Or.inl ⟨hb, (congrArg m hb).trans (mi a)⟩)
          exact Or.inr (Or.inr ⟨(List.mem_erase_of_ne hb).2 ((List.mem_cons.mp hx).resolve_left ha),rfl⟩)

private def enc (x y : X) : Nat := 58 * min x.val y.val + max x.val y.val
private def encM : Edges → Nat
  | [] => 0
  | (x,y)::es => (2^enc x y) ||| encM es

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem encEq (a b x y : X) : enc a b = enc x y ↔
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rcases le_total a.val b.val with hab | hba <;> rcases le_total x.val y.val with hxy | hyx <;>
    simp only [enc, min_eq_left, min_eq_right, max_eq_left, max_eq_right, *, Fin.ext_iff] <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem encBit (L : Edges) (x y : X) : (encM L).testBit (enc x y) = true ↔ cut L x y := by
  induction L with
  | nil => simp [encM, cut]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [encM, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, encEq, ih, cut,
      List.mem_cons, Prod.mk.injEq]
    tauto

private def next (M : Nat) (prev curr : X) : Option X :=
  (nbr curr).find? (fun x => x != prev && !(M.testBit (enc curr x)))

private def path (M : Nat) : ℕ → X → X → List X
  | 0, _, _ => []
  | k+1, prev, curr => curr :: (match next M prev curr with
    | none => []
    | some x => path M k curr x)

private def mkLoop (M : Nat) (k : ℕ) (r : X) : List X := r :: (match
    (nbr r).find? (fun x => !(M.testBit (enc r x))) with
    | none => []
    | some x => path M (k-1) r x)

private def partitionCyclesBits (M : Nat) : List (List X) :=
  let p := mkLoop M 30 57
  let rest := vertices.filter (fun x => !p.contains x)
  match rest with
  | [] => [p]
  | b::bs =>
    let q := mkLoop M 14 b
    match bs.find? (fun x => !q.contains x) with
    | none => [p,q]
    | some c => [p,q,mkLoop M 14 c]

private def propCycle (L : Edges) : List X → Prop
  | [] => False
  | x::xs => (x::xs).IsChain (factor L).Adj ∧ (factor L).Adj (xs.getLastD x) x
private instance (L : Edges) (xs : List X) : Decidable (propCycle L xs) := by
  cases xs <;> unfold propCycle <;> infer_instance

private def mask : X → Nat := ![18014398522064896, 77594624, 38797312, 19922944, 36028797019750400, 67764224, 33751040, 17104896, 4235264, 286720, 167936, 2117632, 72057594037931008, 67109632, 33556992, 16778496, 8388800, 1120, 656, 1048624, 524300, 2058, 261, 65539, 32904, 16452, 8226, 19703248369745920, 10414574138294272, 5207287069147136, 2674012278751232, 36134350135230464, 9095160184963072, 4529987906437120, 2295780278796288, 568447511560192, 38482906972160, 22539988369408, 284223755780096, 72058006354788352, 9007302333956096, 4503943224754176, 2251971612377088, 1125925676646400, 150323855360, 88046829568, 140743930806272, 70370354790400, 276220084224, 35030827008, 8796495675392, 4416300122112, 2208150061056, 1104075030528, 144115188210073601, 144115190223339536, 144115737831673856, 126100789566373888]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem adjBit : ∀ u v : X, (mask u).testBit v.val = true ↔ G.Adj u v := by decide +kernel

private def edge (M : Nat) (a b : X) : Bool :=
  (mask a).testBit b.val && !(M.testBit (enc a b))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem edgeGood (L : Edges) (a b : X) : edge (encM L) a b = true ↔ (factor L).Adj a b := by
  rw [edge, Bool.and_eq_true, adjBit, Bool.not_eq_true']
  change (G.Adj a b ∧ (encM L).testBit (enc a b) = false) ↔ (G.Adj a b ∧ ¬ cut L a b)
  rw [← encBit]
  simp

private def checkChain (M : Nat) : List X → Bool
  | [] | [_] => true
  | a::b::cs => edge M a b && checkChain M (b::cs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkChainGood (L : Edges) (s : List X) :
    checkChain (encM L) s = true ↔ s.IsChain (factor L).Adj := by
  induction s with
  | nil => simp [checkChain]
  | cons a t ih =>
    cases t with
    | nil => simp [checkChain]
    | cons b r => rw [checkChain, Bool.and_eq_true, edgeGood, ih, List.isChain_cons_cons]

private def checkCycle (M : Nat) : List X → Bool
  | [] => false
  | x::xs => checkChain M (x::xs) && edge M (xs.getLastD x) x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkCycleGood (L : Edges) (s : List X) :
    checkCycle (encM L) s = true ↔ propCycle L s := by
  cases s <;> simp [checkCycle, propCycle, checkChainGood, edgeGood]

private def scan : List X → Nat × Bool
  | [] => (0,true)
  | x::xs =>
    let p := scan xs
    ((1 <<< x.val) ||| p.1, !p.1.testBit x.val && p.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seenGood (s : List X) (v : X) : (scan s).1.testBit v.val = true ↔ v ∈ s := by
  induction s with
  | nil => simp [scan]
  | cons x xs ih =>
    change ((1 <<< x.val) ||| (scan xs).1).testBit v.val = true ↔ v ∈ x::xs
    rw [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow]
    rw [Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons, Fin.ext_iff]
    exact or_congr eq_comm Iff.rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem scanGood (s : List X) : (scan s).2 = true ↔ s.Nodup := by
  induction s with
  | nil => simp [scan]
  | cons x xs ih =>
    change (!(scan xs).1.testBit x.val && (scan xs).2) = true ↔ (x::xs).Nodup
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, seenGood, ih, List.nodup_cons]

private def passes (L : Edges) : Prop :=
  let M := encM L
  let C := partitionCyclesBits M
  let V := C.flatten
  (C.map List.length == [30,14,14] && (scan V).2 && (V.length == 58) && C.all (checkCycle M)) = true
private instance (L : Edges) : Decidable (passes L) := by unfold passes; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem passSound (L : Edges) (h : passes L) :
    let C := partitionCyclesBits (encM L)
    C.map List.length = [30,14,14] ∧ C.flatten.Nodup ∧ C.flatten.length = 58 ∧ ∀ l ∈ C, propCycle L l := by
  unfold passes at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, scanGood, List.all_eq_true, checkCycleGood] at h
  tauto

private def allMatch := matchList 58 order

private def normV (e : Equiv.Perm X) (m : X → X) (x : X) : X := e (m (e.symm x))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem normInv (e : Equiv.Perm X) (m : X → X) (hm : Function.Involutive m) :
    Function.Involutive (normV e m) := by
  intro x
  simp only [normV, Equiv.symm_apply_apply, hm _, Equiv.apply_symm_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem normAdj (e : Equiv.Perm X) (m : X → X) (hm : ∀ x, G.Adj x (m x))
    (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y) : ∀ x, G.Adj x (normV e m x) := by
  intro x
  simpa [normV] using (he (e.symm x) (m (e.symm x))).mpr (hm (e.symm x))

private def rot0V : X → X := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57]
private def rot0 : Equiv.Perm X where
  toFun := rot0V
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rot0Adj : ∀ a b, G.Adj (rot0 a) (rot0 b) ↔ G.Adj a b := by decide +kernel

private def rot1V : X → X := ![4, 5, 7, 6, 0, 1, 3, 2, 9, 8, 11, 10, 12, 13, 15, 14, 20, 21, 22, 23, 16, 17, 18, 19, 25, 24, 26, 31, 32, 34, 33, 27, 28, 30, 29, 36, 35, 38, 37, 39, 40, 42, 41, 47, 48, 49, 50, 43, 44, 45, 46, 52, 51, 53, 55, 54, 56, 57]
private def rot1 : Equiv.Perm X where
  toFun := rot1V
  invFun := ![4, 5, 7, 6, 0, 1, 3, 2, 9, 8, 11, 10, 12, 13, 15, 14, 20, 21, 22, 23, 16, 17, 18, 19, 25, 24, 26, 31, 32, 34, 33, 27, 28, 30, 29, 36, 35, 38, 37, 39, 40, 42, 41, 47, 48, 49, 50, 43, 44, 45, 46, 52, 51, 53, 55, 54, 56, 57]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rot1Adj : ∀ a b, G.Adj (rot1 a) (rot1 b) ↔ G.Adj a b := by decide +kernel

private def rot2V : X → X := ![4, 7, 5, 6, 12, 15, 13, 14, 20, 21, 22, 23, 0, 3, 1, 2, 9, 8, 11, 10, 17, 16, 19, 18, 25, 26, 24, 31, 34, 32, 33, 39, 42, 40, 41, 47, 48, 49, 50, 27, 30, 28, 29, 36, 35, 38, 37, 44, 43, 46, 45, 52, 53, 51, 55, 56, 54, 57]
private def rot2 : Equiv.Perm X where
  toFun := rot2V
  invFun := ![12, 14, 15, 13, 0, 2, 3, 1, 17, 16, 19, 18, 4, 6, 7, 5, 21, 20, 23, 22, 8, 9, 10, 11, 26, 24, 25, 39, 41, 42, 40, 27, 29, 30, 28, 44, 43, 46, 45, 31, 33, 34, 32, 48, 47, 50, 49, 35, 36, 37, 38, 53, 51, 52, 56, 54, 55, 57]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rot2Adj : ∀ a b, G.Adj (rot2 a) (rot2 b) ↔ G.Adj a b := by decide +kernel

private def swapV : X → X := ![27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 54, 55, 56, 57]
private def swap : Equiv.Perm X where
  toFun := swapV
  invFun := ![27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 54, 55, 56, 57]
  left_inv := by decide +kernel
  right_inv := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem swapAdj : ∀ a b, G.Adj (swap a) (swap b) ↔ G.Adj a b := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem normal (m : X → X) (hi : Function.Involutive m) (hm : ∀ x, G.Adj x (m x)) :
    ∃ e : Equiv.Perm X, (∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y) ∧
      normV e m 57 = 54 ∧ normV e m 55 = 4 := by
  have h : m 57 = 54 ∨ m 57 = 55 ∨ m 57 = 56 := by
    have hh := hm 57
    change m 57 ∈ ([54,55,56] : List X) at hh
    simpa using hh
  have rot : ∃ e₀ : Equiv.Perm X, (∀ x y, G.Adj (e₀ x) (e₀ y) ↔ G.Adj x y) ∧
      normV e₀ m 57 = 54 := by
    rcases h with h | h | h
    · exact ⟨rot0, rot0Adj, by rw [normV, show rot0.symm 57 = 57 by decide +kernel, h]; decide +kernel⟩
    · exact ⟨rot1, rot1Adj, by rw [normV, show rot1.symm 57 = 57 by decide +kernel, h]; decide +kernel⟩
    · exact ⟨rot2, rot2Adj, by rw [normV, show rot2.symm 57 = 57 by decide +kernel, h]; decide +kernel⟩
  obtain ⟨e, he, h57⟩ := rot
  have h55 : normV e m 55 = 4 ∨ normV e m 55 = 31 := by
    have hh := normAdj e m hm he 55
    change normV e m 55 ∈ ([4,31,57] : List X) at hh
    have hn : normV e m 55 ≠ 57 := by
      intro hh
      have hu := normInv e m hi 55
      rw [hh,h57] at hu
      contradiction
    simpa [hn] using hh
  rcases h55 with hh | hh
  · exact ⟨e,he,h57,hh⟩
  · refine ⟨e.trans swap, fun x y => (swapAdj (e x) (e y)).trans (he x y), ?_, ?_⟩
    · change swap (normV e m (swap.symm 57)) = 54
      rw [show swap.symm 57 = 57 by decide +kernel, h57]
      decide +kernel
    · change swap (normV e m (swap.symm 55)) = 4
      rw [show swap.symm 55 = 55 by decide +kernel, hh]
      decide +kernel

private def headEdges (z : X) : Edges := [(57,54), (55,4), (56,z)]
private def leftOver (z : X) : List X := vertices.filter (fun x => !([57,54,55,4,56,z] : List X).contains x)
private def forcedMate (z x : X) : X :=
  if x = 57 then 54 else if x = 54 then 57 else
  if x = 55 then 4 else if x = 4 then 55 else if x = 56 then z else 56

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem forcedCert : ∀ z : X, z = 12 ∨ z = 39 →
    ∀ x y, cut (headEdges z) x y ↔ (x ∉ leftOver z ∧ forcedMate z x = y) := by
  have h₁ : ∀ x y : X, cut (headEdges 12) x y ↔ (x ∉ leftOver 12 ∧ forcedMate 12 x = y) := by decide +kernel
  have h₂ : ∀ x y : X, cut (headEdges 39) x y ↔ (x ∉ leftOver 39 ∧ forcedMate 39 x = y) := by decide +kernel
  rintro z (rfl | rfl)
  · exact h₁
  · exact h₂

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem forcedMatch (m : X → X) (hi : Function.Involutive m) (hm : ∀ x, G.Adj x (m x))
    (h57 : m 57 = 54) (h55 : m 55 = 4) :
    ∃ z : X, (z = 12 ∨ z = 39) ∧ ∃ L ∈ matchList 52 (leftOver z),
      ∀ x y, cut (headEdges z ++ L) x y ↔ m x = y := by
  let z := m 56
  have h54 : m 54 = 57 := h57 ▸ hi 57
  have h4 : m 4 = 55 := h55 ▸ hi 55
  have hz : m z = 56 := hi 56
  have hz56 : m 56 = z := rfl
  have hzn : z ≠ 57 := by
    intro hh
    rw [hh,h57] at hz
    contradiction
  have hab : z = 12 ∨ z = 39 := by
    have h := hm 56
    change z ∈ ([12,39,57] : List X) at h
    simpa [hzn] using h
  have agree (x : X) (hx : x ∉ leftOver z) : m x = forcedMate z x := by
    have H12 : ∀ t : X, t ∉ leftOver 12 → t = 57 ∨ t = 54 ∨ t = 55 ∨ t = 4 ∨ t = 56 ∨ t = 12 := by decide +kernel
    have H39 : ∀ t : X, t ∉ leftOver 39 → t = 57 ∨ t = 54 ∨ t = 55 ∨ t = 4 ∨ t = 56 ∨ t = 39 := by decide +kernel
    have hx' : x = 57 ∨ x = 54 ∨ x = 55 ∨ x = 4 ∨ x = 56 ∨ x = z := by
      rcases hab with h|h
      · rw [h] at hx ⊢; exact H12 x hx
      · rw [h] at hx ⊢; exact H39 x hx
    rcases hx' with rfl | rfl | rfl | rfl | rfl | hh
    all_goals rcases hab with hh' | hh' <;> simp_all [forcedMate] <;> try decide
  have closed (x : X) (hx : x ∈ leftOver z) : m x ∈ leftOver z := by
    by_contra hn
    have H := (forcedCert z hab _ _).mpr ⟨hn,(agree _ hn).symm⟩
    rw [hi] at H
    have H' : cut (headEdges z) x (m x) := H.elim Or.inr Or.inl
    exact ((forcedCert z hab _ _).mp H').1 hx
  have len : (leftOver z).length ≤ 52 := by rcases hab with hh|hh <;> rw [hh] <;> decide +kernel
  have nd : (leftOver z).Nodup := by rcases hab with hh|hh <;> rw [hh] <;> decide +kernel
  obtain ⟨L,hL,hcut⟩ := matSound m hi hm 52 (leftOver z) len nd closed
  refine ⟨z,hab,L,hL,fun x y => ?_⟩
  have E : cut (headEdges z ++ L) x y ↔ cut (headEdges z) x y ∨ cut L x y := by
    simp only [cut, List.mem_append]; tauto
  rw [E, forcedCert z hab, hcut]
  by_cases hx : x ∈ leftOver z
  · simp [hx]
  · simp [hx, ← agree x hx]

private abbrev State := List X × Edges

private def step : State → List State
  | ([], P) => [([],P)]
  | (x::xs, P) => ((nbr x).filter xs.contains).map (fun y => (xs.erase y, P ++ [(x,y)]))

private def front : ℕ → List State → List State
  | 0, ss => ss
  | k+1, ss => front k (ss.flatMap step)

private def goodState (fuel : ℕ) (s : State) : Prop :=
  ∀ L ∈ matchList fuel s.1, passes (s.2 ++ L)
private instance (fuel : ℕ) (s : State) : Decidable (goodState fuel s) := by
  unfold goodState; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem advance (fuel : ℕ) (s : State)
    (h : ∀ t ∈ step s, goodState fuel t) : goodState (fuel+1) s := by
  rcases s with ⟨l,P⟩
  cases l with
  | nil =>
    simpa only [goodState, matchList] using h ([],P) (by simp [step])
  | cons x xs =>
    intro L hL
    simp only [matchList, List.mem_flatMap, List.mem_map] at hL
    obtain ⟨y, hy, R, hR, rfl⟩ := hL
    have ht : (xs.erase y, P ++ [(x,y)]) ∈ step (x::xs,P) := by
      exact List.mem_map.mpr ⟨y, hy, rfl⟩
    simpa only [List.append_assoc, List.singleton_append] using h _ ht _ hR

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem unroll (k fuel : ℕ) (ss : List State)
    (h : ∀ t ∈ front k ss, goodState fuel t) : ∀ t ∈ ss, goodState (fuel+k) t := by
  induction k generalizing ss with
  | zero => exact h
  | succ k ih =>
    intro t ht
    apply advance
    intro u hu
    exact ih _ h u (List.mem_flatMap.mpr ⟨t,ht,hu⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem noType : matchList 52 (leftOver 12) = [] := by decide +kernel

private def c0 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,21),(2,20),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood0 : goodState 48 c0 := by
  decide +kernel

private def c1 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,21),(2,25),(3,20)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood1 : goodState 48 c1 := by
  decide +kernel

private def c2 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,21),(2,25),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood2 : goodState 48 c2 := by
  decide +kernel

private def c3 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,23),(2,20),(3,21)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood3 : goodState 48 c3 := by
  decide +kernel

private def c4 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,23),(2,20),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood4 : goodState 48 c4 := by
  decide +kernel

private def c5 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,23),(2,25),(3,20)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood5 : goodState 48 c5 := by
  decide +kernel

private def c6 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,23),(2,25),(3,21)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood6 : goodState 48 c6 := by
  decide +kernel

private def c7 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,23),(2,25),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood7 : goodState 48 c7 := by
  decide +kernel

private def c8 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,26),(2,20),(3,21)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood8 : goodState 48 c8 := by
  decide +kernel

private def c9 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,26),(2,20),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood9 : goodState 48 c9 := by
  decide +kernel

private def c10 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,26),(2,25),(3,20)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood10 : goodState 48 c10 := by
  decide +kernel

private def c11 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,26),(2,25),(3,21)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood11 : goodState 48 c11 := by
  decide +kernel

private def c12 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,22),(1,26),(2,25),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood12 : goodState 48 c12 := by
  decide +kernel

private def c13 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,21),(2,20),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood13 : goodState 48 c13 := by
  decide +kernel

private def c14 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,21),(2,22),(3,20)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood14 : goodState 48 c14 := by
  decide +kernel

private def c15 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,21),(2,22),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood15 : goodState 48 c15 := by
  decide +kernel

private def c16 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,21),(2,25),(3,20)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood16 : goodState 48 c16 := by
  decide +kernel

private def c17 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,21),(2,25),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood17 : goodState 48 c17 := by
  decide +kernel

private def c18 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,20),(3,21)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood18 : goodState 48 c18 := by
  decide +kernel

private def c19 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,20),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood19 : goodState 48 c19 := by
  decide +kernel

private def c20 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,22),(3,20)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood20 : goodState 48 c20 := by
  decide +kernel

private def c21 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,22),(3,21)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood21 : goodState 48 c21 := by
  decide +kernel

private def c22 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,22),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood22 : goodState 48 c22 := by
  decide +kernel

private def c23 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,25),(3,20)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood23 : goodState 48 c23 := by
  decide +kernel

private def c24 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,25),(3,21)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood24 : goodState 48 c24 := by
  decide +kernel

private def c25 : State := ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [(57,54),(55,4),(56,39),(0,23),(1,26),(2,25),(3,24)])
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cgood25 : goodState 48 c25 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem normChecked : ∀ s ∈ [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25], goodState 48 s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cgood0
  · exact cgood1
  · exact cgood2
  · exact cgood3
  · exact cgood4
  · exact cgood5
  · exact cgood6
  · exact cgood7
  · exact cgood8
  · exact cgood9
  · exact cgood10
  · exact cgood11
  · exact cgood12
  · exact cgood13
  · exact cgood14
  · exact cgood15
  · exact cgood16
  · exact cgood17
  · exact cgood18
  · exact cgood19
  · exact cgood20
  · exact cgood21
  · exact cgood22
  · exact cgood23
  · exact cgood24
  · exact cgood25

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem normPass : ∀ z : X, z = 12 ∨ z = 39 → ∀ L ∈ matchList 52 (leftOver z), passes (headEdges z ++ L) := by
  rintro z (rfl | rfl)
  · simp [noType]
  · have h : front 4 [(leftOver 39,headEdges 39)] = [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25] := by decide +kernel
    exact unroll 4 48 [(leftOver 39,headEdges 39)] (h.symm ▸ normChecked) (leftOver 39,headEdges 39) (by simp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem complement (F : SimpleGraph X) (hFG : F ≤ G) (hF : ∀ x, degree F x = 2) :
    ∃ m : X → X, Function.Involutive m ∧ ∀ x y, (G.Adj x y ∧ ¬ F.Adj x y) ↔ m x = y := by
  classical
  have single (x : X) : ∃ y : X, ∀ z : X, (G.Adj x z ∧ ¬ F.Adj x z) ↔ y = z := by
    let S := (Finset.univ : Finset X).filter (G.Adj x)
    let T := (Finset.univ : Finset X).filter (F.Adj x)
    have hS : S.card = 3 := (degree_eq G x).symm.trans (deg x)
    have hT : T.card = 2 := (degree_eq F x).symm.trans (hF x)
    have hTS : T ⊆ S := by intro z hz; simp [S, T] at hz ⊢; exact hFG hz
    have hST : (S \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hTS, hS, hT]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hST
    exact ⟨z, fun y => by simpa [S,T,eq_comm] using (show y ∈ S \ T ↔ y ∈ ({z} : Finset X) by rw [hz])⟩
  choose m hm using single
  refine ⟨m, fun x => (hm (m x) x).1 ?_, hm⟩
  have hf := (hm x (m x)).2 rfl
  exact ⟨hf.1.symm, fun h => hf.2 h.symm⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem allFactors (F : SimpleGraph X) (hFG : F ≤ G) (hF : ∀ x, degree F x = 2) :
    cycleType F [30,14,14] := by
  classical
  obtain ⟨m, hmi, hm⟩ := complement F hFG hF
  have hma (x : X) := ((hm x (m x)).2 rfl).1
  obtain ⟨e,he,h57,h55⟩ := normal m hmi hma
  obtain ⟨z,hz,L,hL,hcut⟩ := forcedMatch (normV e m) (normInv e m hmi) (normAdj e m hma he) h57 h55
  let K := headEdges z ++ L
  have hmap (x y : X) : (factor K).Adj x y ↔ F.Adj (e.symm x) (e.symm y) := by
    change (G.Adj x y ∧ ¬ cut (headEdges z ++ L) x y) ↔ _
    have eAdj : G.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by simpa using he (e.symm x) (e.symm y)
    have eCut : normV e m x = y ↔ m (e.symm x) = e.symm y := by
      rw [normV, Equiv.apply_eq_iff_eq_symm_apply]
    rw [hcut, eCut, ← hm, eAdj]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1, hn⟩, fun h => ⟨hFG h, fun hh => hh.2 h⟩⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := passSound K (normPass z hz L hL)
  let C := partitionCyclesBits (encM K)
  have flattenEq (D : List (List X)) : (D.map (List.map e.symm)).flatten = D.flatten.map e.symm := by
    induction D with
    | nil => rfl
    | cons d ds ih =>
      change List.map e.symm d ++ (List.map (List.map e.symm) ds).flatten = List.map e.symm (d ++ ds.flatten)
      rw [ih, List.map_append]
  refine ⟨C.map (List.map e.symm), ?_, ?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def, C] using h₁
  · rw [flattenEq]
    exact h₂.map e.symm.injective
  · rw [flattenEq, List.length_map]
    exact h₃
  · intro D hD
    obtain ⟨D',hD',rfl⟩ := List.mem_map.mp hD
    have hLen := List.mem_map_of_mem (f := List.length) hD'
    change D'.length ∈ (partitionCyclesBits (encM K)).map List.length at hLen
    rw [h₁] at hLen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hLen
    refine ⟨?_, ?_⟩
    · rw [List.length_map]
      omega
    have hp := h₄ D' hD'
    cases D' with
    | nil => exact hp.elim
    | cons a as =>
      have mapChain (Q : List X) (hq : Q.IsChain (factor K).Adj) : (Q.map e.symm).IsChain F.Adj := by
        induction Q with
        | nil => simp
        | cons q ps ih =>
          cases ps with
          | nil => simp
          | cons v vs =>
            obtain ⟨hqv, hvs⟩ := List.isChain_cons_cons.mp hq
            exact List.isChain_cons_cons.mpr ⟨(hmap _ _).mp hqv, ih hvs⟩
      refine ⟨mapChain _ hp.1, ?_⟩
      simpa using (hmap _ _).mp hp.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem existsFactor : ∃ F ≤ G, ∀ v, degree F v = 2 := by
  let L := allMatch.headD []
  refine ⟨factor L, fun {_ _} h => h.1, fun v => ?_⟩
  rw [degree_eq]
  exact (by decide +kernel : ∀ v : X,
    ((Finset.univ : Finset X).filter (fun x => (factor L).Adj v x)).card = 2) v

end OMA.Mo180299

open OMA.Mo180299 in
/-- Two Coxeter graphs joined through a punctured K₃,₃. All spanning 2-factors have cycle sizes 30, 14, 14. -/
theorem OMA.solution : type_of% @OMA.S_mo_180299.main :=
  ⟨58, G, [30,14,14], three, deg, by unfold allowed; decide +kernel, existsFactor, allFactors⟩
