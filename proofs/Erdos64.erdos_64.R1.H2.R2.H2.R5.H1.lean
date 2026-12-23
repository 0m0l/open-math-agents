import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R5

/-! Cycle lengths from alternating triangle and pentagon arcs.

Two tiles of the same colour are equal or disjoint. Tiles of opposite colours meet
in at most one vertex. A chordless incidence window can therefore be expanded by
independently choosing one of the two arcs in each tile.

The cycle embedding helpers are adapted from the merged reduction
Erdos64.erdos_64.R1.H2.R2.H2.R3 (Apache-2.0). -/
open SimpleGraph

private def Side (b : Bool) : ℕ := if b then 5 else 3

private instance (b : Bool) : NeZero (Side b) := ⟨by cases b <;> decide⟩

private def Edge {V : Type} (G : SimpleGraph V) (b : Bool) (x y : V) : Prop :=
  G.Adj x y ∧ ((∃ z, G.Adj x z ∧ G.Adj z y) ↔ b = false)

private theorem edgeSym {V : Type} {G : SimpleGraph V} {b x y} (h : Edge G b x y) :
    Edge G b y x := ⟨h.1.symm, (show (∃ z, G.Adj y z ∧ G.Adj z x) ↔
      ∃ z, G.Adj x z ∧ G.Adj z y by grind [SimpleGraph.adj_comm]).trans h.2⟩

private structure RingTile {V : Type} (G : SimpleGraph V) (b : Bool) where
  f : Fin (Side b) ↪ V
  adj : ∀ i, Edge G b (f i) (f (i+1))

private theorem makeTiles {V : Type} {G : SimpleGraph V} {v : V}
    (ht : ∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v)
    (hp : ∃ f : Fin 5 ↪ V, f 0 = v ∧ ∀ j : Fin 5,
        G.Adj (f j) (f (j+1)) ∧ ¬ ∃ z, G.Adj (f j) z ∧ G.Adj z (f (j+1))) :
    ∀ b, ∃ t : RingTile G b, t.f 0 = v := by
  intro b
  cases b
  · obtain ⟨a,b,h₀,h₁,h₂⟩ := ht
    let f : Fin 3 → V := ![v,a,b]
    have inj : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f, h₀.ne, h₁.ne, h₂.ne, Ne.symm h₀.ne,
        Ne.symm h₁.ne, Ne.symm h₂.ne]
    refine ⟨⟨⟨f,inj⟩,?_⟩,rfl⟩
    intro i
    change Fin 3 at i
    change Edge G false (f i) (f (i+1))
    have e0 : Edge G false v a := ⟨h₀,iff_of_true ⟨b,h₂.symm,h₁.symm⟩ rfl⟩
    have e1 : Edge G false a b := ⟨h₁,iff_of_true ⟨v,h₀.symm,h₂.symm⟩ rfl⟩
    have e2 : Edge G false b v := ⟨h₂,iff_of_true ⟨a,h₁.symm,h₀.symm⟩ rfl⟩
    fin_cases i <;> first | exact e0 | exact e1 | exact e2
  · obtain ⟨f,hf,e⟩ := hp
    exact ⟨⟨f,fun i => ⟨(e i).1, iff_of_false (e i).2 (by decide)⟩⟩,hf⟩

-- The two edges of either colour exhaust the available neighbours of that colour.
private theorem confined {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 4) (tiles : ∀ v b, ∃ t : RingTile G b, t.f 0 = v)
    {b : Bool} (t : RingTile G b) (i : Fin (Side b)) {y : V} (hy : Edge G b (t.f i) y) :
    y = t.f (i+1) ∨ y = t.f (i-1) := by
  classical
  obtain ⟨s,hs⟩ := tiles (t.f i) (!b)
  have prev (c) (q : RingTile G c) (k : Fin (Side c)) : Edge G c (q.f k) (q.f (k-1)) := by
    simpa using edgeSym (q.adj (k-1))
  have neq (c) (q : RingTile G c) (k : Fin (Side c)) : q.f (k+1) ≠ q.f (k-1) := by
    apply q.f.injective.ne
    revert k
    cases c <;> decide
  have e1 := t.adj i
  have e2 := prev b t i
  have e3 := s.adj 0
  have e4 := prev (!b) s 0
  rw [hs] at e3 e4
  have cross {x z : V} (h : Edge G b (t.f i) x) (h' : Edge G (!b) (t.f i) z) : x ≠ z := by
    rintro rfl
    have := h.2
    have := h'.2
    cases b <;> simp_all
  let A : Finset V := {t.f (i+1),t.f (i-1),s.f (0+1),s.f (0-1)}
  have card : A.card = 4 := by
    have count {a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
        (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : ({a,b,c,d} : Finset V).card = 4 := by
      simp [Finset.card_insert_of_notMem, *]
    exact count (neq b t i) (cross e1 e3) (cross e1 e4) (cross e2 e3) (cross e2 e4) (neq (!b) s 0)
  have sub : A ⊆ G.neighborFinset (t.f i) := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [(G.mem_neighborFinset ..).mpr e1.1, (G.mem_neighborFinset ..).mpr e2.1,
      (G.mem_neighborFinset ..).mpr e3.1, (G.mem_neighborFinset ..).mpr e4.1]
  have eq := Finset.eq_of_subset_of_card_le sub (by simp [card, deg])
  have mem : y ∈ A := eq.symm ▸ ((G.mem_neighborFinset ..).mpr hy.1)
  simp only [A, Finset.mem_insert, Finset.mem_singleton, cross hy e3, cross hy e4, or_false] at mem
  exact mem

open Fin.NatCast

private theorem sameRing {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 4) (tiles : ∀ v b, ∃ t : RingTile G b, t.f 0 = v)
    {b} (t s : RingTile G b) {x} (ht : x ∈ Set.range t.f) (hs : x ∈ Set.range s.f) :
    Set.range t.f = Set.range s.f := by
  have sub (q r : RingTile G b) (hq : x ∈ Set.range q.f) (hr : x ∈ Set.range r.f) :
      Set.range q.f ⊆ Set.range r.f := by
    obtain ⟨j,rfl⟩ := hq
    have step {k} (hk : q.f k ∈ Set.range r.f) : q.f (k+1) ∈ Set.range r.f := by
      obtain ⟨l,hl⟩ := hk
      have e := q.adj k
      rw [← hl] at e
      rcases confined deg tiles r l e with h | h <;> exact ⟨_,h.symm⟩
    have alln (n : ℕ) : q.f (j + (n : Fin (Side b))) ∈ Set.range r.f := by
      induction n with
      | zero => simpa using hr
      | succ n ih => simpa [Nat.cast_succ,add_assoc] using step ih
    rintro _ ⟨k,rfl⟩
    simpa using alln (k-j).val
  exact Set.Subset.antisymm (sub t s ht hs) (sub s t hs ht)

private theorem triAdj {V : Type} {G : SimpleGraph V} (t : RingTile G false) {x y}
    (hx : x ∈ Set.range t.f) (hy : y ∈ Set.range t.f) (hne : x ≠ y) : Edge G false x y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have h : i ≠ j := fun h => hne (congrArg t.f h)
  have cases3 : ∀ i j : Fin (Side false), i ≠ j → j = i+1 ∨ i = j+1 := by decide
  rcases cases3 i j h with rfl | rfl
  · exact t.adj _
  · exact edgeSym (t.adj _)

private theorem cleanRing {V : Type} {G : SimpleGraph V} (p : RingTile G true) {x y}
    (hx : x ∈ Set.range p.f) (hy : y ∈ Set.range p.f) : ¬ Edge G false x y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  intro e
  have hn := e.1.ne
  have h : i ≠ j := fun h => hn (congrArg p.f h)
  have cases5 : ∀ i j : Fin (Side true), i ≠ j →
      j = i+1 ∨ i = j+1 ∨ j = i+1+1 ∨ i = j+1+1 := by decide
  have not1 (k) (hk : Edge G false (p.f k) (p.f (k+1))) : False :=
    Bool.noConfusion (((p.adj k).2.mp (hk.2.mpr rfl)))
  have not2 (k) (hk : G.Adj (p.f k) (p.f (k+1+1))) : False :=
    Bool.noConfusion (((p.adj k).2.mp ⟨_,hk,(p.adj (k+1)).1.symm⟩))
  rcases cases5 i j h with rfl | rfl | rfl | rfl
  · exact not1 _ e
  · exact not1 _ (edgeSym e)
  · exact not2 _ e.1
  · exact not2 _ e.1.symm

private theorem oneMeet {V : Type} {G : SimpleGraph V} {b}
    (t : RingTile G b) (s : RingTile G (!b)) {x y}
    (h : x ∈ Set.range t.f) (k : x ∈ Set.range s.f)
    (h' : y ∈ Set.range t.f) (k' : y ∈ Set.range s.f) : x = y := by
  by_contra ne
  cases b
  · exact cleanRing s k k' (triAdj t h h' ne)
  · exact cleanRing t h h' (triAdj s k k' ne)

private def tileGraph (V : Type) : SimpleGraph (Bool × Set V) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ x, x ∈ a.2 ∧ x ∈ b.2
  symm := ⟨fun _ _ ⟨hne,x,h,k⟩ => ⟨hne.symm,x,k,h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def parity (n : ℕ) : Bool := decide (n % 2 = 1)

private theorem paritySucc (n : ℕ) : parity (n+1) = !(parity n) := by
  unfold parity
  by_cases h : n % 2 = 1
  · simp [h, show (n+1)%2 ≠ 1 by omega]
  · simp [h, show (n+1)%2 = 1 by omega]

private theorem buildWalk {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (tiles : ∀ v b, ∃ t : RingTile G b, t.f 0 = v) :
    ∃ (q : ∀ n : ℕ, RingTile G (parity n)) (p : ℕ → V),
      (∀ n, (q n).f 0 = p n) ∧ (∀ n, (q n).f 1 = p (n+1)) := by
  classical
  choose f hf using tiles
  let p : ℕ → V := fun n => Nat.rec v (fun k x => (f x (parity k)).f 1) n
  exact ⟨fun n => f (p n) (parity n),p,fun _ => hf ..,fun _ => rfl⟩

private def Arc {V : Type} (R : V → V → Prop) (S : Set V) (x y : V) (n : ℕ) : Prop :=
  ∃ l : List V, l.length = n ∧ l.head? = some x ∧ l.Nodup ∧ y ∉ l ∧
    (l ++ [y]).IsChain R ∧ ∀ z ∈ l, z ∈ S

private def gap {b} (i j : Fin (Side b)) : ℕ := if j = i+1 ∨ i = j+1 then 1 else 2

private def arcLen {b} (i j : Fin (Side b)) (long : Bool) : ℕ :=
  if long then Side b - gap i j else gap i j

private def arcList {b} (i j : Fin (Side b)) (long forward : Bool) : List (Fin (Side b)) :=
  (List.range (arcLen i j long)).map
    (fun (k : ℕ) => if forward then i + (k : Fin (Side b)) else i - (k : Fin (Side b)))

-- There are just two arcs for each ordered pair of distinct tile vertices.
set_option maxRecDepth 2048 in
private theorem templates : ∀ b (i j : Fin (Side b)), i ≠ j → ∀ long : Bool,
    ∃ forward : Bool, let l := arcList i j long forward
    l.length = arcLen i j long ∧ l.head? = some i ∧ l.Nodup ∧ j ∉ l ∧
    (l ++ [j]).IsChain (fun a b => b = a+1 ∨ a = b+1) := by decide

private theorem arcOf {V : Type} {G : SimpleGraph V} {b} (t : RingTile G b)
    (i j : Fin (Side b)) (hne : i ≠ j) (long : Bool) :
    Arc G.Adj (Set.range t.f) (t.f i) (t.f j) (arcLen i j long) := by
  obtain ⟨forward,hl,hh,hn,he,hc⟩ := templates b i j hne long
  let l := arcList i j long forward
  refine ⟨l.map t.f,by simpa [l] using hl,by simp [l,List.head?_map,hh],
    hn.map t.f.injective,?_,?_,?_⟩
  · simpa [l] using he
  · rw [← List.map_singleton (f := t.f) (a := j), ← List.map_append, List.isChain_map]
    apply hc.imp
    intro a b h
    rcases h with rfl | rfl
    · exact (t.adj _).1
    · exact (t.adj _).1.symm
  · intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨_,rfl⟩

-- The next two lemmas are from reductions/Erdos64.erdos_64.R1.H2.R2.H2.R3.lean (Apache-2.0).
private theorem fin_sub_one {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = N)) := by
  rcases le_or_gt b a with h | h
  · have e := Fin.coe_sub_iff_le.2 h
    have h2 : b.val ≤ a.val := h
    omega
  · have e := Fin.coe_sub_iff_lt.2 h
    have h2 : a.val < b.val := h
    have := b.isLt
    omega

private theorem copyOf {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n) (f : Fin n → V)
    (finj : Function.Injective f)
    (fadj : ∀ a b : Fin n, (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n)) →
      G.Adj (f b) (f a)) : cycleGraph n ⊑ G :=
  ⟨⟨⟨f, by
    intro a b hab
    rw [cycleGraph_adj'] at hab
    rcases hab with h | h
    · rw [fin_sub_one hn] at h
      exact (fadj a b h).symm
    · rw [fin_sub_one hn] at h
      exact fadj b a h⟩, finj⟩⟩

private theorem listCycle {V : Type} {G : SimpleGraph V} {x : V} {l : List V}
    (size : 2 ≤ l.length) (hn : l.Nodup) (hh : l.head? = some x)
    (hc : (l ++ [x]).IsChain G.Adj) : cycleGraph l.length ⊑ G := by
  apply copyOf size l.get (List.nodup_iff_injective_get.mp hn)
  intro a b h
  have hb := b.isLt
  have ha := a.isLt
  have edge := (List.isChain_iff_getElem.mp hc) b.val (by simp)
  rw [List.getElem_append_left hb] at edge
  change G.Adj l[b.val] l[a.val]
  rcases h with h | ⟨h,k⟩
  · simpa [h, List.getElem_append_left ha] using edge
  · simp [k,List.getElem_append_right] at edge
    have ex : l[a.val] = x := by
      cases l with
      | nil => simp at size
      | cons y l => simpa [h] using hh
    simpa [ex] using edge

private theorem assembleArcs {V : Type} {G : SimpleGraph V} {D : ℕ}
    (x : ℕ → V) (closed : x D = x 0) (len : ℕ → ℕ) (S : ℕ → Set V)
    (arcs : ∀ a < D, Arc G.Adj (S a) (x a) (x (a+1)) (len a))
    (sep : ∀ a b, a < b → b < D → ∀ z, z ∈ S a → z ∈ S b →
      z = x (a+1) ∨ z = x (b+1))
    (size : 2 ≤ ∑ j ∈ Finset.range D, len j) :
    cycleGraph (∑ j ∈ Finset.range D, len j) ⊑ G := by
  classical
  have build (n) (h : n ≤ D) : ∃ l : List V,
      l.length = ∑ j ∈ Finset.range n, len j ∧ l.Nodup ∧
      (l ++ [x n]).head? = some (x 0) ∧ (l ++ [x n]).IsChain G.Adj ∧
      ∀ z ∈ l, ∃ a < n, z ∈ S a ∧ z ≠ x (a+1) := by
    induction n with
    | zero => exact ⟨[],by simp⟩
    | succ n ih =>
      obtain ⟨l,hl,hn,hh,hc,hm⟩ := ih (by omega)
      obtain ⟨s,hs,shead,sn,se,sc,sm⟩ := arcs n (by omega)
      have head : (s ++ [x (n+1)]).head? = some (x n) := by
        cases s <;> simp_all
      have dis : l.Disjoint s := by
        intro z hz hz'
        obtain ⟨a,ha,mem,ne⟩ := hm z hz
        rcases sep a n ha (by omega) z mem (sm z hz') with e | e
        · exact ne e
        · exact se (e ▸ hz')
      refine ⟨l ++ s,by simp [hl,hs,Finset.sum_range_succ],hn.append sn dis,?_,?_,?_⟩
      · rw [List.append_assoc]
        cases l <;> simp_all
      · rw [List.append_assoc]
        apply hc.left_of_append.append sc
        simpa [head] using (List.isChain_append.mp hc).2.2
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨a,ha,h1,h2⟩ := hm z hz
          exact ⟨a,by omega,h1,h2⟩
        · exact ⟨n,by omega,sm z hz,fun e => se (e ▸ hz)⟩
  obtain ⟨l,hl,hn,hh,hc,_⟩ := build D le_rfl
  rw [closed] at hc hh
  rw [← hl] at size ⊢
  apply listCycle size hn _ hc
  cases l with
  | nil => simp at size
  | cons => exact hh

private theorem parityCount (i r : ℕ) (b : Bool) :
    ((Finset.range (2*r)).filter (fun a => parity (i+a) = b)).card = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1)=2*r+1+1 by omega]
    simp only [Finset.range_add_one,Finset.filter_insert]
    have hp := paritySucc (i+2*r)
    rw [Nat.add_assoc] at hp
    cases h : parity (i+2*r) <;> cases b <;>
      simp [h,show parity (i+(2*r+1)) = !(parity (i+2*r)) from hp,
        Finset.card_insert_of_notMem, ih]

-- A long triangle arc adds one, and a long adjacent pentagon arc adds three.
-- Only the pentagon at the closing edge can have gap two.
private theorem chooseLengths (i d : ℕ) (hd : 2 ≤ d) (odd : d % 2 = 1)
    (g : ℕ → ℕ) (hg : ∀ j ≤ d, g j = 1 ∨
      (g j = 2 ∧ parity (i+j) = true ∧ (j = 0 ∨ j = d)))
    (m : ℕ) (lo : d+2 ≤ m) (hi : m ≤ 2*(d+1)) :
    ∃ pick : ℕ → Bool, (∑ j ∈ Finset.range (d+1),
      if pick j then Side (parity (i+j)) - g j else g j) = m := by
  classical
  let r := (d+1)/2
  have dr : d+1 = 2*r := by dsimp [r]; omega
  have hr : 2 ≤ r := by omega
  let U := Finset.range (d+1)
  let T := U.filter (fun j => parity (i+j) = false)
  let P := U.filter (fun j => parity (i+j) = true)
  let E := P.filter (fun j => g j = 2)
  let A := P \ E
  have ct : T.card = r := by simpa only [T,U,dr] using parityCount i r false
  have cp : P.card = r := by simpa only [P,U,dr] using parityCount i r true
  have ce : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [E,P,U,Finset.mem_filter,Finset.mem_range] at ha hb
    rcases hg a (by omega) with h | ⟨_,_,ha'⟩
    · omega
    rcases hg b (by omega) with h | ⟨_,_,hb'⟩
    · omega
    have hpar : parity i ≠ parity (i+d) := by
      unfold parity
      by_cases h : i%2 = 1
      · simp [h,show (i+d)%2 ≠ 1 by omega]
      · simp [h,show (i+d)%2 = 1 by omega]
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
  have ca : A.card = r-E.card := by
    have he : E ⊆ P := Finset.filter_subset ..
    rw [show A = P \ E by rfl,Finset.card_sdiff_of_subset he,cp]
  let extra := m - (2*r + E.card)
  let q := min (extra/3) (r-1)
  let t := extra-3*q
  have spec : q ≤ A.card ∧ t ≤ T.card ∧ 2*r + E.card + t + 3*q = m := by
    dsimp [q,t,extra]
    rw [ct,ca]
    omega
  obtain ⟨Q,hQ,cQ⟩ := Finset.exists_subset_card_eq spec.1
  obtain ⟨W,hW,cW⟩ := Finset.exists_subset_card_eq spec.2.1
  refine ⟨fun j => decide (j ∈ W ∨ j ∈ Q),?_⟩
  have val (j) (hj : j ∈ U) :
      (if decide (j ∈ W ∨ j ∈ Q) then Side (parity (i+j)) - g j else g j) =
        1 + (if j ∈ E then 1 else 0) + (if j ∈ W then 1 else 0) +
          (if j ∈ Q then 3 else 0) := by
    have w : j ∈ W → parity (i+j) = false := fun h => (Finset.mem_filter.mp (hW h)).2
    have q' (h : j ∈ Q) := Finset.mem_sdiff.mp (hQ h)
    have qe (h : j ∈ Q) : parity (i+j) = true := (Finset.mem_filter.mp (q' h).1).2
    have he : j ∈ E ↔ parity (i+j) = true ∧ g j = 2 := by simp [E,P,hj]
    rcases hg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) with h | ⟨h,h',_⟩ <;>
      cases hp : parity (i+j) <;> by_cases hw : j ∈ W <;> by_cases hq : j ∈ Q <;>
      simp_all [Side]
  change (∑ j ∈ U, _) = m
  rw [Finset.sum_congr rfl val]
  have eu : E ⊆ U := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have wu : W ⊆ U := hW.trans (Finset.filter_subset ..)
  have qu : Q ⊆ U := hQ.trans (Finset.sdiff_subset.trans (Finset.filter_subset ..))
  have cu : U.card = 2*r := by simp [U,dr]
  simp [Finset.sum_add_distrib,Finset.sum_ite_mem, Finset.inter_eq_right.mpr eu,
    Finset.inter_eq_right.mpr wu,Finset.inter_eq_right.mpr qu, cu,cQ,cW]
  omega

private theorem separated {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 4) (tiles : ∀ v b, ∃ t : RingTile G b, t.f 0 = v)
    {b c : Bool} (t : RingTile G b) (s : RingTile G c)
    (hne : (b,Set.range t.f) ≠ (c,Set.range s.f)) {z : V}
    (hz : z ∈ Set.range t.f) (hz' : z ∈ Set.range s.f) : b ≠ c := by
  rintro rfl
  exact hne (Prod.ext rfl (sameRing deg tiles t s hz hz'))

private theorem commonUnique {V : Type} {G : SimpleGraph V} {b c : Bool}
    (t : RingTile G b) (s : RingTile G c) (hne : b ≠ c) {x y}
    (h : x ∈ Set.range t.f) (k : x ∈ Set.range s.f)
    (h' : y ∈ Set.range t.f) (k' : y ∈ Set.range s.f) : x = y := by
  cases b <;> cases c <;> first | exact (hne rfl).elim | exact oneMeet t s h k h' k'

private theorem windowLengths {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 4) (tiles : ∀ v b, ∃ t : RingTile G b, t.f 0 = v)
    (q : ∀ n : ℕ, RingTile G (parity n)) (p : ℕ → V)
    (starts : ∀ n, (q n).f 0 = p n) (ends : ∀ n, (q n).f 1 = p (n+1))
    (i d : ℕ) (hd : 2 ≤ d)
    (close : (tileGraph V).Adj (parity i,Set.range (q i).f)
      (parity (i+d),Set.range (q (i+d)).f))
    (inj : ∀ a b, a < b → b ≤ d → (parity (i+a),Set.range (q (i+a)).f) ≠
      (parity (i+b),Set.range (q (i+b)).f))
    (noChord : ∀ a b, a+1 < b → b ≤ d → (tileGraph V).Adj
      (parity (i+a),Set.range (q (i+a)).f) (parity (i+b),Set.range (q (i+b)).f) →
      a = 0 ∧ b = d) (m : ℕ) (lo : d+2 ≤ m) (hi : m ≤ 2*(d+1)) : cycleGraph m ⊑ G := by
  classical
  obtain ⟨opp,z,z0,zd⟩ := close
  have odd : d % 2 = 1 := by
    by_contra h
    apply opp
    change parity i = parity (i+d)
    unfold parity
    rw [show (i+d)%2 = i%2 by omega]
  -- The first and last tiles meet at z. All other joins follow the given walk.
  let S := fun a => Set.range (q (i+a)).f
  let x := fun a => if a = 0 ∨ a = d+1 then z else p (i+a)
  have x0 : x 0 = z := by simp [x]
  have xd : x (d+1) = z := by simp [x]
  have mid (a : ℕ) (pos : 0 < a) (ha : a ≤ d) : x a = p (i+a) := by
    simp [x,show a ≠ 0 by omega,show a ≠ d+1 by omega]
  have enter (a) (ha : a ≤ d) : x a ∈ S a := by
    by_cases e : a = 0
    · subst a
      simpa [x0,S] using z0
    · rw [mid a (by omega) ha]
      exact ⟨0,starts _⟩
  have leave (a) (ha : a ≤ d) : x (a+1) ∈ S a := by
    by_cases e : a = d
    · subst a
      simpa [xd,S] using zd
    · rw [mid (a+1) (by omega) (by omega)]
      exact ⟨1,by simpa [Nat.add_assoc] using ends (i+a)⟩
  have diff {a b} (hab : a < b) (hb : b ≤ d) {v} (ha' : v ∈ S a) (hb' : v ∈ S b) :
      parity (i+a) ≠ parity (i+b) :=
    separated deg tiles _ _ (inj _ _ hab hb) ha' hb'
  have unique {a b} (hab : a < b) (hb : b ≤ d) {v w}
      (va : v ∈ S a) (vb : v ∈ S b) (wa : w ∈ S a) (wb : w ∈ S b) : v = w :=
    commonUnique _ _ (diff hab hb va vb) va vb wa wb
  have dist (j) (hj : j ≤ d) : x j ≠ x (j+1) := by
    intro he
    by_cases h0 : j = 0
    · subst j
      have ha := enter 1 (by omega)
      have he' : x 1 ∈ S d := by rw [← he,x0]; exact zd
      apply diff (show 1 < d by omega) le_rfl ha he'
      unfold parity
      rw [show (i+1)%2=(i+d)%2 by omega]
    by_cases hlast : j = d
    · subst j
      have ha : x d ∈ S 0 := by rw [he,xd]; simpa [S] using z0
      have hb : x d ∈ S (d-1) := by simpa [show d-1+1=d by omega] using leave (d-1) (by omega)
      apply diff (show 0 < d-1 by omega) (by omega) ha hb
      unfold parity
      rw [show (i+0)%2=(i+(d-1))%2 by omega]
    have e0 := starts (i+j)
    have e1 := ends (i+j)
    rw [mid j (by omega) hj,mid (j+1) (by omega) (by omega),← Nat.add_assoc] at he
    have eq := (q (i+j)).f.injective (e0.trans (he.trans e1.symm))
    have no : ∀ b, (0 : Fin (Side b)) ≠ 1 := by decide
    exact no _ eq
  have sep {a b} (hab : a < b) (hb : b ≤ d) {v} (ha' : v ∈ S a) (hb' : v ∈ S b) :
      v = x (a+1) ∨ v = x (b+1) := by
    by_cases e : b = a+1
    · subst b
      exact Or.inl (unique hab hb ha' hb' (leave a (by omega)) (enter _ hb))
    · obtain ⟨rfl,rfl⟩ := noChord a b (by omega) hb ⟨diff hab hb ha' hb',v,ha',hb'⟩
      exact Or.inr (unique hab hb ha' hb' (by rw [xd]; simpa [S] using z0) (leave _ hb))
  have coords (j : ℕ) : ∃ a b : Fin (Side (parity (i+j))), j ≤ d →
      (q (i+j)).f a = x j ∧ (q (i+j)).f b = x (j+1) ∧ a ≠ b ∧
        (0 < j → j < d → gap a b = 1) := by
    by_cases hj : j ≤ d
    · obtain ⟨a,ha⟩ := enter j hj
      obtain ⟨b,hb⟩ := leave j hj
      refine ⟨a,b,fun _ => ⟨ha,hb,fun e => dist _ hj (ha.symm.trans ((congrArg _ e).trans hb)),?_⟩⟩
      intro h0 hlast
      have ea : a = 0 := (q (i+j)).f.injective (ha.trans (by rw [mid _ h0 hj,starts]))
      have eb : b = 1 := (q (i+j)).f.injective (hb.trans (by
        rw [mid _ (by omega) (by omega),ends,Nat.add_assoc]))
      simp [gap,ea,eb]
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose a b h using coords
  let g := fun j => gap (a j) (b j)
  have hg (j) (hj : j ≤ d) : g j = 1 ∨
      (g j = 2 ∧ parity (i+j) = true ∧ (j = 0 ∨ j = d)) := by
    obtain ⟨_,_,hne,hmid⟩ := h j hj
    by_cases h1 : g j = 1
    · exact Or.inl h1
    · have h2 : g j = 2 := by
        change (if _ then 1 else 2) = 2
        split <;> rename_i he
        · exact (h1 (if_pos he)).elim
        · rfl
      have tri (c : Bool) (u v : Fin (Side c)) (ne : u ≠ v) (h : gap u v = 2) : c = true := by
        revert ne h
        cases c
        · revert u v
          decide
        · simp
      exact Or.inr ⟨h2,tri _ _ _ hne h2,by by_contra! hn; exact h1 (hmid (by omega) (by omega))⟩
  obtain ⟨pick,sum⟩ := chooseLengths i d hd odd g hg m lo hi
  let len := fun j => arcLen (a j) (b j) (pick j)
  have total : (∑ j ∈ Finset.range (d+1), len j) = m := sum
  rw [← total]
  apply assembleArcs x (xd.trans x0.symm) len S _ _ (by omega)
  · intro j hj
    obtain ⟨h1,h2,ne,_⟩ := h j (by omega)
    simpa only [← h1,← h2] using arcOf (q (i+j)) (a j) (b j) ne (pick j)
  · intro a b hab hb v h1 h2
    exact sep hab (by omega) h1 h2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5.H1 := by
  intro V G _ _ ne deg _ ports
  classical
  have tiles (v : V) := makeTiles (ports v).1 (ports v).2
  obtain ⟨q,p,starts,ends⟩ := buildWalk (Classical.choice ne) tiles
  let w := fun n => (parity n, Set.range (q n).f)
  let T := tileGraph V
  let : Fintype (Bool × Set V) := Fintype.ofFinite _
  let e := Fintype.equivFin (Bool × Set V)
  let B := T.comap e.symm
  have next (n) : T.Adj (w n) (w (n+1)) := by
    refine ⟨?_,p (n+1),⟨1,ends n⟩,⟨0,starts (n+1)⟩⟩
    change parity n ≠ parity (n+1)
    rw [paritySucc]
    cases parity n <;> decide
  have nb (n) : w n ≠ w (n+2) := by
    intro eq
    have same := congrArg Prod.snd eq
    change Set.range (q n).f = Set.range (q (n+2)).f at same
    have meet : p (n+2) ∈ Set.range (q n).f := same.symm ▸ ⟨0,starts _⟩
    have e' := commonUnique (q n) (q (n+1)) (next n).1
      (show p (n+1) ∈ Set.range (q n).f from ⟨1,ends _⟩) ⟨0,starts _⟩ meet ⟨1,ends _⟩
    have e0 := starts (n+1)
    have e1 := ends (n+1)
    have no : ∀ b, (0 : Fin (Side b)) ≠ 1 := by decide
    exact no _ ((q (n+1)).f.injective (e0.trans (e'.trans e1.symm)))
  have adj (a b) : B.Adj (e (w a)) (e (w b)) ↔ T.Adj (w a) (w b) := by
    simp [B,SimpleGraph.comap_adj]
  refine ⟨_,B,fun n => e (w n),fun n => (adj ..).mpr (next n),
    fun n eq => nb n (e.injective eq),?_⟩
  intro i d hd close inj noChord m lo hi
  apply windowLengths deg tiles q p starts ends i d hd ((adj ..).mp close) _ _ m lo hi
  · intro a b hab hb eq
    exact inj a b hab hb (congrArg e eq)
  · intro a b hab hb edge
    exact noChord a b hab hb ((adj ..).mpr edge)
