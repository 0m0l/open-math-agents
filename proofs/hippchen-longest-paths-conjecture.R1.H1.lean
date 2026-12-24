import OMAReductions.R_hippchen_longest_paths_conjecture_R1

-- Step hippchen-longest-paths-conjecture.R1.H1: hypothesis H1 of reduction hippchen-longest-paths-conjecture.R1
-- Credit: @LocalSymmetry
-- Standalone Lean 4 proof of Hippchen's conjecture for 2 ≤ k ≤ 6 via universal-vertex reduction
-- to longest cycles in (k+1)-connected graphs (Gutiérrez-Valqui 2024 / Grötschel 1984 / Stewart-Thompson 1995),
-- recursive shortest-bridge expansion, and exact integer Farkas certificates over simple cycles.

namespace NeonHippchenH1

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

/-! ## Section 1: Abstract Multigraph States, Farkas Checker, Expansion, and Isomorphisms -/

structure GState where
  nv : Nat
  edges : List (Nat × Nat × Nat)
  rverts : List Nat
  redges : List Nat
  untouched : List Nat
  deriving DecidableEq

def decodeEdges (len : Nat) (acc : Nat) : List Nat :=
  match len with
  | 0 => []
  | k + 1 => (acc % 32) :: decodeEdges k (acc / 32)

def decodeCycle (code : Nat) : Nat × List Nat × Nat :=
  let start := code % 2
  let w := (code / 2) % 16
  let len := (code / 32) % 16
  (start, decodeEdges len (code / 512), w)

def checkWalk (nv : Nat) (edges : List (Nat × Nat × Nat)) (start : Nat) :
    Nat → List Nat → List Nat → Bool
  | cur, [], _ => cur == start
  | cur, eid :: rest, vis =>
    match edges[eid]? with
    | none => false
    | some (a, b, _) =>
      let nxt := if a == cur then b else if b == cur then a else nv
      if nxt < nv && !(cur ∈ vis) && !(eid ∈ rest) then
        checkWalk nv edges start nxt rest (cur :: vis)
      else false

def isValidCycle (nv : Nat) (edges : List (Nat × Nat × Nat)) (start : Nat) (cyc : List Nat) : Bool :=
  start < nv && 3 ≤ cyc.length && checkWalk nv edges start start cyc []

def countEdge (eid : Nat) (cycs : List (Nat × List Nat × Nat)) : Nat :=
  cycs.foldl (fun acc (_, el, w) => if eid ∈ el then acc + w else acc) 0

def checkFarkas (st : GState) (eqOnes : List Nat) (cD : Nat) (codes : List Nat) : Bool :=
  let cycs := codes.map decodeCycle
  let sumW := cycs.foldl (fun acc (_, _, w) => acc + w) 0
  if cD ≤ sumW && cycs.all (fun (s, el, _) => isValidCycle st.nv st.edges s el) then
    let cC := sumW - cD
    let coeffs : List Int := (List.range st.edges.length).map fun e =>
      let tag := (st.edges.getD e (0, 0, 2)).2.2
      let pos : Int := (if tag == 0 then (cC : Int) else 0) + (if tag == 1 then (cD : Int) else 0)
      pos - (countEdge e cycs : Int)
    let nonPosOk := (List.range st.edges.length).all fun e =>
      (e ∈ eqOnes) || (coeffs.getD e 0 ≤ 0)
    let sumNeg := coeffs.foldl (· + ·) 0 < 0
    nonPosOk && sumNeg
  else false

def step1State (t : Nat) (canon : List Nat) : GState :=
  let K := t + 1
  let dVert (j : Nat) : Nat :=
    if j == 0 then K
    else (List.range t).findIdx (fun idx => canon.getD idx 0 == j) + 1
  let cEdges := (List.range K).map (fun i => (i, (i + 1) % K, 0))
  let dEdges := (List.range K).map (fun j => (dVert j, dVert ((j + 1) % K), 1))
  let edges := cEdges ++ dEdges ++ [(0, K, 2)]
  let rverts := [0, K]
  let untouched := (List.range (t - 1)).map (· + 1) ++ (List.range (t - 1)).map (· + (K + 1))
  let redges := [0, t, K, K + t, 2 * K]
  ⟨K + 1, edges, rverts, redges, untouched⟩

def expandState (st : GState) (isEdge : Bool) (uEid attId : Nat) : GState :=
  let z := st.nv
  let m := st.edges.length
  let (ua, ub, utag) := st.edges.getD uEid (0, 0, 2)
  let e1 := st.edges.set uEid (ua, z, utag)
  let newUntouched := st.untouched.filter (· != uEid)
  if !isEdge then
    ⟨st.nv + 1, e1 ++ [(z, ub, utag), (z, attId, 2)],
      st.rverts ++ [z], st.redges ++ [uEid, m, m + 1], newUntouched⟩
  else
    let y := st.nv + 1
    let (aa, ab, atag) := st.edges.getD attId (0, 0, 2)
    let e2 := e1.set attId (aa, y, atag)
    ⟨st.nv + 2, e2 ++ [(z, ub, utag), (y, ab, atag), (z, y, 2)],
      st.rverts ++ [z, y], st.redges ++ [uEid, m, m + 1, m + 2], newUntouched⟩

def activeExpansions (st : GState) (act : List Nat) : List (Bool × Nat × Nat) :=
  act.flatMap fun u =>
    st.rverts.map (fun v => (false, u, v)) ++
    ((List.range st.edges.length).filter (fun a => !(a ∈ act))).map (fun a => (true, u, a))

def checkLeafBatch (st : GState) (batch : List (Bool × Nat × Nat × Nat × List Nat)) : Bool :=
  batch.all fun (isE, u, a, cD, codes) => checkFarkas (expandState st isE u a) [] cD codes

def checkCover (st : GState) (act : List Nat) (nonLeaves : List (Bool × Nat × Nat))
    (keys : List (Bool × Nat × Nat)) : Bool :=
  (activeExpansions st act).all fun x => x ∈ nonLeaves || x ∈ keys

def checkStep1Batch (t : Nat) (batch : List (List Nat × Nat × List Nat)) : Bool :=
  batch.all fun (canon, cD, codes) => checkFarkas (step1State t canon) [] cD codes

/-- `vmapInv` maps vertices of `st2` to `st1`; `emapInv` maps edges of `st2` to `st1`. -/
def checkIso (st1 st2 : GState) (swapCD : Bool) (vmapInv emapInv : List Nat) : Bool :=
  st1.nv == st2.nv &&
  st1.edges.length == st2.edges.length &&
  vmapInv.length == st2.nv &&
  emapInv.length == st2.edges.length &&
  (List.range st1.nv).all (fun v => v ∈ vmapInv) &&
  (List.range st1.edges.length).all (fun i => i ∈ emapInv) &&
  (List.range st2.edges.length).all (fun j =>
    let (a2, b2, tag2) := st2.edges.getD j (0, 0, 2)
    let i := emapInv.getD j 0
    let (a1, b1, tag1) := st1.edges.getD i (0, 0, 2)
    let va := vmapInv.getD a2 st1.nv
    let vb := vmapInv.getD b2 st1.nv
    let mtag := if swapCD && tag2 < 2 then 1 - tag2 else tag2
    a2 < st2.nv && b2 < st2.nv && a2 != b2 &&
    tag1 == mtag && ((va == a1 && vb == b1) || (va == b1 && vb == a1))) &&
  st2.rverts.all (fun w => w < st2.nv && vmapInv.getD w st1.nv ∈ st1.rverts) &&
  (List.range st2.nv).all (fun w => vmapInv.getD w st1.nv ∉ st1.rverts || w ∈ st2.rverts) &&
  (st2.rverts != []) &&
  st2.untouched.all (fun j => j < st2.edges.length && emapInv.getD j st1.edges.length ∈ st1.untouched) &&
  st2.redges.all (fun j => j < st2.edges.length && emapInv.getD j st1.edges.length ∈ st1.redges) &&
  st2.untouched.all (fun j => j ∉ st2.redges) &&
  (List.range st2.edges.length).all (fun j => j ∈ st2.untouched || j ∈ st2.redges)

/-! ## Section 2: Realization, Cycle Lifting, and Farkas Unsatisfiability -/

structure Realization {V : Type*} (G' : SimpleGraph V) (L : ℕ) (X : Finset V) (st : GState) where
  phi : ℕ → V
  phi_inj : ∀ i < st.nv, ∀ j < st.nv, phi i = phi j → i = j
  edges_wf : ∀ e (he : e < st.edges.length),
    (st.edges[e]).1 < st.nv ∧ (st.edges[e]).2.1 < st.nv ∧ (st.edges[e]).1 ≠ (st.edges[e]).2.1
  epath : (e : ℕ) → (he : e < st.edges.length) →
    G'.Walk (phi (st.edges[e]).1) (phi (st.edges[e]).2.1)
  epath_isPath : ∀ e (he : e < st.edges.length), (epath e he).IsPath
  epath_pos : ∀ e (he : e < st.edges.length), 1 ≤ (epath e he).length
  epath_int : ∀ e (he : e < st.edges.length) z,
    z ∈ (epath e he).support → z ≠ phi (st.edges[e]).1 → z ≠ phi (st.edges[e]).2.1 →
    (∀ i < st.nv, z ≠ phi i) ∧ z ∉ X
  epath_disj : ∀ e₁ (h₁ : e₁ < st.edges.length) e₂ (h₂ : e₂ < st.edges.length), e₁ ≠ e₂ →
    ∀ z, z ∈ (epath e₁ h₁).support → z ≠ phi (st.edges[e₁]).1 → z ≠ phi (st.edges[e₁]).2.1 →
    z ∉ (epath e₂ h₂).support
  sum_C : ∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 0),
    (if h : e < st.edges.length then (epath e h).length else 0) = L
  sum_D : ∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 1),
    (if h : e < st.edges.length then (epath e h).length else 0) = L
  rverts_wf : ∀ v ∈ st.rverts, v < st.nv ∧ phi v ∉ X
  rverts_nonempty : st.rverts ≠ []
  phi_X_or_rv : ∀ i < st.nv, phi i ∈ X ∨ i ∈ st.rverts

private def edgeLen {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V} {st : GState}
    (ρ : Realization G' L X st) (e : ℕ) : ℕ :=
  if h : e < st.edges.length then (ρ.epath e h).length else 0

private def isIntVert {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V} {st : GState}
    (ρ : Realization G' L X st) (e : ℕ) (he : e < st.edges.length) (z : V) : Prop :=
  z ∈ (ρ.epath e he).support ∧ z ≠ ρ.phi (st.edges[e]).1 ∧ z ≠ ρ.phi (st.edges[e]).2.1

private lemma support_tail_append_of_pos {V : Type*} {G' : SimpleGraph V} {u v w : V}
    (p : G'.Walk u v) (q : G'.Walk v w) (hp : 1 ≤ p.length) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  cases p with
  | nil => simp at hp
  | cons h p' =>
    simp [Walk.cons_append, Walk.support_append]

private lemma mem_support_tail_isPath_cases {V : Type*} {G' : SimpleGraph V} {u v : V}
    {p : G'.Walk u v} (hp : p.IsPath) {z : V}
    (hz : z ∈ p.support.tail) :
    z ∈ p.support ∧ z ≠ u := by
  have hnodup := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hnodup
  refine ⟨List.mem_of_mem_tail hz, fun hzu => hnodup.1 (hzu ▸ hz)⟩

private lemma foldl_add_eq {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma foldl_add_int_eq (l : List Int) (init : Int) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

private lemma isPath_copy {V : Type*} {G' : SimpleGraph V} {u v u' v' : V}
    {p : G'.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath := by
  subst hu hv; exact hp

private lemma isPath_copy_iff {V : Type*} {G' : SimpleGraph V} {u v u' v' : V}
    {p : G'.Walk u v} (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath ↔ p.IsPath := by
  subst hu hv; rfl

private lemma checkWalk_cons_true {nv : ℕ} {edges : List (ℕ × ℕ × ℕ)} {start cur eid : ℕ}
    {rest vis : List ℕ} (h : checkWalk nv edges start cur (eid :: rest) vis = true) :
    ∃ a b tag, edges[eid]? = some (a, b, tag) ∧
      (let nxt := if a == cur then b else if b == cur then a else nv
       nxt < nv ∧ cur ∉ vis ∧ eid ∉ rest ∧ checkWalk nv edges start nxt rest (cur :: vis) = true) := by
  unfold checkWalk at h
  cases hget : edges[eid]? with
  | none => rw [hget] at h; cases h
  | some e =>
    rcases e with ⟨a, b, tag⟩
    rw [hget] at h
    dsimp only at h
    refine ⟨a, b, tag, rfl, ?_⟩
    set nxt := if a == cur then b else if b == cur then a else nv
    by_cases hc : (decide (nxt < nv) && !decide (cur ∈ vis) && !decide (eid ∈ rest)) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2, h⟩
    · rw [if_neg hc] at h; cases h

private lemma list_range_map_sum_eq_finset (n : ℕ) (f : ℕ → Int) :
    ((List.range n).map f).sum = ∑ e ∈ Finset.range n, f e := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t
    · have hins : insert a t.toFinset = t.toFinset := Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)
      rw [hins] at h
      have hle := List.toFinset_card_le t
      omega
    · rw [Finset.card_insert_of_notMem (by simpa using ha)] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

private lemma exists_walk_of_checkWalk {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st) (start : ℕ) (hstart : start < st.nv) :
    ∀ (cur : ℕ) (cyc : List ℕ) (vis : List ℕ),
      checkWalk st.nv st.edges start cur cyc vis = true →
      cur < st.nv →
      (vis = [] ∧ cur = start ∨ start ∈ vis) →
      ∃ w : G'.Walk (ρ.phi cur) (ρ.phi start),
        w.length = (cyc.map (edgeLen ρ)).sum ∧
        w.length ≥ cyc.length ∧
        w.support.tail.Nodup ∧
        ∀ z ∈ w.support.tail,
          (∃ e ∈ cyc, ∃ he : e < st.edges.length, isIntVert ρ e he z) ∨
          (∃ v < st.nv, z = ρ.phi v ∧ (v ∉ vis ∨ v = start) ∧
            (cyc ≠ [] → v ≠ cur ∨ cur = start)) := by
  intro cur cyc
  induction cyc generalizing cur with
  | nil =>
    intro vis h _ _
    simp only [checkWalk, beq_iff_eq] at h
    refine ⟨Walk.nil.copy rfl (congrArg ρ.phi h), ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
  | cons eid rest ih =>
    intro vis h hcur hvis
    obtain ⟨a, b, tag, hget, hnxt_lt, _, heid_not, hrest⟩ := checkWalk_cons_true h
    set nxt0 := if a == cur then b else if b == cur then a else st.nv
    have he : eid < st.edges.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hval : st.edges[eid] = (a, b, tag) := by
      rw [List.getElem?_eq_getElem he] at hget
      exact Option.some.inj hget
    have hwf := ρ.edges_wf eid he
    rw [hval] at hwf
    have hstep : ∀ (nxt : ℕ) (w1 : G'.Walk (ρ.phi cur) (ρ.phi nxt))
        (hw1_path : w1.IsPath) (hw1_len : w1.length = (ρ.epath eid he).length)
        (hw1_supp : ∀ z, z ∈ w1.support ↔ z ∈ (ρ.epath eid he).support)
        (hw1_ends : (cur = a ∧ nxt = b) ∨ (cur = b ∧ nxt = a))
        (hnxt : nxt < st.nv)
        (hrest' : checkWalk st.nv st.edges start nxt rest (cur :: vis) = true),
        ∃ w : G'.Walk (ρ.phi cur) (ρ.phi start),
          w.length = ((eid :: rest).map (edgeLen ρ)).sum ∧
          w.length ≥ (eid :: rest).length ∧
          w.support.tail.Nodup ∧
          ∀ z ∈ w.support.tail,
            (∃ e' ∈ eid :: rest, ∃ he' : e' < st.edges.length, isIntVert ρ e' he' z) ∨
            (∃ v < st.nv, z = ρ.phi v ∧ (v ∉ vis ∨ v = start) ∧
              ((eid :: rest) ≠ [] → v ≠ cur ∨ cur = start)) := by
      intro nxt w1 hw1_path hw1_len hw1_supp hw1_ends hnxt hrest'
      have hvis2 : (cur :: vis) = [] ∧ nxt = start ∨ start ∈ cur :: vis := by
        right
        rcases hvis with ⟨rfl, rfl⟩ | hs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hs
      obtain ⟨w2, hw2_len, hw2_ge, hw2_nodup, hw2_mem⟩ := ih nxt (cur :: vis) hrest' hnxt hvis2
      have hw1_pos : 1 ≤ w1.length := by rw [hw1_len]; exact ρ.epath_pos eid he
      have htail_eq : (w1.append w2).support.tail = w1.support.tail ++ w2.support.tail :=
        support_tail_append_of_pos w1 w2 hw1_pos
      have hcur_ne_nxt : cur ≠ nxt := by
        rcases hw1_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwf.2.2
        · exact hwf.2.2.symm
      have hw1_tail_cases : ∀ z ∈ w1.support.tail, isIntVert ρ eid he z ∨ z = ρ.phi nxt := by
        intro z hz
        obtain ⟨hzs, hzne⟩ := mem_support_tail_isPath_cases hw1_path hz
        by_cases hzn : z = ρ.phi nxt
        · exact Or.inr hzn
        · left
          refine ⟨(hw1_supp z).mp hzs, ?_, ?_⟩
          · rw [hval]; rcases hw1_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          · rw [hval]; rcases hw1_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hnxt_not_cur_vis : rest ≠ [] → nxt ∉ cur :: vis := by
        intro hne
        cases rest with
        | nil => exact absurd rfl hne
        | cons e2 r2 =>
          obtain ⟨_, _, _, _, _, hnot, _, _⟩ := checkWalk_cons_true hrest'
          exact hnot
      refine ⟨w1.append w2, ?_, ?_, ?_, ?_⟩
      · simp only [Walk.length_append, hw1_len, hw2_len, List.map_cons, List.sum_cons, edgeLen,
          dif_pos he]
      · simp only [Walk.length_append, List.length_cons]
        omega
      · rw [htail_eq, List.nodup_append']
        refine ⟨hw1_path.support_nodup.tail, hw2_nodup, List.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
        rcases hw1_tail_cases z hz1 with hint1 | rfl
        · rcases hw2_mem z hz2 with ⟨e', he'_mem, he', hint2⟩ | ⟨v, hv, hv_eq, _, _⟩
          · exact ρ.epath_disj eid he e' he' (fun h => heid_not (h ▸ he'_mem))
              z hint1.1 hint1.2.1 hint1.2.2 hint2.1
          · exact (ρ.epath_int eid he z hint1.1 hint1.2.1 hint1.2.2).1 v hv hv_eq
        · have hrest_ne : rest ≠ [] := by
            intro hnil; subst hnil
            have hw2_0 : w2.length = 0 := by simpa using hw2_len
            have htail_nil : w2.support.tail = [] := by
              rw [← List.length_eq_zero_iff]
              simp [Walk.length_support, hw2_0]
            rw [htail_nil] at hz2
            cases hz2
          rcases hw2_mem (ρ.phi nxt) hz2 with ⟨e', _, he', hint2⟩ | ⟨v, hv, hv_eq, _, hv_ne⟩
          · exact (ρ.epath_int e' he' (ρ.phi nxt) hint2.1 hint2.2.1 hint2.2.2).1 nxt hnxt rfl
          · have hvn : v = nxt := ρ.phi_inj v hv nxt hnxt hv_eq.symm
            rcases hv_ne hrest_ne with hne | hns
            · exact hne hvn
            · have hs_in : start ∈ cur :: vis := by
                rcases hvis2 with ⟨habs, _⟩ | hs
                · cases habs
                · exact hs
              exact hnxt_not_cur_vis hrest_ne (hns ▸ hs_in)
      · intro z hz
        rw [htail_eq, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · rcases hw1_tail_cases z hz1 with hint1 | rfl
          · exact Or.inl ⟨eid, List.mem_cons_self, he, hint1⟩
          · right
            refine ⟨nxt, hnxt, rfl, ?_, fun _ => Or.inl hcur_ne_nxt.symm⟩
            by_cases hnil : rest = []
            · subst hnil
              simp only [checkWalk, beq_iff_eq] at hrest'
              exact Or.inr hrest'
            · exact Or.inl fun hm => hnxt_not_cur_vis hnil (List.mem_cons_of_mem _ hm)
        · rcases hw2_mem z hz2 with ⟨e', he'_mem, he', hint2⟩ | ⟨v, hv, hv_eq, hv_vis, _⟩
          · exact Or.inl ⟨e', List.mem_cons_of_mem _ he'_mem, he', hint2⟩
          · right
            refine ⟨v, hv, hv_eq, ?_, ?_⟩
            · rcases hv_vis with hnot | rfl
              · exact Or.inl fun hm => hnot (List.mem_cons_of_mem _ hm)
              · exact Or.inr rfl
            · intro _
              rcases hv_vis with hnot | hvs
              · exact Or.inl fun hm => hnot (hm ▸ List.mem_cons_self)
              · by_cases hcs : cur = start
                · exact Or.inr hcs
                · exact Or.inl fun hvc => hcs (hvc.symm.trans hvs)
    by_cases ha : a = cur
    · have hnxt_eq : nxt0 = b := by simp [nxt0, ha]
      rw [hnxt_eq] at hnxt_lt hrest
      let w1 : G'.Walk (ρ.phi cur) (ρ.phi b) :=
        (ρ.epath eid he).copy (by rw [hval, ha]) (by rw [hval])
      exact hstep b w1 (isPath_copy (ρ.epath_isPath eid he) _ _) (Walk.length_copy _ _ _)
        (fun z => by simp [w1]) (Or.inl ⟨ha.symm, rfl⟩) hnxt_lt hrest
    · by_cases hb : b = cur
      · have hne : (a == cur) = false := beq_false_of_ne ha
        have hnxt_eq : nxt0 = a := by simp [nxt0, hne, hb]
        rw [hnxt_eq] at hnxt_lt hrest
        let w1 : G'.Walk (ρ.phi cur) (ρ.phi a) :=
          (ρ.epath eid he).reverse.copy (by rw [hval, hb]) (by rw [hval])
        exact hstep a w1 (isPath_copy (ρ.epath_isPath eid he).reverse _ _)
          (by simp [w1]) (fun z => by simp [w1]) (Or.inr ⟨hb.symm, rfl⟩) hnxt_lt hrest
      · have hne1 : (a == cur) = false := beq_false_of_ne ha
        have hne2 : (b == cur) = false := beq_false_of_ne hb
        have hnxt_eq : nxt0 = st.nv := by simp [nxt0, hne1, hne2]
        rw [hnxt_eq] at hnxt_lt
        exact absurd hnxt_lt (lt_irrefl _)

private lemma lift_cycle_le {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st)
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (start : ℕ) (cyc : List ℕ) (hval : isValidCycle st.nv st.edges start cyc = true) :
    (cyc.map (edgeLen ρ)).sum ≤ L := by
  unfold isValidCycle at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨hstart, hlen3⟩, hwalk⟩ := hval
  obtain ⟨w, hw_len, hw_ge, hw_nodup, _⟩ :=
    exists_walk_of_checkWalk ρ start hstart start cyc [] hwalk hstart (Or.inl ⟨rfl, rfl⟩)
  have hw_len3 : 3 ≤ w.length := le_trans hlen3 hw_ge
  have hw_ne_nil : ¬ w.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have htail_path : w.tail.IsPath := by
    rw [Walk.isPath_def]
    have ht : w.tail.support = w.support.tail := by
      cases w with
      | nil => exact absurd Walk.Nil.nil hw_ne_nil
      | cons _ _ => simp [Walk.tail_cons, Walk.support_cons]
    rw [ht]
    exact hw_nodup
  have hcyc : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail_path, hw_len3⟩
  rw [← hw_len]
  exact hmax _ w hcyc

private lemma checkWalk_nodup_edges (nv : ℕ) (edges : List (ℕ × ℕ × ℕ)) (start : ℕ) :
    ∀ cur cyc vis, checkWalk nv edges start cur cyc vis = true →
      cyc.Nodup ∧ ∀ e ∈ cyc, e < edges.length := by
  intro cur cyc
  induction cyc generalizing cur with
  | nil => intro _ _; simp
  | cons eid rest ih =>
    intro vis h
    obtain ⟨_, _, _, hget, _, _, heid_not, hrest⟩ := checkWalk_cons_true h
    have he : eid < edges.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    obtain ⟨hnod, hlt⟩ := ih _ (cur :: vis) hrest
    refine ⟨List.nodup_cons.mpr ⟨heid_not, hnod⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact he
    · exact hlt x hx'

private lemma sum_edgeLen_eq_finset {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st) (cyc : List ℕ)
    (hnod : cyc.Nodup) (hlt : ∀ e ∈ cyc, e < st.edges.length) :
    ((cyc.map (edgeLen ρ)).sum : Int) =
      ∑ e ∈ Finset.range st.edges.length, if e ∈ cyc then (edgeLen ρ e : Int) else 0 := by
  rw [← Finset.sum_filter]
  have hsub : (Finset.range st.edges.length).filter (· ∈ cyc) = cyc.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hlt e h, h⟩⟩
  rw [hsub, ← Nat.cast_sum]
  congr 1
  clear hsub
  induction cyc with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnod
    have hlt_t : ∀ e ∈ t, e < st.edges.length := fun e he => hlt e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using ha), ih ht hlt_t]

private lemma countEdge_eq_sum (e : ℕ) (cycs : List (ℕ × List ℕ × ℕ)) :
    (countEdge e cycs : Int) =
      ((cycs.map fun (_, el, w) => if e ∈ el then (w : Int) else 0).sum) := by
  unfold countEdge
  have h1 : cycs.foldl (fun acc (_, el, w) => if e ∈ el then acc + w else acc) 0 =
      cycs.foldl (fun acc x => acc + if e ∈ x.2.1 then x.2.2 else 0) 0 := by
    congr 1; funext acc x; rcases x with ⟨_, el, w⟩; dsimp only; split_ifs <;> omega
  rw [h1, foldl_add_eq cycs (fun x => if e ∈ x.2.1 then x.2.2 else 0) 0, zero_add]
  clear h1
  induction cycs with
  | nil => simp
  | cons x t ih =>
    rcases x with ⟨s, el, w⟩
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]
    split_ifs <;> simp

private lemma farkas_unsat {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st)
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (eqOnes : List ℕ) (heq1 : ∀ e ∈ eqOnes, edgeLen ρ e = 1)
    (cD : ℕ) (codes : List ℕ) (hchk : checkFarkas st eqOnes cD codes = true) :
    False := by
  unfold checkFarkas at hchk
  dsimp only at hchk
  set cycs := codes.map decodeCycle
  set sumW := cycs.foldl (fun acc (_, _, w) => acc + w) 0
  split_ifs at hchk with hpre
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hpre hchk
    obtain ⟨hcD_le, hall_cyc⟩ := hpre
    obtain ⟨hnonpos, hsumneg⟩ := hchk
    set cC := sumW - cD
    set coeffFn : ℕ → Int := fun e =>
      let tag := (st.edges.getD e (0, 0, 2)).2.2
      ((if tag == 0 then (cC : Int) else 0) + (if tag == 1 then (cD : Int) else 0)) -
        (countEdge e cycs : Int)
    -- 1. Show ∑_{c ∈ cycs} w * (L - sum_el) ≥ 0
    have hcyc_nonneg : ∀ c ∈ cycs,
        (0 : Int) ≤ (c.2.2 : Int) * ((L : Int) -
          ∑ e ∈ Finset.range st.edges.length, if e ∈ c.2.1 then (edgeLen ρ e : Int) else 0) := by
      intro ⟨s, el, w⟩ hmem
      have hvc := hall_cyc (s, el, w) hmem
      have hle := lift_cycle_le ρ hmax s el hvc
      unfold isValidCycle at hvc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
      obtain ⟨hnod, hlt⟩ := checkWalk_nodup_edges st.nv st.edges s s el [] hvc.2
      rw [← sum_edgeLen_eq_finset ρ el hnod hlt]
      have hdiff : (0 : Int) ≤ (L : Int) - ((el.map (edgeLen ρ)).sum : Int) := by omega
      exact mul_nonneg (Nat.cast_nonneg w) hdiff
    have hsum_cycs_nonneg :
        (0 : Int) ≤ (cycs.map fun c =>
          (c.2.2 : Int) * ((L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              if e ∈ c.2.1 then (edgeLen ρ e : Int) else 0)).sum := by
      have haux : ∀ l : List (ℕ × List ℕ × ℕ),
          (∀ c ∈ l, (0 : Int) ≤ (c.2.2 : Int) * ((L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              if e ∈ c.2.1 then (edgeLen ρ e : Int) else 0)) →
          (0 : Int) ≤ (l.map fun c => (c.2.2 : Int) * ((L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              if e ∈ c.2.1 then (edgeLen ρ e : Int) else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (hl a List.mem_cons_self)
            (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
      exact haux cycs hcyc_nonneg
    -- 2. Rewrite that sum as ∑_{e < m} coeffFn e * edgeLen ρ e
    have hsumW_eq : (sumW : Int) = (cycs.map fun c => (c.2.2 : Int)).sum := by
      have h1 : sumW = (cycs.map fun c => c.2.2).sum := by
        simpa [sumW] using foldl_add_eq cycs (fun c => c.2.2) 0
      rw [h1]
      generalize cycs = l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]
    have hsplit_sum : ∀ l : List (ℕ × List ℕ × ℕ),
        (l.map fun c => (c.2.2 : Int) * ((L : Int) -
          ∑ e ∈ Finset.range st.edges.length,
            if e ∈ c.2.1 then (edgeLen ρ e : Int) else 0)).sum =
        (l.map fun c => (c.2.2 : Int)).sum * (L : Int) -
          ∑ e ∈ Finset.range st.edges.length,
            ((l.map fun c => if e ∈ c.2.1 then (c.2.2 : Int) else 0).sum) * (edgeLen ρ e : Int) := by
      intro l
      induction l with
      | nil => simp
      | cons c t ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [add_mul, mul_sub, Finset.mul_sum]
        have h2 : ∑ e ∈ Finset.range st.edges.length,
            ((if e ∈ c.2.1 then (c.2.2 : Int) else 0) +
              (t.map fun c' => if e ∈ c'.2.1 then (c'.2.2 : Int) else 0).sum) * (edgeLen ρ e : Int) =
            (∑ e ∈ Finset.range st.edges.length,
              (c.2.2 : Int) * (if e ∈ c.2.1 then (edgeLen ρ e : Int) else 0)) +
            ∑ e ∈ Finset.range st.edges.length,
              (t.map fun c' => if e ∈ c'.2.1 then (c'.2.2 : Int) else 0).sum * (edgeLen ρ e : Int) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [add_mul]
          congr 1
          split_ifs <;> ring
        linarith
    rw [hsplit_sum cycs, ← hsumW_eq] at hsum_cycs_nonneg
    have hL_split : (sumW : Int) * (L : Int) =
        ∑ e ∈ Finset.range st.edges.length,
          ((if (st.edges.getD e (0,0,2)).2.2 == 0 then (cC : Int) else 0) +
           (if (st.edges.getD e (0,0,2)).2.2 == 1 then (cD : Int) else 0)) * (edgeLen ρ e : Int) := by
      have hC_int : (cC : Int) * (L : Int) = ∑ e ∈ Finset.range st.edges.length,
          (if (st.edges.getD e (0,0,2)).2.2 == 0 then (cC : Int) else 0) * (edgeLen ρ e : Int) := by
        have hL_C : (L : Int) =
            ((∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 0),
              edgeLen ρ e : ℕ) : Int) := by
          exact_mod_cast ρ.sum_C.symm
        rw [hL_C, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      have hD_int : (cD : Int) * (L : Int) = ∑ e ∈ Finset.range st.edges.length,
          (if (st.edges.getD e (0,0,2)).2.2 == 1 then (cD : Int) else 0) * (edgeLen ρ e : Int) := by
        have hL_D : (L : Int) =
            ((∑ e ∈ (Finset.range st.edges.length).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == 1),
              edgeLen ρ e : ℕ) : Int) := by
          exact_mod_cast ρ.sum_D.symm
        rw [hL_D, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      have hcd : (sumW : Int) = (cC : Int) + (cD : Int) := by omega
      rw [hcd, add_mul, hC_int, hD_int, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hge0 : (0 : Int) ≤ ∑ e ∈ Finset.range st.edges.length, coeffFn e * (edgeLen ρ e : Int) := by
      have heq : ∑ e ∈ Finset.range st.edges.length, coeffFn e * (edgeLen ρ e : Int) =
          (sumW : Int) * (L : Int) -
            ∑ e ∈ Finset.range st.edges.length,
              ((cycs.map fun c => if e ∈ c.2.1 then (c.2.2 : Int) else 0).sum) * (edgeLen ρ e : Int) := by
        rw [hL_split, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [coeffFn, countEdge_eq_sum]
        ring
      linarith
    -- 3. Upper-bound each term `coeffFn e * edgeLen ρ e ≤ coeffFn e`
    have hle_sum : ∑ e ∈ Finset.range st.edges.length, coeffFn e * (edgeLen ρ e : Int) ≤
        ∑ e ∈ Finset.range st.edges.length, coeffFn e := by
      refine Finset.sum_le_sum fun e he => ?_
      have he' : e < st.edges.length := Finset.mem_range.mp he
      have hnp := hnonpos e he'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnp
      rcases hnp with hmem1 | hle0
      · rw [heq1 e hmem1]; simp
      · have hcf : (((List.range st.edges.length).map coeffFn).getD e 0) = coeffFn e := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he']
          simp
        rw [hcf] at hle0
        have hpos : (1 : Int) ≤ (edgeLen ρ e : Int) := by
          simp only [edgeLen, dif_pos he']
          exact_mod_cast ρ.epath_pos e he'
        nlinarith
    -- 4. And `∑ e, coeffFn e < 0` from `hsumneg`
    have hlt0 : ∑ e ∈ Finset.range st.edges.length, coeffFn e < 0 := by
      rw [foldl_add_int_eq, zero_add] at hsumneg
      have hlist_eq := list_range_map_sum_eq_finset st.edges.length coeffFn
      linarith
    linarith

private lemma leaf_batch_unsat {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (batch : List (Bool × ℕ × ℕ × ℕ × List ℕ))
    (hbatch : checkLeafBatch st batch = true)
    (isE : Bool) (u a : ℕ)
    (hmem : (isE, u, a) ∈ batch.map (fun y => (y.1, y.2.1, y.2.2.1)))
    (ρ' : Realization G' L X (expandState st isE u a)) :
    False := by
  rw [List.mem_map] at hmem
  obtain ⟨⟨isE', u', a', cD, codes⟩, hy_mem, hy_eq⟩ := hmem
  simp only [Prod.mk.injEq] at hy_eq
  obtain ⟨rfl, rfl, rfl⟩ := hy_eq
  unfold checkLeafBatch at hbatch
  rw [List.all_eq_true] at hbatch
  exact farkas_unsat ρ' hmax [] (by simp) cD codes (hbatch _ hy_mem)

/-! ## Section 3: Shortest-Bridge Expansion Lemma (`expand_step`) -/

private lemma split_path_at_int {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u v z : V}
    (p : G'.Walk u v) (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    (p.takeUntil z hz).IsPath ∧ (p.dropUntil z hz).IsPath ∧
    1 ≤ (p.takeUntil z hz).length ∧ 1 ≤ (p.dropUntil z hz).length ∧
    (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length ∧
    (∀ w, w ∈ (p.takeUntil z hz).support → w ∈ p.support) ∧
    (∀ w, w ∈ (p.dropUntil z hz).support → w ∈ p.support) ∧
    (∀ w, w ∈ p.support → w ∈ (p.takeUntil z hz).support ∨ w ∈ (p.dropUntil z hz).support) ∧
    (∀ w, w ∈ (p.takeUntil z hz).support → w ∈ (p.dropUntil z hz).support → w = z) := by
  let p1 := p.takeUntil z hz
  let p2 := p.dropUntil z hz
  have hspec : p1.append p2 = p := p.take_spec hz
  have hlen : p1.length + p2.length = p.length := by
    rw [← Walk.length_append, hspec]
  have hp1 : p1.IsPath := hp.takeUntil hz
  have hp2 : p2.IsPath := hp.dropUntil hz
  have hpos1 : 1 ≤ p1.length := Walk.not_nil_iff_lt_length.mp (p1.not_nil_of_ne hzu.symm)
  have hpos2 : 1 ≤ p2.length := Walk.not_nil_iff_lt_length.mp (p2.not_nil_of_ne hzv)
  have hdisj : ∀ w, w ∈ p1.support → w ∈ p2.support → w = z := by
    intro w hw1 hw2
    by_contra hwz
    have hnod := hp.support_nodup
    rw [← hspec, Walk.support_append, List.nodup_append'] at hnod
    have hw2_tail : w ∈ p2.support.tail := by
      have hc := p2.cons_tail_support
      rw [← hc, List.mem_cons] at hw2
      exact hw2.resolve_left hwz
    exact List.disjoint_left.mp hnod.2.2 hw1 hw2_tail
  refine ⟨hp1, hp2, hpos1, hpos2, hlen,
    fun w hw => p.support_takeUntil_subset_support hz hw,
    fun w hw => p.support_dropUntil_subset_support hz hw,
    fun w hw => by rw [← hspec, Walk.mem_support_append_iff] at hw; exact hw,
    hdisj⟩

private lemma exists_intVert_of_ge_two {V : Type*} {G' : SimpleGraph V} {u v : V}
    (p : G'.Walk u v) (hp : p.IsPath) (h2 : 2 ≤ p.length) :
    ∃ z ∈ p.support, z ≠ u ∧ z ≠ v := by
  refine ⟨p.getVert 1, p.getVert_mem_support 1, ?_, ?_⟩
  · intro heq
    have h := hp.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
      (show 0 ∈ {i | i ≤ p.length} by simp) (by simpa using heq)
    omega
  · intro heq
    have h := hp.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
      (show p.length ∈ {i | i ≤ p.length} by simp) (by simpa using heq)
    omega

private noncomputable def expandV_realization {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {L : ℕ} {X : Finset V} {st : GState} (ρ : Realization G' L X st)
    (u : ℕ) (hu_lt : u < st.edges.length)
    (z : V) (hz_int : isIntVert ρ u hu_lt z)
    (v : ℕ) (hv_mem : v ∈ st.rverts)
    (R : G'.Walk z (ρ.phi v)) (hR_path : R.IsPath) (hR_pos : 1 ≤ R.length)
    (hR_int_clean : ∀ w ∈ R.support, w ≠ z → w ≠ ρ.phi v →
      (∀ i < st.nv, w ≠ ρ.phi i) ∧ w ∉ X ∧
      (∀ e (he : e < st.edges.length), w ∉ (ρ.epath e he).support)) :
    Realization G' L X (expandState st false u v) := by
  have hu_wf := ρ.edges_wf u hu_lt
  let pU1 := (ρ.epath u hu_lt).takeUntil z hz_int.1
  let pU2 := (ρ.epath u hu_lt).dropUntil z hz_int.1
  obtain ⟨hu1_path, hu2_path, hu1_pos, hu2_pos, hu_sum, hu1_sub, hu2_sub, _, hu_disj⟩ :=
    split_path_at_int (ρ.epath u hu_lt) (ρ.epath_isPath u hu_lt) hz_int.1 hz_int.2.1 hz_int.2.2
  change pU1.length + pU2.length = (ρ.epath u hu_lt).length at hu_sum
  let m := st.edges.length
  have hu_lt_m : u < m := hu_lt
  let ua := (st.edges[u]).1
  let ub := (st.edges[u]).2.1
  let utag := (st.edges[u]).2.2
  have hu_getD : st.edges.getD u (0, 0, 2) = (ua, ub, utag) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, ua, ub, utag]
  have hz_not_phi : ∀ i < st.nv, z ≠ ρ.phi i :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).1
  have hz_not_X : z ∉ X :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).2
  set st' := expandState st false u v
  have hst'_nv : st'.nv = st.nv + 1 := by dsimp only [st', expandState]; rw [hu_getD]; rfl
  have hst'_edges : st'.edges = st.edges.set u (ua, st.nv, utag) ++ [(st.nv, ub, utag), (st.nv, v, 2)] := by
    dsimp only [st', expandState]; rw [hu_getD]; rfl
  have hst'_rv : st'.rverts = st.rverts ++ [st.nv] := by
    dsimp only [st', expandState]; rw [hu_getD]; rfl
  have hst'_len : st'.edges.length = m + 2 := by
    rw [hst'_edges, List.length_append, List.length_set]; simp [m]
  let phi' : ℕ → V := fun i => if i = st.nv then z else ρ.phi i
  have hphi'_old : ∀ i < st.nv, phi' i = ρ.phi i := fun i hi => if_neg (by omega)
  have hphi'_z : phi' st.nv = z := if_pos rfl
  have hv_lt : v < st.nv := (ρ.rverts_wf v hv_mem).1
  have hphi'_inj : ∀ i < st'.nv, ∀ j < st'.nv, phi' i = phi' j → i = j := by
    intro i hi j hj hij
    rw [hst'_nv] at hi hj
    by_cases hi' : i = st.nv <;> by_cases hj' : j = st.nv
    · omega
    · rw [hi', hphi'_z, hphi'_old j (by omega)] at hij
      exact absurd hij (hz_not_phi j (by omega))
    · rw [hj', hphi'_z, hphi'_old i (by omega)] at hij
      exact absurd hij.symm (hz_not_phi i (by omega))
    · rw [hphi'_old i (by omega), hphi'_old j (by omega)] at hij
      exact ρ.phi_inj i (by omega) j (by omega) hij
  have hed_idx : ∀ e (he : e < st'.edges.length),
      (∃ hem : e < m, e ≠ u ∧ st'.edges[e] = st.edges[e]'hem) ∨
      (e = u ∧ st'.edges[e] = (ua, st.nv, utag)) ∨
      (e = m ∧ st'.edges[e] = (st.nv, ub, utag)) ∨
      (e = m + 1 ∧ st'.edges[e] = (st.nv, v, 2)) := by
    intro e he
    have he2 : e < m + 2 := hst'_len ▸ he
    by_cases hem : e < m
    · have hlen_set : e < (st.edges.set u (ua, st.nv, utag)).length := by simp [m] at hem; simp [hem]
      have h1 : st'.edges[e] = (st.edges.set u (ua, st.nv, utag))[e]'hlen_set := by
        have hget : st'.edges[e]? = (st.edges.set u (ua, st.nv, utag))[e]? := by
          rw [hst'_edges, List.getElem?_append_left hlen_set]
        rw [List.getElem?_eq_getElem he, List.getElem?_eq_getElem hlen_set] at hget
        exact Option.some.inj hget
      by_cases heu : e = u
      · right; left; refine ⟨heu, ?_⟩
        rw [h1]; subst heu; simp
      · left; refine ⟨hem, heu, ?_⟩
        rw [h1, List.getElem_set_ne (Ne.symm heu)]
    · by_cases he1 : e = m
      · right; right; left; refine ⟨he1, ?_⟩
        have hget : st'.edges[e]? = some (st.nv, ub, utag) := by
          rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
          have : e - (st.edges.set u (ua, st.nv, utag)).length = 0 := by simp; omega
          rw [this]; rfl
        rw [List.getElem?_eq_getElem he] at hget
        exact Option.some.inj hget
      · have he_last : e = m + 1 := by omega
        right; right; right; refine ⟨he_last, ?_⟩
        have hget : st'.edges[e]? = some (st.nv, v, 2) := by
          rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
          have : e - (st.edges.set u (ua, st.nv, utag)).length = 1 := by simp; omega
          rw [this]; rfl
        rw [List.getElem?_eq_getElem he] at hget
        exact Option.some.inj hget
  have hedges_wf' : ∀ e (he : e < st'.edges.length),
      (st'.edges[e]).1 < st'.nv ∧ (st'.edges[e]).2.1 < st'.nv ∧ (st'.edges[e]).1 ≠ (st'.edges[e]).2.1 := by
    intro e he
    rcases hed_idx e he with ⟨hem, _, hval⟩ | ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨_, hval⟩
    · rw [hval, hst'_nv]; have := ρ.edges_wf e hem; omega
    · rw [hval, hst'_nv]; dsimp; omega
    · rw [hval, hst'_nv]; dsimp; omega
    · rw [hval, hst'_nv]; dsimp; omega
  let ep' : (e : ℕ) → (he : e < st'.edges.length) →
      G'.Walk (phi' (st'.edges[e]).1) (phi' (st'.edges[e]).2.1) := fun e he =>
    if hem : e < m then
      if heu : e = u then
        have hval : st'.edges[e] = (ua, st.nv, utag) := by
          rcases hed_idx e he with ⟨_, hne, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · exact absurd heu hne
          · exact hv
          · omega
          · omega
        pU1.copy (by rw [hval, hphi'_old ua hu_wf.1]) (by rw [hval, hphi'_z])
      else
        have hval : st'.edges[e] = st.edges[e] := by
          rcases hed_idx e he with ⟨_, _, hv⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact hv
          · exact absurd h1 heu
          · omega
          · omega
        have hwf := ρ.edges_wf e hem
        (ρ.epath e hem).copy (by rw [hval, hphi'_old _ hwf.1]) (by rw [hval, hphi'_old _ hwf.2.1])
    else if he1 : e = m then
      have hval : st'.edges[e] = (st.nv, ub, utag) := by
        rcases hed_idx e he with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, hv⟩ | ⟨h2, _⟩
        · exact absurd h1 hem
        · exact absurd (h1 ▸ hu_lt) hem
        · exact hv
        · omega
      pU2.copy (by rw [hval, hphi'_z]) (by rw [hval, hphi'_old ub hu_wf.2.1])
    else
      have hval : st'.edges[e] = (st.nv, v, 2) := by
        rcases hed_idx e he with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hv⟩
        · exact absurd h1 hem
        · exact absurd (h1 ▸ hu_lt) hem
        · exact absurd h2 he1
        · exact hv
      R.copy (by rw [hval, hphi'_z]) (by rw [hval, hphi'_old v hv_lt])
  have hep'_len : ∀ e (he : e < st'.edges.length),
      (ep' e he).length =
        if hem : e < m then (if e = u then pU1.length else (ρ.epath e hem).length)
        else if e = m then pU2.length else R.length := by
    intro e he; dsimp only [ep']; split_ifs <;> simp
  have hep'_supp : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support ↔
        if hem : e < m then (if e = u then w ∈ pU1.support else w ∈ (ρ.epath e hem).support)
        else if e = m then w ∈ pU2.support else w ∈ R.support := by
    intro e he w; dsimp only [ep']; split_ifs <;> simp
  have hep'_isPath : ∀ e (he : e < st'.edges.length), (ep' e he).IsPath := by
    intro e he; dsimp only [ep']; split_ifs
    · exact isPath_copy hu1_path _ _
    · exact isPath_copy (ρ.epath_isPath e _) _ _
    · exact isPath_copy hu2_path _ _
    · exact isPath_copy hR_path _ _
  have hep'_pos : ∀ e (he : e < st'.edges.length), 1 ≤ (ep' e he).length := by
    intro e he; rw [hep'_len]; split_ifs
    · exact hu1_pos
    · exact ρ.epath_pos e _
    · exact hu2_pos
    · exact hR_pos
  have hep'_int : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support → w ≠ phi' (st'.edges[e]).1 → w ≠ phi' (st'.edges[e]).2.1 →
      (∀ i < st'.nv, w ≠ phi' i) ∧ w ∉ X := by
    intro e he w hws hw1 hw2
    rw [hep'_supp] at hws
    rcases hed_idx e he with ⟨hem, heu, hval⟩ | ⟨heu, hval⟩ | ⟨hem1, hval⟩ | ⟨hem2, hval⟩
    · simp only [hem, heu, ↓reduceDIte, ↓reduceIte] at hws
      have hwf := ρ.edges_wf e hem
      rw [hval, hphi'_old _ hwf.1] at hw1
      rw [hval, hphi'_old _ hwf.2.1] at hw2
      have hint := ρ.epath_int e hem w hws hw1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt e hem (Ne.symm heu) z hz_int.1 hz_int.2.1 hz_int.2.2 (hwz ▸ hws)
      · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [heu] at hws
      simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
      rw [hval, hphi'_old ua hu_wf.1] at hw1
      rw [hval, hphi'_z] at hw2
      have hw_ne2 : w ≠ ρ.phi ub := fun h => hw2 (hu_disj w hws (by rw [h]; exact pU2.end_mem_support))
      have hint := ρ.epath_int u hu_lt w (hu1_sub w hws) hw1 hw_ne2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; exact hw2
      · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hem1] at hws
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
      rw [hval, hphi'_z] at hw1
      rw [hval, hphi'_old ub hu_wf.2.1] at hw2
      have hw_ne1 : w ≠ ρ.phi ua := fun h => hw1 (hu_disj w (by rw [h]; exact pU1.start_mem_support) hws)
      have hint := ρ.epath_int u hu_lt w (hu2_sub w hws) hw_ne1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; exact hw1
      · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hem2] at hws
      have hnot1 : ¬ (m + 1 < m) := by omega
      have hnot2 : ¬ (m + 1 = m) := by omega
      simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte] at hws
      rw [hval, hphi'_z] at hw1
      rw [hval, hphi'_old v hv_lt] at hw2
      have hcl := hR_int_clean w hws hw1 hw2
      refine ⟨fun i hi => ?_, hcl.2.1⟩
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · rw [hin, hphi'_z]; exact hw1
      · rw [hphi'_old i (by omega)]; exact hcl.1 i (by omega)
  have hep'_disj : ∀ e₁ (h₁ : e₁ < st'.edges.length) e₂ (h₂ : e₂ < st'.edges.length), e₁ ≠ e₂ →
      ∀ w, w ∈ (ep' e₁ h₁).support → w ≠ phi' (st'.edges[e₁]).1 → w ≠ phi' (st'.edges[e₁]).2.1 →
      w ∉ (ep' e₂ h₂).support := by
    intro e₁ h₁ e₂ h₂ hne w hw1 hne1 hne2 hw2
    have hint1 := hep'_int e₁ h₁ w hw1 hne1 hne2
    have hw_not_z : w ≠ z := by simpa [hphi'_z] using hint1.1 st.nv (by omega)
    have hw_not_old : ∀ i < st.nv, w ≠ ρ.phi i := fun i hi => by
      simpa [hphi'_old i hi] using hint1.1 i (by omega)
    have hparent : ∀ e (he : e < st'.edges.length), w ∈ (ep' e he).support →
        (∃ e0, ∃ h0 : e0 < m, w ∈ (ρ.epath e0 h0).support ∧ (e = e0 ∨ (e = m ∧ e0 = u))) ∨
        (e = m + 1 ∧ w ∈ R.support) := by
      intro e he hws
      rw [hep'_supp] at hws
      rcases hed_idx e he with ⟨hem, heu, _⟩ | ⟨heu, _⟩ | ⟨hem1, _⟩ | ⟨hem2, _⟩
      · simp only [hem, heu, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨e, hem, hws, Or.inl rfl⟩
      · rw [heu] at hws; simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu1_sub w hws, Or.inl heu⟩
      · rw [hem1] at hws; simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu2_sub w hws, Or.inr ⟨hem1, rfl⟩⟩
      · rw [hem2] at hws
        simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inr ⟨hem2, hws⟩
    rcases hparent e₁ h₁ hw1 with ⟨p1, hp1, hw_p1, hrel1⟩ | ⟨h1R, hw_R1⟩
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, hrel2⟩ | ⟨_, hw_R2⟩
      · by_cases hp_eq : p1 = p2
        · subst hp_eq
          rw [hep'_supp] at hw1 hw2
          rcases hrel1 with h1e | ⟨h1m, h1u⟩ <;> rcases hrel2 with h2e | ⟨h2m, h2u⟩
          · exact hne (h1e.trans h2e.symm)
          · rw [h1e, h2u] at hw1; rw [h2m] at hw2
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw1 hw2)
          · rw [h1m] at hw1; rw [h2e, h1u] at hw2
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw2 hw1)
          · exact hne (h1m.trans h2m.symm)
        · have hwf1 := ρ.edges_wf p1 hp1
          exact ρ.epath_disj p1 hp1 p2 hp2 hp_eq w hw_p1
            (hw_not_old _ hwf1.1) (hw_not_old _ hwf1.2.1) hw_p2
      · exact (hR_int_clean w hw_R2 hw_not_z (hw_not_old v hv_lt)).2.2 p1 hp1 hw_p1
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, _⟩ | ⟨h2R, _⟩
      · exact (hR_int_clean w hw_R1 hw_not_z (hw_not_old v hv_lt)).2.2 p2 hp2 hw_p2
      · exact hne (h1R.trans h2R.symm)
  have hsum_tag : ∀ tg : ℕ, tg < 2 →
      ∑ e ∈ (Finset.range st'.edges.length).filter (fun e => (st'.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < st'.edges.length then (ep' e h).length else 0) =
      ∑ e ∈ (Finset.range m).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < m then (ρ.epath e h).length else 0) := by
    intro tg htg
    have hrange : Finset.range st'.edges.length = Finset.range (m + 2) := congrArg Finset.range hst'_len
    rw [hrange]
    have hgetD_tag : ∀ e < m + 2, (st'.edges.getD e (0,0,2)).2.2 =
        if e < m then (st.edges.getD e (0,0,2)).2.2 else if e = m then utag else 2 := by
      intro e he
      have he' : e < st'.edges.length := by rw [hst'_len]; exact he
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
      rcases hed_idx e he' with ⟨hem, _, hv⟩ | ⟨heu, hv⟩ | ⟨hem1, hv⟩ | ⟨hem2, hv⟩
      · rw [hv, if_pos hem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hem, Option.getD_some]
      · rw [hv, heu, if_pos hu_lt, hu_getD]
      · rw [hv, hem1, if_neg (by omega), if_pos rfl]
      · rw [hv, hem2, if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : (if ((st'.edges.getD (m + 1) (0, 0, 2)).2.2 == tg) = true then
        (if h : m + 1 < st'.edges.length then (ep' (m + 1) h).length else 0) else 0) = 0 := by
      rw [hgetD_tag (m + 1) (by omega)]
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceIte,
        show (2 == tg) = false from beq_false_of_ne (by omega), Bool.false_eq_true]
    rw [hlast, add_zero]
    have hm_term : (if ((st'.edges.getD m (0, 0, 2)).2.2 == tg) = true then
        (if h : m < st'.edges.length then (ep' m h).length else 0) else 0) =
        if utag == tg then pU2.length else 0 := by
      rw [hgetD_tag m (by omega)]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hm_lt : m < st'.edges.length := by rw [hst'_len]; omega
      rw [dif_pos hm_lt, hep'_len m hm_lt, dif_neg (by omega), if_pos rfl]
    rw [hm_term]
    have hu_in : u ∈ Finset.range m := Finset.mem_range.mpr hu_lt
    rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ hu_in]
    have hrest_eq : ∑ e ∈ (Finset.range m).erase u,
        (if (st'.edges.getD e (0,0,2)).2.2 == tg then
          (if h : e < st'.edges.length then (ep' e h).length else 0) else 0) =
        ∑ e ∈ (Finset.range m).erase u,
          (if (st.edges.getD e (0,0,2)).2.2 == tg then
            (if h : e < m then (ρ.epath e h).length else 0) else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨heu, hem⟩ := Finset.mem_erase.mp he
      have hem' : e < m := Finset.mem_range.mp hem
      have hel : e < st'.edges.length := by rw [hst'_len]; omega
      rw [hgetD_tag e (by omega), if_pos hem', dif_pos hel, dif_pos hem',
        hep'_len e hel, dif_pos hem', if_neg heu]
    rw [hrest_eq]
    have hu_lt' : u < st'.edges.length := by rw [hst'_len]; omega
    rw [hgetD_tag u (by omega), if_pos hu_lt, hu_getD, dif_pos hu_lt', dif_pos hu_lt,
      hep'_len u hu_lt', dif_pos hu_lt, if_pos rfl]
    split_ifs <;> omega
  exact {
    phi := phi'
    phi_inj := hphi'_inj
    edges_wf := hedges_wf'
    epath := ep'
    epath_isPath := hep'_isPath
    epath_pos := hep'_pos
    epath_int := hep'_int
    epath_disj := hep'_disj
    sum_C := (hsum_tag 0 (by omega)).trans ρ.sum_C
    sum_D := (hsum_tag 1 (by omega)).trans ρ.sum_D
    rverts_wf := by
      intro w hw
      rw [hst'_rv, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · have := ρ.rverts_wf w hw
        exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_old w this.1]; exact this.2⟩
      · exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_z]; exact hz_not_X⟩
    rverts_nonempty := by rw [hst'_rv]; simp
    phi_X_or_rv := by
      intro i hi
      rw [hst'_nv] at hi
      by_cases hin : i = st.nv
      · right; subst hin; rw [hst'_rv]; simp
      · rw [hphi'_old i (by omega)]
        rcases ρ.phi_X_or_rv i (by omega) with hX | hrv
        · exact Or.inl hX
        · right; rw [hst'_rv]; exact List.mem_append_left _ hrv
  }

private noncomputable def expandE_realization {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {L : ℕ} {X : Finset V} {st : GState} (ρ : Realization G' L X st)
    (u : ℕ) (hu_lt : u < st.edges.length)
    (z : V) (hz_int : isIntVert ρ u hu_lt z)
    (a : ℕ) (ha_lt : a < st.edges.length) (hua_ne : u ≠ a)
    (y : V) (hy_int : isIntVert ρ a ha_lt y)
    (R : G'.Walk z y) (hR_path : R.IsPath) (hR_pos : 1 ≤ R.length)
    (hR_int_clean : ∀ w ∈ R.support, w ≠ z → w ≠ y →
      (∀ i < st.nv, w ≠ ρ.phi i) ∧ w ∉ X ∧
      (∀ e (he : e < st.edges.length), w ∉ (ρ.epath e he).support)) :
    Realization G' L X (expandState st true u a) := by
  have hu_wf := ρ.edges_wf u hu_lt
  have ha_wf := ρ.edges_wf a ha_lt
  let pU1 := (ρ.epath u hu_lt).takeUntil z hz_int.1
  let pU2 := (ρ.epath u hu_lt).dropUntil z hz_int.1
  let pA1 := (ρ.epath a ha_lt).takeUntil y hy_int.1
  let pA2 := (ρ.epath a ha_lt).dropUntil y hy_int.1
  obtain ⟨hu1_path, hu2_path, hu1_pos, hu2_pos, hu_sum, hu1_sub, hu2_sub, _, hu_disj⟩ :=
    split_path_at_int (ρ.epath u hu_lt) (ρ.epath_isPath u hu_lt) hz_int.1 hz_int.2.1 hz_int.2.2
  obtain ⟨ha1_path, ha2_path, ha1_pos, ha2_pos, ha_sum, ha1_sub, ha2_sub, _, ha_disj⟩ :=
    split_path_at_int (ρ.epath a ha_lt) (ρ.epath_isPath a ha_lt) hy_int.1 hy_int.2.1 hy_int.2.2
  change pU1.length + pU2.length = (ρ.epath u hu_lt).length at hu_sum
  change pA1.length + pA2.length = (ρ.epath a ha_lt).length at ha_sum
  let m := st.edges.length
  have hu_lt_m : u < m := hu_lt
  have ha_lt_m : a < m := ha_lt
  let ua := (st.edges[u]).1
  let ub := (st.edges[u]).2.1
  let utag := (st.edges[u]).2.2
  let aa := (st.edges[a]).1
  let ab := (st.edges[a]).2.1
  let atag := (st.edges[a]).2.2
  have hu_getD : st.edges.getD u (0, 0, 2) = (ua, ub, utag) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, ua, ub, utag]
  have ha_getD : st.edges.getD a (0, 0, 2) = (aa, ab, atag) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, aa, ab, atag]
  have hz_not_phi : ∀ i < st.nv, z ≠ ρ.phi i :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).1
  have hz_not_X : z ∉ X :=
    (ρ.epath_int u hu_lt z hz_int.1 hz_int.2.1 hz_int.2.2).2
  have hy_not_phi : ∀ i < st.nv, y ≠ ρ.phi i :=
    (ρ.epath_int a ha_lt y hy_int.1 hy_int.2.1 hy_int.2.2).1
  have hy_not_X : y ∉ X :=
    (ρ.epath_int a ha_lt y hy_int.1 hy_int.2.1 hy_int.2.2).2
  have hzy_ne : z ≠ y := fun h =>
    ρ.epath_disj u hu_lt a ha_lt hua_ne z hz_int.1 hz_int.2.1 hz_int.2.2 (h ▸ hy_int.1)
  set st' := expandState st true u a
  have hst'_nv : st'.nv = st.nv + 2 := by dsimp only [st', expandState]; rw [hu_getD, ha_getD]; rfl
  have hst'_edges : st'.edges =
      (st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag) ++
        [(st.nv, ub, utag), (st.nv + 1, ab, atag), (st.nv, st.nv + 1, 2)] := by
    dsimp only [st', expandState]; rw [hu_getD, ha_getD]; rfl
  have hst'_rv : st'.rverts = st.rverts ++ [st.nv, st.nv + 1] := by
    dsimp only [st', expandState]; rw [hu_getD, ha_getD]; rfl
  have hst'_len : st'.edges.length = m + 3 := by
    rw [hst'_edges, List.length_append, List.length_set, List.length_set]; simp [m]
  let phi' : ℕ → V := fun i => if i = st.nv then z else if i = st.nv + 1 then y else ρ.phi i
  have hphi'_old : ∀ i < st.nv, phi' i = ρ.phi i := fun i hi => by
    simp [phi', show i ≠ st.nv by omega, show i ≠ st.nv + 1 by omega]
  have hphi'_z : phi' st.nv = z := if_pos rfl
  have hphi'_y : phi' (st.nv + 1) = y := by simp [phi']
  have hphi'_inj : ∀ i < st'.nv, ∀ j < st'.nv, phi' i = phi' j → i = j := by
    intro i hi j hj hij
    rw [hst'_nv] at hi hj
    by_cases hi1 : i = st.nv <;> by_cases hi2 : i = st.nv + 1 <;>
      by_cases hj1 : j = st.nv <;> by_cases hj2 : j = st.nv + 1
    all_goals try omega
    · rw [hi1, hj2, hphi'_z, hphi'_y] at hij; exact absurd hij hzy_ne
    · rw [hi1, hphi'_z, hphi'_old j (by omega)] at hij; exact absurd hij (hz_not_phi j (by omega))
    · rw [hi2, hj1, hphi'_y, hphi'_z] at hij; exact absurd hij.symm hzy_ne
    · rw [hi2, hphi'_y, hphi'_old j (by omega)] at hij; exact absurd hij (hy_not_phi j (by omega))
    · rw [hj1, hphi'_z, hphi'_old i (by omega)] at hij; exact absurd hij.symm (hz_not_phi i (by omega))
    · rw [hj2, hphi'_y, hphi'_old i (by omega)] at hij; exact absurd hij.symm (hy_not_phi i (by omega))
    · rw [hphi'_old i (by omega), hphi'_old j (by omega)] at hij
      exact ρ.phi_inj i (by omega) j (by omega) hij
  have hed_idx : ∀ e (he : e < st'.edges.length),
      (∃ hem : e < m, e ≠ u ∧ e ≠ a ∧ st'.edges[e] = st.edges[e]'hem) ∨
      (e = u ∧ st'.edges[e] = (ua, st.nv, utag)) ∨
      (e = a ∧ st'.edges[e] = (aa, st.nv + 1, atag)) ∨
      (e = m ∧ st'.edges[e] = (st.nv, ub, utag)) ∨
      (e = m + 1 ∧ st'.edges[e] = (st.nv + 1, ab, atag)) ∨
      (e = m + 2 ∧ st'.edges[e] = (st.nv, st.nv + 1, 2)) := by
    intro e he
    have he3 : e < m + 3 := hst'_len ▸ he
    by_cases hem : e < m
    · have hlen_set : e < ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length := by
        simp [m] at hem; simp [hem]
      have h1 : st'.edges[e] =
          ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag))[e]'hlen_set := by
        have hget : st'.edges[e]? =
            ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag))[e]? := by
          rw [hst'_edges, List.getElem?_append_left hlen_set]
        rw [List.getElem?_eq_getElem he, List.getElem?_eq_getElem hlen_set] at hget
        exact Option.some.inj hget
      by_cases hea : e = a
      · right; right; left; refine ⟨hea, ?_⟩
        rw [h1]; subst hea; simp
      · by_cases heu : e = u
        · right; left; refine ⟨heu, ?_⟩
          rw [h1, List.getElem_set_ne (Ne.symm hea)]; subst heu; simp
        · left; refine ⟨hem, heu, hea, ?_⟩
          rw [h1, List.getElem_set_ne (Ne.symm hea), List.getElem_set_ne (Ne.symm heu)]
    · by_cases h0 : e = m
      · right; right; right; left; refine ⟨h0, ?_⟩
        have hget : st'.edges[e]? = some (st.nv, ub, utag) := by
          rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
          have : e - ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length = 0 := by
            simp; omega
          rw [this]; rfl
        rw [List.getElem?_eq_getElem he] at hget; exact Option.some.inj hget
      · by_cases h1 : e = m + 1
        · right; right; right; right; left; refine ⟨h1, ?_⟩
          have hget : st'.edges[e]? = some (st.nv + 1, ab, atag) := by
            rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
            have : e - ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length = 1 := by
              simp; omega
            rw [this]; rfl
          rw [List.getElem?_eq_getElem he] at hget; exact Option.some.inj hget
        · have h2 : e = m + 2 := by omega
          right; right; right; right; right; refine ⟨h2, ?_⟩
          have hget : st'.edges[e]? = some (st.nv, st.nv + 1, 2) := by
            rw [hst'_edges, List.getElem?_append_right (by simp; omega)]
            have : e - ((st.edges.set u (ua, st.nv, utag)).set a (aa, st.nv + 1, atag)).length = 2 := by
              simp; omega
            rw [this]; rfl
          rw [List.getElem?_eq_getElem he] at hget; exact Option.some.inj hget
  have hedges_wf' : ∀ e (he : e < st'.edges.length),
      (st'.edges[e]).1 < st'.nv ∧ (st'.edges[e]).2.1 < st'.nv ∧ (st'.edges[e]).1 ≠ (st'.edges[e]).2.1 := by
    intro e he
    rcases hed_idx e he with ⟨hem, _, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv, hst'_nv]; have := ρ.edges_wf e hem; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
    · rw [hv, hst'_nv]; dsimp; omega
  let ep' : (e : ℕ) → (he : e < st'.edges.length) →
      G'.Walk (phi' (st'.edges[e]).1) (phi' (st'.edges[e]).2.1) := fun e he =>
    if hem : e < m then
      if heu : e = u then
        have hv : st'.edges[e] = (ua, st.nv, utag) := by
          rcases hed_idx e he with ⟨_, hne, _, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd heu hne
          · exact hv
          · exact absurd (heu.symm.trans h1) hua_ne
          · omega
          · omega
          · omega
        pU1.copy (by rw [hv, hphi'_old ua hu_wf.1]) (by rw [hv, hphi'_z])
      else if hea : e = a then
        have hv : st'.edges[e] = (aa, st.nv + 1, atag) := by
          rcases hed_idx e he with ⟨_, _, hne, _⟩ | ⟨h1, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd hea hne
          · exact absurd h1 heu
          · exact hv
          · omega
          · omega
          · omega
        pA1.copy (by rw [hv, hphi'_old aa ha_wf.1]) (by rw [hv, hphi'_y])
      else
        have hv : st'.edges[e] = st.edges[e] := by
          rcases hed_idx e he with ⟨_, _, _, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv
          · exact absurd h1 heu
          · exact absurd h1 hea
          · omega
          · omega
          · omega
        have hwf := ρ.edges_wf e hem
        (ρ.epath e hem).copy (by rw [hv, hphi'_old _ hwf.1]) (by rw [hv, hphi'_old _ hwf.2.1])
    else if h0 : e = m then
      have hv : st'.edges[e] = (st.nv, ub, utag) := by
        rcases hed_idx e he with ⟨h1, _, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hem
        · exact absurd (h1 ▸ hu_lt) hem
        · exact absurd (h1 ▸ ha_lt) hem
        · exact hv
        · omega
        · omega
      pU2.copy (by rw [hv, hphi'_z]) (by rw [hv, hphi'_old ub hu_wf.2.1])
    else if h1 : e = m + 1 then
      have hv : st'.edges[e] = (st.nv + 1, ab, atag) := by
        rcases hed_idx e he with ⟨h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩ | ⟨h, _⟩
        · exact absurd h hem
        · exact absurd (h ▸ hu_lt) hem
        · exact absurd (h ▸ ha_lt) hem
        · exact absurd h h0
        · exact hv
        · omega
      pA2.copy (by rw [hv, hphi'_y]) (by rw [hv, hphi'_old ab ha_wf.2.1])
    else
      have hv : st'.edges[e] = (st.nv, st.nv + 1, 2) := by
        rcases hed_idx e he with ⟨h, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩
        · exact absurd h hem
        · exact absurd (h ▸ hu_lt) hem
        · exact absurd (h ▸ ha_lt) hem
        · exact absurd h h0
        · exact absurd h h1
        · exact hv
      R.copy (by rw [hv, hphi'_z]) (by rw [hv, hphi'_y])
  have hep'_len : ∀ e (he : e < st'.edges.length),
      (ep' e he).length =
        if hem : e < m then
          if e = u then pU1.length else if e = a then pA1.length else (ρ.epath e hem).length
        else if e = m then pU2.length else if e = m + 1 then pA2.length else R.length := by
    intro e he; dsimp only [ep']; split_ifs <;> simp
  have hep'_supp : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support ↔
        if hem : e < m then
          if e = u then w ∈ pU1.support else if e = a then w ∈ pA1.support else w ∈ (ρ.epath e hem).support
        else if e = m then w ∈ pU2.support else if e = m + 1 then w ∈ pA2.support else w ∈ R.support := by
    intro e he w; dsimp only [ep']; split_ifs <;> simp
  have hep'_isPath : ∀ e (he : e < st'.edges.length), (ep' e he).IsPath := by
    intro e he; dsimp only [ep']; split_ifs
    · exact isPath_copy hu1_path _ _
    · exact isPath_copy ha1_path _ _
    · exact isPath_copy (ρ.epath_isPath e _) _ _
    · exact isPath_copy hu2_path _ _
    · exact isPath_copy ha2_path _ _
    · exact isPath_copy hR_path _ _
  have hep'_pos : ∀ e (he : e < st'.edges.length), 1 ≤ (ep' e he).length := by
    intro e he; rw [hep'_len]; split_ifs
    · exact hu1_pos
    · exact ha1_pos
    · exact ρ.epath_pos e _
    · exact hu2_pos
    · exact ha2_pos
    · exact hR_pos
  have hep'_int : ∀ e (he : e < st'.edges.length) w,
      w ∈ (ep' e he).support → w ≠ phi' (st'.edges[e]).1 → w ≠ phi' (st'.edges[e]).2.1 →
      (∀ i < st'.nv, w ≠ phi' i) ∧ w ∉ X := by
    intro e he w hws hw1 hw2
    rw [hep'_supp] at hws
    rcases hed_idx e he with ⟨hem, heu, hea, hv⟩ | ⟨heu, hv⟩ | ⟨hea, hv⟩ | ⟨hm0, hv⟩ | ⟨hm1, hv⟩ | ⟨hm2, hv⟩
    · simp only [hem, heu, hea, ↓reduceDIte, ↓reduceIte] at hws
      have hwf := ρ.edges_wf e hem
      rw [hv, hphi'_old _ hwf.1] at hw1
      rw [hv, hphi'_old _ hwf.2.1] at hw2
      have hint := ρ.epath_int e hem w hws hw1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt e hem (Ne.symm heu) z hz_int.1 hz_int.2.1 hz_int.2.2 (hwz ▸ hws)
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; intro hwy
          exact ρ.epath_disj a ha_lt e hem (Ne.symm hea) y hy_int.1 hy_int.2.1 hy_int.2.2 (hwy ▸ hws)
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [heu] at hws
      simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_old ua hu_wf.1] at hw1; rw [hv, hphi'_z] at hw2
      have hne2 : w ≠ ρ.phi ub := fun h => hw2 (hu_disj w hws (by rw [h]; exact pU2.end_mem_support))
      have hint := ρ.epath_int u hu_lt w (hu1_sub w hws) hw1 hne2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; exact hw2
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; intro hwy
          exact ρ.epath_disj a ha_lt u hu_lt hua_ne.symm y hy_int.1 hy_int.2.1 hy_int.2.2 (hu1_sub y (hwy ▸ hws))
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hea] at hws
      simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_old aa ha_wf.1] at hw1; rw [hv, hphi'_y] at hw2
      have hne2 : w ≠ ρ.phi ab := fun h => hw2 (ha_disj w hws (by rw [h]; exact pA2.end_mem_support))
      have hint := ρ.epath_int a ha_lt w (ha1_sub w hws) hw1 hne2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt a ha_lt hua_ne z hz_int.1 hz_int.2.1 hz_int.2.2 (ha1_sub z (hwz ▸ hws))
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; exact hw2
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hm0] at hws
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_z] at hw1; rw [hv, hphi'_old ub hu_wf.2.1] at hw2
      have hne1 : w ≠ ρ.phi ua := fun h => hw1 (hu_disj w (by rw [h]; exact pU1.start_mem_support) hws)
      have hint := ρ.epath_int u hu_lt w (hu2_sub w hws) hne1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; exact hw1
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; intro hwy
          exact ρ.epath_disj a ha_lt u hu_lt hua_ne.symm y hy_int.1 hy_int.2.1 hy_int.2.2 (hu2_sub y (hwy ▸ hws))
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hm1] at hws
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_y] at hw1; rw [hv, hphi'_old ab ha_wf.2.1] at hw2
      have hne1 : w ≠ ρ.phi aa := fun h => hw1 (ha_disj w (by rw [h]; exact pA1.start_mem_support) hws)
      have hint := ρ.epath_int a ha_lt w (ha2_sub w hws) hne1 hw2
      refine ⟨fun i hi => ?_, hint.2⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; intro hwz
        exact ρ.epath_disj u hu_lt a ha_lt hua_ne z hz_int.1 hz_int.2.1 hz_int.2.2 (ha2_sub z (hwz ▸ hws))
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; exact hw1
        · rw [hphi'_old i (by omega)]; exact hint.1 i (by omega)
    · rw [hm2] at hws
      simp only [show ¬ m + 2 < m by omega, show ¬ m + 2 = m by omega, show ¬ m + 2 = m + 1 by omega,
          ↓reduceDIte, ↓reduceIte] at hws
      rw [hv, hphi'_z] at hw1; rw [hv, hphi'_y] at hw2
      have hcl := hR_int_clean w hws hw1 hw2
      refine ⟨fun i hi => ?_, hcl.2.1⟩
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · rw [h1, hphi'_z]; exact hw1
      · by_cases h2 : i = st.nv + 1
        · rw [h2, hphi'_y]; exact hw2
        · rw [hphi'_old i (by omega)]; exact hcl.1 i (by omega)
  have hep'_disj : ∀ e₁ (h₁ : e₁ < st'.edges.length) e₂ (h₂ : e₂ < st'.edges.length), e₁ ≠ e₂ →
      ∀ w, w ∈ (ep' e₁ h₁).support → w ≠ phi' (st'.edges[e₁]).1 → w ≠ phi' (st'.edges[e₁]).2.1 →
      w ∉ (ep' e₂ h₂).support := by
    intro e₁ h₁ e₂ h₂ hne w hw1 hne1 hne2 hw2
    have hint1 := hep'_int e₁ h₁ w hw1 hne1 hne2
    have hw_not_z : w ≠ z := by simpa [hphi'_z] using hint1.1 st.nv (by omega)
    have hw_not_y : w ≠ y := by simpa [hphi'_y] using hint1.1 (st.nv + 1) (by omega)
    have hw_not_old : ∀ i < st.nv, w ≠ ρ.phi i := fun i hi => by
      simpa [hphi'_old i hi] using hint1.1 i (by omega)
    have hparent : ∀ e (he : e < st'.edges.length), w ∈ (ep' e he).support →
        (∃ e0, ∃ h0 : e0 < m, w ∈ (ρ.epath e0 h0).support ∧
          (e = e0 ∨ (e = m ∧ e0 = u) ∨ (e = m + 1 ∧ e0 = a))) ∨
        (e = m + 2 ∧ w ∈ R.support) := by
      intro e he hws
      rw [hep'_supp] at hws
      rcases hed_idx e he with ⟨hem, heu, hea, _⟩ | ⟨heu, _⟩ | ⟨hea, _⟩ | ⟨hm0, _⟩ | ⟨hm1, _⟩ | ⟨hm2, _⟩
      · simp only [hem, heu, hea, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨e, hem, hws, Or.inl rfl⟩
      · rw [heu] at hws; simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu1_sub w hws, Or.inl heu⟩
      · rw [hea] at hws; simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨a, ha_lt_m, ha1_sub w hws, Or.inl hea⟩
      · rw [hm0] at hws; simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨u, hu_lt_m, hu2_sub w hws, Or.inr (Or.inl ⟨hm0, rfl⟩)⟩
      · rw [hm1] at hws
        simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inl ⟨a, ha_lt_m, ha2_sub w hws, Or.inr (Or.inr ⟨hm1, rfl⟩)⟩
      · rw [hm2] at hws
        simp only [show ¬ m + 2 < m by omega, show ¬ m + 2 = m by omega, show ¬ m + 2 = m + 1 by omega,
            ↓reduceDIte, ↓reduceIte] at hws
        exact Or.inr ⟨hm2, hws⟩
    rcases hparent e₁ h₁ hw1 with ⟨p1, hp1, hw_p1, hrel1⟩ | ⟨h1R, hw_R1⟩
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, hrel2⟩ | ⟨_, hw_R2⟩
      · by_cases hp_eq : p1 = p2
        · subst hp_eq
          rw [hep'_supp] at hw1 hw2
          rcases hrel1 with h1e | ⟨h1m, h1u⟩ | ⟨h1m, h1a⟩ <;>
            rcases hrel2 with h2e | ⟨h2m, h2u⟩ | ⟨h2m, h2a⟩
          · exact hne (h1e.trans h2e.symm)
          · rw [h1e, h2u] at hw1; rw [h2m] at hw2
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw1 hw2)
          · rw [h1e, h2a] at hw1; rw [h2m] at hw2
            simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_y (ha_disj w hw1 hw2)
          · rw [h1m] at hw1; rw [h2e, h1u] at hw2
            simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [hu_lt_m, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_z (hu_disj w hw2 hw1)
          · exact hne (h1m.trans h2m.symm)
          · exact hua_ne (h1u.symm.trans h2a)
          · rw [h1m] at hw1; rw [h2e, h1a] at hw2
            simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte] at hw1
            simp only [ha_lt_m, hua_ne.symm, ↓reduceDIte, ↓reduceIte] at hw2
            exact hw_not_y (ha_disj w hw2 hw1)
          · exact hua_ne (h2u.symm.trans h1a)
          · exact hne (h1m.trans h2m.symm)
        · have hwf1 := ρ.edges_wf p1 hp1
          exact ρ.epath_disj p1 hp1 p2 hp2 hp_eq w hw_p1
            (hw_not_old _ hwf1.1) (hw_not_old _ hwf1.2.1) hw_p2
      · exact (hR_int_clean w hw_R2 hw_not_z hw_not_y).2.2 p1 hp1 hw_p1
    · rcases hparent e₂ h₂ hw2 with ⟨p2, hp2, hw_p2, _⟩ | ⟨h2R, _⟩
      · exact (hR_int_clean w hw_R1 hw_not_z hw_not_y).2.2 p2 hp2 hw_p2
      · exact hne (h1R.trans h2R.symm)
  have hsum_tag : ∀ tg : ℕ, tg < 2 →
      ∑ e ∈ (Finset.range st'.edges.length).filter (fun e => (st'.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < st'.edges.length then (ep' e h).length else 0) =
      ∑ e ∈ (Finset.range m).filter (fun e => (st.edges.getD e (0,0,2)).2.2 == tg),
        (if h : e < m then (ρ.epath e h).length else 0) := by
    intro tg htg
    have hrange : Finset.range st'.edges.length = Finset.range (m + 3) := congrArg Finset.range hst'_len
    rw [hrange]
    have hgetD_tag : ∀ e < m + 3, (st'.edges.getD e (0,0,2)).2.2 =
        if e < m then (st.edges.getD e (0,0,2)).2.2
        else if e = m then utag else if e = m + 1 then atag else 2 := by
      intro e he
      have he' : e < st'.edges.length := by rw [hst'_len]; exact he
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
      rcases hed_idx e he' with ⟨hem, _, _, hv⟩ | ⟨heu, hv⟩ | ⟨hea, hv⟩ | ⟨hm0, hv⟩ | ⟨hm1, hv⟩ | ⟨hm2, hv⟩
      · rw [hv, if_pos hem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hem, Option.getD_some]
      · rw [hv, heu, if_pos hu_lt_m, hu_getD]
      · rw [hv, hea, if_pos ha_lt_m, ha_getD]
      · rw [hv, hm0, if_neg (by omega), if_pos rfl]
      · rw [hv, hm1, if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [hv, hm2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hlast : (if ((st'.edges.getD (m + 2) (0,0,2)).2.2 == tg) = true then
        (if h : m + 2 < st'.edges.length then (ep' (m + 2) h).length else 0) else 0) = 0 := by
      rw [hgetD_tag (m + 2) (by omega)]
      simp only [show ¬ m + 2 < m by omega, show ¬ m + 2 = m by omega, show ¬ m + 2 = m + 1 by omega,
        ↓reduceIte, show (2 == tg) = false from beq_false_of_ne (by omega), Bool.false_eq_true]
    rw [hlast, add_zero]
    have hm1_term : (if ((st'.edges.getD (m + 1) (0,0,2)).2.2 == tg) = true then
        (if h : m + 1 < st'.edges.length then (ep' (m + 1) h).length else 0) else 0) =
        if atag == tg then pA2.length else 0 := by
      rw [hgetD_tag (m + 1) (by omega)]
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceIte]
      have hlt : m + 1 < st'.edges.length := by rw [hst'_len]; omega
      rw [dif_pos hlt, hep'_len (m + 1) hlt]
      simp only [show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega, ↓reduceDIte, ↓reduceIte]
    have hm0_term : (if ((st'.edges.getD m (0,0,2)).2.2 == tg) = true then
        (if h : m < st'.edges.length then (ep' m h).length else 0) else 0) =
        if utag == tg then pU2.length else 0 := by
      rw [hgetD_tag m (by omega)]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hlt : m < st'.edges.length := by rw [hst'_len]; omega
      rw [dif_pos hlt, hep'_len m hlt]
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    rw [hm1_term, hm0_term]
    have hu_in : u ∈ Finset.range m := Finset.mem_range.mpr hu_lt
    have ha_in : a ∈ (Finset.range m).erase u := Finset.mem_erase.mpr ⟨hua_ne.symm, Finset.mem_range.mpr ha_lt⟩
    rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ ha_in,
        ← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ ha_in]
    have hrest_eq : ∑ e ∈ ((Finset.range m).erase u).erase a,
        (if (st'.edges.getD e (0,0,2)).2.2 == tg then
          (if h : e < st'.edges.length then (ep' e h).length else 0) else 0) =
        ∑ e ∈ ((Finset.range m).erase u).erase a,
          (if (st.edges.getD e (0,0,2)).2.2 == tg then
            (if h : e < m then (ρ.epath e h).length else 0) else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hea, he'⟩ := Finset.mem_erase.mp he
      obtain ⟨heu, hem⟩ := Finset.mem_erase.mp he'
      have hem' : e < m := Finset.mem_range.mp hem
      have hel : e < st'.edges.length := by rw [hst'_len]; omega
      rw [hgetD_tag e (by omega), if_pos hem', dif_pos hel, dif_pos hem',
        hep'_len e hel, dif_pos hem', if_neg heu, if_neg hea]
    rw [hrest_eq]
    have hu_lt' : u < st'.edges.length := by rw [hst'_len]; omega
    have ha_lt' : a < st'.edges.length := by rw [hst'_len]; omega
    rw [hgetD_tag u (by omega), if_pos hu_lt, hu_getD, dif_pos hu_lt', dif_pos hu_lt,
        hep'_len u hu_lt', dif_pos hu_lt, if_pos rfl,
        hgetD_tag a (by omega), if_pos ha_lt, ha_getD, dif_pos ha_lt', dif_pos ha_lt,
        hep'_len a ha_lt', dif_pos ha_lt, if_neg hua_ne.symm, if_pos rfl]
    split_ifs <;> omega
  exact {
    phi := phi'
    phi_inj := hphi'_inj
    edges_wf := hedges_wf'
    epath := ep'
    epath_isPath := hep'_isPath
    epath_pos := hep'_pos
    epath_int := hep'_int
    epath_disj := hep'_disj
    sum_C := (hsum_tag 0 (by omega)).trans ρ.sum_C
    sum_D := (hsum_tag 1 (by omega)).trans ρ.sum_D
    rverts_wf := by
      intro w hw
      rw [hst'_rv, List.mem_append] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · have := ρ.rverts_wf w hw
        exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_old w this.1]; exact this.2⟩
      · exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_z]; exact hz_not_X⟩
      · exact ⟨by rw [hst'_nv]; omega, by rw [hphi'_y]; exact hy_not_X⟩
    rverts_nonempty := by rw [hst'_rv]; simp
    phi_X_or_rv := by
      intro i hi
      rw [hst'_nv] at hi
      by_cases h1 : i = st.nv
      · right; subst h1; rw [hst'_rv]; simp
      · by_cases h2 : i = st.nv + 1
        · right; subst h2; rw [hst'_rv]; simp
        · rw [hphi'_old i (by omega)]
          rcases ρ.phi_X_or_rv i (by omega) with hX | hrv
          · exact Or.inl hX
          · right; rw [hst'_rv]; exact List.mem_append_left _ hrv
  }

private lemma expand_step {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st : GState} (ρ : Realization G' L X st)
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (act : List ℕ) (hact_wf : ∀ e ∈ act, e < st.edges.length)
    (cD : ℕ) (codes : List ℕ)
    (hchk : checkFarkas st act cD codes = true) :
    ∃ isE u a, (isE, u, a) ∈ activeExpansions st act ∧ Nonempty (Realization G' L X (expandState st isE u a)) := by
  classical
  have hex_u : ∃ u ∈ act, ∃ hu : u < st.edges.length, 2 ≤ (ρ.epath u hu).length := by
    by_contra hall
    push Not at hall
    apply farkas_unsat ρ hmax act _ cD codes hchk
    intro e he
    have hlt := hact_wf e he
    have hpos := ρ.epath_pos e hlt
    have hle := hall e he hlt
    simp only [edgeLen, dif_pos hlt]
    omega
  obtain ⟨u0, hu0_mem, hu0_lt, hu0_len⟩ := hex_u
  obtain ⟨z0, hz0_supp, hz0_ne1, hz0_ne2⟩ := exists_intVert_of_ge_two _ (ρ.epath_isPath u0 hu0_lt) hu0_len
  let U : Set V := {z | ∃ u ∈ act, ∃ hu : u < st.edges.length, isIntVert ρ u hu z}
  let A : Set V := {y | (∃ v ∈ st.rverts, y = ρ.phi v) ∨
    (∃ a, a ∉ act ∧ ∃ ha : a < st.edges.length, isIntVert ρ a ha y)}
  have hU_ne : ∃ z, z ∈ U := ⟨z0, u0, hu0_mem, hu0_lt, hz0_supp, hz0_ne1, hz0_ne2⟩
  have hA_ne : ∃ y, y ∈ A := by
    cases hrv : st.rverts with
    | nil => exact absurd hrv ρ.rverts_nonempty
    | cons v0 _ => exact ⟨ρ.phi v0, Or.inl ⟨v0, by simp [hrv], rfl⟩⟩
  have hU_notX : ∀ z ∈ U, z ∉ X := by
    rintro z ⟨u, _, hu, hz⟩
    exact (ρ.epath_int u hu z hz.1 hz.2.1 hz.2.2).2
  have hA_notX : ∀ y ∈ A, y ∉ X := by
    rintro y (⟨v, hv, rfl⟩ | ⟨a, _, ha, hy⟩)
    · exact (ρ.rverts_wf v hv).2
    · exact (ρ.epath_int a ha y hy.1 hy.2.1 hy.2.2).2
  have hUA_disj : ∀ z, z ∈ U → z ∉ A := by
    rintro z ⟨u, hu_mem, hu_lt, hz⟩ (⟨v, hv_mem, rfl⟩ | ⟨a, ha_not, ha_lt, hza⟩)
    · exact (ρ.epath_int u hu_lt (ρ.phi v) hz.1 hz.2.1 hz.2.2).1 v (ρ.rverts_wf v hv_mem).1 rfl
    · have hne : u ≠ a := fun h => ha_not (h ▸ hu_mem)
      exact ρ.epath_disj u hu_lt a ha_lt hne z hz.1 hz.2.1 hz.2.2 hza.1
  let HasBridge (len : ℕ) : Prop :=
    ∃ z ∈ U, ∃ y ∈ A, ∃ R : G'.Walk z y, R.IsPath ∧ R.length = len ∧ ∀ w ∈ R.support, w ∉ X
  have hBridge : ∃ len, HasBridge len := by
    obtain ⟨z, hz⟩ := hU_ne
    obtain ⟨y, hy⟩ := hA_ne
    obtain ⟨r, hr⟩ := hconn.exists_isPath ⟨z, hU_notX z hz⟩ ⟨y, hA_notX y hy⟩
    let R := r.map (Embedding.induce (X : Set V)ᶜ).toHom
    have hR_path : R.IsPath :=
      (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hr
    refine ⟨R.length, z, hz, y, hy, R, hR_path, rfl, fun w hw => ?_⟩
    have hw' : w ∈ (r.map (Embedding.induce (X : Set V)ᶜ).toHom).support := hw
    rw [Walk.support_map, List.mem_map] at hw'
    obtain ⟨⟨w', hw''⟩, _, rfl⟩ := hw'
    exact hw''
  obtain ⟨z, hzU, y, hyA, R, hR_path, hR_len, hR_notX⟩ := Nat.find_spec hBridge
  have hR_pos : 1 ≤ R.length := by
    have hne : z ≠ y := fun h => hUA_disj z hzU (h ▸ hyA)
    exact Walk.not_nil_iff_lt_length.mp (R.not_nil_of_ne hne)
  have hR_int_notU : ∀ w ∈ R.support, w ≠ z → w ∉ U := by
    intro w hw hwz hwU
    have hshort : HasBridge (R.dropUntil w hw).length :=
      ⟨w, hwU, y, hyA, R.dropUntil w hw, hR_path.dropUntil hw, rfl,
        fun t ht => hR_notX t (R.support_dropUntil_subset_support hw ht)⟩
    have hmin := Nat.find_min' hBridge hshort
    have hlt := Walk.length_dropUntil_lt_length hw hwz
    omega
  have hR_int_notA : ∀ w ∈ R.support, w ≠ y → w ∉ A := by
    intro w hw hwy hwA
    have hshort : HasBridge (R.takeUntil w hw).length :=
      ⟨z, hzU, w, hwA, R.takeUntil w hw, hR_path.takeUntil hw, rfl,
        fun t ht => hR_notX t (R.support_takeUntil_subset_support hw ht)⟩
    have hmin := Nat.find_min' hBridge hshort
    have hlt := Walk.length_takeUntil_lt_length hw hwy
    omega
  have hR_int_clean : ∀ w ∈ R.support, w ≠ z → w ≠ y →
      (∀ i < st.nv, w ≠ ρ.phi i) ∧ w ∉ X ∧
      (∀ e (he : e < st.edges.length), w ∉ (ρ.epath e he).support) := by
    intro w hw hwz hwy
    have hw_notX : w ∉ X := hR_notX w hw
    have hw_not_phi : ∀ i < st.nv, w ≠ ρ.phi i := by
      intro i hi hwi
      rcases ρ.phi_X_or_rv i hi with hX | hrv
      · exact hw_notX (hwi ▸ hX)
      · exact hR_int_notA w hw hwy (Or.inl ⟨i, hrv, hwi⟩)
    refine ⟨hw_not_phi, hw_notX, fun e he hwe => ?_⟩
    have hwf := ρ.edges_wf e he
    have hint : isIntVert ρ e he w :=
      ⟨hwe, hw_not_phi _ hwf.1, hw_not_phi _ hwf.2.1⟩
    by_cases hact : e ∈ act
    · exact hR_int_notU w hw hwz ⟨e, hact, he, hint⟩
    · exact hR_int_notA w hw hwy (Or.inr ⟨e, hact, he, hint⟩)
  obtain ⟨u, hu_mem, hu_lt, hz_int⟩ := hzU
  rcases hyA with ⟨v, hv_mem, rfl⟩ | ⟨a, ha_not, ha_lt, hy_int⟩
  · refine ⟨false, u, v, ?_, ⟨expandV_realization ρ u hu_lt z hz_int v hv_mem R hR_path hR_pos hR_int_clean⟩⟩
    unfold activeExpansions
    rw [List.mem_flatMap]
    exact ⟨u, hu_mem, List.mem_append_left _ (List.mem_map.mpr ⟨v, hv_mem, rfl⟩)⟩
  · have hua_ne : u ≠ a := fun h => ha_not (h ▸ hu_mem)
    refine ⟨true, u, a, ?_, ⟨expandE_realization ρ u hu_lt z hz_int a ha_lt hua_ne y hy_int R hR_path hR_pos hR_int_clean⟩⟩
    unfold activeExpansions
    rw [List.mem_flatMap]
    refine ⟨u, hu_mem, List.mem_append_right _ (List.mem_map.mpr ⟨a, ?_, rfl⟩)⟩
    rw [List.mem_filter, List.mem_range]
    exact ⟨ha_lt, by simp [ha_not]⟩

/-! ## Section 4: Isomorphism Pullback (`iso_pullback`) -/

private lemma list_bijection_of_range_subset (l : List ℕ) (n : ℕ)
    (hlen : l.length = n) (hcov : ∀ v < n, v ∈ l) :
    (∀ i < n, l.getD i n < n) ∧ (∀ i < n, ∀ j < n, l.getD i n = l.getD j n → i = j) := by
  have hsub : Finset.range n ⊆ l.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hcov v (Finset.mem_range.mp hv))
  have hcard_ge : n ≤ l.toFinset.card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hcard_le : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have hcard_eq : l.toFinset.card = l.length := by omega
  have hnod : l.Nodup := nodup_of_toFinset_card_eq l hcard_eq
  have heq_set : l.toFinset = Finset.range n :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range]; omega)).symm
  have hlt : ∀ i (hi : i < n), l[i]'(by omega) < n := by
    intro i hi
    have hm : l[i]'(by omega) ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    rw [heq_set, Finset.mem_range] at hm
    exact hm
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hlt i hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hij
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij)

private noncomputable def iso_pullback {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    {st1 st2 : GState} (ρ : Realization G' L X st1)
    (swapCD : Bool) (vmapInv emapInv : List ℕ)
    (hiso : checkIso st1 st2 swapCD vmapInv emapInv = true) :
    Realization G' L X st2 := by
  unfold checkIso at hiso
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hiso
  rcases hiso with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnv, hed_len⟩, hvlen⟩, helen⟩, hvcov⟩, hecov⟩, hedge_ok⟩,
    hrv2⟩, hrv2_rev⟩, hrv2_ne⟩, _⟩, _⟩, _⟩, _⟩
  obtain ⟨hv_lt, hv_inj⟩ := list_bijection_of_range_subset vmapInv st1.nv (by omega) hvcov
  obtain ⟨he_lt, he_inj⟩ := list_bijection_of_range_subset emapInv st1.edges.length (by omega) hecov
  have hv_lt2 : ∀ w < st2.nv, vmapInv.getD w st1.nv < st1.nv := fun w hw => hv_lt w (by omega)
  have he_lt2 : ∀ j < st2.edges.length, emapInv.getD j 0 < st1.edges.length := by
    intro j hj
    have h1 := he_lt j (by omega)
    have hlen_eq : j < emapInv.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_eq, Option.getD_some] at h1 ⊢
    exact h1
  have he_inj2 : ∀ j₁ < st2.edges.length, ∀ j₂ < st2.edges.length,
      emapInv.getD j₁ 0 = emapInv.getD j₂ 0 → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ hij
    apply he_inj j₁ (by omega) j₂ (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hij ⊢
    exact hij
  have hed_spec : ∀ j (hj : j < st2.edges.length),
      let a2 := (st2.edges[j]).1
      let b2 := (st2.edges[j]).2.1
      let tag2 := (st2.edges[j]).2.2
      let i := emapInv.getD j 0
      let hi : i < st1.edges.length := he_lt2 j hj
      a2 < st2.nv ∧ b2 < st2.nv ∧ a2 ≠ b2 ∧
      (st1.edges[i]).2.2 = (if swapCD = true ∧ tag2 < 2 then 1 - tag2 else tag2) ∧
      ((vmapInv.getD a2 st1.nv = (st1.edges[i]).1 ∧ vmapInv.getD b2 st1.nv = (st1.edges[i]).2.1) ∨
       (vmapInv.getD a2 st1.nv = (st1.edges[i]).2.1 ∧ vmapInv.getD b2 st1.nv = (st1.edges[i]).1)) := by
    intro j hj
    have h := hedge_ok j hj
    have hg2 : st2.edges.getD j (0, 0, 2) = st2.edges[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hi := he_lt2 j hj
    have hg1 : st1.edges.getD (emapInv.getD j 0) (0, 0, 2) = st1.edges[emapInv.getD j 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hg2, hg1] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  let phi2 : ℕ → V := fun w => ρ.phi (vmapInv.getD w st1.nv)
  let ep2 : (j : ℕ) → (hj : j < st2.edges.length) →
      G'.Walk (phi2 (st2.edges[j]).1) (phi2 (st2.edges[j]).2.1) := fun j hj =>
    let i := emapInv.getD j 0
    let hi : i < st1.edges.length := he_lt2 j hj
    if hdir : vmapInv.getD (st2.edges[j]).1 st1.nv = (st1.edges[i]).1 ∧
              vmapInv.getD (st2.edges[j]).2.1 st1.nv = (st1.edges[i]).2.1 then
      (ρ.epath i hi).copy (by dsimp only [phi2]; rw [hdir.1]) (by dsimp only [phi2]; rw [hdir.2])
    else
      (ρ.epath i hi).reverse.copy
        (by dsimp only [phi2]; rw [((hed_spec j hj).2.2.2.2.resolve_left hdir).1])
        (by dsimp only [phi2]; rw [((hed_spec j hj).2.2.2.2.resolve_left hdir).2])
  have hep2_len : ∀ j (hj : j < st2.edges.length),
      (ep2 j hj).length = (ρ.epath (emapInv.getD j 0) (he_lt2 j hj)).length := by
    intro j hj; dsimp only [ep2]; split_ifs <;> simp
  have hep2_supp : ∀ j (hj : j < st2.edges.length) z,
      z ∈ (ep2 j hj).support ↔ z ∈ (ρ.epath (emapInv.getD j 0) (he_lt2 j hj)).support := by
    intro j hj z; dsimp only [ep2]; split_ifs <;> simp
  have hsum_cd : ∀ tg : ℕ, tg < 2 →
      ∑ j ∈ (Finset.range st2.edges.length).filter (fun j => (st2.edges.getD j (0,0,2)).2.2 == tg),
        (if h : j < st2.edges.length then (ep2 j h).length else 0) = L := by
    intro tg htg
    let tg1 := if swapCD then 1 - tg else tg
    have htg1 : tg1 = 0 ∨ tg1 = 1 := by
      cases swapCD <;> simp only [tg1, ↓reduceIte, Bool.false_eq_true] <;> omega
    have hbij : ∑ j ∈ (Finset.range st2.edges.length).filter (fun j => (st2.edges.getD j (0,0,2)).2.2 == tg),
        (if h : j < st2.edges.length then (ep2 j h).length else 0) =
        ∑ i ∈ (Finset.range st1.edges.length).filter (fun i => (st1.edges.getD i (0,0,2)).2.2 == tg1),
        (if h : i < st1.edges.length then (ρ.epath i h).length else 0) := by
      refine Finset.sum_bij (fun j _ => emapInv.getD j 0) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq] at hj ⊢
        have hi := he_lt2 j hj.1
        refine ⟨hi, ?_⟩
        have hs := (hed_spec j hj.1).2.2.2.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some] at hj
        rw [hj.2]
        cases swapCD <;> simp [tg1, htg]
      · intro j₁ h₁ j₂ h₂ hij
        exact he_inj2 j₁ (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1)
          j₂ (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1) hij
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq] at hi
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp (hecov i hi.1)
        have hj2 : j < st2.edges.length := by omega
        have hej : emapInv.getD j 0 = i := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some, hj_eq]
        refine ⟨j, ?_, hej⟩
        simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
        refine ⟨hj2, ?_⟩
        have hs := (hed_spec j hj2).2.2.2.1
        have hg1 : st1.edges[emapInv.getD j 0]'(he_lt2 j hj2) = st1.edges[i]'hi.1 := by congr 1
        rw [hg1] at hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1, Option.getD_some] at hi
        rw [hi.2] at hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
        cases swapCD <;> simp only [tg1, ↓reduceIte, Bool.false_eq_true, true_and, false_and] at hs ⊢
        · exact hs.symm
        · split_ifs at hs <;> omega
      · intro j hj
        have hj' : j < st2.edges.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rw [dif_pos hj', dif_pos (he_lt2 j hj'), hep2_len j hj']
    rw [hbij]
    rcases htg1 with h0 | h1
    · rw [h0]; exact ρ.sum_C
    · rw [h1]; exact ρ.sum_D
  exact {
    phi := phi2
    phi_inj := fun w₁ h₁ w₂ h₂ heq =>
      hv_inj w₁ (by omega) w₂ (by omega) (ρ.phi_inj _ (hv_lt2 w₁ h₁) _ (hv_lt2 w₂ h₂) heq)
    edges_wf := fun j hj => let s := hed_spec j hj; ⟨s.1, s.2.1, s.2.2.1⟩
    epath := ep2
    epath_isPath := fun j hj => by
      dsimp only [ep2]
      split_ifs <;> first
        | exact isPath_copy (ρ.epath_isPath _ _) _ _
        | exact isPath_copy (ρ.epath_isPath _ _).reverse _ _
    epath_pos := fun j hj => by rw [hep2_len]; exact ρ.epath_pos _ _
    epath_int := fun j hj z hzs hz1 hz2 => by
      rw [hep2_supp] at hzs
      have hs := (hed_spec j hj).2.2.2.2
      have hne_both : z ≠ ρ.phi (st1.edges[emapInv.getD j 0]'(he_lt2 j hj)).1 ∧
                      z ≠ ρ.phi (st1.edges[emapInv.getD j 0]'(he_lt2 j hj)).2.1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hz1, h2 ▸ hz2⟩
        · exact ⟨h2 ▸ hz2, h1 ▸ hz1⟩
      have hint := ρ.epath_int _ (he_lt2 j hj) z hzs hne_both.1 hne_both.2
      exact ⟨fun w hw => hint.1 _ (hv_lt2 w hw), hint.2⟩
    epath_disj := fun j₁ h₁ j₂ h₂ hne z hzs hz1 hz2 hzs2 => by
      rw [hep2_supp] at hzs hzs2
      have hs := (hed_spec j₁ h₁).2.2.2.2
      have hne_both : z ≠ ρ.phi (st1.edges[emapInv.getD j₁ 0]'(he_lt2 j₁ h₁)).1 ∧
                      z ≠ ρ.phi (st1.edges[emapInv.getD j₁ 0]'(he_lt2 j₁ h₁)).2.1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hz1, h2 ▸ hz2⟩
        · exact ⟨h2 ▸ hz2, h1 ▸ hz1⟩
      have hi_ne : emapInv.getD j₁ 0 ≠ emapInv.getD j₂ 0 := fun h => hne (he_inj2 j₁ h₁ j₂ h₂ h)
      exact ρ.epath_disj _ (he_lt2 j₁ h₁) _ (he_lt2 j₂ h₂) hi_ne z hzs hne_both.1 hne_both.2 hzs2
    sum_C := hsum_cd 0 (by omega)
    sum_D := hsum_cd 1 (by omega)
    rverts_wf := fun w hw => ⟨(hrv2 w hw).1, (ρ.rverts_wf _ (hrv2 w hw).2).2⟩
    rverts_nonempty := hrv2_ne
    phi_X_or_rv := fun w hw => by
      rcases ρ.phi_X_or_rv _ (hv_lt2 w hw) with hX | hrv1
      · exact Or.inl hX
      · right
        rcases hrv2_rev w hw with hnot | hmem
        · exact absurd hrv1 hnot
        · exact hmem
  }

/-! ## Section 5: Universal-Vertex Graph `liftGraph` and Longest-Cycle Reduction -/

private def liftGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Option (Fin n)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

private lemma liftGraph_connected_compl {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKConnected G k)
    (S : Finset (Option (Fin n))) (hS : S.card ≤ k) :
    ((liftGraph G).induce (S : Set (Option (Fin n)))ᶜ).Connected := by
  classical
  by_cases hnone : none ∈ S
  · let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => some i ∈ S)
    have hS0_card : S0.card < k := by
      have hinj : S0.image some ⊆ S.erase none := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact Finset.mem_erase.mpr ⟨Option.some_ne_none i, (Finset.mem_filter.mp hi).2⟩
      have h1 : S0.card = (S0.image some).card := (Finset.card_image_of_injective _ (Option.some_injective (Fin n))).symm
      have h2 := Finset.card_le_card hinj
      rw [Finset.card_erase_of_mem hnone] at h2
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨none, hnone⟩
      omega
    have hconn0 := hG.2 S0 hS0_card
    have hne : Nonempty ↥((S : Set (Option (Fin n)))ᶜ) := by
      obtain ⟨⟨v, hv⟩⟩ := hconn0.nonempty
      refine ⟨⟨some v, fun hs => hv ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs⟩
    refine ⟨fun x y => ?_⟩
    rcases x with ⟨_ | u, hu⟩
    · exact (hu hnone).elim
    · rcases y with ⟨_ | v, hv⟩
      · exact (hv hnone).elim
      · have hu0 : u ∉ S0 := fun h => hu (Finset.mem_filter.mp h).2
        have hv0 : v ∉ S0 := fun h => hv (Finset.mem_filter.mp h).2
        obtain ⟨w⟩ := hconn0.preconnected ⟨u, hu0⟩ ⟨v, hv0⟩
        let f : G.induce (S0 : Set (Fin n))ᶜ →g (liftGraph G).induce (S : Set (Option (Fin n)))ᶜ :=
          ⟨fun a => ⟨some a.1, fun hs => a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩,
           fun hab => hab⟩
        exact ⟨w.map f⟩
  · have hne : Nonempty ↥((S : Set (Option (Fin n)))ᶜ) := ⟨⟨none, hnone⟩⟩
    refine ⟨fun x y => ?_⟩
    have hto : ∀ a : ↥((S : Set (Option (Fin n)))ᶜ),
        ((liftGraph G).induce (S : Set (Option (Fin n)))ᶜ).Reachable a ⟨none, hnone⟩ := by
      rintro ⟨_ | u, hu⟩
      · exact Reachable.refl _
      · exact Adj.reachable (by trivial)
    exact (hto x).trans (hto y).symm

private lemma liftPath_toCycle {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (hp : p.IsPath) (hlen : 1 ≤ p.length) :
    ∃ C : (liftGraph G).Walk none none,
      C.IsCycle ∧ C.length = p.length + 2 ∧
      C.support.toFinset = insert none (p.support.toFinset.image some) := by
  classical
  let f : G →g liftGraph G := ⟨some, fun h => h⟩
  let pm : (liftGraph G).Walk (some a) (some b) := p.map f
  have hpm_path : pm.IsPath := (Walk.isPath_map_iff_of_injective (Option.some_injective (Fin n))).mpr hp
  have hnone_not : (none : Option (Fin n)) ∉ pm.support := by
    intro h; rw [Walk.support_map, List.mem_map] at h
    obtain ⟨_, _, hc⟩ := h; cases hc
  have h_bn : (liftGraph G).Adj (some b) none := trivial
  have h_na : (liftGraph G).Adj none (some a) := trivial
  let q : (liftGraph G).Walk (some a) none := pm.concat h_bn
  have hq_path : q.IsPath := hpm_path.concat hnone_not h_bn
  let C : (liftGraph G).Walk none none := Walk.cons h_na q
  have hC_len : C.length = p.length + 2 := by
    dsimp only [C, q, pm]
    rw [Walk.length_cons, Walk.length_concat, Walk.length_map]
  have hC_cyc : C.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    dsimp only [C]; rw [Walk.tail_cons]; exact (isPath_copy_iff _ _).mpr hq_path
  have hC_supp : C.support.toFinset = insert none (p.support.toFinset.image some) := by
    ext x
    dsimp only [C, q, pm]
    rw [List.mem_toFinset, Walk.support_cons, Walk.support_concat, Walk.support_map]
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro (rfl | ⟨u, hu, rfl⟩ | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
  exact ⟨C, hC_cyc, hC_len, hC_supp⟩

private lemma unlift_path_aux {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Option (Fin n)} (w : (liftGraph G).Walk u v) (x y : Fin n),
      u = some x → v = some y → (none : Option (Fin n)) ∉ w.support →
      ∃ p : G.Walk x y, p.length = w.length ∧ p.support.map some = w.support := by
  intro u v w
  induction w with
  | nil =>
    intro x y hx hy _
    cases hx.symm.trans hy
    exact ⟨Walk.nil, rfl, by simp [hx]⟩
  | @cons u1 u2 u3 hadj rest ih =>
    intro x y hx hy hnone
    subst hx
    cases u2 with
    | none =>
      exfalso; apply hnone
      simp [Walk.support_cons]
    | some z =>
      have hnone' : none ∉ rest.support := fun h => hnone (List.mem_cons_of_mem _ h)
      obtain ⟨p', hp'_len, hp'_supp⟩ := ih z y rfl hy hnone'
      have hadj' : G.Adj x z := hadj
      exact ⟨Walk.cons hadj' p', by rw [Walk.length_cons, Walk.length_cons, hp'_len],
        by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp'_supp]⟩

private lemma unlift_path {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin n} (w : (liftGraph G).Walk (some x) (some y))
    (hnone : (none : Option (Fin n)) ∉ w.support) :
    ∃ p : G.Walk x y, p.length = w.length ∧ p.support.map some = w.support :=
  unlift_path_aux w x y rfl rfl hnone

private lemma liftGraph_cycle_le {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {p : G.Walk a b} (hp : IsLongestPath G p)
    (v : Option (Fin n)) (E : (liftGraph G).Walk v v) (hE : E.IsCycle) :
    E.length ≤ p.length + 2 := by
  by_cases hnone : (none : Option (Fin n)) ∈ E.support
  · let E' := E.rotate none hnone
    have hE' : E'.IsCycle := hE.rotate _
    have hE'_len : E'.length = E.length := Walk.length_rotate E none hnone
    have h3 : 3 ≤ E'.length := hE'.three_le_length
    cases hE'_eq : E' with
    | nil => rw [hE'_eq] at h3; simp at h3
    | @cons _ w1 _ h1 rest =>
      cases w1 with
      | none => exact absurd h1 ((liftGraph G).loopless.irrefl none)
      | some x =>
        have hrest_path : rest.IsPath := by
          have ht := hE'.isPath_tail
          rw [hE'_eq, Walk.tail_cons] at ht
          exact (isPath_copy_iff _ _).mp ht
        have hrest_pos : 2 ≤ rest.length := by
          rw [hE'_eq, Walk.length_cons] at h3; omega
        have hrest_ne : ¬ rest.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
        let q := rest.dropLast
        have hq_path : q.IsPath := hrest_path.dropLast
        have hq_len : q.length = rest.length - 1 := Walk.length_dropLast rest
        have hpen : rest.penultimate ≠ none := by
          intro hpn
          have h := rest.adj_penultimate hrest_ne
          rw [hpn] at h
          exact h
        cases hpen_eq : rest.penultimate with
        | none => exact absurd hpen_eq hpen
        | some y =>
          let q' : (liftGraph G).Walk (some x) (some y) := q.copy rfl hpen_eq
          have hq'_not_none : (none : Option (Fin n)) ∉ q'.support := by
            intro hmem
            rw [Walk.support_copy] at hmem
            have hnod := hrest_path.support_nodup
            rw [← Walk.support_dropLast_concat hrest_ne, List.nodup_append'] at hnod
            exact List.disjoint_left.mp hnod.2.2 hmem (List.mem_singleton_self none)
          obtain ⟨q0, hq0_len, hq0_supp⟩ := unlift_path q' hq'_not_none
          have hq0_path : q0.IsPath := by
            rw [Walk.isPath_def]
            have hnod : (q0.support.map some).Nodup := by
              rw [hq0_supp, Walk.support_copy]; exact hq_path.support_nodup
            exact List.Nodup.of_map some hnod
          have hle := hp.2 x y q0 hq0_path
          have hlen_calc : q0.length = E.length - 2 := by
            rw [hq0_len, Walk.length_copy, hq_len]
            rw [hE'_eq, Walk.length_cons] at hE'_len
            omega
          omega
  · cases v with
    | none => exact absurd E.start_mem_support hnone
    | some x =>
      let q := E.dropLast
      have hq_path : q.IsPath := hE.isPath_dropLast
      have hq_not_none : none ∉ q.support := fun h => hnone (by
        rw [← Walk.support_dropLast_concat hE.not_nil]
        exact List.mem_append_left _ h)
      cases hpen : E.penultimate with
      | none =>
        have hm : E.penultimate ∈ E.support := by
          rw [← Walk.support_dropLast_concat hE.not_nil]
          exact List.mem_append_left _ E.dropLast.end_mem_support
        exact absurd (hpen ▸ hm) hnone
      | some y =>
        let q' : (liftGraph G).Walk (some x) (some y) := q.copy rfl hpen
        have hq'_not_none : none ∉ q'.support := by rw [Walk.support_copy]; exact hq_not_none
        obtain ⟨q0, hq0_len, hq0_supp⟩ := unlift_path q' hq'_not_none
        have hq0_path : q0.IsPath := by
          rw [Walk.isPath_def]
          have hnod : (q0.support.map some).Nodup := by
            rw [hq0_supp, Walk.support_copy]; exact hq_path.support_nodup
          exact List.Nodup.of_map some hnod
        have hle := hp.2 x y q0 hq0_path
        have hlen_calc : q0.length = E.length - 1 := by
          rw [hq0_len, Walk.length_copy, Walk.length_dropLast]
        have h3 := hE.three_le_length
        omega

private lemma path_meeting_self {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {a b c d : Fin n} {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath G p) (hq : IsLongestPath G q) :
    ∃ v, v ∈ p.support ∧ v ∈ q.support := by
  classical
  by_contra hn
  have hsep (v) : v ∈ p.support → v ∈ q.support → False := fun hp' hq' => hn ⟨v, hp', hq'⟩
  let HasBridge (L : ℕ) := ∃ x ∈ p.support, ∃ y ∈ q.support, ∃ r : G.Walk x y,
    r.IsPath ∧ r.length = L
  have hBridge : ∃ L, HasBridge L := by
    obtain ⟨r, hr⟩ := hG.exists_isPath a c
    exact ⟨r.length, a, p.start_mem_support, c, q.start_mem_support, r, hr, rfl⟩
  obtain ⟨x, hx, y, hy, r, hr, hlen⟩ := Nat.find_spec hBridge
  have first (v) (hv : v ∈ r.support) (hv' : v ∈ p.support) : v = x := by
    by_contra hne
    have hMin := Nat.find_min' hBridge ⟨v, hv', y, hy, r.dropUntil v hv, hr.dropUntil hv, rfl⟩
    have := Walk.length_dropUntil_lt_length hv hne
    omega
  have last (v) (hv : v ∈ r.support) (hv' : v ∈ q.support) : v = y := by
    by_contra hne
    have hMin := Nat.find_min' hBridge ⟨x, hx, v, hv', r.takeUntil v hv, hr.takeUntil hv, rfl⟩
    have := Walk.length_takeUntil_lt_length hv hne
    omega
  have longHalf : ∀ {u v w : Fin n} (t : G.Walk u v), t.IsPath → w ∈ t.support →
      ∃ (s : Fin n) (h : G.Walk s w), h.IsPath ∧ h.support ⊆ t.support ∧ t.length ≤ 2 * h.length := by
    intro u v w t ht hw
    let l := t.takeUntil w hw
    let r' := t.dropUntil w hw
    have hlen' : l.length + r'.length = t.length := by
      rw [← Walk.length_append, t.take_spec hw]
    by_cases hcmp : r'.length ≤ l.length
    · exact ⟨u, l, ht.takeUntil hw, t.support_takeUntil_subset_support hw, by omega⟩
    · exact ⟨v, r'.reverse, (ht.dropUntil hw).reverse,
        fun z hz => t.support_dropUntil_subset_support hw (List.mem_reverse.mp (Walk.support_reverse r' ▸ hz)),
        by rw [Walk.length_reverse]; omega⟩
  have papp : ∀ {u v w : Fin n} {p1 : G.Walk u v} {p2 : G.Walk v w},
      p1.IsPath → p2.IsPath → (∀ z, z ∈ p1.support → z ∈ p2.support → z = v) → (p1.append p2).IsPath := by
    intro u v w p1 p2 hp1 hp2 hdis
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨hp1.support_nodup, hp2.support_nodup.tail, List.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
    have he := hdis z hz1 (List.mem_of_mem_tail hz2)
    have hnod := hp2.support_nodup
    rw [← p2.cons_tail_support, List.nodup_cons] at hnod
    exact hnod.1 (he ▸ hz2)
  obtain ⟨u, l, hl, hlsub, hlLen⟩ := longHalf p hp.1 hx
  obtain ⟨v, t, ht, htsub, htLen⟩ := longHalf q hq.1 hy
  have hlr : (l.append r).IsPath := papp hl hr (fun z hz hz' => first z hz' (hlsub hz))
  have hNew : ((l.append r).append t.reverse).IsPath := by
    refine papp hlr ht.reverse (fun z hz hz' => ?_)
    rw [Walk.support_reverse] at hz'
    have hzq := htsub (List.mem_reverse.mp hz')
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · exact (hsep z (hlsub hz) hzq).elim
    · exact last z hz hzq
  have hxy : x ≠ y := fun e => hsep y (e ▸ hx) hy
  have hrLen := Walk.not_nil_iff_lt_length.mp (r.not_nil_of_ne hxy)
  have hpq := hq.2 a b p hp.1
  have hMax := hp.2 u v _ hNew
  simp only [Walk.length_append, Walk.length_reverse] at hMax
  omega

/-! ## Section 6: Cycle Decomposition into `step1State` and `D_4` Canonicalization -/

private lemma getVert_take_le {V : Type*} {G' : SimpleGraph V} {u v : V}
    (w : G'.Walk u v) {m k : ℕ} (hm : m ≤ w.length) (hk : k ≤ m) :
    (w.take m).getVert k = w.getVert k := by
  have hk1 : k ≤ (w.take m).length := by rw [Walk.take_length]; omega
  rw [Walk.getVert_eq_support_getElem _ hk1, Walk.getVert_eq_support_getElem _ (hk.trans hm)]
  simp [Walk.support_take]

private lemma getVert_drop_eq {V : Type*} {G' : SimpleGraph V} {u v : V}
    (w : G'.Walk u v) : ∀ {i k : ℕ}, i ≤ w.length → (w.drop i).getVert k = w.getVert (i + k) := by
  induction w with
  | nil =>
    intro i k hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [Walk.drop_zero]
  | cons h p ih =>
    intro i k hi
    cases i with
    | zero => simp [Walk.drop_zero]
    | succ i' =>
      simp only [Walk.drop, Nat.succ_add, Walk.getVert_cons_succ]
      exact ih (by simp at hi; omega)

private lemma getVert_drop_take {V : Type*} {G' : SimpleGraph V} {u v : V}
    (w : G'.Walk u v) {i j k : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) (hk : k ≤ j - i) :
    ((w.drop i).take (j - i)).getVert k = w.getVert (i + k) := by
  have hm : j - i ≤ (w.drop i).length := by rw [Walk.drop_length]; omega
  rw [getVert_take_le (w.drop i) hm hk, getVert_drop_eq w (hij.trans hj)]

private lemma subwalk_of_cycle {V : Type*} {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) {i j : ℕ} (hij : i < j) (hj : j ≤ C.length)
    (hstrict : 0 < i ∨ j < C.length) :
    ∃ sw : G'.Walk (C.getVert i) (C.getVert j),
      sw.IsPath ∧ sw.length = j - i ∧
      (∀ z, z ∈ sw.support ↔ ∃ m, i ≤ m ∧ m ≤ j ∧ C.getVert m = z) := by
  by_cases hi0 : i = 0
  · subst hi0
    have hjL : j < C.length := hstrict.resolve_left (by omega)
    let raw := C.take j
    have hraw_len : raw.length = j := by simp only [raw, Walk.take_length]; omega
    let sw : G'.Walk (C.getVert 0) (C.getVert j) := raw.copy C.getVert_zero.symm rfl
    refine ⟨sw, isPath_copy (hC.isPath_take hjL) _ _, by simp [sw, hraw_len], fun z => ?_⟩
    rw [Walk.support_copy, Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk_eq, hk_le⟩
      rw [hraw_len] at hk_le
      refine ⟨k, Nat.zero_le k, hk_le, ?_⟩
      rw [← getVert_take_le C hj hk_le]; exact hk_eq
    · rintro ⟨m, _, hmj, hm_eq⟩
      refine ⟨m, ?_, by rw [hraw_len]; omega⟩
      rw [getVert_take_le C hj hmj]; exact hm_eq
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    let raw := (C.drop i).take (j - i)
    have hraw_len : raw.length = j - i := by
      simp only [raw, Walk.take_length, Walk.drop_length]; omega
    have hraw_path : raw.IsPath := (hC.isPath_drop hi_pos).take (j - i)
    have hend : (C.drop i).getVert (j - i) = C.getVert j := by
      rw [getVert_drop_eq C (hij.le.trans hj), Nat.add_sub_of_le hij.le]
    let sw : G'.Walk (C.getVert i) (C.getVert j) := raw.copy rfl hend
    refine ⟨sw, isPath_copy hraw_path _ _, by simp [sw, hraw_len], fun z => ?_⟩
    rw [Walk.support_copy, Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk_eq, hk_le⟩
      rw [hraw_len] at hk_le
      refine ⟨i + k, by omega, by omega, ?_⟩
      rw [← getVert_drop_take C hij.le hj hk_le]
      exact hk_eq
    · rintro ⟨m, hmi, hmj, hm_eq⟩
      refine ⟨m - i, ?_, by rw [hraw_len]; omega⟩
      rw [getVert_drop_take C hij.le hj (by omega), Nat.add_sub_of_le hmi]
      exact hm_eq

private lemma filter_range_sorted (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter P).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter P

private lemma pairwise_lt_getElem {l : List ℕ} (hp : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a < b) :
    l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hp a b ha hb hab

private lemma cycle_getVert_inj_range {V : Type*} {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
    (heq : C.getVert i = C.getVert j) : i = j :=
  hC.getVert_injOn' (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) heq

private lemma cycle_mem_support_iff_lt {V : Type*} {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) (z : V) :
    z ∈ C.support ↔ ∃ m < C.length, C.getVert m = z := by
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨m, hm_eq, hm_le⟩
    by_cases hlt : m < C.length
    · exact ⟨m, hlt, hm_eq⟩
    · have hmeq : m = C.length := by omega
      subst hmeq
      refine ⟨0, by have := hC.three_le_length; omega, ?_⟩
      simpa using hm_eq
  · rintro ⟨m, hlt, hm_eq⟩
    exact ⟨m, hm_eq, hlt.le⟩

private lemma cycle_X_indices {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) (X : Finset V)
    (hX_sub : ∀ x ∈ X, x ∈ C.support) (hu0 : u0 ∉ X) :
    let idx := (List.range C.length).filter (fun m => decide (C.getVert m ∈ X))
    idx.Pairwise (· < ·) ∧ idx.length = X.card ∧
    (∀ m ∈ idx, 0 < m ∧ m < C.length ∧ C.getVert m ∈ X) ∧
    (∀ x ∈ X, ∃ r < idx.length, C.getVert (idx.getD r 0) = x) := by
  intro idx
  have hpair : idx.Pairwise (· < ·) := filter_range_sorted C.length _
  have hnod : idx.Nodup := hpair.imp ne_of_lt
  have hmem : ∀ m, m ∈ idx ↔ m < C.length ∧ C.getVert m ∈ X := by
    intro m; simp [idx]
  have hprops : ∀ m ∈ idx, 0 < m ∧ m < C.length ∧ C.getVert m ∈ X := by
    intro m hm
    obtain ⟨hlt, hx⟩ := (hmem m).mp hm
    refine ⟨?_, hlt, hx⟩
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hx; exact hu0 hx
  have himg : idx.toFinset.image C.getVert = X := by
    ext z
    simp only [Finset.mem_image, List.mem_toFinset, hmem]
    constructor
    · rintro ⟨m, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hz
      obtain ⟨m, hm_lt, hm_eq⟩ := (cycle_mem_support_iff_lt C hC z).mp (hX_sub z hz)
      exact ⟨m, ⟨hm_lt, hm_eq.symm ▸ hz⟩, hm_eq⟩
  have hcard : idx.length = X.card := by
    rw [← himg, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnod]
    intro a ha b hb hab
    simp only [Finset.mem_coe, List.mem_toFinset, hmem] at ha hb
    exact cycle_getVert_inj_range C hC ha.1 hb.1 hab
  have hsurj : ∀ x ∈ X, ∃ r < idx.length, C.getVert (idx.getD r 0) = x := by
    intro x hx
    rw [← himg, Finset.mem_image] at hx
    obtain ⟨m, hm_mem, hm_eq⟩ := hx
    rw [List.mem_toFinset] at hm_mem
    obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hm_mem
    refine ⟨r, hr_lt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some, hr_eq, hm_eq]
  exact ⟨hpair, hcard, hprops, hsurj⟩

private lemma cycle_pts_decomp {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u0 : V}
    (C : G'.Walk u0 u0) (hC : C.IsCycle) (X : Finset V)
    (hX_sub : ∀ x ∈ X, x ∈ C.support) (hu0 : u0 ∉ X) (hX2 : 2 ≤ X.card) :
    let t := X.card
    let idx := (List.range C.length).filter (fun m => decide (C.getVert m ∈ X))
    let pts := 0 :: idx ++ [C.length]
    pts.length = t + 2 ∧
    pts.getD 0 0 = 0 ∧
    pts.getD (t + 1) 0 = C.length ∧
    (∀ r < t, pts.getD (r + 1) 0 = idx.getD r 0) ∧
    (∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0 ∧ pts.getD (i + 1) 0 ≤ C.length ∧
      (0 < pts.getD i 0 ∨ pts.getD (i + 1) 0 < C.length)) ∧
    (∑ i ∈ Finset.range (t + 1), (pts.getD (i + 1) 0 - pts.getD i 0) = C.length) := by
  intro t idx pts
  obtain ⟨hpair, hcard, hprops, _⟩ := cycle_X_indices C hC X hX_sub hu0
  change idx.Pairwise (· < ·) at hpair
  change idx.length = t at hcard
  change ∀ m ∈ idx, 0 < m ∧ m < C.length ∧ C.getVert m ∈ X at hprops
  have hplen : pts.length = t + 2 := by simp [pts, hcard]
  have hp0 : pts.getD 0 0 = 0 := by simp [pts]
  have hplast : pts.getD (t + 1) 0 = C.length := by
    have h1 : pts[t + 1]'(by omega) = C.length := by
      simp only [pts, List.cons_append]
      rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
      simp [hcard]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, h1]
  have hpmid : ∀ r < t, pts.getD (r + 1) 0 = idx.getD r 0 := by
    intro r hr
    have h1 : pts[r + 1]'(by omega) = idx[r]'(by omega) := by
      simp only [pts, List.cons_append]
      rw [List.getElem_cons_succ, List.getElem_append_left (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, h1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hstep : ∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0 ∧ pts.getD (i + 1) 0 ≤ C.length ∧
      (0 < pts.getD i 0 ∨ pts.getD (i + 1) 0 < C.length) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [hp0, hpmid 0 (by omega)]
      have hm := hprops (idx.getD 0 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem _)
      exact ⟨hm.1, hm.2.1.le, Or.inr hm.2.1⟩
    · by_cases hit : i = t
      · subst hit
        rw [hplast]
        have hidx_eq : t - 1 + 1 = t := by omega
        have hm := hprops (idx.getD (t - 1) 0) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _)
        have hpt_t : pts.getD t 0 = idx.getD (t - 1) 0 := by
          have := hpmid (t - 1) (by omega)
          rwa [hidx_eq] at this
        rw [hpt_t]
        exact ⟨hm.2.1, le_rfl, Or.inl hm.1⟩
      · have h1 : i - 1 < t := by omega
        have h2 : i < t := by omega
        have hp_i : pts.getD i 0 = idx.getD (i - 1) 0 := by
          have := hpmid (i - 1) h1
          rwa [show i - 1 + 1 = i by omega] at this
        have hp_i1 : pts.getD (i + 1) 0 = idx.getD i 0 := hpmid i h2
        rw [hp_i, hp_i1]
        have hlt : idx.getD (i - 1) 0 < idx.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact pairwise_lt_getElem hpair (by omega) (by omega) (by omega)
        have hm2 := hprops (idx.getD i 0) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _)
        exact ⟨hlt, hm2.2.1.le, Or.inr hm2.2.1⟩
  have htele : ∑ i ∈ Finset.range (t + 1), (pts.getD (i + 1) 0 - pts.getD i 0) = C.length := by
    have haux : ∀ m ≤ t + 1, ∑ i ∈ Finset.range m, (pts.getD (i + 1) 0 - pts.getD i 0) = pts.getD m 0 := by
      intro m hm
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact hp0.symm
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hk := (hstep k (by omega)).1
        omega
    rw [haux (t + 1) le_rfl, hplast]
  exact ⟨hplen, hp0, hplast, hpmid, hstep, htele⟩

private lemma find_shortest_bridge_step1 {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ}
    {x0 : V} (C D : G'.Walk x0 x0) (hC : C.IsCycle) (hD : D.IsCycle)
    (hCL : C.length = L) (hDL : D.length = L)
    (X : Finset V) (hX_eq : X = C.support.toFinset ∩ D.support.toFinset)
    (hXL : X.card < L) (hconn : (G'.induce (X : Set V)ᶜ).Connected) :
    ∃ (u0 v0 : V) (_ : u0 ∈ C.support) (_ : u0 ∉ X) (_ : v0 ∈ D.support) (_ : v0 ∉ X)
      (R0 : G'.Walk u0 v0),
      R0.IsPath ∧ 1 ≤ R0.length ∧ u0 ≠ v0 ∧
      (∀ w ∈ R0.support, w ∉ X) ∧
      (∀ w ∈ R0.support, w ≠ u0 → w ∉ C.support) ∧
      (∀ w ∈ R0.support, w ≠ v0 → w ∉ D.support) := by
  classical
  have hC_card : C.support.toFinset.card = L := by
    rw [← hCL]
    have hnod : C.dropLast.support.Nodup := hC.isPath_dropLast.support_nodup
    have hset : C.support.toFinset = C.dropLast.support.toFinset := by
      ext z; simp only [List.mem_toFinset]
      rw [← Walk.support_dropLast_concat hC.not_nil, List.mem_append, List.mem_singleton]
      exact ⟨fun h => by rcases h with h | rfl; exact h; exact C.dropLast.start_mem_support, fun h => Or.inl h⟩
    rw [hset, List.toFinset_card_of_nodup hnod, Walk.length_support, Walk.length_dropLast]
    have := hC.three_le_length; omega
  have hD_card : D.support.toFinset.card = L := by
    rw [← hDL]
    have hnod : D.dropLast.support.Nodup := hD.isPath_dropLast.support_nodup
    have hset : D.support.toFinset = D.dropLast.support.toFinset := by
      ext z; simp only [List.mem_toFinset]
      rw [← Walk.support_dropLast_concat hD.not_nil, List.mem_append, List.mem_singleton]
      exact ⟨fun h => by rcases h with h | rfl; exact h; exact D.dropLast.start_mem_support, fun h => Or.inl h⟩
    rw [hset, List.toFinset_card_of_nodup hnod, Walk.length_support, Walk.length_dropLast]
    have := hD.three_le_length; omega
  have hC_out : ∃ u ∈ C.support, u ∉ X := by
    obtain ⟨u, huC, huX⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : X.card < C.support.toFinset.card)
    exact ⟨u, List.mem_toFinset.mp huC, huX⟩
  have hD_out : ∃ v ∈ D.support, v ∉ X := by
    obtain ⟨v, hvD, hvX⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : X.card < D.support.toFinset.card)
    exact ⟨v, List.mem_toFinset.mp hvD, hvX⟩
  let HasB (len : ℕ) : Prop :=
    ∃ u ∈ C.support, u ∉ X ∧ ∃ v ∈ D.support, v ∉ X ∧
      ∃ R : G'.Walk u v, R.IsPath ∧ R.length = len ∧ ∀ w ∈ R.support, w ∉ X
  have hB : ∃ len, HasB len := by
    obtain ⟨u, huC, huX⟩ := hC_out
    obtain ⟨v, hvD, hvX⟩ := hD_out
    obtain ⟨r, hr⟩ := hconn.exists_isPath ⟨u, huX⟩ ⟨v, hvX⟩
    let R := r.map (Embedding.induce (X : Set V)ᶜ).toHom
    refine ⟨R.length, u, huC, huX, v, hvD, hvX, R,
      (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hr, rfl, fun w hw => ?_⟩
    have hw' : w ∈ (r.map (Embedding.induce (X : Set V)ᶜ).toHom).support := hw
    rw [Walk.support_map, List.mem_map] at hw'
    obtain ⟨⟨w', hw''⟩, _, rfl⟩ := hw'; exact hw''
  obtain ⟨u0, hu0C, hu0X, v0, hv0D, hv0X, R0, hR0_path, hR0_len, hR0_notX⟩ := Nat.find_spec hB
  have hu0_ne_v0 : u0 ≠ v0 := by
    intro h; subst h
    exact hu0X (by rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; exact ⟨hu0C, hv0D⟩)
  have hR0_pos : 1 ≤ R0.length := Walk.not_nil_iff_lt_length.mp (R0.not_nil_of_ne hu0_ne_v0)
  have hR0_int_notC : ∀ w ∈ R0.support, w ≠ u0 → w ∉ C.support := by
    intro w hw hwu hwC
    have hshort : HasB (R0.dropUntil w hw).length :=
      ⟨w, hwC, hR0_notX w hw, v0, hv0D, hv0X, R0.dropUntil w hw, hR0_path.dropUntil hw, rfl,
        fun t ht => hR0_notX t (R0.support_dropUntil_subset_support hw ht)⟩
    have := Nat.find_min' hB hshort
    have := Walk.length_dropUntil_lt_length hw hwu
    omega
  have hR0_int_notD : ∀ w ∈ R0.support, w ≠ v0 → w ∉ D.support := by
    intro w hw hwv hwD
    have hshort : HasB (R0.takeUntil w hw).length :=
      ⟨u0, hu0C, hu0X, w, hwD, hR0_notX w hw, R0.takeUntil w hw, hR0_path.takeUntil hw, rfl,
        fun t ht => hR0_notX t (R0.support_takeUntil_subset_support hw ht)⟩
    have := Nat.find_min' hB hshort
    have := Walk.length_takeUntil_lt_length hw hwv
    omega
  exact ⟨u0, v0, hu0C, hu0X, hv0D, hv0X, R0, hR0_path, hR0_pos, hu0_ne_v0, hR0_notX, hR0_int_notC, hR0_int_notD⟩

private lemma open_arc_notX {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {u0 : V}
    (C' : G'.Walk u0 u0) (hC' : C'.IsCycle) (X : Finset V)
    (hX_sub : ∀ x ∈ X, x ∈ C'.support) (hu0X : u0 ∉ X) (hX2 : 2 ≤ X.card)
    (i : ℕ) (hi : i < X.card + 1) (m : ℕ)
    (hm1 : (0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]).getD i 0 < m)
    (hm2 : m < (0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]).getD (i + 1) 0) :
    C'.getVert m ∉ X := by
  set t := X.card
  set idx := (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X))
  set pts := 0 :: idx ++ [C'.length]
  obtain ⟨hpair, hidxlen, _, _⟩ := cycle_X_indices C' hC' X hX_sub hu0X
  change idx.Pairwise (· < ·) at hpair
  change idx.length = t at hidxlen
  obtain ⟨_, _, _, hpts_mid, hpts_step, _⟩ := cycle_pts_decomp C' hC' X hX_sub hu0X hX2
  change ∀ r < t, pts.getD (r + 1) 0 = idx.getD r 0 at hpts_mid
  change ∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0 ∧ pts.getD (i + 1) 0 ≤ C'.length ∧
    (0 < pts.getD i 0 ∨ pts.getD (i + 1) 0 < C'.length) at hpts_step
  intro hX
  have hlt : m < C'.length := lt_of_lt_of_le hm2 (hpts_step i (by omega)).2.1
  have hm_in : m ∈ idx := by simp [idx, hlt, hX]
  obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hm_in
  have hr_pts : pts.getD (r + 1) 0 = m := by
    rw [hpts_mid r (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt,
      Option.getD_some, hr_eq]
  by_cases hri : r + 1 ≤ i
  · have hle : pts.getD (r + 1) 0 ≤ pts.getD i 0 := by
      by_cases heq : r + 1 = i
      · rw [heq]
      · have hi1 : i - 1 < t := by omega
        have hpi : pts.getD i 0 = idx.getD (i - 1) 0 := by
          have := hpts_mid (i - 1) hi1; rwa [show i - 1 + 1 = i by omega] at this
        rw [hr_pts, hpi, ← hr_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact (pairwise_lt_getElem hpair hr_lt (by omega) (by omega)).le
    omega
  · have hge : pts.getD (i + 1) 0 ≤ pts.getD (r + 1) 0 := by
      by_cases heq : i + 1 = r + 1
      · rw [heq]
      · rw [hr_pts, hpts_mid i (by omega), ← hr_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact (pairwise_lt_getElem hpair (by omega) hr_lt (by omega)).le
    omega

private lemma pts_mono_of_step (pts : List ℕ) (t : ℕ)
    (hstep : ∀ i ≤ t, pts.getD i 0 < pts.getD (i + 1) 0) :
    ∀ a b, a ≤ b → b ≤ t + 1 → pts.getD a 0 ≤ pts.getD b 0 := by
  intro a b hab hb
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact (ih hak (by omega)).trans (hstep k (by omega)).le
    · have hak1 : a = k + 1 := by omega
      subst hak1
      exact le_rfl

private lemma step1State_edges_len (t : ℕ) (perm : List ℕ) :
    (step1State t perm).edges.length = 2 * (t + 1) + 1 := by
  simp [step1State]; omega

private lemma step1State_edges_spec (t : ℕ) (perm : List ℕ) :
    let K := t + 1
    let dVert (j : ℕ) : ℕ :=
      if j == 0 then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1
    ∀ e (he : e < (step1State t perm).edges.length),
      (e < K ∧ (step1State t perm).edges[e] = (e, (e + 1) % K, 0)) ∨
      (K ≤ e ∧ e < 2 * K ∧ (step1State t perm).edges[e] = (dVert (e - K), dVert ((e - K + 1) % K), 1)) ∨
      (e = 2 * K ∧ (step1State t perm).edges[e] = (0, K, 2)) := by
  intro K dVert e he
  have hlen := step1State_edges_len t perm
  by_cases h1 : e < K
  · left; refine ⟨h1, ?_⟩
    simp only [step1State, K]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · by_cases h2 : e < 2 * K
    · right; left; refine ⟨by omega, h2, ?_⟩
      simp only [step1State, K]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp [dVert, K]
    · have h3 : e = 2 * K := by omega
      right; right; refine ⟨h3, ?_⟩
      subst h3
      simp only [step1State, K]
      rw [List.getElem_append_right (by simp; omega)]
      simp

private lemma step1State_filter_C (t : ℕ) (perm : List ℕ) :
    (Finset.range (step1State t perm).edges.length).filter
      (fun e => ((step1State t perm).edges.getD e (0,0,2)).2.2 == 0) = Finset.range (t + 1) := by
  have hlen := step1State_edges_len t perm
  have hspec := step1State_edges_spec t perm
  ext e
  simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨he, htag⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some] at htag
    rcases hspec e he with ⟨h1, _⟩ | ⟨_, _, hv⟩ | ⟨_, hv⟩
    · exact h1
    · rw [hv] at htag; simp at htag
    · rw [hv] at htag; simp at htag
  · intro he
    have he' : e < (step1State t perm).edges.length := by rw [hlen]; omega
    refine ⟨he', ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
    rcases hspec e he' with ⟨_, hv⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
    · rw [hv]
    · omega
    · omega

private lemma step1State_filter_D (t : ℕ) (perm : List ℕ) :
    (Finset.range (step1State t perm).edges.length).filter
      (fun e => ((step1State t perm).edges.getD e (0,0,2)).2.2 == 1) =
    (Finset.range (t + 1)).image (· + (t + 1)) := by
  have hlen := step1State_edges_len t perm
  have hspec := step1State_edges_spec t perm
  ext e
  simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq, Finset.mem_image]
  constructor
  · rintro ⟨he, htag⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some] at htag
    rcases hspec e he with ⟨_, hv⟩ | ⟨h1, h2, _⟩ | ⟨_, hv⟩
    · rw [hv] at htag; simp at htag
    · exact ⟨e - (t + 1), by omega, by omega⟩
    · rw [hv] at htag; simp at htag
  · rintro ⟨j, hj, rfl⟩
    have he' : j + (t + 1) < (step1State t perm).edges.length := by rw [hlen]; omega
    refine ⟨he', ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
    rcases hspec (j + (t + 1)) he' with ⟨h, _⟩ | ⟨_, _, hv⟩ | ⟨h, _⟩
    · omega
    · rw [hv]
    · omega

private lemma step1State_edge_part (t : ℕ) (perm : List ℕ) :
    (∀ e ∈ (step1State t perm).untouched, e < (step1State t perm).edges.length) ∧
    (∀ e ∈ (step1State t perm).redges, e < (step1State t perm).edges.length) ∧
    (∀ e ∈ (step1State t perm).untouched, e ∉ (step1State t perm).redges) ∧
    (∀ e < (step1State t perm).edges.length, e ∈ (step1State t perm).untouched ∨ e ∈ (step1State t perm).redges) := by
  have hlen := step1State_edges_len t perm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at he
    rw [hlen]; rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  · intro e he
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [hlen]; rcases he with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro e he hre
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at he
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hre
    rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hre with h | h | h | h | h <;> omega
  · intro e he
    rw [hlen] at he
    by_cases h0 : e = 0 ∨ e = t ∨ e = t + 1 ∨ e = (t + 1) + t ∨ e = 2 * (t + 1)
    · right; rcases h0 with h | h | h | h | h <;> (rw [h]; simp [step1State])
    · left
      simp only [step1State, List.mem_append, List.mem_map, List.mem_range]
      by_cases hlt : e < t + 1
      · left; exact ⟨e - 1, by omega, by omega⟩
      · right; exact ⟨e - (t + 2), by omega, by omega⟩

private lemma step1_perm_and_phi {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {u0 v0 : V} (C' : G'.Walk u0 u0) (D' : G'.Walk v0 v0)
    (hC'_cyc : C'.IsCycle) (hD'_cyc : D'.IsCycle)
    (X : Finset V) (hX_sub_C' : ∀ x ∈ X, x ∈ C'.support) (hX_sub_D' : ∀ x ∈ X, x ∈ D'.support)
    (hX2 : 2 ≤ X.card) (hu0X : u0 ∉ X) (hv0X : v0 ∉ X) (hu0_ne_v0 : u0 ≠ v0) :
    let t := X.card
    let K := t + 1
    let ptsC := 0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]
    let ptsD := 0 :: (List.range D'.length).filter (fun m => decide (D'.getVert m ∈ X)) ++ [D'.length]
    ∃ (perm : List ℕ) (phi : ℕ → V),
      perm.length = t ∧
      (∀ j, 1 ≤ j → j ≤ t → j ∈ perm) ∧
      phi 0 = u0 ∧ phi K = v0 ∧
      (∀ i, 1 ≤ i → i ≤ t → phi i ∈ X) ∧
      (∀ i ≤ t + 1, phi (i % K) = C'.getVert (ptsC.getD i 0)) ∧
      (∀ j ≤ t + 1,
        phi (if (j % K == 0) then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j % K) + 1) =
          D'.getVert (ptsD.getD j 0)) ∧
      (∀ j < K,
        (if (j == 0) then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1) < K + 1) ∧
      (∀ i < K + 1, ∀ j < K + 1, phi i = phi j → i = j) := by
  intro t K ptsC ptsD
  set idxC := (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X))
  set idxD := (List.range D'.length).filter (fun m => decide (D'.getVert m ∈ X))
  obtain ⟨hC_pair, hC_idxlen, hC_props, hC_surj⟩ := cycle_X_indices C' hC'_cyc X hX_sub_C' hu0X
  obtain ⟨hD_pair, hD_idxlen, hD_props, hD_surj⟩ := cycle_X_indices D' hD'_cyc X hX_sub_D' hv0X
  change idxC.Pairwise (· < ·) at hC_pair
  change idxC.length = t at hC_idxlen
  change ∀ m ∈ idxC, 0 < m ∧ m < C'.length ∧ C'.getVert m ∈ X at hC_props
  change ∀ x ∈ X, ∃ r < idxC.length, C'.getVert (idxC.getD r 0) = x at hC_surj
  change idxD.Pairwise (· < ·) at hD_pair
  change idxD.length = t at hD_idxlen
  change ∀ m ∈ idxD, 0 < m ∧ m < D'.length ∧ D'.getVert m ∈ X at hD_props
  change ∀ x ∈ X, ∃ r < idxD.length, D'.getVert (idxD.getD r 0) = x at hD_surj
  obtain ⟨_, hptsC_0, hptsC_last, hptsC_mid, _, _⟩ :=
    cycle_pts_decomp C' hC'_cyc X hX_sub_C' hu0X hX2
  obtain ⟨_, hptsD_0, hptsD_last, hptsD_mid, _, _⟩ :=
    cycle_pts_decomp D' hD'_cyc X hX_sub_D' hv0X hX2
  change ptsC.getD 0 0 = 0 at hptsC_0
  change ptsC.getD (t + 1) 0 = C'.length at hptsC_last
  change ∀ r < t, ptsC.getD (r + 1) 0 = idxC.getD r 0 at hptsC_mid
  change ptsD.getD 0 0 = 0 at hptsD_0
  change ptsD.getD (t + 1) 0 = D'.length at hptsD_last
  change ∀ r < t, ptsD.getD (r + 1) 0 = idxD.getD r 0 at hptsD_mid
  let idxC_at (i : ℕ) : ℕ := idxC.getD i 0
  let idxD_at (j : ℕ) : ℕ := idxD.getD j 0
  have hidxC_mem : ∀ i < t, idxC_at i ∈ idxC := fun i hi => by
    dsimp only [idxC_at]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hidxD_mem : ∀ j < t, idxD_at j ∈ idxD := fun j hj => by
    dsimp only [idxD_at]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hC_inX : ∀ i < t, C'.getVert (idxC_at i) ∈ X := fun i hi => (hC_props _ (hidxC_mem i hi)).2.2
  have hD_inX : ∀ j < t, D'.getVert (idxD_at j) ∈ X := fun j hj => (hD_props _ (hidxD_mem j hj)).2.2
  have hC_inj : ∀ i₁ < t, ∀ i₂ < t, C'.getVert (idxC_at i₁) = C'.getVert (idxC_at i₂) → i₁ = i₂ := by
    intro i₁ h₁ i₂ h₂ heq
    have hi_eq : idxC_at i₁ = idxC_at i₂ :=
      cycle_getVert_inj_range C' hC'_cyc (hC_props _ (hidxC_mem i₁ h₁)).2.1
        (hC_props _ (hidxC_mem i₂ h₂)).2.1 heq
    have hnod : idxC.Nodup := hC_pair.imp ne_of_lt
    dsimp only [idxC_at] at hi_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hi_eq
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂, by omega⟩) hi_eq)
  have hD_inj : ∀ j₁ < t, ∀ j₂ < t, D'.getVert (idxD_at j₁) = D'.getVert (idxD_at j₂) → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ heq
    have hj_eq : idxD_at j₁ = idxD_at j₂ :=
      cycle_getVert_inj_range D' hD'_cyc (hD_props _ (hidxD_mem j₁ h₁)).2.1
        (hD_props _ (hidxD_mem j₂ h₂)).2.1 heq
    have hnod : idxD.Nodup := hD_pair.imp ne_of_lt
    dsimp only [idxD_at] at hj_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hj_eq
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨j₁, by omega⟩) (a₂ := ⟨j₂, by omega⟩) hj_eq)
  let perm : List ℕ := (List.range t).map fun i =>
    (List.range t).findIdx (fun j => decide (D'.getVert (idxD_at j) = C'.getVert (idxC_at i))) + 1
  have hperm_len : perm.length = t := by simp [perm]
  have hperm_val : ∀ i < t, ∃ j < t, perm.getD i 0 = j + 1 ∧ D'.getVert (idxD_at j) = C'.getVert (idxC_at i) := by
    intro i hi
    obtain ⟨j, hj_lt, hj_eq⟩ := hD_surj _ (hC_inX i hi)
    have hj_lt' : j < t := by omega
    have hex : ∃ x ∈ List.range t, decide (D'.getVert (idxD_at x) = C'.getVert (idxC_at i)) = true :=
      ⟨j, List.mem_range.mpr hj_lt', decide_eq_true hj_eq⟩
    set r := (List.range t).findIdx (fun j => decide (D'.getVert (idxD_at j) = C'.getVert (idxC_at i)))
    have hr_lt : r < (List.range t).length := List.findIdx_lt_length.mpr hex
    have hr_pred := List.findIdx_getElem (w := hr_lt)
    simp only [List.length_range, List.getElem_range, decide_eq_true_eq] at hr_lt hr_pred
    refine ⟨r, hr_lt, ?_, hr_pred⟩
    simp only [perm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, r]
  have hperm_surj : ∀ j, 1 ≤ j → j ≤ t → j ∈ perm := by
    intro j hj1 hjt
    obtain ⟨i, hi_lt, hi_eq⟩ := hC_surj (D'.getVert (idxD_at (j - 1))) (hD_inX (j - 1) (by omega))
    have hi_lt' : i < t := by omega
    obtain ⟨r, hr_lt, hr_perm, hr_eq⟩ := hperm_val i hi_lt'
    have hreq : r = j - 1 := hD_inj r hr_lt (j - 1) (by omega) (hr_eq.trans hi_eq)
    have hpe : perm[i]'(by omega) = j := by
      have h1 : perm.getD i 0 = perm[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      omega
    rw [← hpe]
    exact List.getElem_mem _
  let phi : ℕ → V := fun i =>
    if i = 0 then u0
    else if i ≤ t then C'.getVert (idxC_at (i - 1))
    else v0
  have hphi_0 : phi 0 = u0 := by simp [phi]
  have hphi_K : phi K = v0 := by simp [phi, K]
  have hphi_mid : ∀ i, 1 ≤ i → i ≤ t → phi i = C'.getVert (idxC_at (i - 1)) := fun i h1 h2 => by
    simp [phi, show i ≠ 0 by omega, h2]
  have hphi_inX : ∀ i, 1 ≤ i → i ≤ t → phi i ∈ X := fun i h1 h2 => by
    rw [hphi_mid i h1 h2]; exact hC_inX (i - 1) (by omega)
  have hphi_Cpts : ∀ i ≤ t + 1, phi (i % K) = C'.getVert (ptsC.getD i 0) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [Nat.zero_mod, hphi_0, hptsC_0, Walk.getVert_zero]
    · by_cases hiK : i = K
      · subst hiK; rw [Nat.mod_self, hphi_0, hptsC_last, Walk.getVert_length]
      · have hmod : i % K = i := Nat.mod_eq_of_lt (by omega)
        rw [hmod, hphi_mid i (by omega) (by omega)]
        have := hptsC_mid (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        rw [this]
  let dVert (j : ℕ) : ℕ :=
    if j == 0 then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1
  have hdVert_pos : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ dVert j ∧ dVert j ≤ t := by
    intro j hj1 hjt
    have h0 : (j == 0) = false := beq_false_of_ne (by omega)
    have hmem := hperm_surj j hj1 hjt
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    have hex : ∃ x ∈ List.range t, (perm.getD x 0 == j) = true := by
      refine ⟨idx, List.mem_range.mpr (by omega), ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq, beq_self_eq_true]
    have hlt := List.findIdx_lt_length.mpr hex
    simp only [List.length_range] at hlt
    simp only [dVert, h0, Bool.false_eq_true, ↓reduceIte]
    omega
  have hdVert_lt : ∀ j < K, dVert j < K + 1 := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp [dVert]
    · have hp := hdVert_pos j (by omega) (by omega)
      omega
  have hphi_Dpts : ∀ j ≤ t + 1, phi (dVert (j % K)) = D'.getVert (ptsD.getD j 0) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [Nat.zero_mod]; simp only [dVert, beq_self_eq_true, ↓reduceIte]; rw [hphi_K, hptsD_0, Walk.getVert_zero]
    · by_cases hjK : j = K
      · subst hjK; rw [Nat.mod_self]; simp only [dVert, beq_self_eq_true, ↓reduceIte]; rw [hphi_K, hptsD_last, Walk.getVert_length]
      · have hmod : j % K = j := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hpos := hdVert_pos j (by omega) (by omega)
        rw [hphi_mid (dVert j) hpos.1 hpos.2]
        have h0 : (j == 0) = false := beq_false_of_ne (by omega)
        set r := (List.range t).findIdx (fun idx => perm.getD idx 0 == j)
        have hdr : dVert j = r + 1 := by dsimp only [dVert, r]; rw [h0]; rfl
        rw [hdr, Nat.add_sub_cancel]
        have hr_lt : r < t := by omega
        have hr_pred : (perm.getD r 0 == j) = true := by
          have hr_len : r < (List.range t).length := by simp [hr_lt]
          have hp := List.findIdx_getElem (xs := List.range t)
            (p := fun idx => perm.getD idx 0 == j) (w := hr_len)
          rw [List.getElem_range] at hp
          exact hp
        simp only [beq_iff_eq] at hr_pred
        obtain ⟨j', hj'_lt, hj'_perm, hj'_eq⟩ := hperm_val r hr_lt
        have hj'_eq_j : j' = j - 1 := by omega
        rw [hj'_eq_j] at hj'_eq
        have hpt := hptsD_mid (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at hpt
        rw [hpt, ← hj'_eq]
  have hphi_inj : ∀ i < K + 1, ∀ j < K + 1, phi i = phi j → i = j := by
    intro i hi j hj hij
    by_cases hi0 : i = 0 <;> by_cases hiK : i = K <;> by_cases hj0 : j = 0 <;> by_cases hjK : j = K
    all_goals try omega
    · rw [hi0, hjK, hphi_0, hphi_K] at hij; exact absurd hij hu0_ne_v0
    · rw [hi0, hphi_0, hphi_mid j (by omega) (by omega)] at hij
      exact absurd (hij ▸ hC_inX (j - 1) (by omega)) hu0X
    · rw [hiK, hj0, hphi_K, hphi_0] at hij; exact absurd hij.symm hu0_ne_v0
    · rw [hiK, hphi_K, hphi_mid j (by omega) (by omega)] at hij
      exact absurd (hij ▸ hC_inX (j - 1) (by omega)) hv0X
    · rw [hj0, hphi_0, hphi_mid i (by omega) (by omega)] at hij
      exact absurd (hij.symm ▸ hC_inX (i - 1) (by omega)) hu0X
    · rw [hjK, hphi_K, hphi_mid i (by omega) (by omega)] at hij
      exact absurd (hij.symm ▸ hC_inX (i - 1) (by omega)) hv0X
    · rw [hphi_mid i (by omega) (by omega), hphi_mid j (by omega) (by omega)] at hij
      have := hC_inj (i - 1) (by omega) (j - 1) (by omega) hij
      omega
  exact ⟨perm, phi, hperm_len, hperm_surj, hphi_0, hphi_K, hphi_inX, hphi_Cpts, hphi_Dpts, hdVert_lt, hphi_inj⟩

private lemma build_step1_from_rotated {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ}
    {u0 v0 : V} (C' : G'.Walk u0 u0) (D' : G'.Walk v0 v0)
    (hC'_cyc : C'.IsCycle) (hD'_cyc : D'.IsCycle)
    (hC'_len : C'.length = L) (hD'_len : D'.length = L)
    (X : Finset V) (hX_eq : X = C'.support.toFinset ∩ D'.support.toFinset)
    (hX2 : 2 ≤ X.card) (hu0X : u0 ∉ X) (hv0X : v0 ∉ X) (hu0_ne_v0 : u0 ≠ v0)
    (R0 : G'.Walk u0 v0) (hR0_path : R0.IsPath) (hR0_pos : 1 ≤ R0.length)
    (hR0_notX : ∀ w ∈ R0.support, w ∉ X)
    (hR0_int_notC : ∀ w ∈ R0.support, w ≠ u0 → w ∉ C'.support)
    (hR0_int_notD : ∀ w ∈ R0.support, w ≠ v0 → w ∉ D'.support) :
    ∃ perm : List ℕ, perm.length = X.card ∧
      (∀ j, 1 ≤ j → j ≤ X.card → j ∈ perm) ∧
      Nonempty (Realization G' L X (step1State X.card perm)) := by
  have hX_sub_C' : ∀ x ∈ X, x ∈ C'.support := fun x hx => by
    rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hx; exact hx.1
  have hX_sub_D' : ∀ x ∈ X, x ∈ D'.support := fun x hx => by
    rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hx; exact hx.2
  let t := X.card
  let K := t + 1
  let ptsC := 0 :: (List.range C'.length).filter (fun m => decide (C'.getVert m ∈ X)) ++ [C'.length]
  let ptsD := 0 :: (List.range D'.length).filter (fun m => decide (D'.getVert m ∈ X)) ++ [D'.length]
  obtain ⟨_, _, _, _, hptsC_step, hptsC_sum⟩ :=
    cycle_pts_decomp C' hC'_cyc X hX_sub_C' hu0X hX2
  obtain ⟨_, _, _, _, hptsD_step, hptsD_sum⟩ :=
    cycle_pts_decomp D' hD'_cyc X hX_sub_D' hv0X hX2
  obtain ⟨perm, phi, hperm_len, hperm_surj, hphi_0, hphi_K, hphi_inX, hphi_Cpts, hphi_Dpts, hdVert_lt, hphi_inj⟩ :=
    step1_perm_and_phi C' D' hC'_cyc hD'_cyc X hX_sub_C' hX_sub_D' hX2 hu0X hv0X hu0_ne_v0
  let dVert (j : ℕ) : ℕ :=
    if j == 0 then K else (List.range t).findIdx (fun idx => perm.getD idx 0 == j) + 1
  change ∀ i ≤ t, ptsC.getD i 0 < ptsC.getD (i + 1) 0 ∧ ptsC.getD (i + 1) 0 ≤ C'.length ∧
    (0 < ptsC.getD i 0 ∨ ptsC.getD (i + 1) 0 < C'.length) at hptsC_step
  change ∑ i ∈ Finset.range (t + 1), (ptsC.getD (i + 1) 0 - ptsC.getD i 0) = C'.length at hptsC_sum
  change ∀ i ≤ t, ptsD.getD i 0 < ptsD.getD (i + 1) 0 ∧ ptsD.getD (i + 1) 0 ≤ D'.length ∧
    (0 < ptsD.getD i 0 ∨ ptsD.getD (i + 1) 0 < D'.length) at hptsD_step
  change ∑ i ∈ Finset.range (t + 1), (ptsD.getD (i + 1) 0 - ptsD.getD i 0) = D'.length at hptsD_sum
  change ∀ i ≤ t + 1, phi (i % K) = C'.getVert (ptsC.getD i 0) at hphi_Cpts
  change ∀ j ≤ t + 1, phi (dVert (j % K)) = D'.getVert (ptsD.getD j 0) at hphi_Dpts
  change ∀ j < K, dVert j < K + 1 at hdVert_lt
  -- Build the realized paths for step1State t perm
  let st := step1State t perm
  have hst_nv : st.nv = K + 1 := rfl
  have hst_len : st.edges.length = 2 * K + 1 := step1State_edges_len t perm
  have hst_edge : ∀ e (he : e < st.edges.length),
      (e < K ∧ st.edges[e] = (e, (e + 1) % K, 0)) ∨
      (K ≤ e ∧ e < 2 * K ∧ st.edges[e] = (dVert (e - K), dVert ((e - K + 1) % K), 1)) ∨
      (e = 2 * K ∧ st.edges[e] = (0, K, 2)) :=
    step1State_edges_spec t perm
  have hedges_wf : ∀ e (he : e < st.edges.length),
      (st.edges[e]).1 < st.nv ∧ (st.edges[e]).2.1 < st.nv ∧ (st.edges[e]).1 ≠ (st.edges[e]).2.1 := by
    intro e he
    rcases hst_edge e he with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨_, hv⟩
    · rw [hv, hst_nv]; dsimp
      refine ⟨by omega, (Nat.mod_lt _ (by omega)).trans (by omega), ?_⟩
      by_cases hlast : e + 1 = K
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hv, hst_nv]; dsimp
      have hlt1 := hdVert_lt (e - K) (by omega)
      have hlt2 := hdVert_lt ((e - K + 1) % K) (Nat.mod_lt _ (by omega))
      refine ⟨hlt1, hlt2, fun heq => ?_⟩
      have hphi_eq : phi (dVert (e - K)) = phi (dVert ((e - K + 1) % K)) := congrArg phi heq
      have ha1 := hphi_Dpts (e - K) (by omega)
      have ha2 := hphi_Dpts (e - K + 1) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at ha1
      rw [ha1, ha2] at hphi_eq
      have hst_d := hptsD_step (e - K) (by omega)
      rcases hst_d.2.2 with hpos_i | hlt2'
      · by_cases hlt2'' : ptsD.getD (e - K + 1) 0 < D'.length
        · have := cycle_getVert_inj_range D' hD'_cyc (by omega) hlt2'' hphi_eq; omega
        · have heqL : ptsD.getD (e - K + 1) 0 = D'.length := by omega
          rw [heqL] at hphi_eq
          have h0 : D'.getVert (ptsD.getD (e - K) 0) = D'.getVert 0 := by
            rw [Walk.getVert_length] at hphi_eq; rw [Walk.getVert_zero]; exact hphi_eq
          have := cycle_getVert_inj_range D' hD'_cyc (by omega) (by have := hD'_cyc.three_le_length; omega) h0
          omega
      · have := cycle_getVert_inj_range D' hD'_cyc (by omega) hlt2' hphi_eq
        omega
    · rw [hv, hst_nv]; dsimp; omega
  -- Choose subwalks for C and D edges
  have hswC : ∀ i (hi : i < K),
      ∃ sw : G'.Walk (phi i) (phi ((i + 1) % K)),
        sw.IsPath ∧ sw.length = ptsC.getD (i + 1) 0 - ptsC.getD i 0 ∧
        (∀ z, z ∈ sw.support ↔ ∃ m, ptsC.getD i 0 ≤ m ∧ m ≤ ptsC.getD (i + 1) 0 ∧ C'.getVert m = z) := by
    intro i hi
    have hs := hptsC_step i (by omega)
    obtain ⟨sw, hsw_p, hsw_l, hsw_s⟩ := subwalk_of_cycle C' hC'_cyc hs.1 hs.2.1 hs.2.2
    have h1 := hphi_Cpts i (by omega); rw [Nat.mod_eq_of_lt hi] at h1
    have h2 := hphi_Cpts (i + 1) (by omega)
    exact ⟨sw.copy h1.symm h2.symm, isPath_copy hsw_p _ _, by simp [hsw_l], fun z => by simp [hsw_s]⟩
  have hswD : ∀ j (hj : j < K),
      ∃ sw : G'.Walk (phi (dVert j)) (phi (dVert ((j + 1) % K))),
        sw.IsPath ∧ sw.length = ptsD.getD (j + 1) 0 - ptsD.getD j 0 ∧
        (∀ z, z ∈ sw.support ↔ ∃ m, ptsD.getD j 0 ≤ m ∧ m ≤ ptsD.getD (j + 1) 0 ∧ D'.getVert m = z) := by
    intro j hj
    have hs := hptsD_step j (by omega)
    obtain ⟨sw, hsw_p, hsw_l, hsw_s⟩ := subwalk_of_cycle D' hD'_cyc hs.1 hs.2.1 hs.2.2
    have h1 := hphi_Dpts j (by omega); rw [Nat.mod_eq_of_lt hj] at h1
    have h2 := hphi_Dpts (j + 1) (by omega)
    exact ⟨sw.copy h1.symm h2.symm, isPath_copy hsw_p _ _, by simp [hsw_l], fun z => by simp [hsw_s]⟩
  have hst_edge_C : ∀ e (he : e < st.edges.length), e < K → st.edges[e] = (e, (e + 1) % K, 0) := by
    intro e he h1
    rcases hst_edge e he with ⟨_, hv⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
    · exact hv
    · omega
    · omega
  have hst_edge_D : ∀ e (he : e < st.edges.length), ¬ e < K → e < 2 * K →
      st.edges[e] = (dVert (e - K), dVert ((e - K + 1) % K), 1) := by
    intro e he h1 h2
    rcases hst_edge e he with ⟨h, _⟩ | ⟨_, _, hv⟩ | ⟨h, _⟩
    · omega
    · exact hv
    · omega
  have hst_edge_R : ∀ e (he : e < st.edges.length), ¬ e < K → ¬ e < 2 * K →
      st.edges[e] = (0, K, 2) := by
    intro e he h1 h2
    rcases hst_edge e he with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, hv⟩
    · omega
    · omega
    · exact hv
  let ep : (e : ℕ) → (he : e < st.edges.length) →
      G'.Walk (phi (st.edges[e]).1) (phi (st.edges[e]).2.1) := fun e he =>
    if h1 : e < K then
      (hswC e h1).choose.copy (by rw [hst_edge_C e he h1]) (by rw [hst_edge_C e he h1])
    else if h2 : e < 2 * K then
      (hswD (e - K) (by omega)).choose.copy (by rw [hst_edge_D e he h1 h2]) (by rw [hst_edge_D e he h1 h2])
    else
      R0.copy (by rw [hst_edge_R e he h1 h2, hphi_0]) (by rw [hst_edge_R e he h1 h2, hphi_K])
  have hep_C_int : ∀ i (hi : i < K) z,
      z ∈ (hswC i hi).choose.support → z ≠ phi i → z ≠ phi ((i + 1) % K) →
      (∃ m, ptsC.getD i 0 < m ∧ m < ptsC.getD (i + 1) 0 ∧ C'.getVert m = z) := by
    intro i hi z hzs hz1 hz2
    obtain ⟨m, hm1, hm2, hmz⟩ := ((hswC i hi).choose_spec.2.2 z).mp hzs
    have h1 := hphi_Cpts i (by omega); rw [Nat.mod_eq_of_lt hi] at h1
    have h2 := hphi_Cpts (i + 1) (by omega)
    refine ⟨m, ?_, ?_, hmz⟩
    · by_contra hle; have hme : m = ptsC.getD i 0 := by omega
      subst hme; exact hz1 (hmz.symm.trans h1.symm)
    · by_contra hge; have hme : m = ptsC.getD (i + 1) 0 := by omega
      subst hme; exact hz2 (hmz.symm.trans h2.symm)
  have hep_D_int : ∀ j (hj : j < K) z,
      z ∈ (hswD j hj).choose.support → z ≠ phi (dVert j) → z ≠ phi (dVert ((j + 1) % K)) →
      (∃ m, ptsD.getD j 0 < m ∧ m < ptsD.getD (j + 1) 0 ∧ D'.getVert m = z) := by
    intro j hj z hzs hz1 hz2
    obtain ⟨m, hm1, hm2, hmz⟩ := ((hswD j hj).choose_spec.2.2 z).mp hzs
    have h1 := hphi_Dpts j (by omega); rw [Nat.mod_eq_of_lt hj] at h1
    have h2 := hphi_Dpts (j + 1) (by omega)
    refine ⟨m, ?_, ?_, hmz⟩
    · by_contra hle; have hme : m = ptsD.getD j 0 := by omega
      subst hme; exact hz1 (hmz.symm.trans h1.symm)
    · by_contra hge; have hme : m = ptsD.getD (j + 1) 0 := by omega
      subst hme; exact hz2 (hmz.symm.trans h2.symm)
  have hC_open_notX : ∀ i (hi : i < K) m,
      ptsC.getD i 0 < m → m < ptsC.getD (i + 1) 0 → C'.getVert m ∉ X :=
    fun i hi m hm1 hm2 => open_arc_notX C' hC'_cyc X hX_sub_C' hu0X hX2 i hi m hm1 hm2
  have hD_open_notX : ∀ j (hj : j < K) m,
      ptsD.getD j 0 < m → m < ptsD.getD (j + 1) 0 → D'.getVert m ∉ X :=
    fun j hj m hm1 hm2 => open_arc_notX D' hD'_cyc X hX_sub_D' hv0X hX2 j hj m hm1 hm2
  have hC_int_not_D : ∀ i (hi : i < K) m,
      ptsC.getD i 0 < m → m < ptsC.getD (i + 1) 0 → C'.getVert m ∉ D'.support := by
    intro i hi m hm1 hm2 hDmem
    exact hC_open_notX i hi m hm1 hm2 (by rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; exact ⟨C'.getVert_mem_support m, hDmem⟩)
  have hD_int_not_C : ∀ j (hj : j < K) m,
      ptsD.getD j 0 < m → m < ptsD.getD (j + 1) 0 → D'.getVert m ∉ C'.support := by
    intro j hj m hm1 hm2 hCmem
    exact hD_open_notX j hj m hm1 hm2 (by rw [hX_eq, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; exact ⟨hCmem, D'.getVert_mem_support m⟩)
  have hptsC_mono : ∀ a b, a ≤ b → b ≤ t + 1 → ptsC.getD a 0 ≤ ptsC.getD b 0 :=
    pts_mono_of_step ptsC t (fun i hi => (hptsC_step i hi).1)
  have hptsD_mono : ∀ a b, a ≤ b → b ≤ t + 1 → ptsD.getD a 0 ≤ ptsD.getD b 0 :=
    pts_mono_of_step ptsD t (fun i hi => (hptsD_step i hi).1)
  refine ⟨perm, hperm_len, hperm_surj, ⟨{
    phi := phi
    phi_inj := hphi_inj
    edges_wf := hedges_wf
    epath := ep
    epath_isPath := fun e he => by
      dsimp only [ep]; split_ifs with h1 h2
      · exact isPath_copy (hswC e h1).choose_spec.1 _ _
      · exact isPath_copy (hswD (e - K) (by omega)).choose_spec.1 _ _
      · exact isPath_copy hR0_path _ _
    epath_pos := fun e he => by
      dsimp only [ep]; split_ifs with h1 h2
      · rw [Walk.length_copy, (hswC e h1).choose_spec.2.1]; have := (hptsC_step e (by omega)).1; omega
      · rw [Walk.length_copy, (hswD (e - K) (by omega)).choose_spec.2.1]; have := (hptsD_step (e - K) (by omega)).1; omega
      · rw [Walk.length_copy]; exact hR0_pos
    epath_int := fun e he z hzs hz1 hz2 => by
      rcases hst_edge e he with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨rfl, hv⟩
      · simp only [ep, h1, ↓reduceDIte, Walk.support_copy] at hzs
        rw [hv] at hz1 hz2
        obtain ⟨m, hm1, hm2, rfl⟩ := hep_C_int e h1 z hzs hz1 hz2
        have hlt : m < C'.length := lt_of_lt_of_le hm2 (hptsC_step e (by omega)).2.1
        have hnotX := hC_open_notX e h1 m hm1 hm2
        refine ⟨fun i hi heq => ?_, hnotX⟩
        rw [hst_nv] at hi
        by_cases hi0 : i = 0
        · rw [hi0, hphi_0] at heq
          have : m = 0 := cycle_getVert_inj_range C' hC'_cyc hlt (by have := hC'_cyc.three_le_length; omega) (by rw [Walk.getVert_zero]; exact heq)
          omega
        · by_cases hiK : i = K
          · rw [hiK, hphi_K] at heq
            exact hC_int_not_D e h1 m hm1 hm2 (heq.symm ▸ D'.start_mem_support)
          · exact hnotX (heq.symm ▸ hphi_inX i (by omega) (by omega))
      · have hnot1 : ¬ e < K := by omega
        simp only [ep, hnot1, h2, ↓reduceDIte, Walk.support_copy] at hzs
        rw [hv] at hz1 hz2
        obtain ⟨m, hm1, hm2, rfl⟩ := hep_D_int (e - K) (by omega) z hzs hz1 hz2
        have hlt : m < D'.length := lt_of_lt_of_le hm2 (hptsD_step (e - K) (by omega)).2.1
        have hnotX := hD_open_notX (e - K) (by omega) m hm1 hm2
        refine ⟨fun i hi heq => ?_, hnotX⟩
        rw [hst_nv] at hi
        by_cases hi0 : i = 0
        · rw [hi0, hphi_0] at heq
          exact hD_int_not_C (e - K) (by omega) m hm1 hm2 (heq.symm ▸ C'.start_mem_support)
        · by_cases hiK : i = K
          · rw [hiK, hphi_K] at heq
            have : m = 0 := cycle_getVert_inj_range D' hD'_cyc hlt (by have := hD'_cyc.three_le_length; omega) (by rw [Walk.getVert_zero]; exact heq)
            omega
          · exact hnotX (heq.symm ▸ hphi_inX i (by omega) (by omega))
      · have hnot1 : ¬ 2 * K < K := by omega
        have hnot2 : ¬ 2 * K < 2 * K := by omega
        simp only [ep, hnot1, hnot2, ↓reduceDIte, Walk.support_copy] at hzs
        rw [hv, hphi_0] at hz1; rw [hv, hphi_K] at hz2
        refine ⟨fun i hi heq => ?_, hR0_notX z hzs⟩
        rw [hst_nv] at hi
        by_cases hi0 : i = 0
        · rw [hi0, hphi_0] at heq; exact hz1 heq
        · by_cases hiK : i = K
          · rw [hiK, hphi_K] at heq; exact hz2 heq
          · exact hR0_notX z hzs (heq.symm ▸ hphi_inX i (by omega) (by omega))
    epath_disj := fun e₁ h₁ e₂ h₂ hne z hzs1 hz1a hz1b hzs2 => by
      rcases hst_edge e₁ h₁ with ⟨h1, hv1⟩ | ⟨h1a, h1b, hv1⟩ | ⟨rfl, hv1⟩
      · simp only [ep, h1, ↓reduceDIte, Walk.support_copy] at hzs1
        rw [hv1] at hz1a hz1b
        obtain ⟨m1, hm1a, hm1b, rfl⟩ := hep_C_int e₁ h1 z hzs1 hz1a hz1b
        have hlt1 : m1 < C'.length := lt_of_lt_of_le hm1b (hptsC_step e₁ (by omega)).2.1
        rcases hst_edge e₂ h₂ with ⟨h2, _⟩ | ⟨h2a, h2b, _⟩ | ⟨rfl, _⟩
        · simp only [ep, h2, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, hm2a, hm2b, hmeq⟩ := ((hswC e₂ h2).choose_spec.2.2 _).mp hzs2
          have hlt2 : m2 ≤ C'.length := hm2b.trans (hptsC_step e₂ (by omega)).2.1
          by_cases hm2L : m2 = C'.length
          · subst hm2L
            have h0 : C'.getVert 0 = C'.getVert m1 := by simpa using hmeq
            have := cycle_getVert_inj_range C' hC'_cyc (by have := hC'_cyc.three_le_length; omega) hlt1 h0
            omega
          · have hme : m1 = m2 := cycle_getVert_inj_range C' hC'_cyc hlt1 (by omega) hmeq.symm
            subst hme
            rcases lt_or_gt_of_ne hne with hlt_e | hgt_e
            · have := hptsC_mono (e₁ + 1) e₂ (by omega) (by omega); omega
            · have := hptsC_mono (e₂ + 1) e₁ (by omega) (by omega); omega
        · simp only [ep, show ¬ e₂ < K by omega, h2b, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, hmeq⟩ := ((hswD (e₂ - K) (by omega)).choose_spec.2.2 _).mp hzs2
          exact hC_int_not_D e₁ h1 m1 hm1a hm1b (hmeq ▸ D'.getVert_mem_support m2)
        · simp only [ep, show ¬ 2 * K < K by omega, show ¬ 2 * K < 2 * K by omega, ↓reduceDIte, Walk.support_copy] at hzs2
          have hne_u0 : C'.getVert m1 ≠ u0 := fun heq => by
            have := cycle_getVert_inj_range C' hC'_cyc hlt1 (by have := hC'_cyc.three_le_length; omega) (heq.trans C'.getVert_zero.symm)
            omega
          exact hR0_int_notC _ hzs2 hne_u0 (C'.getVert_mem_support m1)
      · simp only [ep, show ¬ e₁ < K by omega, h1b, ↓reduceDIte, Walk.support_copy] at hzs1
        rw [hv1] at hz1a hz1b
        obtain ⟨m1, hm1a, hm1b, rfl⟩ := hep_D_int (e₁ - K) (by omega) z hzs1 hz1a hz1b
        have hlt1 : m1 < D'.length := lt_of_lt_of_le hm1b (hptsD_step (e₁ - K) (by omega)).2.1
        rcases hst_edge e₂ h₂ with ⟨h2, _⟩ | ⟨h2a, h2b, _⟩ | ⟨rfl, _⟩
        · simp only [ep, h2, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, hmeq⟩ := ((hswC e₂ h2).choose_spec.2.2 _).mp hzs2
          exact hD_int_not_C (e₁ - K) (by omega) m1 hm1a hm1b (hmeq ▸ C'.getVert_mem_support m2)
        · simp only [ep, show ¬ e₂ < K by omega, h2b, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, hm2a, hm2b, hmeq⟩ := ((hswD (e₂ - K) (by omega)).choose_spec.2.2 _).mp hzs2
          have hlt2 : m2 ≤ D'.length := hm2b.trans (hptsD_step (e₂ - K) (by omega)).2.1
          by_cases hm2L : m2 = D'.length
          · subst hm2L
            have h0 : D'.getVert 0 = D'.getVert m1 := by simpa using hmeq
            have := cycle_getVert_inj_range D' hD'_cyc (by have := hD'_cyc.three_le_length; omega) hlt1 h0
            omega
          · have hme : m1 = m2 := cycle_getVert_inj_range D' hD'_cyc hlt1 (by omega) hmeq.symm
            subst hme
            rcases lt_or_gt_of_ne hne with hlt_e | hgt_e
            · have := hptsD_mono (e₁ - K + 1) (e₂ - K) (by omega) (by omega); omega
            · have := hptsD_mono (e₂ - K + 1) (e₁ - K) (by omega) (by omega); omega
        · simp only [ep, show ¬ 2 * K < K by omega, show ¬ 2 * K < 2 * K by omega, ↓reduceDIte, Walk.support_copy] at hzs2
          have hne_v0 : D'.getVert m1 ≠ v0 := fun heq => by
            have := cycle_getVert_inj_range D' hD'_cyc hlt1 (by have := hD'_cyc.three_le_length; omega) (heq.trans D'.getVert_zero.symm)
            omega
          exact hR0_int_notD _ hzs2 hne_v0 (D'.getVert_mem_support m1)
      · simp only [ep, show ¬ 2 * K < K by omega, show ¬ 2 * K < 2 * K by omega, ↓reduceDIte, Walk.support_copy] at hzs1
        rw [hv1, hphi_0] at hz1a; rw [hv1, hphi_K] at hz1b
        rcases hst_edge e₂ h₂ with ⟨h2, _⟩ | ⟨h2a, h2b, _⟩ | ⟨h2, _⟩
        · simp only [ep, h2, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, rfl⟩ := ((hswC e₂ h2).choose_spec.2.2 z).mp hzs2
          exact hR0_int_notC _ hzs1 hz1a (C'.getVert_mem_support m2)
        · simp only [ep, show ¬ e₂ < K by omega, h2b, ↓reduceDIte, Walk.support_copy] at hzs2
          obtain ⟨m2, _, _, rfl⟩ := ((hswD (e₂ - K) (by omega)).choose_spec.2.2 z).mp hzs2
          exact hR0_int_notD _ hzs1 hz1b (D'.getVert_mem_support m2)
        · exact hne h2.symm
    sum_C := by
      rw [step1State_filter_C t perm, ← hC'_len, ← hptsC_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiK : i < K := Finset.mem_range.mp hi
      have hil : i < st.edges.length := by rw [hst_len]; omega
      rw [dif_pos hil]
      simp only [ep, hiK, ↓reduceDIte, Walk.length_copy]
      exact (hswC i hiK).choose_spec.2.1
    sum_D := by
      rw [step1State_filter_D t perm, Finset.sum_image (fun _ _ _ _ h => by omega), ← hD'_len, ← hptsD_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjK : j < K := Finset.mem_range.mp hj
      have hjl : j + (t + 1) < st.edges.length := by rw [hst_len]; omega
      rw [dif_pos hjl]
      simp only [ep, show ¬ j + (t + 1) < K by omega, show j + (t + 1) < 2 * K by omega, ↓reduceDIte,
        Walk.length_copy]
      rw [(hswD (j + (t + 1) - K) (by omega)).choose_spec.2.1, show j + (t + 1) - K = j by omega]
    rverts_wf := by
      intro v hv
      simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by rw [hst_nv]; omega, by rw [hphi_0]; exact hu0X⟩
      · exact ⟨by rw [hst_nv]; omega, by rw [hphi_K]; exact hv0X⟩
    rverts_nonempty := by simp [step1State]
    phi_X_or_rv := by
      intro i hi
      rw [hst_nv] at hi
      by_cases h0 : i = 0
      · right; subst h0; simp [step1State]
      · by_cases hK : i = K
        · right; subst hK; simp [step1State, K, t]
        · left; exact hphi_inX i (by omega) (by omega)
  }⟩⟩

/-- Construct a Step-1 realization from two longest cycles `C`, `D` of length `L` with
    `X = V(C) ∩ V(D)`, `2 ≤ |X| < L`, and `G' - X` connected. -/
private lemma build_raw_step1 {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ}
    {x0 : V} (C D : G'.Walk x0 x0) (hC : C.IsCycle) (hD : D.IsCycle)
    (hCL : C.length = L) (hDL : D.length = L)
    (X : Finset V) (hX_eq : X = C.support.toFinset ∩ D.support.toFinset)
    (hX2 : 2 ≤ X.card) (hXL : X.card < L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected) :
    ∃ perm : List ℕ, perm.length = X.card ∧
      (∀ j, 1 ≤ j → j ≤ X.card → j ∈ perm) ∧
      Nonempty (Realization G' L X (step1State X.card perm)) := by
  obtain ⟨u0, v0, hu0C, hu0X, hv0D, hv0X, R0, hR0_path, hR0_pos, hu0_ne_v0, hR0_notX, hR0_int_notC, hR0_int_notD⟩ :=
    find_shortest_bridge_step1 C D hC hD hCL hDL X hX_eq hXL hconn
  let C' := C.rotate u0 hu0C
  let D' := D.rotate v0 hv0D
  have hC'_supp : ∀ z, z ∈ C'.support ↔ z ∈ C.support := fun z => Walk.mem_support_rotate_iff C u0 hu0C
  have hD'_supp : ∀ z, z ∈ D'.support ↔ z ∈ D.support := fun z => Walk.mem_support_rotate_iff D v0 hv0D
  have hX_eq' : X = C'.support.toFinset ∩ D'.support.toFinset := by
    rw [hX_eq]; ext z; simp [hC'_supp, hD'_supp]
  exact build_step1_from_rotated C' D' (hC.rotate hu0C) (hD.rotate hv0D)
    ((Walk.length_rotate C u0 hu0C).trans hCL) ((Walk.length_rotate D v0 hv0D).trans hDL)
    X hX_eq' hX2 hu0X hv0X hu0_ne_v0 R0 hR0_path hR0_pos hR0_notX
    (fun w hw hwu hmem => hR0_int_notC w hw hwu ((hC'_supp w).mp hmem))
    (fun w hw hwv hmem => hR0_int_notD w hw hwv ((hD'_supp w).mp hmem))

/-! ## Section 7: `D_4` Orbit Canonicalization for `t ∈ {2, 3, 4, 5, 6}` -/

def invPerm (t : Nat) (p : List Nat) : List Nat :=
  (List.range t).map fun j => (List.range t).findIdx (fun i => p.getD i 0 == j + 1) + 1

def revCPerm (p : List Nat) : List Nat := p.reverse

def revDPerm (t : Nat) (p : List Nat) : List Nat := p.map (fun j => t + 1 - j)

def d4Image (t : Nat) (p : List Nat) (sw rC rD : Bool) : List Nat :=
  let p1 := if sw then invPerm t p else p
  let p2 := if rC then revCPerm p1 else p1
  if rD then revDPerm t p2 else p2

def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => false
  | a :: ta, b :: tb => if a == b then lexLe ta tb else decide (a < b)

def canonD4 (t : Nat) (p : List Nat) : Bool × Bool × Bool × List Nat :=
  let ops : List (Bool × Bool × Bool) :=
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  ops.foldl (fun best (sw, rC, rD) =>
    let img := d4Image t p sw rC rD
    if lexLe img best.2.2.2 then (sw, rC, rD, img) else best)
    (false, false, false, p)

def isoRevC (t : Nat) : List Nat × List Nat :=
  let K := t + 1
  let vmap := (List.range (K + 1)).map fun w => if w == 0 then 0 else if w == K then K else t + 1 - w
  let emap := (List.range K).map (fun j => t - j) ++ (List.range K).map (fun j => K + j) ++ [2 * K]
  (vmap, emap)

def isoRevD (t : Nat) : List Nat × List Nat :=
  let K := t + 1
  let vmap := List.range (K + 1)
  let emap := List.range K ++ (List.range K).map (fun j => K + (t - j)) ++ [2 * K]
  (vmap, emap)

def isoSwapCD (t : Nat) (p : List Nat) : List Nat × List Nat :=
  let K := t + 1
  -- p2 = invPerm t p; we map vertices/edges of step1State t p2 back to step1State t p
  -- On step1State t p2, vertex i in 1..t is the i-th vertex of D (which was vertex dVert_p(i) in step1State t p!)
  -- Wait: p2[j-1] = i means vertex j of p2 corresponds to vertex i = p2[j-1] of p!
  let p2 := invPerm t p
  let vmap := (List.range (K + 1)).map fun w =>
    if w == 0 then K else if w == K then 0 else p2.getD (w - 1) 0
  let emap := (List.range K).map (fun j => K + j) ++ List.range K ++ [2 * K]
  (vmap, emap)

def listPermsAux : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, xs => xs.flatMap fun x => (listPermsAux k (xs.filter (· != x))).map (x :: ·)

def allPerms (t : Nat) : List (List Nat) :=
  listPermsAux t ((List.range t).map (· + 1))

private lemma mem_listPerms_aux : ∀ (n : ℕ) (xs p : List ℕ),
    xs.length = n → xs.Nodup → p.length = xs.length → (∀ x ∈ xs, x ∈ p) → p ∈ listPermsAux n xs := by
  intro n
  induction n with
  | zero =>
    intro xs p hlen _ hplen _
    cases xs with
    | nil =>
      cases p with
      | nil => simp [listPermsAux]
      | cons _ _ => simp at hplen
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs p hlen hnod hplen hcov
    cases p with
    | nil => simp at hplen; omega
    | cons a tp =>
      have ha_in_xs : a ∈ xs := by
        by_contra hnot
        have hsub : xs.toFinset ⊆ tp.toFinset := by
          intro y hy
          have hmem := hcov y (List.mem_toFinset.mp hy)
          rcases List.mem_cons.mp hmem with rfl | hyt
          · exact absurd (List.mem_toFinset.mp hy) hnot
          · exact List.mem_toFinset.mpr hyt
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnod] at h1
        have h2 := List.toFinset_card_le tp
        simp at hplen
        omega
      let xs' := xs.filter (· != a)
      have hxs'_nod : xs'.Nodup := hnod.filter _
      have hxs'_len : xs'.length = k := by
        have hset : xs'.toFinset = xs.toFinset.erase a := by
          ext y; simp [xs', Finset.mem_erase, bne_iff_ne, and_comm]
        have h1 := List.toFinset_card_of_nodup hxs'_nod
        rw [hset, Finset.card_erase_of_mem (List.mem_toFinset.mpr ha_in_xs),
          List.toFinset_card_of_nodup hnod] at h1
        omega
      have hcov' : ∀ y ∈ xs', y ∈ tp := by
        intro y hy
        simp only [xs', List.mem_filter, bne_iff_ne] at hy
        rcases List.mem_cons.mp (hcov y hy.1) with rfl | hyt
        · exact absurd rfl hy.2
        · exact hyt
      have htp_mem : tp ∈ listPermsAux k xs' :=
        ih xs' tp hxs'_len hxs'_nod (by simp at hplen; omega) hcov'
      dsimp only [listPermsAux]
      rw [List.mem_flatMap]
      exact ⟨a, ha_in_xs, List.mem_map.mpr ⟨tp, htp_mem, rfl⟩⟩

private lemma mem_allPerms (t : ℕ) (p : List ℕ) (hlen : p.length = t)
    (hcov : ∀ j, 1 ≤ j → j ≤ t → j ∈ p) : p ∈ allPerms t := by
  apply mem_listPerms_aux t ((List.range t).map (· + 1)) p (by simp)
  · exact List.nodup_range.map (fun _ _ h => by omega)
  · simp [hlen]
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    exact hcov (i + 1) (by omega) (by omega)

private def IsPerm (t : ℕ) (p : List ℕ) : Prop :=
  p.length = t ∧ ∀ j, 1 ≤ j → j ≤ t → j ∈ p

private def step1DVert (t : ℕ) (p : List ℕ) (j : ℕ) : ℕ :=
  if j == 0 then t + 1 else (List.range t).findIdx (fun idx => p.getD idx 0 == j) + 1

private lemma isPerm_props {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    p.Nodup ∧ (∀ i < t, 1 ≤ p.getD i 0 ∧ p.getD i 0 ≤ t) ∧
    (∀ i < t, ∀ j < t, p.getD i 0 = p.getD j 0 → i = j) := by
  have hplen : p.length = t := hp.1
  let S : Finset ℕ := (Finset.range t).image (· + 1)
  have hS_card : S.card = t := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hsub : S ⊆ p.toFinset := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact List.mem_toFinset.mpr (hp.2 (i + 1) (by omega) (by omega))
  have hcard_ge : t ≤ p.toFinset.card := hS_card ▸ Finset.card_le_card hsub
  have hcard_le : p.toFinset.card ≤ p.length := List.toFinset_card_le p
  have hcard_eq : p.toFinset.card = p.length := by omega
  have hnod : p.Nodup := nodup_of_toFinset_card_eq p hcard_eq
  have heq : p.toFinset = S := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨hnod, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · have hm : p.getD i 0 ∈ p.toFinset := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.mem_toFinset.mpr (List.getElem_mem _)
    rw [heq] at hm
    simp only [S, Finset.mem_image, Finset.mem_range] at hm
    obtain ⟨r, hr, hr_eq⟩ := hm; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hij
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij)

private lemma step1DVert_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    (∀ j, 1 ≤ j → j ≤ t → 1 ≤ step1DVert t p j ∧ step1DVert t p j ≤ t ∧
      p.getD (step1DVert t p j - 1) 0 = j) ∧
    (∀ i < t, step1DVert t p (p.getD i 0) = i + 1) ∧
    (∀ j < t + 1, step1DVert t p j < t + 2) ∧
    (∀ a < t + 1, ∀ b < t + 1, step1DVert t p a = step1DVert t p b → a = b) := by
  have hplen : p.length = t := hp.1
  obtain ⟨_, hbounds, hinj⟩ := isPerm_props hp
  have hpos : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ step1DVert t p j ∧ step1DVert t p j ≤ t ∧
      p.getD (step1DVert t p j - 1) 0 = j := by
    intro j hj1 hjt
    have h0 : (j == 0) = false := beq_false_of_ne (by omega)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hp.2 j hj1 hjt)
    have hex : ∃ x ∈ List.range t, (p.getD x 0 == j) = true := by
      refine ⟨idx, List.mem_range.mpr (by omega), ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq, beq_self_eq_true]
    set r := (List.range t).findIdx (fun idx => p.getD idx 0 == j)
    have hr_lt : r < t := by simpa [r] using List.findIdx_lt_length.mpr hex
    have hr_pred : p.getD r 0 = j := by
      have hr_len : r < (List.range t).length := by simp [hr_lt]
      have hpr := List.findIdx_getElem (xs := List.range t) (p := fun idx => p.getD idx 0 == j) (w := hr_len)
      rw [List.getElem_range] at hpr
      exact beq_iff_eq.mp hpr
    have hd : step1DVert t p j = r + 1 := by dsimp only [step1DVert, r]; rw [h0]; rfl
    rw [hd, Nat.add_sub_cancel]
    exact ⟨by omega, by omega, hr_pred⟩
  have hinv : ∀ i < t, step1DVert t p (p.getD i 0) = i + 1 := by
    intro i hi
    have hb := hbounds i hi
    have hsp := hpos (p.getD i 0) hb.1 hb.2
    have heq := hinj (step1DVert t p (p.getD i 0) - 1) (by omega) i hi hsp.2.2
    omega
  have hlt : ∀ j < t + 1, step1DVert t p j < t + 2 := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp [step1DVert]
    · have := hpos j (by omega) (by omega); omega
  have hdinj : ∀ a < t + 1, ∀ b < t + 1, step1DVert t p a = step1DVert t p b → a = b := by
    intro a ha b hb hab
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · omega
    · subst ha0; have h0 : step1DVert t p 0 = t + 1 := rfl; rw [h0] at hab
      have hbp := hpos b (by omega) (by omega); omega
    · subst hb0; have h0 : step1DVert t p 0 = t + 1 := rfl; rw [h0] at hab
      have hap := hpos a (by omega) (by omega); omega
    · have h1 := hpos a (by omega) (by omega)
      have h2 := hpos b (by omega) (by omega)
      rw [← h1.2.2, ← h2.2.2, hab]
  exact ⟨hpos, hinv, hlt, hdinj⟩

private lemma invPerm_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    IsPerm t (invPerm t p) ∧
    (∀ j, 1 ≤ j → j ≤ t → (invPerm t p).getD (j - 1) 0 = step1DVert t p j) ∧
    (∀ i, 1 ≤ i → i ≤ t → step1DVert t (invPerm t p) i = p.getD (i - 1) 0) := by
  obtain ⟨hpos, hinv, _, _⟩ := step1DVert_spec hp
  obtain ⟨_, hbounds, _⟩ := isPerm_props hp
  have hlen : (invPerm t p).length = t := by simp [invPerm]
  have hget : ∀ j, 1 ≤ j → j ≤ t → (invPerm t p).getD (j - 1) 0 = step1DVert t p j := by
    intro j hj1 hjt
    have h0 : (j == 0) = false := beq_false_of_ne (by omega)
    have hlt : j - 1 < t := by omega
    rw [invPerm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some, show j - 1 + 1 = j by omega]
    dsimp only [step1DVert]; rw [h0]; rfl
  have hcov : ∀ i, 1 ≤ i → i ≤ t → i ∈ invPerm t p := by
    intro i hi1 hit
    have hb := hbounds (i - 1) (by omega)
    have hg := hget (p.getD (i - 1) 0) hb.1 hb.2
    rw [hinv (i - 1) (by omega), show i - 1 + 1 = i by omega] at hg
    have hidx : p.getD (i - 1) 0 - 1 < (invPerm t p).length := by omega
    have hmem : (invPerm t p).getD (p.getD (i - 1) 0 - 1) 0 ∈ invPerm t p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem _
    exact hg ▸ hmem
  have hp2 : IsPerm t (invPerm t p) := ⟨hlen, hcov⟩
  refine ⟨hp2, hget, fun i hi1 hit => ?_⟩
  have hb := hbounds (i - 1) (by omega)
  have hsp := (step1DVert_spec hp2).2.1 (p.getD (i - 1) 0 - 1) (by omega)
  rw [hget (p.getD (i - 1) 0) hb.1 hb.2, hinv (i - 1) (by omega), show i - 1 + 1 = i by omega] at hsp
  omega

private lemma revCPerm_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    IsPerm t (revCPerm p) ∧
    (∀ j, 1 ≤ j → j ≤ t → step1DVert t (revCPerm p) j = t + 1 - step1DVert t p j) := by
  have hp2 : IsPerm t (revCPerm p) := ⟨by simp [revCPerm, hp.1], fun j h1 h2 => List.mem_reverse.mpr (hp.2 j h1 h2)⟩
  refine ⟨hp2, fun j hj1 hjt => ?_⟩
  have hsp := (step1DVert_spec hp).1 j hj1 hjt
  have hidx : t - step1DVert t p j < t := by omega
  have hget : (revCPerm p).getD (t - step1DVert t p j) 0 = j := by
    have hlt1 : t - step1DVert t p j < (revCPerm p).length := by rw [hp2.1]; exact hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
    simp only [revCPerm, List.getElem_reverse]
    have hlt2 : step1DVert t p j - 1 < p.length := by rw [hp.1]; omega
    have hidx_eq : p.length - 1 - (t - step1DVert t p j) = step1DVert t p j - 1 := by rw [hp.1]; omega
    have hg : p[p.length - 1 - (t - step1DVert t p j)]'(by omega) = p[step1DVert t p j - 1]'hlt2 := by congr 1
    rw [hg]
    have h2 := hsp.2.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at h2
    exact h2
  have hinv := (step1DVert_spec hp2).2.1 (t - step1DVert t p j) hidx
  rw [hget] at hinv
  omega

private lemma revDPerm_spec {t : ℕ} {p : List ℕ} (hp : IsPerm t p) :
    IsPerm t (revDPerm t p) ∧
    (∀ j, 1 ≤ j → j ≤ t → step1DVert t (revDPerm t p) j = step1DVert t p (t + 1 - j)) := by
  obtain ⟨_, hbounds, _⟩ := isPerm_props hp
  have hp2 : IsPerm t (revDPerm t p) := by
    refine ⟨by simp [revDPerm, hp.1], fun j hj1 hjt => ?_⟩
    rw [revDPerm, List.mem_map]
    exact ⟨t + 1 - j, hp.2 (t + 1 - j) (by omega) (by omega), by omega⟩
  refine ⟨hp2, fun j hj1 hjt => ?_⟩
  have hsp := (step1DVert_spec hp).1 (t + 1 - j) (by omega) (by omega)
  have hidx : step1DVert t p (t + 1 - j) - 1 < t := by omega
  have hget : (revDPerm t p).getD (step1DVert t p (t + 1 - j) - 1) 0 = j := by
    have hlt : step1DVert t p (t + 1 - j) - 1 < p.length := by rw [hp.1]; exact hidx
    rw [revDPerm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
      Option.map_some, Option.getD_some]
    have h2 := hsp.2.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h2
    omega
  have hinv := (step1DVert_spec hp2).2.1 (step1DVert t p (t + 1 - j) - 1) hidx
  rw [hget] at hinv
  omega

private lemma checkIso_step1_of_maps {t : ℕ} (ht : 2 ≤ t) {p1 p2 : List ℕ}
    (hp1 : IsPerm t p1) (hp2 : IsPerm t p2) (swapCD : Bool) (vmapInv emapInv : List ℕ)
    (hvlen : vmapInv.length = t + 2) (helen : emapInv.length = 2 * (t + 1) + 1)
    (hvcov : ∀ v < t + 2, v ∈ vmapInv) (hecov : ∀ i < 2 * (t + 1) + 1, i ∈ emapInv)
    (hrv_in : vmapInv.getD 0 (t + 2) ∈ ([0, t + 1] : List ℕ) ∧ vmapInv.getD (t + 1) (t + 2) ∈ ([0, t + 1] : List ℕ))
    (hrv_rev : ∀ w < t + 2, w ≠ 0 → w ≠ t + 1 → vmapInv.getD w (t + 2) ≠ 0 ∧ vmapInv.getD w (t + 2) ≠ t + 1)
    (hun : ∀ j ∈ (step1State t p2).untouched, emapInv.getD j (2 * (t + 1) + 1) ∈ (step1State t p1).untouched)
    (hre : ∀ j ∈ (step1State t p2).redges, emapInv.getD j (2 * (t + 1) + 1) ∈ (step1State t p1).redges)
    (hedges : ∀ j, j < 2 * (t + 1) + 1 →
      let st1 := step1State t p1
      let st2 := step1State t p2
      let e2 := st2.edges.getD j (0, 0, 2)
      let i := emapInv.getD j 0
      let e1 := st1.edges.getD i (0, 0, 2)
      let va := vmapInv.getD e2.1 (t + 2)
      let vb := vmapInv.getD e2.2.1 (t + 2)
      let mtag := if swapCD && e2.2.2 < 2 then 1 - e2.2.2 else e2.2.2
      e1.2.2 = mtag ∧ ((va = e1.1 ∧ vb = e1.2.1) ∨ (va = e1.2.1 ∧ vb = e1.1))) :
    checkIso (step1State t p1) (step1State t p2) swapCD vmapInv emapInv = true := by
  let K := t + 1
  have hlen1 : (step1State t p1).edges.length = 2 * K + 1 := step1State_edges_len t p1
  have hlen2 : (step1State t p2).edges.length = 2 * K + 1 := step1State_edges_len t p2
  have hspec2 := step1State_edges_spec t p2
  have hdv2 := step1DVert_spec hp2
  unfold checkIso
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, by omega⟩, hvlen⟩, by omega⟩, hvcov⟩, fun i hi => hecov i (by omega)⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < 2 * K + 1 := by omega
    have hmatch := hedges j hj'
    dsimp only at hmatch
    have hwf2 : ((step1State t p2).edges.getD j (0, 0, 2)).1 < K + 1 ∧
        ((step1State t p2).edges.getD j (0, 0, 2)).2.1 < K + 1 ∧
        ((step1State t p2).edges.getD j (0, 0, 2)).1 ≠ ((step1State t p2).edges.getD j (0, 0, 2)).2.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rcases hspec2 j hj with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨_, hv⟩
      · rw [hv]; dsimp
        refine ⟨by omega, (Nat.mod_lt _ (by omega)).trans (by omega), ?_⟩
        by_cases hlast : j + 1 = K
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hv]; dsimp
        have hd1 : step1DVert t p2 (j - K) < K + 1 := hdv2.2.2.1 (j - K) (by omega)
        have hd2 : step1DVert t p2 ((j - K + 1) % K) < K + 1 := hdv2.2.2.1 _ (Nat.mod_lt _ (by omega))
        refine ⟨hd1, hd2, fun heq => ?_⟩
        have harg := hdv2.2.2.2 (j - K) (by omega) ((j - K + 1) % K) (Nat.mod_lt _ (by omega)) heq
        by_cases hlast : j - K + 1 = K
        · rw [hlast, Nat.mod_self] at harg; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at harg; omega
      · rw [hv]; dsimp; omega
    refine ⟨⟨⟨⟨hwf2.1, hwf2.2.1⟩, hwf2.2.2⟩, ?_⟩, hmatch.2⟩
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hmatch.1
  · intro w hw
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with rfl | rfl
    · exact ⟨by omega, by simpa using hrv_in.1⟩
    · exact ⟨by omega, by simpa using hrv_in.2⟩
  · intro w hw
    have hw' : w < t + 2 := by change w < t + 1 + 1 at hw; omega
    by_cases h0 : w = 0
    · right; subst h0; simp [step1State]
    · by_cases hK : w = K
      · right; subst hK; simp [step1State, K]
      · left
        have hr := hrv_rev w hw' h0 hK
        simp only [step1State, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact hr.1 h
        · exact hr.2 h
  · simp [step1State]
  · intro j hj
    have hlt : j < 2 * K + 1 := by
      simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj
      rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
    exact ⟨by omega, by rw [hlen1]; exact hun j hj⟩
  · intro j hj
    have hlt : j < 2 * K + 1 := by
      simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
    exact ⟨by omega, by rw [hlen1]; exact hre j hj⟩
  · intro j hj hre_mem
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hre_mem
    rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hre_mem with h | h | h | h | h <;> omega
  · intro j hj
    by_cases h0 : j = 0 ∨ j = t ∨ j = K ∨ j = K + t ∨ j = 2 * K
    · right; rcases h0 with rfl | rfl | rfl | rfl | rfl <;> simp [step1State, K]
    · left
      simp only [step1State, List.mem_append, List.mem_map, List.mem_range]
      by_cases hlt : j < K
      · left; exact ⟨j - 1, by omega, by omega⟩
      · right; exact ⟨j - (K + 1), by omega, by omega⟩

private lemma step1State_getD_spec (t : ℕ) (p : List ℕ) (e : ℕ) (he : e < 2 * (t + 1) + 1) :
    let K := t + 1
    (step1State t p).edges.getD e (0, 0, 2) =
      if e < K then (e, (e + 1) % K, 0)
      else if e < 2 * K then (step1DVert t p (e - K), step1DVert t p ((e - K + 1) % K), 1)
      else (0, K, 2) := by
  have hlen : (step1State t p).edges.length = 2 * (t + 1) + 1 := step1State_edges_len t p
  have he' : e < (step1State t p).edges.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he', Option.getD_some]
  rcases step1State_edges_spec t p e he' with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨h3, hv⟩
  · simp only [h1, ↓reduceIte]; exact hv
  · simp only [show ¬ e < t + 1 by omega, h2, ↓reduceIte]; exact hv
  · simp only [show ¬ e < t + 1 by omega, show ¬ e < 2 * (t + 1) by omega, ↓reduceIte]; exact hv

private lemma checkIso_step1_swapCD {t : ℕ} (ht : 2 ≤ t) {p : List ℕ} (hp : IsPerm t p) :
    checkIso (step1State t p) (step1State t (invPerm t p)) true (isoSwapCD t p).1 (isoSwapCD t p).2 = true := by
  let K := t + 1
  obtain ⟨hp2, hinv_get, hdv_inv⟩ := invPerm_spec hp
  obtain ⟨hdv_pos, hdv_invp, _, _⟩ := step1DVert_spec hp
  obtain ⟨_, hbounds, _⟩ := isPerm_props hp
  have hv_at : ∀ w < K + 1, ∀ d, (isoSwapCD t p).1.getD w d =
      if w = 0 then K else if w = K then 0 else step1DVert t p w := by
    intro w hw d
    rw [isoSwapCD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
      Option.map_some, Option.getD_some]
    by_cases h0 : w = 0
    · subst h0; simp [K]
    · by_cases hK : w = t + 1
      · subst hK; simp [show (t + 1 == 0) = false from beq_false_of_ne (by omega), K]
      · simp only [show (w == 0) = false from beq_false_of_ne h0,
          show (w == t + 1) = false from beq_false_of_ne hK, Bool.false_eq_true, ↓reduceIte,
          if_neg h0, if_neg (show w ≠ K by omega)]
        exact hinv_get w (by omega) (by omega)
  have he_at : ∀ j < 2 * K + 1, ∀ d, (isoSwapCD t p).2.getD j d =
      if j < K then K + j else if j < 2 * K then j - K else 2 * K := by
    intro j hj d
    rw [List.getD_eq_getElem?_getD]; dsimp only [isoSwapCD]
    by_cases h1 : j < t + 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_range h1]
      simp [show j < K by omega, K]
    · by_cases h2 : j < 2 * (t + 1)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        have hlt : j - ((List.range (t + 1)).map (fun j => t + 1 + j)).length < t + 1 := by simp; omega
        rw [List.getElem?_range hlt]
        simp [show ¬ j < K by omega, show j < 2 * K by omega, K]
      · rw [List.getElem?_append_right (by simp; omega)]
        have hz : j - ((List.range (t + 1)).map (fun j => t + 1 + j) ++ List.range (t + 1)).length = 0 := by simp; omega
        rw [hz]; simp [show ¬ j < K by omega, show ¬ j < 2 * K by omega, K]
  apply checkIso_step1_of_maps ht hp hp2 true (isoSwapCD t p).1 (isoSwapCD t p).2
  · simp [isoSwapCD]
  · simp [isoSwapCD]; omega
  · intro v hv
    simp only [isoSwapCD, List.mem_map, List.mem_range]
    by_cases h0 : v = 0
    · exact ⟨K, by omega, by subst h0; simp [K]⟩
    · by_cases hK : v = K
      · exact ⟨0, by omega, by subst hK; simp [K]⟩
      · have hb := hbounds (v - 1) (by omega)
        refine ⟨p.getD (v - 1) 0, by omega, ?_⟩
        simp only [show (p.getD (v - 1) 0 == 0) = false from beq_false_of_ne (by omega),
          show (p.getD (v - 1) 0 == t + 1) = false from beq_false_of_ne (by omega),
          Bool.false_eq_true, ↓reduceIte]
        rw [hinv_get _ hb.1 hb.2, hdv_invp (v - 1) (by omega)]; omega
  · intro i hi
    simp only [isoSwapCD, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    by_cases h1 : i < K
    · left; right; omega
    · by_cases h2 : i < 2 * K
      · left; left; exact ⟨i - K, by omega, by omega⟩
      · right; omega
  · constructor
    · rw [hv_at 0 (by omega)]; simp [K]
    · rw [hv_at K (by omega)]; simp [show K ≠ 0 by omega]
  · intro w hw h0 hK
    rw [hv_at w (by omega), if_neg h0, if_neg hK]
    have := hdv_pos w (by omega) (by omega); omega
  · intro j hj
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj ⊢
    rcases hj with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · right; rw [he_at (r + 1) (by omega)]; simp only [show r + 1 < K by omega, ↓reduceIte]
      exact ⟨r, hr, by omega⟩
    · left; rw [he_at (r + (t + 1 + 1)) (by omega)]
      simp only [show ¬ r + (t + 1 + 1) < K by omega, show r + (t + 1 + 1) < 2 * K by omega, ↓reduceIte]
      exact ⟨r, hr, by omega⟩
  · intro j hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | hj | hj | hj | hj
    · rw [he_at 0 (by omega)]; simp [K]
    · rw [hj, he_at t (by omega)]; simp [show t < K by omega, K]
    · rw [hj, he_at K (by omega)]; simp [K]
    · rw [hj, he_at (K + t) (by omega)]; simp [show ¬ K + t < K by omega, show K + t < 2 * K by omega, K]
    · rw [hj, he_at (2 * K) (by omega)]; simp [show ¬ 2 * K < K by omega, K]
  · intro j hj
    dsimp only
    rw [step1State_getD_spec t (invPerm t p) j hj, he_at j hj]
    by_cases h1 : j < t + 1
    · simp only [h1, show j < K by omega, ↓reduceIte]
      rw [step1State_getD_spec t p (K + j) (by omega)]
      simp only [show ¬ K + j < t + 1 by omega, show K + j < 2 * (t + 1) by omega, ↓reduceIte,
        show K + j - (t + 1) = j by omega]
      refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
      · rw [hv_at j (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; simp [step1DVert, K]
        · simp [hj0, show j ≠ K by omega]
      · rw [hv_at ((j + 1) % K) (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega)))]
        by_cases hm0 : (j + 1) % K = 0
        · rw [hm0]; simp [step1DVert, K]
        · simp [hm0, show (j + 1) % K ≠ K by have := Nat.mod_lt (j + 1) (show 0 < K by omega); omega]; rfl
    · by_cases h2 : j < 2 * (t + 1)
      · simp only [h1, h2, show ¬ j < K by omega, show j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (j - K) (by omega)]
        simp only [show j - K < t + 1 by omega, ↓reduceIte]
        have hv_dv : ∀ r < K, (isoSwapCD t p).1.getD (step1DVert t (invPerm t p) r) (t + 2) = r := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0; simp only [step1DVert, beq_self_eq_true, ↓reduceIte]
            rw [hv_at K (by omega)]; simp [show K ≠ 0 by omega]
          · rw [hdv_inv r (by omega) (by omega)]
            have hb := hbounds (r - 1) (by omega)
            rw [hv_at _ (by omega), if_neg (by omega), if_neg (by omega), hdv_invp (r - 1) (by omega)]
            omega
        refine ⟨rfl, Or.inl ⟨hv_dv (j - K) (by omega), hv_dv ((j - K + 1) % K) (Nat.mod_lt _ (by omega))⟩⟩
      · simp only [h1, h2, show ¬ j < K by omega, show ¬ j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (2 * K) (by omega)]
        simp only [show ¬ 2 * K < t + 1 by omega, show ¬ 2 * K < 2 * (t + 1) by omega, ↓reduceIte]
        refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
        · rw [hv_at 0 (by omega)]; simp [K]
        · rw [hv_at K (by omega)]; simp [show K ≠ 0 by omega]

private lemma checkIso_step1_revC {t : ℕ} (ht : 2 ≤ t) {p : List ℕ} (hp : IsPerm t p) :
    checkIso (step1State t p) (step1State t (revCPerm p)) false (isoRevC t).1 (isoRevC t).2 = true := by
  let K := t + 1
  obtain ⟨hp2, hdv_rev⟩ := revCPerm_spec hp
  obtain ⟨hdv_pos, _, _, _⟩ := step1DVert_spec hp
  have hv_at : ∀ w < K + 1, ∀ d, (isoRevC t).1.getD w d =
      if w = 0 then 0 else if w = K then K else K - w := by
    intro w hw d
    rw [isoRevC, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
      Option.map_some, Option.getD_some]
    by_cases h0 : w = 0
    · subst h0; simp
    · by_cases hK : w = t + 1
      · subst hK; simp [show (t + 1 == 0) = false from beq_false_of_ne (by omega), K]
      · simp [show (w == 0) = false from beq_false_of_ne h0,
          show (w == t + 1) = false from beq_false_of_ne hK, h0, hK, K]
  have he_at : ∀ j < 2 * K + 1, ∀ d, (isoRevC t).2.getD j d =
      if j < K then t - j else if j < 2 * K then j else 2 * K := by
    intro j hj d
    rw [List.getD_eq_getElem?_getD]; dsimp only [isoRevC]
    by_cases h1 : j < t + 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_map, List.getElem?_range h1]
      simp [show j < K by omega]
    · by_cases h2 : j < 2 * (t + 1)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        have hlt : j - ((List.range (t + 1)).map (fun j => t - j)).length < t + 1 := by simp; omega
        rw [List.getElem?_map, List.getElem?_range hlt]
        simp [show ¬ j < K by omega, show j < 2 * K by omega]; omega
      · rw [List.getElem?_append_right (by simp; omega)]
        have hz : j - ((List.range (t + 1)).map (fun j => t - j) ++ (List.range (t + 1)).map (fun j => t + 1 + j)).length = 0 := by
          simp; omega
        rw [hz]; simp [show ¬ j < K by omega, show ¬ j < 2 * K by omega, K]
  apply checkIso_step1_of_maps ht hp hp2 false (isoRevC t).1 (isoRevC t).2
  · simp [isoRevC]
  · simp [isoRevC]; omega
  · intro v hv
    simp only [isoRevC, List.mem_map, List.mem_range]
    by_cases h0 : v = 0
    · exact ⟨0, by omega, by subst h0; simp⟩
    · by_cases hK : v = K
      · exact ⟨K, by omega, by subst hK; simp [K]⟩
      · refine ⟨K - v, by omega, ?_⟩
        simp only [show (K - v == 0) = false from beq_false_of_ne (by omega),
          show (K - v == t + 1) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte]
        omega
  · intro i hi
    simp only [isoRevC, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    by_cases h1 : i < K
    · left; left; exact ⟨t - i, by omega, by omega⟩
    · by_cases h2 : i < 2 * K
      · left; right; exact ⟨i - K, by omega, by omega⟩
      · right; omega
  · constructor
    · rw [hv_at 0 (by omega)]; simp
    · rw [hv_at K (by omega)]; simp [K]
  · intro w hw h0 hK
    rw [hv_at w (by omega), if_neg h0, if_neg hK]; omega
  · intro j hj
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj ⊢
    rcases hj with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · left; rw [he_at (r + 1) (by omega)]; simp only [show r + 1 < K by omega, ↓reduceIte]
      exact ⟨t - 2 - r, by omega, by omega⟩
    · right; rw [he_at (r + (t + 1 + 1)) (by omega)]
      simp only [show ¬ r + (t + 1 + 1) < K by omega, show r + (t + 1 + 1) < 2 * K by omega, ↓reduceIte]
      exact ⟨r, hr, rfl⟩
  · intro j hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | hj | hj | hj | hj
    · rw [he_at 0 (by omega)]; simp [K]
    · rw [hj, he_at t (by omega)]; simp [show t < K by omega]
    · rw [hj, he_at K (by omega)]; simp [K]
    · rw [hj, he_at (K + t) (by omega)]; simp [show ¬ K + t < K by omega, show K + t < 2 * K by omega, K]
    · rw [hj, he_at (2 * K) (by omega)]; simp [show ¬ 2 * K < K by omega, K]
  · intro j hj
    dsimp only
    rw [step1State_getD_spec t (revCPerm p) j hj, he_at j hj]
    by_cases h1 : j < t + 1
    · simp only [h1, show j < K by omega, ↓reduceIte]
      rw [step1State_getD_spec t p (t - j) (by omega)]
      simp only [show t - j < t + 1 by omega, ↓reduceIte]
      refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
      · rw [hv_at j (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [if_neg hj0, if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hv_at ((j + 1) % K) (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega)))]
        by_cases hlast : j = t
        · subst hlast; simp [K]
        · rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_neg (by omega)]; omega
    · by_cases h2 : j < 2 * (t + 1)
      · simp only [h1, h2, show ¬ j < K by omega, show j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p j (by omega)]
        simp only [h1, h2, ↓reduceIte]
        have hv_dv : ∀ r < K, (isoRevC t).1.getD (step1DVert t (revCPerm p) r) (t + 2) = step1DVert t p r := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0; simp only [step1DVert, beq_self_eq_true, ↓reduceIte]
            rw [hv_at K (by omega)]; simp [K]
          · rw [hdv_rev r (by omega) (by omega)]
            have hd := hdv_pos r (by omega) (by omega)
            rw [hv_at _ (by omega), if_neg (by omega), if_neg (by omega)]; omega
        refine ⟨rfl, Or.inl ⟨hv_dv (j - K) (by omega), hv_dv ((j - K + 1) % K) (Nat.mod_lt _ (by omega))⟩⟩
      · simp only [h1, h2, show ¬ j < K by omega, show ¬ j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (2 * K) (by omega)]
        simp only [show ¬ 2 * K < t + 1 by omega, show ¬ 2 * K < 2 * (t + 1) by omega, ↓reduceIte]
        refine ⟨rfl, Or.inl ⟨by rw [hv_at 0 (by omega)]; simp, by rw [hv_at K (by omega)]; simp [K]⟩⟩

private lemma checkIso_step1_revD {t : ℕ} (ht : 2 ≤ t) {p : List ℕ} (hp : IsPerm t p) :
    checkIso (step1State t p) (step1State t (revDPerm t p)) false (isoRevD t).1 (isoRevD t).2 = true := by
  let K := t + 1
  obtain ⟨hp2, hdv_rev⟩ := revDPerm_spec hp
  have hv_at : ∀ w < K + 1, ∀ d, (isoRevD t).1.getD w d = w := by
    intro w hw d
    rw [isoRevD, List.getD_eq_getElem?_getD, List.getElem?_range hw, Option.getD_some]
  have he_at : ∀ j < 2 * K + 1, ∀ d, (isoRevD t).2.getD j d =
      if j < K then j else if j < 2 * K then K + (t - (j - K)) else 2 * K := by
    intro j hj d
    rw [List.getD_eq_getElem?_getD]; dsimp only [isoRevD]
    by_cases h1 : j < t + 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_range h1]
      simp [show j < K by omega]
    · by_cases h2 : j < 2 * (t + 1)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        have hlt : j - (List.range (t + 1)).length < t + 1 := by simp; omega
        rw [List.getElem?_map, List.getElem?_range hlt]
        simp [show ¬ j < K by omega, show j < 2 * K by omega, K]
      · rw [List.getElem?_append_right (by simp; omega)]
        have hz : j - (List.range (t + 1) ++ (List.range (t + 1)).map (fun j => t + 1 + (t - j))).length = 0 := by
          simp; omega
        rw [hz]; simp [show ¬ j < K by omega, show ¬ j < 2 * K by omega, K]
  apply checkIso_step1_of_maps ht hp hp2 false (isoRevD t).1 (isoRevD t).2
  · simp [isoRevD]
  · simp [isoRevD]; omega
  · intro v hv; simp [isoRevD, hv]
  · intro i hi
    simp only [isoRevD, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    by_cases h1 : i < K
    · left; left; exact h1
    · by_cases h2 : i < 2 * K
      · left; right; exact ⟨t - (i - K), by omega, by omega⟩
      · right; omega
  · exact ⟨by rw [hv_at 0 (by omega)]; simp, by rw [hv_at K (by omega)]; simp [K]⟩
  · intro w hw h0 hK; rw [hv_at w (by omega)]; exact ⟨h0, hK⟩
  · intro j hj
    simp only [step1State, List.mem_append, List.mem_map, List.mem_range] at hj ⊢
    rcases hj with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · left; rw [he_at (r + 1) (by omega)]; simp only [show r + 1 < K by omega, ↓reduceIte]
      exact ⟨r, hr, rfl⟩
    · right; rw [he_at (r + (t + 1 + 1)) (by omega)]
      simp only [show ¬ r + (t + 1 + 1) < K by omega, show r + (t + 1 + 1) < 2 * K by omega, ↓reduceIte]
      exact ⟨t - 2 - r, by omega, by omega⟩
  · intro j hj
    simp only [step1State, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | hj | hj | hj | hj
    · rw [he_at 0 (by omega)]; simp [K]
    · rw [hj, he_at t (by omega)]; simp [show t < K by omega]
    · rw [hj, he_at K (by omega)]; simp [K]
    · rw [hj, he_at (K + t) (by omega)]; simp [show ¬ K + t < K by omega, show K + t < 2 * K by omega, K]
    · rw [hj, he_at (2 * K) (by omega)]; simp [show ¬ 2 * K < K by omega, K]
  · intro j hj
    dsimp only
    rw [step1State_getD_spec t (revDPerm t p) j hj, he_at j hj]
    by_cases h1 : j < t + 1
    · simp only [h1, show j < K by omega, ↓reduceIte]
      rw [step1State_getD_spec t p j (by omega)]
      simp only [h1, ↓reduceIte]
      refine ⟨rfl, Or.inl ⟨hv_at j (by omega) _, hv_at ((j + 1) % K) (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))) _⟩⟩
    · by_cases h2 : j < 2 * (t + 1)
      · simp only [h1, h2, show ¬ j < K by omega, show j < 2 * K by omega, ↓reduceIte]
        set r := j - K
        have hr : r < K := by omega
        rw [step1State_getD_spec t p (K + (t - r)) (by omega)]
        simp only [show ¬ K + (t - r) < t + 1 by omega, show K + (t - r) < 2 * (t + 1) by omega,
          ↓reduceIte, show K + (t - r) - (t + 1) = t - r by omega]
        have hd1 := (step1DVert_spec hp2).2.2.1 r hr
        have hd2 := (step1DVert_spec hp2).2.2.1 ((r + 1) % K) (Nat.mod_lt _ (by omega))
        rw [hv_at _ hd1, hv_at _ hd2]
        refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
        · by_cases hr0 : r = 0
          · rw [hr0]; simp [step1DVert]
          · rw [hdv_rev r (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
            congr 1; omega
        · by_cases hlast : r = t
          · rw [hlast]; simp [step1DVert, K]
          · rw [Nat.mod_eq_of_lt (by omega), hdv_rev (r + 1) (by omega) (by omega)]
            congr 1; omega
      · simp only [h1, h2, show ¬ j < K by omega, show ¬ j < 2 * K by omega, ↓reduceIte]
        rw [step1State_getD_spec t p (2 * K) (by omega)]
        simp only [show ¬ 2 * K < t + 1 by omega, show ¬ 2 * K < 2 * (t + 1) by omega, ↓reduceIte]
        refine ⟨rfl, Or.inl ⟨hv_at 0 (by omega) _, hv_at K (by omega) _⟩⟩

private lemma canonD4_spec (t : ℕ) (p : List ℕ) :
    (canonD4 t p).2.2.2 = d4Image t p (canonD4 t p).1 (canonD4 t p).2.1 (canonD4 t p).2.2.1 := by
  have haux : ∀ (ops : List (Bool × Bool × Bool)) (init : Bool × Bool × Bool × List ℕ),
      init.2.2.2 = d4Image t p init.1 init.2.1 init.2.2.1 →
      let res := ops.foldl (fun best (sw, rC, rD) =>
        let img := d4Image t p sw rC rD
        if lexLe img best.2.2.2 then (sw, rC, rD, img) else best) init
      res.2.2.2 = d4Image t p res.1 res.2.1 res.2.2.1 := by
    intro ops
    induction ops with
    | nil => intro init h; exact h
    | cons op rest ih =>
      intro init h
      rcases op with ⟨sw, rC, rD⟩
      dsimp only [List.foldl_cons]
      apply ih
      split_ifs
      · rfl
      · exact h
  exact haux _ (false, false, false, p) (by simp [d4Image])

private lemma d4_pullback {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (t : ℕ) (ht2 : 2 ≤ t) (_ht6 : t ≤ 6) (p : List ℕ)
    (hlen : p.length = t) (hcov : ∀ j, 1 ≤ j → j ≤ t → j ∈ p)
    (ρ : Realization G' L X (step1State t p)) :
    Nonempty (Realization G' L X (step1State t (canonD4 t p).2.2.2)) := by
  have hp : IsPerm t p := ⟨hlen, hcov⟩
  set sw := (canonD4 t p).1
  set rC := (canonD4 t p).2.1
  set rD := (canonD4 t p).2.2.1
  set img := (canonD4 t p).2.2.2
  have himg : img = d4Image t p sw rC rD := canonD4_spec t p
  set p1 := if sw then invPerm t p else p
  have hp1 : IsPerm t p1 := by
    by_cases hsw : sw = true
    · rw [show p1 = invPerm t p by simp [p1, hsw]]; exact (invPerm_spec hp).1
    · rw [show p1 = p by simp [p1, Bool.eq_false_iff.mpr hsw]]; exact hp
  have ρ1 : Realization G' L X (step1State t p1) := by
    by_cases hsw : sw = true
    · rw [show p1 = invPerm t p by simp [p1, hsw]]
      exact iso_pullback ρ true (isoSwapCD t p).1 (isoSwapCD t p).2 (checkIso_step1_swapCD ht2 hp)
    · rw [show p1 = p by simp [p1, Bool.eq_false_iff.mpr hsw]]; exact ρ
  set p2 := if rC then revCPerm p1 else p1
  have hp2 : IsPerm t p2 := by
    by_cases hrC : rC = true
    · rw [show p2 = revCPerm p1 by simp [p2, hrC]]; exact (revCPerm_spec hp1).1
    · rw [show p2 = p1 by simp [p2, Bool.eq_false_iff.mpr hrC]]; exact hp1
  have ρ2 : Realization G' L X (step1State t p2) := by
    by_cases hrC : rC = true
    · rw [show p2 = revCPerm p1 by simp [p2, hrC]]
      exact iso_pullback ρ1 false (isoRevC t).1 (isoRevC t).2 (checkIso_step1_revC ht2 hp1)
    · rw [show p2 = p1 by simp [p2, Bool.eq_false_iff.mpr hrC]]; exact ρ1
  have ρ3 : Realization G' L X (step1State t img) := by
    rw [himg, d4Image]
    by_cases hrD : rD = true
    · simp only [hrD, ↓reduceIte]
      exact iso_pullback ρ2 false (isoRevD t).1 (isoRevD t).2 (checkIso_step1_revD ht2 hp2)
    · simp only [Bool.eq_false_iff.mpr hrD, Bool.false_eq_true, ↓reduceIte]
      exact ρ2
  exact ⟨ρ3⟩

/-! ## Section 8: Minimal Edge-Partition Exact Farkas DAG (`22` nodes, `382` leaves, depth ≤ 2) -/

private abbrev T := true
private abbrev F := false
private abbrev LB := List (Bool × Nat × Nat × Nat × List Nat)
private abbrev S1B := List (List Nat × Nat × List Nat)

private def st_0 : GState := step1State 4 [2,1,4,3]
private def st_1 : GState := step1State 5 [2,1,4,5,3]
private def st_2 : GState := step1State 5 [2,1,5,4,3]
private def st_3 : GState := step1State 6 [2,1,4,3,6,5]
private def st_9 : GState := step1State 6 [2,1,4,5,6,3]
private def st_10 : GState := step1State 6 [2,1,4,6,5,3]
private def st_11 : GState := step1State 6 [2,1,5,4,6,3]
private def st_12 : GState := step1State 6 [2,1,5,6,3,4]
private def st_18 : GState := step1State 6 [2,1,5,6,4,3]
private def st_19 : GState := step1State 6 [2,1,6,4,5,3]
private def st_20 : GState := step1State 6 [2,1,6,5,4,3]
private def st_28 : GState := step1State 6 [2,3,1,5,6,4]
private def st_29 : GState := step1State 6 [2,3,1,6,4,5]
private def st_30 : GState := step1State 6 [2,3,1,6,5,4]
private def st_31 : GState := step1State 6 [3,2,1,6,5,4]
private def st_32 : GState := step1State 6 [3,2,6,1,5,4]
private def st_100 : GState := expandState st_20 true 1 4
private def st_101 : GState := expandState st_20 true 1 11
private def st_102 : GState := expandState st_31 true 3 1
private def st_103 : GState := expandState st_31 true 3 5
private def st_104 : GState := expandState st_31 true 3 9
private def st_105 : GState := expandState st_31 true 3 11

private def lf_100 : LB := [(F,2,0,2,[0x2624254b1b5d22,0x27262d4941dd22,0x18b0231a7784142]),(F,2,7,3,[0xca5b2533a0122,0x195020db3120142,0x18ab1ca67784142,0x92ad8d989103,0x255020e533bc343,0x24b0231b313c343]),(F,2,8,3,[0xca5b2537a0122,0x31604634e2984162,0x18ab1b4e2984142,0x12a810729bd125,0x1255b1a714c323]),(F,2,9,2,[0x18ab64a717a0142,0x95408c69d103,0x254b1b4e29c4343]),(T,2,0,4,[0x71de14a96c950162,0xe3bc292c08c950182,0x7358482928150162,0x39ac59528150142,0xca58da744c124]),(T,2,1,1,[0x32a04634e2a04162,0x12558e549bd123]),(T,2,3,1,[0x195023074120142,0x24ab9d24d3bc343]),(T,2,4,2,[0xe6b09412031828d82,0xe68c9412031814d82,0xe3be33a486b524182,0xe3be33a498b2a4182]),(T,2,5,2,[0xe3a03120e542a8d82,0xe6b0910a0542a8d82,0xe3be305b2549a4182,0xe68d708bc549a4182]),(T,2,6,4,[0x13a09e14aa04635d82,0x9d048496041b5d62,0x9d2435a92179dd62,0x4e9262ca941dd42,0x26652d8d3a0124]),(T,2,7,5,[0xca5b2549a0122,0xc558e549a0122,0x18ab64a93784142,0x3296369e82784164,0x24b0231a7a09147,0x255020e549bc345]),(T,2,8,1,[0x3160464a88784162,0x27411da35a9323]),(T,2,9,2,[0xe3bc29a4864828d82,0x38e84d243594d42,0x39ac5aa74120142,0xe6b0902ce82784182]),(T,2,10,1,[0xe68d7088502a28d82,0xe3be2464a932a4182]),(T,2,11,1,[0xe3a031232545a8d82,0xe68e7413e302a4182]),(T,2,12,2,[0x3156ca49a7784162,0x32a041ce82784162,0x24b02329269d143,0x952c73a09103]),(T,2,13,4,[0x316041ca933a0162,0xc55b1b4120122,0x3296c95267784164,0x25502325499d143,0x952c6da09103,0x24b020db413c345]),(T,2,14,5,[0x18ab1b674120146,0x3296c95267784162,0x65408c6ce82784182,0x25502325499d145,0x496041ca933bc365,0x254b6367413c343]),(T,2,15,3,[0x18b020e549a0142,0x3156c69c54784162,0x65408369c54784182,0x952d92a4d105,0x496041b4e2a3c363]),(T,2,16,1,[0xe6b0910a0549a8d82,0xe3be30a486b2a4182]),(T,2,17,1,[0x32a0464a917a0162,0x24ab1b4e2a44343])]
private lemma chk_lf_100 : checkLeafBatch st_100 lf_100 = true := by decide
private lemma exp_100 : checkFarkas st_100 [2] 0 [0x18b020da7784142] = true := by decide
private lemma cov_100 : checkCover st_100 [2] [] (lf_100.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_100 : ([2] : List Nat).all (fun e => decide (e < st_100.edges.length)) = true := by decide
private theorem node_100_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_100) : False := by
  have hwf : ∀ e ∈ ([2] : List ℕ), e < st_100.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_100 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [2] hwf 0 [0x18b020da7784142] exp_100
  have hcov := List.all_eq_true.mp cov_100 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_100 chk_lf_100 isE u a hlf ρ'

private def lf_101 : LB := [(F,2,0,2,[0x4c484a9701b5d42,0x9c9905a92179dd62,0x62918d3a0102]),(F,2,7,7,[0x194b832533a0142,0xca20db3120124,0x18a464a67784142,0x315701ca67784164,0x194463662784142,0x1255c18d989129,0x12a20e533bc327]),(F,2,8,3,[0x194b832537a0142,0x18a4634e2984142,0x315701b4e2984162,0x9510729bd105,0x24ab831a714c343]),(F,2,9,1,[0x18a464a717a0142,0x18ab80e42784142,0x25441b4e29c4343]),(T,2,0,2,[0x71de14948c950162,0x735905a928150162,0x194b80da744c142]),(T,2,1,1,[0x19441ca937a0142,0x24ab831a7150343]),(T,2,3,1,[0xca23074120122,0x495709d24d3bc363]),(T,2,4,2,[0xe3a031832549a8d82,0xe68c9412031594d82,0xe6b09413e2b524182,0xe3be301ca932a4182]),(T,2,5,1,[0xe6b08b88502a4cd82,0xe3be301ca85524182]),(T,2,6,6,[0x9d0484a970635d62,0x13a09e149570635d82,0x4e82424a41b5d42,0x9d2432292179dd64,0x9d24c82ca941dd62,0x4cca5c18d3a0146]),(T,2,7,5,[0x194b832549a0142,0x18ab80e549a0142,0x3157064a93784162,0x652e0369e82784184,0x125231a7a09127,0x12a20e549bc325]),(T,2,8,2,[0x18a464a88784142,0x329701ca88784162,0x27411dac229323,0x4e823b470595343]),(T,2,9,2,[0xe3bc29a48705a8d82,0x38e84d243214d42,0x39ac22a74120142,0xe6b20b2ce82784182]),(T,2,10,1,[0xe68c8b88502a28d82,0xe3be3064a932a4182]),(T,2,11,1,[0xe6b2110a0545a8d82,0xe3be33a48642a4182]),(T,2,12,2,[0x62ae0ca49a7784182,0x19441ce82784142,0x1252329269d123,0x12a5c073a09123]),(T,2,13,4,[0x18a41ca933a0142,0x18ab831b4120142,0x652e0c95267784184,0x12a2325499d123,0x12a5c06da09123,0x12520db413c325]),(T,2,14,3,[0x315701b674120162,0x652e0c95267784182,0x3288c6ce82784162,0x12520e5499d125,0x4a9706367413c363]),(T,2,15,3,[0xc520e549a0122,0x62ae0c69c54784182,0x3288369c54784162,0x12a5c192a4d123,0x12a5c072a4d123,0x24a4634e2a3c343]),(T,2,16,1,[0xe3a0318524c228d82,0xe68e7413e2b2a4182]),(T,2,17,1,[0x194464a917a0142,0x495701b4e2a44363])]
private lemma chk_lf_101 : checkLeafBatch st_101 lf_101 = true := by decide
private lemma exp_101 : checkFarkas st_101 [2] 0 [0xc520da7784122] = true := by decide
private lemma cov_101 : checkCover st_101 [2] [] (lf_101.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_101 : ([2] : List Nat).all (fun e => decide (e < st_101.edges.length)) = true := by decide
private theorem node_101_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_101) : False := by
  have hwf : ∀ e ∈ ([2] : List ℕ), e < st_101.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_101 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [2] hwf 0 [0xc520da7784122] exp_101
  have hcov := List.all_eq_true.mp cov_101 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_101 chk_lf_101 isE u a hlf ρ'

private def lf_102 : LB := [(F,2,0,1,[0x9892188ced22cd62,0x4e48845ec2a8142]),(F,2,7,4,[0x74e484862f614d64,0x71e42845e45a8164,0x3158d98903884162,0x32c8d98903884162,0x14b634e38c1323,0x145234e38c1323]),(F,2,8,2,[0x3148d3a053884162,0x296c69e538c1343,0x52d8f1a12e3]),(F,2,9,2,[0x196c69c71824142,0x14523e33921323,0x14b634e814c323]),(T,2,0,1,[0xe3ca934c22f22cd82,0xe6b0aa0c468150182]),(T,2,1,2,[0x196c69d10984142,0x28ac7c674921343,0x52c8d38e33a09363]),(T,2,3,2,[0x18a47ce92424142,0x296c69c738c1343,0x52d8d3a0549c4363]),(T,2,4,1,[0xe6be214a254994d82,0xe38e301508c5a8182]),(T,2,5,1,[0xe6b0b490e304a8d82,0xe3a0549ac8f884182]),(T,2,6,2,[0x13a090388545635d82,0x13a09038854b235d82,0xe3ca865b1f1824182,0xe3ca86291f1824182]),(T,2,7,2,[0xe3d2484862f22cd82,0xe3ce42845e42a8182,0x3158d3cc71824162,0x52d8d3d0481c4363]),(T,2,8,7,[0x196c78e549a4144,0x3148d3ca93804162,0x3158d3a282804162,0x3148f1a282804166,0x145634f2a4d325,0x14b234e8a09327,0x296c78e549c0345]),(T,2,9,1,[0x32c8f1ca89804162,0x274120ed615523]),(T,2,10,1,[0xe3a0545062f62cd82,0xe690b3a4871824182]),(T,2,11,1,[0xe6b274120710a8d82,0xe3ca8b291f1824182]),(T,2,12,1,[0xe38e2148a9322cd82,0xe6be3044a8c2a8182]),(T,2,13,1,[0xe38e2148a8d614d82,0xe9d248845e45a8182]),(T,2,14,3,[0x752484862f62cd62,0x74ce84862f214d62,0xea0a1119dac2a8182,0xe99e42845e42a8182,0x6591b3a4871824182,0x52d8d9d0481c4363]),(T,2,15,5,[0x62b1a7951f1824182,0x6591a7951f1824182,0x65b1a740a8f884182,0x296c9d2438c1343,0xa5926f1a1305,0x5158d3a0547c4365]),(T,2,16,2,[0x196469d13804142,0x28ac7c614921343,0x52d8d38e30a09363]),(T,2,17,2,[0x32c8d38e33824162,0x14563e34921323,0x296c69d02a4c343])]
private lemma chk_lf_102 : checkLeafBatch st_102 lf_102 = true := by decide
private lemma exp_102 : checkFarkas st_102 [2] 3 [0x38e84862f214d42,0x38e8845ec2a8142,0x196c69c71824142,0x14b634e38c1323,0xa591a7440303] = true := by decide
private lemma cov_102 : checkCover st_102 [2] [] (lf_102.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_102 : ([2] : List Nat).all (fun e => decide (e < st_102.edges.length)) = true := by decide
private theorem node_102_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_102) : False := by
  have hwf : ∀ e ∈ ([2] : List ℕ), e < st_102.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_102 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [2] hwf 3 [0x38e84862f214d42,0x38e8845ec2a8142,0x196c69c71824142,0x14b634e38c1323,0xa591a7440303] exp_102
  have hcov := List.all_eq_true.mp cov_102 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_102 chk_lf_102 isE u a hlf ρ'

private def lf_103 : LB := [(F,4,0,2,[0x26462d4911dd22,0x9c8b17b4e84a8d62,0x39ac5c223404142]),(F,4,7,2,[0x734922c4624a8d62,0x19658bda7424142,0x74c8c5c223404162,0x2a117b253388343]),(F,4,8,2,[0x65b1e3404102,0x2a119c98d3a1343,0x29658cc8d389343]),(F,4,9,4,[0x32e538bda7124162,0x1a13931a7404142,0x14b612711a1325,0xa8158d389303,0x14b2c5ed3a0323]),(T,4,0,1,[0xe6b2549a5038c0d82,0xe3882a5962f250182]),(T,4,1,1,[0xe6b2540a5038c0d82,0xe38a7423e255a8182]),(T,4,2,2,[0xe38e25612824a8d82,0xe6be25952680a8d82,0xe6be305ca93424182,0xe38e305b094104182]),(T,4,3,2,[0xcb63e63424122,0x52cb19d08d3a1363,0x54233a498d388363]),(T,4,5,4,[0x34274931a7424164,0x29659c5ed3a1343,0x296c25271189343,0x296c252711a0343,0x29659c5ed388343]),(T,4,6,1,[0x13a11f12ad4111dd82,0xe6b25434223424182]),(T,4,7,1,[0xe6be25952620a8d82,0xe3d08c5c223424182]),(T,4,8,1,[0xe6be25951024a8d82,0xe38e305b094984182]),(T,4,9,1,[0xe6b254985038c0d82,0xe3893423e255a8182]),(T,4,10,2,[0xe3a12aa498f8c0d82,0xe3882aa11f12acd82,0xe6b2549c223124182,0xe6929359623404182]),(T,4,11,1,[0x1974931e3104142,0x2a059d08d3a1343]),(T,4,12,1,[0x1972a4da7424142,0x2a056508f188343]),(T,4,13,2,[0x74dac2c4680a8d62,0xe9b4925c223424182,0x65962f25267104182,0x5422f64a93389363]),(T,4,14,6,[0x7508c2c4684a8d64,0xe9b4922c4680a8d82,0xea48b17b4e20a8d84,0x65962f25267424182,0x74dac5c223424162,0xea49708bda7124184,0x7508c5c223104164,0x5422f64a933a0363]),(T,4,15,10,[0xcb64de3124126,0x65962fa11a7404184,0x5422fa498d3a1369,0x14b6128f1a1325,0x52cb17d08d389363,0x29658be6d3a0345,0x5422fa498d388363]),(T,4,16,3,[0x1a702b1a7404142,0x32d84a4223404162,0x2a74230b11a1343,0x52e54845ed389365]),(T,4,17,3,[0x340ac25223124162,0x32cb38bda7404162,0x2972a45ed3a1343,0x14b612911a1323,0x2a13a498d388343])]
private lemma chk_lf_103 : checkLeafBatch st_103 lf_103 = true := by decide
private lemma exp_103 : checkFarkas st_103 [4] 3 [0x39ac2c4680a8d42,0xd02b1a7424122,0x39ac5c223424142,0x14b2c5ed389323,0x14b2c5ed388323] = true := by decide
private lemma cov_103 : checkCover st_103 [4] [] (lf_103.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_103 : ([4] : List Nat).all (fun e => decide (e < st_103.edges.length)) = true := by decide
private theorem node_103_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_103) : False := by
  have hwf : ∀ e ∈ ([4] : List ℕ), e < st_103.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_103 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [4] hwf 3 [0x39ac2c4680a8d42,0xd02b1a7424122,0x39ac5c223424142,0x14b2c5ed389323,0x14b2c5ed388323] exp_103
  have hcov := List.all_eq_true.mp cov_103 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_103 chk_lf_103 isE u a hlf ρ'

private def lf_104 : LB := [(F,1,0,2,[0x9c9038c145235d62,0x4c304a0ed62cd42,0x38e24c5ec5a8142]),(F,1,7,4,[0x32c8d9c9038c0162,0x3158d9c8438c0162,0x32d8f8a507984164,0x422314a6d62d543,0x422344a6d215543,0x28a47c5223cc345]),(F,1,8,4,[0xcb63c624c0122,0x3158d3a131984162,0x104a06f62d503,0x4233920ed22d543,0x4233920ed615543,0x296469c498cc343]),(F,1,9,2,[0x196c69d129c0142,0x196478c49984142,0x2139086f215523,0x145634e84cc323]),(T,1,0,6,[0xe6b16a84468950186,0x32d8d3a1300d0162,0xe3a1317916a0d0182,0xe3a1317b0aa0d0182,0x18a469c4984c144,0x71c498bd8b54c162]),(T,1,2,1,[0x18a469d02a04142,0x4132a4c6f62d543]),(T,1,3,4,[0x65b1a714a938c0184,0x6291a742633a04182,0x84674920ed22d563,0x20940e6f615523,0x296c7c5281d0343,0x28a47c5221d0343]),(T,1,4,2,[0xe6bc624c0349acd82,0x71c4980684614d62,0x38e89508c5a8142,0x735e344a932a8162]),(T,1,5,1,[0xe690b492071828d82,0xe389317b173a04182]),(T,1,6,1,[0x13a054563e2911dd82,0xe69166a49038c0182]),(T,1,7,1,[0xe3d0304a06f614d82,0x71e9210de45a8162,0x18a469e62904142]),(T,1,8,3,[0x3158d3a2924c0162,0x196c69c53a04142,0x196478c53a04142,0x4132a206f62d543,0x4132a20ed215543,0x14523c629d0323]),(T,1,9,1,[0x18ac69c49a04142,0x42749206f22d543]),(T,1,10,2,[0x18ac69d12a28142,0x18a478c52a28142,0x41221bd8b9d0343,0x41283b48b9d0343]),(T,1,11,1,[0xe3a1317b2740a8d82,0xe690aba48438c0182]),(T,1,12,1,[0xe6bc624c03462cd82,0x38e8952642a8142]),(T,1,13,1,[0xe9d0304a06f214d82,0x74e9210dec2a8162,0x19646cce2904142]),(T,1,14,1,[0x62b1b3a49038c0182,0x52c8f8a4479d0363]),(T,1,15,5,[0x32d93a49038c0162,0x6291a74262fa04184,0x845f4908ed62d565,0x20940df322d523,0x20940df3615523,0x52d8d389317d0363]),(T,1,16,5,[0x18a469c52a4c142,0x32d8d3a130a04162,0x32c8f1a130a04164,0x3158f18930a04162,0x2749086f62d525,0x274920ed215525,0x28ac69c49850343]),(T,1,17,2,[0x32d8d38a549c0162,0x3148d3a133a04162,0x42749086f615543,0x296478d099d0343])]
private lemma chk_lf_104 : checkLeafBatch st_104 lf_104 = true := by decide
private lemma exp_104 : checkFarkas st_104 [1] 0 [0xc523c624c0122] = true := by decide
private lemma cov_104 : checkCover st_104 [1] [] (lf_104.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_104 : ([1] : List Nat).all (fun e => decide (e < st_104.edges.length)) = true := by decide
private theorem node_104_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_104) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_104.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_104 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 0 [0xc523c624c0122] exp_104
  have hcov := List.all_eq_true.mp cov_104 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_104 chk_lf_104 isE u a hlf ρ'

private def lf_105 : LB := [(F,4,0,6,[0x9c98f8ad4141dd62,0x991f18154911dd62,0x4c8c844684a8d46,0x39ac844620a8d42,0x9c8ab8bda7124162,0xcb831a7124122,0x9c8ab8bda7404164,0x734922ae23104162]),(F,4,7,8,[0x74c8c844624a8d64,0x39ac844680a8d44,0x734922ae23424162,0x18b08bda7124142,0x32e2f64a67404168,0x734922ae23104166,0x14594daf1a1323,0x28b08bc93389347]),(F,4,8,2,[0x31611991a7124162,0x29719c98d3a1343,0xa5c18f1a0303]),(F,4,9,1,[0x316538bda7124162,0x1970911e3404142,0x14561271188323]),(T,4,0,1,[0xe6929348871814d82,0xe3a02a5c5ec950182]),(T,4,1,1,[0xe6b2540a5038acd82,0xe38a7423e302a8182]),(T,4,2,1,[0xe6be30952680a8d82,0xe38e2b2b094124182]),(T,4,3,2,[0x197063e63424142,0x516119d08d3a1363,0x52e33a498d388363]),(T,4,5,1,[0x32e05a11a7124162,0x153a498f1a0323]),(T,4,6,1,[0x13a11f18154941dd82,0xe6b25432e23104182]),(T,4,7,3,[0xe6be30952624a8d82,0xe3d08c844680a8d84,0xe6be2b2ca93424182,0xe3d08c2ae23124182,0xe6be2b2ca93104182]),(T,4,8,2,[0xe38e30612934a8d82,0xe6be30951020a8d82,0xe6be2b2ca88124182,0xe38e2b2b094984182]),(T,4,9,1,[0xe3a033a498f8acd82,0xe6928910e302a8182]),(T,4,10,2,[0xe3a02aa498f8acd82,0xe3882aa11f1814d82,0xe692932c223424182,0xe6b2549ae23124182]),(T,4,11,3,[0x65d2508bda7424182,0x32e8464223124162,0x31584a4e23404162,0x2974232111a1343,0x516549c5ed388365]),(T,4,12,1,[0x32e12a4da7424162,0x1456508f188323]),(T,4,13,1,[0x74e9263c620a8d62,0xe9b4922ae23424182,0x62c22f25267104182]),(T,4,14,3,[0xea4a117b4e20a8d82,0xe9b492844620a8d82,0x65c5ec95267424182,0x74dac2ae23424162,0x7508c2ae23104162,0x51611792933a1363]),(T,4,15,2,[0x197064de3124142,0x52e2fa498d3a1363,0x516117d08d3a0363]),(T,4,16,2,[0x31584a4223424162,0x62ca908bda7104184,0x32e13911e3104162,0x29709c88f1a1343,0x28ac25211188343]),(T,4,17,2,[0x18ac25223124142,0x316548bda7404162,0x52e12a45ed3a1363,0x297061291188343])]
private lemma chk_lf_105 : checkLeafBatch st_105 lf_105 = true := by decide
private lemma exp_105 : checkFarkas st_105 [4] 2 [0x39ac844680a8d42,0xcb811e3424122,0x18b08bda7124142,0x39ac2ae23104142,0x145845ed388323] = true := by decide
private lemma cov_105 : checkCover st_105 [4] [] (lf_105.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_105 : ([4] : List Nat).all (fun e => decide (e < st_105.edges.length)) = true := by decide
private theorem node_105_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_105) : False := by
  have hwf : ∀ e ∈ ([4] : List ℕ), e < st_105.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_105 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [4] hwf 2 [0x39ac844680a8d42,0xcb811e3424122,0x18b08bda7124142,0x39ac2ae23104142,0x145845ed388323] exp_105
  have hcov := List.all_eq_true.mp cov_105 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_105 chk_lf_105 isE u a hlf ρ'

private def lf_0 : LB := [(F,1,0,2,[0x62cc74254e2,0x604e31154e2,0x11092980c2]),(F,1,5,1,[0x5302610c8e2,0x5316219c0e2,0x221255840e2]),(T,1,0,2,[0xa48ce65b4102,0xa289070b4102,0x221253300e2]),(T,1,2,1,[0x41a4a2684102,0x1d0c6accc3]),(T,1,3,1,[0xa488c16b0902,0xa2ada341c102]),(T,1,4,1,[0xc6acc71a5502,0xa28904684102]),(T,1,5,1,[0xa2b426120902,0xa2b56219c102,0x41a4ac584102]),(T,1,6,2,[0x20c4b6b00e2,0x220466840e2,0x635654a0ee3,0x38d253342e3]),(T,1,7,1,[0x2204b69c0e2,0x315236342e3]),(T,1,8,1,[0xa488c16a0902,0xa2adac19c102]),(T,1,9,1,[0xa2982d4a0902,0xa6356219c102]),(T,1,10,1,[0x4408ac684102,0x38d2c6acce3])]
private lemma chk_lf_0 : checkLeafBatch st_0 lf_0 = true := by decide
private lemma exp_0 : checkFarkas st_0 [1] 1 [0x28a219c0c2,0x11092980c2] = true := by decide
private lemma cov_0 : checkCover st_0 [1] [] (lf_0.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_0 : ([1] : List Nat).all (fun e => decide (e < st_0.edges.length)) = true := by decide
private theorem node_0_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_0) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_0.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_0 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0x28a219c0c2,0x11092980c2] exp_0
  have hcov := List.all_eq_true.mp cov_0 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_0 chk_lf_0 isE u a hlf ρ'

private def lf_1 : LB := [(F,1,0,2,[0xe69d091ad902,0xe0a08a119902,0x2a54b31c0e2]),(F,1,6,1,[0xc704e2190b02,0xc7344a220102,0x548d66684102]),(T,1,0,2,[0x18b1a5076bc122,0xa952cc70bc122,0xc30944438102]),(T,1,2,1,[0xa952cc2784122,0x4106e7b4ee3]),(T,1,3,1,[0x18b73c27124b22,0x1866bc6a220122]),(T,1,4,1,[0x186385e4524b22,0x18b189af720122]),(T,1,5,3,[0x1cf69d091ad922,0x1cf0a08a119924,0x18b524af69c122,0xe2a46b31c102]),(T,1,6,1,[0x186784e2190b22,0x1867b44a220122,0xa91acce684122]),(T,1,7,1,[0x52284d7b8102,0x848d663bc303]),(T,1,8,1,[0x52284d7a0102,0x732c6973c303]),(T,1,9,1,[0x18b188e17a4b22,0x1866bdca220122]),(T,1,10,1,[0x18b1a9ed3a0b22,0x1861248e784122]),(T,1,11,1,[0x18e784e2190b22,0x18e7b44a220122,0xa91adc6684122]),(T,1,12,2,[0x18f09ccb524b22,0xc71843220102,0x84a96e7b4f03])]
private lemma chk_lf_1 : checkLeafBatch st_1 lf_1 = true := by decide
private lemma exp_1 : checkFarkas st_1 [1] 1 [0x6184a2200e2,0x2a46b31c0e2] = true := by decide
private lemma cov_1 : checkCover st_1 [1] [] (lf_1.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_1 : ([1] : List Nat).all (fun e => decide (e < st_1.edges.length)) = true := by decide
private theorem node_1_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_1) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_1.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_1 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0x6184a2200e2,0x2a46b31c0e2] exp_1
  have hcov := List.all_eq_true.mp cov_1 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_1 chk_lf_1 isE u a hlf ρ'

private def lf_2 : LB := [(F,1,0,4,[0xe69d0952d904,0xe0a123119902,0xe09ccb510b02,0x6184a4a00e2,0x2906b31c0e2]),(F,1,6,1,[0xc704e2190b02,0xc7344a4a0102,0x520d66684102]),(T,1,0,2,[0x18b511076bc122,0x18610d280bc122,0x54a9663b8102]),(T,1,2,1,[0x520dcf69c102,0x84a96613c303]),(T,1,3,1,[0x18b11c2f724b22,0x1866bc6a220122]),(T,1,4,1,[0x18b191ed3a0b22,0x1861292e784122]),(T,1,5,4,[0x1cf69d0452d922,0x1cf69d091ad922,0x1cf0a12a119924,0xe2a54b31c102,0xe2906b31c102]),(T,1,6,1,[0x186784e2510b22,0x1867b4434a0122,0xa41acce684122]),(T,1,7,1,[0xa91acc7784122,0x73da25110e3]),(T,1,8,2,[0xa452ccd7a0122,0x548c4d7a0102,0x3894973c2e3,0x732c6473c303]),(T,1,9,2,[0x18b539ed3a0b22,0x18610dcf0a0b22,0x18b1912f69c122,0x18612889784122]),(T,1,10,1,[0x18b11c2f524b22,0x1866bdc3220122]),(T,1,11,1,[0x186385eb510b22,0x18e7b4434a0122]),(T,1,12,2,[0x18f09ccb510b22,0xc7b44a4a0102,0xa41adcf69c122,0x848c4673c303])]
private lemma chk_lf_2 : checkLeafBatch st_2 lf_2 = true := by decide
private lemma exp_2 : checkFarkas st_2 [1] 1 [0x6184a4a00e2,0x2906b31c0e2] = true := by decide
private lemma cov_2 : checkCover st_2 [1] [] (lf_2.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_2 : ([1] : List Nat).all (fun e => decide (e < st_2.edges.length)) = true := by decide
private theorem node_2_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_2) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_2.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_2 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0x6184a4a00e2,0x2906b31c0e2] exp_2
  have hcov := List.all_eq_true.mp cov_2 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_2 chk_lf_2 isE u a hlf ρ'

private def lf_3 : LB := [(F,1,0,1,[0x100a04a214d02,0x20f3b58b1a4122]),(F,1,7,1,[0xc522847804122,0x91ad8d83d103]),(T,1,0,1,[0xc520c480c4122,0x21179dac5a9323]),(T,1,2,1,[0xc522a117a0122,0x1235b1a7144323]),(T,1,4,1,[0x38e252431814d42,0x39ac58c917a0142]),(T,1,5,1,[0x39a58bd091acd42,0x38e251190884142]),(T,1,6,1,[0x422f4254b2b5d42,0x38e219186884142]),(T,1,7,1,[0xcc22850884122,0x123595a78bd123]),(T,1,8,1,[0xc522848884122,0x21179dac58d323]),(T,1,9,1,[0xcc20c4f8a4122,0x1076956a844323]),(T,1,10,1,[0x38e80c603230d42,0x39a5589f1524142]),(T,1,11,1,[0x38e80c56a214d42,0x39ac845e21a4142]),(T,1,12,1,[0x38e80c6041acd42,0x39a5645e2524142]),(T,1,13,1,[0x3a110a04a214d42,0x38ef8b58b1a4142]),(T,1,14,1,[0x1d10a043230d22,0x3a2f3b4ab524142]),(F,3,0,3,[0x20f4a04b2b5d22,0x2035b08941dd22,0x203524276b0d22,0x3148a1200e2,0x20f52d8d384122]),(F,3,7,2,[0x1d018909214d22,0x1d07918b120122,0xcc22870384122,0xc56c1ea104122,0x978d6569c303]),(T,3,0,1,[0x38e18446a214d42,0x39ac589097c4142]),(T,3,2,1,[0xc522871104122,0x12f8c16c69d123]),(T,3,4,1,[0xcc845ea120122,0x12488d6569c323]),(T,3,5,1,[0x38e8490b11acd42,0x39ac845ea104142]),(T,3,6,1,[0x42235b08909dd42,0x39a5345ea120142]),(T,3,7,1,[0x38f118829230d42,0x39a55a9f1820142]),(T,3,8,1,[0x38e18446a230d42,0x39a5589117a4142]),(T,3,9,1,[0xcc24223104122,0x1317a96569d123]),(T,3,10,1,[0xcc23e30120122,0x12a88d6569c323]),(T,3,11,1,[0xcc23e2b120122,0x12a1c60569c323]),(T,3,12,2,[0x38e8492111acd42,0x38e14a871814d42,0x39a5645ea120142,0x39a47c58b104142]),(T,3,13,1,[0x38e14a871694d42,0x3a117918b120142]),(T,3,14,2,[0x1d118909214d22,0x3a2f52cad384142,0x198d845ea104142,0x12462c7181d123])]
private lemma chk_lf_3 : checkLeafBatch st_3 lf_3 = true := by decide
private lemma exp_3 : checkFarkas st_3 [1,3] 1 [0x62b4e2524102,0xe38965224102,0x330831200e2] = true := by decide
private lemma cov_3 : checkCover st_3 [1,3] [] (lf_3.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_3 : ([1,3] : List Nat).all (fun e => decide (e < st_3.edges.length)) = true := by decide
private theorem node_3_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_3) : False := by
  have hwf : ∀ e ∈ ([1,3] : List ℕ), e < st_3.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_3 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1,3] hwf 1 [0x62b4e2524102,0xe38965224102,0x330831200e2] exp_3
  have hcov := List.all_eq_true.mp cov_3 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_3 chk_lf_3 isE u a hlf ρ'

private def lf_9 : LB := [(F,1,0,2,[0x20f4254b235d22,0x20141dac5a8d22,0xe3886c2a4102]),(F,1,7,1,[0x1d00a04b214d22,0x1d0788642a4122,0xca1b1a7784122]),(T,1,0,4,[0x39ac5a9287c4144,0x38e25b0a90c4142,0x194b234e80c4142,0x1c710c854c0122,0xca1b1a7440122]),(T,1,2,2,[0xc520e117a0122,0x194b634e2884142,0x92b1708bd103,0x12a191a7144323]),(T,1,3,1,[0x39ac58e2f424d42,0x38e251490884142]),(T,1,4,1,[0x38e21b2110a4d42,0x39a552c917a0142]),(T,1,5,2,[0x38e80c4a45a8d42,0x38e21b0b10a4d42,0x39a4189f1824142,0x39ac5aa117a0142]),(T,1,6,2,[0x422f4254b235d42,0x42214958b11dd42,0x20650d8d3a0122]),(T,1,7,1,[0x38f10a043214d42,0x38f17886c2a4142,0x194b234f0784142]),(T,1,8,2,[0x1943634ef8c0142,0xc522c48884122,0x108bc4b215303,0x12a1b1a7444323]),(T,1,9,1,[0xc562c4f8a4122,0x1076906a844323]),(T,1,10,1,[0x39ac589018a8d42,0x38ef8c0642a4142]),(T,1,11,1,[0x39ac1ae2f424d42,0x38e251490884142]),(T,1,12,1,[0x38e2192110a4d42,0x39a552d917a0142]),(T,1,13,1,[0x3a110a043214d42,0x38ef8b58b524142]),(T,1,14,1,[0x1d10a04b614d22,0x3a2f3b483524142])]
private lemma chk_lf_9 : checkLeafBatch st_9 lf_9 = true := by decide
private lemma exp_9 : checkFarkas st_9 [1] 1 [0xe388642a4102,0x652d8d3a0102] = true := by decide
private lemma cov_9 : checkCover st_9 [1] [] (lf_9.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_9 : ([1] : List Nat).all (fun e => decide (e < st_9.edges.length)) = true := by decide
private theorem node_9_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_9) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_9.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_9 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0xe388642a4102,0x652d8d3a0102] exp_9
  have hcov := List.all_eq_true.mp cov_9 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_9 chk_lf_9 isE u a hlf ρ'

private def lf_10 : LB := [(F,1,0,2,[0x20f4254b635d22,0x2014958311dd22,0x652c8d3a0102]),(F,1,7,1,[0x1d00a043614d22,0x1d0788642a4122,0xca591a7784122]),(T,1,0,2,[0x39ac5a9287c4142,0x38e21b0a90c4142,0xca591a7440122]),(T,1,2,2,[0xc560e117a0122,0x194b234e2884142,0x9290708bd103,0x12a5b1a7144323]),(T,1,3,1,[0x39ac58e2f424d42,0x38e251490884142]),(T,1,4,1,[0x39a312031814d42,0x38ef8918b524142]),(T,1,5,1,[0x38e2190b10a4d42,0x39ac5aa117a0142]),(T,1,6,2,[0x422f4254b235d42,0x42214958311dd42,0x20652d8d3a0122]),(T,1,7,1,[0x38f10a043214d42,0x38f17886c2a4142,0x194b234f0784142]),(T,1,8,1,[0x194b234e8884142,0x108bc43615303]),(T,1,9,2,[0x194b634ef8a4142,0xc520c4f8a4122,0x1076916a844323,0x810d85844303]),(T,1,10,1,[0x38e80c603214d42,0x39ac589f1524142]),(T,1,11,1,[0x38e2192110a4d42,0x39ac2a9717a0142]),(T,1,12,2,[0x38e80c6045a8d42,0x39a312031614d42,0x39a4645e2524142,0x38ef8c06b2a4142]),(T,1,13,1,[0x3a110a043614d42,0x38ef8b48b524142]),(T,1,14,1,[0x1d10a043614d22,0x3a2f3b48b524142])]
private lemma chk_lf_10 : checkLeafBatch st_10 lf_10 = true := by decide
private lemma exp_10 : checkFarkas st_10 [1] 1 [0xe388642a4102,0x652d8d3a0102] = true := by decide
private lemma cov_10 : checkCover st_10 [1] [] (lf_10.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_10 : ([1] : List Nat).all (fun e => decide (e < st_10.edges.length)) = true := by decide
private theorem node_10_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_10) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_10.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_10 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0xe388642a4102,0x652d8d3a0102] exp_10
  have hcov := List.all_eq_true.mp cov_10 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_10 chk_lf_10 isE u a hlf ρ'

private def lf_11 : LB := [(F,1,0,2,[0x20f4254b635d22,0x2014948311dd22,0x652d8d3a0102]),(F,1,7,1,[0x1d00a043214d22,0x1d0788642a4122,0xca5b1a7784122]),(T,1,0,4,[0x39ac5a9287c4144,0x38e2590a90c4142,0x1943634e80c4142,0x1c710c854c0122,0xca5b1a7440122]),(T,1,2,1,[0x194b634e2884142,0x9290708bd103]),(T,1,3,1,[0x39a458e2f424d42,0x38e261550884142]),(T,1,4,1,[0x38e80c483614d42,0x39b08bc4b524142]),(T,1,5,1,[0x38e2590b10a4d42,0x39ac1aa117a0142]),(T,1,6,2,[0x422f42543635d42,0x42214948b11dd42,0x20652d8d3a0122]),(T,1,7,1,[0x38f10a043214d42,0x38f1789642a4142,0x1943634f0784142]),(T,1,8,1,[0xc522c48884122,0x21179dac1a9323]),(T,1,9,2,[0x194b634ef8a4142,0xc520c4f8a4122,0x1076b06a844323,0x812c85844303]),(T,1,10,2,[0x39a4189018a8d42,0x39ac5c22f424d42,0x38ef8c06c2a4142,0x38e2590aa884142]),(T,1,11,1,[0x39a41c22f424d42,0x38e26154b884142]),(T,1,12,1,[0x39a45b22f424d42,0x38e21a8b0884142]),(T,1,13,1,[0x38e80c5ac1a8d42,0x3a11789642a4142]),(T,1,14,3,[0x3a2141dac1a8d42,0x1d0388642a4122,0x18a4588f0884142,0x12a5b1b08bd125])]
private lemma chk_lf_11 : checkLeafBatch st_11 lf_11 = true := by decide
private lemma exp_11 : checkFarkas st_11 [1] 1 [0xe388642a4102,0x652d8d3a0102] = true := by decide
private lemma cov_11 : checkCover st_11 [1] [] (lf_11.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_11 : ([1] : List Nat).all (fun e => decide (e < st_11.edges.length)) = true := by decide
private theorem node_11_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_11) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_11.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_11 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0xe388642a4102,0x652d8d3a0102] exp_11
  have hcov := List.all_eq_true.mp cov_11 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_11 chk_lf_11 isE u a hlf ρ'

private def lf_12 : LB := [(F,3,0,2,[0x20f62ca941dd22,0xe6b0414a8d02,0x2035a88d3a0122]),(F,3,7,1,[0x1cd78c41494d22,0xc5230703a0122,0x1d07914b104122]),(T,3,0,2,[0x38e84a96c7c4142,0x18a941dac1c4142,0x1cd229620c0122]),(T,3,1,1,[0x39ac1c608494d42,0x38e25a88f884142]),(T,3,2,1,[0xca23071120122,0x1255c22f69c323]),(T,3,4,1,[0xca845ec104122,0x12558e2469d123]),(T,3,5,1,[0x38e1491838c0d42,0x39af8954b120142]),(T,3,6,2,[0x20652502635d22,0x422f62d4941dd42,0x42235948d384142]),(T,3,7,1,[0x39ac1c6084a8d42,0x38f1790ab104142]),(T,3,8,2,[0x38e18446c228d42,0x38e263e30494d42,0x39af8a04b524142,0x39a42ac71404142]),(T,3,9,1,[0x38e84c46c228d42,0x39af8c0ab104142]),(T,3,10,1,[0x38e1491838c0d42,0x39af8a8ab120142]),(T,3,11,1,[0xc523e30104122,0x12a5c46c69d123]),(T,3,12,2,[0xca24223120122,0xc523e2c104122,0x12558e3069d123,0x12a5b22f69c323]),(T,3,13,1,[0x3a0d78c41494d42,0x3a11790ab120142,0x194460e30384142]),(T,3,14,1,[0x19446c223104142,0x1255b1f181d123])]
private lemma chk_lf_12 : checkLeafBatch st_12 lf_12 = true := by decide
private lemma exp_12 : checkFarkas st_12 [3] 1 [0xe6b0414a8d02,0xe690ab120102,0x3148d3840e2] = true := by decide
private lemma cov_12 : checkCover st_12 [3] [] (lf_12.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_12 : ([3] : List Nat).all (fun e => decide (e < st_12.edges.length)) = true := by decide
private theorem node_12_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_12) : False := by
  have hwf : ∀ e ∈ ([3] : List ℕ), e < st_12.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_12 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [3] hwf 1 [0xe6b0414a8d02,0xe690ab120102,0x3148d3840e2] exp_12
  have hcov := List.all_eq_true.mp cov_12 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_12 chk_lf_12 isE u a hlf ρ'

private def lf_18 : LB := [(F,1,0,2,[0x20f424ab1b5d22,0x20141dac5a8d22,0xe38984524102]),(F,1,7,2,[0x1d00a043214d24,0x1d078864524122,0x1d0789842a4122,0xca5b1a7784122,0xc558da7784122]),(T,1,0,2,[0x39ac5a9287c4142,0x194b1b4e80c4142,0x1c7130854c0122]),(T,1,2,1,[0x194b634e2884142,0x9290708bd103]),(T,1,3,1,[0x39b088502594d42,0x38ef88d84524142]),(T,1,4,1,[0x39a312031814d42,0x38ef8918b524142]),(T,1,5,1,[0x38e2610b10a4d42,0x39a35aa117a0142]),(T,1,6,2,[0x422f4254b635d42,0x42214a88311dd42,0x2062ad8d3a0122]),(T,1,7,1,[0x38f10a043214d42,0x38f1788642a4142,0x194b634f0784142]),(T,1,8,3,[0xca20c4f8c0122,0x194b634e8884142,0x18ab1b4e8884142,0x108bc4c215305,0x12a58da7444323]),(T,1,9,1,[0xca2304f8a4122,0x10768d65844323]),(T,1,10,1,[0x38e2612110a4d42,0x39a3595517a0142]),(T,1,11,2,[0x39a3120315a8d42,0x39ac12031594d42,0x38ef8c184524142,0x38ef8c0642a4142]),(T,1,12,1,[0x39b088502594d42,0x38ef8b064524142]),(T,1,13,1,[0x3a110a043228d42,0x3a11788642a4142,0x18ab63607784142]),(T,1,14,5,[0x3a2141dac5a8d44,0x1d038984524122,0x1d0388642a4122,0x18ab636117a0142,0x12a58db08bd125,0x12523047844323])]
private lemma chk_lf_18 : checkLeafBatch st_18 lf_18 = true := by decide
private lemma exp_18 : checkFarkas st_18 [1] 1 [0xe38864524102,0x62ad8d3a0102] = true := by decide
private lemma cov_18 : checkCover st_18 [1] [] (lf_18.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_18 : ([1] : List Nat).all (fun e => decide (e < st_18.edges.length)) = true := by decide
private theorem node_18_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_18) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_18.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_18 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0xe38864524102,0x62ad8d3a0102] exp_18
  have hcov := List.all_eq_true.mp cov_18 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_18 chk_lf_18 isE u a hlf ρ'

private def lf_19 : LB := [(F,1,0,2,[0x20f424ab1b5d22,0x2014a96c11dd22,0x65118d3a0102]),(F,1,7,1,[0x1d00a043214d22,0x1d07886b2a4122,0xca231a7784122]),(T,1,0,2,[0x39a3595287c4142,0x38e262d490c4142,0xca231a7440122]),(T,1,2,1,[0x194b634e2884142,0x9290708bd103]),(T,1,3,1,[0x39a240630214d42,0x38ef88d8b524142]),(T,1,4,1,[0x39ac5922f424d42,0x38e21a8b0884142]),(T,1,5,1,[0x38e21acb10a4d42,0x39ac22a117a0142]),(T,1,6,3,[0x422f4254b635d44,0x42214a88c11dd42,0x2062906d3a0122,0x38e21aca6884142]),(T,1,7,1,[0x38f10a043214d42,0x38f17898b524142,0x18a41b4f0784142]),(T,1,8,1,[0x18ab1b4ef8c0142,0x951182444303]),(T,1,9,1,[0xc520c4f8a4122,0x1076b16a844323]),(T,1,10,1,[0x39ac2422f424d42,0x38e21acaa884142]),(T,1,11,1,[0x39ac22e2f424d42,0x38e21a8b0884142]),(T,1,12,1,[0x38e80c603594d42,0x39a27c584524142]),(T,1,13,1,[0x38e80c5ac228d42,0x3a117886b2a4142]),(T,1,14,4,[0x3a2141dac5a8d44,0x1d038984524122,0x1d03886b2a4122,0x12a5b1b08bd123,0x12520db08bd123])]
private lemma chk_lf_19 : checkLeafBatch st_19 lf_19 = true := by decide
private lemma exp_19 : checkFarkas st_19 [1] 1 [0xe3886b2a4102,0x65118d3a0102] = true := by decide
private lemma cov_19 : checkCover st_19 [1] [] (lf_19.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_19 : ([1] : List Nat).all (fun e => decide (e < st_19.edges.length)) = true := by decide
private theorem node_19_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_19) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_19.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_19 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 1 [0xe3886b2a4102,0x65118d3a0102] exp_19
  have hcov := List.all_eq_true.mp cov_19 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_19 chk_lf_19 isE u a hlf ρ'

private def lf_20 : LB := [(F,1,0,2,[0x20f424ab635d22,0x2014a96311dd22,0x65118d3a0102]),(F,1,7,2,[0x1d00a04c228d22,0x1d00a043594d22,0x1d078864524122,0x1d07898b2a4122,0xc520da7784124]),(T,1,0,2,[0x39ac215287c4142,0x38e21ad490c4142,0xca5b1a7440122]),(T,1,2,3,[0xca5b2117a0122,0xca20e117a0122,0x18ab1b4e2884142,0x952c708bd103,0x125231a7144325]),(T,1,3,1,[0x38e80c46c594d42,0x39a27c604524142]),(T,1,5,1,[0x38e2190b10a4d42,0x39ac5aa117a0142]),(T,1,6,7,[0x422f4254b635d48,0x42214948c11dd44,0x42214a88311dd42,0x2065118d3a0122,0x2062ac6d3a0124,0x38e21ad46884142]),(T,1,7,1,[0x38f10a043228d42,0x38f17898b2a4142,0x18a41b4f0784142]),(T,1,8,4,[0xc55b04f8c0122,0x18ab634e8884142,0x194b1b4e8884142,0xca20c48884122,0x108bc4c229305,0x21179da3215323,0x12558da7444323]),(T,1,9,1,[0xc52304f8a4122,0x10768d6a844323]),(T,1,10,1,[0x39ac2422f424d42,0x38e21acaa884142]),(T,1,12,1,[0x38e80c603214d42,0x39a27c58b524142]),(T,1,13,1,[0x38e80c5ac214d42,0x3a117886b524142]),(T,1,14,3,[0x3a2141dac594d44,0x1d17886b524122,0x1d038984524122,0x12a20db08bd123])]
private lemma chk_lf_20 : checkLeafBatch st_20 lf_20 = true := by decide
private lemma exp_20 : checkFarkas st_20 [1] 2 [0xe38864524102,0xe3898b2a4102,0x62918d3a0102,0x652c6d3a0102] = true := by decide
private lemma cov_20 : checkCover st_20 [1] [(T,1,4),(T,1,11)] (lf_20.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_20 : ([1] : List Nat).all (fun e => decide (e < st_20.edges.length)) = true := by decide
private theorem node_20_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_20) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_20.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_20 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 2 [0xe38864524102,0xe3898b2a4102,0x62918d3a0102,0x652c6d3a0102] exp_20
  have hcov := List.all_eq_true.mp cov_20 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hnl
    rcases hnl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact node_100_unsat hmax hconn ρ'
    · exact node_101_unsat hmax hconn ρ'
  · exact leaf_batch_unsat hmax lf_20 chk_lf_20 isE u a hlf ρ'

private def lf_28 : LB := [(F,1,0,2,[0x2014094b235d22,0x20f4a0ed62cd22,0xe38d85524102]),(F,1,7,1,[0x1d00a443614d22,0x1d07a8a41a0122,0xcb234e2784122]),(T,1,0,2,[0x196469d097c4142,0x38e3615490c4142,0x1cd62d42440122]),(T,1,2,1,[0x196469e117a4142,0x81b0aa144303]),(T,1,3,1,[0x38e248630614d42,0x39a45a9f11a0142]),(T,1,4,2,[0x39b08bd281acd42,0x38e248624614d42,0x39a553e241a0142,0x38e252d90884142]),(T,1,5,1,[0x38e3216214a8d42,0x39ac5c22f120142]),(T,1,6,1,[0x42214a8a419dd42,0x39ac59a2f120142]),(T,1,7,1,[0x38f10a443214d42,0x39ac5a9f1820142]),(T,1,8,1,[0xc560c4f8c0122,0x12a591a7444323]),(T,1,9,1,[0x196c69c4f8a4142,0x8190aa844303]),(T,1,10,1,[0xc520c4a884122,0x12f8c16c69d123]),(T,1,11,1,[0x39ac1a12f8acd42,0x38e251490884142]),(T,1,12,1,[0x38e24862c214d42,0x39b08bd4b1a0142]),(T,1,13,2,[0x38e24862d22cd42,0x3a110a443614d42,0x3a117a8a41a0144,0x196c6c0e2784142]),(T,1,14,1,[0x18ac19e117a4142,0x10252c8d844323])]
private lemma chk_lf_28 : checkLeafBatch st_28 lf_28 = true := by decide
private lemma exp_28 : checkFarkas st_28 [1] 2 [0xe38c85524102,0x315831240e2,0x32c8d3a00e2,0xe6b16a120102] = true := by decide
private lemma cov_28 : checkCover st_28 [1] [] (lf_28.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_28 : ([1] : List Nat).all (fun e => decide (e < st_28.edges.length)) = true := by decide
private theorem node_28_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_28) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_28.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_28 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 2 [0xe38c85524102,0x315831240e2,0x32c8d3a00e2,0xe6b16a120102] exp_28
  have hcov := List.all_eq_true.mp cov_28 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_28 chk_lf_28 isE u a hlf ρ'

private def lf_29 : LB := [(F,1,0,2,[0x2014a8ac19dd22,0x20f4a0ed22cd22,0xe6b16a120102]),(F,1,7,1,[0x1d00a443214d22,0x1d07a8ac1a0122,0xcb234e2784122]),(T,1,0,2,[0x196469d097c4142,0x39ac5a8480c4142,0x1c71b0aa4c0122]),(T,1,2,1,[0xc520e117a4122,0x1076b16a144323]),(T,1,3,1,[0x38e84be30214d42,0x39ac5a843884142]),(T,1,4,1,[0x39a3425f1814d42,0x38e252d84884142]),(T,1,5,1,[0x39a4509018c0d42,0x38e362cb17a4142]),(T,1,6,1,[0x42214a8ac19dd42,0x39a459a2f120142]),(T,1,7,1,[0x38f10a443214d42,0x38f17a96c1a0142,0x18a469e02784142]),(T,1,8,1,[0xcb20c4f8c0122,0x12a2b1a7444323]),(T,1,9,1,[0x196469c50884142,0x98bd4560d103]),(T,1,10,1,[0xc520c4a884122,0x12f8c16c69d123]),(T,1,11,1,[0x39a3425f1594d42,0x38e251190884142]),(T,1,12,1,[0x38e384429514d42,0x39a45b22f120142]),(T,1,13,2,[0x38e84be2d214d42,0x3a110a443214d42,0x3a117a96c1a0142,0x38e252d8d884142]),(T,1,14,1,[0x3a21488ed22cd42,0x1d17a8ac1a0122])]
private lemma chk_lf_29 : checkLeafBatch st_29 lf_29 = true := by decide
private lemma exp_29 : checkFarkas st_29 [1] 2 [0xe38d85524102,0x6291a7124102,0x19641a00c2,0xe6b16a120102] = true := by decide
private lemma cov_29 : checkCover st_29 [1] [] (lf_29.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_29 : ([1] : List Nat).all (fun e => decide (e < st_29.edges.length)) = true := by decide
private theorem node_29_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_29) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_29.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_29 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 2 [0xe38d85524102,0x6291a7124102,0x19641a00c2,0xe6b16a120102] exp_29
  have hcov := List.all_eq_true.mp cov_29 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_29 chk_lf_29 isE u a hlf ρ'

private def lf_30 : LB := [(F,1,0,2,[0x2014a96c19dd22,0x20f4a0ed214d22,0xe6b16a120102]),(F,1,7,1,[0x1d00a443614d22,0xcb2360f120122,0x1c7190aa784122]),(T,1,0,2,[0x18ac69d097c4142,0x38e322d490c4142,0x1cd62d42440122]),(T,1,2,2,[0xcb60e117a4122,0xc520e117a4122,0x1076916a144323,0x1076b0aa144323]),(T,1,3,1,[0x38e24863022cd42,0x39ac2a9f11a0142]),(T,1,4,1,[0x39a3425f1814d42,0x38e252d84884142]),(T,1,5,1,[0x38e3216214a8d42,0x39ac5c22f120142]),(T,1,6,1,[0x42214a8a419dd42,0x39ac59a2f120142]),(T,1,7,1,[0x38f10a44322cd42,0x39ac2a9f1820142]),(T,1,8,2,[0x18ac69c4f8c0142,0xcb20c4f8c0122,0x12a591a7444323,0x951583444303]),(T,1,9,2,[0xcb60c4f8a4122,0x18ac69c50884142,0x98bd4520d103,0x1076916a844323]),(T,1,10,1,[0x196469c4a884142,0x97c60560d103]),(T,1,11,1,[0x38e3242214a8d42,0x39ac2ae2f120142]),(T,1,12,1,[0x38e84be3022cd42,0x39a3128ac884142]),(T,1,13,2,[0x38e84be2d22cd42,0x3a110a443614d42,0x3a117a96c1a0142,0x38e25148d884142]),(T,1,14,4,[0x1d10a44322cd22,0x3a21488ed614d42,0x1d17a503614d22,0x1d038d8b524122,0x3a2f52c8d3a0144,0x1025158d844323])]
private lemma chk_lf_30 : checkLeafBatch st_30 lf_30 = true := by decide
private lemma exp_30 : checkFarkas st_30 [1] 2 [0xe38c85524102,0x32d831240e2,0x32c8d3a00e2,0xe6b0aa120102] = true := by decide
private lemma cov_30 : checkCover st_30 [1] [] (lf_30.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_30 : ([1] : List Nat).all (fun e => decide (e < st_30.edges.length)) = true := by decide
private theorem node_30_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_30) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_30.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_30 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 2 [0xe38c85524102,0x32d831240e2,0x32c8d3a00e2,0xe6b0aa120102] exp_30
  have hcov := List.all_eq_true.mp cov_30 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_30 chk_lf_30 isE u a hlf ρ'

private def lf_31 : LB := [(F,3,0,6,[0x20342545635d24,0x2031054b235d22,0x20f22d4141dd22,0x20f62d4911dd24,0x65b1a7424104,0x6291a7404102]),(F,3,7,1,[0xcb23e07104122,0xa2b1b01a1303]),(T,3,0,2,[0x38e24a8ac7c4142,0x39a45a9281c4142,0xcb634e80c0122]),(T,3,2,1,[0x18ac69c71104142,0xa591f1821303]),(T,3,4,1,[0x18b08bda7404142,0xa5b091189303]),(T,3,6,2,[0x42234254b635d42,0x422f2154141dd42,0x2065b1a7124122]),(T,3,7,3,[0x18a469e23424142,0xc563e30124122,0x196469e23404142,0xa5b1f1821303,0xa591f1808303,0x145634f1188323]),(T,3,8,1,[0xc563e28104122,0x14b234e38c1323]),(T,3,10,2,[0x38e20aa2f62cd42,0x38e84aa2f22cd42,0x39ac2c223424142,0x39a42c223104142]),(T,3,12,1,[0x18ac8bda7104142,0xa592111a1303]),(T,3,13,4,[0x19647c607124144,0xc563623404124,0x14b63e303a1323,0xa291b1189303,0x14b23e303a0323,0xa2b1b1188303]),(T,3,14,6,[0x19646c223424142,0x18ac6c223404144,0x18a47c607104146,0x14b63e303a1325,0x14523e303a1323,0x14b63611189325,0x14b23611188323])]
private lemma chk_lf_31 : checkLeafBatch st_31 lf_31 = true := by decide
private lemma exp_31 : checkFarkas st_31 [3] 0 [0x6291a7104102] = true := by decide
private lemma cov_31 : checkCover st_31 [3] [(T,3,1),(T,3,5),(T,3,9),(T,3,11)] (lf_31.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_31 : ([3] : List Nat).all (fun e => decide (e < st_31.edges.length)) = true := by decide
private theorem node_31_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_31) : False := by
  have hwf : ∀ e ∈ ([3] : List ℕ), e < st_31.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_31 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [3] hwf 0 [0x6291a7104102] exp_31
  have hcov := List.all_eq_true.mp cov_31 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hnl
    rcases hnl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact node_102_unsat hmax hconn ρ'
    · exact node_103_unsat hmax hconn ρ'
    · exact node_104_unsat hmax hconn ρ'
    · exact node_105_unsat hmax hconn ρ'
  · exact leaf_batch_unsat hmax lf_31 chk_lf_31 isE u a hlf ρ'

private def lf_32 : LB := [(F,1,0,2,[0x20f4a96c19dd22,0x2014a0ed614d22,0xe689045a8102]),(F,1,7,1,[0x1d00a50362cd22,0x1d0788642a8122,0xc521da2784122]),(T,1,0,2,[0x39a322d497c4142,0x196c69d090c4142,0x1c740985540122]),(T,1,2,1,[0x18a43b6117a4142,0xa5b068144303]),(T,1,3,1,[0x39a38852822cd42,0x38f08bc4c2a8142]),(T,1,4,1,[0x38e48852262cd42,0x39a343e302a8142]),(T,1,5,2,[0x39a32162f4a8d42,0x38e8130b10a8d42,0x38e362e117a4142,0x39a241170884142]),(T,1,6,2,[0x422f4a8a41b5d42,0x422152d8241dd42,0x2065b1a7424122]),(T,1,7,1,[0x38f10a443214d42,0x38f1788645a8142,0x18ac69e08784142]),(T,1,8,1,[0x18ac69d117a4142,0xa59062844303]),(T,1,9,2,[0xc560d0f8c0122,0x18a43b449884142,0x108bc4322d503,0x14b634e84c4323]),(T,1,10,2,[0x196c69d0f8a8142,0xc520c4f8a8122,0x940d8b844303,0x12269c85844323]),(T,1,11,1,[0x39ac221218acd42,0x38e313e302a8142]),(T,1,12,2,[0x38e31243162cd42,0x39b088528214d42,0x39b08bd045a8142,0x38e313e2c2a8142]),(T,1,13,2,[0x3a110a503614d42,0x3a110a443214d42,0x3a11788645a8142,0x38e87c5ac2a8142,0x19643c1a2784142]),(T,1,14,1,[0x3a214a0ed614d42,0x1d1788645a8122])]
private lemma chk_lf_32 : checkLeafBatch st_32 lf_32 = true := by decide
private lemma exp_32 : checkFarkas st_32 [1] 2 [0x734645a80e2,0xe3a04c2a8102,0x62b1a7424102,0x32c831240e2] = true := by decide
private lemma cov_32 : checkCover st_32 [1] [] (lf_32.map (fun y => (y.1, y.2.1, y.2.2.1))) = true := by decide
private lemma actwf_32 : ([1] : List Nat).all (fun e => decide (e < st_32.edges.length)) = true := by decide
private theorem node_32_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (ρ : Realization G' L X st_32) : False := by
  have hwf : ∀ e ∈ ([1] : List ℕ), e < st_32.edges.length := fun e he =>
    decide_eq_true_eq.mp (List.all_eq_true.mp actwf_32 e he)
  obtain ⟨isE, u, a, hmem, ⟨ρ'⟩⟩ := expand_step ρ hmax hconn [1] hwf 2 [0x734645a80e2,0xe3a04c2a8102,0x62b1a7424102,0x32c831240e2] exp_32
  have hcov := List.all_eq_true.mp cov_32 (isE, u, a) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hnl | hlf
  · simp at hnl
  · exact leaf_batch_unsat hmax lf_32 chk_lf_32 isE u a hlf ρ'

private lemma step1_chunks_unsat {V : Type*} {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (t : ℕ) (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (chunks : List (List (List ℕ × ℕ × List ℕ)))
    (hchunks : ∀ b ∈ chunks, checkStep1Batch t b = true)
    (c : List ℕ) (hmem : c ∈ chunks.flatMap (fun b => b.map (fun y => y.1)))
    (ρ : Realization G' L X (step1State t c)) : False := by
  rw [List.mem_flatMap] at hmem
  obtain ⟨b, hb_mem, hy_mem⟩ := hmem
  rw [List.mem_map] at hy_mem
  obtain ⟨⟨c', cD, codes⟩, hc'_mem, rfl⟩ := hy_mem
  have hchk := List.all_eq_true.mp (hchunks b hb_mem) (c', cD, codes) hc'_mem
  exact farkas_unsat ρ hmax [] (by simp) cD codes hchk

private def s1_2_0 : S1B := [([1,2],1,[0x6284082,0x6190482])]
private lemma chk_s1_2_0 : checkStep1Batch 2 s1_2_0 = true := by decide
private def s1_imgs_2 : List (List Nat) := ([] : List (List Nat)) ++ ([s1_2_0]).flatMap (fun b => b.map (fun y => y.1))
private lemma s1_cov_2 : (allPerms 2).all (fun p => (canonD4 2 p).2.2.2 ∈ s1_imgs_2) = true := by decide
private theorem step1_2_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (_hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (p : List ℕ) (hp : p ∈ allPerms 2)
    (ρ : Realization G' L X (step1State 2 (canonD4 2 p).2.2.2)) : False := by
  have hcov : (canonD4 2 p).2.2.2 ∈ s1_imgs_2 := decide_eq_true_eq.mp (List.all_eq_true.mp s1_cov_2 p hp)
  rcases List.mem_append.mp hcov with hnl | hlf
  · simp at hnl
  · refine step1_chunks_unsat 2 hmax [s1_2_0] ?_ _ hlf ρ
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]; exact chk_s1_2_0

private def s1_3_0 : S1B := [([1,2,3],1,[0x1073040a2,0x1042886a2]),([1,3,2],1,[0x1073140a2,0x1040886a2])]
private lemma chk_s1_3_0 : checkStep1Batch 3 s1_3_0 = true := by decide
private def s1_imgs_3 : List (List Nat) := ([] : List (List Nat)) ++ ([s1_3_0]).flatMap (fun b => b.map (fun y => y.1))
private lemma s1_cov_3 : (allPerms 3).all (fun p => (canonD4 3 p).2.2.2 ∈ s1_imgs_3) = true := by decide
private theorem step1_3_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (_hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (p : List ℕ) (hp : p ∈ allPerms 3)
    (ρ : Realization G' L X (step1State 3 (canonD4 3 p).2.2.2)) : False := by
  have hcov : (canonD4 3 p).2.2.2 ∈ s1_imgs_3 := decide_eq_true_eq.mp (List.all_eq_true.mp s1_cov_3 p hp)
  rcases List.mem_append.mp hcov with hnl | hlf
  · simp at hnl
  · refine step1_chunks_unsat 3 hmax [s1_3_0] ?_ _ hlf ρ
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]; exact chk_s1_3_0

private def s1_4_0 : S1B := [([1,2,3,4],2,[0x29233840c2,0x29281180c2,0x28a610c8c2,0x28a13a08c2]),([1,2,4,3],1,[0x29283980c2,0x28a110c8c2]),([1,3,2,4],1,[0x29283980c2,0x28a110c8c2]),([1,3,4,2],1,[0x29283980c2,0x28a110c8c2]),([1,4,3,2],1,[0x29283980c2,0x28a110c8c2]),([2,4,1,3],1,[0x29281980c2,0x28a209c8c2])]
private lemma chk_s1_4_0 : checkStep1Batch 4 s1_4_0 = true := by decide
private def s1_imgs_4 : List (List Nat) := ([[2,1,4,3]] : List (List Nat)) ++ ([s1_4_0]).flatMap (fun b => b.map (fun y => y.1))
private lemma s1_cov_4 : (allPerms 4).all (fun p => (canonD4 4 p).2.2.2 ∈ s1_imgs_4) = true := by decide
private theorem step1_4_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (p : List ℕ) (hp : p ∈ allPerms 4)
    (ρ : Realization G' L X (step1State 4 (canonD4 4 p).2.2.2)) : False := by
  have hcov : (canonD4 4 p).2.2.2 ∈ s1_imgs_4 := decide_eq_true_eq.mp (List.all_eq_true.mp s1_cov_4 p hp)
  rcases List.mem_append.mp hcov with hnl | hlf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnl
    rw [hnl] at ρ; exact node_0_unsat hmax hconn ρ
  · refine step1_chunks_unsat 4 hmax [s1_4_0] ?_ _ hlf ρ
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]; exact chk_s1_4_0

private def s1_5_0 : S1B := [([1,2,3,4,5],1,[0x62d434040e2,0x618e2490ae2]),([1,2,3,5,4],1,[0x62d4941c0e2,0x61822190ae2]),([1,2,4,3,5],2,[0x62c891040e2,0x62d434040e2,0x618e2190ae2,0x618e84a8ae2]),([1,2,4,5,3],2,[0x62c694040e2,0x62d4941c0e2,0x618e2190ae2,0x61822510ae2]),([1,2,5,4,3],1,[0x62c694040e2,0x618e2510ae2]),([1,3,2,5,4],1,[0x62c8941c0e2,0x618221a8ae2]),([1,3,4,2,5],1,[0x62c834840e2,0x618e8128ae2]),([1,3,4,5,2],1,[0x62d4941c0e2,0x61822190ae2]),([1,3,5,2,4],1,[0x62c4921c0e2,0x618281a8ae2]),([1,3,5,4,2],1,[0x62d4941c0e2,0x61822190ae2]),([1,4,3,2,5],1,[0x62d4241c0e2,0x61829190ae2]),([1,4,3,5,2],1,[0x62d4941c0e2,0x61822190ae2]),([1,4,5,2,3],1,[0x62d4921c0e2,0x618221a0ae2]),([1,4,5,3,2],2,[0x62c4921c0e2,0x62d4941c0e2,0x6182a190ae2,0x618221a0ae2]),([1,5,3,4,2],1,[0x62c4921c0e2,0x6182a1a0ae2]),([1,5,4,3,2],2,[0x62c4921c0e2,0x62d4341c0e2,0x6182a490ae2,0x618221a0ae2]),([2,1,3,5,4],1,[0x62c8911c0e2,0x618281a8ae2]),([2,3,5,1,4],1,[0x6186a4a00e2,0x62c41390ae2]),([2,4,1,5,3],1,[0x618644840e2,0x62d423a0ae2]),([2,4,5,1,3],1,[0x62c4921c0e2,0x6186a0a0ae2]),([2,5,3,1,4],2,[0x618891040e2,0x62d441a00e2,0x62c271a4ae2,0x618e8128ae2])]
private lemma chk_s1_5_0 : checkStep1Batch 5 s1_5_0 = true := by decide
private def s1_imgs_5 : List (List Nat) := ([[2,1,4,5,3],[2,1,5,4,3]] : List (List Nat)) ++ ([s1_5_0]).flatMap (fun b => b.map (fun y => y.1))
private lemma s1_cov_5 : (allPerms 5).all (fun p => (canonD4 5 p).2.2.2 ∈ s1_imgs_5) = true := by decide
private theorem step1_5_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (p : List ℕ) (hp : p ∈ allPerms 5)
    (ρ : Realization G' L X (step1State 5 (canonD4 5 p).2.2.2)) : False := by
  have hcov : (canonD4 5 p).2.2.2 ∈ s1_imgs_5 := decide_eq_true_eq.mp (List.all_eq_true.mp s1_cov_5 p hp)
  rcases List.mem_append.mp hcov with hnl | hlf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnl
    rcases hnl with h0 | h1
    · rw [h0] at ρ; exact node_1_unsat hmax hconn ρ
    · rw [h1] at ρ; exact node_2_unsat hmax hconn ρ
  · refine step1_chunks_unsat 5 hmax [s1_5_0] ?_ _ hlf ρ
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]; exact chk_s1_5_0

private def s1_6_0 : S1B := [([1,2,3,4,5,6],1,[0xe6b083104102,0xe3a12a594d02]),([1,2,3,4,6,5],2,[0xe6b163484102,0xe6b163120102,0xe3844a214d02,0xe3a12a214d02]),([1,2,3,5,4,6],3,[0xe69563104102,0xe6b16a120102,0xe695634a0102,0xe3a043214d02,0xe3852a230d04]),([1,2,3,5,6,4],1,[0xe6916a484102,0xe3a043614d02]),([1,2,3,6,5,4],1,[0xe690aa484102,0xe3a04362cd02]),([1,2,4,3,5,6],2,[0xe6956a484102,0xe6b1634a0102,0xe3a043214d02,0xe3844a230d02]),([1,2,4,3,6,5],1,[0xe6b1634a0102,0xe3844a214d02]),([1,2,4,5,3,6],2,[0xe6b06a484102,0xe6b16a4a0102,0xe3a043214d02,0xe3844b214d02]),([1,2,4,5,6,3],1,[0xe6916a4a0102,0xe38443614d02]),([1,2,4,6,3,5],1,[0xe6b16a484102,0xe3a043214d02]),([1,2,4,6,5,3],1,[0xe6916a4a0102,0xe38443614d02]),([1,2,5,4,3,6],1,[0xe6b16a484102,0xe3a043214d02]),([1,2,5,4,6,3],2,[0xe6b16a484102,0xe6b06a4a0102,0xe38443214d02,0xe3a04b214d02]),([1,2,5,6,3,4],1,[0xe6b1654a0102,0xe38443228d02]),([1,2,5,6,4,3],1,[0xe68d6a484102,0xe3a04c214d02]),([1,2,6,4,5,3],1,[0xe68d65484102,0xe3a04c228d02]),([1,2,6,5,4,3],1,[0xe68c8a4a0102,0xe3844c594d02]),([1,3,2,4,6,5],1,[0xe6b16a4a0102,0xe38443214d02]),([1,3,2,5,4,6],1,[0xe6b16a4a0102,0xe38443214d02]),([1,3,2,5,6,4],1,[0xe6b16a120102,0xe38523214d02]),([1,3,2,6,5,4],2,[0xe690aa120102,0xe6b16a4a0102,0xe38523214d02,0xe3844362cd02]),([1,3,4,2,6,5],1,[0xe695624a0102,0xe38543230d02]),([1,3,4,5,2,6],1,[0xe6b06a4a0102,0xe3844b214d02]),([1,3,4,5,6,2],2,[0xe691624a0102,0xe6b16a4a0102,0xe38543214d02,0xe38443614d02]),([1,3,4,6,2,5],1,[0xe6b1624a0102,0xe38543214d02]),([1,3,4,6,5,2],1,[0xe691624a0102,0xe38543614d02]),([1,3,5,2,4,6],1,[0xe6b04a220102,0xe38523594d02]),([1,3,5,2,6,4],2,[0xe6906b504102,0xe695624a0102,0xe38523614d02,0xe3a08c128d02])]
private lemma chk_s1_6_0 : checkStep1Batch 6 s1_6_0 = true := by decide
private def s1_6_1 : S1B := [([1,3,5,4,2,6],1,[0xe6b06a4a0102,0xe3844b214d02]),([1,3,5,4,6,2],1,[0xe690624a0102,0xe3854b614d02]),([1,3,5,6,2,4],2,[0xe68c4a2a0102,0xe6b16a4a0102,0xe3844c214d02,0xe385241acd02]),([1,3,5,6,4,2],1,[0xe68d6a4a0102,0xe3844c214d02]),([1,3,6,2,4,5],2,[0xe6b0a4484102,0xe6b16a4a0102,0xe3a062514d02,0xe3844322cd02]),([1,3,6,2,5,4],1,[0xe6b0aa4a0102,0xe3844322cd02]),([1,3,6,4,2,5],1,[0xe68d65484102,0xe3a08a130d02]),([1,3,6,4,5,2],1,[0xe6b16a4a0102,0xe38443214d02]),([1,3,6,5,2,4],2,[0xe68d65484102,0xe6b085504102,0xe3a083128d02,0xe3a12262cd02]),([1,3,6,5,4,2],2,[0xe68c8a4a0102,0xe6b16a4a0102,0xe3844c214d02,0xe38443594d02]),([1,4,3,2,6,5],3,[0xe695621a0102,0xe6b16a4a0104,0xe38543214d02,0xe38449214d02,0xe38443230d02]),([1,4,3,5,6,2],1,[0xe6b1624a0102,0xe38543214d02]),([1,4,3,6,2,5],1,[0xe6b1624a0102,0xe38543214d02]),([1,4,3,6,5,2],1,[0xe6b1624a0102,0xe38543214d02]),([1,4,5,2,3,6],1,[0xe6b16a4a0102,0xe38443214d02]),([1,4,5,2,6,3],1,[0xe695421a0102,0xe3856c224d02]),([1,4,5,3,2,6],2,[0xe69523104102,0xe6b16a4a0102,0xe38563214d02,0xe3a08a130d02]),([1,4,5,3,6,2],1,[0xe6b16a4a0102,0xe38443214d02]),([1,4,5,6,2,3],1,[0xe6b04a2a0102,0xe38563224d02]),([1,4,5,6,3,2],1,[0xe68c4a4a0102,0xe3856c214d02]),([1,4,6,2,5,3],1,[0xe68d25584102,0xe3a08c128d02]),([1,4,6,3,2,5],1,[0xe68d25584102,0xe3a08a130d02]),([1,4,6,3,5,2],1,[0xe6b16a4a0102,0xe38443214d02]),([1,4,6,5,2,3],1,[0xe68d6a2a0102,0xe3844c224d02]),([1,4,6,5,3,2],1,[0xe6b16a2a0102,0xe38443224d02]),([1,5,3,4,2,6],1,[0xe69523584102,0xe3a08a130d02]),([1,5,3,4,6,2],1,[0xe6b16a4a0102,0xe38443214d02]),([1,5,3,6,2,4],1,[0xe690aa104102,0xe3a12362cd02])]
private lemma chk_s1_6_1 : checkStep1Batch 6 s1_6_1 = true := by decide
private def s1_6_2 : S1B := [([1,5,3,6,4,2],1,[0xe68c4b2a0102,0xe38584524d02]),([1,5,4,3,2,6],1,[0xe6b1634a0102,0xe3844a214d02]),([1,5,4,3,6,2],1,[0xe6b16a4a0102,0xe38443214d02]),([1,5,4,6,2,3],1,[0xe6b16a4a0102,0xe38443214d02]),([1,5,4,6,3,2],1,[0xe6b16a4a0102,0xe38443214d02]),([1,5,6,3,4,2],1,[0xe689644a0102,0xe38583514d02]),([1,5,6,4,2,3],1,[0xe6b16a2a0102,0xe38443224d02]),([1,5,6,4,3,2],1,[0xe689642a0102,0xe38583524d02]),([1,6,3,4,5,2],1,[0xe6b08a4a0102,0xe38443594d02]),([1,6,3,5,4,2],1,[0xe6886b2a0102,0xe38584524d02]),([1,6,4,3,5,2],2,[0xe688642a0102,0xe6b16a4a0102,0xe3844a214d02,0xe3858b1a4d02]),([1,6,4,5,3,2],1,[0xe6b16a2a0102,0xe38443224d02]),([1,6,5,4,3,2],2,[0xe6b0642a0102,0xe689644a0102,0xe3858b514d02,0xe38443524d02]),([2,1,3,4,6,5],2,[0xe69563104102,0xe6956a120102,0xe3a123230d02,0xe3852a230d02]),([2,1,3,5,6,4],2,[0xe6916a104102,0xe6b16a120102,0xe3a123214d02,0xe38523614d02]),([2,1,3,6,5,4],1,[0xe6b0aa120102,0xe3852322cd02]),([2,1,4,6,3,5],1,[0xe690ab120102,0xe3852a1b0d02]),([2,3,4,6,1,5],2,[0xe39583124102,0xe3918b524102,0xe68d41414d02,0xe6910112cd02]),([2,3,5,1,6,4],2,[0xe6906b504102,0xe390ab124102,0xe3a022614d02,0xe6b0684a8d02]),([2,3,5,6,1,4],1,[0xe3918b524102,0xe68c41414d02]),([2,3,6,1,4,5],1,[0xe38d8b504102,0xe68928214d02]),([2,3,6,1,5,4],1,[0xe68c85524102,0xe3a02262cd02]),([2,3,6,4,1,5],2,[0xe3916c104102,0xe39583524102,0xe68d41414d02,0xe6892822cd02]),([2,3,6,5,1,4],2,[0xe68c85504102,0xe3956c124102,0xe6b0880a8d02,0xe3a1221acd02]),([2,4,1,6,3,5],1,[0xe6b0aa120102,0xe38c890acd02]),([2,4,1,6,5,3],1,[0xe690aa120102,0xe38d8b0a4d02]),([2,4,3,6,1,5],1,[0xe39583504102,0xe6910912cd02]),([2,4,5,1,6,3],1,[0xe69062524102,0xe3a02b614d02])]
private lemma chk_s1_6_2 : checkStep1Batch 6 s1_6_2 = true := by decide
private def s1_6_3 : S1B := [([2,4,5,6,1,3],2,[0xe6b04a2a0102,0xe3906b524102,0xe68d61414d02,0xe391820a4d02]),([2,4,6,1,3,5],2,[0xe38d85504102,0xe68965220102,0xe68d0952cd02,0xe39121130d02]),([2,4,6,1,5,3],2,[0xe68c85504102,0xe38d8b524102,0xe3a022614d02,0xe68964424d02]),([2,4,6,3,1,5],2,[0xe6b16a220102,0xe395621a4102,0xe68d41414d02,0xe39121130d02]),([2,4,6,5,1,3],1,[0xe39062524102,0xe6b161414d02]),([2,5,1,3,6,4],1,[0xe38d45604102,0xe6912812cd02]),([2,5,1,4,6,3],1,[0xe6b043524102,0xe3a02b214d02]),([2,5,1,6,3,4],2,[0xe38c8a584102,0xe68c4b2a4102,0xe3a02c214d02,0xe6b0484a8d02]),([2,5,1,6,4,3],1,[0xe389842a4102,0xe68d015a8d02]),([2,5,3,6,1,4],3,[0xe690aa104102,0xe68c4b2a0102,0xe3918b524102,0xe6b049414d02,0xe3a02c1a8d02,0xe390690acd02]),([2,5,4,1,6,3],1,[0xe38d6c2a4102,0xe69101128d02]),([2,5,4,6,1,3],1,[0xe39182524102,0xe68d61414d02]),([2,5,6,1,3,4],1,[0xe6896a220102,0xe38d81494d02]),([2,5,6,1,4,3],1,[0xe38c4b524102,0xe6b028214d02]),([2,5,6,3,1,4],1,[0xe395621a4102,0xe6b028228d02]),([2,5,6,4,1,3],1,[0xe6b16a2a0102,0xe390620a4d02]),([2,6,3,4,1,5],2,[0xe6886b2a0102,0xe6b0a4524102,0xe3a02252cd02,0xe390690b0d02]),([3,5,1,6,2,4],1,[0xe38d8b2a4102,0xe691020a8d02])]
private lemma chk_s1_6_3 : checkStep1Batch 6 s1_6_3 = true := by decide
private def s1_imgs_6 : List (List Nat) := ([[2,1,4,3,6,5],[2,1,4,5,6,3],[2,1,4,6,5,3],[2,1,5,4,6,3],[2,1,5,6,3,4],[2,1,5,6,4,3],[2,1,6,4,5,3],[2,1,6,5,4,3],[2,3,1,5,6,4],[2,3,1,6,4,5],[2,3,1,6,5,4],[3,2,1,6,5,4],[3,2,6,1,5,4]] : List (List Nat)) ++ ([s1_6_0,s1_6_1,s1_6_2,s1_6_3]).flatMap (fun b => b.map (fun y => y.1))
private lemma s1_cov_6_1 : ((listPermsAux 5 (([1,2,3,4,5,6] : List Nat).filter (· != 1))).map (1 :: ·)).all (fun p => (canonD4 6 p).2.2.2 ∈ s1_imgs_6) = true := by decide
private lemma s1_cov_6_2 : ((listPermsAux 5 (([1,2,3,4,5,6] : List Nat).filter (· != 2))).map (2 :: ·)).all (fun p => (canonD4 6 p).2.2.2 ∈ s1_imgs_6) = true := by decide
private lemma s1_cov_6_3 : ((listPermsAux 5 (([1,2,3,4,5,6] : List Nat).filter (· != 3))).map (3 :: ·)).all (fun p => (canonD4 6 p).2.2.2 ∈ s1_imgs_6) = true := by decide
private lemma s1_cov_6_4 : ((listPermsAux 5 (([1,2,3,4,5,6] : List Nat).filter (· != 4))).map (4 :: ·)).all (fun p => (canonD4 6 p).2.2.2 ∈ s1_imgs_6) = true := by decide
private lemma s1_cov_6_5 : ((listPermsAux 5 (([1,2,3,4,5,6] : List Nat).filter (· != 5))).map (5 :: ·)).all (fun p => (canonD4 6 p).2.2.2 ∈ s1_imgs_6) = true := by decide
private lemma s1_cov_6_6 : ((listPermsAux 5 (([1,2,3,4,5,6] : List Nat).filter (· != 6))).map (6 :: ·)).all (fun p => (canonD4 6 p).2.2.2 ∈ s1_imgs_6) = true := by decide
private lemma s1_cov_6 : (allPerms 6).all (fun p => (canonD4 6 p).2.2.2 ∈ s1_imgs_6) = true := by
  rw [List.all_eq_true]
  intro p hp
  change p ∈ ([1, 2, 3, 4, 5, 6] : List Nat).flatMap (fun x => (listPermsAux 5 (([1, 2, 3, 4, 5, 6] : List Nat).filter (· != x))).map (x :: ·)) at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨x, hx, hpx⟩ := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp s1_cov_6_1 p hpx
  · exact List.all_eq_true.mp s1_cov_6_2 p hpx
  · exact List.all_eq_true.mp s1_cov_6_3 p hpx
  · exact List.all_eq_true.mp s1_cov_6_4 p hpx
  · exact List.all_eq_true.mp s1_cov_6_5 p hpx
  · exact List.all_eq_true.mp s1_cov_6_6 p hpx
private theorem step1_6_unsat {V : Type*} [DecidableEq V] {G' : SimpleGraph V} {L : ℕ} {X : Finset V}
    (hmax : ∀ (v : V) (E : G'.Walk v v), E.IsCycle → E.length ≤ L)
    (hconn : (G'.induce (X : Set V)ᶜ).Connected)
    (p : List ℕ) (hp : p ∈ allPerms 6)
    (ρ : Realization G' L X (step1State 6 (canonD4 6 p).2.2.2)) : False := by
  have hcov : (canonD4 6 p).2.2.2 ∈ s1_imgs_6 := decide_eq_true_eq.mp (List.all_eq_true.mp s1_cov_6 p hp)
  rcases List.mem_append.mp hcov with hnl | hlf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnl
    rcases hnl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
    · rw [h0] at ρ; exact node_3_unsat hmax hconn ρ
    · rw [h1] at ρ; exact node_9_unsat hmax hconn ρ
    · rw [h2] at ρ; exact node_10_unsat hmax hconn ρ
    · rw [h3] at ρ; exact node_11_unsat hmax hconn ρ
    · rw [h4] at ρ; exact node_12_unsat hmax hconn ρ
    · rw [h5] at ρ; exact node_18_unsat hmax hconn ρ
    · rw [h6] at ρ; exact node_19_unsat hmax hconn ρ
    · rw [h7] at ρ; exact node_20_unsat hmax hconn ρ
    · rw [h8] at ρ; exact node_28_unsat hmax hconn ρ
    · rw [h9] at ρ; exact node_29_unsat hmax hconn ρ
    · rw [h10] at ρ; exact node_30_unsat hmax hconn ρ
    · rw [h11] at ρ; exact node_31_unsat hmax hconn ρ
    · rw [h12] at ρ; exact node_32_unsat hmax hconn ρ
  · refine step1_chunks_unsat 6 hmax [s1_6_0,s1_6_1,s1_6_2,s1_6_3] ?_ _ hlf ρ
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact chk_s1_6_0
    · exact chk_s1_6_1
    · exact chk_s1_6_2
    · exact chk_s1_6_3

theorem main_H1 : OMA.R_hippchen_longest_paths_conjecture_R1.H1 := by
  classical
  intro n k hk2 hk6 G hG a b c d p q hp hq hwide _hcount
  by_contra hlt
  push Not at hlt
  have hGconn : G.Connected := by
    have he : (∅ : Finset (Fin n)).card < k := by simp; omega
    have hu := hG.2 ∅ he
    have : Nonempty (Fin n) := ⟨a⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hu.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
    exact ⟨w.map (Embedding.induce ((∅ : Finset (Fin n)) : Set (Fin n))ᶜ).toHom⟩
  have hpq : p.length = q.length := le_antisymm (hq.2 _ _ _ hp.1) (hp.2 _ _ _ hq.1)
  obtain ⟨C, hC_cyc, hC_len, hC_supp⟩ := liftPath_toCycle p hp.1 (by omega)
  obtain ⟨D, hD_cyc, hD_len, hD_supp⟩ := liftPath_toCycle q hq.1 (by omega)
  set L := p.length + 2
  have hDL : D.length = L := by omega
  have hmax : ∀ (v : Option (Fin n)) (E : (liftGraph G).Walk v v), E.IsCycle → E.length ≤ L :=
    fun v E hE => liftGraph_cycle_le hp v E hE
  set X : Finset (Option (Fin n)) := C.support.toFinset ∩ D.support.toFinset
  have hX_eq : X = insert none ((p.support.toFinset ∩ q.support.toFinset).image some) := by
    rw [show X = C.support.toFinset ∩ D.support.toFinset from rfl, hC_supp, hD_supp]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨h1 | ⟨u, hu, rfl⟩, h2 | ⟨v, hv, hv'⟩⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · cases h2
      · cases hv'; exact Or.inr ⟨u, ⟨hu, hv⟩, rfl⟩
    · rintro (rfl | ⟨u, ⟨hu, hv⟩, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr ⟨u, hu, rfl⟩, Or.inr ⟨u, hv, rfl⟩⟩
  have hX_card : X.card = (p.support.toFinset ∩ q.support.toFinset).card + 1 := by
    rw [hX_eq, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
    simp
  obtain ⟨v0, hv0p, hv0q⟩ := path_meeting_self hGconn hp hq
  have hmeet_pos : 1 ≤ (p.support.toFinset ∩ q.support.toFinset).card :=
    Finset.card_pos.mpr ⟨v0, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv0p, List.mem_toFinset.mpr hv0q⟩⟩
  have hX2 : 2 ≤ X.card := by omega
  have hX_le_k : X.card ≤ k := by omega
  have hX6 : X.card ≤ 6 := by omega
  have hXL : X.card < L := by omega
  have hconn : ((liftGraph G).induce (X : Set (Option (Fin n)))ᶜ).Connected :=
    liftGraph_connected_compl hG X hX_le_k
  obtain ⟨perm, hplen, hpcov, ⟨ρ0⟩⟩ :=
    build_raw_step1 C D hC_cyc hD_cyc hC_len hDL X rfl hX2 hXL hconn
  obtain ⟨ρc⟩ := d4_pullback X.card hX2 hX6 perm hplen hpcov ρ0
  have hpmem : perm ∈ allPerms X.card := mem_allPerms X.card perm hplen hpcov
  generalize X.card = t at hX2 hX6 hpmem ρc
  interval_cases t
  · exact step1_2_unsat hmax hconn perm hpmem ρc
  · exact step1_3_unsat hmax hconn perm hpmem ρc
  · exact step1_4_unsat hmax hconn perm hpmem ρc
  · exact step1_5_unsat hmax hconn perm hpmem ρc
  · exact step1_6_unsat hmax hconn perm hpmem ρc

end NeonHippchenH1

theorem OMA.solution : OMA.R_hippchen_longest_paths_conjecture_R1.H1 :=
  NeonHippchenH1.main_H1
