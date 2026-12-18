import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
Bridge and soundness lemmas for the [5, 13] case of Alon-Tarsi short cycle cover.
-/

open SimpleGraph Finset

section Bridge

def rings : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,5)]

def ringAdjBool (u v : Nat) : Bool :=
  if u < 5 && v < 5 then
    let d := if u <= v then v - u else u - v
    d == 1 || d == 4
  else if 5 <= u && u < 18 && 5 <= v && v < 18 then
    let d := if u <= v then v - u else u - v
    d == 1 || d == 12
  else false

def badPair (u v : Nat) : Bool :=
  if u < 5 then v < 5
  else if v < 5 then false
  else
    let d := if u <= v then v - u else u - v
    d <= 2 || 11 <= d

def dist5 (j : Nat) : Nat := if j <= 11 then j - 5 else 18 - j

inductive PNode where
  | s : Nat → Nat → PNode
  | c : Nat → Nat → Nat → Nat → PNode
  | k : Nat → Nat → Nat → Nat → PNode
  | b : List (Nat × PNode) → PNode

def addHalf (u c used : Nat) : Option Nat :=
  let bit := 1 <<< (3 * u + c)
  if (used &&& bit) == 0 then some (used ||| bit) else none

def goEs (bits i used : Nat) : List (Nat × Nat) → Option Nat
  | [] => some used
  | (u, v) :: rest =>
    let c := (bits >>> (2 * i)) &&& 3
    if c >= 3 then none else
    match addHalf u c used with
    | none => none
    | some used1 =>
      match addHalf v c used1 with
      | none => none
      | some used2 => goEs bits (i + 1) used2 rest

def goR (d used : Nat) : List Nat → Option Nat
  | [] => some used
  | v :: rest =>
    match addHalf v d used with
    | none => none
    | some used1 => goR d used1 rest

def checkSeal (d bits : Nat) (es : List (Nat × Nat)) (r : List Nat) : Bool :=
  d < 3 &&
  match goEs bits 0 0 es with
  | none => false
  | some u1 =>
    match goR d u1 r with
    | none => false
    | some u2 => u2 == (1 <<< 54) - 1

def inInterval (a len u : Nat) : Bool :=
  5 <= u && u < 18 && ((u - 5 + 13 - a) % 13) < len

def cutEdges (a len : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest =>
    (if inInterval a len u != inInterval a len v then 1 else 0) + cutEdges a len rest

def hasEdge (u v : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (x, y) :: rest => ((x == u && y == v) || (x == v && y == u)) || hasEdge u v rest

def checkCut (a len u v : Nat) (p : List (Nat × Nat)) : Bool :=
  a < 13 && 2 <= len && len <= 11 && inInterval a len u && inInterval a len v && u != v &&
  hasEdge u v p && cutEdges a len (rings ++ p) <= 3

def popCount : Nat → List (Nat × Nat) → Nat → Nat
  | _, [], _ => 0
  | w, _ :: rest, i => (if w.testBit i then 1 else 0) + popCount w rest (i + 1)

def rowDegs (w : Nat) : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | (u, v) :: rest, i, acc =>
    let acc' := if w.testBit i then acc + (1 <<< (3 * u)) + (1 <<< (3 * v)) else acc
    rowDegs w rest (i + 1) acc'

def allEvenDegs (acc : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => ((acc >>> (3 * k)) &&& 7) % 2 == 0 && allEvenDegs acc k

def checkSnark (w1 w2 w3 w4 : Nat) (es : List (Nat × Nat)) : Bool :=
  es.length == 27 &&
  ((w1 ||| w2 ||| w3 ||| w4) &&& ((1 <<< 27) - 1)) == ((1 <<< 27) - 1) &&
  allEvenDegs (rowDegs w1 es 0 0) 18 &&
  allEvenDegs (rowDegs w2 es 0 0) 18 &&
  allEvenDegs (rowDegs w3 es 0 0) 18 &&
  allEvenDegs (rowDegs w4 es 0 0) 18 &&
  popCount w1 es 0 + popCount w2 es 0 + popCount w3 es 0 + popCount w4 es 0 <= 37

def goCs (recCheck : List (Nat × Nat) → List Nat → PNode → Bool)
    (p : List (Nat × Nat)) (v : Nat) (rest : List Nat) (minD : Nat) : List Nat → List (Nat × PNode) → Bool
  | [], [] => true
  | w :: ws, cs' =>
    if badPair v w || dist5 w < minD then goCs recCheck p v rest minD ws cs'
    else match cs' with
      | [] => false
      | (w', ch) :: cs'' =>
        w == w' && recCheck (p ++ [(v, w)]) (rest.erase w) ch && goCs recCheck p v rest minD ws cs''
  | _, _ => false

def checkNode (minD : Nat) : Nat → List (Nat × Nat) → List Nat → PNode → Bool
  | 0, _, _, _ => false
  | _ + 1, p, r, .s d bits => checkSeal d bits (rings ++ p) r
  | _ + 1, p, r, .c a len u v => r.isEmpty && checkCut a len u v p
  | _ + 1, p, r, .k w1 w2 w3 w4 => r.isEmpty && checkSnark w1 w2 w3 w4 (rings ++ p)
  | fuel + 1, p, r, .b cs =>
    match r with
    | [] => false
    | v :: rest => goCs (checkNode 0 fuel) p v rest minD rest cs

theorem rings_length : rings.length = 18 := by decide +kernel

theorem rings_mem_lt : (rings.all fun e => decide (e.1 < 18 ∧ e.2 < 18 ∧ e.1 ≠ e.2 ∧ ringAdjBool e.1 e.2 = true)) = true := by
  decide +kernel

theorem ringAdjBool_iff_mem :
    ∀ u : Fin 18, ∀ v : Fin 18,
      ringAdjBool u.val v.val = true ↔ (u.val, v.val) ∈ rings ∨ (v.val, u.val) ∈ rings := by
  decide +kernel

theorem badPair_spec :
    ∀ u : Fin 18, ∀ v : Fin 18,
      badPair u.val v.val = true ↔
        u = v ∨ ringAdjBool u.val v.val = true ∨
        ∃ w : Fin 18, ringAdjBool u.val w.val = true ∧ ringAdjBool v.val w.val = true := by
  decide +kernel

theorem ringAdjBool_deg2 :
    ∀ u : Fin 18, ((List.finRange 18).filter fun v => ringAdjBool u.val v.val).length = 2 := by
  decide +kernel

theorem rings_vcount :
    ∀ u : Fin 18, (rings.countP fun e => e.1 == u.val || e.2 == u.val) = 2 := by
  decide +kernel

theorem rings_zipIdx_nodup :
    ∀ ei1 ∈ rings.zipIdx 0, ∀ ei2 ∈ rings.zipIdx 0,
      s(ei1.1.1, ei1.1.2) = s(ei2.1.1, ei2.1.2) → ei1.2 = ei2.2 := by
  decide +kernel

theorem mask54_testBit : ∀ k : Fin 54, ((1 <<< 54) - 1).testBit k.val = true := by
  decide +kernel

theorem mask27_testBit : ∀ k : Fin 27, ((1 <<< 27) - 1).testBit k.val = true := by
  decide +kernel

theorem c13_step_adj :
    ∀ a k : Fin 13, ringAdjBool (5 + (a.val + k.val) % 13) (5 + (a.val + k.val + 1) % 13) = true := by
  decide +kernel

theorem c13_not_adj_non_step :
    ∀ a : Fin 13, ∀ ku kv : Fin 11,
      ku.val < kv.val →
      ringAdjBool (5 + (a.val + ku.val) % 13) (5 + (a.val + kv.val) % 13) = false →
      2 ≤ kv.val - ku.val := by
  decide +kernel

theorem c5_adj_steps :
    ringAdjBool 0 1 = true ∧ ringAdjBool 1 2 = true ∧ ringAdjBool 2 3 = true ∧
    ringAdjBool 3 4 = true ∧ ringAdjBool 4 0 = true := by
  decide +kernel

theorem ringAdjBool_c5_c13 :
    ∀ i j : Fin 18,
      ringAdjBool i.val j.val = true ↔
        (∃ hi : i.val < 5, ∃ hj : j.val < 5,
          let fi : Fin 5 := ⟨i.val, hi⟩
          let fj : Fin 5 := ⟨j.val, hj⟩
          fj.val = (fi.val + 1) % 5 ∨ fi.val = (fj.val + 1) % 5) ∨
        (∃ hi : 5 ≤ i.val, ∃ hj : 5 ≤ j.val,
          let fi : Fin 13 := ⟨i.val - 5, by omega⟩
          let fj : Fin 13 := ⟨j.val - 5, by omega⟩
          fj.val = (fi.val + 1) % 13 ∨ fi.val = (fj.val + 1) % 13) := by
  decide +kernel

-- Small zipIdx helpers
theorem mem_zipIdx_fst {α : Type*} : ∀ (l : List α) (n : Nat) (x : α) (i : Nat),
    (x, i) ∈ l.zipIdx n → x ∈ l
  | [], _, _, _, h => by simp [List.zipIdx] at h
  | a :: as, n, x, i, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with h | h
    · injection h with hx _; simp [hx]
    · simp [mem_zipIdx_fst as (n + 1) x i h]

theorem mem_zipIdx_ge {α : Type*} : ∀ (l : List α) (m : Nat) (z : α) (j : Nat),
    (z, j) ∈ l.zipIdx m → m ≤ j
  | [], _, _, _, h => by simp [List.zipIdx] at h
  | _ :: bs, m, z, j, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with h | h
    · injection h with _ hj; omega
    · have := mem_zipIdx_ge bs (m + 1) z j h; omega

theorem mem_zipIdx_inj {α : Type*} : ∀ (l : List α) (n : Nat) (x y : α) (i : Nat),
    (x, i) ∈ l.zipIdx n → (y, i) ∈ l.zipIdx n → x = y
  | [], _, _, _, _, h, _ => by simp [List.zipIdx] at h
  | _ :: as, n, x, y, i, h1, h2 => by
    simp only [List.zipIdx, List.mem_cons] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · injection h1 with hx _; injection h2 with hy _; exact hx.trans hy.symm
    · injection h1 with _ hi1; have := mem_zipIdx_ge as (n + 1) y i h2; omega
    · injection h2 with _ hi2; have := mem_zipIdx_ge as (n + 1) x i h1; omega
    · exact mem_zipIdx_inj as (n + 1) x y i h1 h2

theorem flatMap_nodup_disj : ∀ (l : List (Nat × Nat)) (n i1 i2 : Nat) (e1 e2 : Nat × Nat),
    (l.flatMap (fun e => [e.1, e.2])).Nodup →
    (e1, i1) ∈ l.zipIdx n → (e2, i2) ∈ l.zipIdx n → i1 ≠ i2 →
    e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2
  | [], _, _, _, _, _, _, h, _, _ => by simp [List.zipIdx] at h
  | a :: l, n, i1, i2, e1, e2, hnd, h1, h2, hne => by
    rw [List.flatMap_cons] at hnd
    have hnd_app := List.nodup_append.mp hnd
    have ha1_not : a.1 ∉ l.flatMap (fun e => [e.1, e.2]) := fun h => hnd_app.2.2 a.1 (by simp) a.1 h rfl
    have ha2_not : a.2 ∉ l.flatMap (fun e => [e.1, e.2]) := fun h => hnd_app.2.2 a.2 (by simp) a.2 h rfl
    have hl_nd : (l.flatMap (fun e => [e.1, e.2])).Nodup := hnd_app.2.1
    simp only [List.zipIdx, List.mem_cons] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · injection h1 with _ hi1; injection h2 with _ hi2; exact absurd (hi1.trans hi2.symm) hne
    · injection h1 with he1 _; subst he1
      have hmem := mem_zipIdx_fst l (n + 1) e2 i2 h2
      have h1m : e2.1 ∈ l.flatMap (fun e => [e.1, e.2]) := List.mem_flatMap.mpr ⟨e2, hmem, by simp⟩
      have h2m : e2.2 ∈ l.flatMap (fun e => [e.1, e.2]) := List.mem_flatMap.mpr ⟨e2, hmem, by simp⟩
      exact ⟨fun heq => ha1_not (heq ▸ h1m), fun heq => ha1_not (heq ▸ h2m)⟩
    · injection h2 with he2 _; subst he2
      have hmem := mem_zipIdx_fst l (n + 1) e1 i1 h1
      have h1m : e1.1 ∈ l.flatMap (fun e => [e.1, e.2]) := List.mem_flatMap.mpr ⟨e1, hmem, by simp⟩
      exact ⟨fun heq => ha1_not (heq.symm ▸ h1m), fun heq => ha2_not (heq.symm ▸ h1m)⟩
    · exact flatMap_nodup_disj l (n + 1) i1 i2 e1 e2 hl_nd h1 h2 hne

theorem testBit_shiftLeft_one (m k : Nat) :
    (1 <<< m).testBit k = decide (m = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : m ≤ k
  · simp only [h, decide_true, Bool.true_and]
    cases hd : k - m with
    | zero =>
      have : m = k := by omega
      simp [this]
    | succ d =>
      have : m ≠ k := by omega
      simp [this, Nat.testBit_succ]
  · have : m ≠ k := by omega
    simp [h, this]

theorem testBit_addHalf {u c used used' : Nat}
    (h : addHalf u c used = some used') :
    used.testBit (3 * u + c) = false ∧
    ∀ k, used'.testBit k = (used.testBit k || decide (k = 3 * u + c)) := by
  simp only [addHalf] at h
  split at h
  · rename_i hzero
    injection h with hEq
    subst used'
    have hzero' : used &&& (1 <<< (3 * u + c)) = 0 := beq_iff_eq.mp hzero
    have hbit : used.testBit (3 * u + c) = false := by
      have := congrArg (fun x => Nat.testBit x (3 * u + c)) hzero'
      rw [Nat.testBit_and, testBit_shiftLeft_one, decide_eq_true rfl, Bool.and_true, Nat.zero_testBit] at this
      exact this
    refine ⟨hbit, fun k => ?_⟩
    rw [Nat.testBit_or, testBit_shiftLeft_one]
    by_cases hk : k = 3 * u + c
    · subst hk; simp
    · have hk' : 3 * u + c ≠ k := Ne.symm hk
      simp [hk, hk']
  · simp at h

-- Cycle indexing lemmas adapted from H1Prefix.CycleIndex
def polygonSucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩

def cycleVertex {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) : Fin p.length ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    apply hc.getVert_injOn'
    · change i.val ≤ p.length - 1; have hi := i.isLt; omega
    · change j.val ≤ p.length - 1; have hj := j.isLt; omega
    · exact h

theorem cycleVertex_range {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) :
    Set.range (cycleVertex p hc) = p.toSubgraph.verts := by
  ext v
  rw [Walk.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact Walk.getVert_mem_support p _
  · intro hv
    obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases h : i < p.length
    · exact ⟨⟨i, h⟩, hi⟩
    · have hei : i = p.length := by omega
      have hn := hc.three_le_length
      refine ⟨⟨0, by omega⟩, ?_⟩
      change p.getVert 0 = v
      simpa [hei, Walk.getVert_length, Walk.getVert_zero] using hi

private theorem cycleVertex_succ {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i : Fin p.length) :
    cycleVertex p hc (polygonSucc i) = p.getVert (i.val + 1) := by
  change p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1)
  by_cases h : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt h]
  · have hi := i.isLt
    have he : i.val + 1 = p.length := by omega
    simp [he, Walk.getVert_length, Walk.getVert_zero]

theorem cycleVertex_adj {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i j : Fin p.length) :
    p.toSubgraph.Adj (cycleVertex p hc i) (cycleVertex p hc j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  constructor
  · intro h
    obtain ⟨k, he, hk⟩ := p.toSubgraph_adj_iff.mp h
    let a : Fin p.length := ⟨k, hk⟩
    change s(cycleVertex p hc a, p.getVert (a.val + 1)) =
      s(cycleVertex p hc i, cycleVertex p hc j) at he
    rw [← cycleVertex_succ p hc a, Sym2.eq_iff] at he
    rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inl (hb.symm.trans (congrArg polygonSucc ha))
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inr (hb.symm.trans (congrArg polygonSucc ha))
  · rintro (h | h)
    · rw [h, cycleVertex_succ p hc i]
      exact p.toSubgraph_adj_getVert i.isLt
    · rw [h, cycleVertex_succ p hc j]
      exact (p.toSubgraph_adj_getVert j.isLt).symm

theorem orderedCycle {V : Type*} {G : SimpleGraph V} {u : V} {n : Nat}
    (p : G.Walk u u) (hc : p.IsCycle) (hl : p.length = n) :
    ∃ f : Fin n ↪ V, Set.range f = p.toSubgraph.verts ∧
      ∀ i j : Fin n, p.toSubgraph.Adj (f i) (f j) ↔ j = polygonSucc i ∨ i = polygonSucc j := by
  let e : Fin n ≃ Fin p.length := finCongr hl.symm
  let f : Fin n ↪ V := e.toEmbedding.trans (cycleVertex p hc)
  refine ⟨f, ?_, ?_⟩
  · rw [← cycleVertex_range p hc]
    ext v
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩; obtain ⟨j, rfl⟩ := e.surjective i; exact ⟨j, rfl⟩
  · intro i j
    have hs (a : Fin n) : polygonSucc (e a) = e (polygonSucc a) := by
      apply Fin.ext
      change (a.val + 1) % p.length = (a.val + 1) % n
      rw [hl]
    change p.toSubgraph.Adj (cycleVertex p hc (e i)) (cycleVertex p hc (e j)) ↔ _
    rw [cycleVertex_adj, hs i, hs j, e.injective.eq_iff, e.injective.eq_iff]

def rotFin {n : Nat} (k : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + k.val) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩
  invFun i := ⟨(i.val + (n - k.val)) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt; have hk := k.isLt
    change ((i.val + k.val) % n + (n - k.val)) % n = i.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsum : k.val + (n - k.val) = n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt; have hk := k.isLt
    change ((i.val + (n - k.val)) % n + k.val) % n = i.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsum : (n - k.val) + k.val = n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

def reflFin {n : Nat} : Fin n ≃ Fin n where
  toFun i := ⟨(n - i.val) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩
  invFun i := ⟨(n - i.val) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have : n - i.val < n := by omega
      simp [Nat.mod_eq_of_lt this]
      have : n - (n - i.val) = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have : n - i.val < n := by omega
      simp [Nat.mod_eq_of_lt this]
      have : n - (n - i.val) = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi]

theorem rotFin5_adj : ∀ k i j : Fin 5,
    rotFin k j = polygonSucc (rotFin k i) ∨ rotFin k i = polygonSucc (rotFin k j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  decide +kernel

theorem rotFin13_adj : ∀ k i j : Fin 13,
    rotFin k j = polygonSucc (rotFin k i) ∨ rotFin k i = polygonSucc (rotFin k j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  decide +kernel

theorem reflFin5_adj : ∀ i j : Fin 5,
    reflFin j = polygonSucc (reflFin i) ∨ reflFin i = polygonSucc (reflFin j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  decide +kernel

theorem reflFin13_adj : ∀ i j : Fin 13,
    reflFin j = polygonSucc (reflFin i) ∨ reflFin i = polygonSucc (reflFin j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  decide +kernel

structure GraphModel (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj] where
  φ : Fin 18 ≃ V
  mf : Fin 18 → Fin 18
  hm_inv : Function.Involutive mf
  hm_ne : ∀ i, mf i ≠ i
  h_F : ∀ i j : Fin 18, F.Adj (φ i) (φ j) ↔ ringAdjBool i.val j.val = true
  h_sep : ∀ i, ¬ F.Adj (φ i) (φ (mf i))
  h_G : ∀ i j : Fin 18, G.Adj (φ i) (φ j) ↔ ringAdjBool i.val j.val = true ∨ mf i = j
  h_deg : ∀ v, G.degree v = 3
  h_bad : ∀ i : Fin 18, badPair i.val (mf i).val = false
  m : Nat → Nat
  hm_def : ∀ i (hi : i < 18), m i = (mf ⟨i, hi⟩).val

theorem GraphModel.m_lt {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {i : Nat} (hi : i < 18) : gm.m i < 18 := by
  rw [gm.hm_def i hi]
  exact (gm.mf ⟨i, hi⟩).isLt

theorem GraphModel.m_inv {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {i : Nat} (hi : i < 18) : gm.m (gm.m i) = i := by
  have hm := gm.m_lt hi
  rw [gm.hm_def (gm.m i) hm]
  have h1 : (⟨gm.m i, hm⟩ : Fin 18) = gm.mf ⟨i, hi⟩ := by
    apply Fin.ext; exact gm.hm_def i hi
  rw [h1, gm.hm_inv ⟨i, hi⟩]

theorem GraphModel.m_symm {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {i j : Nat} (hi : i < 18) (hj : j < 18) :
    gm.m i = j ↔ gm.m j = i :=
  ⟨fun h => by rw [← h, gm.m_inv hi], fun h => by rw [← h, gm.m_inv hj]⟩

theorem GraphModel.m_ne {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {i : Nat} (hi : i < 18) : gm.m i ≠ i := by
  intro heq
  apply gm.hm_ne ⟨i, hi⟩
  apply Fin.ext
  rw [← gm.hm_def i hi]
  exact heq

theorem GraphModel.adj_of_lt {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {i j : Nat} (hi : i < 18) (hj : j < 18)
    (h : ringAdjBool i j = true ∨ gm.m i = j) :
    G.Adj (gm.φ ⟨i, hi⟩) (gm.φ ⟨j, hj⟩) := by
  rw [gm.h_G]
  rcases h with h | h
  · exact Or.inl h
  · right; apply Fin.ext; rw [← gm.hm_def i hi]; exact h

theorem GraphModel.edge_card {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) : G.edgeFinset.card = 27 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hcard : (Finset.univ : Finset V).card = 18 := by
    simp [Fintype.card_congr gm.φ.symm]
  have hs : ∑ v : V, G.degree v = 18 * 3 := by
    rw [Finset.sum_congr rfl (fun v _ => gm.h_deg v), Finset.sum_const, smul_eq_mul, hcard]
  omega

noncomputable def gmToEdge {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) (e : Nat × Nat) : Sym2 V :=
  if h : e.1 < 18 ∧ e.2 < 18 then s(gm.φ ⟨e.1, h.1⟩, gm.φ ⟨e.2, h.2⟩)
  else s(gm.φ ⟨0, by omega⟩, gm.φ ⟨0, by omega⟩)

theorem gmToEdge_mem {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) (e : Nat × Nat) (h : e.1 < 18 ∧ e.2 < 18)
    (hadj : ringAdjBool e.1 e.2 = true ∨ gm.m e.1 = e.2) :
    gmToEdge gm e ∈ G.edgeFinset := by
  rw [gmToEdge, dif_pos h, SimpleGraph.mem_edgeFinset]
  exact gm.adj_of_lt h.1 h.2 hadj

-- Shared Nodup for (rings ++ p).map (gmToEdge gm)
theorem es_sym2_nodup {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {p : List (Nat × Nat)}
    (hp_lt : ∀ e ∈ p, e.1 < 18 ∧ e.2 < 18 ∧ gm.m e.1 = e.2)
    (hp_nd : (p.flatMap (fun e => [e.1, e.2])).Nodup) :
    ((rings ++ p).map (gmToEdge gm)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · have h_inj : ∀ e1 ∈ rings, ∀ e2 ∈ rings, gmToEdge gm e1 = gmToEdge gm e2 →
        s(e1.1, e1.2) = s(e2.1, e2.2) := by
      intro e1 he1 e2 he2 hto
      have hl1 := List.all_eq_true.mp rings_mem_lt e1 he1
      have hl2 := List.all_eq_true.mp rings_mem_lt e2 he2
      simp only [decide_eq_true_eq] at hl1 hl2
      rw [gmToEdge, dif_pos ⟨hl1.1, hl1.2.1⟩, gmToEdge, dif_pos ⟨hl2.1, hl2.2.1⟩, Sym2.eq_iff] at hto
      simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hto
      rw [Sym2.eq_iff]; exact hto
    have hr_nd_sym : (rings.map (fun e => s(e.1, e.2))).Nodup := by decide +kernel
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hr_nd_sym ⊢
    exact hr_nd_sym.imp_of_mem (fun ha hb hne heq => hne (h_inj _ ha _ hb heq))
  · induction p with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons] at hp_nd
      have hnd_app := List.nodup_append.mp hp_nd
      have h_ih := ih (fun e he => hp_lt e (by simp [he])) hnd_app.2.1
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, h_ih⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hba⟩ := hmem
      obtain ⟨ha1, ha2, _⟩ := hp_lt a (by simp)
      obtain ⟨hb1, hb2, _⟩ := hp_lt b (by simp [hb])
      rw [gmToEdge, dif_pos ⟨hb1, hb2⟩, gmToEdge, dif_pos ⟨ha1, ha2⟩, Sym2.eq_iff] at hba
      simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hba
      have hbm1 : b.1 ∈ l.flatMap (fun e => [e.1, e.2]) := List.mem_flatMap.mpr ⟨b, hb, by simp⟩
      have hbm2 : b.2 ∈ l.flatMap (fun e => [e.1, e.2]) := List.mem_flatMap.mpr ⟨b, hb, by simp⟩
      rcases hba with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hnd_app.2.2 b.1 (by simp [h1]) b.1 hbm1 rfl
      · exact hnd_app.2.2 b.2 (by simp [h2]) b.2 hbm2 rfl
  · intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    obtain ⟨er, her, rfl⟩ := hx
    obtain ⟨ep, hep, hy_eq⟩ := hy
    have hrl := List.all_eq_true.mp rings_mem_lt er her
    simp only [decide_eq_true_eq] at hrl
    obtain ⟨hp1, hp2, hpm⟩ := hp_lt ep hep
    rw [← hxy, gmToEdge, dif_pos ⟨hp1, hp2⟩, gmToEdge, dif_pos ⟨hrl.1, hrl.2.1⟩, Sym2.eq_iff] at hy_eq
    simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hy_eq
    have hF : F.Adj (gm.φ ⟨ep.1, hp1⟩) (gm.φ ⟨ep.2, hp2⟩) := by
      rw [gm.h_F]
      rcases hy_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change ringAdjBool ep.1 ep.2 = true
        rw [h1, h2]; exact hrl.2.2.2
      · change ringAdjBool ep.1 ep.2 = true
        rw [h1, h2]
        have := (ringAdjBool_iff_mem ⟨er.1, hrl.1⟩ ⟨er.2, hrl.2.1⟩).mp hrl.2.2.2
        exact (ringAdjBool_iff_mem ⟨er.2, hrl.2.1⟩ ⟨er.1, hrl.1⟩).mpr this.symm
    have hmf : (⟨ep.2, hp2⟩ : Fin 18) = gm.mf ⟨ep.1, hp1⟩ := by
      apply Fin.ext; rw [← gm.hm_def ep.1 hp1]; exact hpm.symm
    rw [hmf] at hF
    exact gm.h_sep ⟨ep.1, hp1⟩ hF

-- Soundness of checkSeal
theorem checkSeal_matchings {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    {d bits : Nat} {p : List (Nat × Nat)} {r : List Nat}
    (hp_lt : ∀ e ∈ p, e.1 < 18 ∧ e.2 < 18 ∧ gm.m e.1 = e.2)
    (hr_lt : ∀ v ∈ r, v < 18 ∧ gm.m v ∈ r)
    (h_nodup : (p.flatMap (fun e => [e.1, e.2]) ++ r).Nodup)
    (hseal : checkSeal d bits (rings ++ p) r = true) :
    ∃ M : Fin 3 → Finset (Sym2 V),
      (∀ c, M c ⊆ G.edgeFinset) ∧
      (∀ v c, ((M c).filter (v ∈ ·)).card = 1) ∧
      (∀ c1 c2, c1 ≠ c2 → Disjoint (M c1) (M c2)) := by
  classical
  simp only [checkSeal, Bool.and_eq_true, decide_eq_true_eq] at hseal
  obtain ⟨hd, hgo⟩ := hseal
  cases h1 : goEs bits 0 0 (rings ++ p) with
  | none => simp [h1] at hgo
  | some u1 =>
    simp only [h1] at hgo
    cases h2 : goR d u1 r with
    | none => simp [h2] at hgo
    | some u2 =>
      simp only [h2, beq_iff_eq] at hgo
      have h_es_lt : ∀ e ∈ rings ++ p, e.1 < 18 ∧ e.2 < 18 ∧ e.1 ≠ e.2 := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · have := List.all_eq_true.mp rings_mem_lt e he
          simp only [decide_eq_true_eq] at this
          exact ⟨this.1, this.2.1, this.2.2.1⟩
        · obtain ⟨h1', h2', hm'⟩ := hp_lt e he
          refine ⟨h1', h2', fun heq => ?_⟩
          exact gm.m_ne h1' (hm'.trans heq.symm)
      have goEs_bits : ∀ (idx init : Nat) (es : List (Nat × Nat)) (res : Nat),
          (∀ e ∈ es, e.1 < 18 ∧ e.2 < 18 ∧ e.1 ≠ e.2) →
          goEs bits idx init es = some res →
          (∀ ei ∈ es.zipIdx idx, ((bits >>> (2 * ei.2)) &&& 3) < 3) ∧
          (∀ k, res.testBit k = true ↔ init.testBit k = true ∨
            ∃ ei ∈ es.zipIdx idx,
              (k = 3 * ei.1.1 + ((bits >>> (2 * ei.2)) &&& 3) ∨
               k = 3 * ei.1.2 + ((bits >>> (2 * ei.2)) &&& 3))) ∧
          (∀ ei1 ∈ es.zipIdx idx, ∀ ei2 ∈ es.zipIdx idx,
            ei1.2 ≠ ei2.2 →
              (3 * ei1.1.1 + ((bits >>> (2 * ei1.2)) &&& 3) ≠ 3 * ei2.1.1 + ((bits >>> (2 * ei2.2)) &&& 3) ∧
               3 * ei1.1.1 + ((bits >>> (2 * ei1.2)) &&& 3) ≠ 3 * ei2.1.2 + ((bits >>> (2 * ei2.2)) &&& 3) ∧
               3 * ei1.1.2 + ((bits >>> (2 * ei1.2)) &&& 3) ≠ 3 * ei2.1.1 + ((bits >>> (2 * ei2.2)) &&& 3) ∧
               3 * ei1.1.2 + ((bits >>> (2 * ei1.2)) &&& 3) ≠ 3 * ei2.1.2 + ((bits >>> (2 * ei2.2)) &&& 3))) ∧
          (∀ ei ∈ es.zipIdx idx,
            init.testBit (3 * ei.1.1 + ((bits >>> (2 * ei.2)) &&& 3)) = false ∧
            init.testBit (3 * ei.1.2 + ((bits >>> (2 * ei.2)) &&& 3)) = false) := by
        intro idx init es res hes_lt hgoEs
        induction es generalizing idx init with
        | nil =>
          simp only [goEs, Option.some.injEq] at hgoEs
          subst res
          simp [List.zipIdx]
        | cons e es ih =>
          rcases e with ⟨a, b⟩
          have heab := hes_lt (a, b) (by simp)
          have hes' : ∀ x : Nat × Nat, x ∈ es → x.1 < 18 ∧ x.2 < 18 ∧ x.1 ≠ x.2 :=
            fun x hx => hes_lt x (by simp [hx])
          simp only [goEs] at hgoEs
          split at hgoEs
          · simp at hgoEs
          · rename_i hc_lt
            have hc3 : (bits >>> (2 * idx)) &&& 3 < 3 := by omega
            cases ha1 : addHalf a ((bits >>> (2 * idx)) &&& 3) init with
            | none => simp [ha1] at hgoEs
            | some used1 =>
              simp only [ha1] at hgoEs
              cases ha2 : addHalf b ((bits >>> (2 * idx)) &&& 3) used1 with
              | none => simp [ha2] at hgoEs
              | some used2 =>
                simp only [ha2] at hgoEs
                obtain ⟨hbit_a, htb1⟩ := testBit_addHalf ha1
                obtain ⟨hbit_b, htb2⟩ := testBit_addHalf ha2
                obtain ⟨ih_c, ih_bit, ih_disj, ih_init⟩ := ih (idx + 1) used2 hes' hgoEs
                have hzip : ((a, b) :: es).zipIdx idx = ((a, b), idx) :: es.zipIdx (idx + 1) := rfl
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro ei hei
                  rw [hzip, List.mem_cons] at hei
                  rcases hei with rfl | hei
                  · exact hc3
                  · exact ih_c ei hei
                · intro k
                  rw [ih_bit k]
                  constructor
                  · rintro (hk | ⟨ei, hei, hk'⟩)
                    · rw [htb2 k, htb1 k] at hk
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
                      rcases hk with (hk | hk) | hk
                      · exact Or.inl hk
                      · exact Or.inr ⟨((a, b), idx), by simp [hzip], Or.inl hk⟩
                      · exact Or.inr ⟨((a, b), idx), by simp [hzip], Or.inr hk⟩
                    · exact Or.inr ⟨ei, by simp [hzip, hei], hk'⟩
                  · rintro (hk | ⟨ei, hei, hk'⟩)
                    · left; rw [htb2 k, htb1 k, hk]; simp
                    · rw [hzip, List.mem_cons] at hei
                      rcases hei with rfl | hei
                      · left; rw [htb2 k, htb1 k]
                        rcases hk' with rfl | rfl <;> simp
                      · exact Or.inr ⟨ei, hei, hk'⟩
                · intro ei1 hei1 ei2 hei2 hne
                  rw [hzip, List.mem_cons] at hei1 hei2
                  rcases hei1 with rfl | hei1 <;> rcases hei2 with rfl | hei2
                  · exact absurd rfl hne
                  · have hno := ih_init ei2 hei2
                    simp only [htb2, htb1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hno
                    change (3 * ((a, b), idx).1.1 + (bits >>> (2 * ((a, b), idx).2) &&& 3) ≠ _) ∧
                      (3 * ((a, b), idx).1.1 + (bits >>> (2 * ((a, b), idx).2) &&& 3) ≠ _) ∧
                      (3 * ((a, b), idx).1.2 + (bits >>> (2 * ((a, b), idx).2) &&& 3) ≠ _) ∧
                      (3 * ((a, b), idx).1.2 + (bits >>> (2 * ((a, b), idx).2) &&& 3) ≠ _)
                    dsimp only
                    exact ⟨fun h => hno.1.1.2 h.symm, fun h => hno.2.1.2 h.symm,
                      fun h => hno.1.2 h.symm, fun h => hno.2.2 h.symm⟩
                  · have hno := ih_init ei1 hei1
                    simp only [htb2, htb1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hno
                    change _ ≠ 3 * ((a, b), idx).1.1 + (bits >>> (2 * ((a, b), idx).2) &&& 3) ∧
                      _ ≠ 3 * ((a, b), idx).1.2 + (bits >>> (2 * ((a, b), idx).2) &&& 3) ∧
                      _ ≠ 3 * ((a, b), idx).1.1 + (bits >>> (2 * ((a, b), idx).2) &&& 3) ∧
                      _ ≠ 3 * ((a, b), idx).1.2 + (bits >>> (2 * ((a, b), idx).2) &&& 3)
                    dsimp only
                    exact ⟨hno.1.1.2, hno.1.2, hno.2.1.2, hno.2.2⟩
                  · exact ih_disj ei1 hei1 ei2 hei2 hne
                · intro ei hei
                  rw [hzip, List.mem_cons] at hei
                  rcases hei with rfl | hei
                  · refine ⟨hbit_a, ?_⟩
                    by_contra hcon
                    have htrue : used1.testBit (3 * b + ((bits >>> (2 * idx)) &&& 3)) = true := by
                      rw [htb1]
                      have hinit : init.testBit (3 * b + ((bits >>> (2 * idx)) &&& 3)) = true := by
                        cases hb : init.testBit (3 * b + ((bits >>> (2 * idx)) &&& 3)) <;> simp_all
                      simp [hinit]
                    simp [htrue] at hbit_b
                  · have hno := ih_init ei hei
                    simp only [htb2, htb1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hno
                    exact ⟨hno.1.1.1, hno.2.1.1⟩
      have goR_bits : ∀ (init : Nat) (rl : List Nat) (res : Nat),
          goR d init rl = some res →
          (∀ k, res.testBit k = true ↔ init.testBit k = true ∨ ∃ v ∈ rl, k = 3 * v + d) ∧
          (∀ v ∈ rl, init.testBit (3 * v + d) = false) := by
        intro init rl res hgoR
        induction rl generalizing init with
        | nil =>
          simp only [goR, Option.some.injEq] at hgoR
          subst res
          simp
        | cons v rl ih =>
          simp only [goR] at hgoR
          cases ha : addHalf v d init with
          | none => simp [ha] at hgoR
          | some used1 =>
            simp only [ha] at hgoR
            obtain ⟨hbit_v, htb⟩ := testBit_addHalf ha
            obtain ⟨ih_bit, ih_init⟩ := ih used1 hgoR
            refine ⟨fun k => ?_, fun w hw => ?_⟩
            · rw [ih_bit k]
              constructor
              · rintro (hk | ⟨w, hw, rfl⟩)
                · rw [htb k] at hk
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
                  rcases hk with hk | rfl
                  · exact Or.inl hk
                  · exact Or.inr ⟨v, by simp, rfl⟩
                · exact Or.inr ⟨w, by simp [hw], rfl⟩
              · rintro (hk | ⟨w, hw, rfl⟩)
                · left; rw [htb k, hk]; simp
                · rcases List.mem_cons.mp hw with rfl | hw
                  · left; rw [htb]; simp
                  · exact Or.inr ⟨w, hw, rfl⟩
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact hbit_v
              · have := ih_init w hw
                rw [htb] at this
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
                exact this.1
      obtain ⟨hes_c, hes_bit, hes_disj, _⟩ := goEs_bits 0 0 (rings ++ p) u1 h_es_lt h1
      obtain ⟨hr_bit, hr_init⟩ := goR_bits u1 r u2 h2
      let esPairs := ((rings ++ p).zipIdx 0).map (fun ei => (gmToEdge gm ei.1, (bits >>> (2 * ei.2)) &&& 3))
      let rPairs := (r.filter (fun v => decide (v < gm.m v))).map
        (fun v => (gmToEdge gm (v, gm.m v), d))
      let allPairs := esPairs ++ rPairs
      let M (c : Fin 3) : Finset (Sym2 V) :=
        ((allPairs.filter (fun x => x.2 == c.val)).map Prod.fst).toFinset
      refine ⟨M, ?_, ?_, ?_⟩
      · intro c e he
        simp only [M, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at he
        obtain ⟨⟨e', c'⟩, ⟨hmem, _⟩, rfl⟩ := he
        rcases List.mem_append.mp hmem with hmem | hmem
        · rw [List.mem_map] at hmem
          obtain ⟨ei, hei, hinj⟩ := hmem
          injection hinj with h1' _
          have hei_mem := mem_zipIdx_fst (rings ++ p) 0 ei.1 ei.2 hei
          have hlt : ei.1.1 < 18 ∧ ei.1.2 < 18 :=
            ⟨(h_es_lt ei.1 hei_mem).1, (h_es_lt ei.1 hei_mem).2.1⟩
          rw [← h1']
          apply gmToEdge_mem gm ei.1 hlt
          rcases List.mem_append.mp hei_mem with hring | hp
          · have hrm := List.all_eq_true.mp rings_mem_lt ei.1 hring
            simp only [decide_eq_true_eq] at hrm
            exact Or.inl hrm.2.2.2
          · exact Or.inr (hp_lt ei.1 hp).2.2
        · rw [List.mem_map] at hmem
          obtain ⟨v, hv, hinj⟩ := hmem
          injection hinj with h1' _
          rw [List.mem_filter] at hv
          have hv18 := (hr_lt v hv.1).1
          rw [← h1']
          exact gmToEdge_mem gm (v, gm.m v) ⟨hv18, gm.m_lt hv18⟩ (Or.inr rfl)
      · have h_u2 : ∀ (i : Fin 18) (c : Fin 3), u2.testBit (3 * i.val + c.val) = true := by
          intro i c
          rw [hgo]
          exact mask54_testBit ⟨3 * i.val + c.val, by omega⟩
        have h_exists : ∀ (i : Fin 18) (c : Fin 3), ∃ e ∈ M c, gm.φ i ∈ e := by
          intro i c
          have hbit := h_u2 i c
          rw [hr_bit] at hbit
          rcases hbit with hbit | ⟨v, hv, heq⟩
          · rw [hes_bit] at hbit
            rcases hbit with h0 | ⟨ei, hei, h3⟩
            · simp at h0
            · have hclt := hes_c ei hei
              have hc : ((bits >>> (2 * ei.2)) &&& 3) = c.val := by omega
              have hei_mem := mem_zipIdx_fst (rings ++ p) 0 ei.1 ei.2 hei
              have hlt : ei.1.1 < 18 ∧ ei.1.2 < 18 :=
                ⟨(h_es_lt ei.1 hei_mem).1, (h_es_lt ei.1 hei_mem).2.1⟩
              refine ⟨gmToEdge gm ei.1, ?_, ?_⟩
              · simp only [M, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
                refine ⟨(gmToEdge gm ei.1, c.val), ⟨List.mem_append_left _ ?_, rfl⟩, rfl⟩
                rw [List.mem_map]
                exact ⟨ei, hei, by rw [hc]⟩
              · rw [gmToEdge, dif_pos hlt, Sym2.mem_iff]
                rcases h3 with h3 | h3
                · have : ei.1.1 = i.val := by omega
                  left; exact congrArg gm.φ (Fin.ext this.symm)
                · have : ei.1.2 = i.val := by omega
                  right; exact congrArg gm.φ (Fin.ext this.symm)
          · have hdc : d = c.val := by omega
            have hi_val : v = i.val := by omega
            have hv_lt := (hr_lt v hv).1
            have hmv_r := (hr_lt v hv).2
            have hne : v ≠ gm.m v := Ne.symm (gm.m_ne hv_lt)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine ⟨gmToEdge gm (v, gm.m v), ?_, ?_⟩
              · simp only [M, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
                refine ⟨(gmToEdge gm (v, gm.m v), d), ⟨List.mem_append_right _ ?_, hdc⟩, rfl⟩
                rw [List.mem_map]
                exact ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true hlt⟩, rfl⟩
              · rw [gmToEdge, dif_pos ⟨hv_lt, gm.m_lt hv_lt⟩, Sym2.mem_iff]
                left; exact congrArg gm.φ (Fin.ext hi_val.symm)
            · refine ⟨gmToEdge gm (gm.m v, v), ?_, ?_⟩
              · simp only [M, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
                refine ⟨(gmToEdge gm (gm.m v, v), d), ⟨List.mem_append_right _ ?_, hdc⟩, rfl⟩
                rw [List.mem_map]
                refine ⟨gm.m v, List.mem_filter.mpr ⟨hmv_r, decide_eq_true ?_⟩, ?_⟩
                · rw [gm.m_inv hv_lt]; exact hgt
                · rw [gm.m_inv hv_lt]
              · rw [gmToEdge, dif_pos ⟨gm.m_lt hv_lt, hv_lt⟩, Sym2.mem_iff]
                right; exact congrArg gm.φ (Fin.ext hi_val.symm)
        have h_uniq : ∀ (i : Fin 18) (c : Fin 3) (e1 e2 : Sym2 V),
            e1 ∈ M c → gm.φ i ∈ e1 → e2 ∈ M c → gm.φ i ∈ e2 → e1 = e2 := by
          intro i c e1 e2 he1 hm1 he2 hm2
          have mem_of_Mc : ∀ {e}, e ∈ M c → gm.φ i ∈ e →
              (∃ ei ∈ (rings ++ p).zipIdx 0, gmToEdge gm ei.1 = e ∧ ((bits >>> (2 * ei.2)) &&& 3) = c.val ∧
                (ei.1.1 = i.val ∨ ei.1.2 = i.val)) ∨
              (c.val = d ∧ i.val ∈ r ∧ e = s(gm.φ i, gm.φ (gm.mf i))) := by
            intro e he hmi
            simp only [M, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at he
            obtain ⟨⟨e', c'⟩, ⟨hmem, rfl⟩, rfl⟩ := he
            rcases List.mem_append.mp hmem with hmem | hmem
            · rw [List.mem_map] at hmem
              obtain ⟨ei, hei, hinj⟩ := hmem
              injection hinj with h1' h2'
              have hei_mem := mem_zipIdx_fst (rings ++ p) 0 ei.1 ei.2 hei
              have hlt : ei.1.1 < 18 ∧ ei.1.2 < 18 :=
                ⟨(h_es_lt ei.1 hei_mem).1, (h_es_lt ei.1 hei_mem).2.1⟩
              left
              refine ⟨ei, hei, h1', h2', ?_⟩
              rw [← h1', gmToEdge, dif_pos hlt, Sym2.mem_iff] at hmi
              simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hmi
              rcases hmi with h | h <;> [left; right] <;> exact h.symm
            · rw [List.mem_map] at hmem
              obtain ⟨v, hv, hinj⟩ := hmem
              injection hinj with h1' h2'
              rw [List.mem_filter] at hv
              have hv18 := (hr_lt v hv.1).1
              have hmv18 := gm.m_lt hv18
              rw [← h1', gmToEdge, dif_pos ⟨hv18, hmv18⟩, Sym2.mem_iff] at hmi
              right
              refine ⟨h2'.symm, ?_, ?_⟩
              · rcases hmi with hmi | hmi
                · have : i.val = v := congrArg Fin.val (gm.φ.injective hmi)
                  rw [this]; exact hv.1
                · have : i.val = gm.m v := congrArg Fin.val (gm.φ.injective hmi)
                  rw [this]; exact (hr_lt v hv.1).2
              · rw [← h1', gmToEdge, dif_pos ⟨hv18, hmv18⟩]
                rcases hmi with hmi | hmi
                · have hi_eq : (⟨v, hv18⟩ : Fin 18) = i := gm.φ.injective hmi.symm
                  have hmv : (⟨gm.m v, hmv18⟩ : Fin 18) = gm.mf i := by
                    rw [← hi_eq]; apply Fin.ext; exact gm.hm_def v hv18
                  rw [hi_eq, hmv]
                · have hi_eq : (⟨gm.m v, hmv18⟩ : Fin 18) = i := gm.φ.injective hmi.symm
                  have hv_eq : (⟨v, hv18⟩ : Fin 18) = gm.mf i := by
                    rw [← hi_eq]; apply Fin.ext
                    have h' : (⟨gm.m v, hmv18⟩ : Fin 18) = gm.mf ⟨v, hv18⟩ := by
                      apply Fin.ext; exact gm.hm_def v hv18
                    rw [h', gm.hm_inv]
                  rw [hi_eq, hv_eq, Sym2.eq_swap]
          rcases mem_of_Mc he1 hm1 with ⟨ei1, hei1, rfl, hc1, hi1⟩ | ⟨_, hir1, rfl⟩ <;>
          rcases mem_of_Mc he2 hm2 with ⟨ei2, hei2, h_e2, hc2, hi2⟩ | ⟨_, hir2, h_e2⟩
          · have hidx : ei1.2 = ei2.2 := by
              by_contra hne
              have hdisj := hes_disj ei1 hei1 ei2 hei2 hne
              rcases hi1 with ha1 | hb1 <;> rcases hi2 with ha2 | hb2
              · exact hdisj.1 (by omega)
              · exact hdisj.2.1 (by omega)
              · exact hdisj.2.2.1 (by omega)
              · exact hdisj.2.2.2 (by omega)
            have heq : ei1 = ei2 := by
              rcases ei1 with ⟨e1', i1'⟩; rcases ei2 with ⟨e2', i2'⟩
              simp only at hidx; subst hidx
              exact Prod.ext (mem_zipIdx_inj (rings ++ p) 0 e1' e2' i1' hei1 hei2) rfl
            rw [← h_e2, heq]
          · exfalso
            have hnot := hr_init i.val hir2
            have hu1_true : u1.testBit (3 * i.val + d) = true := by
              rw [hes_bit]
              right; refine ⟨ei1, hei1, ?_⟩
              rcases hi1 with h | h <;> [left; right] <;> omega
            simp [hu1_true] at hnot
          · exfalso
            have hnot := hr_init i.val hir1
            have hu1_true : u1.testBit (3 * i.val + d) = true := by
              rw [hes_bit]
              right; refine ⟨ei2, hei2, ?_⟩
              rcases hi2 with h | h <;> [left; right] <;> omega
            simp [hu1_true] at hnot
          · exact h_e2.symm
        intro v c
        obtain ⟨i, rfl⟩ := gm.φ.surjective v
        obtain ⟨e, he, hmem⟩ := h_exists i c
        rw [Finset.card_eq_one]
        refine ⟨e, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨he, hmem⟩, ?_⟩⟩
        intro e' he'
        rw [Finset.mem_filter] at he'
        exact h_uniq i c e' e he'.1 he'.2 he hmem
      · intro c1 c2 hne
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [M, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at he1 he2
        obtain ⟨⟨e1, _⟩, ⟨hm1, rfl⟩, h_eq1⟩ := he1
        obtain ⟨⟨e2, _⟩, ⟨hm2, rfl⟩, h_eq2⟩ := he2
        have h_ne_col : c1.val ≠ c2.val := Fin.val_ne_of_ne hne
        have zip_app : ((rings ++ p).zipIdx 0) = rings.zipIdx 0 ++ p.zipIdx rings.length := by
          simp [List.zipIdx_append]
        have es_app : esPairs =
            (rings.zipIdx 0).map (fun ei => (gmToEdge gm ei.1, (bits >>> (2 * ei.2)) &&& 3)) ++
            (p.zipIdx rings.length).map (fun ei => (gmToEdge gm ei.1, (bits >>> (2 * ei.2)) &&& 3)) := by
          simp [esPairs, zip_app, List.map_append]
        have not_F_of_p_or_r : ∀ x ∈
            ((p.zipIdx rings.length).map (fun ei => (gmToEdge gm ei.1, (bits >>> (2 * ei.2)) &&& 3)) ++ rPairs),
            ∃ a : Fin 18, x.1 = s(gm.φ a, gm.φ (gm.mf a)) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · rw [List.mem_map] at hx
            obtain ⟨ei, hei, rfl⟩ := hx
            have hpm := mem_zipIdx_fst p rings.length ei.1 ei.2 hei
            obtain ⟨ha, hb, hmab⟩ := hp_lt ei.1 hpm
            refine ⟨⟨ei.1.1, ha⟩, ?_⟩
            rw [gmToEdge, dif_pos ⟨ha, hb⟩]
            exact congrArg (fun v => s(gm.φ ⟨ei.1.1, ha⟩, gm.φ v))
              (Fin.ext (by rw [← gm.hm_def ei.1.1 ha]; exact hmab.symm))
          · rw [List.mem_map] at hx
            obtain ⟨v, hv, rfl⟩ := hx
            rw [List.mem_filter] at hv
            have hv18 := (hr_lt v hv.1).1
            rw [gmToEdge, dif_pos ⟨hv18, gm.m_lt hv18⟩]
            exact ⟨⟨v, hv18⟩, congrArg (fun u => s(gm.φ ⟨v, hv18⟩, gm.φ u))
              (Fin.ext (gm.hm_def v hv18))⟩
        have is_F_of_rings : ∀ x ∈ (rings.zipIdx 0).map (fun ei => (gmToEdge gm ei.1, (bits >>> (2 * ei.2)) &&& 3)),
            ∀ a b : V, x.1 = s(a, b) → F.Adj a b := by
          intro x hx a b hab
          rw [List.mem_map] at hx
          obtain ⟨ei, hei, rfl⟩ := hx
          have hrm := mem_zipIdx_fst rings 0 ei.1 ei.2 hei
          have hl := List.all_eq_true.mp rings_mem_lt ei.1 hrm
          simp only [decide_eq_true_eq] at hl
          rw [gmToEdge, dif_pos ⟨hl.1, hl.2.1⟩, Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (gm.h_F ⟨ei.1.1, hl.1⟩ ⟨ei.1.2, hl.2.1⟩).mpr hl.2.2.2
          · exact ((gm.h_F ⟨ei.1.1, hl.1⟩ ⟨ei.1.2, hl.2.1⟩).mpr hl.2.2.2).symm
        have h_all_eq : allPairs =
            (rings.zipIdx 0).map (fun ei => (gmToEdge gm ei.1, (bits >>> (2 * ei.2)) &&& 3)) ++
            ((p.zipIdx rings.length).map (fun ei => (gmToEdge gm ei.1, (bits >>> (2 * ei.2)) &&& 3)) ++ rPairs) := by
          simp [allPairs, es_app, List.append_assoc]
        rw [h_all_eq] at hm1 hm2
        have rings_nodup_edge : ∀ (ei1 ei2 : (Nat × Nat) × Nat),
            ei1 ∈ rings.zipIdx 0 → ei2 ∈ rings.zipIdx 0 → gmToEdge gm ei1.1 = gmToEdge gm ei2.1 → ei1.2 = ei2.2 := by
          intro ei1 ei2 he1' he2' hto
          have hm1' := mem_zipIdx_fst rings 0 ei1.1 ei1.2 he1'
          have hm2' := mem_zipIdx_fst rings 0 ei2.1 ei2.2 he2'
          have hl1 := List.all_eq_true.mp rings_mem_lt ei1.1 hm1'
          have hl2 := List.all_eq_true.mp rings_mem_lt ei2.1 hm2'
          simp only [decide_eq_true_eq] at hl1 hl2
          have hs : s(ei1.1.1, ei1.1.2) = s(ei2.1.1, ei2.1.2) := by
            rw [gmToEdge, dif_pos ⟨hl1.1, hl1.2.1⟩, gmToEdge, dif_pos ⟨hl2.1, hl2.2.1⟩, Sym2.eq_iff] at hto
            simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hto
            rw [Sym2.eq_iff]; exact hto
          exact rings_zipIdx_nodup ei1 he1' ei2 he2' hs
        rcases List.mem_append.mp hm1 with hm1 | hm1 <;> rcases List.mem_append.mp hm2 with hm2 | hm2
        · rw [List.mem_map] at hm1 hm2
          obtain ⟨ei1, hei1, heq1⟩ := hm1
          obtain ⟨ei2, hei2, heq2⟩ := hm2
          have hf1 : gmToEdge gm ei1.1 = e1 := congrArg Prod.fst heq1
          have hf2 : gmToEdge gm ei2.1 = e2 := congrArg Prod.fst heq2
          have hs1 : ((bits >>> (2 * ei1.2)) &&& 3) = c1.val := congrArg Prod.snd heq1
          have hs2 : ((bits >>> (2 * ei2.2)) &&& 3) = c2.val := congrArg Prod.snd heq2
          have h_edge : gmToEdge gm ei1.1 = gmToEdge gm ei2.1 := hf1.trans (h_eq1.trans h_eq2.symm |>.trans hf2.symm)
          have hidx := rings_nodup_edge ei1 ei2 hei1 hei2 h_edge
          exact h_ne_col (hs1.symm.trans (by rw [hidx]; exact hs2))
        · obtain ⟨a, ha⟩ := not_F_of_p_or_r (e2, c2.val) hm2
          have h_ed : (e1, c1.val).1 = s(gm.φ a, gm.φ (gm.mf a)) := h_eq1.trans (h_eq2.symm.trans ha)
          exact gm.h_sep a (is_F_of_rings (e1, c1.val) hm1 (gm.φ a) (gm.φ (gm.mf a)) h_ed)
        · obtain ⟨a, ha⟩ := not_F_of_p_or_r (e1, c1.val) hm1
          have h_ed : (e2, c2.val).1 = s(gm.φ a, gm.φ (gm.mf a)) := h_eq2.trans (h_eq1.symm.trans ha)
          exact gm.h_sep a (is_F_of_rings (e2, c2.val) hm2 (gm.φ a) (gm.φ (gm.mf a)) h_ed)
        · have hp_nd : (p.flatMap (fun e => [e.1, e.2])).Nodup := (List.nodup_append.mp h_nodup).1
          have h_disj_pr := (List.nodup_append.mp h_nodup).2.2
          rcases List.mem_append.mp hm1 with hm1 | hm1 <;> rcases List.mem_append.mp hm2 with hm2 | hm2
          · rw [List.mem_map] at hm1 hm2
            obtain ⟨ei1, hei1, heq1⟩ := hm1
            obtain ⟨ei2, hei2, heq2⟩ := hm2
            have hidx : ei1.2 ≠ ei2.2 := fun h => h_ne_col (by
              have hs1 : ((bits >>> (2 * ei1.2)) &&& 3) = c1.val := congrArg Prod.snd heq1
              have hs2 : ((bits >>> (2 * ei2.2)) &&& 3) = c2.val := congrArg Prod.snd heq2
              exact hs1.symm.trans (by rw [h]; exact hs2))
            have hpm1 := mem_zipIdx_fst p rings.length ei1.1 ei1.2 hei1
            have hpm2 := mem_zipIdx_fst p rings.length ei2.1 ei2.2 hei2
            obtain ⟨h11, h12, _⟩ := hp_lt ei1.1 hpm1
            obtain ⟨h21, h22, _⟩ := hp_lt ei2.1 hpm2
            have hf1 : gmToEdge gm ei1.1 = e1 := congrArg Prod.fst heq1
            have hf2 : gmToEdge gm ei2.1 = e2 := congrArg Prod.fst heq2
            have hto : gmToEdge gm ei1.1 = gmToEdge gm ei2.1 := hf1.trans (h_eq1.trans (h_eq2.symm.trans hf2.symm))
            rw [gmToEdge, dif_pos ⟨h11, h12⟩, gmToEdge, dif_pos ⟨h21, h22⟩, Sym2.eq_iff] at hto
            simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hto
            have hdj := flatMap_nodup_disj p rings.length ei1.2 ei2.2 ei1.1 ei2.1 hp_nd hei1 hei2 hidx
            rcases hto with ⟨ha, _⟩ | ⟨ha, _⟩
            · exact hdj.1 ha
            · exact hdj.2 ha
          · rw [List.mem_map] at hm1 hm2
            obtain ⟨ei1, hei1, heq1⟩ := hm1
            obtain ⟨v, hv, heq2⟩ := hm2
            rw [List.mem_filter] at hv
            have hpm1 := mem_zipIdx_fst p rings.length ei1.1 ei1.2 hei1
            obtain ⟨h11, h12, _⟩ := hp_lt ei1.1 hpm1
            have hv18 := (hr_lt v hv.1).1
            have hf1 : gmToEdge gm ei1.1 = e1 := congrArg Prod.fst heq1
            have hf2 : gmToEdge gm (v, gm.m v) = e2 := congrArg Prod.fst heq2
            have hto : gmToEdge gm ei1.1 = gmToEdge gm (v, gm.m v) := hf1.trans (h_eq1.trans (h_eq2.symm.trans hf2.symm))
            rw [gmToEdge, dif_pos ⟨h11, h12⟩, gmToEdge, dif_pos ⟨hv18, gm.m_lt hv18⟩, Sym2.eq_iff] at hto
            simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hto
            have hmem_p : ei1.1.1 ∈ p.flatMap (fun e => [e.1, e.2]) :=
              List.mem_flatMap.mpr ⟨ei1.1, hpm1, by simp⟩
            have hmem_r : ei1.1.1 ∈ r := by
              rcases hto with ⟨ha, _⟩ | ⟨ha, _⟩
              · rw [ha]; exact hv.1
              · rw [ha]; exact (hr_lt v hv.1).2
            exact h_disj_pr ei1.1.1 hmem_p ei1.1.1 hmem_r rfl
          · rw [List.mem_map] at hm1 hm2
            obtain ⟨v, hv, heq1⟩ := hm1
            obtain ⟨ei2, hei2, heq2⟩ := hm2
            rw [List.mem_filter] at hv
            have hpm2 := mem_zipIdx_fst p rings.length ei2.1 ei2.2 hei2
            obtain ⟨h21, h22, _⟩ := hp_lt ei2.1 hpm2
            have hv18 := (hr_lt v hv.1).1
            have hf1 : gmToEdge gm (v, gm.m v) = e1 := congrArg Prod.fst heq1
            have hf2 : gmToEdge gm ei2.1 = e2 := congrArg Prod.fst heq2
            have hto : gmToEdge gm (v, gm.m v) = gmToEdge gm ei2.1 := hf1.trans (h_eq1.trans (h_eq2.symm.trans hf2.symm))
            rw [gmToEdge, dif_pos ⟨hv18, gm.m_lt hv18⟩, gmToEdge, dif_pos ⟨h21, h22⟩, Sym2.eq_iff] at hto
            simp only [gm.φ.apply_eq_iff_eq, Fin.ext_iff] at hto
            have hmem_p : ei2.1.1 ∈ p.flatMap (fun e => [e.1, e.2]) :=
              List.mem_flatMap.mpr ⟨ei2.1, hpm2, by simp⟩
            have hmem_r : ei2.1.1 ∈ r := by
              rcases hto with ⟨ha, _⟩ | ⟨_, hb⟩
              · rw [← ha]; exact hv.1
              · rw [← hb]; exact (hr_lt v hv.1).2
            exact h_disj_pr ei2.1.1 hmem_p ei2.1.1 hmem_r rfl
          · rw [List.mem_map] at hm1 hm2
            obtain ⟨_, _, heq1⟩ := hm1
            obtain ⟨_, _, heq2⟩ := hm2
            exact h_ne_col ((congrArg Prod.snd heq1).symm.trans (congrArg Prod.snd heq2))

theorem checkSeal_sound {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    {d bits : Nat} {p : List (Nat × Nat)} {r : List Nat}
    (hp_lt : ∀ e ∈ p, e.1 < 18 ∧ e.2 < 18 ∧ gm.m e.1 = e.2)
    (hr_lt : ∀ v ∈ r, v < 18 ∧ gm.m v ∈ r)
    (h_nodup : (p.flatMap (fun e => [e.1, e.2]) ++ r).Nodup)
    (hseal : checkSeal d bits (rings ++ p) r = true) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
  classical
  obtain ⟨M, h_M_sub, h_card1, h_disj⟩ := checkSeal_matchings gm hp_lt hr_lt h_nodup hseal
  have hcard_M : ∀ c : Fin 3, (M c).card = 9 := by
    intro c
    have hsum_deg : ∑ v : V, ((M c).filter (v ∈ ·)).card = 18 := by
      rw [Finset.sum_congr rfl (fun v _ => h_card1 v c), Finset.sum_const, smul_eq_mul]
      have : (Finset.univ : Finset V).card = 18 := by simp [Fintype.card_congr gm.φ.symm]
      rw [this]
    have hdouble : ∑ v : V, ((M c).filter (v ∈ ·)).card = 2 * (M c).card := by
      have h1' : ∀ v : V, ((M c).filter (v ∈ ·)).card = ∑ e ∈ M c, if v ∈ e then 1 else 0 := by
        intro v; rw [Finset.card_filter]
      rw [Finset.sum_congr rfl (fun v _ => h1' v), Finset.sum_comm]
      have h2' : ∀ e ∈ M c, (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
        intro e he
        have heG := h_M_sub c he
        rw [SimpleGraph.mem_edgeFinset] at heG
        rcases e with ⟨a, b⟩
        have hne : a ≠ b := G.ne_of_adj heG
        have hf : (Finset.univ.filter (fun v : V => v ∈ s(a, b))) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [← Finset.card_filter, hf, Finset.card_pair hne]
      rw [Finset.sum_congr rfl h2', Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  refine ⟨M 0 ∪ M 2, M 1 ∪ M 2, Finset.union_subset (h_M_sub 0) (h_M_sub 2),
    Finset.union_subset (h_M_sub 1) (h_M_sub 2), ?_, ?_, ?_⟩
  · have hU01 : (M (0 : Fin 3) ∪ M (1 : Fin 3)).card = 18 := by
      rw [Finset.card_union_of_disjoint (h_disj 0 1 (by decide)), hcard_M 0, hcard_M 1]
    have h_all : ((M (0 : Fin 3) ∪ M (1 : Fin 3)) ∪ M (2 : Fin 3)).card = 27 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h_disj 0 2 (by decide), h_disj 1 2 (by decide)⟩),
        hU01, hcard_M 2]
    have heq_set : M (0 : Fin 3) ∪ M (1 : Fin 3) ∪ M (2 : Fin 3) = G.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset (Finset.union_subset (h_M_sub 0) (h_M_sub 1)) (h_M_sub 2)
      · rw [gm.edge_card, h_all]
    rw [← heq_set]
    ext e; simp only [Finset.mem_union]; tauto
  · intro v
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [h_card1 v 0, h_card1 v 2]; exact ⟨1, rfl⟩
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (h_disj 0 2 (by decide))
  · intro v
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [h_card1 v 1, h_card1 v 2]; exact ⟨1, rfl⟩
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (h_disj 1 2 (by decide))

-- Soundness of checkCut
def c13Vert (a k : Nat) : Fin 18 := ⟨5 + (a + k) % 13, by omega⟩

theorem c13Vert_step_adj (a k : Nat) :
    ringAdjBool (c13Vert a k).val (c13Vert a (k + 1)).val = true := by
  have hstep := c13_step_adj ⟨a % 13, Nat.mod_lt _ (by omega)⟩ ⟨k % 13, Nat.mod_lt _ (by omega)⟩
  have h1 : (a % 13 + k % 13) % 13 = (a + k) % 13 := by omega
  have h2 : (a % 13 + k % 13 + 1) % 13 = (a + (k + 1)) % 13 := by omega
  dsimp only at hstep
  rw [h1, h2] at hstep
  exact hstep

def c13Path {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) (a k : Nat) :
    (d : Nat) → G.Walk (gm.φ (c13Vert a k)) (gm.φ (c13Vert a (k + d)))
  | 0 => .nil
  | d + 1 =>
    have hadj : G.Adj (gm.φ (c13Vert a k)) (gm.φ (c13Vert a (k + 1))) :=
      gm.adj_of_lt (c13Vert a k).isLt (c13Vert a (k + 1)).isLt (Or.inl (c13Vert_step_adj a k))
    Walk.cons hadj ((c13Path gm a (k + 1) d).copy rfl
      (congrArg gm.φ (congrArg (c13Vert a) (by omega))))

theorem c13Path_length {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) (a k d : Nat) :
    (c13Path gm a k d).length = d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp [c13Path, ih]

theorem c13Path_support {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) (a k d : Nat) :
    ∀ x ∈ (c13Path gm a k d).support, ∃ j ≤ d, x = gm.φ (c13Vert a (k + j)) := by
  induction d generalizing k with
  | zero =>
    intro x hx
    simp only [c13Path, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, by omega, hx⟩
  | succ d ih =>
    intro x hx
    simp only [c13Path, Walk.support_cons, Walk.support_copy, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih (k + 1) x hx
      refine ⟨j + 1, by omega, ?_⟩
      congr 2; omega

theorem c13Path_nodup {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {a k d : Nat} (hd : d < 13) :
    (c13Path gm a k d).support.Nodup := by
  induction d generalizing k with
  | zero => simp [c13Path]
  | succ d ih =>
    simp only [c13Path, Walk.support_cons, Walk.support_copy, List.nodup_cons]
    refine ⟨?_, ih (k := k + 1) (by omega)⟩
    intro hmem
    obtain ⟨j, hj, heq⟩ := c13Path_support gm a (k + 1) d _ hmem
    have hval := congrArg Fin.val (gm.φ.injective heq)
    simp only [c13Vert] at hval
    omega

theorem c13Path_edges_F {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) (a k d : Nat) :
    ∀ e ∈ (c13Path gm a k d).edges, ∀ x y, e = s(x, y) → F.Adj x y := by
  induction d generalizing k with
  | zero => simp [c13Path]
  | succ d ih =>
    intro e he x y hxy
    simp only [c13Path, Walk.edges_cons, Walk.edges_copy, List.mem_cons] at he
    rcases he with rfl | he
    · rw [Sym2.eq_iff] at hxy
      have hF' : F.Adj (gm.φ (c13Vert a k)) (gm.φ (c13Vert a (k + 1))) :=
        (gm.h_F _ _).mpr (c13Vert_step_adj a k)
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hF'
      · exact hF'.symm
    · exact ih (k + 1) e he x y hxy

theorem cutEdges_eq_filter_length (a len : Nat) (l : List (Nat × Nat)) :
    cutEdges a len l = (l.filter (fun e => inInterval a len e.1 != inInterval a len e.2)).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨u, v⟩
    by_cases h : (inInterval a len u != inInterval a len v) = true
    · simp [cutEdges, h, ih]; omega
    · simp [cutEdges, h, ih]

theorem checkCut_sound {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    {a len u v : Nat} {p : List (Nat × Nat)}
    (hp_lt : ∀ e ∈ p, e.1 < 18 ∧ e.2 < 18 ∧ gm.m e.1 = e.2)
    (hp_cov : ∀ x < 18, ∃ e ∈ p, x = e.1 ∨ x = e.2)
    (hc : ∀ L : Set V,
      (∃ a0, ∃ w : G.Walk a0 a0, w.IsCycle ∧ w.toSubgraph.verts ⊆ L) →
      (∃ a1, ∃ w : G.Walk a1 a1, w.IsCycle ∧ w.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({e : Sym2 V | ∃ x y, e = s(x, y) ∧ x ∈ L ∧ y ∉ L ∧ G.Adj x y} : Set (Sym2 V)).ncard)
    (hcut : checkCut a len u v p = true) : False := by
  classical
  simp only [checkCut, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcut
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hlen2⟩, hlen11⟩, hIu⟩, hIv⟩, huv⟩, hhas⟩, hce⟩ := hcut
  have h_in_p : (u, v) ∈ p ∨ (v, u) ∈ p := by
    clear hp_lt hp_cov hce
    induction p with
    | nil => simp [hasEdge] at hhas
    | cons e rest ih =>
      rcases e with ⟨x, y⟩
      simp only [hasEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hhas
      rcases hhas with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrest
      · left; simp
      · right; simp
      · rcases ih hrest with h | h <;> [left; right] <;> simp [h]
  have huv_lt : u < 18 ∧ v < 18 ∧ gm.m u = v := by
    rcases h_in_p with h | h
    · exact hp_lt (u, v) h
    · obtain ⟨hv, hu, hmv⟩ := hp_lt (v, u) h
      exact ⟨hu, hv, (gm.m_symm hu hv).mpr hmv⟩
  let L : Set V := {x | ∃ i : Fin 18, gm.φ i = x ∧ inInterval a len i.val = true}
  -- P V G Lᶜ via explicit 5-cycle 0 -> 1 -> 2 -> 3 -> 4 -> 0
  have hPLc : ∃ a1, ∃ w : G.Walk a1 a1, w.IsCycle ∧ w.toSubgraph.verts ⊆ Lᶜ := by
    let v0 : Fin 18 := ⟨0, by omega⟩
    let v1 : Fin 18 := ⟨1, by omega⟩
    let v2 : Fin 18 := ⟨2, by omega⟩
    let v3 : Fin 18 := ⟨3, by omega⟩
    let v4 : Fin 18 := ⟨4, by omega⟩
    let w : G.Walk (gm.φ v0) (gm.φ v0) :=
      .cons (gm.adj_of_lt v0.isLt v1.isLt (Or.inl c5_adj_steps.1))
      (.cons (gm.adj_of_lt v1.isLt v2.isLt (Or.inl c5_adj_steps.2.1))
      (.cons (gm.adj_of_lt v2.isLt v3.isLt (Or.inl c5_adj_steps.2.2.1))
      (.cons (gm.adj_of_lt v3.isLt v4.isLt (Or.inl c5_adj_steps.2.2.2.1))
      (.cons (gm.adj_of_lt v4.isLt v0.isLt (Or.inl c5_adj_steps.2.2.2.2)) .nil))))
    have h_trail : w.IsTrail := by
      refine ⟨?_⟩
      change [s(gm.φ v0, gm.φ v1), s(gm.φ v1, gm.φ v2), s(gm.φ v2, gm.φ v3),
        s(gm.φ v3, gm.φ v4), s(gm.φ v4, gm.φ v0)].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff, gm.φ.apply_eq_iff_eq, Fin.ext_iff, not_or, not_and, not_false_eq_true,
        List.nodup_nil, and_true]
      dsimp only [v0, v1, v2, v3, v4]
      decide
    have h_tail : w.support.tail.Nodup := by
      change [gm.φ v1, gm.φ v2, gm.φ v3, gm.φ v4, gm.φ v0].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        gm.φ.apply_eq_iff_eq, Fin.ext_iff, not_or, not_false_eq_true, List.nodup_nil, and_true]
      dsimp only [v0, v1, v2, v3, v4]
      decide
    have h_cyc : w.IsCycle := ⟨⟨h_trail, fun h => by dsimp only [w] at h; cases h⟩, h_tail⟩
    refine ⟨gm.φ v0, w, h_cyc, fun x hx hL => ?_⟩
    rw [Walk.mem_verts_toSubgraph] at hx
    obtain ⟨i, hi_eq, hi_int⟩ := hL
    have hmem_5 : x ∈ [gm.φ v0, gm.φ v1, gm.φ v2, gm.φ v3, gm.φ v4] := by
      change x ∈ w.support at hx
      dsimp only [w] at hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [v0, v1, v2, v3, v4]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_5
    have hi_lt5 : i.val < 5 := by
      have hv_lt : ∀ v : Fin 18, v ∈ [v0, v1, v2, v3, v4] → v.val < 5 := by
        intro v hv
        simp only [v0, v1, v2, v3, v4, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hmem_5 with rfl | rfl | rfl | rfl | rfl <;>
        exact (congrArg Fin.val (gm.φ.injective hi_eq)) ▸ hv_lt _ (by simp)
    simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hi_int
    omega
  -- P V G L via c13Path + matching chord
  have hPL : ∃ a0, ∃ w : G.Walk a0 a0, w.IsCycle ∧ w.toSubgraph.verts ⊆ L := by
    have make_cyc : ∀ {x y : Nat} (hx18 : x < 18) (hy18 : y < 18),
        inInterval a len x = true → inInterval a len y = true → gm.m x = y →
        ((x - 5 + 13 - a) % 13) < ((y - 5 + 13 - a) % 13) →
        ∃ a0, ∃ w : G.Walk a0 a0, w.IsCycle ∧ w.toSubgraph.verts ⊆ L := by
      intro x y hx18 hy18 hIx hIy hmxy hlt
      let kx := (x - 5 + 13 - a) % 13
      let ky := (y - 5 + 13 - a) % 13
      have hx5 : 5 ≤ x := by simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hIx; omega
      have hy5 : 5 ≤ y := by simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hIy; omega
      have hkx_lt : kx < len := by simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hIx; exact hIx.2
      have hky_lt : ky < len := by simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hIy; exact hIy.2
      have hx_eq : c13Vert a kx = ⟨x, hx18⟩ := by
        apply Fin.ext; simp only [c13Vert, kx]; omega
      have hy_eq : c13Vert a (kx + (ky - kx)) = ⟨y, hy18⟩ := by
        apply Fin.ext; simp only [c13Vert, ky]; rw [show kx + (ky - kx) = ky by omega]; omega
      have h_not_adj : ringAdjBool x y = false := by
        by_contra htrue
        have hF : F.Adj (gm.φ ⟨x, hx18⟩) (gm.φ ⟨y, hy18⟩) := by
          rw [gm.h_F]; simpa using htrue
        have hmf : (⟨y, hy18⟩ : Fin 18) = gm.mf ⟨x, hx18⟩ := by
          apply Fin.ext; rw [← gm.hm_def x hx18]; exact hmxy.symm
        rw [hmf] at hF
        exact gm.h_sep ⟨x, hx18⟩ hF
      have h2_le : 2 ≤ ky - kx := by
        have h := c13_not_adj_non_step ⟨a, ha⟩ ⟨kx, by omega⟩ ⟨ky, by omega⟩ hlt
        have h' : ringAdjBool (5 + (a + kx) % 13) (5 + (a + ky) % 13) = false := by
          have e1 : 5 + (a + kx) % 13 = x := congrArg Fin.val hx_eq
          have e2 : 5 + (a + ky) % 13 = y := by
            have := congrArg Fin.val hy_eq
            have : kx + (ky - kx) = ky := by omega
            simp only [c13Vert] at hy_eq; omega
          rw [e1, e2]; exact h_not_adj
        exact h h'
      let path := c13Path gm a kx (ky - kx)
      have hyx_G : G.Adj (gm.φ (c13Vert a (kx + (ky - kx)))) (gm.φ (c13Vert a kx)) := by
        rw [hx_eq, hy_eq]
        exact gm.adj_of_lt hy18 hx18 (Or.inr ((gm.m_symm hx18 hy18).mp hmxy))
      let cyc : G.Walk (gm.φ (c13Vert a (kx + (ky - kx)))) (gm.φ (c13Vert a (kx + (ky - kx)))) :=
        .cons hyx_G path
      have h_path_nd : path.support.Nodup := c13Path_nodup gm (by omega)
      have h_not_edge : s(gm.φ (c13Vert a (kx + (ky - kx))), gm.φ (c13Vert a kx)) ∉ path.edges := by
        intro hin
        have hF := c13Path_edges_F gm a kx (ky - kx) _ hin _ _ rfl
        rw [hx_eq, hy_eq] at hF
        have hmf : (⟨x, hx18⟩ : Fin 18) = gm.mf ⟨y, hy18⟩ := by
          apply Fin.ext; rw [← gm.hm_def y hy18]; exact ((gm.m_symm hx18 hy18).mp hmxy).symm
        rw [hmf] at hF
        exact gm.h_sep ⟨y, hy18⟩ hF
      have h_cyc_trail : cyc.IsTrail := by
        refine ⟨?_⟩
        rw [Walk.edges_cons, List.nodup_cons]
        exact ⟨h_not_edge, (Walk.IsPath.mk' h_path_nd).isTrail.edges_nodup⟩
      have h_cyc : cyc.IsCycle := ⟨⟨h_cyc_trail, fun h => by dsimp only [cyc] at h; cases h⟩, by simpa [cyc] using h_path_nd⟩
      refine ⟨_, cyc, h_cyc, fun z hz => ?_⟩
      rw [Walk.mem_verts_toSubgraph] at hz
      simp only [cyc, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · refine ⟨c13Vert a (kx + (ky - kx)), rfl, ?_⟩
        rw [hy_eq]; exact hIy
      · obtain ⟨j, hj, rfl⟩ := c13Path_support gm a kx (ky - kx) z hz
        refine ⟨c13Vert a (kx + j), rfl, ?_⟩
        have hkxj_lt : kx + j < len := by omega
        have hmod1 : ((a + (kx + j)) % 13 + 13 - a) % 13 = kx + j := by
          by_cases hsum : a + (kx + j) < 13
          · rw [Nat.mod_eq_of_lt hsum]; omega
          · have : (a + (kx + j)) % 13 = a + (kx + j) - 13 := by omega
            rw [this]; omega
        have h_lt18 : 5 + (a + (kx + j)) % 13 < 18 := by omega
        simp [inInterval, c13Vert, hmod1, hkxj_lt, h_lt18]
    let ku := (u - 5 + 13 - a) % 13
    let kv := (v - 5 + 13 - a) % 13
    have hne_k : ku ≠ kv := by
      intro heq
      have hu5 : 5 ≤ u := by simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hIu; omega
      have hv5 : 5 ≤ v := by simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hIv; omega
      apply huv; omega
    rcases lt_or_gt_of_ne hne_k with hlt | hgt
    · exact make_cyc huv_lt.1 huv_lt.2.1 hIu hIv huv_lt.2.2 hlt
    · exact make_cyc huv_lt.2.1 huv_lt.1 hIv hIu ((gm.m_symm huv_lt.1 huv_lt.2.1).mp huv_lt.2.2) hgt
  -- C V G L ≤ 3
  have hC_le : ({e : Sym2 V | ∃ x y, e = s(x, y) ∧ x ∈ L ∧ y ∉ L ∧ G.Adj x y} : Set (Sym2 V)).ncard ≤ 3 := by
    let cross : Finset (Sym2 V) :=
      (((rings ++ p).filter (fun e => inInterval a len e.1 != inInterval a len e.2)).map (gmToEdge gm)).toFinset
    have hsub : ({e : Sym2 V | ∃ x y, e = s(x, y) ∧ x ∈ L ∧ y ∉ L ∧ G.Adj x y} : Set (Sym2 V)) ⊆ ↑cross := by
      intro e he
      rcases he with ⟨x, y, rfl, hxL, hyL, hxy⟩
      obtain ⟨i, rfl, hiI⟩ := hxL
      obtain ⟨j, rfl⟩ := gm.φ.surjective y
      have hjI : inInterval a len j.val = false := by
        by_contra htrue
        have htr : inInterval a len j.val = true := Bool.eq_true_of_not_eq_false htrue
        exact hyL ⟨j, rfl, htr⟩
      rw [gm.h_G] at hxy
      simp only [Finset.mem_coe, cross, List.mem_toFinset, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq]
      rcases hxy with hring | hmf
      · have hmem := (ringAdjBool_iff_mem i j).mp hring
        rcases hmem with h | h
        · refine ⟨(i.val, j.val), ⟨List.mem_append_left _ h, ?_⟩, ?_⟩
          · simp [hiI, hjI]
          · rw [gmToEdge, dif_pos ⟨i.isLt, j.isLt⟩]
        · refine ⟨(j.val, i.val), ⟨List.mem_append_left _ h, ?_⟩, ?_⟩
          · simp [hiI, hjI]
          · rw [gmToEdge, dif_pos ⟨j.isLt, i.isLt⟩, Sym2.eq_swap]
      · obtain ⟨ep, hep, hepx⟩ := hp_cov i.val i.isLt
        obtain ⟨h1, h2, hm12⟩ := hp_lt ep hep
        have hjv : gm.m i.val = j.val := by rw [gm.hm_def i.val i.isLt, hmf]
        rcases hepx with hepx | hepx
        · have hj_eq : ep.2 = j.val := (hepx ▸ hm12).symm.trans hjv
          refine ⟨ep, ⟨List.mem_append_right _ hep, ?_⟩, ?_⟩
          · rw [← hepx, hj_eq]; simp [hiI, hjI]
          · rw [gmToEdge, dif_pos ⟨h1, h2⟩]
            have hpair : ((⟨ep.1, h1⟩, ⟨ep.2, h2⟩) : Fin 18 × Fin 18) = (i, j) :=
              Prod.ext (Fin.ext hepx.symm) (Fin.ext hj_eq)
            exact congrArg (fun p2 : Fin 18 × Fin 18 => s(gm.φ p2.1, gm.φ p2.2)) hpair
        · have hi_eq : ep.1 = j.val := by
            have := (gm.m_symm h1 h2).mp hm12
            rw [← this, ← hepx, hjv]
          refine ⟨ep, ⟨List.mem_append_right _ hep, ?_⟩, ?_⟩
          · rw [hi_eq, ← hepx]; simp [hiI, hjI]
          · rw [gmToEdge, dif_pos ⟨h1, h2⟩, Sym2.eq_swap]
            have hpair : ((⟨ep.2, h2⟩, ⟨ep.1, h1⟩) : Fin 18 × Fin 18) = (i, j) :=
              Prod.ext (Fin.ext hepx.symm) (Fin.ext hi_eq)
            exact congrArg (fun p2 : Fin 18 × Fin 18 => s(gm.φ p2.1, gm.φ p2.2)) hpair
    have hcard_cross : cross.card ≤ 3 := by
      calc cross.card
        _ ≤ (((rings ++ p).filter (fun e => inInterval a len e.1 != inInterval a len e.2)).map (gmToEdge gm)).length :=
            List.toFinset_card_le _
        _ = ((rings ++ p).filter (fun e => inInterval a len e.1 != inInterval a len e.2)).length := by simp
        _ = cutEdges a len (rings ++ p) := (cutEdges_eq_filter_length a len (rings ++ p)).symm
        _ ≤ 3 := hce
    calc ({e : Sym2 V | ∃ x y, e = s(x, y) ∧ x ∈ L ∧ y ∉ L ∧ G.Adj x y} : Set (Sym2 V)).ncard
      _ ≤ (↑cross : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet cross)
      _ = cross.card := Set.ncard_coe_finset cross
      _ ≤ 3 := hcard_cross
  have := hc L hPL hPLc
  omega

-- Soundness of checkSnark
def vCount (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (if a == u || b == u then 1 else 0) + vCount u rest

def activeCount (w u : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, i =>
    (if w.testBit i && (a == u || b == u) then 1 else 0) + activeCount w u rest (i + 1)

theorem add_pow8_slice (acc a u : Nat) (h : (acc / 8 ^ a) % 8 < 7) :
    ((acc + 8 ^ a) / 8 ^ u) % 8 = (acc / 8 ^ u) % 8 + (if a == u then 1 else 0) := by
  rcases lt_trichotomy a u with hlt | rfl | hgt
  · have hne : (a == u) = false := beq_false_of_ne (by omega)
    simp only [hne]
    have hpow : 8 ^ u = 8 ^ a * (8 * 8 ^ (u - a - 1)) := by
      have : u = a + 1 + (u - a - 1) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one, mul_assoc]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hdiv_a : (acc + 8 ^ a) / 8 ^ a = acc / 8 ^ a + 1 :=
      Nat.add_div_right acc (pow_pos (by omega) a)
    rw [hdiv_a]
    have hdiv8 : (acc / 8 ^ a + 1) / 8 = (acc / 8 ^ a) / 8 := by omega
    rw [hdiv8]
    simp
  · simp only [beq_self_eq_true, ↓reduceIte]
    rw [Nat.add_div_right acc (pow_pos (by omega) a)]
    omega
  · have hne : (a == u) = false := beq_false_of_ne (by omega)
    simp only [hne]
    have hpow : 8 ^ a = 8 ^ u * (8 * 8 ^ (a - u - 1)) := by
      have : a = u + 1 + (a - u - 1) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one, mul_assoc]
    rw [hpow, Nat.add_mul_div_left _ _ (pow_pos (by omega) u),
      Nat.add_mul_mod_self_left _ 8 (8 ^ (a - u - 1))]
    simp

theorem slice_eq_div_mod (x k : Nat) : ((x >>> (3 * k)) &&& 7) = (x / 8 ^ k) % 8 := by
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (3 * k) = 8 ^ k from by rw [pow_mul]; rfl]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

theorem shiftLeft_eq_pow8 (k : Nat) : (1 <<< (3 * k)) = 8 ^ k := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

theorem rowDegs_slice (w : Nat) : ∀ (es : List (Nat × Nat)) (idx acc : Nat),
    (∀ e ∈ es, e.1 < 18 ∧ e.2 < 18 ∧ e.1 ≠ e.2) →
    (∀ u < 18, ((acc >>> (3 * u)) &&& 7) + vCount u es ≤ 7) →
    ∀ u < 18, ((rowDegs w es idx acc >>> (3 * u)) &&& 7) =
      ((acc >>> (3 * u)) &&& 7) + activeCount w u es idx
  | [], _, acc, _, _, u, _ => by simp [rowDegs, activeCount]
  | (a, b) :: rest, idx, acc, hes, hbound, u, hu => by
    have hab := hes (a, b) (by simp)
    have hrest : ∀ e ∈ rest, e.1 < 18 ∧ e.2 < 18 ∧ e.1 ≠ e.2 := fun e he => hes e (by simp [he])
    simp only [rowDegs, activeCount]
    by_cases hbit : w.testBit idx = true
    · simp only [hbit, ↓reduceIte, Bool.true_and]
      have hba : ((acc >>> (3 * a)) &&& 7) < 7 := by
        have := hbound a hab.1
        simp only [vCount, beq_self_eq_true, Bool.true_or, ↓reduceIte] at this; omega
      have hbb_pre : ((acc >>> (3 * b)) &&& 7) + 1 ≤ 7 := by
        have := hbound b hab.2.1
        simp only [vCount, beq_self_eq_true, Bool.or_true, ↓reduceIte] at this; omega
      have h_step1 : ∀ x < 18, (((acc + (1 <<< (3 * a))) >>> (3 * x)) &&& 7) =
          ((acc >>> (3 * x)) &&& 7) + (if a == x then 1 else 0) := by
        intro x _
        rw [slice_eq_div_mod, slice_eq_div_mod, shiftLeft_eq_pow8]
        apply add_pow8_slice
        rw [← slice_eq_div_mod]; exact hba
      have hbb : (((acc + (1 <<< (3 * a))) >>> (3 * b)) &&& 7) < 7 := by
        rw [h_step1 b hab.2.1]
        have hne : (a == b) = false := beq_false_of_ne hab.2.2
        rw [hne]; simp; omega
      have h_step2 : ∀ x < 18, ((((acc + (1 <<< (3 * a))) + (1 <<< (3 * b))) >>> (3 * x)) &&& 7) =
          (((acc + (1 <<< (3 * a))) >>> (3 * x)) &&& 7) + (if b == x then 1 else 0) := by
        intro x _
        simp only [slice_eq_div_mod, shiftLeft_eq_pow8]
        apply add_pow8_slice
        rw [← slice_eq_div_mod, ← shiftLeft_eq_pow8]; exact hbb
      have hbound' : ∀ x < 18,
          ((((acc + (1 <<< (3 * a))) + (1 <<< (3 * b))) >>> (3 * x)) &&& 7) + vCount x rest ≤ 7 := by
        intro x hx
        rw [h_step2 x hx, h_step1 x hx]
        have hx0 := hbound x hx
        simp only [vCount] at hx0
        by_cases hax : a = x <;> by_cases hbx : b = x
        · exact absurd (hax.trans hbx.symm) hab.2.2
        · subst hax
          have : (b == a) = false := beq_false_of_ne hab.2.2.symm
          simp [this] at hx0 ⊢; omega
        · subst hbx
          have : (a == b) = false := beq_false_of_ne hab.2.2
          simp [this] at hx0 ⊢; omega
        · have h1 : (a == x) = false := beq_false_of_ne hax
          have h2 : (b == x) = false := beq_false_of_ne hbx
          simp [h1, h2] at hx0 ⊢; omega
      have ih := rowDegs_slice w rest (idx + 1) ((acc + (1 <<< (3 * a))) + (1 <<< (3 * b)))
        hrest hbound' u hu
      rw [ih, h_step2 u hu, h_step1 u hu]
      by_cases hau : a = u <;> by_cases hbu : b = u
      · exact absurd (hau.trans hbu.symm) hab.2.2
      · subst hau; simp [beq_false_of_ne hab.2.2.symm]; omega
      · subst hbu; simp [beq_false_of_ne hab.2.2]; omega
      · simp [beq_false_of_ne hau, beq_false_of_ne hbu]
    · simp only [hbit, Bool.false_and]
      have hbound' : ∀ x < 18, ((acc >>> (3 * x)) &&& 7) + vCount x rest ≤ 7 := by
        intro x hx
        have := hbound x hx
        simp only [vCount] at this; omega
      simpa [hbit] using rowDegs_slice w rest (idx + 1) acc hrest hbound' u hu

theorem allEvenDegs_spec : ∀ (acc n u : Nat), u < n → allEvenDegs acc n = true →
    ((acc >>> (3 * u)) &&& 7) % 2 = 0
  | _, 0, u, hu, _ => by omega
  | acc, k + 1, u, hu, h => by
    simp only [allEvenDegs, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : u = k
    · subst heq; exact h.1
    · exact allEvenDegs_spec acc k u (by omega) h.2

theorem popCount_eq_filter_length (w : Nat) : ∀ (es : List (Nat × Nat)) (i : Nat),
    popCount w es i = ((es.zipIdx i).filter (fun ei => w.testBit ei.2)).length
  | [], _ => rfl
  | _ :: rest, i => by
    simp only [popCount, List.zipIdx, List.filter_cons]
    by_cases h : w.testBit i = true
    · simp [h, popCount_eq_filter_length w rest (i + 1)]; omega
    · simp [h, popCount_eq_filter_length w rest (i + 1)]

theorem checkSnark_sound {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    {w1 w2 w3 w4 : Nat} {p : List (Nat × Nat)}
    (hp_lt : ∀ e ∈ p, e.1 < 18 ∧ e.2 < 18 ∧ gm.m e.1 = e.2)
    (hp_nd : (p.flatMap (fun e => [e.1, e.2])).Nodup)
    (hsnark : checkSnark w1 w2 w3 w4 (rings ++ p) = true) :
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
      5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card := by
  classical
  let es := rings ++ p
  simp only [checkSnark, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsnark
  obtain ⟨⟨⟨⟨⟨⟨hlen, hcov⟩, hev1⟩, hev2⟩, hev3⟩, hev4⟩, hpop⟩ := hsnark
  have h_es_lt : ∀ e ∈ es, e.1 < 18 ∧ e.2 < 18 ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · have := List.all_eq_true.mp rings_mem_lt e he
      simp only [decide_eq_true_eq] at this
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · obtain ⟨h1', h2', hm'⟩ := hp_lt e he
      refine ⟨h1', h2', fun heq => ?_⟩
      exact gm.m_ne h1' (hm'.trans heq.symm)
  have h_es_adj : ∀ e ∈ es, gmToEdge gm e ∈ G.edgeFinset := by
    intro e he
    rcases List.mem_append.mp he with hring | hp
    · have := List.all_eq_true.mp rings_mem_lt e hring
      simp only [decide_eq_true_eq] at this
      exact gmToEdge_mem gm e ⟨this.1, this.2.1⟩ (Or.inl this.2.2.2)
    · obtain ⟨h1', h2', hm'⟩ := hp_lt e hp
      exact gmToEdge_mem gm e ⟨h1', h2'⟩ (Or.inr hm')
  have h_nodup_sym : (es.map (gmToEdge gm)).Nodup := es_sym2_nodup gm hp_lt hp_nd
  have h_es_G : (es.map (gmToEdge gm)).toFinset = G.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact h_es_adj e he
    · rw [List.toFinset_card_of_nodup h_nodup_sym, List.length_map, hlen, gm.edge_card]
  -- vCount u es ≤ 3 for every u < 18
  have hvCount_le : ∀ u < 18, vCount u es ≤ 3 := by
    intro u hu
    have vCount_append : ∀ l1 l2, vCount u (l1 ++ l2) = vCount u l1 + vCount u l2 := by
      intro l1 l2; induction l1 with | nil => simp [vCount] | cons _ _ ih => simp [vCount, ih]; omega
    have vCount_eq_countP : ∀ l, vCount u l = l.countP (fun e => e.1 == u || e.2 == u) := by
      intro l; induction l with | nil => rfl | cons e l ih =>
        rcases e with ⟨a, b⟩
        simp only [vCount, List.countP_cons, ih]
        by_cases h : (a == u || b == u) = true
        · simp [h]; omega
        · simp [h]
    rw [vCount_append, vCount_eq_countP, vCount_eq_countP, rings_vcount ⟨u, hu⟩]
    have hp_count : p.countP (fun e => e.1 == u || e.2 == u) ≤ 1 := by
      clear hlen hcov hev1 hev2 hev3 hev4 hpop h_es_lt h_es_adj h_nodup_sym h_es_G
      induction p with
      | nil => simp
      | cons e l ih =>
        rw [List.flatMap_cons] at hp_nd
        have hnd_app := List.nodup_append.mp hp_nd
        have ih' := ih (fun x hx => hp_lt x (by simp [hx])) hnd_app.2.1
        simp only [List.countP_cons]
        by_cases h : (e.1 == u || e.2 == u) = true
        · have h0 : l.countP (fun x => x.1 == u || x.2 == u) = 0 := by
            rw [List.countP_eq_zero]
            intro x hx
            have hx1 : x.1 ∈ l.flatMap (fun z => [z.1, z.2]) := List.mem_flatMap.mpr ⟨x, hx, by simp⟩
            have hx2 : x.2 ∈ l.flatMap (fun z => [z.1, z.2]) := List.mem_flatMap.mpr ⟨x, hx, by simp⟩
            simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
            rintro (hx1u | hx2u)
            · exact hnd_app.2.2 u (by rcases h with h | h <;> simp [h]) x.1 hx1 hx1u.symm
            · exact hnd_app.2.2 u (by rcases h with h | h <;> simp [h]) x.2 hx2 hx2u.symm
          simp [h, h0]
        · simp [h, ih']
    omega
  let row (w : Nat) : Finset (Sym2 V) :=
    (((es.zipIdx 0).filter (fun ei => w.testBit ei.2)).map (fun ei => gmToEdge gm ei.1)).toFinset
  have hrow_sub : ∀ w, row w ⊆ G.edgeFinset := by
    intro w x hx
    simp only [row, List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨ei, hei, rfl⟩ := hx
    exact h_es_adj ei.1 (mem_zipIdx_fst es 0 ei.1 ei.2 hei.1)
  have hrow_card : ∀ w, (row w).card ≤ popCount w es 0 := by
    intro w
    calc (row w).card
      _ ≤ (((es.zipIdx 0).filter (fun ei => w.testBit ei.2)).map (fun ei => gmToEdge gm ei.1)).length :=
          List.toFinset_card_le _
      _ = ((es.zipIdx 0).filter (fun ei => w.testBit ei.2)).length := by simp
      _ = popCount w es 0 := (popCount_eq_filter_length w es 0).symm
  have hrow_even : ∀ w, allEvenDegs (rowDegs w es 0 0) 18 = true →
      ∀ v, Even ((row w).filter (v ∈ ·)).card := by
    intro w hev v
    obtain ⟨u, rfl⟩ := gm.φ.surjective v
    have hslice := rowDegs_slice w es 0 0 h_es_lt (fun x hx => by
      have := hvCount_le x hx; simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_add]; omega) u.val u.isLt
    simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_add] at hslice
    have hev_u := allEvenDegs_spec (rowDegs w es 0 0) 18 u.val u.isLt hev
    rw [hslice] at hev_u
    -- Show ((row w).filter (gm.φ u ∈ ·)).card = activeCount w u.val es 0
    have h_card_eq : ((row w).filter (gm.φ u ∈ ·)).card = activeCount w u.val es 0 := by
      let f_list := ((es.zipIdx 0).filter (fun ei => w.testBit ei.2 && (ei.1.1 == u.val || ei.1.2 == u.val)))
      have h_eq_set : ((row w).filter (gm.φ u ∈ ·)) = (f_list.map (fun ei => gmToEdge gm ei.1)).toFinset := by
        ext e
        simp only [Finset.mem_filter, row, f_list, List.mem_toFinset, List.mem_map, List.mem_filter,
          Bool.and_eq_true]
        constructor
        · rintro ⟨⟨ei, ⟨hei, hbit⟩, rfl⟩, hmem⟩
          have hlt := h_es_lt ei.1 (mem_zipIdx_fst es 0 ei.1 ei.2 hei)
          rw [gmToEdge, dif_pos ⟨hlt.1, hlt.2.1⟩, Sym2.mem_iff] at hmem
          refine ⟨ei, ⟨hei, hbit, ?_⟩, rfl⟩
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hmem with hmem | hmem
          · left; exact (congrArg Fin.val (gm.φ.injective hmem)).symm
          · right; exact (congrArg Fin.val (gm.φ.injective hmem)).symm
        · rintro ⟨ei, ⟨hei, hbit, hu_mem⟩, rfl⟩
          have hlt := h_es_lt ei.1 (mem_zipIdx_fst es 0 ei.1 ei.2 hei)
          refine ⟨⟨ei, ⟨hei, hbit⟩, rfl⟩, ?_⟩
          rw [gmToEdge, dif_pos ⟨hlt.1, hlt.2.1⟩, Sym2.mem_iff]
          simp only [Bool.or_eq_true, beq_iff_eq] at hu_mem
          rcases hu_mem with h | h
          · left; exact congrArg gm.φ (Fin.ext h.symm)
          · right; exact congrArg gm.φ (Fin.ext h.symm)
      have h_es_zip_map : ∀ (l : List (Nat × Nat)) (n : Nat),
          (l.zipIdx n).map (fun ei => gmToEdge gm ei.1) = l.map (gmToEdge gm) := by
        intro l; induction l with | nil => intro _; rfl | cons a l ih => intro n; simp [List.zipIdx, ih]
      have h_active_len : ∀ (l : List (Nat × Nat)) (n : Nat),
          activeCount w u.val l n =
            ((l.zipIdx n).filter (fun ei => w.testBit ei.2 && (ei.1.1 == u.val || ei.1.2 == u.val))).length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a l ih =>
          intro n; rcases a with ⟨x, y⟩
          simp only [activeCount, List.zipIdx, List.filter_cons]
          by_cases h : (w.testBit n && (x == u.val || y == u.val)) = true
          · simp [h, ih (n + 1)]; omega
          · simp [h, ih (n + 1)]
      have h_f_nodup : (f_list.map (fun ei => gmToEdge gm ei.1)).Nodup := by
        apply List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist))
        rw [h_es_zip_map es 0]
        exact h_nodup_sym
      rw [h_eq_set, List.toFinset_card_of_nodup h_f_nodup, List.length_map, h_active_len es 0]
    rw [h_card_eq]
    exact Nat.even_iff.mpr hev_u
  refine ⟨[row w1, row w2, row w3, row w4], ?_, ?_, ?_⟩
  · intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact ⟨hrow_sub w1, hrow_even w1 hev1⟩
    · exact ⟨hrow_sub w2, hrow_even w2 hev2⟩
    · exact ⟨hrow_sub w3, hrow_even w3 hev3⟩
    · exact ⟨hrow_sub w4, hrow_even w4 hev4⟩
  · intro e he
    rw [← h_es_G, List.mem_toFinset, List.mem_map] at he
    obtain ⟨ep, hep, rfl⟩ := he
    -- Find index i of ep in es using List.zipIdx!
    have h_ex : ∃ i, (ep, i) ∈ es.zipIdx 0 ∧ i < 27 := by
      have helper : ∀ (l : List (Nat × Nat)) (n : Nat) (x : Nat × Nat),
          x ∈ l → ∃ i, (x, i) ∈ l.zipIdx n ∧ i < n + l.length := by
        intro l n x hx
        induction l generalizing n with
        | nil => simp at hx
        | cons a l ih =>
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨n, by simp [List.zipIdx], by simp⟩
          · obtain ⟨i, hi, hlt⟩ := ih (n + 1) hx
            exact ⟨i, by simp [List.zipIdx, hi], by simp at *; omega⟩
      obtain ⟨i, hi, hlt⟩ := helper es 0 ep hep
      rw [hlen] at hlt
      exact ⟨i, hi, by omega⟩
    obtain ⟨i, hi, hlt⟩ := h_ex
    have hmask : ((w1 ||| w2 ||| w3 ||| w4) &&& ((1 <<< 27) - 1)).testBit i = true := by
      rw [hcov]; exact mask27_testBit ⟨i, hlt⟩
    simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hmask
    rcases hmask.1 with ((h1 | h2) | h3) | h4
    · refine ⟨row w1, by simp, ?_⟩
      simp only [row, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨(ep, i), ⟨hi, h1⟩, rfl⟩
    · refine ⟨row w2, by simp, ?_⟩
      simp only [row, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨(ep, i), ⟨hi, h2⟩, rfl⟩
    · refine ⟨row w3, by simp, ?_⟩
      simp only [row, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨(ep, i), ⟨hi, h3⟩, rfl⟩
    · refine ⟨row w4, by simp, ?_⟩
      simp only [row, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨(ep, i), ⟨hi, h4⟩, rfl⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 := hrow_card w1
    have h2 := hrow_card w2
    have h3 := hrow_card w3
    have h4 := hrow_card w4
    change popCount w1 es 0 + popCount w2 es 0 + popCount w3 es 0 + popCount w4 es 0 ≤ 37 at hpop
    rw [gm.edge_card]
    omega

-- Soundness of checkNode
def InvState {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) (p : List (Nat × Nat)) (r : List Nat) : Prop :=
  (∀ e ∈ p, e.1 < 18 ∧ e.2 < 18 ∧ gm.m e.1 = e.2) ∧
  (∀ v ∈ r, v < 18 ∧ gm.m v ∈ r) ∧
  (p.flatMap (fun e => [e.1, e.2]) ++ r).Nodup ∧
  (∀ x < 18, x ∈ p.flatMap (fun e => [e.1, e.2]) ++ r)

theorem goCs_hit (recCheck : List (Nat × Nat) → List Nat → PNode → Bool)
    (p : List (Nat × Nat)) (v : Nat) (rest : List Nat) (minD : Nat) (w0 : Nat)
    (hw0_bad : badPair v w0 = false) (hw0_d : minD ≤ dist5 w0) :
    ∀ (ws : List Nat) (cs : List (Nat × PNode)),
      w0 ∈ ws →
      goCs recCheck p v rest minD ws cs = true →
      ∃ ch, recCheck (p ++ [(v, w0)]) (rest.erase w0) ch = true
  | [], _, hw, _ => by simp at hw
  | w :: ws, cs, hw, hgo => by
    simp only [goCs] at hgo
    by_cases hskip : (badPair v w || dist5 w < minD) = true
    · rw [if_pos hskip] at hgo
      have hne : w ≠ w0 := by
        intro heq; subst heq
        simp only [decide_eq_true_eq, hw0_bad, Bool.false_or] at hskip
        omega
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd rfl hne
      · exact goCs_hit recCheck p v rest minD w0 hw0_bad hw0_d ws cs hw' hgo
    · have hskip' : (badPair v w || dist5 w < minD) = false := Bool.eq_false_of_not_eq_true hskip
      rw [if_neg hskip] at hgo
      cases cs with
      | nil => simp at hgo
      | cons hd cs' =>
        rcases hd with ⟨w', ch⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hgo
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨ch, hgo.1.1 ▸ hgo.1.2⟩
        · exact goCs_hit recCheck p v rest minD w0 hw0_bad hw0_d ws cs' hw' hgo.2

theorem InvState_step {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] (gm : GraphModel V G F) {p : List (Nat × Nat)} {v : Nat} {rest : List Nat}
    (hinv : InvState gm p (v :: rest)) :
    let w := gm.m v
    w ∈ rest ∧ InvState gm (p ++ [(v, w)]) (rest.erase w) := by
  intro w
  obtain ⟨hp_lt, hr_lt, hnd, hcov⟩ := hinv
  have hv18 : v < 18 := (hr_lt v (by simp)).1
  have hw_vr : w ∈ v :: rest := (hr_lt v (by simp)).2
  have hw_ne : w ≠ v := gm.m_ne hv18
  have hw_rest : w ∈ rest := by
    rcases List.mem_cons.mp hw_vr with h | h
    · exact absurd h hw_ne
    · exact h
  refine ⟨hw_rest, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · exact hp_lt e he
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨hv18, gm.m_lt hv18, rfl⟩
  · intro x hx
    have hx_rest : x ∈ rest := List.mem_of_mem_erase hx
    have hx_vr : x ∈ v :: rest := List.mem_cons_of_mem v hx_rest
    have hx18 := (hr_lt x hx_vr).1
    have hmx_vr := (hr_lt x hx_vr).2
    refine ⟨hx18, ?_⟩
    have hr_nd : (v :: rest).Nodup := (List.nodup_append.mp hnd).2.1
    have h_vr_nd := List.nodup_cons.mp hr_nd
    have hx_ne_v : x ≠ v := fun h => h_vr_nd.1 (h ▸ hx_rest)
    have hx_ne_w : x ≠ w := fun h => by
      have hnd_e : w ∉ rest.erase w := List.Nodup.not_mem_erase h_vr_nd.2
      exact hnd_e (h ▸ hx)
    have hmx_ne_v : gm.m x ≠ v := by
      intro h
      apply hx_ne_w
      have := congrArg gm.m h
      rw [gm.m_inv hx18] at this
      exact this
    have hmx_ne_w : gm.m x ≠ w := by
      intro h
      apply hx_ne_v
      have := congrArg gm.m h
      rw [gm.m_inv hx18, gm.m_inv hv18] at this
      exact this
    have hmx_rest : gm.m x ∈ rest := by
      rcases List.mem_cons.mp hmx_vr with h | h
      · exact absurd h hmx_ne_v
      · exact h
    exact (List.mem_erase_of_ne hmx_ne_w).mpr hmx_rest
  · have hperm : ((p ++ [(v, w)]).flatMap (fun e => [e.1, e.2]) ++ rest.erase w).Perm
        (p.flatMap (fun e => [e.1, e.2]) ++ (v :: rest)) := by
      rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      apply List.Perm.append_left
      have hp_rest : rest.Perm (w :: rest.erase w) := List.perm_cons_erase hw_rest
      have h1 : ([v, w] ++ rest.erase w).Perm (v :: w :: rest.erase w) := List.Perm.refl _
      exact h1.trans (List.Perm.cons v hp_rest.symm)
    exact hperm.nodup_iff.mpr hnd
  · intro x hx
    have hperm : ((p ++ [(v, w)]).flatMap (fun e => [e.1, e.2]) ++ rest.erase w).Perm
        (p.flatMap (fun e => [e.1, e.2]) ++ (v :: rest)) := by
      rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      apply List.Perm.append_left
      have hp_rest : rest.Perm (w :: rest.erase w) := List.perm_cons_erase hw_rest
      have h1 : ([v, w] ++ rest.erase w).Perm (v :: w :: rest.erase w) := List.Perm.refl _
      exact h1.trans (List.Perm.cons v hp_rest.symm)
    exact hperm.mem_iff.mpr (hcov x hx)

theorem checkNode_sound {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    (hc : ∀ L : Set V,
      (∃ a0, ∃ w : G.Walk a0 a0, w.IsCycle ∧ w.toSubgraph.verts ⊆ L) →
      (∃ a1, ∃ w : G.Walk a1 a1, w.IsCycle ∧ w.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({e : Sym2 V | ∃ x y, e = s(x, y) ∧ x ∈ L ∧ y ∉ L ∧ G.Adj x y} : Set (Sym2 V)).ncard)
    (hNp : ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) :
    ∀ (fuel minD : Nat) (p : List (Nat × Nat)) (r : List Nat) (node : PNode),
      InvState gm p r →
      (∀ v ∈ r, minD ≤ dist5 (gm.m v)) →
      checkNode minD fuel p r node = true →
      ∃ rows : List (Finset (Sym2 V)),
        (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
        (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
        5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card
  | 0, _, _, _, _, _, _, h => by simp [checkNode] at h
  | fuel + 1, minD, p, r, node, hinv, hminD, hchk => by
    cases node with
    | s d bits =>
      simp only [checkNode] at hchk
      exact absurd (checkSeal_sound gm hinv.1 hinv.2.1 hinv.2.2.1 hchk) hNp
    | c a len u v =>
      simp only [checkNode, Bool.and_eq_true, List.isEmpty_iff] at hchk
      rcases hchk with ⟨rfl, hcut⟩
      have hcov_p : ∀ x < 18, ∃ e ∈ p, x = e.1 ∨ x = e.2 := by
        intro x hx
        have hmem := hinv.2.2.2 x hx
        simp only [List.append_nil, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact hmem
      exact absurd (checkCut_sound gm hinv.1 hcov_p hc hcut) False.elim
    | k w1 w2 w3 w4 =>
      simp only [checkNode, Bool.and_eq_true, List.isEmpty_iff] at hchk
      rcases hchk with ⟨rfl, hsn⟩
      have hp_nd : (p.flatMap (fun e => [e.1, e.2])).Nodup := by simpa using hinv.2.2.1
      exact checkSnark_sound gm hinv.1 hp_nd hsn
    | b cs =>
      cases r with
      | nil => simp [checkNode] at hchk
      | cons v rest =>
        simp only [checkNode] at hchk
        have hv18 : v < 18 := (hinv.2.1 v (by simp)).1
        obtain ⟨hw_rest, hinv'⟩ := InvState_step gm hinv
        have hbad : badPair v (gm.m v) = false := by
          have := gm.h_bad ⟨v, hv18⟩
          rwa [← gm.hm_def v hv18] at this
        have hmin_v : minD ≤ dist5 (gm.m v) := hminD v (by simp)
        obtain ⟨ch, hch⟩ := goCs_hit (checkNode 0 fuel) p v rest minD (gm.m v) hbad hmin_v rest cs hw_rest hchk
        exact checkNode_sound gm hc hNp fuel 0 (p ++ [(v, gm.m v)]) (rest.erase (gm.m v)) ch
          hinv' (fun _ _ => Nat.zero_le _) hch

-- Normalize (V, G, F, mate, rs) into a GraphModel with m 0 = 5, 6 <= m 1 <= 11, dist5 (m 1) <= dist5 (m 4)
theorem badPair_c5 : ∀ a b : Fin 5, badPair a.val b.val = true := by decide +kernel
theorem dist5_refl_eq : ∀ x : Fin 18, 6 ≤ x.val → dist5 (23 - x.val) = dist5 x.val := by decide +kernel

private noncomputable def mkGraphModel {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (mate : V → V)
    (p q : Σ a : V, F.Walk a a)
    (hd_pq : Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts)
    (h_univ : p.2.toSubgraph.verts ∪ q.2.toSubgraph.verts = Set.univ)
    (hF : ∀ v, (F.neighborSet v).ncard = 2)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (hsep : ∀ v, ¬ F.Adj v (mate v)) (hG : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (htri : G.CliqueFree 3) (hcub : ∀ v, G.degree v = 3)
    (g5 : Fin 5 ↪ V) (g13 : Fin 13 ↪ V)
    (hg5_r : Set.range g5 = p.2.toSubgraph.verts)
    (hg13_r : Set.range g13 = q.2.toSubgraph.verts)
    (hg5_a : ∀ i j : Fin 5, p.2.toSubgraph.Adj (g5 i) (g5 j) ↔ j = polygonSucc i ∨ i = polygonSucc j)
    (hg13_a : ∀ i j : Fin 13, q.2.toSubgraph.Adj (g13 i) (g13 j) ↔ j = polygonSucc i ∨ i = polygonSucc j) :
    GraphModel V G F :=
  let toV : Fin 18 → V := fun i =>
    if h : i.val < 5 then g5 ⟨i.val, h⟩ else g13 ⟨i.val - 5, by omega⟩
  have hbij : Function.Bijective toV := by
    constructor
    · intro i j hij
      by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
      · simp only [toV, dif_pos hi, dif_pos hj] at hij
        have := congrArg (Fin.val : Fin 5 → Nat) (g5.injective hij)
        exact Fin.ext this
      · exfalso
        simp only [toV, dif_pos hi, dif_neg hj] at hij
        have h1 : g5 ⟨i.val, hi⟩ ∈ p.2.toSubgraph.verts := by
          rw [← hg5_r]; exact ⟨⟨i.val, hi⟩, rfl⟩
        have h2 : g5 ⟨i.val, hi⟩ ∈ q.2.toSubgraph.verts := by
          rw [← hg13_r, hij]; exact ⟨⟨j.val - 5, by omega⟩, rfl⟩
        exact Set.disjoint_left.mp hd_pq h1 h2
      · exfalso
        simp only [toV, dif_neg hi, dif_pos hj] at hij
        have h1 : g5 ⟨j.val, hj⟩ ∈ p.2.toSubgraph.verts := by
          rw [← hg5_r]; exact ⟨⟨j.val, hj⟩, rfl⟩
        have h2 : g5 ⟨j.val, hj⟩ ∈ q.2.toSubgraph.verts := by
          rw [← hg13_r, ← hij]; exact ⟨⟨i.val - 5, by omega⟩, rfl⟩
        exact Set.disjoint_left.mp hd_pq h1 h2
      · simp only [toV, dif_neg hi, dif_neg hj] at hij
        have h18 := congrArg (Fin.val : Fin 13 → Nat) (g13.injective hij)
        dsimp only at h18
        exact Fin.ext (by omega)
    · intro v
      have hv : v ∈ p.2.toSubgraph.verts ∪ q.2.toSubgraph.verts := by rw [h_univ]; trivial
      rcases hv with hv | hv
      · rw [← hg5_r] at hv
        obtain ⟨i, rfl⟩ := hv
        exact ⟨⟨i.val, by omega⟩, by simp [toV, i.isLt]⟩
      · rw [← hg13_r] at hv
        obtain ⟨i, rfl⟩ := hv
        exact ⟨⟨i.val + 5, by omega⟩, by simp [toV, show ¬ (i.val + 5 < 5) by omega]⟩
  let φ := Equiv.ofBijective toV hbij
  let mf : Fin 18 → Fin 18 := fun i => φ.symm (mate (φ i))
  have hF_back : ∀ i j : Fin 18, ringAdjBool i.val j.val = true → F.Adj (φ i) (φ j) := by
    intro i j hring
    rw [ringAdjBool_c5_c13] at hring
    rcases hring with ⟨hi, hj, h5⟩ | ⟨hi, hj, h13⟩
    · have hadj : p.2.toSubgraph.Adj (g5 ⟨i.val, hi⟩) (g5 ⟨j.val, hj⟩) := by
        rw [hg5_a]
        rcases h5 with h | h <;> [left; right] <;> exact Fin.ext h
      have hi' : φ i = g5 ⟨i.val, hi⟩ := by simp [φ, toV, dif_pos hi]
      have hj' : φ j = g5 ⟨j.val, hj⟩ := by simp [φ, toV, dif_pos hj]
      rw [hi', hj']
      exact p.2.toSubgraph.adj_sub hadj
    · have hnoti : ¬ i.val < 5 := by omega
      have hnotj : ¬ j.val < 5 := by omega
      have hadj : q.2.toSubgraph.Adj (g13 ⟨i.val - 5, by omega⟩) (g13 ⟨j.val - 5, by omega⟩) := by
        rw [hg13_a]
        rcases h13 with h | h <;> [left; right] <;> exact Fin.ext h
      have hi' : φ i = g13 ⟨i.val - 5, by omega⟩ := by simp [φ, toV, dif_neg hnoti]
      have hj' : φ j = g13 ⟨j.val - 5, by omega⟩ := by simp [φ, toV, dif_neg hnotj]
      rw [hi', hj']
      exact q.2.toSubgraph.adj_sub hadj
  have hF_iff : ∀ i j : Fin 18, F.Adj (φ i) (φ j) ↔ ringAdjBool i.val j.val = true := by
    intro i j
    constructor
    · intro hFij
      let emb : Fin 18 ↪ V := ⟨φ, φ.injective⟩
      let S_i : Finset V := (((List.finRange 18).filter (fun k => ringAdjBool i.val k.val)).map emb).toFinset
      have hS_sub : (S_i : Set V) ⊆ F.neighborSet (φ i) := by
        intro x hx
        simp only [Finset.mem_coe, S_i, List.mem_toFinset, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, emb, Function.Embedding.coeFn_mk] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        exact hF_back i k hk
      have hS_card : S_i.card = 2 := by
        have hnd_f : ((List.finRange 18).filter (fun k => ringAdjBool i.val k.val)).Nodup :=
          (List.nodup_finRange 18).filter _
        have hnd_m : (((List.finRange 18).filter (fun k => ringAdjBool i.val k.val)).map emb).Nodup :=
          hnd_f.map emb.injective
        rw [List.toFinset_card_of_nodup hnd_m, List.length_map, ringAdjBool_deg2 i]
      have h_eq : (S_i : Set V) = F.neighborSet (φ i) :=
        Set.eq_of_subset_of_ncard_le hS_sub (by rw [Set.ncard_coe_finset, hS_card, hF (φ i)]) (Set.toFinite _)
      have hj_mem : φ j ∈ (S_i : Set V) := by
        rw [h_eq]; exact hFij
      simp only [Finset.mem_coe, S_i, List.mem_toFinset, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, emb, Function.Embedding.coeFn_mk] at hj_mem
      obtain ⟨k, hk, hkj⟩ := hj_mem
      rw [← φ.injective hkj]; exact hk
    · exact hF_back i j
  have hm_inv : Function.Involutive mf := fun i => by
    dsimp only [mf]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
  have hm_ne : ∀ i, mf i ≠ i := fun i h => hn (φ i) (by
    have := congrArg φ h; dsimp only [mf] at this; rw [Equiv.apply_symm_apply] at this; exact this)
  have h_sep : ∀ i, ¬ F.Adj (φ i) (φ (mf i)) := fun i h => hsep (φ i) (by
    dsimp only [mf] at h; rw [Equiv.apply_symm_apply] at h; exact h)
  have h_G : ∀ i j : Fin 18, G.Adj (φ i) (φ j) ↔ ringAdjBool i.val j.val = true ∨ mf i = j := by
    intro i j
    rw [hG, hF_iff]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · right; simp [mf, h]
    · exact Or.inl h
    · right; have := congrArg φ h; dsimp only [mf] at this; rw [Equiv.apply_symm_apply] at this; exact this
  have h_bad : ∀ i : Fin 18, badPair i.val (mf i).val = false := by
    intro i
    by_contra htrue
    have hb := Bool.eq_true_of_not_eq_false htrue
    rw [badPair_spec] at hb
    rcases hb with heq | hadj | ⟨w, hw1, hw2⟩
    · exact hm_ne i heq.symm
    · exact h_sep i ((hF_iff i (mf i)).mpr hadj)
    · have h1 : G.Adj (φ i) (φ (mf i)) := (h_G i (mf i)).mpr (Or.inr rfl)
      have h2 : G.Adj (φ i) (φ w) := (h_G i w).mpr (Or.inl hw1)
      have h3 : G.Adj (φ (mf i)) (φ w) := (h_G (mf i) w).mpr (Or.inl hw2)
      let s : Finset V := {φ i, φ (mf i), φ w}
      have hcard : s.card = 3 := by
        have h12 : φ i ≠ φ (mf i) := fun h => hm_ne i (φ.injective h).symm
        have h13 : φ i ≠ φ w := fun h => G.ne_of_adj h2 h
        have h23 : φ (mf i) ≠ φ w := fun h => G.ne_of_adj h3 h
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hcl : G.IsClique (s : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, s] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact h1
        · exact h2
        · exact h1.symm
        · exact absurd rfl hxy
        · exact h3
        · exact h2.symm
        · exact h3.symm
        · exact absurd rfl hxy
      exact htri s ⟨hcl, hcard⟩
  { φ := φ, mf := mf, hm_inv := hm_inv, hm_ne := hm_ne, h_F := hF_iff,
    h_sep := h_sep, h_G := h_G, h_deg := hcub, h_bad := h_bad,
    m := fun i => if hi : i < 18 then (mf ⟨i, hi⟩).val else i,
    hm_def := fun i hi => dif_pos hi }

private theorem mkGraphModel_φ_lt5 {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] {mate : V → V} {p q : Σ a : V, F.Walk a a}
    {hd_pq h_univ hF hm hn hsep hG htri hcub g5 g13 hg5_r hg13_r hg5_a hg13_a}
    (i : Fin 18) (hi : i.val < 5) :
    (mkGraphModel G F mate p q hd_pq h_univ hF hm hn hsep hG htri hcub g5 g13 hg5_r hg13_r hg5_a hg13_a).φ i =
      g5 ⟨i.val, hi⟩ := by
  dsimp only [mkGraphModel]
  exact dif_pos hi

private theorem mkGraphModel_φ_ge5 {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] {mate : V → V} {p q : Σ a : V, F.Walk a a}
    {hd_pq h_univ hF hm hn hsep hG htri hcub g5 g13 hg5_r hg13_r hg5_a hg13_a}
    (i : Fin 18) (hi : ¬ i.val < 5) :
    (mkGraphModel G F mate p q hd_pq h_univ hF hm hn hsep hG htri hcub g5 g13 hg5_r hg13_r hg5_a hg13_a).φ i =
      g13 ⟨i.val - 5, by omega⟩ := by
  dsimp only [mkGraphModel]
  exact dif_neg hi

private theorem mkGraphModel_mate {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] {mate : V → V} {p q : Σ a : V, F.Walk a a}
    {hd_pq h_univ hF hm hn hsep hG htri hcub g5 g13 hg5_r hg13_r hg5_a hg13_a}
    {i : Fin 18} :
    let gm := mkGraphModel G F mate p q hd_pq h_univ hF hm hn hsep hG htri hcub g5 g13 hg5_r hg13_r hg5_a hg13_a
    gm.φ (gm.mf i) = mate (gm.φ i) := by
  dsimp only [mkGraphModel]
  exact Equiv.apply_symm_apply _ _

theorem normalize_5_13 {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → V) (rs : List (Σ a : V, F.Walk a a))
    (hCycle : ∀ p ∈ rs, p.2.IsCycle)
    (hd : rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts))
    (hu : ∀ v, ∃ p ∈ rs, v ∈ p.2.toSubgraph.verts)
    (hF : ∀ v, (F.neighborSet v).ncard = 2)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (hsep : ∀ v, ¬ F.Adj v (mate v)) (hG : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (htri : G.CliqueFree 3) (hcub : ∀ v, G.degree v = 3)
    (hLen : rs.map (fun p => p.2.length) = [5, 13]) :
    ∃ gm : GraphModel V G F,
      gm.m 0 = 5 ∧ 6 ≤ gm.m 1 ∧ gm.m 1 ≤ 11 ∧ dist5 (gm.m 1) ≤ dist5 (gm.m 4) := by
  classical
  obtain ⟨p, t, rfl, hp_len, hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨q, t', rfl, hq_len, hLen⟩ := List.map_eq_cons_iff.mp hLen
  have ht' : t' = [] := List.map_eq_nil_iff.mp hLen
  subst ht'
  have hp_cyc := hCycle p (by simp)
  have hq_cyc := hCycle q (by simp)
  have hd_pq : Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts :=
    (List.pairwise_cons.mp hd).1 q (by simp)
  have h_univ : p.2.toSubgraph.verts ∪ q.2.toSubgraph.verts = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨x, hx, hvx⟩ := hu v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> [left; right] <;> exact hvx
  obtain ⟨f5, hf5_range, hf5_adj⟩ := orderedCycle p.2 hp_cyc hp_len
  obtain ⟨f13, hf13_range, hf13_adj⟩ := orderedCycle q.2 hq_cyc hq_len
  -- Step 1: Rotate f13 so mate (f5 0) = f13_1 0
  let gm0 := mkGraphModel G F mate p q hd_pq h_univ hF hm hn hsep hG htri hcub f5 f13 hf5_range hf13_range hf5_adj hf13_adj
  have hbad0 := gm0.h_bad ⟨0, by omega⟩
  have hm0_ge5 : 5 ≤ (gm0.mf ⟨0, by omega⟩).val := by
    by_contra hlt
    exact Bool.false_ne_true (hbad0.symm.trans (badPair_c5 ⟨0, by omega⟩ ⟨(gm0.mf ⟨0, by omega⟩).val, by omega⟩))
  let k0 : Fin 13 := ⟨(gm0.mf ⟨0, by omega⟩).val - 5, by omega⟩
  let f13_1 : Fin 13 ↪ V := (rotFin k0).toEmbedding.trans f13
  have hf13_1_range : Set.range f13_1 = q.2.toSubgraph.verts := by
    rw [← hf13_range]; ext v; constructor
    · rintro ⟨i, rfl⟩; exact ⟨rotFin k0 i, rfl⟩
    · rintro ⟨i, rfl⟩; obtain ⟨j, rfl⟩ := (rotFin k0).surjective i; exact ⟨j, rfl⟩
  have hf13_1_adj : ∀ i j : Fin 13, q.2.toSubgraph.Adj (f13_1 i) (f13_1 j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := fun i j => by
    change q.2.toSubgraph.Adj (f13 (rotFin k0 i)) (f13 (rotFin k0 j)) ↔ _
    rw [hf13_adj, rotFin13_adj k0 i j]
  let gm1 := mkGraphModel G F mate p q hd_pq h_univ hF hm hn hsep hG htri hcub f5 f13_1 hf5_range hf13_1_range hf5_adj hf13_1_adj
  have hm1_0 : gm1.m 0 = 5 := by
    have h0_eq : gm1.φ ⟨0, by omega⟩ = gm0.φ ⟨0, by omega⟩ := by
      dsimp only [gm1, gm0]
      rw [mkGraphModel_φ_lt5 ⟨0, by omega⟩ (by simp), mkGraphModel_φ_lt5 ⟨0, by omega⟩ (by simp)]
    have h5_eq : gm1.φ ⟨5, by omega⟩ = gm0.φ (gm0.mf ⟨0, by omega⟩) := by
      dsimp only [gm1, gm0]
      rw [mkGraphModel_φ_ge5 ⟨5, by omega⟩ (by simp), mkGraphModel_φ_ge5 (gm0.mf ⟨0, by omega⟩) (Nat.not_lt.mpr hm0_ge5)]
      have hlt13 : (gm0.mf ⟨0, by omega⟩).val - 5 < 13 := by
        have := (gm0.mf ⟨0, by omega⟩).isLt; omega
      simp only [f13_1, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, rotFin, Equiv.coe_fn_mk]
      congr 1; apply Fin.ext; dsimp only [k0]
      rw [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt hlt13]
    have hmf_eq : gm1.mf ⟨0, by omega⟩ = ⟨5, by omega⟩ := by
      apply gm1.φ.injective
      dsimp only [gm1] at h0_eq h5_eq ⊢
      rw [mkGraphModel_mate, h0_eq, h5_eq]
      dsimp only [gm0]
      rw [mkGraphModel_mate]
    rw [gm1.hm_def 0 (by omega), hmf_eq]
  have bounds_of_m0 : ∀ (gm : GraphModel V G F), gm.m 0 = 5 →
      (6 ≤ gm.m 1 ∧ gm.m 1 ≤ 17) ∧ (6 ≤ gm.m 4 ∧ gm.m 4 ≤ 17) := by
    intro gm hm0
    have hb1 := gm.h_bad ⟨1, by omega⟩
    have hb4 := gm.h_bad ⟨4, by omega⟩
    rw [← gm.hm_def 1 (by omega)] at hb1
    rw [← gm.hm_def 4 (by omega)] at hb4
    have hm1_ge5 : 5 ≤ gm.m 1 := by
      by_contra hlt
      exact Bool.false_ne_true (hb1.symm.trans (badPair_c5 ⟨1, by omega⟩ ⟨gm.m 1, by omega⟩))
    have hm4_ge5 : 5 ≤ gm.m 4 := by
      by_contra hlt
      exact Bool.false_ne_true (hb4.symm.trans (badPair_c5 ⟨4, by omega⟩ ⟨gm.m 4, by omega⟩))
    have hm5 : gm.m 5 = 0 := (gm.m_symm (by omega) (by omega)).mp hm0
    have hne1 : gm.m 1 ≠ 5 := fun h => by
      have := congrArg gm.m h; rw [gm.m_inv (by omega), hm5] at this; omega
    have hne4 : gm.m 4 ≠ 5 := fun h => by
      have := congrArg gm.m h; rw [gm.m_inv (by omega), hm5] at this; omega
    have hl1 := gm.m_lt (by omega : 1 < 18)
    have hl4 := gm.m_lt (by omega : 4 < 18)
    omega
  -- Step 2: Reflect C5 if dist5 (gm1.m 4) < dist5 (gm1.m 1)
  have ⟨g5, hg5_r, hg5_a, hg5_0, hg5_14⟩ : ∃ g5 : Fin 5 ↪ V,
      Set.range g5 = p.2.toSubgraph.verts ∧
      (∀ i j : Fin 5, p.2.toSubgraph.Adj (g5 i) (g5 j) ↔ j = polygonSucc i ∨ i = polygonSucc j) ∧
      g5 (0 : Fin 5) = f5 (0 : Fin 5) ∧
      ((g5 (1 : Fin 5) = f5 (1 : Fin 5) ∧ g5 (4 : Fin 5) = f5 (4 : Fin 5) ∧
          dist5 (gm1.m 1) ≤ dist5 (gm1.m 4)) ∨
       (g5 (1 : Fin 5) = f5 (4 : Fin 5) ∧ g5 (4 : Fin 5) = f5 (1 : Fin 5) ∧
          dist5 (gm1.m 4) < dist5 (gm1.m 1))) := by
    by_cases h : dist5 (gm1.m 4) < dist5 (gm1.m 1)
    · refine ⟨reflFin.toEmbedding.trans f5, ?_, ?_, ?_, Or.inr ⟨?_, ?_, h⟩⟩
      · rw [← hf5_range]; ext v; constructor
        · rintro ⟨i, rfl⟩; exact ⟨reflFin i, rfl⟩
        · rintro ⟨i, rfl⟩; obtain ⟨j, rfl⟩ := reflFin.surjective i; exact ⟨j, rfl⟩
      · intro i j; change p.2.toSubgraph.Adj (f5 (reflFin i)) (f5 (reflFin j)) ↔ _
        rw [hf5_adj, reflFin5_adj]
      · simp [reflFin]
      · simp [reflFin]
      · simp [reflFin]
    · exact ⟨f5, hf5_range, hf5_adj, rfl, Or.inl ⟨rfl, rfl, Nat.not_lt.mp h⟩⟩
  let gm2 := mkGraphModel G F mate p q hd_pq h_univ hF hm hn hsep hG htri hcub g5 f13_1 hg5_r hf13_1_range hg5_a hf13_1_adj
  have hm2_0 : gm2.m 0 = 5 := by
    have h0_eq : gm2.φ ⟨0, by omega⟩ = gm1.φ ⟨0, by omega⟩ := by
      dsimp only [gm2, gm1]
      rw [mkGraphModel_φ_lt5 ⟨0, by omega⟩ (by simp), mkGraphModel_φ_lt5 ⟨0, by omega⟩ (by simp)]
      dsimp only; exact hg5_0
    have h5_eq : gm2.φ ⟨5, by omega⟩ = gm1.φ ⟨5, by omega⟩ := by
      dsimp only [gm2, gm1]
      rw [mkGraphModel_φ_ge5 ⟨5, by omega⟩ (by simp), mkGraphModel_φ_ge5 ⟨5, by omega⟩ (by simp)]
    have hmf : gm2.mf ⟨0, by omega⟩ = ⟨5, by omega⟩ := by
      apply gm2.φ.injective
      dsimp only [gm2] at h0_eq h5_eq ⊢
      rw [mkGraphModel_mate, h0_eq, h5_eq]
      have hm1f : gm1.mf ⟨0, by omega⟩ = ⟨5, by omega⟩ := by
        apply Fin.ext; rw [← gm1.hm_def 0 (by omega)]; exact hm1_0
      rw [← hm1f]; dsimp only [gm1]; exact mkGraphModel_mate.symm
    rw [gm2.hm_def 0 (by omega), hmf]
  have hdist_gm2 : dist5 (gm2.m 1) ≤ dist5 (gm2.m 4) := by
    have hb1 := (bounds_of_m0 gm1 hm1_0).1
    have hb4 := (bounds_of_m0 gm1 hm1_0).2
    have hge_eq : ∀ k : Fin 18, 5 ≤ k.val → gm2.φ k = gm1.φ k := by
      intro k hk
      dsimp only [gm2, gm1]
      rw [mkGraphModel_φ_ge5 k (by omega), mkGraphModel_φ_ge5 k (by omega)]
    rcases hg5_14 with ⟨h1, h4, hle⟩ | ⟨h1, h4, hlt⟩
    · have hg1 : gm2.φ ⟨1, by omega⟩ = gm1.φ ⟨1, by omega⟩ := by
        dsimp only [gm2, gm1]; rw [mkGraphModel_φ_lt5 ⟨1, by omega⟩ (by simp), mkGraphModel_φ_lt5 ⟨1, by omega⟩ (by simp)]
        dsimp only; exact h1
      have hg4 : gm2.φ ⟨4, by omega⟩ = gm1.φ ⟨4, by omega⟩ := by
        dsimp only [gm2, gm1]; rw [mkGraphModel_φ_lt5 ⟨4, by omega⟩ (by simp), mkGraphModel_φ_lt5 ⟨4, by omega⟩ (by simp)]
        dsimp only; exact h4
      have hm1_eq : gm2.m 1 = gm1.m 1 := by
        rw [gm2.hm_def 1 (by omega), gm1.hm_def 1 (by omega)]
        congr 1; apply gm2.φ.injective
        rw [hge_eq (gm1.mf ⟨1, by omega⟩) (by rw [← gm1.hm_def 1 (by omega)]; omega)]
        dsimp only [gm2] at hg1 ⊢; rw [mkGraphModel_mate, hg1]
        dsimp only [gm1]; exact mkGraphModel_mate.symm
      have hm4_eq : gm2.m 4 = gm1.m 4 := by
        rw [gm2.hm_def 4 (by omega), gm1.hm_def 4 (by omega)]
        congr 1; apply gm2.φ.injective
        rw [hge_eq (gm1.mf ⟨4, by omega⟩) (by rw [← gm1.hm_def 4 (by omega)]; omega)]
        dsimp only [gm2] at hg4 ⊢; rw [mkGraphModel_mate, hg4]
        dsimp only [gm1]; exact mkGraphModel_mate.symm
      rw [hm1_eq, hm4_eq]; exact hle
    · have hg1 : gm2.φ ⟨1, by omega⟩ = gm1.φ ⟨4, by omega⟩ := by
        dsimp only [gm2, gm1]; rw [mkGraphModel_φ_lt5 ⟨1, by omega⟩ (by simp), mkGraphModel_φ_lt5 ⟨4, by omega⟩ (by simp)]
        dsimp only; exact h1
      have hg4 : gm2.φ ⟨4, by omega⟩ = gm1.φ ⟨1, by omega⟩ := by
        dsimp only [gm2, gm1]; rw [mkGraphModel_φ_lt5 ⟨4, by omega⟩ (by simp), mkGraphModel_φ_lt5 ⟨1, by omega⟩ (by simp)]
        dsimp only; exact h4
      have hm1_eq : gm2.m 1 = gm1.m 4 := by
        rw [gm2.hm_def 1 (by omega), gm1.hm_def 4 (by omega)]
        congr 1; apply gm2.φ.injective
        rw [hge_eq (gm1.mf ⟨4, by omega⟩) (by rw [← gm1.hm_def 4 (by omega)]; omega)]
        dsimp only [gm2] at hg1 ⊢; rw [mkGraphModel_mate, hg1]
        dsimp only [gm1]; exact mkGraphModel_mate.symm
      have hm4_eq : gm2.m 4 = gm1.m 1 := by
        rw [gm2.hm_def 4 (by omega), gm1.hm_def 1 (by omega)]
        congr 1; apply gm2.φ.injective
        rw [hge_eq (gm1.mf ⟨1, by omega⟩) (by rw [← gm1.hm_def 1 (by omega)]; omega)]
        dsimp only [gm2] at hg4 ⊢; rw [mkGraphModel_mate, hg4]
        dsimp only [gm1]; exact mkGraphModel_mate.symm
      rw [hm1_eq, hm4_eq]; omega
  -- Step 3: Reflect C13 if 11 < gm2.m 1
  have ⟨g13, hg13_r, hg13_a, hg13_0, hg13_cases⟩ : ∃ g13 : Fin 13 ↪ V,
      Set.range g13 = q.2.toSubgraph.verts ∧
      (∀ i j : Fin 13, q.2.toSubgraph.Adj (g13 i) (g13 j) ↔ j = polygonSucc i ∨ i = polygonSucc j) ∧
      g13 (0 : Fin 13) = f13_1 (0 : Fin 13) ∧
      ((gm2.m 1 ≤ 11 ∧ ∀ k : Fin 13, g13 k = f13_1 k) ∨
       (11 < gm2.m 1 ∧ ∀ k : Nat, 6 ≤ k → k ≤ 17 →
          ∀ h1 h2, g13 ⟨23 - k - 5, h1⟩ = f13_1 ⟨k - 5, h2⟩)) := by
    by_cases h11 : 11 < gm2.m 1
    · refine ⟨reflFin.toEmbedding.trans f13_1, ?_, ?_, ?_, Or.inr ⟨h11, ?_⟩⟩
      · rw [← hf13_1_range]; ext v; constructor
        · rintro ⟨i, rfl⟩; exact ⟨reflFin i, rfl⟩
        · rintro ⟨i, rfl⟩; obtain ⟨j, rfl⟩ := reflFin.surjective i; exact ⟨j, rfl⟩
      · intro i j; change q.2.toSubgraph.Adj (f13_1 (reflFin i)) (f13_1 (reflFin j)) ↔ _
        rw [hf13_1_adj, reflFin13_adj]
      · simp [reflFin]
      · intro k hk hk' h1 h2
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, reflFin, Equiv.coe_fn_mk]
        congr 1; apply Fin.ext
        dsimp only
        have hlt13 : 13 - (23 - k - 5) < 13 := by omega
        rw [Nat.mod_eq_of_lt hlt13]; omega
    · exact ⟨f13_1, hf13_1_range, hf13_1_adj, rfl, Or.inl ⟨Nat.not_lt.mp h11, fun _ => rfl⟩⟩
  let gm3 := mkGraphModel G F mate p q hd_pq h_univ hF hm hn hsep hG htri hcub g5 g13 hg5_r hg13_r hg5_a hg13_a
  have hm3_0 : gm3.m 0 = 5 := by
    have h0_eq : gm3.φ ⟨0, by omega⟩ = gm2.φ ⟨0, by omega⟩ := by
      dsimp only [gm3, gm2]
      rw [mkGraphModel_φ_lt5 ⟨0, by omega⟩ (by simp), mkGraphModel_φ_lt5 ⟨0, by omega⟩ (by simp)]
    have h5_eq : gm3.φ ⟨5, by omega⟩ = gm2.φ ⟨5, by omega⟩ := by
      dsimp only [gm3, gm2]
      rw [mkGraphModel_φ_ge5 ⟨5, by omega⟩ (by simp), mkGraphModel_φ_ge5 ⟨5, by omega⟩ (by simp)]
      dsimp only; exact hg13_0
    have hmf : gm3.mf ⟨0, by omega⟩ = ⟨5, by omega⟩ := by
      apply gm3.φ.injective
      dsimp only [gm3] at h0_eq h5_eq ⊢
      rw [mkGraphModel_mate, h0_eq, h5_eq]
      have hm2f : gm2.mf ⟨0, by omega⟩ = ⟨5, by omega⟩ := by
        apply Fin.ext; rw [← gm2.hm_def 0 (by omega)]; exact hm2_0
      rw [← hm2f]; dsimp only [gm2]; exact mkGraphModel_mate.symm
    rw [gm3.hm_def 0 (by omega), hmf]
  have hb2_1 := (bounds_of_m0 gm2 hm2_0).1
  have hb2_4 := (bounds_of_m0 gm2 hm2_0).2
  have hb3_1 := (bounds_of_m0 gm3 hm3_0).1
  rcases hg13_cases with ⟨hle11, h_eq_13⟩ | ⟨h11, h_refl_13⟩
  · have hm3_eq_gm2 : ∀ c : Nat, c < 5 → gm3.m c = gm2.m c := by
      intro c hc
      have h_eq : ∀ k : Fin 18, gm3.φ k = gm2.φ k := by
        intro k
        by_cases hk : k.val < 5
        · dsimp only [gm3, gm2]; rw [mkGraphModel_φ_lt5 k hk, mkGraphModel_φ_lt5 k hk]
        · dsimp only [gm3, gm2]; rw [mkGraphModel_φ_ge5 k hk, mkGraphModel_φ_ge5 k hk]
          exact h_eq_13 ⟨k.val - 5, by omega⟩
      rw [gm3.hm_def c (by omega), gm2.hm_def c (by omega)]
      congr 1; apply gm3.φ.injective
      rw [h_eq (gm2.mf ⟨c, by omega⟩)]
      dsimp only [gm3]
      rw [mkGraphModel_mate, h_eq ⟨c, by omega⟩]
      dsimp only [gm2]
      exact mkGraphModel_mate.symm
    refine ⟨gm3, hm3_0, hb3_1.1, by rw [hm3_eq_gm2 1 (by omega)]; exact hle11, ?_⟩
    rw [hm3_eq_gm2 1 (by omega), hm3_eq_gm2 4 (by omega)]
    exact hdist_gm2
  · have h_refl_mate : ∀ c : Nat, c < 5 → 6 ≤ gm2.m c → gm2.m c ≤ 17 →
        gm3.m c = 23 - gm2.m c := by
      intro c hc h6 h17
      have hc0_eq : gm3.φ ⟨c, by omega⟩ = gm2.φ ⟨c, by omega⟩ := by
        dsimp only [gm3, gm2]; rw [mkGraphModel_φ_lt5 ⟨c, by omega⟩ hc, mkGraphModel_φ_lt5 ⟨c, by omega⟩ hc]
      have hc_refl : gm3.φ ⟨23 - gm2.m c, by omega⟩ = gm2.φ ⟨gm2.m c, by omega⟩ := by
        dsimp only [gm3, gm2]
        rw [mkGraphModel_φ_ge5 ⟨23 - gm2.m c, by omega⟩ (by dsimp; omega),
            mkGraphModel_φ_ge5 ⟨gm2.m c, by omega⟩ (by dsimp; omega)]
        exact h_refl_13 (gm2.m c) h6 h17 (by omega) (by omega)
      have hmf : gm3.mf ⟨c, by omega⟩ = ⟨23 - gm2.m c, by omega⟩ := by
        apply gm3.φ.injective
        dsimp only [gm3] at hc0_eq hc_refl ⊢
        rw [mkGraphModel_mate, hc0_eq, hc_refl]
        have hm2f : gm2.mf ⟨c, by omega⟩ = ⟨gm2.m c, by omega⟩ := by
          apply Fin.ext; exact (gm2.hm_def c (by omega)).symm
        rw [← hm2f]; dsimp only [gm2]; exact mkGraphModel_mate.symm
      rw [gm3.hm_def c (by omega), hmf]
    have hm3_1 : gm3.m 1 = 23 - gm2.m 1 := h_refl_mate 1 (by omega) hb2_1.1 hb2_1.2
    have hm3_4 : gm3.m 4 = 23 - gm2.m 4 := h_refl_mate 4 (by omega) hb2_4.1 hb2_4.2
    refine ⟨gm3, hm3_0, by omega, by omega, ?_⟩
    rw [hm3_1, hm3_4,
        dist5_refl_eq ⟨gm2.m 1, by omega⟩ hb2_1.1,
        dist5_refl_eq ⟨gm2.m 4, by omega⟩ hb2_4.1]
    exact hdist_gm2

theorem init_invState {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    (w1 w4 : Nat) (hm0 : gm.m 0 = 5) (hm1 : gm.m 1 = w1) (hm4 : gm.m 4 = w4)
    (hw1 : 6 ≤ w1 ∧ w1 ≤ 17) (hw4 : 6 ≤ w4 ∧ w4 ≤ 17) (hne : w1 ≠ w4)
    (r : List Nat) (hr_lt : ∀ v ∈ r, v < 18) (hr_nd : r.Nodup)
    (hr_iff : ∀ x : Fin 18, x.val ∈ r ↔ x.val ∉ [0, 5, 1, w1, 4, w4]) :
    InvState gm [(0, 5), (1, w1), (4, w4)] r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by omega, by omega, hm0⟩
    · exact ⟨by omega, by omega, hm1⟩
    · exact ⟨by omega, by omega, hm4⟩
  · intro v hv
    have hv18 := hr_lt v hv
    refine ⟨hv18, ?_⟩
    have hv_not : v ∉ [0, 5, 1, w1, 4, w4] := (hr_iff ⟨v, hv18⟩).mp hv
    have hmv18 := gm.m_lt hv18
    rw [hr_iff ⟨gm.m v, hmv18⟩]
    intro hmem
    apply hv_not
    have hm5 : gm.m 5 = 0 := (gm.m_symm (by omega) (by omega)).mp hm0
    have hmw1 : gm.m w1 = 1 := by rw [← hm1, gm.m_inv (by omega)]
    have hmw4 : gm.m w4 = 4 := by rw [← hm4, gm.m_inv (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with h | h | h | h | h | h
    · have := congrArg gm.m h; rw [gm.m_inv hv18, hm0] at this; right; left; exact this
    · have := congrArg gm.m h; rw [gm.m_inv hv18, hm5] at this; left; exact this
    · have := congrArg gm.m h; rw [gm.m_inv hv18, hm1] at this; right; right; right; left; exact this
    · have := congrArg gm.m h; rw [gm.m_inv hv18, hmw1] at this; right; right; left; exact this
    · have := congrArg gm.m h; rw [gm.m_inv hv18, hm4] at this; right; right; right; right; right; exact this
    · have := congrArg gm.m h; rw [gm.m_inv hv18, hmw4] at this; right; right; right; right; left; exact this
  · change ([0, 5, 1, w1, 4, w4] ++ r).Nodup
    rw [List.nodup_append]
    refine ⟨?_, hr_nd, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro x hx y hy hxy
      subst hxy
      have hy_not := (hr_iff ⟨x, hr_lt x hy⟩).mp hy
      exact hy_not hx
  · intro x hx
    change x ∈ [0, 5, 1, w1, 4, w4] ++ r
    rw [List.mem_append]
    by_cases hmem : x ∈ [0, 5, 1, w1, 4, w4]
    · left; exact hmem
    · right; exact (hr_iff ⟨x, hx⟩).mpr hmem

theorem close_case {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    (hc : ∀ L : Set V,
      (∃ a0, ∃ w : G.Walk a0 a0, w.IsCycle ∧ w.toSubgraph.verts ⊆ L) →
      (∃ a1, ∃ w : G.Walk a1 a1, w.IsCycle ∧ w.toSubgraph.verts ⊆ Lᶜ) →
      4 ≤ ({e : Sym2 V | ∃ x y, e = s(x, y) ∧ x ∈ L ∧ y ∉ L ∧ G.Adj x y} : Set (Sym2 V)).ncard)
    (hNp : ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card))
    (w1 w4 : Nat) (hm0 : gm.m 0 = 5) (hm1 : gm.m 1 = w1) (hm4 : gm.m 4 = w4)
    (hw1 : 6 ≤ w1 ∧ w1 ≤ 17) (hw4 : 6 ≤ w4 ∧ w4 ≤ 17) (hne : w1 ≠ w4)
    {r : List Nat} {t : PNode}
    (hr_lt : ∀ v ∈ r, v < 18) (hr_nd : r.Nodup)
    (hr_iff : ∀ x : Fin 18, x.val ∈ r ↔ x.val ∉ [0, 5, 1, w1, 4, w4])
    (hok : checkNode 0 12 [(0, 5), (1, w1), (4, w4)] r t = true) :
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
      5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card :=
  checkNode_sound gm hc hNp 12 0 [(0, 5), (1, w1), (4, w4)] r t
    (init_invState gm w1 w4 hm0 hm1 hm4 hw1 hw4 hne r hr_lt hr_nd hr_iff)
    (fun _ _ => Nat.zero_le _) hok

theorem gm_m4_bounds {V : Type} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] (gm : GraphModel V G F)
    (hm0 : gm.m 0 = 5) :
    6 ≤ gm.m 4 ∧ gm.m 4 ≤ 17 ∧ gm.m 1 ≠ gm.m 4 := by
  have hb4 := gm.h_bad ⟨4, by omega⟩
  rw [← gm.hm_def 4 (by omega)] at hb4
  have hm4_ge5 : 5 ≤ gm.m 4 := by
    by_contra hlt
    exact Bool.false_ne_true (hb4.symm.trans (badPair_c5 ⟨4, by omega⟩ ⟨gm.m 4, by omega⟩))
  have hm5 : gm.m 5 = 0 := (gm.m_symm (by omega) (by omega)).mp hm0
  have hne4 : gm.m 4 ≠ 5 := fun h => by
    have := congrArg gm.m h; rw [gm.m_inv (by omega), hm5] at this; omega
  have hl4 := gm.m_lt (by omega : 4 < 18)
  have hne14 : gm.m 1 ≠ gm.m 4 := fun h => by
    have := congrArg gm.m h; rw [gm.m_inv (by omega), gm.m_inv (by omega)] at this; omega
  exact ⟨by omega, by omega, hne14⟩

theorem validPair_of_bounds (w1 w4 : Nat)
    (hw1 : 6 ≤ w1) (hw1' : w1 ≤ 11) (hw4 : 6 ≤ w4) (hw4' : w4 ≤ 17) (hne : w1 ≠ w4)
    (hd : dist5 w1 ≤ dist5 w4) :
    (w1 = 6 ∧ 7 ≤ w4 ∧ w4 ≤ 17) ∨
    (w1 = 7 ∧ 8 ≤ w4 ∧ w4 ≤ 16) ∨
    (w1 = 8 ∧ 9 ≤ w4 ∧ w4 ≤ 15) ∨
    (w1 = 9 ∧ 10 ≤ w4 ∧ w4 ≤ 14) ∨
    (w1 = 10 ∧ 11 ≤ w4 ∧ w4 ≤ 13) ∨
    (w1 = 11 ∧ w4 = 12) := by
  simp only [dist5, show w1 ≤ 11 from hw1'] at hd
  split_ifs at hd <;> omega


private def s0 (b : Nat) : PNode := .s 0 b
private def s1 (b : Nat) : PNode := .s 1 b
private def s2 (b : Nat) : PNode := .s 2 b
private def z0 : PNode := .s 0 0x1006266662598
private def z1 : PNode := .s 0 0x1406626662198
private def z2 : PNode := .s 0 0x406666626198
private def z3 : PNode := .s 0 0x1406662662198
private def z4 : PNode := .s 0 0x1406666262198
private def z5 : PNode := .s 0 0x806666649198
private def z6 : PNode := .s 1 0x146226222588
private def z7 : PNode := .s 1 0x146222622588
private def z8 : PNode := .s 0 0x2006199986598
private def z9 : PNode := .s 0 0x5546622622188
private def z10 : PNode := .s 1 0x946221888588
private def z11 : PNode := .s 0 0x1546626622188
private def z12 : PNode := .s 0 0x406266662598
private def z13 : PNode := .s 0 0x1146266262588
private def z14 : PNode := .s 0 0x5546626222188
private def z15 : PNode := .s 0 0x1146262662588
private def z16 : PNode := .s 1 0x146262222588
private def z17 : PNode := .s 1 0x146222262588
private def z18 : PNode := .s 0 0x5146226622588
private def z19 : PNode := .s 0 0x2806666461198
private def z20 : PNode := .s 0 0x8006199986598
private def z21 : PNode := .s 1 0x946222188588
private def z22 : PNode := .s 1 0x946218888588
private def z23 : PNode := .s 0 0x2806664661198
private def z24 : PNode := .s 0 0x2806646661198
private def z25 : PNode := .s 0 0x806666499198
private def z26 : PNode := .s 0 0x218a466646184
private def z27 : PNode := .s 0 0x4006266626598
private def z28 : PNode := .s 0 0x2406649992198
private def z29 : PNode := .s 0 0x1546662622188
private def z30 : PNode := .s 2 0x226111192518
private def z31 : PNode := .s 0 0x5146262622588
private def z32 : PNode := .s 0 0x2406664992198
private def z33 : PNode := .s 2 0x226191112518
private def z34 : PNode := .s 0 0x212a664646124
private def z35 : PNode := .s 0 0x1146266622588
private def z36 : PNode := .s 2 0x226111912518
private def z37 : PNode := .s 2 0x226119112518
private def z38 : PNode := .s 0 0x2406666492198
private def z39 : PNode := .s 0 0x546626662188
private def z40 : PNode := .s 0 0x4546626262188
private def z41 : PNode := .s 0 0x212a199912524
private def z42 : PNode := .s 0 0x212a646646124
private def z43 : PNode := .s 0 0x546666262188
private def z44 : PNode := .s 0 0x546662662188
private def z45 : PNode := .s 2 0xa26444649118
private def z46 : PNode := .s 0 0x1146226662588
private def z47 : PNode := .s 2 0x18a112444584
private def z48 : PNode := .s 2 0x92a644449124
private def z49 : PNode := .s 0 0x4406626626198
private def z50 : PNode := .s 0 0x8546499862188
private def z51 : PNode := .s 0 0x218a646646184
private def z52 : PNode := .s 0 0x298a246644584
private def z53 : PNode := .s 0 0x5406626622198
private def z54 : PNode := .s 0 0x8546619862188
private def z55 : PNode := .s 0 0x812a199186524
private def z56 : PNode := .s 0 0x1546626262188
private def z57 : PNode := .s 2 0x98a444649184
private def z58 : PNode := .s 2 0x12a491111124
private def z59 : PNode := .s 0 0x1546622662188
private def z60 : PNode := .s 0 0x1946249988588
private def z61 : PNode := .s 0 0x2226199918518
private def z62 : PNode := .s 2 0x18a444911184
private def z63 : PNode := .s 2 0x18a111844584
private def z64 : PNode := .s 0 0x2146266492588
private def z65 : PNode := .s 0 0x118a499986184
private def z66 : PNode := .s 0 0xa18a466446184
private def z67 : PNode := .s 0 0x8406619986198
private def z68 : PNode := .s 2 0x98a446449184
private def z69 : PNode := .s 0 0x112a266462524
private def z70 : PNode := .s 0 0x2226199912518
private def z71 : PNode := .s 2 0x18a446111184
private def z72 : PNode := .s 2 0x18a449111184
private def z73 : PNode := .s 0 0x1806619989198
private def z74 : PNode := .s 0 0x2406619986198
private def z75 : PNode := .s 0 0x118a626649184
private def z76 : PNode := .s 1 0x946222218588
private def z77 : PNode := .s 0 0x2806199918598
private def z78 : PNode := .s 2 0x12a611111124
private def z79 : PNode := .s 0 0x1226266618518
private def z80 : PNode := .s 0 0x2146264992588
private def z81 : PNode := .s 2 0x626611112118
private def z82 : PNode := .s 2 0xa26446449118
private def z83 : PNode := .s 0 0x118a189992584
private def z84 : PNode := .s 0 0x112a219992524
private def z85 : PNode := .s 2 0x12a124444524
private def z86 : PNode := .s 2 0x12a184444524
private def z87 : PNode := .s 0 0x118a198992584
private def z88 : PNode := .s 0 0x812a264646524
private def z89 : PNode := .s 0 0x118a199892584
private def z90 : PNode := .s 0 0x2146249992588
private def z91 : PNode := .s 1 0x406226262598
private def z92 : PNode := .s 0 0x4406266262598
private def z93 : PNode := .s 0 0x1226199862518
private def z94 : PNode := .s 1 0x406262262598
private def z95 : PNode := .s 0 0x4226266498518
private def z96 : PNode := .s 2 0x98a111924584
private def z97 : PNode := .s 0 0x112a266612524
private def z98 : PNode := .s 0 0x218a664646184
private def z99 : PNode := .s 2 0x12a244444524
private def z100 : PNode := .s 2 0x18a111244584
private def z101 : PNode := .s 2 0x18a444611184
private def z102 : PNode := .s 0 0x1946219988588
private def z103 : PNode := .s 0 0x298a264644584
private def z104 : PNode := .s 0 0x5406662622198
private def z105 : PNode := .s 0 0x1226199262518
private def z106 : PNode := .s 0 0x1226186662518
private def z107 : PNode := .s 0 0x252a664912124
private def z108 : PNode := .s 2 0x12a244446524
private def z109 : PNode := .s 0 0x818a246646584
private def z110 : PNode := .s 0 0xa12a646446124
private def z111 : PNode := .s 2 0x12a449111124
private def z112 : PNode := .s 2 0x12a461111124
private def z113 : PNode := .s 2 0x18a118444584
private def z114 : PNode := .s 2 0x18a124444584
private def z115 : PNode := .s 0 0x2226119992518
private def z116 : PNode := .s 2 0x98a191124584
private def z117 : PNode := .s 0 0x252a649912124
private def z118 : PNode := .s 0 0x458a626486184
private def z119 : PNode := .s 0 0x212a666446124
private def z120 : PNode := .s 0 0x92a666449124
private def z121 : PNode := .s 0 0x892a646449124
private def z122 : PNode := .s 2 0x92a464449124
private def z123 : PNode := .s 0 0x818a499919184
private def z124 : PNode := .s 2 0x98a111918584
private def z125 : PNode := .s 0 0x5406626262198
private def z126 : PNode := .s 0 0x546666622188
private def z127 : PNode := .s 0 0x498a219924584
private def z128 : PNode := .s 0 0x1226192662518
private def z129 : PNode := .s 0 0x1546666222188
private def z130 : PNode := .s 0 0x118a266492584
private def z131 : PNode := .s 2 0xa26464449118
private def z132 : PNode := .s 1 0x546622262188
private def z133 : PNode := .s 0 0x818a126646584
private def z134 : PNode := .s 0 0x1806649989198
private def z135 : PNode := .s 0 0x1806666189198
private def z136 : PNode := .s 2 0x18a446446184
private def z137 : PNode := .s 0 0x5006266262598
private def z138 : PNode := .s 2 0xa26111918518
private def z139 : PNode := .s 2 0x626446112118
private def z140 : PNode := .s 2 0xa26119118518
private def z141 : PNode := .s 2 0xa26191118518
private def z142 : PNode := .s 0 0x1946264988588
private def z143 : PNode := .s 0 0x5226261922518
private def z144 : PNode := .s 0 0x9546618922188
private def z145 : PNode := .s 0 0x8406199862598
private def z146 : PNode := .s 0 0xa98a246444584
private def z147 : PNode := .s 2 0x98a119124584
private def z148 : PNode := .s 0 0xa92a644611124
private def z149 : PNode := .s 0 0x1a26619921118
private def z150 : PNode := .s 0 0x4806619989198
private def z151 : PNode := .s 0 0x1406266622598
private def z152 : PNode := .s 0 0x418a266486584
private def z153 : PNode := .s 0 0x8406649986198
private def z154 : PNode := .s 2 0x92a191118524
private def z155 : PNode := .s 2 0x12a644446124
private def z156 : PNode := .s 1 0x58a222618584
private def z157 : PNode := .s 0 0x212a199192524
private def z158 : PNode := .s 2 0x12a444611124
private def z159 : PNode := .s 2 0x12a111844524
private def z160 : PNode := .s 2 0x12a112444524
private def z161 : PNode := .s 2 0x12a118444524
private def z162 : PNode := .s 2 0x626461112118
private def z163 : PNode := .s 0 0x198a649921184
private def z164 : PNode := .s 0 0x198a619921184
private def z165 : PNode := .s 0 0x498a249924584
private def z166 : PNode := .s 0 0x9006199862598
private def z167 : PNode := .s 0 0x1226198662518
private def z168 : PNode := .s 2 0x626444612118
private def z169 : PNode := .s 0 0x292a646191124
private def z170 : PNode := .s 0 0x158a626492184
private def z171 : PNode := .s 0 0x1a26661921118
private def z172 : PNode := .s 0 0x252a619912124
private def z173 : PNode := .s 2 0x12a464446124
private def z174 : PNode := .s 0 0x1806661989198
private def z175 : PNode := .s 0 0x852a649186124
private def z176 : PNode := .s 1 0x252a221212524
private def z177 : PNode := .s 2 0x12a191112524
private def z178 : PNode := .s 0 0x818a186646584
private def z179 : PNode := .s 0 0x4146626626188
private def z180 : PNode := .s 0 0x4226266192518
private def z181 : PNode := .s 2 0x98a184464584
private def z182 : PNode := .s 2 0x12a444911124
private def z183 : PNode := .s 2 0x12a446111124
private def z184 : PNode := .s 2 0x18a444491184
private def z185 : PNode := .s 0 0x98a266464584
private def z186 : PNode := .s 2 0x18a111184584
private def z187 : PNode := .s 0 0x5626621922118
private def z188 : PNode := .s 0 0xa98a244644584
private def z189 : PNode := .s 0 0xa98a611911184
private def z190 : PNode := .s 0 0x2226199192518
private def z191 : PNode := .s 0 0x946266618588
private def z192 : PNode := .s 0 0x5406226622598
private def z193 : PNode := .s 0 0x2226191992518
private def z194 : PNode := .s 0 0xa226119918518
private def z195 : PNode := .s 0 0x818a199192584
private def z196 : PNode := .s 2 0x1a26184448518
private def z197 : PNode := .s 0 0x1a26649921118
private def z198 : PNode := .s 0 0x818a264646584
private def z199 : PNode := .s 2 0x112a219112524
private def z200 : PNode := .s 0 0x1a26664921118
private def z201 : PNode := .s 0 0x118a249992584
private def z202 : PNode := .s 0 0x2a26646461118
private def z203 : PNode := .s 0 0x412a266186524
private def z204 : PNode := .s 2 0x1626211122518
private def z205 : PNode := .s 0 0x218a199912584
private def z206 : PNode := .s 0 0x458a499892184
private def z207 : PNode := .s 0 0x152a664892124
private def z208 : PNode := .s 0 0x412a219986524
private def z209 : PNode := .s 2 0x92a446449124
private def z210 : PNode := .s 0 0x892a466449124
private def z211 : PNode := .s 2 0x92a119118524
private def z212 : PNode := .s 0 0x2146499986188
private def z213 : PNode := .s 2 0x12a264446524
private def z214 : PNode := .s 1 0x58a226218584
private def z215 : PNode := .s 1 0x52a622126124
private def z216 : PNode := .s 0 0x152a626462124
private def z217 : PNode := .s 0 0x558a621922184
private def z218 : PNode := .s 0 0x418a499926184
private def z219 : PNode := .s 0 0x6666666198
private def z220 : PNode := .s 0 0xa92a611911124
private def z221 : PNode := .s 0 0x292a664611124
private def z222 : PNode := .s 0 0xa92a646111124
private def z223 : PNode := .s 0 0x1546662262188
private def z224 : PNode := .s 0 0x9406619862198
private def z225 : PNode := .s 0 0x4146266262588
private def z226 : PNode := .s 2 0x1a26112448518
private def z227 : PNode := .s 0 0x2546499922188
private def z228 : PNode := .s 0 0x9546498922188
private def z229 : PNode := .s 2 0x12a111184524
private def z230 : PNode := .s 1 0x6262622598
private def z231 : PNode := .s 0 0x98a666461184
private def z232 : PNode := .s 0 0x898a646461184
private def z233 : PNode := .s 0 0x8546661862188
private def z234 : PNode := .s 0 0x5946249888588
private def z235 : PNode := .s 1 0x6626222198
private def z236 : PNode := .s 0 0x5546662222188
private def z237 : PNode := .s 2 0x18a461111184
private def z238 : PNode := .s 2 0x18a491111184
private def z239 : PNode := .s 1 0x2146248892588
private def z240 : PNode := .s 0 0xa26664649118
private def z241 : PNode := .s 0 0x452a626246124
private def z242 : PNode := .s 0 0xa26646649118
private def z243 : PNode := .s 2 0x12a124446524
private def z244 : PNode := .s 0 0x252a661912124
private def z245 : PNode := .s 0 0x118a619986184
private def z246 : PNode := .s 0 0x118a219992584
private def z247 : PNode := .s 0 0xa52a649112124
private def z248 : PNode := .s 0 0x112a266192524
private def z249 : PNode := .s 0 0x152a662492124
private def z250 : PNode := .s 0 0x1806664989198
private def z251 : PNode := .s 0 0x212a264646524
private def z252 : PNode := .s 0 0xa18a646446184
private def z253 : PNode := .s 0 0x4946649889188
private def z254 : PNode := .s 0 0x852a619186124
private def z255 : PNode := .s 0 0x112a261992524
private def z256 : PNode := .s 1 0x252a212212524
private def z257 : PNode := .s 2 0x92a449119124
private def z258 : PNode := .s 2 0x92a491119124
private def z259 : PNode := .s 2 0x92a111918524
private def z260 : PNode := .s 2 0x226111186518
private def z261 : PNode := .s 0 0x4146662626188
private def z262 : PNode := .s 0 0x1226666189118
private def z263 : PNode := .s 0 0x118a666249184
private def z264 : PNode := .s 0 0x898a466449184
private def z265 : PNode := .s 1 0x2946489221188
private def z266 : PNode := .s 0 0x512a266122524
private def z267 : PNode := .s 2 0xa26444619118
private def z268 : PNode := .s 0 0x8226199246518
private def z269 : PNode := .s 0 0x626619992118
private def z270 : PNode := .s 2 0x12a111244524
private def z271 : PNode := .s 2 0x98a118464584
private def z272 : PNode := .s 0 0xa226119912518
private def z273 : PNode := .s 0 0xa92a491911124
private def z274 : PNode := .s 2 0x1a26111248518
private def z275 : PNode := .s 0 0x292a246644524
private def z276 : PNode := .s 0 0x298a461991184
private def z277 : PNode := .s 2 0x1946112188588
private def z278 : PNode := .s 2 0x92a446461124
private def z279 : PNode := .s 2 0x1a26124448518
private def z280 : PNode := .s 0 0xa98a461911184
private def z281 : PNode := .s 2 0x98a446461184
private def z282 : PNode := .s 0 0x898a466461184
private def z283 : PNode := .s 1 0x2146221892588
private def z284 : PNode := .s 0 0x8546649862188
private def z285 : PNode := .s 0 0x298a646611184
private def z286 : PNode := .s 0 0x298a646491184
private def z287 : PNode := .s 0 0x1946266188588
private def z288 : PNode := .s 0 0xa226191918518
private def z289 : PNode := .s 2 0x92a111924524
private def z290 : PNode := .s 0 0x2546619892188
private def z291 : PNode := .s 0 0x412a266246524
private def z292 : PNode := .s 2 0x1a26111848518
private def z293 : PNode := .s 2 0x1a26118448518
private def z294 : PNode := .s 0 0x158a619892184
private def z295 : PNode := .s 0 0x58a619992184
private def z296 : PNode := .s 0 0x118a661986184
private def z297 : PNode := .s 0 0x118a264992584
private def z298 : PNode := .s 0 0x418a189986584
private def z299 : PNode := .s 0 0x52a666492124
private def z300 : PNode := .s 0 0x152a626492124
private def z301 : PNode := .s 0 0xa18a191912584
private def z302 : PNode := .s 0 0xa18a119912584
private def z303 : PNode := .s 0 0xa58a461912184
private def z304 : PNode := .s 2 0x112a211912524
private def z305 : PNode := .s 0 0x2406666186198
private def z306 : PNode := .s 0 0x8406661986198
private def z307 : PNode := .s 2 0x192a184448524
private def z308 : PNode := .s 2 0x12a184446524
private def z309 : PNode := .s 0 0x4406662626198
private def z310 : PNode := .s 2 0x18a186446584
private def z311 : PNode := .s 0 0x152a662462124
private def z312 : PNode := .s 0 0x552a624922124
private def z313 : PNode := .s 0 0x626666192118
private def z314 : PNode := .s 0 0x626661992118
private def z315 : PNode := .s 2 0x98a112464584
private def z316 : PNode := .s 2 0x198a211124584
private def z317 : PNode := .s 1 0x946221898588
private def z318 : PNode := .s 0 0x292a646611124
private def z319 : PNode := .s 0 0x8546499262188
private def z320 : PNode := .s 0 0x946266198588
private def z321 : PNode := .s 0 0x946261998588
private def z322 : PNode := .s 0 0x98a246664584
private def z323 : PNode := .s 0 0x92a666461124
private def z324 : PNode := .s 0 0x892a466461124
private def z325 : PNode := .s 0 0x9546618622188
private def z326 : PNode := .s 0 0x198a664921184
private def z327 : PNode := .s 0 0x198a661921184
private def z328 : PNode := .s 2 0x198a444921184
private def z329 : PNode := .s 1 0x6622622198
private def z330 : PNode := .s 2 0x92a119124524
private def z331 : PNode := .s 1 0x2146222492588
private def z332 : PNode := .s 0 0x1806266618598
private def z333 : PNode := .s 0 0x298a466611184
private def z334 : PNode := .s 1 0x226621222118
private def z335 : PNode := .s 0 0x9546499222188
private def z336 : PNode := .s 0 0x5626624922118
private def z337 : PNode := .s 0 0x92a246664524
private def z338 : PNode := .s 0 0x298a664611184
private def z339 : PNode := .s 1 0x146262262588
private def z340 : PNode := .s 0 0x52a626646124
private def z341 : PNode := .s 0 0x58a649992184
private def z342 : PNode := .s 0 0x118a666186184
private def z343 : PNode := .s 0 0xa26666461118
private def z344 : PNode := .s 0 0x158a621992184
private def z345 : PNode := .s 0 0x118a261992584
private def z346 : PNode := .s 0 0x4806664989198
private def z347 : PNode := .s 0 0x818a192646584
private def z348 : PNode := .s 0 0x112a266492524
private def z349 : PNode := .s 0 0x112a664986124
private def z350 : PNode := .s 0 0x112a661986124
private def z351 : PNode := .s 0 0x818a199246584
private def z352 : PNode := .s 0 0x112a249992524
private def z353 : PNode := .s 2 0x12a444449124
private def z354 : PNode := .s 0 0x2406661986198
private def z355 : PNode := .s 2 0x18a444646184
private def z356 : PNode := .s 2 0x198a111248584
private def z357 : PNode := .s 2 0xa26191124518
private def z358 : PNode := .s 0 0x2146619986188
private def z359 : PNode := .s 0 0x118a662649184
private def z360 : PNode := .s 0 0x818a649919184
private def z361 : PNode := .s 0 0x2226199186518
private def z362 : PNode := .s 2 0x152a621112124
private def z363 : PNode := .s 0 0x4226198626518
private def z364 : PNode := .s 0 0x1226661989118
private def z365 : PNode := .s 2 0x98a119118584
private def z366 : PNode := .s 0 0x52a626466124
private def z367 : PNode := .s 0 0x518a261922584
private def z368 : PNode := .s 0 0x8226664619118
private def z369 : PNode := .s 0 0x118a199862584
private def z370 : PNode := .s 0 0x2806199864598
private def z371 : PNode := .s 0 0x492a649189124
private def z372 : PNode := .s 0 0x492a619189124
private def z373 : PNode := .s 0 0x852a664486124
private def z374 : PNode := .s 0 0x852a661186124
private def z375 : PNode := .s 0 0x226199992518
private def z376 : PNode := .s 1 0x98a222124584
private def z377 : PNode := .s 0 0xa92a461911124
private def z378 : PNode := .s 2 0x98a111864584
private def z379 : PNode := .s 0 0x4806266498598
private def z380 : PNode := .s 1 0x2626612212118
private def z381 : PNode := .s 2 0x26111112518
private def z382 : PNode := .s 2 0x26111118518
private def z383 : PNode := .s 0 0x2546499892188
private def z384 : PNode := .s 0 0x292a264644524
private def z385 : PNode := .s 0 0xa26199918518
private def z386 : PNode := .s 0 0x98a264664584
private def z387 : PNode := .s 0 0x4546662262188
private def z388 : PNode := .s 0 0x298a611991184
private def z389 : PNode := .s 0 0x146266662588
private def z390 : PNode := .s 2 0x12a444461124
private def z391 : PNode := .s 0 0x5226219922518
private def z392 : PNode := .s 0 0x98a664661184
private def z393 : PNode := .s 0 0x892a646461124
private def z394 : PNode := .s 0 0x492a219924524
private def z395 : PNode := .s 0 0x92a266464524
private def z396 : PNode := .s 1 0x1006266262598
private def z397 : PNode := .s 0 0xa98a124644584
private def z398 : PNode := .s 2 0x92a464461124
private def z399 : PNode := .s 0 0x98a646661184
private def z400 : PNode := .s 0 0xa98a184644584
private def z401 : PNode := .s 0 0x2546649922188
private def z402 : PNode := .s 0 0x1946261988588
private def z403 : PNode := .s 0 0x298a186644584
private def z404 : PNode := .s 0 0x9546489922188
private def z405 : PNode := .s 1 0x98a221924584
private def z406 : PNode := .s 2 0x92a191124524
private def z407 : PNode := .s 0 0x92a264664524
private def z408 : PNode := .s 0 0x4946649892188
private def z409 : PNode := .s 0 0x92a664661124
private def z410 : PNode := .s 1 0x6222622598
private def z411 : PNode := .s 1 0x806249888598
private def z412 : PNode := .s 0 0x298a199244584
private def z413 : PNode := .s 1 0x146226262588
private def z414 : PNode := .s 0 0x2546664922188
private def z415 : PNode := .s 2 0x98a464461184
private def z416 : PNode := .s 0 0x92a646661124
private def z417 : PNode := .s 1 0x2146224892588
private def z418 : PNode := .s 1 0x6226222598
private def z419 : PNode := .s 0 0xa98a464611184
private def z420 : PNode := .s 0 0x498a198924584
private def z421 : PNode := .s 0 0x5146266222588
private def z422 : PNode := .s 0 0x52a666246124
private def z423 : PNode := .s 0 0x52a662646124
private def z424 : PNode := .s 0 0x58a666492184
private def z425 : PNode := .s 0 0x58a666192184
private def z426 : PNode := .s 0 0x58a661992184
private def z427 : PNode := .s 0 0x252a499912124
private def z428 : PNode := .s 0 0xa12a466446124
private def z429 : PNode := .s 0 0x418a249986584
private def z430 : PNode := .s 0 0x412a266492524
private def z431 : PNode := .s 0 0x452a662492124
private def z432 : PNode := .s 0 0x2806466649198
private def z433 : PNode := .s 0 0xa58a611912184
private def z434 : PNode := .s 0 0xa58a449912184
private def z435 : PNode := .s 0 0x946619989188
private def z436 : PNode := .s 0 0x258a619912184
private def z437 : PNode := .s 2 0x1946112488588
private def z438 : PNode := .s 0 0x52a664992124
private def z439 : PNode := .s 2 0x12a244646524
private def z440 : PNode := .s 0 0x118a266192584
private def z441 : PNode := .s 0 0x858a619246184
private def z442 : PNode := .s 0 0x212a246646524
private def z443 : PNode := .s 2 0x118a118912584
private def z444 : PNode := .s 0 0x112a649986124
private def z445 : PNode := .s 0 0x52a649992124
private def z446 : PNode := .s 0 0x52a619992124
private def z447 : PNode := .s 0 0x152a648992124
private def z448 : PNode := .s 2 0x12a444446124
private def z449 : PNode := .s 0 0x2406649986198
private def z450 : PNode := .s 0 0x626661926118
private def z451 : PNode := .s 0 0x8406664986198
private def z452 : PNode := .s 2 0x98a644649184
private def z453 : PNode := .s 2 0x52a491112124
private def z454 : PNode := .s 0 0x2146649986188
private def z455 : PNode := .s 0 0x158a226648584
private def z456 : PNode := .s 0 0x4626662486118
private def z457 : PNode := .s 0 0x8146499926188
private def z458 : PNode := .s 2 0x198a112448584
private def z459 : PNode := .s 2 0x198a111848584
private def z460 : PNode := .s 0 0xa12a664446124
private def z461 : PNode := .s 0 0x92a664649124
private def z462 : PNode := .s 1 0x6266226598
private def z463 : PNode := .s 0 0x52a662466124
private def z464 : PNode := .s 0 0xa26646499118
private def z465 : PNode := .s 0 0x1006266626598
private def z466 : PNode := .s 0 0x558a489922184
private def z467 : PNode := .s 0 0x252a664492124
private def z468 : PNode := .s 2 0x12a444491124
private def z469 : PNode := .s 0 0x1226266492518
private def z470 : PNode := .s 0 0x8226199192518
private def z471 : PNode := .s 2 0x18a111124584
private def z472 : PNode := .s 2 0x98a124464584
private def z473 : PNode := .s 0 0x98a199864584
private def z474 : PNode := .s 2 0x18a444461184
private def z475 : PNode := .s 2 0x198a444861184
private def z476 : PNode := .s 0 0x4626266248518
private def z477 : PNode := .s 0 0x8a26119918518
private def z478 : PNode := .s 0 0x298a644991184
private def z479 : PNode := .s 0 0x298a466191184
private def z480 : PNode := .s 2 0x192a444861124
private def z481 : PNode := .s 1 0x298a221244584
private def z482 : PNode := .s 0 0x192a619921124
private def z483 : PNode := .s 0 0xa226199118518
private def z484 : PNode := .s 0 0xa26199198518
private def z485 : PNode := .s 0 0x9146249922588
private def z486 : PNode := .s 0 0x598a624921184
private def z487 : PNode := .s 0 0x498a261924584
private def z488 : PNode := .s 1 0x1006226662598
private def z489 : PNode := .s 0 0x4946661892188
private def z490 : PNode := .s 0 0x198a619861184
private def z491 : PNode := .s 0 0x2626199248518
private def z492 : PNode := .s 0 0x5406262622598
private def z493 : PNode := .s 0 0x946266498588
private def z494 : PNode := .s 0 0x498a189924584
private def z495 : PNode := .s 0 0x5946219888588
private def z496 : PNode := .s 0 0xa26191998518
private def z497 : PNode := .s 0 0x298a199184584
private def z498 : PNode := .s 0 0x2626192648518
private def z499 : PNode := .s 0 0x292a646491124
private def z500 : PNode := .s 0 0xa92a644911124
private def z501 : PNode := .s 0 0x498a198624584
private def z502 : PNode := .s 0 0x298a664491184
private def z503 : PNode := .s 1 0x1146262262588
private def z504 : PNode := .s 2 0x26444449118
private def z505 : PNode := .s 0 0x12a666646124
private def z506 : PNode := .s 0 0x12a266646524
private def z507 : PNode := .s 0 0x158a662492184
private def z508 : PNode := .s 0 0x418a266192584
private def z509 : PNode := .s 0 0x952a618912124
private def z510 : PNode := .s 0 0x58a664992184
private def z511 : PNode := .s 0 0x558a621892184
private def z512 : PNode := .s 0 0x158a626192184
private def z513 : PNode := .s 0 0x158a624992184
private def z514 : PNode := .s 0 0x118a649986184
private def z515 : PNode := .s 0 0xa98a449911184
private def z516 : PNode := .s 0 0x512a226486524
private def z517 : PNode := .s 0 0xa98a491911184
private def z518 : PNode := .s 0 0x452a626492124
private def z519 : PNode := .s 0 0x5006266622598
private def z520 : PNode := .s 0 0x52a666192124
private def z521 : PNode := .s 0 0x112a666186124
private def z522 : PNode := .s 0 0xa26664661118
private def z523 : PNode := .s 0 0x2946499861188
private def z524 : PNode := .s 0 0x458a661892184
private def z525 : PNode := .s 2 0x58a446486184
private def z526 : PNode := .s 0 0x858a466486184
private def z527 : PNode := .s 1 0x52a224892524
private def z528 : PNode := .s 0 0x52a661992124
private def z529 : PNode := .s 0 0x152a624992124
private def z530 : PNode := .s 0 0xa26646661118
private def z531 : PNode := .s 0 0xa52a644912124
private def z532 : PNode := .s 0 0x452a649892124
private def z533 : PNode := .s 0 0x152a649892124
private def z534 : PNode := .s 1 0x52a648886124
private def z535 : PNode := .s 0 0x226199926518
private def z536 : PNode := .s 0 0x4806649989198
private def z537 : PNode := .s 2 0x152a489112124
private def z538 : PNode := .s 0 0x98a646649184
private def z539 : PNode := .s 0 0x892a199118524
private def z540 : PNode := .s 0 0x598a189248584
private def z541 : PNode := .s 0 0x458a262618584
private def z542 : PNode := .s 0 0x858a249918584
private def z543 : PNode := .s 0 0x4226266486518
private def z544 : PNode := .s 2 0x226191186518
private def z545 : PNode := .s 0 0x92a664619124
private def z546 : PNode := .s 1 0x2006249886598
private def z547 : PNode := .s 0 0x546626626188
private def z548 : PNode := .s 0 0x2226191986518
private def z549 : PNode := .s 2 0x58a446112184
private def z550 : PNode := .s 2 0x226111986518
private def z551 : PNode := .s 1 0x226261886518
private def z552 : PNode := .s 1 0x406626226198
private def z553 : PNode := .s 0 0x12a666466124
private def z554 : PNode := .s 0 0x12a266466524
private def z555 : PNode := .s 0 0x2406199892598
private def z556 : PNode := .s 0 0x512a264922524
private def z557 : PNode := .s 0 0x226199266518
private def z558 : PNode := .s 0 0x92a666191124
private def z559 : PNode := .s 0 0x92a664991124
private def z560 : PNode := .s 2 0x226191192518
private def z561 : PNode := .s 0 0x8806199198598
private def z562 : PNode := .s 0 0x92a661991124
private def z563 : PNode := .s 0 0x92a649991124
private def z564 : PNode := .s 0 0x92a619991124
private def z565 : PNode := .s 1 0x98a218864584
private def z566 : PNode := .s 2 0x198a121124584
private def z567 : PNode := .s 1 0x98a221864584
private def z568 : PNode := .s 1 0x946218898588
private def z569 : PNode := .s 1 0x2946122218588
private def z570 : PNode := .s 1 0x946224898588
private def z571 : PNode := .s 0 0x92a666611124
private def z572 : PNode := .s 0 0x92a666491124
private def z573 : PNode := .s 1 0x98a221224584
private def z574 : PNode := .s 0 0x2626619912118
private def z575 : PNode := .s 0 0x292a466611124
private def z576 : PNode := .s 0 0x4226266492518
private def z577 : PNode := .s 1 0x946222498588
private def z578 : PNode := .s 1 0x98a212224584
private def z579 : PNode := .s 0 0xa92a466111124
private def z580 : PNode := .s 0 0xa92a499111124
private def z581 : PNode := .s 0 0x2626664612118
private def z582 : PNode := .s 0 0x492a662491124
private def z583 : PNode := .s 0 0xa92a649111124
private def z584 : PNode := .s 0 0x98a199264584
private def z585 : PNode := .s 0 0x898a191864584
private def z586 : PNode := .s 1 0x292a612211124
private def z587 : PNode := .s 0 0x898a192464584
private def z588 : PNode := .s 0 0x98a198664584
private def z589 : PNode := .s 0 0x98a192664584
private def z590 : PNode := .s 0 0x98a186664584
private def z591 : PNode := .s 0 0x98a126664584
private def z592 : PNode := .s 1 0x6226262598
private def z593 : PNode := .s 2 0x198a484461184
private def z594 : PNode := .s 2 0x98a244464584
private def z595 : PNode := .s 1 0x2626221848518
private def z596 : PNode := .s 0 0x198a624661184
private def z597 : PNode := .s 0 0x298a646191184
private def z598 : PNode := .s 1 0x626262248518
private def z599 : PNode := .s 0 0x946499992188

def t_6_7 : PNode := z219
def t_6_8 : PNode := z219
def t_6_9 : PNode := z219
def t_6_10 : PNode := z219
def t_6_11 : PNode := z219
def t_6_12 : PNode := z219
def t_6_13 : PNode := z219
def t_6_14 : PNode := z219
def t_6_15 : PNode := z219
def t_6_16 : PNode := z219
def t_6_17 : PNode := z219
def t_7_8 : PNode := .b [(6,s1 0x8a222224584),(9,.b [(6,.b [(13,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 10 13)]),(17,.b [])]),(16,.b [(15,.b [(17,.c 4 9 10 13)]),(17,.b [])]),(17,.b [(15,.b []),(16,.b [])])]),(14,.b [(15,.b [(16,.b [(17,.c 4 9 10 14)]),(17,.b [(16,.c 4 9 10 14)])]),(16,.b [(15,.b [(17,.c 4 9 10 14)]),(17,.b [])]),(17,.b [(15,.b [(16,.c 4 9 10 14)]),(16,.b [])])]),(15,.b [(14,.b [(16,.b [(17,.c 4 9 10 15)]),(17,.b [(16,.c 4 9 10 15)])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(16,.b [(14,.b [(15,.b [(17,.c 4 9 10 16)]),(17,.b [])]),(15,.b [(17,.b [])]),(17,.b [(15,.b [])])]),(17,.b [(14,.b [(15,.b [(16,.c 4 9 10 17)]),(16,.b [])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])])]),(10,z468),(11,.b [(10,s0 0x626666492118),(12,z313),(13,.b [(14,s0 0x192a661891124),(15,.b [(16,s0 0x592a624891124),(17,z180)]),(16,.b [(15,s0 0x592a624891124),(17,z180)]),(17,z469)]),(14,.b [(13,s0 0x1626662492118),(15,s2 0x1226124492518),(16,.b [(15,s0 0x8626649192118),(17,z180)]),(17,z469)]),(15,.b [(13,.b [(16,s0 0x592a618891124),(17,z180)]),(14,s0 0x192a649891124),(16,s0 0x192a619891124),(17,z469)]),(16,.b [(13,.b [(15,s0 0x4626626192118),(17,z180)]),(14,.b [(15,s0 0x4626626192118),(17,z180)]),(15,s0 0x1626626492118),(17,z469)])]),(12,.b [(10,z30),(11,z558),(13,z559),(14,.b [(13,s2 0x92a446191124),(15,s2 0x1226124492518),(16,.b [(15,s0 0x892a646191124),(17,z470)]),(17,.b [(15,s0 0x892a646191124),(16,s2 0x92a644991124)])]),(15,.b [(13,s2 0x92a446191124),(14,.b [(16,.b [(17,.k 31 786529 1572624 132208068)]),(17,z470)]),(16,z560),(17,.b [(14,s0 0x892a646191124),(16,s0 0x5806219898598)])]),(16,.b [(13,s2 0x92a446191124),(14,.b [(15,s0 0x8626619192118),(17,s0 0x892a466191124)]),(15,z560),(17,s2 0x1226244492518)])]),(13,.b [(10,z30),(11,.b [(14,s0 0x192a662491124),(15,.b [(16,s0 0x5626624892118),(17,s0 0x4226264992518)]),(16,.b [(15,s0 0x992a618491124),(17,s0 0x992a498491124)]),(17,s0 0x1806266498598)]),(12,s0 0x626664992118),(14,z314),(15,.b [(14,s2 0x192a448491124),(16,z560),(17,.b [(14,s0 0x5226261892518),(16,s0 0x5806219898598)])]),(16,.b [(14,s2 0x192a448491124),(15,z560),(17,s2 0x1226244492518)])]),(14,.b [(10,z30),(11,.b [(13,s0 0x192a662491124),(15,s2 0x92a461191124),(16,.b [(15,s0 0x892a649191124),(17,s0 0x4806266198598)]),(17,s0 0x1806266498598)]),(12,.b [(13,s2 0x92a449191124),(15,s2 0x92a461191124),(16,.b [(15,s0 0x892a649191124),(17,z561)]),(17,.b [(15,s0 0x892a649191124),(16,s2 0x5226211892518)])]),(13,z562),(15,z563),(16,.b [(13,s2 0x92a449191124),(15,s2 0x92a461191124),(17,s2 0x1226244492518)])]),(15,.b [(10,z30),(11,.b [(13,.b [(16,s0 0x492a626191124),(17,s0 0x4806266198598)]),(14,s0 0x1626649892118),(16,s0 0x192a626491124),(17,s0 0x1806266498598)]),(12,.b [(13,s2 0x1226112492518),(14,.b [(16,.b [(17,.k 31 786529 1572624 132208068)]),(17,s0 0x5226249892518)]),(16,s2 0x192a484491124),(17,.b [(14,s0 0x5226249892518),(16,s0 0x5226219892518)])]),(13,.b [(14,s2 0x226119192518),(16,s2 0x192a484491124),(17,.b [(14,s0 0x5226249892518),(16,s0 0x5226219892518)])]),(14,s0 0x626649992118),(16,z269)]),(16,.b [(10,z30),(11,.b [(13,.b [(15,s0 0x492a626191124),(17,s0 0x892a499191124)]),(14,.b [(15,s0 0x492a626191124),(17,s0 0x892a499191124)]),(15,s0 0x192a626491124),(17,s0 0x1806266498598)]),(12,.b [(13,s2 0x1226112492518),(14,.b [(15,s0 0x892a619191124),(17,s0 0x892a499191124)]),(15,s2 0x92a491191124),(17,s2 0x92a611191124)]),(13,.b [(14,s2 0x226119192518),(15,s2 0x92a491191124),(17,s2 0x92a611191124)]),(14,.b [(13,s2 0x226119192518),(15,s2 0x92a491191124),(17,s2 0x92a611191124)]),(15,z564)]),(17,z375)]),(10,.b [(6,.b [(12,.b [(14,.b [(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 9 12)]),(17,.b [])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(13,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 9 13)]),(17,.b [])]),(16,.b [(15,.b [(17,.c 4 9 9 13)]),(17,.b [])]),(17,.b [(15,.b []),(16,.b [])])]),(14,.b [(15,.b [(16,.b [(17,.c 4 9 9 14)]),(17,.b [(16,.c 4 9 9 14)])]),(16,.b [(15,.b [(17,.c 4 9 9 14)]),(17,.b [])]),(17,.b [(15,.b [(16,.c 4 9 9 14)]),(16,.b [])])]),(15,.b [(14,.b [(16,.b [(17,.c 4 9 9 15)]),(17,.b [(16,.c 4 9 9 15)])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(16,.b [(14,.b [(15,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(15,.b [(17,.b [])]),(17,.b [(15,.b [])])]),(17,.b [(14,.b [(15,.b [(16,.c 4 9 9 17)]),(16,.b [])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])])]),(9,z471),(11,z270),(12,.b [(9,s1 0x92a222244524),(11,z558),(13,z559),(14,.b [(13,s2 0x198a112124584),(15,s1 0x292a212244524),(16,.b [(15,s0 0x892a646191124),(17,z470)]),(17,.b [(15,s0 0x998a246124584),(16,s2 0x198a244924584)])]),(15,.b [(13,s2 0x198a112124584),(14,z565),(16,s1 0x98a248864584),(17,.b [(14,s0 0x998a246124584),(16,s1 0x198a248924584)])]),(16,.b [(13,s2 0x198a112124584),(14,.b [(15,s0 0x8626619192118),(17,s0 0x892a466191124)]),(15,z560),(17,s1 0x292a122244524)])]),(13,.b [(9,s1 0x92a222244524),(11,z376),(12,s0 0x626664992118),(14,z314),(15,.b [(12,z315),(14,z565),(16,s1 0x98a248864584),(17,.b [(14,s1 0x198a218924584),(16,s1 0x198a248924584)])]),(16,.b [(12,z315),(14,z271),(15,z560),(17,s1 0x292a122244524)])]),(14,.b [(9,s1 0x92a222244524),(11,z376),(12,.b [(13,s1 0x292a221244524),(15,z566),(16,.b [(15,s0 0x892a649191124),(17,z561)]),(17,.b [(15,s0 0x998a249124584),(16,s1 0x292a188644524)])]),(13,z562),(15,z563),(16,.b [(12,.b [(15,s2 0x498a121864584),(17,s1 0x898a122464584)]),(13,s2 0x92a449191124),(15,z566),(17,s1 0x292a122244524)])]),(15,.b [(9,s1 0x92a222244524),(11,z376),(12,.b [(13,s1 0x292a221244524),(14,z472),(16,z181),(17,.b [(14,s0 0x692a189244524),(16,s1 0x292a188644524)])]),(13,.b [(12,z567),(14,s1 0x98a224864584),(16,z181),(17,.b [(14,s1 0x198a224924584),(16,s1 0x626648992118)])]),(14,s0 0x626649992118),(16,z269)]),(16,.b [(9,s1 0x92a222244524),(11,z376),(12,.b [(13,s1 0x292a221244524),(14,.b [(15,s0 0x892a619191124),(17,s0 0x892a499191124)]),(15,s2 0x92a491191124),(17,z316)]),(13,.b [(12,z567),(14,s1 0x98a224864584),(15,s2 0x92a491191124),(17,z316)]),(14,.b [(12,.b [(15,s1 0x898a212464584),(17,s2 0x498a211864584)]),(13,s2 0x226119192518),(15,s1 0x292a212244524),(17,z316)]),(15,z564)]),(17,z375)]),(11,.b [(6,.b [(12,.b [(13,.b [(17,.b [])]),(14,.b [(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 9 12)]),(17,.b [])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(13,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 9 13)]),(17,.b [])]),(16,.b [(15,.b [(17,.c 4 9 9 13)]),(17,.b [])]),(17,.b [(15,.b []),(16,.b [])])]),(14,.b [(13,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 9 14)]),(17,.b [(16,.c 4 9 9 14)])]),(16,.b [(15,.b [(17,.c 4 9 9 14)]),(17,.b [])]),(17,.b [(15,.b [(16,.c 4 9 9 14)]),(16,.b [])])]),(15,.b [(13,.b [(16,.b [(17,.c 4 9 9 15)]),(17,.b [])]),(14,.b [(16,.b [(17,.c 4 9 9 15)]),(17,.b [(16,.c 4 9 9 15)])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(16,.b [(13,.b [(15,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(14,.b [(15,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(15,.b [(17,.b [])]),(17,.b [(15,.b [])])]),(17,.b [(13,.b [(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 4 9 9 17)]),(16,.b [])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])])]),(9,z471),(10,z158),(12,z182),(13,.b [(9,z76),(10,z376),(12,s0 0x626664992118),(14,z314),(15,.b [(12,z315),(14,z568),(16,s1 0x946248898588),(17,.b [(14,s0 0xa226191912518),(16,s0 0xa806119918598)])]),(16,.b [(12,z315),(14,z271),(15,.b [(14,s0 0xa626611912118),(17,s0 0xa806119918598)]),(17,z569)])]),(14,.b [(9,z76),(10,z376),(12,z36),(13,z562),(15,z563),(16,.b [(12,.b [(13,s2 0x92a449991124),(15,s2 0x92a461991124),(17,s1 0x898a122464584)]),(13,.b [(15,s0 0xa626611912118),(17,z377)]),(15,z566),(17,z569)])]),(15,.b [(9,z76),(10,z376),(12,z36),(13,.b [(12,z317),(14,z570),(16,z181),(17,.b [(14,s0 0xa806191918598),(16,z272)])]),(14,s0 0x626649992118),(16,z269)]),(16,.b [(9,z76),(10,z376),(12,z36),(13,.b [(12,z317),(14,z570),(15,.b [(14,z220),(17,z272)]),(17,z316)]),(14,.b [(12,.b [(13,s2 0x226119992518),(15,s1 0x898a212464584),(17,s2 0x92a611991124)]),(13,.b [(15,z220),(17,z273)]),(15,s1 0x2946212218588),(17,z316)]),(15,z564)]),(17,z375)]),(12,.b [(6,.b [(13,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(14,.b []),(16,.b [(17,.c 4 9 9 13)]),(17,.b [])]),(16,.b [(14,.b []),(15,.b [(17,.c 4 9 9 13)]),(17,.b [])]),(17,.b [(14,.b []),(15,.b []),(16,.b [])])]),(14,.b [(13,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 9 14)]),(17,.b [(16,.c 4 9 9 14)])]),(16,.b [(15,.b [(17,.c 4 9 9 14)]),(17,.b [])]),(17,.b [(15,.b [(16,.c 4 9 9 14)]),(16,.b [])])]),(15,.b [(13,.b [(14,.b []),(16,.b [(17,.c 4 9 9 15)]),(17,.b [])]),(14,.b [(16,.b [(17,.c 4 9 9 15)]),(17,.b [(16,.c 4 9 9 15)])]),(16,.b [(14,.b [(17,.c 4 9 9 15)]),(17,.b [])]),(17,.b [(14,.b [(16,.c 4 9 9 15)]),(16,.b [])])]),(16,.b [(13,.b [(14,.b []),(15,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(14,.b [(15,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(15,.b [(14,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(17,.b [(14,.b []),(15,.b [])])]),(17,.b [(13,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 4 9 9 17)]),(16,.b [])]),(15,.b [(14,.b [(16,.c 4 9 9 17)]),(16,.b [])]),(16,.b [(14,.b []),(15,.b [])])])]),(9,z471),(10,.b [(9,z571),(11,z572),(13,z573),(14,.b [(13,s0 0x2626661912118),(15,z318),(16,.b [(15,s0 0x892a646491124),(17,s2 0x598a211224584)]),(17,z70)]),(15,.b [(13,s2 0x92a446491124),(14,z318),(16,s1 0x946248898588),(17,z70)]),(16,.b [(13,s2 0x92a446491124),(14,.b [(15,s2 0x598a121224584),(17,s0 0x892a466491124)]),(15,z574),(17,z575)])]),(11,z159),(13,z160),(14,.b [(9,z76),(10,.b [(13,s0 0x292a661911124),(15,s0 0x292a649911124),(16,.b [(15,s0 0x8626646492118),(17,s1 0x898a188464584)]),(17,z77)]),(11,s1 0x92a222484524),(13,z562),(15,z563),(16,.b [(13,.b [(15,s0 0xa626611912118),(17,z377)]),(15,z566),(17,z569)])]),(15,.b [(9,z76),(10,.b [(13,s1 0x292a221844524),(14,s0 0x2626646612118),(16,z181),(17,z77)]),(11,s1 0x92a222484524),(13,z573),(14,s0 0x626649992118),(16,z269)]),(16,.b [(9,z76),(10,.b [(13,s1 0x292a221844524),(14,.b [(15,s1 0x898a218464584),(17,s0 0x8626466492118)]),(15,s0 0x292a619911124),(17,s0 0x292a499911124)]),(11,s1 0x92a222484524),(13,z573),(14,.b [(13,.b [(15,z220),(17,z273)]),(15,s1 0x2946212218588),(17,z316)]),(15,z564)]),(17,z375)]),(13,.b [(6,.b [(12,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(14,.b []),(16,.b [(17,.c 4 9 9 12)]),(17,.b [])]),(16,.b [(14,.b []),(15,.b [(17,.c 4 9 9 12)]),(17,.b [])]),(17,.b [(14,.b []),(15,.b []),(16,.b [])])]),(14,.b [(15,.b [(16,.b [(17,.c 4 9 9 14)]),(17,.b [(16,.c 4 9 9 14)])]),(16,.b [(15,.b [(17,.c 4 9 9 14)]),(17,.b [(15,.c 4 9 9 14)])]),(17,.b [(15,.b [(16,.c 4 9 9 14)]),(16,.b [(15,.c 4 9 9 14)])])]),(15,.b [(14,.b [(16,.b [(17,.c 4 9 9 15)]),(17,.b [(16,.c 4 9 9 15)])]),(16,.b [(14,.b [(17,.c 4 9 9 15)]),(17,.b [])]),(17,.b [(14,.b [(16,.c 4 9 9 15)]),(16,.b [])])]),(16,.b [(14,.b [(15,.b [(17,.c 4 9 9 16)]),(17,.b [(15,.c 4 9 9 16)])]),(15,.b [(14,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(17,.b [(14,.b [(15,.c 4 9 9 16)]),(15,.b [])])]),(17,.b [(14,.b [(15,.b [(16,.c 4 9 9 17)]),(16,.b [(15,.c 4 9 9 17)])]),(15,.b [(14,.b [(16,.c 4 9 9 17)]),(16,.b [])]),(16,.b [(14,.b [(15,.c 4 9 9 17)]),(15,.b [])])])]),(9,z471),(10,.b [(9,z571),(11,z572),(12,z573),(14,z37),(15,.b [(12,s2 0x92a446491124),(14,z318),(16,s1 0x946248898588),(17,z70)]),(16,.b [(12,s2 0x92a446491124),(14,s2 0x946118498588),(15,z574),(17,z575)])]),(11,.b [(9,z76),(10,s0 0x626666492118),(12,z313),(14,z37),(15,.b [(12,z378),(14,z568),(16,s1 0x946248898588),(17,.b [(14,s0 0x492a649891124),(16,s0 0x492a619891124)])]),(16,.b [(12,z378),(14,.b [(15,s0 0x4626626492118),(17,z576)]),(15,.b [(14,s1 0x226266192518),(17,s0 0xa92a119844524)]),(17,z569)])]),(12,z183),(14,z111),(15,.b [(9,z76),(10,.b [(12,z567),(14,s0 0x2626646612118),(16,z181),(17,z77)]),(11,.b [(12,z577),(14,z472),(16,z181),(17,.b [(14,s0 0xa92a186444524),(16,s0 0x492a626491124)])]),(12,z573),(14,s0 0x626649992118),(16,z269)]),(16,.b [(9,z76),(10,.b [(12,z567),(14,s1 0x98a224864584),(15,s0 0x292a619911124),(17,s0 0x292a499911124)]),(11,.b [(12,z577),(14,.b [(15,s0 0x492a626491124),(17,z379)]),(15,.b [(14,s1 0x192a226184524),(17,s0 0x592a226484524)]),(17,z316)]),(12,z573),(14,z37),(15,z564)]),(17,z375)]),(14,.b [(6,.b [(12,.b [(13,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 4 9 9 12)]),(17,.b [(16,.c 4 9 9 12)])]),(16,.b [(15,.b [(17,.c 4 9 9 12)]),(17,.b [])]),(17,.b [(15,.b [(16,.c 4 9 9 12)]),(16,.b [])])]),(13,.b [(15,.b [(16,.b [(17,.c 4 9 9 13)]),(17,.b [(16,.c 4 9 9 13)])]),(16,.b [(15,.b [(17,.c 4 9 9 13)]),(17,.b [(15,.c 4 9 9 13)])]),(17,.b [(15,.b [(16,.c 4 9 9 13)]),(16,.b [(15,.c 4 9 9 13)])])]),(15,.b [(13,.b [(16,.b [(17,.c 4 9 9 15)]),(17,.b [(16,.c 4 9 9 15)])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(16,.b [(13,.b [(15,.b [(17,.c 4 9 9 16)]),(17,.b [(15,.c 4 9 9 16)])]),(15,.b [(17,.b [])]),(17,.b [(15,.b [])])]),(17,.b [(13,.b [(15,.b [(16,.c 4 9 9 17)]),(16,.b [(15,.c 4 9 9 17)])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])])]),(9,z471),(10,.b [(9,z571),(11,z572),(12,.b [(13,z221),(15,s2 0x92a464491124),(16,.b [(15,s1 0x992a218484524),(17,s0 0xa626466112118)]),(17,z70)]),(13,s1 0x92a224884524),(15,z578),(16,.b [(12,.b [(15,s0 0xa626619112118),(17,s0 0x892a466491124)]),(13,s2 0x192a118484524),(15,z574),(17,z575)])]),(11,.b [(9,z76),(10,s0 0x626666492118),(12,z313),(13,s1 0x92a224884524),(15,z578),(16,.b [(12,z378),(13,.b [(15,s0 0x4626626492118),(17,z576)]),(15,.b [(13,s1 0x226266192518),(17,s0 0xa92a119844524)]),(17,z569)])]),(12,.b [(9,z76),(10,.b [(13,s0 0x292a664911124),(15,s1 0x292a218844524),(16,.b [(15,s1 0x998a212124584),(17,z579)]),(17,z77)]),(11,z558),(13,z559),(15,z578),(16,.b [(13,s2 0x198a112124584),(15,.b [(13,s0 0x6626618612118),(17,s0 0xa806119918598)]),(17,z569)])]),(13,z161),(15,z85),(16,.b [(9,z76),(10,.b [(12,.b [(15,s0 0xa92a619111124),(17,z580)]),(13,s1 0x292a224844524),(15,s0 0x292a619911124),(17,s0 0x292a499911124)]),(11,.b [(12,z577),(13,.b [(15,s0 0x492a626491124),(17,z379)]),(15,.b [(13,s1 0x192a226184524),(17,s0 0x592a226484524)]),(17,z316)]),(12,.b [(13,s1 0x2946221218588),(15,.b [(13,s0 0x692a618611124),(17,z272)]),(17,z316)]),(13,s1 0x92a224884524),(15,z564)]),(17,z375)]),(15,.b [(6,.b [(12,.b [(13,.b [(14,.b []),(16,.b [(17,.c 4 5 9 12)]),(17,.b [])]),(14,.b [(16,.b [(17,.c 4 9 9 12)]),(17,.b [(16,.c 4 9 9 12)])]),(16,.b [(14,.b [(17,.c 4 9 9 12)]),(17,.b [])]),(17,.b [(14,.b [(16,.c 4 9 9 12)]),(16,.b [])])]),(13,.b [(14,.b [(16,.b [(17,.c 4 9 9 13)]),(17,.b [(16,.c 4 9 9 13)])]),(16,.b [(14,.b [(17,.c 4 9 9 13)]),(17,.b [])]),(17,.b [(14,.b [(16,.c 4 9 9 13)]),(16,.b [])])]),(14,.b [(13,.b [(16,.b [(17,.c 4 9 9 14)]),(17,.b [(16,.c 4 9 9 14)])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(16,.b [(13,.b [(14,.b [(17,.c 4 9 9 16)]),(17,.b [])]),(14,.b [(17,.b [])]),(17,.b [(14,.b [])])]),(17,.b [(13,.b [(14,.b [(16,.c 4 9 9 17)]),(16,.b [])]),(14,.b [(16,.b [])]),(16,.b [(14,.b [])])])]),(9,z471),(10,.b [(9,z571),(11,z572),(12,.b [(13,z221),(14,s2 0x92a464491124),(16,s2 0x946184498588),(17,z70)]),(13,.b [(12,z221),(14,z570),(16,s2 0x946184498588),(17,z70)]),(14,z578),(16,z33)]),(11,.b [(9,z76),(10,s0 0x626666492118),(12,z313),(13,.b [(12,z317),(14,z570),(16,.b [(14,s0 0x492a661891124),(17,z576)]),(17,.b [(14,s0 0x492a661891124),(16,s1 0x626662192118)])]),(14,z578),(16,z33)]),(12,.b [(9,z76),(10,.b [(13,s0 0x292a664911124),(14,z565),(16,s1 0x98a248864584),(17,z77)]),(11,z558),(13,z559),(14,z578),(16,z33)]),(13,.b [(9,z76),(10,.b [(12,z581),(14,z565),(16,s1 0x98a248864584),(17,z77)]),(11,.b [(12,z577),(14,z271),(16,.b [(14,z582),(17,z379)]),(17,.b [(14,z582),(16,s1 0x92a662191124)])]),(12,s0 0x626664992118),(14,z314),(16,z33)]),(14,z112),(16,z58),(17,z375)]),(16,.b [(6,.b [(12,.b [(13,.b [(14,.b []),(15,.b [(17,.c 4 5 9 12)]),(17,.b [])]),(14,.b [(15,.b [(17,.c 4 7 9 12)]),(17,.b [])]),(15,.b [(14,.b [(17,.c 4 7 9 12)]),(17,.b [])]),(17,.b [(14,.b []),(15,.b [])])]),(13,.b [(14,.b [(15,.b [(17,.c 4 7 9 13)]),(17,.b [(15,.c 4 7 9 13)])]),(15,.b [(14,.b [(17,.c 4 7 9 13)]),(17,.b [])]),(17,.b [(14,.b [(15,.c 4 7 9 13)]),(15,.b [])])]),(14,.b [(13,.b [(15,.b [(17,.c 4 7 9 14)]),(17,.b [(15,.c 4 7 9 14)])]),(15,.b [(17,.b [])]),(17,.b [(15,.b [])])]),(15,.b [(13,.b [(14,.b [(17,.c 4 7 9 15)]),(17,.b [])]),(14,.b [(17,.b [])]),(17,.b [(14,.b [])])]),(17,.b [(13,.b [(14,.b [(15,.c 4 7 10 13)]),(15,.b [])]),(14,.b [(15,.b [])]),(15,.b [(14,.b [])])])]),(9,z471),(10,.b [(9,z571),(11,z572),(12,.b [(13,z221),(14,.b [(15,s0 0xa626646112118),(17,z561)]),(15,s2 0x192a184484524),(17,z70)]),(13,.b [(12,z221),(14,z570),(15,s2 0x192a184484524),(17,z70)]),(14,.b [(12,.b [(15,s0 0x892a646491124),(17,s0 0xa226199112518)]),(13,s0 0x2626661912118),(15,z318),(17,z70)]),(15,s1 0x92a248884524)]),(11,.b [(9,z76),(10,s0 0x626666492118),(12,z313),(13,.b [(12,z317),(14,z570),(15,.b [(14,s0 0x492a661891124),(17,z576)]),(17,.b [(14,s0 0x492a661891124),(15,s1 0x626662192118)])]),(14,.b [(12,z378),(13,.b [(15,s1 0xa92a244844524),(17,s0 0xa92a191844524)]),(15,s1 0x2946212218588),(17,.b [(13,s0 0xa92a191844524),(15,s0 0x6806186618598)])]),(15,s1 0x92a248884524)]),(12,.b [(9,z76),(10,.b [(13,s0 0x292a664911124),(14,.b [(15,z222),(17,z470)]),(15,s1 0x292a248844524),(17,z77)]),(11,z558),(13,z559),(14,.b [(13,s2 0x198a112124584),(15,s1 0x2946212218588),(17,.b [(13,s0 0x6226198612518),(15,s0 0x6806186618598)])]),(15,s1 0x92a248884524)]),(13,.b [(9,z76),(10,.b [(12,z581),(14,z271),(15,s1 0x292a248844524),(17,z77)]),(11,.b [(12,z577),(14,z271),(15,.b [(14,z582),(17,z379)]),(17,.b [(14,z582),(15,s1 0x92a662191124)])]),(12,s0 0x626664992118),(14,z314),(15,s1 0x92a248884524)]),(14,.b [(9,z76),(10,.b [(12,.b [(15,z583),(17,s0 0xa806199118598)]),(13,s0 0x292a661911124),(15,s0 0x292a649911124),(17,z77)]),(11,.b [(12,z577),(13,.b [(15,s1 0x192a262184524),(17,s0 0x592a262484524)]),(15,z566),(17,.b [(13,z582),(15,s0 0x6226186612518)])]),(12,.b [(13,s1 0x2946221218588),(15,z566),(17,.b [(13,s0 0x6226192612518),(15,s0 0x6226186612518)])]),(13,z562),(15,z563)]),(15,z86),(17,z375)]),(17,.b [(6,.b [(12,.b [(13,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 9 12)]),(16,.b [])]),(15,.b [(14,.b [(16,.c 3 9 9 12)]),(16,.b [])]),(16,.b [(14,.b []),(15,.b [])])]),(13,.b [(14,.b [(15,.b [(16,.c 3 9 9 13)]),(16,.b [(15,.c 3 9 9 13)])]),(15,.b [(14,.b [(16,.c 3 9 9 13)]),(16,.b [])]),(16,.b [(14,.b [(15,.c 3 9 9 13)]),(15,.b [])])]),(14,.b [(13,.b [(15,.b [(16,.c 3 9 9 14)]),(16,.b [(15,.c 3 9 9 14)])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])]),(15,.b [(13,.b [(14,.b [(16,.c 3 9 9 15)]),(16,.b [])]),(14,.b [(16,.b [])]),(16,.b [(14,.b [])])]),(16,.b [(13,.b [(14,.b [(15,.c 3 9 9 16)]),(15,.b [])]),(14,.b [(15,.b [])]),(15,.b [(14,.b [])])])]),(9,s1 0x226622212118),(10,.b [(9,z571),(11,z572),(12,.b [(13,s0 0x198a198624584),(14,.b [(15,s0 0x598a189224584),(16,s1 0x198a188624584)]),(15,.b [(14,s0 0x598a189224584),(16,s0 0x692a619211124)]),(16,s2 0x92a644491124)]),(13,.b [(12,z221),(14,s1 0x92a624891124),(15,.b [(14,s0 0x492a661891124),(16,s1 0x2626648912118)]),(16,s2 0x92a644491124)]),(14,.b [(12,.b [(15,s0 0x598a186224584),(16,s2 0x492a611891124)]),(13,s0 0x198a192624584),(15,s0 0x198a186624584),(16,s2 0x92a644491124)]),(15,.b [(12,.b [(14,s0 0x492a649891124),(16,s0 0x492a619891124)]),(13,.b [(14,s0 0x492a649891124),(16,s0 0x492a619891124)]),(14,z318),(16,s1 0x92a648891124)]),(16,s1 0x98a122224584)]),(11,.b [(9,s1 0x92a622211124),(10,z473),(12,z584),(13,.b [(12,s1 0x92a621891124),(14,s1 0x92a624891124),(15,.b [(14,z585),(16,s1 0x626662192118)]),(16,.b [(14,z585),(15,s1 0x626662192118)])]),(14,.b [(12,s1 0x626622492118),(13,.b [(15,.b [(16,.k 31 786529 1572624 132208068)]),(16,s1 0x98a186264584)]),(15,z586),(16,.b [(13,z585),(15,s1 0x98a192264584)])]),(15,.b [(12,s1 0x626622492118),(13,.b [(14,s0 0x492a649891124),(16,s0 0x898a119864584)]),(14,s1 0x92a618891124),(16,s1 0x92a648891124)]),(16,s1 0x98a122224584)]),(12,.b [(9,s1 0x92a622211124),(10,.b [(13,s0 0x198a198924584),(14,.b [(15,z222),(16,s1 0x198a188924584)]),(15,.b [(14,s0 0x998a186124584),(16,s0 0x998a126124584)]),(16,s1 0x98a188864584)]),(11,z558),(13,z559),(14,.b [(13,s1 0x2626621212118),(15,z586),(16,.b [(13,s1 0x98a186264584),(15,s1 0x98a192264584)])]),(15,.b [(13,s1 0x2626621212118),(14,s1 0x92a618891124),(16,s1 0x92a648891124)]),(16,s1 0x98a122224584)]),(13,.b [(9,s1 0x92a622211124),(10,.b [(12,s0 0x198a198924584),(14,s1 0x626624892118),(15,.b [(14,z587),(16,s1 0x198a188924584)]),(16,s1 0x98a188864584)]),(11,.b [(12,s1 0x92a622491124),(14,s1 0x626624892118),(15,.b [(14,z587),(16,s1 0x998a122124584)]),(16,.b [(14,z587),(15,s1 0x92a662191124)])]),(12,z588),(14,z589),(15,.b [(12,s1 0x626621892118),(14,s1 0x92a618891124),(16,s1 0x92a648891124)]),(16,s1 0x98a122224584)]),(14,.b [(9,s1 0x92a622211124),(10,.b [(12,.b [(15,s0 0x498a189864584),(16,s1 0x898a122464584)]),(13,s0 0x292a661911124),(15,s0 0x198a189924584),(16,s1 0x98a188864584)]),(11,.b [(12,s1 0x92a622491124),(13,.b [(15,.b [(16,.k 31 786529 1572624 132208068)]),(16,s1 0x998a122124584)]),(15,z380),(16,.b [(13,z582),(15,s1 0x92a662191124)])]),(12,.b [(13,s1 0x292a621211124),(15,z380),(16,.b [(13,s1 0x98a189264584),(15,s2 0x92a661191124)])]),(13,z562),(15,z563),(16,s1 0x98a122224584)]),(15,.b [(9,s1 0x92a622211124),(10,.b [(12,.b [(14,s0 0x498a189864584),(16,s0 0x898a126464584)]),(13,.b [(14,s0 0x498a189864584),(16,s0 0x898a126464584)]),(14,s0 0x198a189924584),(16,s1 0x98a188864584)]),(11,.b [(12,s1 0x92a622491124),(13,.b [(14,s0 0x898a186464584),(16,s0 0x898a126464584)]),(14,s1 0x626618892118),(16,s1 0x626648892118)]),(12,.b [(13,s1 0x292a621211124),(14,s1 0x626618892118),(16,s1 0x626648892118)]),(13,.b [(12,s1 0x92a621891124),(14,s1 0x92a624891124),(16,s1 0x626648892118)]),(14,z590),(16,z591)]),(16,z78)])]
def t_7_9 : PNode := .b [(6,z381),(8,z382),(10,.b [(6,s1 0x226222248518),(8,z474),(11,z270),(12,.b [(11,s1 0x6222662598),(13,s1 0xa26221248518),(14,.b [(11,z475),(13,z3),(15,z28),(16,.b [(15,s2 0x498a184864584),(17,s1 0x1406622662198)]),(17,z0)]),(15,.b [(11,z475),(13,.b [(14,s0 0x598a648861184),(16,s0 0x598a618861184),(17,s0 0x6146264892588)]),(14,z565),(16,z1),(17,z0)]),(16,.b [(11,z475),(13,.b [(14,s2 0x598a448861184),(15,s0 0x6546624892188),(17,s0 0x6146264892588)]),(14,.b [(15,s1 0x1006262662598),(17,s1 0x1406622662198)]),(15,z1),(17,z0)])]),(13,.b [(11,.b [(12,z4),(14,s0 0x198a662461184),(15,.b [(16,s0 0x6546618892188),(17,s0 0x898a198464584)]),(16,.b [(15,s0 0x998a618461184),(17,s0 0x898a198464584)]),(17,z0)]),(12,s1 0xa26221248518),(14,z592),(15,.b [(11,z274),(12,z315),(14,z565),(16,z1),(17,z0)]),(16,.b [(11,z274),(12,z315),(14,z271),(15,z1),(17,z0)])]),(14,.b [(11,.b [(12,z4),(13,s0 0x198a662461184),(15,s0 0x2546649892188),(16,.b [(15,z125),(17,s0 0x9406499262198)]),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,.b [(16,z125),(17,s0 0x692a249244524)]),(16,.b [(15,z125),(17,s0 0xa406466192198)]),(17,z0)]),(13,z592),(15,s1 0xa26212248518),(16,.b [(11,z274),(12,.b [(15,z125),(17,z137)]),(13,s2 0x198a448461184),(15,z1),(17,z0)])]),(15,.b [(11,.b [(12,z4),(13,.b [(16,s0 0x6546624892188),(17,s0 0x9006198662598)]),(14,z472),(16,s0 0x198a626461184),(17,z0)]),(12,.b [(11,z4),(13,z32),(14,z472),(16,z181),(17,z0)]),(13,.b [(11,z274),(12,z567),(14,z3),(16,z181),(17,z0)]),(14,s1 0xa26212248518),(16,s1 0x6262262598)]),(16,.b [(11,.b [(12,z4),(13,.b [(15,s0 0x998a618461184),(17,s0 0x998a498461184)]),(14,.b [(15,s0 0x9406649262198),(17,s0 0x4806266198598)]),(15,s0 0x198a626461184),(17,z383)]),(12,.b [(11,z4),(13,z32),(14,.b [(15,s0 0xa406646192198),(17,z561)]),(15,z593),(17,z0)]),(13,.b [(11,z274),(12,z567),(14,z3),(15,z593),(17,z0)]),(14,.b [(11,z274),(12,.b [(15,s0 0xa406649192198),(17,z137)]),(13,z3),(15,z28),(17,z0)]),(15,s1 0x6262262598)]),(17,s1 0x6622262198)]),(11,.b [(6,.b [(12,z43),(13,.b [(14,s0 0x1946661892188),(15,.b [(16,s0 0x6546618862188),(17,s0 0x8626198648518)]),(16,.b [(15,s0 0x5946624892188),(17,s0 0x8626198648518)]),(17,z79)]),(14,.b [(13,s0 0x2546661862188),(15,s0 0x2546649862188),(16,.b [(15,s0 0x8546649262188),(17,s1 0x8626188648518)]),(17,z79)]),(15,.b [(13,.b [(16,z40),(17,s0 0x9226198618518)]),(14,s0 0x1946649892188),(16,s0 0x1946619892188),(17,z79)]),(16,.b [(13,.b [(15,z40),(17,z319)]),(14,.b [(15,z40),(17,z319)]),(15,s0 0x2546619862188),(17,s0 0x2546499862188)]),(17,s0 0x626266648518)]),(8,z474),(10,z184),(12,z182),(13,.b [(10,z17),(12,z36),(14,.b [(12,z223),(15,z28),(16,.b [(15,s0 0x998a612461184),(17,z587)]),(17,s0 0x292a192644524)]),(15,.b [(12,z315),(14,z568),(16,z1),(17,z0)]),(16,.b [(12,z315),(14,z271),(15,z1),(17,z0)])]),(14,.b [(10,z17),(12,z36),(13,.b [(12,s0 0x298a661191184),(15,.b [(16,s0 0x6626612612118),(17,s0 0x9146189862588)]),(16,.b [(15,s1 0x8a26244918518),(17,z377)]),(17,z0)]),(15,.b [(12,s0 0x298a649191184),(13,s2 0x198a448461184),(16,z1),(17,s0 0x1a26246648518)]),(16,.b [(12,z138),(13,s2 0x198a448461184),(15,z1),(17,z0)])]),(15,.b [(10,z17),(12,z36),(13,.b [(12,z317),(14,z3),(16,z181),(17,z0)]),(14,.b [(12,s1 0x2226218612518),(13,z3),(16,z181),(17,s0 0x292a186644524)]),(16,.b [(12,z56),(13,.b [(14,s0 0x6546621892188),(17,s0 0x898a126464584)]),(14,z472),(17,s0 0x292a126644524)])]),(16,.b [(10,z17),(12,z36),(13,.b [(12,z317),(14,z3),(15,z593),(17,z0)]),(14,.b [(12,z138),(13,z3),(15,z28),(17,z0)]),(15,.b [(12,s0 0x298a619191184),(13,.b [(14,s0 0x998a612461184),(17,s0 0x4946219898588)]),(14,z568),(17,z0)])]),(17,.b [(10,z185),(12,z36),(13,.b [(12,z384),(14,z3),(15,.b [(14,s0 0x6146249892588),(16,s0 0x6146219892588)]),(16,z594)]),(14,.b [(12,z13),(13,s0 0x1a26192648518),(15,z275),(16,z594)]),(15,.b [(12,z13),(13,.b [(14,s0 0x898a246464584),(16,s0 0x4946219898588)]),(14,z275),(16,z1)]),(16,.b [(12,z13),(13,.b [(14,s0 0x6146261892588),(15,s0 0x4a26126618518)]),(14,.b [(13,s0 0x9146261862588),(15,s0 0x9146249862588)]),(15,s0 0x1a26126648518)])])]),(12,.b [(6,.b [(11,z43),(13,s0 0x946664992188),(14,.b [(13,z595),(15,.b [(16,s1 0x626262648518),(17,s0 0x6626249848518)]),(16,.b [(15,s0 0x8946646192188),(17,s1 0xa626122448518)]),(17,z79)]),(15,.b [(13,z595),(14,.b [(16,z40),(17,s0 0xa626186448518)]),(16,.b [(14,s0 0x8946646192188),(17,s0 0xa626126448518)]),(17,z79)]),(16,.b [(13,z595),(14,.b [(15,z40),(17,s0 0x8946466192188)]),(15,.b [(14,s1 0xa626212448518),(17,s0 0x8946466192188)]),(17,z79)]),(17,s0 0x626266648518)]),(8,z474),(10,z184),(11,z159),(13,z160),(14,.b [(10,z17),(11,z36),(13,.b [(11,s0 0x198a661261184),(15,s0 0x2546648992188),(16,.b [(15,s1 0x98a261264584),(17,z377)]),(17,z0)]),(15,.b [(11,s0 0x198a649261184),(13,s0 0x198a648661184),(16,z1),(17,s0 0x1a26246648518)]),(16,.b [(11,z138),(13,s2 0x198a448461184),(15,z1),(17,z0)])]),(15,.b [(10,z17),(11,z36),(13,.b [(11,z138),(14,z3),(16,z596),(17,z0)]),(14,.b [(11,s1 0xa26212618518),(13,z3),(16,z181),(17,s0 0x292a186644524)]),(16,.b [(11,z56),(13,s0 0x2546624992188),(14,z472),(17,s0 0x292a126644524)])]),(16,.b [(10,z17),(11,z36),(13,.b [(11,z138),(14,z3),(15,z596),(17,s0 0x2546498992188)]),(14,.b [(11,z138),(13,z3),(15,z28),(17,z0)]),(15,.b [(11,s0 0x198a619261184),(13,s0 0x198a618661184),(14,z568),(17,z0)])]),(17,.b [(10,z385),(11,z320),(13,z386),(14,.b [(11,z13),(13,z80),(15,z275),(16,z594)]),(15,.b [(11,z13),(13,z80),(14,z275),(16,z1)]),(16,.b [(11,z13),(13,z80),(14,.b [(13,s0 0x6226192612518),(15,s0 0x6226186612518)]),(15,s0 0x1a26126648518)])])]),(13,.b [(6,.b [(11,.b [(14,s0 0x1946662492188),(15,.b [(16,s0 0x6546618862188),(17,z476)]),(16,.b [(15,s0 0x9946618492188),(17,s0 0x9946498492188)]),(17,z79)]),(12,.b [(14,s1 0x626226248518),(15,.b [(14,z387),(16,s0 0x6546618862188),(17,z476)]),(16,.b [(14,z387),(15,s0 0x9946618492188),(17,s0 0x9946498492188)]),(17,z79)]),(14,z44),(15,.b [(14,s1 0x626226248518),(16,.b [(14,s0 0x9946612492188),(17,s0 0xa626126448518)]),(17,z79)]),(16,.b [(14,s1 0x626226248518),(15,.b [(14,s0 0xa546612462188),(17,s0 0x6626219848518)]),(17,z79)]),(17,s0 0x626266648518)]),(8,z474),(10,z184),(11,.b [(10,z17),(12,z139),(14,z37),(15,.b [(12,z378),(14,z568),(16,z1),(17,z0)]),(16,.b [(12,z378),(14,z140),(15,z1),(17,z0)])]),(12,z183),(14,z111),(15,.b [(10,z17),(11,.b [(12,z4),(14,z472),(16,z181),(17,z0)]),(12,z139),(14,z37),(16,.b [(11,.b [(14,s0 0x6546622492188),(17,s0 0xa92a126444524)]),(12,s1 0x2226249212518),(14,z59),(17,s0 0x292a126644524)])]),(16,.b [(10,z17),(11,.b [(12,z4),(14,z140),(15,z593),(17,z0)]),(12,z139),(14,z37),(15,.b [(11,.b [(14,s0 0x998a611861184),(17,z477)]),(12,s1 0x806249898598),(14,z388),(17,z0)])]),(17,.b [(10,z385),(11,.b [(12,z4),(14,z15),(15,.b [(14,s0 0xa92a246444524),(16,z272)]),(16,z594)]),(12,z386),(14,z37),(15,.b [(11,.b [(14,s0 0xa92a246444524),(16,z477)]),(12,s1 0x2626489212118),(14,z275),(16,z1)]),(16,.b [(11,.b [(14,s0 0x6146262492588),(15,s0 0x4a26126618518)]),(12,s1 0x2226189212518),(14,z15),(15,s0 0x1a26126648518)])])]),(14,.b [(6,.b [(11,.b [(13,s0 0x2546661862188),(15,s0 0x2546649862188),(16,.b [(15,s0 0x8546649262188),(17,z476)]),(17,z79)]),(12,.b [(13,s1 0x626226248518),(15,s1 0x2626218848518),(16,.b [(15,s0 0x8946649192188),(17,z476)]),(17,z79)]),(13,z44),(15,s0 0x946649992188),(16,.b [(13,s1 0x626226248518),(15,s1 0x2626218848518),(17,z79)]),(17,s0 0x626266648518)]),(8,z474),(10,z184),(11,.b [(10,z17),(12,.b [(13,z223),(15,s2 0x1146121862588),(16,.b [(13,s1 0x9146221862588),(15,s1 0x9a26218448518),(17,s0 0xa626466112118)]),(17,s0 0x292a199244524)]),(13,z37),(15,.b [(12,s0 0x198a646261184),(13,z140),(16,z1),(17,z0)]),(16,.b [(12,z378),(13,z140),(15,z1),(17,z0)])]),(12,.b [(10,z17),(11,.b [(13,z223),(15,z597),(16,.b [(13,s1 0x9a26224448518),(15,z224),(17,z579)]),(17,z0)]),(13,z37),(15,.b [(11,s0 0x198a646261184),(13,z478),(16,z1),(17,z0)]),(16,.b [(11,z475),(13,z140),(15,z1),(17,z0)])]),(13,z161),(15,z85),(16,.b [(10,z17),(11,.b [(12,z4),(13,z140),(15,z593),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,z593),(17,z0)]),(13,z37),(15,.b [(11,.b [(13,s0 0x998a611861184),(17,s0 0x9546489862188)]),(12,.b [(13,s0 0x692a618611124),(17,z477)]),(13,s0 0x198a612661184),(17,s0 0x2546489992188)])]),(17,.b [(10,z385),(11,.b [(12,z4),(13,z15),(15,z90),(16,z594)]),(12,.b [(11,s0 0x1a26199248518),(13,z384),(15,z90),(16,z594)]),(13,z321),(15,z322),(16,.b [(11,.b [(13,s0 0x9146261862588),(15,s0 0x9146249862588)]),(12,.b [(13,s0 0x6226198612518),(15,s0 0x4a26126618518)]),(13,z15),(15,z90)])])]),(15,.b [(6,.b [(11,.b [(13,.b [(16,z40),(17,s0 0x9226198618518)]),(14,.b [(16,z40),(17,z476)]),(16,s0 0x1946626492188),(17,z79)]),(12,.b [(13,.b [(14,.b []),(16,z40),(17,z476)]),(14,.b [(16,z40),(17,z476)]),(16,z598),(17,z79)]),(13,.b [(14,.b [(16,s0 0x5946621892188),(17,s0 0xa626192448518)]),(16,z598),(17,z79)]),(14,.b [(13,.b [(16,s0 0x6546621862188),(17,s0 0x6626261848518)]),(16,z598),(17,z79)]),(16,z39),(17,s0 0x626266648518)]),(8,z474),(10,z184),(11,.b [(10,z17),(12,.b [(13,z32),(14,s0 0x198a649261184),(16,s0 0x198a619261184),(17,s0 0x292a199244524)]),(13,.b [(12,z317),(14,z3),(16,z141),(17,z0)]),(14,z162),(16,z33)]),(12,.b [(10,z17),(11,.b [(13,.b [(14,s0 0x6626661212118),(16,s0 0x6546624892188),(17,s0 0x6226264612518)]),(14,z597),(16,z56),(17,z0)]),(13,.b [(11,z475),(14,z478),(16,s1 0xa26261218518),(17,s0 0x1a26264648518)]),(14,z162),(16,z33)]),(13,.b [(10,z17),(11,.b [(12,z4),(14,z271),(16,z141),(17,z0)]),(12,.b [(11,z4),(14,s0 0x198a648661184),(16,s0 0x198a618661184),(17,s0 0x292a198644524)]),(14,z162),(16,z33)]),(14,z112),(16,z58),(17,.b [(10,z385),(11,.b [(12,z4),(13,.b [(14,s0 0x898a246464584),(16,s0 0x4946226498588)]),(14,s1 0x2626492212118),(16,z46)]),(12,.b [(11,s0 0x1a26199248518),(13,z384),(14,s1 0x2626492212118),(16,z46)]),(13,.b [(11,.b [(14,s0 0x8a26191918518),(16,s0 0x6146226492588)]),(12,z384),(14,z3),(16,z46)]),(14,z322),(16,z33)])]),(16,.b [(6,.b [(11,.b [(13,.b [(15,z40),(17,z319)]),(14,.b [(15,z40),(17,z319)]),(15,s0 0x2546619862188),(17,s0 0x2546499862188)]),(12,.b [(13,.b [(14,.b []),(15,z40),(17,s0 0x8946499192188)]),(14,.b [(15,z40),(17,s0 0x8946499192188)]),(15,z598),(17,z79)]),(13,.b [(14,.b [(15,s0 0xa546612462188),(17,s0 0xa546492462188)]),(15,z598),(17,z79)]),(14,.b [(13,.b [(15,s0 0x6546621862188),(17,s0 0x9946492492188)]),(15,z598),(17,z79)]),(15,z39),(17,z599)]),(8,z474),(10,z184),(11,.b [(10,z17),(12,.b [(13,z32),(14,.b [(13,s1 0x9146221862588),(15,s0 0xa626646112118),(17,s0 0x8a26199118518)]),(15,z56),(17,s0 0x292a199244524)]),(13,.b [(12,z317),(14,z3),(15,z141),(17,z0)]),(14,.b [(12,z378),(13,z3),(15,z28),(17,z0)]),(15,z33)]),(12,.b [(10,z17),(11,.b [(13,.b [(14,s0 0x6626661212118),(15,s0 0x9546618862188),(17,s0 0x9546498862188)]),(14,.b [(13,s0 0x9406661862198),(15,z222),(17,s0 0x8a26199118518)]),(15,z56),(17,z479)]),(13,.b [(11,z475),(14,z3),(15,s0 0x2546618992188),(17,s0 0x298a464991184)]),(14,.b [(11,z475),(13,z3),(15,z28),(17,z0)]),(15,z33)]),(13,.b [(10,z17),(11,.b [(12,z4),(14,z271),(15,z141),(17,z0)]),(12,.b [(11,z4),(14,z271),(15,s0 0x2546618992188),(17,s0 0x292a198644524)]),(14,.b [(11,.b [(15,s0 0x6546622492188),(17,s0 0xa92a192444524)]),(12,z315),(15,z59),(17,s0 0x292a192644524)]),(15,z33)]),(14,.b [(10,z17),(11,.b [(12,z4),(13,s2 0x198a448461184),(15,z141),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,z141),(17,z0)]),(13,.b [(11,.b [(15,s0 0x6546622492188),(17,s0 0x998a461861184)]),(12,z317),(15,z59),(17,z276)]),(15,z33)]),(15,z86),(17,z99)]),(17,.b [(6,.b [(11,.b [(13,.b [(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 8 11)]),(16,.b [])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])]),(12,.b [(13,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 8 12)]),(16,.b [])]),(15,.b [(14,.b [(16,.c 3 9 8 12)]),(16,.b [])]),(16,.b [(14,.b []),(15,.b [])])]),(13,.b [(14,.b [(15,.b [(16,.c 3 9 8 13)]),(16,.b [(15,.c 3 9 8 13)])]),(15,.b [(14,.b [(16,.c 3 9 8 13)]),(16,.b [])]),(16,.b [(14,.b [(15,.c 3 9 8 13)]),(15,.b [])])]),(14,.b [(13,.b [(15,.b [(16,.c 3 9 8 14)]),(16,.b [(15,.c 3 9 8 14)])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])]),(15,.b [(13,.b [(14,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(14,.b [(16,.b [])]),(16,.b [(14,.b [])])]),(16,.b [(13,.b [(14,.b [(15,.c 3 9 8 16)]),(15,.b [])]),(14,.b [(15,.b [])]),(15,.b [(14,.b [])])])]),(8,z389),(10,s1 0x6622262198),(11,.b [(10,z473),(12,z584),(13,.b [(12,z13),(14,z3),(15,.b [(14,z585),(16,s0 0x6146219892588)]),(16,.b [(14,z585),(15,s0 0x9146219862588)])]),(14,.b [(12,z13),(13,z3),(15,z28),(16,.b [(13,z585),(15,s0 0x9146219862588)])]),(15,.b [(12,z13),(13,.b [(14,s0 0x6146261892588),(16,s0 0x898a119864584)]),(14,z586),(16,z1)]),(16,z81)]),(12,.b [(10,s1 0x98a488861184),(11,z320),(13,s0 0x946264998588),(14,.b [(11,z13),(13,z80),(15,z28),(16,.b [(13,s1 0x98a186264584),(15,s1 0x98a192264584)])]),(15,.b [(11,z13),(13,z80),(14,z586),(16,z1)]),(16,z81)]),(13,.b [(10,s1 0x98a488861184),(11,.b [(12,z4),(14,z15),(15,.b [(14,z587),(16,s0 0x6406619892198)]),(16,.b [(14,z587),(15,z224)])]),(12,z588),(14,z589),(15,.b [(11,.b [(14,s0 0x6146262492588),(16,s0 0x6406626492198)]),(12,s1 0x2626621212118),(14,z15),(16,z1)]),(16,z81)]),(14,.b [(10,s1 0x98a488861184),(11,.b [(12,z4),(13,z15),(15,z90),(16,.b [(13,s0 0x698a462491184),(15,z224)])]),(12,.b [(11,z4),(13,z15),(15,z90),(16,.b [(13,s1 0x98a189264584),(15,s1 0x9406618862198)])]),(13,z321),(15,s0 0x946249998588),(16,z81)]),(15,.b [(10,s1 0x98a488861184),(11,.b [(12,z4),(13,.b [(14,s0 0x898a186464584),(16,s0 0x898a126464584)]),(14,z380),(16,z46)]),(12,.b [(11,z4),(13,z32),(14,z380),(16,z46)]),(13,.b [(11,.b [(14,s0 0x6406662492198),(16,s0 0x6146226492588)]),(12,s1 0x292a621211124),(14,z3),(16,z46)]),(14,z590),(16,z591)]),(16,z78)])]
def t_7_10 : PNode := .b [(6,z381),(8,z382),(9,.b [(6,s1 0x6222262598),(8,z390),(11,z100),(12,.b [(11,z21),(13,.b [(11,s0 0x192a664861124),(14,z3),(15,.b [(14,s1 0x1946224988588),(16,s0 0x592a624861124),(17,s0 0x492a264864524)]),(16,.b [(14,s1 0x1946224988588),(15,s0 0x592a624861124),(17,s0 0x492a264864524)]),(17,z142)]),(14,.b [(11,z480),(13,z3),(15,z28),(16,.b [(15,s1 0x9946212188588),(17,s1 0x9626488462118)]),(17,z0)]),(15,.b [(11,z480),(13,z277),(14,s1 0x298a212244584),(16,z1),(17,z0)]),(16,.b [(11,z480),(13,z277),(14,.b [(15,s1 0x9226248462518),(17,s1 0x9946122188588)]),(15,z1),(17,z0)])]),(13,.b [(11,z21),(12,s1 0x226221862518),(14,s1 0x226224862518),(15,.b [(11,.b [(16,s0 0x592a618861124),(17,s0 0x5226264862518)]),(12,s2 0x92a112464524),(14,s1 0x298a212244584),(16,z1),(17,z0)]),(16,.b [(11,.b [(15,s0 0x5626624862118),(17,s0 0x5226264862518)]),(12,s2 0x92a112464524),(14,s2 0x92a118464524),(15,z1),(17,z0)])]),(14,.b [(11,z21),(12,.b [(11,z4),(13,z32),(15,s2 0x1946121188588),(16,.b [(15,z125),(17,s0 0xa406466192198)]),(17,z0)]),(13,z592),(15,.b [(11,s0 0x192a649861124),(12,.b [(16,z125),(17,s0 0x698a249244584)]),(13,s2 0x192a448461124),(16,z1),(17,z60)]),(16,.b [(11,.b [(15,z125),(17,z137)]),(12,.b [(15,z125),(17,z137)]),(13,s2 0x192a448461124),(15,z1),(17,z0)])]),(15,.b [(11,z21),(12,.b [(11,z4),(13,z32),(14,s2 0x92a124464524),(16,s2 0x92a184464524),(17,z0)]),(13,.b [(11,.b [(16,s0 0x592a624861124),(17,z137)]),(12,z481),(14,z3),(16,s2 0x92a184464524),(17,z0)]),(14,s1 0x226218862518),(16,s1 0x226248862518)]),(16,.b [(11,z21),(12,.b [(11,z4),(13,z32),(14,.b [(15,s0 0xa406646192198),(17,z561)]),(15,s2 0x192a484461124),(17,z0)]),(13,.b [(11,.b [(15,s0 0x592a624861124),(17,z137)]),(12,z481),(14,z3),(15,s2 0x192a484461124),(17,z0)]),(14,.b [(11,.b [(15,s0 0x9406649262198),(17,z137)]),(12,.b [(15,s0 0xa406649192198),(17,z137)]),(13,z3),(15,z28),(17,z0)]),(15,s1 0x6262262598)]),(17,s1 0x226488862118)]),(11,.b [(6,.b [(12,z43),(13,.b [(12,s1 0x406222662598),(14,s1 0x806224992598),(15,.b [(16,s1 0x2226249918518),(17,s0 0x8406198662598)]),(16,.b [(15,s1 0x406262662598),(17,s0 0x8406198662598)]),(17,z61)]),(14,.b [(12,s1 0x406222662598),(13,s1 0x2226224918518),(15,s1 0x2226218918518),(16,.b [(15,s0 0x8546649262188),(17,s1 0x8406188662598)]),(17,z61)]),(15,.b [(12,s1 0x406222662598),(13,.b [(16,z40),(17,s0 0x6226264918518)]),(14,s1 0x806218992598),(16,s1 0x806248992598),(17,z61)]),(16,.b [(12,s1 0x406222662598),(13,.b [(15,z40),(17,z319)]),(14,.b [(15,z40),(17,z319)]),(15,s1 0x2226248918518),(17,z61)]),(17,z12)]),(8,s2 0x146111248588),(9,z186),(12,z182),(13,.b [(9,z17),(12,s1 0x226221922518),(14,s1 0x226224922518),(15,.b [(12,s2 0x1946112248588),(14,s1 0x298a212184584),(16,z1),(17,z0)]),(16,.b [(12,s2 0x1946112248588),(14,.b [(12,s2 0x698a112184584),(15,z187),(17,z143)]),(15,z1),(17,z0)])]),(14,.b [(9,z17),(12,z36),(13,s1 0x806224988598),(15,s1 0x806218988598),(16,.b [(12,z138),(13,s2 0x1806118648598),(15,z1),(17,z0)])]),(15,.b [(9,z17),(12,z36),(13,.b [(12,s1 0x298a221184584),(14,z3),(16,.b [(12,s0 0x592a624921124),(14,s0 0x592a621921124),(17,z391)]),(17,z0)]),(14,s1 0x226218922518),(16,s1 0x226248922518)]),(16,.b [(9,z17),(12,z36),(13,.b [(12,s1 0x298a221184584),(14,z3),(15,s2 0x1806184648598),(17,z0)]),(14,.b [(12,z138),(13,z3),(15,z28),(17,z0)]),(15,s1 0x806248988598)]),(17,s1 0x226488922118)]),(12,.b [(6,.b [(11,z43),(13,s0 0x946664992188),(14,.b [(13,z595),(15,.b [(16,s1 0x406262662598),(17,s0 0x6626249848518)]),(16,.b [(15,s0 0x8946646192188),(17,s1 0xa626122448518)]),(17,z61)]),(15,.b [(13,z595),(14,.b [(16,z40),(17,s0 0xa626186448518)]),(16,.b [(14,s0 0x8946646192188),(17,s0 0xa626126448518)]),(17,z61)]),(16,.b [(13,z595),(14,.b [(15,z40),(17,s0 0x8946466192188)]),(15,.b [(14,s1 0xa626212448518),(17,s0 0x8946466192188)]),(17,z61)]),(17,z12)]),(8,.b [(9,z17),(11,z323),(13,z392),(14,.b [(13,s0 0x2626661912118),(15,s0 0x2626649912118),(16,.b [(15,z393),(17,z225)]),(17,z70)]),(15,.b [(13,z278),(14,s0 0x192a649921124),(16,z482),(17,z70)]),(16,.b [(13,z278),(14,.b [(15,z40),(17,z324)]),(15,z574),(17,z70)])]),(9,z186),(11,z100),(13,z160),(14,.b [(9,z17),(11,z21),(13,.b [(11,s0 0x198a661261184),(15,s0 0x2546648992188),(16,.b [(15,s0 0x592a621921124),(17,s0 0x492a261924524)]),(17,z0)]),(15,.b [(11,s0 0x198a649261184),(13,s0 0x198a648661184),(16,z1),(17,z0)]),(16,.b [(11,z138),(13,z226),(15,z1),(17,z0)])]),(15,.b [(9,z17),(11,z21),(13,.b [(11,s1 0x298a221184584),(14,z3),(16,z596),(17,z0)]),(14,.b [(11,s0 0x1626649862118),(13,z3),(16,.b [(13,s1 0x1146226262588),(17,z391)]),(17,z0)]),(16,.b [(11,z56),(13,s0 0x2546624992188),(14,.b [(13,s0 0xa626611912118),(17,s0 0x5226249922518)]),(17,z0)])]),(16,.b [(9,z17),(11,z21),(13,.b [(11,s1 0x298a221184584),(14,z3),(15,z596),(17,s0 0x2546498992188)]),(14,.b [(11,z138),(13,z3),(15,z28),(17,z0)]),(15,.b [(11,s0 0x198a619261184),(13,s0 0x198a618661184),(14,.b [(13,z220),(17,z394)]),(17,z0)])]),(17,.b [(9,z385),(11,z395),(13,z386),(14,.b [(11,z13),(13,z80),(15,z28),(16,.b [(13,s0 0xa626461912118),(15,z272)])]),(15,.b [(11,z13),(13,z80),(14,.b [(13,z188),(16,z394)]),(16,z1)]),(16,.b [(11,z13),(13,z80),(14,.b [(13,s0 0xa226191912518),(15,s0 0x5226189922518)]),(15,z1)])])]),(13,.b [(6,.b [(11,.b [(12,.b [(17,.b [])]),(14,z91),(15,.b [(16,s1 0x2226249918518),(17,z92)]),(16,.b [(15,s1 0x8406249262598),(17,z92)]),(17,z61)]),(12,.b [(14,z91),(15,.b [(14,z387),(16,s1 0x2226249918518),(17,z92)]),(16,.b [(14,z387),(15,s1 0x8806249192598),(17,z92)]),(17,z61)]),(14,z44),(15,.b [(12,.b [(14,s1 0x406226662598),(16,s1 0x806249992598),(17,z483)]),(14,z91),(16,.b [(14,s1 0x8806246192598),(17,s0 0xa626126448518)]),(17,z61)]),(16,.b [(12,.b [(14,s1 0x406226662598),(15,s1 0xa226249118518),(17,z483)]),(14,z91),(15,.b [(14,s1 0xa226246118518),(17,s0 0x6626219848518)]),(17,z61)]),(17,z12)]),(8,.b [(9,z17),(11,z323),(12,z392),(14,z44),(15,.b [(12,z278),(14,s0 0x192a649921124),(16,z482),(17,z70)]),(16,.b [(12,z278),(14,s2 0x192a449121124),(15,z574),(17,z70)])]),(9,z186),(11,z100),(12,z183),(14,z111),(15,.b [(9,z17),(11,z21),(12,z139),(14,z37),(16,.b [(11,s0 0x1626619862118),(12,.b [(14,z396),(17,z397)]),(14,z59),(17,z0)])]),(16,.b [(9,z17),(11,z21),(12,z139),(14,z37),(15,.b [(11,s0 0x192a619861124),(12,.b [(14,s1 0xa98a211244584),(17,z394)]),(14,z388),(17,z0)])]),(17,.b [(9,z385),(11,z395),(12,z386),(14,z37),(15,.b [(11,z93),(12,.b [(14,z188),(16,z394)]),(14,z15),(16,z1)]),(16,.b [(11,z93),(12,.b [(14,s1 0x1406626262198),(15,z477)]),(14,z15),(15,z1)])])]),(14,.b [(6,.b [(11,.b [(12,.b [(16,.b []),(17,.b [])]),(13,s1 0x2226224918518),(15,s1 0x2226218918518),(16,.b [(15,s0 0x8546649262188),(17,z92)]),(17,z61)]),(12,.b [(13,s1 0x2626224848518),(15,s1 0x2626218848518),(16,.b [(15,s0 0x8946649192188),(17,z92)]),(17,z61)]),(13,z44),(15,s0 0x946649992188),(16,.b [(12,.b [(15,s1 0xa626218448518),(17,z483)]),(13,s1 0x2626224848518),(15,s1 0x2626218848518),(17,z61)]),(17,z12)]),(8,.b [(9,z17),(11,z323),(12,.b [(13,s0 0x2626664912118),(15,z398),(16,.b [(15,s0 0x992a619121124),(17,s0 0x992a499121124)]),(17,z70)]),(13,z44),(15,z399),(16,.b [(12,.b [(15,s0 0xa626619112118),(17,z324)]),(13,s2 0x806119198598),(15,z574),(17,z70)])]),(9,z186),(11,z100),(12,.b [(9,z17),(11,z21),(13,z37),(15,.b [(11,s0 0x198a646261184),(13,z478),(16,z1),(17,z0)]),(16,.b [(11,.b [(13,s2 0x198a446261184),(15,s0 0xa626619112118),(17,z579)]),(13,z140),(15,z1),(17,z0)])]),(13,z161),(15,z85),(16,.b [(9,z17),(11,z21),(12,.b [(11,z4),(13,z32),(15,z279),(17,z0)]),(13,z37),(15,.b [(11,s0 0x192a619861124),(12,.b [(13,s0 0x592a618921124),(17,z394)]),(13,s0 0x198a612661184),(17,s0 0x2546489992188)])]),(17,.b [(9,z385),(11,z395),(12,.b [(11,z93),(13,z15),(15,z90),(16,.b [(13,s0 0x5626498922118),(15,z272)])]),(13,z321),(15,z322),(16,.b [(11,z93),(12,.b [(13,s0 0x5226198922518),(15,z477)]),(13,z15),(15,z90)])])]),(15,.b [(6,.b [(11,.b [(12,.b [(16,.b [(17,.c 3 5 8 11)]),(17,.b [])]),(13,.b [(16,z40),(17,s0 0x6226264918518)]),(14,.b [(16,z40),(17,z92)]),(16,z94),(17,z61)]),(12,.b [(13,.b [(14,.b []),(16,z40),(17,s0 0x6626264848518)]),(14,.b [(16,z40),(17,z92)]),(16,z94),(17,z61)]),(13,.b [(12,.b [(14,.b []),(16,s1 0x406262662598),(17,z483)]),(14,.b [(16,s1 0x806264992598),(17,s0 0xa626192448518)]),(16,z94),(17,z61)]),(14,.b [(12,.b [(16,s1 0x406262662598),(17,z483)]),(13,.b [(16,s1 0x2226264918518),(17,s0 0x6626261848518)]),(16,z94),(17,z61)]),(16,z39),(17,z12)]),(8,.b [(9,z17),(11,z323),(12,.b [(13,s0 0x2626664912118),(14,z398),(16,s2 0x192a491121124),(17,z70)]),(13,.b [(12,s0 0x192a664921124),(14,s0 0x192a661921124),(16,s2 0x192a491121124),(17,z70)]),(14,z399),(16,z39)]),(9,z186),(11,z100),(12,.b [(9,z17),(11,z21),(13,.b [(11,s0 0x192a664861124),(14,z478),(16,z141),(17,z0)]),(14,z162),(16,z33)]),(13,.b [(9,z17),(11,z21),(12,.b [(11,s0 0x1626664862118),(14,s0 0x198a648661184),(16,s0 0x198a618661184),(17,z0)]),(14,z162),(16,z33)]),(14,z112),(16,z58),(17,.b [(9,z385),(11,z395),(12,.b [(11,z93),(13,z32),(14,.b [(13,z188),(16,s1 0x1406662262198)]),(16,z46)]),(13,.b [(11,z93),(12,.b [(14,z188),(16,s0 0x5946224988588)]),(14,z3),(16,z46)]),(14,z322),(16,z33)])]),(16,.b [(6,.b [(11,.b [(12,.b [(17,.b [])]),(13,.b [(15,z40),(17,z319)]),(14,.b [(15,z40),(17,z319)]),(15,s1 0x2226248918518),(17,z61)]),(12,.b [(13,.b [(14,.b []),(15,z40),(17,s0 0x8946499192188)]),(14,.b [(15,z40),(17,s0 0x8946499192188)]),(15,s1 0x2626248848518),(17,z61)]),(13,.b [(12,.b [(14,.b []),(15,s1 0xa226249118518),(17,z483)]),(14,.b [(15,s1 0xa226246118518),(17,s0 0xa626192448518)]),(15,s1 0x2626248848518),(17,z61)]),(14,.b [(12,.b [(15,s1 0xa626248448518),(17,z483)]),(13,.b [(15,s1 0x2226264918518),(17,s0 0x6626261848518)]),(15,s1 0x2626248848518),(17,z61)]),(15,z39),(17,z599)]),(8,.b [(9,z17),(11,z323),(12,.b [(13,s0 0x2626664912118),(14,.b [(15,s0 0x992a649121124),(17,z561)]),(15,s2 0x806191198598),(17,z70)]),(13,.b [(12,s0 0x192a664921124),(14,s0 0x192a661921124),(15,s2 0x806191198598),(17,z70)]),(14,.b [(12,.b [(15,z393),(17,s0 0xa226199112518)]),(13,s0 0x2626661912118),(15,s0 0x2626649912118),(17,z70)]),(15,z39)]),(9,z186),(11,z100),(12,.b [(9,z17),(11,z21),(13,.b [(11,s0 0x192a664861124),(14,z3),(15,s0 0x2546618992188),(17,s0 0x298a464991184)]),(14,.b [(11,.b [(13,s0 0xa626661112118),(15,z222),(17,s0 0xa226199112518)]),(13,z3),(15,z28),(17,z0)]),(15,z33)]),(13,.b [(9,z17),(11,z21),(12,.b [(11,s0 0x1626664862118),(14,.b [(15,s0 0xa626644912118),(17,z143)]),(15,s0 0x2546618992188),(17,s0 0x2546498992188)]),(14,.b [(11,s0 0x1626661862118),(12,.b [(15,s1 0x9946212248588),(17,s0 0x5226264922518)]),(15,z59),(17,z0)]),(15,z33)]),(14,.b [(9,z17),(11,z21),(12,.b [(11,z4),(13,z32),(15,z141),(17,z0)]),(13,.b [(11,s0 0x192a661861124),(12,.b [(15,s1 0x92a261864524),(17,s0 0x492a261924524)]),(15,z59),(17,z276)]),(15,z33)]),(15,z86),(17,z99)]),(17,.b [(6,.b [(11,.b [(12,.b [(16,.b [])]),(13,.b [(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 8 11)]),(16,.b [])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])]),(12,.b [(13,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 8 12)]),(16,.b [])]),(15,.b [(14,.b [(16,.c 3 9 8 12)]),(16,.b [])]),(16,.b [(14,.b []),(15,.b [])])]),(13,.b [(12,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 8 13)]),(16,.b [(15,.c 3 9 8 13)])]),(15,.b [(14,.b [(16,.c 3 9 8 13)]),(16,.b [])]),(16,.b [(14,.b [(15,.c 3 9 8 13)]),(15,.b [])])]),(14,.b [(12,.b [(15,.b [(16,.c 3 9 8 14)]),(16,.b [])]),(13,.b [(15,.b [(16,.c 3 9 8 14)]),(16,.b [(15,.c 3 9 8 14)])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])]),(15,.b [(12,.b [(14,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(13,.b [(14,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(14,.b [(16,.b [])]),(16,.b [(14,.b [])])]),(16,.b [(12,.b [(14,.b []),(15,.b [])]),(13,.b [(14,.b [(15,.c 3 9 8 16)]),(15,.b [])]),(14,.b [(15,.b [])]),(15,.b [(14,.b [])])])]),(8,z389),(9,s1 0x6622262198),(11,s1 0x226622122118),(12,.b [(9,z17),(11,z320),(13,s0 0x946264998588),(14,.b [(11,z13),(13,z80),(15,z28),(16,.b [(13,s1 0x98a186264584),(15,s1 0x98a192264584)])]),(15,.b [(11,z13),(13,z80),(14,.b [(13,s0 0x592a648921124),(16,s1 0xa98a112244584)]),(16,z1)]),(16,z81)]),(13,.b [(9,z17),(11,s1 0x92a622121124),(12,z588),(14,z589),(15,.b [(11,.b [(12,s1 0x1626621862118),(14,s1 0x192a618861124),(16,s1 0x192a648861124)]),(12,.b [(14,s0 0x592a648921124),(16,s0 0xa98a118644584)]),(14,z15),(16,z1)]),(16,z81)]),(14,.b [(9,z17),(11,s1 0x92a622121124),(12,.b [(11,z4),(13,z15),(15,z90),(16,.b [(13,s1 0x98a189264584),(15,s2 0x298a461191184)])]),(13,z321),(15,s0 0x946249998588),(16,z81)]),(15,.b [(9,z17),(11,s1 0x92a622121124),(12,.b [(11,z4),(13,z32),(14,.b [(13,z400),(16,s1 0x1626648862118)]),(16,z46)]),(13,.b [(11,.b [(12,s1 0x192a621861124),(14,s1 0x192a624861124),(16,s1 0x1626648862118)]),(12,.b [(14,z400),(16,z397)]),(14,z3),(16,z46)]),(14,z590),(16,z591)]),(16,z78)])]
def t_7_11 : PNode := .b [(6,z381),(8,z382),(9,.b [(6,.b [(12,s1 0x226222498518),(13,.b [(14,z29),(15,.b [(16,s0 0x6546618922188),(17,s0 0x4226266198518)]),(16,.b [(15,z325),(17,s0 0x9546498622188)]),(17,s0 0x1226266498518)]),(14,.b [(13,z29),(15,z401),(16,.b [(15,s1 0x9226218498518),(17,s0 0x4226266198518)]),(17,s0 0x1226266498518)]),(15,.b [(13,.b [(16,s0 0x6546624922188),(17,s0 0x4226266198518)]),(14,s1 0x806218992598),(16,z11),(17,s0 0x1226266498518)]),(16,.b [(13,.b [(15,z325),(17,s0 0x9546498622188)]),(14,.b [(15,s1 0x1226262498518),(17,s0 0x4226266198518)]),(15,z11),(17,z227)]),(17,z12)]),(8,z390),(10,z101),(12,z62),(13,.b [(10,z30),(12,z7),(14,.b [(12,s0 0x2626661192118),(15,z28),(16,.b [(15,s0 0x992a612461124),(17,s0 0x892a192464524)]),(17,s0 0x298a192644584)]),(15,.b [(12,s2 0x92a112464524),(14,s2 0x92a118464524),(16,z1),(17,z0)]),(16,.b [(12,s2 0x92a112464524),(14,s2 0x92a118464524),(15,z1),(17,z0)])]),(14,.b [(10,z30),(12,z7),(13,.b [(12,s0 0x292a661191124),(15,.b [(16,z9),(17,s0 0x9146189922588)]),(16,.b [(15,z9),(17,z280)]),(17,z402)]),(15,.b [(12,s0 0x292a649191124),(13,s2 0x192a448461124),(16,z1),(17,z60)]),(16,.b [(12,.b [(13,s2 0x698a448611184),(15,s1 0x9146248922588),(17,s1 0x892a122464524)]),(13,s2 0x192a448461124),(15,z1),(17,z0)])]),(15,.b [(10,z30),(12,z7),(13,.b [(12,.b [(14,s0 0x6626648492118),(16,s0 0x698a624611184),(17,s1 0x292a621191124)]),(14,z3),(16,s2 0x92a184464524),(17,z0)]),(14,.b [(12,s0 0x2626649192118),(13,z3),(16,s2 0x92a184464524),(17,z403)]),(16,.b [(12,s0 0x2626619192118),(13,.b [(14,z9),(17,s0 0x892a126464524)]),(14,s2 0x92a124464524),(17,s0 0x298a126644584)])]),(16,.b [(10,z30),(12,z7),(13,.b [(12,.b [(14,s1 0x298a224644584),(15,s0 0x698a624611184),(17,z228)]),(14,z3),(15,s2 0x192a484461124),(17,z0)]),(14,.b [(12,.b [(13,s1 0x9146224922588),(15,s1 0x892a212464524),(17,s1 0x9546488922188)]),(13,z3),(15,z28),(17,z0)]),(15,.b [(12,s0 0x292a619191124),(13,.b [(14,z189),(17,s1 0x9546488922188)]),(14,.b [(13,s0 0x698a612611184),(17,z404)]),(17,z102)])]),(17,.b [(10,z395),(12,z484),(13,.b [(12,z103),(14,z402),(15,.b [(14,s0 0x9226186462518),(16,z18)]),(16,s2 0x92a244464524)]),(14,.b [(12,z190),(13,z3),(15,z52),(16,s2 0x92a244464524)]),(15,.b [(12,z190),(13,.b [(14,s0 0x892a246464524),(16,s1 0x1946248988588)]),(14,z52),(16,z102)]),(16,.b [(12,z190),(13,.b [(14,z31),(15,s0 0x4a26126498518)]),(14,.b [(13,z31),(15,z485)]),(15,z1)])])]),(10,.b [(6,s1 0x226222188518),(8,.b [(9,z126),(12,z313),(13,.b [(12,z326),(14,z327),(15,.b [(16,z486),(17,z180)]),(16,.b [(15,z486),(17,s0 0x9546498622188)]),(17,z35)]),(14,.b [(12,z328),(13,z29),(15,s2 0x1146124622588),(16,.b [(15,s0 0x8626649192118),(17,z180)]),(17,z35)]),(15,.b [(12,z328),(13,.b [(16,s0 0x598a618921184),(17,s0 0x9146198622588)]),(14,z163),(16,z164),(17,z35)]),(16,.b [(12,z328),(13,.b [(15,z325),(17,s0 0x9146198622588)]),(14,.b [(15,s0 0x4626626192118),(17,z180)]),(15,z11),(17,z35)])]),(9,z229),(12,z62),(13,.b [(9,z30),(12,z7),(14,s2 0x146118612588),(15,.b [(12,s2 0x946112618588),(14,s1 0x98a218924584),(16,z1),(17,z0)]),(16,.b [(12,s2 0x946112618588),(14,s2 0x946118618588),(15,z1),(17,z0)])]),(14,.b [(9,z30),(12,z7),(13,s1 0x806224988598),(15,s1 0xa26212188518),(16,.b [(12,.b [(13,s2 0x598a448921184),(15,s1 0xa146248612588),(17,s1 0xa146188612588)]),(13,s2 0x1806118648598),(15,z1),(17,z0)])]),(15,.b [(9,z30),(12,z7),(13,.b [(12,z405),(14,z3),(16,s2 0x946184618588),(17,z0)]),(14,s1 0xa26212188518),(16,s2 0x146184612588)]),(16,.b [(9,z30),(12,z7),(13,.b [(12,z405),(14,z3),(15,s2 0x1806184648598),(17,z0)]),(14,.b [(12,.b [(13,s1 0xa146224612588),(15,s1 0xa146218612588),(17,s1 0xa546488612188)]),(13,z3),(15,z28),(17,z0)]),(15,s1 0x806248988598)]),(17,.b [(9,z191),(12,z484),(13,.b [(12,z190),(14,z3),(15,.b [(12,s0 0x498a264924584),(14,z487),(16,z18)]),(16,s2 0x946244618588)]),(14,.b [(12,z190),(13,z3),(15,z28),(16,s2 0x946244618588)]),(15,.b [(12,z190),(13,.b [(12,s0 0xa146264612588),(14,z165),(16,z127)]),(14,s1 0x98a218924584),(16,z1)]),(16,s1 0xa26122188518)])]),(12,.b [(6,s1 0x226222488518),(8,s2 0x6111918598),(9,.b [(10,s1 0xa26222448518),(13,.b [(14,z3),(15,.b [(14,s1 0x1946224988588),(16,s0 0x598a624621184),(17,s0 0x498a264624584)]),(16,.b [(14,s1 0x1946224988588),(15,s0 0x598a624621184),(17,s0 0x498a264624584)]),(17,z142)]),(14,.b [(13,z3),(15,z28),(16,.b [(13,s1 0x9146224922588),(15,s1 0x9146218922588),(17,s1 0x9546488922188)]),(17,z0)]),(15,.b [(13,z226),(14,s1 0x98a218624584),(16,z1),(17,z0)]),(16,.b [(13,z226),(14,.b [(13,s2 0x498a118624584),(15,s1 0x9146248922588),(17,s1 0x9146188922588)]),(15,z1),(17,z0)])]),(10,z101),(13,z160),(14,.b [(9,.b [(13,s1 0x806226618598),(15,s1 0x2226212492518),(16,.b [(13,z488),(15,z53),(17,s0 0x9406499922198)]),(17,z0)]),(10,.b [(13,s0 0x192a662461124),(15,s0 0x2626646492118),(16,.b [(13,z488),(15,z53),(17,s0 0xa406466612198)]),(17,z0)]),(13,s1 0x6226622598),(15,s1 0xa26212488518),(16,.b [(13,z226),(15,z1),(17,z0)])]),(15,.b [(9,.b [(13,s2 0x1226112462518),(14,s1 0x2226212492518),(16,s1 0x806262618598),(17,z0)]),(10,.b [(13,z226),(14,s0 0x2626646492118),(16,s0 0x192a626461124),(17,z0)]),(13,.b [(14,z3),(16,z596),(17,z0)]),(14,s1 0xa26212488518),(16,z230)]),(16,.b [(9,.b [(13,s2 0x1226112462518),(14,.b [(13,z104),(15,s0 0x9406649922198),(17,s0 0x4806266618598)]),(15,s1 0x806262618598),(17,z0)]),(10,.b [(13,z226),(14,.b [(13,z104),(15,s0 0xa406646612198),(17,s0 0x8806199918598)]),(15,s0 0x192a626461124),(17,s0 0x2626466492118)]),(13,.b [(14,z3),(15,z596),(17,s0 0x2546498992188)]),(14,.b [(13,z3),(15,z28),(17,z0)]),(15,z230)]),(17,z329)]),(13,.b [(6,.b [(12,.b [(14,s1 0x226226498518),(15,.b [(14,s0 0x6946648612188),(16,s0 0x6946618612188),(17,z95)]),(16,.b [(14,s1 0x1626226188518),(15,z144),(17,z228)]),(17,s0 0x1626266188518)]),(14,z44),(15,.b [(12,.b [(14,s0 0x6946648612188),(16,s0 0x6946618612188),(17,z95)]),(14,.b [(16,z9),(17,z95)]),(16,.b [(14,z9),(17,z95)]),(17,.b [(14,s0 0xa626186448518),(16,s0 0x5626226488518)])]),(16,.b [(12,.b [(14,s1 0x1626226188518),(15,z144),(17,z228)]),(14,.b [(15,z9),(17,z95)]),(15,.b [(14,z9),(17,z95)]),(17,.b [(14,s0 0x6946462612188),(15,s0 0x5626226488518)])]),(17,z12)]),(8,.b [(9,.b [(14,z29),(15,.b [(16,s0 0x6546618922188),(17,s0 0x8146198662588)]),(16,.b [(15,z325),(17,s0 0x8146198662588)]),(17,z469)]),(10,z323),(12,z392),(14,z44),(15,.b [(12,z328),(14,s2 0x192a449121124),(16,.b [(14,s0 0x998a611921184),(17,z576)]),(17,.b [(14,z393),(16,s0 0x4626626492118)])]),(16,.b [(12,z328),(14,s2 0x192a449121124),(15,.b [(14,z9),(17,z324)]),(17,.b [(14,z31),(15,s0 0x4626626492118)])])]),(9,.b [(10,.b [(12,z326),(14,z327),(15,.b [(16,z486),(17,s0 0x498a264924584)]),(16,.b [(15,z486),(17,s0 0x498a264924584)]),(17,s0 0x1a26266448518)]),(12,z7),(14,z37),(15,.b [(12,z96),(14,z330),(16,z1),(17,z0)]),(16,.b [(12,z96),(14,z330),(15,z1),(17,z0)])]),(10,z101),(12,z62),(14,z111),(15,.b [(9,.b [(12,s1 0x946222618588),(14,s2 0x1626449122118),(16,.b [(14,z9),(17,s0 0xa92a126444524)]),(17,z0)]),(10,.b [(12,z405),(14,s0 0x2626646492118),(16,s0 0x192a626461124),(17,z0)]),(12,z7),(14,z37),(16,.b [(12,s0 0x2626619192118),(14,z59),(17,z0)])]),(16,.b [(9,.b [(12,s1 0x946222618588),(14,s2 0x1626449122118),(15,.b [(14,z189),(17,s0 0x9226126462518)]),(17,z0)]),(10,.b [(12,z405),(14,s1 0x98a224924584),(15,s0 0x192a626461124),(17,s0 0x2626466492118)]),(12,z7),(14,z37),(15,.b [(12,s0 0x292a619191124),(14,z388),(17,z0)])]),(17,.b [(9,.b [(12,z103),(14,z15),(15,.b [(14,s0 0xa92a246444524),(16,s0 0x9226126462518)]),(16,.b [(14,s0 0x4946262618588),(15,s0 0x6226126492518)])]),(10,z395),(12,z386),(14,z37),(15,.b [(12,z190),(14,z15),(16,z1)]),(16,.b [(12,z190),(14,z15),(15,z1)])])]),(14,.b [(6,.b [(12,.b [(13,s1 0x226226498518),(15,s1 0x2806218612598),(16,.b [(13,s1 0x1626226188518),(15,s1 0x9406218922598),(17,z95)]),(17,s0 0x1626266188518)]),(13,z44),(15,s0 0x946649992188),(16,.b [(12,.b [(13,s1 0x1626226188518),(15,s1 0xa626218448518),(17,z95)]),(13,.b [(15,z9),(17,s0 0xa946461912188)]),(15,.b [(13,z9),(17,z404)]),(17,.b [(13,s0 0x6946462612188),(15,s0 0xa946449912188)])]),(17,z12)]),(8,.b [(9,.b [(13,z29),(15,z401),(16,.b [(15,s1 0x146262662588),(17,z180)]),(17,z469)]),(10,z323),(12,z313),(13,z44),(15,z399),(16,.b [(12,z328),(13,.b [(15,z9),(17,z324)]),(15,z398),(17,.b [(13,z31),(15,z485)])])]),(9,.b [(10,.b [(12,s0 0x192a666121124),(13,z29),(15,s1 0x2006218992598),(16,.b [(15,s0 0x592a626121124),(17,s0 0x492a266124524)]),(17,s0 0x1a26266448518)]),(12,z7),(13,z37),(15,.b [(12,s1 0x98a212624584),(13,z330),(16,z1),(17,z60)]),(16,.b [(12,z96),(13,z330),(15,z1),(17,z0)])]),(10,z101),(12,z62),(13,z161),(15,z85),(16,.b [(9,.b [(12,s1 0x946222618588),(13,s2 0x1226118462518),(15,s2 0x1226124462518),(17,z0)]),(10,.b [(12,.b [(13,s0 0xa406664612198),(15,s0 0x592a626121124),(17,z580)]),(13,s1 0x92a226124524),(15,s0 0x192a626461124),(17,s0 0x2626466492118)]),(12,z7),(13,z37),(15,.b [(12,s0 0x292a619191124),(13,s0 0x198a612661184),(17,s0 0x2546489992188)])]),(17,.b [(9,.b [(12,z190),(13,z15),(15,z52),(16,.b [(13,s0 0x4946262618588),(15,s0 0x8946249918588)])]),(10,z395),(12,z484),(13,z321),(15,z322),(16,.b [(12,z190),(13,z15),(15,z90)])])]),(15,.b [(6,.b [(12,.b [(13,.b [(14,.b []),(16,s0 0x6946624612188),(17,z95)]),(14,.b [(13,.b []),(16,s1 0x1626262188518),(17,z95)]),(16,s1 0x226262498518),(17,s0 0x1626266188518)]),(13,.b [(12,.b [(14,.b []),(16,s0 0x6946624612188),(17,z95)]),(14,.b [(16,z9),(17,z95)]),(16,.b [(14,z9),(17,z95)]),(17,.b [(14,s0 0x5626262488518),(16,s1 0x1626262188518)])]),(14,.b [(12,.b [(13,.b []),(16,s1 0x1626262188518),(17,z95)]),(13,.b [(16,z9),(17,z95)]),(16,.b [(13,z9),(17,z404)]),(17,.b [(13,s0 0x5626262488518),(16,s0 0x6946486612188)])]),(16,z39),(17,z12)]),(8,.b [(9,.b [(13,.b [(16,s0 0x6546624922188),(17,z180)]),(14,s2 0x146124662588),(16,z11),(17,z469)]),(10,z323),(12,z313),(13,.b [(12,z328),(14,z398),(16,s2 0x192a491121124),(17,.b [(14,s0 0x4626662492118),(16,z18)])]),(14,z399),(16,z39)]),(9,.b [(10,.b [(12,s0 0x192a666121124),(13,.b [(16,s0 0x598a618921184),(17,s0 0x492a266124524)]),(14,z163),(16,z164),(17,s0 0x1a26266448518)]),(12,z7),(13,.b [(12,z96),(14,z3),(16,z406),(17,z0)]),(14,z162),(16,z33)]),(10,z101),(12,z62),(13,.b [(9,.b [(12,s1 0x946222618588),(14,s2 0x1626461122118),(16,s2 0x1626491122118),(17,z0)]),(10,.b [(12,s0 0x2626664492118),(14,s0 0x192a662461124),(16,s1 0x98a248924584),(17,z0)]),(12,z7),(14,z162),(16,z33)]),(14,z112),(16,z58),(17,.b [(9,.b [(12,z190),(13,.b [(14,s0 0x9226192462518),(16,s0 0x4946226618588)]),(14,z52),(16,z46)]),(10,z395),(12,z484),(13,.b [(12,z190),(14,z3),(16,z46)]),(14,z322),(16,z33)])]),(16,.b [(6,.b [(12,.b [(13,.b [(14,.b []),(15,z144),(17,z228)]),(14,.b [(13,.b []),(15,s1 0x1626262188518),(17,z95)]),(15,s1 0x226262498518),(17,s0 0x1626266188518)]),(13,.b [(12,.b [(14,.b []),(15,z144),(17,z228)]),(14,.b [(15,z9),(17,s0 0xa946491912188)]),(15,.b [(14,z9),(17,z95)]),(17,.b [(14,s0 0xa946491912188),(15,s1 0x1626262188518)])]),(14,.b [(12,.b [(13,.b []),(15,s1 0x1626262188518),(17,z95)]),(13,.b [(15,z9),(17,s0 0xa946491912188)]),(15,.b [(13,z9),(17,z404)]),(17,.b [(13,s0 0x6946492612188),(15,s0 0x6946486612188)])]),(15,z39),(17,z599)]),(8,.b [(9,.b [(13,.b [(15,z325),(17,s0 0x9546498622188)]),(14,.b [(15,s1 0x8146218662588),(17,z180)]),(15,z11),(17,z227)]),(10,z323),(12,z313),(13,.b [(12,z328),(14,.b [(15,z9),(17,s0 0x998a461921184)]),(15,.b [(14,z9),(17,z18)]),(17,s2 0x92a644461124)]),(14,.b [(12,z328),(13,.b [(15,z393),(17,z576)]),(15,.b [(13,z9),(17,z18)]),(17,s2 0x92a644461124)]),(15,z39)]),(9,.b [(10,.b [(12,s0 0x192a666121124),(13,.b [(15,z325),(17,s0 0x492a266124524)]),(14,.b [(15,s0 0x992a649121124),(17,s0 0x492a266124524)]),(15,z11),(17,s0 0x1a26266448518)]),(12,z7),(13,.b [(12,z96),(14,z3),(15,z406),(17,z0)]),(14,.b [(12,z96),(13,z3),(15,z28),(17,z0)]),(15,z33)]),(10,z101),(12,z62),(13,.b [(9,.b [(12,s1 0x946222618588),(14,.b [(15,z9),(17,s0 0xa92a192444524)]),(15,s2 0x1226184462518),(17,z0)]),(10,.b [(12,s0 0x2626664492118),(14,s0 0x192a662461124),(15,s1 0x92a262124524),(17,z0)]),(12,z7),(14,.b [(12,s0 0x2626661192118),(15,z59),(17,z0)]),(15,z33)]),(14,.b [(9,.b [(12,s1 0x946222618588),(13,.b [(15,z9),(17,z280)]),(15,s2 0x1226184462518),(17,z0)]),(10,.b [(12,.b [(13,s0 0x592a662121124),(15,z583),(17,s0 0x8806199918598)]),(13,s0 0x192a662461124),(15,s0 0x2626646492118),(17,z0)]),(12,z7),(13,.b [(12,s0 0x292a661191124),(15,z59),(17,z276)]),(15,z33)]),(15,z86),(17,z99)]),(17,.b [(6,.b [(12,.b [(13,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(13,.b []),(15,.b [(16,.c 3 9 8 12)]),(16,.b [])]),(15,.b [(13,.b []),(14,.b [(16,.c 3 9 8 12)]),(16,.b [])]),(16,.b [(13,.b []),(14,.b []),(15,.b [])])]),(13,.b [(12,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 8 13)]),(16,.b [(15,.c 3 9 8 13)])]),(15,.b [(14,.b [(16,.c 3 9 8 13)]),(16,.b [])]),(16,.b [(14,.b [(15,.c 3 9 8 13)]),(15,.b [])])]),(14,.b [(12,.b [(13,.b []),(15,.b [(16,.c 3 9 8 14)]),(16,.b [])]),(13,.b [(15,.b [(16,.c 3 9 8 14)]),(16,.b [(15,.c 3 9 8 14)])]),(15,.b [(13,.b [(16,.c 3 9 8 14)]),(16,.b [])]),(16,.b [(13,.b [(15,.c 3 9 8 14)]),(15,.b [])])]),(15,.b [(12,.b [(13,.b []),(14,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(13,.b [(14,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(14,.b [(13,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(16,.b [(13,.b []),(14,.b [])])]),(16,.b [(12,.b [(13,.b []),(14,.b []),(15,.b [])]),(13,.b [(14,.b [(15,.c 3 9 8 16)]),(15,.b [])]),(14,.b [(13,.b [(15,.c 3 9 8 16)]),(15,.b [])]),(15,.b [(13,.b []),(14,.b [])])])]),(8,z389),(9,.b [(10,s0 0x98a199924584),(12,s1 0x98a488621184),(13,.b [(12,z142),(14,s0 0x298a191984584),(15,.b [(14,s0 0x898a191924584),(16,z18)]),(16,s2 0x192a611121124)]),(14,.b [(12,z96),(13,s0 0x298a191984584),(15,z28),(16,s2 0x192a611121124)]),(15,.b [(12,z96),(13,.b [(14,z31),(16,s0 0x898a119924584)]),(14,z60),(16,s0 0x298a119984584)]),(16,z81)]),(10,s1 0x226622122118),(12,z329),(13,.b [(9,.b [(12,s0 0x298a198644584),(14,s0 0x298a192644584),(15,.b [(14,s0 0x4946262618588),(16,z53)]),(16,s2 0x1626611122118)]),(10,s1 0x98a488921184),(12,z588),(14,z589),(15,.b [(12,.b [(14,s0 0x5946248988588),(16,s0 0xa98a118644584)]),(14,z15),(16,z1)]),(16,z81)]),(14,.b [(9,.b [(12,s1 0x298a488611184),(13,z15),(15,z90),(16,s2 0x1626611122118)]),(10,s1 0x98a488921184),(12,s1 0x98a488621184),(13,z321),(15,s0 0x946249998588),(16,z81)]),(15,.b [(9,.b [(12,s1 0x298a488611184),(13,.b [(14,z104),(16,s0 0x4946226618588)]),(14,z403),(16,s0 0x298a126644584)]),(10,s1 0x98a488921184),(12,s1 0x98a488621184),(13,.b [(12,.b [(14,z400),(16,z397)]),(14,z3),(16,z46)]),(14,z590),(16,z591)]),(16,z78)])]
def t_7_12 : PNode := .b [(6,z381),(8,z382),(9,.b [(6,.b [(11,s1 0x806222492598),(13,s1 0x806221892598),(14,.b [(13,z29),(15,z401),(16,.b [(15,s1 0x9226218498518),(17,s0 0x8226199198518)]),(17,.b [(15,s0 0x6406189862598),(16,s1 0xa406122462598)])]),(15,.b [(13,s1 0x2406221862598),(14,.b [(16,.b [(17,.k 31 786529 43480848 90299844)]),(17,s0 0x8226199198518)]),(16,z11),(17,.b [(14,s0 0x6406189862598),(16,s0 0xa406126462598)])]),(16,.b [(13,s1 0x2406221862598),(14,.b [(15,s1 0x9226248498518),(17,s0 0x8226199198518)]),(15,z11),(17,z227)]),(17,z12)]),(8,z390),(10,z468),(11,z63),(13,z47),(14,.b [(10,z30),(11,z7),(13,z10),(15,.b [(11,s0 0x192a649261124),(13,s0 0x192a648661124),(16,z1),(17,z60)]),(16,.b [(11,.b [(13,s2 0x192a449261124),(15,z224),(17,z166)]),(13,s2 0x192a448461124),(15,z1),(17,z0)])]),(15,.b [(10,z30),(11,z7),(13,z10),(14,.b [(11,s0 0x1626649262118),(13,s0 0x1626648662118),(16,s2 0x92a184464524),(17,z403)]),(16,.b [(11,s0 0x1626619262118),(13,s0 0x1626618662118),(14,s2 0x92a124464524),(17,s0 0x298a126644584)])]),(16,.b [(10,z30),(11,z7),(13,z10),(14,.b [(11,.b [(13,s0 0x9406661862198),(15,s0 0x9406649862198),(17,z166)]),(13,z3),(15,z28),(17,z0)]),(15,.b [(11,s0 0x192a619261124),(13,s0 0x192a618661124),(14,.b [(13,s0 0x698a612611184),(17,z404)]),(17,z102)])]),(17,.b [(10,z30),(11,z484),(13,z407),(14,.b [(11,z105),(13,z167),(15,z52),(16,s2 0x92a244464524)]),(15,.b [(11,z105),(13,z167),(14,z52),(16,z102)]),(16,.b [(11,z105),(13,z167),(14,.b [(13,z31),(15,z485)]),(15,z1)])])]),(10,.b [(6,.b [(11,s0 0x946666492188),(13,.b [(14,z29),(15,.b [(14,z489),(16,s1 0x2626248648518),(17,s0 0x8226199198518)]),(16,.b [(14,z489),(15,s1 0x8226249198518),(17,s0 0x8226199198518)]),(17,s0 0x2626198648518)]),(14,.b [(13,z29),(15,s0 0x2946646612188),(16,.b [(15,s0 0x8946646492188),(17,s0 0x8226199198518)]),(17,.b [(15,s0 0x8946646492188),(16,s1 0x2626188648518)])]),(15,.b [(13,s1 0x2626221248518),(14,s0 0x2946646612188),(16,z11),(17,.b [(14,z408),(16,s0 0x4946619892188)])]),(16,.b [(13,s1 0x2626221248518),(14,.b [(15,.b [(17,.k 31 786529 43480848 90299844)]),(17,s0 0x8946466492188)]),(15,z11),(17,s0 0x2946466612188)]),(17,z12)]),(8,.b [(9,z126),(11,z231),(13,z409),(14,.b [(13,z29),(15,s2 0x626461192118),(16,.b [(15,z232),(17,z470)]),(17,z35)]),(15,.b [(13,z281),(14,z163),(16,z164),(17,z35)]),(16,.b [(13,z281),(14,.b [(15,s0 0x8626619192118),(17,z282)]),(15,z11),(17,z35)])]),(9,z229),(11,z63),(13,z47),(14,.b [(9,z30),(11,z7),(13,z10),(15,.b [(11,s0 0x198a649861184),(13,s0 0x192a648661124),(16,z1),(17,z0)]),(16,.b [(11,z274),(13,.b [(15,z9),(17,z280)]),(15,z1),(17,z0)])]),(15,.b [(9,z30),(11,z7),(13,z10),(14,.b [(11,s0 0x1626649262118),(13,s0 0x1626648662118),(16,.b [(13,z9),(17,z18)]),(17,z0)]),(16,.b [(11,s0 0x2546626492188),(13,s0 0x1626618662118),(14,.b [(13,z9),(17,s0 0xa146186612588)]),(17,z0)])]),(16,.b [(9,z30),(11,z7),(13,z10),(14,.b [(11,z274),(13,z3),(15,z28),(17,z0)]),(15,.b [(11,z490),(13,s0 0x192a618661124),(14,.b [(13,z189),(17,z127)]),(17,z0)])]),(17,.b [(9,z191),(11,z185),(13,z407),(14,.b [(11,z64),(13,z167),(15,z28),(16,.b [(13,s1 0x1626489262118),(15,z18)])]),(15,.b [(11,z64),(13,z167),(14,.b [(13,s0 0xa92a244644524),(16,z127)]),(16,z1)]),(16,.b [(11,z64),(13,z167),(14,.b [(13,z31),(15,s0 0xa146246612588)]),(15,z1)])])]),(11,.b [(6,z410),(8,s2 0x146111848588),(9,.b [(10,s1 0x6222662598),(13,z10),(14,.b [(13,z3),(15,z28),(16,.b [(13,z488),(15,s2 0x492a184624524),(17,s1 0x1406622662198)]),(17,z0)]),(15,.b [(13,.b [(14,s0 0x592a648621124),(16,s0 0x592a618621124),(17,s0 0x6226264612518)]),(14,s1 0x298a212484584),(16,z1),(17,z0)]),(16,.b [(13,.b [(14,s2 0x592a448621124),(15,s0 0x6626624612118),(17,s0 0x6226264612518)]),(14,.b [(13,s2 0x698a112484584),(15,s1 0x1006262662598),(17,s1 0x1406622662198)]),(15,z1),(17,z0)])]),(10,z158),(13,z47),(14,.b [(9,.b [(13,z283),(15,s2 0x1146121862588),(16,.b [(13,s1 0x9146221862588),(15,z53),(17,s0 0x9406499922198)]),(17,z0)]),(10,z168),(13,z10),(15,.b [(13,s0 0x192a648661124),(16,z1),(17,z0)]),(16,.b [(13,s2 0x806119918598),(15,z1),(17,z0)])]),(15,.b [(9,.b [(13,z283),(14,s1 0xa26218618518),(16,s1 0xa26248618518),(17,z0)]),(10,z168),(13,z10),(14,s1 0x226218622518),(16,s1 0x226248622518)]),(16,.b [(9,.b [(13,z283),(14,.b [(13,z104),(15,s0 0x9406649922198),(17,s0 0x4806266618598)]),(15,s1 0x806262618598),(17,z0)]),(10,z168),(13,z10),(14,.b [(13,z3),(15,z28),(17,z0)]),(15,z230)]),(17,s1 0x226488622118)]),(13,.b [(6,.b [(11,.b [(14,s1 0x806226492598),(15,.b [(14,s0 0x4946662492188),(16,s1 0x2626249248518),(17,z145)]),(16,.b [(14,s0 0x4946662492188),(15,s1 0x8406249862598),(17,z145)]),(17,z491)]),(14,z44),(15,.b [(14,s1 0x806219892598),(16,s1 0x806249892598),(17,.b [(14,.b [(16,.k 31 786529 53075330 80967464)]),(16,z192)])]),(16,.b [(14,.b [(15,z9),(17,.b [(15,.k 31 786529 53075330 80967464)])]),(15,s1 0x2226249218518),(17,s1 0x2226189218518)]),(17,z12)]),(8,s2 0x146112448588),(9,.b [(10,s2 0x406446492198),(11,z7),(14,z37),(15,.b [(11,z96),(14,s1 0x298a211884584),(16,z1),(17,z0)]),(16,.b [(11,z96),(14,z330),(15,z1),(17,z0)])]),(10,.b [(9,s2 0x146112492588),(11,z7),(14,z37),(15,.b [(11,s2 0x946112618588),(14,s1 0x298a211884584),(16,z1),(17,z0)]),(16,.b [(11,s2 0x946112618588),(14,z140),(15,z1),(17,z0)])]),(11,z63),(14,z111),(15,.b [(9,.b [(11,z331),(14,s1 0xa26219218518),(16,s1 0xa26249218518),(17,z0)]),(10,.b [(11,z38),(14,s2 0x1946122448588),(16,.b [(14,s0 0x598a621921184),(17,s0 0xa406466612198)]),(17,z0)]),(11,z7),(14,s1 0x226219222518),(16,s1 0x226249222518)]),(16,.b [(9,.b [(11,z331),(14,s2 0x1626449122118),(15,s1 0x2006249892598),(17,z0)]),(10,.b [(11,z38),(14,z140),(15,s2 0x1806186448598),(17,z0)]),(11,z7),(14,z37),(15,z411)]),(17,s1 0x226489222118)]),(14,.b [(6,.b [(11,.b [(13,s1 0x2226224618518),(15,s1 0x2226218618518),(16,.b [(13,z233),(15,z284),(17,z145)]),(17,z491)]),(13,z44),(15,s0 0x946649992188),(16,.b [(13,.b [(15,z9),(17,s0 0xa946461912188)]),(15,.b [(13,z9),(17,z404)]),(17,.b [(13,s0 0x6946462612188),(15,s0 0xa946449912188)])]),(17,z12)]),(8,.b [(9,.b [(13,z29),(15,z401),(16,.b [(15,s1 0x146262662588),(17,z470)]),(17,z332)]),(10,.b [(13,z29),(15,z398),(16,.b [(15,z232),(17,s0 0x992a499121124)]),(17,z77)]),(11,z7),(13,z409),(15,z399),(16,.b [(13,z281),(15,z398),(17,.b [(13,z31),(15,z485)])])]),(9,.b [(10,.b [(11,z38),(13,z29),(15,z279),(16,.b [(15,s0 0x992a619121124),(17,s0 0x892a199124524)]),(17,z0)]),(11,z7),(13,z10),(15,.b [(11,s1 0x98a212624584),(13,s1 0x298a211884584),(16,z1),(17,z60)]),(16,.b [(11,z96),(13,z330),(15,z1),(17,z0)])]),(10,.b [(9,.b [(11,z331),(13,z221),(15,z285),(16,.b [(15,s0 0x9626619122118),(17,s0 0x9626499122118)]),(17,z0)]),(11,z7),(13,z10),(15,.b [(11,z286),(13,s1 0x298a211884584),(16,z1),(17,z0)]),(16,.b [(11,.b [(13,s2 0x498a112624584),(15,s0 0xa626619112118),(17,s0 0xa226199112518)]),(13,z140),(15,z1),(17,z0)])]),(11,z63),(13,z47),(15,z85),(16,.b [(9,.b [(11,z331),(13,z283),(15,s2 0x1226124462518),(17,z0)]),(10,.b [(11,z38),(13,z140),(15,z279),(17,z0)]),(11,z7),(13,z10),(15,.b [(11,s0 0x192a619261124),(13,s0 0x198a612661184),(17,s0 0x2546489992188)])]),(17,.b [(9,.b [(11,z105),(13,z384),(15,z52),(16,.b [(13,s0 0x4946262618588),(15,s0 0x8946249918588)])]),(10,.b [(11,z105),(13,z15),(15,z90),(16,.b [(13,s0 0x8946261918588),(15,s0 0x8946249918588)])]),(11,z484),(13,z407),(15,z322),(16,.b [(11,z105),(13,z15),(15,z90)])])]),(15,.b [(6,.b [(11,.b [(13,.b [(14,.b []),(16,s0 0x4946626492188),(17,s0 0x6226264618518)]),(14,.b [(13,.b []),(16,s0 0x4946626492188),(17,z145)]),(16,s1 0x806262492598),(17,z491)]),(13,.b [(14,.b [(16,z9),(17,z492)]),(16,s1 0x806261892598),(17,s0 0x2626198648518)]),(14,.b [(13,.b [(16,z9),(17,s0 0x6226264618518)]),(16,.b [(13,z9),(17,z404)]),(17,.b [(13,s0 0x6226198618518),(16,s0 0x6946486612188)])]),(16,z39),(17,z12)]),(8,.b [(9,.b [(13,s1 0x2146221862588),(14,.b [(16,s1 0x1806262618598),(17,s0 0xa146186462588)]),(16,z11),(17,z332)]),(10,.b [(13,z581),(14,z163),(16,z164),(17,z77)]),(11,z7),(13,z409),(14,z399),(16,z39)]),(9,.b [(10,.b [(11,z38),(13,z581),(14,z163),(16,z164),(17,z0)]),(11,z7),(13,z10),(14,z162),(16,z33)]),(10,.b [(9,.b [(11,z331),(13,z221),(14,z285),(16,z11),(17,z0)]),(11,z7),(13,z10),(14,z162),(16,z33)]),(11,z63),(13,z47),(14,z112),(16,z58),(17,.b [(9,.b [(11,z105),(13,z384),(14,z52),(16,z46)]),(10,.b [(11,z105),(13,z167),(14,.b [(13,z104),(16,z127)]),(16,z46)]),(11,z484),(13,z407),(14,z322),(16,z33)])]),(16,.b [(6,.b [(11,.b [(13,.b [(14,.b []),(15,z54),(17,z50)]),(14,.b [(13,.b []),(15,z54),(17,z50)]),(15,s1 0x2226248618518),(17,z491)]),(13,.b [(14,.b [(15,z9),(17,s0 0xa946491912188)]),(15,s1 0x2226249218518),(17,s0 0x2626198648518)]),(14,.b [(13,.b [(15,z9),(17,s0 0xa946491912188)]),(15,.b [(13,z9),(17,z404)]),(17,.b [(13,s0 0x6946492612188),(15,s0 0x6946486612188)])]),(15,z39),(17,z599)]),(8,.b [(9,.b [(13,s1 0x2146221862588),(14,.b [(15,s1 0xa146212462588),(17,z470)]),(15,z11),(17,z227)]),(10,.b [(13,z581),(14,.b [(15,s0 0x992a649121124),(17,z282)]),(15,z11),(17,z77)]),(11,z7),(13,z409),(14,.b [(13,z281),(15,.b [(13,z9),(17,z18)]),(17,s2 0x92a644461124)]),(15,z39)]),(9,.b [(10,.b [(11,z38),(13,z581),(14,.b [(15,s0 0x992a649121124),(17,s0 0x892a199124524)]),(15,z11),(17,z0)]),(11,z7),(13,z10),(14,.b [(11,z96),(13,z3),(15,z28),(17,z0)]),(15,z33)]),(10,.b [(9,.b [(11,z331),(13,z221),(14,.b [(15,s0 0x9626649122118),(17,s0 0x8a26199118518)]),(15,z11),(17,z333)]),(11,z7),(13,z10),(14,.b [(11,.b [(13,s0 0xa626661112118),(15,s0 0xa626649112118),(17,s0 0xa226199112518)]),(13,z3),(15,z28),(17,z0)]),(15,z33)]),(11,z63),(13,z47),(14,.b [(9,.b [(11,z331),(13,z283),(15,s2 0x1226184462518),(17,z0)]),(10,.b [(11,z38),(13,.b [(15,z9),(17,z280)]),(15,z141),(17,z0)]),(11,z7),(13,z10),(15,z33)]),(15,z86),(17,z99)]),(17,.b [(6,.b [(11,.b [(13,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(13,.b []),(15,.b [(16,.c 3 9 8 11)]),(16,.b [])]),(15,.b [(13,.b []),(14,.b [(16,.c 3 9 8 11)]),(16,.b [])]),(16,.b [(13,.b []),(14,.b []),(15,.b [])])]),(13,.b [(14,.b [(15,.b [(16,.c 3 9 8 13)]),(16,.b [(15,.c 3 9 8 13)])]),(15,.b [(14,.b [(16,.c 3 9 8 13)]),(16,.b [(14,.c 3 9 8 13)])]),(16,.b [(14,.b [(15,.c 3 9 8 13)]),(15,.b [(14,.c 3 9 8 13)])])]),(14,.b [(13,.b [(15,.b [(16,.c 3 9 8 14)]),(16,.b [(15,.c 3 9 8 14)])]),(15,.b [(13,.b [(16,.c 3 9 8 14)]),(16,.b [])]),(16,.b [(13,.b [(15,.c 3 9 8 14)]),(15,.b [])])]),(15,.b [(13,.b [(14,.b [(16,.c 3 9 8 15)]),(16,.b [(14,.c 3 9 8 15)])]),(14,.b [(13,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(16,.b [(13,.b [(14,.c 3 9 8 15)]),(14,.b [])])]),(16,.b [(13,.b [(14,.b [(15,.c 3 9 8 16)]),(15,.b [(14,.c 3 9 8 16)])]),(14,.b [(13,.b [(15,.c 3 9 8 16)]),(15,.b [])]),(15,.b [(13,.b [(14,.c 3 9 8 16)]),(14,.b [])])])]),(8,z389),(9,.b [(10,s0 0x98a199924584),(11,z7),(13,s1 0x92a621221124),(14,.b [(11,s1 0x2406622492198),(13,s0 0x298a191984584),(15,z28),(16,s2 0x192a611121124)]),(15,.b [(11,s1 0x2406622492198),(13,s1 0x2626621212118),(14,z60),(16,s0 0x298a119984584)]),(16,z81)]),(10,.b [(9,z191),(11,z493),(13,s1 0x92a621221124),(14,.b [(11,z64),(13,z3),(15,z28),(16,.b [(13,s0 0x498a192624584),(15,s0 0x498a186624584)])]),(15,.b [(11,z64),(13,.b [(14,s0 0x592a648621124),(16,s0 0x592a618621124)]),(14,.b [(13,s0 0x592a648621124),(16,s0 0xa98a446611184)]),(16,z1)]),(16,z81)]),(11,z329),(13,z334),(14,.b [(9,.b [(11,z331),(13,z15),(15,z90),(16,s2 0x1626611122118)]),(10,.b [(11,z38),(13,z15),(15,z90),(16,.b [(13,z280),(15,z494)])]),(11,z7),(13,z321),(15,s0 0x946249998588),(16,z81)]),(15,.b [(9,.b [(11,z331),(13,s1 0x292a621211124),(14,z403),(16,s0 0x298a126644584)]),(10,.b [(11,z38),(13,.b [(14,z494),(16,s0 0x5626618622118)]),(14,.b [(13,s0 0x5626648622118),(16,s0 0x598a489921184)]),(16,z46)]),(11,z7),(13,s1 0x92a621221124),(14,z590),(16,z591)]),(16,z78)])]
def t_7_13 : PNode := .b [(6,z381),(8,z382),(9,.b [(6,.b [(11,.b [(14,s1 0x226224998518),(15,.b [(16,z14),(17,s0 0x4226264998518)]),(16,.b [(15,z14),(17,z335)]),(17,s0 0x2406199862598)]),(12,s1 0x226221898518),(14,s1 0x226224898518),(15,.b [(14,z91),(16,z11),(17,.b [(14,s0 0x5226261898518),(16,s0 0xa406126462598)])]),(16,.b [(14,z91),(15,z11),(17,z227)]),(17,z12)]),(8,z390),(10,z468),(11,.b [(10,z30),(12,.b [(14,s0 0x192a661261124),(15,.b [(14,s0 0x698a649211184),(16,s0 0x698a619211184),(17,s0 0x4a26264498518)]),(16,.b [(14,z488),(15,z14),(17,s0 0x4a26264498518)]),(17,z412)]),(14,z6),(15,.b [(12,s2 0x92a111864524),(14,.b [(16,s0 0x692a611891124),(17,z234)]),(16,z1),(17,z0)]),(16,.b [(12,s2 0x92a111864524),(14,.b [(15,s2 0x192a461261124),(17,s0 0x992a461861124)]),(15,z1),(17,z0)])]),(12,z71),(14,z72),(15,.b [(10,z30),(11,.b [(12,z4),(14,s2 0x92a124464524),(16,s2 0x92a184464524),(17,z0)]),(12,.b [(11,z4),(14,s0 0x2626644992118),(16,s0 0x192a624661124),(17,z0)]),(14,z6),(16,.b [(11,.b [(14,s0 0x9626611862118),(17,s0 0xa98a126444584)]),(12,s2 0x1146186122588),(14,s0 0x2626611992118),(17,s0 0x298a126644584)])]),(16,.b [(10,z30),(11,.b [(12,z4),(14,.b [(15,s0 0x9406649862198),(17,s0 0x9626461862118)]),(15,s2 0x192a484461124),(17,z0)]),(12,.b [(11,z4),(14,.b [(15,s1 0x9006249862598),(17,s1 0x192a621261124)]),(15,s0 0x192a624661124),(17,s0 0x2626464992118)]),(14,z6),(15,.b [(11,.b [(14,s0 0x992a611861124),(17,z495)]),(12,s1 0x806249898598),(14,s0 0x292a611991124),(17,z102)])]),(17,.b [(10,z30),(11,.b [(12,z287),(14,z193),(15,.b [(14,z146),(16,z18)]),(16,s2 0x92a244464524)]),(12,z407),(14,z496),(15,.b [(11,.b [(14,z146),(16,z495)]),(12,.b [(14,s1 0x298a219244584),(16,s1 0x298a249244584)]),(14,z52),(16,z102)]),(16,.b [(11,.b [(14,s0 0x9226191862518),(15,z224)]),(12,s1 0xa26121898518),(14,z193),(15,z1)])])]),(10,.b [(6,.b [(11,s0 0x946666492188),(12,.b [(14,z91),(15,.b [(14,s0 0x6946649212188),(16,z14),(17,z92)]),(16,.b [(14,s1 0x1626224988518),(15,z14),(17,z92)]),(17,s0 0x1626264988518)]),(14,.b [(12,s1 0x2626221248518),(15,s0 0x2946646612188),(16,.b [(15,s0 0x8946646492188),(17,s1 0x8806186192598)]),(17,s0 0x1626261988518)]),(15,.b [(12,s1 0x2626221248518),(14,s0 0x2946646612188),(16,z11),(17,.b [(14,z408),(16,s0 0x4946619892188)])]),(16,.b [(12,s1 0x2626221248518),(14,z91),(15,z11),(17,s0 0x2946466612188)]),(17,z12)]),(8,.b [(9,z126),(11,z231),(12,z409),(14,z314),(15,.b [(12,z281),(14,z163),(16,z164),(17,z35)]),(16,.b [(12,z281),(14,s2 0x198a449121184),(15,z11),(17,z35)])]),(9,z229),(11,z270),(12,z71),(14,z72),(15,.b [(9,z30),(11,.b [(12,z4),(14,s1 0x98a226124584),(16,s0 0x198a626461184),(17,z0)]),(12,.b [(11,z4),(14,s0 0x2626644992118),(16,s0 0x192a624661124),(17,z0)]),(14,z6),(16,.b [(11,s0 0x2546626492188),(12,.b [(14,z396),(17,s0 0xa92a124644524)]),(14,s0 0x2626611992118),(17,z0)])]),(16,.b [(9,z30),(11,.b [(12,z4),(14,s1 0x98a226124584),(15,s0 0x198a626461184),(17,z383)]),(12,.b [(11,z4),(14,.b [(15,s1 0xa92a211244524),(17,s1 0x192a621261124)]),(15,s0 0x192a624661124),(17,s0 0x2626464992118)]),(14,z6),(15,.b [(11,z490),(12,.b [(14,s1 0x98a219864584),(17,z127)]),(14,s0 0x292a611991124),(17,z0)])]),(17,.b [(9,z191),(11,z185),(12,z407),(14,z496),(15,.b [(11,z64),(12,.b [(14,z165),(16,z127)]),(14,z193),(16,z1)]),(16,.b [(11,z64),(12,.b [(14,s1 0x1406626262198),(15,s0 0x5a26124988518)]),(14,z193),(15,z1)])])]),(11,.b [(6,.b [(12,z43),(14,.b [(12,s1 0x2226224618518),(15,.b [(16,s1 0x226264998518),(17,s0 0x9406189922598)]),(16,.b [(15,z284),(17,s1 0xa226124918518)]),(17,s0 0x1626261988518)]),(15,.b [(12,.b [(14,z408),(16,z14),(17,s0 0x6226264618518)]),(14,.b [(16,s0 0x4946619892188),(17,z288)]),(16,.b [(14,z408),(17,z192)]),(17,.b [(14,z408),(16,s0 0x4946619892188)])]),(16,.b [(12,.b [(14,s1 0x1626224988518),(15,z54),(17,z50)]),(14,.b [(15,z54),(17,z50)]),(15,.b [(14,s1 0x226264998518),(17,z50)]),(17,.b [(14,z288),(15,z54)])]),(17,z12)]),(8,.b [(9,.b [(14,z413),(15,.b [(16,z14),(17,z225)]),(16,.b [(15,z14),(17,z225)]),(17,s0 0x2146199862588)]),(10,z231),(12,z409),(14,z314),(15,.b [(12,z281),(14,s2 0x198a449121184),(16,.b [(14,z232),(17,s0 0x8146199862588)]),(17,.b [(14,z232),(16,z495)])]),(16,.b [(12,z281),(14,s2 0x198a449121184),(15,.b [(14,s0 0xa626611912118),(17,z282)]),(17,.b [(14,s0 0xa226191912518),(15,z54)])])]),(9,.b [(10,z168),(12,z36),(14,z6),(15,.b [(12,s2 0x198a446121184),(14,z147),(16,z1),(17,z0)]),(16,.b [(12,s2 0x198a446121184),(14,z147),(15,z1),(17,z0)])]),(10,z158),(12,z71),(14,z72),(15,.b [(9,.b [(12,s2 0x1626444922118),(14,s1 0x946226218588),(16,.b [(14,s0 0x9626611922118),(17,s0 0xa98a126444584)]),(17,z0)]),(10,z168),(12,z36),(14,z6),(16,.b [(12,z56),(14,s0 0x2626611992118),(17,z0)])]),(16,.b [(9,.b [(12,s2 0x1626444922118),(14,s1 0x946226218588),(15,.b [(14,z220),(17,s0 0x6146219892588)]),(17,z0)]),(10,z168),(12,z36),(14,z6),(15,.b [(12,s0 0x298a619191184),(14,s0 0x292a611991124),(17,z0)])]),(17,.b [(9,.b [(12,z384),(14,z193),(15,.b [(14,z146),(16,s0 0x6146219892588)]),(16,.b [(14,s0 0x9626491922118),(15,s0 0x9146219862588)])]),(10,z185),(12,z407),(14,z496),(15,.b [(12,z13),(14,z193),(16,z1)]),(16,.b [(12,z13),(14,z193),(15,z1)])])]),(12,.b [(6,s1 0x226221888518),(8,.b [(9,s1 0x226221892518),(10,.b [(14,s0 0x192a661921124),(15,.b [(14,s0 0x492a661861124),(16,z14),(17,z225)]),(16,.b [(14,s0 0x492a661861124),(15,s0 0x998a619121184),(17,s0 0x998a499121184)]),(17,z77)]),(11,z43),(14,z314),(15,.b [(14,s1 0x806219898598),(16,s1 0x226261892518),(17,s1 0x626621892118)]),(16,.b [(14,s2 0x198a449121184),(15,s1 0x226261892518),(17,s1 0x626621892118)])]),(9,.b [(10,s1 0xa26221848518),(11,z36),(14,z6),(15,.b [(11,z289),(14,s1 0x98a219224584),(16,z1),(17,z0)]),(16,.b [(11,z289),(14,z147),(15,z1),(17,z0)])]),(10,.b [(9,s1 0x226221862518),(11,s1 0x226221922518),(14,z6),(15,.b [(11,z138),(14,s1 0x98a219224584),(16,z1),(17,z0)]),(16,.b [(11,z138),(14,.b [(15,z187),(17,z143)]),(15,z1),(17,z0)])]),(11,z159),(14,z72),(15,.b [(9,.b [(11,s2 0x1226111862518),(14,s1 0x946226218588),(16,s2 0x1546486122188),(17,z0)]),(10,.b [(11,z38),(14,s2 0x946126118588),(16,s2 0x946186118588),(17,z0)]),(11,z36),(14,z6),(16,s2 0x146186112588)]),(16,.b [(9,.b [(11,s2 0x1226111862518),(14,s1 0x946226218588),(15,s1 0x2006249892598),(17,z0)]),(10,.b [(11,z38),(14,.b [(15,s0 0x592a621921124),(17,z273)]),(15,s2 0x1806186448598),(17,z0)]),(11,z36),(14,z6),(15,z411)]),(17,.b [(9,.b [(11,z13),(14,z193),(15,.b [(14,s0 0x8a26191918518),(16,z53)]),(16,s1 0x2226121892518)]),(10,.b [(11,z13),(14,z193),(15,.b [(14,s0 0x492a261924524),(16,z53)]),(16,s2 0x946246118588)]),(11,z320),(14,z496),(15,.b [(11,z13),(14,z193),(16,z1)]),(16,s1 0xa26121888518)])]),(14,.b [(6,s1 0x226224888518),(8,s2 0x6119118598),(9,.b [(10,s1 0xa26224848518),(11,.b [(12,z4),(15,z279),(16,.b [(15,z224),(17,s0 0x9406499862198)]),(17,z0)]),(12,.b [(11,z4),(15,s1 0x2006219892598),(16,.b [(15,s0 0x592a624621124),(17,s0 0x492a264624524)]),(17,s0 0x1a26264648518)]),(15,.b [(11,.b [(16,s0 0x6406626492198),(17,s0 0x498a246624584)]),(12,s1 0x806219898598),(16,z1),(17,z60)]),(16,.b [(11,.b [(15,z224),(17,z166)]),(12,s2 0x198a446121184),(15,z1),(17,z0)])]),(10,.b [(9,s1 0x226224862518),(11,s1 0x226224922518),(12,.b [(11,s0 0x292a664491124),(15,z279),(16,.b [(15,s0 0x592a624621124),(17,s0 0x492a264624524)]),(17,z0)]),(15,.b [(11,z286),(12,.b [(16,z336),(17,s0 0x498a246624584)]),(16,z1),(17,z0)]),(16,.b [(11,s2 0x1806119248598),(12,.b [(15,z336),(17,s0 0xa92a464611124)]),(15,z1),(17,z0)])]),(11,.b [(9,.b [(12,s1 0x2226224492518),(15,s2 0x1226124462518),(16,.b [(15,z53),(17,s0 0x9406499922198)]),(17,z0)]),(10,s2 0x546449212188),(12,s1 0xa26224488518),(15,.b [(12,s0 0x198a646261184),(16,z1),(17,z0)]),(16,.b [(12,s2 0x806119918598),(15,z1),(17,z0)])]),(12,z71),(15,z85),(16,.b [(9,.b [(11,.b [(15,z396),(17,z166)]),(12,.b [(15,s0 0x692a624611124),(17,s0 0x9626464922118)]),(15,s1 0x806266218598),(17,z0)]),(10,.b [(11,z38),(12,.b [(15,s0 0x592a624921124),(17,s0 0xa626464612118)]),(15,z279),(17,z0)]),(11,.b [(12,z4),(15,z279),(17,z0)]),(12,.b [(11,z4),(15,s0 0x192a624661124),(17,s0 0x2626464992118)]),(15,s1 0x6266222598)]),(17,z235)]),(15,.b [(6,.b [(11,.b [(12,.b [(14,.b []),(16,z14),(17,s0 0x6226264618518)]),(14,.b [(16,s0 0x4946626492188),(17,z288)]),(16,.b [(14,s1 0x226264998518),(17,z145)]),(17,.b [(14,z288),(16,s0 0x4946626492188)])]),(12,.b [(14,.b [(16,s1 0x406266262598),(17,z288)]),(16,s1 0x226261898518),(17,s0 0x1626264988518)]),(14,.b [(12,.b [(16,s1 0x2626261248518),(17,s0 0x6226264618518)]),(16,s1 0x226264898518),(17,s0 0x1626261988518)]),(16,z39),(17,z12)]),(8,.b [(9,.b [(14,z413),(16,z11),(17,z332)]),(10,.b [(12,s0 0x192a664921124),(14,z163),(16,z164),(17,z77)]),(11,.b [(12,z281),(14,s2 0x198a449121184),(16,s2 0x192a491121124),(17,.b [(14,z232),(16,z18)])]),(12,z409),(14,z399),(16,z39)]),(9,.b [(10,.b [(11,z38),(12,s0 0x192a664921124),(14,z163),(16,z164),(17,z0)]),(11,.b [(12,z4),(14,z147),(16,z406),(17,z0)]),(12,.b [(11,z4),(14,s1 0x98a219224584),(16,s1 0x98a249224584),(17,s0 0x1a26264648518)]),(14,z6),(16,z33)]),(10,.b [(9,.b [(11,.b [(16,z14),(17,s0 0x5226264862518)]),(12,z221),(14,z285),(16,z11),(17,z0)]),(11,.b [(12,s0 0x292a664491124),(14,z286),(16,z141),(17,z0)]),(12,.b [(11,s0 0x292a664491124),(14,s1 0x98a219224584),(16,s1 0x98a249224584),(17,z0)]),(14,z6),(16,z33)]),(11,.b [(9,.b [(12,.b [(14,s0 0x698a649211184),(16,s0 0x698a619211184),(17,s0 0x6226264492518)]),(14,s1 0x946226218588),(16,s2 0x1626491122118),(17,z0)]),(10,.b [(12,s0 0x192a664861124),(14,s0 0x198a649861184),(16,z490),(17,z0)]),(12,.b [(14,s0 0x198a649261184),(16,s0 0x198a619261184),(17,z0)]),(14,z6),(16,z33)]),(12,z71),(14,z72),(16,z58),(17,.b [(9,.b [(11,.b [(14,z146),(16,s0 0x6146226492588)]),(12,z384),(14,z52),(16,z46)]),(10,.b [(11,z38),(12,.b [(14,z165),(16,z127)]),(14,z193),(16,z46)]),(11,.b [(12,z4),(14,z193),(16,z46)]),(12,z407),(14,z322),(16,z33)])]),(16,.b [(6,.b [(11,.b [(12,.b [(14,.b []),(15,z54),(17,z50)]),(14,.b [(15,z54),(17,z50)]),(15,.b [(14,s1 0x226264998518),(17,z50)]),(17,.b [(14,z288),(15,z54)])]),(12,.b [(14,.b [(15,s1 0xa626244848518),(17,z288)]),(15,s1 0x226261898518),(17,s0 0x1626264988518)]),(14,.b [(12,.b [(15,s1 0x2626261248518),(17,s0 0x6226264618518)]),(15,s1 0x226264898518),(17,s0 0x1626261988518)]),(15,z39),(17,z599)]),(8,.b [(9,.b [(14,z413),(15,z11),(17,z227)]),(10,.b [(12,s0 0x192a664921124),(14,s0 0x192a661921124),(15,z11),(17,z77)]),(11,.b [(12,z281),(14,s2 0x198a449121184),(15,.b [(14,s0 0x4626661892118),(17,z282)]),(17,s2 0x92a644461124)]),(12,z409),(14,z314),(15,z39)]),(9,.b [(10,.b [(11,z38),(12,s0 0x192a664921124),(14,s0 0x192a661921124),(15,z11),(17,z0)]),(11,.b [(12,z4),(14,z147),(15,z406),(17,z0)]),(12,.b [(11,z4),(14,z147),(15,s1 0x92a261224524),(17,s0 0x1a26264648518)]),(14,z6),(15,z33)]),(10,.b [(9,.b [(11,.b [(15,z14),(17,z335)]),(12,z221),(14,s0 0x1626661922118),(15,z11),(17,z333)]),(11,.b [(12,s0 0x292a664491124),(14,s0 0x1626661862118),(15,z290),(17,s0 0x298a466491184)]),(12,.b [(11,s0 0x292a664491124),(14,.b [(15,z148),(17,s0 0x492a264624524)]),(15,s1 0x92a261224524),(17,z0)]),(14,z6),(15,z33)]),(11,.b [(9,.b [(12,.b [(14,s0 0x692a661211124),(15,z14),(17,s0 0x6226264492518)]),(14,s1 0x946226218588),(15,s2 0x1226184462518),(17,z0)]),(10,.b [(12,s0 0x192a664861124),(14,s0 0x192a661861124),(15,z290),(17,z383)]),(12,.b [(14,s0 0x192a661261124),(15,z56),(17,z0)]),(14,z6),(15,z33)]),(12,z71),(14,z72),(15,z86),(17,z99)]),(17,.b [(6,.b [(11,.b [(12,.b [(14,.b []),(15,.b []),(16,.b [])]),(14,.b [(15,.b [(16,.c 3 9 8 11)]),(16,.b [(15,.c 3 9 8 11)])]),(15,.b [(14,.b [(16,.c 3 9 8 11)]),(16,.b [])]),(16,.b [(14,.b [(15,.c 3 9 8 11)]),(15,.b [])])]),(12,.b [(14,.b [(15,.b [(16,.c 3 9 8 12)]),(16,.b [(15,.c 3 9 8 12)])]),(15,.b [(14,.b [(16,.c 3 9 8 12)]),(16,.b [(14,.c 3 9 8 12)])]),(16,.b [(14,.b [(15,.c 3 9 8 12)]),(15,.b [(14,.c 3 9 8 12)])])]),(14,.b [(12,.b [(15,.b [(16,.c 3 9 8 14)]),(16,.b [(15,.c 3 9 8 14)])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])]),(15,.b [(12,.b [(14,.b [(16,.c 3 9 8 15)]),(16,.b [(14,.c 3 9 8 15)])]),(14,.b [(16,.b [])]),(16,.b [(14,.b [])])]),(16,.b [(12,.b [(14,.b [(15,.c 3 9 8 16)]),(15,.b [(14,.c 3 9 8 16)])]),(14,.b [(15,.b [])]),(15,.b [(14,.b [])])])]),(8,z389),(9,.b [(10,s0 0x98a199924584),(11,.b [(12,z497),(14,z147),(15,.b [(14,s0 0x6406649892198),(16,z18)]),(16,s2 0x192a611121124)]),(12,s1 0x98a489221184),(14,s1 0x98a486221184),(15,.b [(11,.b [(14,z234),(16,s0 0x898a119924584)]),(12,s1 0x2626621212118),(14,z60),(16,s0 0x298a119984584)]),(16,z81)]),(10,.b [(9,z191),(11,z493),(12,s1 0x98a489221184),(14,s1 0x98a486221184),(15,.b [(11,z64),(12,.b [(14,z148),(16,z336)]),(14,.b [(12,z148),(16,s0 0xa98a446611184)]),(16,z1)]),(16,z81)]),(11,.b [(9,.b [(12,z412),(14,s1 0x298a486211184),(15,.b [(14,s0 0x6146249892588),(16,s0 0xa98a119844584)]),(16,s2 0x1626611122118)]),(10,z473),(12,z584),(14,s1 0x98a486221184),(15,.b [(12,z13),(14,.b [(12,s0 0x9946249248588),(16,s1 0xa98a446211184)]),(16,z1)]),(16,z81)]),(12,z334),(14,z235),(15,.b [(9,.b [(11,.b [(14,s0 0xa98a186444584),(16,s0 0xa98a126444584)]),(12,s1 0x298a489211184),(14,z403),(16,s0 0x298a126644584)]),(10,.b [(11,z38),(12,.b [(14,z494),(16,s0 0x592a624921124)]),(14,.b [(12,s0 0xa626644612118),(16,s0 0x598a489921184)]),(16,z46)]),(11,.b [(12,z4),(14,.b [(12,s0 0x698a186184584),(16,s1 0x2626644892118)]),(16,z46)]),(12,s1 0x98a489221184),(14,z590),(16,z591)]),(16,z78)])]
def t_7_14 : PNode := .b [(6,z381),(8,z382),(9,.b [(6,.b [(11,.b [(13,z91),(15,s1 0x2406218862598),(16,.b [(15,z14),(17,z335)]),(17,s0 0x2406199862598)]),(12,.b [(13,z414),(15,s1 0x2406218862598),(16,.b [(15,z14),(17,s0 0xa546466122188)]),(17,.b [(15,s0 0x9226246498518),(16,s0 0xa546466122188)])]),(13,s1 0x806224892598),(15,s1 0x806218892598),(16,.b [(13,z91),(15,z11),(17,z227)]),(17,z12)]),(8,z390),(10,z468),(11,.b [(10,z30),(12,.b [(13,z32),(15,s0 0x2626646192118),(16,.b [(13,z488),(15,z14),(17,s2 0x192a611261124)]),(17,z412)]),(13,z6),(15,z22),(16,.b [(12,s2 0x92a111864524),(13,.b [(15,s0 0x9626612462118),(17,s0 0x9226192462518)]),(15,z1),(17,z0)])]),(12,.b [(10,z30),(11,.b [(13,s1 0x806226498598),(15,z169),(16,.b [(13,s1 0x9146224922588),(15,z14),(17,s0 0xa98a466111184)]),(17,z287)]),(13,z6),(15,z22),(16,.b [(11,z480),(13,.b [(15,z144),(17,s0 0xa98a464911184)]),(15,z1),(17,z0)])]),(13,z113),(15,z114),(16,.b [(10,z30),(11,.b [(12,z4),(13,.b [(15,s0 0x992a612461124),(17,s0 0x992a492461124)]),(15,s2 0x192a484461124),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,s2 0x192a484461124),(17,z0)]),(13,z6),(15,z22)]),(17,.b [(10,z30),(11,.b [(12,z287),(13,z128),(15,z106),(16,s2 0x92a244464524)]),(12,.b [(11,z4),(13,z103),(15,z106),(16,s2 0x92a244464524)]),(13,z496),(15,z337),(16,.b [(11,.b [(13,s0 0x9226191862518),(15,s0 0x6226186492518)]),(12,.b [(13,s0 0x9146264922588),(15,s1 0x1226192262518)]),(13,z128),(15,z106)])])]),(10,.b [(6,.b [(11,s0 0x946666492188),(12,.b [(13,s0 0x2946664612188),(15,s1 0x2626212248518),(16,.b [(15,z14),(17,z92)]),(17,.b [(15,s0 0x9626246188518),(16,s0 0x6946499212188)])]),(13,.b [(12,s0 0x2946664612188),(15,s1 0x2626212248518),(16,.b [(15,s1 0x8226246198518),(17,s1 0x8226186198518)]),(17,z498)]),(15,.b [(12,.b [(16,z14),(17,s0 0x9626186188518)]),(13,z91),(16,z11),(17,s0 0x2626186648518)]),(16,.b [(12,.b [(15,z14),(17,s0 0x8946466492188)]),(13,z91),(15,z11),(17,s0 0x2946466612188)]),(17,z12)]),(8,.b [(9,z126),(11,z231),(12,.b [(13,s2 0x1946118488588),(15,z415),(16,.b [(15,s0 0x998a619121184),(17,s0 0x998a499121184)]),(17,z35)]),(13,z6),(15,z416),(16,.b [(12,.b [(15,z14),(17,z282)]),(13,s2 0x1946118488588),(15,z11),(17,z35)])]),(9,z229),(11,z270),(12,.b [(9,z30),(11,.b [(13,s0 0x2546664892188),(15,z169),(16,.b [(13,z488),(15,s0 0x598a626121184),(17,s0 0x498a266124584)]),(17,z0)]),(13,z6),(15,z22),(16,.b [(11,z274),(13,.b [(15,s1 0x2146264892588),(17,s0 0xa98a464911184)]),(15,z1),(17,z0)])]),(13,z113),(15,z114),(16,.b [(9,z30),(11,.b [(12,z4),(13,s1 0x98a226124584),(15,s0 0x198a626461184),(17,z383)]),(12,.b [(11,z4),(13,z32),(15,.b [(13,s1 0xa92a211244524),(17,z18)]),(17,z0)]),(13,z6),(15,z22)]),(17,.b [(9,z191),(11,z185),(12,.b [(11,z64),(13,z128),(15,z106),(16,.b [(13,s0 0x8946264618588),(15,z18)])]),(13,z496),(15,z337),(16,.b [(11,z64),(12,.b [(13,s0 0xa146264612588),(15,s1 0x1226192262518)]),(13,z128),(15,z106)])])]),(11,.b [(6,.b [(12,z43),(13,.b [(12,s1 0x2806224612598),(15,.b [(16,s1 0x806264992598),(17,s0 0x6226246618518)]),(16,.b [(15,s1 0x9406218922598),(17,s1 0xa806124912598)]),(17,z498)]),(15,.b [(12,s1 0x2806218612598),(13,.b [(16,s0 0x4946619892188),(17,z288)]),(16,.b [(13,s1 0x9406224922598),(17,z192)]),(17,s0 0x2626186648518)]),(16,.b [(12,.b [(13,s1 0x406226662598),(15,z54),(17,z50)]),(13,.b [(15,z54),(17,z50)]),(15,.b [(13,s1 0xa226244918518),(17,z50)]),(17,.b [(13,s0 0x6226192618518),(15,z54)])]),(17,z12)]),(8,.b [(9,.b [(13,z413),(15,s1 0x2146218862588),(16,.b [(15,z14),(17,z225)]),(17,s0 0x2146199862588)]),(10,z231),(12,z43),(13,z6),(15,z416),(16,.b [(12,s2 0x192a444921124),(13,.b [(15,z54),(17,z282)]),(15,z415),(17,.b [(13,s0 0x6226192612518),(15,z54)])])]),(9,.b [(10,z168),(12,z36),(13,z6),(15,z22),(16,.b [(12,z289),(13,z147),(15,z1),(17,z0)])]),(10,z158),(12,z182),(13,z113),(15,z114),(16,.b [(9,.b [(12,s2 0x1626444922118),(13,z417),(15,s1 0x2146218892588),(17,z0)]),(10,z168),(12,z36),(13,z6),(15,z22)]),(17,.b [(9,.b [(12,z13),(13,z128),(15,z275),(16,.b [(13,s0 0x5626492622118),(15,s0 0x9146219862588)])]),(10,z185),(12,z36),(13,z496),(15,z337),(16,.b [(12,z13),(13,z128),(15,z106)])])]),(12,.b [(6,.b [(11,z43),(13,s0 0x946664992188),(15,.b [(13,s1 0x806219892598),(16,.b [(13,s0 0x9546624922188),(17,z192)]),(17,s0 0x2626186648518)]),(16,.b [(13,.b [(15,z144),(17,z228)]),(15,.b [(13,s0 0x9546624922188),(17,s0 0x6226246618518)]),(17,.b [(13,s0 0xa946464912188),(15,s0 0x6226186618518)])]),(17,z12)]),(8,.b [(9,.b [(13,z414),(15,s1 0x2146218862588),(16,.b [(15,z14),(17,z225)]),(17,z332)]),(10,.b [(13,z413),(15,s0 0x2626646612118),(16,.b [(15,s0 0x998a619121184),(17,s0 0x998a499121184)]),(17,z77)]),(11,z43),(13,z392),(15,z416),(16,.b [(13,z278),(15,z415),(17,.b [(13,s0 0x9146264922588),(15,s0 0x6226186612518)])])]),(9,.b [(10,.b [(11,z129),(13,z147),(15,s0 0x2626646612118),(16,.b [(15,s0 0x998a619121184),(17,s0 0x898a199124584)]),(17,z0)]),(11,z36),(13,z6),(15,z22),(16,.b [(11,z289),(13,z147),(15,z1),(17,z0)])]),(10,.b [(9,.b [(11,z129),(13,z338),(15,z318),(16,.b [(15,z14),(17,s0 0x4946266218588)]),(17,z0)]),(11,z36),(13,z6),(15,z22),(16,.b [(11,z138),(13,z226),(15,z1),(17,z0)])]),(11,z159),(13,z113),(15,z114),(16,.b [(9,.b [(11,s2 0x1226111862518),(13,z417),(15,s1 0x2146218892588),(17,z0)]),(10,.b [(11,z38),(13,z226),(15,.b [(13,z220),(17,s0 0xa626446612118)]),(17,z0)]),(11,z36),(13,z6),(15,z22)]),(17,.b [(9,.b [(11,z13),(13,z103),(15,z275),(16,.b [(13,s0 0x8946264918588),(15,s0 0x5626486622118)])]),(10,.b [(11,z13),(13,z80),(15,z106),(16,.b [(13,s0 0x8946264918588),(15,s0 0x5626486622118)])]),(11,z320),(13,z386),(15,z337),(16,.b [(11,z13),(13,z80),(15,z106)])])]),(13,.b [(6,z418),(8,s2 0x146118448588),(9,.b [(10,z592),(11,.b [(12,z4),(15,.b [(16,s0 0x6406619892198),(17,s0 0x692a246484524)]),(16,.b [(15,z224),(17,s0 0x9406499862198)]),(17,z0)]),(12,z139),(15,z22),(16,.b [(11,.b [(15,z224),(17,z166)]),(12,s2 0x192a446121124),(15,z1),(17,z0)])]),(10,.b [(9,z592),(11,s1 0x806226188598),(12,z139),(15,z22),(16,.b [(11,s2 0x946118618588),(12,.b [(15,s0 0xa546618612188),(17,z419)]),(15,z1),(17,z0)])]),(11,.b [(9,.b [(12,s1 0x806226618598),(15,s1 0x2146218892588),(16,.b [(15,z53),(17,s0 0x9406499922198)]),(17,z0)]),(10,.b [(12,s0 0x198a664861184),(15,s0 0x2626646492118),(16,.b [(12,z488),(15,z53),(17,s0 0xa406466612198)]),(17,z0)]),(12,s1 0x6226622598),(15,z22),(16,.b [(12,s2 0x1946118848588),(15,z1),(17,z0)])]),(12,z183),(15,z114),(16,.b [(9,.b [(11,.b [(15,s1 0x9146218862588),(17,z166)]),(12,s2 0x1626446122118),(15,s1 0x2146218892588),(17,z0)]),(10,.b [(11,z38),(12,.b [(15,z486),(17,s0 0xa546498612188)]),(15,s2 0x806199118598),(17,z0)]),(11,.b [(12,z4),(15,s2 0x806199118598),(17,z0)]),(12,z139),(15,z22)]),(17,s1 0x226486222118)]),(15,.b [(6,.b [(11,.b [(12,.b [(13,.b []),(16,z14),(17,z145)]),(13,.b [(16,s0 0x4946626492188),(17,z288)]),(16,.b [(13,s1 0x406266262598),(17,z145)]),(17,.b [(13,s0 0x6226192618518),(16,s0 0x4946626492188)])]),(12,.b [(13,.b [(16,s0 0x6946624612188),(17,z288)]),(16,.b [(13,s0 0x9546624922188),(17,s1 0x8406198862598)]),(17,.b [(13,s0 0x6226192618518),(16,s1 0x2626192248518)])]),(13,.b [(12,.b [(16,s0 0x6946624612188),(17,s0 0x9406198922598)]),(16,s1 0x806264892598),(17,z498)]),(16,z39),(17,z12)]),(8,s2 0x146124448588),(9,.b [(10,s2 0x406464492198),(11,.b [(12,z4),(13,z147),(16,z406),(17,z0)]),(12,.b [(11,z4),(13,z32),(16,z406),(17,z0)]),(13,z6),(16,z33)]),(10,.b [(9,s2 0x146124492588),(11,s2 0x146124612588),(12,.b [(11,z4),(13,z32),(16,z141),(17,z0)]),(13,z6),(16,z33)]),(11,.b [(9,.b [(12,s2 0x1146124862588),(13,z417),(16,s2 0x1626491122118),(17,z0)]),(10,s2 0x406464612198),(12,s2 0x406464912198),(13,z6),(16,z33)]),(12,.b [(9,.b [(11,s2 0x1146124862588),(13,z417),(16,s2 0x1626491122118),(17,z0)]),(10,.b [(11,z38),(13,s2 0x946126118588),(16,z141),(17,z0)]),(11,s2 0x146124912588),(13,z6),(16,z33)]),(13,z113),(16,z58),(17,s1 0x226492222118)]),(16,.b [(6,.b [(11,.b [(12,.b [(13,.b []),(15,z54),(17,z50)]),(13,.b [(15,z54),(17,z50)]),(15,.b [(13,s1 0xa226244918518),(17,z50)]),(17,.b [(13,s0 0x6226192618518),(15,z54)])]),(12,.b [(13,.b [(15,z144),(17,z228)]),(15,.b [(13,s0 0x9546624922188),(17,s0 0x6226246618518)]),(17,.b [(13,s0 0x6946498612188),(15,s0 0x6226186618518)])]),(13,.b [(12,.b [(15,z144),(17,z228)]),(15,s1 0x2226246218518),(17,z498)]),(15,z39),(17,z599)]),(8,.b [(9,.b [(13,z413),(15,z11),(17,z227)]),(10,.b [(12,.b [(15,z393),(17,z282)]),(13,z413),(15,z11),(17,z77)]),(11,.b [(12,.b [(13,s1 0x146226662588),(15,z393),(17,z282)]),(13,.b [(15,z393),(17,z282)]),(15,z415),(17,s2 0x92a644461124)]),(12,.b [(13,.b [(15,z144),(17,z228)]),(15,z415),(17,s2 0x92a644461124)]),(13,z6),(15,z416)]),(9,.b [(10,.b [(11,z38),(12,.b [(15,s0 0x992a646121124),(17,s0 0x998a466121184)]),(13,z147),(15,z11),(17,z0)]),(11,.b [(12,z4),(13,z147),(15,z406),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,z406),(17,z0)]),(13,z6),(15,z22)]),(10,.b [(9,.b [(11,.b [(15,z14),(17,z335)]),(12,.b [(15,z14),(17,z137)]),(13,z417),(15,z318),(17,z333)]),(11,.b [(12,z4),(13,.b [(12,s1 0xa146224612588),(15,s1 0xa226244912518),(17,s0 0xa226191912518)]),(15,z499),(17,s0 0x298a466491184)]),(12,.b [(11,z4),(13,z32),(15,z141),(17,z0)]),(13,z6),(15,z22)]),(11,.b [(9,.b [(12,.b [(13,s0 0x9406664922198),(15,z14),(17,s0 0x4806266618598)]),(13,z417),(15,s1 0x2146218892588),(17,z0)]),(10,.b [(12,.b [(13,s0 0xa406664612198),(15,z14),(17,s0 0xa546499212188)]),(13,.b [(12,s0 0xa406664612198),(15,s1 0xa92a244844524),(17,s0 0xa92a191844524)]),(15,z290),(17,z383)]),(12,.b [(13,z32),(15,z56),(17,z0)]),(13,z6),(15,z22)]),(12,.b [(9,.b [(11,.b [(13,s1 0x1146226262588),(15,z222),(17,s0 0xa98a466111184)]),(13,z417),(15,s1 0x2146218892588),(17,z0)]),(10,.b [(11,z38),(13,.b [(15,z500),(17,s0 0xa98a464911184)]),(15,z141),(17,z0)]),(11,.b [(13,.b [(15,s1 0xa226244612518),(17,s1 0x2546624892188)]),(15,z169),(17,z479)]),(13,z6),(15,z22)]),(13,z113),(15,z114),(17,z99)]),(17,.b [(6,.b [(11,.b [(12,.b [(13,.b []),(15,.b [(16,.c 3 5 8 11)]),(16,.b [])]),(13,.b [(15,.b [(16,.c 3 9 8 11)]),(16,.b [(15,.c 3 9 8 11)])]),(15,.b [(13,.b [(16,.c 3 9 8 11)]),(16,.b [])]),(16,.b [(13,.b [(15,.c 3 9 8 11)]),(15,.b [])])]),(12,.b [(13,.b [(15,.b [(16,.c 3 9 8 12)]),(16,.b [(15,.c 3 9 8 12)])]),(15,.b [(13,.b [(16,.c 3 9 8 12)]),(16,.b [])]),(16,.b [(13,.b [(15,.c 3 9 8 12)]),(15,.b [])])]),(13,.b [(12,.b [(15,.b [(16,.c 3 9 8 13)]),(16,.b [(15,.c 3 9 8 13)])]),(15,.b [(16,.b [])]),(16,.b [(15,.b [])])]),(15,.b [(12,.b [(13,.b [(16,.c 3 9 8 15)]),(16,.b [])]),(13,.b [(16,.b [])]),(16,.b [(13,.b [])])]),(16,.b [(12,.b [(13,.b [(15,.c 3 9 8 16)]),(15,.b [])]),(13,.b [(15,.b [])]),(15,.b [(13,.b [])])])]),(8,z389),(9,.b [(10,s0 0x98a199924584),(11,.b [(12,z497),(13,s1 0x2406624892198),(15,z380),(16,s2 0x192a611121124)]),(12,.b [(11,z497),(13,z32),(15,z380),(16,s2 0x192a611121124)]),(13,z6),(15,s1 0x92a612221124),(16,z81)]),(10,.b [(9,z191),(11,z493),(12,.b [(11,z64),(13,z32),(15,.b [(13,z501),(16,z18)]),(16,.b [(13,z501),(15,z18)])]),(13,z6),(15,s1 0x92a612221124),(16,z81)]),(11,.b [(9,.b [(12,z412),(13,z417),(15,z586),(16,s2 0x1626611122118)]),(10,z473),(12,z584),(13,z6),(15,s1 0x92a612221124),(16,z81)]),(12,.b [(9,.b [(11,z13),(13,z80),(15,z586),(16,s2 0x1626611122118)]),(10,.b [(11,z13),(13,z80),(15,.b [(13,z420),(16,z53)]),(16,.b [(13,z420),(15,z53)])]),(11,z320),(13,s0 0x946264998588),(15,s1 0x92a612221124),(16,z81)]),(13,z235),(15,s1 0x226612222118),(16,z78)])]
def t_7_15 : PNode := .b [(6,z381),(8,z382),(9,.b [(6,.b [(11,.b [(13,.b [(16,s1 0x226249998518),(17,z92)]),(14,s1 0x226218998518),(16,s1 0x226248998518),(17,s0 0x2406199862598)]),(12,.b [(13,z414),(14,.b [(16,.b [(17,.k 31 786529 43480848 90299844)]),(17,s0 0x5226249898518)]),(16,z94),(17,.b [(14,s0 0x5226249898518),(16,s0 0xa546466122188)])]),(13,.b [(14,z29),(16,z94),(17,.b [(14,s0 0x5226249898518),(16,s0 0x5226219898518)])]),(14,s1 0x226218898518),(16,s1 0x226248898518),(17,z12)]),(8,z390),(10,z468),(11,.b [(10,z30),(12,.b [(13,z32),(14,s0 0x192a649261124),(16,s0 0x192a619261124),(17,z412)]),(13,.b [(12,s2 0x92a111864524),(14,z3),(16,.b [(14,s0 0x992a611861124),(17,s2 0x192a611261124)]),(17,z0)]),(14,.b [(12,s0 0x192a646261124),(13,z3),(16,.b [(13,s0 0x992a611861124),(17,s0 0x4a26246498518)]),(17,z0)]),(16,z16)]),(12,.b [(10,z30),(11,.b [(13,.b [(14,z236),(16,s1 0x1946262188588),(17,s0 0x9146198922588)]),(14,z169),(16,s0 0x1626619262118),(17,z287)]),(13,.b [(11,z480),(14,s0 0x292a644991124),(16,s0 0x1626618662118),(17,z142)]),(14,.b [(11,s0 0x192a646261124),(13,s0 0x292a644991124),(16,.b [(13,s1 0x92a246264524),(17,s1 0x192a612261124)]),(17,z0)]),(16,z16)]),(13,.b [(10,z30),(11,.b [(12,z4),(14,s2 0x92a118464524),(16,.b [(14,s0 0x992a612461124),(17,s0 0x9406499862198)]),(17,z0)]),(12,.b [(11,z4),(14,s0 0x192a648661124),(16,s0 0x192a618661124),(17,s0 0x298a198644584)]),(14,.b [(11,.b [(16,s0 0x692a612491124),(17,s0 0xa98a192444584)]),(12,s1 0xa26211898518),(16,s0 0x192a612661124),(17,s0 0x298a192644584)]),(16,z16)]),(14,z237),(16,z238),(17,.b [(10,z30),(11,.b [(12,z287),(13,.b [(14,s0 0x892a246464524),(16,s1 0x1946262188588)]),(14,.b [(13,z31),(16,s0 0x9626449862118)]),(16,z115)]),(12,.b [(11,z4),(13,z103),(14,.b [(13,z31),(16,s1 0x9626448862118)]),(16,z115)]),(13,.b [(11,.b [(14,s0 0x5946261888588),(16,s0 0x9226119862518)]),(12,z103),(14,z402),(16,z115)]),(14,z337),(16,s0 0xa26119998518)])]),(10,.b [(6,.b [(11,s0 0x946666492188),(12,.b [(13,s0 0x2946664612188),(14,s1 0x2626212248518),(16,z94),(17,.b [(14,s0 0x9626246188518),(16,s0 0x6946499212188)])]),(13,.b [(12,s0 0x2946664612188),(14,z29),(16,z94),(17,.b [(14,z489),(16,s1 0x1626248988518)])]),(14,.b [(12,.b [(16,s1 0x1626248988518),(17,s0 0x6626249248518)]),(13,z29),(16,z94),(17,s0 0x1626249988518)]),(16,.b [(12,.b [(14,s1 0x1626218988518),(17,s0 0x8946466492188)]),(13,.b [(14,s1 0x8226246198518),(17,s0 0x8946466492188)]),(14,s1 0x2626212248518),(17,s0 0x2946466612188)]),(17,z12)]),(8,.b [(9,z126),(11,z231),(12,.b [(13,s2 0x626446192118),(14,z415),(16,s2 0x198a491121184),(17,z35)]),(13,.b [(12,z326),(14,z327),(16,s2 0x198a491121184),(17,z35)]),(14,z416),(16,z269)]),(9,z229),(11,z270),(12,.b [(9,z30),(11,.b [(13,s0 0x2546664892188),(14,z169),(16,s0 0x1626619262118),(17,z0)]),(13,.b [(11,s0 0x198a664861184),(14,s0 0x292a644991124),(16,s0 0x1626618662118),(17,z0)]),(14,.b [(11,s0 0x192a646261124),(13,s0 0x292a644991124),(16,.b [(13,s1 0x92a246264524),(17,s1 0x192a612261124)]),(17,z0)]),(16,z16)]),(13,.b [(9,z30),(11,.b [(12,z4),(14,s0 0x198a662461184),(16,s1 0x98a262124584),(17,z0)]),(12,.b [(11,z4),(14,s0 0x192a648661124),(16,s0 0x192a618661124),(17,z0)]),(14,.b [(11,s0 0x2546662492188),(12,.b [(16,z396),(17,s0 0xa146198612588)]),(16,s0 0x192a612661124),(17,z0)]),(16,z16)]),(14,z237),(16,z238),(17,.b [(9,z191),(11,z185),(12,.b [(11,z64),(13,z32),(14,.b [(13,s0 0xa92a244644524),(16,s1 0x1406662262198)]),(16,z115)]),(13,.b [(11,z64),(12,.b [(14,z487),(16,s1 0x98a261864584)]),(14,z3),(16,z115)]),(14,z337),(16,s0 0xa26119998518)])]),(11,.b [(6,.b [(12,z43),(13,.b [(12,.b [(14,z236),(16,s1 0x226249998518),(17,s0 0x9406198922598)]),(14,.b [(16,s1 0x1626248988518),(17,s0 0x6226246618518)]),(16,.b [(14,z489),(17,z194)]),(17,.b [(14,z489),(16,z194)])]),(14,.b [(12,s1 0x2226218618518),(13,.b [(16,s1 0x1626248988518),(17,z492)]),(16,.b [(13,z233),(17,z194)]),(17,s0 0x1626249988518)]),(16,.b [(12,s1 0x2226248618518),(13,.b [(14,s1 0xa226244918518),(17,z50)]),(14,.b [(13,s1 0xa226244918518),(17,z50)]),(17,s0 0x1626219988518)]),(17,z12)]),(8,.b [(9,.b [(13,.b [(16,s1 0x2146261862588),(17,z225)]),(14,s1 0x226218992518),(16,z339),(17,s0 0x2146199862588)]),(10,z231),(12,z43),(13,.b [(12,s2 0x192a444921124),(14,z415),(16,s2 0x198a491121184),(17,.b [(14,s0 0x5946261888588),(16,z272)])]),(14,z416),(16,z269)]),(9,.b [(10,z168),(12,z36),(13,.b [(12,z289),(14,z3),(16,z116),(17,z0)]),(14,.b [(12,s1 0x92a212624524),(13,z3),(16,z116),(17,s0 0x1a26246648518)]),(16,z16)]),(10,z158),(12,z182),(13,.b [(9,.b [(12,s2 0x1626444922118),(14,.b [(16,s0 0x692a612611124),(17,s0 0xa98a192444584)]),(16,s1 0x946262218588),(17,z0)]),(10,z168),(12,z36),(14,.b [(12,z223),(16,s0 0x192a612661124),(17,z0)]),(16,z16)]),(14,z237),(16,z238),(17,.b [(9,.b [(12,z13),(13,.b [(14,s0 0x6146261892588),(16,z477)]),(14,z275),(16,z115)]),(10,z185),(12,z36),(13,.b [(12,z13),(14,z3),(16,z115)]),(14,z337),(16,s0 0xa26119998518)])]),(12,.b [(6,.b [(11,z43),(13,s0 0x946664992188),(14,.b [(13,s1 0x226219898518),(16,.b [(13,s1 0x8406261862598),(17,z194)]),(17,s0 0x1626249988518)]),(16,.b [(13,s1 0x226249898518),(14,.b [(13,s1 0xa626211848518),(17,s0 0x6226246618518)]),(17,s0 0x1626219988518)]),(17,z12)]),(8,.b [(9,.b [(13,z414),(14,.b [(16,s1 0x1806262618598),(17,z225)]),(16,z339),(17,z332)]),(10,.b [(13,z278),(14,s0 0x192a649921124),(16,z482),(17,z77)]),(11,z43),(13,z392),(14,z416),(16,z269)]),(9,.b [(10,.b [(11,z129),(13,z226),(14,s0 0x192a649921124),(16,z482),(17,z0)]),(11,z36),(13,.b [(11,z289),(14,z3),(16,s1 0x98a261224584),(17,z142)]),(14,.b [(11,s1 0x92a212624524),(13,z3),(16,z116),(17,s0 0x1a26246648518)]),(16,z16)]),(10,.b [(9,.b [(11,z129),(13,z338),(14,z318),(16,s0 0x1626619922118),(17,z0)]),(11,z36),(13,.b [(11,z502),(14,z3),(16,s1 0x98a261224584),(17,z0)]),(14,.b [(11,z499),(13,z3),(16,.b [(13,s0 0x592a612621124),(17,s0 0x492a246624524)]),(17,z0)]),(16,z16)]),(11,z159),(13,z160),(14,z237),(16,z238),(17,.b [(9,.b [(11,z13),(13,z103),(14,z275),(16,z115)]),(10,.b [(11,z13),(13,z80),(14,.b [(13,s0 0x8946264918588),(16,z394)]),(16,z115)]),(11,z320),(13,z386),(14,z337),(16,s0 0xa26119998518)])]),(13,.b [(6,.b [(11,.b [(12,.b [(14,z236),(16,s1 0x226249998518),(17,z145)]),(14,.b [(16,s1 0x2626246248518),(17,s0 0x6226246618518)]),(16,.b [(14,s0 0x4946662492188),(17,z194)]),(17,.b [(14,s0 0x4946662492188),(16,z194)])]),(12,.b [(14,s1 0x226219898518),(16,s1 0x226249898518),(17,.b [(14,.b [(16,.k 31 786529 27913858 131249448)]),(16,s0 0x6946498612188)])]),(14,z44),(16,.b [(12,s1 0x226249898518),(14,s1 0x2226246218518),(17,s0 0x1626219988518)]),(17,z12)]),(8,.b [(9,.b [(14,z29),(16,z339),(17,z332)]),(10,.b [(12,z326),(14,z327),(16,z482),(17,z77)]),(11,.b [(12,z278),(14,z415),(16,s2 0x198a491121184),(17,.b [(14,z393),(16,z272)])]),(12,z392),(14,z416),(16,z269)]),(9,.b [(10,.b [(11,z38),(12,z326),(14,z327),(16,z482),(17,z0)]),(11,.b [(12,z4),(14,s2 0x198a461121184),(16,z116),(17,z0)]),(12,z139),(14,z37),(16,z16)]),(10,.b [(9,.b [(11,.b [(16,s1 0x2146262492588),(17,s0 0xa146198492588)]),(12,z338),(14,z318),(16,s0 0x1626619922118),(17,z0)]),(11,.b [(12,z502),(14,z499),(16,s0 0x1626619862118),(17,z0)]),(12,z139),(14,z37),(16,z16)]),(11,.b [(9,.b [(12,s2 0x1626446122118),(14,s2 0x1626449122118),(16,s1 0x946262218588),(17,z0)]),(10,.b [(12,s0 0x198a664861184),(14,s0 0x198a661861184),(16,s0 0x192a619861124),(17,z0)]),(12,z139),(14,z37),(16,z16)]),(12,z183),(14,z237),(16,z238),(17,.b [(9,.b [(11,.b [(14,s0 0xa92a246444524),(16,s0 0x9226119862518)]),(12,z103),(14,z275),(16,z115)]),(10,.b [(11,z38),(12,.b [(14,z487),(16,z394)]),(14,z15),(16,z115)]),(11,.b [(12,z4),(14,z15),(16,z115)]),(12,z386),(14,z337),(16,s0 0xa26119998518)])]),(14,.b [(6,s1 0x226218888518),(8,.b [(9,s1 0x226218892518),(10,.b [(12,.b [(16,s0 0x492a619861124),(17,s0 0xa806199118598)]),(13,z29),(16,z482),(17,z77)]),(11,.b [(12,s1 0x2226218612518),(13,.b [(16,s0 0x4626619892118),(17,z31)]),(16,s2 0x198a491121184),(17,s1 0x626618892118)]),(12,.b [(13,s1 0x226219892518),(16,s2 0x198a491121184),(17,s1 0x626618892118)]),(13,z44),(16,z269)]),(9,.b [(10,s1 0xa26218848518),(11,.b [(12,z4),(13,z330),(16,z116),(17,z0)]),(12,.b [(11,z4),(13,z32),(16,z116),(17,z0)]),(13,z37),(16,z16)]),(10,.b [(9,s1 0x226218862518),(11,s1 0x226218922518),(12,.b [(11,z4),(13,z32),(16,.b [(13,s0 0x592a618621124),(17,z391)]),(17,z0)]),(13,z37),(16,z16)]),(11,.b [(9,.b [(12,s1 0x2226218492518),(13,s2 0x1226118462518),(16,s1 0x946262218588),(17,z0)]),(10,s2 0x546461212188),(12,s1 0xa26218488518),(13,z37),(16,z16)]),(12,.b [(9,.b [(11,s1 0x2226218492518),(13,s1 0xa26219218518),(16,s1 0x946262218588),(17,z0)]),(10,.b [(11,z38),(13,z140),(16,.b [(13,s0 0x592a618921124),(17,s0 0xa406466612198)]),(17,z0)]),(11,s1 0x226218622518),(13,s1 0x226219222518),(16,z16)]),(13,z161),(16,z238),(17,.b [(9,.b [(11,.b [(13,s0 0x9146261862588),(16,s0 0x9226119862518)]),(12,.b [(13,s0 0x4946262618588),(16,z477)]),(13,z15),(16,z115)]),(10,.b [(11,z38),(12,.b [(13,s0 0x8946261918588),(16,z394)]),(13,z15),(16,z115)]),(11,.b [(12,z4),(13,z15),(16,z115)]),(12,.b [(11,z4),(13,z15),(16,z115)]),(13,z321),(16,s0 0xa26119998518)])]),(16,.b [(6,s1 0x226248888518),(8,s2 0x6191118598),(9,.b [(10,s1 0xa26248848518),(11,.b [(12,z4),(13,.b [(14,s0 0x6406661892198),(17,z379)]),(14,s2 0x198a461121184),(17,z0)]),(12,.b [(11,z4),(13,z32),(14,s2 0x198a461121184),(17,z0)]),(13,.b [(11,.b [(14,s0 0x6406662492198),(17,z166)]),(12,s1 0x2226249212518),(14,z3),(17,z0)]),(14,.b [(11,.b [(13,s0 0x9406661862198),(17,s0 0x492a246624524)]),(12,.b [(13,s0 0x992a644921124),(17,s0 0x492a246624524)]),(13,z3),(17,s0 0x1a26246648518)])]),(10,.b [(9,s1 0x226248862518),(11,s1 0x226248922518),(12,.b [(11,z4),(13,z32),(14,.b [(13,s0 0x592a648621124),(17,s0 0x5226249922518)]),(17,z0)]),(13,.b [(11,s2 0x1806191248598),(12,.b [(14,z148),(17,z419)]),(14,z3),(17,z0)]),(14,.b [(11,z499),(12,.b [(13,z148),(17,s0 0x492a246624524)]),(13,z3),(17,z0)])]),(11,.b [(9,.b [(12,s1 0x2226248492518),(13,.b [(14,z104),(17,s0 0x4806266618598)]),(14,.b [(13,z104),(17,s0 0x6226246492518)]),(17,z0)]),(10,s2 0x546491212188),(12,s1 0xa26248488518),(13,.b [(12,s2 0x806191918598),(14,z3),(17,z0)]),(14,.b [(12,s0 0x192a646261124),(13,z3),(17,z0)])]),(12,.b [(9,.b [(11,s1 0x2226248492518),(13,s1 0xa26249218518),(14,.b [(13,z500),(17,s0 0x4806266618598)]),(17,z0)]),(10,.b [(11,z38),(13,s2 0x1806192448598),(14,.b [(13,s0 0x592a648921124),(17,s0 0x8806199918598)]),(17,z0)]),(11,s1 0x226248622518),(13,s1 0x226249222518),(14,.b [(11,s0 0x192a646261124),(13,s0 0x292a644991124),(17,z0)])]),(13,.b [(9,.b [(11,.b [(14,s1 0x9226244862518),(17,z166)]),(12,s2 0x1546492122188),(14,s1 0x2226244892518),(17,z0)]),(10,.b [(11,z38),(12,.b [(14,s0 0x592a648921124),(17,s0 0xa546498612188)]),(14,s2 0x806199118598),(17,z0)]),(11,.b [(12,z4),(14,s2 0x806199118598),(17,z0)]),(12,s2 0x546492112188),(14,s1 0xa26244888518)]),(14,z237),(17,s1 0x6662222198)]),(17,.b [(6,.b [(11,.b [(12,.b [(13,.b []),(14,.b [(16,.c 3 5 8 11)]),(16,.b [])]),(13,.b [(14,.b [(16,.c 3 7 8 11)]),(16,.b [])]),(14,.b [(13,.b [(16,.c 3 7 8 11)]),(16,.b [])]),(16,.b [(13,.b []),(14,.b [])])]),(12,.b [(13,.b [(14,.b [(16,.c 3 7 8 12)]),(16,.b [(14,.c 3 7 8 12)])]),(14,.b [(13,.b [(16,.c 3 7 8 12)]),(16,.b [])]),(16,.b [(13,.b [(14,.c 3 7 8 12)]),(14,.b [])])]),(13,.b [(12,.b [(14,.b [(16,.c 3 7 8 13)]),(16,.b [(14,.c 3 7 8 13)])]),(14,.b [(16,.b [])]),(16,.b [(14,.b [])])]),(14,.b [(12,.b [(13,.b [(16,.c 3 7 8 14)]),(16,.b [])]),(13,.b [(16,.b [])]),(16,.b [(13,.b [])])]),(16,.b [(12,.b [(13,.b [(14,.c 3 7 9 12)]),(14,.b [])]),(13,.b [(14,.b [])]),(14,.b [(13,.b [])])])]),(8,z389),(9,.b [(10,s0 0x98a199924584),(11,.b [(12,z497),(13,.b [(14,z31),(16,s1 0x998a462121184)]),(14,z380),(16,z116)]),(12,.b [(11,z497),(13,z32),(14,z380),(16,z116)]),(13,.b [(11,.b [(14,s0 0x898a191924584),(16,s1 0x1406662262198)]),(12,z142),(14,s0 0x298a191984584),(16,z116)]),(14,s1 0x98a492221184),(16,s1 0x98a462221184)]),(10,.b [(9,z191),(11,z493),(12,.b [(11,z64),(13,z32),(14,.b [(13,z501),(16,s1 0x1626648862118)]),(16,.b [(13,z501),(14,s1 0x1626618862118)])]),(13,.b [(11,z64),(12,.b [(14,z148),(16,z419)]),(14,z3),(16,.b [(12,z419),(14,s1 0x298a464891184)])]),(14,s1 0x98a492221184),(16,s1 0x98a462221184)]),(11,.b [(9,.b [(12,z412),(13,.b [(14,s0 0xa98a191844584),(16,z503)]),(14,s1 0x298a492211184),(16,s1 0x298a462211184)]),(10,z473),(12,z584),(13,.b [(12,z13),(14,z3),(16,.b [(12,s1 0x298a461891184),(14,s1 0x298a464891184)])]),(14,s1 0x98a492221184),(16,s1 0x98a462221184)]),(12,.b [(9,.b [(11,z13),(13,z80),(14,s1 0x298a492211184),(16,s1 0x298a462211184)]),(10,.b [(11,z13),(13,z80),(14,.b [(13,z420),(16,s1 0x98a198864584)]),(16,.b [(13,z420),(14,s1 0x98a198864584)])]),(11,z320),(13,s0 0x946264998588),(14,s1 0x98a492221184),(16,s1 0x98a462221184)]),(13,.b [(9,.b [(11,.b [(14,s0 0xa98a192444584),(16,s1 0xa98a462111184)]),(12,s0 0x298a198644584),(14,s0 0x298a192644584),(16,s1 0x298a462211184)]),(10,.b [(11,z38),(12,.b [(14,s0 0x592a648921124),(16,s0 0x598a498921184)]),(14,z15),(16,.b [(12,z420),(14,s1 0x98a198864584)])]),(11,.b [(12,z4),(14,z15),(16,.b [(12,s1 0x298a462491184),(14,s2 0x98a198464584)])]),(12,z588),(14,z589),(16,s1 0x98a462221184)]),(14,s1 0x226612222118),(16,s1 0x6662222198)])]
def t_7_16 : PNode := .b [(6,z381),(8,z382),(9,.b [(6,.b [(11,.b [(13,.b [(15,s1 0x8406249262598),(17,z92)]),(14,.b [(15,s0 0x9546649222188),(17,z92)]),(15,z94),(17,s0 0x2406199862598)]),(12,.b [(13,z414),(14,.b [(15,s0 0xa546646122188),(17,z92)]),(15,z94),(17,s1 0x2406188862598)]),(13,.b [(14,z29),(15,z94),(17,s1 0x2406188862598)]),(14,.b [(13,z29),(15,z401),(17,s1 0x2406188862598)]),(15,s1 0x806248892598),(17,z12)]),(8,z390),(10,z468),(11,.b [(10,z30),(12,.b [(13,z32),(14,.b [(13,z236),(15,s1 0x1006262662598),(17,s1 0x9226122462518)]),(15,.b [(13,s1 0x298a249244584),(14,s0 0x698a649211184),(17,s0 0x9226126462518)]),(17,z412)]),(13,.b [(12,s2 0x92a111864524),(14,z3),(15,.b [(14,s1 0xa98a244844584),(17,s0 0x9226126462518)]),(17,z0)]),(14,.b [(12,s2 0x92a111864524),(13,z3),(15,z28),(17,z0)]),(15,z16)]),(12,.b [(10,z30),(11,.b [(13,.b [(14,z236),(15,s1 0x9146248922588),(17,s0 0x9146198922588)]),(14,.b [(13,z236),(15,s0 0xa98a646111184),(17,z379)]),(15,s1 0x806262498598),(17,s0 0x292a466191124)]),(13,.b [(11,z480),(14,z3),(15,s1 0x2006249892598),(17,s0 0x292a464991124)]),(14,.b [(11,z480),(13,z3),(15,z28),(17,z0)]),(15,z16)]),(13,.b [(10,z30),(11,.b [(12,z4),(14,s2 0x92a118464524),(15,.b [(14,s0 0x6406649892198),(17,z379)]),(17,z0)]),(12,.b [(11,z4),(14,s2 0x92a118464524),(15,s1 0x2006249892598),(17,s0 0x298a198644584)]),(14,.b [(11,.b [(15,s0 0x9406649862198),(17,s0 0xa98a192444584)]),(12,s2 0x92a112464524),(15,z28),(17,s0 0x298a192644584)]),(15,z16)]),(14,.b [(10,z30),(11,.b [(12,z4),(13,s2 0x192a448461124),(15,.b [(13,s1 0x806266198598),(17,s0 0x9146189922588)]),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,.b [(13,s0 0x698a648611184),(17,s0 0x9146189922588)]),(17,z0)]),(13,.b [(11,.b [(15,z396),(17,s0 0x992a461861124)]),(12,.b [(15,s0 0x9546648922188),(17,s1 0x892a121864524)]),(15,s1 0x806264898598),(17,s0 0x292a461991124)]),(15,z16)]),(15,s2 0x18a184444584),(17,s2 0x18a244444584)]),(10,.b [(6,.b [(11,s0 0x946666492188),(12,.b [(13,s0 0x2946664612188),(14,.b [(15,.b [(17,.k 31 786529 43480848 90299844)]),(17,z92)]),(15,z94),(17,s1 0x2626122248518)]),(13,.b [(12,s0 0x2946664612188),(14,z29),(15,z94),(17,s1 0x2626122248518)]),(14,.b [(12,.b [(15,s0 0x8946646492188),(17,s1 0x9626122188518)]),(13,z29),(15,s0 0x2946646612188),(17,s1 0x2626122248518)]),(15,.b [(12,.b [(14,z408),(17,s0 0x9626126188518)]),(13,.b [(14,z408),(17,s1 0x9626122188518)]),(14,s0 0x2946646612188),(17,s0 0x2626126648518)]),(17,z12)]),(8,.b [(9,z126),(11,z231),(12,.b [(13,s2 0x626446192118),(14,.b [(15,s0 0x998a649121184),(17,s0 0x8626466192118)]),(15,s2 0x1946184488588),(17,z35)]),(13,.b [(12,z326),(14,z327),(15,s2 0x1946184488588),(17,z35)]),(14,.b [(12,.b [(15,z232),(17,z421)]),(13,z29),(15,s2 0x1946184488588),(17,z35)]),(15,z16)]),(9,z229),(11,z270),(12,.b [(9,z30),(11,.b [(13,s0 0x2546664892188),(14,.b [(13,s0 0x598a662121184),(15,s0 0xa98a646111184),(17,s0 0x498a266124584)]),(15,s1 0x98a262124584),(17,s0 0x292a466191124)]),(13,.b [(11,s0 0x198a664861184),(14,z3),(15,.b [(14,s0 0xa98a644911184),(17,s0 0x498a264924584)]),(17,s0 0x292a464991124)]),(14,.b [(11,z274),(13,z3),(15,z28),(17,z0)]),(15,z16)]),(13,.b [(9,z30),(11,.b [(12,z4),(14,s0 0x198a662461184),(15,s1 0x98a262124584),(17,z0)]),(12,.b [(11,z4),(14,.b [(15,s1 0x9806249248598),(17,z31)]),(15,.b [(14,s2 0x98a198464584),(17,s0 0xa92a118644524)]),(17,s0 0x2626464992118)]),(14,.b [(11,s0 0x2546662492188),(12,.b [(15,s0 0xa546648612188),(17,s0 0xa146198612588)]),(15,z28),(17,s0 0x2626461992118)]),(15,z16)]),(14,.b [(9,z30),(11,.b [(12,z4),(13,s0 0x198a662461184),(15,s0 0x2546649892188),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,.b [(13,s1 0x2146249892588),(17,s1 0x2546648892188)]),(17,z0)]),(13,.b [(11,s0 0x198a661861184),(12,.b [(15,s0 0xa546648612188),(17,z487)]),(15,.b [(12,s0 0xa546648612188),(17,z487)]),(17,s0 0x292a461991124)]),(15,z16)]),(15,s2 0x18a184444584),(17,s2 0x18a244444584)]),(11,.b [(6,.b [(12,z43),(13,.b [(12,.b [(14,z236),(15,s1 0x406262662598),(17,s0 0x9406198922598)]),(14,.b [(15,s1 0x9406248922598),(17,z492)]),(15,.b [(14,z489),(17,z194)]),(17,.b [(14,z489),(15,s0 0x6226126618518)])]),(14,.b [(12,.b [(13,z233),(15,z284),(17,s1 0x9406188922598)]),(13,.b [(15,z284),(17,z492)]),(15,.b [(13,z233),(17,z194)]),(17,.b [(13,z233),(15,z284)])]),(15,.b [(12,s1 0x2806248612598),(13,.b [(14,z408),(17,s1 0x9406188922598)]),(14,.b [(13,s1 0xa806244912598),(17,s0 0x9406189922598)]),(17,s0 0x2626126648518)]),(17,z12)]),(8,.b [(9,.b [(13,.b [(15,s1 0x8146249262588),(17,z225)]),(14,.b [(15,s0 0x9546649222188),(17,z225)]),(15,z339),(17,s0 0x2146199862588)]),(10,z231),(12,z43),(13,.b [(12,s2 0x192a444921124),(14,.b [(15,s1 0x146266262588),(17,s0 0x992a461921124)]),(15,.b [(14,s1 0x146266262588),(17,s0 0x8146199862588)]),(17,s2 0x98a644461184)]),(14,.b [(12,s2 0x192a444921124),(13,.b [(15,z232),(17,s0 0x8146199862588)]),(15,.b [(13,z233),(17,s0 0x8146199862588)]),(17,s2 0x98a644461184)]),(15,z16)]),(9,.b [(10,z168),(12,z36),(13,.b [(12,z289),(14,z3),(15,z116),(17,z0)]),(14,.b [(12,z289),(13,z3),(15,z28),(17,z0)]),(15,z16)]),(10,z158),(12,z182),(13,.b [(9,.b [(12,s2 0x1626444922118),(14,.b [(15,s0 0x9406649922198),(17,s0 0xa98a192444584)]),(15,z239),(17,z0)]),(10,z168),(12,z36),(14,.b [(12,z223),(15,z28),(17,s0 0x2626461992118)]),(15,z16)]),(14,.b [(9,.b [(12,s2 0x1626444922118),(13,.b [(15,z503),(17,z377)]),(15,z239),(17,z0)]),(10,z168),(12,z36),(13,.b [(12,s0 0x298a661191184),(15,.b [(12,s1 0x2146249892588),(17,s1 0x2546648892188)]),(17,s0 0x292a461991124)]),(15,z16)]),(15,s2 0x18a184444584),(17,s2 0x18a244444584)]),(12,.b [(6,.b [(11,z43),(13,s0 0x946664992188),(14,.b [(13,.b [(15,s0 0x9546648922188),(17,z492)]),(15,.b [(13,s0 0xa946644912188),(17,z194)]),(17,.b [(13,z492),(15,s0 0x6226126618518)])]),(15,.b [(13,s1 0x806249892598),(14,.b [(13,s0 0xa946644912188),(17,s0 0x9406189922598)]),(17,s0 0x2626126648518)]),(17,z12)]),(8,.b [(9,.b [(13,z414),(14,.b [(15,s0 0xa546646122188),(17,z225)]),(15,z339),(17,z332)]),(10,.b [(13,z278),(14,.b [(15,s0 0x998a649121184),(17,z324)]),(15,z339),(17,s0 0x2626466612118)]),(11,z43),(13,z392),(14,.b [(13,z278),(15,.b [(13,s1 0x146266262588),(17,z272)]),(17,s2 0x98a644461184)]),(15,z16)]),(9,.b [(10,.b [(11,z129),(13,z226),(14,.b [(15,s0 0x998a649121184),(17,s0 0x898a199124584)]),(15,z116),(17,s0 0x2626466612118)]),(11,z36),(13,.b [(11,z289),(14,z3),(15,s1 0x98a261224584),(17,z142)]),(14,.b [(11,z289),(13,z3),(15,z28),(17,z0)]),(15,z16)]),(10,.b [(9,.b [(11,z129),(13,z338),(14,.b [(15,s1 0x1006262662598),(17,s0 0x4946266218588)]),(15,z239),(17,z575)]),(11,z36),(13,.b [(11,z502),(14,z3),(15,s1 0x98a261224584),(17,z0)]),(14,.b [(11,z138),(13,z3),(15,z28),(17,z0)]),(15,z16)]),(11,z159),(13,z160),(14,.b [(9,.b [(11,s2 0x1226111862518),(13,s2 0x1226112462518),(15,z239),(17,z0)]),(10,.b [(11,z38),(13,z226),(15,.b [(13,s2 0x2626446492118),(17,s0 0xa92a449911124)]),(17,z0)]),(11,z36),(13,.b [(11,s0 0x198a661261184),(15,s0 0x2546648992188),(17,s0 0x292a461991124)]),(15,z16)]),(15,s2 0x18a184444584),(17,s2 0x18a244444584)]),(13,.b [(6,.b [(11,.b [(12,.b [(14,z236),(15,s1 0x8406249862598),(17,z145)]),(14,.b [(15,s1 0x406266262598),(17,z145)]),(15,.b [(14,s0 0x4946662492188),(17,z194)]),(17,.b [(14,s0 0x4946662492188),(15,s0 0x6226126618518)])]),(12,.b [(14,.b [(15,s0 0x9546648922188),(17,.b [(15,.k 31 786529 53075330 80967464)])]),(15,s1 0x2806249212598),(17,s1 0x2806189212598)]),(14,z44),(15,.b [(12,s1 0x806249892598),(14,s1 0x2806246212598),(17,s0 0x2626126648518)]),(17,z12)]),(8,.b [(9,.b [(14,z29),(15,z339),(17,z332)]),(10,.b [(12,z326),(14,z327),(15,z339),(17,s0 0x2626466612118)]),(11,.b [(12,z278),(14,s2 0x192a449121124),(15,.b [(14,s1 0x806266198598),(17,z324)]),(17,s2 0x98a644461184)]),(12,z392),(14,z44),(15,z16)]),(9,.b [(10,.b [(11,z38),(12,z326),(14,z327),(15,z116),(17,s0 0x2626466612118)]),(11,.b [(12,z4),(14,z330),(15,z116),(17,z0)]),(12,z139),(14,z37),(15,z16)]),(10,.b [(9,.b [(11,.b [(15,s1 0x2146262492588),(17,s0 0xa146198492588)]),(12,z338),(14,z29),(15,z239),(17,z575)]),(11,.b [(12,z502),(14,z140),(15,.b [(12,s1 0xa146248612588),(14,s1 0x806266198598),(17,z272)]),(17,s0 0x292a466491124)]),(12,z139),(14,z37),(15,z16)]),(11,.b [(9,.b [(12,s2 0x1626446122118),(14,s2 0x1626449122118),(15,z239),(17,z0)]),(10,.b [(12,s0 0x198a664861184),(14,s0 0x198a661861184),(15,.b [(12,s1 0x98a261864584),(14,s0 0xa406646612198),(17,s0 0xa92a119844524)]),(17,s0 0x2626466492118)]),(12,z139),(14,z37),(15,z16)]),(12,z183),(14,z111),(15,s2 0x18a184444584),(17,s2 0x18a244444584)]),(14,.b [(6,.b [(11,.b [(12,.b [(13,z233),(15,z284),(17,z145)]),(13,.b [(15,z284),(17,z145)]),(15,.b [(13,z233),(17,z194)]),(17,.b [(13,z233),(15,z284)])]),(12,.b [(13,.b [(15,s0 0x9546648922188),(17,s0 0x9406198922598)]),(15,.b [(13,s0 0x6946648612188),(17,z194)]),(17,.b [(13,s0 0x9406264922598),(15,s0 0x6226126618518)])]),(13,z44),(15,s0 0x946649992188),(17,z12)]),(8,.b [(9,.b [(13,z29),(15,z401),(17,z332)]),(10,.b [(12,.b [(15,z232),(17,z324)]),(13,z29),(15,z339),(17,s0 0x2626466612118)]),(11,.b [(12,.b [(13,z233),(15,z232),(17,z324)]),(13,.b [(15,z232),(17,z324)]),(15,z398),(17,s2 0x98a644461184)]),(12,.b [(13,.b [(15,s0 0x9546648922188),(17,z31)]),(15,z398),(17,s2 0x98a644461184)]),(13,z44),(15,z399)]),(9,.b [(10,.b [(11,z38),(12,.b [(15,s0 0x998a646121184),(17,s0 0x992a466121124)]),(13,z29),(15,z116),(17,s0 0x2626466612118)]),(11,.b [(12,z4),(13,z330),(15,z116),(17,z0)]),(12,.b [(11,z4),(13,z32),(15,z116),(17,z0)]),(13,z37),(15,z16)]),(10,.b [(9,.b [(11,.b [(15,s0 0x9546649222188),(17,z137)]),(12,.b [(15,s1 0xa146248492588),(17,s0 0x9626466122118)]),(13,z29),(15,z285),(17,z575)]),(11,.b [(12,z4),(13,s0 0x2546661892188),(15,z286),(17,s0 0x292a466491124)]),(12,.b [(11,z4),(13,z32),(15,z279),(17,z0)]),(13,z37),(15,z16)]),(11,.b [(9,.b [(12,.b [(13,z236),(15,z503),(17,s0 0x9626466122118)]),(13,s2 0x1226118462518),(15,z239),(17,z0)]),(10,.b [(12,.b [(13,z236),(15,s0 0xa546649212188),(17,s0 0x8806199918598)]),(13,s0 0x2546661892188),(15,s0 0x2546649892188),(17,s0 0x2626466492118)]),(12,.b [(13,z223),(15,z279),(17,s0 0x2626466192118)]),(13,z37),(15,z16)]),(12,.b [(9,.b [(11,.b [(13,z236),(15,s0 0xa98a646111184),(17,z579)]),(13,s2 0x1226118462518),(15,z239),(17,z0)]),(10,.b [(11,z38),(13,z140),(15,z279),(17,z0)]),(11,.b [(13,z223),(15,z597),(17,s0 0x292a466191124)]),(13,z37),(15,z16)]),(13,z161),(15,s2 0x18a184444584),(17,s2 0x18a244444584)]),(15,.b [(6,s1 0x6262222598),(8,s2 0x146184448588),(9,.b [(10,s1 0x6262262598),(11,.b [(12,z4),(13,.b [(14,s0 0x6406661892198),(17,z379)]),(14,s2 0x192a461121124),(17,z0)]),(12,.b [(11,z4),(13,z32),(14,s2 0x192a461121124),(17,z0)]),(13,.b [(11,.b [(14,s0 0x6406662492198),(17,z166)]),(12,s1 0x806261898598),(14,z3),(17,z0)]),(14,z162)]),(10,.b [(9,s1 0x6262262598),(11,s1 0x806262188598),(12,.b [(11,z4),(13,z32),(14,.b [(13,s0 0x598a648621184),(17,s0 0xa146186612588)]),(17,z0)]),(13,.b [(11,s2 0x946184618588),(12,.b [(14,s0 0xa98a644611184),(17,s0 0xa92a464611124)]),(14,z3),(17,z0)]),(14,z162)]),(11,.b [(9,.b [(12,s1 0x806262618598),(13,.b [(14,z104),(17,s0 0x4806266618598)]),(14,s2 0x1626461122118),(17,z0)]),(10,.b [(12,s2 0x1946184848588),(13,.b [(12,s0 0xa406664612198),(14,z104),(17,s0 0x8806199918598)]),(14,s0 0x198a649861184),(17,s0 0x2626466492118)]),(12,z230),(13,.b [(12,s2 0x1946184848588),(14,z3),(17,z0)]),(14,z162)]),(12,.b [(9,.b [(11,s1 0x2006262492598),(13,s1 0x2006261892598),(14,s2 0x1626461122118),(17,z0)]),(10,.b [(11,z38),(13,s2 0x946186118588),(14,.b [(13,s0 0x598a648921184),(17,s0 0x8806199918598)]),(17,z0)]),(11,z230),(13,s1 0x806261888598),(14,z162)]),(13,.b [(9,.b [(11,.b [(14,z396),(17,z166)]),(12,.b [(14,s0 0x698a648611184),(17,s0 0x9626464922118)]),(14,s1 0x806266218598),(17,z0)]),(10,.b [(11,z38),(12,.b [(14,s0 0x598a648921184),(17,s0 0xa626464612118)]),(14,s2 0x1946188448588),(17,z0)]),(11,.b [(12,z4),(14,s2 0x1946188448588),(17,z0)]),(12,.b [(11,z4),(14,s0 0x198a648661184),(17,s0 0x2626464992118)]),(14,s1 0x6266222598)]),(14,z112),(17,s1 0x226462222118)]),(17,.b [(6,.b [(11,.b [(12,.b [(13,.b []),(14,.b []),(15,.b [])]),(13,.b [(14,.b [(15,.c 2 9 8 11)]),(15,.b [])]),(14,.b [(13,.b [(15,.c 2 9 8 11)]),(15,.b [])]),(15,.b [(13,.b []),(14,.b [])])]),(12,.b [(13,.b [(14,.b [(15,.c 2 9 8 12)]),(15,.b [(14,.c 2 9 8 12)])]),(14,.b [(13,.b [(15,.c 2 9 8 12)]),(15,.b [])]),(15,.b [(13,.b [(14,.c 2 9 8 12)]),(14,.b [])])]),(13,.b [(12,.b [(14,.b [(15,.c 2 9 8 13)]),(15,.b [(14,.c 2 9 8 13)])]),(14,.b [(15,.b [])]),(15,.b [(14,.b [])])]),(14,.b [(12,.b [(13,.b [(15,.c 2 9 8 14)]),(15,.b [])]),(13,.b [(15,.b [])]),(15,.b [(13,.b [])])]),(15,.b [(12,.b [(13,.b [(14,.c 2 9 8 15)]),(14,.b [])]),(13,.b [(14,.b [])]),(14,.b [(13,.b [])])])]),(8,z389),(9,.b [(10,s0 0x98a199924584),(11,.b [(12,z497),(13,.b [(14,z31),(15,s1 0x9146248922588)]),(14,.b [(13,s0 0x698a192484584),(15,s0 0x698a186484584)]),(15,s1 0x2406648892198)]),(12,.b [(11,z497),(13,z32),(14,.b [(13,z501),(15,z485)]),(15,s1 0x2406648892198)]),(13,.b [(11,.b [(14,s0 0x898a191924584),(15,s1 0x1406662262198)]),(12,z142),(14,s0 0x298a191984584),(15,s1 0x2406648892198)]),(14,.b [(11,.b [(13,s0 0x498a192624584),(15,s0 0x498a186624584)]),(12,.b [(13,s0 0x498a192624584),(15,s0 0x498a186624584)]),(13,s0 0x298a191984584),(15,z28)]),(15,z16)]),(10,.b [(9,z191),(11,z493),(12,.b [(11,z64),(13,z32),(14,.b [(13,z501),(15,s0 0xa146246612588)]),(15,.b [(13,z501),(14,s0 0xa146246612588)])]),(13,.b [(11,z64),(12,.b [(14,.b [(15,.k 31 786529 2752386 131290408)]),(15,s1 0xa146249212588)]),(14,z3),(15,.b [(12,s0 0x8946264618588),(14,s0 0xa146246612588)])]),(14,.b [(11,z64),(12,.b [(13,s0 0x498a192624584),(15,s0 0x498a186624584)]),(13,z3),(15,z28)]),(15,z16)]),(11,.b [(9,.b [(12,z412),(13,.b [(14,s0 0xa98a191844584),(15,z503)]),(14,.b [(13,s0 0xa98a191844584),(15,s0 0x9146249862588)]),(15,z239)]),(10,z473),(12,z584),(13,.b [(12,z13),(14,z3),(15,.b [(12,s1 0x2146249892588),(14,s1 0xa146246212588)])]),(14,.b [(12,z13),(13,z3),(15,z28)]),(15,z16)]),(12,.b [(9,.b [(11,z13),(13,z80),(14,.b [(13,s0 0x8946264918588),(15,s0 0x9406649922198)]),(15,z239)]),(10,.b [(11,z13),(13,z80),(14,.b [(13,z420),(15,s0 0xa406646612198)]),(15,.b [(13,z420),(14,s0 0xa406646612198)])]),(11,z320),(13,s0 0x946264998588),(14,.b [(11,z13),(13,z80),(15,z28)]),(15,z16)]),(13,.b [(9,.b [(11,.b [(14,s0 0xa98a192444584),(15,z503)]),(12,s0 0x298a198644584),(14,s0 0x298a192644584),(15,z239)]),(10,.b [(11,z38),(12,.b [(14,.b [(15,.k 31 786529 2752386 131290408)]),(15,z503)]),(14,z15),(15,.b [(12,z420),(14,s0 0xa406646612198)])]),(11,.b [(12,z4),(14,z15),(15,.b [(12,s1 0xa146248612588),(14,s1 0xa406646212198)])]),(12,z588),(14,z589),(15,z16)]),(14,.b [(9,.b [(11,.b [(13,s0 0x9146261862588),(15,s0 0x9146249862588)]),(12,.b [(13,s0 0x4946262618588),(15,s0 0x8946249918588)]),(13,z15),(15,z90)]),(10,.b [(11,z38),(12,.b [(13,s0 0x8946261918588),(15,z494)]),(13,z15),(15,z90)]),(11,.b [(12,z4),(13,z15),(15,z90)]),(12,.b [(11,z4),(13,z15),(15,z90)]),(13,z321),(15,s0 0x946249998588)]),(15,s1 0x6662222198)])]
def t_8_9 : PNode := .b [(6,s1 0x2a222212524),(7,z504),(10,.b [(6,z505),(7,.b [(11,.b [(15,.b [(16,.b [(17,.c 6 7 12 15)]),(17,.b [])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(12,.b [(14,.b [(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 6 7 11 15)]),(17,.b [])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(13,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 6 7 11 15)]),(17,.b [])]),(16,.b [(15,.b [(17,.c 6 7 11 16)]),(17,.b [])]),(17,.b [(15,.b []),(16,.b [])])]),(14,.b [(15,.b [(16,.b [(17,.c 6 7 11 15)]),(17,.b [(16,.c 6 7 11 15)])]),(16,.b [(15,.b [(17,.c 6 7 11 16)]),(17,.b [])]),(17,.b [(15,.b [(16,.c 6 7 11 17)]),(16,.b [])])]),(15,.b [(14,.b [(16,.b [(17,.c 6 7 11 14)]),(17,.b [(16,.c 6 7 11 14)])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(16,.b [(14,.b [(15,.b [(17,.c 6 5 11 14)]),(17,.b [])]),(15,.b [(17,.b [])]),(17,.b [(15,.b [])])])]),(11,z270),(12,.b [(11,z422),(13,z240),(14,.b [(11,z45),(13,z3),(15,z24),(16,.b [(15,.b [(17,.k 31 2622210 42973377 89321064)]),(17,z291)]),(17,z0)]),(15,.b [(11,z45),(13,.b [(14,s0 0x4a26649249118),(16,z241),(17,z291)]),(14,z24),(16,z1),(17,z0)]),(16,.b [(11,z45),(13,.b [(14,s2 0x4a26449249118),(15,z241),(17,z291)]),(14,.b [(15,z241),(17,z291)]),(15,z1),(17,z0)])]),(13,.b [(11,.b [(12,z4),(14,s2 0x12a118646524),(15,.b [(16,z125),(17,s0 0x812a198646524)]),(16,.b [(15,z125),(17,s0 0x812a198646524)]),(17,z0)]),(12,z240),(14,z423),(15,.b [(11,z45),(12,.b [(14,s0 0x6806649261198),(16,z125),(17,z137)]),(14,z24),(16,z1),(17,z0)]),(16,.b [(11,z45),(12,.b [(14,s2 0x292a118644524),(15,z125),(17,z137)]),(14,.b [(15,s2 0x12a198646524),(17,s2 0x52a618646124)]),(15,z1),(17,z0)])]),(14,.b [(11,.b [(12,z4),(13,s2 0x52a449246124),(15,s2 0x52a461246124),(16,.b [(15,s0 0x852a649246124),(17,s0 0x9406499262198)]),(17,z0)]),(12,.b [(11,z4),(13,z23),(15,.b [(16,z125),(17,s0 0x692a249244524)]),(16,.b [(15,z125),(17,s2 0xa26644649118)]),(17,z0)]),(13,z423),(15,z242),(16,.b [(11,z45),(12,.b [(15,z125),(17,z137)]),(13,.b [(15,s2 0x412a189246524),(17,s2 0x412a249246524)]),(15,z1),(17,z0)])]),(15,.b [(11,.b [(12,z4),(13,.b [(16,z241),(17,s0 0x9006198662598)]),(14,s2 0x12a124646524),(16,s2 0x12a184646524),(17,z0)]),(12,.b [(11,z4),(13,z23),(14,.b [(16,z241),(17,s0 0x5a26249248518)]),(16,.b [(14,s0 0x4a26649249118),(17,s0 0x5a26219248518)]),(17,z0)]),(13,.b [(11,z45),(12,z23),(14,z3),(16,.b [(14,s2 0x412a189246524),(17,s2 0xa26644649118)]),(17,z0)]),(14,z242),(16,z340)]),(16,.b [(11,.b [(12,z4),(13,.b [(15,z241),(17,s0 0x852a499246124)]),(14,.b [(15,z241),(17,s0 0x852a499246124)]),(15,s2 0x52a491246124),(17,z0)]),(12,.b [(11,z4),(13,z23),(14,.b [(15,z241),(17,s2 0x692a211244524)]),(15,.b [(14,s0 0x6806649261198),(17,s0 0x692a219244524)]),(17,z0)]),(13,.b [(11,z45),(12,z23),(14,z3),(15,.b [(14,s2 0x52a498646124),(17,s2 0x692a211244524)]),(17,z0)]),(14,.b [(11,z45),(12,.b [(15,.b [(17,.k 31 2622210 42973377 89321064)]),(17,z137)]),(13,z3),(15,z24),(17,z0)]),(15,z340)]),(17,z506)]),(11,.b [(6,z505),(7,.b [(10,z424),(12,z425),(13,.b [(14,z507),(15,.b [(16,s0 0x652a618912124),(17,z508)]),(16,.b [(15,s0 0x958a618492184),(17,z508)]),(17,z130)]),(14,.b [(13,z507),(15,z117),(16,.b [(15,s0 0x858a649192184),(17,z508)]),(17,z130)]),(15,.b [(13,.b [(16,s0 0x458a626192184),(17,z508)]),(14,.b [(16,s0 0x458a626192184),(17,z508)]),(16,z170),(17,z130)]),(16,.b [(13,.b [(15,s0 0x458a626192184),(17,z508)]),(14,.b [(15,s0 0x458a626192184),(17,z508)]),(15,z170),(17,z130)])]),(10,z184),(12,z182),(13,.b [(10,s1 0x18a222192584),(12,z240),(14,z423),(15,.b [(10,z45),(12,.b [(14,s0 0x698a648491184),(16,s0 0x698a618491184),(17,s0 0x912a198912524)]),(14,z24),(16,z1),(17,z0)]),(16,.b [(10,z45),(12,.b [(14,s2 0x698a448491184),(15,z509),(17,s0 0x912a198912524)]),(14,.b [(15,s0 0x558a622492184),(17,s0 0x518a262492584)]),(15,z1),(17,z0)])]),(14,.b [(10,s1 0x18a222192584),(12,s1 0x18a222492584),(13,z423),(15,z242),(16,.b [(10,z45),(12,.b [(13,s2 0x298a449191184),(15,s1 0x118a262192584),(17,s1 0x158a622192184)]),(13,.b [(15,s0 0x558a622492184),(17,s0 0x518a262492584)]),(15,z1),(17,z0)])]),(15,.b [(10,s1 0x18a222192584),(12,s1 0x18a222492584),(13,.b [(10,z45),(12,z23),(14,z3),(16,.b [(14,s0 0x558a622492184),(17,s0 0x518a226492584)]),(17,z0)]),(14,z242),(16,z340)]),(16,.b [(10,s1 0x18a222192584),(12,s1 0x18a222492584),(13,.b [(10,z45),(12,z23),(14,z3),(15,.b [(14,s0 0x558a622492184),(17,s0 0x518a226492584)]),(17,z0)]),(14,.b [(10,z45),(12,.b [(13,s1 0x118a226192584),(15,s1 0x912a218912524),(17,s1 0x158a622192184)]),(13,z3),(15,z24),(17,z0)]),(15,z340)]),(17,z506)]),(12,.b [(6,z505),(7,.b [(10,s0 0x52a666612124),(11,z43),(13,.b [(14,s0 0x152a662612124),(15,.b [(14,z387),(16,s0 0x6546618862188),(17,z195)]),(16,.b [(14,z387),(15,s0 0x958a618492184),(17,z195)]),(17,z97)]),(14,.b [(13,s0 0x152a662612124),(15,z117),(16,.b [(15,s0 0x858a649192184),(17,z195)]),(17,z97)]),(15,.b [(13,.b [(14,.b []),(16,z40),(17,z195)]),(14,.b [(16,z40),(17,z195)]),(16,s0 0x152a626612124),(17,z97)]),(16,.b [(13,.b [(14,.b []),(15,s0 0x858a619192184),(17,z195)]),(14,.b [(15,s0 0x858a619192184),(17,z195)]),(15,s0 0x152a626612124),(17,z97)])]),(10,z184),(11,z159),(13,z160),(14,.b [(10,z17),(11,s1 0x12a222612524),(13,z423),(15,z242),(16,.b [(10,.b [(15,s1 0x918a248492584),(17,s0 0xa806466461198)]),(11,z292),(13,z82),(15,z1),(17,z0)])]),(15,.b [(10,z17),(11,s1 0x12a222612524),(13,.b [(10,s1 0x292a221844524),(11,z292),(14,z3),(16,s2 0x12a186446524),(17,z0)]),(14,z242),(16,z340)]),(16,.b [(10,z17),(11,s1 0x12a222612524),(13,.b [(10,s1 0x292a221844524),(11,z292),(14,z3),(15,s2 0x52a492446124),(17,z0)]),(14,.b [(10,.b [(15,s0 0xa806646461198),(17,s1 0x958a488492184)]),(11,z292),(13,z3),(15,z24),(17,z0)]),(15,z340)]),(17,z506)]),(13,.b [(6,z505),(7,.b [(10,s0 0x52a666612124),(11,.b [(14,s0 0x158a661892184),(15,.b [(16,s0 0x558a624892184),(17,s0 0x418a264992584)]),(16,.b [(15,s0 0x558a624892184),(17,s0 0x418a264992584)]),(17,z97)]),(12,z510),(14,z426),(15,.b [(14,.b [(16,z511),(17,s0 0x518a261892584)]),(16,s0 0x152a626612124),(17,z97)]),(16,.b [(14,.b [(15,z511),(17,s0 0x518a261892584)]),(15,s0 0x152a626612124),(17,z97)])]),(10,z184),(11,.b [(10,s0 0xa26666449118),(12,z422),(14,s1 0x18a224892584),(15,.b [(10,.b [(16,s0 0x558a624892184),(17,s0 0x518a264892584)]),(12,z82),(14,z24),(16,z1),(17,z0)]),(16,.b [(10,.b [(15,s0 0x558a624892184),(17,s0 0x518a264892584)]),(12,z82),(14,.b [(15,z511),(17,s0 0x518a261892584)]),(15,z1),(17,z0)])]),(12,z183),(14,z111),(15,.b [(10,z17),(11,.b [(10,z19),(12,z4),(14,.b [(16,z511),(17,s0 0x912a189912524)]),(16,.b [(14,z511),(17,s0 0x512a226612524)]),(17,z0)]),(12,s1 0x18a221892584),(14,z242),(16,z340)]),(16,.b [(10,z17),(11,.b [(10,z19),(12,z4),(14,.b [(15,z511),(17,s0 0x852a499846124)]),(15,.b [(14,z511),(17,s0 0x512a226612524)]),(17,z0)]),(12,s1 0x18a221892584),(14,s1 0x18a224892584),(15,z340)]),(17,z506)]),(14,.b [(6,z505),(7,.b [(10,s0 0x52a666612124),(11,.b [(13,s0 0x2546661862188),(15,s0 0x2546649862188),(16,.b [(15,s0 0x552a626212124),(17,s0 0x952a499212124)]),(17,z97)]),(12,.b [(13,z107),(15,.b [(16,s0 0x552a626212124),(17,s0 0x918a186492584)]),(16,.b [(15,s0 0x858a646192184),(17,s0 0xa52a466112124)]),(17,z97)]),(13,z44),(15,.b [(13,.b [(16,s0 0x6546621862188),(17,s0 0x918a192492584)]),(16,s0 0x152a626612124),(17,z97)]),(16,.b [(13,.b [(15,s0 0x958a612492184),(17,s0 0x918a192492584)]),(15,s0 0x152a626612124),(17,z97)])]),(10,z184),(11,.b [(10,s0 0xa26666449118),(12,z422),(13,s1 0x12a226212524),(15,.b [(10,s0 0x2946649861188),(12,s0 0x2946649261188),(13,z293),(16,z1),(17,z0)]),(16,.b [(10,.b [(15,z241),(17,z291)]),(12,.b [(13,s2 0x292a119244524),(15,s0 0x852a619846124),(17,s0 0x812a199846524)]),(13,z293),(15,z1),(17,z0)])]),(12,.b [(10,z17),(11,z422),(13,z240),(15,.b [(10,s1 0x292a218844524),(11,z597),(13,z478),(16,z1),(17,z0)]),(16,.b [(10,.b [(15,z241),(17,z291)]),(11,.b [(13,s2 0x298a446191184),(15,s0 0x552a626212124),(17,s0 0x512a266212524)]),(13,z293),(15,z1),(17,z0)])]),(13,z161),(15,z85),(16,.b [(10,z17),(11,.b [(10,z19),(12,z4),(13,z293),(15,z131),(17,z0)]),(12,.b [(10,.b [(15,z241),(17,z580)]),(11,z4),(13,z23),(15,z131),(17,z0)]),(13,s1 0x12a226212524),(15,z340)]),(17,z506)]),(15,.b [(6,z505),(7,.b [(10,s0 0x52a666612124),(11,.b [(13,.b [(16,s0 0x558a618892184),(17,s0 0x912a198612524)]),(14,s0 0x158a649892184),(16,z294),(17,z97)]),(12,.b [(13,z107),(14,.b [(16,z40),(17,s0 0x518a249892584)]),(16,.b [(14,s0 0x858a646192184),(17,s0 0x518a219892584)]),(17,z97)]),(13,.b [(14,s0 0x152a662612124),(16,.b [(14,s0 0x958a612492184),(17,s0 0x518a219892584)]),(17,z97)]),(14,z341),(16,z295)]),(10,z184),(11,.b [(10,s0 0xa26666449118),(12,z422),(13,.b [(10,.b [(16,s0 0x558a618892184),(17,z291)]),(12,z23),(14,z3),(16,.b [(14,s1 0x12a266246524),(17,s0 0x518a219892584)]),(17,z0)]),(14,s1 0x18a218892584),(16,s1 0x18a248892584)]),(12,.b [(10,z17),(11,z422),(13,z240),(14,s1 0x18a218892584),(16,s1 0x18a248892584)]),(13,.b [(10,z17),(11,.b [(10,z19),(12,z4),(14,z131),(16,.b [(14,s1 0x118a218992584),(17,s0 0x9406499862198)]),(17,z0)]),(12,z240),(14,z423),(16,s1 0x18a248892584)]),(14,z112),(16,z58),(17,z506)]),(16,.b [(6,z505),(7,.b [(10,s0 0x52a666612124),(11,.b [(13,.b [(15,z40),(17,s0 0x912a198612524)]),(14,.b [(15,s0 0x952a649212124),(17,z319)]),(15,s0 0x2546619862188),(17,z97)]),(12,.b [(13,z107),(14,.b [(15,s0 0xa52a646112124),(17,s0 0x858a466192184)]),(15,.b [(14,s0 0xa52a646112124),(17,s0 0x918a126492584)]),(17,z97)]),(13,.b [(14,s0 0x152a662612124),(15,.b [(14,s0 0xa546612462188),(17,s0 0x918a126492584)]),(17,z97)]),(14,.b [(13,s0 0x152a662612124),(15,z117),(17,z97)]),(15,z39)]),(10,z184),(11,.b [(10,s0 0xa26666449118),(12,z422),(13,.b [(10,.b [(15,s0 0x6946624861188),(17,z291)]),(12,z23),(14,z3),(15,z196),(17,z0)]),(14,.b [(10,.b [(15,s0 0x852a649246124),(17,z291)]),(12,.b [(13,s0 0x852a661846124),(15,s0 0x852a649846124),(17,s0 0x812a199846524)]),(13,z3),(15,z24),(17,z0)]),(15,s1 0x12a262212524)]),(12,.b [(10,z17),(11,z422),(13,z240),(14,.b [(10,.b [(15,z222),(17,z291)]),(11,.b [(13,s0 0x552a662212124),(15,z222),(17,s0 0x512a266212524)]),(13,z3),(15,z24),(17,z0)]),(15,s1 0x12a262212524)]),(13,.b [(10,z17),(11,.b [(10,z19),(12,z4),(14,.b [(15,s0 0xa946612461188),(17,s0 0x512a262612524)]),(15,z196),(17,z0)]),(12,z240),(14,z423),(15,s1 0x12a262212524)]),(14,.b [(10,z17),(11,.b [(10,z19),(12,z4),(13,.b [(15,s0 0x852a649846124),(17,s0 0x512a262612524)]),(15,z196),(17,z0)]),(12,.b [(10,.b [(15,z583),(17,s1 0x918a122492584)]),(11,z4),(13,z23),(15,z196),(17,z0)]),(13,z423),(15,z242)]),(15,z86),(17,z506)]),(17,s1 0x8a488892184)]
def t_8_10 : PNode := .b [(6,.b [(7,s0 0x146666662188),(9,s1 0x6222262598),(11,s1 0x226222122518),(12,.b [(11,s0 0x98a666191184),(13,s0 0x98a664991184),(14,.b [(13,s1 0x212a224846524),(15,s1 0x298a212244584),(16,.b [(15,s0 0x898a646191184),(17,s1 0xa52a122112524)]),(17,z132)]),(15,.b [(13,s2 0x98a446191184),(14,s1 0x298a212244584),(16,s2 0x626184462518),(17,z132)]),(16,.b [(13,s2 0x98a446191184),(14,.b [(15,z40),(17,s0 0x898a466191184)]),(15,s1 0x212a248846524),(17,s1 0x298a122244584)]),(17,z12)]),(13,.b [(11,s1 0x98a222184584),(12,s2 0x12a112446524),(14,z44),(15,.b [(12,s1 0x626221862518),(14,s1 0x298a212244584),(16,s2 0x626184462518),(17,z132)]),(16,.b [(12,s1 0x626221862518),(14,s1 0x626224862518),(15,s1 0x212a248846524),(17,s1 0x298a122244584)]),(17,z12)]),(14,.b [(11,s1 0x98a222184584),(12,.b [(13,z481),(15,s2 0x98a461191184),(16,.b [(15,s0 0x898a649191184),(17,z92)]),(17,z132)]),(13,s0 0x98a661991184),(15,s0 0x98a649991184),(16,.b [(12,.b [(15,s1 0xa12a248446524),(17,s1 0x998a122184584)]),(13,z91),(15,s1 0x212a248846524),(17,s1 0x298a122244584)]),(17,z12)]),(15,.b [(11,s1 0x98a222184584),(12,.b [(13,z481),(14,s1 0x626218862518),(16,s1 0x626248862518),(17,z132)]),(13,.b [(12,z481),(14,s1 0x626218862518),(16,s1 0x626248862518),(17,z132)]),(14,z243),(16,z39),(17,z12)]),(16,.b [(11,s1 0x98a222184584),(12,.b [(13,z481),(14,.b [(15,s0 0x898a619191184),(17,s0 0x898a499191184)]),(15,z94),(17,z132)]),(13,.b [(12,z481),(14,s2 0x626118462518),(15,z94),(17,z132)]),(14,.b [(12,.b [(15,s1 0x998a212184584),(17,s1 0x546622662188)]),(13,s1 0x212a224846524),(15,s1 0x298a212244584),(17,z132)]),(15,s0 0x98a619991184),(17,s0 0x98a499991184)]),(17,.b [(11,s0 0x626199862518),(12,.b [(13,z103),(14,.b [(15,s0 0x998a249184584),(16,s1 0x1626188922518)]),(15,.b [(14,s0 0x698a249244584),(16,s0 0x698a219244584)]),(16,s1 0x626188862518)]),(13,.b [(12,s0 0x198a264984584),(14,s0 0x198a261984584),(15,.b [(14,s0 0x612a249846524),(16,s0 0x612a219846524)]),(16,s1 0x626188862518)]),(14,.b [(12,.b [(15,s0 0x998a246184584),(16,s1 0x8626122462518)]),(13,s0 0x252a261912524),(15,z52),(16,s1 0x626188862518)]),(15,.b [(12,.b [(14,s0 0x998a246184584),(16,s0 0x698a219244584)]),(13,.b [(14,s0 0x612a261846524),(16,s0 0x8626126462518)]),(14,s0 0x198a249984584),(16,s0 0x198a219984584)]),(16,z108)])]),(7,z504),(9,s2 0x26444461118),(11,.b [(6,.b [(12,z425),(13,.b [(12,z342),(14,z171),(15,.b [(16,s0 0x518a626186184),(17,s0 0x8406198662598)]),(16,.b [(15,s0 0x518a626186184),(17,s0 0x918a499186184)]),(17,s1 0x58a622192184)]),(14,.b [(12,z342),(13,z244),(15,z117),(16,.b [(15,s0 0x518a626186184),(17,s0 0x918a499186184)]),(17,s1 0x58a622192184)]),(15,.b [(12,z342),(13,.b [(16,s0 0x458a626192184),(17,s1 0x858a489192184)]),(14,z197),(16,z149),(17,s1 0x58a622192184)]),(16,.b [(12,z342),(13,.b [(15,s0 0x458a626192184),(17,s0 0x858a499192184)]),(14,.b [(15,s0 0x918a649186184),(17,s0 0x858a499192184)]),(15,z172),(17,z427)]),(17,z12)]),(7,s2 0x146111248588),(9,z186),(12,z182),(13,.b [(9,z5),(12,s1 0x226221922518),(14,s1 0x226224922518),(15,.b [(12,s2 0x1946112248588),(14,z24),(16,z1),(17,z0)]),(16,.b [(12,s2 0x1946112248588),(14,.b [(12,s2 0x698a112184584),(15,z187),(17,z143)]),(15,z1),(17,z0)])]),(14,.b [(9,z5),(12,.b [(13,s0 0x158a662192184),(15,s0 0x298a649191184),(16,.b [(13,s0 0x458a662186184),(15,s0 0x8946649249188),(17,s1 0x158a622192184)]),(17,z0)]),(13,s1 0x806224988598),(15,s1 0x806218988598),(16,.b [(12,.b [(13,s2 0x298a449191184),(15,s1 0x118a262192584),(17,s0 0x8806466649198)]),(13,s2 0x946449249188),(15,z1),(17,z0)])]),(15,.b [(9,z5),(12,.b [(13,z23),(14,s2 0x112a121912524),(16,z512),(17,z0)]),(13,.b [(12,z23),(14,z3),(16,.b [(12,s0 0x5626618922118),(14,s0 0x4806661989198),(17,z391)]),(17,z0)]),(14,s1 0x226218922518),(16,s1 0x226248922518)]),(16,.b [(9,z5),(12,.b [(13,z23),(14,.b [(13,s0 0x8806664649198),(15,s0 0x458a626186184),(17,s0 0x8946499249188)]),(15,z512),(17,s0 0x298a499191184)]),(13,.b [(12,z23),(14,z3),(15,s2 0x946491249188),(17,z0)]),(14,.b [(12,.b [(13,s1 0x118a226192584),(15,s0 0x8806646649198),(17,s1 0x158a622192184)]),(13,z3),(15,z24),(17,z0)]),(15,s1 0x806248988598)]),(17,s1 0x226488922118)]),(12,.b [(6,.b [(11,z43),(13,s2 0x12a446446124),(14,.b [(13,z98),(15,z117),(16,.b [(15,s0 0x918a619186184),(17,s0 0x918a499186184)]),(17,z132)]),(15,.b [(13,z98),(14,z197),(16,z149),(17,z132)]),(16,.b [(13,z98),(14,.b [(15,s0 0x918a649186184),(17,s0 0x858a499192184)]),(15,z172),(17,z427)]),(17,z12)]),(7,.b [(9,z5),(11,z43),(13,.b [(14,z171),(15,.b [(14,z387),(16,s1 0x212a249912524),(17,z195)]),(16,.b [(14,z387),(15,s1 0x818a249192584),(17,z195)]),(17,z41)]),(14,.b [(13,z244),(15,z117),(16,.b [(15,s0 0x858a649192184),(17,z195)]),(17,z41)]),(15,.b [(13,z277),(14,z197),(16,z149),(17,z41)]),(16,.b [(13,z277),(14,.b [(15,s0 0x858a619192184),(17,z195)]),(15,z172),(17,z41)])]),(9,z186),(11,z100),(13,z160),(14,.b [(9,z5),(11,z21),(13,.b [(11,s0 0x298a661191184),(15,s2 0x52a462446124),(16,.b [(15,s0 0x858a648646184),(17,z377)]),(17,z0)]),(15,.b [(11,s0 0x298a649191184),(13,z82),(16,z1),(17,z0)]),(16,.b [(11,z292),(13,z82),(15,z1),(17,z0)])]),(15,.b [(9,z5),(11,z21),(13,.b [(11,s1 0x298a221184584),(14,z3),(16,s2 0x12a186446524),(17,z0)]),(14,.b [(11,s0 0x1626649862118),(13,z3),(16,.b [(13,s0 0x952a621912124),(17,s0 0x952a489912124)]),(17,z0)]),(16,.b [(11,z56),(13,s2 0x12a186446524),(14,.b [(13,s0 0x858a624646184),(17,s0 0x912a189912524)]),(17,z0)])]),(16,.b [(9,z5),(11,z21),(13,.b [(11,s1 0x298a221184584),(14,z3),(15,s2 0x52a492446124),(17,z0)]),(14,.b [(11,z292),(13,z3),(15,z24),(17,z0)]),(15,.b [(11,s0 0x298a619191184),(13,s2 0x52a486446124),(14,z24),(17,z0)])]),(17,.b [(9,z5),(11,z21),(13,.b [(11,z13),(14,z3),(15,.b [(14,z188),(16,s0 0x5946224988588)]),(16,s2 0x12a246446524)]),(14,.b [(11,z13),(13,z3),(15,z24),(16,.b [(13,z198),(15,s0 0x912a219912524)])]),(15,.b [(11,z13),(13,z82),(14,z24),(16,z1)]),(16,.b [(11,z13),(13,s2 0x12a246446524),(14,.b [(13,z198),(15,s0 0x912a249912524)]),(15,z1)])])]),(13,.b [(6,.b [(11,z343),(12,z510),(14,z426),(15,.b [(12,s0 0x118a664986184),(14,z296),(16,z149),(17,z132)]),(16,.b [(12,s0 0x118a664986184),(14,z296),(15,z172),(17,z427)]),(17,z12)]),(7,.b [(9,z5),(11,z343),(12,z510),(14,z426),(15,.b [(12,z277),(14,z197),(16,z149),(17,z41)]),(16,.b [(12,z277),(14,s2 0x1a26449121118),(15,z172),(17,z41)])]),(9,z186),(11,z100),(12,z183),(14,z111),(15,.b [(9,z5),(11,z21),(12,.b [(11,z4),(14,s2 0x12a126446524),(16,z513),(17,z0)]),(14,.b [(11,s0 0x1626649862118),(12,s2 0x12a126446524),(16,z344),(17,z0)]),(16,.b [(11,s0 0x1626619862118),(12,z513),(14,z344),(17,z0)])]),(16,.b [(9,z5),(11,z21),(12,.b [(11,z4),(14,.b [(15,s0 0x458a624986184),(17,s0 0x8946498649188)]),(15,z513),(17,s0 0x2946498661188)]),(14,.b [(11,s1 0x18a224986584),(12,z82),(15,z344),(17,s0 0x298a491991184)]),(15,.b [(11,s2 0x58a484646184),(12,z513),(14,z344),(17,z0)])]),(17,.b [(9,z5),(11,z21),(12,.b [(11,z93),(14,z345),(15,.b [(14,s0 0x418a261986584),(16,s1 0x1226189862518)]),(16,s2 0x12a246446524)]),(14,.b [(11,z93),(12,z297),(15,z24),(16,z199)]),(15,.b [(11,z93),(12,z297),(14,z345),(16,z1)]),(16,.b [(11,z93),(12,z297),(14,z345),(15,z1)])])]),(14,.b [(6,.b [(11,z343),(12,.b [(13,z107),(15,z51),(16,.b [(15,s0 0x858a646192184),(17,z428)]),(17,z132)]),(13,z44),(15,z173),(16,.b [(12,.b [(15,s0 0x918a646186184),(17,s0 0xa52a499112124)]),(13,s1 0x2626224848518),(15,z51),(17,z427)]),(17,z12)]),(7,.b [(9,z5),(11,z343),(12,.b [(13,z107),(15,s2 0x1946121188588),(16,.b [(15,s0 0x858a646192184),(17,s0 0xa52a466112124)]),(17,z41)]),(13,z44),(15,.b [(12,.b [(16,s0 0x4a26619861118),(17,s0 0xa12a199112524)]),(13,.b [(16,s0 0x4a26619861118),(17,s1 0x858a486192184)]),(16,z149),(17,z41)]),(16,.b [(12,.b [(15,s0 0xa52a619112124),(17,s0 0xa12a199112524)]),(13,.b [(15,s1 0x818a246192584),(17,s0 0x8a26466461118)]),(15,z172),(17,z41)])]),(9,z186),(11,z100),(12,.b [(9,z5),(11,z21),(13,.b [(11,z223),(15,z478),(16,.b [(15,z509),(17,s0 0x952a498912124)]),(17,z0)]),(15,.b [(11,z597),(13,z478),(16,z1),(17,z0)]),(16,.b [(11,.b [(13,s2 0x298a446191184),(15,z503),(17,z579)]),(13,z293),(15,z1),(17,z0)])]),(13,z161),(15,z85),(16,.b [(9,z5),(11,z21),(12,.b [(11,z4),(13,z23),(15,z131),(17,z0)]),(13,.b [(11,.b [(12,z346),(15,s0 0x858a612646184),(17,s0 0x858a492646184)]),(12,z23),(15,z388),(17,s0 0x298a491991184)]),(15,.b [(11,s1 0x298a212184584),(12,.b [(13,s0 0x952a624912124),(17,s0 0x858a486646184)]),(13,z388),(17,z0)])]),(17,.b [(9,z5),(11,z21),(12,.b [(11,z93),(13,z15),(15,z131),(16,.b [(13,s0 0x5626498922118),(15,z109)])]),(13,.b [(11,z93),(12,z23),(15,z131),(16,z199)]),(15,.b [(11,z93),(12,.b [(13,z188),(16,z150)]),(13,z15),(16,z1)]),(16,.b [(11,z93),(12,.b [(13,s0 0x912a264912524),(15,z109)]),(13,z15),(15,z1)])])]),(15,.b [(6,.b [(11,z343),(12,.b [(13,z107),(14,z514),(16,z245),(17,z132)]),(13,.b [(12,z200),(14,z514),(16,z245),(17,z132)]),(14,z341),(16,z295),(17,z12)]),(7,.b [(9,z5),(11,z343),(12,.b [(13,z107),(14,s2 0x1946121188588),(16,s2 0x1a26491121118),(17,z41)]),(13,.b [(12,z200),(14,z171),(16,s2 0x1a26491121118),(17,z41)]),(14,z341),(16,z295)]),(9,z186),(11,z100),(12,.b [(9,z5),(11,z21),(13,.b [(11,s0 0x2a26664461118),(14,s0 0x158a648992184),(16,s0 0x158a618992184),(17,z0)]),(14,.b [(11,z597),(13,s0 0x158a648992184),(16,.b [(13,s0 0x458a648986184),(17,s1 0xa98a112244584)]),(17,z0)]),(16,.b [(11,z56),(13,s0 0x158a618992184),(14,z131),(17,z0)])]),(13,.b [(9,z5),(11,z21),(12,.b [(11,s0 0x1626664862118),(14,s0 0x158a648992184),(16,s0 0x158a618992184),(17,z0)]),(14,.b [(11,s0 0x1626661862118),(12,s0 0x158a648992184),(16,z59),(17,z0)]),(16,.b [(11,s1 0x18a248986584),(12,s0 0x158a618992184),(14,z59),(17,z0)])]),(14,z112),(16,z58),(17,.b [(9,z5),(11,z21),(12,.b [(11,z93),(13,z23),(14,z201),(16,z246)]),(13,.b [(11,z93),(12,z23),(14,z201),(16,z246)]),(14,.b [(11,z93),(12,.b [(13,z188),(16,s0 0x418a219986584)]),(13,z3),(16,z246)]),(16,.b [(11,z93),(12,.b [(13,s0 0x912a264912524),(14,z429)]),(13,.b [(12,s0 0x5226198922518),(14,z429)]),(14,z201)])])]),(16,.b [(6,.b [(11,z343),(12,.b [(13,z107),(14,.b [(15,z110),(17,s0 0x858a466192184)]),(15,s1 0x2626248848518),(17,z26)]),(13,.b [(12,z200),(14,z171),(15,s1 0x2626248848518),(17,z26)]),(14,.b [(12,.b [(15,z247),(17,s0 0x918a466186184)]),(13,z244),(15,z117),(17,z26)]),(15,z39),(17,z12)]),(7,.b [(9,z5),(11,z343),(12,.b [(13,z107),(14,.b [(15,s0 0xa52a646112124),(17,s0 0x858a466192184)]),(15,.b [(14,s0 0xa52a646112124),(17,s0 0x858a466192184)]),(17,z41)]),(13,.b [(12,z200),(14,z171),(15,.b [(14,s0 0x4a26661861118),(17,s1 0x858a462192184)]),(17,z41)]),(14,.b [(12,.b [(15,z247),(17,s0 0xa12a199112524)]),(13,z244),(15,z117),(17,z41)]),(15,z39)]),(9,z186),(11,z100),(12,.b [(9,z5),(11,z21),(13,.b [(11,s0 0x2a26664461118),(14,z3),(15,s2 0x112a186112524),(17,s0 0x298a464991184)]),(14,.b [(11,.b [(13,s1 0x1146226262588),(15,z222),(17,s1 0x1546622262188)]),(13,z3),(15,z24),(17,z0)]),(15,.b [(11,z56),(13,s2 0x112a192112524),(14,z24),(17,z0)])]),(13,.b [(9,z5),(11,z21),(12,.b [(11,s0 0x1626664862118),(14,.b [(15,s0 0x952a648912124),(17,s0 0x8946498649188)]),(15,s0 0x2946618661188),(17,s0 0x2946498661188)]),(14,.b [(11,s0 0x1626661862118),(12,.b [(15,s0 0x952a648912124),(17,s0 0x858a462646184)]),(15,z59),(17,s0 0x2946492661188)]),(15,.b [(11,.b [(12,s0 0x4946618989188),(14,s0 0x8946612649188),(17,s1 0x1546622262188)]),(12,s0 0x2946618661188),(14,z59),(17,z0)])]),(14,.b [(9,z5),(11,z21),(12,.b [(11,z4),(13,z23),(15,z196),(17,z0)]),(13,.b [(11,s2 0x58a448646184),(12,z23),(15,z59),(17,z276)]),(15,.b [(11,z202),(12,.b [(13,s1 0x812a261846524),(17,s1 0x1546622262188)]),(13,z59),(17,s0 0x298a449991184)])]),(15,z86),(17,z99)]),(17,.b [(6,.b [(11,z343),(12,.b [(13,z107),(14,.b [(15,z110),(16,s0 0x858a466192184)]),(15,.b [(14,s0 0x612a649846124),(16,s0 0x858a466192184)]),(16,z65)]),(13,.b [(12,z200),(14,z171),(15,.b [(14,s0 0x612a649846124),(16,s0 0x612a619846124)]),(16,z65)]),(14,.b [(12,.b [(15,z247),(16,s0 0x918a466186184)]),(13,z244),(15,z117),(16,z65)]),(15,.b [(12,.b [(14,s0 0x4a26649861118),(16,s0 0x918a466186184)]),(13,.b [(14,s0 0x612a661846124),(16,s0 0x4a26619861118)]),(14,z197),(16,z65)]),(16,s0 0x58a499992184)]),(7,s0 0x18a199992584),(9,s0 0x18a199986584),(11,s1 0x226622122118),(12,.b [(9,z5),(11,z21),(13,.b [(11,z13),(14,z3),(15,.b [(14,z500),(16,s0 0x458a498986184)]),(16,s0 0x158a498992184)]),(14,.b [(11,z13),(13,z87),(15,z24),(16,s2 0xa26644449118)]),(15,.b [(11,z13),(13,z87),(14,z24),(16,z1)]),(16,.b [(11,z479),(13,z87),(14,.b [(13,s0 0x418a198986584),(15,s1 0xa98a112244584)]),(15,z1)])]),(13,.b [(9,z5),(11,z21),(12,.b [(11,s0 0x1626664862118),(14,z15),(15,.b [(14,z347),(16,s0 0x458a498986184)]),(16,s0 0x158a498992184)]),(14,.b [(11,s0 0x1626661862118),(12,z87),(15,z24),(16,s2 0x52a648446124)]),(15,.b [(11,s1 0x58a488986184),(12,z87),(14,z15),(16,z1)]),(16,.b [(11,s1 0x18a188986584),(12,z87),(14,z15),(15,z1)])]),(14,.b [(9,z5),(11,z21),(12,.b [(11,z4),(13,z15),(15,z83),(16,s2 0xa26644449118)]),(13,.b [(11,s1 0x58a488986184),(12,z23),(15,z83),(16,z276)]),(15,.b [(11,z202),(12,.b [(13,s0 0x5946248988588),(16,s0 0x458a489986184)]),(13,z15),(16,s0 0x158a489992184)]),(16,.b [(11,s1 0x18a188986584),(12,.b [(13,s1 0xa98a121244584),(15,z298)]),(13,z276),(15,z83)])]),(15,.b [(9,z5),(11,z21),(12,.b [(11,z4),(13,z23),(14,z83),(16,z46)]),(13,.b [(11,s1 0x58a488986184),(12,z23),(14,z83),(16,z46)]),(14,.b [(11,s0 0x1626649862118),(12,.b [(13,z400),(16,z133)]),(13,z3),(16,s0 0x158a489992184)]),(16,.b [(11,s0 0x1626619862118),(12,.b [(13,z397),(14,z298)]),(13,.b [(12,s0 0x698a124984584),(14,z298)]),(14,z83)])]),(16,z78)])]
def t_8_11 : PNode := .b [(6,.b [(7,s0 0x146666662188),(9,.b [(10,z126),(12,s1 0x12a222486524),(13,.b [(14,z29),(15,.b [(16,s0 0x6546618922188),(17,s0 0x498a264984584)]),(16,.b [(15,z325),(17,s0 0x498a264984584)]),(17,s0 0x112a266486524)]),(14,.b [(13,z29),(15,z401),(16,.b [(15,s1 0x912a218486524),(17,z203)]),(17,s0 0x112a266486524)]),(15,.b [(13,.b [(16,s0 0x6546624922188),(17,z203)]),(14,s1 0x98a218984584),(16,z11),(17,s0 0x112a266486524)]),(16,.b [(13,.b [(15,z325),(17,z203)]),(14,.b [(15,s1 0x112a262486524),(17,z203)]),(15,z11),(17,s0 0x112a266486524)]),(17,s0 0x98a199984584)]),(10,s1 0x226222122518),(12,z410),(13,.b [(10,s1 0x12a222186524),(12,s1 0x12a222486524),(14,z44),(15,.b [(12,s1 0x52a222492524),(14,s2 0x626124462518),(16,s2 0x626184462518),(17,.b [(14,s0 0x512a262486524),(16,z192)])]),(16,.b [(12,s1 0x52a222492524),(14,.b [(15,z9),(17,s0 0x512a262486524)]),(15,.b [(14,z9),(17,z192)]),(17,z204)]),(17,z12)]),(14,.b [(10,s1 0x12a222186524),(12,s1 0x12a222486524),(13,s0 0x98a661991184),(15,s0 0x98a649991184),(16,.b [(12,s1 0x52a222492524),(13,.b [(15,z9),(17,z280)]),(15,.b [(13,z9),(17,z515)]),(17,z204)]),(17,z12)]),(15,.b [(10,s1 0x12a222186524),(12,s1 0x12a222486524),(13,.b [(12,s1 0x52a222492524),(14,s2 0x626118462518),(16,.b [(14,z9),(17,z516)]),(17,.b [(14,s0 0xa12a186446524),(16,z516)])]),(14,z243),(16,z39),(17,z12)]),(16,.b [(10,s1 0x12a222186524),(12,s1 0x12a222486524),(13,.b [(12,s1 0x52a222492524),(14,s2 0x626118462518),(15,.b [(14,z189),(17,z516)]),(17,.b [(14,z517),(15,z516)])]),(14,.b [(12,s1 0x52a222492524),(13,.b [(15,z189),(17,z517)]),(15,s2 0x1626121122518),(17,.b [(13,s0 0x698a492611184),(15,s0 0x698a486611184)])]),(15,s0 0x98a619991184),(17,s0 0x98a499991184)]),(17,.b [(10,s0 0x52a266492524),(12,s0 0x52a266192524),(13,.b [(12,s0 0x198a264984584),(14,s0 0x198a261984584),(15,.b [(14,s0 0xa12a246446524),(16,z516)]),(16,.b [(14,s0 0x452a262492524),(15,z516)])]),(14,.b [(12,s0 0x112a266186524),(13,.b [(15,.b [(16,.k 31 2621634 1048321 131246696)]),(16,s1 0x9626122122518)]),(15,z52),(16,.b [(13,s0 0x452a262492524),(15,z516)])]),(15,.b [(12,s0 0x112a266186524),(13,.b [(14,s0 0x512a262486524),(16,s0 0x452a226492524)]),(14,s0 0x198a249984584),(16,s0 0x198a219984584)]),(16,z108)])]),(7,z504),(9,s2 0x26444461118),(10,.b [(6,s1 0x226222188518),(7,s2 0x6444649198),(9,z229),(12,z62),(13,.b [(9,z5),(12,z7),(14,.b [(12,s0 0x152a662192124),(15,z24),(16,.b [(12,s0 0x452a662186124),(15,z9),(17,s1 0x958a488912184)]),(17,z0)]),(15,.b [(12,s2 0x806446649198),(14,z24),(16,z1),(17,z0)]),(16,.b [(12,s2 0x806446649198),(14,.b [(12,s2 0x692a112184524),(15,z9),(17,z31)]),(15,z1),(17,z0)])]),(14,.b [(9,z5),(12,z7),(13,s1 0x806224988598),(15,s1 0xa26212188518),(16,.b [(12,.b [(13,s2 0x292a449191124),(15,s1 0x918a248912584),(17,s0 0x8806466649198)]),(13,s2 0x1806118648598),(15,z1),(17,z0)])]),(15,.b [(9,z5),(12,z7),(13,.b [(12,z23),(14,z3),(16,.b [(12,z346),(14,z9),(17,z18)]),(17,z0)]),(14,s1 0xa26212188518),(16,.b [(12,s0 0x152a626192124),(13,.b [(12,s0 0x452a626186124),(14,z9),(17,s0 0x8806466649198)]),(14,s2 0x806464649198),(17,z0)])]),(16,.b [(9,z5),(12,z7),(13,.b [(12,z23),(14,z3),(15,s2 0x1806184648598),(17,z0)]),(14,.b [(12,.b [(13,s1 0x918a224912584),(15,s0 0x8806646649198),(17,s1 0x958a488912184)]),(13,z3),(15,z24),(17,z0)]),(15,s1 0x806248988598)]),(17,.b [(9,z5),(12,z7),(13,.b [(12,z248),(14,z3),(15,.b [(12,z203),(14,s0 0x4806661989198),(16,z18)]),(16,s2 0x806644649198)]),(14,.b [(12,z248),(13,z3),(15,z24),(16,s2 0x806644649198)]),(15,.b [(12,z248),(13,.b [(12,z203),(14,z31),(16,z150)]),(14,z24),(16,z1)]),(16,s1 0xa26122188518)])]),(12,.b [(6,s1 0x226222488518),(7,.b [(9,z5),(10,z299),(13,.b [(14,z174),(15,.b [(14,s0 0x658a648612184),(16,s0 0x658a618612184),(17,z430)]),(16,.b [(14,z431),(15,z144),(17,z430)]),(17,z142)]),(14,.b [(13,s1 0x218a224612584),(15,s0 0x2806646649198),(16,.b [(13,z431),(15,s0 0x8a26646461118),(17,z430)]),(17,s1 0x258a488612184)]),(15,.b [(13,s2 0xa26446461118),(14,z134),(16,z73),(17,s1 0x258a488612184)]),(16,.b [(13,s2 0xa26446461118),(14,.b [(13,s2 0x1806449989198),(15,z518),(17,z430)]),(15,s1 0x218a248612584),(17,z432)])]),(9,s2 0x146444921188),(10,z101),(13,z160),(14,.b [(9,z5),(10,.b [(13,z249),(15,z202),(16,.b [(13,s0 0x452a662486124),(15,s0 0x8a26646449118),(17,s1 0x818a188646584)]),(17,z0)]),(13,s1 0x6226622598),(15,s1 0xa26212488518),(16,.b [(10,.b [(13,s2 0x4946448989188),(15,z53),(17,z519)]),(13,z82),(15,z1),(17,z0)])]),(15,.b [(9,z5),(10,.b [(13,z82),(14,z202),(16,z300),(17,z0)]),(13,.b [(10,.b [(14,z104),(16,s0 0x4946624989188),(17,z519)]),(14,z3),(16,s2 0x12a186446524),(17,z0)]),(14,s1 0xa26212488518),(16,z230)]),(16,.b [(9,z5),(10,.b [(13,z82),(14,.b [(13,z104),(15,s0 0x452a626486124),(17,s0 0x8a26466449118)]),(15,z300),(17,s0 0x2a26466461118)]),(13,.b [(10,.b [(14,z104),(15,s0 0x858a618646184),(17,s0 0x858a498646184)]),(14,z3),(15,s2 0x52a492446124),(17,z0)]),(14,.b [(10,.b [(13,z104),(15,s0 0x8806646649198),(17,z519)]),(13,z3),(15,z24),(17,z0)]),(15,z230)]),(17,z329)]),(13,.b [(6,.b [(10,z299),(12,z510),(14,z426),(15,.b [(12,s0 0x118a664986184),(14,z296),(16,.b [(14,z9),(17,z428)]),(17,.b [(14,s0 0xa626186448518),(16,z428)])]),(16,.b [(12,s0 0x118a664986184),(14,z296),(15,.b [(14,z433),(17,s0 0x5626226488518)]),(17,.b [(14,s0 0xa58a491912184),(15,z518)])]),(17,z12)]),(7,.b [(9,z5),(10,z299),(12,z510),(14,z426),(15,.b [(12,s2 0xa26446461118),(14,z134),(16,z73),(17,.b [(14,z301),(16,z518)])]),(16,.b [(12,s2 0xa26446461118),(14,s2 0x1a26449121118),(15,.b [(14,z433),(17,z430)]),(17,z432)])]),(9,.b [(10,s0 0x52a666486124),(12,s0 0x58a664986184),(14,s0 0x58a661986184),(15,.b [(10,.b [(16,s0 0x458a624986184),(17,s0 0x418a264986584)]),(12,z82),(14,z24),(16,z1),(17,z0)]),(16,.b [(10,.b [(15,s0 0x458a624986184),(17,s0 0x418a264986584)]),(12,z82),(14,.b [(15,s0 0x452a626486124),(17,s0 0x412a266486524)]),(15,z1),(17,z0)])]),(10,z101),(12,z62),(14,z111),(15,.b [(9,z5),(10,.b [(12,s1 0x18a221986584),(14,z202),(16,z300),(17,z0)]),(12,z7),(14,.b [(10,z202),(12,s1 0x12a226486524),(16,z344),(17,z0)]),(16,.b [(10,z300),(12,z513),(14,z344),(17,z0)])]),(16,.b [(9,z5),(10,.b [(12,s1 0x18a221986584),(14,s1 0x18a224986584),(15,z300),(17,s0 0x2a26466461118)]),(12,z7),(14,.b [(10,s1 0x18a224986584),(12,s1 0x12a226486524),(15,z344),(17,s0 0x298a491991184)]),(15,.b [(10,z300),(12,z513),(14,z344),(17,z0)])]),(17,.b [(9,z5),(10,.b [(12,z297),(14,z345),(15,.b [(12,s0 0x418a264986584),(14,s0 0x418a261986584),(16,s0 0x8a26466449118)]),(16,s0 0x2a26466461118)]),(12,z7),(14,.b [(10,z348),(12,z297),(15,z24),(16,z199)]),(15,.b [(10,z348),(12,z297),(14,z345),(16,z1)]),(16,.b [(10,z348),(12,z297),(14,z345),(15,z1)])])]),(14,.b [(6,.b [(10,z299),(12,z520),(13,z44),(15,z173),(16,.b [(12,z521),(13,.b [(15,z433),(17,s0 0xa58a491912184)]),(15,z51),(17,.b [(13,s0 0x658a492612184),(15,s0 0x658a486612184)])]),(17,z12)]),(7,.b [(9,z5),(10,z299),(12,z520),(13,z44),(15,.b [(12,.b [(13,.b []),(16,z518),(17,z430)]),(13,.b [(16,z518),(17,z301)]),(16,z73),(17,z60)]),(16,.b [(12,.b [(13,.b []),(15,z518),(17,z430)]),(13,.b [(15,z433),(17,z301)]),(15,s2 0xa26464461118),(17,z432)])]),(9,.b [(10,s0 0x52a666486124),(12,s0 0x52a666186124),(13,s0 0x946661989188),(15,s0 0x946649989188),(16,.b [(10,.b [(15,s0 0x452a626186124),(17,z203)]),(12,.b [(13,s2 0x292a119184524),(15,s0 0x452a626486124),(17,s0 0x412a266486524)]),(13,z293),(15,z1),(17,z0)])]),(10,z101),(12,z62),(13,z161),(15,z85),(16,.b [(9,z5),(10,.b [(12,.b [(13,s1 0x112a226192524),(15,s0 0x452a626486124),(17,z580)]),(13,s1 0x12a226186524),(15,z300),(17,s0 0x2a26466461118)]),(12,z7),(13,.b [(10,s1 0x12a226186524),(12,z23),(15,z388),(17,s0 0x298a491991184)]),(15,.b [(10,z300),(12,s0 0x152a626192124),(13,z388),(17,z0)])]),(17,.b [(9,z5),(10,.b [(12,z248),(13,z15),(15,s1 0x2806618921198),(16,s0 0x2a26466461118)]),(12,z7),(13,.b [(10,z348),(12,z248),(15,z131),(16,z199)]),(15,.b [(10,z348),(12,z248),(13,z15),(16,z1)]),(16,.b [(10,z348),(12,z248),(13,z15),(15,z1)])])]),(15,.b [(6,.b [(10,z299),(12,z520),(13,.b [(12,z521),(14,z514),(16,z245),(17,.b [(14,z431),(16,z428)])]),(14,z341),(16,z295),(17,z12)]),(7,.b [(9,z5),(10,z299),(12,z520),(13,.b [(12,z250),(14,z174),(16,s2 0x1a26491121118),(17,.b [(14,z431),(16,z302)])]),(14,z341),(16,z295)]),(9,.b [(10,s0 0x52a666486124),(12,s0 0x52a666186124),(13,.b [(10,.b [(16,s0 0x458a618986184),(17,z203)]),(12,z23),(14,z3),(16,.b [(14,s0 0x452a662486124),(17,s0 0x412a266486524)]),(17,z0)]),(14,s0 0x58a649986184),(16,s0 0x58a619986184)]),(10,z101),(12,z62),(13,.b [(9,z5),(10,.b [(12,s0 0x2a26664461118),(14,z249),(16,s1 0x18a248986584),(17,z0)]),(12,z7),(14,.b [(10,z249),(12,s0 0x158a648992184),(16,z59),(17,z0)]),(16,.b [(10,s1 0x18a248986584),(12,s0 0x158a618992184),(14,z59),(17,z0)])]),(14,z112),(16,z58),(17,.b [(9,z5),(10,.b [(12,z248),(13,.b [(12,z203),(14,z429),(16,s0 0x418a219986584)]),(14,z201),(16,z246)]),(12,z7),(13,.b [(10,z348),(12,z248),(14,z201),(16,z246)]),(14,.b [(10,z348),(12,z248),(13,z3),(16,z246)]),(16,.b [(10,z348),(12,z248),(13,.b [(12,z203),(14,z429)]),(14,z201)])])]),(16,.b [(6,.b [(10,z299),(12,z520),(13,.b [(12,z521),(14,.b [(15,z110),(17,s0 0x5626262488518)]),(15,.b [(14,z110),(17,s1 0xa58a448912184)]),(17,z26)]),(14,.b [(12,z521),(13,.b [(15,z9),(17,z303)]),(15,.b [(13,z431),(17,z434)]),(17,z26)]),(15,z39),(17,z12)]),(7,.b [(9,z5),(10,z299),(12,z520),(13,.b [(12,z250),(14,z174),(15,.b [(14,z431),(17,z302)]),(17,s2 0xa26644461118)]),(14,.b [(12,.b [(13,z431),(15,z247),(17,z430)]),(13,.b [(15,z9),(17,z303)]),(15,s0 0x2806646649198),(17,s2 0xa26644461118)]),(15,z39)]),(9,.b [(10,s0 0x52a666486124),(12,s0 0x52a666186124),(13,.b [(10,.b [(15,z325),(17,z203)]),(12,z23),(14,z3),(15,z196),(17,z0)]),(14,.b [(10,.b [(15,z175),(17,z203)]),(12,.b [(13,s0 0x452a662486124),(15,s0 0x8a26646449118),(17,s0 0x412a266486524)]),(13,z3),(15,z24),(17,z0)]),(15,z435)]),(10,z101),(12,z62),(13,.b [(9,z5),(10,.b [(12,s0 0x2a26664461118),(14,z249),(15,s1 0x12a262186524),(17,z0)]),(12,z7),(14,.b [(10,z249),(12,s0 0x152a662192124),(15,z59),(17,s0 0x2946492661188)]),(15,.b [(10,s1 0x12a262186524),(12,s0 0x2946618661188),(14,z59),(17,z0)])]),(14,.b [(9,z5),(10,.b [(12,.b [(13,s0 0x452a662486124),(15,z583),(17,s1 0x818a122646584)]),(13,z249),(15,z202),(17,z0)]),(12,z7),(13,.b [(10,z249),(12,s0 0x152a662192124),(15,z59),(17,z276)]),(15,.b [(10,z202),(12,s0 0x292a649191124),(13,z59),(17,s0 0x298a449991184)])]),(15,z86),(17,z99)]),(17,.b [(6,.b [(10,z299),(12,z520),(13,.b [(12,z521),(14,.b [(15,z110),(16,s0 0x658a492612184)]),(15,.b [(14,z110),(16,s0 0x512a626486124)]),(16,z65)]),(14,.b [(12,z521),(13,.b [(15,s0 0x8a26646461118),(16,z303)]),(15,.b [(13,z431),(16,z434)]),(16,z65)]),(15,.b [(12,z521),(13,.b [(14,s0 0x512a662486124),(16,z518)]),(14,.b [(13,s0 0x512a662486124),(16,s0 0x658a486612184)]),(16,z65)]),(16,s0 0x58a499992184)]),(7,s0 0x18a199992584),(9,s0 0x18a199986584),(10,s1 0x226622122118),(12,z329),(13,.b [(9,z5),(10,.b [(12,z87),(14,z249),(15,.b [(12,s0 0x418a198986584),(14,z347),(16,z53)]),(16,s1 0x18a188986584)]),(12,z7),(14,.b [(10,z249),(12,z87),(15,z24),(16,s2 0x52a648446124)]),(15,.b [(10,s1 0x58a488986184),(12,z87),(14,z15),(16,z1)]),(16,.b [(10,s1 0x18a188986584),(12,z87),(14,z15),(15,z1)])]),(14,.b [(9,z5),(10,.b [(12,s1 0x52a622486124),(13,z249),(15,z83),(16,s1 0x18a188986584)]),(12,z7),(13,.b [(10,z249),(12,s0 0x152a662192124),(15,z83),(16,z276)]),(15,.b [(10,z202),(12,s0 0x292a649191124),(13,z15),(16,s0 0x158a489992184)]),(16,.b [(10,s1 0x18a188986584),(12,s1 0x52a622486124),(13,z276),(15,z83)])]),(15,.b [(9,z5),(10,.b [(12,s1 0x52a622486124),(13,.b [(12,s0 0x6806664921198),(14,z298),(16,z133)]),(14,z83),(16,z300)]),(12,z7),(13,.b [(10,s1 0x58a488986184),(12,z23),(14,z83),(16,z46)]),(14,.b [(10,z202),(12,s1 0x52a622486124),(13,z3),(16,s0 0x158a489992184)]),(16,.b [(10,z300),(12,s0 0x152a626192124),(13,.b [(12,s0 0x698a124984584),(14,z298)]),(14,z83)])]),(16,z78)])]
def t_8_12 : PNode := .b [(6,.b [(7,s0 0x146666662188),(9,.b [(10,z126),(11,s1 0x98a222484584),(13,s1 0x98a221884584),(14,.b [(13,z29),(15,z401),(16,.b [(15,s1 0x998a212484584),(17,z55)]),(17,.b [(15,s0 0x998a246484584),(16,s1 0xa406122462598)])]),(15,.b [(13,s1 0x2406221862598),(14,.b [(16,.b [(17,.k 31 2621634 1048321 131246696)]),(17,s0 0x598a249884584)]),(16,z11),(17,.b [(14,s0 0x598a249884584),(16,s0 0x598a219884584)])]),(16,.b [(13,s1 0x2406221862598),(14,.b [(15,s1 0x912a248486524),(17,z55)]),(15,z11),(17,z227)]),(17,s0 0x98a199984584)]),(10,.b [(11,s0 0x98a666491184),(13,s1 0x98a221884584),(14,.b [(13,z29),(15,z285),(16,.b [(15,s0 0x898a646491184),(17,s1 0x852a188492524)]),(17,.b [(15,s0 0x898a646491184),(16,s1 0x252a188612524)])]),(15,.b [(13,z176),(14,z285),(16,z11),(17,.b [(14,s0 0x498a649891184),(16,s0 0x498a619891184)])]),(16,.b [(13,z176),(14,.b [(15,s1 0x912a248486524),(17,s0 0x898a466491184)]),(15,z11),(17,z333)]),(17,z12)]),(11,z410),(13,s1 0x226221222518),(14,.b [(10,.b [(13,s0 0x298a661911184),(15,s0 0x298a649911184),(16,.b [(15,s1 0x852a248492524),(17,s1 0xa98a122444584)]),(17,z151)]),(11,s1 0x98a222484584),(13,s0 0x98a661991184),(15,s0 0x98a649991184),(16,.b [(13,z176),(15,.b [(13,z9),(17,z515)]),(17,z204)]),(17,z12)]),(15,.b [(10,.b [(13,s1 0x298a221844584),(14,s2 0x112a121186524),(16,z11),(17,z151)]),(11,s1 0x98a222484584),(13,s1 0x98a221884584),(14,z243),(16,z39),(17,z12)]),(16,.b [(10,.b [(13,s1 0x298a221844584),(14,.b [(15,s1 0xa98a212444584),(17,s1 0x1546622622188)]),(15,s0 0x298a619911184),(17,s0 0x298a499911184)]),(11,s1 0x98a222484584),(13,s1 0x98a221884584),(14,.b [(13,z176),(15,s2 0x1626121122518),(17,.b [(13,s0 0x698a492611184),(15,s0 0x698a486611184)])]),(15,s0 0x98a619991184),(17,s0 0x98a499991184)]),(17,.b [(10,.b [(13,z251),(14,.b [(15,z146),(16,s1 0x1626188622518)]),(15,.b [(14,s0 0x698a249844584),(16,s0 0x698a219844584)]),(16,s2 0x112a211186524)]),(11,s0 0x626199262518),(13,s0 0x626198662518),(14,.b [(13,z251),(15,z52),(16,.b [(13,s1 0x626189262518),(15,s2 0x512a224486524)])]),(15,.b [(13,z251),(14,s0 0x198a249984584),(16,s0 0x198a219984584)]),(16,z108)])]),(7,z504),(9,s2 0x26444461118),(10,.b [(6,.b [(11,s2 0x12a444646124),(13,z522),(14,.b [(13,s0 0x258a661912184),(15,s0 0x258a649912184),(16,.b [(15,s0 0x912a619186124),(17,z66)]),(17,.b [(15,s0 0x852a649192124),(16,s0 0x618a499846184)])]),(15,.b [(13,z34),(14,s2 0x112a461186124),(16,z11),(17,.b [(14,s0 0x6626189248518),(16,s0 0x618a499846184)])]),(16,.b [(13,z34),(14,.b [(15,z252),(17,s0 0x852a499192124)]),(15,z436),(17,s0 0x258a499912184)]),(17,z12)]),(7,.b [(9,z126),(11,z7),(13,z522),(14,.b [(13,s0 0x258a661912184),(15,s0 0x258a649912184),(16,.b [(15,s0 0x852a649192124),(17,s0 0x812a199192524)]),(17,z205)]),(15,.b [(13,z437),(14,z134),(16,z11),(17,z205)]),(16,.b [(13,z437),(14,.b [(15,s0 0x852a619192124),(17,s0 0x812a199192524)]),(15,z436),(17,z205)])]),(9,z229),(11,z63),(13,z47),(14,.b [(9,z5),(11,z7),(13,z10),(15,.b [(11,s0 0x292a649191124),(13,s0 0x2a26644661118),(16,z1),(17,z0)]),(16,.b [(11,z45),(13,.b [(15,z9),(17,z280)]),(15,z1),(17,z0)])]),(15,.b [(9,z5),(11,z7),(13,z10),(14,.b [(11,s0 0x1626649262118),(13,s0 0x1626648662118),(16,.b [(13,s0 0x958a621912184),(17,s0 0x958a489912184)]),(17,z0)]),(16,.b [(11,s0 0x1626619262118),(13,s0 0x1626618662118),(14,.b [(13,s0 0x958a621912184),(17,s0 0x918a189912584)]),(17,z0)])]),(16,.b [(9,z5),(11,z7),(13,z10),(14,.b [(11,z45),(13,z3),(15,z24),(17,z0)]),(15,.b [(11,s0 0x292a619191124),(13,s2 0x58a486446184),(14,z24),(17,z0)])]),(17,.b [(9,z5),(11,z7),(13,z10),(14,.b [(11,z105),(13,z167),(15,z24),(16,.b [(13,z88),(15,s0 0x918a219912584)])]),(15,.b [(11,z105),(13,z167),(14,z24),(16,z1)]),(16,.b [(11,z105),(13,z167),(14,.b [(13,s0 0x918a261912584),(15,s0 0x918a249912584)]),(15,z1)])])]),(11,.b [(6,z410),(7,s2 0x146111848588),(9,.b [(10,s0 0x58a666486184),(13,z240),(14,.b [(10,s2 0x1946111888588),(13,z3),(15,z24),(16,.b [(13,s0 0x458a662486184),(15,.b [(17,.k 31 6292996 2881762 127226800)]),(17,z152)]),(17,z0)]),(15,.b [(10,s2 0x1946111888588),(13,.b [(14,z253),(16,z118),(17,z152)]),(14,z24),(16,z1),(17,z0)]),(16,.b [(10,s2 0x1946111888588),(13,.b [(14,s2 0x4946449889188),(15,z118),(17,z152)]),(14,.b [(13,s2 0x698a112484584),(15,z118),(17,z152)]),(15,z1),(17,z0)])]),(10,z158),(13,z47),(14,.b [(9,z5),(10,.b [(13,z507),(15,s0 0x2946649861188),(16,.b [(13,s0 0x458a662486184),(15,s0 0x8946649849188),(17,s1 0x158a622492184)]),(17,z0)]),(13,z10),(15,.b [(10,s0 0x2946649861188),(13,s0 0x2a26644661118),(16,z1),(17,z0)]),(16,.b [(10,z45),(13,s2 0x946449849188),(15,z1),(17,z0)])]),(15,.b [(9,z5),(10,.b [(13,.b [(14,s0 0x5626648622118),(16,z118),(17,s1 0x158a622492184)]),(14,s2 0x12a124646524),(16,z170),(17,z0)]),(13,z10),(14,s1 0x226218622518),(16,s1 0x226248622518)]),(16,.b [(9,z5),(10,.b [(13,.b [(14,z104),(15,z118),(17,s0 0x952a498612124)]),(14,.b [(13,z104),(15,z118),(17,s0 0x8946499849188)]),(15,z170),(17,z523)]),(13,z10),(14,.b [(10,z45),(13,z3),(15,z24),(17,z0)]),(15,z230)]),(17,s1 0x226488622118)]),(13,.b [(6,.b [(10,.b [(14,z296),(15,.b [(14,z524),(16,s0 0x612a619246124),(17,s1 0x118a621986184)]),(16,.b [(14,z524),(15,s0 0x912a619186124),(17,s0 0x912a499186124)]),(17,z151)]),(11,.b [(14,z296),(15,.b [(14,z524),(16,s0 0x652a619212124),(17,z145)]),(16,.b [(14,z524),(15,s0 0x9a26619121118),(17,s0 0x9a26499121118)]),(17,z491)]),(14,z426),(15,.b [(14,z296),(16,s2 0x406186462598),(17,s1 0x58a621892184)]),(16,.b [(14,z296),(15,s2 0x546492462188),(17,s1 0x58a621892184)]),(17,z12)]),(7,s2 0x146112448588),(9,s2 0x6446461198),(10,.b [(9,z5),(11,z7),(14,.b [(11,s0 0x158a661892184),(15,z24),(16,.b [(15,z9),(17,s1 0x158a621892184)]),(17,z0)]),(15,.b [(11,s2 0x806446649198),(14,z24),(16,z1),(17,z0)]),(16,.b [(11,s2 0x806446649198),(14,.b [(15,z9),(17,z31)]),(15,z1),(17,z0)])]),(11,z63),(14,z111),(15,.b [(9,z5),(10,.b [(11,z19),(14,s2 0x1946122448588),(16,.b [(14,z9),(17,s1 0x158a621892184)]),(17,z0)]),(11,z7),(14,s1 0x226219222518),(16,s1 0x226249222518)]),(16,.b [(9,z5),(10,.b [(11,z19),(14,.b [(15,z189),(17,z517)]),(15,s2 0x946492449188),(17,z0)]),(11,z7),(14,.b [(10,.b [(15,s0 0x458a621986184),(17,z517)]),(11,.b [(15,s0 0x458a621986184),(17,s0 0x8946492649188)]),(15,z344),(17,s0 0x298a491991184)]),(15,z411)]),(17,s1 0x226489222118)]),(14,.b [(6,.b [(10,.b [(13,z34),(15,z51),(16,.b [(15,s0 0x858a646492184),(17,s0 0x912a499186124)]),(17,z151)]),(11,.b [(13,z34),(15,z51),(16,.b [(13,z233),(15,z284),(17,s0 0x9a26499121118)]),(17,z491)]),(13,z44),(15,z173),(16,.b [(13,z34),(15,z51),(17,.b [(13,s0 0x658a492612184),(15,s0 0x658a486612184)])]),(17,z12)]),(7,.b [(9,z5),(10,.b [(13,s0 0x252a664612124),(15,s0 0x258a646612184),(16,.b [(15,s0 0x858a646492184),(17,s0 0x812a199192524)]),(17,.b [(15,s0 0x858a646492184),(16,s0 0x652a499212124)])]),(11,z7),(13,z44),(15,.b [(13,.b [(16,s0 0x652a624612124),(17,z301)]),(16,z73),(17,z60)]),(16,.b [(13,.b [(15,z433),(17,z301)]),(15,s2 0xa26464461118),(17,z432)])]),(9,.b [(10,.b [(11,z19),(13,z29),(15,s0 0x2946649921188),(16,.b [(15,s0 0x858a646486184),(17,z55)]),(17,z0)]),(11,z7),(13,s0 0x946661989188),(15,s0 0x946649989188),(16,.b [(10,.b [(15,z254),(17,z55)]),(11,.b [(13,s2 0x698a112484584),(15,z224),(17,z166)]),(13,z293),(15,z1),(17,z0)])]),(10,.b [(9,z5),(11,z7),(13,z10),(15,.b [(11,z286),(13,s1 0x298a211884584),(16,z1),(17,z0)]),(16,.b [(11,.b [(13,s2 0x298a446491184),(15,s0 0x952a619212124),(17,s0 0x912a199212524)]),(13,z293),(15,z1),(17,z0)])]),(11,z63),(13,z47),(15,z85),(16,.b [(9,z5),(10,.b [(11,z19),(13,z293),(15,z131),(17,z0)]),(11,z7),(13,z10),(15,.b [(10,.b [(13,z189),(17,s0 0x858a486646184)]),(11,s0 0x292a619191124),(13,z388),(17,z0)])]),(17,.b [(9,z5),(10,.b [(11,z105),(13,z15),(15,z131),(16,.b [(13,z88),(15,z109)])]),(11,z7),(13,z10),(15,.b [(10,.b [(13,z88),(16,z53)]),(11,z105),(13,z15),(16,z1)]),(16,.b [(10,.b [(13,z88),(15,z109)]),(11,z105),(13,z15),(15,z1)])])]),(15,.b [(6,.b [(10,.b [(13,z34),(14,z514),(16,z245),(17,z151)]),(11,.b [(13,z34),(14,z514),(16,z245),(17,z491)]),(13,z522),(14,z341),(16,z295),(17,z12)]),(7,.b [(9,z5),(10,.b [(13,s0 0x252a664612124),(14,s0 0x258a646612184),(16,z11),(17,.b [(14,s0 0x458a649892184),(16,s0 0x458a619892184)])]),(11,z7),(13,z522),(14,z341),(16,z295)]),(9,.b [(10,.b [(11,z19),(13,z525),(14,s2 0x52a464486124),(16,z11),(17,z0)]),(11,z7),(13,z240),(14,s0 0x58a649986184),(16,s0 0x58a619986184)]),(10,.b [(9,z5),(11,z7),(13,z10),(14,.b [(11,s0 0x158a649892184),(13,z3),(16,.b [(13,z9),(17,s0 0xa98a446611184)]),(17,z0)]),(16,.b [(11,z294),(13,s1 0x18a249886584),(14,z131),(17,z0)])]),(11,z63),(13,z47),(14,z112),(16,z58),(17,.b [(9,z5),(10,.b [(11,z105),(13,z167),(14,z201),(16,z246)]),(11,z7),(13,z10),(14,.b [(10,.b [(13,z88),(16,s0 0x418a219986584)]),(11,z105),(13,z167),(16,z246)]),(16,.b [(10,.b [(13,z88),(14,z429)]),(11,z105),(13,z167),(14,z201)])])]),(16,.b [(6,.b [(10,.b [(13,z34),(14,.b [(15,s0 0x912a649186124),(17,s0 0x858a466492184)]),(15,z11),(17,z26)]),(11,.b [(13,z34),(14,.b [(13,s0 0x8a26664461118),(15,z54),(17,z50)]),(15,s2 0x546491862188),(17,z26)]),(13,z522),(14,.b [(13,z34),(15,.b [(13,s0 0x652a648612124),(17,z434)]),(17,z26)]),(15,z39),(17,z12)]),(7,.b [(9,z5),(10,.b [(13,s0 0x252a664612124),(14,.b [(15,s0 0x9a26649121118),(17,s0 0x858a466492184)]),(15,z11),(17,s0 0x258a466612184)]),(11,z7),(13,z522),(14,.b [(13,.b [(15,z9),(17,z303)]),(15,s0 0x2806646649198),(17,s2 0xa26644461118)]),(15,z39)]),(9,.b [(10,.b [(11,z19),(13,z525),(14,.b [(15,s0 0xa806646461198),(17,z526)]),(15,z11),(17,s0 0x2946499921188)]),(11,z7),(13,z240),(14,.b [(10,.b [(15,z175),(17,z55)]),(11,.b [(13,s0 0x9406661862198),(15,s0 0x9406649862198),(17,z166)]),(13,z3),(15,z24),(17,z0)]),(15,z435)]),(10,.b [(9,z5),(11,z7),(13,z10),(14,.b [(11,.b [(13,s0 0x952a661212124),(15,s0 0x952a649212124),(17,s0 0x912a199212524)]),(13,z3),(15,z24),(17,z0)]),(15,.b [(11,s1 0x292a248484524),(13,.b [(14,z148),(17,s0 0x912a198612524)]),(14,z24),(17,z0)])]),(11,z63),(13,z47),(14,.b [(9,z5),(10,.b [(11,z19),(13,.b [(15,s0 0x952a648612124),(17,s0 0x958a462612184)]),(15,z196),(17,z0)]),(11,z7),(13,z10),(15,.b [(10,.b [(13,z9),(17,z515)]),(11,s0 0x292a649191124),(13,z59),(17,s0 0x298a449991184)])]),(15,z86),(17,z99)]),(17,.b [(6,.b [(10,.b [(13,z34),(14,.b [(15,s0 0x912a649186124),(16,z206)]),(15,.b [(14,s0 0x612a649246124),(16,z206)]),(16,z65)]),(11,.b [(13,z34),(14,.b [(13,s0 0x8a26664461118),(15,s0 0x9a26649121118),(16,z206)]),(15,.b [(13,s0 0x8a26664461118),(14,s0 0x652a649212124),(16,z206)]),(16,z65)]),(13,z522),(14,.b [(13,z34),(15,.b [(13,s0 0x652a648612124),(16,z434)]),(16,z65)]),(15,.b [(13,z34),(14,.b [(13,s0 0x5a26648621118),(16,s0 0x658a486612184)]),(16,z65)]),(16,s0 0x58a499992184)]),(7,s0 0x18a199992584),(9,s0 0x18a199986584),(10,.b [(9,z5),(11,z7),(13,z10),(14,.b [(11,z89),(13,z3),(15,z24),(16,s2 0xa26644449118)]),(15,.b [(11,z89),(13,s1 0x58a489886184),(14,z24),(16,z1)]),(16,.b [(11,z89),(13,s1 0x18a189886584),(14,.b [(13,z31),(15,s0 0xa98a446611184)]),(15,z1)])]),(11,z329),(13,z334),(14,.b [(9,z5),(10,.b [(11,z19),(13,z15),(15,z83),(16,s2 0xa26644449118)]),(11,z7),(13,z10),(15,.b [(10,.b [(13,z31),(16,s0 0x458a489986184)]),(11,s0 0x292a649191124),(13,z15),(16,s0 0x158a489992184)]),(16,.b [(10,.b [(13,z280),(15,z298)]),(11,s1 0x298a122484584),(13,z276),(15,z83)])]),(15,.b [(9,z5),(10,.b [(11,z19),(13,s1 0x58a489886184),(14,z83),(16,z46)]),(11,z7),(13,z10),(14,.b [(10,.b [(13,s0 0x5626648622118),(16,z133)]),(11,s0 0x1626649262118),(13,s0 0x1626648662118),(16,s0 0x158a489992184)]),(16,.b [(10,.b [(13,s0 0x852a624646124),(14,z298)]),(11,s0 0x1626619262118),(13,s0 0x1626618662118),(14,z83)])]),(16,z78)])]
def t_8_13 : PNode := .b [(6,.b [(7,s0 0x146666662188),(9,.b [(10,z126),(11,.b [(14,s1 0x98a226184584),(15,.b [(16,z14),(17,s0 0x498a266184584)]),(16,.b [(15,z14),(17,s0 0x498a266184584)]),(17,s0 0x198a266484584)]),(12,s1 0x12a221886524),(14,s1 0x12a224886524),(15,.b [(14,z91),(16,z11),(17,.b [(14,s0 0x598a249884584),(16,s0 0x598a219884584)])]),(16,.b [(14,z91),(15,z11),(17,z227)]),(17,s0 0x98a199984584)]),(10,.b [(11,s0 0x98a666491184),(12,s1 0x12a221886524),(14,s1 0x12a224886524),(15,.b [(12,s1 0x52a221892524),(14,z285),(16,z11),(17,.b [(14,s0 0x498a649891184),(16,s0 0x498a619891184)])]),(16,.b [(12,s1 0x52a221892524),(14,z527),(15,z11),(17,z333)]),(17,z12)]),(11,.b [(10,s2 0x12a111246524),(12,z43),(14,s1 0x12a224886524),(15,.b [(12,s1 0x52a221892524),(14,z527),(16,s2 0x626184462518),(17,.b [(14,s0 0x498a649891184),(16,s0 0x498a619891184)])]),(16,.b [(12,s1 0x52a221892524),(14,z527),(15,.b [(14,s1 0xa12a244846524),(17,s0 0xa98a119844584)]),(17,z204)]),(17,z12)]),(12,s1 0x226221222518),(14,z418),(15,.b [(10,.b [(12,s1 0x212a221246524),(14,z527),(16,z11),(17,z151)]),(11,.b [(12,s1 0x52a221892524),(14,z527),(16,.b [(14,s1 0x198a226184584),(17,s0 0x598a226484584)]),(17,.b [(14,s0 0xa98a186444584),(16,s0 0x498a626491184)])]),(12,s1 0x12a221886524),(14,s1 0x12a224886524),(16,z39),(17,z12)]),(16,.b [(10,.b [(12,s1 0x212a221246524),(14,z527),(15,s0 0x298a619911184),(17,s0 0x298a499911184)]),(11,.b [(12,s1 0x52a221892524),(14,z527),(15,.b [(14,s1 0x198a226184584),(17,s0 0x598a226484584)]),(17,.b [(14,s1 0x98a626191184),(15,s0 0x498a626491184)])]),(12,s1 0x12a221886524),(14,s1 0x12a224886524),(15,s0 0x98a619991184),(17,s0 0x98a499991184)]),(17,.b [(10,.b [(12,s0 0x112a264986524),(14,s0 0x112a261986524),(15,.b [(14,s0 0x698a249844584),(16,s0 0x698a219844584)]),(16,s2 0x112a211186524)]),(11,.b [(12,s0 0x198a266184584),(14,s0 0x112a261986524),(15,.b [(14,z146),(16,s0 0x598a226484584)]),(16,.b [(14,s0 0x452a261892524),(15,s0 0x598a226484584)])]),(12,s0 0x52a264992524),(14,s0 0x52a261992524),(15,.b [(12,s0 0x112a264986524),(14,s0 0x198a249984584),(16,s0 0x198a219984584)]),(16,z108)])]),(7,z504),(9,s2 0x26444461118),(10,.b [(6,.b [(11,s2 0x12a444646124),(12,z438),(14,z528),(15,.b [(12,z349),(14,z350),(16,z11),(17,.b [(14,s1 0xa58a486112184),(16,s0 0x618a499846184)])]),(16,.b [(12,z349),(14,z350),(15,z436),(17,s0 0x258a499912184)]),(17,z12)]),(7,.b [(9,z126),(11,.b [(12,z129),(14,s1 0x12a224992524),(15,.b [(16,z14),(17,s0 0x412a264992524)]),(16,.b [(15,z14),(17,s0 0x412a264992524)]),(17,z205)]),(12,z438),(14,z528),(15,.b [(12,s2 0x1806446189198),(14,z134),(16,z11),(17,z205)]),(16,.b [(12,s2 0x1806446189198),(14,s2 0x1806449189198),(15,z436),(17,z205)])]),(9,z229),(11,z270),(12,z71),(14,z72),(15,.b [(9,z5),(11,.b [(12,z4),(14,s1 0x12a224986524),(16,s2 0x12a184646524),(17,z0)]),(12,.b [(11,z4),(14,s0 0x2a26644661118),(16,z529),(17,z0)]),(14,z6),(16,.b [(11,s2 0x12a184646524),(12,z529),(14,s0 0x152a621992124),(17,z0)])]),(16,.b [(9,z5),(11,.b [(12,z4),(14,s1 0x12a224986524),(15,s2 0x52a491246124),(17,z0)]),(12,.b [(11,z4),(14,.b [(15,s0 0x452a624986124),(17,s0 0x8a26464649118)]),(15,z529),(17,s0 0x2a26464661118)]),(14,z6),(15,.b [(11,s2 0x52a484646124),(12,z529),(14,s0 0x152a621992124),(17,z0)])]),(17,.b [(9,z5),(11,.b [(12,s0 0x112a264992524),(14,z255),(15,.b [(12,s0 0x412a264986524),(14,z146),(16,z18)]),(16,z439)]),(12,.b [(11,z4),(14,z255),(15,.b [(14,s0 0x412a261986524),(16,z18)]),(16,s0 0x2a26464661118)]),(14,z6),(15,.b [(11,z45),(12,s0 0x112a264992524),(14,z255),(16,z1)]),(16,.b [(11,z439),(12,s0 0x112a264992524),(14,z255),(15,z1)])])]),(11,.b [(6,.b [(10,z424),(12,z425),(14,z528),(15,.b [(12,z342),(14,z350),(16,.b [(14,s0 0x9a26611921118),(17,z66)]),(17,.b [(14,s1 0x58a626192184),(16,z66)])]),(16,.b [(12,z342),(14,z350),(15,.b [(14,z252),(17,z50)]),(17,.b [(14,s0 0xa52a491912124),(15,s0 0x458a626492184)])]),(17,z12)]),(7,.b [(9,z5),(10,z424),(12,z425),(14,z528),(15,.b [(12,s2 0x1a26444921118),(14,z134),(16,z73),(17,.b [(14,s0 0xa12a191912524),(16,s0 0x458a626492184)])]),(16,.b [(12,s2 0x1a26444921118),(14,.b [(15,s0 0x458a626492184),(17,s0 0x418a266492584)]),(15,.b [(14,s0 0xa52a611912124),(17,s0 0x418a266492584)]),(17,z432)])]),(9,.b [(10,s0 0x58a666486184),(12,s0 0x58a666186184),(14,s0 0x52a661986124),(15,.b [(10,z45),(12,.b [(14,z253),(16,z118),(17,z152)]),(14,z24),(16,z1),(17,z0)]),(16,.b [(10,z45),(12,.b [(14,s2 0x298a119184584),(15,z118),(17,z152)]),(14,.b [(15,z118),(17,z152)]),(15,z1),(17,z0)])]),(10,z158),(12,z71),(14,z72),(15,.b [(9,z5),(10,.b [(12,s1 0x12a221986524),(14,s1 0x18a226186584),(16,z170),(17,z0)]),(12,.b [(10,s1 0x12a221986524),(14,s0 0x2a26644661118),(16,z512),(17,z0)]),(14,z6),(16,.b [(10,z170),(12,z512),(14,s0 0x152a621992124),(17,z0)])]),(16,.b [(9,z5),(10,.b [(12,s1 0x12a221986524),(14,s1 0x18a226186584),(15,z170),(17,z523)]),(12,.b [(10,s1 0x12a221986524),(14,s1 0x18a226486584),(15,z512),(17,s0 0x298a499191184)]),(14,z6),(15,.b [(10,z170),(12,z512),(14,s0 0x152a621992124),(17,z0)])]),(17,.b [(9,z5),(10,.b [(12,z440),(14,z255),(15,.b [(12,s0 0x418a266186584),(14,z146),(16,z53)]),(16,z439)]),(12,.b [(10,z130),(14,z255),(15,.b [(14,s0 0x698a249184584),(16,s0 0x698a219184584)]),(16,s0 0x2a26464661118)]),(14,z6),(15,.b [(10,z130),(12,z440),(14,z255),(16,z1)]),(16,.b [(10,z130),(12,z440),(14,z255),(15,z1)])])]),(12,.b [(6,s1 0x226221888518),(7,s2 0x6446449198),(9,s2 0x146446121188),(10,.b [(9,z5),(11,s1 0x226221922518),(14,z6),(15,.b [(11,z292),(14,z24),(16,z1),(17,z0)]),(16,.b [(11,z292),(14,.b [(15,z187),(17,z143)]),(15,z1),(17,z0)])]),(11,z159),(14,z72),(15,.b [(9,z5),(10,.b [(11,z19),(14,s2 0x806466449198),(16,.b [(14,s1 0x1146226262588),(17,s1 0x818a189246584)]),(17,z0)]),(11,.b [(10,z19),(14,s2 0x112a121912524),(16,z56),(17,z0)]),(14,z6),(16,.b [(10,.b [(14,s0 0x452a621986124),(17,z519)]),(11,z56),(14,s0 0x152a621992124),(17,z0)])]),(16,.b [(9,z5),(10,.b [(11,z19),(14,.b [(15,z220),(17,z273)]),(15,s2 0x1806186448598),(17,z0)]),(11,.b [(10,z19),(14,.b [(15,z441),(17,s0 0x858a499246184)]),(15,s0 0x298a619191184),(17,s0 0x298a499191184)]),(14,z6),(15,z411)]),(17,.b [(9,z5),(10,.b [(11,z13),(14,z255),(15,.b [(14,s0 0x412a261986524),(16,z53)]),(16,s2 0x806646449198)]),(11,.b [(10,z19),(14,z255),(15,.b [(14,s0 0x698a249184584),(16,s0 0x698a219184584)]),(16,z304)]),(14,z6),(15,.b [(10,.b [(14,s0 0x412a261986524),(16,z53)]),(11,z13),(14,z255),(16,z1)]),(16,s1 0xa26121888518)])]),(14,.b [(6,s1 0x226224888518),(7,.b [(9,z5),(10,.b [(12,s0 0x252a664612124),(15,s0 0x258a646612184),(16,.b [(15,s0 0x858a646492184),(17,s0 0xa806466449198)]),(17,s1 0x258a486212184)]),(11,.b [(12,z135),(15,s2 0xa26464461118),(16,.b [(15,z284),(17,s0 0xa806466449198)]),(17,s1 0x258a486212184)]),(12,z438),(15,.b [(12,.b [(16,s0 0x652a624612124),(17,s0 0x612a264612524)]),(16,z73),(17,z60)]),(16,.b [(12,.b [(15,s0 0x652a624612124),(17,s0 0x612a264612524)]),(15,s1 0x218a246212584),(17,z432)])]),(9,s2 0x146449121188),(10,.b [(9,z5),(11,s1 0x226224922518),(12,.b [(11,z207),(15,z131),(16,.b [(15,z336),(17,s0 0xa92a464611124)]),(17,z0)]),(15,.b [(11,z286),(12,.b [(16,z336),(17,s0 0x5226264922518)]),(16,z1),(17,z0)]),(16,.b [(11,s2 0x1806119248598),(12,.b [(15,z336),(17,s0 0xa92a464611124)]),(15,z1),(17,z0)])]),(11,.b [(9,z5),(10,.b [(12,z207),(15,s0 0x2946649861188),(16,.b [(12,s0 0x452a664886124),(15,s0 0x8946649849188),(17,s1 0x818a186246584)]),(17,z0)]),(12,s1 0xa26224488518),(15,.b [(10,s0 0x2946649861188),(12,s0 0x2946649261188),(16,z1),(17,z0)]),(16,.b [(10,s2 0x946449249188),(12,s2 0x946449849188),(15,z1),(17,z0)])]),(12,z71),(15,z85),(16,.b [(9,z5),(10,.b [(11,z19),(12,.b [(15,z396),(17,s1 0x958a486212184)]),(15,z131),(17,z0)]),(11,.b [(10,z19),(12,z4),(15,z131),(17,z0)]),(12,.b [(10,.b [(15,s0 0x452a624986124),(17,s0 0x8a26464649118)]),(11,z4),(15,z529),(17,s0 0x2a26464661118)]),(15,s1 0x6266222598)]),(17,z235)]),(15,.b [(6,.b [(10,.b [(12,z349),(14,z514),(16,z245),(17,z151)]),(11,.b [(12,z349),(14,z514),(16,z245),(17,.b [(14,s0 0x458a649892184),(16,s0 0x458a619892184)])]),(12,z438),(14,z341),(16,z295),(17,z12)]),(7,.b [(9,z5),(10,.b [(12,s0 0x252a664612124),(14,s0 0x258a646612184),(16,z11),(17,.b [(14,s0 0x458a649892184),(16,s0 0x458a619892184)])]),(11,.b [(12,z135),(14,s2 0xa26464461118),(16,s2 0x1a26491121118),(17,.b [(14,s0 0x458a649892184),(16,z302)])]),(12,z438),(14,z341),(16,z295)]),(9,.b [(10,.b [(11,z19),(12,z525),(14,s2 0x18a119186584),(16,z11),(17,z0)]),(11,.b [(10,z19),(12,z4),(14,z131),(16,.b [(14,s0 0x458a649886184),(17,z18)]),(17,z0)]),(12,s0 0x52a664986124),(14,s0 0x58a649986184),(16,s0 0x58a619986184)]),(10,.b [(9,z5),(11,.b [(12,z207),(14,s0 0x158a649892184),(16,z294),(17,z0)]),(12,.b [(11,z207),(14,s1 0x18a219886584),(16,s1 0x18a249886584),(17,z0)]),(14,z6),(16,.b [(11,z294),(12,s1 0x18a249886584),(14,s1 0x12a264886524),(17,z0)])]),(11,.b [(9,z5),(10,.b [(12,z207),(14,s0 0x158a649892184),(16,z294),(17,z0)]),(12,.b [(10,z207),(14,s1 0x18a219886584),(16,z56),(17,z0)]),(14,z6),(16,.b [(10,z294),(12,z56),(14,s1 0x12a264886524),(17,z0)])]),(12,z71),(14,z72),(16,z58),(17,.b [(9,z5),(10,.b [(11,z19),(12,s0 0x112a264992524),(14,z201),(16,z246)]),(11,.b [(10,z19),(12,s0 0x112a264992524),(14,z201),(16,z246)]),(12,.b [(10,.b [(14,z429),(16,s0 0x418a219986584)]),(11,z4),(14,z201),(16,z246)]),(14,z6),(16,.b [(10,.b [(12,s0 0x412a264986524),(14,z429)]),(11,.b [(12,s0 0x412a264986524),(14,z429)]),(12,s0 0x112a264992524),(14,z201)])])]),(16,.b [(6,.b [(10,.b [(12,z349),(14,z350),(15,z11),(17,z26)]),(11,.b [(12,z349),(14,z350),(15,.b [(14,s0 0x452a661892124),(17,z50)]),(17,z26)]),(12,z438),(14,z528),(15,z39),(17,z12)]),(7,.b [(9,z5),(10,.b [(12,s0 0x252a664612124),(14,z171),(15,z11),(17,s0 0x258a466612184)]),(11,.b [(12,z135),(14,.b [(15,z54),(17,s0 0xa12a191912524)]),(15,.b [(14,s0 0x452a661892124),(17,z302)]),(17,s2 0xa26644461118)]),(12,z438),(14,z528),(15,z39)]),(9,.b [(10,.b [(11,z19),(12,z525),(14,s2 0x18a119186584),(15,z11),(17,s0 0x2946499921188)]),(11,.b [(10,z19),(12,z4),(14,.b [(15,s0 0x4946626489188),(17,s1 0x946626189188)]),(15,z196),(17,z0)]),(12,s0 0x52a664986124),(14,s0 0x52a661986124),(15,z435)]),(10,.b [(9,z5),(11,.b [(12,z207),(14,s0 0x152a661892124),(15,s2 0x112a184612524),(17,s0 0x298a466491184)]),(12,.b [(11,z207),(14,.b [(15,z148),(17,z143)]),(15,s1 0x12a261886524),(17,z0)]),(14,z6),(15,.b [(11,s2 0x112a191212524),(12,s1 0x12a261886524),(14,z24),(17,z0)])]),(11,.b [(9,z5),(10,.b [(12,z207),(14,s0 0x152a661892124),(15,s0 0x2946619861188),(17,z523)]),(12,.b [(10,z207),(14,s2 0x18a119846584),(15,z56),(17,s0 0x2946499261188)]),(14,z6),(15,.b [(10,s0 0x2946619861188),(12,z56),(14,z24),(17,z0)])]),(12,z71),(14,z72),(15,z86),(17,z99)]),(17,.b [(6,.b [(10,.b [(12,z349),(14,z350),(15,.b [(14,s0 0x452a661892124),(16,z206)]),(16,z65)]),(11,.b [(12,z349),(14,z350),(15,.b [(14,s0 0x452a661892124),(16,z206)]),(16,z65)]),(12,z438),(14,z528),(15,.b [(12,z349),(14,z350),(16,z65)]),(16,s0 0x58a499992184)]),(7,s0 0x18a199992584),(9,s0 0x18a199986584),(10,.b [(9,z5),(11,.b [(12,z207),(14,s0 0x152a661892124),(15,.b [(12,s0 0x452a664886124),(14,s0 0x918a186612584),(16,s0 0x918a126612584)]),(16,s0 0x158a499892184)]),(12,.b [(11,z89),(14,s1 0x52a624886124),(15,.b [(14,s0 0x918a186612584),(16,s0 0x918a126612584)]),(16,s1 0x18a189886584)]),(14,z6),(15,.b [(11,z89),(12,s1 0x58a489886184),(14,z24),(16,z1)]),(16,.b [(11,z89),(12,s1 0x18a189886584),(14,s1 0x52a624886124),(15,z1)])]),(11,.b [(9,z5),(10,.b [(12,z207),(14,s0 0x152a661892124),(15,.b [(12,z351),(14,s0 0x452a661886124),(16,s0 0x458a499886184)]),(16,s0 0x158a499892184)]),(12,.b [(10,z89),(14,s1 0x52a624886124),(15,.b [(14,s0 0x4a26661189118),(16,s0 0x858a466246184)]),(16,s1 0x18a189886584)]),(14,z6),(15,.b [(10,z89),(12,z13),(14,z24),(16,z1)]),(16,.b [(10,z89),(12,z13),(14,s1 0x52a624886124),(15,z1)])]),(12,z334),(14,z235),(15,.b [(9,z5),(10,.b [(11,z19),(12,s1 0x58a489886184),(14,z83),(16,z46)]),(11,.b [(10,z19),(12,z4),(14,z83),(16,z46)]),(12,.b [(10,.b [(14,z298),(16,z133)]),(11,z4),(14,z83),(16,z529)]),(14,z6),(16,.b [(10,.b [(12,s0 0x452a624986124),(14,z298)]),(11,.b [(12,s0 0x698a126184584),(14,z298)]),(12,z529),(14,z83)])]),(16,z78)])]
def t_8_14 : PNode := .b [(6,.b [(7,s0 0x146666662188),(9,.b [(10,z126),(11,.b [(13,s1 0x98a226184584),(15,s1 0x2406218862598),(16,.b [(15,z14),(17,s0 0x498a266184584)]),(17,s0 0x198a266484584)]),(12,.b [(13,z414),(15,s1 0x2406218862598),(16,.b [(15,z14),(17,s0 0x898a199184584)]),(17,.b [(15,s0 0x912a246486524),(16,s0 0xa546466122188)])]),(13,s1 0x98a224884584),(15,s1 0x98a218884584),(16,.b [(13,z91),(15,z11),(17,z227)]),(17,s0 0x98a199984584)]),(10,.b [(11,s0 0x98a666491184),(12,.b [(13,z338),(15,z256),(16,.b [(15,z14),(17,z92)]),(17,.b [(15,s0 0x912a246486524),(16,s0 0x698a499211184)])]),(13,s1 0x98a224884584),(15,s1 0x98a218884584),(16,.b [(12,.b [(15,z14),(17,s0 0x898a466491184)]),(13,z91),(15,z11),(17,z333)]),(17,z12)]),(11,.b [(10,s2 0x12a111246524),(12,z43),(13,s1 0x98a224884584),(15,s1 0x98a218884584),(16,.b [(12,.b [(13,s1 0x406226662598),(15,z54),(17,z50)]),(13,.b [(15,z54),(17,s0 0xa12a191846524)]),(15,z256),(17,z204)]),(17,z12)]),(12,.b [(10,.b [(13,s0 0x298a664911184),(15,s1 0x298a218844584),(16,.b [(15,z14),(17,s0 0xa98a466111184)]),(17,z151)]),(11,s0 0x98a666191184),(13,s0 0x98a664991184),(15,s1 0x98a218884584),(16,.b [(13,.b [(15,z144),(17,s0 0xa98a464911184)]),(15,z256),(17,z204)]),(17,z12)]),(13,z418),(15,s1 0x226212222518),(16,.b [(10,.b [(12,.b [(15,s0 0xa98a619111184),(17,s0 0xa98a499111184)]),(13,s1 0x298a224844584),(15,s0 0x298a619911184),(17,s0 0x298a499911184)]),(11,.b [(12,s2 0x626111862518),(13,.b [(15,s0 0x498a626491184),(17,z50)]),(15,z256),(17,.b [(13,s1 0x98a626191184),(15,s0 0x498a626491184)])]),(12,.b [(13,s2 0x1626112122518),(15,z256),(17,.b [(13,s0 0x698a498611184),(15,s1 0x8546618862188)])]),(13,s1 0x98a224884584),(15,s0 0x98a619991184),(17,s0 0x98a499991184)]),(17,.b [(10,.b [(12,.b [(15,s0 0x912a246186524),(16,s2 0x112a244986524)]),(13,s0 0x1626192622518),(15,z442),(16,s2 0x112a211186524)]),(11,.b [(12,s0 0x198a266184584),(13,.b [(15,.b [(16,.k 31 2621634 1048321 131246696)]),(16,s1 0x626186262518)]),(15,z442),(16,.b [(13,s0 0x8626191862518),(15,s0 0x598a226484584)])]),(12,.b [(13,z103),(15,z442),(16,.b [(13,s1 0x626186262518),(15,s1 0x626192262518)])]),(13,s0 0x626192662518),(15,s0 0x626186662518),(16,z108)])]),(7,z504),(9,s2 0x26444461118),(10,.b [(6,.b [(11,s2 0x12a444646124),(12,.b [(13,s0 0x258a664912184),(15,z42),(16,.b [(15,s0 0x852a646192124),(17,z66)]),(17,.b [(15,s0 0x852a646192124),(16,s0 0x618a499846184)])]),(13,.b [(12,s2 0x112a446186124),(15,z42),(16,.b [(15,s1 0x9626212188518),(17,z66)]),(17,z498)]),(15,z530),(16,.b [(12,.b [(15,s0 0xa58a619112184),(17,s0 0xa58a499112184)]),(13,z91),(15,z436),(17,s0 0x258a499912184)]),(17,z12)]),(7,.b [(9,z126),(11,.b [(12,z129),(13,s1 0x218a224912584),(15,s1 0x218a218912584),(16,.b [(15,z14),(17,z335)]),(17,z205)]),(12,.b [(13,s0 0x258a664912184),(15,s2 0x1946124488588),(16,.b [(15,s0 0x852a646192124),(17,s0 0xa58a466112184)]),(17,z205)]),(13,z6),(15,z530),(16,.b [(12,.b [(15,s0 0xa58a619112184),(17,s0 0xa18a199112584)]),(13,s2 0x1946118488588),(15,z436),(17,z205)])]),(9,z229),(11,z270),(12,.b [(9,z5),(11,.b [(13,z443),(15,z169),(16,.b [(13,s0 0x858a664846184),(15,s0 0x852a646246124),(17,s0 0xa98a466111184)]),(17,z0)]),(13,z6),(15,z22),(16,.b [(11,z45),(13,.b [(15,s0 0x958a618912184),(17,s0 0x918a198912584)]),(15,z1),(17,z0)])]),(13,z113),(15,z114),(16,.b [(9,z5),(11,.b [(12,z4),(13,.b [(12,s0 0x4806666189198),(15,s0 0x858a619846184),(17,s0 0x858a499846184)]),(15,s1 0x292a212184524),(17,z0)]),(12,.b [(11,z4),(13,z23),(15,.b [(13,s0 0x958a624912184),(17,z18)]),(17,z0)]),(13,z6),(15,z22)]),(17,.b [(9,z5),(11,.b [(12,z4),(13,z128),(15,z106),(16,z439)]),(12,.b [(11,z4),(13,z128),(15,z106),(16,.b [(13,s0 0x8806664649198),(15,s0 0x918a219912584)])]),(13,z6),(15,z22),(16,.b [(11,z439),(12,.b [(13,s0 0x918a264912584),(15,s0 0x812a246646524)]),(13,z128),(15,z106)])])]),(11,.b [(6,.b [(10,z424),(12,z425),(13,.b [(12,z342),(15,z42),(16,.b [(15,s0 0x518a626486184),(17,z66)]),(17,z498)]),(15,z530),(16,.b [(12,z342),(13,.b [(15,s0 0x458a626492184),(17,s0 0xa52a491912124)]),(15,z42),(17,.b [(13,s0 0x652a492612124),(15,s0 0x458a626492184)])]),(17,z12)]),(7,.b [(9,z5),(10,z424),(12,z425),(13,z6),(15,z530),(16,.b [(12,s2 0x1a26444921118),(13,.b [(15,s0 0x458a626492184),(17,s0 0x418a266492584)]),(15,.b [(13,s0 0x652a612612124),(17,s0 0x418a266492584)]),(17,z432)])]),(9,.b [(10,s0 0x58a666486184),(12,s0 0x58a666186184),(13,z6),(15,z242),(16,.b [(10,z45),(12,.b [(13,s2 0x298a119184584),(15,z118),(17,z152)]),(13,.b [(15,z118),(17,z152)]),(15,z1),(17,z0)])]),(10,z158),(12,z182),(13,z113),(15,z114),(16,.b [(9,z5),(10,.b [(12,.b [(13,s1 0x118a226192584),(15,z118),(17,s0 0xa98a499111184)]),(13,s1 0x18a226186584),(15,z170),(17,z523)]),(12,.b [(10,z45),(13,z23),(15,z512),(17,s0 0x298a499191184)]),(13,z6),(15,z22)]),(17,.b [(9,z5),(10,.b [(12,z440),(13,z128),(15,z106),(16,z439)]),(12,.b [(10,z130),(13,z128),(15,z106),(16,z304)]),(13,z6),(15,z22),(16,.b [(10,z130),(12,z440),(13,z128),(15,z106)])])]),(12,.b [(6,.b [(10,.b [(13,z98),(15,z42),(16,.b [(15,s0 0x918a619186184),(17,s0 0x918a499186184)]),(17,z151)]),(11,z43),(13,s2 0x12a446446124),(15,z530),(16,.b [(13,z98),(15,z42),(17,.b [(13,s0 0x658a498612184),(15,s0 0x652a486612124)])]),(17,z12)]),(7,.b [(9,z5),(10,.b [(13,s0 0x258a664612184),(15,s0 0x252a646612124),(16,.b [(15,s0 0x852a646492124),(17,z195)]),(17,.b [(15,s0 0x852a646492124),(16,s0 0x658a499212184)])]),(11,z43),(13,z6),(15,z530),(16,.b [(13,s2 0xa26446461118),(15,.b [(13,s0 0x658a618612184),(17,s0 0x612a246612524)]),(17,z432)])]),(9,.b [(10,.b [(11,z129),(13,s0 0x2946664921188),(15,s2 0x58a464486184),(16,.b [(15,s0 0x852a646486124),(17,s0 0x818a199186584)]),(17,z0)]),(11,s0 0x946666189188),(13,s0 0x946664989188),(15,z242),(16,.b [(10,.b [(15,s0 0x858a619186184),(17,s0 0x818a199186584)]),(11,z292),(13,z82),(15,z1),(17,z0)])]),(10,.b [(9,z5),(11,.b [(13,z502),(15,z499),(16,.b [(13,s1 0x918a224612584),(15,s0 0x958a619212184),(17,s0 0x958a499212184)]),(17,z0)]),(13,z6),(15,z22),(16,.b [(11,z292),(13,z82),(15,z1),(17,z0)])]),(11,z159),(13,z113),(15,z114),(16,.b [(9,z5),(10,.b [(11,z19),(13,z82),(15,.b [(13,s0 0x958a624612184),(17,s0 0x952a486612124)]),(17,z0)]),(11,.b [(10,z19),(13,s1 0x298a224484584),(15,s0 0x298a619191184),(17,s0 0x298a499191184)]),(13,z6),(15,z22)]),(17,.b [(9,z5),(10,.b [(11,z13),(13,z128),(15,z106),(16,.b [(13,z198),(15,s0 0x812a246646524)])]),(11,.b [(10,z19),(13,z128),(15,z106),(16,z304)]),(13,z6),(15,z22),(16,.b [(10,.b [(13,z198),(15,s0 0x812a246646524)]),(11,z13),(13,z128),(15,z106)])])]),(13,.b [(6,z418),(7,s2 0x146118448588),(9,.b [(10,z592),(11,.b [(10,z19),(12,z4),(15,.b [(16,s1 0x18a264986584),(17,s0 0x692a246484524)]),(16,.b [(15,s0 0x8a26646449118),(17,s0 0x9406499862198)]),(17,z0)]),(12,s0 0x58a664986184),(15,z242),(16,.b [(10,s2 0x1946118488588),(11,.b [(15,z224),(17,z166)]),(12,z82),(15,z1),(17,z0)])]),(10,.b [(9,z5),(11,s1 0x806226188598),(12,.b [(11,s0 0x158a664892184),(15,.b [(16,s0 0x6946618621188),(17,s0 0x912a186612524)]),(16,.b [(15,s1 0x9806219248598),(17,z419)]),(17,z0)]),(15,z22),(16,.b [(11,s2 0x1806119248598),(12,z82),(15,z1),(17,z0)])]),(11,.b [(9,z5),(10,.b [(12,s0 0x158a664892184),(15,z202),(16,.b [(12,s0 0x458a664886184),(15,s0 0x8a26646449118),(17,s1 0x158a624892184)]),(17,z0)]),(12,s1 0x6226622598),(15,z22),(16,.b [(10,.b [(12,s2 0x5946118888588),(15,z53),(17,z519)]),(12,s2 0x1946118848588),(15,z1),(17,z0)])]),(12,z183),(15,z114),(16,.b [(9,z5),(10,.b [(11,z19),(12,z82),(15,s2 0x946498449188),(17,z0)]),(11,.b [(10,z19),(12,z4),(15,s2 0x946498449188),(17,z0)]),(12,.b [(10,.b [(15,s0 0x458a624986184),(17,s0 0x8946498649188)]),(11,z4),(15,z513),(17,s0 0x2946498661188)]),(15,z22)]),(17,s1 0x226486222118)]),(15,.b [(6,.b [(10,.b [(12,.b [(16,s0 0x618a619246184),(17,s0 0x5406266222598)]),(13,.b [(16,s0 0x458a619892184),(17,s0 0x9626192488518)]),(16,z245),(17,z151)]),(11,.b [(12,.b [(13,.b []),(16,s0 0x458a619892184),(17,z145)]),(13,.b [(16,s0 0x458a619892184),(17,s0 0xa626191848518)]),(16,z245),(17,s1 0x58a618892184)]),(12,.b [(13,.b [(16,s1 0x406266262598),(17,s0 0x9406198922598)]),(16,z245),(17,s1 0x58a618892184)]),(13,.b [(12,.b [(16,s0 0x658a618612184),(17,s0 0x9406198922598)]),(16,z245),(17,z498)]),(16,z295),(17,z12)]),(7,s2 0x146124448588),(9,s2 0x6464461198),(10,.b [(9,z5),(11,.b [(12,z4),(13,s2 0x118a118612584),(16,z294),(17,z0)]),(12,.b [(11,z4),(13,z23),(16,.b [(13,s0 0x8806664649198),(17,z18)]),(17,z0)]),(13,z6),(16,.b [(11,z294),(12,.b [(13,z396),(17,s0 0x8806466649198)]),(13,.b [(12,s0 0x958a618612184),(17,s0 0x912a192612524)]),(17,z0)])]),(11,.b [(9,z5),(10,.b [(12,s2 0x1946124848588),(13,s2 0x18a119246584),(16,z294),(17,z0)]),(12,.b [(10,s2 0x806464649198),(13,z23),(16,z56),(17,z0)]),(13,z6),(16,.b [(10,z294),(12,z56),(13,.b [(12,z441),(17,s0 0x8806466649198)]),(17,z0)])]),(12,.b [(9,z5),(10,.b [(11,z19),(13,s2 0x806466449198),(16,.b [(13,s1 0x1146226262588),(17,s1 0x158a618892184)]),(17,z0)]),(11,.b [(10,z19),(13,z443),(16,z56),(17,z0)]),(13,z6),(16,.b [(10,.b [(13,s0 0x458a618986184),(17,z519)]),(11,z56),(13,s0 0x158a618992184),(17,z0)])]),(13,z113),(16,z58),(17,s1 0x226492222118)]),(16,.b [(6,.b [(10,.b [(12,.b [(15,s0 0x912a646186124),(17,s0 0x918a466186184)]),(13,.b [(15,s0 0x852a646492124),(17,s0 0x858a466492184)]),(15,z42),(17,z26)]),(11,.b [(12,.b [(13,.b []),(15,z54),(17,z50)]),(13,.b [(15,z54),(17,z50)]),(15,z42),(17,z26)]),(12,.b [(13,.b [(15,z531),(17,s0 0xa58a464912184)]),(15,z42),(17,z26)]),(13,.b [(12,.b [(15,z144),(17,z228)]),(15,z42),(17,z26)]),(15,z39),(17,z12)]),(7,.b [(9,z5),(10,.b [(12,.b [(15,s0 0x852a646492124),(17,s0 0x858a466492184)]),(13,z413),(15,s0 0x252a646612124),(17,s0 0x258a466612184)]),(11,.b [(12,z135),(13,.b [(15,z54),(17,s0 0xa12a191912524)]),(15,.b [(13,s1 0xa12a244912524),(17,z302)]),(17,s2 0xa26644461118)]),(12,.b [(13,s0 0x2806664649198),(15,.b [(13,z531),(17,z302)]),(17,s2 0xa26644461118)]),(13,z6),(15,z39)]),(9,.b [(10,.b [(11,z19),(12,.b [(15,s0 0x852a646486124),(17,z526)]),(13,s2 0x18a119186584),(15,z11),(17,s0 0x2946499921188)]),(11,.b [(10,z19),(12,z4),(13,.b [(15,s0 0x4946626489188),(17,s0 0x9a26192448518)]),(15,z196),(17,z0)]),(12,.b [(10,.b [(15,s0 0x852a646186124),(17,s0 0x858a466186184)]),(11,z4),(13,z23),(15,z196),(17,z0)]),(13,z6),(15,z435)]),(10,.b [(9,z5),(11,.b [(12,z4),(13,s2 0x118a118612584),(15,z499),(17,s0 0x298a466491184)]),(12,.b [(11,z4),(13,z23),(15,z196),(17,z0)]),(13,z6),(15,z22)]),(11,.b [(9,z5),(10,.b [(12,.b [(13,s1 0x1146226262588),(15,s0 0x952a646212124),(17,s0 0x958a466212184)]),(13,s2 0x18a119246584),(15,s0 0x2946619861188),(17,z523)]),(12,.b [(10,.b [(13,s0 0x8806664649198),(15,s0 0x852a646246124),(17,s0 0x858a466246184)]),(13,z23),(15,z56),(17,s0 0x2946499261188)]),(13,z6),(15,z22)]),(12,.b [(9,z5),(10,.b [(11,z19),(13,.b [(15,z500),(17,s0 0xa98a464911184)]),(15,z196),(17,z0)]),(11,.b [(10,z19),(13,z443),(15,z169),(17,z479)]),(13,z6),(15,z22)]),(13,z113),(15,z114),(17,z99)]),(17,.b [(6,.b [(10,.b [(12,.b [(15,s0 0x912a646186124),(16,s0 0x918a466186184)]),(13,.b [(15,s0 0x852a646492124),(16,z206)]),(15,z42),(16,z65)]),(11,.b [(12,.b [(13,.b []),(15,s0 0x8a26646461118),(16,z206)]),(13,.b [(15,s0 0x8a26646461118),(16,z206)]),(15,z42),(16,z65)]),(12,.b [(13,.b [(15,z531),(16,s0 0xa58a464912184)]),(15,z42),(16,z65)]),(13,.b [(12,.b [(15,s0 0x9a26644921118),(16,s0 0x658a498612184)]),(15,z42),(16,z65)]),(15,z530),(16,s0 0x58a499992184)]),(7,s0 0x18a199992584),(9,s0 0x18a199986584),(10,.b [(9,z5),(11,.b [(12,z4),(13,s1 0x806626189198),(15,z499),(16,s0 0x158a499892184)]),(12,.b [(11,z89),(13,z23),(15,s1 0x58a498886184),(16,s2 0xa26644449118)]),(13,z6),(15,z22),(16,.b [(11,z89),(12,.b [(13,z419),(15,s1 0x118a198892584)]),(13,s1 0x298a124884584),(15,z1)])]),(11,.b [(9,z5),(10,.b [(12,z13),(13,s1 0x2806624921198),(15,z202),(16,s0 0x158a499892184)]),(12,.b [(10,z89),(13,z23),(15,s1 0x58a498886184),(16,s2 0x52a644846124)]),(13,z6),(15,z22),(16,.b [(10,z89),(12,z13),(13,s1 0x298a124884584),(15,z1)])]),(12,.b [(9,z5),(10,.b [(11,z13),(13,z87),(15,s1 0x58a498886184),(16,s2 0xa26644449118)]),(11,.b [(10,z19),(13,z87),(15,z169),(16,z479)]),(13,z6),(15,z22),(16,.b [(10,.b [(13,s0 0x418a198986584),(15,z53)]),(11,z479),(13,z87),(15,z1)])]),(13,z235),(15,s1 0x226612222118),(16,z78)])]
def t_8_15 : PNode := .b [(6,.b [(7,s0 0x146666662188),(9,.b [(10,z126),(11,.b [(13,.b [(16,s1 0x198a262484584),(17,s0 0x498a266184584)]),(14,s1 0x12a218986524),(16,s1 0x98a262184584),(17,s0 0x198a266484584)]),(12,.b [(13,z414),(14,.b [(16,.b [(17,.k 31 2621634 1048321 131246696)]),(17,s0 0x898a199184584)]),(16,z94),(17,.b [(14,s0 0x512a249886524),(16,s0 0x512a219886524)])]),(13,.b [(14,z29),(16,z94),(17,.b [(14,s0 0x598a261884584),(16,s0 0x512a219886524)])]),(14,s1 0x12a218886524),(16,s1 0x12a248886524),(17,s0 0x98a199984584)]),(10,.b [(11,s0 0x98a666491184),(12,.b [(13,z338),(14,s1 0x52a218892524),(16,s1 0x52a248892524),(17,.b [(14,s0 0x512a249886524),(16,s0 0x698a499211184)])]),(13,.b [(12,z338),(14,z29),(16,s1 0x52a248892524),(17,.b [(14,s0 0x498a661891184),(16,s0 0x512a219886524)])]),(14,s1 0x12a218886524),(16,s1 0x12a248886524),(17,z12)]),(11,.b [(10,s2 0x12a111246524),(12,z43),(13,.b [(12,s2 0x626112462518),(14,s1 0x52a218892524),(16,s1 0x52a248892524),(17,.b [(14,s0 0x498a661891184),(16,s0 0x512a219886524)])]),(14,s1 0x12a218886524),(16,s1 0x12a248886524),(17,z12)]),(12,.b [(10,.b [(13,s0 0x298a664911184),(14,s1 0x212a212246524),(16,s1 0x52a248892524),(17,z151)]),(11,s0 0x98a666191184),(13,s0 0x98a664991184),(14,s1 0x12a218886524),(16,s1 0x12a248886524),(17,z12)]),(13,.b [(10,.b [(12,s2 0x112a112186524),(14,z29),(16,s1 0x52a248892524),(17,z151)]),(11,.b [(12,s2 0x626111862518),(14,s1 0x52a218892524),(16,s1 0x52a248892524),(17,.b [(14,s0 0x498a662491184),(16,s1 0x98a662191184)])]),(12,s2 0x12a112446524),(14,z44),(16,s1 0x12a248886524),(17,z12)]),(14,s1 0x226212222518),(16,s1 0x6262222598),(17,.b [(10,.b [(12,.b [(14,s0 0x912a246186524),(16,s0 0x612a219246524)]),(13,.b [(14,s0 0x698a261844584),(16,s0 0x452a219892524)]),(14,s0 0x112a249986524),(16,s0 0x112a219986524)]),(11,.b [(12,s0 0x198a266184584),(13,.b [(14,s0 0x598a262484584),(16,s0 0x452a219892524)]),(14,s0 0x112a249986524),(16,s0 0x112a219986524)]),(12,.b [(13,z103),(14,s0 0x112a249986524),(16,s0 0x112a219986524)]),(13,.b [(12,s0 0x198a264984584),(14,s0 0x198a261984584),(16,s0 0x112a219986524)]),(14,s0 0x52a249992524),(16,s0 0x52a219992524)])]),(7,z504),(9,s2 0x26444461118),(10,.b [(6,.b [(11,s2 0x12a444646124),(12,.b [(13,s0 0x258a664912184),(14,z444),(16,s0 0x112a619986124),(17,.b [(14,s0 0x852a646192124),(16,s0 0x618a499846184)])]),(13,.b [(12,s2 0x112a446186124),(14,z444),(16,s0 0x112a619986124),(17,.b [(14,s1 0x258a498912184),(16,s0 0x618a499846184)])]),(14,z445),(16,z446),(17,z12)]),(7,.b [(9,z126),(11,.b [(12,z129),(13,.b [(16,s1 0x218a261912584),(17,s0 0x618a264912584)]),(14,s1 0x12a218992524),(16,s1 0x12a248992524),(17,z205)]),(12,.b [(13,s0 0x258a664912184),(14,s2 0x1806461189198),(16,s2 0x1806491189198),(17,z205)]),(13,.b [(12,z250),(14,z29),(16,s2 0x1806491189198),(17,z205)]),(14,z445),(16,z446)]),(9,z229),(11,z270),(12,.b [(9,z5),(11,.b [(13,s2 0x52a446246124),(14,z169),(16,s0 0x1626619262118),(17,z0)]),(13,.b [(11,z45),(14,z447),(16,s0 0x152a618992124),(17,z0)]),(14,.b [(11,z169),(13,z447),(16,.b [(13,s0 0x452a648986124),(17,s1 0x818a198846584)]),(17,z0)]),(16,z16)]),(13,.b [(9,z5),(11,.b [(12,z4),(14,s1 0x12a218986524),(16,s1 0x12a248986524),(17,z0)]),(12,.b [(11,z4),(14,z447),(16,s0 0x152a618992124),(17,z0)]),(14,.b [(11,s1 0x12a218986524),(12,z447),(16,s2 0x18a198446584),(17,z0)]),(16,z16)]),(14,z237),(16,z238),(17,.b [(9,z5),(11,.b [(12,z4),(13,.b [(12,s0 0xa98a264444584),(14,s0 0x412a249986524),(16,z208)]),(14,z352),(16,z84)]),(12,.b [(11,z4),(13,z23),(14,z352),(16,z84)]),(13,.b [(11,z45),(12,z23),(14,z352),(16,z84)]),(14,.b [(11,s1 0x12a218986524),(12,.b [(13,s0 0x918a264912584),(16,z208)]),(13,z3),(16,z84)]),(16,z16)])]),(11,.b [(6,.b [(10,z424),(12,z425),(13,.b [(12,z342),(14,z444),(16,s0 0x112a619986124),(17,.b [(14,s0 0x458a662492184),(16,z66)])]),(14,z445),(16,z446),(17,z12)]),(7,.b [(9,z5),(10,z424),(12,z425),(13,.b [(12,z250),(14,z174),(16,.b [(14,s0 0x458a662492184),(17,s0 0x418a266492584)]),(17,.b [(14,s0 0x458a662492184),(16,s0 0xa12a119912524)])]),(14,z445),(16,z446)]),(9,.b [(10,s0 0x58a666486184),(12,s0 0x58a666186184),(13,.b [(10,z45),(12,z23),(14,z3),(16,.b [(14,s0 0x458a662486184),(17,z152)]),(17,z0)]),(14,s0 0x52a649986124),(16,s0 0x52a619986124)]),(10,z158),(12,z182),(13,.b [(9,z5),(10,.b [(12,s2 0x12a112646524),(14,z507),(16,s1 0x18a262186584),(17,z0)]),(12,.b [(10,s2 0x12a112646524),(14,s0 0x158a662192184),(16,s0 0x152a618992124),(17,z0)]),(14,.b [(10,z507),(12,s0 0x158a662192184),(16,s2 0x18a198446584),(17,z0)]),(16,z16)]),(14,z237),(16,z238),(17,.b [(9,z5),(10,.b [(12,z440),(13,.b [(12,s0 0x418a266186584),(14,s0 0x412a249986524),(16,z208)]),(14,z352),(16,z84)]),(12,.b [(10,z130),(13,z23),(14,z352),(16,z84)]),(13,.b [(10,z130),(12,z440),(14,z352),(16,z84)]),(14,.b [(10,z130),(12,z440),(13,z3),(16,z84)]),(16,z16)])]),(12,.b [(6,.b [(10,.b [(13,z98),(14,z444),(16,s0 0x112a619986124),(17,z151)]),(11,z43),(13,s2 0x12a446446124),(14,z445),(16,z446),(17,z12)]),(7,.b [(9,z5),(10,.b [(13,s0 0x258a664612184),(14,s0 0x252a646612124),(16,z149),(17,.b [(14,z532),(16,s0 0x658a499212184)])]),(11,z43),(13,.b [(14,z174),(16,s1 0x12a249892524),(17,z142)]),(14,z445),(16,z446)]),(9,.b [(10,.b [(11,z129),(13,s0 0x2946664921188),(14,s2 0x58a464486184),(16,s2 0x18a191186584),(17,z0)]),(11,s0 0x946666189188),(13,s0 0x946664989188),(14,s0 0x52a649986124),(16,s0 0x52a619986124)]),(10,.b [(9,z5),(11,.b [(13,z502),(14,z533),(16,s0 0x152a619892124),(17,z0)]),(13,.b [(11,z502),(14,z3),(16,s1 0x12a249886524),(17,z0)]),(14,.b [(11,z533),(13,z3),(16,.b [(13,s1 0x112a219892524),(17,s0 0xa92a446611124)]),(17,z0)]),(16,z16)]),(11,z159),(13,z160),(14,z237),(16,z238),(17,.b [(9,z5),(10,.b [(11,z13),(13,z82),(14,z352),(16,z84)]),(11,.b [(10,z19),(13,z82),(14,z352),(16,z84)]),(13,.b [(10,.b [(14,s0 0x412a249986524),(16,z208)]),(11,z13),(14,z352),(16,z84)]),(14,.b [(10,.b [(13,z198),(16,z208)]),(11,z13),(13,z3),(16,z84)]),(16,z16)])]),(13,.b [(6,.b [(10,.b [(12,s0 0x118a664986184),(14,z296),(16,s0 0x112a619986124),(17,z151)]),(11,.b [(12,s0 0x118a664986184),(14,z296),(16,s0 0x112a619986124),(17,.b [(14,z524),(16,s0 0x452a619892124)])]),(12,z510),(14,z426),(16,z446),(17,z12)]),(7,.b [(9,z5),(10,.b [(12,s0 0x258a664612184),(14,s0 0x252a646612124),(16,z149),(17,.b [(14,z524),(16,s0 0x452a619892124)])]),(11,.b [(12,z135),(14,s2 0x1a26449121118),(16,.b [(14,z524),(17,s0 0xa12a119912524)]),(17,.b [(14,z301),(16,s0 0xa12a119912524)])]),(12,z510),(14,z426),(16,z446)]),(9,.b [(10,.b [(11,z19),(12,s2 0x52a446486124),(14,z29),(16,s2 0x18a191186584),(17,z0)]),(11,.b [(10,z19),(12,z4),(14,.b [(16,s0 0x452a619886124),(17,s0 0x692a246484524)]),(16,.b [(14,s0 0x458a661886184),(17,s0 0x9406499862198)]),(17,z0)]),(12,s0 0x58a664986184),(14,s0 0x58a661986184),(16,s0 0x52a619986124)]),(10,.b [(9,z5),(11,.b [(12,s0 0x158a664892184),(14,s0 0x158a661892184),(16,s0 0x152a619892124),(17,z0)]),(12,.b [(11,s0 0x158a664892184),(14,s1 0x12a219886524),(16,s1 0x18a261886584),(17,z0)]),(14,.b [(11,s0 0x158a661892184),(12,s1 0x12a219886524),(16,s1 0x18a264886584),(17,z0)]),(16,z16)]),(11,.b [(9,z5),(10,.b [(12,s0 0x158a664892184),(14,s0 0x158a661892184),(16,s0 0x152a619892124),(17,z0)]),(12,.b [(10,s0 0x158a664892184),(14,z223),(16,s1 0x18a261886584),(17,z0)]),(14,.b [(10,s0 0x158a661892184),(12,z223),(16,s1 0x18a264886584),(17,z0)]),(16,z16)]),(12,z183),(14,z237),(16,z238),(17,.b [(9,z5),(10,.b [(11,z19),(12,z297),(14,z345),(16,z84)]),(11,.b [(10,z19),(12,z297),(14,z345),(16,z84)]),(12,.b [(10,.b [(14,s0 0x418a261986584),(16,z208)]),(11,z4),(14,z345),(16,z84)]),(14,.b [(10,.b [(12,s0 0x418a264986584),(16,z208)]),(11,.b [(12,s0 0x418a264986584),(16,z208)]),(12,z297),(16,z84)]),(16,z16)])]),(14,.b [(6,s1 0x226218888518),(7,s2 0x6464449198),(9,s2 0x146461121188),(10,.b [(9,z5),(11,s1 0x226218922518),(12,.b [(11,z4),(13,z23),(16,.b [(13,s0 0x5626618922118),(17,z391)]),(17,z0)]),(13,.b [(11,s2 0x112a119212524),(12,z23),(16,.b [(12,s0 0x952a618612124),(17,s0 0x958a492612184)]),(17,z0)]),(16,z16)]),(11,.b [(9,z5),(10,.b [(12,s2 0x946461849188),(13,s0 0x2946661861188),(16,s0 0x152a619892124),(17,z0)]),(12,s1 0xa26218488518),(13,.b [(10,s0 0x2946661861188),(12,z223),(16,.b [(12,s0 0x8946661249188),(17,s1 0x958a492212184)]),(17,z0)]),(16,z16)]),(12,.b [(9,z5),(10,.b [(11,z19),(13,z293),(16,.b [(13,s0 0x5626618622118),(17,s1 0x818a192246584)]),(17,z0)]),(11,s1 0x226218622518),(13,s1 0x226219222518),(16,z16)]),(13,z161),(16,z238),(17,.b [(9,z5),(10,.b [(11,z19),(12,.b [(13,.b [(16,.k 31 5341192 1343472 128658082)]),(16,z208)]),(13,z15),(16,z84)]),(11,.b [(10,z19),(12,z4),(13,z15),(16,z84)]),(12,.b [(10,.b [(13,z31),(16,z208)]),(11,z4),(13,z15),(16,z84)]),(13,.b [(10,.b [(12,z346),(16,z208)]),(11,.b [(12,s0 0x9946261248588),(16,z208)]),(12,z23),(16,z84)]),(16,z16)])]),(16,.b [(6,s1 0x226248888518),(7,.b [(9,z5),(10,.b [(12,.b [(14,z532),(17,s0 0x858a466492184)]),(13,.b [(14,z532),(17,s0 0x858a466492184)]),(14,s0 0x252a646612124),(17,s0 0x258a466612184)]),(11,.b [(12,z135),(13,.b [(14,z532),(17,z50)]),(14,.b [(13,s0 0x5806662489198),(17,s0 0x612a246612524)]),(17,s1 0x258a462212184)]),(12,.b [(13,s0 0x2806664649198),(14,.b [(13,z531),(17,s0 0x612a246612524)]),(17,s1 0x258a462212184)]),(13,.b [(12,z250),(14,z174),(17,s1 0x258a462212184)]),(14,z445)]),(9,s2 0x146491121188),(10,.b [(9,z5),(11,s1 0x226248922518),(12,.b [(11,z4),(13,z23),(14,.b [(13,z148),(17,s0 0x5226249922518)]),(17,z0)]),(13,.b [(11,s2 0x1806191248598),(12,z23),(14,z3),(17,z0)]),(14,.b [(11,z533),(12,.b [(13,z148),(17,s1 0x958a462212184)]),(13,z3),(17,z0)])]),(11,.b [(9,z5),(10,.b [(12,s2 0x946491849188),(13,.b [(12,s0 0x6806664921198),(14,s0 0x452a649886124),(17,s0 0x8946499849188)]),(14,z533),(17,z523)]),(12,s1 0xa26248488518),(13,.b [(10,s2 0x946491249188),(12,z23),(14,z3),(17,z0)]),(14,.b [(10,z533),(12,s2 0x58a461846184),(13,z3),(17,z0)])]),(12,.b [(9,z5),(10,.b [(11,z19),(13,s2 0x1806192448598),(14,.b [(13,z500),(17,s1 0x958a462212184)]),(17,z0)]),(11,s1 0x226248622518),(13,s1 0x226249222518),(14,.b [(10,.b [(13,s0 0x452a648986124),(17,z519)]),(11,z169),(13,z447),(17,z0)])]),(13,.b [(9,z5),(10,.b [(11,z19),(12,s2 0x946492449188),(14,s2 0x946498449188),(17,z0)]),(11,.b [(10,z19),(12,z4),(14,s2 0x946498449188),(17,z0)]),(12,.b [(10,.b [(14,s0 0x452a648986124),(17,s0 0x8946498649188)]),(11,z4),(14,z447),(17,s0 0x2946498661188)]),(14,s1 0xa26244888518)]),(14,z237),(17,s1 0x6662222198)]),(17,.b [(6,.b [(10,.b [(12,.b [(14,s0 0x912a646186124),(16,s0 0x918a466186184)]),(13,.b [(14,z532),(16,z206)]),(14,z444),(16,z65)]),(11,.b [(12,.b [(13,.b []),(14,z532),(16,z206)]),(13,.b [(14,z532),(16,z206)]),(14,z444),(16,z65)]),(12,.b [(13,.b [(14,z531),(16,s0 0xa58a464912184)]),(14,z444),(16,z65)]),(13,.b [(12,.b [(14,s0 0x652a648612124),(16,s0 0x658a498612184)]),(14,z444),(16,z65)]),(14,z445),(16,s0 0x58a499992184)]),(7,s0 0x18a199992584),(9,s0 0x18a199986584),(10,.b [(9,z5),(11,.b [(12,z4),(13,.b [(12,s0 0x918a198612584),(14,s0 0x918a192612584),(16,s0 0x458a499886184)]),(14,z533),(16,s0 0x158a499892184)]),(12,.b [(11,z89),(13,z23),(14,s1 0x58a498886184),(16,z534)]),(13,.b [(11,z89),(12,z23),(14,z3),(16,z534)]),(14,.b [(11,z89),(12,.b [(13,z148),(16,s1 0x118a198892584)]),(13,z3),(16,s1 0x18a198886584)]),(16,z16)]),(11,.b [(9,z5),(10,.b [(12,z13),(13,.b [(12,z351),(14,s0 0xa98a191844584),(16,s0 0x458a499886184)]),(14,z533),(16,s0 0x158a499892184)]),(12,.b [(10,z89),(13,z23),(14,s1 0x58a498886184),(16,z534)]),(13,.b [(10,z89),(12,z13),(14,z3),(16,z534)]),(14,.b [(10,z89),(12,z13),(13,z3),(16,s1 0x18a198886584)]),(16,z16)]),(12,.b [(9,z5),(10,.b [(11,z13),(13,z87),(14,s1 0x58a498886184),(16,z534)]),(11,.b [(10,z19),(13,z87),(14,z169),(16,z479)]),(13,.b [(10,.b [(14,s0 0x452a648986124),(16,s0 0x458a498986184)]),(11,z13),(14,z447),(16,s0 0x158a498992184)]),(14,.b [(10,.b [(13,s0 0x418a198986584),(16,s1 0x118a198892584)]),(11,z169),(13,z87),(16,s1 0x18a198886584)]),(16,z16)]),(13,.b [(9,z5),(10,.b [(11,z19),(12,z87),(14,z15),(16,z534)]),(11,.b [(10,z19),(12,z87),(14,z15),(16,z534)]),(12,.b [(10,.b [(14,z347),(16,s0 0x458a498986184)]),(11,z4),(14,z447),(16,s0 0x158a498992184)]),(14,.b [(10,.b [(12,s0 0x418a198986584),(16,s0 0x858a462646184)]),(11,.b [(12,s0 0x418a198986584),(16,s0 0x858a462646184)]),(12,z87),(16,s1 0x18a198886584)]),(16,z16)]),(14,s1 0x226612222118),(16,s1 0x6662222198)])]
def t_9_10 : PNode := .b [(6,s1 0x8a222248584),(7,.b [(6,z448),(8,z353),(11,z100),(12,.b [(11,s0 0x92a666119124),(13,s0 0x92a664919124),(14,.b [(11,s2 0x92a444919124),(13,z354),(15,z449),(16,.b [(15,s0 0x892a646119124),(17,s0 0x8226199126518)]),(17,z8)]),(15,.b [(11,s2 0x92a444919124),(13,s2 0x92a446119124),(14,z134),(16,z73),(17,z8)]),(16,.b [(11,s2 0x92a444919124),(13,s2 0x92a446119124),(14,.b [(15,s0 0x8626619126118),(17,s0 0x892a466119124)]),(15,z74),(17,z8)])]),(13,.b [(11,z21),(12,s0 0x626664926118),(14,z450),(15,.b [(11,.b [(16,s0 0x492a618919124),(17,s0 0xa12a198446524)]),(12,z277),(14,z134),(16,z73),(17,z8)]),(16,.b [(11,.b [(15,s0 0xa52a618446124),(17,s0 0xa12a198446524)]),(12,z277),(14,s2 0x192a448449124),(15,z74),(17,z8)])]),(14,.b [(11,z21),(12,.b [(11,z305),(13,s0 0x2406664986198),(15,s2 0x92a461119124),(16,.b [(15,s0 0x892a649119124),(17,s0 0xa406466186198)]),(17,z8)]),(13,s0 0x92a661919124),(15,s0 0x92a649919124),(16,.b [(11,.b [(15,s0 0x6406626186198),(17,s0 0x6006266186598)]),(12,.b [(15,s0 0xa406619186198),(17,s0 0xa006199186598)]),(13,z257),(15,z74),(17,z8)])]),(15,.b [(11,z21),(12,.b [(11,z305),(13,s0 0x2406664986198),(14,s2 0x1946121188588),(16,s2 0x192a484449124),(17,z8)]),(13,.b [(11,.b [(16,s0 0x492a624919124),(17,s0 0x6006266186598)]),(12,z250),(14,z174),(16,s2 0x192a484449124),(17,z8)]),(14,s0 0x626649926118),(16,s0 0x626619926118)]),(16,.b [(11,z21),(12,.b [(11,z305),(13,s0 0x2406664986198),(14,.b [(15,s0 0x892a619119124),(17,s0 0x892a499119124)]),(15,z258),(17,z8)]),(13,.b [(11,.b [(15,s0 0xa52a618446124),(17,s0 0xa52a498446124)]),(12,z250),(14,z174),(15,z258),(17,z8)]),(14,.b [(11,.b [(15,s0 0xa406649186198),(17,s0 0x6006266186598)]),(12,.b [(15,s0 0xa406649186198),(17,s0 0xa006199186598)]),(13,z354),(15,z449),(17,z8)]),(15,s0 0x92a619919124)]),(17,z535)]),(8,s2 0x26111124518),(11,.b [(6,.b [(12,s2 0x52a444912124),(13,.b [(12,z200),(14,z171),(15,.b [(16,s0 0x652a618912124),(17,s0 0x4a26264924518)]),(16,.b [(15,s0 0x5a26624921118),(17,s0 0x4a26264924518)]),(17,z8)]),(14,.b [(12,s2 0xa26111924518),(13,z244),(15,z117),(16,.b [(15,s2 0x252a461912124),(17,s2 0x4a26244924518)]),(17,z8)]),(15,.b [(12,s2 0xa26111924518),(13,.b [(16,s0 0x652a624912124),(17,s0 0x6006264986598)]),(14,z197),(16,z149),(17,z8)]),(16,.b [(12,s2 0xa26111924518),(13,.b [(15,s0 0x652a624912124),(17,s0 0x6006264986598)]),(14,.b [(15,s2 0x252a491912124),(17,s2 0x252a611912124)]),(15,z172),(17,z427)]),(17,s0 0xa26199924518)]),(7,.b [(12,s2 0x12a111912524),(13,.b [(12,z200),(14,z171),(15,.b [(16,s0 0x652a618912124),(17,s0 0x492a264918524)]),(16,.b [(15,s0 0x5a26624921118),(17,s0 0x492a264918524)]),(17,z41)]),(14,.b [(12,z259),(13,z244),(15,z117),(16,.b [(15,s2 0x612a124912524),(17,s2 0x492a244918524)]),(17,z41)]),(15,.b [(12,z259),(13,.b [(16,s0 0x652a624912124),(17,s0 0x612a264912524)]),(14,z197),(16,z149),(17,z41)]),(16,.b [(12,z259),(13,.b [(15,s0 0x652a624912124),(17,s0 0x612a264912524)]),(14,.b [(15,s2 0x212a191912524),(17,s2 0x612a244912524)]),(15,z172),(17,z41)])]),(8,.b [(12,.b [(13,.b [(17,.b [])]),(14,.b [(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 7 9 13 16)]),(17,.b [])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(13,.b [(12,.b [(17,.b [])]),(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 7 9 12 16)]),(17,.b [])]),(16,.b [(15,.b [(17,.c 7 9 12 15)]),(17,.b [])]),(17,.b [(15,.b []),(16,.b [])])]),(14,.b [(12,.b [(16,.b []),(17,.b [])]),(13,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(16,.b [(17,.c 7 9 12 16)]),(17,.b [(16,.c 7 9 12 17)])]),(16,.b [(15,.b [(17,.c 7 9 12 15)]),(17,.b [])]),(17,.b [(15,.b [(16,.c 7 5 12 15)]),(16,.b [])])]),(15,.b [(12,.b [(16,.b [(17,.c 7 9 13 16)]),(17,.b [])]),(13,.b [(16,.b [(17,.c 7 9 12 16)]),(17,.b [])]),(14,.b [(16,.b [(17,.c 7 9 12 16)]),(17,.b [(16,.c 7 9 12 17)])]),(16,.b [(17,.b [])]),(17,.b [(16,.b [])])]),(16,.b [(12,.b [(17,.b [])]),(13,.b [(15,.b [(17,.c 7 9 12 15)]),(17,.b [])]),(14,.b [(15,.b [(17,.c 7 9 12 15)]),(17,.b [])]),(15,.b [(17,.b [])]),(17,.b [(15,.b [])])])]),(12,z182),(13,.b [(12,s0 0x626664926118),(14,z450),(15,.b [(12,.b [(14,z536),(16,z336),(17,s0 0x912a198912524)]),(14,.b [(12,s0 0x6a26644921118),(16,z187),(17,z143)]),(16,.b [(12,z336),(14,z187),(17,z20)]),(17,.b [(12,s0 0x5226264922518),(14,z143),(16,z150)])]),(16,.b [(12,.b [(14,s2 0x192a118918524),(15,z509),(17,s0 0x912a198912524)]),(14,.b [(12,s2 0x2a26111924518),(15,z187),(17,z143)]),(15,.b [(12,z336),(14,z187),(17,z20)]),(17,.b [(12,s0 0x5226264922518),(14,z143),(15,z67)])])]),(14,.b [(12,.b [(13,s2 0x152a448912124),(15,s2 0x112a121912524),(16,.b [(13,z451),(15,s2 0x226191926518),(17,z20)]),(17,.b [(13,s0 0x912a261912524),(15,s0 0x912a249912524),(16,s2 0x5226211922518)])]),(13,s0 0x92a661919124),(15,s0 0x92a649919124),(16,.b [(12,.b [(13,s2 0x92a449919124),(15,z67),(17,z20)]),(13,.b [(12,s2 0x92a449919124),(15,z67),(17,z377)]),(15,.b [(12,s2 0x92a461919124),(13,s0 0x952a621912124),(17,s0 0x912a189912524)]),(17,.b [(12,s2 0x5226244922518),(13,s0 0x912a261912524),(15,s0 0x912a249912524)])])]),(15,.b [(12,.b [(13,.b [(14,s0 0x5626648922118),(16,s0 0x5626618922118),(17,z20)]),(14,s2 0x112a121912524),(16,s2 0x152a484912124),(17,.b [(13,z451),(14,s0 0x5226249922518),(16,z391)])]),(13,.b [(12,.b [(14,s0 0x5626648922118),(16,s0 0x5626618922118),(17,z20)]),(14,.b [(12,s0 0x5626648922118),(16,s0 0x6a26611921118),(17,s0 0x912a189912524)]),(16,.b [(12,s0 0x5626618922118),(14,s0 0x4806661989198),(17,z391)]),(17,.b [(12,z346),(14,s0 0x5226249922518),(16,z391)])]),(14,s0 0x626649926118),(16,s0 0x626619926118)]),(16,.b [(12,.b [(13,.b [(14,s2 0x226119926518),(15,z509),(17,s0 0x952a498912124)]),(14,.b [(13,z451),(15,s2 0x5226121922518),(17,z20)]),(15,s2 0x152a484912124),(17,z304)]),(13,.b [(12,.b [(14,s0 0x4806661989198),(15,z509),(17,s0 0x952a498912124)]),(14,.b [(12,z346),(15,z220),(17,z273)]),(15,.b [(12,z346),(14,z220),(17,z20)]),(17,.b [(12,s0 0x6a26464921118),(14,z273),(15,s0 0x912a219912524)])]),(14,.b [(12,.b [(13,z306),(15,z153),(17,z20)]),(13,.b [(12,s2 0x226119926518),(15,z220),(17,z273)]),(15,.b [(12,s2 0x92a491919124),(13,s0 0x952a621912124),(17,s0 0x952a489912124)]),(17,.b [(12,s2 0x92a611919124),(13,z273),(15,s0 0x912a219912524)])]),(15,s0 0x92a619919124)]),(17,z535)]),(12,.b [(6,.b [(11,z355),(13,s2 0x12a446446124),(14,.b [(11,z119),(13,z98),(15,z117),(16,.b [(15,s2 0x218a464646184),(17,z428)]),(17,z8)]),(15,.b [(11,z119),(13,z98),(14,z197),(16,z149),(17,z8)]),(16,.b [(11,z119),(13,z98),(14,.b [(15,z110),(17,s2 0x218a644646184)]),(15,z172),(17,z427)]),(17,s0 0xa26199924518)]),(7,.b [(11,s1 0x92a222448524),(13,s1 0x98a221248584),(14,.b [(11,z356),(13,z244),(15,z117),(16,.b [(15,s1 0x992a212448524),(17,s2 0x598a211248584)]),(17,z41)]),(15,.b [(11,z356),(13,s2 0x192a112448524),(14,z197),(16,z149),(17,z41)]),(16,.b [(11,z356),(13,s2 0x192a112448524),(14,.b [(15,s2 0x598a121248584),(17,s1 0x992a122448524)]),(15,z172),(17,z41)])]),(8,.b [(11,z120),(13,s0 0x98a664649184),(14,.b [(11,z57),(13,z209),(15,.b [(16,s2 0x498a491249184),(17,s0 0x992a186448524)]),(16,.b [(15,z121),(17,z452)]),(17,.b [(15,z121),(16,z452)])]),(15,.b [(11,z57),(13,z209),(14,.b [(16,s0 0x498a619249184),(17,s0 0x598a249248584)]),(16,.b [(14,s0 0x498a649249184),(17,s0 0x598a219248584)]),(17,.b [(14,s0 0x498a649249184),(16,s0 0x498a619249184)])]),(16,.b [(11,z57),(13,z209),(14,.b [(15,s2 0x98a464649184),(17,z210)]),(15,.b [(14,s2 0x98a464649184),(17,z210)]),(17,.b [(14,.b []),(15,.b [])])])]),(11,z100),(13,z160),(14,.b [(11,s1 0x92a222448524),(13,s0 0x92a661919124),(15,s0 0x92a649919124),(16,.b [(11,.b [(13,s2 0x498a448649184),(15,z67),(17,z20)]),(13,.b [(11,s2 0x498a449249184),(15,z67),(17,z377)]),(15,.b [(11,s1 0x812a262446524),(13,s0 0x952a621912124),(17,s0 0x912a189912524)]),(17,.b [(11,s1 0x852a622446124),(13,s0 0x912a261912524),(15,s0 0x912a249912524)])])]),(15,.b [(11,s1 0x92a222448524),(13,s1 0x98a221248584),(14,s0 0x626649926118),(16,s0 0x626619926118)]),(16,.b [(11,s1 0x92a222448524),(13,s1 0x98a221248584),(14,.b [(11,.b [(13,z306),(15,z153),(17,z20)]),(13,.b [(11,s1 0x812a226446524),(15,z220),(17,z273)]),(15,.b [(11,s1 0xa92a212444524),(13,s0 0x952a621912124),(17,s0 0x952a489912124)]),(17,.b [(11,s1 0x852a622446124),(13,z273),(15,s0 0x912a219912524)])]),(15,s0 0x92a619919124)]),(17,z535)]),(13,.b [(6,.b [(11,z355),(12,s2 0x12a446446124),(14,s2 0x52a449112124),(15,.b [(11,z119),(12,z98),(14,z197),(16,z149),(17,z8)]),(16,.b [(11,z119),(12,z98),(14,s2 0xa26119124518),(15,z172),(17,z427)]),(17,s0 0xa26199924518)]),(7,.b [(11,z21),(12,s1 0x98a221248584),(14,s2 0x12a119112524),(15,.b [(11,z356),(12,z277),(14,z197),(16,z149),(17,z41)]),(16,.b [(11,z356),(12,z277),(14,z211),(15,z172),(17,z41)])]),(8,.b [(11,z120),(12,s0 0x98a664649184),(14,.b [(11,z57),(12,z209),(15,.b [(16,s2 0x498a491249184),(17,s0 0x992a186448524)]),(16,.b [(15,z121),(17,z452)]),(17,.b [(15,z121),(16,z452)])]),(15,.b [(11,z57),(12,z209),(14,.b [(16,s0 0x492a619849124),(17,s0 0x592a249848524)]),(16,.b [(14,s0 0x492a649849124),(17,s0 0x592a219848524)]),(17,.b [(14,s0 0x492a649849124),(16,s0 0x492a619849124)])]),(16,.b [(11,z57),(12,z209),(14,.b [(15,s2 0x98a464649184),(17,z210)]),(15,.b [(14,s2 0x98a464649184),(17,z210)]),(17,.b [(14,.b [(15,.c 6 5 11 14)]),(15,.b [])])])]),(11,z100),(12,z183),(14,z111),(15,.b [(11,z21),(12,s1 0x98a221248584),(14,s0 0x626649926118),(16,s0 0x626619926118)]),(16,.b [(11,z21),(12,s1 0x98a221248584),(14,.b [(11,.b [(12,s1 0x818a224646584),(15,z153),(17,z20)]),(12,.b [(11,s1 0x812a226446524),(15,z153),(17,z20)]),(15,z537),(17,z199)]),(15,s0 0x92a619919124)]),(17,z535)]),(14,.b [(6,.b [(11,z355),(12,.b [(11,z119),(13,z107),(15,z51),(16,.b [(15,s0 0x9a26619121118),(17,z428)]),(17,z8)]),(13,s2 0x146449186188),(15,z173),(16,.b [(11,z119),(12,.b [(15,s0 0xa52a619112124),(17,s0 0xa52a499112124)]),(13,s0 0x2146661986188),(15,z51),(17,z427)]),(17,s0 0xa26199924518)]),(7,.b [(11,z21),(12,.b [(11,s0 0x252a666112124),(13,z107),(15,s2 0x192a124448524),(16,.b [(15,s0 0x9a26619121118),(17,s0 0xa52a466112124)]),(17,z41)]),(13,s1 0x92a224848524),(15,s1 0x98a212248584),(16,.b [(11,z356),(12,.b [(15,s0 0xa52a619112124),(17,s0 0xa12a199112524)]),(13,z211),(15,z172),(17,z41)])]),(8,.b [(11,z120),(12,.b [(11,z57),(13,s2 0x192a118448524),(15,z122),(16,.b [(15,s0 0x8946649189188),(17,z452)]),(17,.b [(15,s0 0x8946649189188),(16,z452)])]),(13,s0 0x946661989188),(15,z538),(16,.b [(11,z57),(12,.b [(15,s2 0x592a124848524),(17,z210)]),(13,s2 0x192a118448524),(15,z122),(17,.b [(15,.b [])])])]),(11,z100),(12,.b [(11,s0 0x92a666119124),(13,s0 0x92a664919124),(15,s1 0x98a212248584),(16,.b [(11,.b [(13,s2 0x598a112248584),(15,z67),(17,z579)]),(13,.b [(11,s2 0x498a446249184),(15,z509),(17,s0 0x912a198912524)]),(15,.b [(11,s0 0x952a626112124),(13,s0 0x952a624912124),(17,z20)]),(17,.b [(11,s0 0x912a266112524),(13,s0 0x912a264912524),(15,z67)])])]),(13,z161),(15,z85),(16,.b [(11,z21),(12,.b [(11,.b [(13,z451),(15,s0 0xa92a619111124),(17,z580)]),(13,.b [(11,s0 0x8406666186198),(15,z509),(17,s0 0x952a498912124)]),(15,.b [(11,s0 0x952a626112124),(13,s0 0x952a624912124),(17,z20)]),(17,.b [(11,z580),(13,z451),(15,s0 0x912a219912524)])]),(13,s1 0x92a224848524),(15,s0 0x92a619919124)]),(17,z535)]),(15,.b [(6,.b [(11,z355),(12,.b [(11,z119),(13,z107),(14,z51),(16,z357),(17,z8)]),(13,.b [(11,z119),(12,z200),(14,z51),(16,z357),(17,z8)]),(14,z173),(16,z453),(17,s0 0xa26199924518)]),(7,.b [(11,z21),(12,.b [(11,s0 0x252a666112124),(13,z107),(14,s2 0x1946121188588),(16,z154),(17,z41)]),(13,.b [(11,z356),(12,z200),(14,z171),(16,z154),(17,z41)]),(14,s1 0x98a212248584),(16,z177)]),(8,.b [(11,z120),(12,.b [(11,z57),(13,.b [(14,s0 0x498a649249184),(16,s0 0x498a619249184),(17,s0 0x992a198448524)]),(14,z122),(16,.b [(14,s0 0x498a649249184),(17,s0 0x598a219248584)]),(17,.b [(14,s0 0x498a649249184),(16,s0 0x498a619249184)])]),(13,.b [(11,z57),(12,.b [(14,s0 0x492a661849124),(16,s2 0x492a491849124),(17,s0 0x592a264848524)]),(14,z122),(16,.b [(14,s0 0x492a661849124),(17,z452)]),(17,.b [(14,s0 0x492a661849124),(16,z452)])]),(14,z538),(16,.b [(11,z57),(12,.b [(14,s2 0x492a461849124),(17,z210)]),(13,.b [(14,s2 0x498a449249184),(17,z210)]),(14,z122),(17,.b [(14,.b [])])])]),(11,z100),(12,.b [(11,s0 0x92a666119124),(13,s0 0x92a664919124),(14,s1 0x98a212248584),(16,.b [(11,s2 0x146184986588),(13,s2 0x112a192112524),(14,.b [(11,s0 0x8546626186188),(13,s0 0x8546624986188),(17,z20)]),(17,.b [(11,s0 0x912a266112524),(13,s0 0x912a264912524),(14,s1 0x858a612246184)])])]),(13,.b [(11,z21),(12,s0 0x626664926118),(14,z450),(16,.b [(11,.b [(12,s0 0x858a618646184),(14,s0 0x858a612646184),(17,z20)]),(12,s2 0x12a192446524),(14,s2 0x12a198446524),(17,.b [(11,s1 0x912a262112524),(12,s0 0x858a618646184),(14,s0 0x858a612646184)])])]),(14,z112),(16,z58),(17,z535)]),(16,.b [(6,.b [(11,z355),(12,.b [(11,z119),(13,z107),(14,.b [(15,z110),(17,s0 0x8a26199124518)]),(15,z358),(17,z26)]),(13,.b [(11,z119),(12,z200),(14,z171),(15,z358),(17,z26)]),(14,.b [(11,z119),(12,.b [(15,z247),(17,s0 0xa146499186188)]),(13,z244),(15,z117),(17,z26)]),(15,s2 0x146491186188),(17,s0 0xa26199924518)]),(7,.b [(11,z21),(12,.b [(11,s0 0x252a666112124),(13,z107),(14,.b [(15,s0 0xa52a646112124),(17,z539)]),(15,z154),(17,z41)]),(13,.b [(11,z356),(12,z200),(14,z171),(15,z154),(17,z41)]),(14,.b [(11,z356),(12,.b [(15,z247),(17,s0 0xa12a199112524)]),(13,z244),(15,z117),(17,z41)]),(15,s1 0x92a248848524)]),(8,.b [(11,z120),(12,.b [(11,z57),(13,.b [(14,s2 0x498a449249184),(15,s0 0x8946619189188),(17,s0 0x992a198448524)]),(14,.b [(15,s0 0x8946619189188),(17,s0 0x8946499189188)]),(15,z307),(17,z48)]),(13,.b [(11,z57),(12,.b [(14,s0 0x492a661849124),(15,s2 0x592a184848524),(17,s0 0x592a264848524)]),(14,.b [(15,s2 0x98a464649184),(17,s0 0x592a261848524)]),(15,z307),(17,z48)]),(14,.b [(11,z57),(12,.b [(15,z121),(17,s2 0x592a244848524)]),(13,.b [(15,z121),(17,s0 0x992a192448524)]),(15,z307),(17,z48)]),(15,z435)]),(11,z100),(12,.b [(11,s0 0x92a666119124),(13,s0 0x92a664919124),(14,.b [(11,.b [(13,z306),(15,z222),(17,z20)]),(13,.b [(11,s0 0x952a662112124),(15,s0 0x952a648912124),(17,s0 0x912a198912524)]),(15,.b [(11,z222),(13,z500),(17,z20)]),(17,.b [(11,s0 0x912a266112524),(13,s0 0x912a264912524),(15,z153)])]),(15,s1 0x92a248848524)]),(13,.b [(11,z21),(12,s0 0x626664926118),(14,z450),(15,s1 0x92a248848524)]),(14,.b [(11,z21),(12,.b [(11,.b [(13,s0 0xa92a661111124),(15,z583),(17,z20)]),(13,.b [(11,s0 0x952a662112124),(15,s0 0x952a648912124),(17,z20)]),(15,.b [(11,z583),(13,z451),(17,s0 0x912a189912524)]),(17,.b [(11,s0 0x8406666186198),(13,s0 0x912a261912524),(15,s0 0x912a249912524)])]),(13,s0 0x92a661919124),(15,s0 0x92a649919124)]),(15,z86),(17,z535)]),(17,.b [(6,.b [(11,s1 0xa26622121118),(12,.b [(11,z119),(13,z107),(14,.b [(15,z110),(16,s2 0x612a611846124)]),(15,.b [(14,s0 0x612a649846124),(16,s0 0x612a619846124)]),(16,z26)]),(13,.b [(11,z119),(12,z200),(14,z171),(15,.b [(14,s0 0x612a649846124),(16,s0 0x612a619846124)]),(16,z26)]),(14,.b [(11,z119),(12,.b [(15,z247),(16,s0 0x618a499246184)]),(13,z244),(15,z117),(16,z26)]),(15,.b [(11,z119),(12,.b [(14,s0 0x9a26646121118),(16,s0 0x618a499246184)]),(13,.b [(14,s0 0x612a661846124),(16,s1 0x1a26648921118)]),(14,z197),(16,z26)]),(16,z155)]),(7,.b [(11,z21),(12,.b [(11,s0 0x198a199248584),(13,s0 0x198a198648584),(14,.b [(15,z540),(16,s1 0x198a188648584)]),(15,.b [(14,z540),(16,s1 0x198a188648584)]),(16,s2 0x1946211188588)]),(13,.b [(11,s1 0x252a622112124),(12,z142),(14,z402),(15,.b [(14,s1 0x252a618912124),(16,s1 0x252a648912124)]),(16,s2 0x1946211188588)]),(14,.b [(11,s1 0x252a622112124),(12,.b [(15,s0 0x598a186248584),(16,s2 0x1946244988588)]),(13,s0 0x198a192648584),(15,s0 0x198a186648584),(16,s2 0x1946211188588)]),(15,.b [(11,s1 0x252a622112124),(12,.b [(14,s0 0x9946246188588),(16,s1 0x1946248988588)]),(13,.b [(14,s1 0x252a624912124),(16,s1 0x1946248988588)]),(14,z60),(16,z102)]),(16,s1 0x98a122248584)]),(8,.b [(11,z120),(12,.b [(11,s0 0x198a199248584),(13,s0 0x198a198648584),(14,.b [(15,z540),(16,s0 0x498a499249184)]),(15,.b [(14,z540),(16,s0 0x498a499249184)]),(16,z48)]),(13,.b [(11,z57),(12,z142),(14,z402),(15,.b [(14,s0 0x492a661849124),(16,s2 0x498a491249184)]),(16,z48)]),(14,.b [(11,z57),(12,.b [(15,s0 0x598a186248584),(16,s2 0x492a611849124)]),(13,s0 0x198a192648584),(15,s0 0x198a186648584),(16,z48)]),(15,.b [(11,z57),(12,.b [(14,s0 0x492a649849124),(16,s0 0x492a619849124)]),(13,.b [(14,s0 0x492a649849124),(16,s0 0x492a619849124)]),(14,z60),(16,z102)]),(16,s0 0x98a466649184)]),(11,s1 0x226622122118),(12,.b [(11,s0 0x92a666119124),(13,s0 0x92a664919124),(14,.b [(11,.b [(13,s0 0x598a192248584),(15,s0 0x598a186248584),(16,s2 0x92a644919124)]),(13,s1 0x98a486249184),(15,s1 0x98a492249184),(16,.b [(11,s0 0x8146266186588),(13,s0 0x8146264986588),(15,z153)])]),(15,.b [(11,.b [(13,s0 0x8146264986588),(14,z222),(16,s0 0x6a26619121118)]),(13,.b [(11,s0 0x8146266186588),(14,z500),(16,s0 0x5946218988588)]),(14,s1 0x92a618849124),(16,s1 0x92a648849124)]),(16,s1 0x98a122248584)]),(13,.b [(11,z21),(12,s0 0x626664926118),(14,z450),(15,.b [(11,.b [(12,s0 0x818a198646584),(14,z347),(16,z150)]),(12,.b [(11,s1 0x852a622446124),(14,z347),(16,s0 0xa98a118644584)]),(14,s1 0x92a618849124),(16,s1 0x92a648849124)]),(16,s1 0x98a122248584)]),(14,.b [(11,z21),(12,.b [(11,s1 0x98a488649184),(13,s1 0x98a489249184),(15,.b [(11,z540),(13,s0 0x598a188648584),(16,s1 0x858a462246184)]),(16,.b [(11,s0 0x8406666186198),(13,s0 0x8146261986588),(15,s0 0x8146249986588)])]),(13,s0 0x92a661919124),(15,s0 0x92a649919124),(16,s1 0x98a122248584)]),(15,.b [(11,z21),(12,.b [(11,s1 0x98a488649184),(13,s1 0x98a489249184),(14,.b [(11,z540),(13,s0 0x598a188648584),(16,z133)]),(16,.b [(11,s0 0x952a626112124),(13,z397),(14,z178)])]),(13,.b [(11,.b [(12,z346),(14,z178),(16,z133)]),(12,s1 0x92a621849124),(14,s1 0x92a624849124),(16,.b [(11,s1 0x952a622112124),(12,z397),(14,z178)])]),(14,s0 0x626649926118),(16,s0 0x626619926118)]),(16,z78)])]
def t_9_11 : PNode := .b [(6,.b [(7,s2 0x12a111112524),(8,s0 0x18a666649184),(10,s0 0x18a666619184),(12,z410),(13,.b [(10,z260),(12,s2 0x12a112446524),(14,s2 0x12a118446524),(15,.b [(12,z156),(14,z359),(16,s2 0x226191126518),(17,z8)]),(16,.b [(12,z156),(14,z359),(15,s2 0x226191126518),(17,z8)]),(17,.b [(12,s0 0x298a198644584),(14,z359),(15,.b [(14,s0 0x418a662619184),(16,z192)]),(16,z204)])]),(14,.b [(10,z260),(12,.b [(13,z359),(15,z454),(16,.b [(13,s0 0x418a662619184),(15,z360),(17,z27)]),(17,z8)]),(13,.b [(12,z156),(15,z454),(16,.b [(15,z360),(17,z541)]),(17,s0 0x158a262648584)]),(15,s2 0x52a121112524),(16,.b [(12,z156),(13,z359),(15,z454),(17,z8)]),(17,.b [(12,s1 0x18a622619184),(13,z359),(15,z454),(16,z204)])]),(15,.b [(10,z260),(12,.b [(13,s2 0x1626112122518),(14,s1 0x2226212486518),(16,z75),(17,z8)]),(13,.b [(12,z156),(14,s2 0x226119126518),(16,z75),(17,z8)]),(14,z243),(16,z308),(17,.b [(12,s1 0x18a622619184),(13,.b [(14,z492),(16,s0 0x418a626619184)]),(14,z403),(16,z75)])]),(16,.b [(10,z260),(12,.b [(13,s2 0x1626112122518),(14,.b [(13,s1 0x858a224918584),(15,s0 0x418a626619184),(17,z123)]),(15,z75),(17,z212)]),(13,.b [(12,z156),(14,s2 0x226119126518),(15,z75),(17,z212)]),(14,.b [(12,z156),(13,s2 0x226119126518),(15,z75),(17,z212)]),(15,.b [(12,z156),(13,.b [(14,z189),(17,z123)]),(14,s2 0x1626121122518),(17,z455)]),(17,s2 0x52a211112524)]),(17,.b [(10,s0 0x58a266618584),(12,.b [(13,z103),(14,.b [(13,s0 0x858a264918584),(15,s0 0xa12a246446524),(16,s1 0x9626122122518)]),(15,.b [(13,s0 0x858a264918584),(14,s0 0xa12a246446524),(16,s0 0x9626126122518)]),(16,s1 0x2226122486518)]),(13,.b [(12,z103),(14,s0 0x158a262648584),(15,.b [(14,z541),(16,s1 0x9626122122518)]),(16,.b [(14,z541),(15,s0 0x6226126486518)])]),(14,.b [(12,z361),(13,s0 0x158a262648584),(15,z52),(16,.b [(13,z541),(15,z542)])]),(15,.b [(12,z361),(13,.b [(14,.b [(16,.k 31 6422564 47299464 84733665)]),(16,s0 0x458a226618584)]),(14,z52),(16,z455)]),(16,z108)])]),(7,.b [(6,z448),(8,z353),(10,z101),(12,z62),(13,.b [(10,z2),(12,z7),(14,s2 0x12a118446524),(15,.b [(12,.b [(14,s0 0x698a648611184),(16,s0 0x698a618611184),(17,s0 0xa12a198446524)]),(14,z134),(16,z73),(17,z8)]),(16,.b [(12,.b [(14,s2 0x298a118644584),(15,s0 0xa52a618446124),(17,s0 0xa12a198446524)]),(14,s2 0x192a448449124),(15,z74),(17,z8)])]),(14,.b [(10,z2),(12,z7),(13,s2 0x52a448446124),(15,.b [(12,s0 0x1a26646189118),(13,z257),(16,z73),(17,z60)]),(16,.b [(12,.b [(13,s2 0x698a448611184),(15,z49),(17,z27)]),(13,z257),(15,z74),(17,z8)])]),(15,.b [(10,z2),(12,z7),(13,.b [(12,z250),(14,z174),(16,s2 0x192a484449124),(17,z8)]),(14,z243),(16,z308)]),(16,.b [(10,z2),(12,z7),(13,.b [(12,z250),(14,z174),(15,z258),(17,z8)]),(14,.b [(12,.b [(13,z309),(15,s0 0x8406649926198),(17,z27)]),(13,z354),(15,z449),(17,z8)]),(15,s2 0x52a484446124)]),(17,.b [(10,z2),(12,z7),(13,.b [(12,z103),(14,z402),(15,.b [(14,s0 0xa12a246446524),(16,z18)]),(16,.b [(14,s0 0x6626462486118),(15,z18)])]),(14,.b [(12,z361),(13,z354),(15,z52),(16,.b [(13,s0 0x6626462486118),(15,z18)])]),(15,.b [(12,z361),(13,.b [(14,z31),(16,z49)]),(14,z52),(16,z102)]),(16,z108)])]),(8,s2 0x26111124518),(10,s2 0x26111184518),(12,.b [(6,s1 0x226222488518),(7,.b [(10,z2),(13,.b [(14,z174),(15,.b [(14,s0 0x658a648612184),(16,s0 0x658a618612184),(17,s0 0x498a264618584)]),(16,.b [(14,z309),(15,z144),(17,s0 0x498a264618584)]),(17,s0 0x198a264648584)]),(14,.b [(13,z354),(15,z449),(16,.b [(13,z309),(15,s0 0x8406649926198),(17,z27)]),(17,z8)]),(15,.b [(13,s2 0x192a112448524),(14,z134),(16,z73),(17,z8)]),(16,.b [(13,s2 0x192a112448524),(14,.b [(13,s2 0x498a118618584),(15,z49),(17,z27)]),(15,z74),(17,z8)])]),(8,s2 0x146444921188),(10,z101),(13,z160),(14,.b [(10,z2),(13,s1 0x6226622598),(15,s1 0xa26212488518),(16,.b [(10,.b [(13,s2 0x498a448649184),(15,z67),(17,z20)]),(13,.b [(15,z67),(17,z20)]),(15,.b [(13,s1 0x6266626598),(17,z20)]),(17,.b [(13,s1 0x406626626198),(15,z67)])])]),(15,.b [(10,z2),(13,.b [(10,.b [(14,z104),(16,s0 0x498a624649184),(17,z20)]),(14,s2 0x12a126446524),(16,s2 0x12a186446524),(17,.b [(14,z400),(16,s0 0x498a624649184)])]),(14,s1 0xa26212488518),(16,z230)]),(16,.b [(10,z2),(13,.b [(10,.b [(14,z104),(15,s0 0x858a618646184),(17,s0 0x858a498646184)]),(14,.b [(15,s0 0x858a618646184),(17,s0 0x858a498646184)]),(15,s2 0x52a492446124),(17,s2 0x52a612446124)]),(14,.b [(10,.b [(13,z306),(15,z153),(17,z20)]),(13,.b [(15,z153),(17,z20)]),(15,.b [(13,z306),(17,z20)]),(17,.b [(13,z306),(15,z153)])]),(15,z230)]),(17,z329)]),(13,.b [(6,.b [(10,z355),(12,s2 0x58a444912184),(14,s2 0x52a449112124),(15,.b [(12,z98),(14,s2 0xa26119124518),(16,.b [(14,z261),(17,z428)]),(17,z8)]),(16,.b [(12,z98),(14,s2 0xa26119124518),(15,.b [(14,z433),(17,s0 0x5626226488518)]),(17,z8)]),(17,.b [(12,z98),(14,s2 0xa26119124518),(15,.b [(14,z110),(16,s0 0x5226626489118)]),(16,.b [(14,z261),(15,s0 0x5226626489118)])])]),(7,.b [(10,z2),(12,z7),(14,s2 0x12a119112524),(15,.b [(12,z124),(14,z134),(16,z73),(17,z8)]),(16,.b [(12,z124),(14,z211),(15,z74),(17,z8)])]),(8,.b [(10,z120),(12,s0 0x98a664649184),(14,.b [(10,z29),(12,s1 0x226226486518),(15,.b [(16,z9),(17,s0 0x992a186448524)]),(16,.b [(15,z121),(17,z543)]),(17,.b [(15,z121),(16,s0 0x6946492621188)])]),(15,.b [(10,z57),(12,z209),(14,.b [(16,z9),(17,z31)]),(16,.b [(14,z121),(17,z543)]),(17,.b [(14,z121),(16,s0 0x4626626486118)])]),(16,.b [(10,z57),(12,z209),(14,.b [(15,z9),(17,z210)]),(15,.b [(14,z9),(17,z210)]),(17,.b [(14,z31),(15,s0 0x4626626486118)])])]),(10,z101),(12,z62),(14,z111),(15,.b [(10,z2),(12,z7),(14,.b [(10,s2 0x18a124646584),(12,s2 0x118a124912584),(16,z537),(17,.b [(12,z400),(16,s2 0x5226219122518)])]),(16,.b [(10,s2 0x18a184646584),(12,s2 0x118a184912584),(14,s2 0x112a189112524),(17,.b [(12,s0 0x858a624646184),(14,s2 0x5226249122518)])])]),(16,.b [(10,z2),(12,z7),(14,.b [(10,s2 0x226119186518),(12,.b [(15,z153),(17,z20)]),(15,z537),(17,z199)]),(15,.b [(10,s2 0x58a484646184),(12,s2 0x158a484912184),(14,z537),(17,.b [(12,s0 0x858a624646184),(14,z536)])])]),(17,.b [(10,z2),(12,z7),(14,.b [(10,s1 0xa26486189118),(12,s1 0xa26486489118),(15,.b [(12,z198),(16,s2 0x226199126518)]),(16,z199)]),(15,.b [(10,.b [(12,z198),(14,s0 0xa92a246444524),(16,z53)]),(12,.b [(14,z188),(16,s0 0x5946218988588)]),(14,.b [(12,z198),(16,z150)]),(16,.b [(12,z198),(14,z536)])]),(16,.b [(10,s2 0x18a244646584),(12,s2 0x118a244912584),(14,s2 0x112a249112524),(15,.b [(12,z198),(14,s2 0x226199126518)])])])]),(14,.b [(6,.b [(10,z355),(12,s2 0x58a444912184),(13,.b [(12,z262),(15,z51),(16,.b [(15,s0 0x8146649926188),(17,z428)]),(17,z8)]),(15,z173),(16,.b [(12,z262),(13,s0 0x2146661986188),(15,z51),(17,z8)]),(17,.b [(12,z262),(13,s0 0x2146661986188),(15,z51),(16,.b [(13,z261),(15,s0 0x8146649926188)])])]),(7,.b [(10,z2),(12,z7),(13,s2 0x12a119112524),(15,.b [(12,s1 0x98a212618584),(13,z211),(16,z73),(17,s0 0x198a246648584)]),(16,.b [(12,z124),(13,z211),(15,z74),(17,z8)])]),(8,.b [(10,z120),(12,s0 0x626666186118),(13,s0 0x946661989188),(15,z538),(16,.b [(10,z57),(12,.b [(13,s2 0x98a446649184),(15,s0 0x4626626486118),(17,z210)]),(13,s2 0x192a118448524),(15,z122),(17,.b [(13,z31),(15,z485)])])]),(10,z101),(12,z62),(13,z161),(15,z85),(16,.b [(10,z2),(12,z7),(13,.b [(10,s2 0x226119186518),(12,.b [(15,s0 0x858a612646184),(17,s0 0x858a492646184)]),(15,s2 0x52a498446124),(17,z199)]),(15,.b [(10,s2 0x58a484646184),(12,s2 0x158a484912184),(13,.b [(12,s1 0x198a212618584),(17,s0 0x858a486646184)]),(17,s2 0x52a624446124)])]),(17,.b [(10,z2),(12,z7),(13,.b [(10,s0 0x2946261924588),(12,s1 0x2806624621198),(15,.b [(12,z188),(16,s0 0x5946221988588)]),(16,z199)]),(15,.b [(10,s0 0x198a246618584),(12,s1 0x2806618621198),(13,.b [(12,z188),(16,s0 0x598a212648584)]),(16,z213)]),(16,.b [(10,s2 0x18a244646584),(12,s2 0x118a244912584),(13,.b [(12,s0 0x8226199186518),(15,z109)]),(15,z213)])])]),(15,.b [(6,.b [(10,z355),(12,s2 0x58a444912184),(13,.b [(12,z262),(14,z51),(16,z357),(17,z8)]),(14,z173),(16,z453),(17,.b [(12,z262),(13,.b [(14,s0 0x5226662489118),(16,z179)]),(14,z51),(16,z357)])]),(7,.b [(10,z2),(12,z7),(13,.b [(12,z250),(14,z174),(16,z154),(17,z8)]),(14,s2 0x52a461112124),(16,z177)]),(8,.b [(10,z120),(12,s0 0x626666186118),(13,.b [(10,z57),(12,.b [(14,z456),(16,s0 0x6946624621188),(17,z543)]),(14,z122),(16,.b [(14,z9),(17,z18)]),(17,.b [(14,z456),(16,z18)])]),(14,z538),(16,.b [(10,z11),(12,s1 0x226262486518),(13,.b [(14,z9),(17,z210)]),(14,z122),(17,.b [(13,.b []),(14,.b [])])])]),(10,z101),(12,z62),(13,.b [(10,z2),(12,z7),(14,.b [(10,s2 0x18a118646584),(12,z443),(16,s2 0x12a198446524),(17,.b [(12,s0 0x858a648646184),(16,s0 0x498a612649184)])]),(16,.b [(10,z544),(12,s2 0x12a192446524),(14,s2 0x12a198446524),(17,.b [(12,s0 0x858a618646184),(14,s0 0x858a612646184)])])]),(14,z112),(16,z58),(17,.b [(10,z2),(12,z7),(13,.b [(10,.b [(12,s0 0xa92a264444524),(14,z109),(16,z18)]),(12,.b [(14,z109),(16,s0 0x5946224988588)]),(14,.b [(12,z188),(16,s0 0x5946221988588)]),(16,.b [(12,s0 0x5946224988588),(14,z109)])]),(14,.b [(10,s0 0x198a246618584),(12,s1 0xa26492489118),(13,.b [(12,z188),(16,s0 0x598a212648584)]),(16,z213)]),(16,.b [(10,s1 0xa26462189118),(12,s1 0xa26462489118),(13,.b [(12,s0 0x8226199186518),(14,z109)]),(14,z213)])])]),(16,.b [(6,.b [(10,z355),(12,s2 0x58a444912184),(13,.b [(12,z262),(14,.b [(15,z110),(17,z457)]),(15,z358),(17,z26)]),(14,.b [(12,z262),(13,.b [(15,z179),(17,z303)]),(15,z358),(17,z26)]),(15,.b [(12,z262),(13,.b [(14,z9),(17,z457)]),(14,.b [(13,z9),(17,z457)]),(17,z26)]),(17,z155)]),(7,.b [(10,z2),(12,z7),(13,.b [(12,z250),(14,z174),(15,z154),(17,z8)]),(14,.b [(12,z124),(13,z354),(15,z449),(17,z8)]),(15,z177)]),(8,.b [(10,z120),(12,s0 0x626666186118),(13,.b [(10,z57),(12,.b [(14,z456),(15,z144),(17,z228)]),(14,.b [(15,z9),(17,s0 0xa946491921188)]),(15,z307),(17,z48)]),(14,.b [(10,z57),(12,.b [(13,z456),(15,z121),(17,z543)]),(13,.b [(15,z121),(17,s0 0x992a192448524)]),(15,z307),(17,z48)]),(15,z435)]),(10,z101),(12,z62),(13,.b [(10,z2),(12,z7),(14,.b [(10,s2 0x18a118646584),(12,z443),(15,s2 0x12a198446524),(17,s2 0x52a648446124)]),(15,.b [(10,z544),(12,s2 0x12a192446524),(14,s2 0x12a198446524),(17,.b [(12,s0 0xa98a118644584),(14,s0 0xa98a112644584)])])]),(14,.b [(10,z2),(12,z7),(13,.b [(10,s2 0x58a448646184),(12,s2 0x158a448912184),(15,s2 0x112a189112524),(17,s2 0x112a249112524)]),(15,.b [(10,z544),(12,.b [(13,s0 0x8546621986188),(17,s0 0x8546489986188)]),(13,.b [(12,s0 0x4a26646189118),(17,s0 0x8546489986188)]),(17,s2 0x112a261112524)])]),(15,z86),(17,z99)]),(17,.b [(6,.b [(10,s1 0x226622189118),(12,s1 0x226622489118),(13,.b [(12,z262),(14,.b [(15,z110),(16,s0 0x658a492612184)]),(15,.b [(14,z110),(16,s0 0x5226626489118)]),(16,z26)]),(14,.b [(12,z262),(13,.b [(15,s1 0x9a26612121118),(16,z303)]),(15,.b [(13,s1 0x1226626189118),(16,z434)]),(16,z26)]),(15,.b [(12,z262),(13,.b [(14,s0 0x5226662489118),(16,s1 0x1226662189118)]),(14,.b [(13,s0 0x5226662489118),(16,s0 0x658a486612184)]),(16,z26)]),(16,z155)]),(7,.b [(10,s0 0x98a199918584),(12,z7),(13,.b [(12,z142),(14,z402),(15,.b [(14,s0 0x898a191918584),(16,z302)]),(16,s2 0x1a26611121118)]),(14,.b [(12,s1 0x258a488612184),(13,s0 0x198a192648584),(15,s0 0x198a186648584),(16,s2 0x1a26611121118)]),(15,.b [(12,s1 0x258a488612184),(13,.b [(14,z301),(16,s0 0x898a119918584)]),(14,z60),(16,z102)]),(16,s2 0x52a611112124)]),(8,.b [(10,z120),(12,s0 0x626666186118),(13,.b [(10,z35),(12,z142),(14,z402),(15,.b [(14,z456),(16,z18)]),(16,z48)]),(14,.b [(10,z35),(12,s1 0x626622486118),(13,s0 0x198a192648584),(15,s0 0x198a186648584),(16,z48)]),(15,.b [(10,z35),(12,s1 0x626622486118),(13,.b [(14,z121),(16,s0 0x4626626486118)]),(14,z60),(16,z102)]),(16,s0 0x98a466649184)]),(10,s0 0x146266626588),(12,z329),(13,.b [(10,z2),(12,z7),(14,.b [(10,s0 0x198a192618584),(12,z443),(15,.b [(12,s0 0x818a198646584),(16,s0 0x858a462646184)]),(16,s2 0x52a648446124)]),(15,.b [(10,.b [(12,s0 0x818a198646584),(14,z347),(16,z53)]),(12,.b [(14,z347),(16,s0 0xa98a118644584)]),(14,.b [(12,s0 0x818a198646584),(16,s0 0xa98a112644584)]),(16,.b [(12,s0 0x818a198646584),(14,z347)])]),(16,.b [(10,s2 0x626611186118),(12,s2 0x52a612446124),(14,s2 0x52a618446124),(15,.b [(12,s0 0x818a198646584),(14,z347)])])]),(14,.b [(10,z2),(12,z7),(13,.b [(10,s0 0x2946261924588),(12,s1 0x2806624621198),(15,.b [(12,z346),(16,s0 0x858a462646184)]),(16,s2 0x52a648446124)]),(15,.b [(10,s0 0x2946249924588),(12,s1 0xa26612489118),(13,.b [(12,s0 0x5946248988588),(16,z150)]),(16,z362)]),(16,.b [(10,s2 0x626611186118),(12,.b [(13,s0 0x498a462649184),(15,s0 0x8146249986588)]),(13,.b [(12,s1 0x918a188612584),(15,s0 0x598a122648584)]),(15,z362)])]),(15,.b [(10,z2),(12,z7),(13,.b [(10,.b [(12,z346),(14,z178),(16,z133)]),(12,.b [(14,z178),(16,z133)]),(14,.b [(12,z400),(16,z133)]),(16,.b [(12,z397),(14,z178)])]),(14,.b [(10,s0 0x198a186618584),(12,s1 0xa26612489118),(13,.b [(12,z400),(16,z133)]),(16,z362)]),(16,.b [(10,s0 0x198a126618584),(12,s2 0x118a184912584),(13,.b [(12,z397),(14,z178)]),(14,s2 0x52a624446124)])]),(16,z78)])]
def t_9_12 : PNode := .b [(6,.b [(7,s2 0x12a111112524),(8,s0 0x18a666649184),(10,s0 0x18a666619184),(11,z410),(13,s1 0x226221222518),(14,.b [(10,z260),(11,.b [(13,z359),(15,z454),(16,.b [(13,s0 0x418a662619184),(15,z360),(17,z27)]),(17,z8)]),(13,.b [(11,z156),(15,z454),(16,.b [(15,z360),(17,z541)]),(17,s0 0x158a262648584)]),(15,s2 0x52a121112524),(16,.b [(11,z156),(13,z359),(15,z454),(17,z8)]),(17,.b [(11,s1 0x18a622619184),(13,z359),(15,z454),(16,z204)])]),(15,.b [(10,z260),(11,.b [(13,z176),(14,s1 0x226218626518),(16,z75),(17,z8)]),(13,.b [(11,z156),(14,s1 0x226219226518),(16,z75),(17,z8)]),(14,z243),(16,z308),(17,.b [(11,s1 0x18a622619184),(13,z176),(14,z403),(16,z75)])]),(16,.b [(10,z260),(11,.b [(13,z176),(14,.b [(13,s1 0x958a221848584),(15,s0 0x418a626619184),(17,z123)]),(15,z75),(17,z212)]),(13,.b [(11,z156),(14,s2 0x226119126518),(15,z75),(17,z212)]),(14,.b [(11,z156),(13,z176),(15,z75),(17,z212)]),(15,.b [(11,z156),(13,z176),(14,s2 0x1626121122518),(17,z455)]),(17,s2 0x52a211112524)]),(17,.b [(10,s0 0x58a266618584),(11,.b [(13,z251),(14,.b [(13,s0 0x958a261848584),(15,s0 0x958a249848584),(16,s2 0x212a244646524)]),(15,.b [(13,z363),(14,z146),(16,s0 0x652a219212524)]),(16,s1 0x226188626518)]),(13,.b [(11,z361),(14,s0 0x158a262648584),(15,.b [(14,z541),(16,s0 0x652a218612524)]),(16,s1 0x226189226518)]),(14,.b [(11,z361),(13,s0 0x158a262648584),(15,z52),(16,.b [(13,z541),(15,z542)])]),(15,.b [(11,z361),(13,z251),(14,z52),(16,z455)]),(16,z108)])]),(7,.b [(6,z448),(8,z353),(10,.b [(11,z7),(13,z545),(14,.b [(11,s2 0x92a444619124),(13,z29),(15,z285),(16,.b [(15,s0 0x8626649126118),(17,s0 0x8226199126518)]),(17,z35)]),(15,.b [(11,s2 0x92a444619124),(13,z437),(14,z285),(16,z11),(17,z35)]),(16,.b [(11,s2 0x92a444619124),(13,z437),(14,.b [(15,s0 0x8626619126118),(17,s0 0x8226199126518)]),(15,z11),(17,z333)])]),(11,z63),(13,z47),(14,.b [(10,z2),(11,z7),(13,z10),(15,.b [(11,s0 0x192a649249124),(13,s0 0x192a648649124),(16,z73),(17,z60)]),(16,.b [(11,.b [(13,s2 0x492a448619124),(15,z49),(17,z27)]),(13,z257),(15,z74),(17,z8)])]),(15,.b [(10,z2),(11,z7),(13,z10),(14,z243),(16,z308)]),(16,.b [(10,z2),(11,z7),(13,z10),(14,.b [(11,.b [(13,z309),(15,s0 0x8406649926198),(17,z27)]),(13,z354),(15,z449),(17,z8)]),(15,s2 0x52a484446124)]),(17,.b [(10,z2),(11,z7),(13,z10),(14,.b [(11,z361),(13,z251),(15,z52),(16,.b [(13,z363),(15,z18)])]),(15,.b [(11,z361),(13,z251),(14,z52),(16,z102)]),(16,z108)])]),(8,s2 0x26111124518),(10,s2 0x26111184518),(11,.b [(6,z410),(7,.b [(10,z2),(13,z10),(14,.b [(13,z354),(15,z449),(16,.b [(13,z309),(15,s0 0x8406649926198),(17,z27)]),(17,z8)]),(15,.b [(13,z458),(14,z134),(16,z73),(17,z8)]),(16,.b [(13,z458),(14,.b [(13,s2 0x492a118618524),(15,z49),(17,z27)]),(15,z74),(17,z8)])]),(8,s2 0x6111924598),(10,z158),(13,z47),(14,.b [(10,z2),(13,z10),(15,.b [(10,.b [(13,s0 0x492a648649124),(16,z53),(17,z234)]),(13,.b [(16,z150),(17,s0 0x592a248648524)]),(16,.b [(13,s0 0x492a648649124),(17,z20)]),(17,.b [(13,s0 0x492a648649124),(16,z150)])]),(16,.b [(10,.b [(13,s2 0x492a448649124),(15,z67),(17,z20)]),(13,.b [(15,z67),(17,z20)]),(15,.b [(13,s1 0x8146261886588),(17,z20)]),(17,.b [(13,s1 0x8546621886188),(15,z67)])])]),(15,.b [(10,z2),(13,z10),(14,s1 0x226218622518),(16,s1 0x226248622518)]),(16,.b [(10,z2),(13,z10),(14,.b [(10,.b [(13,z306),(15,z153),(17,z20)]),(13,.b [(15,z153),(17,z20)]),(15,.b [(13,z306),(17,z20)]),(17,.b [(13,z306),(15,z153)])]),(15,z230)]),(17,s1 0x226488622118)]),(13,.b [(6,.b [(10,.b [(11,.b [(17,.b [])]),(14,z29),(15,.b [(14,s0 0x612a649246124),(16,s0 0x612a619246124),(17,s0 0x8a26199124518)]),(16,.b [(14,s1 0x1406226622598),(15,s0 0x9226619189118),(17,s0 0x9226499189118)]),(17,z8)]),(11,.b [(14,s1 0x6226626598),(15,.b [(14,s0 0x652a649212124),(16,s0 0x652a619212124),(17,s0 0x8a26199124518)]),(16,.b [(14,z261),(15,s0 0x9a26619121118),(17,s0 0x8a26199124518)]),(17,s0 0x2a26199184518)]),(14,s2 0x52a449112124),(15,.b [(11,.b [(14,z261),(16,s0 0x5a26619221118),(17,z27)]),(14,s1 0xa26219224518),(16,s1 0xa26249224518),(17,z8)]),(16,.b [(11,.b [(14,z261),(15,s0 0xa52a619112124),(17,s0 0xa52a499112124)]),(14,s2 0xa26119124518),(15,z546),(17,z8)]),(17,s1 0xa26489221118)]),(7,.b [(10,z2),(11,z7),(14,s2 0x12a119112524),(15,.b [(11,z124),(14,z134),(16,z73),(17,z8)]),(16,.b [(11,z124),(14,z211),(15,z74),(17,z8)])]),(8,.b [(10,z2),(11,z7),(14,.b [(10,z29),(11,s1 0x6226626598),(15,.b [(16,z9),(17,z27)]),(16,.b [(15,z9),(17,z27)]),(17,.b [(15,s0 0x8406649926198),(16,s0 0x6946492621188)])]),(15,.b [(10,z437),(11,z459),(14,.b [(16,z9),(17,z31)]),(16,.b [(14,z9),(17,z27)]),(17,.b [(14,z31),(16,z49)])]),(16,.b [(10,z437),(11,z459),(14,.b [(15,z9),(17,z31)]),(15,.b [(14,z9),(17,z27)]),(17,.b [(14,z31),(15,z49)])])]),(10,s2 0x146112484588),(11,z63),(14,z111),(15,.b [(10,z2),(11,z7),(14,s1 0x226219222518),(16,s1 0x226249222518)]),(16,.b [(10,z2),(11,z7),(14,.b [(10,s2 0x226119186518),(11,.b [(15,z153),(17,z20)]),(15,z537),(17,z199)]),(15,z411)]),(17,s1 0x226489222118)]),(14,.b [(6,.b [(10,.b [(11,.b [(16,.b []),(17,.b [])]),(13,z34),(15,z51),(16,.b [(15,s0 0x9226619189118),(17,s0 0x9226499189118)]),(17,z8)]),(11,.b [(13,z34),(15,z51),(16,.b [(13,z261),(15,s0 0x8146649926188),(17,s0 0x8a26199124518)]),(17,s0 0x2a26199184518)]),(13,z136),(15,z173),(16,.b [(11,.b [(13,z460),(15,z252),(17,s0 0xa52a499112124)]),(13,z34),(15,z51),(17,z8)]),(17,.b [(11,s0 0x2a26199184518),(13,z34),(15,z51),(16,.b [(13,z261),(15,s0 0x8146649926188)])])]),(7,.b [(10,z2),(11,z7),(13,z10),(15,.b [(11,s1 0x98a212618584),(13,s1 0x92a219218524),(16,z73),(17,s0 0x198a246648584)]),(16,.b [(11,z124),(13,z458),(15,z74),(17,z8)])]),(8,.b [(10,z2),(11,z7),(13,z461),(15,z538),(16,.b [(10,.b [(15,s0 0x8626619186118),(17,s0 0x8226199186518)]),(11,z459),(13,z68),(15,z122),(17,.b [(13,z31),(15,z485)])])]),(10,.b [(11,z7),(13,z545),(15,s0 0x98a646619184),(16,.b [(11,.b [(13,s2 0x98a446619184),(15,s0 0x952a619212124),(17,s0 0x912a199212524)]),(13,.b [(11,s2 0x98a446619184),(15,s0 0x958a612612184),(17,s0 0x918a192612584)]),(15,.b [(11,s1 0x146262626588),(13,s0 0x952a624612124),(17,s0 0x918a186612584)]),(17,.b [(11,s1 0x546622626188),(13,s0 0x912a264612524),(15,s0 0x918a246612584)])])]),(11,z63),(13,z47),(15,z85),(16,.b [(10,z2),(11,z7),(13,z10),(15,.b [(10,.b [(11,s0 0x492a619249124),(13,s0 0x498a612649184),(17,s0 0x858a486646184)]),(11,.b [(13,s0 0x498a612649184),(17,s0 0x858a486646184)]),(13,s2 0x58a486446184),(17,s2 0x52a624446124)])]),(17,.b [(10,z2),(11,z7),(13,z10),(15,.b [(10,s0 0x198a246618584),(11,.b [(13,z88),(16,s0 0x592a219248524)]),(13,s1 0x806619889198),(16,z213)]),(16,.b [(10,.b [(11,s0 0x8226199186518),(13,z88),(15,z109)]),(11,.b [(13,z88),(15,z109)]),(13,s2 0x18a246446584),(15,z213)])])]),(15,.b [(6,.b [(10,.b [(11,.b [(16,.b [(17,.c 2 5 7 10)]),(17,.b [])]),(13,z34),(14,z51),(16,z11),(17,z8)]),(11,.b [(13,z34),(14,z51),(16,s1 0x6262626598),(17,s0 0x2a26199184518)]),(13,z136),(14,z173),(16,z453),(17,.b [(11,s0 0x2a26199184518),(13,z34),(14,z51),(16,z357)])]),(7,.b [(10,z2),(11,z7),(13,z10),(14,s2 0x52a461112124),(16,z177)]),(8,.b [(10,z2),(11,z7),(13,z461),(14,z538),(16,.b [(10,z11),(11,s1 0x6262626598),(13,z68),(14,z122),(17,.b [(13,.b [(14,.c 5 5 10 13)]),(14,.b [])])])]),(10,.b [(11,z7),(13,z545),(14,s0 0x98a646619184),(16,z547)]),(11,z63),(13,z47),(14,z112),(16,z58),(17,.b [(10,z2),(11,z7),(13,z10),(14,.b [(10,s0 0x198a246618584),(11,.b [(13,z88),(16,s1 0x226198626518)]),(13,s1 0x2a26491221118),(16,z213)]),(16,.b [(10,z544),(11,.b [(13,z88),(14,z109)]),(13,s1 0x2a26461221118),(14,z213)])])]),(16,.b [(6,.b [(10,.b [(11,.b [(17,.b [])]),(13,z34),(14,.b [(15,s0 0x9226649189118),(17,s0 0x8a26199124518)]),(15,z358),(17,z26)]),(11,.b [(13,z34),(14,.b [(13,s0 0x9a26661121118),(15,z179),(17,z457)]),(15,z358),(17,z26)]),(13,z136),(14,.b [(11,.b [(13,z460),(15,z247),(17,z66)]),(13,z34),(15,z358),(17,z26)]),(15,.b [(11,s1 0xa26248624518),(13,z34),(14,.b [(13,z9),(17,z457)]),(17,z26)]),(17,z155)]),(7,.b [(10,z2),(11,z7),(13,z10),(14,.b [(11,z124),(13,z354),(15,z449),(17,z8)]),(15,z177)]),(8,.b [(10,z2),(11,z7),(13,z461),(14,.b [(10,.b [(15,s0 0x8626649186118),(17,s0 0x8226199186518)]),(11,z459),(13,z68),(15,z307),(17,z48)]),(15,z435)]),(10,.b [(11,z7),(13,z545),(14,.b [(11,.b [(13,s0 0x952a661212124),(15,s0 0x952a649212124),(17,s0 0x912a199212524)]),(13,.b [(11,s1 0x146226626588),(15,s0 0x952a648612124),(17,s0 0x958a462612184)]),(15,.b [(11,s1 0x2946212624588),(13,z148),(17,s0 0x918a126612584)]),(17,.b [(11,s1 0x546622626188),(13,s0 0x912a264612524),(15,s0 0xa98a446611184)])]),(15,z547)]),(11,z63),(13,z47),(14,.b [(10,z2),(11,z7),(13,z10),(15,.b [(10,z544),(11,.b [(13,s0 0x492a648649124),(17,s0 0x592a249248524)]),(13,.b [(11,s0 0x492a649249124),(17,s0 0x592a248648524)]),(17,s2 0x112a261112524)])]),(15,z86),(17,z99)]),(17,.b [(6,.b [(10,.b [(11,.b [(16,.b [])]),(13,z34),(14,.b [(15,s0 0x9226649189118),(16,s2 0x212a644646124)]),(15,.b [(14,s0 0x612a649246124),(16,s0 0x612a619246124)]),(16,z26)]),(11,.b [(13,z34),(14,.b [(13,s0 0x9a26661121118),(15,s0 0x9a26649121118),(16,s2 0x212a644646124)]),(15,.b [(13,s1 0x9a26621121118),(14,s0 0x652a649212124),(16,s0 0x652a619212124)]),(16,z26)]),(13,s1 0xa26621221118),(14,.b [(11,.b [(13,z460),(15,z247),(16,z66)]),(13,z34),(15,.b [(13,s0 0x652a648612124),(16,z434)]),(16,z26)]),(15,.b [(11,.b [(13,z460),(14,s0 0x5a26649221118),(16,z66)]),(13,z34),(14,.b [(13,s0 0x5a26648621118),(16,s0 0x658a486612184)]),(16,z26)]),(16,z155)]),(7,.b [(10,s0 0x98a199918584),(11,z7),(13,z10),(14,.b [(11,s1 0x406622626198),(13,s0 0x198a192648584),(15,s0 0x198a186648584),(16,s2 0x1a26611121118)]),(15,.b [(11,s1 0x406622626198),(13,s1 0x252a621212124),(14,z60),(16,z102)]),(16,s2 0x52a611112124)]),(8,.b [(10,z2),(11,z7),(13,z461),(14,.b [(10,z35),(11,s1 0x406622626198),(13,s0 0x198a192648584),(15,s0 0x198a186648584),(16,z48)]),(15,.b [(10,z35),(11,s1 0x406622626198),(13,z68),(14,z60),(16,z102)]),(16,s0 0x98a466649184)]),(10,s0 0x146266626588),(11,z329),(13,z334),(14,.b [(10,z2),(11,z7),(13,z10),(15,.b [(10,s0 0x2946249924588),(11,.b [(13,s0 0x492a648649124),(16,z150)]),(13,s1 0x2a26611221118),(16,z362)]),(16,.b [(10,s2 0x626611186118),(11,.b [(13,s0 0x498a462649184),(15,s0 0x8146249986588)]),(13,.b [(11,s1 0x198a122618584),(15,s0 0x598a122648584)]),(15,z362)])]),(15,.b [(10,z2),(11,z7),(13,z10),(14,.b [(10,s0 0x198a186618584),(11,.b [(13,z306),(16,z133)]),(13,s1 0x2a26611221118),(16,z362)]),(16,.b [(10,s0 0x198a126618584),(11,.b [(13,s0 0x852a624646124),(14,z178)]),(13,z310),(14,s2 0x52a624446124)])]),(16,z78)])]
def t_9_13 : PNode := .b [(6,.b [(7,s2 0x12a111112524),(8,s0 0x18a666649184),(10,s0 0x18a666619184),(11,.b [(10,s2 0x12a111246524),(12,s2 0x12a111846524),(14,.b [(12,z263),(15,s2 0x1626121122518),(16,.b [(15,s0 0x918a619849184),(17,s0 0x918a499849184)]),(17,z8)]),(15,.b [(12,z263),(14,z214),(16,s2 0x226191126518),(17,z8)]),(16,.b [(12,z263),(14,z214),(15,s2 0x226191126518),(17,z8)]),(17,.b [(12,z263),(14,s1 0x18a626219184),(15,.b [(14,s0 0x6146649886188),(16,s0 0xa98a119844584)]),(16,z204)])]),(12,s1 0x226221222518),(14,z418),(15,.b [(10,z260),(11,.b [(12,z176),(14,z214),(16,z75),(17,z8)]),(12,.b [(11,s2 0x226111926518),(14,z214),(16,z75),(17,z8)]),(14,z243),(16,z308),(17,.b [(11,.b [(14,s0 0xa98a186444584),(16,s0 0x418a626619184)]),(12,s1 0x298a489211184),(14,z403),(16,z75)])]),(16,.b [(10,z260),(11,.b [(12,z176),(14,z214),(15,z75),(17,z212)]),(12,.b [(11,s2 0x226111926518),(14,z214),(15,z75),(17,z212)]),(14,.b [(11,.b [(15,s0 0x418a626619184),(17,z123)]),(12,z176),(15,z75),(17,z212)]),(15,.b [(11,.b [(14,s1 0x158a226248584),(17,z123)]),(12,z176),(14,z214),(17,z455)]),(17,s2 0x52a211112524)]),(17,.b [(10,s0 0x58a266618584),(11,.b [(12,s0 0x158a266248584),(14,z548),(15,.b [(14,z146),(16,s2 0x212a244646524)]),(16,.b [(14,s0 0x8226191926518),(15,s0 0x958a219848584)])]),(12,.b [(11,s0 0x158a266248584),(14,z548),(15,.b [(14,s0 0xa52a244912524),(16,s0 0x9626124922518)]),(16,s1 0x2226121886518)]),(14,.b [(11,.b [(15,z542),(16,s1 0x8226124926518)]),(12,z251),(15,z52),(16,s1 0x2226124886518)]),(15,.b [(11,.b [(14,z146),(16,s0 0x458a226618584)]),(12,z251),(14,z52),(16,z455)]),(16,z108)])]),(7,.b [(6,z448),(8,z353),(10,.b [(11,.b [(12,z129),(14,s1 0x226224926518),(15,.b [(16,z14),(17,s0 0x4226264926518)]),(16,.b [(15,z14),(17,z335)]),(17,z35)]),(12,z545),(14,z450),(15,.b [(11,s2 0x92a444619124),(12,s2 0x1806446189198),(14,z285),(16,z11),(17,z35)]),(16,.b [(11,s2 0x92a444619124),(12,s2 0x1806446189198),(14,s2 0x1806449189198),(15,z11),(17,z333)])]),(11,.b [(10,z2),(12,s2 0x12a111846524),(14,z6),(15,.b [(12,s2 0x192a444849124),(14,z134),(16,z73),(17,z8)]),(16,.b [(12,s2 0x192a444849124),(14,.b [(15,s0 0xa52a611846124),(17,s0 0xa12a191846524)]),(15,z74),(17,z8)])]),(12,z71),(14,z72),(15,.b [(10,z2),(11,.b [(12,z135),(14,.b [(16,s0 0x6626611886118),(17,s0 0xa98a186444584)]),(16,s2 0x192a484449124),(17,z8)]),(12,.b [(11,z305),(14,s0 0x2626644986118),(16,s0 0x192a624649124),(17,z8)]),(14,z6),(16,z308)]),(16,.b [(10,z2),(11,.b [(12,z135),(14,.b [(15,s0 0xa52a611846124),(17,s0 0xa52a491846124)]),(15,z258),(17,z8)]),(12,.b [(11,z305),(14,.b [(15,s0 0x492a624619124),(17,s0 0x8626464926118)]),(15,s0 0x192a624649124),(17,s0 0x2626464986118)]),(14,z6),(15,s2 0x52a484446124)]),(17,.b [(10,z2),(11,.b [(12,z251),(14,z548),(15,.b [(14,z146),(16,z18)]),(16,.b [(14,s0 0x8226191926518),(15,z18)])]),(12,.b [(11,z305),(14,z548),(15,.b [(14,s0 0x8226191926518),(16,z18)]),(16,s0 0x2626464986118)]),(14,z6),(15,.b [(11,.b [(14,z146),(16,z495)]),(12,z251),(14,z52),(16,z102)]),(16,z108)])]),(8,s2 0x26111124518),(10,s2 0x26111184518),(11,.b [(6,.b [(10,s2 0x12a444646124),(12,z136),(14,s2 0x58a449112184),(15,.b [(12,z34),(14,z364),(16,.b [(14,s0 0x9a26611921118),(17,z66)]),(17,z8)]),(16,.b [(12,z34),(14,z364),(15,.b [(14,z252),(17,z27)]),(17,z8)]),(17,.b [(12,z34),(14,z364),(15,.b [(14,z252),(16,s0 0x6146619886188)]),(16,.b [(14,s0 0x8a26191924518),(15,z192)])])]),(7,.b [(10,z2),(12,z549),(14,z6),(15,.b [(12,z259),(14,z134),(16,z73),(17,z8)]),(16,.b [(12,z259),(14,z365),(15,z74),(17,z8)])]),(8,.b [(10,s0 0x98a666449184),(12,z461),(14,s0 0x626661986118),(15,.b [(10,s2 0x92a444649124),(12,z68),(14,.b [(16,s0 0x4946619889188),(17,z234)]),(16,.b [(14,s0 0x898a646449184),(17,z495)]),(17,.b [(14,s0 0x898a646449184),(16,s0 0x4946619889188)])]),(16,.b [(10,s2 0x92a444649124),(12,z68),(14,.b [(15,z49),(17,z264)]),(15,.b [(14,s1 0x226264986518),(17,z264)]),(17,.b [(14,s1 0x626624986118),(15,z49)])])]),(10,z158),(12,z71),(14,z72),(15,.b [(10,z2),(12,.b [(10,z550),(14,s2 0x18a126446584),(16,z310),(17,z265)]),(14,z6),(16,.b [(10,s2 0x12a184646524),(12,z310),(14,s2 0x118a189112584),(17,.b [(12,s0 0x852a624646124),(14,s0 0x8626611986118)])])]),(16,.b [(10,z2),(12,.b [(10,z550),(14,.b [(15,s0 0x492a624649124),(17,s0 0x8626464986118)]),(15,s2 0x158a486112184),(17,z265)]),(14,z6),(15,.b [(10,s2 0x52a484646124),(12,s2 0x58a486446184),(14,s2 0x158a489112184),(17,.b [(12,s0 0x852a624646124),(14,s0 0xaa26111984518)])])]),(17,.b [(10,z2),(12,.b [(10,s0 0x192a264618524),(14,s1 0x2a26484621118),(15,.b [(14,s0 0xa92a244644524),(16,s0 0x592a224648524)]),(16,s2 0x18a246446584)]),(14,z6),(15,.b [(10,.b [(12,z88),(14,z146),(16,z495)]),(12,.b [(14,s0 0xa92a244644524),(16,z150)]),(14,.b [(12,z88),(16,s0 0xaa26111984518)]),(16,.b [(12,z88),(14,s0 0x8226191986518)])]),(16,.b [(10,z439),(12,s2 0x18a246446584),(14,s2 0x118a249112584),(15,.b [(12,z88),(14,s0 0x8226191986518)])])])]),(12,.b [(6,s1 0x226221888518),(7,.b [(10,z2),(11,s2 0x12a111912524),(14,z6),(15,.b [(11,z259),(14,z134),(16,z73),(17,z8)]),(16,.b [(11,z259),(14,z365),(15,z74),(17,z8)])]),(8,s2 0x146446121188),(10,.b [(11,s0 0x546666226188),(14,z450),(15,.b [(11,.b [(14,z536),(16,z14),(17,s0 0x918a199212584)]),(14,.b [(11,s0 0x6946646221188),(16,z187),(17,z143)]),(16,.b [(11,z14),(14,z187),(17,z20)]),(17,.b [(11,z421),(14,z143),(16,z150)])]),(16,.b [(11,.b [(14,s2 0x198a119218584),(15,s0 0x958a619212184),(17,s0 0x918a199212584)]),(14,.b [(11,s2 0x6946446221188),(15,z187),(17,z143)]),(15,.b [(11,z14),(14,z187),(17,z20)]),(17,.b [(11,z421),(14,z143),(15,z67)])])]),(11,z159),(14,z72),(15,.b [(10,z2),(11,.b [(10,z550),(14,s2 0x112a121912524),(16,.b [(14,s1 0x6266626598),(17,s0 0x5946226188588)]),(17,.b [(14,s0 0xa946186184588),(16,s0 0x4946626189188)])]),(14,z6),(16,.b [(10,s2 0x146186186588),(11,.b [(14,s0 0x8626611986118),(17,s0 0xa946126184588)]),(14,s2 0x118a189112584),(17,.b [(11,s0 0x8546626186188),(14,s0 0x8626611986118)])])]),(16,.b [(10,z2),(11,.b [(10,z550),(14,.b [(15,z441),(17,s0 0x858a499246184)]),(15,s2 0x52a491846124),(17,z304)]),(14,z6),(15,z411)]),(17,.b [(10,z2),(11,.b [(10,s0 0x2946266124588),(14,s1 0x806626489198),(15,.b [(14,s0 0xa946246184588),(16,s0 0x5946226188588)]),(16,z304)]),(14,z6),(15,.b [(10,.b [(11,s0 0x8146266186588),(14,s0 0x8226191986518),(16,z53)]),(11,.b [(14,s0 0x598a249248584),(16,s0 0x598a219248584)]),(14,s1 0x806619889198),(16,s1 0x806649889198)]),(16,s1 0xa26121888518)])]),(14,.b [(6,s1 0x226224888518),(7,.b [(10,z2),(11,.b [(12,z135),(15,s2 0x192a124448524),(16,.b [(15,s0 0x5806626489198),(17,z27)]),(17,z8)]),(12,z549),(15,.b [(11,.b [(16,z49),(17,s0 0x498a246618584)]),(12,.b [(16,s0 0x652a624612124),(17,s0 0x498a246618584)]),(16,z73),(17,s0 0x198a246648584)]),(16,.b [(11,.b [(15,z49),(17,z27)]),(12,.b [(15,s0 0x652a624612124),(17,s0 0x612a264612524)]),(15,z74),(17,z8)])]),(8,s2 0x146449121188),(10,s2 0x6119184598),(11,.b [(10,z2),(12,s1 0xa26224488518),(15,.b [(10,.b [(12,s0 0x498a646249184),(16,z53),(17,z234)]),(12,.b [(16,z150),(17,s0 0x598a246248584)]),(16,.b [(12,s0 0x498a646249184),(17,z20)]),(17,.b [(12,s0 0x498a646249184),(16,z150)])]),(16,.b [(10,.b [(12,s2 0x498a446249184),(15,z67),(17,z20)]),(12,.b [(15,z67),(17,z20)]),(15,.b [(12,s1 0x8226264486518),(17,z20)]),(17,.b [(12,s1 0x8626624486118),(15,z67)])])]),(12,z71),(15,z85),(16,.b [(10,z2),(11,.b [(10,.b [(12,s0 0x5406666222198),(15,s1 0x2806266124598),(17,z20)]),(12,.b [(15,s1 0x6266626598),(17,z20)]),(15,.b [(12,s0 0x4806666189198),(17,z20)]),(17,.b [(12,s0 0x4806666189198),(15,s1 0x406666226198)])]),(12,.b [(10,.b [(11,s0 0x8406666186198),(15,s0 0x492a624649124),(17,s0 0x8626464986118)]),(11,.b [(15,s0 0x492a624649124),(17,s0 0x8626464986118)]),(15,s2 0x158a486112184),(17,z265)]),(15,s1 0x6266222598)]),(17,z235)]),(15,.b [(6,.b [(10,.b [(11,.b [(16,s0 0x6146626186188),(17,s0 0x5626264888518)]),(12,z34),(14,z51),(16,z11),(17,z8)]),(11,.b [(12,z34),(14,z51),(16,z357),(17,z8)]),(12,z136),(14,s2 0x58a449112184),(16,z453),(17,.b [(11,.b [(14,z252),(16,z179)]),(12,z34),(14,z51),(16,z357)])]),(7,.b [(10,z2),(11,.b [(12,z135),(14,z365),(16,z154),(17,z8)]),(12,z549),(14,z6),(16,z177)]),(8,.b [(10,z2),(11,.b [(10,.b [(16,z14),(17,s0 0x4226264986518)]),(12,z68),(14,z122),(16,.b [(14,s0 0x898a646449184),(17,z18)]),(17,.b [(14,s0 0x898a646449184),(16,z18)])]),(12,z461),(14,z538),(16,.b [(10,z11),(11,.b [(14,s1 0x226264986518),(17,s0 0x998a119848584)]),(12,z551),(14,s1 0x226264886518),(17,.b [(14,.b [])])])]),(10,.b [(11,.b [(12,s2 0x158a446212184),(14,s2 0x158a449212184),(16,s2 0x152a491212124),(17,.b [(12,s0 0x912a264612524),(14,s0 0x918a246612584),(16,z18)])]),(12,z545),(14,s0 0x98a646619184),(16,z547)]),(11,.b [(10,z2),(12,.b [(10,s2 0x58a446246184),(14,s2 0x18a119846584),(16,s2 0x12a191846524),(17,z265)]),(14,z6),(16,.b [(10,s2 0x12a191246524),(12,s2 0x12a191846524),(14,.b [(12,z441),(17,z20)]),(17,.b [(12,z441),(14,s1 0x918a246212584)])])]),(12,z71),(14,z72),(16,z58),(17,.b [(10,z2),(11,.b [(10,.b [(12,z88),(14,z109),(16,z18)]),(12,.b [(14,z109),(16,s0 0x5946226188588)]),(14,.b [(12,z88),(16,s1 0x8626464886118)]),(16,.b [(12,z88),(14,z109)])]),(12,.b [(10,s0 0x192a264618524),(11,.b [(14,z109),(16,s0 0x598a219248584)]),(14,s1 0x2a26491221118),(16,s1 0x2a26461221118)]),(14,z6),(16,.b [(10,z544),(11,.b [(12,z88),(14,z109)]),(12,s1 0xa26461889118),(14,s1 0xa26464889118)])])]),(16,.b [(6,.b [(10,.b [(11,.b [(15,s0 0x6146626186188),(17,s0 0xa146499186188)]),(12,z34),(14,z364),(15,z358),(17,z26)]),(11,.b [(12,z34),(14,z364),(15,z358),(17,z26)]),(12,z136),(14,s2 0x58a449112184),(15,.b [(11,.b [(14,s0 0x5226661889118),(17,z66)]),(12,z34),(14,z364),(17,z26)]),(17,z155)]),(7,.b [(10,z2),(11,.b [(12,z135),(14,z365),(15,z154),(17,z8)]),(12,z549),(14,z6),(15,z177)]),(8,.b [(10,z2),(11,.b [(10,.b [(15,z14),(17,z335)]),(12,z68),(14,.b [(15,s0 0x4946626489188),(17,z264)]),(15,z307),(17,z48)]),(12,z461),(14,s0 0x626661986118),(15,z435)]),(10,.b [(11,.b [(12,s2 0x158a446212184),(14,s2 0x158a449212184),(15,s2 0x112a184612524),(17,s2 0x112a244612524)]),(12,z545),(14,z450),(15,z547)]),(11,.b [(10,z2),(12,.b [(10,s2 0x58a446246184),(14,s2 0x18a119846584),(15,s2 0x12a191846524),(17,z265)]),(14,z6),(15,.b [(10,s2 0x12a191246524),(12,s2 0x12a191846524),(14,.b [(12,s1 0x912a261212524),(17,z20)]),(17,.b [(12,s0 0xa98a119244584),(14,z536)])])]),(12,z71),(14,z72),(15,z86),(17,z99)]),(17,.b [(6,.b [(10,.b [(11,.b [(15,.b []),(16,.b [])]),(12,z34),(14,z364),(15,.b [(14,s1 0x1226624989118),(16,s2 0x212a644646124)]),(16,z26)]),(11,.b [(12,z34),(14,z364),(15,.b [(14,s1 0x1226624989118),(16,s2 0x212a644646124)]),(16,z26)]),(12,s1 0x226621889118),(14,s1 0x226624889118),(15,.b [(11,.b [(14,s0 0x5226661889118),(16,z66)]),(12,z34),(14,z364),(16,z26)]),(16,z155)]),(7,.b [(10,s0 0x98a199918584),(11,.b [(12,z287),(14,s1 0x258a486212184),(15,.b [(14,s0 0x998a186448584),(16,z302)]),(16,s2 0x1a26611121118)]),(12,s1 0xa26621221118),(14,z6),(15,.b [(11,.b [(14,z234),(16,s0 0x898a119918584)]),(12,s1 0x258a489212184),(14,z60),(16,z102)]),(16,s2 0x52a611112124)]),(8,.b [(10,z2),(11,.b [(10,z35),(12,z287),(14,s1 0x626624886118),(15,.b [(14,s0 0x998a186448584),(16,z264)]),(16,z48)]),(12,z461),(14,s0 0x626661986118),(15,.b [(10,z35),(11,.b [(14,z234),(16,s0 0x998a119848584)]),(12,s1 0x626621886118),(14,z60),(16,z102)]),(16,s0 0x98a466649184)]),(10,s0 0x146266626588),(11,.b [(10,z2),(12,.b [(10,s0 0x198a199218584),(14,s1 0xa26624489118),(15,.b [(14,z540),(16,s0 0x858a466246184)]),(16,s2 0x52a644846124)]),(14,z6),(15,.b [(10,.b [(12,z351),(14,z234),(16,s0 0xa98a119844584)]),(12,.b [(14,z536),(16,s0 0xa98a119244584)]),(14,.b [(12,z351),(16,z150)]),(16,.b [(12,z351),(14,z536)])]),(16,.b [(10,s2 0x52a611246124),(12,s2 0x52a611846124),(14,.b [(12,z351),(15,z67)]),(15,.b [(12,z351),(14,s1 0x918a186212584)])])]),(12,z334),(14,z235),(15,.b [(10,z2),(11,.b [(10,.b [(12,s0 0x5406666222198),(14,z178),(16,z133)]),(12,.b [(14,z178),(16,z133)]),(14,.b [(12,s0 0x4806666189198),(16,z133)]),(16,.b [(12,s0 0x5946226188588),(14,z178)])]),(12,.b [(10,s1 0x98a489249184),(11,.b [(14,z178),(16,z133)]),(14,s1 0x2a26611221118),(16,z310)]),(14,z6),(16,.b [(10,s0 0x198a126618584),(11,.b [(12,s0 0x598a126248584),(14,z178)]),(12,z310),(14,s2 0x118a189112584)])]),(16,z78)])]
def t_9_14 : PNode := .b [(6,.b [(7,s2 0x12a111112524),(8,s0 0x18a666649184),(10,s0 0x18a666619184),(11,.b [(10,s2 0x12a111246524),(12,s2 0x12a111846524),(13,.b [(12,z263),(15,z256),(16,.b [(15,s0 0x918a619849184),(17,s0 0x918a499849184)]),(17,z8)]),(15,.b [(12,z263),(13,z214),(16,s2 0x226191126518),(17,z8)]),(16,.b [(12,z263),(13,z214),(15,z256),(17,z8)]),(17,.b [(12,z263),(13,s1 0x18a626219184),(15,z256),(16,z204)])]),(12,.b [(10,z260),(11,.b [(13,s0 0x2146664986188),(15,z256),(16,.b [(13,s0 0x818a664919184),(15,z14),(17,s0 0x458a266218584)]),(17,s0 0x158a266248584)]),(13,s2 0x52a112112524),(15,.b [(11,z263),(13,s0 0x2146664986188),(16,s2 0x226191126518),(17,z8)]),(16,.b [(11,z263),(13,s0 0x2146664986188),(15,z256),(17,z8)]),(17,.b [(11,z263),(13,s0 0x2146664986188),(15,z256),(16,z204)])]),(13,z418),(15,s1 0x226212222518),(16,.b [(10,z260),(11,.b [(12,s2 0x226111926518),(13,z214),(15,z75),(17,z212)]),(12,.b [(11,s2 0x226111926518),(13,z214),(15,z75),(17,z212)]),(13,.b [(11,.b [(15,s0 0x418a626619184),(17,z123)]),(12,s2 0x1626112122518),(15,z75),(17,z212)]),(15,.b [(11,.b [(13,s1 0x858a224918584),(17,z123)]),(12,.b [(13,s0 0x698a618611184),(17,z123)]),(13,z214),(17,z455)]),(17,s2 0x52a211112524)]),(17,.b [(10,s0 0x58a266618584),(11,.b [(12,s0 0x158a266248584),(13,z548),(15,z442),(16,.b [(13,s0 0x4226192626518),(15,s0 0x958a219848584)])]),(12,.b [(11,s0 0x158a266248584),(13,z103),(15,z442),(16,.b [(13,s0 0x858a264918584),(15,s0 0x4226186626518)])]),(13,.b [(11,.b [(15,s0 0xa12a246446524),(16,s1 0x2226186186518)]),(12,z103),(15,z442),(16,s1 0x226186226518)]),(15,.b [(11,.b [(13,s0 0x4226192626518),(16,s0 0x458a226618584)]),(12,.b [(13,s0 0x4226192626518),(16,s0 0x458a226618584)]),(13,z548),(16,z455)]),(16,z108)])]),(7,.b [(6,z448),(8,z353),(10,.b [(11,.b [(12,z129),(13,s1 0x2006224986598),(15,s1 0x2006218986598),(16,.b [(15,z14),(17,z335)]),(17,z35)]),(12,.b [(11,z129),(13,z338),(15,s2 0x1946124488588),(16,.b [(15,z14),(17,s0 0xa406466186198)]),(17,z35)]),(13,z6),(15,s0 0x92a646619124),(16,.b [(11,s2 0x92a444619124),(12,.b [(15,z14),(17,z421)]),(13,s2 0x1946118488588),(15,z11),(17,z333)])]),(11,.b [(10,z2),(12,s2 0x12a111846524),(13,z6),(15,z22),(16,.b [(12,s2 0x192a444849124),(13,.b [(15,s0 0xa52a611846124),(17,s0 0xa12a191846524)]),(15,z74),(17,z8)])]),(12,.b [(10,z2),(11,s2 0x52a444846124),(13,z6),(15,z22),(16,.b [(11,s2 0x92a444919124),(13,s2 0x92a446119124),(15,z74),(17,z8)])]),(13,z113),(15,z114),(16,.b [(10,z2),(11,.b [(12,z135),(13,.b [(15,s0 0xa52a611846124),(17,s0 0xa52a491846124)]),(15,z258),(17,z8)]),(12,.b [(11,z305),(13,s0 0x2406664986198),(15,z258),(17,z8)]),(13,z6),(15,z22)]),(17,.b [(10,z2),(11,.b [(12,z287),(13,z548),(15,z442),(16,.b [(13,s0 0x4226192626518),(15,z18)])]),(12,.b [(11,z305),(13,z103),(15,z442),(16,.b [(13,s0 0x4226192626518),(15,z18)])]),(13,z6),(15,z22),(16,z108)])]),(8,s2 0x26111124518),(10,s2 0x26111184518),(11,.b [(6,.b [(10,s2 0x12a444646124),(12,s2 0x52a444912124),(13,.b [(12,s1 0x6226626598),(15,z42),(16,.b [(15,s0 0x9a26611921118),(17,z66)]),(17,s0 0x2a26191984518)]),(15,s2 0x18a464446184),(16,.b [(12,s2 0xa26111924518),(13,.b [(15,s0 0xa52a611912124),(17,s0 0xa52a491912124)]),(15,z42),(17,z8)]),(17,.b [(12,s2 0xa26111924518),(13,s0 0x2a26191984518),(15,z42),(16,.b [(13,s0 0x4a26192624518),(15,s0 0x4a26186624518)])])]),(7,.b [(10,z2),(12,s2 0x12a111912524),(13,z6),(15,z22),(16,.b [(12,z259),(13,z365),(15,z74),(17,z8)])]),(8,.b [(10,s0 0x98a666449184),(12,.b [(10,z129),(13,s1 0x6226626598),(15,s1 0x2806218624598),(16,.b [(13,s0 0x898a664449184),(15,z14),(17,z27)]),(17,.b [(13,s0 0x898a664449184),(15,s1 0x898a618449184),(16,s0 0x6946499221188)])]),(13,z6),(15,s0 0x92a646649124),(16,.b [(10,s2 0x92a444649124),(12,.b [(13,s2 0x92a446649124),(15,z14),(17,z264)]),(13,s2 0x198a118448584),(15,s2 0x98a464449184),(17,.b [(13,s1 0x8406624926198),(15,z49)])])]),(10,z158),(12,z182),(13,z113),(15,z114),(16,.b [(10,z2),(12,.b [(10,z550),(13,.b [(15,s1 0x912a212612524),(17,z20)]),(15,s2 0x152a484912124),(17,z304)]),(13,z6),(15,z22)]),(17,.b [(10,z2),(12,.b [(10,z550),(13,s1 0x2a26484621118),(15,s1 0x2806618621198),(16,z304)]),(13,z6),(15,z22),(16,.b [(10,z439),(12,s2 0x112a244912524),(13,.b [(12,s1 0x226186626518),(15,s0 0x812a246646524)]),(15,s2 0x18a264446584)])])]),(12,.b [(6,.b [(10,.b [(11,s0 0x2146666186188),(13,z98),(15,z42),(16,.b [(15,z14),(17,s0 0xa146466186188)]),(17,z8)]),(11,.b [(13,z98),(15,z42),(16,.b [(13,s0 0x8146664926188),(15,z14),(17,z27)]),(17,z8)]),(13,s2 0x12a446446124),(15,s2 0x18a464446184),(16,.b [(11,s0 0x2146666186188),(13,z98),(15,z42),(17,z8)]),(17,.b [(11,s0 0x2146666186188),(13,z98),(15,z42),(16,.b [(13,s0 0x8146664926188),(15,s0 0x4a26186624518)])])]),(7,.b [(10,z2),(11,s2 0x12a111912524),(13,z6),(15,z22),(16,.b [(11,z259),(13,z365),(15,z74),(17,z8)])]),(8,.b [(10,z2),(11,s0 0x946666189188),(13,s0 0x98a664649184),(15,s0 0x92a646649124),(16,.b [(10,.b [(15,z14),(17,z421)]),(11,s2 0x192a111848524),(13,s2 0x198a118448584),(15,s2 0x98a464449184),(17,.b [(13,s0 0x9146264922588),(15,z49)])])]),(10,.b [(11,s0 0x546666226188),(13,s0 0x98a664619184),(15,s0 0x92a646619124),(16,.b [(11,.b [(13,s2 0x198a119218584),(15,s0 0x958a619212184),(17,s0 0x918a199212584)]),(13,.b [(11,s2 0x198a118618584),(15,s0 0x958a618612184),(17,s0 0x918a198612584)]),(15,.b [(11,z14),(13,s0 0x958a624612184),(17,s0 0x912a186612524)]),(17,.b [(11,z421),(13,s0 0x918a264612584),(15,s0 0x912a246612524)])])]),(11,z159),(13,z113),(15,z114),(16,.b [(10,z2),(11,.b [(10,z550),(13,.b [(15,z441),(17,s0 0x858a499246184)]),(15,s2 0x52a491846124),(17,z304)]),(13,z6),(15,z22)]),(17,.b [(10,z2),(11,.b [(10,s0 0x2946266124588),(13,s1 0xa26486489118),(15,s1 0xa26492489118),(16,z304)]),(13,z6),(15,z22),(16,.b [(10,.b [(11,s0 0x8146266186588),(13,z198),(15,s0 0x812a246646524)]),(11,.b [(13,z198),(15,s0 0x812a246646524)]),(13,s2 0x12a246446524),(15,s2 0x18a264446584)])])]),(13,.b [(6,z418),(7,.b [(10,z2),(11,.b [(12,z135),(15,s2 0x198a124448584),(16,.b [(15,s0 0x5806626489198),(17,z27)]),(17,z8)]),(12,s2 0x52a446112124),(15,z22),(16,.b [(11,.b [(15,z49),(17,z27)]),(12,s2 0x1a26446121118),(15,z74),(17,z8)])]),(8,s2 0x6119124598),(10,s2 0x146118484588),(11,.b [(10,z2),(12,s1 0x6226622598),(15,z22),(16,.b [(10,.b [(12,s2 0x492a446249124),(15,z67),(17,z20)]),(12,.b [(15,z67),(17,z20)]),(15,.b [(12,s1 0x6266626598),(17,z20)]),(17,.b [(12,s1 0x406626626198),(15,z67)])])]),(12,z183),(15,z114),(16,.b [(10,z2),(11,.b [(10,.b [(12,s0 0x5406666222198),(15,s1 0x8146218986588),(17,z20)]),(12,.b [(15,s1 0xa946218484588),(17,z20)]),(15,.b [(12,s0 0x4806666189198),(17,z20)]),(17,.b [(12,s0 0x4806666189198),(15,s1 0x8546618886188)])]),(12,.b [(10,s2 0x626446186118),(11,.b [(15,s0 0x498a624649184),(17,s0 0x8546498986188)]),(15,s2 0x152a486112124),(17,.b [(11,s0 0x8406666186198),(15,s0 0x498a624649184)])]),(15,z22)]),(17,s1 0x226486222118)]),(15,.b [(6,.b [(10,.b [(11,.b [(16,s0 0x6146626186188),(17,s0 0x6006266186598)]),(12,.b [(16,s0 0x618a619246184),(17,s0 0xa006199186598)]),(13,.b [(16,s1 0x2006264986598),(17,s0 0x9626192488518)]),(16,z11),(17,z8)]),(11,.b [(12,.b [(13,.b []),(16,s0 0x658a619212184),(17,z27)]),(13,.b [(16,z179),(17,z27)]),(16,z357),(17,z8)]),(12,.b [(11,.b [(13,.b []),(16,z179),(17,z27)]),(13,.b [(16,z179),(17,z27)]),(16,z357),(17,z8)]),(13,.b [(11,.b [(16,z179),(17,s0 0x8a26191924518)]),(12,.b [(16,s0 0x658a618612184),(17,s0 0x8a26191924518)]),(16,z462),(17,s0 0x2a26191984518)]),(16,z453),(17,s1 0xa26492221118)]),(7,.b [(10,z2),(11,.b [(12,z135),(13,z365),(16,z154),(17,z8)]),(12,.b [(11,z305),(13,s0 0x2406664986198),(16,z154),(17,z8)]),(13,z6),(16,z177)]),(8,.b [(10,z2),(11,.b [(10,s2 0x1146124622588),(12,s2 0x1146124922588),(13,s2 0x198a118448584),(16,.b [(13,s1 0x9146224922588),(17,z18)]),(17,.b [(13,s0 0x6a26192484518),(16,z18)])]),(12,.b [(10,s2 0x1946124488588),(11,s2 0x406464926198),(13,s2 0x198a118448584),(16,.b [(13,s0 0x9546624922188),(17,z18)]),(17,.b [(13,s0 0x8406664926198),(16,z18)])]),(13,z6),(16,.b [(10,z11),(11,.b [(13,s1 0x8006264926598),(17,s0 0x998a119848584)]),(12,.b [(13,s0 0x9546624922188),(17,z27)]),(13,z462),(17,.b [(13,.b [])])])]),(10,s2 0x146124484588),(11,.b [(10,z2),(12,.b [(10,s2 0x406464986198),(13,s2 0x18a119846584),(16,s2 0x12a191846524),(17,s1 0x2806498621198)]),(13,z6),(16,.b [(10,s2 0x12a191246524),(12,s2 0x12a191846524),(13,.b [(12,z441),(17,z20)]),(17,.b [(12,z441),(13,s1 0x546626226188)])])]),(12,.b [(10,z2),(11,.b [(10,s2 0x146124986588),(13,z443),(16,.b [(13,s1 0x6266626598),(17,s0 0x5946226188588)]),(17,.b [(13,s0 0xaa26191184518),(16,s0 0x4946626189188)])]),(13,z6),(16,.b [(10,z544),(11,.b [(13,s0 0x8546624986188),(17,s0 0xa946126184588)]),(13,s2 0x112a192112524),(17,.b [(11,s0 0x8546626186188),(13,s0 0x8546624986188)])])]),(13,z113),(16,z58),(17,s1 0x226492222118)]),(16,.b [(6,.b [(10,.b [(11,.b [(15,s0 0x6146626186188),(17,s0 0xa146499186188)]),(12,.b [(15,s0 0xa146619186188),(17,s0 0xa146499186188)]),(13,.b [(15,s1 0x8a26246124518),(17,s0 0x9626192488518)]),(15,z42),(17,z26)]),(11,.b [(12,.b [(13,.b []),(15,z179),(17,z457)]),(13,.b [(15,z179),(17,z457)]),(15,z42),(17,z26)]),(12,.b [(11,.b [(13,.b []),(15,z110),(17,z66)]),(13,.b [(15,z531),(17,s0 0xa58a464912184)]),(15,z42),(17,z26)]),(13,.b [(11,.b [(15,z110),(17,z66)]),(12,.b [(15,z179),(17,z457)]),(15,z42),(17,z26)]),(15,s2 0x18a464446184),(17,z155)]),(7,.b [(10,z2),(11,.b [(12,z135),(13,z365),(15,s2 0x198a124448584),(17,z8)]),(12,.b [(11,z305),(13,s0 0x2406664986198),(15,s2 0x198a124448584),(17,z8)]),(13,z6),(15,z22)]),(8,.b [(10,z2),(11,.b [(10,.b [(15,z14),(17,z335)]),(12,.b [(13,s1 0x9146224922588),(15,z121),(17,z264)]),(13,s2 0x198a118448584),(15,s2 0x98a464449184),(17,z48)]),(12,.b [(10,.b [(15,z14),(17,s0 0x8946499189188)]),(11,.b [(13,s0 0x8406664926198),(15,z14),(17,s0 0xa946499121188)]),(13,s2 0x198a118448584),(15,s2 0x98a464449184),(17,z48)]),(13,z6),(15,s0 0x92a646649124)]),(10,.b [(11,.b [(12,.b [(13,s1 0x146226626588),(15,s0 0x952a646212124),(17,s0 0x958a466212184)]),(13,s2 0x118a118612584),(15,s2 0x118a124612584),(17,s2 0x112a244612524)]),(12,.b [(11,.b [(13,z451),(15,s0 0x952a646212124),(17,s0 0x958a466212184)]),(13,.b [(11,s0 0x8406666186198),(15,z148),(17,z419)]),(15,.b [(11,z14),(13,z148),(17,s0 0x918a126612584)]),(17,.b [(11,s0 0x6946499221188),(13,z419),(15,s0 0x912a246612524)])]),(13,z6),(15,s0 0x92a646619124)]),(11,.b [(10,z2),(12,.b [(10,.b [(13,z451),(15,s0 0x852a646246124),(17,s0 0x858a466246184)]),(13,s2 0x18a119846584),(15,s2 0x58a464846184),(17,s2 0x52a644846124)]),(13,z6),(15,z22)]),(12,.b [(10,z2),(11,.b [(10,.b [(13,s1 0x8146224986588),(15,s0 0x852a646246124),(17,s0 0x858a466246184)]),(13,z443),(15,s2 0x118a124912584),(17,s2 0x112a244912524)]),(13,z6),(15,z22)]),(13,z113),(15,z114),(17,z99)]),(17,.b [(6,.b [(10,.b [(11,.b [(15,.b [(16,.c 2 5 7 10)]),(16,.b [])]),(12,.b [(15,s0 0x9226646189118),(16,s0 0x618a499246184)]),(13,.b [(15,s1 0x9226612189118),(16,s2 0x212a644646124)]),(15,z42),(16,z26)]),(11,.b [(12,.b [(13,.b []),(15,s0 0x9a26646121118),(16,s0 0x658a499212184)]),(13,.b [(15,s1 0x9a26612121118),(16,s2 0x212a644646124)]),(15,z42),(16,z26)]),(12,.b [(11,.b [(13,.b []),(15,z110),(16,z66)]),(13,.b [(15,z531),(16,s0 0xa58a464912184)]),(15,z42),(16,z26)]),(13,.b [(11,.b [(15,z110),(16,z66)]),(12,.b [(15,s0 0x9a26644921118),(16,s0 0x658a498612184)]),(15,z42),(16,z26)]),(15,s1 0xa26612221118),(16,z155)]),(7,.b [(10,s0 0x98a199918584),(11,.b [(12,z287),(13,z552),(15,s1 0x252a612212124),(16,s2 0x1a26611121118)]),(12,.b [(11,s0 0x198a199248584),(13,s0 0x198a198648584),(15,s1 0x252a612212124),(16,s2 0x1a26611121118)]),(13,z6),(15,z22),(16,s2 0x52a611112124)]),(8,.b [(10,z2),(11,.b [(10,z35),(12,z287),(13,z552),(15,s2 0x98a464449184),(16,z48)]),(12,.b [(10,z35),(11,s0 0x198a199248584),(13,s0 0x198a198648584),(15,s2 0x98a464449184),(16,z48)]),(13,z6),(15,s0 0x92a646649124),(16,s0 0x98a466649184)]),(10,s0 0x146266626588),(11,.b [(10,z2),(12,.b [(10,s0 0x198a199218584),(13,s1 0x2806624621198),(15,s1 0x2806618621198),(16,s2 0x52a644846124)]),(13,z6),(15,z22),(16,.b [(10,s2 0x52a611246124),(12,s2 0x52a611846124),(13,.b [(12,z351),(15,z67)]),(15,.b [(12,z351),(13,s1 0x98a466219184)])])]),(12,.b [(10,z2),(11,.b [(10,s0 0x2946266124588),(13,s1 0x806626489198),(15,s2 0x118a124912584),(16,s2 0x52a644846124)]),(13,z6),(15,z22),(16,.b [(10,s2 0x626611186118),(11,.b [(13,s0 0x8146264986588),(15,s0 0x598a126248584)]),(13,s2 0x152a612112124),(15,.b [(11,s0 0x498a466249184),(13,s0 0x8146264986588)])])]),(13,z235),(15,s1 0x226612222118),(16,z78)])]
def t_10_11 : PNode := .b [(6,s1 0x2a222122524),(7,.b [(6,z553),(8,z353),(9,.b [(12,s0 0x52a666126124),(13,.b [(12,z326),(14,z327),(15,.b [(16,z486),(17,s0 0x498a264924584)]),(16,.b [(15,z486),(17,s0 0x498a264924584)]),(17,z35)]),(14,.b [(12,z96),(13,z29),(15,s2 0x52a461126124),(16,.b [(15,s0 0x852a649126124),(17,s0 0x412a266126524)]),(17,z35)]),(15,.b [(12,z96),(13,.b [(16,s0 0x598a618921184),(17,s0 0x412a266126524)]),(14,z163),(16,z164),(17,z35)]),(16,.b [(12,z96),(13,.b [(15,s0 0x452a626126124),(17,s0 0x412a266126524)]),(14,.b [(15,s0 0x452a626126124),(17,s0 0x412a266126524)]),(15,z11),(17,z35)])]),(12,z62),(13,.b [(9,z2),(12,s0 0xa26664499118),(14,z463),(15,.b [(12,s2 0x946112618588),(14,s1 0x98a218924584),(16,s1 0x98a248924584),(17,z215)]),(16,.b [(12,s2 0x946112618588),(14,s2 0x192a448449124),(15,s1 0x12a262126524),(17,z215)])]),(14,.b [(9,z2),(12,z7),(13,z463),(15,z464),(16,.b [(12,.b [(13,s2 0x598a448921184),(15,z49),(17,z27)]),(13,z257),(15,s1 0x12a262126524),(17,z215)])]),(15,.b [(9,z2),(12,z7),(13,.b [(12,z405),(14,s1 0x98a224924584),(16,s2 0x192a484449124),(17,z215)]),(14,z464),(16,z366)]),(16,.b [(9,z2),(12,z7),(13,.b [(12,z405),(14,s1 0x98a224924584),(15,z258),(17,z215)]),(14,.b [(12,.b [(13,z309),(15,s0 0x8806646619198),(17,z27)]),(13,s1 0x12a226126524),(15,z258),(17,z215)]),(15,z366)]),(17,z554)]),(8,.b [(6,z553),(7,s2 0x12a111118524),(9,s2 0x12a111124524),(12,z62),(13,.b [(9,z2),(12,s0 0xa26664499118),(14,z463),(15,.b [(12,s2 0x192a112118524),(14,s1 0x292a212124524),(16,s1 0x12a262126524),(17,z215)]),(16,.b [(12,s2 0x192a112118524),(14,.b [(12,s2 0x292a112464524),(15,z9),(17,z31)]),(15,s1 0x12a262126524),(17,z215)])]),(14,.b [(9,z2),(12,z7),(13,z463),(15,z464),(16,.b [(12,.b [(13,s2 0x6946448621188),(15,z49),(17,z27)]),(13,z257),(15,s1 0x12a262126524),(17,z215)])]),(15,.b [(9,z2),(12,z7),(13,.b [(12,s1 0x292a221124524),(14,s1 0x12a226126524),(16,.b [(12,s0 0x8806664619198),(14,z9),(17,z18)]),(17,z215)]),(14,z464),(16,z366)]),(16,.b [(9,z2),(12,z7),(13,.b [(12,s1 0x292a221124524),(14,s1 0x12a226126524),(15,z258),(17,z215)]),(14,.b [(12,.b [(13,z309),(15,s0 0x8806646619198),(17,z27)]),(13,s1 0x12a226126524),(15,s1 0x292a212124524),(17,z215)]),(15,z366)]),(17,z554)]),(9,s2 0x26444491118),(12,.b [(6,z553),(7,.b [(9,z2),(13,.b [(14,z311),(15,.b [(14,z309),(16,s2 0x112a186462524),(17,z27)]),(16,.b [(14,z309),(15,s2 0x152a492462124),(17,z27)]),(17,z69)]),(14,.b [(13,z311),(15,s0 0x2a26646491118),(16,.b [(13,z309),(15,s0 0x8806646619198),(17,z27)]),(17,z69)]),(15,.b [(13,s2 0x192a112448524),(14,s0 0x2a26646491118),(16,z216),(17,z69)]),(16,.b [(13,s2 0x192a112448524),(14,.b [(13,s2 0x2a26446491118),(15,z49),(17,z27)]),(15,z216),(17,z69)])]),(8,.b [(9,z120),(13,.b [(14,z311),(15,.b [(14,z456),(16,s2 0x112a186462524),(17,z543)]),(16,.b [(14,z456),(15,s2 0x152a492462124),(17,z543)]),(17,z69)]),(14,.b [(13,z311),(15,s0 0x292a646461124),(16,.b [(13,z456),(15,z121),(17,z543)]),(17,z69)]),(15,.b [(13,z209),(14,s0 0x292a646461124),(16,z216),(17,z69)]),(16,.b [(13,z209),(14,.b [(13,s2 0x292a446461124),(15,s0 0x4626626486118),(17,z210)]),(15,z216),(17,z69)])]),(9,.b [(13,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(14,.b []),(16,.b [(17,.c 8 9 14 17)]),(17,.b [])]),(16,.b [(14,.b []),(15,.b [(17,.c 8 9 14 17)]),(17,.b [])]),(17,.b [(14,.b []),(15,.b []),(16,.b [])])]),(14,.b [(13,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(13,.b []),(16,.b [(17,.c 8 9 13 17)]),(17,.b [(16,.c 8 9 13 16)])]),(16,.b [(13,.b []),(15,.b [(17,.c 8 9 13 17)]),(17,.b [])]),(17,.b [(13,.b []),(15,.b [(16,.c 8 9 13 16)]),(16,.b [])])]),(15,.b [(13,.b [(14,.b []),(16,.b [(17,.c 8 9 14 17)]),(17,.b [])]),(14,.b [(13,.b []),(16,.b [(17,.c 8 9 13 17)]),(17,.b [(16,.c 8 9 13 16)])]),(16,.b [(13,.b [(17,.c 8 9 14 17)]),(14,.b [(17,.c 8 9 13 17)]),(17,.b [])]),(17,.b [(13,.b []),(14,.b [(16,.c 8 9 13 16)]),(16,.b [])])]),(16,.b [(13,.b [(14,.b []),(15,.b [(17,.c 8 9 14 17)]),(17,.b [])]),(14,.b [(13,.b []),(15,.b [(17,.c 8 9 13 17)]),(17,.b [])]),(15,.b [(13,.b [(17,.c 8 9 14 17)]),(14,.b [(17,.c 8 9 13 17)]),(17,.b [])]),(17,.b [(13,.b []),(14,.b []),(15,.b [])])])]),(13,z160),(14,.b [(9,z2),(13,z463),(15,z464),(16,.b [(13,.b [(15,s0 0x552a622462124),(17,s0 0x512a262462524)]),(15,.b [(13,s0 0x552a622462124),(17,s0 0x9226186492518)]),(17,.b [(13,s0 0x512a262462524),(15,s0 0x9226246492518)])])]),(15,.b [(9,z2),(13,.b [(14,s2 0x12a126446524),(16,s2 0x12a186446524),(17,.b [(14,s0 0x9226246492518),(16,s0 0x512a226462524)])]),(14,z464),(16,z366)]),(16,.b [(9,z2),(13,.b [(14,.b [(15,s0 0x552a622462124),(17,s0 0x9626462492118)]),(15,s2 0x52a492446124),(17,s2 0x52a612446124)]),(14,.b [(13,.b [(15,s0 0x552a622462124),(17,s0 0x9626462492118)]),(15,.b [(13,s0 0x552a622462124),(17,s0 0x512a226462524)]),(17,.b [(13,s0 0x692a492461124),(15,s0 0x512a226462524)])]),(15,z366)]),(17,z554)]),(13,.b [(6,z553),(7,.b [(9,z2),(12,s1 0x18a221922584),(14,s1 0x18a224922584),(15,.b [(12,z124),(14,s0 0x2a26646491118),(16,z216),(17,z69)]),(16,.b [(12,z124),(14,z211),(15,z216),(17,z69)])]),(8,.b [(9,z120),(12,s1 0x18a221922584),(14,s1 0x18a224922584),(15,.b [(12,z209),(14,s0 0x292a646461124),(16,z216),(17,z69)]),(16,.b [(12,z209),(14,.b [(12,s2 0x698a444921184),(15,z217),(17,z367)]),(15,z216),(17,z69)])]),(9,.b [(12,s0 0x58a664926184),(14,s0 0x58a661926184),(15,.b [(12,.b [(14,s0 0x692a649121124),(16,s0 0x558a624922184),(17,s0 0x518a264922584)]),(14,.b [(12,s0 0x698a644921184),(16,z217),(17,z367)]),(16,.b [(12,s0 0x558a624922184),(14,z217),(17,.b [])]),(17,.b [(12,s0 0x518a264922584),(14,z367),(16,.b [])])]),(16,.b [(12,.b [(14,s2 0x292a119124524),(15,s0 0x558a624922184),(17,s0 0x518a264922584)]),(14,.b [(12,s2 0x298a111924584),(15,z217),(17,z367)]),(15,.b [(12,s0 0x558a624922184),(14,z217),(17,.b [])]),(17,.b [(12,s0 0x518a264922584),(14,z367),(15,.b [])])])]),(12,z62),(14,z111),(15,.b [(9,z2),(12,s1 0x18a221922584),(14,z464),(16,z366)]),(16,.b [(9,z2),(12,s1 0x18a221922584),(14,s1 0x18a224922584),(15,z366)]),(17,z554)]),(14,.b [(6,z553),(7,.b [(9,z2),(12,z7),(13,s1 0x12a226122524),(15,.b [(12,s1 0x2a26218484518),(13,z211),(16,z216),(17,z69)]),(16,.b [(12,z124),(13,z211),(15,z216),(17,z69)])]),(8,.b [(9,z120),(12,z7),(13,s1 0x12a226122524),(15,.b [(12,s1 0x2a26218484518),(13,s2 0x192a118448524),(16,z216),(17,z69)]),(16,.b [(12,.b [(13,s2 0x6946448621188),(15,s0 0x552a626122124),(17,z266)]),(13,s2 0x192a118448524),(15,z216),(17,z69)])]),(9,.b [(12,s0 0x52a666126124),(13,s0 0x546662626188),(15,.b [(12,.b [(13,s0 0x6946648621188),(16,s0 0x552a626122124),(17,z266)]),(13,.b [(12,s0 0x698a644921184),(16,s0 0x698a611921184),(17,z31)]),(16,.b [(12,s0 0x552a626122124),(13,z9),(17,.b [])]),(17,.b [(12,z266),(13,z31),(16,.b [])])]),(16,.b [(12,.b [(13,s2 0x292a119124524),(15,s0 0x552a626122124),(17,z266)]),(13,.b [(12,s2 0x298a111924584),(15,z9),(17,z31)]),(15,.b [(12,s0 0x552a626122124),(13,z9),(17,.b [])]),(17,.b [(12,z266),(13,z31),(15,.b [])])])]),(12,z62),(13,z161),(15,z85),(16,.b [(9,z2),(12,z7),(13,s1 0x12a226122524),(15,z366)]),(17,z554)]),(15,.b [(6,z553),(7,.b [(9,z2),(12,z7),(13,.b [(12,s0 0x2a26664491118),(14,z311),(16,z154),(17,z69)]),(14,s1 0x18a218922584),(16,s1 0x18a248922584)]),(8,.b [(9,z120),(12,z7),(13,.b [(12,s0 0x292a664461124),(14,z311),(16,.b [(12,s0 0x558a618922184),(14,z9),(17,s0 0x518a219922584)]),(17,z69)]),(14,s1 0x18a218922584),(16,s1 0x18a248922584)]),(9,.b [(12,s0 0x52a666126124),(13,.b [(12,.b [(14,s0 0x558a648922184),(16,s0 0x558a618922184),(17,z266)]),(14,.b [(12,s0 0x558a648922184),(16,s0 0x698a611921184),(17,s0 0x518a249922584)]),(16,.b [(12,s0 0x558a618922184),(14,z9),(17,s0 0x518a219922584)]),(17,.b [(12,z266),(14,s0 0x518a249922584),(16,s0 0x518a219922584)])]),(14,s0 0x58a649926184),(16,s0 0x58a619926184)]),(12,z62),(13,.b [(9,z2),(12,s0 0xa26664499118),(14,z463),(16,s1 0x18a248922584)]),(14,z112),(16,z58),(17,z554)]),(16,.b [(6,z553),(7,.b [(9,z2),(12,z7),(13,.b [(12,s0 0x2a26664491118),(14,z311),(15,z154),(17,z69)]),(14,.b [(12,z124),(13,z311),(15,s0 0x2a26646491118),(17,z69)]),(15,s1 0x12a262122524)]),(8,.b [(9,z120),(12,z7),(13,.b [(12,s0 0x292a664461124),(14,z311),(15,z307),(17,z69)]),(14,.b [(12,.b [(13,s0 0x552a662122124),(15,z121),(17,z266)]),(13,z311),(15,s0 0x292a646461124),(17,z69)]),(15,s1 0x12a262122524)]),(9,.b [(12,s0 0x52a666126124),(13,.b [(12,.b [(14,s0 0x552a662122124),(15,s0 0x6946624621188),(17,z266)]),(14,.b [(12,s0 0x552a662122124),(15,z9),(17,s2 0x512a249122524)]),(15,.b [(12,s2 0x298a111924584),(14,z9),(17,z18)]),(17,.b [(12,s0 0x698a464921184),(14,s0 0x698a461921184),(15,z18)])]),(14,.b [(12,.b [(13,s0 0x552a662122124),(15,s2 0x518a124922584),(17,z266)]),(13,.b [(12,s0 0x552a662122124),(15,z9),(17,s2 0x52a649126124)]),(15,.b [(12,s0 0x692a646121124),(13,z9),(17,z18)]),(17,.b [(12,z266),(13,s0 0x6946492621188),(15,z18)])]),(15,z547)]),(12,z62),(13,.b [(9,z2),(12,s0 0xa26664499118),(14,z463),(15,s1 0x12a262122524)]),(14,.b [(9,z2),(12,z7),(13,z463),(15,z464)]),(15,z86),(17,z554)]),(17,s1 0x8a488922184)]
def t_10_12 : PNode := .b [(6,.b [(7,s2 0x12a111112524),(8,.b [(11,z231),(13,s2 0x18a446449184),(14,.b [(13,z29),(15,s2 0x152a121122524),(16,.b [(15,z232),(17,s0 0xa18a466449184)]),(17,z465)]),(15,.b [(13,s1 0x258a221848584),(14,z163),(16,z164),(17,z465)]),(16,.b [(13,s1 0x258a221848584),(14,.b [(15,s0 0xa18a646449184),(17,z282)]),(15,z11),(17,z465)]),(17,.b [(13,s0 0x2626264612518),(14,.b [(15,s0 0xa18a646449184),(16,s0 0x498a499861184)]),(15,.b [(14,s0 0x618a649849184),(16,s0 0x618a619849184)]),(16,s0 0x198a499921184)])]),(9,s0 0x146666626188),(11,z410),(13,s1 0x226221222518),(14,.b [(11,s2 0x626111212518),(13,.b [(11,s0 0x198a661861184),(15,s1 0x2006219886598),(16,.b [(15,z360),(17,z487)]),(17,s1 0x2146489886188)]),(15,s2 0x52a121112524),(16,.b [(11,.b [(13,s0 0x818a661919184),(15,z360),(17,z27)]),(13,.b [(15,z360),(17,z280)]),(15,.b [(13,s0 0x818a661919184),(17,z515)]),(17,.b [(13,s0 0x818a661919184),(15,z360)])]),(17,.b [(11,s0 0x2406266492598),(13,s1 0x2146621886188),(15,.b [(13,s0 0x818a661919184),(16,s0 0x598a489921184)]),(16,.b [(13,s0 0x818a661919184),(15,z360)])])]),(15,.b [(11,s2 0x626111212518),(13,.b [(11,z405),(14,s1 0x226219226518),(16,s1 0x226249226518),(17,s1 0x2146489886188)]),(14,z243),(16,z308),(17,.b [(11,s0 0x2406266492598),(13,s1 0x2146621886188),(14,.b [(13,s0 0x5626248622518),(16,s0 0x598a489921184)]),(16,.b [(13,s0 0x5626218622518),(14,z494)])])]),(16,.b [(11,s2 0x626111212518),(13,.b [(11,z405),(14,.b [(15,s0 0x818a619919184),(17,z123)]),(15,z546),(17,s1 0x2146489886188)]),(14,.b [(11,.b [(13,s1 0x858a221918584),(15,s0 0x818a619919184),(17,z123)]),(13,.b [(15,s0 0x818a619919184),(17,z123)]),(15,.b [(13,z189),(17,z123)]),(17,.b [(13,z517),(15,s0 0x818a619919184)])]),(15,.b [(11,z490),(13,s1 0x2006261886598),(14,.b [(13,z189),(17,z123)]),(17,.b [(13,s0 0xa626124612518),(14,s0 0xa546486612188)])]),(17,s2 0x52a211112524)]),(17,.b [(11,z185),(13,.b [(11,s0 0x2626198492518),(14,.b [(15,s0 0x5626188622518),(16,s2 0x412a219126524)]),(15,.b [(14,z487),(16,s0 0xa626118612518)]),(16,s1 0x226189226518)]),(14,.b [(11,.b [(13,s0 0x858a261918584),(15,z542),(16,s1 0x2626188492518)]),(13,.b [(15,z542),(16,s1 0xa626121212518)]),(15,.b [(13,s0 0x858a261918584),(16,s2 0x12a264466524)]),(16,.b [(13,s0 0x858a261918584),(15,z542)])]),(15,.b [(11,.b [(13,s0 0xa12a264446524),(14,z165),(16,z127)]),(13,.b [(14,z165),(16,z127)]),(14,.b [(13,z363),(16,z127)]),(16,.b [(13,z363),(14,z165)])]),(16,z108)])]),(7,.b [(6,z448),(8,z353),(9,.b [(11,z25),(13,s0 0xa26664619118),(14,.b [(11,z96),(13,z29),(15,s2 0x52a461126124),(16,.b [(15,s0 0x852a649126124),(17,s0 0x812a199126524)]),(17,z35)]),(15,.b [(11,z96),(13,z437),(14,z163),(16,z164),(17,z35)]),(16,.b [(11,z96),(13,z437),(14,.b [(15,s0 0x852a619126124),(17,s0 0x812a199126524)]),(15,z11),(17,z35)])]),(11,z63),(13,z47),(14,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,s0 0x198a649861184),(13,z257),(16,.b [(13,z9),(17,z165)]),(17,.b [(13,z31),(16,z515)])]),(16,.b [(11,z267),(13,z257),(15,s2 0x92a461119124),(17,.b [(13,z280),(15,z515)])])]),(15,.b [(9,z2),(11,z25),(13,z10),(14,z243),(16,z308)]),(16,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,z267),(13,.b [(15,z189),(17,z517)]),(15,z258),(17,s2 0x92a611119124)]),(15,s2 0x52a484446124)]),(17,.b [(9,z191),(11,z185),(13,z10),(14,.b [(11,z64),(13,s1 0x626489226118),(15,.b [(13,z363),(16,z18)]),(16,.b [(13,z363),(15,z18)])]),(15,.b [(11,z64),(13,s1 0x626489226118),(14,.b [(13,z31),(16,z127)]),(16,.b [(13,z363),(14,z165)])]),(16,z108)])]),(8,.b [(6,.b [(11,s1 0x6222626598),(13,s1 0xa26221224518),(14,.b [(13,s0 0x258a661912184),(15,s0 0x258a649912184),(16,.b [(15,s0 0x912a619126124),(17,z66)]),(17,z465)]),(15,.b [(13,s0 0x2226664619118),(14,s2 0x12a464466124),(16,z11),(17,z465)]),(16,.b [(13,s0 0x2226664619118),(14,.b [(15,z252),(17,s1 0x1546622622188)]),(15,z436),(17,s0 0x258a499912184)]),(17,.b [(13,s0 0x2226664619118),(14,.b [(15,z252),(16,s1 0x1a26188624518)]),(15,.b [(14,s0 0x618a649846184),(16,s0 0x618a619846184)]),(16,s2 0x12a644466124)])]),(7,s2 0x12a111118524),(9,s2 0x12a111124524),(11,z63),(13,z47),(14,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,z267),(13,s1 0x2a26211224518),(16,.b [(13,s0 0x958a621912184),(17,s0 0x958a489912184)]),(17,.b [(13,s0 0x918a261912584),(16,z515)])]),(16,.b [(11,z267),(13,z257),(15,s2 0x92a461119124),(17,.b [(13,s0 0x918a261912584),(15,s0 0x918a249912584)])])]),(15,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,s1 0x226218626518),(13,s1 0x226219226518),(16,.b [(13,s0 0x958a621912184),(17,s0 0x958a489912184)]),(17,.b [(13,s0 0x4626648626118),(16,z18)])]),(16,.b [(11,s1 0x226248626518),(13,s1 0x226249226518),(14,s2 0x192a121118524),(17,.b [(13,s0 0x4626618626118),(14,s2 0x52a624466124)])])]),(16,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,z267),(13,.b [(15,z189),(17,z517)]),(15,z258),(17,s2 0x92a611119124)]),(15,.b [(11,s1 0x6262626598),(13,s2 0x58a486446184),(14,.b [(13,s0 0x958a621912184),(17,s0 0x958a489912184)]),(17,s2 0x92a611119124)])]),(17,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,s1 0x626488626118),(13,s1 0x626489226118),(15,.b [(13,z363),(16,z18)]),(16,s2 0x192a211118524)]),(15,.b [(11,s1 0x626488626118),(13,s1 0x626489226118),(14,.b [(13,s0 0x918a261912584),(16,z49)]),(16,s2 0x192a211118524)]),(16,.b [(11,s1 0x226188626518),(13,s1 0x226189226518),(14,.b [(13,s0 0x918a261912584),(15,s0 0x918a249912584)]),(15,.b [(13,z363),(14,s2 0x12a264466524)])])])]),(9,s2 0x26444491118),(11,s2 0x26444611118),(13,.b [(6,.b [(11,.b [(14,s0 0x158a661862184),(15,.b [(14,s0 0x418a661926184),(16,s1 0x2406249892598),(17,s0 0x8626199218518)]),(16,.b [(14,s0 0x418a661926184),(15,s1 0x8626249218518),(17,s0 0x8626199218518)]),(17,z555)]),(14,s2 0x52a449112124),(15,.b [(11,.b [(14,s0 0x418a661926184),(16,s0 0x5a26619221118),(17,z27)]),(14,s1 0xa26219224518),(16,s1 0xa26249224518),(17,.b [(14,s0 0x418a661926184),(16,z192)])]),(16,.b [(11,.b [(14,s0 0x418a661926184),(15,s0 0xa52a619112124),(17,s0 0xa52a499112124)]),(14,.b [(15,z217),(17,s0 0xa58a491912184)]),(15,z546),(17,s1 0x2006189886598)]),(17,s1 0xa26489221118)]),(7,.b [(9,z2),(11,z25),(14,s2 0x12a119112524),(15,.b [(11,z124),(14,s1 0xa26219224518),(16,s1 0xa26249224518),(17,s1 0x2406489886198)]),(16,.b [(11,z124),(14,z211),(15,z546),(17,s1 0x2006189886598)])]),(8,.b [(9,z2),(11,z25),(14,.b [(11,s0 0x158a661862184),(15,.b [(16,z217),(17,z27)]),(16,.b [(15,z217),(17,z27)]),(17,.b [(15,s0 0x8806646619198),(16,s0 0x698a491921184)])]),(15,.b [(11,z459),(14,.b [(16,z217),(17,z367)]),(16,.b [(14,z217),(17,z27)]),(17,.b [(14,z367),(16,z49)])]),(16,.b [(11,z459),(14,.b [(15,z217),(17,z367)]),(15,.b [(14,z217),(17,z27)]),(17,.b [(14,z367),(15,z49)])])]),(9,s2 0x146112484588),(11,z63),(14,z111),(15,.b [(9,z2),(11,z25),(14,s1 0x226219222518),(16,s1 0x226249222518)]),(16,.b [(9,z2),(11,z25),(14,.b [(11,s2 0x1226119212518),(15,z537),(17,z199)]),(15,z411)]),(17,s1 0x226489222118)]),(14,.b [(6,.b [(11,.b [(13,s0 0x2546661892188),(15,s0 0x2546649892188),(16,.b [(13,z261),(15,s2 0x158a491862184),(17,s0 0x8626199218518)]),(17,z555)]),(13,z136),(15,z173),(16,.b [(11,.b [(13,z460),(15,z252),(17,s0 0xa52a499112124)]),(13,.b [(15,z433),(17,s0 0xa58a491912184)]),(15,.b [(13,z433),(17,z27)]),(17,.b [(13,s0 0xa58a491912184),(15,z192)])]),(17,.b [(11,s0 0x2406266492598),(13,s1 0x2146621886188),(15,.b [(13,z261),(16,z192)]),(16,.b [(13,z261),(15,z192)])])]),(7,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,s1 0xa26218624518),(13,s1 0xa26219224518),(16,.b [(13,z9),(17,z27)]),(17,.b [(13,z301),(16,z49)])]),(16,.b [(11,z124),(13,z458),(15,s2 0x192a124448524),(17,.b [(13,z301),(15,z49)])])]),(8,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,s0 0x298a646461184),(13,z68),(16,.b [(13,z9),(17,z27)]),(17,.b [(13,z31),(16,z49)])]),(16,.b [(11,z459),(13,z68),(15,z122),(17,.b [(13,z31),(15,z49)])])]),(9,.b [(11,z25),(13,s0 0x546662626188),(15,.b [(11,.b [(13,s1 0x292a219124524),(16,s0 0x692a619121124),(17,z234)]),(13,.b [(11,z253),(16,s0 0x698a611921184),(17,z31)]),(16,.b [(11,z253),(13,z9),(17,.b [])]),(17,.b [(11,z253),(13,z31),(16,.b [])])]),(16,.b [(11,.b [(13,s2 0x292a119124524),(15,s0 0x9626619212118),(17,s0 0x9226199212518)]),(13,.b [(11,s2 0x298a111924584),(15,z9),(17,z31)]),(15,.b [(11,s0 0x9406626492198),(13,z9),(17,.b [])]),(17,.b [(11,s0 0x9006266492598),(13,z31),(15,.b [])])])]),(11,z63),(13,z47),(15,z85),(16,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,.b [(13,s0 0x698a612461184),(17,s0 0x9546489892188)]),(13,s2 0x58a486446184),(17,s2 0x52a624446124)])]),(17,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,s0 0x298a246464584),(13,s1 0x806619889198),(16,z213)]),(16,.b [(11,.b [(13,s0 0x9146261892588),(15,s0 0x9146249892588)]),(13,s2 0x18a246446584),(15,z213)])])]),(15,.b [(6,.b [(11,.b [(13,s0 0x2a26664491118),(14,s0 0x158a649862184),(16,s0 0x158a619862184),(17,z555)]),(13,z136),(14,z173),(16,z453),(17,.b [(11,s0 0x2406266492598),(13,s1 0x2146621886188),(14,.b [(13,z368),(16,s0 0x418a619926184)]),(16,.b [(13,z368),(14,s0 0x418a649926184)])])]),(7,.b [(9,z2),(11,z25),(13,z10),(14,s2 0x52a461112124),(16,z177)]),(8,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,s0 0x158a649862184),(13,z68),(16,.b [(13,z9),(17,s0 0x518a219922584)]),(17,.b [(13,s0 0x9226264612518),(16,s0 0x518a219922584)])]),(16,.b [(11,s0 0x158a619862184),(13,z68),(14,z122),(17,.b [(13,s0 0x9226264612518),(14,s0 0x518a249922584)])])]),(9,.b [(11,z25),(13,s0 0xa26664619118),(14,s0 0x58a649926184),(16,s0 0x58a619926184)]),(11,z63),(13,z47),(14,z112),(16,z58),(17,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,s0 0x298a246464584),(13,s1 0x2a26491221118),(16,z213)]),(16,.b [(11,s2 0x1226191212518),(13,s1 0x2a26461221118),(14,z213)])])]),(16,.b [(6,.b [(11,.b [(13,s0 0x2a26664491118),(14,.b [(13,z368),(15,z179),(17,s0 0x8626199218518)]),(15,z290),(17,z383)]),(13,z136),(14,.b [(11,.b [(13,z460),(15,z247),(17,z66)]),(13,.b [(15,z179),(17,z303)]),(15,.b [(13,z9),(17,z434)]),(17,.b [(13,z303),(15,z434)])]),(15,.b [(11,s0 0x2546626492188),(13,s1 0xa26249224518),(14,.b [(13,z9),(17,s0 0xa546486612188)]),(17,.b [(13,z368),(14,s0 0xa546486612188)])]),(17,z155)]),(7,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,z124),(13,z458),(15,z154),(17,s2 0x192a244448524)]),(15,z177)]),(8,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,z459),(13,z68),(15,z307),(17,z48)]),(15,.b [(11,s1 0x2a26248484518),(13,z68),(14,.b [(13,z9),(17,z27)]),(17,z48)])]),(9,.b [(11,z25),(13,s0 0xa26664619118),(14,.b [(11,.b [(13,s0 0x9626661212118),(15,s0 0x9626649212118),(17,s0 0x9226199212518)]),(13,.b [(11,s0 0x9406662492198),(15,z9),(17,s0 0x9226198612518)]),(15,.b [(11,s0 0xa806646491198),(13,z9),(17,z18)]),(17,.b [(11,s0 0x9006266492598),(13,s0 0x6946492621188),(15,z18)])]),(15,z547)]),(11,z63),(13,z47),(14,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,s2 0x1226191212518),(13,.b [(11,s0 0x9546622492188),(17,s1 0x8546489886188)]),(17,s2 0x112a261112524)])]),(15,z86),(17,z99)]),(17,.b [(6,.b [(11,.b [(13,s0 0x2a26664491118),(14,.b [(13,z368),(15,s1 0x8226618619118),(16,z218)]),(15,.b [(13,z368),(14,s1 0x2a26618491118),(16,z218)]),(16,s0 0x158a499862184)]),(13,s1 0xa26621221118),(14,.b [(11,.b [(13,z460),(15,z247),(16,z218)]),(13,.b [(15,s0 0xaa26644611118),(16,z218)]),(15,.b [(13,z368),(16,z218)]),(16,.b [(13,z303),(15,z466)])]),(15,.b [(11,.b [(13,z460),(14,s0 0x5a26649221118),(16,z218)]),(13,.b [(14,s0 0x5a26648621118),(16,z218)]),(14,.b [(13,z368),(16,z218)]),(16,.b [(13,z368),(14,z466)])]),(16,z155)]),(7,.b [(9,s0 0x98a199918584),(11,z493),(13,z10),(14,.b [(11,z369),(13,s1 0x2406621886198),(15,.b [(13,s0 0x898a191918584),(16,z302)]),(16,.b [(13,z303),(15,z302)])]),(15,.b [(11,z369),(13,s1 0x2406621886198),(14,.b [(13,z301),(16,z466)]),(16,.b [(13,s0 0x5a26618621118),(14,z466)])]),(16,s2 0x52a611112124)]),(8,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,z369),(13,z68),(15,.b [(13,s0 0xaa26644611118),(16,z466)]),(16,z48)]),(15,.b [(11,z369),(13,z68),(14,.b [(13,z31),(16,z466)]),(16,z48)]),(16,.b [(11,z369),(13,z68),(14,.b [(13,z31),(15,s0 0x518a189922584)]),(15,.b [(13,s0 0x9626624612118),(14,s0 0x518a189922584)])])]),(9,s0 0x18a199926584),(11,s0 0x18a199866584),(13,z334),(14,.b [(9,z2),(11,z25),(13,z10),(15,.b [(11,s0 0x1946249898588),(13,s1 0x2a26611221118),(16,z362)]),(16,.b [(11,s2 0x1626611212118),(13,.b [(11,s0 0x698a461861184),(15,s1 0x8146249886588)]),(15,z362)])]),(15,.b [(9,z2),(11,z25),(13,z10),(14,.b [(11,s0 0x298a186464584),(13,s1 0x2a26611221118),(16,z362)]),(16,.b [(11,s0 0x298a126464584),(13,z310),(14,s2 0x52a624446124)])]),(16,z78)])]
def t_10_13 : PNode := .b [(6,.b [(7,s2 0x12a111112524),(8,.b [(11,z231),(12,s1 0x226221886518),(14,s1 0x226224886518),(15,.b [(12,s1 0x52a221862524),(14,z163),(16,z164),(17,z465)]),(16,.b [(12,s1 0x52a221862524),(14,s1 0x52a224862524),(15,z11),(17,z465)]),(17,.b [(12,s0 0x152a264922524),(14,s0 0x152a261922524),(15,.b [(14,s0 0x618a649849184),(16,s0 0x618a619849184)]),(16,s0 0x198a499921184)])]),(9,s0 0x146666626188),(11,.b [(12,s2 0x12a111846524),(14,s2 0x546449212188),(15,.b [(12,.b [(14,s1 0x98a219864584),(16,z14),(17,s0 0x6226264486518)]),(14,s0 0x198a649861184),(16,z490),(17,.b [(12,s0 0x4146666226188),(14,s0 0xa12a191846524),(16,s0 0xa98a119844584)])]),(16,.b [(12,.b [(14,s1 0x152a224862524),(15,z14),(17,s0 0xa546499212188)]),(14,.b [(12,s0 0x4146666226188),(15,s0 0x918a649849184),(17,s0 0xa12a191846524)]),(15,z290),(17,z383)]),(17,z473)]),(12,s1 0x226221222518),(14,z418),(15,.b [(11,s2 0x626111212518),(12,.b [(11,s1 0x12a221926524),(14,s1 0x2226211886518),(16,s2 0x118a486449184),(17,s1 0x2146489886188)]),(14,z243),(16,z308),(17,.b [(11,s0 0x2406266492598),(12,.b [(14,z494),(16,s0 0x552a224922524)]),(14,s1 0x146626226188),(16,.b [(12,s0 0x552a224922524),(14,z494)])])]),(16,.b [(11,s2 0x626111212518),(12,.b [(11,s1 0x12a221926524),(14,.b [(15,s0 0x818a619919184),(17,z123)]),(15,z546),(17,s1 0x2146489886188)]),(14,.b [(11,s1 0x12a224926524),(12,.b [(15,s0 0x818a619919184),(17,z123)]),(15,z462),(17,s1 0x146626226188)]),(15,.b [(11,z490),(12,.b [(14,s1 0x98a219864584),(17,z123)]),(14,z462),(17,.b [(12,s0 0x552a224922524),(14,s0 0x552a221922524)])]),(17,s2 0x52a211112524)]),(17,.b [(11,z185),(12,.b [(11,s0 0x152a264862524),(14,.b [(15,s0 0xa52a244912524),(16,s1 0x2626184892518)]),(15,.b [(14,s0 0x412a261926524),(16,s0 0x552a224922524)]),(16,s1 0x2226121886518)]),(14,.b [(11,s0 0x152a261862524),(12,.b [(15,z542),(16,s1 0xa626121212518)]),(15,.b [(12,s0 0x412a264926524),(16,s0 0x552a221922524)]),(16,s1 0x2226124886518)]),(15,.b [(11,.b [(12,s0 0x412a264926524),(14,z165),(16,z127)]),(12,.b [(14,z165),(16,z127)]),(14,.b [(12,s0 0x412a264926524),(16,z127)]),(16,.b [(12,s0 0x412a264926524),(14,z165)])]),(16,z108)])]),(7,.b [(6,z448),(8,z353),(9,.b [(11,z25),(12,s0 0x52a664926124),(14,s0 0x52a661926124),(15,.b [(11,z267),(12,s2 0x198a446121184),(14,z163),(16,z164),(17,z35)]),(16,.b [(11,z267),(12,s2 0x198a446121184),(14,z147),(15,z11),(17,z35)])]),(11,.b [(9,z2),(12,s0 0x52a664866124),(14,s0 0x52a661866124),(15,.b [(12,s2 0x192a444849124),(14,s0 0x198a649861184),(16,z490),(17,s0 0x2146199892588)]),(16,.b [(12,s2 0x192a444849124),(14,s2 0x946119218588),(15,z290),(17,s0 0x2146199892588)])]),(12,z71),(14,z72),(15,.b [(9,z2),(11,z25),(12,.b [(11,s1 0x12a221926524),(14,s1 0x2226211886518),(16,s2 0x192a484449124),(17,.b [(14,s0 0xa146186612588),(16,s0 0x452a624926124)])]),(14,z6),(16,z308)]),(16,.b [(9,z2),(11,z25),(12,.b [(11,s1 0x12a221926524),(14,.b [(15,s0 0x452a624926124),(17,s0 0x8a26464619118)]),(15,z546),(17,s1 0x2226121886518)]),(14,z6),(15,s2 0x52a484446124)]),(17,.b [(9,z191),(11,z185),(12,.b [(11,z64),(14,s1 0x2626484886118),(15,.b [(14,s0 0x412a261926524),(16,z18)]),(16,s1 0x2226121886518)]),(14,z6),(15,.b [(11,z64),(12,.b [(14,z165),(16,z127)]),(14,s1 0x2626484886118),(16,.b [(12,s0 0x412a264926524),(14,z165)])]),(16,z108)])]),(8,.b [(6,.b [(11,s2 0x226444619118),(12,s1 0xa26221224518),(14,s1 0x6226226598),(15,.b [(12,s0 0x112a664926124),(14,s0 0x112a661926124),(16,z11),(17,z465)]),(16,.b [(12,s0 0x112a664926124),(14,s0 0x112a661926124),(15,z436),(17,s0 0x258a499912184)]),(17,.b [(12,s0 0x112a664926124),(14,s0 0x112a661926124),(15,.b [(14,s0 0x618a649846184),(16,s0 0x618a619846184)]),(16,s2 0x12a644466124)])]),(7,s2 0x12a111118524),(9,s2 0x12a111124524),(11,.b [(9,z2),(12,s0 0x52a664866124),(14,s0 0x52a661866124),(15,.b [(12,s2 0x806446619198),(14,.b [(12,s0 0x6946646221188),(16,s0 0x4946619889188),(17,s0 0x818a199846584)]),(16,.b [(12,z14),(14,z253),(17,s0 0x818a199846584)]),(17,.b [(12,z421),(14,z253),(16,s0 0xa98a119844584)])]),(16,.b [(12,s2 0x806446619198),(14,.b [(12,s2 0x292a111864524),(15,s0 0x858a619846184),(17,s0 0x818a199846584)]),(15,.b [(12,z14),(14,s1 0x12a264866524),(17,s0 0x818a199846584)]),(17,.b [(12,z421),(14,s1 0x52a624866124),(15,s0 0x858a619846184)])])]),(12,z71),(14,z72),(15,.b [(9,z2),(11,z25),(12,.b [(11,s1 0x12a221926524),(14,s1 0x2a26211224518),(16,z310),(17,z265)]),(14,z6),(16,.b [(11,z267),(12,z310),(14,z462),(17,.b [(12,s0 0x452a624926124),(14,s0 0x452a621926124)])])]),(16,.b [(9,z2),(11,z25),(12,.b [(11,s1 0x12a221926524),(14,.b [(15,s0 0x452a624926124),(17,s0 0x8a26464619118)]),(15,s1 0x2806249224598),(17,z265)]),(14,z6),(15,.b [(11,z267),(12,s1 0x2806249224598),(14,z462),(17,s2 0x92a611119124)])]),(17,.b [(9,z2),(11,z25),(12,.b [(11,s0 0x292a264464524),(14,z552),(15,.b [(14,s0 0x412a261926524),(16,z18)]),(16,s1 0x2a26121224518)]),(14,z6),(15,.b [(11,z267),(12,.b [(14,s0 0x412a261926524),(16,z49)]),(14,z552),(16,s2 0x192a211118524)]),(16,.b [(11,z267),(12,s1 0x2a26121224518),(14,z552),(15,.b [(12,s0 0x412a264926524),(14,s0 0x412a261926524)])])])]),(9,s2 0x26444491118),(11,s2 0x26444611118),(12,.b [(6,s1 0x226221888518),(7,.b [(9,z2),(11,z25),(14,z6),(15,.b [(11,z259),(14,s1 0x2a26211884518),(16,.b [(14,s0 0x552a621922124),(17,z27)]),(17,s1 0x2406489886198)]),(16,.b [(11,z259),(14,z365),(15,z546),(17,s1 0x2a26121884518)])]),(8,.b [(9,z2),(11,z25),(14,z6),(15,.b [(11,s2 0x192a111848524),(14,s1 0x2a26211884518),(16,z551),(17,s1 0x626621886118)]),(16,.b [(11,s2 0x192a111848524),(14,.b [(15,s0 0x552a621922124),(17,s0 0x512a261922524)]),(15,z551),(17,s1 0x626621886118)])]),(9,s2 0x6446491198),(11,z159),(14,z72),(15,.b [(9,z2),(11,z25),(14,z6),(16,.b [(11,s2 0x1146186212588),(14,s2 0x118a189112584),(17,.b [(11,s0 0x9006266492598),(14,s1 0x546626226188)])])]),(16,.b [(9,z2),(11,z25),(14,z6),(15,z411)]),(17,.b [(9,z2),(11,z25),(14,z6),(15,.b [(11,.b [(14,s0 0x512a261862524),(16,s1 0x298a249124584)]),(14,s1 0x806619889198),(16,s1 0x806649889198)]),(16,s1 0xa26121888518)])]),(14,.b [(6,s1 0x226224888518),(7,.b [(9,z2),(11,z25),(12,z549),(15,.b [(11,.b [(12,.b []),(16,z49),(17,z234)]),(12,.b [(16,z312),(17,z556)]),(16,z462),(17,z552)]),(16,.b [(11,.b [(12,.b []),(15,z49),(17,z27)]),(12,.b [(15,z312),(17,z556)]),(15,z462),(17,s1 0x2a26124884518)])]),(8,.b [(9,z2),(11,z25),(12,.b [(11,s0 0x152a664862124),(15,s1 0x2806219224598),(16,.b [(15,z312),(17,s0 0xaa26464611118)]),(17,z265)]),(15,.b [(11,s0 0x298a646461184),(12,s1 0x2806219224598),(16,s1 0x226264886518),(17,s1 0x626624886118)]),(16,.b [(11,s2 0x1806119218598),(12,z68),(15,s1 0x226264886518),(17,s1 0x626624886118)])]),(9,.b [(11,z25),(12,s0 0x52a664926124),(15,.b [(11,.b [(12,s0 0x698a646121184),(16,s1 0x298a246124584),(17,z234)]),(12,.b [(11,z253),(16,z312),(17,z556)]),(16,.b [(11,z253),(12,z312),(17,.b [])]),(17,.b [(11,z253),(12,z556),(16,.b [])])]),(16,.b [(11,.b [(12,s2 0x698a446121184),(15,s0 0x9406619892198),(17,s0 0x9006199892598)]),(12,.b [(11,s2 0x4946449889188),(15,z312),(17,z556)]),(15,.b [(11,s0 0x9406626492198),(12,z312),(17,.b [])]),(17,.b [(11,s0 0x9006266492598),(12,z556),(15,.b [])])])]),(11,s2 0x146449211188),(12,z71),(15,z85),(16,.b [(9,z2),(11,z25),(12,.b [(11,.b [(15,s0 0x552a624862124),(17,s0 0x9626464892118)]),(15,s2 0x158a486112184),(17,z265)]),(15,s1 0x6266222598)]),(17,z235)]),(15,.b [(6,.b [(11,.b [(12,s0 0x152a664862124),(14,s0 0x158a649862184),(16,s0 0x158a619862184),(17,z555)]),(12,z136),(14,s2 0x58a449112184),(16,z453),(17,.b [(11,s0 0x2406266492598),(12,.b [(14,s0 0x418a649926184),(16,s0 0x418a619926184)]),(14,s1 0x146626226188),(16,.b [(12,s0 0x412a664926124),(14,s0 0x418a649926184)])])]),(7,.b [(9,z2),(11,z25),(12,z549),(14,z6),(16,z177)]),(8,.b [(9,z2),(11,z25),(12,.b [(11,s0 0x152a664862124),(14,z122),(16,z551),(17,z265)]),(14,z6),(16,.b [(11,s0 0x158a619862184),(12,z551),(14,s1 0x226264886518),(17,.b [(12,z556),(14,s0 0x518a249922584)])])]),(9,.b [(11,z25),(12,s0 0x52a664926124),(14,s0 0x58a649926184),(16,s0 0x58a619926184)]),(11,.b [(9,z2),(12,s0 0x52a664866124),(14,s0 0x58a649866184),(16,s0 0x58a619866184)]),(12,z71),(14,z72),(16,z58),(17,.b [(9,z2),(11,z25),(12,.b [(11,s0 0x292a264464524),(14,s1 0x2a26491221118),(16,s1 0x2a26461221118)]),(14,z6),(16,.b [(11,s2 0x1226191212518),(12,s1 0xa26461889118),(14,s1 0xa26464889118)])])]),(16,.b [(6,.b [(11,.b [(12,s0 0x152a664862124),(14,s0 0x152a661862124),(15,z290),(17,z383)]),(12,z136),(14,s2 0x58a449112184),(15,.b [(11,s0 0x2546626492188),(12,.b [(14,s0 0x412a661926124),(17,z27)]),(14,s1 0x2a26244884518),(17,.b [(12,s0 0x412a664926124),(14,s0 0x412a661926124)])]),(17,z155)]),(7,.b [(9,z2),(11,z25),(12,z549),(14,z6),(15,z177)]),(8,.b [(9,z2),(11,z25),(12,.b [(11,s0 0x152a664862124),(14,.b [(15,s0 0xaa26644611118),(17,s0 0x512a261922524)]),(15,z551),(17,z265)]),(14,z6),(15,.b [(11,s2 0x1226191212518),(12,z551),(14,s1 0x226264886518),(17,z48)])]),(9,.b [(11,z25),(12,s0 0x52a664926124),(14,s0 0x52a661926124),(15,z547)]),(11,.b [(9,z2),(12,s0 0x52a664866124),(14,s0 0x52a661866124),(15,s0 0x946619899188)]),(12,z71),(14,z72),(15,z86),(17,z99)]),(17,.b [(6,.b [(11,.b [(12,s0 0x152a664862124),(14,s0 0x152a661862124),(15,.b [(12,s0 0x412a664926124),(14,s0 0x412a661926124),(16,z218)]),(16,s0 0x158a499862184)]),(12,s1 0x226621889118),(14,s1 0x226624889118),(15,.b [(11,.b [(12,s0 0x412a664926124),(14,s0 0x412a661926124),(16,z218)]),(12,.b [(14,s0 0x412a661926124),(16,z218)]),(14,.b [(12,s0 0x412a664926124),(16,z218)]),(16,.b [(12,s0 0x412a664926124),(14,z466)])]),(16,z155)]),(7,.b [(9,s0 0x98a199918584),(11,z493),(12,s1 0xa26621221118),(14,z6),(15,.b [(11,z369),(12,.b [(14,s0 0x8946246618588),(16,s0 0x898a119918584)]),(14,z552),(16,.b [(12,z312),(14,z466)])]),(16,s2 0x52a611112124)]),(8,.b [(9,z2),(11,z25),(12,.b [(11,z369),(14,s1 0x626624886118),(15,.b [(14,s0 0x518a189922584),(16,z312)]),(16,z48)]),(14,z6),(15,.b [(11,z369),(12,s1 0x626621886118),(14,s1 0x626624886118),(16,z48)]),(16,.b [(11,z369),(12,s1 0x626621886118),(14,s1 0x626624886118),(15,.b [(12,z312),(14,s0 0x518a189922584)])])]),(9,s0 0x18a199926584),(11,s0 0x18a199866584),(12,z334),(14,z235),(15,.b [(9,z2),(11,z25),(12,.b [(11,s1 0x298a489121184),(14,s1 0x2a26611221118),(16,z310)]),(14,z6),(16,.b [(11,s0 0x298a126464584),(12,z310),(14,s2 0x118a189112584)])]),(16,z78)])]
def t_11_12 : PNode := .b [(6,s1 0x8a222488584),(7,.b [(6,z448),(8,z353),(9,.b [(10,s2 0x12a111186524),(13,z10),(14,.b [(13,s0 0x252a661186124),(15,s0 0x252a649186124),(16,.b [(13,s0 0x852a661126124),(15,s0 0x852a649126124),(17,s0 0x812a199126524)]),(17,s0 0x212a199186524)]),(15,.b [(13,.b [(14,s0 0x592a648489124),(16,s0 0x652a624486124),(17,s0 0x812a199126524)]),(14,s0 0x192a649189124),(16,s0 0x192a619189124),(17,s0 0x212a199186524)]),(16,.b [(13,.b [(14,s2 0x592a448489124),(15,s0 0x852a619126124),(17,s0 0x812a199126524)]),(14,.b [(13,s2 0x698a112484584),(15,s0 0x852a619126124),(17,s0 0x812a199126524)]),(15,s0 0x252a619186124),(17,s0 0x212a199186524)])]),(10,.b [(9,s2 0x52a444486124),(13,s0 0x92a664499124),(14,.b [(13,s0 0x2546661892188),(15,z286),(16,.b [(13,s2 0x298a446491184),(15,s2 0x612a124486524),(17,s2 0x92a644499124)]),(17,s0 0x2146199892588)]),(15,.b [(13,.b [(14,s0 0x592a648489124),(16,s0 0x652a624486124),(17,s0 0x612a264486524)]),(14,z286),(16,.b [(13,s0 0x592a618489124),(14,.b [(17,.k 31 5245960 43495888 86697826)]),(17,z495)]),(17,s0 0x2146199892588)]),(16,.b [(13,.b [(14,s2 0x592a448489124),(15,s0 0x652a624486124),(17,s0 0x612a264486524)]),(14,.b [(13,s2 0x298a446491184),(15,s2 0x612a184486524),(17,s2 0x612a244486524)]),(15,z290),(17,s0 0x298a466491184)])]),(13,z47),(14,.b [(9,.b [(13,s0 0x252a661186124),(15,s0 0x252a649186124),(16,.b [(13,s0 0x852a661126124),(15,s0 0x852a649126124),(17,s0 0x8006199866598)]),(17,s1 0x252a488486124)]),(10,s2 0x226111246518),(13,s0 0x92a661199124),(15,s0 0x92a649199124),(16,.b [(13,z257),(15,s1 0x212a248486524),(17,s1 0x298a122484584)])]),(15,.b [(9,.b [(13,z283),(14,s0 0x1a26649249118),(16,s0 0x1a26619249118),(17,s1 0x252a488486124)]),(10,s2 0x226111246518),(13,z10),(14,s0 0x626649266118),(16,s0 0x626619266118)]),(16,.b [(9,.b [(13,z283),(14,.b [(13,s0 0x9806661849198),(15,s0 0x852a619126124),(17,s0 0x852a499126124)]),(15,s0 0x252a619186124),(17,s0 0x252a499186124)]),(10,s2 0x226111246518),(13,z10),(14,.b [(13,s1 0x212a224486524),(15,s1 0x298a212484584),(17,s1 0x252a488486124)]),(15,s0 0x92a619199124)]),(17,z557)]),(8,.b [(6,.b [(10,z424),(13,s1 0xa26221224518),(14,.b [(13,s1 0x2626221218518),(15,s2 0x12a464466124),(16,.b [(13,s0 0x458a662492184),(15,s0 0x518a626486184),(17,z66)]),(17,s1 0x58a622492184)]),(15,.b [(13,s1 0x2626221218518),(14,s2 0x12a464466124),(16,s2 0x112a491126124),(17,s1 0x58a622492184)]),(16,.b [(13,s1 0x2626221218518),(14,.b [(13,s0 0x518a662486184),(15,z252),(17,z50)]),(15,s2 0x546491862188),(17,s1 0x58a622492184)]),(17,s0 0xa26199264518)]),(7,s2 0x12a111118524),(9,s2 0x12a111124524),(10,.b [(9,s0 0x58a666486184),(13,s0 0x92a664499124),(14,.b [(13,z507),(15,z286),(16,.b [(13,s0 0x458a662486184),(15,.b [(17,.k 31 5245960 43495888 86697826)]),(17,z152)]),(17,z130)]),(15,.b [(13,.b [(14,z253),(16,z118),(17,z152)]),(14,z286),(16,z170),(17,z130)]),(16,.b [(13,.b [(14,s2 0x192a118498524),(15,z118),(17,z152)]),(14,.b [(13,s2 0x298a446491184),(15,z118),(17,z152)]),(15,z170),(17,z130)])]),(13,z47),(14,.b [(9,s1 0x18a222492584),(10,.b [(13,z507),(15,s0 0x2946649861188),(16,.b [(13,s0 0x458a662486184),(15,s0 0x892a649119124),(17,s1 0x158a622492184)]),(17,z370)]),(13,s0 0x92a661199124),(15,s0 0x92a649199124),(16,.b [(10,s2 0x1a26111218518),(13,z257),(15,s1 0x18a262486584),(17,s1 0x58a622486184)])]),(15,.b [(9,s1 0x18a222492584),(10,.b [(13,s1 0x292a221124524),(14,s2 0x192a121118524),(16,z170),(17,z370)]),(13,z10),(14,s0 0x626649266118),(16,s0 0x626619266118)]),(16,.b [(9,s1 0x18a222492584),(10,.b [(13,s1 0x292a221124524),(14,.b [(13,s1 0x992a221118524),(15,z118),(17,s0 0x892a499119124)]),(15,z170),(17,z523)]),(13,z10),(14,.b [(10,s2 0x1a26111218518),(13,s1 0x18a226486584),(15,s1 0x298a212484584),(17,s1 0x58a622486184)]),(15,s0 0x92a619199124)]),(17,z557)]),(9,.b [(6,.b [(10,s2 0x52a444492124),(13,z136),(14,.b [(13,s0 0x252a661192124),(15,s0 0x252a649192124),(16,.b [(13,s0 0x812a664466124),(15,s2 0x252a461192124),(17,z66)]),(17,s1 0x252a488492124)]),(15,.b [(13,s1 0x2406221892598),(14,s0 0x1a26649261118),(16,s0 0x1a26619261118),(17,s1 0x252a488492124)]),(16,.b [(13,s1 0x2406221892598),(14,.b [(13,s0 0x812a664466124),(15,z252),(17,s0 0x8006199866598)]),(15,s0 0x252a619192124),(17,s0 0x252a499192124)]),(17,s0 0xa26199264518)]),(7,.b [(10,s1 0x98a222448584),(13,z10),(14,.b [(13,s0 0x252a661192124),(15,s0 0x252a649192124),(16,.b [(13,s0 0x8406661866198),(15,s0 0x8406649866198),(17,s0 0x8006199866598)]),(17,z157)]),(15,.b [(13,z458),(14,s0 0x1a26649261118),(16,s0 0x1a26619261118),(17,z157)]),(16,.b [(13,z458),(14,.b [(13,s2 0x92a119198524),(15,s0 0x8406619866198),(17,s0 0x8006199866598)]),(15,s0 0x252a619192124),(17,z157)])]),(8,z390),(10,z468),(13,z47),(14,.b [(10,s1 0x98a222448584),(13,s0 0x92a661199124),(15,s0 0x92a649199124),(16,.b [(10,.b [(13,s2 0x92a449199124),(15,s0 0x9406619892198),(17,s0 0x9006199892598)]),(13,.b [(15,s1 0x912a248492524),(17,s0 0xa92a461191124)]),(15,.b [(13,s0 0x952a621192124),(17,s0 0x912a189192524)]),(17,.b [(13,s0 0x912a261192524),(15,s0 0x912a249192524)])])]),(15,.b [(10,s1 0x98a222448584),(13,z10),(14,s0 0x626649266118),(16,s0 0x626619266118)]),(16,.b [(10,s1 0x98a222448584),(13,z10),(14,.b [(10,.b [(13,s0 0x9406661892198),(15,s0 0x9406649892198),(17,s0 0x9006199892598)]),(13,.b [(15,s0 0xa92a611191124),(17,s0 0xa92a491191124)]),(15,.b [(13,s0 0x952a621192124),(17,s0 0x952a489192124)]),(17,.b [(13,s0 0xa92a491191124),(15,s0 0x912a219192524)])]),(15,s0 0x92a619199124)]),(17,z557)]),(10,s2 0x26111244518),(13,.b [(6,.b [(10,.b [(14,s2 0x1226449249118),(15,.b [(14,s0 0x612a649186124),(16,s0 0x612a619186124),(17,s0 0x8626199218518)]),(16,.b [(14,s2 0x612a449186124),(15,s0 0x9226619249118),(17,s0 0x9226499249118)]),(17,z555)]),(14,s2 0x52a449112124),(15,.b [(14,s0 0x1a26649261118),(16,s0 0x1a26619261118),(17,.b [(14,.b [(16,.k 31 2627586 51234529 80966568)]),(16,s0 0x612a499186124)])]),(16,.b [(14,.b [(15,s0 0x9226649249118),(17,.b [(15,.k 31 2627586 51234529 80966568)])]),(15,s0 0x252a619192124),(17,s0 0x252a499192124)]),(17,s0 0xa26199264518)]),(7,.b [(9,.b [(14,s2 0x152a449122124),(15,.b [(14,s0 0x6a26649211118),(16,s0 0x6a26619211118),(17,z539)]),(16,.b [(14,s2 0x212a119192524),(15,s0 0x952a619122124),(17,s0 0x952a499122124)]),(17,z157)]),(10,.b [(14,z211),(15,.b [(14,s0 0x6406649886198),(16,s0 0x6406619886198),(17,z539)]),(16,.b [(14,s2 0x212a119192524),(15,s0 0x9806619849198),(17,z539)]),(17,z157)]),(14,s2 0x12a119112524),(15,.b [(14,s0 0x1a26649261118),(16,s0 0x1a26619261118),(17,z157)]),(16,.b [(14,z211),(15,s0 0x252a619192124),(17,z157)])]),(8,.b [(9,.b [(10,.b [(17,.b [])]),(14,s2 0x152a449122124),(15,.b [(14,s0 0x6a26649211118),(16,s0 0x6a26619211118),(17,s0 0x8006199866598)]),(16,.b [(14,s2 0x2a26119244518),(15,s0 0x952a619122124),(17,s0 0x952a499122124)]),(17,s0 0x2a26199244518)]),(10,.b [(14,s2 0x226119246518),(15,.b [(14,s0 0x692a649121124),(16,s0 0x692a619121124),(17,z268)]),(16,.b [(14,s2 0x692a449121124),(15,s0 0x9626619212118),(17,z268)]),(17,z370)]),(14,.b [(10,s2 0x226119246518),(15,.b [(16,s2 0x552a489122124),(17,z268)]),(16,.b [(15,s0 0x8626649246118),(17,z268)]),(17,.b [(15,s0 0x8626649246118),(16,s2 0x512a219122524)])]),(15,.b [(10,.b [(14,z371),(16,z372),(17,z268)]),(14,.b [(16,z372),(17,s0 0x592a249188524)]),(16,.b [(14,z371),(17,s0 0x592a219188524)]),(17,.b [(14,z371),(16,z372)])]),(16,.b [(10,.b [(14,s2 0x492a449189124),(15,s0 0x8626619246118),(17,z268)]),(14,.b [(15,s0 0x8626619246118),(17,z268)]),(15,.b [(14,s2 0x512a189122524),(17,z268)]),(17,.b [(14,s2 0x512a249122524),(15,s0 0x8626619246118)])])]),(9,.b [(10,.b [(14,s2 0x12a119186524),(15,.b [(14,s0 0x692a649121124),(16,s0 0x692a619121124),(17,z55)]),(16,.b [(14,s2 0x292a119124524),(15,s0 0x9626619212118),(17,z55)]),(17,s0 0x292a199124524)]),(14,.b [(10,s2 0x12a119186524),(15,.b [(16,s2 0x12a199126524),(17,z55)]),(16,.b [(15,z175),(17,z55)]),(17,.b [(15,z175),(16,s2 0x512a219122524)])]),(15,.b [(10,.b [(14,z371),(16,z372),(17,z55)]),(14,.b [(16,z372),(17,z55)]),(16,.b [(14,z371),(17,z55)]),(17,.b [(14,z371),(16,z372)])]),(16,.b [(10,.b [(14,s2 0x492a449189124),(15,z254),(17,z55)]),(14,.b [(15,z254),(17,z55)]),(15,.b [(14,s2 0x12a199126524),(17,z55)]),(17,.b [(14,s2 0x512a249122524),(15,z254)])])]),(10,.b [(9,.b [(14,.b [(15,.b []),(16,.b []),(17,.b [])]),(15,.b [(14,.b []),(16,.b [(17,.c 9 9 14 17)]),(17,.b [])]),(16,.b [(14,.b []),(15,.b [(17,.c 9 9 14 17)]),(17,.b [])]),(17,.b [(14,.b []),(15,.b []),(16,.b [])])]),(14,.b [(15,.b [(16,.b [(17,.c 9 9 6 14)]),(17,.b [(16,.c 9 9 6 14)])]),(16,.b [(15,.b [(17,.c 9 9 6 14)]),(17,.b [(15,.c 9 9 6 14)])]),(17,.b [(15,.b [(16,.c 9 9 6 14)]),(16,.b [(15,.c 9 9 6 14)])])]),(15,.b [(14,.b [(16,.b [(17,.c 9 9 6 15)]),(17,.b [(16,.c 9 9 6 15)])]),(16,.b [(14,.b [(17,.c 9 9 6 15)]),(17,.b [(14,.c 9 9 6 15)])]),(17,.b [(14,.b [(16,.c 9 9 6 15)]),(16,.b [(14,.c 9 9 6 15)])])]),(16,.b [(14,.b [(15,.b [(17,.c 9 9 6 16)]),(17,.b [(15,.c 9 9 6 16)])]),(15,.b [(14,.b [(17,.c 9 9 6 16)]),(17,.b [(14,.c 9 9 6 16)])]),(17,.b [(14,.b [(15,.c 9 9 6 16)]),(15,.b [(14,.c 9 9 6 16)])])])]),(14,z111),(15,.b [(9,.b [(10,.b [(14,s0 0x5626649222118),(16,s0 0x5626619222118),(17,s0 0x9006199892598)]),(14,.b [(16,s0 0x4a26619249118),(17,s0 0x912a189192524)]),(16,.b [(14,s0 0x4a26649249118),(17,s0 0x5226219262518)]),(17,.b [(14,s0 0x5226249262518),(16,s0 0x5226219262518)])]),(10,.b [(14,s2 0x226119246518),(16,.b [(14,.b [(17,.k 31 2627586 31679396 102092528)]),(17,s0 0x5226219262518)]),(17,z370)]),(14,s0 0x626649266118),(16,s0 0x626619266118)]),(16,.b [(9,.b [(10,.b [(14,s2 0x226119266518),(15,z254),(17,s0 0x852a499186124)]),(14,.b [(15,z254),(17,s0 0x852a499186124)]),(15,.b [(14,s2 0x52a499126124),(17,s0 0x852a499186124)]),(17,.b [(14,s2 0x52a619126124),(15,s0 0x912a219192524)])]),(10,.b [(14,s2 0x226119246518),(15,.b [(14,s0 0x6806649861198),(17,.b [(14,.k 31 2627586 31679396 102092528)])]),(17,z370)]),(14,.b [(10,s2 0x226119246518),(15,z537),(17,z199)]),(15,s0 0x92a619199124)]),(17,z557)]),(14,.b [(6,.b [(10,.b [(13,z467),(15,s0 0x258a646492184),(16,.b [(13,s2 0x258a446492184),(15,s0 0x9226619249118),(17,s0 0x9226499249118)]),(17,z555)]),(13,z136),(15,z173),(16,.b [(13,.b [(15,s1 0x8626219218518),(17,s1 0x252a624492124)]),(15,s0 0x252a619192124),(17,s0 0x252a499192124)]),(17,s0 0xa26199264518)]),(7,.b [(9,.b [(13,s1 0x212a224492524),(15,s1 0x218a212492584),(16,.b [(13,s1 0x912a224462524),(15,s0 0x952a619122124),(17,s0 0x952a499122124)]),(17,z157)]),(10,.b [(13,z467),(15,s0 0x258a646492184),(16,.b [(13,s1 0x992a224448524),(15,s0 0x9806619849198),(17,z539)]),(17,z157)]),(13,s1 0x92a224488524),(15,s1 0x98a212488584),(16,.b [(13,z458),(15,s0 0x252a619192124),(17,z157)])]),(8,.b [(9,.b [(10,.b [(16,.b []),(17,.b [])]),(13,s2 0x118a112462584),(15,s2 0x112a124462524),(16,.b [(13,s0 0x892a664449124),(15,s0 0x898a646449184),(17,s0 0x952a499122124)]),(17,s0 0x2a26199244518)]),(10,.b [(13,s0 0x292a664461124),(15,s0 0x298a646461184),(16,.b [(13,s0 0x892a664449124),(15,s0 0x898a646449184),(17,z268)]),(17,z370)]),(13,s1 0x92a224488524),(15,s1 0x98a212488584),(16,.b [(10,.b [(13,s2 0x598a112488584),(15,s0 0x8626619246118),(17,z268)]),(13,z68),(15,z122),(17,.b [(13,s2 0x118a246462584),(15,s0 0x8626619246118)])])]),(9,.b [(10,.b [(13,z525),(15,s2 0x52a464486124),(16,.b [(13,z373),(15,s0 0x858a646486184),(17,z55)]),(17,s0 0x292a199124524)]),(13,s1 0x92a224488524),(15,s1 0x98a212488584),(16,.b [(10,.b [(13,s2 0x598a112488584),(15,z254),(17,z55)]),(13,.b [(15,z254),(17,z55)]),(15,.b [(13,s1 0x812a264486524),(17,z55)]),(17,.b [(13,s1 0x852a624486124),(15,z254)])])]),(10,.b [(9,.b [(13,s2 0x118a112492584),(15,s2 0x112a124492524),(16,.b [(13,z373),(15,s0 0x858a646486184),(17,.b [])]),(17,.b [(13,s0 0x912a264492524),(15,s0 0x918a246492584),(16,.b [])])]),(13,s0 0x92a664499124),(15,s0 0x98a646499184),(16,.b [(13,.b [(15,s0 0x958a612492184),(17,s0 0x918a192492584)]),(15,.b [(13,s0 0x952a624492124),(17,s0 0x918a186492584)]),(17,.b [(13,s0 0x912a264492524),(15,s0 0x918a246492584)])])]),(13,z47),(15,z85),(16,.b [(9,.b [(10,.b [(13,s1 0x912a224492524),(15,z254),(17,s0 0x852a499186124)]),(13,.b [(15,z254),(17,s0 0x852a499186124)]),(15,.b [(13,s1 0x912a224492524),(17,s0 0x852a499186124)]),(17,.b [(13,s1 0x912a224492524),(15,s0 0x912a219192524)])]),(10,.b [(13,s2 0x226119246518),(15,.b [(13,s0 0x698a612461184),(17,s0 0x958a486492184)]),(17,z370)]),(13,s1 0x92a224488524),(15,s0 0x92a619199124)]),(17,z557)]),(15,.b [(6,.b [(10,.b [(13,z467),(14,s0 0x258a646492184),(16,s2 0x1226491249118),(17,z555)]),(13,z136),(14,z173),(16,z453),(17,s0 0xa26199264518)]),(7,.b [(9,.b [(13,z283),(14,s1 0x218a212492584),(16,s2 0x152a491122124),(17,z157)]),(10,.b [(13,z467),(14,s0 0x258a646492184),(16,z154),(17,z157)]),(13,z10),(14,s1 0x98a212488584),(16,z177)]),(8,.b [(9,.b [(10,.b [(16,.b [(17,.c 1 5 6 9)]),(17,.b [])]),(13,s2 0x118a112462584),(14,s2 0x152a461122124),(16,s2 0x152a491122124),(17,s0 0x2a26199244518)]),(10,.b [(13,s0 0x292a664461124),(14,s0 0x298a646461184),(16,s2 0x226191246518),(17,z370)]),(13,z10),(14,s1 0x98a212488584),(16,.b [(10,s2 0x226191246518),(13,z68),(14,z122),(17,.b [(13,s1 0x9226261212518),(14,s2 0x112a264462524)])])]),(9,.b [(10,.b [(13,z525),(14,s2 0x52a464486124),(16,s2 0x12a191186524),(17,s0 0x292a199124524)]),(13,z10),(14,s1 0x98a212488584),(16,.b [(10,s2 0x12a191186524),(13,.b [(14,s1 0x818a246486584),(17,z55)]),(14,.b [(13,s1 0x812a264486524),(17,z55)]),(17,.b [(13,s1 0x8546621886188),(14,s1 0x858a612486184)])])]),(10,.b [(9,.b [(13,s2 0x118a112492584),(14,s2 0x52a464486124),(16,.b [(13,z373),(14,s0 0x858a646486184),(17,.b [])]),(17,.b [(13,s0 0x912a264492524),(14,s0 0x918a246492584),(16,.b [])])]),(13,s0 0x92a664499124),(14,s0 0x98a646499184),(16,.b [(13,.b [(14,s0 0x958a612492184),(17,s0 0x912a198492524)]),(14,.b [(13,s0 0x9546621892188),(17,s0 0xa98a446491184)]),(17,.b [(13,s0 0x912a264492524),(14,s0 0x918a246492584)])])]),(13,z47),(14,z112),(16,z58),(17,z557)]),(16,.b [(6,.b [(10,.b [(13,z467),(14,.b [(13,s0 0x9226661249118),(15,s0 0x9226649249118),(17,s0 0x8626199218518)]),(15,z290),(17,s0 0x258a466492184)]),(13,z136),(14,.b [(13,s0 0x252a661192124),(15,s0 0x252a649192124),(17,.b [(13,s0 0x9626261248518),(15,s0 0x9626249248518)])]),(15,s2 0x146491846188),(17,s0 0xa26199264518)]),(7,.b [(9,.b [(13,z283),(14,.b [(13,s0 0x952a661122124),(15,s0 0x952a649122124),(17,z539)]),(15,s1 0x212a248492524),(17,z157)]),(10,.b [(13,z467),(14,.b [(13,s0 0x9806661849198),(15,s0 0x9806649849198),(17,z539)]),(15,z290),(17,s0 0x258a466492184)]),(13,z10),(14,.b [(13,s0 0x252a661192124),(15,s0 0x252a649192124),(17,z157)]),(15,s1 0x92a248488524)]),(8,.b [(9,.b [(10,.b [(17,.b [])]),(13,s2 0x118a112462584),(14,.b [(13,s0 0x952a661122124),(15,s0 0x952a649122124),(17,z264)]),(15,s2 0x112a184462524),(17,s0 0x2a26199244518)]),(10,.b [(13,s0 0x292a664461124),(14,.b [(13,s0 0x892a664449124),(15,s0 0x8946619849188),(17,z264)]),(15,s0 0x2946619861188),(17,s0 0x298a466461184)]),(13,z10),(14,.b [(10,.b [(13,s0 0x8626661246118),(15,s0 0x8626649246118),(17,z268)]),(13,z68),(15,z307),(17,z48)]),(15,s1 0x92a248488524)]),(9,.b [(10,.b [(13,z525),(14,.b [(13,z373),(15,s0 0x8546619886188),(17,z526)]),(15,s2 0x12a191186524),(17,s0 0x292a199124524)]),(13,z10),(14,.b [(10,.b [(13,z374),(15,z175),(17,z55)]),(13,.b [(15,z175),(17,z55)]),(15,.b [(13,z374),(17,z55)]),(17,.b [(13,z374),(15,z175)])]),(15,s1 0x92a248488524)]),(10,.b [(9,.b [(13,s2 0x118a112492584),(14,.b [(13,z373),(15,s0 0x8546619886188),(17,z526)]),(15,s2 0x112a184492524),(17,s2 0x112a244492524)]),(13,s0 0x92a664499124),(14,.b [(13,.b [(15,s0 0x952a648492124),(17,s0 0x958a462492184)]),(15,.b [(13,s0 0xa92a644491124),(17,s0 0x918a126492584)]),(17,.b [(13,s0 0x912a264492524),(15,s0 0xa98a446491184)])]),(15,s0 0x946619899188)]),(13,z47),(14,.b [(9,.b [(10,.b [(13,z374),(15,z175),(17,s0 0x9006199892598)]),(13,.b [(15,z175),(17,s0 0xaa26191244518)]),(15,.b [(13,z374),(17,s0 0x912a189192524)]),(17,.b [(13,s0 0x912a261192524),(15,s0 0x912a249192524)])]),(10,.b [(13,.b [(15,s0 0x952a648492124),(17,s0 0x958a462492184)]),(15,s2 0x226191246518),(17,z370)]),(13,s0 0x92a661199124),(15,s0 0x92a649199124)]),(15,z86),(17,z557)]),(17,.b [(6,.b [(10,.b [(13,z467),(14,.b [(13,s0 0x9226661249118),(15,s0 0x9226649249118),(16,s2 0x612a611186124)]),(15,.b [(13,s1 0x9226621249118),(14,s0 0x612a649186124),(16,s0 0x612a619186124)]),(16,s0 0x258a466492184)]),(13,s1 0xa26621221118),(14,.b [(13,s0 0x252a661192124),(15,s0 0x252a649192124),(16,.b [(13,.b [(15,.k 31 6422564 55635656 76528513)]),(15,s0 0x9226619249118)])]),(15,.b [(13,.b [(14,s0 0x612a661186124),(16,.b [(14,.k 31 6422564 55635656 76528513)])]),(14,s0 0x1a26649261118),(16,s0 0x1a26619261118)]),(16,z155)]),(7,.b [(9,.b [(13,z283),(14,.b [(13,s0 0x618a192492584),(15,s0 0x618a186492584),(16,s1 0x918a122462584)]),(15,.b [(13,s1 0x952a621122124),(14,s0 0x918a186462584),(16,s0 0x918a126462584)]),(16,s1 0x218a122492584)]),(10,.b [(13,z467),(14,.b [(13,s0 0x9946261848588),(15,s0 0x9946249848588),(16,s1 0x998a122448584)]),(15,.b [(13,s1 0x9946221848588),(14,s0 0x998a186448584),(16,s0 0x998a126448584)]),(16,s0 0x258a466492184)]),(13,z10),(14,.b [(13,s0 0x252a661192124),(15,s0 0x252a649192124),(16,s2 0x1946211848588)]),(15,.b [(13,s1 0x2406621886198),(14,s0 0x1a26649261118),(16,s0 0x1a26619261118)]),(16,s1 0x98a122488584)]),(8,.b [(9,.b [(10,.b [(16,.b [])]),(13,s1 0x2a26621211118),(14,.b [(13,s0 0x952a661122124),(15,s0 0x952a649122124),(16,z264)]),(15,.b [(13,s0 0x892a664449124),(14,s0 0x918a186462584),(16,s0 0x918a126462584)]),(16,s2 0x152a611122124)]),(10,.b [(13,s0 0x292a664461124),(14,.b [(13,s0 0x892a664449124),(15,s0 0x9946249848588),(16,z264)]),(15,.b [(13,s0 0x892a664449124),(14,s0 0x998a186448584),(16,z264)]),(16,s0 0x298a466461184)]),(13,z10),(14,.b [(10,.b [(13,s0 0x598a192488584),(15,s0 0x598a186488584),(16,s2 0x492a611189124)]),(13,s1 0x98a486489184),(15,s1 0x98a492489184),(16,z48)]),(15,.b [(10,.b [(13,s1 0x8626621246118),(14,z371),(16,z372)]),(13,z68),(14,s1 0x92a618489124),(16,s1 0x92a648489124)]),(16,s1 0x98a122488584)]),(9,.b [(10,.b [(13,s1 0x292a621121124),(14,.b [(13,z373),(15,s0 0x9626649212118),(16,z526)]),(15,.b [(13,z373),(14,s0 0x692a649121124),(16,z526)]),(16,s2 0x52a644486124)]),(13,z10),(14,.b [(10,.b [(13,s0 0x598a192488584),(15,s0 0x598a186488584),(16,s2 0x492a611189124)]),(13,s1 0x98a486489184),(15,s1 0x98a492489184),(16,.b [(13,z374),(15,z175)])]),(15,.b [(10,.b [(13,s1 0x852a621186124),(14,z371),(16,z372)]),(13,.b [(14,z371),(16,z372)]),(14,s1 0x92a618489124),(16,s1 0x92a648489124)]),(16,s1 0x98a122488584)]),(10,.b [(9,.b [(13,s2 0x118a112492584),(14,.b [(13,z373),(15,s0 0x9146249892588),(16,z526)]),(15,.b [(13,z373),(14,s0 0x918a186492584),(16,s0 0x918a126492584)]),(16,s2 0x52a644486124)]),(13,s0 0x92a664499124),(14,.b [(13,s0 0x198a192498584),(15,s0 0x198a186498584),(16,.b [(13,.b [(15,.k 31 5245960 56812388 76528065)]),(15,s0 0xa98a446491184)])]),(15,.b [(13,.b [(14,s0 0x918a192492584),(16,.b [(14,.k 31 5245960 56812388 76528065)])]),(14,s0 0x1946249898588),(16,s0 0x1946219898588)]),(16,s0 0x98a466499184)]),(13,z334),(14,.b [(9,.b [(10,.b [(13,z374),(15,z175),(16,s1 0x918a122492584)]),(13,.b [(15,z175),(16,s1 0x918a122492584)]),(15,.b [(13,z374),(16,s1 0x918a122492584)]),(16,.b [(13,z374),(15,z175)])]),(10,.b [(13,s0 0x2946261864588),(15,s0 0x2946249864588),(16,s2 0x1626611212118)]),(13,s0 0x92a661199124),(15,s0 0x92a649199124),(16,s1 0x98a122488584)]),(15,.b [(9,.b [(10,.b [(13,s1 0x852a621186124),(14,s0 0x918a186492584),(16,s0 0x918a126492584)]),(13,.b [(14,s0 0x4a26649249118),(16,s0 0x4a26619249118)]),(14,.b [(13,s1 0x852a624486124),(16,s0 0x4a26619249118)]),(16,.b [(13,s1 0x9146221892588),(14,s0 0x4a26649249118)])]),(10,.b [(13,s1 0x292a621121124),(14,s0 0x298a186464584),(16,s0 0x298a126464584)]),(13,z10),(14,s0 0x626649266118),(16,s0 0x626619266118)]),(16,z78)])]
theorem ok_6_7 : checkNode 0 12 [(0,5),(1,6),(4,7)] [2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] t_6_7 = true := by decide +kernel
theorem ok_6_8 : checkNode 0 12 [(0,5),(1,6),(4,8)] [2, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17] t_6_8 = true := by decide +kernel
theorem ok_6_9 : checkNode 0 12 [(0,5),(1,6),(4,9)] [2, 3, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] t_6_9 = true := by decide +kernel
theorem ok_6_10 : checkNode 0 12 [(0,5),(1,6),(4,10)] [2, 3, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17] t_6_10 = true := by decide +kernel
theorem ok_6_11 : checkNode 0 12 [(0,5),(1,6),(4,11)] [2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17] t_6_11 = true := by decide +kernel
theorem ok_6_12 : checkNode 0 12 [(0,5),(1,6),(4,12)] [2, 3, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17] t_6_12 = true := by decide +kernel
theorem ok_6_13 : checkNode 0 12 [(0,5),(1,6),(4,13)] [2, 3, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] t_6_13 = true := by decide +kernel
theorem ok_6_14 : checkNode 0 12 [(0,5),(1,6),(4,14)] [2, 3, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] t_6_14 = true := by decide +kernel
theorem ok_6_15 : checkNode 0 12 [(0,5),(1,6),(4,15)] [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] t_6_15 = true := by decide +kernel
theorem ok_6_16 : checkNode 0 12 [(0,5),(1,6),(4,16)] [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] t_6_16 = true := by decide +kernel
theorem ok_6_17 : checkNode 0 12 [(0,5),(1,6),(4,17)] [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] t_6_17 = true := by decide +kernel
theorem ok_7_8 : checkNode 0 12 [(0,5),(1,7),(4,8)] [2, 3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17] t_7_8 = true := by decide +kernel
theorem ok_7_9 : checkNode 0 12 [(0,5),(1,7),(4,9)] [2, 3, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17] t_7_9 = true := by decide +kernel
theorem ok_7_10 : checkNode 0 12 [(0,5),(1,7),(4,10)] [2, 3, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17] t_7_10 = true := by decide +kernel
theorem ok_7_11 : checkNode 0 12 [(0,5),(1,7),(4,11)] [2, 3, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17] t_7_11 = true := by decide +kernel
theorem ok_7_12 : checkNode 0 12 [(0,5),(1,7),(4,12)] [2, 3, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17] t_7_12 = true := by decide +kernel
theorem ok_7_13 : checkNode 0 12 [(0,5),(1,7),(4,13)] [2, 3, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17] t_7_13 = true := by decide +kernel
theorem ok_7_14 : checkNode 0 12 [(0,5),(1,7),(4,14)] [2, 3, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17] t_7_14 = true := by decide +kernel
theorem ok_7_15 : checkNode 0 12 [(0,5),(1,7),(4,15)] [2, 3, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17] t_7_15 = true := by decide +kernel
theorem ok_7_16 : checkNode 0 12 [(0,5),(1,7),(4,16)] [2, 3, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17] t_7_16 = true := by decide +kernel
theorem ok_8_9 : checkNode 0 12 [(0,5),(1,8),(4,9)] [2, 3, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17] t_8_9 = true := by decide +kernel
theorem ok_8_10 : checkNode 0 12 [(0,5),(1,8),(4,10)] [2, 3, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17] t_8_10 = true := by decide +kernel
theorem ok_8_11 : checkNode 0 12 [(0,5),(1,8),(4,11)] [2, 3, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17] t_8_11 = true := by decide +kernel
theorem ok_8_12 : checkNode 0 12 [(0,5),(1,8),(4,12)] [2, 3, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17] t_8_12 = true := by decide +kernel
theorem ok_8_13 : checkNode 0 12 [(0,5),(1,8),(4,13)] [2, 3, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17] t_8_13 = true := by decide +kernel
theorem ok_8_14 : checkNode 0 12 [(0,5),(1,8),(4,14)] [2, 3, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17] t_8_14 = true := by decide +kernel
theorem ok_8_15 : checkNode 0 12 [(0,5),(1,8),(4,15)] [2, 3, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17] t_8_15 = true := by decide +kernel
theorem ok_9_10 : checkNode 0 12 [(0,5),(1,9),(4,10)] [2, 3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] t_9_10 = true := by decide +kernel
theorem ok_9_11 : checkNode 0 12 [(0,5),(1,9),(4,11)] [2, 3, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17] t_9_11 = true := by decide +kernel
theorem ok_9_12 : checkNode 0 12 [(0,5),(1,9),(4,12)] [2, 3, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17] t_9_12 = true := by decide +kernel
theorem ok_9_13 : checkNode 0 12 [(0,5),(1,9),(4,13)] [2, 3, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17] t_9_13 = true := by decide +kernel
theorem ok_9_14 : checkNode 0 12 [(0,5),(1,9),(4,14)] [2, 3, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17] t_9_14 = true := by decide +kernel
theorem ok_10_11 : checkNode 0 12 [(0,5),(1,10),(4,11)] [2, 3, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17] t_10_11 = true := by decide +kernel
theorem ok_10_12 : checkNode 0 12 [(0,5),(1,10),(4,12)] [2, 3, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17] t_10_12 = true := by decide +kernel
theorem ok_10_13 : checkNode 0 12 [(0,5),(1,10),(4,13)] [2, 3, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17] t_10_13 = true := by decide +kernel
theorem ok_11_12 : checkNode 0 12 [(0,5),(1,11),(4,12)] [2, 3, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] t_11_12 = true := by decide +kernel

end Bridge

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G F _ mate rs hCycle hd hu hF hm hn hsep hG htri hcub hc hNp hLen
  obtain ⟨gm, hm0, hm1_ge, hm1_le, hdist⟩ :=
    normalize_5_13 G F mate rs hCycle hd hu hF hm hn hsep hG htri hcub hLen
  obtain ⟨hm4_ge, hm4_le, hne14⟩ := gm_m4_bounds gm hm0
  generalize hw1_eq : gm.m 1 = w1
  generalize hw4_eq : gm.m 4 = w4
  rw [hw1_eq] at hm1_ge hm1_le hdist hne14
  rw [hw4_eq] at hm4_ge hm4_le hdist hne14
  have hvp := validPair_of_bounds w1 w4 hm1_ge hm1_le hm4_ge hm4_le hne14 hdist
  rcases hvp with ⟨rfl, hw4a, hw4b⟩ | ⟨rfl, hw4a, hw4b⟩ | ⟨rfl, hw4a, hw4b⟩ |
      ⟨rfl, hw4a, hw4b⟩ | ⟨rfl, hw4a, hw4b⟩ | ⟨rfl, rfl⟩
  · have hcases : w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 ∨ w4 = 12 ∨ w4 = 13 ∨ w4 = 14 ∨ w4 = 15 ∨ w4 = 16 ∨ w4 = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact close_case gm hc hNp 6 7 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_7
    · exact close_case gm hc hNp 6 8 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_8
    · exact close_case gm hc hNp 6 9 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_9
    · exact close_case gm hc hNp 6 10 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_10
    · exact close_case gm hc hNp 6 11 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_11
    · exact close_case gm hc hNp 6 12 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_12
    · exact close_case gm hc hNp 6 13 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_13
    · exact close_case gm hc hNp 6 14 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_14
    · exact close_case gm hc hNp 6 15 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_15
    · exact close_case gm hc hNp 6 16 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_16
    · exact close_case gm hc hNp 6 17 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_6_17
  · have hcases : w4 = 8 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 ∨ w4 = 12 ∨ w4 = 13 ∨ w4 = 14 ∨ w4 = 15 ∨ w4 = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact close_case gm hc hNp 7 8 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_8
    · exact close_case gm hc hNp 7 9 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_9
    · exact close_case gm hc hNp 7 10 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_10
    · exact close_case gm hc hNp 7 11 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_11
    · exact close_case gm hc hNp 7 12 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_12
    · exact close_case gm hc hNp 7 13 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_13
    · exact close_case gm hc hNp 7 14 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_14
    · exact close_case gm hc hNp 7 15 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_15
    · exact close_case gm hc hNp 7 16 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_7_16
  · have hcases : w4 = 9 ∨ w4 = 10 ∨ w4 = 11 ∨ w4 = 12 ∨ w4 = 13 ∨ w4 = 14 ∨ w4 = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact close_case gm hc hNp 8 9 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_8_9
    · exact close_case gm hc hNp 8 10 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_8_10
    · exact close_case gm hc hNp 8 11 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_8_11
    · exact close_case gm hc hNp 8 12 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_8_12
    · exact close_case gm hc hNp 8 13 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_8_13
    · exact close_case gm hc hNp 8 14 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_8_14
    · exact close_case gm hc hNp 8 15 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_8_15
  · have hcases : w4 = 10 ∨ w4 = 11 ∨ w4 = 12 ∨ w4 = 13 ∨ w4 = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact close_case gm hc hNp 9 10 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_9_10
    · exact close_case gm hc hNp 9 11 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_9_11
    · exact close_case gm hc hNp 9 12 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_9_12
    · exact close_case gm hc hNp 9 13 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_9_13
    · exact close_case gm hc hNp 9 14 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_9_14
  · have hcases : w4 = 11 ∨ w4 = 12 ∨ w4 = 13 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact close_case gm hc hNp 10 11 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_10_11
    · exact close_case gm hc hNp 10 12 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_10_12
    · exact close_case gm hc hNp 10 13 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_10_13
  · exact close_case gm hc hNp 11 12 hm0 hw1_eq hw4_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ok_11_12
