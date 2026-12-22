import OMAStatements.S_oeis_a333603

open OMA.S_oeis_a333603

namespace OMA.P_oeis_a333603

def rows : List Row := [0, 1, 2, 3, 4, 5, 6]

lemma mem_rows (r : Row) : r ∈ rows := by
  fin_cases r <;> simp [rows]

def allFin64 (P : Vertical → Bool) : Bool :=
  go 64 (Nat.le_refl 64)
where
  go : (n : ℕ) → n ≤ 64 → Bool
    | 0, _ => true
    | n + 1, h => P ⟨n, h⟩ && go n (Nat.le_of_succ_le h)

lemma allFin64_go_eq_true (P : Vertical → Bool) :
    ∀ (n : ℕ) (h : n ≤ 64), allFin64.go P n h = true ↔ ∀ (m : ℕ) (hm : m < n), P ⟨m, Nat.lt_of_lt_of_le hm h⟩ = true
  | 0, _ => by simp [allFin64.go]
  | n + 1, h => by
    simp only [allFin64.go, Bool.and_eq_true, allFin64_go_eq_true P n (Nat.le_of_succ_le h)]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact h2 m hlt
      · exact h1
    · intro hall
      exact ⟨hall n (Nat.lt_succ_self n), fun m hm => hall m (Nat.lt_succ_of_lt hm)⟩

lemma allFin64_eq_true (P : Vertical → Bool) :
    allFin64 P = true ↔ ∀ v : Vertical, P v = true := by
  rw [allFin64, allFin64_go_eq_true]
  constructor
  · intro h ⟨m, hm⟩
    exact h m hm
  · intro h m hm
    exact h ⟨m, hm⟩

def vdeg (v : Vertical) (r : Row) : ℕ :=
  (if r.val > 0 ∧ v.val.testBit (r.val - 1) then 1 else 0) +
  (if r.val < 6 ∧ v.val.testBit r.val then 1 else 0)

lemma card_verticalEdge_eq_vdeg (v : Vertical) (r : Row) :
    (Finset.univ.filter (verticalEdge v r)).card = vdeg v r := by
  have h : ∀ (r : Row) (v : Vertical), (Finset.univ.filter (verticalEdge v r)).card = vdeg v r := by
    decide
  exact h r v

def validV (p : Row → Bool) (v : Vertical) : Bool :=
  rows.all fun r =>
    let d := (p r).toNat + vdeg v r
    d == 1 || d == 2

def horizOf (p : Row → Bool) (v : Vertical) : Horizontal :=
  fun r => (p r).toNat + vdeg v r == 1

lemma localDegree_iff (p : Row → Bool) (v : Vertical) (h : Horizontal) :
    localDegree p v h ↔ validV p v = true ∧ h = horizOf p v := by
  unfold localDegree validV horizOf
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, maskBit, card_verticalEdge_eq_vdeg]
  constructor
  · intro hdeg
    refine ⟨fun r _ => ?_, funext fun r => ?_⟩
    · have hr := hdeg r
      cases hr' : h r <;> simp [hr'] at hr <;> omega
    · have hr := hdeg r
      cases hr' : h r <;> simp [hr'] at hr ⊢ <;> omega
  · rintro ⟨hv, rfl⟩ r
    have hr := hv r (mem_rows r)
    rcases hr with h1 | h2
    · simp [h1]
    · simp [h2]

def pairEdgeB (s : State) (r u : Row) : Bool :=
  s.any fun (a, b) => (a == r && b == u) || (a == u && b == r)

lemma pairEdgeB_eq_true (s : State) (r u : Row) :
    pairEdgeB s r u = true ↔ pairEdge s r u := by
  unfold pairEdgeB pairEdge
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact ⟨r, u, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨u, r, h, Or.inr ⟨rfl, rfl⟩⟩

lemma active_of_pairEdge (s : State) (r u : Row) (h : pairEdge s r u) :
    active s r = true ∧ active s u = true := by
  unfold active
  simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.exists]
  rcases h with h | h
  · exact ⟨⟨r, u, h, Or.inl rfl⟩, ⟨r, u, h, Or.inr rfl⟩⟩
  · exact ⟨⟨u, r, h, Or.inr rfl⟩, ⟨u, r, h, Or.inl rfl⟩⟩

def stepEdge (s : State) (v : Vertical) (r u : Row) : Prop :=
  pairEdge s r u ∨ verticalEdge v r u

lemma stepEdge_symm (s : State) (v : Vertical) {r u : Row} (h : stepEdge s v r u) :
    stepEdge s v u r := by
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

def hasEdgeB (s : State) (v : Vertical) (r u : Row) : Bool :=
  pairEdgeB s r u ||
  (r.val + 1 == u.val && v.val.testBit r.val) ||
  (u.val + 1 == r.val && v.val.testBit u.val)

lemma hasEdgeB_eq_true (s : State) (v : Vertical) (r u : Row) :
    hasEdgeB s v r u = true ↔ stepEdge s v r u := by
  unfold hasEdgeB stepEdge verticalEdge
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, pairEdgeB_eq_true]
  tauto

def minRow (a b : Row) : Row := if a.val ≤ b.val then a else b

def relaxVec (s : State) (v : Vertical) (f : List Row) : List Row :=
  rows.map fun r =>
    rows.foldl (fun acc u => if hasEdgeB s v r u then minRow acc (f.getD u.val u) else acc)
      (f.getD r.val r)

def compVec (s : State) (v : Vertical) : List Row :=
  (relaxVec s v)^[6] rows

def compAt (cv : List Row) (r : Row) : Row := cv.getD r.val r

lemma rows_getD (r : Row) : rows.getD r.val r = r := by
  fin_cases r <;> rfl

lemma relaxVec_getD (s : State) (v : Vertical) (f : List Row) (r : Row) :
    (relaxVec s v f).getD r.val r =
      rows.foldl (fun acc u => if hasEdgeB s v r u then minRow acc (f.getD u.val u) else acc)
        (f.getD r.val r) := by
  unfold relaxVec
  fin_cases r <;> rfl

lemma foldl_reach (s : State) (v : Vertical) (f : List Row)
    (hf : ∀ u : Row, Relation.ReflTransGen (stepEdge s v) (f.getD u.val u) u)
    (r : Row) :
    ∀ (l : List Row) (acc : Row),
      Relation.ReflTransGen (stepEdge s v) acc r →
      Relation.ReflTransGen (stepEdge s v)
        (l.foldl (fun acc u => if hasEdgeB s v r u then minRow acc (f.getD u.val u) else acc) acc) r
  | [], acc, hacc => hacc
  | u :: t, acc, hacc => by
    simp only [List.foldl_cons]
    apply foldl_reach s v f hf r t
    split_ifs with he
    · unfold minRow
      split_ifs
      · exact hacc
      · exact Relation.ReflTransGen.tail (hf u) (stepEdge_symm s v ((hasEdgeB_eq_true s v r u).mp he))
    · exact hacc

lemma compVec_reach (s : State) (v : Vertical) (r : Row) :
    Relation.ReflTransGen (stepEdge s v) (compAt (compVec s v) r) r := by
  suffices h : ∀ n (r : Row), Relation.ReflTransGen (stepEdge s v) (compAt ((relaxVec s v)^[n] rows) r) r from h 6 r
  intro n
  induction n with
  | zero =>
    intro r
    unfold compAt
    rw [Function.iterate_zero_apply, rows_getD]
  | succ n ih =>
    intro r
    rw [Function.iterate_succ_apply']
    unfold compAt
    rw [relaxVec_getD]
    exact foldl_reach s v ((relaxVec s v)^[n] rows) ih r rows (((relaxVec s v)^[n] rows).getD r.val r) (ih r)

lemma respects_stepEdge_iff (s : State) (v : Vertical) (p₀ : Row → Bool) :
    respects (stepEdge s v) p₀ ↔ respects (pairEdge s) p₀ ∧ respects (verticalEdge v) p₀ := by
  unfold respects stepEdge
  constructor
  · intro h
    exact ⟨fun r u hr => h r u (Or.inl hr), fun r u hr => h r u (Or.inr hr)⟩
  · rintro ⟨h1, h2⟩ r u (hr | hr)
    · exact h1 r u hr
    · exact h2 r u hr

lemma respects_compAt_eq (s : State) (v : Vertical) (p₀ : Row → Bool)
    (hp : respects (stepEdge s v) p₀) (r : Row) :
    p₀ (compAt (compVec s v) r) = p₀ r := by
  have aux : ∀ a b : Row, Relation.ReflTransGen (stepEdge s v) a b → p₀ a = p₀ b := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hp _ _ hab)
  exact aux _ _ (compVec_reach s v r)

def compClosedB (s : State) (v : Vertical) (cv : List Row) : Bool :=
  rows.all fun r => rows.all fun u => !hasEdgeB s v r u || compAt cv r == compAt cv u

def deadB (h : Horizontal) (cv : List Row) : Bool :=
  rows.any fun r₀ => rows.all fun r => !h r || compAt cv r != compAt cv r₀

def stepOkB (h : Horizontal) (cv : List Row) (s' : State) : Bool :=
  (rows.all fun r => active s' r == h r) &&
  (rows.all fun r => rows.any fun u => h u && compAt cv u == compAt cv r) &&
  (rows.all fun r => rows.all fun u => !pairEdgeB s' r u || compAt cv r == compAt cv u) &&
  (rows.all fun r => rows.all fun u => !h r || !h u || !(compAt cv r == compAt cv u) || r == u || pairEdgeB s' r u)

def baseConnB (cv : List Row) : Bool :=
  rows.all fun r => compAt cv r == compAt cv 0

lemma compClosedB_spec (s : State) (v : Vertical) (cv : List Row)
    (hc : compClosedB s v cv = true) {r u : Row} (he : stepEdge s v r u) :
    compAt cv r = compAt cv u := by
  unfold compClosedB at hc
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  rcases hc r (mem_rows r) u (mem_rows u) with hne | heq
  · exact absurd ((hasEdgeB_eq_true s v r u).mpr he) (by simp [hne])
  · exact heq

lemma gridColors_const_false : ∀ (k : ℕ) (c : Config k), gridColors k c (fun _ _ => false)
  | 0, _ => trivial
  | k + 1, c => ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, gridColors_const_false k (fun i => c i.succ)⟩

lemma not_connected_of_dead (s : State) (k : ℕ) (c : Config (k + 2))
    (hc : compClosedB s (c 0).1 (compVec s (c 0).1) = true)
    (hd : deadB (c 0).2 (compVec s (c 0).1) = true) :
    ¬ connected s c := by
  unfold deadB at hd
  simp only [List.any_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  rcases hd with ⟨r₀, _, hr₀⟩
  intro hconn
  let cv := compVec s (c 0).1
  let p₀ : Row → Bool := fun r => decide (compAt cv r = compAt cv r₀)
  let p : Paint (k + 2) := Fin.cons p₀ (fun _ _ => false)
  have hp₀_edge : respects (stepEdge s (c 0).1) p₀ := by
    intro r u he
    simp [p₀, compClosedB_spec s (c 0).1 cv hc he]
  have hp₀_pair : respects (pairEdge s) (p 0) :=
    ((respects_stepEdge_iff s (c 0).1 p₀).mp hp₀_edge).1
  have hp_grid : gridColors (k + 2) c p := by
    refine ⟨((respects_stepEdge_iff s (c 0).1 p₀).mp hp₀_edge).2, ?_, ?_⟩
    · intro j _ r hr
      simp only [p, Fin.cons_zero, Fin.cons_succ, p₀]
      rcases hr₀ r (mem_rows r) with hfalse | hne
      · exact absurd hr (by simp [maskBit, hfalse])
      · exact decide_eq_false hne
    · have : (fun i : Fin (k + 1) => p i.succ) = (fun _ _ => false) := by
        funext i r; simp [p]
      rw [this]
      exact gridColors_const_false (k + 1) (fun i => c i.succ)
  have hconst := hconn p hp₀_pair hp_grid
  have heq := hconst 0 (0 : Fin (k + 1)).succ r₀ 0
  simp [p, p₀] at heq

lemma connected_step_iff (s s' : State) (k : ℕ) (c : Config (k + 2))
    (hc : compClosedB s (c 0).1 (compVec s (c 0).1) = true)
    (hok : stepOkB (c 0).2 (compVec s (c 0).1) s' = true) :
    connected s c ↔ connected s' (fun i => c i.succ) := by
  let v := (c 0).1
  let h := (c 0).2
  let cv := compVec s v
  unfold stepOkB at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨hC1, hC2⟩, hC3⟩, hC4⟩
  constructor
  · intro hconn p' hp' hgrid'
    have hrep : ∀ r : Row, ∃ u : Row, h u = true ∧ compAt cv u = compAt cv r := by
      intro r
      rcases hC2 r (mem_rows r) with ⟨u, _, hu, hcu⟩
      exact ⟨u, hu, hcu⟩
    let rep : Row → Row := fun r => Classical.choose (hrep r)
    let p₀ : Row → Bool := fun r => p' 0 (rep (compAt cv r))
    let p : Paint (k + 2) := Fin.cons p₀ p'
    have hp₀_edge : respects (stepEdge s v) p₀ := by
      intro r u he
      simp [p₀, compClosedB_spec s v cv hc he]
    have hp_grid : gridColors (k + 2) c p := by
      refine ⟨((respects_stepEdge_iff s v p₀).mp hp₀_edge).2, ?_, ?_⟩
      · intro j hj r hr
        have hj0 : j = 0 := Fin.ext hj
        subst hj0
        simp only [p, Fin.cons_zero, Fin.cons_succ, p₀]
        have hspec := Classical.choose_spec (hrep (compAt cv r))
        have hu_h : h (rep (compAt cv r)) = true := hspec.1
        have hu_c : compAt cv (rep (compAt cv r)) = compAt cv (compAt cv r) := hspec.2
        have hcr : compAt cv (compAt cv r) = compAt cv r := by
          have := respects_compAt_eq s v (fun x => decide (compAt cv x = compAt cv r))
            (fun a b hab => by simp [compClosedB_spec s v cv hc hab]) r
          simpa using this
        have hcu : compAt cv (rep (compAt cv r)) = compAt cv r := hu_c.trans hcr
        rcases hC4 (rep (compAt cv r)) (mem_rows _) r (mem_rows r) with
          (((h1 | h2) | h3) | h4) | h5
        · exact absurd hu_h (by simp [h, h1])
        · exact absurd hr (by simp [maskBit, h2])
        · exact absurd (beq_iff_eq.mpr hcu) (by simp [cv, v, h3])
        · rw [h4]
        · exact hp' _ _ ((pairEdgeB_eq_true s' _ _).mp h5)
      · have : (fun i : Fin (k + 1) => p i.succ) = p' := by
          funext i; simp [p]
        rw [this]
        exact hgrid'
    have hconst := hconn p ((respects_stepEdge_iff s v p₀).mp hp₀_edge).1 hp_grid
    intro i j r u
    exact hconst i.succ j.succ r u
  · intro hconn' p hp₀ hgrid
    let p₀ := p 0
    let p' : Paint (k + 1) := fun i => p i.succ
    rcases hgrid with ⟨hvert, hjoin, hgrid'⟩
    have hp₀_edge : respects (stepEdge s v) p₀ :=
      (respects_stepEdge_iff s v p₀).mpr ⟨hp₀, hvert⟩
    have hp'_pair : respects (pairEdge s') (p' 0) := by
      intro r u hru
      have ⟨har, hau⟩ := active_of_pairEdge s' r u hru
      have hhr : h r = true := (hC1 r (mem_rows r)).symm.trans har
      have hhu : h u = true := (hC1 u (mem_rows u)).symm.trans hau
      have hj0 := hjoin 0 rfl
      have hfr : p₀ r = p' 0 r := hj0 r hhr
      have hfu : p₀ u = p' 0 u := hj0 u hhu
      have hcu : compAt cv r = compAt cv u := by
        rcases hC3 r (mem_rows r) u (mem_rows u) with hfalse | heq
        · exact absurd ((pairEdgeB_eq_true s' r u).mpr hru) (by simp [hfalse])
        · exact heq
      rw [← hfr, ← hfu, ← respects_compAt_eq s v p₀ hp₀_edge r,
          ← respects_compAt_eq s v p₀ hp₀_edge u, hcu]
    have hconst' := hconn' p' hp'_pair hgrid'
    have hp₀_val : ∀ r : Row, p₀ r = p' 0 0 := by
      intro r
      rcases hC2 r (mem_rows r) with ⟨u, _, hu, hcu⟩
      have hj0 : p₀ u = p' 0 u := hjoin 0 rfl u hu
      rw [← respects_compAt_eq s v p₀ hp₀_edge r, ← hcu,
          respects_compAt_eq s v p₀ hp₀_edge u, hj0]
      exact hconst' 0 0 u 0
    intro i j r u
    have hall : ∀ (a : Fin (k + 2)) (x : Row), p a x = p' 0 0 := by
      intro a x
      refine Fin.cases ?_ ?_ a
      · exact hp₀_val x
      · intro a'
        exact hconst' a' 0 x 0
    rw [hall i r, hall j u]

lemma connected_base_iff (s : State) (c : Config 1)
    (hc : compClosedB s (c 0).1 (compVec s (c 0).1) = true) :
    connected s c ↔ baseConnB (compVec s (c 0).1) = true := by
  let v := (c 0).1
  let cv := compVec s v
  unfold baseConnB
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro hconn r _
    let p : Paint 1 := fun _ x => decide (compAt cv x = compAt cv 0)
    have hp_edge : respects (stepEdge s v) (p 0) := by
      intro a b hab
      simp [p, compClosedB_spec s v cv hc hab]
    have hconst := hconn p ((respects_stepEdge_iff s v (p 0)).mp hp_edge).1
      ⟨((respects_stepEdge_iff s v (p 0)).mp hp_edge).2, fun j => Fin.elim0 j, trivial⟩
    have heq := hconst 0 0 r 0
    simpa [p] using heq
  · intro hbase p hp₀ hgrid
    have hp₀_edge : respects (stepEdge s v) (p 0) :=
      (respects_stepEdge_iff s v (p 0)).mpr ⟨hp₀, hgrid.1⟩
    intro i j r u
    fin_cases i; fin_cases j
    change p 0 r = p 0 u
    rw [← respects_compAt_eq s v (p 0) hp₀_edge r,
        ← respects_compAt_eq s v (p 0) hp₀_edge u,
        hbase r (mem_rows r), hbase u (mem_rows u)]

def evenStates : List State := [
  initialPairs,
  [(0, 2)],
  [(0, 4)],
  [(2, 4)],
  [(2, 6)],
  [(4, 6)],
  [(0, 1), (2, 4)],
  [(0, 4), (1, 2)],
  [(0, 1), (2, 6)],
  [(0, 6), (1, 2)],
  [(0, 1), (4, 6)],
  [(0, 6), (1, 4)],
  [(0, 2), (3, 4)],
  [(0, 4), (2, 3)],
  [(0, 2), (3, 6)],
  [(0, 6), (2, 3)],
  [(0, 2), (4, 5)],
  [(0, 5), (2, 4)],
  [(0, 2), (5, 6)],
  [(0, 6), (2, 5)],
  [(0, 3), (4, 6)],
  [(0, 6), (3, 4)],
  [(0, 4), (5, 6)],
  [(0, 6), (4, 5)],
  [(1, 2), (4, 6)],
  [(1, 6), (2, 4)],
  [(2, 3), (4, 6)],
  [(2, 6), (3, 4)],
  [(2, 4), (5, 6)],
  [(2, 6), (4, 5)],
  [(0, 1), (2, 3), (4, 6)],
  [(0, 1), (2, 6), (3, 4)],
  [(0, 3), (1, 2), (4, 6)],
  [(0, 6), (1, 2), (3, 4)],
  [(0, 6), (1, 4), (2, 3)],
  [(0, 1), (2, 4), (5, 6)],
  [(0, 1), (2, 6), (4, 5)],
  [(0, 4), (1, 2), (5, 6)],
  [(0, 6), (1, 2), (4, 5)],
  [(0, 6), (1, 5), (2, 4)],
  [(0, 2), (3, 4), (5, 6)],
  [(0, 2), (3, 6), (4, 5)],
  [(0, 4), (2, 3), (5, 6)],
  [(0, 6), (2, 3), (4, 5)],
  [(0, 6), (2, 5), (3, 4)]
]

def oddStates : List State := [
  [(0, 1)],
  [(0, 3)],
  [(0, 5)],
  [(1, 2)],
  [(1, 4)],
  [(1, 6)],
  [(2, 3)],
  [(2, 5)],
  [(3, 4)],
  [(3, 6)],
  [(4, 5)],
  [(5, 6)],
  [(0, 1), (2, 3)],
  [(0, 3), (1, 2)],
  [(0, 1), (2, 5)],
  [(0, 5), (1, 2)],
  [(0, 1), (3, 4)],
  [(0, 4), (1, 3)],
  [(0, 1), (3, 6)],
  [(0, 6), (1, 3)],
  [(0, 1), (4, 5)],
  [(0, 5), (1, 4)],
  [(0, 1), (5, 6)],
  [(0, 6), (1, 5)],
  [(0, 2), (3, 5)],
  [(0, 5), (2, 3)],
  [(0, 3), (4, 5)],
  [(0, 5), (3, 4)],
  [(0, 3), (5, 6)],
  [(0, 6), (3, 5)],
  [(1, 2), (3, 4)],
  [(1, 4), (2, 3)],
  [(1, 2), (3, 6)],
  [(1, 6), (2, 3)],
  [(1, 2), (4, 5)],
  [(1, 5), (2, 4)],
  [(1, 2), (5, 6)],
  [(1, 6), (2, 5)],
  [(1, 3), (4, 6)],
  [(1, 6), (3, 4)],
  [(1, 4), (5, 6)],
  [(1, 6), (4, 5)],
  [(2, 3), (4, 5)],
  [(2, 5), (3, 4)],
  [(2, 3), (5, 6)],
  [(2, 6), (3, 5)],
  [(3, 4), (5, 6)],
  [(3, 6), (4, 5)],
  [(0, 1), (2, 3), (4, 5)],
  [(0, 1), (2, 5), (3, 4)],
  [(0, 3), (1, 2), (4, 5)],
  [(0, 5), (1, 2), (3, 4)],
  [(0, 5), (1, 4), (2, 3)],
  [(0, 1), (2, 3), (5, 6)],
  [(0, 1), (2, 6), (3, 5)],
  [(0, 3), (1, 2), (5, 6)],
  [(0, 6), (1, 2), (3, 5)],
  [(0, 6), (1, 5), (2, 3)],
  [(0, 1), (3, 4), (5, 6)],
  [(0, 1), (3, 6), (4, 5)],
  [(0, 4), (1, 3), (5, 6)],
  [(0, 6), (1, 3), (4, 5)],
  [(0, 6), (1, 5), (3, 4)],
  [(1, 2), (3, 4), (5, 6)],
  [(1, 2), (3, 6), (4, 5)],
  [(1, 4), (2, 3), (5, 6)],
  [(1, 6), (2, 3), (4, 5)],
  [(1, 6), (2, 5), (3, 4)]
]

def evenState (i : Fin 45) : State := evenStates.getD i.val []
def oddState (j : Fin 68) : State := oddStates.getD j.val []

def transEven : List (List (Vertical × Fin 68)) := [
  [(21, 66), (22, 61), (23, 47), (26, 56), (27, 45), (29, 37), (30, 23), (31, 11), (42, 51), (43, 43), (45, 35), (46, 21), (47, 10), (53, 31), (54, 17), (55, 8), (58, 13), (59, 6), (61, 3), (62, 0)],
  [(41, 63), (42, 58), (45, 40), (53, 38), (57, 32), (58, 18), (61, 5)],
  [(37, 65), (38, 60), (39, 46), (42, 55), (43, 44), (45, 36), (46, 22), (53, 33), (54, 19), (55, 9)],
  [(37, 58), (41, 53), (43, 28), (53, 18)],
  [(21, 59), (25, 54), (27, 29), (29, 22), (41, 49), (43, 27), (45, 20), (53, 16), (57, 12), (59, 1)],
  [(21, 53), (23, 28), (37, 48), (39, 26), (43, 24), (45, 14), (47, 2)],
  [(36, 58), (40, 53), (42, 28), (52, 18)],
  [(36, 60), (37, 46), (40, 55), (41, 44), (44, 22), (52, 19), (53, 9)],
  [(20, 59), (24, 54), (26, 29), (28, 22), (40, 49), (42, 27), (44, 20), (52, 16), (56, 12), (58, 1)],
  [(20, 61), (21, 47), (24, 56), (25, 45), (28, 23), (29, 11), (40, 51), (41, 43), (44, 21), (45, 10), (52, 17), (53, 8), (56, 13), (57, 6), (60, 0)],
  [(20, 53), (22, 28), (36, 48), (38, 26), (42, 24), (44, 14), (46, 2)],
  [(20, 57), (21, 44), (22, 29), (36, 52), (37, 42), (38, 27), (42, 25), (44, 15), (45, 7), (52, 12), (54, 1)],
  [(33, 63), (34, 58), (37, 40), (49, 32), (50, 18), (53, 5)],
  [(33, 65), (34, 60), (35, 46), (41, 36), (42, 22), (49, 33), (50, 19), (51, 9)],
  [(17, 64), (18, 59), (21, 41), (25, 36), (26, 22), (41, 34), (42, 20), (49, 30), (50, 16), (53, 4)],
  [(17, 66), (18, 61), (19, 47), (25, 37), (26, 23), (27, 11), (41, 35), (42, 21), (43, 10), (49, 31), (50, 17), (51, 8), (57, 3), (58, 0)],
  [(37, 38), (41, 32), (42, 18), (45, 5)],
  [(37, 39), (41, 33), (42, 19), (43, 9)],
  [(9, 63), (10, 58), (13, 40), (21, 38), (25, 32), (26, 18), (29, 5)],
  [(9, 67), (10, 62), (11, 46), (13, 41), (21, 39), (25, 33), (26, 19), (27, 9), (41, 30), (42, 16), (45, 4)],
  [(18, 55), (19, 44), (21, 36), (22, 22), (34, 50), (35, 42), (37, 34), (38, 20), (42, 15), (43, 7)],
  [(18, 56), (19, 45), (21, 37), (22, 23), (23, 11), (34, 51), (35, 43), (37, 35), (38, 21), (39, 10), (50, 13), (51, 6), (53, 3), (54, 0)],
  [(5, 65), (6, 60), (7, 46), (10, 55), (11, 44), (13, 36), (14, 22), (21, 33), (22, 19), (23, 9)],
  [(5, 66), (6, 61), (7, 47), (10, 56), (11, 45), (13, 37), (14, 23), (15, 11), (37, 31), (38, 17), (39, 8), (42, 13), (43, 6), (45, 3), (46, 0)],
  [(21, 28), (37, 26), (41, 24), (45, 2)],
  [(21, 29), (37, 27), (41, 25), (53, 1)],
  [(17, 53), (19, 28), (33, 48), (35, 26), (41, 14), (43, 2)],
  [(17, 54), (19, 29), (21, 22), (33, 49), (35, 27), (37, 20), (49, 12), (51, 1)],
  [(5, 58), (9, 53), (11, 28), (21, 18)],
  [(5, 59), (9, 54), (11, 29), (13, 22), (37, 16), (41, 12), (43, 1)],
  [(16, 53), (18, 28), (32, 48), (34, 26), (40, 14), (42, 2)],
  [(16, 54), (18, 29), (20, 22), (32, 49), (34, 27), (36, 20), (48, 12), (50, 1)],
  [(16, 55), (17, 44), (20, 22), (32, 50), (33, 42), (36, 20), (40, 15), (41, 7)],
  [(16, 56), (17, 45), (20, 23), (21, 11), (32, 51), (33, 43), (36, 21), (37, 10), (48, 13), (49, 6), (52, 0)],
  [(16, 57), (17, 44), (18, 29), (32, 52), (33, 42), (34, 27), (40, 15), (41, 7), (48, 12), (50, 1)],
  [(4, 58), (8, 53), (10, 28), (20, 18)],
  [(4, 59), (8, 54), (10, 29), (12, 22), (36, 16), (40, 12), (42, 1)],
  [(4, 60), (5, 46), (8, 55), (9, 44), (12, 22), (20, 19), (21, 9)],
  [(4, 61), (5, 47), (8, 56), (9, 45), (12, 23), (13, 11), (36, 17), (37, 8), (40, 13), (41, 6), (44, 0)],
  [(4, 62), (5, 46), (8, 57), (9, 44), (10, 29), (20, 19), (21, 9), (36, 16), (40, 12), (42, 1)],
  [(1, 63), (2, 58), (5, 40), (17, 32), (18, 18), (21, 5)],
  [(1, 64), (2, 59), (5, 41), (9, 36), (10, 22), (33, 30), (34, 16), (37, 4)],
  [(1, 65), (2, 60), (3, 46), (9, 36), (10, 22), (17, 33), (18, 19), (19, 9)],
  [(1, 66), (2, 61), (3, 47), (9, 37), (10, 23), (11, 11), (33, 31), (34, 17), (35, 8), (41, 3), (42, 0)],
  [(1, 67), (2, 62), (3, 46), (5, 41), (17, 33), (18, 19), (19, 9), (33, 30), (34, 16), (37, 4)]
]

def transOdd : List (List (Vertical × Fin 45)) := [
  [(42, 40), (44, 35), (46, 22), (52, 30), (54, 20), (58, 14), (60, 8), (62, 0)],
  [(42, 37), (43, 28), (50, 32), (51, 26), (53, 24), (54, 10), (58, 9), (59, 4)],
  [(42, 33), (43, 27), (45, 25), (46, 11), (47, 5)],
  [(41, 40), (45, 22), (53, 20), (57, 14), (61, 0)],
  [(37, 42), (45, 18), (53, 15)],
  [(21, 43), (29, 19), (45, 17), (53, 13), (61, 1)],
  [(41, 35), (43, 22), (49, 30), (51, 20), (57, 8), (59, 0)],
  [(41, 31), (43, 21), (45, 10)],
  [(35, 40), (37, 35), (39, 22), (51, 14), (53, 8), (55, 0)],
  [(19, 41), (21, 36), (23, 23), (27, 18), (43, 16), (51, 12), (53, 6), (55, 2)],
  [(37, 30), (39, 20), (43, 14), (45, 8), (47, 0)],
  [(11, 40), (13, 35), (15, 22), (21, 30), (23, 20), (27, 14), (29, 8), (31, 0)],
  [(40, 35), (42, 22), (48, 30), (50, 20), (56, 8), (58, 0)],
  [(40, 37), (41, 28), (48, 32), (49, 26), (52, 10), (56, 9), (57, 4)],
  [(40, 31), (42, 21), (44, 10)],
  [(40, 33), (41, 27), (44, 11), (45, 5)],
  [(34, 40), (36, 35), (38, 22), (50, 14), (52, 8), (54, 0)],
  [(34, 42), (36, 37), (37, 28), (42, 18), (50, 15), (52, 9), (53, 4)],
  [(18, 41), (20, 36), (22, 23), (26, 18), (42, 16), (50, 12), (52, 6), (54, 2)],
  [(18, 43), (20, 38), (21, 29), (26, 19), (42, 17), (50, 13), (52, 7), (53, 3), (58, 1)],
  [(36, 30), (38, 20), (42, 14), (44, 8), (46, 0)],
  [(36, 34), (37, 26), (38, 21), (42, 15), (44, 9), (45, 4)],
  [(10, 40), (12, 35), (14, 22), (20, 30), (22, 20), (26, 14), (28, 8), (30, 0)],
  [(10, 44), (12, 39), (13, 28), (14, 23), (20, 34), (21, 26), (22, 21), (26, 15), (28, 9), (29, 4), (42, 12), (44, 6), (46, 2)],
  [(41, 24), (42, 10)],
  [(41, 25), (42, 11), (43, 5)],
  [(34, 32), (35, 26), (37, 24), (38, 10), (42, 9), (43, 4)],
  [(34, 33), (35, 27), (37, 25), (38, 11), (39, 5)],
  [(10, 37), (11, 28), (18, 32), (19, 26), (21, 24), (22, 10), (26, 9), (27, 4)],
  [(10, 38), (11, 29), (18, 33), (19, 27), (21, 25), (22, 11), (23, 5), (42, 7), (43, 3)],
  [(33, 40), (37, 22), (49, 14), (53, 0)],
  [(33, 42), (41, 18), (49, 15)],
  [(17, 41), (21, 23), (25, 18), (41, 16), (49, 12), (53, 2)],
  [(17, 43), (25, 19), (41, 17), (49, 13), (57, 1)],
  [(37, 20), (41, 14), (45, 0)],
  [(37, 21), (41, 15)],
  [(9, 40), (13, 22), (21, 20), (25, 14), (29, 0)],
  [(9, 44), (13, 23), (21, 21), (25, 15), (41, 12), (45, 2)],
  [(21, 18), (37, 16)],
  [(21, 19), (37, 17), (53, 1)],
  [(5, 42), (13, 18), (21, 15)],
  [(5, 43), (13, 19), (37, 13), (45, 1)],
  [(33, 30), (35, 20), (41, 8), (43, 0)],
  [(33, 31), (35, 21), (37, 10)],
  [(9, 35), (11, 22), (17, 30), (19, 20), (25, 8), (27, 0)],
  [(9, 36), (11, 23), (17, 31), (19, 21), (21, 10), (41, 6), (43, 2)],
  [(3, 40), (5, 35), (7, 22), (19, 14), (21, 8), (23, 0)],
  [(3, 41), (5, 36), (7, 23), (11, 18), (35, 12), (37, 6), (39, 2)],
  [(32, 30), (34, 20), (40, 8), (42, 0)],
  [(32, 31), (34, 21), (36, 10)],
  [(32, 32), (33, 26), (36, 10), (40, 9), (41, 4)],
  [(32, 33), (33, 27), (36, 11), (37, 5)],
  [(32, 34), (33, 26), (34, 21), (40, 9), (41, 4)],
  [(8, 35), (10, 22), (16, 30), (18, 20), (24, 8), (26, 0)],
  [(8, 36), (10, 23), (16, 31), (18, 21), (20, 10), (40, 6), (42, 2)],
  [(8, 37), (9, 28), (16, 32), (17, 26), (20, 10), (24, 9), (25, 4)],
  [(8, 38), (9, 29), (16, 33), (17, 27), (20, 11), (21, 5), (40, 7), (41, 3)],
  [(8, 39), (9, 28), (10, 23), (16, 34), (17, 26), (18, 21), (24, 9), (25, 4), (40, 6), (42, 2)],
  [(2, 40), (4, 35), (6, 22), (18, 14), (20, 8), (22, 0)],
  [(2, 41), (4, 36), (6, 23), (10, 18), (34, 12), (36, 6), (38, 2)],
  [(2, 42), (4, 37), (5, 28), (10, 18), (18, 15), (20, 9), (21, 4)],
  [(2, 43), (4, 38), (5, 29), (10, 19), (34, 13), (36, 7), (37, 3), (42, 1)],
  [(2, 44), (4, 39), (5, 28), (6, 23), (18, 15), (20, 9), (21, 4), (34, 12), (36, 6), (38, 2)],
  [(1, 40), (5, 22), (17, 14), (21, 0)],
  [(1, 41), (5, 23), (9, 18), (33, 12), (37, 2)],
  [(1, 42), (9, 18), (17, 15)],
  [(1, 43), (9, 19), (33, 13), (41, 1)],
  [(1, 44), (5, 23), (17, 15), (33, 12), (37, 2)]
]

def baseEven : List (List Vertical) := [
  [63], [], [], [], [], [], [], [], [], [61], [], [], [], [], [], [59], [], [], [], [], [], [55], [], [47], [], [], [], [], [], [], [], [], [], [53], [], [], [], [], [45], [], [], [], [], [43], []
]

def listNodupB {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | a :: t => !t.any (fun x => x == a) && listNodupB t

lemma listNodupB_eq_true {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ l : List α, listNodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodupB_eq_true t h.2⟩
    intro ha
    have hany : t.any (fun x => x == a) = true := List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
    rw [hany] at h
    exact Bool.noConfusion h.1

def checkTransState {m : ℕ} (s : State) (dst : Fin m → State) (l : List (Vertical × Fin m)) : Bool :=
  listNodupB (l.map Prod.fst) &&
  l.all (fun p =>
    let v := p.1
    let h := horizOf (active s) v
    let cv := compVec s v
    validV (active s) v && compClosedB s v cv && stepOkB h cv (dst p.2)) &&
  allFin64 (fun v =>
    if !validV (active s) v then true
    else if l.any (fun p => p.1 == v) then true
    else
      let h := horizOf (active s) v
      let cv := compVec s v
      compClosedB s v cv && deadB h cv)

def checkBaseState (s : State) (l : List Vertical) : Bool :=
  listNodupB l &&
  l.all (fun v =>
    let h := horizOf (active s) v
    let cv := compVec s v
    validV (active s) v && rows.all (fun r => !h r) && compClosedB s v cv && baseConnB cv) &&
  allFin64 (fun v =>
    let h := horizOf (active s) v
    if !validV (active s) v || !rows.all (fun r => !h r) then true
    else if l.any (fun x => x == v) then true
    else
      let cv := compVec s v
      compClosedB s v cv && !baseConnB cv)

def checkEvenRange (lo hi : ℕ) : Bool :=
  (List.finRange 45).all fun i =>
    if lo ≤ i.val && i.val < hi then
      checkTransState (evenState i) oddState (transEven.getD i.val [])
    else true

def checkOddRange (lo hi : ℕ) : Bool :=
  (List.finRange 68).all fun j =>
    if lo ≤ j.val && j.val < hi then
      checkTransState (oddState j) evenState (transOdd.getD j.val [])
    else true

def checkAllBase : Bool :=
  (List.finRange 45).all fun i =>
    checkBaseState (evenState i) (baseEven.getD i.val [])

lemma checkEven_0 : checkEvenRange 0 15 = true := by decide
set_option maxRecDepth 4000 in
lemma checkEven_1 : checkEvenRange 15 30 = true := by decide
set_option maxRecDepth 4000 in
lemma checkEven_2 : checkEvenRange 30 45 = true := by decide

lemma checkOdd_0 : checkOddRange 0 17 = true := by decide
set_option maxRecDepth 4000 in
lemma checkOdd_1 : checkOddRange 17 34 = true := by decide
set_option maxRecDepth 4000 in
lemma checkOdd_2 : checkOddRange 34 51 = true := by decide
set_option maxRecDepth 4000 in
lemma checkOdd_3 : checkOddRange 51 68 = true := by decide

lemma checkBase_all : checkAllBase = true := by decide

lemma checkEven_all (i : Fin 45) :
    checkTransState (evenState i) oddState (transEven.getD i.val []) = true := by
  by_cases h1 : i.val < 15
  · have h := List.all_eq_true.mp checkEven_0 i (List.mem_finRange i)
    simp [h1] at h
    exact h
  · by_cases h2 : i.val < 30
    · have h := List.all_eq_true.mp checkEven_1 i (List.mem_finRange i)
      simp [Nat.le_of_not_lt h1, h2] at h
      exact h
    · have h := List.all_eq_true.mp checkEven_2 i (List.mem_finRange i)
      simp [Nat.le_of_not_lt h2, i.isLt] at h
      exact h

lemma checkOdd_all (j : Fin 68) :
    checkTransState (oddState j) evenState (transOdd.getD j.val []) = true := by
  by_cases h1 : j.val < 17
  · have h := List.all_eq_true.mp checkOdd_0 j (List.mem_finRange j)
    simp [h1] at h
    exact h
  · by_cases h2 : j.val < 34
    · have h := List.all_eq_true.mp checkOdd_1 j (List.mem_finRange j)
      simp [Nat.le_of_not_lt h1, h2] at h
      exact h
    · by_cases h3 : j.val < 51
      · have h := List.all_eq_true.mp checkOdd_2 j (List.mem_finRange j)
        simp [Nat.le_of_not_lt h2, h3] at h
        exact h
      · have h := List.all_eq_true.mp checkOdd_3 j (List.mem_finRange j)
        simp [Nat.le_of_not_lt h3, j.isLt] at h
        exact h

lemma checkBase_state (i : Fin 45) :
    checkBaseState (evenState i) (baseEven.getD i.val []) = true :=
  List.all_eq_true.mp checkBase_all i (List.mem_finRange i)

lemma nat_card_sigma_fin {m : ℕ} (β : Fin m → Type*) [∀ i, Finite (β i)] :
    Nat.card (Σ i : Fin m, β i) = ∑ i : Fin m, Nat.card (β i) := by
  classical
  haveI : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Nat.card_eq_fintype_card]

lemma sum_fin_length_eq_list_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f (l[i])) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    exact (Fin.sum_univ_succ (n := t.length) (f := fun i : Fin (t.length + 1) => f ((a :: t)[i]))).trans
      (by simp [ih])

lemma card_completions_step {m : ℕ} (s : State) (dst : Fin m → State)
    (l : List (Vertical × Fin m)) (k : ℕ)
    (hchk : checkTransState s dst l = true) :
    Nat.card (completions s (k + 1)) = (l.map fun p => Nat.card (completions (dst p.2) k)).sum := by
  unfold checkTransState at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hnodupB, hliveB⟩, hdeadB⟩
  have hnodup : (l.map Prod.fst).Nodup := listNodupB_eq_true _ hnodupB
  have hlive : ∀ p ∈ l,
      validV (active s) p.1 = true ∧
      compClosedB s p.1 (compVec s p.1) = true ∧
      stepOkB (horizOf (active s) p.1) (compVec s p.1) (dst p.2) = true := by
    intro p hp
    have := List.all_eq_true.mp hliveB p hp
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hdead : ∀ v : Vertical, validV (active s) v = true →
      (∀ p ∈ l, p.1 ≠ v) →
      compClosedB s v (compVec s v) = true ∧ deadB (horizOf (active s) v) (compVec s v) = true := by
    intro v hv hnot
    have h := (allFin64_eq_true _).mp hdeadB v
    have hv' : (!validV (active s) v) = false := by simp [hv]
    have hnot' : l.any (fun p => p.1 == v) = false := by
      rw [Bool.eq_false_iff]
      intro hany
      rcases List.any_eq_true.mp hany with ⟨p, hp, hpv⟩
      exact hnot p hp (beq_iff_eq.mp hpv)
    simp only [hv', hnot', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    exact h
  have hmem_of_comp : ∀ c : completions s (k + 1), ∃ idx : Fin l.length, (l[idx]).1 = (c.1 0).1 := by
    intro ⟨c, hdeg, hconn⟩
    have hld := (localDegree_iff (active s) (c 0).1 (c 0).2).mp hdeg.1
    by_contra hnone
    push_neg at hnone
    have hnot : ∀ p ∈ l, p.1 ≠ (c 0).1 := by
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
      exact hnone ⟨idx, hidx⟩
    have ⟨hc, hd⟩ := hdead (c 0).1 hld.1 hnot
    rw [← hld.2] at hd
    exact not_connected_of_dead s k c hc hd hconn
  have huniq : ∀ (i j : Fin l.length), (l[i]).1 = (l[j]).1 → i = j := by
    intro i j hij
    have hnodup' := (List.nodup_iff_injective_getElem (l := l.map Prod.fst)).mp hnodup
    have : i.val = j.val := by
      have hi : i.val < (l.map Prod.fst).length := by simp
      have hj : j.val < (l.map Prod.fst).length := by simp
      have h := @hnodup' ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by simpa using hij)
      exact congrArg (fun x : Fin (l.map Prod.fst).length => x.val) h
    exact Fin.ext this
  let toFun : completions s (k + 1) → Σ idx : Fin l.length, completions (dst (l[idx]).2) k := fun c =>
    let idx := Classical.choose (hmem_of_comp c)
    have hidx : (l[idx]).1 = (c.1 0).1 := Classical.choose_spec (hmem_of_comp c)
    have hld := (localDegree_iff (active s) (c.1 0).1 (c.1 0).2).mp c.2.1.1
    have hl := hlive (l[idx]) (List.getElem_mem idx.isLt)
    have hc' : compClosedB s (c.1 0).1 (compVec s (c.1 0).1) = true := by
      have aux : ∀ v', (l[idx]).1 = v' → compClosedB s v' (compVec s v') = true := by
        rintro _ rfl; exact hl.2.1
      exact aux _ hidx
    have hok' : stepOkB (c.1 0).2 (compVec s (c.1 0).1) (dst (l[idx]).2) = true := by
      have aux : ∀ v', (l[idx]).1 = v' → stepOkB (horizOf (active s) v') (compVec s v') (dst (l[idx]).2) = true := by
        rintro _ rfl; exact hl.2.2
      rw [hld.2]
      exact aux _ hidx
    have hact : maskBit (c.1 0).2 = active (dst (l[idx]).2) := by
      funext r
      unfold stepOkB at hok'
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok'
      exact (hok'.1.1.1 r (mem_rows r)).symm
    ⟨idx, ⟨fun i => c.1 i.succ, by rw [← hact]; exact c.2.1.2, (connected_step_iff s (dst (l[idx]).2) k c.1 hc' hok').mp c.2.2⟩⟩
  let invFun : (Σ idx : Fin l.length, completions (dst (l[idx]).2) k) → completions s (k + 1) := fun ⟨idx, c'⟩ =>
    let v := (l[idx]).1
    let h := horizOf (active s) v
    let c : Config (k + 2) := Fin.cons (v, h) c'.1
    have hl := hlive (l[idx]) (List.getElem_mem idx.isLt)
    have hact : maskBit h = active (dst (l[idx]).2) := by
      funext r
      have hok := hl.2.2
      unfold stepOkB at hok
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
      exact (hok.1.1.1 r (mem_rows r)).symm
    have hdeg : degrees (k + 2) (active s) c := by
      refine ⟨(localDegree_iff (active s) v h).mpr ⟨hl.1, rfl⟩, ?_⟩
      have htail : (fun i : Fin (k + 1) => c i.succ) = c'.1 := by funext i; simp [c]
      have hc0 : (c 0).2 = h := by simp [c]
      rw [htail, hc0, hact]
      exact c'.2.1
    have hconn : connected s c := by
      have hc' : compClosedB s (c 0).1 (compVec s (c 0).1) = true := by simpa [c, v] using hl.2.1
      have hok' : stepOkB (c 0).2 (compVec s (c 0).1) (dst (l[idx]).2) = true := by simpa [c, v, h] using hl.2.2
      have htail : (fun i : Fin (k + 1) => c i.succ) = c'.1 := by funext i; simp [c]
      exact (connected_step_iff s (dst (l[idx]).2) k c hc' hok').mpr (by rw [htail]; exact c'.2.2)
    ⟨c, hdeg, hconn⟩
  have e : completions s (k + 1) ≃ Σ idx : Fin l.length, completions (dst (l[idx]).2) k :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨c, hdeg, hconn⟩ => by
        apply Subtype.ext
        have hidx : (l[Classical.choose (hmem_of_comp ⟨c, hdeg, hconn⟩)]).1 = (c 0).1 :=
          Classical.choose_spec (hmem_of_comp ⟨c, hdeg, hconn⟩)
        have hld := (localDegree_iff (active s) (c 0).1 (c 0).2).mp hdeg.1
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [invFun, toFun, Fin.cons_zero]
          exact Prod.ext hidx (by rw [hidx, hld.2])
        · intro i'
          simp [invFun, toFun]
      right_inv := fun ⟨idx, c'⟩ => by
        have h1 : (toFun (invFun ⟨idx, c'⟩)).1 = idx := by
          apply huniq
          exact Classical.choose_spec (hmem_of_comp (invFun ⟨idx, c'⟩))
        refine Sigma.ext h1 ?_
        have h2 : ∀ (j : Fin l.length) (_ : j = idx) (d : completions (dst (l[j]).2) k),
            d.1 = c'.1 → HEq d c' := by
          rintro _ rfl d hd
          exact heq_of_eq (Subtype.ext hd)
        exact h2 _ h1 _ (by funext i; simp [toFun, invFun]) }
  rw [Nat.card_congr e, nat_card_sigma_fin]
  exact sum_fin_length_eq_list_sum l (fun p => Nat.card (completions (dst p.2) k))

lemma card_completions_base (s : State) (l : List Vertical)
    (hchk : checkBaseState s l = true) :
    Nat.card (completions s 0) = l.length := by
  unfold checkBaseState at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hnodupB, hliveB⟩, hdeadB⟩
  have hnodup : l.Nodup := listNodupB_eq_true _ hnodupB
  have hlive : ∀ v ∈ l,
      validV (active s) v = true ∧
      (∀ r : Row, horizOf (active s) v r = false) ∧
      compClosedB s v (compVec s v) = true ∧
      baseConnB (compVec s v) = true := by
    intro v hv
    have := List.all_eq_true.mp hliveB v hv
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, fun r => this.1.1.2 r (mem_rows r), this.1.2, this.2⟩
  have hdead : ∀ v : Vertical, validV (active s) v = true →
      (∀ r : Row, horizOf (active s) v r = false) →
      v ∉ l →
      compClosedB s v (compVec s v) = true ∧ baseConnB (compVec s v) = false := by
    intro v hv hh hnot
    have h := (allFin64_eq_true _).mp hdeadB v
    have hv' : (!validV (active s) v || !rows.all (fun r => !horizOf (active s) v r)) = false := by
      simp [hv, hh]
    have hnot' : l.any (fun x => x == v) = false := by
      rw [Bool.eq_false_iff]
      intro hany
      rcases List.any_eq_true.mp hany with ⟨x, hx, hxv⟩
      exact hnot (beq_iff_eq.mp hxv ▸ hx)
    simp only [hv', hnot', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h
  have hmem_of_comp : ∀ c : completions s 0, ∃ idx : Fin l.length, l[idx] = (c.1 0).1 := by
    intro ⟨c, hdeg, hconn⟩
    have hld := (localDegree_iff (active s) (c 0).1 (c 0).2).mp hdeg.1
    have hh0 : ∀ r : Row, horizOf (active s) (c 0).1 r = false := by
      intro r
      have := hdeg.2 r
      simpa [maskBit, hld.2] using this
    by_contra hnone
    push_neg at hnone
    have hnot : (c 0).1 ∉ l := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
      exact hnone ⟨idx, hidx⟩ heq
    have ⟨hc, hnb⟩ := hdead (c 0).1 hld.1 hh0 hnot
    have hb := (connected_base_iff s c hc).mp hconn
    rw [hb] at hnb
    exact Bool.noConfusion hnb
  have huniq : ∀ (i j : Fin l.length), l[i] = l[j] → i = j := by
    intro i j hij
    have hnodup' := (List.nodup_iff_injective_getElem (l := l)).mp hnodup
    exact hnodup' hij
  let toFun : completions s 0 → Fin l.length := fun c => Classical.choose (hmem_of_comp c)
  let invFun : Fin l.length → completions s 0 := fun idx =>
    let v := l[idx]
    let h := horizOf (active s) v
    let c : Config 1 := fun _ => (v, h)
    ⟨c, ⟨(localDegree_iff (active s) v h).mpr ⟨(hlive v (List.getElem_mem idx.isLt)).1, rfl⟩,
         fun r => (hlive v (List.getElem_mem idx.isLt)).2.1 r⟩,
      (connected_base_iff s c (hlive v (List.getElem_mem idx.isLt)).2.2.1).mpr
        (hlive v (List.getElem_mem idx.isLt)).2.2.2⟩
  have e : completions s 0 ≃ Fin l.length :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨c, hdeg, hconn⟩ => by
        apply Subtype.ext
        have hidx : l[toFun ⟨c, hdeg, hconn⟩] = (c 0).1 :=
          Classical.choose_spec (hmem_of_comp ⟨c, hdeg, hconn⟩)
        have hld := (localDegree_iff (active s) (c 0).1 (c 0).2).mp hdeg.1
        funext i
        fin_cases i
        change (l[toFun ⟨c, hdeg, hconn⟩], horizOf (active s) l[toFun ⟨c, hdeg, hconn⟩]) = c 0
        exact Prod.ext hidx (by rw [hidx, hld.2])
      right_inv := fun idx => by
        apply huniq
        exact Classical.choose_spec (hmem_of_comp (invFun idx)) }
  rw [Nat.card_congr e, Nat.card_fin]

def stepOdd (v : List ℤ) : List ℤ :=
  transOdd.map fun l => (l.map fun p => v.getD p.2.val 0).sum

def stepEven (v : List ℤ) : List ℤ :=
  let o := stepOdd v
  transEven.map fun l => (l.map fun p => o.getD p.2.val 0).sum

def initVec : List ℤ :=
  baseEven.map fun l => (l.length : ℤ)

def vecEven : ℕ → List ℤ
  | 0 => initVec
  | n + 1 => stepEven (vecEven n)

lemma transEven_length : transEven.length = 45 := by decide
lemma transOdd_length : transOdd.length = 68 := by decide
lemma baseEven_length : baseEven.length = 45 := by decide

lemma getD_map_eq {α β : Type*} (l : List α) (f : α → β) (d : β) (d0 : α) (k : ℕ) (hk : k < l.length) :
    (l.map f).getD k d = f (l.getD k d0) := by
  simp [List.getD_eq_getElem?_getD, hk]

lemma card_completions_even_eq (n : ℕ) :
    ∀ i : Fin 45, (Nat.card (completions (evenState i) (2 * n)) : ℤ) = (vecEven n).getD i.val 0 := by
  induction n with
  | zero =>
    intro i
    simp only [Nat.mul_zero, vecEven, initVec]
    rw [card_completions_base (evenState i) (baseEven.getD i.val []) (checkBase_state i)]
    rw [getD_map_eq baseEven (fun l => (l.length : ℤ)) 0 [] i.val (by rw [baseEven_length]; exact i.isLt)]
  | succ n ih =>
    have hodd : ∀ j : Fin 68, (Nat.card (completions (oddState j) (2 * n + 1)) : ℤ) =
        (stepOdd (vecEven n)).getD j.val 0 := by
      intro j
      rw [card_completions_step (oddState j) evenState (transOdd.getD j.val []) (2 * n) (checkOdd_all j)]
      rw [stepOdd, getD_map_eq transOdd _ 0 [] j.val (by rw [transOdd_length]; exact j.isLt)]
      push_cast
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      exact ih p.2
    intro i
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, card_completions_step (evenState i) oddState (transEven.getD i.val []) (2 * n + 1) (checkEven_all i)]
    rw [vecEven, stepEven, getD_map_eq transEven _ 0 [] i.val (by rw [transEven_length]; exact i.isLt)]
    push_cast
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact hodd p.2

def vecTable : ℕ → List (List ℤ)
  | 0 => [initVec]
  | n + 1 =>
    match vecTable n with
    | [] => [initVec]
    | h :: t => stepEven h :: h :: t

lemma vecTable_cons (n : ℕ) : ∃ t, vecTable n = vecEven n :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨vecEven n :: t, ?_⟩
    simp [vecTable, ht, vecEven]

lemma vecTable_getD (n : ℕ) : ∀ k ≤ n, (vecTable n).getD k [] = vecEven (n - k) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rfl
  | succ n ih =>
    rcases vecTable_cons n with ⟨t, ht⟩
    have hstep : vecTable (n + 1) = vecEven (n + 1) :: vecTable n := by
      simp [vecTable, ht, vecEven]
    intro k hk
    rw [hstep]
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih k' (Nat.le_of_succ_le_succ hk)

def checkRec0 : Bool :=
  let tbl := vecTable 18
  let v18 := tbl.getD 0 []
  (List.finRange 45).all fun i =>
    v18.getD i.val 0 == (lagTerms.map fun (c, k) => c * (tbl.getD (k + 1) []).getD i.val 0).sum

set_option maxRecDepth 4000 in
lemma checkRec0_eq_true : checkRec0 = true := by decide

lemma list_sum_map_linear {α β : Type*} (l : List α) (t : List β) (g : β → α → ℤ) :
    (l.map fun x => (t.map fun y => g y x).sum).sum =
    (t.map fun y => (l.map fun x => g y x).sum).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction t with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.sum_cons, ← ih, add_zero]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction t with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

lemma list_sum_map_mul {α : Type*} (l : List α) (c : ℤ) (f : α → ℤ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

lemma lagTerms_k_le : ∀ p ∈ lagTerms, p.2 ≤ 17 := by decide

lemma vecEven_rec (n : ℕ) :
    ∀ i : Fin 45, (vecEven (n + 18)).getD i.val 0 =
      (lagTerms.map fun (c, k) => c * (vecEven (n + (17 - k))).getD i.val 0).sum := by
  induction n with
  | zero =>
    intro i
    have h := beq_iff_eq.mp (List.all_eq_true.mp checkRec0_eq_true i (List.mem_finRange i))
    have hv18 : (vecTable 18).getD 0 [] = vecEven 18 := vecTable_getD 18 0 (by omega)
    simp only [Nat.zero_add]
    rw [← hv18, h]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨c, k⟩ hmem
    dsimp only
    have hk : k ≤ 17 := lagTerms_k_le (c, k) hmem
    have hvk : (vecTable 18).getD (k + 1) [] = vecEven (17 - k) := by
      have := vecTable_getD 18 (k + 1) (by omega)
      have hsub : 18 - (k + 1) = 17 - k := by omega
      rwa [hsub] at this
    rw [hvk]
  | succ n ih =>
    have hodd : ∀ j : Fin 68, (stepOdd (vecEven (n + 18))).getD j.val 0 =
        (lagTerms.map fun (c, k) => c * (stepOdd (vecEven (n + (17 - k)))).getD j.val 0).sum := by
      intro j
      rw [stepOdd, getD_map_eq transOdd _ 0 [] j.val (by rw [transOdd_length]; exact j.isLt)]
      have hsub : ((transOdd.getD j.val []).map fun p => (vecEven (n + 18)).getD p.2.val 0) =
          ((transOdd.getD j.val []).map fun p =>
            (lagTerms.map fun (c, k) => c * (vecEven (n + (17 - k))).getD p.2.val 0).sum) :=
        List.map_congr_left fun p _ => ih p.2
      rw [hsub, list_sum_map_linear]
      congr 1
      apply List.map_congr_left
      rintro ⟨c, k⟩ _
      dsimp only
      rw [stepOdd, getD_map_eq transOdd _ 0 [] j.val (by rw [transOdd_length]; exact j.isLt)]
      exact list_sum_map_mul _ c _
    intro i
    have h1 : n + 1 + 18 = (n + 18) + 1 := by omega
    rw [h1, vecEven, stepEven, getD_map_eq transEven _ 0 [] i.val (by rw [transEven_length]; exact i.isLt)]
    have hsub : ((transEven.getD i.val []).map fun p => (stepOdd (vecEven (n + 18))).getD p.2.val 0) =
        ((transEven.getD i.val []).map fun p =>
          (lagTerms.map fun (c, k) => c * (stepOdd (vecEven (n + (17 - k)))).getD p.2.val 0).sum) :=
      List.map_congr_left fun p _ => hodd p.2
    rw [hsub, list_sum_map_linear]
    congr 1
    apply List.map_congr_left
    rintro ⟨c, k⟩ _
    dsimp only
    have h2 : n + 1 + (17 - k) = (n + (17 - k)) + 1 := by omega
    rw [h2, vecEven, stepEven, getD_map_eq transEven _ 0 [] i.val (by rw [transEven_length]; exact i.isLt)]
    exact list_sum_map_mul _ c _

end OMA.P_oeis_a333603

theorem OMA.solution : type_of% @OMA.S_oeis_a333603.main := by
  intro n
  unfold OMA.S_oeis_a333603.a
  have heq : ∀ m : ℕ, (Nat.card (completions initialPairs (2 * m)) : ℤ) =
      (OMA.P_oeis_a333603.vecEven m).getD 0 0 := fun m =>
    OMA.P_oeis_a333603.card_completions_even_eq m 0
  have hrec := OMA.P_oeis_a333603.vecEven_rec n 0
  simp only [Fin.val_zero] at hrec
  rw [heq (n + 18), hrec]
  congr 1
  apply List.map_congr_left
  rintro ⟨c, k⟩ _
  dsimp only
  rw [heq (n + (17 - k))]
