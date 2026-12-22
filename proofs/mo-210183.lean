import OMAStatements.S_mo_210183

open OMA.S_mo_210183

private theorem localGeometry : ∀ v : V, (steps v).length = 3 ∧
    (twoSteps v).Pairwise (fun a b => a.2 ≠ b.2 ∨ a.1 = b.1 + 1 ∨ b.1 = a.1 + 1) := by
  decide +kernel

private theorem geometry (m : ℕ) (v : V) :
    (steps v).length = 3 ∧
    ((twoSteps v).map (fun (a,w) => ((a : ZMod (m+2)),w))).Nodup := by
  haveI : Fact (1 < m+2) := ⟨by omega⟩
  obtain ⟨hd, hs⟩ := localGeometry v
  refine ⟨hd, List.pairwise_map.mpr (hs.imp ?_)⟩
  intro u v h uv
  have hv := congrArg Prod.snd uv
  have hu := congrArg Prod.fst uv
  change u.2 = v.2 at hv
  change (u.1 : ZMod (m+2)) = (v.1 : ZMod (m+2)) at hu
  rcases h with h | h | h
  · exact h hv
  · rw [h, Int.cast_add, Int.cast_one] at hu
    simpa using hu
  · rw [h, Int.cast_add, Int.cast_one] at hu
    simpa using hu

private def four : Fin 37 → Fin 4 := ![0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 3, 0, 1, 0, 1, 0, 0, 2, 1, 2, 0, 0, 1, 1, 2, 2, 0, 2, 0, 2, 1, 1, 1, 2, 0, 3]

private theorem fourWorks : internalProper four ∧ ∀ j,
    (touches 8 (edge j) → (3 : Fin 4) ≠ four j) ∧
    (touches 7 (edge j) → (3 : Fin 4) ≠ four j) ∧
    (touches 13 (edge j) → (2 : Fin 4) ≠ four j) ∧
    (touches 10 (edge j) → (2 : Fin 4) ≠ four j) := by
  unfold internalProper touches
  decide +kernel


private def allowed (row : List ℕ) (past : List (Fin 3)) (x : Fin 3) : Bool :=
  row.all (fun j => decide (x ≠ past.getD j 0))

private def canColour : List (List ℕ) → List (Fin 3) → Bool
  | [], _ => true
  | r :: rs, past => [0, 1, 2].any (fun x => allowed r past x && canColour rs (x :: past))

private def legalTrace : List (List ℕ × Fin 3) → List (Fin 3) → Prop
  | [], _ => True
  | (r,x) :: rs, past => allowed r past x = true ∧ legalTrace rs (x :: past)

private theorem possibleOfTrace (xs : List (List ℕ × Fin 3)) (past : List (Fin 3)) :
    legalTrace xs past → canColour (xs.map Prod.fst) past = true := by
  induction xs generalizing past with
  | nil => exact fun _ => rfl
  | cons rx xs ih =>
    rcases rx with ⟨r,x⟩
    rintro ⟨hx, hxs⟩
    apply List.any_eq_true.mpr
    exact ⟨x, (by fin_cases x <;> decide), Bool.and_eq_true_iff.mpr ⟨hx, ih _ hxs⟩⟩

private def trace : List (List ℕ × Fin 37) := [
  ([], 0),
  ([0], 1),
  ([1, 0], 2),
  ([2], 3),
  ([3, 0], 4),
  ([3], 5),
  ([1, 0], 7),
  ([1, 0], 6),
  ([4, 0], 9),
  ([7, 3], 8),
  ([6, 0, 1], 11),
  ([1, 0], 12),
  ([9, 0], 13),
  ([5, 4], 10),
  ([11, 1], 14),
  ([1], 17),
  ([2, 0], 18),
  ([0], 16),
  ([0, 1], 23),
  ([3], 20),
  ([2, 0], 15),
  ([5, 1], 19),
  ([1, 2], 22),
  ([8], 24),
  ([2, 0], 21),
  ([0, 1], 25),
  ([11, 2], 26),
  ([8], 27),
  ([5, 0], 33),
  ([1, 0], 34),
  ([4, 0], 32),
  ([4, 0, 1], 35),
  ([13, 4], 28),
  ([6, 0, 1], 36),
  ([8, 3], 29),
  ([12, 0, 6], 30),
  ([3, 1, 0, 2], 31)]

private def adjOK : List (Fin 37) → List (List ℕ × Fin 37) → Bool
  | _, [] => true
  | past, (r, i) :: ys =>
    r.all (fun j => decide (j < past.length ∧ i ≠ past.getD j 0 ∧
      ((edge i).1 = (edge (past.getD j 0)).1 ∨ (edge i).1 = (edge (past.getD j 0)).2 ∨
        (edge i).2 = (edge (past.getD j 0)).1 ∨ (edge i).2 = (edge (past.getD j 0)).2))) &&
      adjOK (i :: past) ys

private theorem exhausted : canColour (trace.map Prod.fst) [] = false := by decide +kernel

private theorem adjLegal (f : Fin 37 → Fin 3) (h : internalProper f) :
    ∀ (ys : List (List ℕ × Fin 37)) (past : List (Fin 37)), adjOK past ys = true →
      legalTrace (ys.map fun p => (p.1, f p.2)) (past.map f)
  | [], _, _ => trivial
  | (r, i) :: ys, past, hb => by
    rw [adjOK, Bool.and_eq_true] at hb
    refine ⟨?_, adjLegal f h ys _ hb.2⟩
    rw [allowed, List.all_eq_true]
    intro j hj
    obtain ⟨hl, hne, ha⟩ := of_decide_eq_true (List.all_eq_true.mp hb.1 j hj)
    have e : (past.map f).getD j 0 = f (past.getD j 0) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getD_eq_getElem _ _ hl,
        List.getElem_map]
    rw [e]
    exact decide_eq_true (h _ _ hne (by unfold touches; tauto))

private theorem noThree (f : Fin 37 → Fin 3) (h : internalProper f) : False := by
  have hfalse := possibleOfTrace _ _ (adjLegal f h trace [] (by decide +kernel))
  rw [List.map_map] at hfalse
  exact Bool.false_ne_true (exhausted.symm.trans hfalse)

/-- Possible terminal records with at most three cuts in a single block. -/
private def singles : List Strip := [
  ⟨(false, false), (false, false), 0, 0, 2⟩,
  ⟨(false, false), (false, false), 3, 1, 2⟩,
  ⟨(false, false), (true, false), 2, 1, 2⟩,
  ⟨(false, false), (true, false), 3, 2, 2⟩,
  ⟨(false, false), (false, true), 2, 1, 2⟩,
  ⟨(false, false), (false, true), 3, 2, 2⟩,
  ⟨(true, false), (false, false), 2, 1, 2⟩,
  ⟨(true, false), (false, false), 3, 2, 2⟩,
  ⟨(true, false), (true, false), 2, 2, 2⟩,
  ⟨(true, false), (true, false), 3, 2, 2⟩,
  ⟨(true, false), (true, true), 2, 2, 1⟩,
  ⟨(true, false), (true, true), 3, 2, 2⟩,
  ⟨(false, true), (false, false), 2, 1, 2⟩,
  ⟨(false, true), (false, false), 3, 2, 2⟩,
  ⟨(false, true), (false, true), 2, 2, 2⟩,
  ⟨(false, true), (false, true), 3, 2, 2⟩,
  ⟨(false, true), (true, true), 2, 2, 1⟩,
  ⟨(false, true), (true, true), 3, 2, 2⟩,
  ⟨(true, true), (true, false), 2, 2, 1⟩,
  ⟨(true, true), (true, false), 3, 2, 2⟩,
  ⟨(true, true), (false, true), 2, 2, 1⟩,
  ⟨(true, true), (false, true), 3, 2, 2⟩,
  ⟨(true, true), (true, true), 0, 2, 0⟩,
  ⟨(true, true), (true, true), 3, 2, 1⟩]

/-- Possible terminal records with at most three cuts after at least two blocks. -/
private def chains : List Strip := [
  ⟨(false, false), (false, false), 0, 0, 2⟩,
  ⟨(false, false), (false, false), 3, 1, 2⟩,
  ⟨(false, false), (true, false), 2, 1, 2⟩,
  ⟨(false, false), (true, false), 3, 2, 2⟩,
  ⟨(false, false), (false, true), 2, 1, 2⟩,
  ⟨(false, false), (false, true), 3, 2, 2⟩,
  ⟨(false, false), (true, true), 2, 2, 2⟩,
  ⟨(false, false), (true, true), 3, 2, 2⟩,
  ⟨(true, false), (false, false), 2, 1, 2⟩,
  ⟨(true, false), (false, false), 3, 2, 2⟩,
  ⟨(true, false), (true, true), 2, 2, 1⟩,
  ⟨(true, false), (true, true), 3, 2, 2⟩,
  ⟨(false, true), (false, false), 2, 1, 2⟩,
  ⟨(false, true), (false, false), 3, 2, 2⟩,
  ⟨(false, true), (true, true), 2, 2, 1⟩,
  ⟨(false, true), (true, true), 3, 2, 2⟩,
  ⟨(true, true), (false, false), 2, 2, 2⟩,
  ⟨(true, true), (false, false), 3, 2, 2⟩,
  ⟨(true, true), (true, false), 2, 2, 1⟩,
  ⟨(true, true), (true, false), 3, 2, 2⟩,
  ⟨(true, true), (false, true), 2, 2, 1⟩,
  ⟨(true, true), (false, true), 3, 2, 2⟩,
  ⟨(true, true), (true, true), 0, 2, 0⟩,
  ⟨(true, true), (true, true), 3, 2, 1⟩]


private def auditCuts : List (List ℕ) → List Bool → ℕ → Bool
  | [], past, k => decide (4 ≤ k ∨ lastBlock past k ∈ singles)
  | r :: rs, past, k => if 4 ≤ k then true else
    [false,true].all (fun x => auditCuts rs (x :: past) (k + newCuts r past x))

private theorem cutGrows (xs : List (List ℕ × Bool)) (past : List Bool) (k : ℕ) :
    k ≤ (followCut xs past k).cut := by
  induction xs generalizing past k with
  | nil => exact le_rfl
  | cons rx xs ih =>
    exact le_trans (Nat.le_add_right _ _) (ih _ _)

private theorem verifiedCut (xs : List (List ℕ × Bool)) (past : List Bool) (k : ℕ)
    (h : auditCuts (xs.map Prod.fst) past k = true) :
    4 ≤ (followCut xs past k).cut ∨ followCut xs past k ∈ singles := by
  induction xs generalizing past k with
  | nil => exact of_decide_eq_true h
  | cons rx xs ih =>
    rcases rx with ⟨r,x⟩
    by_cases hk : 4 ≤ k
    · exact Or.inl (le_trans hk (cutGrows _ _ _))
    · simp only [List.map_cons, auditCuts, if_neg hk] at h
      exact ih _ _ (List.all_eq_true.mp h x (by cases x <;> decide))

private def cutRows : List (List ℕ) := [
[], [0], [], [2, 0], [1], [3, 0], [2, 0], [5, 4], [1], [8, 0], [], [6], [0], [0], [3, 1], [4, 3], [2], [7, 0], [2], [], [3, 0], [6, 1], [3, 0], [2, 0], [5, 4], [7, 1, 0]]

set_option maxHeartbeats 900000 in
private theorem audited : auditCuts cutRows [] 0 = true := by decide +kernel

private theorem blockOK (f : V → Bool) : 4 ≤ (block f).cut ∨ block f ∈ singles := by
  apply verifiedCut
  have h : (assignments f).map Prod.fst = (List.finRange 26).map earlier := by
    simp [assignments, List.map_map, Function.comp_def]
  rw [h]
  have rows : (List.finRange 26).map earlier = cutRows := by decide +kernel
  rw [rows]
  exact audited

private theorem extendChecked :
    (∀ x ∈ singles, ∀ y ∈ singles, 4 ≤ (join x y).cut ∨ join x y ∈ chains) ∧
    (∀ x ∈ chains, ∀ y ∈ singles, 4 ≤ (join x y).cut ∨ join x y ∈ chains) ∧
    (∀ x ∈ chains, cutCondition x) := by
  unfold cutCondition
  decide +kernel

private theorem joined {xs : List Strip} {x y : Strip}
    (h : ∀ a ∈ xs, ∀ b ∈ singles, 4 ≤ (join a b).cut ∨ join a b ∈ chains)
    (hx : 4 ≤ x.cut ∨ x ∈ xs) (hy : 4 ≤ y.cut ∨ y ∈ singles) :
    4 ≤ (join x y).cut ∨ join x y ∈ chains := by
  rcases hx with hx | hx
  · left; change 4 ≤ x.cut + y.cut + across x.right y.left; omega
  rcases hy with hy | hy
  · left; change 4 ≤ x.cut + y.cut + across x.right y.left; omega
  exact h x hx y hy

private theorem finishChain (fs : List (V → Bool)) (s : Strip)
    (hs : 4 ≤ s.cut ∨ s ∈ chains) : cutCondition ((fs.map block).foldl join s) := by
  induction fs generalizing s with
  | nil =>
    change cutCondition s
    rcases hs with hs | hs
    · left; omega
    · exact extendChecked.2.2 _ hs
  | cons f fs ih =>
    exact ih _ (joined extendChecked.2.1 hs (blockOK f))

theorem OMA.solution : type_of% @OMA.S_mo_210183.main := by
  intro m
  refine ⟨geometry m, ⟨fun _ => four, fun _ => 3, fun _ => 2,
    fun _ => fourWorks.1, fun _ => fourWorks.2⟩, ?_, ?_⟩
  · rintro ⟨c, a, b, h, _⟩
    exact noThree _ (h 0)
  · intro f g rest _
    exact finishChain rest _ (joined extendChecked.1 (blockOK f) (blockOK g))
