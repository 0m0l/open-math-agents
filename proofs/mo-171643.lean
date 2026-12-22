import OMAStatements.S_mo_171643

namespace OMA_mo_171643

open OMA.S_mo_171643

private theorem nodup_directionWords (n : ℕ) : (directionWords n).Nodup := by
  induction n with
  | zero => simp [directionWords]
  | succ n ih =>
    rw [directionWords, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun d _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine (List.nodup_finRange 6).imp ?_
    intro a b hab x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact fun h => hab (List.cons.inj h).1

/-- A repeated site in a prefix rules out every extension of that prefix. -/
private theorem count_words (rule : TurnRule) (runs : List ℕ)
    (p : SnakePoint) (seen : List SnakePoint) (past : List SnakeDir)
    (hseen : seen.Nodup) :
    latticeCount rule p seen past runs =
      (directionWords runs.length).countP (admissibleWord rule p seen past runs) := by
  induction runs generalizing p seen past with
  | nil =>
    simp [latticeCount, directionWords, admissibleWord, permitted, latticeTrace, hseen]
  | cons k ks ih =>
    rw [latticeCount, List.length_cons, directionWords, List.countP_flatMap]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp_apply, List.countP_map]
    let next := seen ++ segmentCells p d k
    change (if rule past d && decide next.Nodup then _ else 0) = _
    have head_iff (ds : List SnakeDir) :
        admissibleWord rule p seen past (k :: ks) (d :: ds) = true ↔
          rule past d = true ∧ permitted rule (d :: past) ds = true ∧
            (next ++ latticeTrace (advance p d k) ks ds).Nodup := by
      change ((rule past d && permitted rule (d :: past) ds) &&
        decide (seen ++ (segmentCells p d k ++ latticeTrace (advance p d k) ks ds)).Nodup) =
        true ↔ _
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
      constructor
      · rintro ⟨⟨hr, ht⟩, hn⟩
        exact ⟨hr, ht, by simpa only [next, List.append_assoc] using of_decide_eq_true hn⟩
      · rintro ⟨hr, ht, hn⟩
        exact ⟨⟨hr, ht⟩, decide_eq_true (by simpa only [next, List.append_assoc] using hn)⟩
    by_cases h : rule past d = true ∧ next.Nodup
    · rw [if_pos (Bool.and_eq_true_iff.mpr ⟨h.1, decide_eq_true h.2⟩),
        ih (advance p d k) next (d :: past) h.2]
      apply List.countP_congr
      intro ds _
      change (permitted rule (d :: past) ds &&
        decide (next ++ latticeTrace (advance p d k) ks ds).Nodup) = true ↔
        admissibleWord rule p seen past (k :: ks) (d :: ds) = true
      rw [head_iff, Bool.and_eq_true_iff, h.1]
      simp only [true_and, eq_self, decide_eq_true_eq]
    · have htest : (rule past d && decide next.Nodup) ≠ true := by simpa using h
      rw [if_neg htest]
      have hbad (ds : List SnakeDir) :
          admissibleWord rule p seen past (k :: ks) (d :: ds) = false := by
        apply Bool.eq_false_iff.mpr
        intro hd
        obtain ⟨hr, _, hn⟩ := (head_iff ds).mp hd
        exact h ⟨hr, hn.of_append_left⟩
      simp [Function.comp_def, hbad]

private theorem mem_cubeDFS (n : ℕ) (p : SnakePoint) (seen : Finset SnakePoint)
    (w : List SnakeDir) :
    w ∈ cubeDFS p seen n ↔ w.length = n ∧ cubeWalk p seen w := by
  induction n generalizing p seen w with
  | zero => cases w <;> simp [cubeDFS, cubeWalk]
  | succ n ih =>
    have mem_branch (w : List SnakeDir) (d : SnakeDir) :
        w ∈ (if inCube (advance p d 1) ∧ advance p d 1 ∉ seen then
          (cubeDFS (advance p d 1) (insert (advance p d 1) seen) n).image (List.cons d)
          else ∅) ↔
        (inCube (advance p d 1) ∧ advance p d 1 ∉ seen) ∧
          ∃ v, (v.length = n ∧ cubeWalk (advance p d 1) (insert (advance p d 1) seen) v) ∧
            d :: v = w := by
      split <;> simp_all [Finset.mem_image]
    cases w <;>
      simp [cubeDFS, Finset.mem_biUnion, mem_branch, cubeWalk, and_assoc, and_left_comm, and_comm]

private theorem mem_cubeSignatures (r : List ℕ) :
    r ∈ cubeSignatures ↔ physicalSignature r := by
  simp [cubeSignatures, physicalSignature, Finset.mem_biUnion, Finset.mem_image, mem_cubeDFS,
    and_assoc]

private theorem mem_optBy {α : Type*} [DecidableEq α] (choices : Finset α)
    (cost : α → ℕ) (maximize : Bool) (r : α) :
    r ∈ optBy choices cost maximize ↔ r ∈ choices ∧
      ∀ s ∈ choices, if maximize then cost s ≤ cost r else cost r ≤ cost s := by
  classical
  by_cases hr : r ∈ choices
  · have hm : cost r ∈ choices.image cost := Finset.mem_image_of_mem cost hr
    have hn : (choices.image cost).Nonempty := ⟨cost r, hm⟩
    simp only [optBy, dif_pos hn, Finset.mem_filter, hr, true_and]
    cases maximize
    · simp only [Bool.false_eq_true, if_false]
      constructor
      · intro h s hs
        rw [h]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem cost hs)
      · intro h
        refine le_antisymm (Finset.le_min' _ hn _ fun y hy => ?_) (Finset.min'_le _ _ hm)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        exact h s hs
    · simp only [if_true]
      constructor
      · intro h s hs
        rw [h]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem cost hs)
      · intro h
        refine le_antisymm (Finset.le_max' _ _ hm) (Finset.max'_le _ hn _ fun y hy => ?_)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        exact h s hs
  · by_cases hn : (choices.image cost).Nonempty <;> simp [optBy, hn, hr]

private def vertical (d : SnakeDir) : Bool := snakeAxis d == 2

private def offAxes (a b d : SnakeDir) : Bool :=
  decide (snakeAxis d ≠ snakeAxis a ∧ snakeAxis d ≠ snakeAxis b)

private theorem offAxes_first_two : offAxes 0 2 = vertical := by
  funext d
  fin_cases d <;> rfl

private theorem vertical_directions :
    ∀ d : SnakeDir, vertical d = true ↔ d = 4 ∨ d = 5 := by decide

/-- Before any vertical step has occurred, the first vertical direction must be positive. -/
private theorem permitted_normalized_tail (ds : List SnakeDir) (a b : SnakeDir)
    (past : List SnakeDir) :
    permitted normalizedTurn (a :: b :: past) ds = true ↔
      permitted turnAllowed (a :: b :: past) ds = true ∧
        ((a :: b :: past).any vertical = true ∨ ds.find? vertical ≠ some 5) := by
  induction ds generalizing a b past with
  | nil => simp [permitted]
  | cons d ds ih =>
    have head_rule : normalizedTurn (a :: b :: past) d =
        (turnAllowed (a :: b :: past) d && (d != 5 || (a :: b :: past).any vertical)) := rfl
    simp only [permitted, head_rule, Bool.and_eq_true, ih, Bool.or_eq_true, bne_iff_ne,
      List.find?_cons, List.any_cons (a := d)]
    cases hd : vertical d with
    | false =>
      have hne : d ≠ 5 := by
        intro h
        subst d
        contradiction
      simp [hne, and_assoc]
    | true =>
      rcases (vertical_directions d).mp hd with rfl | rfl
      · simp [show (4 : SnakeDir) ≠ 5 by decide]
      · simp
        tauto

private theorem permitted_normalized (a b : SnakeDir) (ds : List SnakeDir) :
    permitted normalizedTurn [] (a :: b :: ds) = true ↔
      a = 0 ∧ b = 2 ∧ permitted turnAllowed [b, a] ds = true ∧
        ds.find? vertical ≠ some 5 := by
  simp only [permitted, normalizedTurn, Bool.and_eq_true, beq_iff_eq,
    permitted_normalized_tail]
  constructor
  · rintro ⟨rfl, rfl, h, hzero | hfind⟩
    · contradiction
    · exact ⟨rfl, rfl, h, hfind⟩
  · rintro ⟨rfl, rfl, h, hfind⟩
    exact ⟨rfl, rfl, h, Or.inr hfind⟩

private theorem permitted_map (f : SnakeDir → SnakeDir) (hf : IsFrame f)
    (ds past : List SnakeDir) :
    permitted turnAllowed (past.map f) (ds.map f) = permitted turnAllowed past ds := by
  induction ds generalizing past with
  | nil => rfl
  | cons d ds ih =>
    have ht : turnAllowed (past.map f) (f d) = turnAllowed past d := by
      cases past <;> simp [turnAllowed, hf.2]
    simpa only [List.map_cons, permitted, ht] using
      congrArg (fun ok => turnAllowed past d && ok) (ih (d :: past))

private theorem find_vertical_map (f : SnakeDir → SnakeDir) (hf : IsFrame f)
    {a b : SnakeDir} (ha : f a = 0) (hb : f b = 2) (ds : List SnakeDir) :
    (ds.map f).find? vertical = (ds.find? (offAxes a b)).map f := by
  have h : offAxes (f a) (f b) ∘ f = offAxes a b := by
    funext d
    simp [offAxes, hf.2]
  rw [ha, hb, offAxes_first_two] at h
  rw [List.find?_map, h]

private def frameFor (a b c d : SnakeDir) : SnakeDir :=
  if d = a then 0 else if snakeAxis d = snakeAxis a then 1
  else if d = b then 2 else if snakeAxis d = snakeAxis b then 3
  else if d = c then 4 else 5

private theorem frameFor_spec :
    ∀ a b c : SnakeDir, snakeAxis a ≠ snakeAxis b → offAxes a b c = true →
      IsFrame (frameFor a b c) ∧ frameFor a b c a = 0 ∧ frameFor a b c b = 2 ∧
        frameFor a b c c = 4 := by
  unfold IsFrame
  decide

private theorem exists_offAxes :
    ∀ a b : SnakeDir, snakeAxis a ≠ snakeAxis b → ∃ c, offAxes a b c = true := by decide

private theorem normalization_exists (a b : SnakeDir) (ds : List SnakeDir)
    (h : permitted turnAllowed [] (a :: b :: ds) = true) :
    ∃ f, IsFrame f ∧ permitted normalizedTurn [] ((a :: b :: ds).map f) = true := by
  have ⟨hab, htail⟩ : snakeAxis a ≠ snakeAxis b ∧ permitted turnAllowed [b, a] ds = true := by
    simpa [permitted, turnAllowed, ne_comm] using h
  obtain ⟨c, hc, hfind⟩ : ∃ c, offAxes a b c = true ∧
      (ds.find? (offAxes a b) = none ∨ ds.find? (offAxes a b) = some c) := by
    cases hw : ds.find? (offAxes a b) with
    | none =>
      obtain ⟨c, hc⟩ := exists_offAxes a b hab
      exact ⟨c, hc, Or.inl rfl⟩
    | some c =>
      exact ⟨c, (List.find?_eq_some_iff_append.mp hw).1, Or.inr rfl⟩
  obtain ⟨hf, ha, hb, hc'⟩ := frameFor_spec a b c hab hc
  refine ⟨frameFor a b c, hf, (permitted_normalized _ _ _).mpr ⟨ha, hb, ?_, ?_⟩⟩
  · simpa only [List.map_cons, List.map_nil] using
      (permitted_map (frameFor a b c) hf ds [b, a]).trans htail
  · rw [find_vertical_map _ hf ha hb]
    rcases hfind with hw | hw <;> simp [hw, hc', show (4 : SnakeDir) ≠ 5 by decide]

private theorem direction_eq_of_pair :
    ∀ e d t : SnakeDir, d ≠ e → t ≠ e →
      snakeAxis d = snakeAxis e → snakeAxis t = snakeAxis e → t = d := by decide

/-- A frame fixing one direction also fixes its opposite. -/
private theorem fixes_axis (f : SnakeDir → SnakeDir) (hf : IsFrame f)
    {e d : SnakeDir} (he : f e = e) (hd : snakeAxis d = snakeAxis e) : f d = d := by
  by_cases hde : d = e
  · simpa only [hde] using he
  · have hne : f d ≠ e := fun h => hde (hf.1 _ _ (h.trans he.symm))
    exact direction_eq_of_pair e d (f d) hde hne hd
      (((hf.2 d e).mpr hd).trans (congrArg snakeAxis he))

private theorem all_axes :
    ∀ d : SnakeDir, snakeAxis d = snakeAxis 0 ∨ snakeAxis d = snakeAxis 2 ∨
      snakeAxis d = snakeAxis 4 := by decide

private theorem normalization_unique (f : SnakeDir → SnakeDir) (hf : IsFrame f)
    (a b : SnakeDir) (ds : List SnakeDir)
    (h : permitted normalizedTurn [] (a :: b :: ds) = true)
    (hm : permitted normalizedTurn [] ((a :: b :: ds).map f) = true) :
    (a :: b :: ds).map f = a :: b :: ds := by
  obtain ⟨rfl, rfl, _, hfind⟩ := (permitted_normalized _ _ _).mp h
  obtain ⟨h0, h2, _, hmfind⟩ := (permitted_normalized _ _ _).mp hm
  simp only [List.map_cons, h0, h2, List.cons.injEq, true_and]
  have hmap := find_vertical_map f hf h0 h2 ds
  rw [offAxes_first_two] at hmap
  cases hw : ds.find? vertical with
  | none =>
    simpa only [List.map_id_fun, id_eq] using
      (List.map_congr_left (g := id) fun d hd => by
        have hplane : ¬ vertical d := List.find?_eq_none.mp hw d hd
        rcases all_axes d with hx | hy | hz
        · exact fixes_axis f hf h0 hx
        · exact fixes_axis f hf h2 hy
        · change snakeAxis d = 2 at hz
          exact (hplane (by simpa [vertical] using hz)).elim)
  | some d =>
    have hz : vertical d = true := (List.find?_eq_some_iff_append.mp hw).1
    have hd : d = 4 := ((vertical_directions d).mp hz).resolve_right (by simpa [hw] using hfind)
    subst d
    have hfz : vertical (f 4) = true :=
      (List.find?_eq_some_iff_append.mp (hmap.trans (congrArg (Option.map f) hw))).1
    have h4 : f 4 = 4 := ((vertical_directions _).mp hfz).resolve_right
      (by simpa [hmap, hw] using hmfind)
    simpa only [List.map_id_fun, id_eq] using
      (List.map_congr_left (g := id) fun d _ => by
        rcases all_axes d with hx | hy | hz
        · exact fixes_axis f hf h0 hx
        · exact fixes_axis f hf h2 hy
        · exact fixes_axis f hf h4 hz)

end OMA_mo_171643

open OMA.S_mo_171643 in
theorem OMA.solution : type_of% @OMA.S_mo_171643.main := by
  refine ⟨?_, OMA_mo_171643.normalization_exists, ?_, ?_⟩
  · intro runs _
    rw [List.toFinset_card_of_nodup ((OMA_mo_171643.nodup_directionWords _).filter _),
      ← List.countP_eq_length_filter]
    exact OMA_mo_171643.count_words _ _ _ _ _ (by simp)
  · intro f hf a b ds
    exact OMA_mo_171643.normalization_unique f hf a b ds
  · intro r maximize
    rw [optimalSignatures, OMA_mo_171643.mem_optBy]
    simp only [OMA_mo_171643.mem_cubeSignatures]
