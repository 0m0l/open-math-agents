import OMAStatements.S_oeis_a257401

namespace OeisA257401

open Function

/-! ## Section 1. Problem Definitions and Slice-Group Algebra -/

/-- A face specifies an axis and its positive or negative side. -/
abbrev Face := Fin 3 × Bool

/-- A sticker position specifies its cubie's coordinates and its facing.
Nonexterior positions have no sticker. -/
abbrev StickerPosition (n : ℕ) := (Fin 3 → Fin n) × Face

/-- A partial sticker coloring of the `n x n x n` cube. -/
abbrev Coloring (n : ℕ) := StickerPosition n → Option Face

/-- The canonical solved coloring, assigning `some face` to each exterior sticker and `none`
to nonexterior positions. -/
def solvedColoring (n : ℕ) : Coloring n := fun (pos, face) =>
  let exterior := if face.2 then (pos face.1).val + 1 = n else (pos face.1).val = 0
  if exterior then some face else none

/-- A state is solved when each face is uniform and the six colors differ. -/
def IsSolved {n : ℕ} (state : Coloring n) : Prop :=
  ∃ colors : Equiv.Perm Face, ∀ s, state s = (solvedColoring n s).map colors

/-- Rotate one slice by 90 degrees, acting on both the cubie location and
the orientation of its stickers. -/
def quarterTurn {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) : StickerPosition n :=
  if s.1 axis = layer then
    let u := axis + 1
    let v := axis + 2
    let position := fun i =>
      if i = u then (s.1 v).rev else if i = v then s.1 u else s.1 i
    let face :=
      if s.2.1 = u then (v, s.2.2) else if s.2.1 = v then (u, !s.2.2) else s.2
    (position, face)
  else s

/-- A single slice move in the half-turn slice metric (`turns` represents 1, 2, or 3 quarter
turns of `layer` orthogonal to `axis`). -/
structure Move (n : ℕ) where
  /-- Coordinate axis orthogonal to the rotated slice. -/
  axis : Fin 3
  /-- Slice index along `axis`. -/
  layer : Fin n
  /-- Quarter-turn count minus one (`0`, `1`, `2` correspond to 90, 180, 270 degrees). -/
  turns : Fin 3

/-- Apply one slice move to a coloring by precomposition. -/
def applyMove {n : ℕ} (state : Coloring n) (move : Move n) : Coloring n :=
  state ∘ (quarterTurn move.axis move.layer)^[move.turns.val + 1]

/-- Least number of moves to get from a reachable state to a solved one. -/
noncomputable def solveDistance {n : ℕ} (state : Coloring n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), moves.length = d ∧
    IsSolved (moves.foldl applyMove state)}

/-- Worst-case half-turn slice distance (God's number) of the `n x n x n` Rubik's cube. -/
noncomputable def diameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    solveDistance (moves.foldl applyMove (solvedColoring n)) = d}

/-- Predicate selecting strict quarter-turns (90 or 270 degrees, excluding 180-degree turns). -/
def Move.IsQuarterTurn {n : ℕ} (move : Move n) : Prop :=
  move.turns.val = 0 ∨ move.turns.val = 2

/-- Least number of quarter-turn slice moves from a state to a solved one. -/
noncomputable def quarterTurnSolveDistance {n : ℕ} (state : Coloring n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), (∀ m ∈ moves, m.IsQuarterTurn) ∧
    moves.length = d ∧ IsSolved (moves.foldl applyMove state)}

/-- Worst-case quarter-turn slice distance of the `n x n x n` Rubik's cube. -/
noncomputable def quarterTurnDiameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    quarterTurnSolveDistance (moves.foldl applyMove (solvedColoring n)) = d}

/-- Exterior sticker positions lying on the boundary of the `n x n x n` cube. -/
def IsExterior {n : ℕ} (s : StickerPosition n) : Prop :=
  if s.2.2 then (s.1 s.2.1).val + 1 = n else (s.1 s.2.1).val = 0

/-- Apply one slice move to a sticker-position map by right composition. -/
def applyPermMove {n : ℕ} (g : StickerPosition n → StickerPosition n)
    (move : Move n) : StickerPosition n → StickerPosition n :=
  g ∘ (quarterTurn move.axis move.layer)^[move.turns.val + 1]

/-- A sticker-position transformation is supercube-solved if it fixes every exterior sticker. -/
def IsSupercubeSolved {n : ℕ} (g : StickerPosition n → StickerPosition n) : Prop :=
  ∀ s : StickerPosition n, IsExterior s → g s = s

/-- Least number of half-turn slice moves restoring all exterior stickers to the identity. -/
noncomputable def supercubeSolveDistance {n : ℕ}
    (g : StickerPosition n → StickerPosition n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), moves.length = d ∧
    IsSupercubeSolved (moves.foldl applyPermMove g)}

/-- Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group in the half-turn
slice metric. -/
noncomputable def supercubeDiameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    supercubeSolveDistance (moves.foldl applyPermMove id) = d}

/-- Least number of quarter-turn slice moves restoring all exterior stickers to the identity. -/
noncomputable def supercubeQTSolveDistance {n : ℕ}
    (g : StickerPosition n → StickerPosition n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), (∀ m ∈ moves, m.IsQuarterTurn) ∧
    moves.length = d ∧ IsSupercubeSolved (moves.foldl applyPermMove g)}

/-- Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group in the quarter-turn
slice metric. -/
noncomputable def supercubeQTDiameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    supercubeQTSolveDistance (moves.foldl applyPermMove id) = d}


section Helpers
open Equiv.Perm (mul_apply sign one_apply)
open Equiv (Perm swap_apply_of_ne_of_ne swap_apply_right mulLeft)
open Real (exp log_pos exp_pos log_exp exp_log add_one_le_exp exp_le_exp exp_add exp_neg
  log_le_log exp_nat_mul log_nonneg log_mul log_pow)
open Fintype (card card_pi card_fin card_congr card_piFinset mem_piFinset card_pos sum_equiv
  card_prod sum_prod_type card_coe card_ne_zero card_finset)
open Finset (univ mem_filter mem_univ card_bij sum_congr prod_const card_univ mem_product
  mem_range filter_congr card_le_card sum_le_sum sum_nonneg prod_nonneg mem_Ico mem_image
  mem_biUnion sum_const mul_sum sum_mul sum_comm mem_erase sum_add_distrib sum_sub_distrib
  prod_div_distrib disjoint_left card_union_of_disjoint card_eq_sum_card_fiberwise card_product
  card_le_univ mem_union card_union_le card_image_le card_biUnion_le prod_mul_distrib prod_pow
  subset_univ nonempty_iff_ne_empty sum_ite_eq mem_insert_self prod_insert card_empty
  eq_univ_iff_forall sum_fiberwise_of_maps_to card_filter_add_card_filter_not)
open List (finRange map_cons map_append map_map map_nil prod_cons prod_append prod_nil length_map
  length_finRange getElem_map getElem_finRange mem_map mem_singleton mem_flatMap not_mem_nil
  mem_cons_self mem_cons_of_mem flatMap_cons flatMap_append flatMap_nil flatMap_map nodup_cons
  nodup_finRange finRange_succ finRange_zero getElem_append_left getElem_append_right
  length_append length_singleton mem_append mem_cons mem_finRange ext_getElem
  pairwise_iff_getElem cons_append nil_append replicate_add mem_of_mem_filter map_congr_left)
open Nat (factorial cast_nonneg cast_pos cast_mul cast_add cast_pow cast_sub cast_prod cast_sum
  cast_zero cast_one cast_ne_zero mul_le_mul_right mul_le_mul_left ceil_lt_add_one le_ceil
  exists_eq_add_of_le sub_add_cancel succ_le_of_lt div_lt_iff_lt_mul one_lt_cast)

private instance fintypeMove (n : ℕ) : Fintype (Move n) :=
  Fintype.ofEquiv (Fin 3 × Fin n × Fin 3)
    { toFun := fun ⟨a, l, t⟩ => ⟨a, l, t⟩
      invFun := fun m => (m.axis, m.layer, m.turns)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private instance decIsExterior {n : ℕ} (s : StickerPosition n) : Decidable (IsExterior s) := by
  unfold IsExterior
  exact inferInstance

private lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private lemma fin3_add1_ne (a : Fin 3) : a + 1 ≠ a := by
  fin_cases a <;> intro h <;> cases h

private lemma fin3_add2_ne (a : Fin 3) : a + 2 ≠ a := by
  fin_cases a <;> intro h <;> cases h

private lemma fin3_add1_ne_add2 (a : Fin 3) : a + 1 ≠ a + 2 := by
  fin_cases a <;> intro h <;> cases h

private lemma fin3_trichotomy (a i : Fin 3) : i = a ∨ i = a + 1 ∨ i = a + 2 := by
  fin_cases a <;> fin_cases i <;> simp

private lemma quarterTurn_axis_coord {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) : (quarterTurn axis layer s).1 axis = s.1 axis := by
  unfold quarterTurn
  split_ifs with h
  · simp [fin3_add1_ne axis |>.symm, fin3_add2_ne axis |>.symm]
  · rfl

private lemma quarterTurn_iter_four {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) : (quarterTurn axis layer)^[4] s = s := by
  rcases s with ⟨pos, fax, fb⟩
  by_cases h : pos axis = layer
  · have hne1 : axis ≠ axis + 1 := (fin3_add1_ne axis).symm
    have hne2 : axis ≠ axis + 2 := (fin3_add2_ne axis).symm
    have h21 : axis + 2 ≠ axis + 1 := (fin3_add1_ne_add2 axis).symm
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, quarterTurn,
      h, hne1, hne2, h21, ↓reduceIte, Fin.rev_rev]
    refine Prod.ext (funext fun i => ?_) ?_
    · rcases fin3_trichotomy axis i with rfl | rfl | rfl <;>
        simp [hne1, hne2, h21]
    · rcases fin3_trichotomy axis fax with rfl | rfl | rfl <;>
        simp [hne1, hne2, h21]
  · simp [Function.iterate_succ_apply', quarterTurn, h]

private def qtPerm {n : ℕ} (axis : Fin 3) (layer : Fin n) :
    Perm (StickerPosition n) where
  toFun := quarterTurn axis layer
  invFun := (quarterTurn axis layer)^[3]
  left_inv s := quarterTurn_iter_four axis layer s
  right_inv s := by
    change (quarterTurn axis layer)^[4] s = s
    exact quarterTurn_iter_four axis layer s

private lemma qtPerm_pow_apply {n : ℕ} (axis : Fin 3) (layer : Fin n) (k : ℕ)
    (s : StickerPosition n) :
    ((qtPerm axis layer ^ k) s) = (quarterTurn axis layer)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply, ih, Function.iterate_succ_apply']
    rfl

private lemma qtPw4 {n : ℕ} (axis : Fin 3) (layer : Fin n) :
    qtPerm axis layer ^ 4 = 1 := by
  apply Equiv.ext
  intro s
  rw [qtPerm_pow_apply, quarterTurn_iter_four, one_apply]

private def movePerm {n : ℕ} (m : Move n) : Perm (StickerPosition n) :=
  qtPerm m.axis m.layer ^ (m.turns.val + 1)

private def wordPerm {n : ℕ} (ms : List (Move n)) : Perm (StickerPosition n) :=
  (ms.map movePerm).prod

private lemma wpNil {n : ℕ} : wordPerm ([] : List (Move n)) = 1 := rfl

private lemma wpCns {n : ℕ} (m : Move n) (ms : List (Move n)) :
    wordPerm (m :: ms) = movePerm m * wordPerm ms := by
  simp [wordPerm]

private lemma wordPerm_append {n : ℕ} (ms₁ ms₂ : List (Move n)) :
    wordPerm (ms₁ ++ ms₂) = wordPerm ms₁ * wordPerm ms₂ := by
  simp [wordPerm, map_append, prod_append]

private lemma applyPermMove_eq {n : ℕ} (g : StickerPosition n → StickerPosition n)
    (m : Move n) : applyPermMove g m = g ∘ movePerm m := by
  funext s
  simp [applyPermMove, movePerm, qtPerm_pow_apply]

private lemma foldl_applyPermMove {n : ℕ} (g : StickerPosition n → StickerPosition n)
    (ms : List (Move n)) : ms.foldl applyPermMove g = g ∘ wordPerm ms := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldl_cons, applyPermMove_eq, ih, wpCns]
    rfl

private lemma applyMove_eq {n : ℕ} (st : Coloring n) (m : Move n) :
    applyMove st m = st ∘ movePerm m := by
  funext s
  simp [applyMove, movePerm, qtPerm_pow_apply]

private lemma foldl_applyMove {n : ℕ} (st : Coloring n) (ms : List (Move n)) :
    ms.foldl applyMove st = st ∘ wordPerm ms := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldl_cons, applyMove_eq, ih, wpCns]
    rfl

private def invMove {n : ℕ} (m : Move n) : Move n :=
  ⟨m.axis, m.layer, m.turns.rev⟩

private lemma movePerm_invMove {n : ℕ} (m : Move n) :
    movePerm (invMove m) = (movePerm m)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  simp only [movePerm, invMove, ← pow_add]
  have hsum : m.turns.rev.val + 1 + (m.turns.val + 1) = 4 := by
    have := m.turns.isLt
    simp only [Fin.val_rev]
    omega
  rw [hsum, qtPw4]

private lemma invMove_isQuarterTurn {n : ℕ} {m : Move n} (hm : m.IsQuarterTurn) :
    (invMove m).IsQuarterTurn := by
  simp only [Move.IsQuarterTurn, invMove, Fin.val_rev] at hm ⊢
  omega

private def invWord {n : ℕ} (ms : List (Move n)) : List (Move n) :=
  ms.reverse.map invMove

private lemma invWord_length {n : ℕ} (ms : List (Move n)) :
    (invWord ms).length = ms.length := by
  simp [invWord]

private lemma wordPerm_invWord {n : ℕ} (ms : List (Move n)) :
    wordPerm (invWord ms) = (wordPerm ms)⁻¹ := by
  induction ms with
  | nil => simp [invWord, wordPerm]
  | cons m ms ih =>
    simp only [invWord, List.reverse_cons, map_append, List.map_singleton,
      wordPerm_append, wpCns, wpNil, mul_one, movePerm_invMove, mul_inv_rev]
    exact congrArg (· * (movePerm m)⁻¹) ih

private lemma invWord_isQuarterTurn {n : ℕ} {ms : List (Move n)}
    (hms : ∀ m ∈ ms, m.IsQuarterTurn) : ∀ m ∈ invWord ms, m.IsQuarterTurn := by
  intro m hm
  simp only [invWord, mem_map, List.mem_reverse] at hm
  rcases hm with ⟨m', hm', rfl⟩
  exact invMove_isQuarterTurn (hms m' hm')

private def moveToQT {n : ℕ} (m : Move n) : List (Move n) :=
  if m.turns.val = 1 then [⟨m.axis, m.layer, 0⟩, ⟨m.axis, m.layer, 0⟩] else [m]

private lemma moveToQT_isQuarterTurn {n : ℕ} (m : Move n) :
    ∀ m' ∈ moveToQT m, m'.IsQuarterTurn := by
  unfold moveToQT
  split_ifs with h
  · intro m' hm'
    simp only [mem_cons, not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl <;> left <;> rfl
  · intro m' hm'
    rw [mem_singleton.mp hm']
    have := m.turns.isLt
    unfold Move.IsQuarterTurn
    omega

private lemma moveToQT_length_le {n : ℕ} (m : Move n) : (moveToQT m).length ≤ 2 := by
  unfold moveToQT
  split_ifs <;> simp

private lemma wordPerm_moveToQT {n : ℕ} (m : Move n) :
    wordPerm (moveToQT m) = movePerm m := by
  unfold moveToQT
  split_ifs with h
  · simp [wordPerm, movePerm, h, sq]
  · simp [wordPerm]

private def wordToQT {n : ℕ} (ms : List (Move n)) : List (Move n) :=
  ms.flatMap moveToQT

private lemma wordToQT_isQuarterTurn {n : ℕ} (ms : List (Move n)) :
    ∀ m ∈ wordToQT ms, m.IsQuarterTurn := by
  intro m hm
  simp only [wordToQT, mem_flatMap] at hm
  rcases hm with ⟨m', _, hm⟩
  exact moveToQT_isQuarterTurn m' m hm

private lemma wordToQT_length_le {n : ℕ} (ms : List (Move n)) :
    (wordToQT ms).length ≤ 2 * ms.length := by
  induction ms with
  | nil => simp [wordToQT]
  | cons m ms ih =>
    simp only [wordToQT, flatMap_cons, length_append, List.length_cons]
    have := moveToQT_length_le m
    change (moveToQT m).length + (wordToQT ms).length ≤ 2 * (ms.length + 1)
    omega

private lemma wordPerm_wordToQT {n : ℕ} (ms : List (Move n)) :
    wordPerm (wordToQT ms) = wordPerm ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change wordPerm (moveToQT m ++ wordToQT ms) = wordPerm (m :: ms)
    rw [wordPerm_append, wordPerm_moveToQT, wpCns, ih]

private lemma solvedColoring_eq {n : ℕ} (s : StickerPosition n) :
    solvedColoring n s = if IsExterior s then some s.2 else none := by
  cases s
  rfl

private lemma isExterior_quarterTurn {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) : IsExterior (quarterTurn axis layer s) ↔ IsExterior s := by
  rcases s with ⟨pos, fax, fb⟩
  unfold quarterTurn
  split_ifs with h
  · have hne1 : axis ≠ axis + 1 := (fin3_add1_ne axis).symm
    have hne2 : axis ≠ axis + 2 := (fin3_add2_ne axis).symm
    have h21 : axis + 2 ≠ axis + 1 := (fin3_add1_ne_add2 axis).symm
    dsimp only
    rcases fin3_trichotomy axis fax with rfl | rfl | rfl
    · simp [IsExterior, hne1, hne2]
    · cases fb <;> simp [IsExterior, h21]
    · have hlt : (pos (axis + 2)).val < n := (pos (axis + 2)).isLt
      have hrev : (pos (axis + 2)).rev.val = n - ((pos (axis + 2)).val + 1) := Fin.val_rev _
      have hm_eq : ∀ m : ℕ, m < n →
          ((n - (m + 1) + 1 = n ↔ m = 0) ∧ (n - (m + 1) = 0 ↔ m + 1 = n)) := by
        intro m hm; omega
      cases fb
      · simp only [IsExterior, h21, ↓reduceIte, Bool.not_false, hrev]; exact (hm_eq _ hlt).1
      · simp only [IsExterior, h21, ↓reduceIte, Bool.not_true, hrev]; exact (hm_eq _ hlt).2
  · exact Iff.rfl

private lemma isExterior_qtPerm {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) : IsExterior (qtPerm axis layer s) ↔ IsExterior s :=
  isExterior_quarterTurn axis layer s

private lemma isExterior_wordPerm {n : ℕ} (ms : List (Move n)) (s : StickerPosition n) :
    IsExterior (wordPerm ms s) ↔ IsExterior s := by
  have hmove : ∀ (m : Move n) (t : StickerPosition n),
      IsExterior (movePerm m t) ↔ IsExterior t := by
    intro m t
    simp only [movePerm]
    generalize m.turns.val + 1 = k
    induction k generalizing t with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [pow_succ', mul_apply]
      exact (isExterior_qtPerm _ _ _).trans (ih t)
  induction ms generalizing s with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    rw [wpCns, mul_apply]
    exact (hmove m _).trans (ih s)

private lemma isSolved_solvedColoring (n : ℕ) : IsSolved (solvedColoring n) :=
  ⟨Equiv.refl Face, fun s => by cases solvedColoring n s <;> rfl⟩

private lemma isSolved_of_supercubeSolved {n : ℕ} {ms sol : List (Move n)}
    (h : IsSupercubeSolved (sol.foldl applyPermMove (ms.foldl applyPermMove id))) :
    IsSolved (sol.foldl applyMove (ms.foldl applyMove (solvedColoring n))) := by
  refine ⟨Equiv.refl Face, fun s => ?_⟩
  simp only [foldl_applyMove, Function.comp_apply]
  have hcomp : wordPerm ms (wordPerm sol s) =
      (sol.foldl applyPermMove (ms.foldl applyPermMove id)) s := by
    simp [foldl_applyPermMove]
  by_cases hext : IsExterior s
  · rw [hcomp, h s hext]
    cases solvedColoring n s <;> rfl
  · have hext' : ¬ IsExterior (wordPerm ms (wordPerm sol s)) := by
      rwa [isExterior_wordPerm, isExterior_wordPerm]
    rw [solvedColoring_eq, if_neg hext', solvedColoring_eq, if_neg hext]
    rfl

private lemma diameter_le_of_qt_bound {n : ℕ} (B : ℕ)
    (h : ∀ ms : List (Move n), ∃ sol : List (Move n),
      (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ B ∧
      IsSolved (sol.foldl applyMove (ms.foldl applyMove (solvedColoring n)))) :
    quarterTurnDiameter n ≤ B := by
  unfold quarterTurnDiameter
  refine csSup_le' ?_
  rintro d ⟨ms, rfl⟩
  rcases h ms with ⟨sol, hqt, hlen, hsol⟩
  exact le_trans (Nat.sInf_le ⟨sol, hqt, rfl, hsol⟩) hlen

private lemma diameter_le_quarterTurnDiameter (n : ℕ)
    (hB : ∃ B : ℕ, ∀ ms : List (Move n), ∃ sol : List (Move n),
      (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ B ∧
      IsSolved (sol.foldl applyMove (ms.foldl applyMove (solvedColoring n)))) :
    diameter n ≤ quarterTurnDiameter n := by
  rcases hB with ⟨B, hB⟩
  have hbdd : BddAbove {d : ℕ | ∃ ms : List (Move n),
      quarterTurnSolveDistance (ms.foldl applyMove (solvedColoring n)) = d} := by
    refine ⟨B, ?_⟩
    rintro d ⟨ms, rfl⟩
    rcases hB ms with ⟨sol, hqt, hlen, hsol⟩
    exact le_trans (Nat.sInf_le ⟨sol, hqt, rfl, hsol⟩) hlen
  unfold diameter
  refine csSup_le' ?_
  rintro d ⟨ms, rfl⟩
  have hle : solveDistance (ms.foldl applyMove (solvedColoring n)) ≤
      quarterTurnSolveDistance (ms.foldl applyMove (solvedColoring n)) := by
    rcases hB ms with ⟨sol₀, hqt₀, _, hsol₀⟩
    refine csInf_le_csInf (OrderBot.bddBelow _) ⟨sol₀.length, sol₀, hqt₀, rfl, hsol₀⟩ ?_
    rintro k ⟨sol, _, rfl, hsol⟩
    exact ⟨sol, rfl, hsol⟩
  exact le_trans hle (le_csSup hbdd ⟨ms, rfl⟩)

private lemma supercubeQTDiameter_le_of_bound {n : ℕ} (B : ℕ)
    (h : ∀ ms : List (Move n), ∃ sol : List (Move n),
      (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ B ∧
      IsSupercubeSolved (sol.foldl applyPermMove (ms.foldl applyPermMove id))) :
    supercubeQTDiameter n ≤ B := by
  unfold supercubeQTDiameter
  refine csSup_le' ?_
  rintro d ⟨ms, rfl⟩
  rcases h ms with ⟨sol, hqt, hlen, hsol⟩
  exact le_trans (Nat.sInf_le ⟨sol, hqt, rfl, hsol⟩) hlen

private lemma supercubeDiameter_le_supercubeQTDiameter (n : ℕ) :
    supercubeDiameter n ≤ supercubeQTDiameter n := by
  have hB : ∃ B : ℕ, ∀ ms : List (Move n), ∃ sol : List (Move n),
      (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ B ∧
      IsSupercubeSolved (sol.foldl applyPermMove (ms.foldl applyPermMove id)) := by
    have hchoose : ∀ σ : Perm (StickerPosition n),
        ∃ sol : List (Move n), (∀ m ∈ sol, m.IsQuarterTurn) ∧
          ((∃ ms : List (Move n), wordPerm ms = σ) → wordPerm sol = σ⁻¹) := by
      intro σ
      by_cases hσ : ∃ ms : List (Move n), wordPerm ms = σ
      · rcases hσ with ⟨ms, rfl⟩
        refine ⟨wordToQT (invWord ms), wordToQT_isQuarterTurn _, fun _ => ?_⟩
        rw [wordPerm_wordToQT, wordPerm_invWord]
      · exact ⟨[], fun _ hm => False.elim (not_mem_nil hm), fun h => False.elim (hσ h)⟩
    choose solFn hqtFn hinvFn using hchoose
    refine ⟨univ.sup fun σ => (solFn σ).length, fun ms => ?_⟩
    refine ⟨solFn (wordPerm ms), hqtFn _,
      Finset.le_sup (f := fun σ => (solFn σ).length) (mem_univ _), ?_⟩
    intro s _
    simp [foldl_applyPermMove, hinvFn _ ⟨ms, rfl⟩]
  rcases hB with ⟨B, hB⟩
  have hbdd : BddAbove {d : ℕ | ∃ ms : List (Move n),
      supercubeQTSolveDistance (ms.foldl applyPermMove id) = d} := by
    refine ⟨B, ?_⟩
    rintro d ⟨ms, rfl⟩
    rcases hB ms with ⟨sol, hqt, hlen, hsol⟩
    exact le_trans (Nat.sInf_le ⟨sol, hqt, rfl, hsol⟩) hlen
  unfold supercubeDiameter
  refine csSup_le' ?_
  rintro d ⟨ms, rfl⟩
  have hle : supercubeSolveDistance (ms.foldl applyPermMove id) ≤
      supercubeQTSolveDistance (ms.foldl applyPermMove id) := by
    rcases hB ms with ⟨sol₀, hqt₀, _, hsol₀⟩
    refine csInf_le_csInf (OrderBot.bddBelow _) ⟨sol₀.length, sol₀, hqt₀, rfl, hsol₀⟩ ?_
    rintro k ⟨sol, _, rfl, hsol⟩
    exact ⟨sol, rfl, hsol⟩
  exact le_trans hle (le_csSup hbdd ⟨ms, rfl⟩)

private lemma exists_qt_word_bound (n : ℕ) :
    ∃ C : ℕ, ∀ ms : List (Move n), ∃ sol : List (Move n),
      (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ C ∧ wordPerm sol = wordPerm ms := by
  have hch : ∀ σ : Perm (StickerPosition n), ∃ sol : List (Move n), (∀ m ∈ sol, m.IsQuarterTurn) ∧
        ((∃ ms : List (Move n), wordPerm ms = σ) → wordPerm sol = σ) := by
    intro σ
    by_cases hσ : ∃ ms : List (Move n), wordPerm ms = σ
    · rcases hσ with ⟨ms, rfl⟩
      exact ⟨wordToQT ms, wordToQT_isQuarterTurn _, fun _ => wordPerm_wordToQT ms⟩
    · exact ⟨[], fun _ hm => False.elim (not_mem_nil hm), fun h => False.elim (hσ h)⟩
  choose fn hqt hperm using hch
  refine ⟨univ.sup fun σ => (fn σ).length, fun ms => ?_⟩
  exact ⟨fn (wordPerm ms), hqt _,
    Finset.le_sup (f := fun σ => (fn σ).length) (mem_univ _), hperm _ ⟨ms, rfl⟩⟩

/-! ## Section 2. Alternating-Group Generation, 3-Cycle Products, and Balanced Colorings -/

private def threeCycle {α : Type*} [DecidableEq α] (a b c : α) : Perm α :=
  Equiv.swap a b * Equiv.swap b c

private def IsTriple {α : Type*} (a b c : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c

private lemma tcSgn {α : Type*} [DecidableEq α] [Fintype α] (a b c : α)
    (h : IsTriple a b c) : sign (threeCycle a b c) = 1 := by
  simp [threeCycle, map_mul, Perm.sign_swap h.1, Perm.sign_swap h.2.2]

private lemma tcAp1 {α : Type*} [DecidableEq α] {a b c : α}
    (h : IsTriple a b c) : threeCycle a b c a = b := by
  rcases h with ⟨hab, hac, hbc⟩
  simp [threeCycle, swap_apply_of_ne_of_ne hab hac]

private lemma tcAp2 {α : Type*} [DecidableEq α] {a b c : α}
    (h : IsTriple a b c) : threeCycle a b c b = c := by
  rcases h with ⟨hab, hac, hbc⟩
  simp [threeCycle, swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma tcAp3 {α : Type*} [DecidableEq α] {a b c : α} :
    threeCycle a b c c = a := by
  simp [threeCycle]

private lemma tcApO {α : Type*} [DecidableEq α] {a b c x : α}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : threeCycle a b c x = x := by
  simp [threeCycle, swap_apply_of_ne_of_ne hxb hxc, swap_apply_of_ne_of_ne hxa hxb]

private lemma threeCycle_inv {α : Type*} [DecidableEq α] {a b c : α}
    (h : IsTriple a b c) : (threeCycle a b c)⁻¹ = threeCycle b a c := by
  have h' : IsTriple b a c := ⟨h.1.symm, h.2.2, h.2.1⟩
  ext x
  apply (threeCycle a b c).injective
  rw [perm_apply_inv]
  by_cases hxa : x = a
  · subst hxa
    rw [tcAp2 h', tcAp3]
  · by_cases hxb : x = b
    · subst hxb
      rw [tcAp1 h', tcAp1 h]
    · by_cases hxc : x = c
      · subst hxc
        rw [tcAp3, tcAp2 h]
      · rw [tcApO hxb hxa hxc, tcApO hxa hxb hxc]

private lemma threeCycle_cycle {α : Type*} [DecidableEq α] {a b c : α}
    (h : IsTriple a b c) : threeCycle b c a = threeCycle a b c := by
  have h' : IsTriple b c a := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
  ext x
  by_cases hxa : x = a
  · subst hxa; rw [tcAp3, tcAp1 h]
  · by_cases hxb : x = b
    · subst hxb; rw [tcAp1 h', tcAp2 h]
    · by_cases hxc : x = c
      · subst hxc; rw [tcAp2 h', tcAp3]
      · rw [tcApO hxb hxc hxa, tcApO hxa hxb hxc]

private lemma conj_swap_perm {α : Type*} [DecidableEq α] (π : Perm α) (a b : α) :
    π * Equiv.swap a b * π⁻¹ = Equiv.swap (π a) (π b) := by
  ext x
  simp only [mul_apply]
  by_cases hxa : x = π a
  · subst hxa; simp [perm_inv_apply]
  · by_cases hxb : x = π b
    · subst hxb; simp [perm_inv_apply]
    · have ha : π⁻¹ x ≠ a := fun e => hxa (by simpa [perm_apply_inv] using congrArg π e)
      have hb : π⁻¹ x ≠ b := fun e => hxb (by simpa [perm_apply_inv] using congrArg π e)
      rw [swap_apply_of_ne_of_ne ha hb, perm_apply_inv, swap_apply_of_ne_of_ne hxa hxb]

private lemma cnjTc {α : Type*} [DecidableEq α] (π : Perm α)
    (a b c : α) :
    π * threeCycle a b c * π⁻¹ = threeCycle (π a) (π b) (π c) := by
  simp only [threeCycle]
  calc π * (Equiv.swap a b * Equiv.swap b c) * π⁻¹
      = (π * Equiv.swap a b * π⁻¹) * (π * Equiv.swap b c * π⁻¹) := by group
    _ = Equiv.swap (π a) (π b) * Equiv.swap (π b) (π c) := by
        rw [conj_swap_perm, conj_swap_perm]

private lemma comm_eq_one_of_disjoint {α : Type*} (σ τ : Perm α)
    (h : ∀ x, ¬ (σ x ≠ x ∧ τ x ≠ x)) : σ * τ * σ⁻¹ * τ⁻¹ = 1 := by
  have hfix_σ : ∀ x, τ x ≠ x → σ x = x := fun x hτ =>
    Classical.byContradiction fun hσ => h x ⟨hσ, hτ⟩
  have hfix_τ : ∀ x, σ x ≠ x → τ x = x := fun x hσ =>
    Classical.byContradiction fun hτ => h x ⟨hσ, hτ⟩
  have hcomm : σ * τ = τ * σ := by
    ext x
    simp only [mul_apply]
    by_cases hσ : σ x = x
    · by_cases hτ : τ x = x
      · rw [hσ, hτ, hσ]
      · have hτ2 : τ (τ x) ≠ τ x := fun e => hτ (τ.injective e)
        rw [hσ, hfix_σ (τ x) hτ2]
    · have hσ2 : σ (σ x) ≠ σ x := fun e => hσ (σ.injective e)
      rw [hfix_τ x hσ, hfix_τ (σ x) hσ2]
  rw [hcomm]
  group

private lemma comm_eq_threeCycle_of_single_inter {α : Type*} [DecidableEq α]
    (σ τ : Perm α) (p : α)
    (hσp : σ p ≠ p) (hτp : τ p ≠ p)
    (honly : ∀ x, σ x ≠ x → τ x ≠ x → x = p) :
    IsTriple p (τ p) (σ p) ∧ σ * τ * σ⁻¹ * τ⁻¹ = threeCycle p (σ p) (τ p) := by
  have hσ_of_ne : ∀ x, x ≠ p → τ x ≠ x → σ x = x := fun x hxp hτ =>
    Classical.byContradiction fun hσ => hxp (honly x hσ hτ)
  have hτ_of_ne : ∀ x, x ≠ p → σ x ≠ x → τ x = x := fun x hxp hσ =>
    Classical.byContradiction fun hτ => hxp (honly x hσ hτ)
  have hτσp : τ (σ p) = σ p := by
    apply hτ_of_ne (σ p) hσp
    intro e; exact hσp (σ.injective e)
  have hστp : σ (τ p) = τ p := by
    apply hσ_of_ne (τ p) hτp
    intro e; exact hτp (τ.injective e)
  have hσ_ne_τ : σ p ≠ τ p := by
    intro e
    have hτ2 : τ (τ p) = τ p := by rw [← e]; exact hτσp
    exact hτp (τ.injective hτ2)
  have htr : IsTriple p (σ p) (τ p) := ⟨hσp.symm, hτp.symm, hσ_ne_τ⟩
  refine ⟨⟨hτp.symm, hσp.symm, hσ_ne_τ.symm⟩, ?_⟩
  have hσinv_fix : ∀ x, σ x = x → σ⁻¹ x = x := fun x hx => by
    rw [Perm.inv_eq_iff_eq, hx]
  have hτinv_fix : ∀ x, τ x = x → τ⁻¹ x = x := fun x hx => by
    rw [Perm.inv_eq_iff_eq, hx]
  ext x
  simp only [mul_apply]
  by_cases hxp : x = p
  · rcases hxp with rfl
    rw [tcAp1 htr]
    have h1 : τ⁻¹ x ≠ x := fun e => hτp (by simpa [perm_apply_inv] using (congrArg τ e).symm)
    have h2 : τ (τ⁻¹ x) ≠ τ⁻¹ x := by simpa [perm_apply_inv] using h1.symm
    have h3 : σ (τ⁻¹ x) = τ⁻¹ x := hσ_of_ne _ h1 h2
    rw [hσinv_fix _ h3, perm_apply_inv]
  · by_cases hxσ : x = σ p
    · subst hxσ
      rw [tcAp2 htr, hτinv_fix _ hτσp, perm_inv_apply, hστp]
    · by_cases hxτ : x = τ p
      · subst hxτ
        rw [tcAp3, perm_inv_apply]
        have h1 : σ⁻¹ p ≠ p := fun e => hσp (by simpa [perm_apply_inv] using (congrArg σ e).symm)
        have h2 : σ (σ⁻¹ p) ≠ σ⁻¹ p := by simpa [perm_apply_inv] using h1.symm
        have h3 : τ (σ⁻¹ p) = σ⁻¹ p := hτ_of_ne _ h1 h2
        rw [h3, perm_apply_inv]
      · rw [tcApO hxp hxσ hxτ]
        by_cases hτx : τ x = x
        · rw [hτinv_fix _ hτx]
          by_cases hσx : σ x = x
          · rw [hσinv_fix _ hσx, hτx, hσx]
          · have h1 : σ⁻¹ x ≠ p := fun e => hxσ (by simpa [perm_apply_inv] using congrArg σ e)
            have h2 : σ (σ⁻¹ x) ≠ σ⁻¹ x :=
              fun e => hσx (by simpa [perm_apply_inv] using congrArg σ e)
            rw [hτ_of_ne _ h1 h2, perm_apply_inv]
        · have h1 : τ⁻¹ x ≠ p := fun e => hxτ (by simpa [perm_apply_inv] using congrArg τ e)
          have h2 : τ (τ⁻¹ x) ≠ τ⁻¹ x :=
            fun e => hτx (by simpa [perm_apply_inv] using congrArg τ e)
          rw [hσinv_fix _ (hσ_of_ne _ h1 h2), perm_apply_inv, hσ_of_ne x hxp hτx]

private def ThreeCycleRel {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    (x y : α) : Prop :=
  x = y ∨ ∃ z, IsTriple x y z ∧ threeCycle x y z ∈ H

private lemma tcrRf {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    (x : α) : ThreeCycleRel H x x := Or.inl rfl

private lemma tcrSy {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    {x y : α} (h : ThreeCycleRel H x y) : ThreeCycleRel H y x := by
  rcases h with rfl | ⟨z, htr, hmem⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨z, ⟨htr.1.symm, htr.2.2, htr.2.1⟩, ?_⟩
    rw [← threeCycle_inv htr]
    exact H.inv_mem hmem

private lemma threeCycleRel_of_mem {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    {a b c : α} (htr : IsTriple a b c) (hmem : threeCycle a b c ∈ H) :
    ThreeCycleRel H a b ∧ ThreeCycleRel H b c ∧ ThreeCycleRel H c a := by
  refine ⟨Or.inr ⟨c, htr, hmem⟩, ?_, ?_⟩
  · refine Or.inr ⟨a, ⟨htr.2.2, htr.1.symm, htr.2.1.symm⟩, ?_⟩
    rwa [threeCycle_cycle htr]
  · have htr' : IsTriple b c a := ⟨htr.2.2, htr.1.symm, htr.2.1.symm⟩
    refine Or.inr ⟨b, ⟨htr.2.1.symm, htr.2.2.symm, htr.1⟩, ?_⟩
    rw [threeCycle_cycle htr', threeCycle_cycle htr]
    exact hmem

private lemma threeCycle_mem_of_two {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    {x y z a b : α} (hxz : x ≠ z)
    (htr1 : IsTriple x y a) (h1 : threeCycle x y a ∈ H)
    (htr2 : IsTriple y z b) (h2 : threeCycle y z b ∈ H) :
    ThreeCycleRel H x z := by
  by_cases haz : a = z
  · subst haz
    refine Or.inr ⟨y, ⟨hxz, htr1.1, htr1.2.2.symm⟩, ?_⟩
    have h1' : threeCycle y x a ∈ H := by
      rw [← threeCycle_inv htr1]; exact H.inv_mem h1
    have h' : IsTriple y x a := ⟨htr1.1.symm, htr1.2.2, htr1.2.1⟩
    rwa [← threeCycle_cycle h'] at h1'
  · by_cases hbx : b = x
    · subst hbx
      exact tcrSy H (threeCycleRel_of_mem H htr2 h2).2.1
    · by_cases hba : b = a
      · subst hba
        have htr2' : IsTriple z y b := ⟨htr2.1.symm, htr2.2.2, htr2.2.1⟩
        have h2' : threeCycle z y b ∈ H := by
          rw [← threeCycle_inv htr2]; exact H.inv_mem h2
        have hconj : threeCycle z y b * threeCycle x y b * (threeCycle z y b)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem h2' h1) (H.inv_mem h2')
        rw [cnjTc, tcApO hxz htr1.1 htr1.2.1, tcAp2 htr2', tcAp3] at hconj
        have htr3 : IsTriple x b z := ⟨htr1.2.1, hxz, haz⟩
        exact tcrSy H (threeCycleRel_of_mem H htr3 hconj).2.2
      · have hconj : threeCycle y z b * threeCycle x y a * (threeCycle y z b)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem h2 h1) (H.inv_mem h2)
        rw [cnjTc, tcApO htr1.1 hxz (Ne.symm hbx), tcAp1 htr2,
          tcApO htr1.2.2.symm haz (Ne.symm hba)] at hconj
        exact Or.inr ⟨a, ⟨hxz, htr1.2.1, Ne.symm haz⟩, hconj⟩

private lemma tcrTr {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    {x y z : α} (h1 : ThreeCycleRel H x y) (h2 : ThreeCycleRel H y z) :
    ThreeCycleRel H x z := by
  rcases h1 with rfl | ⟨a, htr1, hm1⟩
  · exact h2
  · rcases h2 with rfl | ⟨b, htr2, hm2⟩
    · exact Or.inr ⟨a, htr1, hm1⟩
    · by_cases hxz : x = z
      · exact Or.inl hxz
      · exact threeCycle_mem_of_two H hxz htr1 hm1 htr2 hm2

private lemma all_threeCycles_of_connected {α : Type*} [DecidableEq α]
    (H : Subgroup (Perm α)) (hconn : ∀ x y : α, ThreeCycleRel H x y)
    {x y z : α} (htr : IsTriple x y z) : threeCycle x y z ∈ H := by
  rcases hconn x y with hxy | ⟨a, htr1, h1⟩
  · exact False.elim (htr.1 hxy)
  · by_cases haz : a = z
    · subst haz; exact h1
    · rcases hconn a z with h | ⟨c, htr2, h2⟩
      · exact False.elim (haz h)
      · by_cases hcx : c = x
        · rcases hcx with rfl
          have hconj1 : threeCycle c y a * threeCycle a z c * (threeCycle c y a)⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem h1 h2) (H.inv_mem h1)
          rw [cnjTc, tcAp3, tcApO htr.2.1.symm htr.2.2.symm (Ne.symm haz), tcAp1 htr1] at hconj1
          have hconj2 : threeCycle c y a * threeCycle c z y * (threeCycle c y a)⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem h1 hconj1) (H.inv_mem h1)
          rw [cnjTc, tcAp1 htr1, tcApO htr.2.1.symm htr.2.2.symm (Ne.symm haz),
            tcAp2 htr1] at hconj2
          have htr3 : IsTriple y z a := ⟨htr.2.2, htr1.2.2, Ne.symm haz⟩
          have hconj3 : threeCycle y z a * threeCycle c y a * (threeCycle y z a)⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem hconj2 h1) (H.inv_mem hconj2)
          rw [cnjTc, tcApO htr.1 htr.2.1 htr1.2.1, tcAp1 htr3, tcAp3] at hconj3
          have htr4 : IsTriple c z y := ⟨htr.2.1, htr.1, htr.2.2.symm⟩
          have hinv : (threeCycle c z y)⁻¹ ∈ H := H.inv_mem hconj3
          rw [threeCycle_inv htr4] at hinv
          have htr5 : IsTriple z c y := ⟨htr.2.1.symm, htr.2.2.symm, htr.1⟩
          rwa [← threeCycle_cycle htr5] at hinv
        · by_cases hcy : c = y
          · rcases hcy with rfl
            have htr2' : IsTriple c a z := ⟨htr1.2.2, htr.2.2, haz⟩
            have h2' : threeCycle c a z ∈ H := by
              rwa [← threeCycle_cycle htr2']
            have h2inv : threeCycle a c z ∈ H := by
              rw [← threeCycle_inv htr2']; exact H.inv_mem h2'
            have htr3 : IsTriple a c z := ⟨htr1.2.2.symm, haz, htr.2.2⟩
            have hconj : threeCycle a c z * threeCycle x c a * (threeCycle a c z)⁻¹ ∈ H :=
              H.mul_mem (H.mul_mem h2inv h1) (H.inv_mem h2inv)
            rw [cnjTc, tcApO htr1.2.1 htr.1 htr.2.1, tcAp2 htr3, tcAp1 htr3] at hconj
            have htr4 : IsTriple x z c := ⟨htr.2.1, htr.1, htr.2.2.symm⟩
            have hinv : (threeCycle x z c)⁻¹ ∈ H := H.inv_mem hconj
            rw [threeCycle_inv htr4] at hinv
            have htr5 : IsTriple z x c := ⟨htr.2.1.symm, htr.2.2.symm, htr.1⟩
            rwa [← threeCycle_cycle htr5] at hinv
          · have hconj : threeCycle a z c * threeCycle x y a * (threeCycle a z c)⁻¹ ∈ H :=
              H.mul_mem (H.mul_mem h2 h1) (H.inv_mem h2)
            rw [cnjTc, tcApO htr1.2.1 htr.2.1 (Ne.symm hcx), tcApO htr1.2.2 htr.2.2 (Ne.symm hcy),
              tcAp1 htr2] at hconj
            exact hconj

private def TcOr1 {α : Type*} [DecidableEq α] (σ : Perm α) : Prop :=
  σ = 1 ∨ ∃ a b c : α, IsTriple a b c ∧ σ = threeCycle a b c

private lemma swap_mul_swap_threeCycles {α : Type*} [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ₁ τ₂ : Perm α, TcOr1 τ₁ ∧ TcOr1 τ₂ ∧
      Equiv.swap a b * Equiv.swap c d = τ₁ * τ₂ := by
  by_cases hbc : b = c
  · subst hbc
    by_cases had : a = d
    · subst had
      exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp [Equiv.swap_comm b a]⟩
    · exact ⟨threeCycle a b d, 1, Or.inr ⟨a, b, d, ⟨hab, had, hcd⟩, rfl⟩, Or.inl rfl,
        by simp [threeCycle]⟩
  · by_cases hbd : b = d
    · subst hbd
      rw [Equiv.swap_comm c b]
      by_cases hac : a = c
      · subst hac
        exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp [Equiv.swap_comm b a]⟩
      · exact ⟨threeCycle a b c, 1, Or.inr ⟨a, b, c, ⟨hab, hac, hcd.symm⟩, rfl⟩, Or.inl rfl,
          by simp [threeCycle]⟩
    · by_cases hac : a = c
      · subst hac
        rw [Equiv.swap_comm a b]
        exact ⟨threeCycle b a d, 1, Or.inr ⟨b, a, d, ⟨hab.symm, hbd, hcd⟩, rfl⟩, Or.inl rfl,
          by simp [threeCycle]⟩
      · by_cases had : a = d
        · subst had
          rw [Equiv.swap_comm a b, Equiv.swap_comm c a]
          exact ⟨threeCycle b a c, 1,
            Or.inr ⟨b, a, c, ⟨hab.symm, hbc, hcd.symm⟩, rfl⟩, Or.inl rfl, by simp [threeCycle]⟩
        · refine ⟨threeCycle a b c, threeCycle b c d, Or.inr ⟨a, b, c, ⟨hab, hac, hbc⟩, rfl⟩,
            Or.inr ⟨b, c, d, ⟨hbc, hbd, hcd⟩, rfl⟩, ?_⟩
          simp only [threeCycle]
          rw [mul_assoc, ← mul_assoc (Equiv.swap b c), Equiv.swap_mul_self, one_mul]

private lemma perm_swap_list_le_card {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) :
    ∃ L : List (α × α), (∀ p ∈ L, p.1 ≠ p.2) ∧ L.length ≤ card α ∧
      (L.map fun p => Equiv.swap p.1 p.2).prod = σ := by
  suffices ∀ k : ℕ, ∀ σ : Perm α, (univ.filter fun x => σ x ≠ x).card ≤ k →
      ∃ L : List (α × α), (∀ p ∈ L, p.1 ≠ p.2) ∧ L.length ≤ k ∧
        (L.map fun p => Equiv.swap p.1 p.2).prod = σ by
    exact this (card α) σ (Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro σ hk
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    refine ⟨[], fun _ h => False.elim (not_mem_nil h), le_rfl, ?_⟩
    ext x
    simp only [map_nil, prod_nil, one_apply]
    exact Classical.byContradiction fun hx =>
      Finset.notMem_empty x (h0 ▸ mem_filter.mpr ⟨mem_univ x, Ne.symm hx⟩)
  | succ k ih =>
    intro σ hk
    by_cases h1 : σ = 1
    · subst h1
      exact ⟨[], fun _ h => False.elim (not_mem_nil h), Nat.zero_le _, rfl⟩
    · have hex : ∃ x : α, σ x ≠ x := by
        by_contra hall
        apply h1
        ext x
        exact Classical.byContradiction fun hx => hall ⟨x, hx⟩
      rcases hex with ⟨a, ha⟩
      let σ' : Perm α := Equiv.swap a (σ a) * σ
      have hsub0 : (univ.filter fun x => σ' x ≠ x) ⊆
          (univ.filter fun x => σ x ≠ x) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        intro hσx
        apply hx
        simp only [σ', mul_apply, hσx]
        by_cases hxa : x = a
        · subst hxa; exact False.elim (ha hσx)
        · by_cases hxb : x = σ a
          · subst hxb; exact False.elim (ha (σ.injective hσx))
          · exact swap_apply_of_ne_of_ne hxa hxb
      have hsub : (univ.filter fun x => σ' x ≠ x) ⊂
          (univ.filter fun x => σ x ≠ x) :=
        Finset.ssubset_iff_of_subset hsub0 |>.mpr
          ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩,
            fun hm => (mem_filter.mp hm).2 (swap_apply_right a (σ a))⟩
      have hk' : (univ.filter fun x => σ' x ≠ x).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      rcases ih σ' hk' with ⟨L', hne', hlen', hprod'⟩
      refine ⟨(a, σ a) :: L', ?_, by simp; omega, ?_⟩
      · intro p hp
        rcases mem_cons.mp hp with rfl | hp
        · exact ha.symm
        · exact hne' p hp
      · simp only [map_cons, prod_cons, hprod', σ', ← mul_assoc, Equiv.swap_mul_self, one_mul]

private lemma even_perm_threeCycle_list {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (hsign : sign σ = 1) :
    ∃ L : List (Perm α), L.length = card α ∧
      (∀ τ ∈ L, TcOr1 τ) ∧ L.prod = σ := by
  rcases perm_swap_list_le_card σ with ⟨S, hne, hlen, hprod⟩
  have heven : Even S.length := by
    have hs : sign ((S.map fun p => Equiv.swap p.1 p.2).prod) =
        (-1 : ℤˣ) ^ S.length := by
      clear hprod hlen
      induction S with
      | nil => simp
      | cons p S ih =>
        have hp : p.1 ≠ p.2 := hne p mem_cons_self
        have hS : ∀ q ∈ S, q.1 ≠ q.2 := fun q hq => hne q (mem_cons_of_mem _ hq)
        simp [map_mul, Perm.sign_swap hp, ih hS, pow_succ']
    rw [hprod, hsign] at hs
    rcases Nat.even_or_odd S.length with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hs
      cases hs
  have hpair' : ∀ m : ℕ, ∀ T : List (α × α), T.length = 2 * m → (∀ p ∈ T, p.1 ≠ p.2) →
      ∃ L : List (Perm α), L.length = 2 * m ∧ (∀ τ ∈ L, TcOr1 τ) ∧
        L.prod = (T.map fun p => Equiv.swap p.1 p.2).prod := by
    intro m
    induction m with
    | zero =>
      intro T hT _
      cases T with
      | nil => exact ⟨[], rfl, fun _ h => False.elim (not_mem_nil h), rfl⟩
      | cons _ _ => simp at hT
    | succ m ih =>
      intro T hT hneT
      rcases T with _ | ⟨p₁, _ | ⟨p₂, T'⟩⟩
      · simp at hT
      · simp at hT; omega
      · have hT' : T'.length = 2 * m := by simp at hT; omega
        have hp1 : p₁.1 ≠ p₁.2 := hneT p₁ mem_cons_self
        have hp2 : p₂.1 ≠ p₂.2 := hneT p₂ (mem_cons_of_mem _ mem_cons_self)
        have hne' : ∀ q ∈ T', q.1 ≠ q.2 := fun q hq =>
          hneT q (mem_cons_of_mem _ (mem_cons_of_mem _ hq))
        rcases swap_mul_swap_threeCycles hp1 hp2 with ⟨τ₁, τ₂, h1, h2, heq⟩
        rcases ih T' hT' hne' with ⟨L', hlen', hall', hprod'⟩
        refine ⟨τ₁ :: τ₂ :: L', by simp [hlen']; omega, ?_, ?_⟩
        · intro τ hτ
          simp only [mem_cons] at hτ
          rcases hτ with rfl | rfl | hτ
          · exact h1
          · exact h2
          · exact hall' τ hτ
        · simp only [map_cons, prod_cons, ← mul_assoc, heq, hprod']
  rcases heven with ⟨m, hm⟩
  rcases hpair' m S (by omega) hne with ⟨L₀, hlen₀, hall₀, hprod₀⟩
  let pad := List.replicate (card α - L₀.length) (1 : Perm α)
  have hle : L₀.length ≤ card α := by omega
  refine ⟨L₀ ++ pad, by simp [pad, hle], ?_, by simp [pad, hprod₀, hprod]⟩
  intro τ hτ
  rcases mem_append.mp hτ with hτ | hτ
  · exact hall₀ τ hτ
  · exact Or.inl (List.eq_of_mem_replicate hτ)

private lemma alt_le_of_connected {α : Type*} [DecidableEq α] [Fintype α]
    (H : Subgroup (Perm α)) (hconn : ∀ x y : α, ThreeCycleRel H x y)
    (σ : Perm α) (hsign : sign σ = 1) : σ ∈ H := by
  rcases even_perm_threeCycle_list σ hsign with ⟨L, _, hall, rfl⟩
  refine H.list_prod_mem fun τ hτ => ?_
  rcases hall τ hτ with rfl | ⟨a, b, c, htr, rfl⟩
  · exact H.one_mem
  · exact all_threeCycles_of_connected H hconn htr

private lemma exists_even_conj_threeCycle {α : Type*} [DecidableEq α] [Fintype α]
    (hcard : 5 ≤ card α) {a₀ b₀ c₀ a b c : α}
    (htr₀ : IsTriple a₀ b₀ c₀) (htr : IsTriple a b c) :
    ∃ π : Perm α, sign π = 1 ∧
      π * threeCycle a₀ b₀ c₀ * π⁻¹ = threeCycle a b c := by
  let S₀ : Finset α := {a₀, b₀, c₀}
  let S₁ : Finset α := {a, b, c}
  have hc₀ : S₀.card = 3 := by
    simp [S₀, htr₀.1, htr₀.2.1, htr₀.2.2]
  have hc₁ : S₁.card = 3 := by
    simp [S₁, htr.1, htr.2.1, htr.2.2]
  have hcc : (S₀ᶜ : Finset α).card = (S₁ᶜ : Finset α).card := by
    rw [Finset.card_compl, Finset.card_compl, hc₀, hc₁]
  let eC : {x // x ∈ S₀ᶜ} ≃ {x // x ∈ S₁ᶜ} :=
    Fintype.equivOfCardEq (by rw [card_coe, card_coe]; exact hcc)
  let f : α → α := fun x =>
    if hx : x = a₀ then a
    else if hx' : x = b₀ then b
    else if hx'' : x = c₀ then c
    else (eC ⟨x, by simp [S₀, hx, hx', hx'']⟩).1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hmemC : ∀ z (h1 : z ≠ a₀) (h2 : z ≠ b₀) (h3 : z ≠ c₀),
        (eC ⟨z, by simp [S₀, h1, h2, h3]⟩).1 ∉ S₁ := fun z h1 h2 h3 =>
      Finset.mem_compl.mp (eC ⟨z, by simp [S₀, h1, h2, h3]⟩).2
    have ha1 : a ∈ S₁ := by simp [S₁]
    have hb1 : b ∈ S₁ := by simp [S₁]
    have hc1 : c ∈ S₁ := by simp [S₁]
    have hcase : ∀ u (hu : f u ∈ S₁),
        (u = a₀ ∧ f u = a) ∨ (u = b₀ ∧ f u = b) ∨ (u = c₀ ∧ f u = c) := by
      intro u hu
      by_cases h1 : u = a₀
      · exact Or.inl ⟨h1, by simp only [f, dif_pos h1]⟩
      · by_cases h2 : u = b₀
        · exact Or.inr (Or.inl ⟨h2, by simp only [f, dif_neg h1, dif_pos h2]⟩)
        · by_cases h3 : u = c₀
          · exact Or.inr (Or.inr ⟨h3, by simp only [f, dif_neg h1, dif_neg h2, dif_pos h3]⟩)
          · simp only [f, dif_neg h1, dif_neg h2, dif_neg h3] at hu
            exact False.elim (hmemC u h1 h2 h3 hu)
    by_cases hfx : f x ∈ S₁
    · have hfy : f y ∈ S₁ := hxy ▸ hfx
      rcases hcase x hfx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;>
        rcases hcase y hfy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · rfl
      · exact False.elim (htr.1 (hx.symm.trans (hxy.trans hy)))
      · exact False.elim (htr.2.1 (hx.symm.trans (hxy.trans hy)))
      · exact False.elim (htr.1.symm (hx.symm.trans (hxy.trans hy)))
      · rfl
      · exact False.elim (htr.2.2 (hx.symm.trans (hxy.trans hy)))
      · exact False.elim (htr.2.1.symm (hx.symm.trans (hxy.trans hy)))
      · exact False.elim (htr.2.2.symm (hx.symm.trans (hxy.trans hy)))
      · rfl
    · have hfy : f y ∉ S₁ := fun h => hfx (hxy.symm ▸ h)
      have hx1 : x ≠ a₀ := fun h => hfx (by simp only [f, dif_pos h]; exact ha1)
      have hx2 : x ≠ b₀ := fun h => hfx (by simp only [f, dif_neg hx1, dif_pos h]; exact hb1)
      have hx3 : x ≠ c₀ :=
        fun h => hfx (by simp only [f, dif_neg hx1, dif_neg hx2, dif_pos h]; exact hc1)
      have hy1 : y ≠ a₀ := fun h => hfy (by simp only [f, dif_pos h]; exact ha1)
      have hy2 : y ≠ b₀ := fun h => hfy (by simp only [f, dif_neg hy1, dif_pos h]; exact hb1)
      have hy3 : y ≠ c₀ :=
        fun h => hfy (by simp only [f, dif_neg hy1, dif_neg hy2, dif_pos h]; exact hc1)
      simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hx3,
        dif_neg hy1, dif_neg hy2, dif_neg hy3] at hxy
      exact congrArg Subtype.val (eC.injective (Subtype.ext hxy))
  let π₀ : Perm α := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hπa : π₀ a₀ = a := by simp [π₀, f]
  have hπb : π₀ b₀ = b := by simp [π₀, f, htr₀.1.symm]
  have hπc : π₀ c₀ = c := by simp [π₀, f, htr₀.2.1.symm, htr₀.2.2.symm]
  by_cases hs : sign π₀ = 1
  · exact ⟨π₀, hs, by rw [cnjTc, hπa, hπb, hπc]⟩
  · have hs' : sign π₀ = -1 := (Int.units_eq_one_or (sign π₀)).resolve_left hs
    have hgt : 1 < (S₁ᶜ : Finset α).card := by
      rw [Finset.card_compl, hc₁]; omega
    rcases Finset.one_lt_card.mp hgt with ⟨d, hd, e, he, hde⟩
    simp only [S₁, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hd he
    refine ⟨Equiv.swap d e * π₀, ?_, ?_⟩
    · rw [map_mul, Perm.sign_swap hde, hs']; rfl
    · rw [cnjTc]
      simp only [mul_apply, hπa, hπb, hπc]
      rw [swap_apply_of_ne_of_ne (fun h => hd (Or.inl h.symm))
            (fun h => he (Or.inl h.symm)),
          swap_apply_of_ne_of_ne (fun h => hd (Or.inr (Or.inl h.symm)))
            (fun h => he (Or.inr (Or.inl h.symm))),
          swap_apply_of_ne_of_ne (fun h => hd (Or.inr (Or.inr h.symm)))
            (fun h => he (Or.inr (Or.inr h.symm)))]

private abbrev ObliqueIdx := Face × Fin 4

private lemma card_face : card Face = 6 := by
  simp [Face]

private lemma card_obliqueIdx : card ObliqueIdx = 24 := by
  simp [ObliqueIdx, Face]

private def BalancedCol :=
  {c : ObliqueIdx → Face // ∀ f : Face, (univ.filter fun x => c x = f).card = 4}

private noncomputable instance : Fintype BalancedCol :=
  @Fintype.ofFinite _ (@Finite.of_fintype _ (Subtype.fintype _))

private def solvedBal : BalancedCol :=
  ⟨Prod.fst, fun f => by
    have : (univ.filter fun x : ObliqueIdx => x.1 = f) =
        univ.map ⟨fun q : Fin 4 => (f, q), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨f', q⟩
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨q, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => (Prod.mk.inj h).1.symm⟩
    rw [this, Finset.card_map, card_univ, card_fin]⟩

private def permActBal (σ : Perm ObliqueIdx) (c : BalancedCol) : BalancedCol :=
  ⟨fun x => c.1 (σ⁻¹ x), fun f => by
    have hbij : (univ.filter fun x => c.1 (σ⁻¹ x) = f).card =
        (univ.filter fun y => c.1 y = f).card := by
      refine card_bij (fun x _ => σ⁻¹ x) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        exact σ⁻¹.injective h
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        refine ⟨σ y, ?_, perm_inv_apply σ y⟩
        simp only [mem_filter, mem_univ, true_and, perm_inv_apply]
        exact hy
    rw [hbij, c.2 f]⟩

private lemma permActBal_one (c : BalancedCol) : permActBal 1 c = c :=
  Subtype.ext rfl

private lemma permActBal_mul (σ τ : Perm ObliqueIdx) (c : BalancedCol) :
    permActBal (σ * τ) c = permActBal σ (permActBal τ c) :=
  Subtype.ext (funext fun x => by simp [permActBal])

private lemma exists_perm_of_balanced (c : BalancedCol) :
    ∃ σ : Perm ObliqueIdx, permActBal σ solvedBal = c := by
  have heq : ∀ f : Face,
      card {x : ObliqueIdx // c.1 x = f} = card (Fin 4) := by
    intro f
    rw [Fintype.card_of_subtype (univ.filter fun x => c.1 x = f) (by simp), c.2 f, card_fin]
  let ef : ∀ f : Face, {x : ObliqueIdx // c.1 x = f} ≃ Fin 4 :=
    fun f => Fintype.equivOfCardEq (heq f)
  let e : ObliqueIdx ≃ ObliqueIdx :=
    { toFun := fun x => (c.1 x, ef (c.1 x) ⟨x, rfl⟩)
      invFun := fun y => ((ef y.1).symm y.2).1
      left_inv := fun x => by simp
      right_inv := fun ⟨f, q⟩ => by
        have hcast : ∀ (f' f'' : Face) (h : f' = f'') (w : {x : ObliqueIdx // c.1 x = f'}),
            ef f' w = ef f'' ⟨w.1, w.2.trans h⟩ := by
          rintro f' _ rfl ⟨_, _⟩; rfl
        refine Prod.ext ((ef f).symm q).2 ?_
        exact (hcast _ f ((ef f).symm q).2 ⟨((ef f).symm q).1, rfl⟩).trans
          ((ef f).apply_symm_apply q) }
  refine ⟨e⁻¹, Subtype.ext (funext fun x => ?_)⟩
  change (e x).1 = c.1 x
  rfl

private lemma exists_even_perm_of_balanced (c : BalancedCol) :
    ∃ σ : Perm ObliqueIdx, sign σ = 1 ∧ permActBal σ solvedBal = c := by
  rcases exists_perm_of_balanced c with ⟨σ, rfl⟩
  by_cases hs : sign σ = 1
  · exact ⟨σ, hs, rfl⟩
  · have hs' : sign σ = -1 := (Int.units_eq_one_or _).resolve_left hs
    let p₀ : ObliqueIdx := (((0 : Fin 3), false), (0 : Fin 4))
    let p₁ : ObliqueIdx := (((0 : Fin 3), false), (1 : Fin 4))
    have hne : p₀ ≠ p₁ := by simp [p₀, p₁]
    refine ⟨σ * Equiv.swap p₀ p₁, ?_, ?_⟩
    · rw [map_mul, hs', Perm.sign_swap hne]; rfl
    · rw [permActBal_mul]
      congr 1
      apply Subtype.ext; funext x
      simp only [permActBal, solvedBal, Equiv.swap_inv]
      by_cases hx0 : x = p₀
      · subst hx0; simp [p₀, p₁]
      · by_cases hx1 : x = p₁
        · subst hx1; simp [p₀, p₁]
        · rw [swap_apply_of_ne_of_ne hx0 hx1]

private lemma card_balancedCol :
    card BalancedCol * (factorial 4) ^ 6 = factorial 24 := by
  let stab := Face → Perm (Fin 4)
  have hstab : card stab = (factorial 4) ^ 6 := by
    simp [stab, card_pi, Fintype.card_perm, card_fin]
  have hperm : card (Perm ObliqueIdx) = factorial 24 := by
    rw [Fintype.card_perm, card_obliqueIdx]
  rw [← hstab, ← hperm, ← card_prod]
  choose rep hrep using exists_perm_of_balanced
  let embStab : stab → Perm ObliqueIdx := fun τ =>
    { toFun := fun x => (x.1, τ x.1 x.2)
      invFun := fun x => (x.1, (τ x.1)⁻¹ x.2)
      left_inv := fun ⟨f, q⟩ => by simp
      right_inv := fun ⟨f, q⟩ => by simp }
  have hfst : ∀ (σ : Perm ObliqueIdx) (x : ObliqueIdx),
      (((rep (permActBal σ solvedBal))⁻¹ * σ) x).1 = x.1 := by
    intro σ x
    have h1 := congrFun (congrArg Subtype.val (hrep (permActBal σ solvedBal))) (σ x)
    simpa only [permActBal, solvedBal, perm_inv_apply, mul_apply] using h1
  have hfst_inv : ∀ (σ : Perm ObliqueIdx) (x : ObliqueIdx),
      (((rep (permActBal σ solvedBal))⁻¹ * σ)⁻¹ x).1 = x.1 := by
    intro σ x
    let δ : Perm ObliqueIdx := (rep (permActBal σ solvedBal))⁻¹ * σ
    have h := hfst σ (δ⁻¹ x)
    change (δ (δ⁻¹ x)).1 = (δ⁻¹ x).1 at h
    rw [perm_apply_inv] at h
    exact h.symm
  refine card_congr
    { toFun := fun p => rep p.1 * embStab p.2
      invFun := fun σ =>
        let c := permActBal σ solvedBal
        let δ : Perm ObliqueIdx := (rep c)⁻¹ * σ
        (c, fun f =>
          { toFun := fun q => (δ (f, q)).2
            invFun := fun q => (δ⁻¹ (f, q)).2
            left_inv := fun q => by
              have he : δ (f, q) = (f, (δ (f, q)).2) := Prod.ext (hfst σ (f, q)) rfl
              have h := congrArg Prod.snd (perm_inv_apply δ (f, q))
              rw [he] at h
              exact h
            right_inv := fun q => by
              have he : δ⁻¹ (f, q) = (f, (δ⁻¹ (f, q)).2) := Prod.ext (hfst_inv σ (f, q)) rfl
              have h := congrArg Prod.snd (perm_apply_inv δ (f, q))
              rw [he] at h
              exact h })
      left_inv := fun ⟨c, τ⟩ => by
        have hc : permActBal (rep c * embStab τ) solvedBal = c := by
          rw [permActBal_mul]
          have hemb : permActBal (embStab τ) solvedBal = solvedBal :=
            Subtype.ext (funext fun ⟨_, _⟩ => rfl)
          rw [hemb, hrep c]
        refine Prod.ext hc (funext fun f => Equiv.ext fun q => ?_)
        change (((rep (permActBal (rep c * embStab τ) solvedBal))⁻¹ *
          (rep c * embStab τ)) (f, q)).2 = τ f q
        rw [hc, ← mul_assoc, inv_mul_cancel, one_mul]
        rfl
      right_inv := fun σ => by
        apply Equiv.ext
        rintro ⟨f, q⟩
        let c := permActBal σ solvedBal
        let δ : Perm ObliqueIdx := (rep c)⁻¹ * σ
        have he : (f, (δ (f, q)).2) = δ (f, q) := Prod.ext (hfst σ (f, q)).symm rfl
        change rep c (f, (δ (f, q)).2) = σ (f, q)
        rw [he]
        exact perm_apply_inv (rep c) (σ (f, q)) }

private lemma card_balancedCol_pos : 0 < card BalancedCol :=
  Fintype.card_pos_iff.mpr ⟨solvedBal⟩

private lemma card_balancedCol_real :
    (card BalancedCol : ℝ) = (factorial 24 : ℝ) / (factorial 4 : ℝ) ^ 6 := by
  have hpos : ((factorial 4 : ℝ) ^ 6) ≠ 0 :=
    pow_ne_zero 6 (cast_ne_zero.mpr (Nat.factorial_ne_zero 4))
  rw [eq_div_iff hpos]
  exact_mod_cast card_balancedCol

private lemma card_balancedCol_ge_two : 2 ≤ card BalancedCol := by
  let p₀ : ObliqueIdx := (((0 : Fin 3), false), (0 : Fin 4))
  let p₁ : ObliqueIdx := (((0 : Fin 3), true), (0 : Fin 4))
  have hne : solvedBal ≠ permActBal (Equiv.swap p₀ p₁) solvedBal := by
    intro h
    have := congrFun (congrArg Subtype.val h) p₀
    simp [permActBal, solvedBal, p₀, p₁] at this
  exact Fintype.one_lt_card_iff.mpr ⟨solvedBal, permActBal (Equiv.swap p₀ p₁) solvedBal, hne⟩

private lemma card_even_perm_24 :
    card {σ : Perm ObliqueIdx // sign σ = 1} * 2 =
      factorial 24 := by
  let p₀ : ObliqueIdx := (((0 : Fin 3), false), (0 : Fin 4))
  let p₁ : ObliqueIdx := (((0 : Fin 3), false), (1 : Fin 4))
  have hp : p₀ ≠ p₁ := by simp [p₀, p₁]
  let τ : Perm ObliqueIdx := Equiv.swap p₀ p₁
  have hτ : sign τ = -1 := Perm.sign_swap hp
  have hperm : card (Perm ObliqueIdx) = factorial 24 := by
    rw [Fintype.card_perm, card_obliqueIdx]
  rw [← hperm, ← Fintype.card_bool, ← card_prod]
  refine card_congr
    { toFun := fun ⟨σ, b⟩ => if b then σ.1 * τ else σ.1
      invFun := fun π =>
        if h : sign π = 1 then (⟨π, h⟩, false)
        else (⟨π * τ, by
          have h' : sign π = -1 := (Int.units_eq_one_or _).resolve_left h
          rw [map_mul, h', hτ]; rfl⟩, true)
      left_inv := fun ⟨⟨σ, hσ⟩, b⟩ => by
        cases b
        · simp [hσ]
        · have hne : ¬ sign (σ * τ) = 1 := by
            rw [map_mul, hσ, hτ]; intro e; cases e
          simp only [↓reduceIte, dif_neg hne, Prod.mk.injEq, Subtype.mk.injEq, and_true]
          simp [τ]
      right_inv := fun π => by
        by_cases h : sign π = 1
        · simp [h]
        · simp [h, τ] }

/-! ## Section 3. Canonical 6-Slice Oblique Pair Model and 12-Pass Generation -/

private def rotPair6 : Bool → Fin 4 → Fin 6 × Fin 6
  | false, 0 => (1, 2)
  | false, 1 => (3, 1)
  | false, 2 => (4, 3)
  | false, 3 => (2, 4)
  | true, 0 => (2, 1)
  | true, 1 => (4, 2)
  | true, 2 => (3, 4)
  | true, 3 => (1, 3)

private lemma rotPair6_step (b : Bool) (q : Fin 4) :
    ((rotPair6 b q).2.rev, (rotPair6 b q).1) = rotPair6 b (q + 1) := by
  cases b <;> fin_cases q <;> rfl

private def obliqueSticker (chiral : Bool) (x : ObliqueIdx) : StickerPosition 6 :=
  let ax := x.1.1
  let fb := x.1.2
  let pr := rotPair6 (xor fb chiral) x.2
  let pos : Fin 3 → Fin 6 := fun k =>
    if k = ax + 1 then pr.1 else if k = ax + 2 then pr.2 else if fb then 5 else 0
  (pos, (ax, fb))

private lemma obliqueSticker_isExterior (chiral : Bool) (x : ObliqueIdx) :
    IsExterior (obliqueSticker chiral x) := by
  rcases x with ⟨⟨ax, fb⟩, q⟩
  cases fb <;> simp [obliqueSticker, IsExterior, (fin3_add1_ne ax).symm, (fin3_add2_ne ax).symm]

private lemma obliqueSticker_injective (chiral : Bool) :
    Function.Injective (obliqueSticker chiral) := by
  rintro ⟨⟨ax₁, fb₁⟩, q₁⟩ ⟨⟨ax₂, fb₂⟩, q₂⟩ h
  rcases Prod.mk.inj (congrArg Prod.snd h) with ⟨rfl, rfl⟩
  have h1 := congrFun (congrArg Prod.fst h) (ax₁ + 1)
  have h2 := congrFun (congrArg Prod.fst h) (ax₁ + 2)
  have h21 : ax₁ + 2 ≠ ax₁ + 1 := (fin3_add1_ne_add2 ax₁).symm
  simp only [obliqueSticker, ↓reduceIte, h21] at h1 h2
  refine Prod.ext (Prod.ext rfl rfl) ?_
  cases chiral <;> cases fb₁ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    first | rfl | (exfalso; simp [rotPair6] at h1 h2)

private lemma obliqueSticker_disjoint (x y : ObliqueIdx) :
    obliqueSticker false x ≠ obliqueSticker true y := by
  rintro h
  rcases x with ⟨⟨ax₁, fb₁⟩, q₁⟩
  rcases y with ⟨⟨ax₂, fb₂⟩, q₂⟩
  have hf : (ax₁, fb₁) = (ax₂, fb₂) := congrArg Prod.snd h
  rcases Prod.mk.inj hf with ⟨rfl, rfl⟩
  have h1 := congrFun (congrArg Prod.fst h) (ax₁ + 1)
  have h2 := congrFun (congrArg Prod.fst h) (ax₁ + 2)
  have h21 : ax₁ + 2 ≠ ax₁ + 1 := (fin3_add1_ne_add2 ax₁).symm
  simp only [obliqueSticker, ↓reduceIte, h21] at h1 h2
  cases fb₁ <;> fin_cases q₁ <;> fin_cases q₂ <;> simp [rotPair6] at h1 h2

private def depth6 (a : Fin 6) : Fin 3 :=
  if a.val = 0 ∨ a.val = 5 then 0 else if a.val = 1 ∨ a.val = 4 then 1 else 2

private lemma obliqueSticker_surj_depth12 (s : StickerPosition 6) (hext : IsExterior s)
    (hd1 : ∃ i : Fin 3, depth6 (s.1 i) = 1) (hd2 : ∃ i : Fin 3, depth6 (s.1 i) = 2) :
    (∃ x : ObliqueIdx, obliqueSticker false x = s) ∨
      (∃ x : ObliqueIdx, obliqueSticker true x = s) := by
  rcases s with ⟨pos, fax, fb⟩
  have h0 : pos fax = if fb then 5 else 0 := by
    cases fb
    · simp only [IsExterior, Bool.false_eq_true, ↓reduceIte] at hext
      exact Fin.ext hext
    · simp only [IsExterior, ↓reduceIte] at hext
      apply Fin.ext; change (pos fax).val = 5; omega
  have hd0 : depth6 (pos fax) = 0 := by
    rw [h0]; cases fb <;> rfl
  rcases hd1 with ⟨i₁, hi₁⟩
  rcases hd2 with ⟨i₂, hi₂⟩
  have hne1 : i₁ ≠ fax := fun e => by rw [e, hd0] at hi₁; cases hi₁
  have hne2 : i₂ ≠ fax := fun e => by rw [e, hd0] at hi₂; cases hi₂
  have hne12 : i₁ ≠ i₂ := fun e => by rw [e, hi₂] at hi₁; cases hi₁
  let u := fax + 1
  let v := fax + 2
  have hpair : (depth6 (pos u) = 1 ∧ depth6 (pos v) = 2) ∨
      (depth6 (pos u) = 2 ∧ depth6 (pos v) = 1) := by
    rcases fin3_trichotomy fax i₁ with rfl | h1u | h1v
    · exact False.elim (hne1 rfl)
    · rcases fin3_trichotomy fax i₂ with rfl | h2u | h2v
      · exact False.elim (hne2 rfl)
      · exact False.elim (hne12 (h1u.trans h2u.symm))
      · left; exact ⟨by simpa only [u, ← h1u] using hi₁, by simpa only [v, ← h2v] using hi₂⟩
    · rcases fin3_trichotomy fax i₂ with rfl | h2u | h2v
      · exact False.elim (hne2 rfl)
      · right; exact ⟨by simpa only [u, ← h2u] using hi₂, by simpa only [v, ← h1v] using hi₁⟩
      · exact False.elim (hne12 (h1v.trans h2v.symm))
  have hmatch : ∀ a b : Fin 6, ((depth6 a = 1 ∧ depth6 b = 2) ∨ (depth6 a = 2 ∧ depth6 b = 1)) →
      ∃ flag : Bool, ∃ q : Fin 4, rotPair6 flag q = (a, b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact ⟨false, 0, rfl⟩ | exact ⟨false, 1, rfl⟩
      | exact ⟨false, 2, rfl⟩ | exact ⟨false, 3, rfl⟩
      | exact ⟨true, 0, rfl⟩ | exact ⟨true, 1, rfl⟩
      | exact ⟨true, 2, rfl⟩ | exact ⟨true, 3, rfl⟩
      | (exfalso; revert hab; simp [depth6])
  rcases hmatch (pos u) (pos v) hpair with ⟨flag, q, hfq⟩
  have hbuild : obliqueSticker (xor fb flag) ((fax, fb), q) = (pos, (fax, fb)) := by
    have hxor : xor fb (xor fb flag) = flag := by cases fb <;> cases flag <;> rfl
    refine Prod.ext (funext fun k => ?_) rfl
    simp only [obliqueSticker, hxor, hfq]
    rcases fin3_trichotomy fax k with hk | hk | hk
    · rw [hk]; simp [(fin3_add1_ne fax).symm, (fin3_add2_ne fax).symm, h0]
    · rw [hk]; simp [u]
    · rw [hk]; simp [(fin3_add1_ne_add2 fax).symm, v]
  cases hch : xor fb flag
  · left; exact ⟨((fax, fb), q), hch ▸ hbuild⟩
  · right; exact ⟨((fax, fb), q), hch ▸ hbuild⟩

private def cycleAxis {n : ℕ} (s : StickerPosition n) : StickerPosition n :=
  (fun k => s.1 (k + 2), (s.2.1 + 1, s.2.2))

private lemma cycleAxis_quarterTurn {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) :
    cycleAxis (quarterTurn axis layer s) =
      quarterTurn (axis + 1) layer (cycleAxis s) := by
  have h21 : axis + 1 + 2 = axis := by fin_cases axis <;> rfl
  rcases s with ⟨pos, fax, fb⟩
  have hcond : (cycleAxis (pos, (fax, fb))).1 (axis + 1) = layer ↔ pos axis = layer := by
    change pos (axis + 1 + 2) = layer ↔ pos axis = layer; rw [h21]
  by_cases h : pos axis = layer
  · have h' := hcond.mpr h
    unfold quarterTurn
    rw [if_pos h, if_pos h']
    refine Prod.ext (funext fun k => ?_) ?_
    · fin_cases axis <;> fin_cases k <;> rfl
    · fin_cases axis <;> fin_cases fax <;> cases fb <;> simp [cycleAxis]
  · have h' : ¬ (cycleAxis (pos, (fax, fb))).1 (axis + 1) = layer := fun e => h (hcond.mp e)
    unfold quarterTurn
    rw [if_neg h, if_neg h']

private def cycleIdx (x : ObliqueIdx) : ObliqueIdx :=
  ((x.1.1 + 1, x.1.2), x.2)

private def cycleIdxPerm : Perm ObliqueIdx where
  toFun := cycleIdx
  invFun x := ((x.1.1 + 2, x.1.2), x.2)
  left_inv := fun ⟨⟨ax, _⟩, _⟩ => by
    refine Prod.ext (Prod.ext ?_ rfl) rfl; change ax + 1 + 2 = ax; fin_cases ax <;> rfl
  right_inv := fun ⟨⟨ax, _⟩, _⟩ => by
    refine Prod.ext (Prod.ext ?_ rfl) rfl; change ax + 2 + 1 = ax; fin_cases ax <;> rfl

private lemma cycleAxis_obliqueSticker (chiral : Bool) (x : ObliqueIdx) :
    cycleAxis (obliqueSticker chiral x) = obliqueSticker chiral (cycleIdx x) := by
  rcases x with ⟨⟨ax, fb⟩, q⟩
  refine Prod.ext (funext fun k => ?_) rfl
  fin_cases ax <;> fin_cases k <;> rfl

private def cycle4List {α : Type*} [DecidableEq α] (a b c d : α) : Perm α :=
  Equiv.swap a b * Equiv.swap b c * Equiv.swap c d

private lemma cycle4_nodup_props {α : Type*} [DecidableEq α] [Fintype α]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let σ := cycle4List a b c d
    σ a = b ∧ σ b = c ∧ σ c = d ∧ σ d = a ∧ (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → σ x = x) ∧
      sign σ = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cycle4List, swap_apply_of_ne_of_ne hac had, swap_apply_of_ne_of_ne hab hac]
  · simp [cycle4List, swap_apply_of_ne_of_ne hbc hbd, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · simp [cycle4List, swap_apply_of_ne_of_ne had.symm hbd.symm,
      swap_apply_of_ne_of_ne hbd.symm hcd.symm]
  · simp [cycle4List]
  · intro x ha hb hc hd
    simp [cycle4List, swap_apply_of_ne_of_ne hc hd,
      swap_apply_of_ne_of_ne hb hc, swap_apply_of_ne_of_ne ha hb]
  · simp [cycle4List, map_mul, Perm.sign_swap hab, Perm.sign_swap hbc, Perm.sign_swap hcd]

private def obCyc0 (chiral : Bool) (lay : Fin 6) :
    ObliqueIdx × ObliqueIdx × ObliqueIdx × ObliqueIdx :=
  match chiral, lay with
  | false, 0 => (((0, false), 0), ((0, false), 1), ((0, false), 2), ((0, false), 3))
  | false, 5 => (((0, true), 0), ((0, true), 1), ((0, true), 2), ((0, true), 3))
  | false, 1 => (((1, false), 1), ((2, false), 0), ((1, true), 0), ((2, true), 3))
  | false, 2 => (((1, false), 0), ((2, false), 3), ((1, true), 1), ((2, true), 0))
  | false, 3 => (((1, false), 2), ((2, false), 1), ((1, true), 3), ((2, true), 2))
  | false, 4 => (((1, false), 3), ((2, false), 2), ((1, true), 2), ((2, true), 1))
  | true, 0 => (((0, false), 0), ((0, false), 1), ((0, false), 2), ((0, false), 3))
  | true, 5 => (((0, true), 0), ((0, true), 1), ((0, true), 2), ((0, true), 3))
  | true, 1 => (((1, false), 0), ((2, false), 3), ((1, true), 1), ((2, true), 0))
  | true, 2 => (((1, false), 1), ((2, false), 0), ((1, true), 0), ((2, true), 3))
  | true, 3 => (((1, false), 3), ((2, false), 2), ((1, true), 2), ((2, true), 1))
  | true, 4 => (((1, false), 2), ((2, false), 1), ((1, true), 3), ((2, true), 2))

private def obSlice0 (chiral : Bool) (lay : Fin 6) : Perm ObliqueIdx :=
  let t := obCyc0 chiral lay
  cycle4List t.1 t.2.1 t.2.2.1 t.2.2.2

private lemma obSlice0_sign (chiral : Bool) (lay : Fin 6) :
    sign (obSlice0 chiral lay) = -1 := by
  cases chiral <;> fin_cases lay <;>
    exact (cycle4_nodup_props (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h)).2.2.2.2.2

private lemma obSlice0_spec (chiral : Bool) (lay : Fin 6) (x : ObliqueIdx) :
    quarterTurn 0 lay (obliqueSticker chiral x) =
      obliqueSticker chiral (obSlice0 chiral lay x) := by
  rcases x with ⟨⟨ax, fb⟩, q⟩
  refine Prod.ext (funext fun k => ?_) ?_
  · cases chiral <;> fin_cases lay <;> fin_cases ax <;> cases fb <;>
      fin_cases q <;> fin_cases k <;> rfl
  · cases chiral <;> fin_cases lay <;> fin_cases ax <;> cases fb <;>
      fin_cases q <;> rfl

private def obSlice (chiral : Bool) (axis : Fin 3) (lay : Fin 6) : Perm ObliqueIdx :=
  (cycleIdxPerm ^ axis.val) * obSlice0 chiral lay * (cycleIdxPerm ^ axis.val)⁻¹

private lemma obSlice_sign (chiral : Bool) (axis : Fin 3) (lay : Fin 6) :
    sign (obSlice chiral axis lay) = -1 := by
  simp [obSlice, map_mul, obSlice0_sign]

private lemma obSlice_spec (chiral : Bool) (axis : Fin 3) (lay : Fin 6) (x : ObliqueIdx) :
    quarterTurn axis lay (obliqueSticker chiral x) =
      obliqueSticker chiral (obSlice chiral axis lay x) := by
  have hstep : ∀ (a : Fin 3) (σ : Perm ObliqueIdx),
      (∀ y, quarterTurn a lay (obliqueSticker chiral y) = obliqueSticker chiral (σ y)) →
      ∀ y, quarterTurn (a + 1) lay (obliqueSticker chiral y) =
        obliqueSticker chiral ((cycleIdxPerm * σ * cycleIdxPerm⁻¹) y) := by
    intro a σ hσ y
    have hy : cycleIdx (cycleIdxPerm⁻¹ y) = y := cycleIdxPerm.apply_symm_apply y
    conv_lhs => rw [← hy]
    rw [← cycleAxis_obliqueSticker, ← cycleAxis_quarterTurn, hσ, cycleAxis_obliqueSticker]
    rfl
  fin_cases axis
  · simpa [obSlice] using obSlice0_spec chiral lay x
  · simpa [obSlice, pow_one] using hstep 0 (obSlice0 chiral lay) (obSlice0_spec chiral lay) x
  · have h1 := hstep 0 (obSlice0 chiral lay) (obSlice0_spec chiral lay)
    have h2 := hstep 1 _ h1 x
    simpa [obSlice, pow_succ, mul_assoc] using h2

private lemma obSlice_pow_spec (chiral : Bool) (axis : Fin 3) (lay : Fin 6) (k : ℕ)
    (x : ObliqueIdx) :
    (qtPerm axis lay ^ k) (obliqueSticker chiral x) =
      obliqueSticker chiral ((obSlice chiral axis lay ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
    exact obSlice_spec chiral axis lay _

private lemma obSlice_conj_cycleIdx (chiral : Bool) (axis : Fin 3) (lay : Fin 6) :
    cycleIdxPerm * obSlice chiral axis lay * cycleIdxPerm⁻¹ =
      obSlice chiral (axis + 1) lay := by
  apply Equiv.ext
  intro x
  apply obliqueSticker_injective chiral
  rw [← obSlice_spec]
  have hx : cycleIdx (cycleIdxPerm⁻¹ x) = x := cycleIdxPerm.apply_symm_apply x
  conv_rhs => rw [← hx]
  rw [← cycleAxis_obliqueSticker, ← cycleAxis_quarterTurn, obSlice_spec, cycleAxis_obliqueSticker]
  rfl

private abbrev PairPerm := Perm ObliqueIdx × Perm ObliqueIdx

private def pairSlice (axis : Fin 3) (lay : Fin 6) : PairPerm :=
  (obSlice false axis lay, obSlice true axis lay)

private def evenPairSubgroup : Subgroup PairPerm where
  carrier p := sign p.1 = 1 ∧ sign p.2 = 1
  mul_mem' ha hb := ⟨by simp [map_mul, ha.1, hb.1], by simp [map_mul, ha.2, hb.2]⟩
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' ha := ⟨by simp [map_inv, ha.1], by simp [map_inv, ha.2]⟩

private instance : DecidablePred (· ∈ evenPairSubgroup) := fun p =>
  inferInstanceAs (Decidable (sign p.1 = 1 ∧ sign p.2 = 1))

private abbrev G0 := {p : PairPerm // p ∈ evenPairSubgroup}

private noncomputable instance : Fintype G0 :=
  @Fintype.ofFinite _ (@Finite.of_fintype _ (Subtype.fintype _))

private noncomputable instance decEqG0 : DecidableEq G0 := Classical.decEq G0

private lemma card_G0 : card G0 = (factorial 24 / 2) ^ 2 := by
  let A := {σ : Perm ObliqueIdx // sign σ = 1}
  have hA : card A = factorial 24 / 2 := Nat.eq_div_of_mul_eq_left (by norm_num) card_even_perm_24
  have heq : card G0 = card (A × A) := card_congr
      { toFun := fun g => (⟨g.1.1, g.2.1⟩, ⟨g.1.2, g.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [heq, card_prod, hA, sq]

private lemma card_G0_real :
    (card G0 : ℝ) = ((factorial 24 : ℝ) / 2) ^ 2 := by
  let A := {σ : Perm ObliqueIdx // sign σ = 1}
  have hA : (card A : ℝ) = (factorial 24 : ℝ) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    exact_mod_cast card_even_perm_24
  have heq : card G0 = card A ^ 2 := by
    rw [card_G0, Nat.eq_div_of_mul_eq_left (by norm_num) card_even_perm_24]
  rw [heq, cast_pow, hA]

private structure RowCode where
  fn : Face → Fin 4

private def zRCod : RowCode := ⟨fun _ => 0⟩

private instance : Nonempty RowCode := ⟨zRCod⟩

private noncomputable instance : Fintype RowCode :=
  @Fintype.ofFinite _ (@Finite.of_fintype _
    (Fintype.ofEquiv (Face → Fin 4)
      { toFun := RowCode.mk, invFun := RowCode.fn,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }))

private def allRowFaces : List Face :=
  [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

private def rLay6 (side : Bool) : Fin 6 := if side then 4 else 1

private def rowAct (w : RowCode) : PairPerm :=
  (allRowFaces.map fun f => pairSlice f.1 (rLay6 f.2) ^ (w.fn f).val).prod

private lemma rowAct_zero : rowAct zRCod = 1 := by
  simp [rowAct, zRCod, allRowFaces]

private def sRCod (f₀ : Face) (e : Fin 4) : RowCode :=
  ⟨fun f => if f = f₀ then e else 0⟩

private lemma rowAct_single (f₀ : Face) (e : Fin 4) :
    rowAct (sRCod f₀ e) = pairSlice f₀.1 (rLay6 f₀.2) ^ e.val := by
  rcases f₀ with ⟨ax, b⟩
  fin_cases ax <;> cases b <;> simp [rowAct, allRowFaces, sRCod]

private def tmplSpec (ν : Fin 6) : Fin 3 × Bool :=
  (⟨ν.val / 2, by omega⟩, ν.val % 2 == 1)

private def cLay6 (lb : Bool) : Fin 6 := if lb then 3 else 2

private def tmplBase (ν : Fin 6) : PairPerm :=
  let sp := tmplSpec ν
  let F := pairSlice sp.1 0
  let L := pairSlice (sp.1 + 1) (cLay6 sp.2)
  F * L * F⁻¹

private lemma tmplBase_sign (ν : Fin 6) :
    sign (tmplBase ν).1 = -1 ∧ sign (tmplBase ν).2 = -1 := by
  simp [tmplBase, pairSlice, map_mul, obSlice_sign]

private def passInfo (q : Fin 12) : Fin 6 × Bool :=
  (⟨q.val / 2, by omega⟩, q.val % 2 == 1)

private def passBase (q : Fin 12) : PairPerm :=
  let info := passInfo q
  if info.2 then (tmplBase info.1)⁻¹ else tmplBase info.1

private def passStep (q : Fin 12) (w : RowCode) : PairPerm :=
  rowAct w * passBase q * (rowAct w)⁻¹

private lemma passStep_zero (q : Fin 12) : passStep q zRCod = passBase q := by
  simp [passStep, rowAct_zero]

private lemma passStep_sign (q : Fin 12) (w : RowCode) :
    sign (passStep q w).1 = -1 ∧ sign (passStep q w).2 = -1 := by
  have hb : sign (passBase q).1 = -1 ∧ sign (passBase q).2 = -1 := by
    simp only [passBase]
    split_ifs <;> simp [map_inv, tmplBase_sign]
  simp [passStep, map_mul, hb.1, hb.2]

private def blockPair (u : Fin 12 → RowCode) : PairPerm :=
  ((finRange 12).map fun q => passStep q (u q)).prod

private lemma finRange12_eq :
    finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl

private lemma blockPair_mem_G0 (u : Fin 12 → RowCode) : blockPair u ∈ evenPairSubgroup := by
  have hs := fun q => passStep_sign q (u q)
  simp only [blockPair, finRange12_eq, map_cons, map_nil, prod_cons, prod_nil, mul_one]
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_mul, map_mul, (hs _).1]; rfl
  · simp only [Prod.snd_mul, map_mul, (hs _).2]; rfl

private def blockG0 (u : Fin 12 → RowCode) : G0 :=
  ⟨blockPair u, blockPair_mem_G0 u⟩

private lemma blockG0_zero : blockG0 (fun _ => zRCod) = 1 := by
  apply Subtype.ext
  simp only [blockG0, blockPair, passStep_zero, finRange12_eq, map_cons, map_nil,
    prod_cons, prod_nil, mul_one, passBase, passInfo]
  dsimp
  group

private def singlePassBlock (q₀ : Fin 12) (w : RowCode) : Fin 12 → RowCode :=
  fun q => if q = q₀ then w else zRCod

private lemma pInfP (ν : Fin 6) :
    passInfo ⟨2 * ν.val, by omega⟩ = (ν, false) ∧
      passInfo ⟨2 * ν.val + 1, by omega⟩ = (ν, true) := by
  fin_cases ν <;> exact ⟨rfl, rfl⟩

private lemma blockPair_singlePass (q₀ : Fin 12) (w : RowCode) :
    let info := passInfo q₀
    let g := tmplBase info.1
    let u := rowAct w
    blockPair (singlePassBlock q₀ w) =
      if info.2 then (u * g * u⁻¹ * g⁻¹)⁻¹ else u * g * u⁻¹ * g⁻¹ := by
  have hs : ∀ (q a : Fin 12), passStep q (singlePassBlock a w q) =
      if q = a then passStep a w else passBase q := fun q a => by
    unfold singlePassBlock; split_ifs with h
    · subst h; rfl
    · exact passStep_zero q
  have hpair_eq : ∀ (q0 q1 : Fin 12) (ν : Fin 6),
      q0 = ⟨2 * ν.val, by omega⟩ → q1 = ⟨2 * ν.val + 1, by omega⟩ → ∀ a : Fin 12,
      passStep q0 (singlePassBlock a w q0) * passStep q1 (singlePassBlock a w q1) =
        if a = q0 then rowAct w * tmplBase ν * (rowAct w)⁻¹ * (tmplBase ν)⁻¹
        else if a = q1 then (rowAct w * tmplBase ν * (rowAct w)⁻¹ * (tmplBase ν)⁻¹)⁻¹
        else 1 := by
    rintro _ _ ν rfl rfl a
    have h01 : (⟨2 * ν.val, by omega⟩ : Fin 12) ≠ ⟨2 * ν.val + 1, by omega⟩ :=
      fun e => by have := congrArg Fin.val e; dsimp at this; omega
    have hp0 := (pInfP ν).1
    have hp1 := (pInfP ν).2
    rw [hs _ a, hs _ a]
    by_cases ha0 : a = ⟨2 * ν.val, by omega⟩
    · subst ha0; rw [if_pos rfl, if_neg h01.symm, if_pos rfl]
      simp only [passStep, passBase, hp0, hp1, Bool.false_eq_true, ↓reduceIte]
    · by_cases ha1 : a = ⟨2 * ν.val + 1, by omega⟩
      · subst ha1; rw [if_neg h01, if_pos rfl, if_neg h01.symm, if_pos rfl]
        simp only [passStep, passBase, hp0, hp1, Bool.false_eq_true, ↓reduceIte]; group
      · rw [if_neg (fun e => ha0 e.symm), if_neg (fun e => ha1 e.symm), if_neg ha0, if_neg ha1]
        simp only [passBase, hp0, hp1, Bool.false_eq_true, ↓reduceIte]; group
  have hsplit : blockPair (singlePassBlock q₀ w) =
      (passStep 0 (singlePassBlock q₀ w 0) * passStep 1 (singlePassBlock q₀ w 1)) *
      (passStep 2 (singlePassBlock q₀ w 2) * passStep 3 (singlePassBlock q₀ w 3)) *
      (passStep 4 (singlePassBlock q₀ w 4) * passStep 5 (singlePassBlock q₀ w 5)) *
      (passStep 6 (singlePassBlock q₀ w 6) * passStep 7 (singlePassBlock q₀ w 7)) *
      (passStep 8 (singlePassBlock q₀ w 8) * passStep 9 (singlePassBlock q₀ w 9)) *
      (passStep 10 (singlePassBlock q₀ w 10) * passStep 11 (singlePassBlock q₀ w 11)) := by
    unfold blockPair; rw [finRange12_eq]
    simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one, mul_assoc]
  rw [hsplit, hpair_eq 0 1 0 rfl rfl q₀, hpair_eq 2 3 1 rfl rfl q₀, hpair_eq 4 5 2 rfl rfl q₀,
    hpair_eq 6 7 3 rfl rfl q₀, hpair_eq 8 9 4 rfl rfl q₀, hpair_eq 10 11 5 rfl rfl q₀]
  fin_cases q₀ <;> simp [passInfo]


/-! ### Pure Niklas 3-cycles from the 6 templates and full generation of `Alt(24) x Alt(24)` -/

private def nkBas (ax : Fin 3) (lb : Bool) : PairPerm :=
  let F := pairSlice ax 0
  let L := pairSlice (ax + 1) (cLay6 lb)
  F * L * F⁻¹

private lemma tmplBase_eq_niklas (ax : Fin 3) (lb : Bool) :
    ∃ ν : Fin 6, tmplBase ν = nkBas ax lb ∧ passInfo ⟨2 * ν.val, by omega⟩ = (ν, false) := by
  fin_cases ax <;> cases lb
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩
  · exact ⟨3, rfl, rfl⟩
  · exact ⟨4, rfl, rfl⟩
  · exact ⟨5, rfl, rfl⟩

private lemma niklas_support_ax0 (lb rb : Bool) (e : Fin 4) (he : e ≠ 0) :
    let u := pairSlice 1 (rLay6 rb) ^ e.val
    let g := nkBas 0 lb
    let c := u * g * u⁻¹ * g⁻¹
    if rb = lb then
      c.2 = 1 ∧
        let p : ObliqueIdx := if lb then ((0, false), 2) else ((0, false), 0)
        IsTriple p (u.1 p) (g.1 p) ∧ c.1 = threeCycle p (u.1 p) (g.1 p)
    else
      c.1 = 1 ∧
        let p : ObliqueIdx := if lb then ((0, false), 3) else ((0, false), 1)
        IsTriple p (u.2 p) (g.2 p) ∧ c.2 = threeCycle p (u.2 p) (g.2 p) := by
  cases lb <;> cases rb
  · -- lb = false, rb = false -> pure 3-cycle on O_{1,2} at ((0, false), 0), id on O_{2,1}
    simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · apply comm_eq_one_of_disjoint
      rintro ⟨⟨ax, fb⟩, q⟩ ⟨hu, hg⟩
      fin_cases e
      · exact he rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
    · have hc := comm_eq_threeCycle_of_single_inter
        ((pairSlice 1 (rLay6 false) ^ e.val).1) ((nkBas 0 false).1) ((0, false), 0)
        (by fin_cases e
            · exact False.elim (he rfl)
            · intro h; cases h
            · intro h; cases h
            · intro h; cases h)
        (by intro h; cases h)
        (by rintro ⟨⟨ax, fb⟩, q⟩ hu hg
            fin_cases e
            · exact False.elim (he rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl))
      exact ⟨⟨hc.1.2.1, hc.1.1, hc.1.2.2.symm⟩, hc.2⟩
  · -- lb = false, rb = true -> pure 3-cycle on O_{2,1} at ((0, false), 1), id on O_{1,2}
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · apply comm_eq_one_of_disjoint
      rintro ⟨⟨ax, fb⟩, q⟩ ⟨hu, hg⟩
      fin_cases e
      · exact he rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
    · have hc := comm_eq_threeCycle_of_single_inter
        ((pairSlice 1 (rLay6 true) ^ e.val).2) ((nkBas 0 false).2) ((0, false), 1)
        (by fin_cases e
            · exact False.elim (he rfl)
            · intro h; cases h
            · intro h; cases h
            · intro h; cases h)
        (by intro h; cases h)
        (by rintro ⟨⟨ax, fb⟩, q⟩ hu hg
            fin_cases e
            · exact False.elim (he rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl))
      exact ⟨⟨hc.1.2.1, hc.1.1, hc.1.2.2.symm⟩, hc.2⟩
  · -- lb = true, rb = false -> pure 3-cycle on O_{2,1} at ((0, false), 3), id on O_{1,2}
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · apply comm_eq_one_of_disjoint
      rintro ⟨⟨ax, fb⟩, q⟩ ⟨hu, hg⟩
      fin_cases e
      · exact he rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
    · have hc := comm_eq_threeCycle_of_single_inter
        ((pairSlice 1 (rLay6 false) ^ e.val).2) ((nkBas 0 true).2) ((0, false), 3)
        (by fin_cases e
            · exact False.elim (he rfl)
            · intro h; cases h
            · intro h; cases h
            · intro h; cases h)
        (by intro h; cases h)
        (by rintro ⟨⟨ax, fb⟩, q⟩ hu hg
            fin_cases e
            · exact False.elim (he rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl))
      exact ⟨⟨hc.1.2.1, hc.1.1, hc.1.2.2.symm⟩, hc.2⟩
  · -- lb = true, rb = true -> pure 3-cycle on O_{1,2} at ((0, false), 2), id on O_{2,1}
    simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · apply comm_eq_one_of_disjoint
      rintro ⟨⟨ax, fb⟩, q⟩ ⟨hu, hg⟩
      fin_cases e
      · exact he rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
      · fin_cases ax <;> cases fb <;> fin_cases q <;>
          first | exact hu rfl | exact hg rfl
    · have hc := comm_eq_threeCycle_of_single_inter
        ((pairSlice 1 (rLay6 true) ^ e.val).1) ((nkBas 0 true).1) ((0, false), 2)
        (by fin_cases e
            · exact False.elim (he rfl)
            · intro h; cases h
            · intro h; cases h
            · intro h; cases h)
        (by intro h; cases h)
        (by rintro ⟨⟨ax, fb⟩, q⟩ hu hg
            fin_cases e
            · exact False.elim (he rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl)
            · fin_cases ax <;> cases fb <;> fin_cases q <;>
                first | rfl | exact False.elim (hu rfl) | exact False.elim (hg rfl))
      exact ⟨⟨hc.1.2.1, hc.1.1, hc.1.2.2.symm⟩, hc.2⟩

private lemma conj_cycleIdx_pow (chiral : Bool) (ax a : Fin 3) (lay : Fin 6) :
    (cycleIdxPerm ^ ax.val) * obSlice chiral a lay * (cycleIdxPerm ^ ax.val)⁻¹ =
      obSlice chiral (a + ax) lay := by
  fin_cases ax
  · change 1 * obSlice chiral a lay * 1⁻¹ = obSlice chiral (a + 0) lay; simp
  · change cycleIdxPerm * obSlice chiral a lay * cycleIdxPerm⁻¹ = obSlice chiral (a + 1) lay
    exact obSlice_conj_cycleIdx chiral a lay
  · have h1 := obSlice_conj_cycleIdx chiral a lay
    have h2 := obSlice_conj_cycleIdx chiral (a + 1) lay
    have ha : a + 1 + 1 = a + (2 : Fin 3) := by fin_cases a <;> rfl
    calc (cycleIdxPerm ^ 2) * obSlice chiral a lay * (cycleIdxPerm ^ 2)⁻¹
        = cycleIdxPerm * (cycleIdxPerm * obSlice chiral a lay * cycleIdxPerm⁻¹) *
            cycleIdxPerm⁻¹ := by rw [sq]; group
      _ = obSlice chiral (a + 2) lay := by rw [h1, h2, ha]

private lemma ciPwA (ax : Fin 3) (x : ObliqueIdx) :
    (cycleIdxPerm ^ ax.val) x = ((x.1.1 + ax, x.1.2), x.2) := by
  rcases x with ⟨⟨a, fb⟩, q⟩
  fin_cases ax
  · change ((a, fb), q) = ((a + 0, fb), q); simp
  · rfl
  · change cycleIdx (cycleIdx ((a, fb), q)) = ((a + 2, fb), q)
    fin_cases a <;> simp [cycleIdx]

private lemma prod_fst_pow (p : PairPerm) (m : ℕ) : (p ^ m).1 = p.1 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Prod.fst_mul, ih, pow_succ]

private lemma prod_snd_pow (p : PairPerm) (m : ℕ) : (p ^ m).2 = p.2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Prod.snd_mul, ih, pow_succ]

private lemma niklas_pure_left (ax : Fin 3) (lb : Bool) (e : Fin 4) (he : e ≠ 0) :
    let w := sRCod (ax + 1, lb) e
    let g := nkBas ax lb
    let c := rowAct w * g * (rowAct w)⁻¹ * g⁻¹
    let r := cycleIdxPerm ^ ax.val
    let p₀ : ObliqueIdx := if lb then ((0, false), 2) else ((0, false), 0)
    let u₀ := (pairSlice 1 (rLay6 lb) ^ e.val).1
    let g₀ := (nkBas 0 lb).1
    c.2 = 1 ∧ IsTriple (r p₀) (r (u₀ p₀)) (r (g₀ p₀)) ∧
      c.1 = threeCycle (r p₀) (r (u₀ p₀)) (r (g₀ p₀)) := by
  have h0 := niklas_support_ax0 lb lb e he
  simp only [↓reduceIte] at h0
  rcases h0 with ⟨hc2, htr0, hc1⟩
  let r := cycleIdxPerm ^ ax.val
  have hconj_pow : ∀ (ρ τ : Perm ObliqueIdx) (m : ℕ),
      ρ * τ ^ m * ρ⁻¹ = (ρ * τ * ρ⁻¹) ^ m := by
    intro ρ τ m; induction m with
    | zero => simp
    | succ m ih =>
      calc ρ * τ ^ (m + 1) * ρ⁻¹ = (ρ * τ ^ m * ρ⁻¹) * (ρ * τ * ρ⁻¹) := by rw [pow_succ]; group
        _ = (ρ * τ * ρ⁻¹) ^ (m + 1) := by rw [ih, pow_succ]
  have hu' : ∀ ch : Bool, obSlice ch (ax + 1) (rLay6 lb) ^ e.val =
        r * (obSlice ch 1 (rLay6 lb) ^ e.val) * r⁻¹ := fun ch => by
    rw [hconj_pow, conj_cycleIdx_pow, add_comm 1 ax]
  have hg' : ∀ ch : Bool, (if ch then (nkBas ax lb).2 else (nkBas ax lb).1) =
        r * (if ch then (nkBas 0 lb).2 else (nkBas 0 lb).1) * r⁻¹ := fun ch => by
    have hF := conj_cycleIdx_pow ch ax 0 0
    have hL := conj_cycleIdx_pow ch ax 1 (cLay6 lb)
    rw [zero_add] at hF; rw [add_comm 1 ax] at hL
    cases ch
    · dsimp only [Bool.false_eq_true, ↓reduceIte, nkBas, pairSlice]
      change obSlice false ax 0 * obSlice false (ax + 1) (cLay6 lb) * (obSlice false ax 0)⁻¹ =
        r * (obSlice false 0 0 * obSlice false 1 (cLay6 lb) * (obSlice false 0 0)⁻¹) * r⁻¹
      rw [← hF, ← hL]; dsimp only [r]; group
    · dsimp only [↓reduceIte, nkBas, pairSlice]
      change obSlice true ax 0 * obSlice true (ax + 1) (cLay6 lb) * (obSlice true ax 0)⁻¹ =
        r * (obSlice true 0 0 * obSlice true 1 (cLay6 lb) * (obSlice true 0 0)⁻¹) * r⁻¹
      rw [← hF, ← hL]; dsimp only [r]; group
  have hcomm : ∀ ch : Bool, (if ch then (rowAct (sRCod (ax + 1, lb) e) * nkBas ax lb *
        (rowAct (sRCod (ax + 1, lb) e))⁻¹ * (nkBas ax lb)⁻¹).2
       else (rowAct (sRCod (ax + 1, lb) e) * nkBas ax lb *
        (rowAct (sRCod (ax + 1, lb) e))⁻¹ * (nkBas ax lb)⁻¹).1) =
      r * (if ch then ((pairSlice 1 (rLay6 lb) ^ e.val) * nkBas 0 lb *
            (pairSlice 1 (rLay6 lb) ^ e.val)⁻¹ * (nkBas 0 lb)⁻¹).2
           else ((pairSlice 1 (rLay6 lb) ^ e.val) * nkBas 0 lb *
            (pairSlice 1 (rLay6 lb) ^ e.val)⁻¹ * (nkBas 0 lb)⁻¹).1) * r⁻¹ := by
    intro ch
    rw [rowAct_single]
    have h1 := hu' ch
    have h2 := hg' ch
    cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;>
      simp only [pairSlice, prod_fst_pow, prod_snd_pow, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_inv, Prod.snd_inv, h1, h2] <;> group
  refine ⟨?_, ?_, ?_⟩
  · have := hcomm true
    simp only [↓reduceIte, hc2, mul_one, mul_inv_cancel] at this
    exact this
  · exact ⟨fun e => htr0.1 (r.injective e), fun e => htr0.2.1 (r.injective e),
      fun e => htr0.2.2 (r.injective e)⟩
  · have := hcomm false
    simp only [Bool.false_eq_true, ↓reduceIte, hc1, cnjTc] at this
    exact this

private lemma niklas_pure_right (ax : Fin 3) (lb : Bool) (e : Fin 4) (he : e ≠ 0) :
    let w := sRCod (ax + 1, !lb) e
    let g := nkBas ax lb
    let c := rowAct w * g * (rowAct w)⁻¹ * g⁻¹
    let r := cycleIdxPerm ^ ax.val
    let p₀ : ObliqueIdx := if lb then ((0, false), 3) else ((0, false), 1)
    let u₀ := (pairSlice 1 (rLay6 (!lb)) ^ e.val).2
    let g₀ := (nkBas 0 lb).2
    c.1 = 1 ∧ IsTriple (r p₀) (r (u₀ p₀)) (r (g₀ p₀)) ∧
      c.2 = threeCycle (r p₀) (r (u₀ p₀)) (r (g₀ p₀)) := by
  have h0 := niklas_support_ax0 lb (!lb) e he
  rw [if_neg (by cases lb <;> intro h <;> cases h)] at h0
  rcases h0 with ⟨hc1, htr0, hc2⟩
  let r := cycleIdxPerm ^ ax.val
  have hconj_pow : ∀ (ρ τ : Perm ObliqueIdx) (m : ℕ),
      ρ * τ ^ m * ρ⁻¹ = (ρ * τ * ρ⁻¹) ^ m := by
    intro ρ τ m; induction m with
    | zero => simp
    | succ m ih =>
      calc ρ * τ ^ (m + 1) * ρ⁻¹ = (ρ * τ ^ m * ρ⁻¹) * (ρ * τ * ρ⁻¹) := by rw [pow_succ]; group
        _ = (ρ * τ * ρ⁻¹) ^ (m + 1) := by rw [ih, pow_succ]
  have hu' : ∀ ch : Bool, obSlice ch (ax + 1) (rLay6 (!lb)) ^ e.val =
        r * (obSlice ch 1 (rLay6 (!lb)) ^ e.val) * r⁻¹ := fun ch => by
    rw [hconj_pow, conj_cycleIdx_pow, add_comm 1 ax]
  have hg' : ∀ ch : Bool, (if ch then (nkBas ax lb).2 else (nkBas ax lb).1) =
        r * (if ch then (nkBas 0 lb).2 else (nkBas 0 lb).1) * r⁻¹ := fun ch => by
    have hF := conj_cycleIdx_pow ch ax 0 0
    have hL := conj_cycleIdx_pow ch ax 1 (cLay6 lb)
    rw [zero_add] at hF; rw [add_comm 1 ax] at hL
    cases ch
    · dsimp only [Bool.false_eq_true, ↓reduceIte, nkBas, pairSlice]
      change obSlice false ax 0 * obSlice false (ax + 1) (cLay6 lb) * (obSlice false ax 0)⁻¹ =
        r * (obSlice false 0 0 * obSlice false 1 (cLay6 lb) * (obSlice false 0 0)⁻¹) * r⁻¹
      rw [← hF, ← hL]; dsimp only [r]; group
    · dsimp only [↓reduceIte, nkBas, pairSlice]
      change obSlice true ax 0 * obSlice true (ax + 1) (cLay6 lb) * (obSlice true ax 0)⁻¹ =
        r * (obSlice true 0 0 * obSlice true 1 (cLay6 lb) * (obSlice true 0 0)⁻¹) * r⁻¹
      rw [← hF, ← hL]; dsimp only [r]; group
  have hcomm : ∀ ch : Bool, (if ch then (rowAct (sRCod (ax + 1, !lb) e) * nkBas ax lb *
        (rowAct (sRCod (ax + 1, !lb) e))⁻¹ * (nkBas ax lb)⁻¹).2
       else (rowAct (sRCod (ax + 1, !lb) e) * nkBas ax lb *
        (rowAct (sRCod (ax + 1, !lb) e))⁻¹ * (nkBas ax lb)⁻¹).1) =
      r * (if ch then ((pairSlice 1 (rLay6 (!lb)) ^ e.val) * nkBas 0 lb *
            (pairSlice 1 (rLay6 (!lb)) ^ e.val)⁻¹ * (nkBas 0 lb)⁻¹).2
           else ((pairSlice 1 (rLay6 (!lb)) ^ e.val) * nkBas 0 lb *
            (pairSlice 1 (rLay6 (!lb)) ^ e.val)⁻¹ * (nkBas 0 lb)⁻¹).1) * r⁻¹ := by
    intro ch
    rw [rowAct_single]
    have h1 := hu' ch
    have h2 := hg' ch
    cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;>
      simp only [pairSlice, prod_fst_pow, prod_snd_pow, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_inv, Prod.snd_inv, h1, h2] <;> group
  refine ⟨?_, ?_, ?_⟩
  · have := hcomm false
    simp only [Bool.false_eq_true, ↓reduceIte, hc1, mul_one, mul_inv_cancel] at this
    exact this
  · exact ⟨fun e => htr0.1 (r.injective e), fun e => htr0.2.1 (r.injective e),
      fun e => htr0.2.2 (r.injective e)⟩
  · have := hcomm true
    simp only [↓reduceIte, hc2, cnjTc] at this
    exact this

private lemma pass_has_pure_threeCycles (q : Fin 12) :
    (∃ w₀ : RowCode, blockG0 (singlePassBlock q w₀) = 1) ∧
    (∃ w₁ : RowCode, ∃ a b c : ObliqueIdx, IsTriple a b c ∧
      (blockG0 (singlePassBlock q w₁)).1 = (threeCycle a b c, 1)) ∧
    (∃ w₂ : RowCode, ∃ a b c : ObliqueIdx, IsTriple a b c ∧
      (blockG0 (singlePassBlock q w₂)).1 = (1, threeCycle a b c)) := by
  refine ⟨⟨zRCod, ?_⟩, ?_, ?_⟩
  · have : singlePassBlock q zRCod = fun _ => zRCod := by
      funext q'; simp [singlePassBlock]
    rw [this, blockG0_zero]
  · let sp := tmplSpec (passInfo q).1
    have hbase : tmplBase (passInfo q).1 = nkBas sp.1 sp.2 := rfl
    let w₁ := sRCod (sp.1 + 1, sp.2) 1
    have hL := niklas_pure_left sp.1 sp.2 1 (by intro h; cases h)
    rcases hL with ⟨hc2, htr, hc1⟩
    have hbp := blockPair_singlePass q w₁
    dsimp only at hbp
    rw [hbase] at hbp
    cases hflag : (passInfo q).2
    · rw [hflag, if_neg Bool.false_ne_true] at hbp
      refine ⟨w₁, _, _, _, htr, ?_⟩
      change blockPair (singlePassBlock q w₁) = _
      rw [hbp]; exact Prod.ext hc1 hc2
    · rw [hflag, if_pos rfl] at hbp
      refine ⟨w₁, _, _, _, ⟨htr.1.symm, htr.2.2, htr.2.1⟩, ?_⟩
      change blockPair (singlePassBlock q w₁) = _
      rw [hbp]; apply Prod.ext
      · rw [Prod.fst_inv, hc1, threeCycle_inv htr]
      · rw [Prod.snd_inv, hc2, inv_one]
  · let sp := tmplSpec (passInfo q).1
    have hbase : tmplBase (passInfo q).1 = nkBas sp.1 sp.2 := rfl
    let w₂ := sRCod (sp.1 + 1, !sp.2) 1
    have hR := niklas_pure_right sp.1 sp.2 1 (by intro h; cases h)
    rcases hR with ⟨hc1, htr, hc2⟩
    have hbp := blockPair_singlePass q w₂
    dsimp only at hbp
    rw [hbase] at hbp
    cases hflag : (passInfo q).2
    · rw [hflag, if_neg Bool.false_ne_true] at hbp
      refine ⟨w₂, _, _, _, htr, ?_⟩
      change blockPair (singlePassBlock q w₂) = _
      rw [hbp]; exact Prod.ext hc1 hc2
    · rw [hflag, if_pos rfl] at hbp
      refine ⟨w₂, _, _, _, ⟨htr.1.symm, htr.2.2, htr.2.1⟩, ?_⟩
      change blockPair (singlePassBlock q w₂) = _
      rw [hbp]; apply Prod.ext
      · rw [Prod.fst_inv, hc1, inv_one]
      · rw [Prod.snd_inv, hc2, threeCycle_inv htr]

private def blockRange : Set G0 := Set.range blockG0

private lemma closure_blockRange_eq_top : Subgroup.closure blockRange = ⊤ := by
  let K := Subgroup.closure blockRange
  let H₁ : Subgroup (Perm ObliqueIdx) :=
    { carrier := fun σ => ∃ h : sign σ = 1, (⟨(σ, 1), h, by simp⟩ : G0) ∈ K
      mul_mem' := by
        rintro σ τ ⟨hσ, hmσ⟩ ⟨hτ, hmτ⟩
        refine ⟨by rw [map_mul, hσ, hτ, one_mul], ?_⟩
        convert K.mul_mem hmσ hmτ using 1
        exact Subtype.ext (Prod.ext rfl (one_mul 1).symm)
      one_mem' := ⟨by simp, K.one_mem⟩
      inv_mem' := by
        rintro σ ⟨hσ, hmσ⟩
        refine ⟨by rw [map_inv, hσ, inv_one], ?_⟩
        convert K.inv_mem hmσ using 1
        exact Subtype.ext (Prod.ext rfl inv_one.symm) }
  let H₂ : Subgroup (Perm ObliqueIdx) :=
    { carrier := fun σ => ∃ h : sign σ = 1, (⟨(1, σ), by simp, h⟩ : G0) ∈ K
      mul_mem' := by
        rintro σ τ ⟨hσ, hmσ⟩ ⟨hτ, hmτ⟩
        refine ⟨by rw [map_mul, hσ, hτ, one_mul], ?_⟩
        convert K.mul_mem hmσ hmτ using 1
        exact Subtype.ext (Prod.ext (one_mul 1).symm rfl)
      one_mem' := ⟨by simp, K.one_mem⟩
      inv_mem' := by
        rintro σ ⟨hσ, hmσ⟩
        refine ⟨by rw [map_inv, hσ, inv_one], ?_⟩
        convert K.inv_mem hmσ using 1
        exact Subtype.ext (Prod.ext inv_one.symm rfl) }
  have hLmem : ∀ (ax : Fin 3) (lb : Bool) (e : Fin 4) (he : e ≠ 0),
      let r := cycleIdxPerm ^ ax.val
      let p₀ : ObliqueIdx := if lb then ((0, false), 2) else ((0, false), 0)
      let u₀ := (pairSlice 1 (rLay6 lb) ^ e.val).1
      let g₀ := (nkBas 0 lb).1
      ThreeCycleRel H₁ (r p₀) (r (u₀ p₀)) ∧ ThreeCycleRel H₁ (r p₀) (r (g₀ p₀)) ∧
        ThreeCycleRel H₁ (r (u₀ p₀)) (r (g₀ p₀)) := by
    intro ax lb e he
    rcases tmplBase_eq_niklas ax lb with ⟨ν, hν, hpi⟩
    let q₀ : Fin 12 := ⟨2 * ν.val, by omega⟩
    let w := sRCod (ax + 1, lb) e
    rcases niklas_pure_left ax lb e he with ⟨hc2, htr, hc1⟩
    have hbp := blockPair_singlePass q₀ w
    dsimp only at hbp
    rw [hpi, if_neg Bool.false_ne_true, hν] at hbp
    let r := cycleIdxPerm ^ ax.val
    let p₀ : ObliqueIdx := if lb then ((0, false), 2) else ((0, false), 0)
    let p₁ := r p₀
    let p₂ := r ((pairSlice 1 (rLay6 lb) ^ e.val).1 p₀)
    let p₃ := r ((nkBas 0 lb).1 p₀)
    have hmemK : blockG0 (singlePassBlock q₀ w) ∈ K := Subgroup.subset_closure ⟨_, rfl⟩
    have heq : (blockG0 (singlePassBlock q₀ w)).1 = (threeCycle p₁ p₂ p₃, 1) := by
      change blockPair (singlePassBlock q₀ w) = _; rw [hbp]; exact Prod.ext hc1 hc2
    have hmemH₁ : threeCycle p₁ p₂ p₃ ∈ H₁ :=
      ⟨tcSgn _ _ _ htr, by
        have : (⟨(threeCycle p₁ p₂ p₃, 1), tcSgn _ _ _ htr, by simp⟩ : G0) =
            blockG0 (singlePassBlock q₀ w) := Subtype.ext heq.symm
        rwa [this]⟩
    have hall := threeCycleRel_of_mem H₁ htr hmemH₁
    exact ⟨hall.1, tcrSy H₁ hall.2.2, hall.2.1⟩
  have h2a : ∀ a : Fin 3, (2 : Fin 3) + a = a + 2 := fun a => add_comm 2 a
  have h12a : ∀ a : Fin 3, a + 1 + 2 = a := by intro a; fin_cases a <;> rfl
  have hconn₁ : ∀ x : ObliqueIdx, ThreeCycleRel H₁ ((0, true), 0) x := by
    have hstar0 : ∀ ax : Fin 3, ThreeCycleRel H₁ ((ax, false), 0) ((ax + 2, true), 0) ∧
        ThreeCycleRel H₁ ((ax, false), 0) ((ax + 2, true), 1) ∧
        ThreeCycleRel H₁ ((ax, false), 0) ((ax, true), 3) ∧
        ThreeCycleRel H₁ ((ax, false), 0) ((ax + 2, false), 1) := by
      intro ax
      have he1 := hLmem ax false 1 (by intro h; cases h)
      have he2 := hLmem ax false 2 (by intro h; cases h)
      have he3 := hLmem ax false 3 (by intro h; cases h)
      have h1 : (cycleIdxPerm ^ ax.val) ((0, false), 0) = ((ax, false), 0) := by
        rw [ciPwA]; simp
      have hg : (cycleIdxPerm ^ ax.val) (((nkBas 0 false).1) ((0, false), 0)) =
          ((ax + 2, true), 1) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 1) = _
        rw [ciPwA]; simp [h2a]
      have hu1 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 false) ^ 1).1) ((0, false), 0)) = ((ax + 2, true), 0) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 0) = _
        rw [ciPwA]; simp [h2a]
      have hu2 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 false) ^ 2).1) ((0, false), 0)) = ((ax, true), 3) := by
        change (cycleIdxPerm ^ ax.val) ((0, true), 3) = _; rw [ciPwA]; simp
      have hu3 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 false) ^ 3).1) ((0, false), 0)) = ((ax + 2, false), 1) := by
        change (cycleIdxPerm ^ ax.val) ((2, false), 1) = _
        rw [ciPwA]; simp [h2a]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := he1.1; simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_one] at h
        rwa [h1, hu1] at h
      · have h := he1.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at h; rwa [h1, hg] at h
      · have h := he2.1; simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_two] at h
        rwa [h1, hu2] at h
      · have h := he3.1
        simp only [Bool.false_eq_true, ↓reduceIte, show (3 : Fin 4).val = 3 from rfl] at h
        rwa [h1, hu3] at h
    have hstar2 : ∀ ax : Fin 3, ThreeCycleRel H₁ ((ax, false), 2) ((ax + 2, true), 2) ∧
        ThreeCycleRel H₁ ((ax, false), 2) ((ax + 2, true), 3) ∧
        ThreeCycleRel H₁ ((ax, false), 2) ((ax, true), 1) ∧
        ThreeCycleRel H₁ ((ax, false), 2) ((ax + 2, false), 3) := by
      intro ax
      have he1 := hLmem ax true 1 (by intro h; cases h)
      have he2 := hLmem ax true 2 (by intro h; cases h)
      have he3 := hLmem ax true 3 (by intro h; cases h)
      have h1 : (cycleIdxPerm ^ ax.val) ((0, false), 2) = ((ax, false), 2) := by
        rw [ciPwA]; simp
      have hg : (cycleIdxPerm ^ ax.val) (((nkBas 0 true).1) ((0, false), 2)) =
          ((ax + 2, true), 3) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 3) = _
        rw [ciPwA]; simp [h2a]
      have hu1 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 true) ^ 1).1) ((0, false), 2)) = ((ax + 2, true), 2) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 2) = _
        rw [ciPwA]; simp [h2a]
      have hu2 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 true) ^ 2).1) ((0, false), 2)) = ((ax, true), 1) := by
        change (cycleIdxPerm ^ ax.val) ((0, true), 1) = _; rw [ciPwA]; simp
      have hu3 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 true) ^ 3).1) ((0, false), 2)) = ((ax + 2, false), 3) := by
        change (cycleIdxPerm ^ ax.val) ((2, false), 3) = _
        rw [ciPwA]; simp [h2a]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := he1.1; simp only [↓reduceIte, Fin.val_one] at h; rwa [h1, hu1] at h
      · have h := he1.2.1; simp only [↓reduceIte] at h; rwa [h1, hg] at h
      · have h := he2.1; simp only [↓reduceIte, Fin.val_two] at h; rwa [h1, hu2] at h
      · have h := he3.1; simp only [↓reduceIte, show (3 : Fin 4).val = 3 from rfl] at h
        rwa [h1, hu3] at h
    have hT01 : ∀ a : Fin 3, ThreeCycleRel H₁ ((a, true), 0) ((a, true), 1) := fun a => by
      have h1 := (hstar0 (a + 1)).1; have h2 := (hstar0 (a + 1)).2.1
      rw [h12a a] at h1 h2
      exact tcrTr H₁ (tcrSy H₁ h1) h2
    have hT23 : ∀ a : Fin 3, ThreeCycleRel H₁ ((a, true), 2) ((a, true), 3) := fun a => by
      have h1 := (hstar2 (a + 1)).1; have h2 := (hstar2 (a + 1)).2.1
      rw [h12a a] at h1 h2
      exact tcrTr H₁ (tcrSy H₁ h1) h2
    have hT12 : ∀ a : Fin 3, ThreeCycleRel H₁ ((a, true), 1) ((a + 2, true), 2) := fun a =>
      tcrTr H₁ (tcrSy H₁ (hstar2 a).2.2.1) (hstar2 a).1
    have hT30 : ∀ a : Fin 3, ThreeCycleRel H₁ ((a, true), 3) ((a + 2, true), 0) := fun a =>
      tcrTr H₁ (tcrSy H₁ (hstar0 a).2.2.1) (hstar0 a).1
    have c1 := hT01 0
    have c2 := tcrTr H₁ c1 (hT12 0)
    have c3 := tcrTr H₁ c2 (hT23 2)
    have c4 := tcrTr H₁ c3 (hT30 2)
    have c5 := tcrTr H₁ c4 (hT01 1)
    have c6 := tcrTr H₁ c5 (hT12 1)
    have c7 := tcrTr H₁ c6 (hT23 0)
    have c8 := tcrTr H₁ c7 (hT30 0)
    have c9 := tcrTr H₁ c8 (hT01 2)
    have c10 := tcrTr H₁ c9 (hT12 2)
    have c11 := tcrTr H₁ c10 (hT23 1)
    have htrue : ∀ (a : Fin 3) (q : Fin 4), ThreeCycleRel H₁ ((0, true), 0) ((a, true), q) := by
      intro a q
      fin_cases a <;> fin_cases q
      · exact tcrRf H₁ _
      · exact c1
      · exact c6
      · exact c7
      · exact c4
      · exact c5
      · exact c10
      · exact c11
      · exact c8
      · exact c9
      · exact c2
      · exact c3
    rintro ⟨⟨a, fb⟩, q⟩
    cases fb
    · fin_cases q
      · exact tcrTr H₁ (htrue a 3) (tcrSy H₁ (hstar0 a).2.2.1)
      · have h := (hstar0 (a + 1)).2.2.2; rw [h12a a] at h
        exact tcrTr H₁ (tcrTr H₁ (htrue (a + 1) 3)
          (tcrSy H₁ (hstar0 (a + 1)).2.2.1)) h
      · exact tcrTr H₁ (htrue a 1) (tcrSy H₁ (hstar2 a).2.2.1)
      · have h := (hstar2 (a + 1)).2.2.2; rw [h12a a] at h
        exact tcrTr H₁ (tcrTr H₁ (htrue (a + 1) 1)
          (tcrSy H₁ (hstar2 (a + 1)).2.2.1)) h
    · exact htrue a q
  have hRmem : ∀ (ax : Fin 3) (lb : Bool) (e : Fin 4) (he : e ≠ 0),
      let r := cycleIdxPerm ^ ax.val
      let p₀ : ObliqueIdx := if lb then ((0, false), 3) else ((0, false), 1)
      let u₀ := (pairSlice 1 (rLay6 (!lb)) ^ e.val).2
      let g₀ := (nkBas 0 lb).2
      ThreeCycleRel H₂ (r p₀) (r (u₀ p₀)) ∧
        ThreeCycleRel H₂ (r p₀) (r (g₀ p₀)) := by
    intro ax lb e he
    rcases tmplBase_eq_niklas ax lb with ⟨ν, hν, hpi⟩
    let q₀ : Fin 12 := ⟨2 * ν.val, by omega⟩
    let w := sRCod (ax + 1, !lb) e
    rcases niklas_pure_right ax lb e he with ⟨hc1, htr, hc2⟩
    have hbp := blockPair_singlePass q₀ w
    dsimp only at hbp
    rw [hpi, if_neg Bool.false_ne_true, hν] at hbp
    let r := cycleIdxPerm ^ ax.val
    let p₀ : ObliqueIdx := if lb then ((0, false), 3) else ((0, false), 1)
    let p₁ := r p₀
    let p₂ := r ((pairSlice 1 (rLay6 (!lb)) ^ e.val).2 p₀)
    let p₃ := r ((nkBas 0 lb).2 p₀)
    have hmemK : blockG0 (singlePassBlock q₀ w) ∈ K := Subgroup.subset_closure ⟨_, rfl⟩
    have heq : (blockG0 (singlePassBlock q₀ w)).1 = (1, threeCycle p₁ p₂ p₃) := by
      change blockPair (singlePassBlock q₀ w) = _; rw [hbp]; exact Prod.ext hc1 hc2
    have hmemH₂ : threeCycle p₁ p₂ p₃ ∈ H₂ :=
      ⟨tcSgn _ _ _ htr, by
        have : (⟨(1, threeCycle p₁ p₂ p₃), by simp, tcSgn _ _ _ htr⟩ : G0) =
            blockG0 (singlePassBlock q₀ w) := Subtype.ext heq.symm
        rwa [this]⟩
    have hall := threeCycleRel_of_mem H₂ htr hmemH₂
    exact ⟨hall.1, tcrSy H₂ hall.2.2⟩
  have hconn₂ : ∀ x : ObliqueIdx, ThreeCycleRel H₂ ((0, true), 0) x := by
    have hstar1 : ∀ ax : Fin 3, ThreeCycleRel H₂ ((ax, false), 1) ((ax + 2, true), 3) ∧
        ThreeCycleRel H₂ ((ax, false), 1) ((ax + 2, true), 0) ∧
        ThreeCycleRel H₂ ((ax, false), 1) ((ax, true), 2) ∧
        ThreeCycleRel H₂ ((ax, false), 1) ((ax + 2, false), 2) := by
      intro ax
      have he1 := hRmem ax false 1 (by intro h; cases h)
      have he2 := hRmem ax false 2 (by intro h; cases h)
      have he3 := hRmem ax false 3 (by intro h; cases h)
      have h1 : (cycleIdxPerm ^ ax.val) ((0, false), 1) = ((ax, false), 1) := by
        rw [ciPwA]; simp
      have hg : (cycleIdxPerm ^ ax.val) (((nkBas 0 false).2) ((0, false), 1)) =
          ((ax + 2, true), 0) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 0) = _
        rw [ciPwA]; simp [h2a]
      have hu1 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 true) ^ 1).2) ((0, false), 1)) = ((ax + 2, true), 3) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 3) = _
        rw [ciPwA]; simp [h2a]
      have hu2 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 true) ^ 2).2) ((0, false), 1)) = ((ax, true), 2) := by
        change (cycleIdxPerm ^ ax.val) ((0, true), 2) = _; rw [ciPwA]; simp
      have hu3 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 true) ^ 3).2) ((0, false), 1)) = ((ax + 2, false), 2) := by
        change (cycleIdxPerm ^ ax.val) ((2, false), 2) = _
        rw [ciPwA]; simp [h2a]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := he1.1
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Fin.val_one] at h
        rwa [h1, hu1] at h
      · have h := he1.2; simp only [Bool.false_eq_true, ↓reduceIte] at h; rwa [h1, hg] at h
      · have h := he2.1
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Fin.val_two] at h
        rwa [h1, hu2] at h
      · have h := he3.1; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          show (3 : Fin 4).val = 3 from rfl] at h; rwa [h1, hu3] at h
    have hstar3 : ∀ ax : Fin 3, ThreeCycleRel H₂ ((ax, false), 3) ((ax + 2, true), 1) ∧
        ThreeCycleRel H₂ ((ax, false), 3) ((ax + 2, true), 2) ∧
        ThreeCycleRel H₂ ((ax, false), 3) ((ax, true), 0) ∧
        ThreeCycleRel H₂ ((ax, false), 3) ((ax + 2, false), 0) := by
      intro ax
      have he1 := hRmem ax true 1 (by intro h; cases h)
      have he2 := hRmem ax true 2 (by intro h; cases h)
      have he3 := hRmem ax true 3 (by intro h; cases h)
      have h1 : (cycleIdxPerm ^ ax.val) ((0, false), 3) = ((ax, false), 3) := by
        rw [ciPwA]; simp
      have hg : (cycleIdxPerm ^ ax.val) (((nkBas 0 true).2) ((0, false), 3)) =
          ((ax + 2, true), 2) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 2) = _
        rw [ciPwA]; simp [h2a]
      have hu1 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 false) ^ 1).2) ((0, false), 3)) = ((ax + 2, true), 1) := by
        change (cycleIdxPerm ^ ax.val) ((2, true), 1) = _
        rw [ciPwA]; simp [h2a]
      have hu2 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 false) ^ 2).2) ((0, false), 3)) = ((ax, true), 0) := by
        change (cycleIdxPerm ^ ax.val) ((0, true), 0) = _; rw [ciPwA]; simp
      have hu3 : (cycleIdxPerm ^ ax.val)
          (((pairSlice 1 (rLay6 false) ^ 3).2) ((0, false), 3)) = ((ax + 2, false), 0) := by
        change (cycleIdxPerm ^ ax.val) ((2, false), 0) = _
        rw [ciPwA]; simp [h2a]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := he1.1; simp only [↓reduceIte, Bool.not_true, Fin.val_one] at h
        rwa [h1, hu1] at h
      · have h := he1.2; simp only [↓reduceIte] at h; rwa [h1, hg] at h
      · have h := he2.1; simp only [↓reduceIte, Bool.not_true, Fin.val_two] at h
        rwa [h1, hu2] at h
      · have h := he3.1
        simp only [↓reduceIte, Bool.not_true, show (3 : Fin 4).val = 3 from rfl] at h
        rwa [h1, hu3] at h
    have hT30 : ∀ a : Fin 3, ThreeCycleRel H₂ ((a, true), 3) ((a, true), 0) := fun a => by
      have h1 := (hstar1 (a + 1)).1; have h2 := (hstar1 (a + 1)).2.1
      rw [h12a a] at h1 h2
      exact tcrTr H₂ (tcrSy H₂ h1) h2
    have hT12 : ∀ a : Fin 3, ThreeCycleRel H₂ ((a, true), 1) ((a, true), 2) := fun a => by
      have h1 := (hstar3 (a + 1)).1; have h2 := (hstar3 (a + 1)).2.1
      rw [h12a a] at h1 h2
      exact tcrTr H₂ (tcrSy H₂ h1) h2
    have hT01 : ∀ a : Fin 3, ThreeCycleRel H₂ ((a, true), 0) ((a + 2, true), 1) := fun a =>
      tcrTr H₂ (tcrSy H₂ (hstar3 a).2.2.1) (hstar3 a).1
    have hT23 : ∀ a : Fin 3, ThreeCycleRel H₂ ((a, true), 2) ((a + 2, true), 3) := fun a =>
      tcrTr H₂ (tcrSy H₂ (hstar1 a).2.2.1) (hstar1 a).1
    have d1 : ThreeCycleRel H₂ ((0, true), 0) ((2, true), 1) := hT01 0
    have d2 : ThreeCycleRel H₂ ((0, true), 0) ((2, true), 2) := tcrTr H₂ d1 (hT12 2)
    have d3 : ThreeCycleRel H₂ ((0, true), 0) ((1, true), 3) := tcrTr H₂ d2 (hT23 2)
    have d4 : ThreeCycleRel H₂ ((0, true), 0) ((1, true), 0) := tcrTr H₂ d3 (hT30 1)
    have d5 : ThreeCycleRel H₂ ((0, true), 0) ((0, true), 1) := tcrTr H₂ d4 (hT01 1)
    have d6 : ThreeCycleRel H₂ ((0, true), 0) ((0, true), 2) := tcrTr H₂ d5 (hT12 0)
    have d7 : ThreeCycleRel H₂ ((0, true), 0) ((2, true), 3) := tcrTr H₂ d6 (hT23 0)
    have d8 : ThreeCycleRel H₂ ((0, true), 0) ((2, true), 0) := tcrTr H₂ d7 (hT30 2)
    have d9 : ThreeCycleRel H₂ ((0, true), 0) ((1, true), 1) := tcrTr H₂ d8 (hT01 2)
    have d10 : ThreeCycleRel H₂ ((0, true), 0) ((1, true), 2) := tcrTr H₂ d9 (hT12 1)
    have d11 : ThreeCycleRel H₂ ((0, true), 0) ((0, true), 3) := tcrTr H₂ d10 (hT23 1)
    have htrue : ∀ (a : Fin 3) (q : Fin 4), ThreeCycleRel H₂ ((0, true), 0) ((a, true), q) := by
      intro a q
      fin_cases a <;> fin_cases q
      · exact tcrRf H₂ _
      · exact d5
      · exact d6
      · exact d11
      · exact d4
      · exact d9
      · exact d10
      · exact d3
      · exact d8
      · exact d1
      · exact d2
      · exact d7
    rintro ⟨⟨a, fb⟩, q⟩
    cases fb
    · fin_cases q
      · have h := (hstar3 (a + 1)).2.2.2; rw [h12a a] at h
        exact tcrTr H₂ (tcrTr H₂ (htrue (a + 1) 0)
          (tcrSy H₂ (hstar3 (a + 1)).2.2.1)) h
      · exact tcrTr H₂ (htrue a 2) (tcrSy H₂ (hstar1 a).2.2.1)
      · have h := (hstar1 (a + 1)).2.2.2; rw [h12a a] at h
        exact tcrTr H₂ (tcrTr H₂ (htrue (a + 1) 2)
          (tcrSy H₂ (hstar1 (a + 1)).2.2.1)) h
      · exact tcrTr H₂ (htrue a 0) (tcrSy H₂ (hstar3 a).2.2.1)
    · exact htrue a q
  rw [eq_top_iff]
  rintro ⟨⟨σ₁, σ₂⟩, hσ₁, hσ₂⟩ _
  have hm1 : σ₁ ∈ H₁ := alt_le_of_connected H₁
    (fun x y => tcrTr H₁ (tcrSy H₁ (hconn₁ x)) (hconn₁ y)) σ₁ hσ₁
  have hm2 : σ₂ ∈ H₂ := alt_le_of_connected H₂
    (fun x y => tcrTr H₂ (tcrSy H₂ (hconn₂ x)) (hconn₂ y)) σ₂ hσ₂
  rcases hm1 with ⟨_, hk1⟩
  rcases hm2 with ⟨_, hk2⟩
  convert K.mul_mem hk1 hk2 using 1
  exact Subtype.ext (Prod.ext (mul_one σ₁).symm (one_mul σ₂).symm)

private def mBlG0 (D : ℕ) (u : Fin D → Fin 12 → RowCode) : G0 :=
  ((finRange D).map fun d => blockG0 (u d)).prod

private lemma exists_diameter_multiBlockG0 :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ g : G0, ∃ u : Fin D₀ → Fin 12 → RowCode, mBlG0 D₀ u = g := by
  let P : ℕ → G0 → Prop := fun d g => ∃ u : Fin d → Fin 12 → RowCode, mBlG0 d u = g
  have hexR : ∃ reach : ℕ → Finset G0, ∀ d g, g ∈ reach d ↔ P d g := by
    let decP : ∀ d, DecidablePred (P d) := fun d => Classical.decPred (P d)
    refine ⟨fun d => @Finset.filter G0 (P d) (decP d) univ, fun d g => ?_⟩
    rw [@mem_filter G0 (P d) (decP d)]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ g, h⟩⟩
  rcases hexR with ⟨reach, hmem⟩
  have h1 : ∀ d, (1 : G0) ∈ reach d := fun d =>
    (hmem d 1).mpr ⟨fun _ _ => zRCod, by
      exact List.prod_eq_one fun _ hx => by
        rcases mem_map.mp hx with ⟨_, _, rfl⟩; exact blockG0_zero⟩
  have hsnoc : ∀ k : ℕ,
      finRange (k + 1) = (finRange k).map Fin.castSucc ++ [Fin.last k] := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [finRange_succ, ih, map_append, map_map, map_cons, map_nil, ← cons_append]
      have hcs : Fin.succ ∘ (Fin.castSucc : Fin k → Fin (k + 1)) =
          Fin.castSucc ∘ (Fin.succ : Fin k → Fin (k + 1)) := funext fun _ => rfl
      have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
      rw [hcs, ← map_map, h0, ← map_cons, ← finRange_succ, Fin.succ_last, ← ih]
  have hmul : ∀ d (g : G0) (u : Fin 12 → RowCode),
      g ∈ reach d → g * blockG0 u ∈ reach (d + 1) := by
    intro d g u hg
    rcases (hmem d g).mp hg with ⟨v, rfl⟩
    refine (hmem (d + 1) _).mpr ⟨Fin.snoc v u, ?_⟩
    simp [mBlG0, hsnoc d, map_append, map_map, prod_append, Function.comp_def]
  have hmono : ∀ d, reach d ⊆ reach (d + 1) := fun d g hg => by
    have := hmul d g (fun _ => zRCod) hg
    rwa [blockG0_zero, mul_one] at this
  have hclosed_eq : ∀ d, reach d = reach (d + 1) → reach d = univ := by
    intro d heq
    have hstep : ∀ g ∈ reach d, ∀ b ∈ blockRange, g * b ∈ reach d := by
      rintro g hg _ ⟨u, rfl⟩
      rw [heq]; exact hmul d g u hg
    let sub : Subgroup G0 :=
      { carrier := fun x => ∀ g ∈ reach d, g * x ∈ reach d
        mul_mem' := fun hx hy g hg => by rw [← mul_assoc]; exact hy _ (hx g hg)
        one_mem' := fun g hg => by rwa [mul_one]
        inv_mem' := by
          intro x hx g hg
          have hfin : Function.Bijective (fun y : {z : G0 // z ∈ reach d} =>
              (⟨y.1 * x, hx y.1 y.2⟩ : {z : G0 // z ∈ reach d})) :=
            Finite.injective_iff_bijective.mp fun y₁ y₂ h =>
              Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
          rcases hfin.2 ⟨g, hg⟩ with ⟨⟨y, hy⟩, hyx⟩
          have hy_eq : y = g * x⁻¹ := eq_mul_inv_of_mul_eq (congrArg Subtype.val hyx)
          exact hy_eq ▸ hy }
    have hle : Subgroup.closure blockRange ≤ sub :=
      (Subgroup.closure_le sub).mpr fun b hb g hg => hstep g hg b hb
    rw [closure_blockRange_eq_top] at hle
    refine Finset.eq_univ_of_forall fun x => ?_
    have h := hle (Subgroup.mem_top x) (1 : G0) (h1 d)
    rwa [one_mul] at h
  have hgrow : ∀ d, reach d = univ ∨ d + 1 ≤ (reach d).card := by
    intro d
    induction d with
    | zero => right; exact Finset.card_pos.mpr ⟨1, h1 0⟩
    | succ d ih =>
      rcases ih with huniv | hcard
      · left; exact Finset.eq_univ_of_forall fun x => hmono d (huniv ▸ mem_univ x)
      · by_cases heq : reach d = reach (d + 1)
        · left; rw [← heq]; exact hclosed_eq d heq
        · right
          have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hmono d, heq⟩)
          omega
  let D₀ := card G0
  have huniv : reach D₀ = univ := by
    rcases hgrow D₀ with h | h
    · exact h
    · have := card_le_univ (reach D₀); omega
  exact ⟨D₀, card_pos, fun g => (hmem D₀ g).mp (huniv ▸ mem_univ g)⟩

/-! ## Section 4. Functorial Layer Embeddings, `O(n)` Core/Depth-1 Solver, and Lower Bounds -/

private structure RevEmbed (k n : ℕ) where
  toFun : Fin k → Fin n
  inj : Function.Injective toFun
  map_rev : ∀ x : Fin k, toFun x.rev = (toFun x).rev
  map_zero : ∀ h : 0 < k, toFun ⟨0, h⟩ = ⟨0, lt_of_le_of_lt (Nat.zero_le _) (toFun ⟨0, h⟩).isLt⟩

private def RevEmbed.comp {j k n : ℕ} (φ : RevEmbed k n) (ψ : RevEmbed j k) : RevEmbed j n where
  toFun := φ.toFun ∘ ψ.toFun
  inj := φ.inj.comp ψ.inj
  map_rev x := by simp [ψ.map_rev, φ.map_rev]
  map_zero h := by
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (ψ.toFun ⟨0, h⟩).isLt
    simp [ψ.map_zero h, φ.map_zero hk]

private def liftSticker {k n : ℕ} (φ : RevEmbed k n) (s : StickerPosition k) :
    StickerPosition n :=
  (φ.toFun ∘ s.1, s.2)

private lemma liftSticker_injective {k n : ℕ} (φ : RevEmbed k n) :
    Function.Injective (liftSticker φ) := by
  intro s₁ s₂ h
  rcases s₁ with ⟨p₁, f₁⟩; rcases s₂ with ⟨p₂, f₂⟩
  exact Prod.ext (funext fun i => φ.inj (congrFun (Prod.mk.inj h).1 i)) (Prod.mk.inj h).2

private lemma liftSticker_isExterior {k n : ℕ} (φ : RevEmbed k n) (s : StickerPosition k) :
    IsExterior (liftSticker φ s) ↔ IsExterior s := by
  rcases s with ⟨p, fax, fb⟩
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (p fax).isLt
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (φ.toFun (p fax)).isLt
  have h0 : φ.toFun ⟨0, hk⟩ = ⟨0, hn⟩ := φ.map_zero hk
  have hlast : φ.toFun ⟨k - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have hr : (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := by ext; simp [Fin.val_rev]
    rw [← hr, φ.map_rev, h0]
    ext; simp [Fin.val_rev]
  cases fb
  · simp only [IsExterior, liftSticker, Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      have he : φ.toFun (p fax) = φ.toFun ⟨0, hk⟩ := by ext; simp [h, h0]
      exact congrArg Fin.val (φ.inj he)
    · intro h
      have he : p fax = ⟨0, hk⟩ := by ext; exact h
      simp [he, h0]
  · simp only [IsExterior, liftSticker, Function.comp_apply, ↓reduceIte]
    constructor
    · intro h
      have he : φ.toFun (p fax) = φ.toFun ⟨k - 1, by omega⟩ := by ext; simp [hlast]; omega
      have heq : (p fax).val = k - 1 := congrArg Fin.val (φ.inj he)
      omega
    · intro h
      have he : p fax = ⟨k - 1, by omega⟩ := by ext; simp; omega
      simp [he, hlast]; omega

private def liftMove {k n : ℕ} (φ : RevEmbed k n) (m : Move k) : Move n :=
  ⟨m.axis, φ.toFun m.layer, m.turns⟩

private lemma liftMove_isQuarterTurn {k n : ℕ} (φ : RevEmbed k n) {m : Move k}
    (hm : m.IsQuarterTurn) : (liftMove φ m).IsQuarterTurn := hm

private noncomputable def projMove {k n : ℕ} (φ : RevEmbed k n) (m : Move n) : List (Move k) :=
  by
    classical
    exact if h : ∃ x : Fin k, φ.toFun x = m.layer then
      [⟨m.axis, Classical.choose h, m.turns⟩]
    else []

private lemma quarterTurn_liftSticker {k n : ℕ} (φ : RevEmbed k n)
    (axis : Fin 3) (layer : Fin n) (s : StickerPosition k) :
    quarterTurn axis layer (liftSticker φ s) = if h : ∃ x : Fin k, φ.toFun x = layer then
        liftSticker φ (quarterTurn axis (Classical.choose h) s)
      else liftSticker φ s := by
  classical
  rcases s with ⟨p, fax, fb⟩
  split_ifs with h
  · have hx : φ.toFun (Classical.choose h) = layer := Classical.choose_spec h
    have hcond : (φ.toFun (p axis) = layer) ↔ (p axis = Classical.choose h) :=
      ⟨fun e => φ.inj (e.trans hx.symm), fun e => e ▸ hx⟩
    unfold quarterTurn liftSticker
    dsimp only [Function.comp_apply]
    by_cases hp : p axis = Classical.choose h
    · rw [if_pos (hcond.mpr hp), if_pos hp]
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hu : i = axis + 1
      · simp [hu, φ.map_rev]
      · by_cases hv : i = axis + 2 <;> simp [hu, hv]
    · rw [if_neg (fun e => hp (hcond.mp e)), if_neg hp]
  · have hne : φ.toFun (p axis) ≠ layer := fun e => h ⟨p axis, e⟩
    simp [quarterTurn, liftSticker, hne]

private lemma qtPerm_pow_liftSticker {k n : ℕ} (φ : RevEmbed k n)
    (axis : Fin 3) (layer : Fin n) (t : ℕ) (s : StickerPosition k) :
    (qtPerm axis layer ^ t) (liftSticker φ s) = if h : ∃ x : Fin k, φ.toFun x = layer then
        liftSticker φ ((qtPerm axis (Classical.choose h) ^ t) s)
      else liftSticker φ s := by
  classical
  induction t generalizing s with
  | zero => split_ifs <;> rfl
  | succ t ih =>
    rw [pow_succ', mul_apply, ih]
    split_ifs with h
    · change quarterTurn axis layer _ = _
      rw [quarterTurn_liftSticker, dif_pos h, pow_succ', mul_apply]
      rfl
    · change quarterTurn axis layer _ = _
      rw [quarterTurn_liftSticker, dif_neg h]

private lemma wordPerm_projMove {k n : ℕ} (φ : RevEmbed k n) (ms : List (Move n))
    (s : StickerPosition k) :
    wordPerm ms (liftSticker φ s) =
      liftSticker φ (wordPerm (ms.flatMap (projMove φ)) s) := by
  classical
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [wpCns, mul_apply, ih, flatMap_cons, wordPerm_append,
      movePerm, qtPerm_pow_liftSticker]
    unfold projMove
    split_ifs with h
    · simp [wordPerm, movePerm]
    · simp [wordPerm]

private lemma projMove_liftMove_self {k n : ℕ} (φ : RevEmbed k n) (m : Move k) :
    projMove φ (liftMove φ m) = [m] := by
  classical
  have hex : ∃ x : Fin k, φ.toFun x = (liftMove φ m).layer := ⟨m.layer, rfl⟩
  have hch : Classical.choose hex = m.layer := φ.inj (Classical.choose_spec hex)
  simp only [projMove, dif_pos hex, hch]
  cases m; rfl

private lemma wordPerm_liftMove {k n : ℕ} (φ : RevEmbed k n) (ms : List (Move k))
    (s : StickerPosition k) :
    wordPerm (ms.map (liftMove φ)) (liftSticker φ s) = liftSticker φ (wordPerm ms s) := by
  rw [wordPerm_projMove]
  have : (ms.map (liftMove φ)).flatMap (projMove φ) = ms := by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [projMove_liftMove_self, ih]
  rw [this]

/-! ### Exact Core (`k = 2, 3`), Depth-1 (`k = 4, 5`), and Depth-2 (`k = 6`) Embeddings -/

private def sliceDepth {n : ℕ} (x : Fin n) : ℕ :=
  min x.val x.rev.val

private lemma sliceDepth_rev {n : ℕ} (x : Fin n) : sliceDepth x.rev = sliceDepth x := by
  simp [sliceDepth, min_comm]

private lemma sliceDepth_eq_zero_iff {n : ℕ} (x : Fin n) :
    sliceDepth x = 0 ↔ x.val = 0 ∨ x.val + 1 = n := by
  have := x.isLt
  simp only [sliceDepth, Fin.val_rev, Nat.min_eq_zero_iff]
  omega

private lemma sliceDepth_le_half {n : ℕ} (x : Fin n) : sliceDepth x ≤ n / 2 := by
  have := x.isLt
  simp only [sliceDepth, Fin.val_rev]
  omega

private lemma sliceDepth_eq_iff {n : ℕ} (x : Fin n) {d : ℕ} (hd : d < n / 2) :
    sliceDepth x = d ↔ x.val = d ∨ x.val + 1 + d = n := by
  have hlt : x.val < n := x.isLt
  change min x.val (n - (x.val + 1)) = d ↔ x.val = d ∨ x.val + 1 + d = n
  generalize x.val = a at hlt ⊢
  by_cases h : a ≤ n - (a + 1)
  · rw [min_eq_left h]; omega
  · rw [min_eq_right (by omega)]; omega

private def interiorDepths (n : ℕ) : Finset ℕ :=
  Finset.Ico 1 (n / 2)

private lemma mem_interiorDepths {n d : ℕ} :
    d ∈ interiorDepths n ↔ 1 ≤ d ∧ d < n / 2 := mem_Ico

private lemma card_interiorDepths (n : ℕ) : (interiorDepths n).card = n / 2 - 1 := by
  simp [interiorDepths]

private def coreEmbedEven {n : ℕ} (hn : 2 ≤ n) : RevEmbed 2 n where
  toFun
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨n - 1, by omega⟩
  inj := by intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
  map_rev := by
    intro a; fin_cases a <;> apply Fin.ext <;> simp only [Fin.val_rev]
    · rfl
    · change 0 = n - (n - 1 + 1); omega
  map_zero _ := rfl

private def coreEmbedOdd {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) : RevEmbed 3 n where
  toFun
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨n / 2, by omega⟩
    | 2 => ⟨n - 1, by omega⟩
  inj := by intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
  map_rev := by
    intro a; fin_cases a <;> apply Fin.ext <;> simp only [Fin.val_rev]
    · rfl
    · change n / 2 = n - (n / 2 + 1); omega
    · change 0 = n - (n - 1 + 1); omega
  map_zero _ := rfl

private def depth1EmbedEven {n : ℕ} (i : ℕ) (hi : i ∈ interiorDepths n) : RevEmbed 4 n where
  toFun
    | 0 => ⟨0, by rw [mem_interiorDepths] at hi; omega⟩
    | 1 => ⟨i, by rw [mem_interiorDepths] at hi; omega⟩
    | 2 => ⟨n - 1 - i, by rw [mem_interiorDepths] at hi; omega⟩
    | 3 => ⟨n - 1, by rw [mem_interiorDepths] at hi; omega⟩
  inj := by
    rw [mem_interiorDepths] at hi
    intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
  map_rev := by
    rw [mem_interiorDepths] at hi
    intro a; fin_cases a <;> ext <;> simp [Fin.val_rev] <;> omega
  map_zero _ := rfl

private def depth1EmbedOdd {n : ℕ} (hodd : n % 2 = 1) (i : ℕ) (hi : i ∈ interiorDepths n) :
    RevEmbed 5 n where
  toFun
    | 0 => ⟨0, by rw [mem_interiorDepths] at hi; omega⟩
    | 1 => ⟨i, by rw [mem_interiorDepths] at hi; omega⟩
    | 2 => ⟨n / 2, by rw [mem_interiorDepths] at hi; omega⟩
    | 3 => ⟨n - 1 - i, by rw [mem_interiorDepths] at hi; omega⟩
    | 4 => ⟨n - 1, by rw [mem_interiorDepths] at hi; omega⟩
  inj := by
    rw [mem_interiorDepths] at hi
    intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
  map_rev := by
    rw [mem_interiorDepths] at hi
    intro a; fin_cases a <;> ext <;> simp [Fin.val_rev] <;> omega
  map_zero _ := rfl

private def coreInDepth1Even : RevEmbed 2 4 := coreEmbedEven (by omega)

private def coreInDepth1Odd : RevEmbed 3 5 := coreEmbedOdd (by omega) rfl

private def pairEmbed {n : ℕ} (i j : ℕ) (hi : i ∈ interiorDepths n)
    (hj : j ∈ interiorDepths n) (hij : i ≠ j) : RevEmbed 6 n where
  toFun
    | 0 => ⟨0, by rw [mem_interiorDepths] at hi; omega⟩
    | 1 => ⟨i, by rw [mem_interiorDepths] at hi; omega⟩
    | 2 => ⟨j, by rw [mem_interiorDepths] at hj; omega⟩
    | 3 => ⟨n - 1 - j, by rw [mem_interiorDepths] at hj; omega⟩
    | 4 => ⟨n - 1 - i, by rw [mem_interiorDepths] at hi; omega⟩
    | 5 => ⟨n - 1, by rw [mem_interiorDepths] at hi; omega⟩
  inj := by
    rw [mem_interiorDepths] at hi hj
    intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
  map_rev := by
    rw [mem_interiorDepths] at hi hj
    intro a; fin_cases a <;> ext <;> simp [Fin.val_rev] <;> omega
  map_zero _ := rfl

private lemma wordPerm_liftMove_sibling {k₀ k₁ n : ℕ}
    (φ₁ φ₂ : RevEmbed k₁ n) (ι : RevEmbed k₀ k₁)
    (hcomm : ∀ z : Fin k₀, φ₁.toFun (ι.toFun z) = φ₂.toFun (ι.toFun z))
    (hinter : ∀ x₁ x₂ : Fin k₁, φ₁.toFun x₁ = φ₂.toFun x₂ → ∃ z : Fin k₀, ι.toFun z = x₁ ∧ x₂ = x₁)
    (ms : List (Move k₁))
    (hker : wordPerm ((ms.flatMap (projMove ι)).map (liftMove ι)) = 1)
    (s : StickerPosition k₁) :
    wordPerm (ms.map (liftMove φ₁)) (liftSticker φ₂ s) = liftSticker φ₂ s := by
  classical
  rw [wordPerm_projMove]
  have hflat : (ms.map (liftMove φ₁)).flatMap (projMove φ₂) =
      (ms.flatMap (projMove ι)).map (liftMove ι) := by
    have hone : ∀ m : Move k₁,
        projMove φ₂ (liftMove φ₁ m) = (projMove ι m).map (liftMove ι) := by
      intro m
      unfold projMove
      by_cases h2 : ∃ x₂ : Fin k₁, φ₂.toFun x₂ = φ₁.toFun m.layer
      · rcases h2 with ⟨x₂, hx₂⟩
        rcases hinter m.layer x₂ hx₂.symm with ⟨z, hz₁, rfl⟩
        have hex2 : ∃ y : Fin k₁, φ₂.toFun y = (liftMove φ₁ m).layer := ⟨m.layer, hx₂⟩
        have hex1 : ∃ w : Fin k₀, ι.toFun w = m.layer := ⟨z, hz₁⟩
        have hc1 : Classical.choose hex1 = z := ι.inj ((Classical.choose_spec hex1).trans hz₁.symm)
        have hc2 : Classical.choose hex2 = ι.toFun z := by
          apply φ₂.inj
          rw [Classical.choose_spec hex2]
          change φ₁.toFun m.layer = φ₂.toFun (ι.toFun z)
          rw [← hz₁, hcomm z]
        rw [dif_pos hex2, dif_pos hex1, hc1, hc2]; rfl
      · have h1 : ¬ ∃ w : Fin k₀, ι.toFun w = m.layer := fun ⟨z, hz⟩ =>
          h2 ⟨ι.toFun z, by rw [← hcomm z, hz]⟩
        have h2' : ¬ ∃ y, φ₂.toFun y = (liftMove φ₁ m).layer := h2
        rw [dif_neg h2', dif_neg h1]; rfl
    clear hker
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [map_cons, flatMap_cons, map_append, hone m]
      exact congrArg (List.map (liftMove ι) (projMove ι m) ++ ·) ih
  rw [hflat, hker, one_apply]

private lemma exists_kernel_qt_bound (k₀ k₁ : ℕ) (ι : RevEmbed k₀ k₁) :
    ∃ C : ℕ, ∀ ms : List (Move k₁), wordPerm ((ms.flatMap (projMove ι)).map (liftMove ι)) = 1 →
      ∃ sol : List (Move k₁), (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ C ∧
        wordPerm sol = (wordPerm ms)⁻¹ ∧
        wordPerm ((sol.flatMap (projMove ι)).map (liftMove ι)) = 1 := by
  classical
  let P : Perm (StickerPosition k₁) → Prop := fun σ =>
    ∃ ms : List (Move k₁), wordPerm ms = σ ∧
      wordPerm ((ms.flatMap (projMove ι)).map (liftMove ι)) = 1
  have hinv_proj : ∀ ms : List (Move k₁),
      wordPerm (((invWord ms).flatMap (projMove ι)).map (liftMove ι)) =
        (wordPerm ((ms.flatMap (projMove ι)).map (liftMove ι)))⁻¹ := by
    have hone : ∀ m : Move k₁, (projMove ι (invMove m)).map (liftMove ι) =
          invWord ((projMove ι m).map (liftMove ι)) := by
      intro m
      unfold projMove
      by_cases h : ∃ x : Fin k₀, ι.toFun x = m.layer
      · have h' : ∃ x : Fin k₀, ι.toFun x = (invMove m).layer := h
        rw [dif_pos h', dif_pos h]; rfl
      · have h' : ¬ ∃ x : Fin k₀, ι.toFun x = (invMove m).layer := h
        rw [dif_neg h', dif_neg h]; rfl
    intro ms
    induction ms with
    | nil => simp [invWord, wordPerm]
    | cons m ms ih =>
      have hrev : invWord (m :: ms) = invWord ms ++ [invMove m] := by
        simp [invWord]
      rw [hrev, flatMap_append, map_append, wordPerm_append, ih,
        flatMap_cons, flatMap_nil, List.append_nil, hone, wordPerm_invWord,
        flatMap_cons, map_append, wordPerm_append, mul_inv_rev]
  have hqt_proj : ∀ ms : List (Move k₁),
      wordPerm (((wordToQT ms).flatMap (projMove ι)).map (liftMove ι)) =
        wordPerm ((ms.flatMap (projMove ι)).map (liftMove ι)) := by
    have hone : ∀ m : Move k₁, wordPerm (((moveToQT m).flatMap (projMove ι)).map (liftMove ι)) =
          wordPerm ((projMove ι m).map (liftMove ι)) := by
      intro m
      unfold moveToQT
      split_ifs with ht
      · have hpm : ∀ t : Fin 3, projMove ι ⟨m.axis, m.layer, t⟩ =
            (projMove ι m).map fun q => ⟨q.axis, q.layer, t⟩ := by
          intro t; unfold projMove
          by_cases h : ∃ x : Fin k₀, ι.toFun x = m.layer
          · have h' : ∃ x : Fin k₀, ι.toFun x = (⟨m.axis, m.layer, t⟩ : Move k₁).layer := h
            rw [dif_pos h', dif_pos h]; rfl
          · have h' : ¬ ∃ x : Fin k₀, ι.toFun x = (⟨m.axis, m.layer, t⟩ : Move k₁).layer := h
            rw [dif_neg h', dif_neg h]; rfl
        simp only [flatMap_cons, flatMap_nil, List.append_nil, hpm 0, map_append, wordPerm_append]
        unfold projMove
        by_cases h : ∃ x : Fin k₀, ι.toFun x = m.layer
        · rw [dif_pos h]; simp [liftMove, wordPerm, movePerm, ht, sq]
        · rw [dif_neg h]; simp [wordPerm]
      · simp
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have hcons : wordToQT (m :: ms) = moveToQT m ++ wordToQT ms := rfl
      rw [hcons, flatMap_append, map_append, wordPerm_append, hone, ih,
        flatMap_cons, map_append, wordPerm_append]
  have hch : ∀ σ : Perm (StickerPosition k₁),
      ∃ sol : List (Move k₁), (∀ m ∈ sol, m.IsQuarterTurn) ∧ (P σ → wordPerm sol = σ⁻¹ ∧
          wordPerm ((sol.flatMap (projMove ι)).map (liftMove ι)) = 1) := by
    intro σ
    by_cases hσ : P σ
    · rcases hσ with ⟨ms, rfl, hker⟩
      refine ⟨wordToQT (invWord ms), wordToQT_isQuarterTurn _, fun _ => ⟨?_, ?_⟩⟩
      · rw [wordPerm_wordToQT, wordPerm_invWord]
      · rw [hqt_proj, hinv_proj, hker, inv_one]
    · exact ⟨[], fun _ h => False.elim (not_mem_nil h), fun h => False.elim (hσ h)⟩
  choose fn hqt hspec using hch
  let S : Finset (Perm (StickerPosition k₁)) := univ.filter P
  refine ⟨S.sup fun σ => (fn σ).length, fun ms hker => ?_⟩
  have hp : P (wordPerm ms) := ⟨ms, rfl, hker⟩
  have hmem : wordPerm ms ∈ S := mem_filter.mpr ⟨mem_univ _, hp⟩
  rcases hspec (wordPerm ms) hp with ⟨h1, h2⟩
  exact ⟨fn (wordPerm ms), hqt _, Finset.le_sup (f := fun σ => (fn σ).length) hmem, h1, h2⟩

private lemma exists_core_lift_qt_bound (k₀ k₁ : ℕ) (ι : RevEmbed k₀ k₁) :
    ∃ C : ℕ, ∀ ms₀ : List (Move k₀), ∃ sol₀ : List (Move k₀),
      (∀ m ∈ sol₀, m.IsQuarterTurn) ∧ sol₀.length ≤ C ∧
      wordPerm (sol₀.map (liftMove ι)) = (wordPerm (ms₀.map (liftMove ι)))⁻¹ := by
  classical
  let P : Perm (StickerPosition k₁) → Prop := fun σ =>
    ∃ ms₀ : List (Move k₀), wordPerm (ms₀.map (liftMove ι)) = σ
  have hinv_map : ∀ ms₀ : List (Move k₀),
      (invWord ms₀).map (liftMove ι) = invWord (ms₀.map (liftMove ι)) := by
    intro ms₀
    simp only [invWord, List.map_reverse, map_map]
    rfl
  have hqt_map : ∀ ms₀ : List (Move k₀),
      (wordToQT ms₀).map (liftMove ι) = wordToQT (ms₀.map (liftMove ι)) := by
    intro ms₀
    induction ms₀ with
    | nil => rfl
    | cons m ms₀ ih =>
      simp only [wordToQT, flatMap_cons, map_append, map_cons]
      rw [show List.map (liftMove ι) (List.flatMap moveToQT ms₀) =
        List.flatMap moveToQT (List.map (liftMove ι) ms₀) from ih]
      refine congrArg (· ++ _) ?_
      rcases m with ⟨ax, lay, tr⟩; fin_cases tr <;> rfl
  have hch : ∀ σ : Perm (StickerPosition k₁),
      ∃ sol₀ : List (Move k₀), (∀ m ∈ sol₀, m.IsQuarterTurn) ∧
        (P σ → wordPerm (sol₀.map (liftMove ι)) = σ⁻¹) := by
    intro σ
    by_cases hσ : P σ
    · rcases hσ with ⟨ms₀, rfl⟩
      refine ⟨wordToQT (invWord ms₀), wordToQT_isQuarterTurn _, fun _ => ?_⟩
      rw [hqt_map, wordPerm_wordToQT, hinv_map, wordPerm_invWord]
    · exact ⟨[], fun _ h => False.elim (not_mem_nil h), fun h => False.elim (hσ h)⟩
  choose fn hqt hspec using hch
  let S : Finset (Perm (StickerPosition k₁)) := univ.filter P
  refine ⟨S.sup fun σ => (fn σ).length, fun ms₀ => ?_⟩
  have hp : P (wordPerm (ms₀.map (liftMove ι))) := ⟨ms₀, rfl⟩
  have hmem : wordPerm (ms₀.map (liftMove ι)) ∈ S := mem_filter.mpr ⟨mem_univ _, hp⟩
  exact ⟨fn _, hqt _, Finset.le_sup (f := fun σ => (fn σ).length) hmem, hspec _ hp⟩

private lemma exists_core_depth1_qt_solver :
    ∃ C_lin : ℕ, ∀ n : ℕ, 6 ≤ n → ∀ ms : List (Move n),
      ∃ sol : List (Move n), (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ C_lin * n ∧
        (∀ s : StickerPosition n, (∀ a : Fin 3, sliceDepth (s.1 a) ∉ interiorDepths n) →
          wordPerm (ms ++ sol) s = s) ∧
        (∀ i ∈ interiorDepths n, ∀ s : StickerPosition n,
          (∀ a : Fin 3, sliceDepth (s.1 a) ∈ interiorDepths n → sliceDepth (s.1 a) = i) →
          wordPerm (ms ++ sol) s = s) := by
  classical
  rcases exists_core_lift_qt_bound 2 4 coreInDepth1Even with ⟨CcE, hCcE⟩
  rcases exists_kernel_qt_bound 2 4 coreInDepth1Even with ⟨CkE, hCkE⟩
  rcases exists_core_lift_qt_bound 3 5 coreInDepth1Odd with ⟨CcO, hCcO⟩
  rcases exists_kernel_qt_bound 3 5 coreInDepth1Odd with ⟨CkO, hCkO⟩
  have hsolve : ∀ {k₀ k₁ Cc Ck : ℕ} {n : ℕ} (hn : 6 ≤ n) (ms : List (Move n))
      (ι : RevEmbed k₀ k₁) (φ₀ : RevEmbed k₀ n)
      (φ₁ : ∀ i, i ∈ interiorDepths n → RevEmbed k₁ n)
      (hCc : ∀ ms₀ : List (Move k₀), ∃ sol₀ : List (Move k₀),
        (∀ m ∈ sol₀, m.IsQuarterTurn) ∧ sol₀.length ≤ Cc ∧
        wordPerm (sol₀.map (liftMove ι)) = (wordPerm (ms₀.map (liftMove ι)))⁻¹)
      (hCk : ∀ ms₁ : List (Move k₁), wordPerm ((ms₁.flatMap (projMove ι)).map (liftMove ι)) = 1 →
        ∃ sol₁ : List (Move k₁), (∀ m ∈ sol₁, m.IsQuarterTurn) ∧ sol₁.length ≤ Ck ∧
          wordPerm sol₁ = (wordPerm ms₁)⁻¹ ∧
          wordPerm ((sol₁.flatMap (projMove ι)).map (liftMove ι)) = 1)
      (hcomp : ∀ i (hi : i ∈ interiorDepths n) (z : Fin k₀),
        (φ₁ i hi).toFun (ι.toFun z) = φ₀.toFun z)
      (hover : ∀ i (hi : i ∈ interiorDepths n) j (hj : j ∈ interiorDepths n), j ≠ i →
        ∀ x₁ x₂ : Fin k₁, (φ₁ i hi).toFun x₁ = (φ₁ j hj).toFun x₂ →
          ∃ z : Fin k₀, ι.toFun z = x₁ ∧ ι.toFun z = x₂)
      (hsurj₁ : ∀ i (hi : i ∈ interiorDepths n) (s : StickerPosition n),
        (∀ a : Fin 3, sliceDepth (s.1 a) ∈ interiorDepths n → sliceDepth (s.1 a) = i) →
        ∃ sk : StickerPosition k₁, liftSticker (φ₁ i hi) sk = s),
      ∃ sol : List (Move n), (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ (Cc + Ck) * n ∧
        (∀ s : StickerPosition n,
          (∀ a : Fin 3, sliceDepth (s.1 a) ∉ interiorDepths n) → wordPerm (ms ++ sol) s = s) ∧
        (∀ i ∈ interiorDepths n, ∀ s : StickerPosition n,
          (∀ a : Fin 3, sliceDepth (s.1 a) ∈ interiorDepths n → sliceDepth (s.1 a) = i) →
          wordPerm (ms ++ sol) s = s) := by
    intro k₀ k₁ Cc Ck n hn ms ι φ₀ φ₁ hCc hCk hcomp hover hsurj₁
    have hproj_comp : ∀ i (hi : i ∈ interiorDepths n) (L : List (Move n)),
        (L.flatMap (projMove (φ₁ i hi))).flatMap (projMove ι) = L.flatMap (projMove φ₀) := by
      intro i hi L
      have hone : ∀ m : Move n,
          (projMove (φ₁ i hi) m).flatMap (projMove ι) = projMove φ₀ m := fun m => by
        unfold projMove
        by_cases h0 : ∃ z : Fin k₀, φ₀.toFun z = m.layer
        · rcases h0 with ⟨z, hz⟩
          have h1 : ∃ x : Fin k₁, (φ₁ i hi).toFun x = m.layer :=
            ⟨ι.toFun z, (hcomp i hi z).trans hz⟩
          have hc1 : Classical.choose h1 = ι.toFun z :=
            (φ₁ i hi).inj ((Classical.choose_spec h1).trans (hz.symm.trans (hcomp i hi z).symm))
          have hi1 : ∃ w : Fin k₀, ι.toFun w = ι.toFun z := ⟨z, rfl⟩
          have h0' : ∃ w : Fin k₀, φ₀.toFun w = m.layer := ⟨z, hz⟩
          simp only [dif_pos h1, dif_pos h0', flatMap_cons, flatMap_nil, List.append_nil,
            hc1, dif_pos hi1, ι.inj (Classical.choose_spec hi1),
            φ₀.inj ((Classical.choose_spec h0').trans hz.symm)]
        · by_cases h1 : ∃ x : Fin k₁, (φ₁ i hi).toFun x = m.layer
          · have hni : ¬ ∃ w : Fin k₀, ι.toFun w = Classical.choose h1 := fun ⟨w, hw⟩ =>
              h0 ⟨w, (hcomp i hi w).symm.trans (hw ▸ Classical.choose_spec h1)⟩
            simp only [dif_pos h1, dif_neg h0, flatMap_cons, flatMap_nil,
              List.append_nil, dif_neg hni]
          · simp only [dif_neg h1, dif_neg h0, flatMap_nil]
      induction L with
      | nil => rfl
      | cons m L ih => rw [flatMap_cons, flatMap_append, hone, ih, flatMap_cons]
    have hfl_self : ∀ {k : ℕ} (ψ : RevEmbed k n) (l : List (Move k)),
        (l.map (liftMove ψ)).flatMap (projMove ψ) = l := by
      intro k ψ l; induction l with
      | nil => rfl
      | cons m l ih => rw [map_cons, flatMap_cons, projMove_liftMove_self, ih]; rfl
    rcases hCc (ms.flatMap (projMove φ₀)) with ⟨sol₀, hqt₀, hlen₀, hinv₀⟩
    let ms₁ := ms ++ sol₀.map (liftMove φ₀)
    have hms₁_core : wordPerm ((ms₁.flatMap (projMove φ₀)).map (liftMove ι)) = 1 := by
      rw [show ms₁.flatMap (projMove φ₀) = ms.flatMap (projMove φ₀) ++ sol₀ by
        rw [flatMap_append, hfl_self], map_append, wordPerm_append, hinv₀, mul_inv_cancel]
    let ilist := (interiorDepths n).toList
    have hstep : ∀ (sub : List ℕ), sub.Nodup → (∀ i ∈ sub, i ∈ interiorDepths n) →
        ∃ w : List (Move n), (∀ m ∈ w, m.IsQuarterTurn) ∧ w.length ≤ Ck * sub.length ∧
          wordPerm ((w.flatMap (projMove φ₀)).map (liftMove ι)) = 1 ∧
          (∀ i (hi : i ∈ sub) (hi' : i ∈ interiorDepths n) (sk : StickerPosition k₁),
            wordPerm (ms₁ ++ w) (liftSticker (φ₁ i hi') sk) = liftSticker (φ₁ i hi') sk) := by
      intro sub hnd hsub; induction sub with
      | nil => exact ⟨[], fun _ h => False.elim (not_mem_nil h), by simp, rfl,
          fun _ h => False.elim (not_mem_nil h)⟩
      | cons i rest ih =>
        rw [nodup_cons] at hnd
        have hi := hsub i mem_cons_self
        rcases ih hnd.2 (fun j hj => hsub j (mem_cons_of_mem _ hj)) with
          ⟨wr, hqtr, hlenr, hkerr, hfixr⟩
        let cur := ms₁ ++ wr
        rcases hCk (cur.flatMap (projMove (φ₁ i hi))) (by
          rw [hproj_comp]
          simp [cur, flatMap_append, map_append, wordPerm_append, hms₁_core, hkerr]) with
          ⟨si, hqti, hleni, hinvi, hkersi⟩
        let wi := si.map (liftMove (φ₁ i hi))
        have hwi_ker : wordPerm ((wi.flatMap (projMove φ₀)).map (liftMove ι)) = 1 := by
          rw [← hproj_comp i hi wi]; dsimp only [wi]; rw [hfl_self]; exact hkersi
        refine ⟨wr ++ wi, fun m hm => ?_, ?_,
          by simp [flatMap_append, map_append, wordPerm_append, hkerr, hwi_ker],
          fun j hj hj' sk => ?_⟩
        · rcases mem_append.mp hm with hm | hm
          · exact hqtr m hm
          · rcases mem_map.mp hm with ⟨m', hm', rfl⟩; exact hqti m' hm'
        · simp only [length_append, List.length_cons, wi, length_map]
          have : Ck * rest.length + Ck = Ck * (rest.length + 1) := by ring
          omega
        · rw [← List.append_assoc, wordPerm_append, mul_apply]
          rcases mem_cons.mp hj with rfl | hj
          · change wordPerm cur (wordPerm wi (liftSticker (φ₁ j hi) sk)) = _
            rw [wordPerm_liftMove, wordPerm_projMove, hinvi, perm_apply_inv]
          · rw [wordPerm_liftMove_sibling (φ₁ i hi) (φ₁ j hj') ι
              (fun z => (hcomp i hi z).trans (hcomp j hj' z).symm)
              (fun x₁ x₂ hx =>
                let ⟨z, hz1, hz2⟩ := hover i hi j hj' (fun e => hnd.1 (e ▸ hj)) x₁ x₂ hx
                ⟨z, hz1, hz2.symm.trans hz1⟩)
              si hkersi sk]
            exact hfixr j hj hj' sk
    rcases hstep ilist (Finset.nodup_toList _) (fun _ h => Finset.mem_toList.mp h) with
      ⟨wall, hqtw, hlenw, _, hfixw⟩
    let sol := sol₀.map (liftMove φ₀) ++ wall
    have hms_sol : ms ++ sol = ms₁ ++ wall := (List.append_assoc _ _ _).symm
    refine ⟨sol, fun m hm => ?_, ?_, fun s hs => ?_, fun i hi s hs => ?_⟩
    · rcases mem_append.mp hm with hm | hm
      · rcases mem_map.mp hm with ⟨m', hm', rfl⟩; exact hqt₀ m' hm'
      · exact hqtw m hm
    · have hil : ilist.length ≤ n := by
        simp only [ilist, Finset.length_toList, card_interiorDepths]; omega
      simp only [sol, length_append, length_map, Nat.add_mul]
      exact Nat.add_le_add (le_trans hlen₀ (Nat.le_mul_of_pos_right Cc (by omega)))
        (le_trans hlenw (mul_le_mul_left Ck hil))
    · have h1 : (1 : ℕ) ∈ interiorDepths n := mem_interiorDepths.mpr ⟨le_rfl, by omega⟩
      rcases hsurj₁ 1 h1 s (fun a ha => False.elim (hs a ha)) with ⟨sk, rfl⟩
      rw [hms_sol]; exact hfixw 1 (Finset.mem_toList.mpr h1) h1 sk
    · rcases hsurj₁ i hi s hs with ⟨sk, rfl⟩
      rw [hms_sol]; exact hfixw i (Finset.mem_toList.mpr hi) hi sk
  refine ⟨CcE + CkE + CcO + CkO + 1, fun n hn ms => ?_⟩
  by_cases heven : n % 2 = 0
  · rcases hsolve hn ms coreInDepth1Even (coreEmbedEven (n := n) (by omega))
      (fun i hi => depth1EmbedEven i hi) hCcE hCkE
      (fun _ _ z => by fin_cases z <;> rfl)
      (fun i hi j hj hji x₁ x₂ hx => by
        have := mem_interiorDepths.mp hi; have := mem_interiorDepths.mp hj
        fin_cases x₁ <;> fin_cases x₂ <;> simp [depth1EmbedEven] at hx <;>
          first | omega | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩)
      (fun i hi ⟨pos, f⟩ hpos => by
        have hc : ∀ a : Fin 3, ∃ x : Fin 4, (depth1EmbedEven i hi).toFun x = pos a := fun a => by
          have hle := sliceDepth_le_half (pos a)
          by_cases h0 : sliceDepth (pos a) = 0
          · rcases (sliceDepth_eq_zero_iff (pos a)).mp h0 with hv | hv
            · exact ⟨0, Fin.ext (by simp [depth1EmbedEven, hv])⟩
            · exact ⟨3, Fin.ext (by simp [depth1EmbedEven]; omega)⟩
          · have hlt : sliceDepth (pos a) < n / 2 := by
              have := (pos a).isLt; simp only [sliceDepth, Fin.val_rev] at hle ⊢; omega
            rcases (sliceDepth_eq_iff (pos a) (mem_interiorDepths.mp hi).2).mp
              (hpos a (mem_interiorDepths.mpr ⟨Nat.pos_of_ne_zero h0, hlt⟩)) with hv | hv
            · exact ⟨1, Fin.ext (by simp [depth1EmbedEven, hv])⟩
            · exact ⟨2, Fin.ext (by simp [depth1EmbedEven]; omega)⟩
        choose p₄ hp₄ using hc; exact ⟨(p₄, f), Prod.ext (funext hp₄) rfl⟩) with
      ⟨sol, hqt, hlen, h0, h1⟩
    exact ⟨sol, hqt, le_trans hlen (mul_le_mul_right n (by omega)), h0, h1⟩
  · have hodd : n % 2 = 1 := by omega
    rcases hsolve hn ms coreInDepth1Odd (coreEmbedOdd (n := n) (by omega) hodd)
      (fun i hi => depth1EmbedOdd hodd i hi) hCcO hCkO
      (fun _ _ z => by fin_cases z <;> rfl)
      (fun i hi j hj hji x₁ x₂ hx => by
        have := mem_interiorDepths.mp hi; have := mem_interiorDepths.mp hj
        fin_cases x₁ <;> fin_cases x₂ <;> simp [depth1EmbedOdd] at hx <;>
          first | omega | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩)
      (fun i hi ⟨pos, f⟩ hpos => by
        have hc : ∀ a : Fin 3, ∃ x : Fin 5, (depth1EmbedOdd hodd i hi).toFun x = pos a :=
          fun a => by
          have hle := sliceDepth_le_half (pos a)
          by_cases h0 : sliceDepth (pos a) = 0
          · rcases (sliceDepth_eq_zero_iff (pos a)).mp h0 with hv | hv
            · exact ⟨0, Fin.ext (by simp [depth1EmbedOdd, hv])⟩
            · exact ⟨4, Fin.ext (by simp [depth1EmbedOdd]; omega)⟩
          · by_cases hmid : sliceDepth (pos a) = n / 2
            · have hv : (pos a).val = n / 2 := by
                have := (pos a).isLt; simp only [sliceDepth, Fin.val_rev] at hmid; omega
              exact ⟨2, Fin.ext (by simp [depth1EmbedOdd, hv])⟩
            · rcases (sliceDepth_eq_iff (pos a) (mem_interiorDepths.mp hi).2).mp
                (hpos a (mem_interiorDepths.mpr
                  ⟨Nat.pos_of_ne_zero h0, lt_of_le_of_ne hle hmid⟩)) with hv | hv
              · exact ⟨1, Fin.ext (by simp [depth1EmbedOdd, hv])⟩
              · exact ⟨3, Fin.ext (by simp [depth1EmbedOdd]; omega)⟩
        choose p₅ hp₅ using hc; exact ⟨(p₅, f), Prod.ext (funext hp₅) rfl⟩) with
      ⟨sol, hqt, hlen, h0, h1⟩
    exact ⟨sol, hqt, le_trans hlen (mul_le_mul_right n (by omega)), h0, h1⟩

/-! ### Universal Slice Sign Identity on `Fin 6` (Corners, Wings, and Oblique Orbits) -/

private def pairPermOfWord6 (ms : List (Move 6)) : PairPerm :=
  ((ms.map fun m => obSlice false m.axis m.layer ^ (m.turns.val + 1)).prod,
   (ms.map fun m => obSlice true m.axis m.layer ^ (m.turns.val + 1)).prod)

private lemma wordPerm6_obliqueSticker (ms : List (Move 6)) (chiral : Bool) (x : ObliqueIdx) :
    wordPerm ms (obliqueSticker chiral x) = obliqueSticker chiral
        ((if chiral then (pairPermOfWord6 ms).2 else (pairPermOfWord6 ms).1) x) := by
  induction ms generalizing x with
  | nil => cases chiral <;> rfl
  | cons m ms ih =>
    rw [wpCns, mul_apply, ih, movePerm, obSlice_pow_spec]
    cases chiral <;> simp [pairPermOfWord6]

private def IsCornerPos6 (p : Fin 3 → Fin 6) : Prop :=
  ∀ a : Fin 3, depth6 (p a) = 0

private def IsWing1Pos6 (p : Fin 3 → Fin 6) : Prop :=
  ∃ a : Fin 3, depth6 (p a) = 1 ∧ depth6 (p (a + 1)) = 0 ∧ depth6 (p (a + 2)) = 0

private def IsWing2Pos6 (p : Fin 3 → Fin 6) : Prop :=
  ∃ a : Fin 3, depth6 (p a) = 2 ∧ depth6 (p (a + 1)) = 0 ∧ depth6 (p (a + 2)) = 0

private instance : DecidablePred IsCornerPos6 := fun _ => inferInstanceAs (Decidable (∀ _, _))
private instance : DecidablePred IsWing1Pos6 := fun _ => inferInstanceAs (Decidable (∃ _, _))
private instance : DecidablePred IsWing2Pos6 := fun _ => inferInstanceAs (Decidable (∃ _, _))

private lemma depth6_rev (x : Fin 6) : depth6 x.rev = depth6 x := by
  fin_cases x <;> rfl

private def posQt6 (axis : Fin 3) (lay : Fin 6) (p : Fin 3 → Fin 6) : Fin 3 → Fin 6 :=
  (quarterTurn axis lay (p, (0, false))).1

private lemma posQt6_indep (axis : Fin 3) (lay : Fin 6) (s : StickerPosition 6) :
    (quarterTurn axis lay s).1 = posQt6 axis lay s.1 := by
  rcases s with ⟨p, f⟩
  simp only [posQt6, quarterTurn]
  split_ifs <;> rfl

private lemma posQt6_iter_four (axis : Fin 3) (lay : Fin 6) (p : Fin 3 → Fin 6) :
    (posQt6 axis lay)^[4] p = p := by
  have := congrArg Prod.fst (quarterTurn_iter_four axis lay (p, (0, false)))
  simpa [Function.iterate_succ_apply', posQt6_indep] using this

private lemma pQ6Pr (axis : Fin 3) (lay : Fin 6) (p : Fin 3 → Fin 6) :
    (IsCornerPos6 (posQt6 axis lay p) ↔ IsCornerPos6 p) ∧
    (IsWing1Pos6 (posQt6 axis lay p) ↔ IsWing1Pos6 p) ∧
    (IsWing2Pos6 (posQt6 axis lay p) ↔ IsWing2Pos6 p) := by
  have hbag : ∀ d : Fin 3, (univ.filter fun a => depth6 (posQt6 axis lay p a) = d).card =
        (univ.filter fun a => depth6 (p a) = d).card := by
    intro d
    by_cases h : p axis = lay
    · have hperm : ∀ e : Fin 3 ≃ Fin 3,
          (∀ a : Fin 3, depth6 (posQt6 axis lay p a) = depth6 (p (e a))) →
          (univ.filter fun a => depth6 (posQt6 axis lay p a) = d).card =
            (univ.filter fun a => depth6 (p a) = d).card := fun e he =>
        card_bij (fun a _ => e a)
          (fun a ha => mem_filter.mpr ⟨mem_univ _, (he a).symm.trans (mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => e.injective h)
          (fun b hb => ⟨e.symm b, mem_filter.mpr ⟨mem_univ _,
            (he _).trans (by rw [e.apply_symm_apply]; exact (mem_filter.mp hb).2)⟩,
            e.apply_symm_apply b⟩)
      have hqt : posQt6 axis lay p = fun i =>
          if i = axis + 1 then (p (axis + 2)).rev else if i = axis + 2 then p (axis + 1)
          else p i := by unfold posQt6 quarterTurn; rw [if_pos h]
      fin_cases axis
      · refine hperm (Equiv.swap 1 2) fun a => ?_
        rw [hqt]; fin_cases a <;> dsimp <;> first | rfl | exact depth6_rev _
      · refine hperm (Equiv.swap 2 0) fun a => ?_
        rw [hqt]; fin_cases a <;> dsimp <;> first | rfl | exact depth6_rev _
      · refine hperm (Equiv.swap 0 1) fun a => ?_
        rw [hqt]; fin_cases a <;> dsimp <;> first | rfl | exact depth6_rev _
    · have hqt : posQt6 axis lay p = p := by unfold posQt6 quarterTurn; rw [if_neg h]
      rw [hqt]
  have hcr : ∀ q : Fin 3 → Fin 6,
      IsCornerPos6 q ↔ (univ.filter fun a => depth6 (q a) = 0).card = 3 := by
    intro q
    change IsCornerPos6 q ↔
      (univ.filter fun a => depth6 (q a) = 0).card = card (Fin 3)
    rw [Finset.card_eq_iff_eq_univ, eq_univ_iff_forall]
    simp [IsCornerPos6]
  have hw : ∀ (d : Fin 3) (hd : d ≠ 0) (q : Fin 3 → Fin 6),
      (∃ a : Fin 3, depth6 (q a) = d ∧ depth6 (q (a + 1)) = 0 ∧ depth6 (q (a + 2)) = 0) ↔
        (univ.filter fun a => depth6 (q a) = d).card = 1 ∧
        (univ.filter fun a => depth6 (q a) = 0).card = 2 := by
    intro d hd q
    constructor
    · rintro ⟨a, h0, h1, h2⟩
      refine ⟨Finset.card_eq_one.mpr ⟨a, ?_⟩, Finset.card_eq_two.mpr ⟨a + 1, a + 2,
        fin3_add1_ne_add2 a, ?_⟩⟩
      · ext i; simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
        rcases fin3_trichotomy a i with rfl | rfl | rfl
        · simp [h0]
        · simp [h1, hd.symm, fin3_add1_ne a]
        · simp [h2, hd.symm, fin3_add2_ne a]
      · ext i; simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rcases fin3_trichotomy a i with hi' | hi' | hi'
        · rw [hi']; simp [h0, hd, (fin3_add1_ne a).symm, (fin3_add2_ne a).symm]
        · rw [hi']; simp [h1]
        · rw [hi']; simp [h2]
    · rintro ⟨hcd, hc0⟩
      rcases Finset.card_eq_one.mp hcd with ⟨a, ha⟩
      have had : depth6 (q a) = d := by
        have hm : a ∈ univ.filter (fun i => depth6 (q i) = d) := by rw [ha]; simp
        exact (mem_filter.mp hm).2
      have hnot : a ∉ univ.filter (fun i => depth6 (q i) = 0) := by
        simp [had, hd]
      have hsub : univ.filter (fun i => depth6 (q i) = 0) ⊆ {a + 1, a + 2} := by
        intro i hi
        rcases fin3_trichotomy a i with hi' | hi' | hi'
        · subst hi'; exact False.elim (hnot hi)
        · subst hi'; simp
        · subst hi'; simp
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [hc0, Finset.card_pair (fin3_add1_ne_add2 a)])
      have h1 : a + 1 ∈ univ.filter (fun i => depth6 (q i) = 0) := by rw [heq]; simp
      have h2 : a + 2 ∈ univ.filter (fun i => depth6 (q i) = 0) := by rw [heq]; simp
      exact ⟨a, had, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  refine ⟨by rw [hcr, hcr, hbag 0], ?_, ?_⟩
  · unfold IsWing1Pos6
    rw [hw 1 (by intro h; cases h), hw 1 (by intro h; cases h), hbag 1, hbag 0]
  · unfold IsWing2Pos6
    rw [hw 2 (by intro h; cases h), hw 2 (by intro h; cases h), hbag 2, hbag 0]

private def subPosPerm6 (P : (Fin 3 → Fin 6) → Prop)
    (hP : ∀ axis lay p, P (posQt6 axis lay p) ↔ P p) (axis : Fin 3) (lay : Fin 6) :
    Perm {p : Fin 3 → Fin 6 // P p} where
  toFun x := ⟨posQt6 axis lay x.1, (hP axis lay x.1).mpr x.2⟩
  invFun x := ⟨(posQt6 axis lay)^[3] x.1, by
    simpa [Function.iterate_succ_apply', hP] using x.2⟩
  left_inv x := Subtype.ext (posQt6_iter_four axis lay x.1)
  right_inv x := Subtype.ext (by
    change (posQt6 axis lay)^[4] x.1 = x.1; exact posQt6_iter_four axis lay x.1)

private lemma sign_eq_neg_one_of_four_orbit {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (a : α)
    (h1 : σ a ≠ a) (h2 : σ (σ a) ≠ a)
    (h4 : σ (σ (σ (σ a))) = a)
    (hfix : ∀ x : α, x ≠ a → x ≠ σ a → x ≠ σ (σ a) → x ≠ σ (σ (σ a)) → σ x = x) :
    sign σ = -1 := by
  let b := σ a
  let c := σ b
  let d := σ c
  have hab : a ≠ b := h1.symm
  have hac : a ≠ c := h2.symm
  have hσd : σ d = a := h4
  have had : a ≠ d := fun e => h1 (by rw [← e] at hσd; exact hσd)
  have hbc : b ≠ c := fun e => hab (σ.injective e)
  have hbd : b ≠ d := fun e => hac (σ.injective e)
  have hcd : c ≠ d := fun e => hbc (σ.injective e)
  have hp := cycle4_nodup_props hab hac had hbc hbd hcd
  have heq : σ = cycle4List a b c d := by
    ext x
    by_cases hxa : x = a
    · subst hxa; exact hp.1.symm
    · by_cases hxb : x = b
      · subst hxb; exact hp.2.1.symm
      · by_cases hxc : x = c
        · subst hxc; exact hp.2.2.1.symm
        · by_cases hxd : x = d
          · subst hxd; exact h4.trans hp.2.2.2.1.symm
          · exact (hfix x hxa hxb hxc hxd).trans (hp.2.2.2.2.1 x hxa hxb hxc hxd).symm
  rw [heq]; exact hp.2.2.2.2.2

private lemma universal_slice_sign6 (axis : Fin 3) (lay : Fin 6) :
    let sc := sign
      (subPosPerm6 IsCornerPos6 (fun a l p => (pQ6Pr a l p).1) axis lay)
    let sw1 := sign
      (subPosPerm6 IsWing1Pos6 (fun a l p => (pQ6Pr a l p).2.1) axis lay)
    let sw2 := sign
      (subPosPerm6 IsWing2Pos6 (fun a l p => (pQ6Pr a l p).2.2) axis lay)
    sc * sw1 * sw2 = -1 := by
  let hmk : ∀ (a : Fin 3) (v0 v1 v2 : Fin 6), Fin 3 → Fin 6 := fun a v0 v1 v2 i =>
    if i = a then v0 else if i = a + 1 then v1 else v2
  have hsub_4cyc : ∀ (P : (Fin 3 → Fin 6) → Prop) [DecidablePred P]
      (hP : ∀ a l p, P (posQt6 a l p) ↔ P p) (v1 v2 : Fin 6)
      (hmem : P (hmk axis lay v1 v2))
      (hne1 : v2.rev ≠ v1 ∨ v1 ≠ v2)
      (hne2 : v1.rev ≠ v1 ∨ v2.rev ≠ v2)
      (honly : ∀ p : Fin 3 → Fin 6, P p → p axis = lay → (p (axis + 1) = v1 ∧ p (axis + 2) = v2) ∨
        (p (axis + 1) = v2.rev ∧ p (axis + 2) = v1) ∨
        (p (axis + 1) = v1.rev ∧ p (axis + 2) = v2.rev) ∨
        (p (axis + 1) = v2 ∧ p (axis + 2) = v1.rev)),
      sign (subPosPerm6 P hP axis lay) = -1 := by
    intro P _ hP v1 v2 hmem hne1 hne2 honly
    let σ := subPosPerm6 P hP axis lay
    let p₀ : {p // P p} := ⟨hmk axis lay v1 v2, hmem⟩
    have hstep : ∀ w1 w2 : Fin 6,
        posQt6 axis lay (hmk axis lay w1 w2) = hmk axis lay w2.rev w1 := by
      intro w1 w2; funext i
      have h10 := fin3_add1_ne axis
      have h20 := fin3_add2_ne axis
      have h12 := fin3_add1_ne_add2 axis
      rcases fin3_trichotomy axis i with rfl | rfl | rfl <;>
        simp [posQt6, quarterTurn, hmk, h10, h20, h10.symm, h20.symm, h12.symm]
    have hp1 : (σ p₀).1 = hmk axis lay v2.rev v1 := hstep v1 v2
    have hp2 : (σ (σ p₀)).1 = hmk axis lay v1.rev v2.rev := by
      change posQt6 axis lay (σ p₀).1 = _; rw [hp1, hstep]
    have hp3 : (σ (σ (σ p₀))).1 = hmk axis lay v2 v1.rev := by
      change posQt6 axis lay (σ (σ p₀)).1 = _; rw [hp2, hstep, Fin.rev_rev]
    have h10 := fin3_add1_ne axis
    have h20 := fin3_add2_ne axis
    have h12 := fin3_add1_ne_add2 axis
    refine sign_eq_neg_one_of_four_orbit σ p₀ ?_ ?_ ?_ ?_
    · intro e
      have e1 := congrFun (congrArg Subtype.val e) (axis + 1)
      have e2 := congrFun (congrArg Subtype.val e) (axis + 2)
      simp only [hp1, p₀, hmk, h10, h20, h12.symm, ↓reduceIte] at e1 e2
      rcases hne1 with h | h <;> [exact h e1; exact h e2]
    · intro e
      have e1 := congrFun (congrArg Subtype.val e) (axis + 1)
      have e2 := congrFun (congrArg Subtype.val e) (axis + 2)
      simp only [hp2, p₀, hmk, h10, h20, h12.symm, ↓reduceIte] at e1 e2
      rcases hne2 with h | h <;> [exact h e1; exact h e2]
    · apply Subtype.ext
      change posQt6 axis lay (σ (σ (σ p₀))).1 = p₀.1
      rw [hp3, hstep, Fin.rev_rev]
    · rintro ⟨p, hp⟩ ha hb hc hd
      apply Subtype.ext
      change posQt6 axis lay p = p
      by_cases hl : p axis = lay
      · have hmk_eq : ∀ w1 w2, p (axis + 1) = w1 → p (axis + 2) = w2 →
            p = hmk axis lay w1 w2 := by
          intro w1 w2 hw1 hw2; funext i
          rcases fin3_trichotomy axis i with rfl | rfl | rfl <;>
            simp [hmk, hl, hw1, hw2, h10, h20, h12.symm]
        rcases honly p hp hl with ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩
        · exact False.elim (ha (Subtype.ext (hmk_eq _ _ w1 w2)))
        · exact False.elim (hb (Subtype.ext ((hmk_eq _ _ w1 w2).trans hp1.symm)))
        · exact False.elim (hc (Subtype.ext ((hmk_eq _ _ w1 w2).trans hp2.symm)))
        · exact False.elim (hd (Subtype.ext ((hmk_eq _ _ w1 w2).trans hp3.symm)))
      · simp [posQt6, quarterTurn, hl]
  have hsub_id : ∀ (P : (Fin 3 → Fin 6) → Prop) [DecidablePred P]
      (hP : ∀ a l p, P (posQt6 a l p) ↔ P p)
      (hnone : ∀ p : Fin 3 → Fin 6, P p → p axis ≠ lay),
      sign (subPosPerm6 P hP axis lay) = 1 := by
    intro P _ hP hnone
    have heq : subPosPerm6 P hP axis lay = 1 := by
      apply Equiv.ext; rintro ⟨p, hp⟩; apply Subtype.ext
      change posQt6 axis lay p = p
      simp [posQt6, quarterTurn, hnone p hp]
    rw [heq, map_one]
  have hd0 : ∀ x : Fin 6, depth6 x = 0 ↔ x = 0 ∨ x = 5 := by intro x; fin_cases x <;> simp [depth6]
  have hd1 : ∀ x : Fin 6, depth6 x = 1 ↔ x = 1 ∨ x = 4 := by intro x; fin_cases x <;> simp [depth6]
  have hd2 : ∀ x : Fin 6, depth6 x = 2 ↔ x = 2 ∨ x = 3 := by intro x; fin_cases x <;> simp [depth6]
  have h10 := fin3_add1_ne axis
  have h20 := fin3_add2_ne axis
  have h12 := fin3_add1_ne_add2 axis
  have hsub_two4cyc : ∀ (P : (Fin 3 → Fin 6) → Prop) [DecidablePred P]
      (hP : ∀ a l p, P (posQt6 a l p) ↔ P p) (u1 u2 : Fin 6)
      (hm1 : P (hmk axis lay u1 0)) (hm2 : P (hmk axis lay u2 0))
      (hu1 : u1 ≠ 0 ∧ u1 ≠ 5) (hu2 : u2 = u1.rev ∧ u2 ≠ u1)
      (honly : ∀ p : Fin 3 → Fin 6, P p → p axis = lay →
        ((p (axis + 1) = u1 ∨ p (axis + 1) = u2) ∧ (p (axis + 2) = 0 ∨ p (axis + 2) = 5)) ∨
        ((p (axis + 1) = 0 ∨ p (axis + 1) = 5) ∧ (p (axis + 2) = u1 ∨ p (axis + 2) = u2))),
      sign (subPosPerm6 P hP axis lay) = 1 := by
    intro P _ hP u1 u2 hm1 hm2 hu1 hu2 honly
    let σ := subPosPerm6 P hP axis lay
    have hstep : ∀ w1 w2 : Fin 6,
        posQt6 axis lay (hmk axis lay w1 w2) = hmk axis lay w2.rev w1 := by
      intro w1 w2; funext i
      rcases fin3_trichotomy axis i with rfl | rfl | rfl <;>
        simp [posQt6, quarterTurn, hmk, h10, h20, h10.symm, h20.symm, h12.symm]
    have hm : ∀ w1 w2, P (hmk axis lay w1 w2) → P (hmk axis lay w2.rev w1) :=
      fun w1 w2 hw => hstep w1 w2 ▸ (hP axis lay _).mpr hw
    have hr0 : (0 : Fin 6).rev = 5 := rfl
    have hr5 : (5 : Fin 6).rev = 0 := rfl
    have hru1 : u1.rev = u2 := hu2.1.symm
    have hru2 : u2.rev = u1 := by rw [hu2.1, Fin.rev_rev]
    let a0 : {p // P p} := ⟨hmk axis lay u1 0, hm1⟩
    let a1 : {p // P p} := ⟨hmk axis lay 5 u1, hr0 ▸ hm u1 0 hm1⟩
    let a2 : {p // P p} := ⟨hmk axis lay u2 5, hru1 ▸ hm 5 u1 a1.2⟩
    let a3 : {p // P p} := ⟨hmk axis lay 0 u2, hr5 ▸ hm u2 5 a2.2⟩
    let b0 : {p // P p} := ⟨hmk axis lay u2 0, hm2⟩
    let b1 : {p // P p} := ⟨hmk axis lay 5 u2, hr0 ▸ hm u2 0 hm2⟩
    let b2 : {p // P p} := ⟨hmk axis lay u1 5, hru2 ▸ hm 5 u2 b1.2⟩
    let b3 : {p // P p} := ⟨hmk axis lay 0 u1, hr5 ▸ hm u1 5 b2.2⟩
    have hneq : ∀ {w1 w2 z1 z2 : Fin 6}, (w1 ≠ z1 ∨ w2 ≠ z2) →
        hmk axis lay w1 w2 ≠ hmk axis lay z1 z2 := by
      rintro w1 w2 z1 z2 (h | h) e
      · exact h (by simpa [hmk, h10] using congrFun e (axis + 1))
      · exact h (by simpa [hmk, h20, h12.symm] using congrFun e (axis + 2))
    have hsn : ∀ {x y : {p // P p}}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Subtype.val e)
    have hu20 : u2 ≠ 0 ∧ u2 ≠ 5 :=
      ⟨fun e => hu1.2 (by rw [← hru2, e]; rfl), fun e => hu1.1 (by rw [← hru2, e]; rfl)⟩
    have h05 : (0 : Fin 6) ≠ 5 := by intro h; cases h
    have hpa := cycle4_nodup_props (a := a0) (b := a1) (c := a2) (d := a3)
      (hsn (hneq (Or.inl hu1.2))) (hsn (hneq (Or.inl hu2.2.symm)))
      (hsn (hneq (Or.inl hu1.1))) (hsn (hneq (Or.inl hu20.2.symm)))
      (hsn (hneq (Or.inl h05.symm))) (hsn (hneq (Or.inl hu20.1)))
    have hpb := cycle4_nodup_props (a := b0) (b := b1) (c := b2) (d := b3)
      (hsn (hneq (Or.inl hu20.2))) (hsn (hneq (Or.inl hu2.2)))
      (hsn (hneq (Or.inl hu20.1))) (hsn (hneq (Or.inl hu1.2.symm)))
      (hsn (hneq (Or.inl h05.symm))) (hsn (hneq (Or.inl hu1.1)))
    have hdisj : ∀ x ∈ ([a0, a1, a2, a3] : List {p // P p}),
        x ≠ b0 ∧ x ≠ b1 ∧ x ≠ b2 ∧ x ≠ b3 := by
      intro x hx
      simp only [mem_cons, not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hsn (hneq (Or.inl hu2.2.symm)), hsn (hneq (Or.inl hu1.2)),
          hsn (hneq (Or.inr h05)), hsn (hneq (Or.inl hu1.1))⟩
      · exact ⟨hsn (hneq (Or.inl hu20.2.symm)), hsn (hneq (Or.inr hu2.2.symm)),
          hsn (hneq (Or.inl hu1.2.symm)), hsn (hneq (Or.inl h05.symm))⟩
      · exact ⟨hsn (hneq (Or.inr h05.symm)), hsn (hneq (Or.inl hu20.2)),
          hsn (hneq (Or.inl hu2.2)), hsn (hneq (Or.inl hu20.1))⟩
      · exact ⟨hsn (hneq (Or.inl hu20.1.symm)), hsn (hneq (Or.inl h05)),
          hsn (hneq (Or.inl hu1.1.symm)), hsn (hneq (Or.inr hu2.2))⟩
    have heq : σ = cycle4List a0 a1 a2 a3 * cycle4List b0 b1 b2 b3 := by
      have hbfix : ∀ x ∈ ([a0, a1, a2, a3] : List {p // P p}),
          cycle4List b0 b1 b2 b3 x = x := fun x hx => by
        rcases hdisj x hx with ⟨h1, h2, h3, h4⟩; exact hpb.2.2.2.2.1 x h1 h2 h3 h4
      have hafix : ∀ y ∈ ([b0, b1, b2, b3] : List {p // P p}),
          cycle4List a0 a1 a2 a3 y = y := fun y hy => by
        have hne : ∀ z ∈ ([a0, a1, a2, a3] : List {p // P p}), y ≠ z := fun z hz e => by
          rcases hdisj z hz with ⟨d1, d2, d3, d4⟩
          simp only [mem_cons, not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact d1 e.symm
          · exact d2 e.symm
          · exact d3 e.symm
          · exact d4 e.symm
        exact hpa.2.2.2.2.1 y (hne a0 (by simp)) (hne a1 (by simp))
          (hne a2 (by simp)) (hne a3 (by simp))
      apply Equiv.ext; intro x; apply Subtype.ext
      by_cases hl : x.1 axis = lay
      · have hmk_eq : ∀ w1 w2, x.1 (axis + 1) = w1 → x.1 (axis + 2) = w2 →
            x.1 = hmk axis lay w1 w2 := by
          intro w1 w2 hw1 hw2; funext i
          rcases fin3_trichotomy axis i with rfl | rfl | rfl <;>
            simp [hmk, hl, hw1, hw2, h10, h20, h12.symm]
        rcases honly x.1 x.2 hl with ⟨c1 | c1, c2 | c2⟩ | ⟨c1 | c1, c2 | c2⟩
        · have hx : x = a0 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hbfix a0 (by simp), hpa.1]
          change posQt6 axis lay _ = _; rw [hstep, hr0]
        · have hx : x = b2 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hpb.2.2.1, hafix b3 (by simp)]
          change posQt6 axis lay _ = _; rw [hstep, hr5]
        · have hx : x = b0 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hpb.1, hafix b1 (by simp)]
          change posQt6 axis lay _ = _; rw [hstep, hr0]
        · have hx : x = a2 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hbfix a2 (by simp), hpa.2.2.1]
          change posQt6 axis lay _ = _; rw [hstep, hr5]
        · have hx : x = b3 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hpb.2.2.2.1, hafix b0 (by simp)]
          change posQt6 axis lay _ = _; rw [hstep, hru1]
        · have hx : x = a3 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hbfix a3 (by simp), hpa.2.2.2.1]
          change posQt6 axis lay _ = _; rw [hstep, hru2]
        · have hx : x = a1 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hbfix a1 (by simp), hpa.2.1]
          change posQt6 axis lay _ = _; rw [hstep, hru1]
        · have hx : x = b1 := Subtype.ext (hmk_eq _ _ c1 c2)
          subst hx; simp only [mul_apply, hpb.2.1, hafix b2 (by simp)]
          change posQt6 axis lay _ = _; rw [hstep, hru2]
      · have hnot : ∀ z : {p // P p}, z.1 axis = lay → x ≠ z := fun z hz e => hl (e ▸ hz)
        have hka : ∀ w1 w2, (hmk axis lay w1 w2) axis = lay := fun _ _ => by simp [hmk]
        simp only [mul_apply, hpb.2.2.2.2.1 x (hnot b0 (hka _ _)) (hnot b1 (hka _ _))
            (hnot b2 (hka _ _)) (hnot b3 (hka _ _)),
          hpa.2.2.2.2.1 x (hnot a0 (hka _ _)) (hnot a1 (hka _ _))
            (hnot a2 (hka _ _)) (hnot a3 (hka _ _))]
        change posQt6 axis lay x.1 = x.1; simp [posQt6, quarterTurn, hl]
    change sign σ = 1
    rw [heq, map_mul, hpa.2.2.2.2.2, hpb.2.2.2.2.2]; rfl
  by_cases hl0 : depth6 lay = 0
  · have hsc : sign
        (subPosPerm6 IsCornerPos6 (fun a l p => (pQ6Pr a l p).1) axis lay) = -1 := by
      refine hsub_4cyc IsCornerPos6 _ 0 0 ?_
        (Or.inl (by intro h; cases h)) (Or.inl (by intro h; cases h)) ?_
      · intro i
        rcases fin3_trichotomy axis i with hi | hi | hi <;> rw [hi]
        · simpa [hmk] using hl0
        · simp [hmk, h10]; rfl
        · simp [hmk, h20, h12.symm]; rfl
      · intro p hp _
        rcases (hd0 (p (axis + 1))).mp (hp (axis + 1)) with u1 | u1 <;>
          rcases (hd0 (p (axis + 2))).mp (hp (axis + 2)) with u2 | u2 <;>
          simp [u1, u2, Fin.rev]
    have hsw1 : sign
        (subPosPerm6 IsWing1Pos6 (fun a l p => (pQ6Pr a l p).2.1) axis lay) = 1 := by
      refine hsub_two4cyc IsWing1Pos6 _ 1 4
        ⟨axis + 1, by fin_cases axis <;> exact ⟨rfl, rfl, hl0⟩⟩
        ⟨axis + 1, by fin_cases axis <;> exact ⟨rfl, rfl, hl0⟩⟩
        ⟨by intro h; have := congrArg Fin.val h; norm_num at this,
         by intro h; have := congrArg Fin.val h; norm_num at this⟩
        ⟨rfl, by intro h; have := congrArg Fin.val h; norm_num at this⟩ ?_
      rintro p ⟨b, hb1, hb2, hb3⟩ hpl
      have hba : b ≠ axis := fun e => by subst e; rw [hpl, hl0] at hb1; cases hb1
      fin_cases axis <;> fin_cases b <;>
        first
        | exact False.elim (hba rfl)
        | exact Or.inl ⟨(hd1 _).mp hb1, (hd0 _).mp hb2⟩
        | exact Or.inr ⟨(hd0 _).mp hb3, (hd1 _).mp hb1⟩
    have hsw2 : sign
        (subPosPerm6 IsWing2Pos6 (fun a l p => (pQ6Pr a l p).2.2) axis lay) = 1 := by
      refine hsub_two4cyc IsWing2Pos6 _ 2 3
        ⟨axis + 1, by fin_cases axis <;> exact ⟨rfl, rfl, hl0⟩⟩
        ⟨axis + 1, by fin_cases axis <;> exact ⟨rfl, rfl, hl0⟩⟩
        ⟨by intro h; have := congrArg Fin.val h; norm_num at this,
         by intro h; have := congrArg Fin.val h; norm_num at this⟩
        ⟨rfl, by intro h; have := congrArg Fin.val h; norm_num at this⟩ ?_
      rintro p ⟨b, hb1, hb2, hb3⟩ hpl
      have hba : b ≠ axis := fun e => by subst e; rw [hpl, hl0] at hb1; cases hb1
      fin_cases axis <;> fin_cases b <;>
        first
        | exact False.elim (hba rfl)
        | exact Or.inl ⟨(hd2 _).mp hb1, (hd0 _).mp hb2⟩
        | exact Or.inr ⟨(hd0 _).mp hb3, (hd2 _).mp hb1⟩
    simp [hsc, hsw1, hsw2]
  · by_cases hl1 : depth6 lay = 1
    · have hsc := hsub_id IsCornerPos6 (fun a l p => (pQ6Pr a l p).1)
        fun p hp h => hl0 (h ▸ hp axis)
      have hsw2 := hsub_id IsWing2Pos6 (fun a l p => (pQ6Pr a l p).2.2)
        fun p ⟨b, hb1, hb2, hb3⟩ h => by
          have : depth6 (p axis) = 2 ∨ depth6 (p axis) = 0 := by
            rcases fin3_trichotomy b axis with rfl | rfl | rfl <;> simp [hb1, hb2, hb3]
          rw [h, hl1] at this; rcases this with e | e <;> cases e
      have hsw1 : sign
          (subPosPerm6 IsWing1Pos6 (fun a l p => (pQ6Pr a l p).2.1) axis lay) = -1 := by
        refine hsub_4cyc IsWing1Pos6 _ 0 0
          ⟨axis, by fin_cases axis <;> exact ⟨hl1, rfl, rfl⟩⟩
          (Or.inl (by intro h; cases h)) (Or.inl (by intro h; cases h)) ?_
        rintro p ⟨b, hb1, hb2, hb3⟩ hpl
        have hba : b = axis := by
          rcases fin3_trichotomy b axis with rfl | he | he
          · rfl
          · exfalso; rw [← he, hpl, hl1] at hb2; cases hb2
          · exfalso; rw [← he, hpl, hl1] at hb3; cases hb3
        subst hba
        rcases (hd0 _).mp hb2 with u1 | u1 <;> rcases (hd0 _).mp hb3 with u2 | u2 <;>
          simp [u1, u2, Fin.rev]
      simp [hsc, hsw1, hsw2]
    · have hl2 : depth6 lay = 2 := by fin_cases lay <;> simp [depth6] at hl0 hl1 ⊢
      have hsc := hsub_id IsCornerPos6 (fun a l p => (pQ6Pr a l p).1)
        fun p hp h => hl0 (h ▸ hp axis)
      have hsw1 := hsub_id IsWing1Pos6 (fun a l p => (pQ6Pr a l p).2.1)
        fun p ⟨b, hb1, hb2, hb3⟩ h => by
          have : depth6 (p axis) = 1 ∨ depth6 (p axis) = 0 := by
            rcases fin3_trichotomy b axis with rfl | rfl | rfl <;> simp [hb1, hb2, hb3]
          rw [h, hl2] at this; rcases this with e | e <;> cases e
      have hsw2 : sign
          (subPosPerm6 IsWing2Pos6 (fun a l p => (pQ6Pr a l p).2.2) axis lay) = -1 := by
        refine hsub_4cyc IsWing2Pos6 _ 0 0
          ⟨axis, by fin_cases axis <;> exact ⟨hl2, rfl, rfl⟩⟩
          (Or.inl (by intro h; cases h)) (Or.inl (by intro h; cases h)) ?_
        rintro p ⟨b, hb1, hb2, hb3⟩ hpl
        have hba : b = axis := by
          rcases fin3_trichotomy b axis with rfl | he | he
          · rfl
          · exfalso; rw [← he, hpl, hl2] at hb2; cases hb2
          · exfalso; rw [← he, hpl, hl2] at hb3; cases hb3
        subst hba
        rcases (hd0 _).mp hb2 with u1 | u1 <;> rcases (hd0 _).mp hb3 with u2 | u2 <;>
          simp [u1, u2, Fin.rev]
      simp [hsc, hsw1, hsw2]

private lemma pairPermOfWord6_mem_G0 (ms : List (Move 6))
    (hcr : ∀ p, IsCornerPos6 p → (wordPerm ms (p, (0, false))).1 = p)
    (hw1 : ∀ p, IsWing1Pos6 p → (wordPerm ms (p, (0, false))).1 = p)
    (hw2 : ∀ p, IsWing2Pos6 p → (wordPerm ms (p, (0, false))).1 = p) :
    pairPermOfWord6 ms ∈ evenPairSubgroup := by
  let subWord : ∀ (P : (Fin 3 → Fin 6) → Prop) (hP : ∀ a l p, P (posQt6 a l p) ↔ P p),
      Perm {p // P p} := fun P hP =>
    (ms.map fun m => subPosPerm6 P hP m.axis m.layer ^ (m.turns.val + 1)).prod
  have hsub_act : ∀ (P : (Fin 3 → Fin 6) → Prop) (hP : ∀ a l p, P (posQt6 a l p) ↔ P p)
      (L : List (Move 6)) (x : {p // P p}) (f : Face),
      ((L.map fun m => subPosPerm6 P hP m.axis m.layer ^ (m.turns.val + 1)).prod x).1 =
        (wordPerm L (x.1, f)).1 := by
    have hpow : ∀ (P : (Fin 3 → Fin 6) → Prop) (hP : ∀ a l p, P (posQt6 a l p) ↔ P p)
        (a : Fin 3) (l : Fin 6) (k : ℕ) (x : {p // P p}) (s : StickerPosition 6),
        x.1 = s.1 → ((subPosPerm6 P hP a l ^ k) x).1 = ((qtPerm a l ^ k) s).1 := by
      intro P hP a l k
      induction k with
      | zero => intro x s h; exact h
      | succ k ih =>
        intro x s h
        rw [pow_succ', mul_apply, pow_succ', mul_apply]
        change posQt6 a l _ = (quarterTurn a l _).1
        rw [posQt6_indep, ih x s h]
    intro P hP L
    induction L with
    | nil => intro x f; rfl
    | cons m L ih =>
      intro x f
      simp only [map_cons, prod_cons, wpCns, mul_apply, movePerm]
      exact hpow P hP m.axis m.layer (m.turns.val + 1) _ _ (ih x f)
  have h1c : subWord IsCornerPos6 (fun a l p => (pQ6Pr a l p).1) = 1 := by
    apply Equiv.ext; intro x; apply Subtype.ext
    exact (hsub_act _ _ ms x (0, false)).trans (hcr x.1 x.2)
  have h1w1 : subWord IsWing1Pos6 (fun a l p => (pQ6Pr a l p).2.1) = 1 := by
    apply Equiv.ext; intro x; apply Subtype.ext
    exact (hsub_act _ _ ms x (0, false)).trans (hw1 x.1 x.2)
  have h1w2 : subWord IsWing2Pos6 (fun a l p => (pQ6Pr a l p).2.2) = 1 := by
    apply Equiv.ext; intro x; apply Subtype.ext
    exact (hsub_act _ _ ms x (0, false)).trans (hw2 x.1 x.2)
  have hrel : ∀ (ch : Bool) (L : List (Move 6)),
      sign ((L.map fun m => obSlice ch m.axis m.layer ^ (m.turns.val + 1)).prod) = sign
          ((L.map fun m => subPosPerm6 IsCornerPos6 (fun a l p => (pQ6Pr a l p).1)
              m.axis m.layer ^ (m.turns.val + 1)).prod) *
        sign
          ((L.map fun m => subPosPerm6 IsWing1Pos6 (fun a l p => (pQ6Pr a l p).2.1)
              m.axis m.layer ^ (m.turns.val + 1)).prod) *
        sign
          ((L.map fun m => subPosPerm6 IsWing2Pos6 (fun a l p => (pQ6Pr a l p).2.2)
              m.axis m.layer ^ (m.turns.val + 1)).prod) := by
    intro ch L
    induction L with
    | nil => simp
    | cons m L ih =>
      simp only [map_cons, prod_cons, map_mul, map_pow, obSlice_sign, ih]
      have hu := universal_slice_sign6 m.axis m.layer
      dsimp only at hu
      rw [← hu, mul_pow, mul_pow]
      have hcomm : ∀ a b c d e f : ℤˣ, (a * b * c) * (d * e * f) = (a * d) * (b * e) * (c * f) :=
        fun _ _ _ _ _ _ => by simp only [mul_assoc, mul_left_comm]
      exact hcomm _ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · change sign ((ms.map _).prod) = 1
    rw [hrel false ms]
    change sign (subWord IsCornerPos6 _) * sign (subWord IsWing1Pos6 _) *
      sign (subWord IsWing2Pos6 _) = 1
    simp [h1c, h1w1, h1w2]
  · change sign ((ms.map _).prod) = 1
    rw [hrel true ms]
    change sign (subWord IsCornerPos6 _) * sign (subWord IsWing1Pos6 _) *
      sign (subWord IsWing2Pos6 _) = 1
    simp [h1c, h1w1, h1w2]

/-! ### Bounded Quarter-Turn Single-Pair Realization and Exact Asymptotic Lower Bounds -/

private def expToQTMoves {n : ℕ} (axis : Fin 3) (layer : Fin n) (e : Fin 4) : List (Move n) :=
  match e with
  | 0 => []
  | 1 => [⟨axis, layer, 0⟩]
  | 2 => [⟨axis, layer, 0⟩, ⟨axis, layer, 0⟩]
  | 3 => [⟨axis, layer, 2⟩]

private lemma expToQTMoves_qt {n : ℕ} (axis : Fin 3) (layer : Fin n) (e : Fin 4) :
    ∀ m ∈ expToQTMoves axis layer e, m.IsQuarterTurn := by
  fin_cases e <;> intro m hm
  · exact False.elim (not_mem_nil hm)
  · rw [mem_singleton.mp hm]; left; rfl
  · rcases mem_cons.mp hm with rfl | hm
    · left; rfl
    · rw [mem_singleton.mp hm]; left; rfl
  · rw [mem_singleton.mp hm]; right; rfl

private lemma expToQTMoves_length_le {n : ℕ} (axis : Fin 3) (layer : Fin n) (e : Fin 4) :
    (expToQTMoves axis layer e).length ≤ 2 := by
  fin_cases e <;> simp [expToQTMoves]

private lemma expToQTMoves_layer {n : ℕ} (axis : Fin 3) (layer : Fin n) (e : Fin 4) :
    ∀ m ∈ expToQTMoves axis layer e, m.layer = layer := by
  fin_cases e <;> intro m hm
  · exact False.elim (not_mem_nil hm)
  · rw [mem_singleton.mp hm]
  · rcases mem_cons.mp hm with rfl | hm
    · rfl
    · rw [mem_singleton.mp hm]
  · rw [mem_singleton.mp hm]

private def rLayN {n : ℕ} (i : ℕ) (hi : i ∈ interiorDepths n) (side : Bool) : Fin n :=
  if side then ⟨n - 1 - i, by rw [mem_interiorDepths] at hi; omega⟩
  else ⟨i, by rw [mem_interiorDepths] at hi; omega⟩

private def cLayN {n : ℕ} (j : ℕ) (hj : j ∈ interiorDepths n) (lb : Bool) : Fin n :=
  if lb then ⟨n - 1 - j, by rw [mem_interiorDepths] at hj; omega⟩
  else ⟨j, by rw [mem_interiorDepths] at hj; omega⟩

private def rcMvs {n : ℕ} (i : ℕ) (hi : i ∈ interiorDepths n) (w : RowCode) :
    List (Move n) :=
  allRowFaces.flatMap fun f => expToQTMoves f.1 (rLayN i hi f.2) (w.fn f)

private lemma rowCodeMoves_qt {n : ℕ} (i : ℕ) (hi : i ∈ interiorDepths n) (w : RowCode) :
    ∀ m ∈ rcMvs i hi w, m.IsQuarterTurn := by
  intro m hm
  rcases mem_flatMap.mp hm with ⟨f, _, hf⟩
  exact expToQTMoves_qt _ _ _ m hf

private lemma rowCodeMoves_length_le {n : ℕ} (i : ℕ) (hi : i ∈ interiorDepths n) (w : RowCode) :
    (rcMvs i hi w).length ≤ 12 := by
  simp only [rcMvs, allRowFaces, flatMap_cons, flatMap_nil, length_append, List.append_nil]
  have h1 := expToQTMoves_length_le 0 (rLayN i hi false) (w.fn (0, false))
  have h2 := expToQTMoves_length_le 0 (rLayN i hi true) (w.fn (0, true))
  have h3 := expToQTMoves_length_le 1 (rLayN i hi false) (w.fn (1, false))
  have h4 := expToQTMoves_length_le 1 (rLayN i hi true) (w.fn (1, true))
  have h5 := expToQTMoves_length_le 2 (rLayN i hi false) (w.fn (2, false))
  have h6 := expToQTMoves_length_le 2 (rLayN i hi true) (w.fn (2, true))
  omega

private lemma rowCodeMoves_depth {n : ℕ} (i : ℕ) (hi : i ∈ interiorDepths n) (w : RowCode) :
    ∀ m ∈ rcMvs i hi w, sliceDepth m.layer = i := by
  intro m hm
  rcases mem_flatMap.mp hm with ⟨f, _, hf⟩
  rw [expToQTMoves_layer _ _ _ m hf]
  have hi' := mem_interiorDepths.mp hi
  cases f.2 <;> simp [rLayN, sliceDepth, Fin.val_rev] <;> omega

private def oFcMv {n : ℕ} (hn : 1 ≤ n) (ax : Fin 3) (isInv : Bool) : Move n :=
  ⟨ax, ⟨0, hn⟩, if isInv then 2 else 0⟩

private def cSlMv {n : ℕ} (j : ℕ) (hj : j ∈ interiorDepths n)
    (ax : Fin 3) (lb isInv : Bool) : Move n :=
  ⟨ax, cLayN j hj lb, if isInv then 2 else 0⟩

private lemma cLNDp {n : ℕ} (j : ℕ) (hj : j ∈ interiorDepths n) (lb : Bool) :
    sliceDepth (cLayN j hj lb) = j := by
  have := mem_interiorDepths.mp hj
  cases lb <;> simp [cLayN, sliceDepth, Fin.val_rev] <;> omega

private lemma hasDepth_quarterTurn {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) (d : ℕ) :
    (∃ a : Fin 3, sliceDepth ((quarterTurn axis layer s).1 a) = d) ↔
      (∃ a : Fin 3, sliceDepth (s.1 a) = d) := by
  rcases s with ⟨pos, f⟩
  unfold quarterTurn
  split_ifs with h
  · constructor <;> rintro ⟨a, ha⟩
    · rcases fin3_trichotomy axis a with ha' | ha' | ha' <;> rw [ha'] at ha
      · exact ⟨axis, by simpa [(fin3_add1_ne axis).symm, (fin3_add2_ne axis).symm] using ha⟩
      · exact ⟨axis + 2, by simpa [sliceDepth_rev] using ha⟩
      · exact ⟨axis + 1, by simpa [(fin3_add1_ne_add2 axis).symm] using ha⟩
    · rcases fin3_trichotomy axis a with ha' | ha' | ha' <;> rw [ha'] at ha
      · exact ⟨axis, by simpa [(fin3_add1_ne axis).symm, (fin3_add2_ne axis).symm] using ha⟩
      · exact ⟨axis + 2, by simpa [(fin3_add1_ne_add2 axis).symm] using ha⟩
      · exact ⟨axis + 1, by simpa [sliceDepth_rev] using ha⟩
  · exact Iff.rfl

private lemma hasDepth_wordPerm {n : ℕ} (ms : List (Move n)) (s : StickerPosition n) (d : ℕ) :
    (∃ a : Fin 3, sliceDepth ((wordPerm ms s).1 a) = d) ↔
      (∃ a : Fin 3, sliceDepth (s.1 a) = d) := by
  have hpow : ∀ (ax : Fin 3) (lay : Fin n) (k : ℕ) (t : StickerPosition n),
      (∃ a, sliceDepth (((qtPerm ax lay ^ k) t).1 a) = d) ↔
        (∃ a, sliceDepth (t.1 a) = d) := by
    intro ax lay k
    induction k with
    | zero => intro t; exact Iff.rfl
    | succ k ih =>
      intro t; rw [pow_succ', mul_apply]
      exact (hasDepth_quarterTurn ax lay _ d).trans (ih t)
  induction ms generalizing s with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    rw [wpCns, mul_apply, movePerm]
    exact (hpow _ _ _ _).trans (ih s)

private lemma wordPerm_fix_of_no_depth {n : ℕ} (ms : List (Move n)) (s : StickerPosition n)
    (h : ∀ m ∈ ms, ∀ a : Fin 3, sliceDepth (s.1 a) ≠ sliceDepth m.layer) :
    wordPerm ms s = s := by
  have hone : ∀ (m : Move n), (∀ a : Fin 3, sliceDepth (s.1 a) ≠ sliceDepth m.layer) →
      movePerm m s = s := by
    intro m hm
    have hqt : quarterTurn m.axis m.layer s = s := by
      have hne : s.1 m.axis ≠ m.layer := fun e => hm m.axis (congrArg sliceDepth e)
      simp [quarterTurn, hne]
    simp only [movePerm]
    generalize m.turns.val + 1 = k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply, ih]; exact hqt
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [wpCns, mul_apply, ih (fun m' hm' => h m' (mem_cons_of_mem _ hm')),
      hone m (h m mem_cons_self)]

private def singlePairPassMoves {n : ℕ} (i j : ℕ) (hi : i ∈ interiorDepths n)
    (hj : j ∈ interiorDepths n) (q : Fin 12) (w : RowCode) : List (Move n) :=
  let hn : 1 ≤ n := by have := mem_interiorDepths.mp hi; omega
  let info := passInfo q
  let sp := tmplSpec info.1
  let rw := rcMvs i hi w
  rw ++ [oFcMv hn sp.1 false, cSlMv j hj (sp.1 + 1) sp.2 info.2, oFcMv hn sp.1 true] ++ invWord rw

private lemma sPPSp {n : ℕ} (i j : ℕ) (hi : i ∈ interiorDepths n)
    (hj : j ∈ interiorDepths n) (hij : i ≠ j) (q : Fin 12) (w : RowCode) :
    let ms := singlePairPassMoves i j hi hj q w
    let φ := pairEmbed i j hi hj hij
    (∀ m ∈ ms, m.IsQuarterTurn) ∧ ms.length ≤ 27 ∧
    (∀ (ch : Bool) (x : ObliqueIdx), wordPerm ms (liftSticker φ (obliqueSticker ch x)) =
        liftSticker φ (obliqueSticker ch
          ((if ch then (passStep q w).2 else (passStep q w).1) x))) := by
  have hn : 1 ≤ n := by have := mem_interiorDepths.mp hi; omega
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    simp only [singlePairPassMoves, mem_append, mem_cons, not_mem_nil, or_false] at hm
    rcases hm with (hm | rfl | rfl | rfl) | hm
    · exact rowCodeMoves_qt i hi w m hm
    · left; rfl
    · cases (passInfo q).2 <;> simp [cSlMv, Move.IsQuarterTurn]
    · right; rfl
    · exact invWord_isQuarterTurn (rowCodeMoves_qt i hi w) m hm
  · simp only [singlePairPassMoves, length_append, List.length_cons, List.length_nil,
      invWord_length]
    have := rowCodeMoves_length_le i hi w
    omega
  · intro ch x
    let φ := pairEmbed i j hi hj hij
    let info := passInfo q
    let sp := tmplSpec info.1
    let rw6 : List (Move 6) := allRowFaces.flatMap fun f => expToQTMoves f.1 (rLay6 f.2) (w.fn f)
    have hrw : rcMvs i hi w = rw6.map (liftMove φ) := by
      have hlay : ∀ b : Bool, rLayN i hi b = φ.toFun (rLay6 b) := by
        intro b; cases b <;> rfl
      have hexp : ∀ (ax : Fin 3) (b : Bool) (e : Fin 4), expToQTMoves ax (rLayN i hi b) e =
            (expToQTMoves ax (rLay6 b) e).map (liftMove φ) := by
        intro ax b e; rw [hlay b]; fin_cases e <;> rfl
      simp [rcMvs, rw6, allRowFaces, map_append, hexp]
    have hinv_rw : invWord (rcMvs i hi w) = (invWord rw6).map (liftMove φ) := by
      rw [hrw]; simp only [invWord, List.map_reverse, map_map]; rfl
    let mid6 : List (Move 6) :=
      [⟨sp.1, 0, 0⟩, ⟨sp.1 + 1, cLay6 sp.2, if info.2 then 2 else 0⟩, ⟨sp.1, 0, 2⟩]
    have hmid : [oFcMv hn sp.1 false, cSlMv j hj (sp.1 + 1) sp.2 info.2,
        oFcMv hn sp.1 true] = mid6.map (liftMove φ) := by
      have hc : cLayN j hj sp.2 = φ.toFun (cLay6 sp.2) := by cases sp.2 <;> rfl
      have h0 : (⟨0, hn⟩ : Fin n) = φ.toFun 0 := rfl
      simp only [mid6, oFcMv, cSlMv, liftMove, map_cons, map_nil, hc, h0]
      cases info.2 <;> rfl
    have htot : singlePairPassMoves i j hi hj q w =
        (rw6 ++ mid6 ++ invWord rw6).map (liftMove φ) := by
      simp only [singlePairPassMoves, map_append]; rw [← hrw, ← hmid, ← hinv_rw]
    rw [htot, wordPerm_liftMove, wordPerm6_obliqueSticker]
    have hpair_app : ∀ l₁ l₂ : List (Move 6),
        pairPermOfWord6 (l₁ ++ l₂) = pairPermOfWord6 l₁ * pairPermOfWord6 l₂ := by
      intro l₁ l₂; simp [pairPermOfWord6, map_append, prod_append]
    have hpair_rw : pairPermOfWord6 rw6 = rowAct w := by
      have hone : ∀ (ax : Fin 3) (lay : Fin 6) (e : Fin 4),
          pairPermOfWord6 (expToQTMoves ax lay e) = pairSlice ax lay ^ e.val := by
        intro ax lay e
        fin_cases e <;> simp [expToQTMoves, pairPermOfWord6, pairSlice, sq]
      simp [rw6, allRowFaces, hpair_app, hone, rowAct]
    have h4 : ∀ (c : Bool) (ax : Fin 3) (lay : Fin 6), obSlice c ax lay ^ 4 = 1 := by
      intro c ax lay; apply Equiv.ext; intro y; apply obliqueSticker_injective c
      rw [← obSlice_pow_spec, qtPw4]; rfl
    have hinv3 : ∀ (ax : Fin 3) (lay : Fin 6), pairSlice ax lay ^ 3 = (pairSlice ax lay)⁻¹ := by
      intro ax lay
      apply mul_eq_one_iff_eq_inv.mp
      apply Prod.ext
      · change obSlice false ax lay * obSlice false ax lay ^ 3 = 1; rw [← pow_succ', h4]
      · change obSlice true ax lay * obSlice true ax lay ^ 3 = 1; rw [← pow_succ', h4]
    have hpair_inv : pairPermOfWord6 (invWord rw6) = (pairPermOfWord6 rw6)⁻¹ := by
      induction rw6 with
      | nil => simp [invWord, pairPermOfWord6]
      | cons m l ih =>
        have hrev : invWord (m :: l) = invWord l ++ [invMove m] := by simp [invWord]
        rw [hrev, hpair_app, ih]
        have hm : m.turns.rev.val + 1 + (m.turns.val + 1) = 4 := by
          have := m.turns.isLt; simp [Fin.val_rev]; omega
        have hmi : ∀ c : Bool, obSlice c m.axis m.layer ^ (m.turns.rev.val + 1) =
            (obSlice c m.axis m.layer ^ (m.turns.val + 1))⁻¹ := fun c =>
          mul_eq_one_iff_eq_inv.mp (by rw [← pow_add, hm, h4])
        have hsing : pairPermOfWord6 [invMove m] = (pairPermOfWord6 [m])⁻¹ := by
          simp only [pairPermOfWord6, invMove, map_cons, map_nil, prod_cons, prod_nil, mul_one]
          exact Prod.ext (hmi false) (hmi true)
        have hcons : m :: l = [m] ++ l := rfl
        rw [hsing, hcons, hpair_app, mul_inv_rev]
    have hpair_mid : pairPermOfWord6 mid6 = passBase q := by
      have h1 : pairPermOfWord6 mid6 = pairSlice sp.1 0 *
            (pairSlice (sp.1 + 1) (cLay6 sp.2) ^ (if info.2 then 3 else 1)) *
            (pairSlice sp.1 0 ^ 3) := by
        simp only [mid6, pairPermOfWord6, map_cons, map_nil, prod_cons, prod_nil, mul_one]
        dsimp only [info]
        cases (passInfo q).2 <;>
          (refine Prod.ext ?_ ?_ <;>
            simp only [↓reduceIte, Bool.false_eq_true, pairSlice, prod_fst_pow, prod_snd_pow,
              Prod.fst_mul, Prod.snd_mul, Fin.val_zero, Fin.val_two, zero_add, pow_one,
              mul_assoc])
      rw [h1, hinv3]
      change pairSlice sp.1 0 * (pairSlice (sp.1 + 1) (cLay6 sp.2) ^ (if info.2 then 3 else 1)) *
          (pairSlice sp.1 0)⁻¹ =
        if info.2 then (pairSlice sp.1 0 *
          pairSlice (sp.1 + 1) (cLay6 sp.2) * (pairSlice sp.1 0)⁻¹)⁻¹
        else pairSlice sp.1 0 * pairSlice (sp.1 + 1) (cLay6 sp.2) * (pairSlice sp.1 0)⁻¹
      cases info.2
      · simp
      · simp only [↓reduceIte, hinv3]; group
    have hpair_all : pairPermOfWord6 (rw6 ++ mid6 ++ invWord rw6) = passStep q w := by
      rw [hpair_app, hpair_app, hpair_inv, hpair_rw, hpair_mid]; rfl
    rw [hpair_all]

private lemma singlePair_mid_cancel {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (hj : j ∈ interiorDepths n)
    (ν : Fin 6) (s : StickerPosition n) :
    let sp := tmplSpec ν
    wordPerm [oFcMv hn sp.1 false, cSlMv j hj (sp.1 + 1) sp.2 false, oFcMv hn sp.1 true]
      (wordPerm [oFcMv hn sp.1 false, cSlMv j hj (sp.1 + 1) sp.2 true,
        oFcMv hn sp.1 true] s) = s := by
  intro sp
  have h13 : ∀ (ax : Fin 3) (lay : Fin n), movePerm ⟨ax, lay, 0⟩ * movePerm ⟨ax, lay, 2⟩ = 1 ∧
      movePerm ⟨ax, lay, 2⟩ * movePerm ⟨ax, lay, 0⟩ = 1 := fun ax lay =>
    ⟨by change qtPerm ax lay ^ 1 * qtPerm ax lay ^ 3 = 1; rw [← pow_add, qtPw4],
     by change qtPerm ax lay ^ 3 * qtPerm ax lay ^ 1 = 1; rw [← pow_add, qtPw4]⟩
  have e1 : movePerm (oFcMv hn sp.1 true) * movePerm (oFcMv hn sp.1 false) = 1 :=
    (h13 sp.1 ⟨0, hn⟩).2
  have e2 : movePerm (cSlMv j hj (sp.1 + 1) sp.2 false) *
      movePerm (cSlMv j hj (sp.1 + 1) sp.2 true) = 1 :=
    (h13 (sp.1 + 1) (cLayN j hj sp.2)).1
  have e3 : movePerm (oFcMv hn sp.1 false) * movePerm (oFcMv hn sp.1 true) = 1 :=
    (h13 sp.1 ⟨0, hn⟩).1
  rw [← mul_apply]
  simp only [wpCns, wpNil, mul_one]
  have h3 : movePerm (oFcMv hn sp.1 false) *
      (movePerm (cSlMv j hj (sp.1 + 1) sp.2 false) * movePerm (oFcMv hn sp.1 true)) *
      (movePerm (oFcMv hn sp.1 false) *
      (movePerm (cSlMv j hj (sp.1 + 1) sp.2 true) *
      movePerm (oFcMv hn sp.1 true))) = 1 := by
    calc _ = movePerm (oFcMv hn sp.1 false) *
          (movePerm (cSlMv j hj (sp.1 + 1) sp.2 false) *
          ((movePerm (oFcMv hn sp.1 true) * movePerm (oFcMv hn sp.1 false)) *
          movePerm (cSlMv j hj (sp.1 + 1) sp.2 true))) *
          movePerm (oFcMv hn sp.1 true) := by simp only [mul_assoc]
      _ = 1 := by rw [e1, one_mul, e2, mul_one, e3]
  rw [h3]; rfl

private lemma oFcCn {n : ℕ} (hn : 1 ≤ n) (ax : Fin 3) (t : StickerPosition n) :
    movePerm (oFcMv hn ax false) (movePerm (oFcMv hn ax true) t) = t := by
  have h : movePerm (oFcMv hn ax false) * movePerm (oFcMv hn ax true) = 1 := by
    simp only [movePerm, oFcMv, ← pow_add]; exact qtPw4 ax ⟨0, hn⟩
  exact congrFun (congrArg DFunLike.coe h) t

private lemma sPPnJ {n : ℕ} (hn : 1 ≤ n) (i j : ℕ)
    (hi : i ∈ interiorDepths n) (hj : j ∈ interiorDepths n)
    (q : Fin 12) (w : RowCode) (s : StickerPosition n)
    (hsj : ∀ a : Fin 3, sliceDepth (s.1 a) ≠ j) :
    wordPerm (singlePairPassMoves i j hi hj q w) s = s := by
  let info := passInfo q
  let sp := tmplSpec info.1
  let F := movePerm (oFcMv hn sp.1 false)
  let Finv := movePerm (oFcMv hn sp.1 true)
  set t := (wordPerm (rcMvs i hi w))⁻¹ s
  have ht1 : ∀ a, sliceDepth ((Finv t).1 a) ≠ j := fun a ha => by
    have h1 : ∃ b, sliceDepth ((wordPerm [oFcMv hn sp.1 true] t).1 b) = j := ⟨a, ha⟩
    rw [hasDepth_wordPerm] at h1
    have h2 : ∃ b, sliceDepth ((wordPerm (invWord (rcMvs i hi w)) s).1 b) = j := by
      rwa [wordPerm_invWord]
    rw [hasDepth_wordPerm] at h2; rcases h2 with ⟨b, hb⟩; exact hsj b hb
  have hc_fix : movePerm (cSlMv j hj (sp.1 + 1) sp.2 info.2) (Finv t) = Finv t := by
    have h1 := wordPerm_fix_of_no_depth [cSlMv j hj (sp.1 + 1) sp.2 info.2] (Finv t)
      fun m hm a => by
        rcases mem_singleton.mp hm with rfl
        dsimp only [cSlMv]; rw [cLNDp j hj sp.2]; exact ht1 a
    simpa [wordPerm] using h1
  have hff : F (Finv t) = t := oFcCn hn sp.1 t
  simp only [singlePairPassMoves, wordPerm_append, wordPerm_invWord, wpCns, wpNil,
    mul_one, mul_apply]
  change wordPerm (rcMvs i hi w) (F (movePerm _ (Finv t))) = s
  rw [hc_fix, hff]; exact perm_apply_inv _ s

private lemma sPPnI {n : ℕ} (hn : 1 ≤ n) (i j : ℕ)
    (hi : i ∈ interiorDepths n) (hj : j ∈ interiorDepths n)
    (q : Fin 12) (w : RowCode) (s : StickerPosition n)
    (hsi : ∀ a : Fin 3, sliceDepth (s.1 a) ≠ i) :
    wordPerm (singlePairPassMoves i j hi hj q w) s =
      wordPerm [oFcMv hn (tmplSpec (passInfo q).1).1 false,
        cSlMv j hj ((tmplSpec (passInfo q).1).1 + 1) (tmplSpec (passInfo q).1).2
          (passInfo q).2,
        oFcMv hn (tmplSpec (passInfo q).1).1 true] s := by
  have hinv_fix : wordPerm (invWord (rcMvs i hi w)) s = s :=
    wordPerm_fix_of_no_depth _ s fun m hm a => by
      simp only [invWord, List.mem_reverse, mem_map] at hm
      rcases hm with ⟨m', hm', rfl⟩
      change sliceDepth (s.1 a) ≠ sliceDepth m'.layer
      rw [rowCodeMoves_depth i hi w m' hm']; exact hsi a
  let mid := [oFcMv hn (tmplSpec (passInfo q).1).1 false,
    cSlMv j hj ((tmplSpec (passInfo q).1).1 + 1) (tmplSpec (passInfo q).1).2
      (passInfo q).2,
    oFcMv hn (tmplSpec (passInfo q).1).1 true]
  have hs'i : ∀ a, sliceDepth ((wordPerm mid s).1 a) ≠ i := fun a ha => by
    have : ∃ b, sliceDepth ((wordPerm mid s).1 b) = i := ⟨a, ha⟩
    rw [hasDepth_wordPerm] at this; rcases this with ⟨b, hb⟩; exact hsi b hb
  have hrw_fix : wordPerm (rcMvs i hi w) (wordPerm mid s) = wordPerm mid s :=
    wordPerm_fix_of_no_depth _ _ fun m hm a => by
      rw [rowCodeMoves_depth i hi w m hm]; exact hs'i a
  simp only [singlePairPassMoves, wordPerm_append, mul_apply, hinv_fix]
  exact hrw_fix

private lemma exists_single_pair_qt_solver :
    ∃ C_pair : ℕ, ∀ (n : ℕ) (i j : ℕ) (hi : i ∈ interiorDepths n)
      (hj : j ∈ interiorDepths n) (hij : i ≠ j) (g : G0),
      ∃ sol : List (Move n), (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ C_pair ∧
        (∀ (ch : Bool) (x : ObliqueIdx),
          wordPerm sol (liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch x)) =
            liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch
              ((if ch then g.1.2 else g.1.1) x))) ∧
        (∀ s : StickerPosition n,
          ¬ ((∃ a, sliceDepth (s.1 a) = i) ∧ (∃ a, sliceDepth (s.1 a) = j)) →
          wordPerm sol s = s) := by
  rcases exists_diameter_multiBlockG0 with ⟨D₀, _, hD₀⟩
  refine ⟨12 * 27 * D₀, fun n i j hi hj hij g => ?_⟩
  rcases hD₀ g with ⟨u, rfl⟩
  have hn : 1 ≤ n := by have := mem_interiorDepths.mp hi; omega
  let blockMoves : (Fin 12 → RowCode) → List (Move n) := fun v =>
    (finRange 12).flatMap fun q => singlePairPassMoves i j hi hj q (v q)
  let sol : List (Move n) := (finRange D₀).flatMap fun d => blockMoves (u d)
  have hpass_no_j := sPPnJ hn i j hi hj
  have hpass_no_i := sPPnI hn i j hi hj
  have hblk_out : ∀ (v : Fin 12 → RowCode) (s : StickerPosition n),
      ¬ ((∃ a, sliceDepth (s.1 a) = i) ∧ (∃ a, sliceDepth (s.1 a) = j)) →
      wordPerm (blockMoves v) s = s := by
    intro v s hs
    by_cases hsi : ∃ a, sliceDepth (s.1 a) = i
    · have hsj : ∀ a, sliceDepth (s.1 a) ≠ j := fun a ha => hs ⟨hsi, a, ha⟩
      suffices ∀ L : List (Fin 12),
          wordPerm (L.flatMap fun q => singlePairPassMoves i j hi hj q (v q)) s = s from
        this (finRange 12)
      intro L
      induction L with
      | nil => rfl
      | cons q L ih =>
        rw [flatMap_cons, wordPerm_append, mul_apply, ih, hpass_no_j q (v q) s hsj]
    · have hsi' : ∀ a, sliceDepth (s.1 a) ≠ i := fun a ha => hsi ⟨a, ha⟩
      have hpair : ∀ (q0 q1 : Fin 12) (ν : Fin 6),
          q0 = ⟨2 * ν.val, by omega⟩ → q1 = ⟨2 * ν.val + 1, by omega⟩ →
          ∀ (t : StickerPosition n), (∀ a, sliceDepth (t.1 a) ≠ i) →
          wordPerm (singlePairPassMoves i j hi hj q0 (v q0))
            (wordPerm (singlePairPassMoves i j hi hj q1 (v q1)) t) = t := by
        rintro _ _ ν rfl rfl t hti
        have hti2 : ∀ a, sliceDepth
            ((wordPerm (singlePairPassMoves i j hi hj ⟨2 * ν.val + 1, by omega⟩
              (v ⟨2 * ν.val + 1, by omega⟩)) t).1 a) ≠ i := fun a ha => by
          have : ∃ b, sliceDepth ((wordPerm _ t).1 b) = i := ⟨a, ha⟩
          rw [hasDepth_wordPerm] at this; rcases this with ⟨b, hb⟩; exact hti b hb
        rw [hpass_no_i _ _ _ hti2, hpass_no_i _ _ _ hti, (pInfP ν).1, (pInfP ν).2]
        exact singlePair_mid_cancel hn j hj ν t
      have h12 : finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
      simp only [blockMoves, h12, flatMap_cons, flatMap_nil, List.append_nil,
        wordPerm_append, mul_apply]
      rw [hpair 10 11 5 rfl rfl _ hsi', hpair 8 9 4 rfl rfl _ hsi', hpair 6 7 3 rfl rfl _ hsi',
        hpair 4 5 2 rfl rfl _ hsi', hpair 2 3 1 rfl rfl _ hsi', hpair 0 1 0 rfl rfl _ hsi']
  have hblk_in : ∀ (v : Fin 12 → RowCode) (ch : Bool) (x : ObliqueIdx),
      wordPerm (blockMoves v) (liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch x)) =
        liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch
          ((if ch then (blockG0 v).1.2 else (blockG0 v).1.1) x)) := by
    intro v ch x
    suffices ∀ L : List (Fin 12),
        wordPerm (L.flatMap fun q => singlePairPassMoves i j hi hj q (v q))
          (liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch x)) =
        liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch
          ((if ch then ((L.map fun q => passStep q (v q)).prod).2
            else ((L.map fun q => passStep q (v q)).prod).1) x)) from
      this (finRange 12)
    intro L
    induction L generalizing x with
    | nil => cases ch <;> rfl
    | cons q L ih =>
      rw [flatMap_cons, wordPerm_append, mul_apply, ih, (sPPSp i j hi hj hij q (v q)).2.2]
      cases ch <;> simp
  refine ⟨sol, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases mem_flatMap.mp hm with ⟨d, _, hm⟩
    rcases mem_flatMap.mp hm with ⟨q, _, hm⟩
    exact (sPPSp i j hi hj hij q (u d q)).1 m hm
  · have hbl : ∀ v : Fin 12 → RowCode, (blockMoves v).length ≤ 12 * 27 := fun v => by
      have : ∀ L : List (Fin 12),
          (L.flatMap fun q => singlePairPassMoves i j hi hj q (v q)).length ≤ L.length * 27 := by
        intro L
        induction L with
        | nil => simp
        | cons q L ih =>
          simp only [flatMap_cons, length_append, List.length_cons]
          have := (sPPSp i j hi hj hij q (v q)).2.1
          have hr : (L.length + 1) * 27 = 27 + L.length * 27 := by ring
          omega
      have h12 := this (finRange 12); rwa [length_finRange] at h12
    have hdl : ∀ L : List (Fin D₀),
        (L.flatMap fun d => blockMoves (u d)).length ≤ 12 * 27 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons d L ih =>
        simp only [flatMap_cons, length_append, List.length_cons]
        have := hbl (u d)
        have hr : 12 * 27 * (L.length + 1) = 12 * 27 + 12 * 27 * L.length := by ring
        omega
    simpa [sol] using hdl (finRange D₀)
  · intro ch x
    suffices ∀ L : List (Fin D₀), wordPerm (L.flatMap fun d => blockMoves (u d))
          (liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch x)) =
        liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch
          ((if ch then ((L.map fun d => blockG0 (u d)).prod).1.2
            else ((L.map fun d => blockG0 (u d)).prod).1.1) x)) from
      this (finRange D₀)
    intro L
    induction L generalizing x with
    | nil => cases ch <;> rfl
    | cons d L ih =>
      have hmg : ∀ (g₁ g₂ : G0) (c : Bool) (y : ObliqueIdx),
          (if c then g₁.1.2 else g₁.1.1) ((if c then g₂.1.2 else g₂.1.1) y) =
            (if c then (g₁ * g₂).1.2 else (g₁ * g₂).1.1) y := fun _ _ c _ => by cases c <;> rfl
      rw [flatMap_cons, wordPerm_append, mul_apply, ih, hblk_in, map_cons, prod_cons, hmg]
  · intro s hs
    suffices ∀ L : List (Fin D₀),
        wordPerm (L.flatMap fun d => blockMoves (u d)) s = s from this (finRange D₀)
    intro L
    induction L with
    | nil => rfl
    | cons d L ih =>
      rw [flatMap_cons, wordPerm_append, mul_apply, ih, hblk_out _ s hs]

/-! ### Exact Counting Lower Bounds for `diameter` and `supercubeDiameter` -/

private lemma card_move (n : ℕ) : card (Move n) = 9 * n := by
  have he : Move n ≃ Fin 3 × Fin n × Fin 3 :=
    { toFun := fun m => (m.axis, m.layer, m.turns)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [card_congr he]; simp; ring

private lemma card_words_le (n D : ℕ) (hn : 1 ≤ n) :
    card (Σ d : Fin (D + 1), Fin d.val → Move n) ≤ (D + 1) * (9 * n) ^ D := by
  rw [Fintype.card_sigma]
  calc ∑ d : Fin (D + 1), card (Fin d.val → Move n)
      = ∑ d : Fin (D + 1), (9 * n) ^ d.val := by
          refine sum_congr rfl fun d _ => ?_
          rw [Fintype.card_fun, card_move, card_fin]
    _ ≤ ∑ _d : Fin (D + 1), (9 * n) ^ D := sum_le_sum fun d _ =>
            Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp d.isLt)
    _ = (D + 1) * (9 * n) ^ D := by simp

private def upperPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((interiorDepths n) ×ˢ (interiorDepths n)).filter fun p => p.1 < p.2

private lemma two_mul_card_upperPairs (n : ℕ) :
    2 * (upperPairs n).card = (n / 2 - 1) * (n / 2 - 2) := by
  let I := interiorDepths n
  let off := (I ×ˢ I).filter fun p => p.1 ≠ p.2
  have hpart : off = upperPairs n ∪ ((I ×ˢ I).filter fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [off, upperPairs, mem_union, mem_filter, mem_product]
    exact ⟨fun ⟨h, hne⟩ => (lt_or_gt_of_ne hne).imp (fun hl => ⟨h, hl⟩) (fun hg => ⟨h, hg⟩),
      fun h => h.elim (fun ⟨h, hl⟩ => ⟨h, ne_of_lt hl⟩) (fun ⟨h, hg⟩ => ⟨h, (ne_of_lt hg).symm⟩)⟩
  have hdisj : Disjoint (upperPairs n) ((I ×ˢ I).filter fun p => p.2 < p.1) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ h1 h2
    exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hswap : ((I ×ˢ I).filter fun p => p.2 < p.1).card = (upperPairs n).card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [upperPairs, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩
      simp only [upperPairs, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  have hoff : off.card + I.card = I.card * I.card := by
    have hdiag : ((I ×ˢ I).filter fun p => p.1 = p.2).card = I.card := by
      refine card_bij (fun p _ => p.1) (fun p hp => (mem_product.mp
        (mem_filter.mp hp).1).1) ?_ ?_
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
        simp only [mem_filter] at h₁ h₂; dsimp only at h
        exact Prod.ext h (h₁.2.symm.trans (h.trans h₂.2))
      · intro a ha; exact ⟨(a, a), mem_filter.mpr
          ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
    have hsum := card_filter_add_card_filter_not (s := I ×ˢ I) (p := fun p => p.1 = p.2)
    rw [hdiag, card_product] at hsum
    change I.card + off.card = I.card * I.card at hsum
    omega
  have h2 : off.card = 2 * (upperPairs n).card := by
    rw [hpart, card_union_of_disjoint hdisj, hswap]; ring
  rw [h2, card_interiorDepths] at hoff
  rw [show n / 2 - 2 = (n / 2 - 1) - 1 by omega]
  generalize n / 2 - 1 = m at hoff ⊢
  cases m with
  | zero => omega
  | succ k =>
    have hk : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    have hs : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hs]; rw [hk] at hoff; omega

private lemma pStDp {n i j : ℕ} (hi : i ∈ interiorDepths n)
    (hj : j ∈ interiorDepths n) (hij : i ≠ j) (ch : Bool) (x : ObliqueIdx) (d : ℕ)
    (hd : ∃ a : Fin 3, sliceDepth
      ((liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch x)).1 a) = d) :
    d = 0 ∨ d = i ∨ d = j := by
  rcases hd with ⟨a, ha⟩
  rcases x with ⟨⟨ax, fb⟩, r⟩
  have hi' := mem_interiorDepths.mp hi
  have hj' := mem_interiorDepths.mp hj
  have hd6 : ∀ y : Fin 6, sliceDepth ((pairEmbed i j hi hj hij).toFun y) =
      if y = 0 ∨ y = 5 then 0 else if y = 1 ∨ y = 4 then i else j := by
    intro y; fin_cases y <;> simp [pairEmbed, sliceDepth, Fin.val_rev] <;> omega
  rw [← ha]
  simp only [liftSticker, Function.comp_apply, obliqueSticker]
  fin_cases ax <;> fin_cases a <;> cases fb <;> cases ch <;> fin_cases r <;>
    simp [rotPair6, hd6]

private lemma direct_product_G0_realization (n : ℕ)
    (assign : {p : ℕ × ℕ // p ∈ upperPairs n} → G0) :
    ∃ ms : List (Move n), ∀ (p : {p // p ∈ upperPairs n}) (ch : Bool) (x : ObliqueIdx),
      let hp := mem_filter.mp p.2
      let hi := (mem_product.mp hp.1).1
      let hj := (mem_product.mp hp.1).2
      wordPerm ms (liftSticker (pairEmbed p.1.1 p.1.2 hi hj (ne_of_lt hp.2))
          (obliqueSticker ch x)) =
        liftSticker (pairEmbed p.1.1 p.1.2 hi hj (ne_of_lt hp.2))
          (obliqueSticker ch ((if ch then (assign p).1.2 else (assign p).1.1) x)) := by
  classical
  rcases exists_single_pair_qt_solver with ⟨_, hsol⟩
  suffices ∀ (S : Finset {p // p ∈ upperPairs n}),
      ∃ ms : List (Move n), ∀ (p : {p // p ∈ upperPairs n}) (ch : Bool) (x : ObliqueIdx),
        let hp := mem_filter.mp p.2
        let hi := (mem_product.mp hp.1).1
        let hj := (mem_product.mp hp.1).2
        wordPerm ms (liftSticker (pairEmbed p.1.1 p.1.2 hi hj (ne_of_lt hp.2))
            (obliqueSticker ch x)) =
          if p ∈ S then
            liftSticker (pairEmbed p.1.1 p.1.2 hi hj (ne_of_lt hp.2))
              (obliqueSticker ch ((if ch then (assign p).1.2 else (assign p).1.1) x))
          else
            liftSticker (pairEmbed p.1.1 p.1.2 hi hj (ne_of_lt hp.2)) (obliqueSticker ch x) by
    rcases this univ with ⟨ms, hms⟩
    exact ⟨ms, fun p ch x => by simpa using hms p ch x⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], fun _ _ _ => rfl⟩
  | @insert q S hqS ih =>
    rcases ih with ⟨msS, hmsS⟩
    have hqp := mem_filter.mp q.2
    have hqi := (mem_product.mp hqp.1).1
    have hqj := (mem_product.mp hqp.1).2
    rcases hsol n q.1.1 q.1.2 hqi hqj (ne_of_lt hqp.2) (assign q) with
      ⟨msq, _, _, hq_in, hq_out⟩
    refine ⟨msS ++ msq, fun p ch x => ?_⟩
    dsimp only
    rw [wordPerm_append, mul_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [mem_insert_self, ↓reduceIte]
      rw [hq_in]
      simpa [hqS] using hmsS p ch _
    · have hp := mem_filter.mp p.2
      have hpi := (mem_product.mp hp.1).1
      have hpj := (mem_product.mp hp.1).2
      have hfix : wordPerm msq
          (liftSticker (pairEmbed p.1.1 p.1.2 hpi hpj (ne_of_lt hp.2))
            (obliqueSticker ch x)) =
          liftSticker (pairEmbed p.1.1 p.1.2 hpi hpj (ne_of_lt hp.2))
            (obliqueSticker ch x) := by
        apply hq_out
        rintro ⟨h1, h2⟩
        have d1 := pStDp hpi hpj (ne_of_lt hp.2) ch x q.1.1 h1
        have d2 := pStDp hpi hpj (ne_of_lt hp.2) ch x q.1.2 h2
        have := (mem_interiorDepths.mp hqi).1
        have := (mem_interiorDepths.mp hqj).1
        exact hpq (Subtype.ext (Prod.ext (by omega) (by omega)))
      rw [hfix]
      simpa only [Finset.mem_insert, hpq, false_or] using hmsS p ch x

private lemma diameter_card_ineq (n : ℕ) (hn : 6 ≤ n) :
    (card BalancedCol) ^ ((n / 2 - 1) * (n / 2 - 2)) ≤
      720 * (diameter n + 1) * (9 * n) ^ (diameter n) := by
  classical
  rw [← two_mul_card_upperPairs]
  let Ω := {p : ℕ × ℕ // p ∈ upperPairs n} → BalancedCol × BalancedCol
  have hcardΩ : card Ω = (card BalancedCol) ^ (2 * (upperPairs n).card) := by
    rw [card_pi, prod_const, card_univ, card_coe, card_prod, ← sq, ← pow_mul, mul_comm]
  choose repE hsignE hactE using exists_even_perm_of_balanced
  let toG0 : BalancedCol × BalancedCol → G0 := fun ⟨c₁, c₂⟩ =>
    ⟨((repE c₁)⁻¹, (repE c₂)⁻¹), by simp [map_inv, hsignE], by simp [map_inv, hsignE]⟩
  choose wordOf hwordOf using fun ω : Ω =>
    direct_product_G0_realization n (fun p => toG0 (ω p))
  let colOf : Ω → Coloring n := fun ω => (wordOf ω).foldl applyMove (solvedColoring n)
  have hcol_inj : Function.Injective colOf := by
    intro ω₁ ω₂ h
    funext p
    have hp := mem_filter.mp p.2
    have hi := (mem_product.mp hp.1).1
    have hj := (mem_product.mp hp.1).2
    let φ := pairEmbed p.1.1 p.1.2 hi hj (ne_of_lt hp.2)
    have hside : ∀ ch : Bool, (if ch then (ω₁ p).2 else (ω₁ p).1) =
        (if ch then (ω₂ p).2 else (ω₂ p).1) := by
      intro ch; apply Subtype.ext; funext x
      have hev := congrFun h (liftSticker φ (obliqueSticker ch x))
      have hev' : ∀ ω : Ω, colOf ω (liftSticker φ (obliqueSticker ch x)) =
          some ((if ch then (ω p).2 else (ω p).1).1 x) := by
        intro ω
        simp only [colOf, foldl_applyMove, Function.comp_apply]
        rw [hwordOf ω p ch x]
        have hext : IsExterior (liftSticker φ
            (obliqueSticker ch ((if ch then (toG0 (ω p)).1.2 else (toG0 (ω p)).1.1) x))) :=
          (liftSticker_isExterior φ _).mpr (obliqueSticker_isExterior ch _)
        rw [solvedColoring_eq, if_pos hext]
        congr 1
        cases ch
        · have hc := congrFun (congrArg Subtype.val (hactE (ω p).1)) x
          simpa [permActBal, solvedBal, toG0, liftSticker, obliqueSticker] using hc
        · have hc := congrFun (congrArg Subtype.val (hactE (ω p).2)) x
          simpa [permActBal, solvedBal, toG0, liftSticker, obliqueSticker] using hc
      rw [hev' ω₁, hev' ω₂] at hev
      exact Option.some.inj hev
    exact Prod.ext (hside false) (hside true)
  have hbdd : BddAbove {d : ℕ | ∃ ms : List (Move n),
      solveDistance (ms.foldl applyMove (solvedColoring n)) = d} := by
    rcases exists_qt_word_bound n with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro d ⟨ms, rfl⟩
    rcases hC (invWord ms) with ⟨sol, _, hlen, hperm⟩
    refine le_trans (Nat.sInf_le ⟨sol, rfl, Equiv.refl Face, fun s => ?_⟩) hlen
    simp only [foldl_applyMove, Function.comp_apply, hperm, wordPerm_invWord, perm_apply_inv]
    cases solvedColoring n s <;> rfl
  let D := diameter n
  let W := Perm Face × (Σ d : Fin (D + 1), Fin d.val → Move n)
  have hreach : ∀ ω : Ω, ∃ w : W,
      colOf ω = (List.ofFn w.2.2).foldl applyMove (fun s => (solvedColoring n s).map w.1) := by
    intro ω
    have hsd : solveDistance (colOf ω) ≤ D := le_csSup hbdd ⟨wordOf ω, rfl⟩
    have hne : {d : ℕ | ∃ moves : List (Move n), moves.length = d ∧
        IsSolved (moves.foldl applyMove (colOf ω))}.Nonempty :=
      ⟨(invWord (wordOf ω)).length, invWord (wordOf ω), rfl, Equiv.refl Face, fun s => by
        simp only [colOf, foldl_applyMove, Function.comp_apply, wordPerm_invWord, perm_apply_inv]
        cases solvedColoring n s <;> rfl⟩
    rcases Nat.sInf_mem hne with ⟨sol, hlen, colors, hsol⟩
    have hsol_le : sol.length ≤ D := hlen.symm ▸ hsd
    let rev := invWord sol
    have hrl : rev.length < D + 1 := by rw [invWord_length]; omega
    refine ⟨(colors, ⟨⟨rev.length, hrl⟩, rev.get⟩), ?_⟩
    rw [List.ofFn_get]; funext s
    have hs := hsol (wordPerm rev s)
    simpa [foldl_applyMove, Function.comp_apply, rev, wordPerm_invWord] using hs
  choose wit hwit using hreach
  have hwit_inj : Function.Injective wit := fun ω₁ ω₂ h =>
    hcol_inj ((hwit ω₁).trans (h ▸ (hwit ω₂).symm))
  have hcardW : card W ≤ 720 * (D + 1) * (9 * n) ^ D := by
    have hpf : card (Perm Face) = 720 := by
      rw [Fintype.card_perm, card_face]; norm_num
    rw [card_prod, hpf, mul_assoc]
    exact mul_le_mul_left 720 (card_words_le n D (by omega))
  rw [← hcardΩ]
  exact le_trans (Fintype.card_le_of_injective wit hwit_inj) hcardW

private lemma supercubeDiameter_card_ineq (n : ℕ) (hn : 6 ≤ n) :
    (factorial 24 / 2) ^ ((n / 2 - 1) * (n / 2 - 2)) ≤
      1 * (supercubeDiameter n + 1) * (9 * n) ^ (supercubeDiameter n) := by
  classical
  rw [one_mul, ← two_mul_card_upperPairs, pow_mul, ← card_G0]
  let Ω := {p : ℕ × ℕ // p ∈ upperPairs n} → G0
  have hcardΩ : card Ω = (card G0) ^ (upperPairs n).card := by
    rw [card_pi, prod_const, card_univ, card_coe]
  choose wordOf hwordOf using direct_product_G0_realization n
  have hbdd : BddAbove {d : ℕ | ∃ ms : List (Move n),
      supercubeSolveDistance (ms.foldl applyPermMove id) = d} := by
    rcases exists_qt_word_bound n with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro d ⟨ms, rfl⟩
    rcases hC (invWord ms) with ⟨sol, _, hlen, hperm⟩
    refine le_trans (Nat.sInf_le ⟨sol, rfl, fun s _ => ?_⟩) hlen
    simp [foldl_applyPermMove, hperm, wordPerm_invWord]
  let D := supercubeDiameter n
  let W := Σ d : Fin (D + 1), Fin d.val → Move n
  have hreach : ∀ ω : Ω, ∃ w : W, ∀ s : StickerPosition n, IsExterior s →
      wordPerm (wordOf ω) s = wordPerm (List.ofFn w.2) s := by
    intro ω
    have hle : supercubeSolveDistance ((wordOf ω).foldl applyPermMove id) ≤ D :=
      le_csSup hbdd ⟨wordOf ω, rfl⟩
    have hne : {d : ℕ | ∃ ms : List (Move n), ms.length = d ∧
        IsSupercubeSolved (ms.foldl applyPermMove ((wordOf ω).foldl applyPermMove id))}.Nonempty :=
      ⟨(invWord (wordOf ω)).length, invWord (wordOf ω), rfl, fun s _ => by
        simp [foldl_applyPermMove, wordPerm_invWord]⟩
    rcases Nat.sInf_mem hne with ⟨sol, hlen, hsol⟩
    have hsol_le : sol.length ≤ D := hlen.symm ▸ hle
    let rev := invWord sol
    have hrl : rev.length < D + 1 := by rw [invWord_length]; omega
    refine ⟨⟨⟨rev.length, hrl⟩, rev.get⟩, fun s hs => ?_⟩
    rw [List.ofFn_get]
    have := hsol (wordPerm rev s) ((isExterior_wordPerm rev s).mpr hs)
    simpa [foldl_applyPermMove, rev, wordPerm_invWord] using this
  choose wit hwit using hreach
  have hwit_inj : Function.Injective wit := by
    intro ω₁ ω₂ h; funext p
    have hp := mem_filter.mp p.2
    have hi := (mem_product.mp hp.1).1
    have hj := (mem_product.mp hp.1).2
    let φ := pairEmbed p.1.1 p.1.2 hi hj (ne_of_lt hp.2)
    apply Subtype.ext
    have hside : ∀ ch : Bool,
        (if ch then (ω₁ p).1.2 else (ω₁ p).1.1) = (if ch then (ω₂ p).1.2 else (ω₂ p).1.1) := by
      intro ch; apply Equiv.ext; intro x
      have hext : IsExterior (liftSticker φ (obliqueSticker ch x)) :=
        (liftSticker_isExterior φ _).mpr (obliqueSticker_isExterior ch _)
      have he := (hwit ω₁ _ hext).trans (h ▸ (hwit ω₂ _ hext).symm)
      rw [hwordOf ω₁ p ch x, hwordOf ω₂ p ch x] at he
      exact obliqueSticker_injective ch (liftSticker_injective φ he)
    exact Prod.ext (hside false) (hside true)
  rw [← hcardΩ]
  exact le_trans (Fintype.card_le_of_injective wit hwit_inj) (card_words_le n D (by omega))

private lemma asymptotic_lower_from_card (f : ℕ → ℕ) (K C₀ : ℕ)
    (hK : 2 ≤ K) (hC₀ : 1 ≤ C₀)
    (hineq : ∀ n : ℕ, 6 ≤ n → K ^ ((n / 2 - 1) * (n / 2 - 2)) ≤ C₀ * (f n + 1) * (9 * n) ^ (f n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (K : ℝ) / 4 - ε < (f n : ℝ) * Real.log n / (n : ℝ) ^ 2 := by
  intro ε hε
  have hlogK : 0 < Real.log (K : ℝ) := log_pos (by exact_mod_cast hK)
  have hlog_ineq : ∀ n : ℕ, 6 ≤ n →
      (((n / 2 - 1) * (n / 2 - 2) : ℕ) : ℝ) * Real.log (K : ℝ) - Real.log (C₀ : ℝ) ≤
        (f n : ℝ) * (1 + Real.log 9 + Real.log (n : ℝ)) := by
    intro n hn
    have hcast : ((K : ℝ) ^ ((n / 2 - 1) * (n / 2 - 2))) ≤
        (C₀ : ℝ) * ((f n : ℝ) + 1) * (9 * (n : ℝ)) ^ (f n) := by exact_mod_cast hineq n hn
    have hpos : 0 < (K : ℝ) ^ ((n / 2 - 1) * (n / 2 - 2)) := pow_pos (by positivity) _
    have hlg := log_le_log hpos hcast
    have hCpos : (0 : ℝ) < C₀ := by exact_mod_cast hC₀
    have hfpos : (0 : ℝ) < (f n : ℝ) + 1 := by positivity
    have hnpos : (0 : ℝ) < n := by positivity
    have h9npos : (0 : ℝ) < 9 * (n : ℝ) := by positivity
    rw [log_pow, log_mul (mul_ne_zero (ne_of_gt hCpos) (ne_of_gt hfpos))
      (ne_of_gt (pow_pos h9npos _)), log_mul (ne_of_gt hCpos) (ne_of_gt hfpos),
      log_pow, log_mul (by norm_num) (ne_of_gt hnpos)] at hlg
    have hfp1 : Real.log ((f n : ℝ) + 1) ≤ (f n : ℝ) :=
      le_trans (log_le_log hfpos (add_one_le_exp (f n : ℝ))) (le_of_eq (log_exp _))
    linarith
  let δ : ℝ := min (1 / 4) (ε / (2 * Real.log (K : ℝ)))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hA : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → (1 - δ) * (Real.log (K : ℝ) / 4) ≤
        ((((n / 2 - 1) * (n / 2 - 2) : ℕ) : ℝ) * Real.log (K : ℝ) - Real.log (C₀ : ℝ)) /
          (n : ℝ) ^ 2 := by
    let B : ℝ := 3 * Real.log (K : ℝ) + Real.log (C₀ : ℝ) + 1
    refine ⟨max 10 (⌈4 * B / (δ * Real.log (K : ℝ))⌉₊ + 1), fun n hn => ?_⟩
    have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
    have hnB : 4 * B / (δ * Real.log (K : ℝ)) < (n : ℝ) := lt_of_le_of_lt (le_ceil _)
        (by exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hn))
    have hnpos : (0 : ℝ) < n := by positivity
    have hP : (n : ℝ) ^ 2 / 4 - 3 * (n : ℝ) ≤ (((n / 2 - 1) * (n / 2 - 2) : ℕ) : ℝ) := by
      have hm1 : (n : ℝ) / 2 - 2 ≤ ((n / 2 - 1 : ℕ) : ℝ) := by
        have h2 : ((n - 4 : ℕ) : ℝ) ≤ ((2 * (n / 2 - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
        rw [cast_sub (by omega), cast_mul] at h2; push_cast at h2; linarith
      have hm2 : (n : ℝ) / 2 - 3 ≤ ((n / 2 - 2 : ℕ) : ℝ) := by
        have h2 : ((n - 6 : ℕ) : ℝ) ≤ ((2 * (n / 2 - 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
        rw [cast_sub (by omega), cast_mul] at h2; push_cast at h2; linarith
      have hn10r : (10 : ℝ) ≤ n := by exact_mod_cast hn10
      have hmul := mul_le_mul hm1 hm2 (by linarith) (by positivity)
      rw [cast_mul]; nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos hnpos)]
    have hBn : B < δ * (Real.log (K : ℝ) / 4) * (n : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hδpos hlogK)).mp hnB; linarith
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlc : 0 ≤ Real.log (C₀ : ℝ) := log_nonneg (by exact_mod_cast hC₀)
    have hmulP := mul_le_mul_of_nonneg_right hP (le_of_lt hlogK)
    have hmulB := mul_lt_mul_of_pos_right hBn hnpos
    have hlc_n := le_mul_of_one_le_right hlc h1n
    have hstep : 3 * (n : ℝ) * Real.log (K : ℝ) + Real.log (C₀ : ℝ) ≤ B * (n : ℝ) := by
      simp only [B]; nlinarith
    nlinarith
  have hB : ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n →
      1 - δ ≤ Real.log (n : ℝ) / (1 + Real.log 9 + Real.log (n : ℝ)) := by
    let A : ℝ := (1 + Real.log 9) / δ
    refine ⟨max 6 (⌈exp A⌉₊ + 1), fun n hn => ?_⟩
    have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
    have hexp : exp A < (n : ℝ) := lt_of_le_of_lt (le_ceil _)
      (by exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hn))
    have hlg : A < Real.log (n : ℝ) := by
      rw [← log_exp A]; exact Real.log_lt_log (exp_pos A) hexp
    have hl9 : 0 < Real.log 9 := log_pos (by norm_num)
    have hln : 0 < Real.log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [le_div_iff₀ (by linarith)]
    have := (div_lt_iff₀ hδpos).mp hlg
    nlinarith
  rcases hA with ⟨N₁, hN₁⟩
  rcases hB with ⟨N₂, hN₂⟩
  refine ⟨max 6 (max N₁ N₂), fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hln : 0 < Real.log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
  have hl9 : 0 < Real.log 9 := log_pos (by norm_num)
  have hden : 0 < 1 + Real.log 9 + Real.log (n : ℝ) := by linarith
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hfn : ((((n / 2 - 1) * (n / 2 - 2) : ℕ) : ℝ) * Real.log (K : ℝ) - Real.log (C₀ : ℝ)) /
      (n : ℝ) ^ 2 * (Real.log (n : ℝ) / (1 + Real.log 9 + Real.log (n : ℝ))) ≤
      (f n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
    rw [div_mul_div_comm]
    calc _ ≤ (f n : ℝ) * (1 + Real.log 9 + Real.log (n : ℝ)) * Real.log (n : ℝ) /
            ((n : ℝ) ^ 2 * (1 + Real.log 9 + Real.log (n : ℝ))) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hlog_ineq n hn6) (le_of_lt hln)) (by positivity)
      _ = (f n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
          field_simp [ne_of_gt hden, ne_of_gt hnpos]
  have hprod : (1 - δ) * (Real.log (K : ℝ) / 4) * (1 - δ) ≤
      (f n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
    (by
      have h4 : δ ≤ 1 / 4 := min_le_left _ _
      have h1d : 0 ≤ 1 - δ := by linarith
      have ha2 : 0 ≤ ((((n / 2 - 1) * (n / 2 - 2) : ℕ) : ℝ) * Real.log (K : ℝ) -
          Real.log (C₀ : ℝ)) / (n : ℝ) ^ 2 :=
        le_trans (mul_nonneg h1d (div_nonneg (le_of_lt hlogK) (by norm_num))) (hN₁ n hn1)
      exact le_trans (mul_le_mul (hN₁ n hn1) (hN₂ n hn2) h1d ha2) hfn)
  have hδε : δ * Real.log (K : ℝ) ≤ ε / 2 :=
    calc δ * Real.log (K : ℝ)
        ≤ ε / (2 * Real.log (K : ℝ)) * Real.log (K : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogK)
      _ = ε / 2 := by field_simp [ne_of_gt hlogK]
  have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδpos
  have hstrict : Real.log (K : ℝ) / 4 - ε < (1 - δ) * (Real.log (K : ℝ) / 4) * (1 - δ) := by
    nlinarith
  exact lt_of_lt_of_le hstrict hprod


/-! ## Section 5. Finite Doeblin Minorization and Coupled Paley-Zygmund Covering Codes -/

private def IsDoublyStochastic {Ω : Type*} [Fintype Ω] (K : Ω → Ω → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧ (∀ y, ∑ x, K x y = 1)

private def kernComp {Ω : Type*} [Fintype Ω] (K₁ K₂ : Ω → Ω → ℝ) : Ω → Ω → ℝ :=
  fun x z => ∑ y, K₁ x y * K₂ y z

private def kernId {Ω : Type*} [DecidableEq Ω] : Ω → Ω → ℝ :=
  fun x y => if x = y then 1 else 0

private lemma dsIdK {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    IsDoublyStochastic (kernId (Ω := Ω)) :=
  ⟨fun x y => by unfold kernId; split_ifs <;> norm_num,
   fun x => by simp [kernId],
   fun y => by simp [kernId]⟩

private lemma dsCmp {Ω : Type*} [Fintype Ω] {K₁ K₂ : Ω → Ω → ℝ}
    (h₁ : IsDoublyStochastic K₁) (h₂ : IsDoublyStochastic K₂) :
    IsDoublyStochastic (kernComp K₁ K₂) := by
  refine ⟨fun x z => sum_nonneg fun y _ => mul_nonneg (h₁.1 x y) (h₂.1 y z), ?_, ?_⟩
  · intro x
    simp only [kernComp]
    rw [sum_comm]
    calc ∑ y, ∑ z, K₁ x y * K₂ y z
        = ∑ y, K₁ x y * (∑ z, K₂ y z) := sum_congr rfl fun y _ => (mul_sum _ _ _).symm
      _ = ∑ y, K₁ x y := by simp [h₂.2.1]
      _ = 1 := h₁.2.1 x
  · intro z
    simp only [kernComp]
    calc ∑ x, ∑ y, K₁ x y * K₂ y z
        = ∑ y, (∑ x, K₁ x y) * K₂ y z := by
            rw [sum_comm]
            exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
      _ = ∑ y, K₂ y z := by simp [h₁.2.2]
      _ = 1 := h₂.2.2 z

private def kProd {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    List (Ω → Ω → ℝ) → (Ω → Ω → ℝ)
  | [] => kernId
  | K :: Ks => kernComp K (kProd Ks)

private lemma kPrAp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L₁ L₂ : List (Ω → Ω → ℝ)) :
    kProd (L₁ ++ L₂) = kernComp (kProd L₁) (kProd L₂) := by
  induction L₁ with
  | nil => funext x z; simp [kProd, kernComp, kernId]
  | cons K L₁ ih =>
    funext x z
    simp only [cons_append, kProd, ih, kernComp, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

private lemma dsPrd {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : List (Ω → Ω → ℝ)) (hL : ∀ K ∈ L, IsDoublyStochastic K) :
    IsDoublyStochastic (kProd L) := by
  induction L with
  | nil => exact dsIdK
  | cons K L ih =>
    exact dsCmp (hL K mem_cons_self)
      (ih fun K' hK' => hL K' (mem_cons_of_mem _ hK'))

private def HasDoeblin {Ω : Type*} [Fintype Ω] (K : Ω → Ω → ℝ) (α : ℝ) : Prop :=
  IsDoublyStochastic K ∧ 0 ≤ α ∧ α ≤ 1 ∧ ∀ x y : Ω, (1 - α) / (card Ω : ℝ) ≤ K x y

private lemma hDbOn {Ω : Type*} [Fintype Ω] {K : Ω → Ω → ℝ}
    (hK : IsDoublyStochastic K) : HasDoeblin K 1 :=
  ⟨hK, zero_le_one, le_rfl, fun x y => by simp [hK.1 x y]⟩

private lemma hasDoeblin_of_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {K : Ω → Ω → ℝ} (hK : IsDoublyStochastic K) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x y : Ω, c ≤ K x y) :
    HasDoeblin K (1 - c * (card Ω : ℝ)) ∧ 1 - c * (card Ω : ℝ) < 1 := by
  have hcard : (0 : ℝ) < card Ω := cast_pos.mpr card_pos
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have hle1 : c * (card Ω : ℝ) ≤ 1 := by
    calc c * (card Ω : ℝ) = ∑ _y : Ω, c := by simp [mul_comm]
      _ ≤ ∑ y : Ω, K x₀ y := sum_le_sum fun y _ => hlow x₀ y
      _ = 1 := hK.2.1 x₀
  refine ⟨⟨hK, by linarith, by nlinarith, fun x y => ?_⟩, by nlinarith⟩
  have : (1 - (1 - c * (card Ω : ℝ))) / (card Ω : ℝ) = c := by
    field_simp [ne_of_gt hcard]; ring
  rw [this]; exact hlow x y

private lemma hasDoeblin_comp {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {K₁ K₂ : Ω → Ω → ℝ} {α₁ α₂ : ℝ}
    (h₁ : HasDoeblin K₁ α₁) (h₂ : HasDoeblin K₂ α₂) :
    HasDoeblin (kernComp K₁ K₂) (α₁ * α₂) := by
  have hcard : (0 : ℝ) < card Ω := cast_pos.mpr card_pos
  let c₁ := (1 - α₁) / (card Ω : ℝ)
  let c₂ := (1 - α₂) / (card Ω : ℝ)
  refine ⟨dsCmp h₁.1 h₂.1, mul_nonneg h₁.2.1 h₂.2.1,
    mul_le_one₀ h₁.2.2.1 h₂.2.1 h₂.2.2.1, fun x z => ?_⟩
  have hsplit : ∀ y : Ω, c₁ * K₂ y z + (K₁ x y - c₁) * c₂ ≤ K₁ x y * K₂ y z := fun y => by
    have : 0 ≤ (K₁ x y - c₁) * (K₂ y z - c₂) :=
      mul_nonneg (sub_nonneg.mpr (h₁.2.2.2 x y)) (sub_nonneg.mpr (h₂.2.2.2 y z))
    linarith
  calc (1 - α₁ * α₂) / (card Ω : ℝ)
      = c₁ * 1 + (1 - (card Ω : ℝ) * c₁) * c₂ := by
          simp only [c₁, c₂]; field_simp [ne_of_gt hcard]; ring
    _ = ∑ y : Ω, (c₁ * K₂ y z + (K₁ x y - c₁) * c₂) := by
          rw [sum_add_distrib, ← mul_sum, h₂.1.2.2 z, ← sum_mul,
            sum_sub_distrib, h₁.1.2.1 x, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ y : Ω, K₁ x y * K₂ y z := sum_le_sum fun y _ => hsplit y

private lemma hasDoeblin_upper {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {K : Ω → Ω → ℝ} {α : ℝ} (h : HasDoeblin K α) (x y : Ω) :
    K x y ≤ (1 - α) / (card Ω : ℝ) + α := by
  classical
  have hcard : (0 : ℝ) < card Ω := cast_pos.mpr card_pos
  let c := (1 - α) / (card Ω : ℝ)
  have hsum : K x y + ∑ z ∈ univ.erase y, c ≤ 1 := by
    calc K x y + ∑ z ∈ univ.erase y, c
        ≤ K x y + ∑ z ∈ univ.erase y, K x z :=
            add_le_add_right (sum_le_sum fun z _ => h.2.2.2 x z) _
      _ = ∑ z : Ω, K x z := Finset.add_sum_erase _ _ (mem_univ y)
      _ = 1 := h.1.2.1 x
  have her : (univ.erase y : Finset Ω).card = card Ω - 1 := Finset.card_erase_of_mem (mem_univ y)
  have her_r : ((univ.erase y : Finset Ω).card : ℝ) = (card Ω : ℝ) - 1 := by
    rw [her, cast_sub card_pos, cast_one]
  rw [sum_const, nsmul_eq_mul, her_r] at hsum
  have hid : ((card Ω : ℝ) - 1) * c = 1 - α - c := by
    simp only [c]; field_simp [ne_of_gt hcard]
  linarith

private lemma smDvE {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, sum_mul]

private noncomputable def uProb {A : Type*} [Fintype A] (P : A → Prop) : ℝ :=
  ((@Finset.filter A P (fun a => Classical.propDecidable (P a)) univ).card : ℝ) / (card A : ℝ)

private lemma uPrEq {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    uProb P = ((univ.filter P).card : ℝ) / (card A : ℝ) := by
  unfold uProb; congr 1
  refine congrArg Nat.cast (congrArg Finset.card (Finset.ext fun a => ?_))
  exact (@mem_filter A P (fun b => Classical.propDecidable (P b)) univ a).trans
    (@mem_filter A P _ univ a).symm

private lemma uPrNn {A : Type*} [Fintype A] (P : A → Prop) : 0 ≤ uProb P :=
  div_nonneg (cast_nonneg _) (cast_nonneg _)

private noncomputable def rightMulKern {Γ A : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype A] (f : A → Γ) : Γ → Γ → ℝ :=
  fun x y => uProb (fun a : A => x * f a = y)

private lemma isDoublyStochastic_rightMul {Γ A : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype A] [Nonempty A] (f : A → Γ) :
    IsDoublyStochastic (rightMulKern f) := by
  have hA : (0 : ℝ) < card A := cast_pos.mpr card_pos
  have hpart : ∀ g : A → Γ, ∑ z : Γ, ((univ.filter fun a : A => g a = z).card : ℝ) =
      (card A : ℝ) := by
    intro g; rw [← cast_sum]; congr 1
    simpa using (card_eq_sum_card_fiberwise
      (f := g) (s := univ) (t := univ) (fun a _ => mem_univ (g a))).symm
  refine ⟨fun x y => div_nonneg (cast_nonneg _) (le_of_lt hA), ?_, ?_⟩
  · intro x
    simp only [rightMulKern, uPrEq, ← smDvE]
    rw [hpart (fun a => x * f a), div_self (ne_of_gt hA)]
  · intro y
    simp only [rightMulKern, uPrEq, ← smDvE]
    have heq : ∀ x : Γ, (fun a : A => x * f a = y) = (fun a : A => y * (f a)⁻¹ = x) := by
      intro x; funext a; exact propext ⟨fun h => by rw [← h]; group, fun h => by rw [← h]; group⟩
    simp_rw [heq]
    rw [hpart (fun a => y * (f a)⁻¹), div_self (ne_of_gt hA)]

private lemma rightMulKern_comp {Γ A B : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype A] [Fintype B] (f : A → Γ) (g : B → Γ) :
    kernComp (rightMulKern f) (rightMulKern g) =
      rightMulKern (fun p : A × B => f p.1 * g p.2) := by
  funext x z
  simp only [kernComp, rightMulKern, uPrEq, card_prod, cast_mul]
  calc ∑ y : Γ, ((univ.filter fun a => x * f a = y).card : ℝ) / (card A : ℝ) *
          (((univ.filter fun b => y * g b = z).card : ℝ) / (card B : ℝ))
      = (∑ y : Γ, ((univ.filter fun a => x * f a = y).card *
          (univ.filter fun b => y * g b = z).card : ℝ)) /
          ((card A : ℝ) * (card B : ℝ)) := by
          simp_rw [div_mul_div_comm]; rw [smDvE]
    _ = ((univ.filter fun p : A × B => x * (f p.1 * g p.2) = z).card : ℝ) /
          ((card A : ℝ) * (card B : ℝ)) := by
          congr 1; simp_rw [← cast_mul]; rw [← cast_sum]; congr 1
          have hfib := card_eq_sum_card_fiberwise
            (s := univ.filter fun p : A × B => x * (f p.1 * g p.2) = z)
            (t := (univ : Finset Γ)) (f := fun p => x * f p.1)
            (fun _ _ => mem_univ _)
          rw [hfib]
          refine sum_congr rfl fun y _ => ?_
          rw [← card_product]
          refine card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
          · rintro ⟨a, b⟩ h
            rcases mem_product.mp h with ⟨ha, hb⟩
            have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ha'⟩
            rw [← mul_assoc, ha', hb']
          · rintro ⟨a, b⟩ h
            rcases mem_filter.mp h with ⟨h1, ha'⟩
            have hab := (mem_filter.mp h1).2
            exact ⟨(a, b), mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_univ _, ha'⟩,
               mem_filter.mpr ⟨mem_univ _, by rw [← ha', mul_assoc]; exact hab⟩⟩,
              rfl⟩

private abbrev BlkSm := (Fin 12 → RowCode) × (Fin 12 → RowCode)

private def coupledBlockFn (mask : Fin 12 → Bool) (ω : BlkSm) : G0 × G0 :=
  (blockG0 ω.1, blockG0 fun q => if mask q then ω.2 q else ω.1 q)

private noncomputable def pairBlockKern (mask : Fin 12 → Bool) : G0 × G0 → G0 × G0 → ℝ :=
  rightMulKern (coupledBlockFn mask)

private noncomputable def singleBlockKern : G0 → G0 → ℝ :=
  rightMulKern blockG0

private lemma rkPrb {Γ A : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype A] [Nonempty A] (k : ℕ) (f : Fin k → A → Γ) (x z : Γ) :
    kProd ((finRange k).map fun i => rightMulKern (f i)) x z = uProb (fun ω : Fin k → A =>
        x * ((finRange k).map fun i => f i (ω i)).prod = z) := by
  induction k generalizing x with
  | zero =>
    have hcard : card (Fin 0 → A) = 1 := by simp
    simp only [finRange_zero, map_nil, kProd, kernId, prod_nil, mul_one,
      uProb, hcard, cast_one, div_one]
    by_cases h : x = z <;> simp [h]
  | succ k ih =>
    simp only [finRange_succ, map_cons, kProd, kernComp]
    have hstep : ∀ y : Γ, kProd (List.map (fun i => rightMulKern (f i.succ)) (finRange k)) y z =
          uProb (fun ω' : Fin k → A =>
            y * ((finRange k).map fun i => f i.succ (ω' i)).prod = z) :=
      fun y => by simpa [map_map] using ih (fun i => f i.succ) y
    have hrw : ∀ y : Γ, rightMulKern (f 0) x y *
        kProd ((finRange k).map fun i => rightMulKern (f i.succ)) y z =
        uProb (fun a : A => x * f 0 a = y) *
        uProb (fun ω' : Fin k → A =>
          y * ((finRange k).map fun i => f i.succ (ω' i)).prod = z) :=
      fun y => by rw [hstep y]; rfl
    simp only [map_map]
    refine (sum_congr rfl fun y _ => hrw y).trans ?_
    simp only [uPrEq]
    have heq_card : (card (Fin (k + 1) → A) : ℝ) =
        (card A : ℝ) * (card (Fin k → A) : ℝ) := by
      simp [card_pi, pow_succ']
    rw [heq_card]
    simp_rw [div_mul_div_comm, ← smDvE]
    congr 1; simp_rw [← cast_mul]; rw [← cast_sum]; congr 1
    let e : (Fin (k + 1) → A) ≃ A × (Fin k → A) :=
      { toFun := fun ω => (ω 0, fun i => ω i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ω => by funext i; exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, ω'⟩ => rfl }
    have hcard_e : (univ.filter fun ω : Fin (k + 1) → A =>
        x * (f 0 (ω 0) * ((finRange k).map fun i => f i.succ (ω i.succ)).prod) = z).card =
      (univ.filter fun p : A × (Fin k → A) =>
        (x * f 0 p.1) * ((finRange k).map fun i => f i.succ (p.2 i)).prod = z).card := by
      refine card_bij (fun ω _ => e ω) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and, e] at hω ⊢
        rwa [mul_assoc]
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [mem_filter, mem_univ, true_and, e] at hp ⊢
        rwa [← mul_assoc]
    have hflt_eq : (univ.filter fun ω : Fin (k + 1) → A =>
        x * (f 0 (ω 0) :: List.map ((fun i => f i (ω i)) ∘ Fin.succ) (finRange k)).prod = z) =
        univ.filter fun ω : Fin (k + 1) → A =>
          x * (f 0 (ω 0) * ((finRange k).map fun i => f i.succ (ω i.succ)).prod) = z :=
      filter_congr fun _ _ => by simp only [Function.comp_def, prod_cons]
    rw [hflt_eq, hcard_e]
    have hfib := card_eq_sum_card_fiberwise
      (s := univ.filter fun p : A × (Fin k → A) =>
        (x * f 0 p.1) * ((finRange k).map fun i => f i.succ (p.2 i)).prod = z)
      (t := (univ : Finset Γ)) (f := fun p => x * f 0 p.1)
      (fun _ _ => mem_univ _)
    rw [hfib]
    refine sum_congr rfl fun y _ => ?_
    rw [← card_product]
    refine card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · rintro ⟨a, ω'⟩ h
      simp only [mem_filter, mem_univ, true_and, mem_product] at h ⊢
      exact ⟨by rw [h.1]; exact h.2, h.1⟩
    · rintro ⟨a, ω'⟩ h
      simp only [mem_filter, mem_univ, true_and, mem_product] at h ⊢
      exact ⟨(a, ω'), ⟨h.2, by dsimp only; rw [← h.2]; exact h.1⟩, rfl⟩

private lemma cpSgM :
    ∃ (D₀ : ℕ) (α₀ cDiag cSub : ℝ), 1 ≤ D₀ ∧ 0 ≤ α₀ ∧ α₀ < 1 ∧ 0 < cDiag ∧ 0 < cSub ∧
      HasDoeblin (kProd (List.replicate D₀ singleBlockKern)) α₀ ∧
      (∀ (M : Fin D₀ → Fin 12 → Bool) (p : G0 × G0) (k : G0),
        cDiag ≤ kProd ((finRange D₀).map fun i => pairBlockKern (M i))
          p (p.1 * k, p.2 * k)) ∧
      (∀ (M : Fin (2 * D₀ + 1) → Fin 12 → Bool), (∃ q : Fin 12, M ⟨D₀, by omega⟩ q = true) →
        ∀ (p : G0 × G0) (τ : Perm ObliqueIdx), TcOr1 τ →
        ∃ hmem : (τ, (1 : Perm ObliqueIdx)) ∈ evenPairSubgroup,
          cSub ≤ kProd ((finRange (2 * D₀ + 1)).map fun i => pairBlockKern (M i))
            p (p.1, p.2 * ⟨(τ, 1), hmem⟩)) ∧
      (∀ (M : Fin (2 * D₀ + 1) → Fin 12 → Bool), (∃ q : Fin 12, M ⟨D₀, by omega⟩ q = true) →
        ∀ (p : G0 × G0) (τ : Perm ObliqueIdx), TcOr1 τ →
        ∃ hmem : ((1 : Perm ObliqueIdx), τ) ∈ evenPairSubgroup,
          cSub ≤ kProd ((finRange (2 * D₀ + 1)).map fun i => pairBlockKern (M i))
            p (p.1, p.2 * ⟨(1, τ), hmem⟩)) := by
  classical
  rcases exists_diameter_multiBlockG0 with ⟨D₀, hD₀, hsurj⟩
  let W12 := card (Fin 12 → RowCode)
  have hW12_pos : (0 : ℝ) < W12 := cast_pos.mpr card_pos
  have hBS_card : (card BlkSm : ℝ) = (W12 : ℝ) ^ 2 := by
    rw [card_prod, cast_mul, sq]
  have hW12_nn : (0 : ℝ) ≤ W12 := le_of_lt hW12_pos
  have hW12_sq_pos : 0 < (W12 : ℝ) ^ 2 := sq_pos_of_pos hW12_pos
  let c₀ : ℝ := ((W12 : ℝ) ^ D₀)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (pow_pos hW12_pos D₀)
  let KsingleD₀ := kProd (List.replicate D₀ singleBlockKern)
  have hKsingle_ds : IsDoublyStochastic KsingleD₀ := dsPrd _ fun K hK =>
      (List.eq_of_mem_replicate hK) ▸ isDoublyStochastic_rightMul blockG0
  have hKsingle_low : ∀ x z : G0, c₀ ≤ KsingleD₀ x z := by
    intro x z
    have hrep : List.replicate D₀ singleBlockKern =
        (finRange D₀).map fun _ => rightMulKern blockG0 := by
      rw [List.map_const', length_finRange]; rfl
    dsimp only [KsingleD₀]; rw [hrep, rkPrb]
    rcases hsurj (x⁻¹ * z) with ⟨u, hu⟩
    have hmem : u ∈ univ.filter
        (fun ω : Fin D₀ → Fin 12 → RowCode =>
          x * ((finRange D₀).map fun i => blockG0 (ω i)).prod = z) := by
      simp only [mem_filter, mem_univ, true_and]
      change x * mBlG0 D₀ u = z
      rw [hu, mul_inv_cancel_left]
    have h1 : (1 : ℝ) ≤ (univ.filter
        (fun ω : Fin D₀ → Fin 12 → RowCode =>
          x * ((finRange D₀).map fun i => blockG0 (ω i)).prod = z)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨u, hmem⟩
    have hcd : (card (Fin D₀ → Fin 12 → RowCode) : ℝ) = (W12 : ℝ) ^ D₀ := by
      simp [W12]
    simp only [uPrEq, hcd, c₀]
    rw [← one_div]
    exact div_le_div_of_nonneg_right h1 (pow_nonneg hW12_nn D₀)
  rcases hasDoeblin_of_lower hKsingle_ds hc₀_pos hKsingle_low with ⟨hD_s, hα₀_lt⟩
  set α₀ := 1 - c₀ * (card G0 : ℝ)
  let cDiag : ℝ := (((W12 : ℝ) ^ 2) ^ D₀)⁻¹
  have hcDiag_pos : 0 < cDiag := inv_pos.mpr (pow_pos hW12_sq_pos D₀)
  have hDiag_step : ∀ (M : Fin D₀ → Fin 12 → Bool) (p : G0 × G0) (k : G0),
      cDiag ≤ kProd ((finRange D₀).map fun d => pairBlockKern (M d))
        p (p.1 * k, p.2 * k) := by
    intro M p k
    dsimp only [pairBlockKern]; rw [rkPrb]
    rcases hsurj k with ⟨u, hu⟩
    let ω₀ : Fin D₀ → BlkSm := fun d => (u d, u d)
    have hmem : ω₀ ∈ univ.filter (fun ω : Fin D₀ → BlkSm =>
        p * ((finRange D₀).map fun i => coupledBlockFn (M i) (ω i)).prod =
          (p.1 * k, p.2 * k)) := by
      simp only [mem_filter, mem_univ, true_and]
      have hfn : (fun i : Fin D₀ => coupledBlockFn (M i) (ω₀ i)) =
          fun i => (blockG0 (u i), blockG0 (u i)) := by
        funext i; simp [coupledBlockFn, ω₀]
      rw [hfn]
      have hpr : ((finRange D₀).map fun i => (blockG0 (u i), blockG0 (u i))).prod =
          (mBlG0 D₀ u, mBlG0 D₀ u) := by
        unfold mBlG0
        generalize finRange D₀ = L
        induction L with
        | nil => rfl
        | cons i L ih => simp [ih]
      rw [hpr, hu]; rfl
    have h1 : (1 : ℝ) ≤ (univ.filter fun ω : Fin D₀ → BlkSm =>
        p * ((finRange D₀).map fun i => coupledBlockFn (M i) (ω i)).prod =
          (p.1 * k, p.2 * k)).card :=
      by exact_mod_cast Finset.card_pos.mpr ⟨ω₀, hmem⟩
    have hcd : (card (Fin D₀ → BlkSm) : ℝ) = ((W12 : ℝ) ^ 2) ^ D₀ := by
      rw [card_pi, prod_const, Finset.card_fin, cast_pow, hBS_card]
    simp only [uPrEq, hcd, cDiag]
    rw [← one_div]; exact div_le_div_of_nonneg_right h1 (le_of_lt (pow_pos hW12_sq_pos D₀))
  let cOne : ℝ := ((W12 : ℝ) ^ 2)⁻¹
  have hType1_step : ∀ (mask : Fin 12 → Bool), (∃ q : Fin 12, mask q = true) →
      (∀ p : G0 × G0, cOne ≤ pairBlockKern mask p p) ∧
      (∃ (a b c : ObliqueIdx) (htr : IsTriple a b c), ∀ p : G0 × G0, cOne ≤ pairBlockKern mask p
          (p.1, p.2 * ⟨(threeCycle a b c, 1), tcSgn a b c htr, by simp⟩)) ∧
      (∃ (a b c : ObliqueIdx) (htr : IsTriple a b c), ∀ p : G0 × G0, cOne ≤ pairBlockKern mask p
          (p.1, p.2 * ⟨(1, threeCycle a b c), by simp, tcSgn a b c htr⟩)) := by
    intro mask ⟨q₀, hq₀⟩
    have hhit : ∀ w : RowCode, ∀ p : G0 × G0,
        cOne ≤ pairBlockKern mask p (p.1, p.2 * blockG0 (singlePassBlock q₀ w)) := by
      intro w p
      let ω₀ : BlkSm := (fun _ => zRCod, singlePassBlock q₀ w)
      have hfn : (fun q => if mask q then ω₀.2 q else ω₀.1 q) = singlePassBlock q₀ w := by
        funext q
        by_cases hq : q = q₀
        · subst hq; simp [ω₀, hq₀, singlePassBlock]
        · simp [ω₀, singlePassBlock, hq]
      have hmem : ω₀ ∈ univ.filter (fun ω : BlkSm =>
          p * coupledBlockFn mask ω = (p.1, p.2 * blockG0 (singlePassBlock q₀ w))) := by
        simp only [mem_filter, mem_univ, true_and]
        exact Prod.ext (by simp [coupledBlockFn, ω₀, blockG0_zero]) (by simp [coupledBlockFn, hfn])
      have h1 : (1 : ℝ) ≤ (univ.filter fun ω : BlkSm =>
          p * coupledBlockFn mask ω = (p.1, p.2 * blockG0 (singlePassBlock q₀ w))).card :=
        by exact_mod_cast Finset.card_pos.mpr ⟨ω₀, hmem⟩
      simp only [pairBlockKern, rightMulKern, uPrEq, hBS_card, cOne]
      rw [← one_div]; exact div_le_div_of_nonneg_right h1 (le_of_lt hW12_sq_pos)
    rcases pass_has_pure_threeCycles q₀ with ⟨⟨w₀, hw₀⟩, ⟨w₁, a₁, b₁, c₁, ht₁, hw₁⟩,
      ⟨w₂, a₂, b₂, c₂, ht₂, hw₂⟩⟩
    refine ⟨fun p => by simpa [hw₀] using hhit w₀ p,
      ⟨a₁, b₁, c₁, ht₁, fun p => ?_⟩, ⟨a₂, b₂, c₂, ht₂, fun p => ?_⟩⟩
    · have he : blockG0 (singlePassBlock q₀ w₁) =
          ⟨(threeCycle a₁ b₁ c₁, 1), tcSgn a₁ b₁ c₁ ht₁, by simp⟩ := Subtype.ext hw₁
      simpa [he] using hhit w₁ p
    · have he : blockG0 (singlePassBlock q₀ w₂) =
          ⟨(1, threeCycle a₂ b₂ c₂), by simp, tcSgn a₂ b₂ c₂ ht₂⟩ := Subtype.ext hw₂
      simpa [he] using hhit w₂ p
  have hcOne_pos : 0 < cOne := inv_pos.mpr hW12_sq_pos
  let cSub : ℝ := cDiag * cOne * cDiag
  have hcSub_pos : 0 < cSub := mul_pos (mul_pos hcDiag_pos hcOne_pos) hcDiag_pos
  have hcomp_sub : ∀ (M : Fin (2 * D₀ + 1) → Fin 12 → Bool) (p : G0 × G0) (k γ₀ : G0),
      cOne ≤ pairBlockKern (M ⟨D₀, by omega⟩) (p.1 * k, p.2 * k) (p.1 * k, p.2 * k * γ₀) →
      cSub ≤ kProd ((finRange (2 * D₀ + 1)).map fun i => pairBlockKern (M i))
        p (p.1, p.2 * (k * γ₀ * k⁻¹)) := by
    intro M p k γ₀ hmid
    have hsplit_list : ((finRange (2 * D₀ + 1)).map fun i => pairBlockKern (M i)) =
        ((finRange D₀).map fun i => pairBlockKern (M ⟨i.val, by omega⟩)) ++
        ([pairBlockKern (M ⟨D₀, by omega⟩)] ++
         ((finRange D₀).map fun i => pairBlockKern (M ⟨D₀ + 1 + i.val, by omega⟩))) := by
      apply ext_getElem (by simp; omega) fun i h1 h2 => by
        simp only [getElem_map, getElem_finRange]
        by_cases hi1 : i < D₀
        · rw [getElem_append_left
            (by simp only [length_map, length_finRange]; omega)]
          simp
        · rw [getElem_append_right (by simp; omega)]
          by_cases hi2 : i = D₀
          · subst hi2; simp
          · rw [getElem_append_right (by simp; omega)]
            simp only [length_map, length_finRange, length_singleton,
              getElem_map, getElem_finRange]
            congr 2; apply Fin.ext; dsimp; omega
    rw [hsplit_list, kPrAp, kPrAp]
    let K₁ := kProd ((finRange D₀).map fun i => pairBlockKern (M ⟨i.val, by omega⟩))
    let K₂ := kProd [pairBlockKern (M ⟨D₀, by omega⟩)]
    let K₃ := kProd
      ((finRange D₀).map fun i => pairBlockKern (M ⟨D₀ + 1 + i.val, by omega⟩))
    have hds₁ : IsDoublyStochastic K₁ := dsPrd _ fun K hK => by
      rcases mem_map.mp hK with ⟨_, _, rfl⟩; exact isDoublyStochastic_rightMul _
    have hds₂ : IsDoublyStochastic K₂ := dsPrd _ fun K hK => by
      rcases mem_singleton.mp hK with rfl; exact isDoublyStochastic_rightMul _
    have hds₃ : IsDoublyStochastic K₃ := dsPrd _ fun K hK => by
      rcases mem_map.mp hK with ⟨_, _, rfl⟩; exact isDoublyStochastic_rightMul _
    have h1 : cDiag ≤ K₁ p (p.1 * k, p.2 * k) := hDiag_step _ p k
    have h2 : cOne ≤ K₂ (p.1 * k, p.2 * k) (p.1 * k, p.2 * k * γ₀) := by
      simpa [K₂, kProd, kernComp, kernId] using hmid
    have h3 : cDiag ≤ K₃ (p.1 * k, p.2 * k * γ₀) (p.1, p.2 * (k * γ₀ * k⁻¹)) := by
      have := hDiag_step (fun i => M ⟨D₀ + 1 + i.val, by omega⟩) (p.1 * k, p.2 * k * γ₀) k⁻¹
      simpa [show p.1 * k * k⁻¹ = p.1 by group,
        show p.2 * k * γ₀ * k⁻¹ = p.2 * (k * γ₀ * k⁻¹) by group] using this
    have h23 : cOne * cDiag ≤ kernComp K₂ K₃ (p.1 * k, p.2 * k) (p.1, p.2 * (k * γ₀ * k⁻¹)) :=
      le_trans (mul_le_mul h2 h3 (le_of_lt hcDiag_pos) (hds₂.1 _ _))
        (Finset.single_le_sum (fun y _ => mul_nonneg (hds₂.1 _ y) (hds₃.1 y _))
          (mem_univ (p.1 * k, p.2 * k * γ₀)))
    have hds23 := dsCmp hds₂ hds₃
    change cDiag * cOne * cDiag ≤ kernComp K₁ (kernComp K₂ K₃) p (p.1, p.2 * (k * γ₀ * k⁻¹))
    rw [mul_assoc]
    exact le_trans (mul_le_mul h1 h23 (le_of_lt (mul_pos hcOne_pos hcDiag_pos)) (hds₁.1 _ _))
      (Finset.single_le_sum (fun y _ => mul_nonneg (hds₁.1 _ y) (hds23.1 y _))
        (mem_univ (p.1 * k, p.2 * k)))
  have hcard24 : 5 ≤ card ObliqueIdx := by rw [card_obliqueIdx]; omega
  have hSub_left : ∀ (M : Fin (2 * D₀ + 1) → Fin 12 → Bool),
      (∃ q : Fin 12, M ⟨D₀, by omega⟩ q = true) →
      ∀ (p : G0 × G0) (τ : Perm ObliqueIdx), TcOr1 τ →
      ∃ hmem : (τ, (1 : Perm ObliqueIdx)) ∈ evenPairSubgroup,
        cSub ≤ kProd ((finRange (2 * D₀ + 1)).map fun i => pairBlockKern (M i))
          p (p.1, p.2 * ⟨(τ, 1), hmem⟩) := fun M hq p τ hτ => by
    rcases hType1_step (M ⟨D₀, by omega⟩) hq with ⟨hone, ⟨a₀, b₀, c₀', htr₀, hleft⟩, _⟩
    rcases hτ with rfl | ⟨a, b, c, htr, rfl⟩
    · have h0 := hcomp_sub M p 1 1 (by simpa only [mul_one] using hone p)
      exact ⟨⟨by simp, by simp⟩,
        by convert h0 using 3; simp only [mul_one, inv_one]; rfl⟩
    · rcases exists_even_conj_threeCycle hcard24 htr₀ htr with ⟨π, hπ, hconj⟩
      let k : G0 := ⟨(π, 1), hπ, by simp⟩
      let γ₀ : G0 := ⟨(threeCycle a₀ b₀ c₀', 1), tcSgn _ _ _ htr₀, by simp⟩
      have hkγ : k * γ₀ * k⁻¹ = ⟨(threeCycle a b c, 1), tcSgn _ _ _ htr, by simp⟩ :=
        Subtype.ext (Prod.ext (by simpa [k, γ₀] using hconj) (by simp [k, γ₀]))
      exact ⟨⟨tcSgn _ _ _ htr, by simp⟩, hkγ ▸ hcomp_sub M p k γ₀ (hleft _)⟩
  have hSub_right : ∀ (M : Fin (2 * D₀ + 1) → Fin 12 → Bool),
      (∃ q : Fin 12, M ⟨D₀, by omega⟩ q = true) →
      ∀ (p : G0 × G0) (τ : Perm ObliqueIdx), TcOr1 τ →
      ∃ hmem : ((1 : Perm ObliqueIdx), τ) ∈ evenPairSubgroup,
        cSub ≤ kProd ((finRange (2 * D₀ + 1)).map fun i => pairBlockKern (M i))
          p (p.1, p.2 * ⟨(1, τ), hmem⟩) := fun M hq p τ hτ => by
    rcases hType1_step (M ⟨D₀, by omega⟩) hq with ⟨hone, _, ⟨a₀, b₀, c₀', htr₀, hright⟩⟩
    rcases hτ with rfl | ⟨a, b, c, htr, rfl⟩
    · have h0 := hcomp_sub M p 1 1 (by simpa only [mul_one] using hone p)
      exact ⟨⟨by simp, by simp⟩,
        by convert h0 using 3; simp only [mul_one, inv_one]; rfl⟩
    · rcases exists_even_conj_threeCycle hcard24 htr₀ htr with ⟨π, hπ, hconj⟩
      let k : G0 := ⟨(1, π), by simp, hπ⟩
      let γ₀ : G0 := ⟨(1, threeCycle a₀ b₀ c₀'), by simp, tcSgn _ _ _ htr₀⟩
      have hkγ : k * γ₀ * k⁻¹ = ⟨(1, threeCycle a b c), by simp, tcSgn _ _ _ htr⟩ :=
        Subtype.ext (Prod.ext (by simp [k, γ₀]) (by simpa [k, γ₀] using hconj))
      exact ⟨⟨by simp, tcSgn _ _ _ htr⟩, hkγ ▸ hcomp_sub M p k γ₀ (hright _)⟩
  exact ⟨D₀, α₀, cDiag, cSub, hD₀, hD_s.2.1, hα₀_lt, hcDiag_pos, hcSub_pos,
    hD_s, hDiag_step, hSub_left, hSub_right⟩

private lemma cpBMn (D₀ : ℕ) (β : Fin 48 → ℕ)
    (hst : ∀ s : Fin 47, β ⟨s.val, by omega⟩ + 2 * D₀ + 1 ≤ β ⟨s.val + 1, by omega⟩)
    (a b : Fin 48) (hab : a.val ≤ b.val) : β a ≤ β b := by
  obtain ⟨d, hd⟩ := exists_eq_add_of_le hab
  induction d generalizing b with
  | zero => have : a = b := Fin.ext (by omega); rw [this]
  | succ d ih =>
    have hblt : b.val < 48 := b.isLt
    have had_lt : a.val + d < 47 := by omega
    have h1 : β a ≤ β ⟨a.val + d, by omega⟩ := ih ⟨a.val + d, by omega⟩ (Nat.le_add_right _ _) rfl
    have h2 : β ⟨a.val + d, by omega⟩ + 2 * D₀ + 1 ≤ β ⟨a.val + d + 1, by omega⟩ :=
      hst ⟨a.val + d, had_lt⟩
    have hb : (⟨a.val + d + 1, Nat.succ_lt_succ had_lt⟩ : Fin 48) = b := Fin.ext (by dsimp; omega)
    rw [hb] at h2; omega

private lemma cpDFG (D₀ : ℕ) (α₁ : ℝ)
    (hGad : ∀ (len : ℕ) (M : Fin len → Fin 12 → Bool) (β : Fin 48 → ℕ)
      (_ : D₀ ≤ β 0)
      (hβstep : ∀ s : Fin 47, β ⟨s.val, by omega⟩ + 2 * D₀ + 1 ≤ β ⟨s.val + 1, by omega⟩)
      (hβend : β 47 + 2 * D₀ + 1 ≤ len),
      (∀ s : Fin 48, ∃ q : Fin 12,
        M ⟨β s, by
          have := cpBMn D₀ β hβstep s 47 (by have := s.isLt; omega); omega⟩ q = true) →
      HasDoeblin (kProd ((finRange len).map fun t => pairBlockKern (M t))) α₁ ∧ α₁ < 1)
    (R : ℕ) (M : Fin R → Fin 12 → Bool) :
    HasDoeblin (kProd ((finRange R).map fun β => pairBlockKern (M β)))
      (α₁ ^ (((univ.filter fun β : Fin R => ∃ q : Fin 12, M β q = true).card -
        3 * D₀) / (97 * D₀ + 48))) := by
  classical
  let Tset : Finset ℕ := (Finset.range R).filter fun b =>
    ∃ hb : b < R, ∃ q : Fin 12, M ⟨b, hb⟩ q = true
  have hTcard : Tset.card = (univ.filter fun β : Fin R => ∃ q : Fin 12, M β q = true).card :=
    card_bij (fun b hb => ⟨b, (mem_filter.mp hb).2.1⟩)
      (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.2⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun β hβ => ⟨β.val, mem_filter.mpr
        ⟨mem_range.mpr β.isLt, β.isLt, (mem_filter.mp hβ).2⟩, rfl⟩)
  let Tgood : Finset ℕ := Tset.filter fun b => D₀ ≤ b ∧ b + 2 * D₀ + 1 ≤ R
  have hTgood : Tset.card - 3 * D₀ ≤ Tgood.card := by
    have hbad : (Tset.filter fun b => ¬ (D₀ ≤ b ∧ b + 2 * D₀ + 1 ≤ R)).card ≤ 3 * D₀ := by
      have hsub : Tset.filter (fun b => ¬ (D₀ ≤ b ∧ b + 2 * D₀ + 1 ≤ R)) ⊆
          Finset.range D₀ ∪ Finset.Ico (R - 2 * D₀) R := by
        intro b hb
        simp only [Tset, mem_filter, mem_range, mem_union, mem_Ico] at hb ⊢
        omega
      calc _ ≤ (Finset.range D₀ ∪ Finset.Ico (R - 2 * D₀) R).card := card_le_card hsub
        _ ≤ (Finset.range D₀).card + (Finset.Ico (R - 2 * D₀) R).card := card_union_le _ _
        _ ≤ D₀ + 2 * D₀ := by simp; omega
        _ = 3 * D₀ := by ring
    have hsum := card_filter_add_card_filter_not
      (s := Tset) (p := fun b => D₀ ≤ b ∧ b + 2 * D₀ + 1 ≤ R)
    change Tgood.card + _ = Tset.card at hsum; omega
  let Gstep := 97 * D₀ + 48
  let k := (Tset.card - 3 * D₀) / Gstep
  change HasDoeblin _ (α₁ ^ ((_ - 3 * D₀) / Gstep))
  rw [← hTcard]
  have hkG : k * Gstep ≤ Tgood.card := le_trans (Nat.div_mul_le_self _ Gstep) hTgood
  let u : List ℕ := Tgood.sort (· ≤ ·)
  have hu_len : u.length = Tgood.card := Finset.length_sort _
  have hu_strict : u.Pairwise (· < ·) := pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne
        (pairwise_iff_getElem.mp (Tgood.pairwise_sort (· ≤ ·)) i j hi hj hij)
        (pairwise_iff_getElem.mp (Tgood.sort_nodup (· ≤ ·)) i j hi hj hij)
  have hu_diff : ∀ i j : ℕ, (hi : i < u.length) → (hj : j < u.length) → i ≤ j →
      u[i] + (j - i) ≤ u[j] := by
    intro i j hi hj hij
    obtain ⟨d, rfl⟩ := exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1' : u[i] + d ≤ u[i + d]'(by omega) := by simpa using ih (by omega) (by omega)
      have h2 : u[i + d]'(by omega) < u[i + d + 1]'hj :=
        pairwise_iff_getElem.mp hu_strict (i + d) (i + d + 1) (by omega) hj (by omega)
      have hlt_eq : u[i + d + 1]'hj = u[i + (d + 1)]'hj := rfl
      rw [← hlt_eq]; omega
  have hu_mem : ∀ i : ℕ, (hi : i < u.length) → u[i] ∈ Tgood := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  let idxEnd : ℕ → ℕ := fun m => (m - 1) * Gstep + 47 * (2 * D₀ + 1)
  have hidx_lt : ∀ m, 1 ≤ m → m ≤ k → idxEnd m < u.length := fun m h1 h2 => by
    rw [hu_len]
    have hm : (m - 1 + 1) * Gstep ≤ Tgood.card := le_trans (mul_le_mul_right Gstep (by omega)) hkG
    have hGeq : Gstep = 97 * D₀ + 48 := rfl
    rw [add_mul, one_mul] at hm; change (m - 1) * Gstep + 47 * (2 * D₀ + 1) < Tgood.card; omega
  let endPos : ∀ m, m ≤ k → ℕ := fun m hm =>
    if h0 : m = 0 then 0 else u[idxEnd m]'(hidx_lt m (by omega) hm) + 2 * D₀ + 1
  have hend_le : ∀ m (hm : m ≤ k), endPos m hm ≤ R := fun m hm => by
    by_cases h0 : m = 0
    · simp [endPos, h0]
    · simp only [endPos, dif_neg h0]
      exact (mem_filter.mp (hu_mem _ (hidx_lt m (by omega) hm))).2.2
  have hpref : ∀ m (hm : m ≤ k), HasDoeblin (kProd ((finRange (endPos m hm)).map fun t =>
        pairBlockKern (M ⟨t.val, lt_of_lt_of_le t.isLt (hend_le m hm)⟩))) (α₁ ^ m) := by
    intro m; induction m with
    | zero =>
      intro hm
      simpa [endPos, kProd] using hDbOn (dsIdK (Ω := G0 × G0))
    | succ m ih =>
      intro hm
      let a := endPos m (by omega)
      let b := endPos (m + 1) hm
      have hfirst_lt : m * Gstep < u.length := by
        rw [hu_len]
        have h1 : (m + 1) * Gstep ≤ Tgood.card := le_trans (mul_le_mul_right Gstep hm) hkG
        have : 0 < Gstep := by dsimp [Gstep]; omega
        rw [add_mul, one_mul] at h1; omega
      have ha_add : a + D₀ ≤ u[m * Gstep]'hfirst_lt := by
        by_cases h0 : m = 0
        · subst h0; simp only [a, endPos, ↓reduceDIte, zero_add]
          have h0lt : 0 < u.length := by simpa using hfirst_lt
          simpa using (mem_filter.mp (hu_mem 0 h0lt)).2.1
        · have ha_eq : a = u[idxEnd m]'(hidx_lt m (by omega) (by omega)) + 2 * D₀ + 1 := dif_neg h0
          have hgap : idxEnd m + (3 * D₀ + 1) ≤ m * Gstep := by
            have hG : Gstep = 97 * D₀ + 48 := rfl
            have h1 : m * Gstep = (m - 1) * Gstep + Gstep := by
              conv_lhs => rw [show m = m - 1 + 1 by omega, add_mul, one_mul]
            dsimp only [idxEnd]; omega
          have hd := hu_diff (idxEnd m) (m * Gstep) (hidx_lt m (by omega) (by omega))
            hfirst_lt (by omega)
          omega
      have hs_lt : ∀ s : ℕ, s < 48 → m * Gstep + s * (2 * D₀ + 1) < u.length := fun s hs => by
        rw [hu_len]
        have h1 : (m + 1) * Gstep ≤ Tgood.card := le_trans (mul_le_mul_right Gstep hm) hkG
        have hG : Gstep = 97 * D₀ + 48 := rfl
        have : s * (2 * D₀ + 1) ≤ 47 * (2 * D₀ + 1) := mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at h1; omega
      have hab : a ≤ b := by
        have hb_eq : b = u[m * Gstep + 47 * (2 * D₀ + 1)]'(hs_lt 47 (by omega)) + 2 * D₀ + 1 := rfl
        have hd := hu_diff (m * Gstep) (m * Gstep + 47 * (2 * D₀ + 1)) hfirst_lt
          (hs_lt 47 (by omega)) (by omega)
        omega
      have hb_le : b ≤ R := hend_le (m + 1) hm
      let len := b - a
      let Msl : Fin len → Fin 12 → Bool := fun t => M ⟨a + t.val, by omega⟩
      have hsp : ((finRange b).map fun t =>
          pairBlockKern (M ⟨t.val, lt_of_lt_of_le t.isLt hb_le⟩)) =
          ((finRange a).map fun t =>
            pairBlockKern (M ⟨t.val, lt_of_lt_of_le t.isLt (le_trans hab hb_le)⟩)) ++
          ((finRange len).map fun t => pairBlockKern (Msl t)) := by
        apply ext_getElem (by simp [len, hab]) fun i h1 h2 => by
          by_cases hi : i < a
          · rw [getElem_append_left
              (by simp only [length_map, length_finRange]; omega)]
            simp
          · rw [getElem_append_right (by simp; omega)]
            simp only [length_map, length_finRange, getElem_map, getElem_finRange, Msl]
            congr 2; ext; dsimp; omega
      change HasDoeblin (kProd ((finRange b).map _)) _
      rw [hsp, kPrAp, pow_succ]
      refine hasDoeblin_comp (ih (by omega)) ?_
      let β : Fin 48 → ℕ := fun s => u[m * Gstep + s.val * (2 * D₀ + 1)]'(hs_lt s.val s.isLt) - a
      exact (hGad len Msl β
        (by dsimp only [β]; simp only [Fin.val_zero, zero_mul, add_zero]; omega)
        (fun s => by
          have hs1 : m * Gstep + (s.val + 1) * (2 * D₀ + 1) -
              (m * Gstep + s.val * (2 * D₀ + 1)) = 2 * D₀ + 1 := by
            have : m * Gstep + (s.val + 1) * (2 * D₀ + 1) =
                (m * Gstep + s.val * (2 * D₀ + 1)) + (2 * D₀ + 1) := by ring
            omega
          have hd := hu_diff (m * Gstep + s.val * (2 * D₀ + 1))
            (m * Gstep + (s.val + 1) * (2 * D₀ + 1)) (hs_lt s.val (by omega))
            (hs_lt (s.val + 1) (by omega)) (by omega)
          have hd0 := hu_diff (m * Gstep) (m * Gstep + s.val * (2 * D₀ + 1))
            hfirst_lt (hs_lt s.val (by omega)) (by omega)
          dsimp only [β]; omega)
        (by
          have hb_eq : b = u[m * Gstep + 47 * (2 * D₀ + 1)]'(hs_lt 47 (by omega)) + 2 * D₀ + 1 :=
            rfl
          have hlen_eq : len = b - a := rfl
          have hβ47 : β 47 = u[m * Gstep + 47 * (2 * D₀ + 1)]'(hs_lt 47 (by omega)) - a := rfl
          have hd0 := hu_diff (m * Gstep) (m * Gstep + 47 * (2 * D₀ + 1))
            hfirst_lt (hs_lt 47 (by omega)) (by omega)
          omega)
        (fun s => by
          have hd0 := hu_diff (m * Gstep) (m * Gstep + s.val * (2 * D₀ + 1))
            hfirst_lt (hs_lt s.val s.isLt) (by omega)
          have hβs : β s = u[m * Gstep + s.val * (2 * D₀ + 1)]'(hs_lt s.val s.isLt) - a := rfl
          have hadd : a + β s = u[m * Gstep + s.val * (2 * D₀ + 1)]'(hs_lt s.val s.isLt) :=
            by omega
          rcases (mem_filter.mp
            (mem_filter.mp (hu_mem _ (hs_lt s.val s.isLt))).1).2 with ⟨huR, q, hq⟩
          refine ⟨q, ?_⟩
          have hfe : (⟨a + β s, by omega⟩ : Fin R) =
              ⟨u[m * Gstep + s.val * (2 * D₀ + 1)]'(hs_lt s.val s.isLt), huR⟩ := Fin.ext hadd
          dsimp only [Msl]; rwa [hfe])).1
  let eK := endPos k le_rfl
  have heK : eK ≤ R := hend_le k le_rfl
  have hfull : ((finRange R).map fun β => pairBlockKern (M β)) =
      ((finRange eK).map fun t => pairBlockKern (M ⟨t.val, lt_of_lt_of_le t.isLt heK⟩)) ++
      ((finRange (R - eK)).map fun t => pairBlockKern (M ⟨eK + t.val, by omega⟩)) := by
    apply ext_getElem (by simp [heK]) fun i h1 h2 => by
      by_cases hi : i < eK
      · rw [getElem_append_left
          (by simp only [length_map, length_finRange]; omega)]
        simp
      · rw [getElem_append_right (by simp; omega)]
        simp only [length_map, length_finRange, getElem_map, getElem_finRange]
        congr 2; ext; dsimp; omega
  rw [hfull, kPrAp]
  have hrem : HasDoeblin (kProd ((finRange (R - eK)).map fun t =>
      pairBlockKern (M ⟨eK + t.val, by omega⟩))) 1 :=
    hDbOn (dsPrd _ fun K hK => by
      rcases mem_map.mp hK with ⟨_, _, rfl⟩; exact isDoublyStochastic_rightMul _)
  simpa [k] using hasDoeblin_comp (hpref k le_rfl) hrem

private lemma single_and_coupled_doeblin :
    ∃ (D₀ : ℕ) (α₀ α₁ : ℝ), 1 ≤ D₀ ∧ 0 ≤ α₀ ∧ α₀ < 1 ∧ 0 ≤ α₁ ∧ α₁ < 1 ∧
      (∀ R : ℕ, HasDoeblin (kProd (List.replicate R singleBlockKern)) (α₀ ^ (R / D₀))) ∧
      (∀ (R : ℕ) (M : Fin R → Fin 12 → Bool),
        let T₁ := (univ.filter fun β : Fin R => ∃ q : Fin 12, M β q = true).card
        HasDoeblin (kProd ((finRange R).map fun β => pairBlockKern (M β)))
          (α₁ ^ ((T₁ - 3 * D₀) / (97 * D₀ + 48)))) := by
  classical
  rcases cpSgM with
    ⟨D₀, α₀, cDiag, cSub, hD₀, hα₀_nn, hα₀_lt, hcDiag_pos, hcSub_pos,
      hD_s, hDiag_step, hSub_left, hSub_right⟩
  let IsRandRight : (G0 × G0 → G0 × G0 → ℝ) → Prop := fun K =>
    ∃ μ : G0 × G0 → ℝ, (∀ g, 0 ≤ μ g) ∧ (∑ g, μ g = 1) ∧ ∀ x y, K x y = μ (x⁻¹ * y)
  have hRR_id : IsRandRight kernId :=
    ⟨fun g => if g = 1 then 1 else 0, fun g => by by_cases h : g = 1 <;> simp [h], by simp,
     fun x y => by simp [kernId, inv_mul_eq_one]⟩
  have hRR_one : ∀ mask : Fin 12 → Bool, IsRandRight (pairBlockKern mask) := fun mask =>
    ⟨fun g => uProb (fun ω : BlkSm => coupledBlockFn mask ω = g),
     fun g => div_nonneg (cast_nonneg _) (cast_nonneg _),
     by simpa [pairBlockKern, rightMulKern, one_mul] using
          (isDoublyStochastic_rightMul (coupledBlockFn mask)).2.1 1,
     fun x y => by
       change uProb (fun ω : BlkSm => x * coupledBlockFn mask ω = y) =
         uProb (fun ω : BlkSm => coupledBlockFn mask ω = x⁻¹ * y)
       rw [uPrEq, uPrEq]; congr 1
       refine congrArg Nat.cast (congrArg Finset.card (filter_congr fun ω _ => ?_))
       exact ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩⟩
  have hRR_comp : ∀ {K₁ K₂}, IsRandRight K₁ → IsRandRight K₂ → IsRandRight (kernComp K₁ K₂) := by
    rintro K₁ K₂ ⟨μ₁, hnn₁, hs₁, he₁⟩ ⟨μ₂, hnn₂, hs₂, he₂⟩
    refine ⟨fun g => ∑ h : G0 × G0, μ₁ h * μ₂ (h⁻¹ * g),
      fun g => sum_nonneg fun h _ => mul_nonneg (hnn₁ h) (hnn₂ _), ?_, ?_⟩
    · rw [sum_comm]
      calc ∑ h, ∑ g, μ₁ h * μ₂ (h⁻¹ * g)
          = ∑ h, μ₁ h * ∑ g, μ₂ (h⁻¹ * g) := sum_congr rfl fun h _ => (mul_sum _ _ _).symm
        _ = ∑ h, μ₁ h * 1 := sum_congr rfl fun h _ => by
              congr 1
              exact (sum_equiv (mulLeft h⁻¹) _ _ fun _ => rfl).trans hs₂
        _ = 1 := by simp [hs₁]
    · intro x z
      simp only [kernComp, he₁, he₂]
      refine sum_equiv (mulLeft x⁻¹) _ _ fun y => ?_
      change μ₁ (x⁻¹ * y) * μ₂ (y⁻¹ * z) = μ₁ (x⁻¹ * y) * μ₂ ((x⁻¹ * y)⁻¹ * (x⁻¹ * z))
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have hRR_list : ∀ L : List (Fin 12 → Bool),
      IsRandRight (kProd (L.map pairBlockKern)) := by
    intro L; induction L with
    | nil => exact hRR_id
    | cons m L ih => exact hRR_comp (hRR_one m) ih
  let detK : (G0 × G0) → G0 × G0 → G0 × G0 → ℝ := fun r x y => if x * r = y then 1 else 0
  have hdet_ds : ∀ r, IsDoublyStochastic (detK r) := fun r =>
    ⟨fun x y => by simp only [detK]; split_ifs <;> norm_num,
     fun x => by simp [detK],
     fun y => by
       have : ∀ x : G0 × G0, (x * r = y) ↔ (x = y * r⁻¹) := fun x =>
         ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩
       simp [detK, this]⟩
  have hDetChain : ∀ (isRight : Bool) (m : ℕ)
      (Ks : Fin m → G0 × G0 → G0 × G0 → ℝ) (g : Fin m → G0 × G0),
      (∀ i, IsDoublyStochastic (Ks i)) →
      (∀ i (p : G0 × G0) (τ : Perm ObliqueIdx), TcOr1 τ →
        ∃ hm : (if isRight then ((1 : Perm ObliqueIdx), τ) else (τ, 1)) ∈ evenPairSubgroup,
          cSub ≤ Ks i p (p.1, p.2 * ⟨if isRight then (1, τ) else (τ, 1), hm⟩)) →
      ∀ (p : G0 × G0) (L : List (Perm ObliqueIdx)), L.length = m → (∀ τ ∈ L, TcOr1 τ) →
      ∃ hmem : (if isRight then ((1 : Perm ObliqueIdx), L.prod) else (L.prod, 1)) ∈
          evenPairSubgroup,
        let gtot := ((finRange m).map g).prod
        cSub ^ m ≤ kProd ((finRange m).flatMap fun i => [Ks i, detK (g i)])
          p (p.1 * gtot.1, p.2 * gtot.2 *
            ⟨if isRight then (1, L.prod) else (L.prod, 1), hmem⟩) := by
    have hconj_tco : ∀ (ρ τ : Perm ObliqueIdx), TcOr1 τ →
        TcOr1 (ρ * τ * ρ⁻¹) := by
      intro ρ τ h
      rcases h with rfl | ⟨a, b, c, htr, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨ρ a, ρ b, ρ c,
          ⟨fun e => htr.1 (ρ.injective e), fun e => htr.2.1 (ρ.injective e),
           fun e => htr.2.2 (ρ.injective e)⟩, cnjTc ρ a b c⟩
    intro isRight m
    induction m with
    | zero =>
      intro Ks g _ _ p L hL _
      cases L with
      | nil =>
        cases isRight <;>
        · refine ⟨⟨by simp, by simp⟩, ?_⟩
          have hp : (p.1 * 1, p.2 * 1 * (1 : G0)) = p := Prod.ext (mul_one _) (by simp)
          dsimp only [finRange_zero, flatMap_nil, map_nil, prod_nil,
            kProd, kernId, pow_zero, prod_nil]
          change (1 : ℝ) ≤ if p = (p.1 * 1, p.2 * 1 * (1 : G0)) then 1 else 0
          rw [hp, if_pos rfl]
      | cons _ _ => simp at hL
    | succ m ih =>
      intro Ks g hKds hKsub p L hL hall
      cases L with
      | nil => simp at hL
      | cons τ₀ L' =>
        have hL' : L'.length = m := by simpa using hL
        have hτ₀ := hall τ₀ mem_cons_self
        have hall' : ∀ τ ∈ L', TcOr1 τ :=
          fun τ hτ => hall τ (mem_cons_of_mem _ hτ)
        let gtail : G0 × G0 := ((finRange m).map fun i => g i.succ).prod
        let gtot : G0 × G0 := g 0 * gtail
        let ρ : Perm ObliqueIdx := if isRight then gtot.2.1.2 else gtot.2.1.1
        rcases hKsub 0 p (ρ * τ₀ * ρ⁻¹) (hconj_tco ρ τ₀ hτ₀) with ⟨hm₀, hstep₀⟩
        let γ₀ : G0 := ⟨if isRight then (1, ρ * τ₀ * ρ⁻¹) else (ρ * τ₀ * ρ⁻¹, 1), hm₀⟩
        let p₁ : G0 × G0 := (p.1, p.2 * γ₀)
        let p₂ : G0 × G0 := p₁ * g 0
        rcases ih (fun i => Ks i.succ) (fun i => g i.succ) (fun i => hKds i.succ)
          (fun i => hKsub i.succ) p₂ L' hL' hall' with ⟨hm', hstep'⟩
        have hm_all : (if isRight then ((1 : Perm ObliqueIdx), (τ₀ :: L').prod)
            else ((τ₀ :: L').prod, 1)) ∈ evenPairSubgroup := by
          have hs₀ : sign τ₀ = 1 := by
            rcases hτ₀ with rfl | ⟨a, b, c, htr, rfl⟩
            · simp
            · exact tcSgn a b c htr
          have h1 : sign L'.prod = 1 := by
            cases isRight
            · exact hm'.1
            · exact hm'.2
          cases isRight <;> exact ⟨by simp [hs₀, h1], by simp [hs₀, h1]⟩
        refine ⟨hm_all, ?_⟩
        have hgtot_eq : ((finRange (m + 1)).map g).prod = gtot := by
          rw [finRange_succ, map_cons, prod_cons, map_map]; rfl
        have htarget : (p₂.1 * gtail.1, p₂.2 * gtail.2 *
            ⟨if isRight then (1, L'.prod) else (L'.prod, 1), hm'⟩) =
          (p.1 * gtot.1, p.2 * gtot.2 *
            ⟨if isRight then (1, (τ₀ :: L').prod) else ((τ₀ :: L').prod, 1), hm_all⟩) := by
          refine Prod.ext (by simp [p₂, p₁, gtot, mul_assoc]) (Subtype.ext ?_)
          cases isRight <;> apply Prod.ext <;>
            simp only [p₂, p₁, γ₀, ρ, gtot, ↓reduceIte, Bool.false_eq_true, prod_cons,
              Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul] <;>
            group
        have hfl : ((finRange (m + 1)).flatMap fun i => [Ks i, detK (g i)]) = [Ks 0, detK (g 0)] ++
              ((finRange m).flatMap fun i => [Ks i.succ, detK (g i.succ)]) := by
          simp [finRange_succ, flatMap_map]
        dsimp only
        rw [hgtot_eq, ← htarget, hfl, kPrAp]
        have hKtail_nn := (dsPrd
          ((finRange m).flatMap fun i => [Ks i.succ, detK (g i.succ)]) fun K hK => by
            rcases mem_flatMap.mp hK with ⟨i, _, hKi⟩
            simp only [mem_cons, not_mem_nil, or_false] at hKi
            rcases hKi with rfl | rfl <;> [exact hKds i.succ; exact hdet_ds _]).1
        have hfirst_ds : IsDoublyStochastic (kProd [Ks 0, detK (g 0)]) :=
          dsPrd _ fun K hK => by
            simp only [mem_cons, not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl <;> [exact hKds 0; exact hdet_ds _]
        have hfirst : cSub ≤ kProd [Ks 0, detK (g 0)] p p₂ := by
          have heq : ∀ y : G0 × G0, (y * g 0 = p₂) ↔ (y = p₁) := fun y =>
            ⟨fun h => mul_right_cancel h, fun h => h ▸ rfl⟩
          simpa [kProd, kernComp, kernId, detK, heq] using hstep₀
        rw [pow_succ']
        exact le_trans (mul_le_mul hfirst hstep'
          (pow_nonneg (le_of_lt hcSub_pos) m) (hfirst_ds.1 p p₂))
          (Finset.single_le_sum (fun y _ => mul_nonneg (hfirst_ds.1 p y) (hKtail_nn y _))
            (mem_univ p₂))
  let cGad : ℝ := cSub ^ 48 * cDiag
  have hcGad_pos : 0 < cGad := mul_pos (pow_pos hcSub_pos 48) hcDiag_pos
  have hFullDet : ∀ (Ks : Fin 48 → G0 × G0 → G0 × G0 → ℝ) (g : Fin 48 → G0 × G0)
      (Kend : G0 × G0 → G0 × G0 → ℝ),
      (∀ i, IsDoublyStochastic (Ks i)) → IsDoublyStochastic Kend →
      (∀ (i : Fin 24) (p : G0 × G0) (τ : Perm ObliqueIdx), TcOr1 τ →
        ∃ hm : (τ, (1 : Perm ObliqueIdx)) ∈ evenPairSubgroup,
          cSub ≤ Ks ⟨i.val, by omega⟩ p (p.1, p.2 * ⟨(τ, 1), hm⟩)) →
      (∀ (i : Fin 24) (p : G0 × G0) (τ : Perm ObliqueIdx), TcOr1 τ →
        ∃ hm : ((1 : Perm ObliqueIdx), τ) ∈ evenPairSubgroup,
          cSub ≤ Ks ⟨24 + i.val, by omega⟩ p (p.1, p.2 * ⟨(1, τ), hm⟩)) →
      (∀ (p : G0 × G0) (k : G0), cDiag ≤ Kend p (p.1 * k, p.2 * k)) →
      ∀ p q : G0 × G0, cGad ≤ kProd
          (((finRange 48).flatMap fun i => [Ks i, detK (g i)]) ++ [Kend]) p q := by
    intro Ks g Kend hKds hKend_ds hKL hKR hKend p q
    let g₁ := ((finRange 24).map fun i : Fin 24 => g ⟨i.val, by omega⟩).prod
    let g₂ := ((finRange 24).map fun i : Fin 24 => g ⟨24 + i.val, by omega⟩).prod
    let kStar : G0 := (p.1 * g₁.1 * g₂.1)⁻¹ * q.1
    let δL : G0 := (p.2 * g₁.2)⁻¹ * (q.2 * kStar⁻¹ * g₂.2⁻¹)
    let δR : G0 := (p.2 * g₁.2 * g₂.2)⁻¹ * (q.2 * kStar⁻¹)
    rcases even_perm_threeCycle_list δL.1.1 δL.2.1 with ⟨L₁, hlen₁, hall₁, hpr₁⟩
    rcases even_perm_threeCycle_list δR.1.2 δR.2.2 with ⟨L₂, hlen₂, hall₂, hpr₂⟩
    rw [card_obliqueIdx] at hlen₁ hlen₂
    rcases hDetChain false 24 (fun i => Ks ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
      (fun i => hKds _) (fun i p' τ hτ => by simpa using hKL i p' τ hτ) p L₁ hlen₁ hall₁ with
      ⟨hm₁, hst₁⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hm₁ hst₁
    let pMid : G0 × G0 := (p.1 * g₁.1, p.2 * g₁.2 * ⟨(L₁.prod, 1), hm₁⟩)
    rcases hDetChain true 24 (fun i => Ks ⟨24 + i.val, by omega⟩)
      (fun i => g ⟨24 + i.val, by omega⟩) (fun i => hKds _)
      (fun i p' τ hτ => by simpa using hKR i p' τ hτ) pMid L₂ hlen₂ hall₂ with ⟨hm₂, hst₂⟩
    simp only [↓reduceIte] at hm₂ hst₂
    let pPre : G0 × G0 := (pMid.1 * g₂.1, pMid.2 * g₂.2 * ⟨(1, L₂.prod), hm₂⟩)
    have hfin : (pPre.1 * kStar, pPre.2 * kStar) = q := by
      ext1
      · simp [pPre, pMid, kStar, mul_assoc]
      · apply Subtype.ext; ext1
        · simp only [pPre, pMid, hpr₁, δL, Subgroup.coe_mul, Subgroup.coe_inv,
            Prod.fst_mul, Prod.fst_inv, mul_one]; group
        · simp only [pPre, pMid, hpr₂, δR, Subgroup.coe_mul, Subgroup.coe_inv,
            Prod.snd_mul, Prod.snd_inv, mul_one]; group
    have hsplit48 : ((finRange 48).flatMap fun i => [Ks i, detK (g i)]) =
        ((finRange 24).flatMap fun i : Fin 24 =>
          [Ks ⟨i.val, by omega⟩, detK (g ⟨i.val, by omega⟩)]) ++
        ((finRange 24).flatMap fun i : Fin 24 =>
          [Ks ⟨24 + i.val, by omega⟩, detK (g ⟨24 + i.val, by omega⟩)]) := by
      have h48 : finRange 48 =
          ((finRange 24).map fun i : Fin 24 => (⟨i.val, by omega⟩ : Fin 48)) ++
          ((finRange 24).map fun i : Fin 24 => (⟨24 + i.val, by omega⟩ : Fin 48)) := by
        apply ext_getElem (by simp) fun i h1 h2 => by
          by_cases hi : i < 24
          · rw [getElem_append_left
              (by simp only [length_map, length_finRange]; omega)]
            simp
          · rw [getElem_append_right (by simp; omega)]; ext; simp; omega
      rw [h48, flatMap_append, flatMap_map, flatMap_map]
    rw [hsplit48, List.append_assoc, kPrAp, kPrAp]
    let KA := kProd ((finRange 24).flatMap fun i : Fin 24 =>
      [Ks ⟨i.val, by omega⟩, detK (g ⟨i.val, by omega⟩)])
    let KB := kProd ((finRange 24).flatMap fun i : Fin 24 =>
      [Ks ⟨24 + i.val, by omega⟩, detK (g ⟨24 + i.val, by omega⟩)])
    let KC := kProd [Kend]
    have hdsA : IsDoublyStochastic KA := dsPrd _ fun K hK => by
      rcases mem_flatMap.mp hK with ⟨_, _, hKi⟩
      simp only [mem_cons, not_mem_nil, or_false] at hKi
      rcases hKi with rfl | rfl <;> [exact hKds _; exact hdet_ds _]
    have hdsB : IsDoublyStochastic KB := dsPrd _ fun K hK => by
      rcases mem_flatMap.mp hK with ⟨_, _, hKi⟩
      simp only [mem_cons, not_mem_nil, or_false] at hKi
      rcases hKi with rfl | rfl <;> [exact hKds _; exact hdet_ds _]
    have hdsC : IsDoublyStochastic KC := dsPrd _ fun K hK => by
      rcases mem_singleton.mp hK with rfl; exact hKend_ds
    have hst₃ : cDiag ≤ KC pPre q := by
      rw [← hfin]; simpa [KC, kProd, kernComp, kernId] using hKend pPre kStar
    have hBC : cSub ^ 24 * cDiag ≤ kernComp KB KC pMid q :=
      le_trans (mul_le_mul hst₂ hst₃ (le_of_lt hcDiag_pos) (hdsB.1 _ _))
        (Finset.single_le_sum (fun y _ => mul_nonneg (hdsB.1 _ y) (hdsC.1 y _))
          (mem_univ pPre))
    have hdsBC := dsCmp hdsB hdsC
    have hABC : cSub ^ 24 * (cSub ^ 24 * cDiag) ≤ kernComp KA (kernComp KB KC) p q :=
      le_trans (mul_le_mul hst₁ hBC
        (le_of_lt (mul_pos (pow_pos hcSub_pos 24) hcDiag_pos)) (hdsA.1 _ _))
        (Finset.single_le_sum (fun y _ => mul_nonneg (hdsA.1 _ y) (hdsBC.1 y _))
          (mem_univ pMid))
    have hpow : cSub ^ 24 * (cSub ^ 24 * cDiag) = cGad := by dsimp only [cGad]; ring
    rwa [← hpow]
  have hAvgGaps : ∀ (m : ℕ) (Ks : Fin m → G0 × G0 → G0 × G0 → ℝ)
      (Gs : Fin m → G0 × G0 → G0 × G0 → ℝ) (Kend : G0 × G0 → G0 × G0 → ℝ) (p q : G0 × G0),
      (∀ i, IsRandRight (Gs i)) →
      (∀ g : Fin m → G0 × G0,
        cGad ≤ kProd (((finRange m).flatMap fun i => [Ks i, detK (g i)]) ++ [Kend])
          p q) →
      cGad ≤ kProd (((finRange m).flatMap fun i => [Ks i, Gs i]) ++ [Kend]) p q := by
    have hlin : ∀ (m : ℕ) (Ks : Fin m → G0 × G0 → G0 × G0 → ℝ)
        (μ : Fin m → G0 × G0 → ℝ) (Kend : G0 × G0 → G0 × G0 → ℝ) (p q : G0 × G0),
        kProd (((finRange m).flatMap fun i =>
          [Ks i, fun x y => μ i (x⁻¹ * y)]) ++ [Kend]) p q =
        ∑ g : Fin m → G0 × G0, (∏ i : Fin m, μ i (g i)) *
          kProd (((finRange m).flatMap fun i => [Ks i, detK (g i)]) ++ [Kend]) p q := by
      intro m; induction m with
      | zero =>
        intro Ks μ Kend p q
        simp only [finRange_zero, flatMap_nil, nil_append, Finset.univ_unique,
          Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      | succ m ih =>
        intro Ks μ Kend p q
        simp only [finRange_succ, flatMap_cons, flatMap_map, cons_append,
          nil_append, kProd, kernComp]
        have hih : ∀ y, kProd (((finRange m).flatMap fun i =>
            [Ks i.succ, fun a b => μ i.succ (a⁻¹ * b)]) ++ [Kend]) y q =
            ∑ g' : Fin m → G0 × G0, (∏ i : Fin m, μ i.succ (g' i)) *
              kProd (((finRange m).flatMap fun i =>
                [Ks i.succ, detK (g' i)]) ++ [Kend]) y q :=
          fun y => ih (fun i => Ks i.succ) (fun i => μ i.succ) Kend y q
        refine (sum_congr rfl fun x _ =>
          congrArg (Ks 0 p x * ·) (sum_congr rfl fun y _ =>
            congrArg (μ 0 (x⁻¹ * y) * ·) (hih y))).trans ?_
        have hstep1 : ∀ x : G0 × G0, ∑ y : G0 × G0, μ 0 (x⁻¹ * y) *
              (∑ g' : Fin m → G0 × G0, (∏ i : Fin m, μ i.succ (g' i)) *
                kProd (((finRange m).flatMap fun i =>
                  [Ks i.succ, detK (g' i)]) ++ [Kend]) y q) =
            ∑ g₀ : G0 × G0, ∑ g' : Fin m → G0 × G0, μ 0 g₀ * (∏ i : Fin m, μ i.succ (g' i)) *
                kProd (((finRange m).flatMap fun i =>
                  [Ks i.succ, detK (g' i)]) ++ [Kend]) (x * g₀) q := fun x =>
          (sum_equiv (mulLeft x)
            (fun g₀ => μ 0 g₀ * ∑ g' : Fin m → G0 × G0, (∏ i : Fin m, μ i.succ (g' i)) *
              kProd (((finRange m).flatMap fun i =>
                [Ks i.succ, detK (g' i)]) ++ [Kend]) (x * g₀) q)
            _ fun g₀ => by simp [mulLeft]).symm.trans
            (sum_congr rfl fun g₀ _ => by
              rw [mul_sum]; exact sum_congr rfl fun g' _ => by ring)
        let F : (Fin m → G0 × G0) → G0 × G0 → ℝ := fun g' z =>
          kProd (((finRange m).flatMap fun i => [Ks i.succ, detK (g' i)]) ++ [Kend]) z q
        let e : (Fin (m + 1) → G0 × G0) ≃ (G0 × G0) × (Fin m → G0 × G0) :=
          { toFun := fun g => (g 0, fun i => g i.succ)
            invFun := fun pr => Fin.cons pr.1 pr.2
            left_inv := fun g => by funext i; exact Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨_, _⟩ => rfl }
        have hrhs : (∑ g : Fin (m + 1) → G0 × G0, (∏ i : Fin (m + 1), μ i (g i)) *
              ∑ x, Ks 0 p x * ∑ y, detK (g 0) x y * F (fun i => g i.succ) y) =
            ∑ g₀ : G0 × G0, ∑ g' : Fin m → G0 × G0,
              (μ 0 g₀ * ∏ i : Fin m, μ i.succ (g' i)) *
                ∑ x, Ks 0 p x * ∑ y, detK g₀ x y * F g' y := by
          refine (sum_equiv e _ (fun pr : (G0 × G0) × (Fin m → G0 × G0) =>
            (μ 0 pr.1 * ∏ i : Fin m, μ i.succ (pr.2 i)) *
              ∑ x, Ks 0 p x * ∑ y, detK pr.1 x y * F pr.2 y)
            fun g => by rw [Fin.prod_univ_succ]; rfl).trans (sum_prod_type _)
        have hlhs : (∑ x : G0 × G0, Ks 0 p x *
            ∑ y : G0 × G0, μ 0 (x⁻¹ * y) * ∑ g' : Fin m → G0 × G0,
              (∏ i : Fin m, μ i.succ (g' i)) * F g' y) =
            ∑ g₀ : G0 × G0, ∑ x : G0 × G0, Ks 0 p x *
              ∑ g' : Fin m → G0 × G0, (μ 0 g₀ * ∏ i : Fin m, μ i.succ (g' i)) * F g' (x * g₀) := by
          refine (sum_congr rfl fun x _ => ?_).trans sum_comm
          rw [hstep1 x, mul_sum]
        rw [hlhs, hrhs]
        refine sum_congr rfl fun g₀ _ => ?_
        rw [sum_congr rfl fun x _ => mul_sum univ _ (Ks 0 p x), sum_comm]
        refine sum_congr rfl fun g' _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun x _ => by simp [detK]; ring
    intro m Ks Gs Kend p q hGrr hdet
    choose μ hnn hsum heq using hGrr
    have hGs : Gs = fun i x y => μ i (x⁻¹ * y) := funext fun i => funext fun x => funext (heq i x)
    rw [hGs, hlin]
    have hprod_sum : ∑ g : Fin m → G0 × G0, ∏ i : Fin m, μ i (g i) = 1 := by
      rw [← Fintype.prod_sum]; simp [hsum]
    calc cGad = ∑ g : Fin m → G0 × G0, (∏ i : Fin m, μ i (g i)) * cGad := by
            rw [← sum_mul, hprod_sum, one_mul]
      _ ≤ ∑ g : Fin m → G0 × G0, (∏ i : Fin m, μ i (g i)) *
            kProd (((finRange m).flatMap fun i => [Ks i, detK (g i)]) ++ [Kend]) p q :=
            sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_left (hdet g) (prod_nonneg fun i _ => hnn i (g i))
  let α₁ : ℝ := 1 - cGad * (card (G0 × G0) : ℝ)
  have hβ_mono := cpBMn D₀
  have hGad_doeblin : ∀ (len : ℕ) (M : Fin len → Fin 12 → Bool) (β : Fin 48 → ℕ)
      (hβ0 : D₀ ≤ β 0)
      (hβstep : ∀ s : Fin 47, β ⟨s.val, by omega⟩ + 2 * D₀ + 1 ≤ β ⟨s.val + 1, by omega⟩)
      (hβend : β 47 + 2 * D₀ + 1 ≤ len),
      (∀ s : Fin 48, ∃ q : Fin 12,
        M ⟨β s, by
          have := hβ_mono β hβstep s 47 (by have := s.isLt; omega); omega⟩ q = true) →
      HasDoeblin (kProd ((finRange len).map fun t => pairBlockKern (M t))) α₁ ∧
        α₁ < 1 := by
    intro len M β hβ0 hβstep hβend hβT1
    have hβlt : ∀ s : Fin 48, β s + 2 * D₀ + 1 ≤ len := fun s => by
      have := hβ_mono β hβstep s 47 (by have := s.isLt; omega); omega
    have hβge : ∀ s : Fin 48, D₀ ≤ β s := fun s =>
      le_trans hβ0 (hβ_mono β hβstep 0 s (Nat.zero_le _))
    let slice : ∀ (a l : ℕ), a + l ≤ len → List (G0 × G0 → G0 × G0 → ℝ) := fun a l h =>
      (finRange l).map fun i => pairBlockKern (M ⟨a + i.val, by omega⟩)
    have hslice_append : ∀ (a l₁ l₂ : ℕ) (h : a + (l₁ + l₂) ≤ len),
        slice a (l₁ + l₂) h = slice a l₁ (by omega) ++ slice (a + l₁) l₂ (by omega) := by
      intro a l₁ l₂ h
      apply ext_getElem (by simp [slice]) fun i h1 h2 => by
        by_cases hi : i < l₁
        · rw [getElem_append_left (by simpa only [slice, length_map, length_finRange] using hi)]
          simp only [slice, getElem_map, getElem_finRange]; rfl
        · rw [getElem_append_right (by simp [slice]; omega)]
          simp only [slice, length_map, length_finRange, getElem_map, getElem_finRange]
          congr 2; apply Fin.ext; dsimp; omega
    let Ks : Fin 48 → G0 × G0 → G0 × G0 → ℝ := fun s =>
      kProd (slice (β s - D₀) (2 * D₀ + 1) (by have := hβlt s; have := hβge s; omega))
    let gapLen : Fin 48 → ℕ := fun s =>
      if hs : s.val < 47 then (β ⟨s.val + 1, by omega⟩ - D₀) - (β s + D₀ + 1) else 0
    have hgap_ok : ∀ s : Fin 48, β s + D₀ + 1 + gapLen s ≤ len := fun s => by
      simp only [gapLen]; split_ifs with hs
      · have hst1 : β s + 2 * D₀ + 1 ≤ β ⟨s.val + 1, by omega⟩ := hβstep ⟨s.val, hs⟩
        have hlt1 := hβlt ⟨s.val + 1, by omega⟩; omega
      · have := hβlt s; omega
    let Gs : Fin 48 → G0 × G0 → G0 × G0 → ℝ := fun s =>
      kProd (slice (β s + D₀ + 1) (gapLen s) (hgap_ok s))
    let Kend : G0 × G0 → G0 × G0 → ℝ := kProd (slice (β 47 + D₀ + 1) D₀ (by omega))
    let coreStart := β 0 - D₀
    let coreEnd := β 47 + 2 * D₀ + 1
    have hcs_le : coreStart ≤ coreEnd := by
      have := hβ_mono β hβstep 0 47 (by omega); dsimp only [coreStart, coreEnd]; omega
    have hce_le : coreEnd ≤ len := hβend
    have hc_ok : coreStart + (coreEnd - coreStart) ≤ len := by omega
    have hslice_congr : ∀ {a₁ a₂ l₁ l₂ : ℕ} (h₁ : a₁ + l₁ ≤ len) (h₂ : a₂ + l₂ ≤ len),
        a₁ = a₂ → l₁ = l₂ → slice a₁ l₁ h₁ = slice a₂ l₂ h₂ := by
      rintro a _ l _ h₁ h₂ rfl rfl; rfl
    have hst_le : ∀ k : ℕ,
        (if h0 : k < 48 then β ⟨k, h0⟩ - D₀ else β 47 + D₀ + 1) ≤ coreEnd := by
      intro k; split_ifs with h0
      · have := hβ_mono β hβstep ⟨k, h0⟩ 47 (by omega); dsimp only [coreEnd]; omega
      · dsimp only [coreEnd]; omega
    have hcore_eq : kProd (slice coreStart (coreEnd - coreStart) hc_ok) =
        kProd (((finRange 48).flatMap fun s => [Ks s, Gs s]) ++ [Kend]) := by
      have hrec : ∀ r : ℕ, r ≤ 48 →
          let k := 48 - r
          let st := if h0 : k < 48 then β ⟨k, h0⟩ - D₀ else β 47 + D₀ + 1
          kProd (slice st (coreEnd - st) (by have := hst_le k; omega)) =
          kProd
            ((((finRange 48).drop k).flatMap fun s => [Ks s, Gs s]) ++ [Kend]) := by
        intro r; induction r with
        | zero =>
          intro _; dsimp only
          simp only [Nat.sub_zero, lt_self_iff_false, ↓reduceDIte,
            List.drop_eq_nil_of_le (by simp : (finRange 48).length ≤ 48),
            flatMap_nil, nil_append]
          have he := hslice_congr (a₁ := β 47 + D₀ + 1) (a₂ := β 47 + D₀ + 1)
            (l₁ := coreEnd - (β 47 + D₀ + 1)) (l₂ := D₀)
            (by dsimp only [coreEnd]; omega) (by omega) rfl (by dsimp only [coreEnd]; omega)
          rw [he]; funext x z; simp [Kend, kProd, kernComp, kernId]
        | succ r ih =>
          intro hr; dsimp only
          set k := 48 - (r + 1)
          have hk_lt : k < 48 := by omega
          have hnext : 48 - r = k + 1 := by omega
          have ih' := ih (by omega); dsimp only at ih'
          simp only [hnext] at ih'
          let sk : Fin 48 := ⟨k, hk_lt⟩
          have hdrop : (finRange 48).drop k = sk :: (finRange 48).drop (k + 1) := by
            rw [← List.getElem_cons_drop (by simpa only [length_finRange] using hk_lt)]; simp [sk]
          have h1ok : (if h0 : k < 48 then β ⟨k, h0⟩ - D₀ else β 47 + D₀ + 1) +
              (coreEnd - (if h0 : k < 48 then β ⟨k, h0⟩ - D₀ else β 47 + D₀ + 1)) ≤ len := by
            have := hst_le k; omega
          have h2ok : (β sk - D₀) + (coreEnd - (β sk - D₀)) ≤ len := by
            have hsk : β sk - D₀ ≤ coreEnd := by simpa [dif_pos hk_lt, sk] using hst_le k
            omega
          have hslice_hd := hslice_congr h1ok h2ok (dif_pos hk_lt) (by rw [dif_pos hk_lt])
          rw [hslice_hd, hdrop, flatMap_cons, cons_append]
          let nxt := if h1 : k + 1 < 48 then β ⟨k + 1, h1⟩ - D₀ else β 47 + D₀ + 1
          have hnxt_eq : (β sk - D₀) + (2 * D₀ + 1) + gapLen sk = nxt := by
            have hge : D₀ ≤ β ⟨k, hk_lt⟩ := hβge sk
            dsimp only [gapLen, nxt, sk]
            by_cases h47 : k < 47
            · have h1 : k + 1 < 48 := by omega
              have hst1 : β ⟨k, hk_lt⟩ + 2 * D₀ + 1 ≤ β ⟨k + 1, h1⟩ := hβstep ⟨k, h47⟩
              simp only [h47, h1, ↓reduceDIte]; omega
            · have h1 : ¬ k + 1 < 48 := by omega
              have hk47 : (⟨k, hk_lt⟩ : Fin 48) = 47 := Fin.ext (by dsimp; omega)
              simp only [h47, h1, ↓reduceDIte]; rw [hk47] at hge ⊢; omega
          have hnxt_le : nxt ≤ coreEnd := hst_le (k + 1)
          have hlen_sp : coreEnd - (β sk - D₀) =
              (2 * D₀ + 1) + (gapLen sk + (coreEnd - nxt)) := by omega
          have hmid_st : (β sk - D₀) + (2 * D₀ + 1) = β sk + D₀ + 1 := by
            have := hβge sk; omega
          have h0ok : (β sk - D₀) +
              ((2 * D₀ + 1) + (gapLen sk + (coreEnd - nxt))) ≤ len := by omega
          have hsp : slice (β sk - D₀) (coreEnd - (β sk - D₀)) h2ok =
              slice (β sk - D₀) (2 * D₀ + 1) (by omega) ++
              (slice (β sk + D₀ + 1) (gapLen sk) (hgap_ok sk) ++
               slice nxt (coreEnd - nxt) (by omega)) := by
            rw [hslice_congr h2ok h0ok rfl hlen_sp, hslice_append _ _ _ h0ok]
            refine congrArg₂ List.append rfl ?_
            rw [hslice_append _ _ _ (by omega)]
            exact congrArg₂ List.append (hslice_congr (by omega) (hgap_ok sk) hmid_st rfl)
              (hslice_congr (by omega) (by omega) hnxt_eq rfl)
          rw [hsp, kPrAp, kPrAp, ih']; rfl
      simpa [coreStart] using hrec 48 le_rfl
    have hds_slice : ∀ a l h, IsDoublyStochastic (kProd (slice a l h)) := fun a l h =>
      dsPrd _ fun K hK => by
        rcases mem_map.mp hK with ⟨_, _, rfl⟩; exact isDoublyStochastic_rightMul _
    have hcore_low : ∀ p q : G0 × G0,
        cGad ≤ kProd (slice coreStart (coreEnd - coreStart) hc_ok) p q := by
      intro p q; rw [hcore_eq]
      refine hAvgGaps 48 Ks Gs Kend p q (fun s => ?_) (fun g => ?_)
      · have hs_eq : slice (β s + D₀ + 1) (gapLen s) (hgap_ok s) =
            ((finRange (gapLen s)).map fun i =>
              M ⟨β s + D₀ + 1 + i.val, by have := hgap_ok s; omega⟩).map pairBlockKern := by
          simp [slice, map_map]
        dsimp only [Gs]; rw [hs_eq]; exact hRR_list _
      · refine hFullDet Ks g Kend
          (fun s => hds_slice _ _ (by have := hβlt s; have := hβge s; omega))
          (hds_slice _ _ (by omega)) (fun i p' τ hτ => ?_) (fun i p' τ hτ => ?_)
          (fun p' k => hDiag_step _ p' k) p q
        · let s : Fin 48 := ⟨i.val, by omega⟩
          refine hSub_left (fun t => M ⟨β s - D₀ + t.val, by
            have := hβlt s; have := hβge s; omega⟩) ?_ p' τ hτ
          have he : (⟨β s - D₀ + D₀, by have := hβlt s; have := hβge s; omega⟩ : Fin len) =
              ⟨β s, by have := hβlt s; omega⟩ := Fin.ext (sub_add_cancel (hβge s))
          simpa [he] using hβT1 s
        · let s : Fin 48 := ⟨24 + i.val, by omega⟩
          refine hSub_right (fun t => M ⟨β s - D₀ + t.val, by
            have := hβlt s; have := hβge s; omega⟩) ?_ p' τ hτ
          have he : (⟨β s - D₀ + D₀, by have := hβlt s; have := hβge s; omega⟩ : Fin len) =
              ⟨β s, by have := hβlt s; omega⟩ := Fin.ext (sub_add_cancel (hβge s))
          simpa [he] using hβT1 s
    rcases hasDoeblin_of_lower (hds_slice coreStart (coreEnd - coreStart) hc_ok)
      hcGad_pos hcore_low with ⟨hDcore, hα₁_lt⟩
    have hwrap : ((finRange len).map fun t => pairBlockKern (M t)) =
        slice 0 coreStart (by omega) ++ (slice coreStart (coreEnd - coreStart) hc_ok ++
           slice coreEnd (len - coreEnd) (by omega)) := by
      have htot : len = coreStart + ((coreEnd - coreStart) + (len - coreEnd)) := by omega
      have h1 := hslice_append 0 coreStart ((coreEnd - coreStart) + (len - coreEnd)) (by omega)
      have h2 := hslice_append coreStart (coreEnd - coreStart) (len - coreEnd) (by omega)
      have h0 : ((finRange len).map fun t => pairBlockKern (M t)) =
          slice 0 len (by omega) := by simp [slice]
      rw [h0, hslice_congr (by omega) (by omega) rfl htot, h1]
      refine congrArg₂ List.append rfl ?_
      rw [hslice_congr (by omega) (by omega) (zero_add coreStart) rfl, h2]
      exact congrArg₂ List.append rfl (hslice_congr (by omega) (by omega) (by omega) rfl)
    rw [hwrap, kPrAp, kPrAp]
    have hDtot := hasDoeblin_comp (hDbOn (hds_slice 0 coreStart (by omega)))
      (hasDoeblin_comp hDcore (hDbOn (hds_slice coreEnd (len - coreEnd) (by omega))))
    rw [one_mul, mul_one] at hDtot
    exact ⟨hDtot, hα₁_lt⟩
  have hα₁_props : 0 ≤ α₁ ∧ α₁ < 1 := by
    let β₀ : Fin 48 → ℕ := fun s => D₀ + s.val * (2 * D₀ + 1)
    rcases hGad_doeblin (97 * D₀ + 48) (fun _ _ => true) β₀ (by simp [β₀])
      (fun s => by dsimp [β₀]; nlinarith [s.isLt])
      (by dsimp [β₀]; omega) (fun _ => ⟨0, rfl⟩) with ⟨hD, hlt⟩
    exact ⟨hD.2.1, hlt⟩
  refine ⟨D₀, α₀, α₁, hD₀, hD_s.2.1, hα₀_lt, hα₁_props.1, hα₁_props.2, ?_, ?_⟩
  · intro R
    have hpow_D : ∀ q : ℕ,
        HasDoeblin (kProd (List.replicate (q * D₀) singleBlockKern)) (α₀ ^ q) := by
      intro q; induction q with
      | zero => simpa [kProd] using hDbOn (dsIdK (Ω := G0))
      | succ q ih =>
        rw [Nat.succ_mul, add_comm, replicate_add, kPrAp, pow_succ']
        exact hasDoeblin_comp hD_s ih
    have hsplit : R = (R / D₀) * D₀ + R % D₀ := by rw [mul_comm]; exact (Nat.div_add_mod R D₀).symm
    have hrem : HasDoeblin (kProd (List.replicate (R % D₀) singleBlockKern)) 1 :=
      hDbOn (dsPrd _ fun K hK =>
        (List.eq_of_mem_replicate hK) ▸ isDoublyStochastic_rightMul blockG0)
    have h12 := hasDoeblin_comp (hpow_D (R / D₀)) hrem
    rw [mul_one, ← kPrAp, ← replicate_add, ← hsplit] at h12
    exact h12
  · exact cpDFG D₀ α₁ hGad_doeblin

private lemma fPrLe {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfa := hf a (mem_insert_self a s)
    have hga := le_trans hfa (hfg a (mem_insert_self a s))
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hga

private lemma transitive_fiber_card {Γ X : Type*} [Group Γ] [Fintype Γ] [Fintype X] [DecidableEq X]
    (act : Γ → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : Γ, act g x = y) (x₀ y : X) :
    ((univ.filter fun g : Γ => act g x₀ = y).card : ℝ) * (card X : ℝ) =
      (card Γ : ℝ) := by
  have heq : ∀ z : X, (univ.filter fun g : Γ => act g x₀ = z).card =
      (univ.filter fun g : Γ => act g x₀ = y).card := by
    intro z; rcases htrans y z with ⟨k, rfl⟩
    refine card_bij (fun g _ => k⁻¹ * g) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
    · intro g hg; simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [hmul, hg, ← hmul, inv_mul_cancel, hone]
    · intro g hg; refine ⟨k * g, ?_, by group⟩
      simp only [mem_filter, mem_univ, true_and] at hg ⊢; rw [hmul, hg]
  have hsum := card_eq_sum_card_fiberwise
    (s := (univ : Finset Γ)) (t := (univ : Finset X))
    (f := fun g => act g x₀) (fun _ _ => mem_univ _)
  simp_rw [card_univ, heq] at hsum
  rw [sum_const, card_univ, smul_eq_mul, mul_comm] at hsum
  exact_mod_cast hsum.symm

private lemma doeblin_pushforward_bounds {Γ X : Type*} [Group Γ] [Fintype Γ] [Nonempty Γ]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (act : Γ → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : Γ, act g x = y)
    {K : Γ → Γ → ℝ} {α : ℝ} (hD : HasDoeblin K α) (x₀ y : X) :
    let fib := univ.filter fun g : Γ => act g x₀ = y
    (1 - α) / (card X : ℝ) ≤ ∑ g ∈ fib, K 1 g ∧
      ∑ g ∈ fib, K 1 g ≤ (1 + (card X : ℝ) * α) / (card X : ℝ) := by
  classical
  intro fib
  have hX : (0 : ℝ) < card X := cast_pos.mpr card_pos
  have hΓ : (0 : ℝ) < card Γ := cast_pos.mpr card_pos
  have hfib : (fib.card : ℝ) / (card Γ : ℝ) = 1 / (card X : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hΓ) (ne_of_gt hX), one_mul]
    exact transitive_fiber_card act hone hmul htrans x₀ y
  refine ⟨?_, ?_⟩
  · calc (1 - α) / (card X : ℝ)
        = (fib.card : ℝ) * ((1 - α) / (card Γ : ℝ)) := by
            rw [mul_div_assoc', mul_comm, mul_div_assoc, hfib]; ring
      _ = ∑ _g ∈ fib, (1 - α) / (card Γ : ℝ) := by simp
      _ ≤ ∑ g ∈ fib, K 1 g := sum_le_sum fun g _ => hD.2.2.2 1 g
  · have hcomp : ∑ g ∈ fib, K 1 g + ∑ g ∈ fibᶜ, (1 - α) / (card Γ : ℝ) ≤ 1 := by
      calc ∑ g ∈ fib, K 1 g + ∑ g ∈ fibᶜ, (1 - α) / (card Γ : ℝ)
          ≤ ∑ g ∈ fib, K 1 g + ∑ g ∈ fibᶜ, K 1 g :=
              add_le_add le_rfl (sum_le_sum fun g _ => hD.2.2.2 1 g)
        _ = ∑ g : Γ, K 1 g := Finset.sum_add_sum_compl fib _
        _ = 1 := hD.1.2.1 1
    have hcc : ((fibᶜ : Finset Γ).card : ℝ) = (card Γ : ℝ) - (fib.card : ℝ) := by
      rw [Finset.card_compl, cast_sub (card_le_univ fib)]
    rw [sum_const, nsmul_eq_mul, hcc] at hcomp
    have hval : ((card Γ : ℝ) - (fib.card : ℝ)) * ((1 - α) / (card Γ : ℝ)) =
        (1 - α) - (1 - α) / (card X : ℝ) := by
      rw [sub_mul, mul_div_cancel₀ _ (ne_of_gt hΓ), mul_div_assoc', mul_comm, mul_div_assoc, hfib]
      ring
    have htarget : 1 - ((1 - α) - (1 - α) / (card X : ℝ)) ≤
        (1 + (card X : ℝ) * α) / (card X : ℝ) := by
      have : 0 ≤ α / (card X : ℝ) := div_nonneg hD.2.1 (le_of_lt hX)
      have heq : 1 - ((1 - α) - (1 - α) / (card X : ℝ)) =
          (1 + (card X : ℝ) * α) / (card X : ℝ) - α / (card X : ℝ) := by
        field_simp [ne_of_gt hX]; ring
      linarith
    linarith

private def streamG0 (R : ℕ) (w : Fin (12 * R) → RowCode) : G0 :=
  ((finRange R).map fun β =>
    blockG0 (fun q : Fin 12 => w ⟨12 * β.val + q.val, by omega⟩)).prod

private lemma smFbC {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (Q : β → Prop) [DecidablePred Q] :
    (∑ b ∈ univ.filter Q, (univ.filter fun a : α => f a = b).card) =
      (univ.filter fun a : α => Q (f a)).card := by
  rw [card_eq_sum_card_fiberwise
    (s := univ.filter fun a : α => Q (f a)) (t := univ.filter Q) (f := f)
    (fun _ ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)]
  refine sum_congr rfl fun b hb => congrArg Finset.card (Finset.ext fun a => ?_)
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hb).2, h⟩, And.right⟩

private lemma sG0TM {X : Type*}
    (act : G0 → X → X) (x₀ : X) (R b M₀ : ℕ) (hM₀_pos : 0 < M₀) :
    let S := 12 * R
    let Ω₁ := Fin S → Fin M₀ → Fin b → RowCode
    let Hits : Ω₁ → (Fin S → Fin M₀) → (Fin b → X) → Prop := fun C t y =>
      ∀ ℓ : Fin b, act (streamG0 R (fun q => C q (t q) ℓ)) x₀ = y ℓ
    let p₁ : X → ℝ := fun z => uProb (fun w : Fin S → RowCode => act (streamG0 R w) x₀ = z)
    let qJ : Finset (Fin S) → X → ℝ := fun J z =>
      uProb (fun uv : (Fin S → RowCode) × (Fin S → RowCode) =>
        act (streamG0 R uv.1) x₀ = z ∧
        act (streamG0 R (fun q => if q ∈ J then uv.2 q else uv.1 q)) x₀ = z)
    (∀ (t : Fin S → Fin M₀) (y : Fin b → X),
      uProb (fun C : Ω₁ => Hits C t y) = ∏ ℓ : Fin b, p₁ (y ℓ)) ∧
    (∀ (t₁ t₂ : Fin S → Fin M₀) (y : Fin b → X), uProb (fun C : Ω₁ => Hits C t₁ y ∧ Hits C t₂ y) =
        ∏ ℓ : Fin b, qJ (univ.filter fun q : Fin S => t₁ q ≠ t₂ q) (y ℓ)) := by
  classical
  have : NeZero M₀ := ⟨Nat.ne_of_gt hM₀_pos⟩
  intro S Ω₁ Hits p₁ qJ
  have hfirst_mom : ∀ (t : Fin S → Fin M₀) (y : Fin b → X),
      uProb (fun C : Ω₁ => Hits C t y) = ∏ ℓ : Fin b, p₁ (y ℓ) := by
    intro t y
    let Rest := (q : Fin S) → {s : Fin M₀ // s ≠ t q} → Fin b → RowCode
    let split : Ω₁ ≃ (Fin b → Fin S → RowCode) × Rest :=
      { toFun := fun C => (fun ℓ q => C q (t q) ℓ, fun q s ℓ => C q s.1 ℓ)
        invFun := fun pr q s ℓ => if h : s = t q then pr.1 ℓ q else pr.2 q ⟨s, h⟩ ℓ
        left_inv := fun C => by
          funext q s ℓ
          by_cases h : s = t q
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨_, _⟩ =>
          Prod.ext (by funext ℓ q; simp) (by funext q ⟨s, hs⟩ ℓ; simp [hs]) }
    have hps : uProb (fun C : Ω₁ => Hits C t y) = uProb (fun a : Fin b → Fin S → RowCode =>
          ∀ ℓ : Fin b, act (streamG0 R (a ℓ)) x₀ = y ℓ) := by
      simp only [uPrEq]
      have hcd : (card Ω₁ : ℝ) =
          (card (Fin b → Fin S → RowCode) : ℝ) * (card Rest : ℝ) := by
        rw [card_congr split, card_prod, cast_mul]
      have hflt : (univ.filter fun C : Ω₁ => Hits C t y).card =
          (univ.filter fun a : Fin b → Fin S → RowCode =>
            ∀ ℓ : Fin b, act (streamG0 R (a ℓ)) x₀ = y ℓ).card * card Rest := by
        rw [← card_univ, ← card_product]
        refine card_bij (fun C _ => split C)
          (fun C hC => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hC).2⟩, mem_univ _⟩)
          (fun _ _ _ _ h => split.injective h)
          (fun pr hpr => ⟨split.symm pr, mem_filter.mpr ⟨mem_univ _, by
            simpa [split, Hits] using (mem_filter.mp (mem_product.mp hpr).1).2⟩,
            split.apply_symm_apply pr⟩)
      have hRne : (card Rest : ℝ) ≠ 0 := cast_ne_zero.mpr card_ne_zero
      rw [hcd, hflt, cast_mul, mul_div_mul_right _ _ hRne]
    rw [hps]
    simp only [p₁, uPrEq, prod_div_distrib, card_pi, cast_prod]
    congr 1; rw [← cast_prod, ← card_piFinset]
    exact congrArg Nat.cast
      (congrArg Finset.card (Finset.ext fun a => by rw [mem_piFinset]; simp))
  have hsecond_mom : ∀ (t₁ t₂ : Fin S → Fin M₀) (y : Fin b → X),
      let J := univ.filter fun q : Fin S => t₁ q ≠ t₂ q
      uProb (fun C : Ω₁ => Hits C t₁ y ∧ Hits C t₂ y) = ∏ ℓ : Fin b, qJ J (y ℓ) := by
    intro t₁ t₂ y J
    let Active := Fin b → (Fin S → RowCode) × (Fin S → RowCode)
    let Rest1 := (q : Fin S) → {s : Fin M₀ // s ≠ t₁ q ∧ s ≠ t₂ q} → Fin b → RowCode
    let Dummy := {q : Fin S // q ∉ J} → Fin b → RowCode
    let eqv : Ω₁ × Dummy ≃ Active × Rest1 :=
      { toFun := fun ⟨C, dm⟩ =>
          (fun ℓ => (fun q => C q (t₁ q) ℓ,
                     fun q => if h : q ∈ J then C q (t₂ q) ℓ else dm ⟨q, h⟩ ℓ),
           fun q s ℓ => C q s.1 ℓ)
        invFun := fun ⟨ac, r⟩ =>
          (fun q s ℓ =>
            if h1 : s = t₁ q then (ac ℓ).1 q
            else if h2 : s = t₂ q then (ac ℓ).2 q
            else r q ⟨s, h1, h2⟩ ℓ,
           fun q ℓ => (ac ℓ).2 q.1)
        left_inv := fun ⟨C, dm⟩ => by
          refine Prod.ext (funext fun q => funext fun s => funext fun ℓ => ?_)
            (funext fun ⟨q, hq⟩ => funext fun ℓ => by simp [hq])
          by_cases h1 : s = t₁ q
          · subst h1; simp
          · by_cases h2 : s = t₂ q
            · subst h2
              have hJ : q ∈ J := mem_filter.mpr ⟨mem_univ _, Ne.symm h1⟩
              simp [h1, hJ]
            · simp [h1, h2]
        right_inv := fun ⟨ac, r⟩ => by
          refine Prod.ext (funext fun ℓ => Prod.ext (by funext q; simp) (funext fun q => ?_))
            (by funext q ⟨s, hs1, hs2⟩ ℓ; simp [hs1, hs2])
          by_cases hJ : q ∈ J
          · have hne : t₂ q ≠ t₁ q := (mem_filter.mp hJ).2.symm
            simp [hJ, hne]
          · simp [hJ] }
    let PAct : Active → Prop := fun ac => ∀ ℓ : Fin b, act (streamG0 R (ac ℓ).1) x₀ = y ℓ ∧
      act (streamG0 R (fun q => if q ∈ J then (ac ℓ).2 q else (ac ℓ).1 q)) x₀ = y ℓ
    have hpe : uProb (fun C : Ω₁ => Hits C t₁ y ∧ Hits C t₂ y) = uProb PAct := by
      simp only [uPrEq]
      have hcd_n : card Ω₁ * card Dummy = card Active * card Rest1 :=
        (card_prod Ω₁ Dummy).symm.trans
          ((card_congr eqv).trans (card_prod Active Rest1))
      have hcd : (card Ω₁ : ℝ) * (card Dummy : ℝ) =
          (card Active : ℝ) * (card Rest1 : ℝ) := by exact_mod_cast hcd_n
      have hflt : (univ.filter fun C : Ω₁ => Hits C t₁ y ∧ Hits C t₂ y).card * card Dummy =
          (univ.filter PAct).card * card Rest1 := by
        rw [← card_univ (α := Dummy), ← card_product, ← card_univ (α := Rest1), ← card_product]
        refine card_bij (fun p _ => eqv p) ?_ (fun _ _ _ _ h => eqv.injective h) ?_
        · rintro ⟨C, dm⟩ hp
          have hC := (mem_filter.mp (mem_product.mp hp).1).2
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun ℓ =>
            ⟨hC.1 ℓ, ?_⟩⟩, mem_univ _⟩
          convert hC.2 ℓ using 3; funext q
          by_cases hJ : q ∈ J
          · simp [eqv, hJ]
          · have heq : t₁ q = t₂ q := Classical.byContradiction fun h =>
              hJ (mem_filter.mpr ⟨mem_univ _, h⟩)
            simp [eqv, hJ, heq]
        · rintro ⟨ac, r⟩ hp
          have hac := (mem_filter.mp (mem_product.mp hp).1).2
          refine ⟨eqv.symm (ac, r), mem_product.mpr
            ⟨mem_filter.mpr ⟨mem_univ _, fun ℓ => by simpa [eqv] using (hac ℓ).1,
              fun ℓ => ?_⟩, mem_univ _⟩, eqv.apply_symm_apply _⟩
          convert (hac ℓ).2 using 3; funext q
          by_cases hJ : q ∈ J
          · simp [eqv, hJ, (mem_filter.mp hJ).2.symm]
          · have heq : t₂ q = t₁ q := Classical.byContradiction fun h =>
              hJ (mem_filter.mpr ⟨mem_univ _, Ne.symm h⟩)
            simp [eqv, hJ, heq]
      have hD : (card Dummy : ℝ) ≠ 0 := cast_ne_zero.mpr card_ne_zero
      have hR : (card Rest1 : ℝ) ≠ 0 := cast_ne_zero.mpr card_ne_zero
      have hΩ : (card Ω₁ : ℝ) ≠ 0 := cast_ne_zero.mpr card_ne_zero
      have hA : (card Active : ℝ) ≠ 0 := cast_ne_zero.mpr card_ne_zero
      rw [div_eq_div_iff hΩ hA]
      have hfr : ((univ.filter fun C : Ω₁ => Hits C t₁ y ∧ Hits C t₂ y).card : ℝ) *
          (card Dummy : ℝ) =
        ((univ.filter PAct).card : ℝ) * (card Rest1 : ℝ) := by exact_mod_cast hflt
      have h1 := congrArg₂ (· * ·) hfr hcd.symm
      have h2 : (((univ.filter fun C : Ω₁ => Hits C t₁ y ∧ Hits C t₂ y).card : ℝ) *
          (card Active : ℝ) -
          ((univ.filter PAct).card : ℝ) * (card Ω₁ : ℝ)) *
          ((card Dummy : ℝ) * (card Rest1 : ℝ)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hD hR))
    rw [hpe]
    simp only [PAct, qJ, uPrEq, prod_div_distrib]
    congr 1
    · rw [← cast_prod, ← card_piFinset]
      exact congrArg Nat.cast
        (congrArg Finset.card (Finset.ext fun ac => by rw [mem_piFinset]; simp))
    · change (card (Fin b → (Fin S → RowCode) × (Fin S → RowCode)) : ℝ) = _
      rw [card_pi, cast_prod]
  exact ⟨hfirst_mom, hsecond_mom⟩

private lemma sG0PD {X : Type*} [Fintype X] (_ : Nonempty X)
    (act : G0 → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : G0, act g x = y) (x₀ : X)
    (D₀ R : ℕ) (α₁ : ℝ)
    (hDpair : ∀ (R' : ℕ) (M : Fin R' → Fin 12 → Bool),
      HasDoeblin (kProd ((finRange R').map fun β => pairBlockKern (M β)))
        (α₁ ^ (((univ.filter fun β : Fin R' => ∃ q : Fin 12, M β q = true).card -
          3 * D₀) / (97 * D₀ + 48))))
    (J : Finset (Fin (12 * R))) (z : X) :
    ∃ T₁ : ℕ, J.card ≤ 12 * T₁ ∧
      uProb (fun uv : (Fin (12 * R) → RowCode) × (Fin (12 * R) → RowCode) =>
        act (streamG0 R uv.1) x₀ = z ∧
        act (streamG0 R (fun q => if q ∈ J then uv.2 q else uv.1 q)) x₀ = z) ≤
      (1 + (card X : ℝ) ^ 2 * α₁ ^ ((T₁ - 3 * D₀) / (97 * D₀ + 48))) /
        (card X : ℝ) ^ 2 := by
  classical
  let S := 12 * R
  let cX : ℝ := card X
  have hidx : ∀ (β : Fin R) (q : Fin 12), 12 * β.val + q.val < S := fun β q => by
    have := β.isLt; have := q.isLt; change _ < 12 * R; omega
  let eFlat : (Fin S → RowCode) ≃ (Fin R → Fin 12 → RowCode) :=
    { toFun := fun w β q => w ⟨12 * β.val + q.val, hidx β q⟩
      invFun := fun u s =>
        u ⟨s.val / 12, by have : s.val < 12 * R := s.isLt; omega⟩ ⟨s.val % 12, by omega⟩
      left_inv := fun w => funext fun s => congrArg w (Fin.ext (by dsimp; omega))
      right_inv := fun u => funext fun β => funext fun q => by
        have h1 : (12 * β.val + q.val) / 12 = β.val := by omega
        have h2 : (12 * β.val + q.val) % 12 = q.val := by omega
        exact congrArg₂ u (Fin.ext h1) (Fin.ext h2) }
  let Mmask : Fin R → Fin 12 → Bool := fun β q =>
    if (⟨12 * β.val + q.val, hidx β q⟩ : Fin S) ∈ J then true else false
  let Tset := univ.filter fun β : Fin R => ∃ q : Fin 12, Mmask β q = true
  have hr_le : J.card ≤ 12 * Tset.card := by
    have hsub : J ⊆ Tset.biUnion fun β => univ.image fun q : Fin 12 =>
        (⟨12 * β.val + q.val, hidx β q⟩ : Fin S) := fun s hs => by
      rw [mem_biUnion]
      let β : Fin R := ⟨s.val / 12, by have : s.val < 12 * R := s.isLt; omega⟩
      let q : Fin 12 := ⟨s.val % 12, by omega⟩
      have hsq : (⟨12 * β.val + q.val, hidx β q⟩ : Fin S) = s := Fin.ext (by dsimp [β, q]; omega)
      exact ⟨β, mem_filter.mpr ⟨mem_univ _, q, by simp [Mmask, hsq, hs]⟩,
        mem_image.mpr ⟨q, mem_univ _, hsq⟩⟩
    calc J.card ≤ (Tset.biUnion _).card := card_le_card hsub
      _ ≤ ∑ _β ∈ Tset, 12 := le_trans card_biUnion_le
          (sum_le_sum fun _ _ => le_trans card_image_le (by simp))
      _ = 12 * Tset.card := by simp [mul_comm]
  let act2 : G0 × G0 → X × X → X × X := fun g x => (act g.1 x.1, act g.2 x.2)
  have hX2ne : Nonempty (X × X) := ⟨(x₀, x₀)⟩
  have hub := (@doeblin_pushforward_bounds (G0 × G0) (X × X) _ _ inferInstance _ hX2ne _
    act2 (fun ⟨x₁, x₂⟩ => Prod.ext (hone x₁) (hone x₂))
    (fun g h ⟨x₁, x₂⟩ => Prod.ext (hmul g.1 h.1 x₁) (hmul g.2 h.2 x₂))
    (fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ => by
      rcases htrans x₁ y₁ with ⟨g₁, rfl⟩; rcases htrans x₂ y₂ with ⟨g₂, rfl⟩
      exact ⟨(g₁, g₂), rfl⟩)
    _ _ (hDpair R Mmask) (x₀, x₀) (z, z)).2
  refine ⟨Tset.card, hr_le, ?_⟩
  have hcX2 : (card (X × X) : ℝ) = cX ^ 2 := by simp [cX, sq]
  rw [hcX2] at hub; refine le_of_eq_of_le ?_ hub
  simp_rw [pairBlockKern, rkPrb, one_mul, uPrEq, ← smDvE]
  let e2 : ((Fin S → RowCode) × (Fin S → RowCode)) ≃ (Fin R → BlkSm) :=
    { toFun := fun uv β => (eFlat uv.1 β, eFlat uv.2 β)
      invFun := fun ω => (eFlat.symm fun β => (ω β).1, eFlat.symm fun β => (ω β).2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ω => by funext β; simp }
  have hcd : (card (Fin R → BlkSm) : ℝ) = (card ((Fin S → RowCode) × (Fin S → RowCode)) : ℝ) :=
    by exact_mod_cast card_congr e2.symm
  rw [hcd]; congr 1; rw [← cast_sum]; congr 1
  let P2 : (Fin R → BlkSm) → G0 × G0 := fun ω =>
    ((finRange R).map fun i => coupledBlockFn (Mmask i) (ω i)).prod
  rw [smFbC P2 (fun g : G0 × G0 => act2 g (x₀, x₀) = (z, z))]
  have hpp : ∀ (Lr : List (Fin R)) (f₁ f₂ : Fin R → G0),
      (Lr.map fun i => (f₁ i, f₂ i)).prod = ((Lr.map f₁).prod, (Lr.map f₂).prod) := by
    intro Lr f₁ f₂; induction Lr with | nil => rfl | cons i Lr ih => simp [ih]
  refine card_bij (fun uv _ => e2 uv) ?_ (fun _ _ _ _ h => e2.injective h) ?_
  · rintro ⟨u, v⟩ huv
    simp only [mem_filter, mem_univ, true_and, act2, P2, coupledBlockFn,
      hpp, Prod.mk.injEq] at huv ⊢
    refine ⟨huv.1, ?_⟩; rw [← huv.2]
    refine congrArg (act · x₀) (congrArg List.prod (map_congr_left fun β _ =>
      congrArg blockG0 (funext fun q => ?_)))
    by_cases hmem : (⟨12 * β.val + q.val, hidx β q⟩ : Fin S) ∈ J <;>
      simp [e2, eFlat, Mmask, hmem]
  · intro ω hω
    refine ⟨e2.symm ω, ?_, e2.apply_symm_apply ω⟩
    simp only [mem_filter, mem_univ, true_and, act2, P2, coupledBlockFn,
      hpp, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, ?_⟩
    · rw [← hω.1]
      refine congrArg (act · x₀) (congrArg List.prod (map_congr_left fun β _ =>
        congrArg blockG0 (funext fun q => ?_)))
      exact congrFun (congrFun (eFlat.apply_symm_apply fun b => (ω b).1) β) q
    · rw [← hω.2]
      refine congrArg (act · x₀) (congrArg List.prod (map_congr_left fun β _ =>
        congrArg blockG0 (funext fun q => ?_)))
      have h1 : (e2.symm ω).1 ⟨12 * β.val + q.val, hidx β q⟩ = (ω β).1 q :=
        congrFun (congrFun (eFlat.apply_symm_apply fun b => (ω b).1) β) q
      have h2 : (e2.symm ω).2 ⟨12 * β.val + q.val, hidx β q⟩ = (ω β).2 q :=
        congrFun (congrFun (eFlat.apply_symm_apply fun b => (ω b).2) β) q
      by_cases hmem : (⟨12 * β.val + q.val, hidx β q⟩ : Fin S) ∈ J
      · simp only [Mmask, hmem, ↓reduceIte]; exact h2
      · simp only [Mmask, hmem, ↓reduceIte, Bool.false_eq_true]; exact h1

private lemma sG0Mm {X : Type*} [Fintype X]
    (hXne : Nonempty X)
    (act : G0 → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : G0, act g x = y) (x₀ : X)
    (D₀ R b M₀ : ℕ) (hM₀_pos : 0 < M₀) (α₀ α₁ : ℝ)
    (hDsingle : ∀ R' : ℕ, HasDoeblin (kProd (List.replicate R' singleBlockKern))
      (α₀ ^ (R' / D₀)))
    (hDpair : ∀ (R' : ℕ) (M : Fin R' → Fin 12 → Bool),
      HasDoeblin (kProd ((finRange R').map fun β => pairBlockKern (M β)))
        (α₁ ^ (((univ.filter fun β : Fin R' => ∃ q : Fin 12, M β q = true).card -
          3 * D₀) / (97 * D₀ + 48)))) :
    let S := 12 * R
    let cX : ℝ := card X
    let Ω₁ := Fin S → Fin M₀ → Fin b → RowCode
    let Hits : Ω₁ → (Fin S → Fin M₀) → (Fin b → X) → Prop := fun C t y =>
      ∀ ℓ : Fin b, act (streamG0 R (fun q => C q (t q) ℓ)) x₀ = y ℓ
    let p₁ : X → ℝ := fun z =>
      uProb (fun w : Fin S → RowCode => act (streamG0 R w) x₀ = z)
    let qJ : Finset (Fin S) → X → ℝ := fun J z =>
      uProb (fun uv : (Fin S → RowCode) × (Fin S → RowCode) =>
        act (streamG0 R uv.1) x₀ = z ∧
        act (streamG0 R (fun q => if q ∈ J then uv.2 q else uv.1 q)) x₀ = z)
    (∀ z : X, (1 - α₀ ^ (R / D₀)) / cX ≤ p₁ z) ∧
    (∀ (J : Finset (Fin S)) (z : X), qJ J z ≤ p₁ z) ∧
    (∀ z : X, qJ univ z = p₁ z ^ 2) ∧
    (∀ (J : Finset (Fin S)) (z : X), ∃ T₁ : ℕ, J.card ≤ 12 * T₁ ∧
      qJ J z ≤ (1 + cX ^ 2 * α₁ ^ ((T₁ - 3 * D₀) / (97 * D₀ + 48))) / cX ^ 2) ∧
    (∀ (t : Fin S → Fin M₀) (y : Fin b → X),
      uProb (fun C : Ω₁ => Hits C t y) = ∏ ℓ : Fin b, p₁ (y ℓ)) ∧
    (∀ (t₁ t₂ : Fin S → Fin M₀) (y : Fin b → X), uProb (fun C : Ω₁ => Hits C t₁ y ∧ Hits C t₂ y) =
        ∏ ℓ : Fin b, qJ (univ.filter fun q : Fin S => t₁ q ≠ t₂ q) (y ℓ)) := by
  classical
  have : NeZero M₀ := ⟨Nat.ne_of_gt hM₀_pos⟩
  intro S cX Ω₁ Hits p₁ qJ
  let eFlat : (Fin S → RowCode) ≃ (Fin R → Fin 12 → RowCode) :=
    { toFun := fun w β q =>
        w ⟨12 * β.val + q.val, by have := β.isLt; have := q.isLt; change _ < 12 * R; omega⟩
      invFun := fun u s =>
        u ⟨s.val / 12, by have : s.val < 12 * R := s.isLt; omega⟩ ⟨s.val % 12, by omega⟩
      left_inv := fun w => by
        funext s; dsimp only; exact congrArg w (Fin.ext (by dsimp; omega))
      right_inv := fun u => by
        funext β q; dsimp only
        have hβ : (⟨(12 * β.val + q.val) / 12, by have := β.isLt; have := q.isLt; omega⟩ : Fin R) =
            β := Fin.ext (by dsimp; have := q.isLt; omega)
        have hq : (⟨(12 * β.val + q.val) % 12, by omega⟩ : Fin 12) = q :=
          Fin.ext (by dsimp; have := q.isLt; omega)
        rw [hβ, hq] }
  have hp₁_lb : ∀ z : X, (1 - α₀ ^ (R / D₀)) / cX ≤ p₁ z := by
    intro z
    have hK := (@doeblin_pushforward_bounds G0 X _ _ inferInstance _ hXne _
      act hone hmul htrans _ _ (hDsingle R) x₀ z).1
    refine le_trans hK (le_of_eq ?_)
    have hrep : List.replicate R singleBlockKern =
        (finRange R).map fun _ => rightMulKern blockG0 := by
      rw [List.map_const', length_finRange]; rfl
    simp_rw [hrep, rkPrb, one_mul, uPrEq, ← smDvE]
    have hcd : (card (Fin R → Fin 12 → RowCode) : ℝ) =
        (card (Fin S → RowCode) : ℝ) := by exact_mod_cast card_congr eFlat.symm
    rw [hcd]; congr 1; rw [← cast_sum]; congr 1
    have hseq := smFbC (fun u : Fin R → Fin 12 → RowCode =>
        ((finRange R).map fun i => blockG0 (u i)).prod) (fun g : G0 => act g x₀ = z)
    rw [hseq]
    refine card_bij (fun u _ => eFlat.symm u) ?_ (fun _ _ _ _ h => eFlat.symm.injective h) ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have : streamG0 R (eFlat.symm u) = ((finRange R).map fun i => blockG0 (u i)).prod := by
        change ((finRange R).map fun β => blockG0 (eFlat (eFlat.symm u) β)).prod = _
        rw [eFlat.apply_symm_apply]
      rwa [this]
    · intro w hw
      exact ⟨eFlat w, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, eFlat.symm_apply_apply w⟩
  have hqJ_triv : ∀ (J : Finset (Fin S)) (z : X), qJ J z ≤ p₁ z := by
    intro J z
    simp only [qJ, p₁, uPrEq, card_prod, cast_mul]
    have hW : (0 : ℝ) < card (Fin S → RowCode) := cast_pos.mpr card_pos
    have hsub : (univ.filter fun uv : (Fin S → RowCode) × (Fin S → RowCode) =>
        act (streamG0 R uv.1) x₀ = z ∧
        act (streamG0 R (fun q => if q ∈ J then uv.2 q else uv.1 q)) x₀ = z).card ≤
      (univ.filter fun w : Fin S → RowCode => act (streamG0 R w) x₀ = z).card *
        card (Fin S → RowCode) := by
      rw [← card_univ, ← card_product]
      exact card_le_card fun uv huv =>
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp huv).2.1⟩, mem_univ _⟩
    calc _ ≤ (((univ.filter fun w : Fin S → RowCode => act (streamG0 R w) x₀ = z).card : ℝ) *
            (card (Fin S → RowCode) : ℝ)) /
            ((card (Fin S → RowCode) : ℝ) * (card (Fin S → RowCode) : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hsub)
              (mul_nonneg (le_of_lt hW) (le_of_lt hW))
      _ = _ := by rw [mul_div_mul_right _ _ (ne_of_gt hW)]
  have hqJ_indep : ∀ z : X, qJ univ z = p₁ z ^ 2 := by
    intro z
    simp only [qJ, p₁, uPrEq, mem_univ, ↓reduceIte, sq, div_mul_div_comm, card_prod, cast_mul]
    congr 1; rw [← cast_mul, ← card_product]
    exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun ⟨u, v⟩ => by simp))
  rcases sG0TM act x₀ R b M₀ hM₀_pos with ⟨hfm, hsm⟩
  exact ⟨hp₁_lb, hqJ_triv, hqJ_indep, sG0PD hXne act hone hmul htrans x₀ D₀ R α₁ hDpair, hfm, hsm⟩

private lemma cvAmp {X : Type*} [Fintype X] (hXne : Nonempty X) (R b M₀ : ℕ)
    (hM₀_pos : 0 < M₀) (act : G0 → X → X) (x₀ : X)
    (hPZ : ∀ y : Fin b → X, uProb (fun C : Fin (12 * R) → Fin M₀ → Fin b → RowCode =>
        ¬ ∃ t : Fin (12 * R) → Fin M₀,
          ∀ ℓ : Fin b, act (streamG0 R (fun q => C q (t q) ℓ)) x₀ = y ℓ) ≤ 1 / 2) :
    let L := b * card X + 1
    let M := L * M₀
    ∃ table : Fin (12 * R) → Fin M → Fin b → RowCode,
      ∀ y : Fin b → X, ∃ sel : Fin (12 * R) → Fin M, ∀ ℓ : Fin b,
        act (streamG0 R (fun q => table q (sel q) ℓ)) x₀ = y ℓ := by
  classical
  have : NeZero M₀ := ⟨Nat.ne_of_gt hM₀_pos⟩
  let S := 12 * R
  let Ω₁ := Fin S → Fin M₀ → Fin b → RowCode
  let Hits : Ω₁ → (Fin S → Fin M₀) → (Fin b → X) → Prop := fun C t y =>
    ∀ ℓ : Fin b, act (streamG0 R (fun q => C q (t q) ℓ)) x₀ = y ℓ
  intro L M
  let ΩL := Fin L → Ω₁
  have hfail_y : ∀ y : Fin b → X, ((univ.filter fun Cs : ΩL =>
          ∀ lam : Fin L, ¬ ∃ t : Fin S → Fin M₀, Hits (Cs lam) t y).card : ℝ) ≤
        (1 / 2 : ℝ) ^ L * (card ΩL : ℝ) := by
    intro y
    have hprod : (univ.filter fun Cs : ΩL =>
        ∀ lam : Fin L, ¬ ∃ t : Fin S → Fin M₀, Hits (Cs lam) t y).card =
      ∏ _lam : Fin L, (univ.filter fun C : Ω₁ =>
        ¬ ∃ t : Fin S → Fin M₀, Hits C t y).card := by
      rw [← card_piFinset]
      exact congrArg Finset.card (Finset.ext fun Cs => by rw [mem_piFinset]; simp)
    have hone_p : ((univ.filter fun C : Ω₁ => ¬ ∃ t, Hits C t y).card : ℝ) ≤
        (1 / 2 : ℝ) * (card Ω₁ : ℝ) :=
      (div_le_iff₀ (cast_pos.mpr card_pos)).mp
        (by have h := hPZ y; rwa [uPrEq] at h)
    rw [hprod, cast_prod, prod_const, card_univ, card_fin]
    have hcd : (card ΩL : ℝ) = (card Ω₁ : ℝ) ^ L := by simp [ΩL]
    rw [hcd, ← mul_pow]; exact pow_le_pow_left₀ (cast_nonneg _) hone_p L
  have hpow2 : card X ^ b * 2 ≤ 2 ^ L := by
    calc card X ^ b * 2
        ≤ (2 ^ card X) ^ b * 2 :=
            mul_le_mul_right 2 (Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) b)
      _ = 2 ^ L := by rw [← pow_mul, mul_comm (card X) b, ← pow_succ]
  have hlt_all : (univ.filter fun Cs : ΩL =>
      ∃ y : Fin b → X, ∀ lam : Fin L, ¬ ∃ t : Fin S → Fin M₀, Hits (Cs lam) t y).card <
      card ΩL := by
    have hbi : (univ.filter fun Cs : ΩL =>
        ∃ y : Fin b → X, ∀ lam : Fin L, ¬ ∃ t, Hits (Cs lam) t y) =
      univ.biUnion fun y : Fin b → X =>
        univ.filter fun Cs : ΩL => ∀ lam : Fin L, ¬ ∃ t, Hits (Cs lam) t y := by
      ext Cs; simp
    have hle_r : ((univ.filter fun Cs : ΩL =>
        ∃ y : Fin b → X, ∀ lam : Fin L, ¬ ∃ t, Hits (Cs lam) t y).card : ℝ) ≤
      (card X : ℝ) ^ b * (1 / 2 : ℝ) ^ L * (card ΩL : ℝ) := by
      calc _ ≤ ∑ y : Fin b → X, ((univ.filter fun Cs : ΩL =>
              ∀ lam : Fin L, ¬ ∃ t, Hits (Cs lam) t y).card : ℝ) :=
              by exact_mod_cast (hbi ▸ card_biUnion_le)
        _ ≤ ∑ _y : Fin b → X, (1 / 2 : ℝ) ^ L * (card ΩL : ℝ) := sum_le_sum fun y _ => hfail_y y
        _ = (card X : ℝ) ^ b * (1 / 2 : ℝ) ^ L * (card ΩL : ℝ) := by
              simp [mul_assoc]
    have hfrac : (card X : ℝ) ^ b * (1 / 2 : ℝ) ^ L < 1 := by
      have hp : (card X : ℝ) ^ b * 2 ≤ (2 : ℝ) ^ L := by exact_mod_cast hpow2
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      have hcX_pos : (0 : ℝ) < card X := cast_pos.mpr (@card_pos X _ hXne)
      have : (0 : ℝ) < (card X : ℝ) ^ b := pow_pos hcX_pos b
      linarith
    have hΩL : (0 : ℝ) < card ΩL := cast_pos.mpr card_pos
    have hlt_r : ((univ.filter fun Cs : ΩL =>
        ∃ y : Fin b → X, ∀ lam : Fin L, ¬ ∃ t, Hits (Cs lam) t y).card : ℝ) <
        (card ΩL : ℝ) :=
      lt_of_le_of_lt hle_r (by simpa only [one_mul] using mul_lt_mul_of_pos_right hfrac hΩL)
    exact Nat.cast_lt.mp hlt_r
  have hex_good : ∃ Cs : ΩL, ∀ y : Fin b → X, ∃ lam : Fin L, ∃ t : Fin S → Fin M₀,
      Hits (Cs lam) t y := by
    by_contra hno
    have heq : (univ.filter fun Cs : ΩL =>
        ∃ y : Fin b → X, ∀ lam : Fin L, ¬ ∃ t, Hits (Cs lam) t y) = univ := by
      refine eq_univ_iff_forall.mpr fun Cs => mem_filter.mpr ⟨mem_univ Cs, ?_⟩
      exact Classical.byContradiction fun h => hno ⟨Cs, fun y =>
        Classical.byContradiction fun hy => h ⟨y, fun lam ⟨t, ht⟩ => hy ⟨lam, t, ht⟩⟩⟩
    rw [heq, card_univ] at hlt_all; exact lt_irrefl _ hlt_all
  rcases hex_good with ⟨Cs, hCs⟩
  let table : Fin S → Fin M → Fin b → RowCode := fun q s ℓ =>
    Cs ⟨s.val / M₀, (div_lt_iff_lt_mul hM₀_pos).mpr s.isLt⟩
      q ⟨s.val % M₀, Nat.mod_lt _ hM₀_pos⟩ ℓ
  refine ⟨table, fun y => ?_⟩
  rcases hCs y with ⟨lam, t, hhit⟩
  let encode : Fin M₀ → Fin M := fun u => ⟨lam.val * M₀ + u.val, by
    have : (lam.val + 1) * M₀ ≤ L * M₀ := mul_le_mul_right M₀ lam.isLt
    rw [add_mul, one_mul] at this; have := u.isLt; dsimp [M]; omega⟩
  refine ⟨fun q => encode (t q), fun ℓ => ?_⟩
  convert hhit ℓ using 3; funext q
  have hdiv : (lam.val * M₀ + (t q).val) / M₀ = lam.val := by
    rw [mul_comm, Nat.mul_add_div hM₀_pos, Nat.div_eq_zero_iff.mpr (Or.inr (t q).isLt), add_zero]
  have hmod : (lam.val * M₀ + (t q).val) % M₀ = (t q).val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (t q).isLt]
  simp only [table, encode]; congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-! ## Section 6. Telescoping Quarter-Turn Conjugation Stream and Disjoint-Strip Solver -/

private lemma pzMom {Ω : Type*} [Fintype Ω] [Nonempty Ω] {S M₀ : ℕ}
    (hM₀_pos : 0 < M₀) (HitsY : Ω → (Fin S → Fin M₀) → Prop) (P : ℝ) (hP_pos : 0 < P)
    (qProd : Finset (Fin S) → ℝ)
    (h1 : ∀ t : Fin S → Fin M₀, uProb (fun C : Ω => HitsY C t) = P)
    (h2 : ∀ t₁ t₂ : Fin S → Fin M₀, uProb (fun C : Ω => HitsY C t₁ ∧ HitsY C t₂) =
        qProd (univ.filter fun q : Fin S => t₁ q ≠ t₂ q))
    (hsum : ∑ J : Finset (Fin S),
      (M₀ : ℝ) ^ S * ((M₀ : ℝ) - 1) ^ J.card * qProd J / ((M₀ : ℝ) ^ S * P) ^ 2 ≤ 2) :
    uProb (fun C : Ω => ¬ ∃ t : Fin S → Fin M₀, HitsY C t) ≤ 1 / 2 := by
  classical
  have : NeZero M₀ := ⟨Nat.ne_of_gt hM₀_pos⟩
  let μ : ℝ := (M₀ : ℝ) ^ S * P
  have hμ_pos : 0 < μ := mul_pos (pow_pos (cast_pos.mpr hM₀_pos) S) hP_pos
  have hΩpos : (0 : ℝ) < card Ω := cast_pos.mpr card_pos
  let N : Ω → ℝ := fun C => ((univ.filter fun t : Fin S → Fin M₀ => HitsY C t).card : ℝ)
  have hNs : ∀ C : Ω, N C = ∑ t : Fin S → Fin M₀, if HitsY C t then (1 : ℝ) else 0 := fun C => by
    simp [N]
  have hEN : (∑ C : Ω, N C) / (card Ω : ℝ) = μ := by
    simp_rw [hNs]; rw [sum_comm, smDvE]
    calc ∑ t : Fin S → Fin M₀,
            (∑ C : Ω, if HitsY C t then (1 : ℝ) else 0) / (card Ω : ℝ)
        = ∑ t : Fin S → Fin M₀, uProb (fun C : Ω => HitsY C t) :=
            sum_congr rfl fun _ _ => by simp [uPrEq]
      _ = ∑ _t : Fin S → Fin M₀, P := sum_congr rfl fun t _ => h1 t
      _ = μ := by simp [μ]
  have hcard_J : ∀ J : Finset (Fin S), (univ.filter fun p : (Fin S → Fin M₀) × (Fin S → Fin M₀) =>
        (univ.filter fun q : Fin S => p.1 q ≠ p.2 q) = J).card =
      M₀ ^ S * (M₀ - 1) ^ J.card := fun J => by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
      (fun _ _ => mem_univ _)]
    have hf : ∀ t₁ : Fin S → Fin M₀, ((univ.filter fun p : (Fin S → Fin M₀) × (Fin S → Fin M₀) =>
          (univ.filter fun q : Fin S => p.1 q ≠ p.2 q) = J).filter
          (fun p => p.1 = t₁)).card = (M₀ - 1) ^ J.card := fun t₁ => by
      let ch : Fin S → Finset (Fin M₀) := fun q =>
        if q ∈ J then univ.erase (t₁ q) else {t₁ q}
      have hb : ((univ.filter fun p : (Fin S → Fin M₀) × (Fin S → Fin M₀) =>
          (univ.filter fun q : Fin S => p.1 q ≠ p.2 q) = J).filter
          (fun p => p.1 = t₁)).card = (Fintype.piFinset ch).card := by
        refine card_bij (fun p _ => p.2) ?_ ?_ ?_
        · rintro ⟨u, v⟩ hp
          simp only [mem_filter, mem_univ, true_and] at hp
          rcases hp with ⟨hJ, rfl⟩
          refine mem_piFinset.mpr fun q => ?_
          by_cases hq : q ∈ J
          · have hne : u q ≠ v q := by
              have : q ∈ univ.filter (fun q' => u q' ≠ v q') := hJ.symm ▸ hq
              exact (mem_filter.mp this).2
            simp [ch, hq, hne.symm]
          · have heq : u q = v q := Classical.byContradiction fun hne => hq (hJ ▸
              mem_filter.mpr ⟨mem_univ q, hne⟩)
            simp [ch, hq, heq.symm]
        · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
          simp only [mem_filter] at h₁ h₂
          exact Prod.ext (h₁.2.trans h₂.2.symm) hv
        · intro v hv
          refine ⟨(t₁, v), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩, rfl⟩
          ext q; simp only [mem_filter, mem_univ, true_and]
          have hq := mem_piFinset.mp hv q
          by_cases hm : q ∈ J
          · simp only [ch, hm, ↓reduceIte, mem_erase, mem_univ, and_true] at hq
            exact ⟨fun _ => hm, fun _ => Ne.symm hq⟩
          · simp only [ch, hm, ↓reduceIte, Finset.mem_singleton] at hq
            exact ⟨fun h => False.elim (h hq.symm), fun h => False.elim (hm h)⟩
      rw [hb, card_piFinset]
      have hpr : ∀ q : Fin S, (ch q).card = if q ∈ J then M₀ - 1 else 1 := fun q => by
        by_cases hm : q ∈ J <;> simp [ch, hm]
      simp_rw [hpr]
      rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ J)]
      have h1' : ∏ x ∈ univ.filter (· ∈ J), (if x ∈ J then M₀ - 1 else 1) =
          (M₀ - 1) ^ J.card := by
        calc _ = ∏ _x ∈ J, (M₀ - 1) := Finset.prod_bij (fun x _ => x)
              (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ h => h)
              (fun x hx => ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩, rfl⟩)
              (fun x hx => if_pos (mem_filter.mp hx).2)
          _ = (M₀ - 1) ^ J.card := by simp
      have h2' : ∏ x ∈ univ.filter (fun x => x ∉ J), (if x ∈ J then M₀ - 1 else 1) = 1 :=
        Finset.prod_eq_one fun x hx => if_neg (mem_filter.mp hx).2
      rw [h1', h2', mul_one]
    simp_rw [hf]; simp
  have hEN2 : (∑ C : Ω, N C ^ 2) / (card Ω : ℝ) ≤ 2 * μ ^ 2 := by
    have hsq : ∀ C : Ω, N C ^ 2 = ∑ t₁ : Fin S → Fin M₀, ∑ t₂ : Fin S → Fin M₀,
        if HitsY C t₁ ∧ HitsY C t₂ then (1 : ℝ) else 0 := fun C => by
      rw [hNs C, sq, sum_mul]
      exact sum_congr rfl fun t₁ _ => by
        rw [mul_sum]; refine sum_congr rfl fun t₂ _ => ?_
        by_cases a : HitsY C t₁ <;> by_cases b : HitsY C t₂ <;> simp [a, b]
    have hid : (∑ C : Ω, N C ^ 2) / (card Ω : ℝ) =
        ∑ J : Finset (Fin S), (M₀ : ℝ) ^ S * ((M₀ : ℝ) - 1) ^ J.card * qProd J := by
      simp_rw [hsq]; rw [sum_comm, smDvE]
      have hsw : ∑ t₁ : Fin S → Fin M₀, (∑ C : Ω, ∑ t₂ : Fin S → Fin M₀,
            if HitsY C t₁ ∧ HitsY C t₂ then (1 : ℝ) else 0) / (card Ω : ℝ) =
          ∑ p : (Fin S → Fin M₀) × (Fin S → Fin M₀),
            qProd (univ.filter fun q : Fin S => p.1 q ≠ p.2 q) := by
        rw [sum_prod_type]
        exact sum_congr rfl fun t₁ _ => by
          rw [sum_comm, smDvE]
          exact sum_congr rfl fun t₂ _ => by
            rw [← h2 t₁ t₂, uPrEq]; simp
      rw [hsw, ← sum_fiberwise_of_maps_to
        (g := fun p : (Fin S → Fin M₀) × (Fin S → Fin M₀) =>
          univ.filter fun q : Fin S => p.1 q ≠ p.2 q) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun J _ => ?_
      have hM1 : ((M₀ - 1 : ℕ) : ℝ) = (M₀ : ℝ) - 1 := by
        simpa using cast_sub (R := ℝ) (succ_le_of_lt hM₀_pos)
      rw [sum_congr rfl fun p hp => congrArg qProd (mem_filter.mp hp).2,
        sum_const, nsmul_eq_mul, hcard_J J]
      push_cast; rw [hM1]
    rw [hid]
    have hm := mul_le_mul_of_nonneg_right hsum (sq_nonneg μ)
    rwa [sum_mul, sum_congr rfl fun J _ =>
      div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hμ_pos))] at hm
  let Pos := univ.filter fun C : Ω => ∃ t : Fin S → Fin M₀, HitsY C t
  have hsp : ∑ C : Ω, N C = ∑ C ∈ Pos, N C :=
    (Finset.sum_subset (subset_univ Pos) fun C _ hC => by
      have : ∀ t, ¬ HitsY C t := fun t ht =>
        hC (mem_filter.mpr ⟨mem_univ C, t, ht⟩)
      simp [N, this]).symm
  have hcs_fin : (∑ C ∈ Pos, N C) ^ 2 ≤ (Pos.card : ℝ) * ∑ C ∈ Pos, N C ^ 2 := by
    have h0 : (0 : ℝ) ≤ ∑ a ∈ Pos, ∑ b ∈ Pos, (N a - N b) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hs1 : ∑ a ∈ Pos, ∑ _b ∈ Pos, N a ^ 2 = (Pos.card : ℝ) * ∑ a ∈ Pos, N a ^ 2 := by
      simp_rw [sum_const, nsmul_eq_mul, ← mul_sum]
    have hs2 : ∑ _a ∈ Pos, ∑ b ∈ Pos, N b ^ 2 = (Pos.card : ℝ) * ∑ a ∈ Pos, N a ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    have hs3 : ∑ a ∈ Pos, ∑ b ∈ Pos, 2 * N a * N b = 2 * (∑ a ∈ Pos, N a) ^ 2 := by
      have : ∀ a, ∑ b ∈ Pos, 2 * N a * N b = 2 * (N a * ∑ b ∈ Pos, N b) := fun a => by
        simp_rw [mul_assoc, ← mul_sum]
      simp_rw [this, ← mul_sum, ← sum_mul, sq]
    have hexp : ∑ a ∈ Pos, ∑ b ∈ Pos, (N a - N b) ^ 2 =
        2 * ((Pos.card : ℝ) * ∑ a ∈ Pos, N a ^ 2 - (∑ a ∈ Pos, N a) ^ 2) := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
      rw [hs1, hs2, hs3]; ring
    linarith
  have hcs : (∑ C ∈ Pos, N C) ^ 2 ≤ (Pos.card : ℝ) * ∑ C : Ω, N C ^ 2 := le_trans hcs_fin
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ Pos) fun _ _ _ => sq_nonneg _)
        (cast_nonneg _))
  have hS1 : ∑ C : Ω, N C = (card Ω : ℝ) * μ := by
    rw [← hEN, mul_div_cancel₀ _ (ne_of_gt hΩpos)]
  have hS2 : ∑ C : Ω, N C ^ 2 ≤ (card Ω : ℝ) * (2 * μ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hEN2 (le_of_lt hΩpos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hΩpos)] at this
  have hPos_lb : (card Ω : ℝ) ≤ 2 * (Pos.card : ℝ) := by
    have h1' : ((card Ω : ℝ) * μ) ^ 2 ≤ (Pos.card : ℝ) * ((card Ω : ℝ) * (2 * μ ^ 2)) :=
      calc ((card Ω : ℝ) * μ) ^ 2 = (∑ C ∈ Pos, N C) ^ 2 := by rw [← hsp, hS1]
        _ ≤ (Pos.card : ℝ) * ∑ C : Ω, N C ^ 2 := hcs
        _ ≤ _ := mul_le_mul_of_nonneg_left hS2 (cast_nonneg _)
    have hd : 0 < (card Ω : ℝ) * μ ^ 2 := mul_pos hΩpos (sq_pos_of_pos hμ_pos)
    nlinarith
  rw [uPrEq, div_le_iff₀ hΩpos]
  have hfc : ((univ.filter fun C : Ω => ¬ ∃ t, HitsY C t).card : ℝ) + (Pos.card : ℝ) =
      (card Ω : ℝ) := by
    exact_mod_cast (add_comm (Pos.card) _ ▸
      card_filter_add_card_filter_not (s := (univ : Finset Ω))
        (p := fun C : Ω => ∃ t, HitsY C t))
  linarith

private lemma cvTSm {S b M₀ : ℕ} (hS_pos : 0 < S) (hM₀_pos : 0 < M₀)
    {m : ℕ} {ε cX P : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (hlogm : 0 < Real.log (m : ℝ)) (hP_pos : 0 < P)
    (hb_le : (b : ℝ) * Real.log cX ≤ (S : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ))
    (hM₀_lb : exp ((1 - ε) * Real.log (m : ℝ)) ≤ (M₀ : ℝ))
    (hm_c0 : Real.log 4 / (ε * (S : ℝ) / 2) < Real.log (m : ℝ))
    (hm_cA : Real.log (4 * (2 : ℝ) ^ S) / (ε * (S : ℝ) / 4) < Real.log (m : ℝ))
    (hm_cB : Real.log (4 * (2 : ℝ) ^ S) / (3 / 8) < Real.log (m : ℝ))
    (hP_lb : exp (-((1 + ε / 2) * ((b : ℝ) * Real.log cX))) ≤ P)
    (p : Fin b → ℝ) (hP_eq : P = ∏ ℓ : Fin b, p ℓ)
    (q : Finset (Fin S) → Fin b → ℝ) (hq_nn : ∀ J ℓ, 0 ≤ q J ℓ)
    (hq_triv : ∀ J ℓ, q J ℓ ≤ p ℓ) (hq_univ : ∀ ℓ, q univ ℓ = p ℓ ^ 2)
    (hq_med : ∀ J : Finset (Fin S), ε * (S : ℝ) / 4 < (J.card : ℝ) →
      ∀ ℓ, q J ℓ ≤ p ℓ ^ 2 * exp (Real.log cX / (2 * (S : ℝ)))) :
    ∑ J : Finset (Fin S), (M₀ : ℝ) ^ S * ((M₀ : ℝ) - 1) ^ J.card *
      (∏ ℓ : Fin b, q J ℓ) / ((M₀ : ℝ) ^ S * P) ^ 2 ≤ 2 := by
  have hS_nn : (0 : ℝ) ≤ S := cast_nonneg S
  let term : Finset (Fin S) → ℝ := fun J =>
    (M₀ : ℝ) ^ S * ((M₀ : ℝ) - 1) ^ J.card * (∏ ℓ : Fin b, q J ℓ) / ((M₀ : ℝ) ^ S * P) ^ 2
  change ∑ J : Finset (Fin S), term J ≤ 2
  have hterm_le : ∀ J : Finset (Fin S),
      term J ≤ ((M₀ : ℝ) ^ (S - J.card))⁻¹ * ((∏ ℓ : Fin b, q J ℓ) / P ^ 2) := fun J => by
    have hJle : J.card ≤ S := by simpa using card_le_univ J
    have h1m : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀_pos
    have hpow_le : ((M₀ : ℝ) - 1) ^ J.card ≤ (M₀ : ℝ) ^ J.card :=
      pow_le_pow_left₀ (by linarith) (by linarith) J.card
    have hqp_nn : 0 ≤ ∏ ℓ : Fin b, q J ℓ := prod_nonneg fun ℓ _ => hq_nn J ℓ
    have hMne : (M₀ : ℝ) ≠ 0 := by positivity
    have hMpow : (M₀ : ℝ) ^ S * (M₀ : ℝ) ^ J.card / ((M₀ : ℝ) ^ S) ^ 2 =
        ((M₀ : ℝ) ^ (S - J.card))⁻¹ := by
      have hsp : (M₀ : ℝ) ^ S = (M₀ : ℝ) ^ (S - J.card) * (M₀ : ℝ) ^ J.card := by
        rw [← pow_add, sub_add_cancel hJle]
      conv_lhs => rw [sq, mul_div_mul_left _ _ (pow_ne_zero S hMne), hsp]
      field_simp [hMne]
    calc term J
        ≤ (M₀ : ℝ) ^ S * (M₀ : ℝ) ^ J.card * (∏ ℓ : Fin b, q J ℓ) /
            (((M₀ : ℝ) ^ S) ^ 2 * P ^ 2) := by
            simp only [term, mul_pow]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hqp_nn) (by positivity)
      _ = ((M₀ : ℝ) ^ (S - J.card))⁻¹ * ((∏ ℓ : Fin b, q J ℓ) / P ^ 2) := by rw [← hMpow]; ring
  have hMinv : ∀ k : ℕ,
      ((M₀ : ℝ) ^ k)⁻¹ ≤ exp (-((k : ℝ) * (1 - ε) * Real.log (m : ℝ))) := fun k => by
    rw [exp_neg, inv_le_inv₀ (by positivity) (exp_pos _)]
    calc exp ((k : ℝ) * (1 - ε) * Real.log (m : ℝ))
        = (exp ((1 - ε) * Real.log (m : ℝ))) ^ k := by
            rw [← exp_nat_mul]; congr 1; ring
      _ ≤ (M₀ : ℝ) ^ k := pow_le_pow_left₀ (le_of_lt (exp_pos _)) hM₀_lb k
  have hPinv : P⁻¹ ≤ exp ((S : ℝ) * (1 - 2 * ε + ε / 2) * Real.log (m : ℝ)) := by
    have h1 : P⁻¹ ≤ exp ((1 + ε / 2) * ((b : ℝ) * Real.log cX)) := by
      rw [← inv_inv (exp _), ← exp_neg]; exact inv_anti₀ (exp_pos _) hP_lb
    refine le_trans h1 (exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_left hb_le (by linarith : 0 ≤ 1 + ε / 2)
    have h3 : (1 + ε / 2) * ((S : ℝ) * (1 - 2 * ε)) ≤ (S : ℝ) * (1 - 2 * ε + ε / 2) := by
      nlinarith [hS_nn, sq_nonneg ε]
    nlinarith
  have hSmall : ∀ J : Finset (Fin S), (J.card : ℝ) ≤ ε * (S : ℝ) / 4 →
      term J ≤ if J.card = 0 then 1 / 4 else (1 / 4) / (2 : ℝ) ^ S := fun J hJr => by
    have hSpos : (0 : ℝ) < S := cast_pos.mpr hS_pos
    have hJle : J.card ≤ S := by simpa using card_le_univ J
    have hqP : (∏ ℓ : Fin b, q J ℓ) / P ^ 2 ≤ P⁻¹ := by
      have hp : ∏ ℓ : Fin b, q J ℓ ≤ P := by
        rw [hP_eq]; exact fPrLe univ _ _
          (fun ℓ _ => hq_nn J ℓ) (fun ℓ _ => hq_triv J ℓ)
      calc (∏ ℓ : Fin b, q J ℓ) / P ^ 2 ≤ P / P ^ 2 :=
            div_le_div_of_nonneg_right hp (sq_nonneg P)
        _ = P⁻¹ := by field_simp [ne_of_gt hP_pos]
    have hsub : ((S - J.card : ℕ) : ℝ) = (S : ℝ) - (J.card : ℝ) := cast_sub hJle
    have hcomb : term J ≤
        exp (((J.card : ℝ) * (1 - ε) - ε * (S : ℝ) / 2) * Real.log (m : ℝ)) := by
      calc term J ≤ exp (-(((S - J.card : ℕ) : ℝ) * (1 - ε) * Real.log (m : ℝ))) *
              exp ((S : ℝ) * (1 - 2 * ε + ε / 2) * Real.log (m : ℝ)) :=
            le_trans (hterm_le J) (mul_le_mul (hMinv _) (le_trans hqP hPinv)
              (div_nonneg (prod_nonneg fun ℓ _ => hq_nn J ℓ) (sq_nonneg P))
              (le_of_lt (exp_pos _)))
        _ = _ := by rw [← exp_add, hsub]; congr 1; ring
    split_ifs with h0
    · have := (div_lt_iff₀ (by positivity : 0 < ε * (S : ℝ) / 2)).mp hm_c0
      calc term J ≤ exp (-(ε * (S : ℝ) / 2) * Real.log (m : ℝ)) := by
            simpa only [h0, cast_zero, zero_mul, zero_sub] using hcomb
        _ ≤ exp (-Real.log 4) := exp_le_exp.mpr (by nlinarith)
        _ = 1 / 4 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
    · have := (div_lt_iff₀ (by positivity : 0 < ε * (S : ℝ) / 4)).mp hm_cA
      have hexp : (J.card : ℝ) * (1 - ε) - ε * (S : ℝ) / 2 ≤ -(ε * (S : ℝ) / 4) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) J.card]
      calc term J ≤ exp (-Real.log (4 * (2 : ℝ) ^ S)) :=
            le_trans hcomb (exp_le_exp.mpr (by nlinarith))
        _ = (1 / 4) / (2 : ℝ) ^ S := by
            rw [exp_neg, exp_log (by positivity), mul_inv, one_div, div_eq_mul_inv]
  have hMed : ∀ J : Finset (Fin S), ε * (S : ℝ) / 4 < (J.card : ℝ) → J ≠ univ →
      term J ≤ (1 / 4) / (2 : ℝ) ^ S := fun J hJr hJne => by
    have hJlt : J.card < S := by
      simpa using Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨subset_univ J, hJne⟩)
    have hSpos : (0 : ℝ) < S := cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hqle : (∏ ℓ : Fin b, q J ℓ) / P ^ 2 ≤ exp (Real.log (m : ℝ) / 2) := by
      have hpr : ∏ ℓ : Fin b, q J ℓ ≤
          P ^ 2 * exp ((b : ℝ) * Real.log cX / (2 * (S : ℝ))) := by
        calc ∏ ℓ : Fin b, q J ℓ
            ≤ ∏ ℓ : Fin b, (p ℓ ^ 2 * exp (Real.log cX / (2 * (S : ℝ)))) := fPrLe univ _ _
                  (fun ℓ _ => hq_nn J ℓ) (fun ℓ _ => hq_med J hJr ℓ)
          _ = P ^ 2 * exp ((b : ℝ) * Real.log cX / (2 * (S : ℝ))) := by
                rw [hP_eq, prod_mul_distrib, prod_pow, prod_const,
                  card_univ, card_fin, ← exp_nat_mul]; congr 2; ring
      rw [div_le_iff₀ (sq_pos_of_pos hP_pos), mul_comm]
      refine le_trans hpr (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg P))
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_nonneg (le_of_lt hε0) (mul_nonneg hS_nn (le_of_lt hlogm))]
    have hM1 : ((M₀ : ℝ) ^ (S - J.card))⁻¹ ≤ exp (-(7 / 8 : ℝ) * Real.log (m : ℝ)) := by
      refine le_trans (hMinv (S - J.card)) (exp_le_exp.mpr ?_)
      have h1s : (1 : ℝ) ≤ ((S - J.card : ℕ) : ℝ) :=
        by exact_mod_cast (show 1 ≤ S - J.card by omega)
      have h78 : (7 / 8 : ℝ) ≤ ((S - J.card : ℕ) : ℝ) * (1 - ε) := by nlinarith
      nlinarith
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3 / 8)).mp hm_cB
    calc term J ≤ exp (-(7 / 8 : ℝ) * Real.log (m : ℝ)) * exp (Real.log (m : ℝ) / 2) :=
          le_trans (hterm_le J) (mul_le_mul hM1 hqle
            (div_nonneg (prod_nonneg fun ℓ _ => hq_nn J ℓ) (sq_nonneg P))
            (le_of_lt (exp_pos _)))
      _ = exp (-(3 / 8 : ℝ) * Real.log (m : ℝ)) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (-Real.log (4 * (2 : ℝ) ^ S)) := exp_le_exp.mpr (by linarith)
      _ = (1 / 4) / (2 : ℝ) ^ S := by
          rw [exp_neg, exp_log (by positivity), mul_inv, one_div, div_eq_mul_inv]
  have hFull : term univ ≤ 1 := by
    have hq : ∏ ℓ : Fin b, q univ ℓ = P ^ 2 := by
      simp_rw [hq_univ]; rw [hP_eq, prod_pow]
    simpa [hq, ne_of_gt (sq_pos_of_pos hP_pos)] using hterm_le univ
  calc ∑ J : Finset (Fin S), term J
      ≤ ∑ J : Finset (Fin S), ((if J = univ then (1 : ℝ) else 0) +
          (if J = ∅ then 1 / 4 else 0) + (1 / 4) / (2 : ℝ) ^ S) :=
          sum_le_sum fun J _ => by
            have hpe : 0 ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ S := by positivity
            have huniv_ne : (univ : Finset (Fin S)) ≠ ∅ :=
              nonempty_iff_ne_empty.mp ⟨⟨0, hS_pos⟩, mem_univ _⟩
            by_cases hu : J = univ
            · subst hu; simp only [↓reduceIte, huniv_ne]; linarith
            · by_cases he : J = ∅
              · subst he; have := hSmall ∅ (by simp only [card_empty, cast_zero]; positivity)
                simp only [card_empty, ↓reduceIte, hu] at this ⊢; linarith
              · have hne0 : J.card ≠ 0 := Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
                simp only [hu, he, ↓reduceIte, add_zero, zero_add]
                by_cases hsm : (J.card : ℝ) ≤ ε * (S : ℝ) / 4
                · simpa [hne0] using hSmall J hsm
                · exact hMed J (lt_of_not_ge hsm) hu
    _ = 1 + 1 / 4 + 1 / 4 := by
          rw [sum_add_distrib, sum_add_distrib]
          simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, sum_const,
            card_univ, card_finset, card_fin, nsmul_eq_mul,
            cast_pow, Nat.cast_ofNat]
          rw [mul_div_cancel₀ _ (by positivity : ((2 : ℝ) ^ S) ≠ 0)]
    _ ≤ 2 := by norm_num

private lemma geom_linear_eventually_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ((k : ℝ) + 1) * α ^ k ≤ η := by
  by_cases h0 : α = 0
  · subst h0; refine ⟨1, fun k hk => ?_⟩
    rw [zero_pow (by omega), mul_zero]; exact le_of_lt hη
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
    let δ := α⁻¹ - 1
    have hδ : 0 < δ := by rw [sub_pos, one_lt_inv₀ hα_pos]; exact hα1
    have hbern2 : ∀ k : ℕ,
        1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ u ih =>
        have h4 := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + δ by linarith)
        have hnn : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) / 2 * δ ^ 3 := by
          rcases u with _ | v
          · simp
          · have : (1 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos v
            exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith))
              (by norm_num)) (pow_nonneg (le_of_lt hδ) 3)
        have hid : (1 + (u : ℝ) * δ + (u : ℝ) * ((u : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) =
            1 + ((u : ℝ) + 1) * δ + ((u : ℝ) + 1) * (((u : ℝ) + 1) - 1) / 2 * δ ^ 2 +
            (u : ℝ) * ((u : ℝ) - 1) / 2 * δ ^ 3 := by ring
        rw [hid] at h4; rw [pow_succ (1 + δ) u, Nat.cast_succ]; linarith
    have hbinom2 : ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := fun k => by
      have hb := hbern2 k
      have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (cast_nonneg k) (le_of_lt hδ)
      linarith
    refine ⟨max 4 (⌈8 / (η * δ ^ 2)⌉₊ + 1), fun k hk => ?_⟩
    have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
    have hkB : 8 / (η * δ ^ 2) < (k : ℝ) := lt_of_le_of_lt (le_ceil _)
      (by exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hk))
    have hinv : (1 + δ) ^ k = (α ^ k)⁻¹ := by rw [← inv_pow]; congr 1; simp [δ]
    have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hlb : ((k : ℝ) + 1) / η ≤ (1 + δ) ^ k := by
      have h1 : 8 < (k : ℝ) * (η * δ ^ 2) := (div_lt_iff₀ (by positivity)).mp hkB
      have h2 := hbinom2 k
      rw [div_le_iff₀ hη]
      have h3 : (k : ℝ) + 1 ≤ 2 * ((k : ℝ) - 1) := by linarith
      have h4 : 8 * ((k : ℝ) + 1) ≤ (k : ℝ) * (η * δ ^ 2) * (2 * ((k : ℝ) - 1)) :=
        le_trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
          (mul_le_mul_of_nonneg_right (le_of_lt h1) (by linarith))
      nlinarith
    rw [hinv] at hlb
    have hαk : 0 < α ^ k := pow_pos hα_pos k
    have := mul_le_mul_of_nonneg_right hlb (le_of_lt hαk)
    rwa [inv_mul_cancel₀ (ne_of_gt hαk), div_mul_eq_mul_div, div_le_iff₀ hη, one_mul] at this

private lemma exists_covering_table {X : Type*} [Fintype X]
    (hX2 : 2 ≤ card X)
    (act : G0 → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : G0, act g x = y) (x₀ : X)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ (R m₀ : ℕ), 1 ≤ R ∧ 3 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      let S := 12 * R
      let b := ⌊(S : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ) / Real.log (card X : ℝ)⌋₊
      let M₀ := ⌈exp ((1 - ε) * Real.log (m : ℝ))⌉₊
      let L := b * card X + 1
      let M := L * M₀
      1 ≤ b ∧ ∃ table : Fin S → Fin M → Fin b → RowCode,
        ∀ y : Fin b → X, ∃ sel : Fin S → Fin M, ∀ ℓ : Fin b,
          act (streamG0 R (fun q => table q (sel q) ℓ)) x₀ = y ℓ := by
  classical
  have hXne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let cX : ℝ := card X
  have hcX_pos : 0 < cX := cast_pos.mpr (by omega)
  have hlogX : 0 < Real.log cX := log_pos (one_lt_cast.mpr (by omega))
  rcases single_and_coupled_doeblin with
    ⟨D₀, α₀, α₁, hD₀, hα₀_nn, hα₀_lt, hα₁_nn, hα₁_lt, hDsingle, hDpair⟩
  let Gstep := 97 * D₀ + 48
  have hGstep_pos : 0 < Gstep := by dsimp [Gstep]; omega
  have h1_target : 0 < 1 - exp (-(ε / 2) * Real.log cX) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have : 0 < (ε / 2) * Real.log cX := by positivity
    linarith
  let c_slope : ℝ := Real.log cX / 24
  have hc_slope : 0 < c_slope := by positivity
  rcases geom_linear_eventually_le α₀ hα₀_nn hα₀_lt
    (min (1 - exp (-(ε / 2) * Real.log cX)) (c_slope / (16 * (D₀ : ℝ))))
    (lt_min h1_target (by positivity)) with ⟨K₀, hK₀⟩
  let η₁ : ℝ := c_slope * ε / (64 * (Gstep : ℝ) * cX ^ 2)
  rcases geom_linear_eventually_le α₁ hα₁_nn hα₁_lt η₁ (by positivity) with ⟨K₁, hK₁⟩
  let R : ℕ := max (max ((K₀ + 1) * D₀) (max 4 (⌈c_slope⌉₊ + 1)))
    (⌈(((K₁ + 4 : ℕ) : ℝ) * (Gstep : ℝ) + 3 * (D₀ : ℝ) + 4) * (4 / ε)⌉₊ + 1)
  have hR4 : 4 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hR1 : 1 ≤ R := by omega
  have hR_cslope : c_slope / (R : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ⌈c_slope⌉₊ + 1 ≤ R :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact le_trans (le_ceil _) (by exact_mod_cast le_of_lt (Nat.lt_of_succ_le this))
  have hRD₀ : K₀ ≤ R / D₀ := by
    have h : (K₀ + 1) * D₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have := Nat.div_le_div_right (c := D₀) h
    rw [Nat.mul_div_cancel _ (by omega)] at this; omega
  have hR_α₀_1 : exp (-(ε / 2) * Real.log cX) ≤ 1 - α₀ ^ (R / D₀) := by
    have h1 := le_trans (hK₀ (R / D₀) hRD₀) (min_le_left _ _)
    have h2 : α₀ ^ (R / D₀) ≤ (((R / D₀ : ℕ) : ℝ) + 1) * α₀ ^ (R / D₀) :=
      le_mul_of_one_le_left (pow_nonneg hα₀_nn _)
        (by have : (0 : ℝ) ≤ ((R / D₀ : ℕ) : ℝ) := cast_nonneg _; linarith)
    linarith
  have hR_α₀_2 : 4 * α₀ ^ (R / D₀) ≤ c_slope / (2 * (R : ℝ)) := by
    have h1 := le_trans (hK₀ (R / D₀) hRD₀) (min_le_right _ _)
    have hRle : (R : ℝ) ≤ 2 * (D₀ : ℝ) * (((R / D₀ : ℕ) : ℝ) + 1) := by
      have : R < D₀ * (R / D₀ + 1) := Nat.lt_mul_div_succ R (by omega)
      have hr : (R : ℝ) ≤ ((D₀ * (R / D₀ + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt this
      push_cast at hr; nlinarith [show (1 : ℝ) ≤ D₀ from by exact_mod_cast hD₀]
    rw [le_div_iff₀ (by positivity)]
    have h1' : 16 * (D₀ : ℝ) * ((((R / D₀ : ℕ) : ℝ) + 1) * α₀ ^ (R / D₀)) ≤ c_slope := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * D₀)).mp h1; linarith
    have := mul_le_mul_of_nonneg_right hRle (pow_nonneg hα₀_nn (R / D₀))
    nlinarith
  have hR_α₁ : ∀ (r T₁ : ℕ), ε * ((12 * R : ℕ) : ℝ) / 4 < (r : ℝ) → r ≤ 12 * T₁ →
      1 + cX ^ 2 * α₁ ^ ((T₁ - 3 * D₀) / Gstep) ≤
        (1 - α₀ ^ (R / D₀)) ^ 2 * exp (Real.log cX / (2 * ((12 * R : ℕ) : ℝ))) := by
    intro r T₁ hr hT₁
    set k := (T₁ - 3 * D₀) / Gstep
    have hT₁_lb : ε * (R : ℝ) / 4 < (T₁ : ℝ) := by
      have h1 : (r : ℝ) ≤ 12 * (T₁ : ℝ) := by exact_mod_cast hT₁
      push_cast at hr; linarith
    have hR_big : (((K₁ + 4 : ℕ) : ℝ) * (Gstep : ℝ) + 3 * (D₀ : ℝ) + 4) * (4 / ε) < (R : ℝ) := by
      have hleR : ⌈(((K₁ + 4 : ℕ) : ℝ) * (Gstep : ℝ) + 3 * (D₀ : ℝ) + 4) * (4 / ε)⌉₊ + 1 ≤ R :=
        le_max_right _ _
      exact lt_of_le_of_lt (le_ceil _) (by exact_mod_cast Nat.lt_of_succ_le hleR)
    have hT₁_big : ((K₁ + 4 : ℕ) : ℝ) * (Gstep : ℝ) + 3 * (D₀ : ℝ) + 4 < (T₁ : ℝ) := by
      have := mul_lt_mul_of_pos_left hR_big (by positivity : 0 < ε / 4)
      have hc : (ε / 4) * ((((K₁ + 4 : ℕ) : ℝ) * (Gstep : ℝ) + 3 * (D₀ : ℝ) + 4) * (4 / ε)) =
          ((K₁ + 4 : ℕ) : ℝ) * (Gstep : ℝ) + 3 * (D₀ : ℝ) + 4 := by field_simp [ne_of_gt hε0]
      rw [hc] at this; linarith
    have hk_ge : K₁ ≤ k := by
      have h1 : (K₁ + 1) * Gstep + 3 * D₀ ≤ T₁ := by
        have : (((K₁ + 1) * Gstep + 3 * D₀ : ℕ) : ℝ) < (T₁ : ℝ) := by
          push_cast at hT₁_big ⊢
          linarith [show (1 : ℝ) ≤ Gstep from by exact_mod_cast hGstep_pos]
        exact le_of_lt (by exact_mod_cast this)
      have := Nat.div_le_div_right (c := Gstep) (show (K₁ + 1) * Gstep ≤ T₁ - 3 * D₀ by omega)
      rw [Nat.mul_div_cancel _ hGstep_pos] at this; omega
    have hR_le_k : (R : ℝ) ≤ (16 * (Gstep : ℝ) / ε) * ((k : ℝ) + 1) := by
      have hsub : T₁ - 3 * D₀ < Gstep * (k + 1) := Nat.lt_mul_div_succ _ hGstep_pos
      have h3D : 3 * (D₀ : ℝ) ≤ (T₁ : ℝ) / 2 := by
        have hr' : 3 * (D₀ : ℝ) ≤ 4 * (Gstep : ℝ) :=
          by exact_mod_cast (show 3 * D₀ ≤ 4 * Gstep by dsimp [Gstep]; omega)
        push_cast at hT₁_big
        have : (0 : ℝ) ≤ (K₁ : ℝ) * (Gstep : ℝ) := by positivity
        linarith
      have hT_le : (T₁ : ℝ) ≤ 2 * (Gstep : ℝ) * ((k : ℝ) + 1) := by
        have hsr : ((T₁ - 3 * D₀ : ℕ) : ℝ) ≤ ((Gstep * (k + 1) : ℕ) : ℝ) :=
          by exact_mod_cast le_of_lt hsub
        have h3le : 3 * D₀ ≤ T₁ := by
          exact_mod_cast (show ((3 * D₀ : ℕ) : ℝ) ≤ (T₁ : ℝ) by push_cast; linarith)
        rw [cast_sub h3le] at hsr; push_cast at hsr; linarith
      have hR4' : (R : ℝ) < (4 / ε) * (T₁ : ℝ) := by
        have : (R : ℝ) < 4 * (T₁ : ℝ) / ε :=
          (lt_div_iff₀ hε0).mpr (show (R : ℝ) * ε < 4 * (T₁ : ℝ) by linarith)
        linarith [show 4 * (T₁ : ℝ) / ε = (4 / ε) * (T₁ : ℝ) by ring]
      have h5 := mul_le_mul_of_nonneg_left hT_le (show (0 : ℝ) ≤ 4 / ε by positivity)
      have hpos_g : 0 < (Gstep : ℝ) / ε * ((k : ℝ) + 1) := by positivity
      linarith [show (4 / ε) * (2 * (Gstep : ℝ) * ((k : ℝ) + 1)) =
        8 * ((Gstep : ℝ) / ε * ((k : ℝ) + 1)) by ring,
        show (16 * (Gstep : ℝ) / ε) * ((k : ℝ) + 1) =
        16 * ((Gstep : ℝ) / ε * ((k : ℝ) + 1)) by ring]
    have hcX2_bound : cX ^ 2 * α₁ ^ k ≤ c_slope / (4 * (R : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)]
      have hmul := mul_le_mul_of_nonneg_left hR_le_k (show 0 ≤ 4 * cX ^ 2 * α₁ ^ k by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left (hK₁ k hk_ge)
        (show 0 ≤ 64 * (Gstep : ℝ) * cX ^ 2 / ε by positivity)
      have hη : (64 * (Gstep : ℝ) * cX ^ 2 / ε) * η₁ = c_slope := by
        simp only [η₁]; field_simp [ne_of_gt hε0, ne_of_gt hcX_pos,
          show (Gstep : ℝ) ≠ 0 by positivity]
      linarith [show 4 * cX ^ 2 * α₁ ^ k * ((16 * (Gstep : ℝ) / ε) * ((k : ℝ) + 1)) =
        (64 * (Gstep : ℝ) * cX ^ 2 / ε) * (((k : ℝ) + 1) * α₁ ^ k) by ring]
    have hexp_eq : Real.log cX / (2 * ((12 * R : ℕ) : ℝ)) = c_slope / (R : ℝ) := by
      simp only [c_slope]; push_cast; ring
    rw [hexp_eq]
    have hsq_lb : 1 - 2 * α₀ ^ (R / D₀) ≤ (1 - α₀ ^ (R / D₀)) ^ 2 := by
      nlinarith [sq_nonneg (α₀ ^ (R / D₀))]
    have hprod_lb : (1 - 2 * α₀ ^ (R / D₀)) * (1 + c_slope / (R : ℝ)) ≤
        (1 - α₀ ^ (R / D₀)) ^ 2 * exp (c_slope / (R : ℝ)) :=
      mul_le_mul hsq_lb (by linarith [add_one_le_exp (c_slope / (R : ℝ))])
        (by positivity) (sq_nonneg _)
    have hexp2 : 2 * α₀ ^ (R / D₀) * (1 + c_slope / (R : ℝ)) ≤ 4 * α₀ ^ (R / D₀) := by
      nlinarith [pow_nonneg hα₀_nn (R / D₀)]
    have hcr_pos : 0 < c_slope / (R : ℝ) := by positivity
    linarith [show c_slope / (2 * (R : ℝ)) = (c_slope / (R : ℝ)) / 2 by ring,
      show c_slope / (4 * (R : ℝ)) = (c_slope / (R : ℝ)) / 4 by ring]
  let S := 12 * R
  have hS_pos : 0 < S := by dsimp [S]; omega
  let m₀ : ℕ := max 4
    (max (⌈exp (2 * Real.log cX / ((S : ℝ) * (1 - 2 * ε)))⌉₊ + 1)
     (max (⌈exp (Real.log 4 / (ε * (S : ℝ) / 2))⌉₊ + 1)
      (max (⌈exp (Real.log (4 * (2 : ℝ) ^ S) / (ε * (S : ℝ) / 4))⌉₊ + 1)
           (⌈exp (Real.log (4 * (2 : ℝ) ^ S) / (3 / 8 : ℝ))⌉₊ + 1))))
  refine ⟨R, m₀, hR1, by have : 4 ≤ m₀ := le_max_left _ _; omega, fun m hm => ?_⟩
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hlogm : 0 < Real.log (m : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm_gt : ∀ {A : ℝ}, ⌈exp A⌉₊ + 1 ≤ m → A < Real.log (m : ℝ) := fun {A} h => by
    have : exp A < (m : ℝ) := lt_of_le_of_lt (le_ceil _)
      (by exact_mod_cast Nat.lt_of_succ_le h)
    rw [← log_exp A]; exact Real.log_lt_log (exp_pos A) this
  have hm_b := hm_gt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
  have hm_c0 := hm_gt (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
  have hm_cA := hm_gt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))))
  have hm_cB := hm_gt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))))
  set b := ⌊(S : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ) / Real.log cX⌋₊
  set M₀ := ⌈exp ((1 - ε) * Real.log (m : ℝ))⌉₊
  set L := b * card X + 1
  set M := L * M₀
  have hb_ge1 : 1 ≤ b := by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ?_).ne'
    rw [one_le_div hlogX]
    have hden : 0 < (S : ℝ) * (1 - 2 * ε) := mul_pos (cast_pos.mpr hS_pos) (by linarith)
    have h1 := (div_lt_iff₀ hden).mp hm_b
    linarith
  have hb_le : (b : ℝ) * Real.log cX ≤ (S : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ) :=
    (le_div_iff₀ hlogX).mp (Nat.floor_le (div_nonneg
      (mul_nonneg (mul_nonneg (cast_nonneg S) (by linarith)) (le_of_lt hlogm))
      (le_of_lt hlogX)))
  have hM₀_lb : exp ((1 - ε) * Real.log (m : ℝ)) ≤ (M₀ : ℝ) := le_ceil _
  have hM₀_pos : 0 < M₀ := Nat.ceil_pos.mpr (exp_pos _)
  have : NeZero M₀ := ⟨Nat.ne_of_gt hM₀_pos⟩
  let Ω₁ := Fin S → Fin M₀ → Fin b → RowCode
  let Hits : Ω₁ → (Fin S → Fin M₀) → (Fin b → X) → Prop := fun C t y =>
    ∀ ℓ : Fin b, act (streamG0 R (fun q => C q (t q) ℓ)) x₀ = y ℓ
  let p₁ : X → ℝ := fun z =>
    uProb (fun w : Fin S → RowCode => act (streamG0 R w) x₀ = z)
  let qJ : Finset (Fin S) → X → ℝ := fun J z =>
    uProb (fun uv : (Fin S → RowCode) × (Fin S → RowCode) =>
      act (streamG0 R uv.1) x₀ = z ∧
      act (streamG0 R (fun q => if q ∈ J then uv.2 q else uv.1 q)) x₀ = z)
  rcases sG0Mm hXne act hone hmul htrans x₀ D₀ R b M₀ hM₀_pos α₀ α₁ hDsingle hDpair
      with ⟨hp₁_lb, hqJ_triv, hqJ_indep, hqJ_doeblin, hfirst_mom, hsecond_mom⟩
  dsimp only at hp₁_lb hqJ_triv hqJ_indep hqJ_doeblin hfirst_mom hsecond_mom
  have hPZ : ∀ y : Fin b → X,
      uProb (fun C : Ω₁ => ¬ ∃ t : Fin S → Fin M₀, Hits C t y) ≤ 1 / 2 := by
    intro y
    let P := ∏ ℓ : Fin b, p₁ (y ℓ)
    have h1sub_pos : 0 < 1 - α₀ ^ (R / D₀) := lt_of_lt_of_le (exp_pos _) hR_α₀_1
    have hP_pos : 0 < P := Finset.prod_pos fun ℓ _ =>
      lt_of_lt_of_le (div_pos h1sub_pos hcX_pos) (hp₁_lb (y ℓ))
    have hP_lb : exp (-((1 + ε / 2) * ((b : ℝ) * Real.log cX))) ≤ P := by
      have hone_lb : ∀ ℓ : Fin b, exp (-((1 + ε / 2) * Real.log cX)) ≤ p₁ (y ℓ) := fun ℓ => by
        calc exp (-((1 + ε / 2) * Real.log cX))
            = exp (-(ε / 2) * Real.log cX) / cX := by
                rw [eq_div_iff (ne_of_gt hcX_pos)]
                calc exp (-((1 + ε / 2) * Real.log cX)) * cX
                    = exp (-((1 + ε / 2) * Real.log cX)) * exp (Real.log cX) := by
                        rw [exp_log hcX_pos]
                  _ = exp (-(ε / 2) * Real.log cX) := by
                        rw [← exp_add]; congr 1; ring
          _ ≤ (1 - α₀ ^ (R / D₀)) / cX := div_le_div_of_nonneg_right hR_α₀_1 (le_of_lt hcX_pos)
          _ ≤ p₁ (y ℓ) := hp₁_lb (y ℓ)
      calc exp (-((1 + ε / 2) * ((b : ℝ) * Real.log cX)))
          = ∏ _ℓ : Fin b, exp (-((1 + ε / 2) * Real.log cX)) := by
              rw [prod_const, card_univ, card_fin, ← exp_nat_mul]
              congr 1; ring
        _ ≤ ∏ ℓ : Fin b, p₁ (y ℓ) := fPrLe univ _ _
                (fun _ _ => le_of_lt (exp_pos _)) (fun ℓ _ => hone_lb ℓ)
    refine pzMom hM₀_pos (fun C t => Hits C t y) P hP_pos
      (fun J => ∏ ℓ : Fin b, qJ J (y ℓ)) (fun t => hfirst_mom t y)
      (fun t₁ t₂ => hsecond_mom t₁ t₂ y)
      (cvTSm hS_pos hM₀_pos hε0 hε1 hlogm hP_pos hb_le hM₀_lb hm_c0 hm_cA hm_cB hP_lb
        (fun ℓ => p₁ (y ℓ)) rfl (fun J ℓ => qJ J (y ℓ)) (fun _ _ => uPrNn _)
        (fun J ℓ => hqJ_triv J (y ℓ)) (fun ℓ => hqJ_indep (y ℓ)) fun J hJr ℓ => ?_)
    rcases hqJ_doeblin J (y ℓ) with ⟨T₁, hr_le, hq1⟩
    have hp2 : ((1 - α₀ ^ (R / D₀)) / cX) ^ 2 ≤ p₁ (y ℓ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt h1sub_pos) (le_of_lt hcX_pos)) (hp₁_lb (y ℓ)) 2
    calc qJ J (y ℓ)
        ≤ (1 + cX ^ 2 * α₁ ^ ((T₁ - 3 * D₀) / Gstep)) / cX ^ 2 := hq1
      _ ≤ (1 - α₀ ^ (R / D₀)) ^ 2 * exp (Real.log cX / (2 * (S : ℝ))) / cX ^ 2 :=
          div_le_div_of_nonneg_right (hR_α₁ J.card T₁ hJr hr_le) (sq_nonneg cX)
      _ = ((1 - α₀ ^ (R / D₀)) / cX) ^ 2 * exp (Real.log cX / (2 * (S : ℝ))) := by ring
      _ ≤ p₁ (y ℓ) ^ 2 * exp (Real.log cX / (2 * (S : ℝ))) :=
          mul_le_mul_of_nonneg_right hp2 (le_of_lt (exp_pos _))
  exact ⟨hb_ge1, cvAmp hXne R b M₀ hM₀_pos act x₀ hPZ⟩

private lemma qtPerm_comm_same_axis {n : ℕ} (ax : Fin 3) (l₁ l₂ : Fin n) :
    qtPerm ax l₁ * qtPerm ax l₂ = qtPerm ax l₂ * qtPerm ax l₁ := by
  by_cases h : l₁ = l₂
  · subst h; rfl
  · apply Equiv.ext; intro s
    change quarterTurn ax l₁ (quarterTurn ax l₂ s) = quarterTurn ax l₂ (quarterTurn ax l₁ s)
    have hfix : ∀ (l : Fin n) (t : StickerPosition n), t.1 ax ≠ l → quarterTurn ax l t = t := by
      intro l t ht; unfold quarterTurn; exact if_neg ht
    by_cases h1 : s.1 ax = l₁
    · have h2 : s.1 ax ≠ l₂ := fun e => h (h1.symm.trans e)
      have h2' : (quarterTurn ax l₁ s).1 ax ≠ l₂ := by rw [quarterTurn_axis_coord]; exact h2
      rw [hfix l₂ s h2, hfix l₂ _ h2']
    · have h1' : (quarterTurn ax l₂ s).1 ax ≠ l₁ := by rw [quarterTurn_axis_coord]; exact h1
      rw [hfix l₁ _ h1', hfix l₁ s h1]

private lemma colSliceMove_comm {n : ℕ} (ax : Fin 3) (lb isInv : Bool)
    (j₁ j₂ : ℕ) (hj₁ : j₁ ∈ interiorDepths n) (hj₂ : j₂ ∈ interiorDepths n) :
    movePerm (cSlMv j₁ hj₁ ax lb isInv) * movePerm (cSlMv j₂ hj₂ ax lb isInv) =
      movePerm (cSlMv j₂ hj₂ ax lb isInv) * movePerm (cSlMv j₁ hj₁ ax lb isInv) := by
  have hc : Commute (qtPerm ax (cLayN j₁ hj₁ lb)) (qtPerm ax (cLayN j₂ hj₂ lb)) :=
    qtPerm_comm_same_axis ax _ _
  exact hc.pow_pow _ _

private lemma colBucket_perm_cancel {n : ℕ} (ax : Fin 3) (lb : Bool)
    (L₁ L₂ : List {j : ℕ // j ∈ interiorDepths n}) (hperm : L₁.Perm L₂) :
    wordPerm (L₁.map fun j => cSlMv j.1 j.2 ax lb false) *
      wordPerm (L₂.map fun j => cSlMv j.1 j.2 ax lb true) = 1 := by
  have heq : wordPerm (L₁.map fun j => cSlMv j.1 j.2 ax lb false) =
      wordPerm (L₂.map fun j => cSlMv j.1 j.2 ax lb false) := by
    induction hperm with
    | nil => rfl
    | cons x _ ih => simp [wpCns, ih]
    | swap x y l =>
      simp only [map_cons, wpCns, ← mul_assoc]
      rw [colSliceMove_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [heq]; clear hperm heq L₁
  induction L₂ with
  | nil => simp [wordPerm]
  | cons x L ih =>
    have hcomm_list : ∀ T : List {j : ℕ // j ∈ interiorDepths n},
        wordPerm (T.map fun j => cSlMv j.1 j.2 ax lb false) * movePerm (cSlMv x.1 x.2 ax lb true) =
        movePerm (cSlMv x.1 x.2 ax lb true) *
          wordPerm (T.map fun j => cSlMv j.1 j.2 ax lb false) := by
      intro T; induction T with
      | nil => simp [wordPerm]
      | cons y T ihT =>
        have hc : Commute (qtPerm ax (cLayN y.1 y.2 lb)) (qtPerm ax (cLayN x.1 x.2 lb)) :=
          qtPerm_comm_same_axis ax _ _
        have hxy : movePerm (cSlMv y.1 y.2 ax lb false) * movePerm (cSlMv x.1 x.2 ax lb true) =
          movePerm (cSlMv x.1 x.2 ax lb true) *
            movePerm (cSlMv y.1 y.2 ax lb false) := hc.pow_pow _ _
        simp only [map_cons, wpCns, mul_assoc, ihT]
        rw [← mul_assoc, hxy, mul_assoc]
    have hxx : movePerm (cSlMv x.1 x.2 ax lb false) *
        movePerm (cSlMv x.1 x.2 ax lb true) = 1 := by
      change qtPerm ax (cLayN x.1 x.2 lb) ^ 1 * qtPerm ax (cLayN x.1 x.2 lb) ^ 3 = 1
      rw [← pow_add]; exact qtPw4 _ _
    simp only [map_cons, wpCns]
    calc movePerm (cSlMv x.1 x.2 ax lb false) *
            wordPerm (L.map fun j => cSlMv j.1 j.2 ax lb false) *
            (movePerm (cSlMv x.1 x.2 ax lb true) *
            wordPerm (L.map fun j => cSlMv j.1 j.2 ax lb true))
        = movePerm (cSlMv x.1 x.2 ax lb false) *
            (wordPerm (L.map fun j => cSlMv j.1 j.2 ax lb false) *
              movePerm (cSlMv x.1 x.2 ax lb true)) *
            wordPerm (L.map fun j => cSlMv j.1 j.2 ax lb true) := by group
      _ = (movePerm (cSlMv x.1 x.2 ax lb false) * movePerm (cSlMv x.1 x.2 ax lb true)) *
            (wordPerm (L.map fun j => cSlMv j.1 j.2 ax lb false) *
              wordPerm (L.map fun j => cSlMv j.1 j.2 ax lb true)) := by
            rw [hcomm_list]; group
      _ = 1 := by rw [hxx, ih, one_mul]

private def blockRowMoves {n b : ℕ} (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cw : Fin b → RowCode) : List (Move n) :=
  (finRange b).flatMap fun ℓ => rcMvs (A ℓ).1 (A ℓ).2 (cw ℓ)

private lemma blockRowMoves_qt {n b : ℕ} (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cw : Fin b → RowCode) : ∀ m ∈ blockRowMoves A cw, m.IsQuarterTurn := by
  intro m hm
  rcases mem_flatMap.mp hm with ⟨ℓ, _, hℓ⟩
  exact rowCodeMoves_qt _ _ _ m hℓ

private lemma blockRowMoves_length_le {n b : ℕ} (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cw : Fin b → RowCode) : (blockRowMoves A cw).length ≤ 12 * b := by
  suffices ∀ L : List (Fin b),
      (L.flatMap fun ℓ => rcMvs (A ℓ).1 (A ℓ).2 (cw ℓ)).length ≤ 12 * L.length by
    simpa [blockRowMoves] using this (finRange b)
  intro L; induction L with
  | nil => simp
  | cons ℓ L ih =>
    simp only [flatMap_cons, length_append, List.length_cons]
    have := rowCodeMoves_length_le (A ℓ).1 (A ℓ).2 (cw ℓ)
    have hr : 12 * (L.length + 1) = 12 + 12 * L.length := by ring
    omega

private lemma blockRowMoves_depths {n b : ℕ} (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cw : Fin b → RowCode) :
    ∀ m ∈ blockRowMoves A cw, ∃ ℓ : Fin b, sliceDepth m.layer = (A ℓ).1 := by
  intro m hm
  rcases mem_flatMap.mp hm with ⟨ℓ, _, hℓ⟩
  exact ⟨ℓ, rowCodeMoves_depth _ _ _ m hℓ⟩

private def bPAux {n b M : ℕ} (hn : 1 ≤ n)
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cols : List {j : ℕ // j ∈ interiorDepths n})
    (q : Fin 12) (code : Fin M → Fin b → RowCode)
    (bucketOf : {j : ℕ // j ∈ interiorDepths n} → Fin M) :
    List (Fin M) → List (Move n) → List (Move n)
  | [], prev => invWord prev
  | s :: rest, prev =>
    let info := passInfo q
    let sp := tmplSpec info.1
    let bkt := cols.filter fun j => bucketOf j == s
    let nxt := blockRowMoves A (code s)
    let seg := invWord prev ++ nxt ++ [oFcMv hn sp.1 false] ++
      (bkt.map fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) ++
      [oFcMv hn sp.1 true]
    seg ++ bPAux hn A cols q code bucketOf rest nxt

private def buildPassStream {n b M : ℕ} (hn : 1 ≤ n)
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cols : List {j : ℕ // j ∈ interiorDepths n})
    (q : Fin 12) (code : Fin M → Fin b → RowCode)
    (bucketOf : {j : ℕ // j ∈ interiorDepths n} → Fin M) : List (Move n) :=
  bPAux hn A cols q code bucketOf (finRange M) []

private lemma bPQLP {n b M : ℕ} (hn : 1 ≤ n)
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cols : List {j : ℕ // j ∈ interiorDepths n})
    (q : Fin 12) (code : Fin M → Fin b → RowCode)
    (bucketOf : {j : ℕ // j ∈ interiorDepths n} → Fin M) :
    let ps := buildPassStream hn A cols q code bucketOf
    let flatCols := (finRange M).flatMap fun s => cols.filter fun j => bucketOf j == s
    (∀ m ∈ ps, m.IsQuarterTurn) ∧ ps.length ≤ cols.length + (24 * b + 2) * M + 12 * b ∧
      flatCols.Perm cols := by
  intro ps flatCols
  have hqt : ∀ (L : List (Fin M)) (prev : List (Move n)), (∀ m ∈ prev, m.IsQuarterTurn) →
      ∀ m ∈ bPAux hn A cols q code bucketOf L prev, m.IsQuarterTurn := by
    intro L; induction L with
    | nil => intro prev hp; exact invWord_isQuarterTurn hp
    | cons s L ih =>
      intro prev hp m hm
      simp only [bPAux, mem_append, mem_cons, not_mem_nil, or_false, mem_map] at hm
      rcases hm with ((((hm | hm) | rfl) | ⟨j, _, rfl⟩) | rfl) | hm
      · exact invWord_isQuarterTurn hp m hm
      · exact blockRowMoves_qt _ _ m hm
      · left; rfl
      · cases (passInfo q).2 <;> simp [cSlMv, Move.IsQuarterTurn]
      · right; rfl
      · exact ih _ (blockRowMoves_qt _ _) m hm
  have hlen_aux : ∀ (L : List (Fin M)) (prev : List (Move n)), prev.length ≤ 12 * b →
      (bPAux hn A cols q code bucketOf L prev).length ≤
        ((L.flatMap fun s => cols.filter fun j => bucketOf j == s).length) +
          (24 * b + 2) * L.length + 12 * b := by
    intro L; induction L with
    | nil => intro prev hp; simp [bPAux, invWord_length]; omega
    | cons s L ih =>
      intro prev hp
      have hnxt := blockRowMoves_length_le A (code s)
      have hrec := ih _ hnxt
      dsimp only [bPAux]
      simp only [length_append, invWord_length, length_map, flatMap_cons,
        List.length_cons, List.length_nil]
      have hr : (24 * b + 2) * (L.length + 1) = (24 * b + 2) + (24 * b + 2) * L.length := by ring
      omega
  have hflat_perm : ((finRange M).flatMap fun s =>
      cols.filter fun j => bucketOf j == s).Perm cols := by
    have hgen : ∀ c : List {j : ℕ // j ∈ interiorDepths n},
        ((finRange M).flatMap fun s => c.filter fun j => bucketOf j == s).Perm c := by
      intro c; induction c with
      | nil => simp
      | cons x c ih =>
        have hsplit : ∀ L : List (Fin M), L.Nodup →
            (L.flatMap fun s => (x :: c).filter fun j => bucketOf j == s).Perm
              ((if bucketOf x ∈ L then [x] else []) ++
                (L.flatMap fun s => c.filter fun j => bucketOf j == s)) := by
          intro L hnd; induction L with
          | nil => simp
          | cons s L ihL =>
            rw [nodup_cons] at hnd
            rw [flatMap_cons, List.filter_cons]
            have hih := ihL hnd.2
            by_cases hxs : bucketOf x = s
            · have hbt : (bucketOf x == s) = true := beq_iff_eq.mpr hxs
              have hnotL : bucketOf x ∉ L := hxs ▸ hnd.1
              have hmem_s : bucketOf x ∈ s :: L := hxs ▸ mem_cons_self
              rw [hbt, if_pos rfl, if_pos hmem_s, cons_append, cons_append, nil_append]
              refine List.Perm.cons x ((List.Perm.append_left _ hih).trans ?_)
              rw [if_neg hnotL, nil_append]; exact List.Perm.refl _
            · have hbf : (bucketOf x == s) = false := beq_false_of_ne hxs
              have hmem_eq : (bucketOf x ∈ s :: L) ↔ (bucketOf x ∈ L) := by simp [hxs]
              rw [hbf, if_neg Bool.false_ne_true, if_congr hmem_eq rfl rfl]
              refine (List.Perm.append_left _ hih).trans ?_
              have hpc := List.Perm.append_right
                (L.flatMap fun s' => c.filter fun j => bucketOf j == s')
                (List.perm_append_comm (l₁ := c.filter fun j => bucketOf j == s)
                  (l₂ := if bucketOf x ∈ L then [x] else []))
              rw [List.append_assoc, List.append_assoc] at hpc
              exact hpc
        have h1 := hsplit (finRange M) (nodup_finRange M)
        rw [if_pos (mem_finRange _), cons_append, nil_append] at h1
        exact h1.trans (List.Perm.cons x ih)
    exact hgen cols
  refine ⟨hqt _ [] (fun _ h => False.elim (not_mem_nil h)), ?_, hflat_perm⟩
  have h0 := hlen_aux (finRange M) [] (Nat.zero_le _)
  rwa [hflat_perm.length_eq, length_finRange] at h0

private lemma bPFxO {n b M : ℕ} (hn : 1 ≤ n)
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n})
    (cols : List {j : ℕ // j ∈ interiorDepths n})
    (q : Fin 12) (code : Fin M → Fin b → RowCode)
    (bucketOf : {j : ℕ // j ∈ interiorDepths n} → Fin M) :
    let ps := buildPassStream hn A cols q code bucketOf
    let info := passInfo q
    let sp := tmplSpec info.1
    let flatCols := (finRange M).flatMap fun s => cols.filter fun j => bucketOf j == s
    (∀ st : StickerPosition n,
      (∀ j ∈ cols, ∀ a : Fin 3, sliceDepth (st.1 a) ≠ j.1) → wordPerm ps st = st) ∧
    (∀ st : StickerPosition n, (∀ (ℓ : Fin b) (a : Fin 3), sliceDepth (st.1 a) ≠ (A ℓ).1) →
      wordPerm ps st = wordPerm ([oFcMv hn sp.1 false] ++
        (flatCols.map fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) ++
        [oFcMv hn sp.1 true]) st) := by
  intro ps info sp flatCols
  let F := oFcMv hn sp.1 false
  let Finv := oFcMv hn sp.1 true
  have hFF : movePerm F * movePerm Finv = 1 := by
    change qtPerm sp.1 ⟨0, hn⟩ ^ 1 * qtPerm sp.1 ⟨0, hn⟩ ^ 3 = 1
    rw [← pow_add]; exact qtPw4 _ _
  have hFF' : movePerm Finv * movePerm F = 1 := by
    change qtPerm sp.1 ⟨0, hn⟩ ^ 3 * qtPerm sp.1 ⟨0, hn⟩ ^ 1 = 1
    rw [← pow_add]; exact qtPw4 _ _
  let bucketPerm : Fin M → Perm (StickerPosition n) := fun s =>
    let bkt := cols.filter fun j => bucketOf j == s
    wordPerm ([F] ++ (bkt.map fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) ++ [Finv])
  let conjBucket : Fin M → Perm (StickerPosition n) := fun s =>
    let rw := wordPerm (blockRowMoves A (code s))
    rw * bucketPerm s * rw⁻¹
  have htele : ∀ (L : List (Fin M)) (prev : List (Move n)),
      wordPerm (bPAux hn A cols q code bucketOf L prev) =
        (wordPerm prev)⁻¹ * (L.map conjBucket).prod := by
    intro L; induction L with
    | nil => intro prev; simp [bPAux, wordPerm_invWord]
    | cons s L ih =>
      intro prev
      simp only [bPAux, wordPerm_append, wordPerm_invWord, ih, map_cons, prod_cons]
      dsimp only [conjBucket, bucketPerm, F, Finv, sp, info]
      simp only [wordPerm_append, mul_assoc]
  have hps_perm : wordPerm ps = ((finRange M).map conjBucket).prod := by
    change wordPerm (buildPassStream hn A cols q code bucketOf) = _
    rw [buildPassStream, htele]; simp [wordPerm]
  refine ⟨?_, ?_⟩
  · -- (4) Fixes stickers with no depth in cols
    intro st hst
    have hbkt_fix : ∀ (s : Fin M) (t : StickerPosition n),
        (∀ j ∈ cols, ∀ a : Fin 3, sliceDepth (t.1 a) ≠ j.1) → bucketPerm s t = t := by
      intro s t ht
      simp only [bucketPerm, wordPerm_append, wpCns, wpNil, mul_one, mul_apply]
      have ht' : ∀ j ∈ cols, ∀ a : Fin 3, sliceDepth ((movePerm Finv t).1 a) ≠ j.1 := by
        intro j hj a ha
        have h1 : ∃ c, sliceDepth ((wordPerm [Finv] t).1 c) = j.1 :=
          ⟨a, by simpa [wordPerm] using ha⟩
        rw [hasDepth_wordPerm] at h1; rcases h1 with ⟨c, hc⟩; exact ht j hj c hc
      have hcfix : wordPerm ((cols.filter fun j => bucketOf j == s).map fun j =>
          cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) (movePerm Finv t) = movePerm Finv t :=
        wordPerm_fix_of_no_depth _ _ fun m hm a => by
          rcases mem_map.mp hm with ⟨j, hj, rfl⟩
          simp only [cSlMv, cLNDp]
          exact ht' j (mem_of_mem_filter hj) a
      rw [hcfix]
      change (movePerm F * movePerm Finv) t = t; rw [hFF]; rfl
    have hconj_fix : ∀ (s : Fin M), conjBucket s st = st := fun s => by
      simp only [conjBucket, mul_apply]
      have hst' : ∀ j ∈ cols, ∀ a : Fin 3,
          sliceDepth (((wordPerm (blockRowMoves A (code s)))⁻¹ st).1 a) ≠ j.1 := by
        intro j hj a ha
        have h1 : ∃ c, sliceDepth ((wordPerm (invWord (blockRowMoves A (code s))) st).1 c) = j.1 :=
          ⟨a, by simpa [wordPerm_invWord] using ha⟩
        rw [hasDepth_wordPerm] at h1; rcases h1 with ⟨c, hc⟩; exact hst j hj c hc
      rw [hbkt_fix s _ hst', perm_apply_inv]
    rw [hps_perm]
    generalize finRange M = L
    induction L with
    | nil => rfl
    | cons s L ih => simp [mul_apply, ih, hconj_fix]
  · -- (5) On stickers with no depth in A, reduces to F * colMoves(flatCols) * F⁻¹
    intro st hst
    have hrw_fix : ∀ (s : Fin M) (t : StickerPosition n),
        (∀ ℓ : Fin b, ∀ a : Fin 3, sliceDepth (t.1 a) ≠ (A ℓ).1) →
        wordPerm (blockRowMoves A (code s)) t = t ∧
          (wordPerm (blockRowMoves A (code s)))⁻¹ t = t := by
      intro s t ht
      have h1 : wordPerm (blockRowMoves A (code s)) t = t :=
        wordPerm_fix_of_no_depth _ t fun m hm a => by
          rcases blockRowMoves_depths A (code s) m hm with ⟨ℓ, hℓ⟩
          rw [hℓ]; exact ht ℓ a
      exact ⟨h1, by rw [Perm.inv_eq_iff_eq, h1]⟩
    have hconj_red : ∀ (s : Fin M) (t : StickerPosition n),
        (∀ ℓ : Fin b, ∀ a : Fin 3, sliceDepth (t.1 a) ≠ (A ℓ).1) →
        conjBucket s t = bucketPerm s t := fun s t ht => by
      simp only [conjBucket, mul_apply, (hrw_fix s t ht).2]
      have ht' : ∀ ℓ : Fin b, ∀ a : Fin 3, sliceDepth ((bucketPerm s t).1 a) ≠ (A ℓ).1 := by
        intro ℓ a ha
        have h1 : ∃ c, sliceDepth ((bucketPerm s t).1 c) = (A ℓ).1 := ⟨a, ha⟩
        dsimp only [bucketPerm] at h1; rw [hasDepth_wordPerm] at h1
        rcases h1 with ⟨c, hc⟩; exact ht ℓ c hc
      exact (hrw_fix s _ ht').1
    have hbkt_merge : ∀ L : List (Fin M), (L.map bucketPerm).prod =
          wordPerm ([F] ++ ((L.flatMap fun s => cols.filter fun j => bucketOf j == s).map
            fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) ++ [Finv]) := by
      intro L; induction L with
      | nil =>
        simp only [map_nil, prod_nil, flatMap_nil, List.append_nil,
          wordPerm_append, wpCns, wpNil, mul_one, hFF]
      | cons s L ih =>
        rw [map_cons, prod_cons, ih]
        dsimp only [bucketPerm]
        simp only [flatMap_cons, map_append, wordPerm_append, wpCns, wpNil, mul_one]
        set C₁ := wordPerm ((cols.filter fun j => bucketOf j == s).map
          fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2)
        set C₂ := wordPerm (((L.flatMap fun s' => cols.filter fun j => bucketOf j == s').map
          fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2))
        calc movePerm F * C₁ * movePerm Finv * (movePerm F * C₂ * movePerm Finv)
            = movePerm F * C₁ * ((movePerm Finv * movePerm F) * (C₂ * movePerm Finv)) := by
                simp only [mul_assoc]
          _ = movePerm F * (C₁ * C₂) * movePerm Finv := by
                rw [hFF', one_mul]; simp only [mul_assoc]
    rw [hps_perm, ← hbkt_merge]
    generalize finRange M = L
    induction L with
    | nil => rfl
    | cons s L ih =>
      simp only [map_cons, prod_cons, mul_apply, ih]
      refine hconj_red s _ fun ℓ a ha => ?_
      have h1 : ∃ c, sliceDepth (((L.map bucketPerm).prod st).1 c) = (A ℓ).1 := ⟨a, ha⟩
      rw [hbkt_merge, hasDepth_wordPerm] at h1
      rcases h1 with ⟨c, hc⟩; exact hst ℓ c hc

private lemma bRMTg {n b : ℕ}
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n}) (hAinj : Function.Injective A)
    (cw : Fin b → RowCode) (ℓ : Fin b) (jval : ℕ) (hdisj : ∀ ℓ' : Fin b, (A ℓ').1 ≠ jval)
    (t : StickerPosition n)
    (ht : ∀ d : ℕ, (∃ a : Fin 3, sliceDepth (t.1 a) = d) → d = 0 ∨ d = (A ℓ).1 ∨ d = jval) :
    wordPerm (blockRowMoves A cw) t = wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (cw ℓ)) t := by
  have hL : ∀ (L : List (Fin b)), L.Nodup →
      wordPerm (L.flatMap fun ℓ' => rcMvs (A ℓ').1 (A ℓ').2 (cw ℓ')) t =
        if ℓ ∈ L then wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (cw ℓ)) t else t := by
    intro L hnd; induction L with
    | nil => simp [wordPerm]
    | cons ℓ' L ih =>
      rw [nodup_cons] at hnd
      rw [flatMap_cons, wordPerm_append, mul_apply, ih hnd.2]
      by_cases he : ℓ' = ℓ
      · subst he; rw [if_neg hnd.1, if_pos mem_cons_self]
      · have hneA : (A ℓ').1 ≠ (A ℓ).1 := fun e => he (hAinj (Subtype.ext e))
        have hmem_iff : (ℓ ∈ ℓ' :: L) ↔ (ℓ ∈ L) := by simp [Ne.symm he]
        rw [if_congr hmem_iff rfl rfl]
        set u := if ℓ ∈ L then wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (cw ℓ)) t else t
        have hu : ∀ a : Fin 3, sliceDepth (u.1 a) ≠ (A ℓ').1 := by
          intro a ha
          have hex : ∃ c, sliceDepth (t.1 c) = (A ℓ').1 := by
            by_cases hm : ℓ ∈ L
            · have h1 : ∃ c, sliceDepth
                  ((wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (cw ℓ)) t).1 c) = (A ℓ').1 :=
                ⟨a, by simpa [u, hm] using ha⟩
              rwa [hasDepth_wordPerm] at h1
            · exact ⟨a, by simpa [u, hm] using ha⟩
          have h1 := (mem_interiorDepths.mp (A ℓ').2).1
          rcases ht _ hex with h0 | hA | hj
          · omega
          · exact hneA hA
          · exact hdisj ℓ' hj
        exact wordPerm_fix_of_no_depth _ _ fun m hm a => by
          rw [rowCodeMoves_depth _ _ _ m hm]; exact hu a
  have h1 := hL (finRange b) (nodup_finRange b)
  rw [if_pos (mem_finRange ℓ)] at h1; exact h1

private lemma cBkTg {n : ℕ} (ax : Fin 3) (lb isInv : Bool)
    (ival : ℕ) (j : {j' : ℕ // j' ∈ interiorDepths n})
    (bkt : List {j' : ℕ // j' ∈ interiorDepths n}) (hnd : bkt.Nodup)
    (hdisj : ∀ j' ∈ bkt, ival ≠ j'.1) (t : StickerPosition n)
    (ht : ∀ d : ℕ, (∃ a : Fin 3, sliceDepth (t.1 a) = d) → d = 0 ∨ d = ival ∨ d = j.1) :
    wordPerm (bkt.map fun j' => cSlMv j'.1 j'.2 ax lb isInv) t =
      if j ∈ bkt then movePerm (cSlMv j.1 j.2 ax lb isInv) t else t := by
  induction bkt with
  | nil => simp [wordPerm]
  | cons j' L ih =>
    rw [nodup_cons] at hnd
    rw [map_cons, wpCns, mul_apply, ih hnd.2 (fun x hx => hdisj x (mem_cons_of_mem _ hx))]
    by_cases he : j' = j
    · subst he; rw [if_neg hnd.1, if_pos mem_cons_self]
    · have hnej : j'.1 ≠ j.1 := fun e => he (Subtype.ext e)
      have hmi : (j ∈ j' :: L) ↔ (j ∈ L) := by simp [Ne.symm he]
      rw [if_congr hmi rfl rfl]
      set u := if j ∈ L then movePerm (cSlMv j.1 j.2 ax lb isInv) t else t
      have hu : ∀ a : Fin 3, sliceDepth (u.1 a) ≠ j'.1 := fun a ha => by
        have hex : ∃ c, sliceDepth (t.1 c) = j'.1 := by
          by_cases hm : j ∈ L
          · have h1 : ∃ c, sliceDepth
                ((wordPerm [cSlMv j.1 j.2 ax lb isInv] t).1 c) = j'.1 :=
              ⟨a, by simpa [u, hm, wordPerm] using ha⟩
            rwa [hasDepth_wordPerm] at h1
          · exact ⟨a, by simpa [u, hm] using ha⟩
        have hj1 := (mem_interiorDepths.mp j'.2).1
        rcases ht _ hex with h0 | hA | hjv
        · omega
        · exact hdisj j' mem_cons_self hA.symm
        · exact hnej hjv
      simpa [wordPerm] using wordPerm_fix_of_no_depth [cSlMv j'.1 j'.2 ax lb isInv] u
        fun m hm a => by
          rcases mem_singleton.mp hm with rfl
          dsimp only [cSlMv]; rw [cLNDp j'.1 j'.2 lb]; exact hu a

private lemma bPOnP {n b M : ℕ} (hn : 1 ≤ n)
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n}) (hAinj : Function.Injective A)
    (cols : List {j : ℕ // j ∈ interiorDepths n}) (hcols_nd : cols.Nodup)
    (hdisj : ∀ (ℓ : Fin b), ∀ j ∈ cols, (A ℓ).1 ≠ j.1)
    (q : Fin 12) (code : Fin M → Fin b → RowCode)
    (bucketOf : {j : ℕ // j ∈ interiorDepths n} → Fin M)
    (ℓ : Fin b) (j : {j // j ∈ interiorDepths n}) (hj : j ∈ cols) (ch : Bool) (x : ObliqueIdx) :
    let info := passInfo q
    let sp := tmplSpec info.1
    let F := oFcMv hn sp.1 false
    let Finv := oFcMv hn sp.1 true
    let conjBucket : Fin M → Perm (StickerPosition n) := fun s =>
      let rw := wordPerm (blockRowMoves A (code s))
      let bkt := cols.filter fun j' => bucketOf j' == s
      rw * wordPerm ([F] ++ (bkt.map fun j' => cSlMv j'.1 j'.2 (sp.1 + 1) sp.2 info.2) ++
        [Finv]) * rw⁻¹
    let φ := pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj)
    ((finRange M).map conjBucket).prod (liftSticker φ (obliqueSticker ch x)) =
      liftSticker φ (obliqueSticker ch
        ((if ch then (passStep q (code (bucketOf j) ℓ)).2
          else (passStep q (code (bucketOf j) ℓ)).1) x)) := by
  intro info sp F Finv conjBucket φ
  let TargetS : StickerPosition n → Prop := fun t =>
    ∀ d : ℕ, (∃ a : Fin 3, sliceDepth (t.1 a) = d) → d = 0 ∨ d = (A ℓ).1 ∨ d = j.1
  have hTS_pres : ∀ (ms : List (Move n)) {t}, TargetS t → TargetS (wordPerm ms t) :=
    fun ms {t} ht d hd => ht d ((hasDepth_wordPerm ms t d).mp hd)
  have hrw_red : ∀ (s : Fin M) {t : StickerPosition n}, TargetS t →
      wordPerm (blockRowMoves A (code s)) t =
        wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (code s ℓ)) t := fun s {t} ht =>
    bRMTg A hAinj (code s) ℓ j.1 (fun ℓ' => hdisj ℓ' j hj) t ht
  have hrw_inv : ∀ (s : Fin M) {t : StickerPosition n}, TargetS t →
      (wordPerm (blockRowMoves A (code s)))⁻¹ t =
        (wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (code s ℓ)))⁻¹ t := fun s {t} ht => by
    apply (wordPerm (blockRowMoves A (code s))).injective
    rw [perm_apply_inv]
    have ht' : TargetS ((wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (code s ℓ)))⁻¹ t) := by
      rw [← wordPerm_invWord]; exact hTS_pres _ ht
    rw [hrw_red s ht', perm_apply_inv]
  have hconj_on : ∀ (s : Fin M) {t : StickerPosition n}, TargetS t →
      conjBucket s t = if s = bucketOf j then
        wordPerm (singlePairPassMoves (A ℓ).1 j.1 (A ℓ).2 j.2 q (code s ℓ)) t else t := by
    intro s t ht
    let bkt := cols.filter fun j' => bucketOf j' == s
    have hmem_bkt : j ∈ bkt ↔ s = bucketOf j := by
      rw [List.mem_filter, beq_iff_eq]; exact ⟨fun h => h.2.symm, fun h => ⟨hj, h.symm⟩⟩
    let t₁ := (wordPerm (rcMvs (A ℓ).1 (A ℓ).2 (code s ℓ)))⁻¹ t
    have ht₁ : TargetS t₁ := by
      change TargetS ((wordPerm _)⁻¹ t); rw [← wordPerm_invWord]; exact hTS_pres _ ht
    have ht₂ : TargetS (movePerm Finv t₁) := by simpa [wordPerm] using hTS_pres [Finv] ht₁
    simp only [conjBucket, wordPerm_append, wpCns, wpNil, mul_one, mul_apply, hrw_inv s ht]
    change wordPerm (blockRowMoves A (code s))
      (movePerm F (wordPerm (bkt.map _) (movePerm Finv t₁))) = _
    rw [cBkTg (sp.1 + 1) sp.2 info.2 (A ℓ).1 j bkt (hcols_nd.filter _)
      (fun z hz => hdisj ℓ z (mem_of_mem_filter hz)) (movePerm Finv t₁) ht₂]
    by_cases hs : s = bucketOf j
    · rw [if_pos (hmem_bkt.mpr hs), if_pos hs]
      have ht₃ : TargetS (movePerm F
          (movePerm (cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) (movePerm Finv t₁))) := by
        simpa [wordPerm] using hTS_pres
          [F, cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2, Finv] ht₁
      rw [hrw_red s ht₃]
      simp only [singlePairPassMoves, wordPerm_append, wpCns, wpNil, mul_one,
        wordPerm_invWord, mul_apply]; rfl
    · rw [if_neg (fun hm => hs (hmem_bkt.mp hm)), if_neg hs]
      rw [oFcCn hn sp.1 t₁, hrw_red s ht₁]; exact perm_apply_inv _ t
  have hinit : TargetS (liftSticker φ (obliqueSticker ch x)) :=
    fun d hd => pStDp (A ℓ).2 j.2 (hdisj ℓ j hj) ch x d hd
  have hloop : ∀ (L : List (Fin M)), L.Nodup →
      (L.map conjBucket).prod (liftSticker φ (obliqueSticker ch x)) = if bucketOf j ∈ L then
          wordPerm (singlePairPassMoves (A ℓ).1 j.1 (A ℓ).2 j.2 q (code (bucketOf j) ℓ))
            (liftSticker φ (obliqueSticker ch x))
        else liftSticker φ (obliqueSticker ch x) := by
    intro L hnd; induction L with
    | nil => simp
    | cons s L ih =>
      rw [nodup_cons] at hnd
      simp only [map_cons, prod_cons, mul_apply, ih hnd.2]
      by_cases hs : s = bucketOf j
      · subst hs; simp only [hnd.1, ↓reduceIte, mem_cons, true_or]
        rw [hconj_on (bucketOf j) hinit, if_pos rfl]
      · rw [if_congr (show (bucketOf j ∈ s :: L) ↔ (bucketOf j ∈ L) by simp [Ne.symm hs]) rfl rfl]
        have hts : TargetS (if bucketOf j ∈ L then
            wordPerm (singlePairPassMoves (A ℓ).1 j.1 (A ℓ).2 j.2 q (code (bucketOf j) ℓ))
              (liftSticker φ (obliqueSticker ch x))
            else liftSticker φ (obliqueSticker ch x)) := by
          split_ifs <;> [exact hTS_pres _ hinit; exact hinit]
        rw [hconj_on s hts, if_neg hs]
  rw [hloop (finRange M) (nodup_finRange M), if_pos (mem_finRange _)]
  exact (sPPSp (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj) q
    (code (bucketOf j) ℓ)).2.2 ch x

private lemma buildPassStream_spec {n b M : ℕ} (hn : 1 ≤ n)
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n}) (hAinj : Function.Injective A)
    (cols : List {j : ℕ // j ∈ interiorDepths n}) (hcols_nd : cols.Nodup)
    (hdisj : ∀ (ℓ : Fin b), ∀ j ∈ cols, (A ℓ).1 ≠ j.1)
    (q : Fin 12) (code : Fin M → Fin b → RowCode)
    (bucketOf : {j : ℕ // j ∈ interiorDepths n} → Fin M) :
    let ps := buildPassStream hn A cols q code bucketOf
    let info := passInfo q
    let sp := tmplSpec info.1
    let flatCols := (finRange M).flatMap fun s => cols.filter fun j => bucketOf j == s
    (∀ m ∈ ps, m.IsQuarterTurn) ∧
    ps.length ≤ cols.length + (24 * b + 2) * M + 12 * b ∧
    flatCols.Perm cols ∧
    (∀ st : StickerPosition n, (∀ j ∈ cols, ∀ a : Fin 3, sliceDepth (st.1 a) ≠ j.1) →
      wordPerm ps st = st) ∧
    (∀ st : StickerPosition n, (∀ ℓ : Fin b, ∀ a : Fin 3, sliceDepth (st.1 a) ≠ (A ℓ).1) →
      wordPerm ps st = wordPerm ([oFcMv hn sp.1 false] ++
        (flatCols.map fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) ++
        [oFcMv hn sp.1 true]) st) ∧
    (∀ (ℓ : Fin b) (j : {j // j ∈ interiorDepths n}) (hj : j ∈ cols)
      (ch : Bool) (x : ObliqueIdx),
        wordPerm ps (liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
            (obliqueSticker ch x)) =
          liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
            (obliqueSticker ch
              ((if ch then (passStep q (code (bucketOf j) ℓ)).2
                else (passStep q (code (bucketOf j) ℓ)).1) x))) := by
  let info := passInfo q
  let sp := tmplSpec info.1
  let F := oFcMv hn sp.1 false
  let Finv := oFcMv hn sp.1 true
  let bucketPerm : Fin M → Perm (StickerPosition n) := fun s =>
    let bkt := cols.filter fun j => bucketOf j == s
    wordPerm ([F] ++ (bkt.map fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 info.2) ++ [Finv])
  let conjBucket : Fin M → Perm (StickerPosition n) := fun s =>
    let rw := wordPerm (blockRowMoves A (code s))
    rw * bucketPerm s * rw⁻¹
  have htele : ∀ (L : List (Fin M)) (prev : List (Move n)),
      wordPerm (bPAux hn A cols q code bucketOf L prev) =
        (wordPerm prev)⁻¹ * (L.map conjBucket).prod := by
    intro L; induction L with
    | nil => intro prev; simp [bPAux, wordPerm_invWord]
    | cons s L ih =>
      intro prev
      simp only [bPAux, wordPerm_append, wordPerm_invWord, ih, map_cons, prod_cons]
      dsimp only [conjBucket, bucketPerm, F, Finv, sp, info]
      simp only [wordPerm_append, mul_assoc]
  have hps_perm : wordPerm (buildPassStream hn A cols q code bucketOf) =
      ((finRange M).map conjBucket).prod := by
    rw [buildPassStream, htele]; simp [wordPerm]
  rcases bPQLP hn A cols q code bucketOf with ⟨hqt1, hlen1, hflat_perm⟩
  rcases bPFxO hn A cols q code bucketOf with ⟨hfo1, hfo2⟩
  refine ⟨hqt1, hlen1, hflat_perm, hfo1, hfo2, fun ℓ j hj ch x => ?_⟩
  rw [hps_perm]
  exact bPOnP hn A hAinj cols hcols_nd hdisj q code bucketOf ℓ j hj ch x

private lemma buildFullStream_spec {n b M R : ℕ} (hn : 1 ≤ n)
    (A : Fin b → {i : ℕ // i ∈ interiorDepths n}) (hAinj : Function.Injective A)
    (cols : List {j : ℕ // j ∈ interiorDepths n}) (hcols_nd : cols.Nodup)
    (hdisj : ∀ (ℓ : Fin b), ∀ j ∈ cols, (A ℓ).1 ≠ j.1)
    (table : Fin (12 * R) → Fin M → Fin b → RowCode)
    (sel : {j : ℕ // j ∈ interiorDepths n} → Fin (12 * R) → Fin M) :
    ∃ ms : List (Move n), (∀ m ∈ ms, m.IsQuarterTurn) ∧
      ms.length ≤ (12 * R) * (cols.length + (24 * b + 2) * M + 12 * b) ∧
      (∀ st : StickerPosition n, ¬ ((∃ ℓ : Fin b, ∃ a : Fin 3, sliceDepth (st.1 a) = (A ℓ).1) ∧
           (∃ j ∈ cols, ∃ a : Fin 3, sliceDepth (st.1 a) = j.1)) →
        wordPerm ms st = st) ∧
      (∀ (ℓ : Fin b) (j : {j // j ∈ interiorDepths n}) (hj : j ∈ cols)
        (ch : Bool) (x : ObliqueIdx),
        let g := streamG0 R (fun s => table s (sel j s) ℓ)
        wordPerm ms (liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
            (obliqueSticker ch x)) =
          liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
            (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) := by
  have hidx : ∀ (β : Fin R) (q : Fin 12), 12 * β.val + q.val < 12 * R := fun β q => by
    have := β.isLt; have := q.isLt; omega
  let passAt : Fin R → Fin 12 → List (Move n) := fun β q =>
    let idx : Fin (12 * R) := ⟨12 * β.val + q.val, hidx β q⟩
    buildPassStream hn A cols q (table idx) (fun j => sel j idx)
  let cycAt : Fin R → List (Move n) := fun β => (finRange 12).flatMap (passAt β)
  let ms : List (Move n) := (finRange R).flatMap cycAt
  let Bnd := cols.length + (24 * b + 2) * M + 12 * b
  have hpass := fun (β : Fin R) (q : Fin 12) =>
    buildPassStream_spec hn A hAinj cols hcols_nd hdisj q
      (table ⟨12 * β.val + q.val, hidx β q⟩) (fun j => sel j ⟨12 * β.val + q.val, hidx β q⟩)
  have hcyc_out : ∀ (β : Fin R) (st : StickerPosition n),
      ¬ ((∃ ℓ : Fin b, ∃ a : Fin 3, sliceDepth (st.1 a) = (A ℓ).1) ∧
         (∃ j ∈ cols, ∃ a : Fin 3, sliceDepth (st.1 a) = j.1)) →
      wordPerm (cycAt β) st = st := by
    intro β st hst
    by_cases hA : ∃ ℓ : Fin b, ∃ a : Fin 3, sliceDepth (st.1 a) = (A ℓ).1
    · have hnoC : ∀ j ∈ cols, ∀ a : Fin 3, sliceDepth (st.1 a) ≠ j.1 :=
        fun j hj a ha => hst ⟨hA, j, hj, a, ha⟩
      suffices ∀ L : List (Fin 12), wordPerm (L.flatMap (passAt β)) st = st from
        this (finRange 12)
      intro L; induction L with
      | nil => rfl
      | cons q L ih =>
        rw [flatMap_cons, wordPerm_append, mul_apply, ih, (hpass β q).2.2.2.1 st hnoC]
    · have hnoA : ∀ ℓ : Fin b, ∀ a : Fin 3, sliceDepth (st.1 a) ≠ (A ℓ).1 :=
        fun ℓ a ha => hA ⟨ℓ, a, ha⟩
      have hpair : ∀ (ν : Fin 6) (t : StickerPosition n),
          (∀ ℓ : Fin b, ∀ a : Fin 3, sliceDepth (t.1 a) ≠ (A ℓ).1) →
          wordPerm (passAt β ⟨2 * ν.val, by have := ν.isLt; omega⟩)
            (wordPerm (passAt β ⟨2 * ν.val + 1, by have := ν.isLt; omega⟩) t) = t := by
        intro ν t ht
        let q0 : Fin 12 := ⟨2 * ν.val, by have := ν.isLt; omega⟩
        let q1 : Fin 12 := ⟨2 * ν.val + 1, by have := ν.isLt; omega⟩
        have ht1 : ∀ ℓ : Fin b, ∀ a : Fin 3,
            sliceDepth ((wordPerm (passAt β q1) t).1 a) ≠ (A ℓ).1 := fun ℓ a ha => by
          have h1 : ∃ c, sliceDepth ((wordPerm (passAt β q1) t).1 c) = (A ℓ).1 := ⟨a, ha⟩
          rw [hasDepth_wordPerm] at h1; rcases h1 with ⟨c, hc⟩; exact ht ℓ c hc
        rw [(hpass β q0).2.2.2.2.1 _ ht1, (hpass β q1).2.2.2.2.1 _ ht]
        rw [(pInfP ν).1, (pInfP ν).2]
        let sp := tmplSpec ν
        let fc0 := (finRange M).flatMap fun s =>
          cols.filter fun j => sel j ⟨12 * β.val + q0.val, hidx β q0⟩ == s
        let fc1 := (finRange M).flatMap fun s =>
          cols.filter fun j => sel j ⟨12 * β.val + q1.val, hidx β q1⟩ == s
        have hperm01 : fc0.Perm fc1 := (hpass β q0).2.2.1.trans (hpass β q1).2.2.1.symm
        have hcc := colBucket_perm_cancel (sp.1 + 1) sp.2 fc0 fc1 hperm01
        have hf : movePerm (oFcMv hn sp.1 false) * movePerm (oFcMv hn sp.1 true) = 1 :=
          by change qtPerm sp.1 ⟨0, hn⟩ ^ 1 * qtPerm sp.1 ⟨0, hn⟩ ^ 3 = 1
             rw [← pow_add]; exact qtPw4 _ _
        have hf' : movePerm (oFcMv hn sp.1 true) * movePerm (oFcMv hn sp.1 false) = 1 :=
          by change qtPerm sp.1 ⟨0, hn⟩ ^ 3 * qtPerm sp.1 ⟨0, hn⟩ ^ 1 = 1
             rw [← pow_add]; exact qtPw4 _ _
        rw [← mul_apply]
        simp only [wordPerm_append, wpCns, wpNil, mul_one]
        set W0 := wordPerm (fc0.map fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 false)
        set W1 := wordPerm (fc1.map fun j => cSlMv j.1 j.2 (sp.1 + 1) sp.2 true)
        have hprod1 : movePerm (oFcMv hn sp.1 false) * W0 * movePerm (oFcMv hn sp.1 true) *
            (movePerm (oFcMv hn sp.1 false) * W1 *
            movePerm (oFcMv hn sp.1 true)) = 1 := by
          calc movePerm (oFcMv hn sp.1 false) * W0 *
                movePerm (oFcMv hn sp.1 true) *
                (movePerm (oFcMv hn sp.1 false) * W1 *
                movePerm (oFcMv hn sp.1 true))
              = movePerm (oFcMv hn sp.1 false) * (W0 * ((movePerm (oFcMv hn sp.1 true) *
                  movePerm (oFcMv hn sp.1 false)) * W1)) *
                movePerm (oFcMv hn sp.1 true) := by simp only [mul_assoc]
            _ = 1 := by rw [hf', one_mul, hcc, mul_one, hf]
        rw [hprod1]; rfl
      have hp : ∀ (q0 q1 : Fin 12) (ν : Fin 6),
          q0 = ⟨2 * ν.val, by omega⟩ → q1 = ⟨2 * ν.val + 1, by omega⟩ →
          ∀ t, (∀ ℓ a, sliceDepth (t.1 a) ≠ (A ℓ).1) →
          wordPerm (passAt β q0) (wordPerm (passAt β q1) t) = t := by
        rintro _ _ ν rfl rfl t ht; exact hpair ν t ht
      have h12 : finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
      simp only [cycAt, h12, flatMap_cons, flatMap_nil, List.append_nil,
        wordPerm_append, mul_apply]
      rw [hp 10 11 5 rfl rfl _ hnoA, hp 8 9 4 rfl rfl _ hnoA, hp 6 7 3 rfl rfl _ hnoA,
        hp 4 5 2 rfl rfl _ hnoA, hp 2 3 1 rfl rfl _ hnoA, hp 0 1 0 rfl rfl _ hnoA]
  have hcyc_in : ∀ (β : Fin R) (ℓ : Fin b) (j : {j // j ∈ interiorDepths n}) (hj : j ∈ cols)
      (ch : Bool) (x : ObliqueIdx),
      let bg := blockG0 (fun q : Fin 12 =>
        table ⟨12 * β.val + q.val, hidx β q⟩ (sel j ⟨12 * β.val + q.val, hidx β q⟩) ℓ)
      wordPerm (cycAt β) (liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
          (obliqueSticker ch x)) =
        liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
          (obliqueSticker ch ((if ch then bg.1.2 else bg.1.1) x)) := by
    intro β ℓ j hj ch x
    suffices ∀ L : List (Fin 12), wordPerm (L.flatMap (passAt β))
          (liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj)) (obliqueSticker ch x)) =
        liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
          (obliqueSticker ch ((if ch then
            ((L.map fun q => passStep q (table ⟨12 * β.val + q.val, hidx β q⟩
              (sel j ⟨12 * β.val + q.val, hidx β q⟩) ℓ)).prod).2
          else ((L.map fun q => passStep q (table ⟨12 * β.val + q.val, hidx β q⟩
              (sel j ⟨12 * β.val + q.val, hidx β q⟩) ℓ)).prod).1) x)) from
      this (finRange 12)
    intro L; induction L generalizing x with
    | nil => cases ch <;> rfl
    | cons q L ih =>
      rw [flatMap_cons, wordPerm_append, mul_apply, ih, (hpass β q).2.2.2.2.2 ℓ j hj ch]
      cases ch <;> simp
  refine ⟨ms, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases mem_flatMap.mp hm with ⟨β, _, hm⟩
    rcases mem_flatMap.mp hm with ⟨q, _, hm⟩
    exact (hpass β q).1 m hm
  · have hcl : ∀ β : Fin R, (cycAt β).length ≤ 12 * Bnd := fun β => by
      suffices ∀ L : List (Fin 12), (L.flatMap (passAt β)).length ≤ L.length * Bnd by
        simpa [cycAt] using this (finRange 12)
      intro L; induction L with
      | nil => simp
      | cons q L ih =>
        simp only [flatMap_cons, length_append, List.length_cons]
        have hpb : (passAt β q).length ≤ Bnd := (hpass β q).2.1
        have hr : (L.length + 1) * Bnd = Bnd + L.length * Bnd := by ring
        omega
    suffices ∀ L : List (Fin R), (L.flatMap cycAt).length ≤ (12 * L.length) * Bnd by
      simpa [ms] using this (finRange R)
    intro L; induction L with
    | nil => simp
    | cons β L ih =>
      simp only [flatMap_cons, length_append, List.length_cons]
      have := hcl β
      have hr : (12 * (L.length + 1)) * Bnd = 12 * Bnd + (12 * L.length) * Bnd := by ring
      omega
  · intro st hst
    suffices ∀ L : List (Fin R), wordPerm (L.flatMap cycAt) st = st from this (finRange R)
    intro L; induction L with
    | nil => rfl
    | cons β L ih =>
      rw [flatMap_cons, wordPerm_append, mul_apply, ih, hcyc_out β st hst]
  · intro ℓ j hj ch x
    suffices ∀ L : List (Fin R), wordPerm (L.flatMap cycAt)
          (liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj)) (obliqueSticker ch x)) =
        liftSticker (pairEmbed (A ℓ).1 j.1 (A ℓ).2 j.2 (hdisj ℓ j hj))
          (obliqueSticker ch ((if ch then
            ((L.map fun β => blockG0 fun q : Fin 12 =>
              table ⟨12 * β.val + q.val, hidx β q⟩
                (sel j ⟨12 * β.val + q.val, hidx β q⟩) ℓ).prod).1.2
          else ((L.map fun β => blockG0 fun q : Fin 12 =>
              table ⟨12 * β.val + q.val, hidx β q⟩
                (sel j ⟨12 * β.val + q.val, hidx β q⟩) ℓ).prod).1.1) x)) from
      this (finRange R)
    intro L; induction L generalizing x with
    | nil => cases ch <;> rfl
    | cons β L ih =>
      have hmul_g : ∀ (g₁ g₂ : G0) (c : Bool) (y : ObliqueIdx),
          (if c then g₁.1.2 else g₁.1.1) ((if c then g₂.1.2 else g₂.1.1) y) =
            (if c then (g₁ * g₂).1.2 else (g₁ * g₂).1.1) y := by
        intro g₁ g₂ c y; cases c <;> rfl
      rw [flatMap_cons, wordPerm_append, mul_apply, ih, hcyc_in β ℓ j hj ch,
        map_cons, prod_cons, hmul_g]

private lemma eventually_log_pow_le_exp (k : ℕ) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ M_min : ℕ, ∀ m : ℕ, M_min ≤ m →
      B * (Real.log (m : ℝ)) ^ k ≤ exp (c * Real.log (m : ℝ)) := by
  cases k with
  | zero =>
    refine ⟨max 3 (⌈exp (Real.log B / c)⌉₊ + 1), fun m hm => ?_⟩
    have hex : exp (Real.log B / c) < (m : ℝ) := lt_of_le_of_lt (le_ceil _)
      (by exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hm))
    have hlg : Real.log B / c < Real.log (m : ℝ) := by
      rw [← log_exp (Real.log B / c)]; exact Real.log_lt_log (exp_pos _) hex
    have := (div_lt_iff₀ hc).mp hlg
    rw [pow_zero, mul_one, ← exp_log hB]
    exact exp_le_exp.mpr (by linarith)
  | succ k =>
    let a : ℝ := c / (2 * ((k + 1 : ℕ) : ℝ))
    have ha : 0 < a := by positivity
    let C : ℝ := B * (1 / a) ^ (k + 1)
    have hC : 0 < C := by positivity
    refine ⟨max 3 (⌈exp (2 * Real.log C / c)⌉₊ + 1), fun m hm => ?_⟩
    have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
    have hlogm : 0 < Real.log (m : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < m))
    have hex : exp (2 * Real.log C / c) < (m : ℝ) := lt_of_le_of_lt (le_ceil _)
      (by exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hm))
    have hlg : 2 * Real.log C / c < Real.log (m : ℝ) := by
      rw [← log_exp (2 * Real.log C / c)]; exact Real.log_lt_log (exp_pos _) hex
    have hC_le : C ≤ exp (c / 2 * Real.log (m : ℝ)) := by
      rw [← exp_log hC]; apply exp_le_exp.mpr
      have := (div_lt_iff₀ hc).mp hlg; linarith
    have hone : Real.log (m : ℝ) ≤ (1 / a) * exp (a * Real.log (m : ℝ)) := by
      have := le_trans (by linarith : a * Real.log (m : ℝ) ≤ a * Real.log (m : ℝ) + 1)
        (add_one_le_exp (a * Real.log (m : ℝ)))
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]; linarith
    have hpow : (Real.log (m : ℝ)) ^ (k + 1) ≤
        (1 / a) ^ (k + 1) * exp (c / 2 * Real.log (m : ℝ)) := by
      calc (Real.log (m : ℝ)) ^ (k + 1)
          ≤ ((1 / a) * exp (a * Real.log (m : ℝ))) ^ (k + 1) :=
              pow_le_pow_left₀ (le_of_lt hlogm) hone _
        _ = (1 / a) ^ (k + 1) * exp (c / 2 * Real.log (m : ℝ)) := by
              rw [mul_pow, ← exp_nat_mul]; congr 2
              simp only [a]; field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    calc B * (Real.log (m : ℝ)) ^ (k + 1)
        ≤ C * exp (c / 2 * Real.log (m : ℝ)) := by
            simp only [C, mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (le_of_lt hB)
      _ ≤ exp (c / 2 * Real.log (m : ℝ)) * exp (c / 2 * Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_le (le_of_lt (exp_pos _))
      _ = exp (c * Real.log (m : ℝ)) := by rw [← exp_add]; congr 1; ring

private lemma strip_rem_bound {ε cX : ℝ} {S Cpair b m len2 : ℕ}
    (hε0 : 0 < ε) (hlogX : 0 < Real.log cX) (hm_pos : (0 : ℝ) < m) (hlogm : 0 < Real.log (m : ℝ))
    (hb_ub : (b : ℝ) ≤ ((S : ℝ) / Real.log cX) * Real.log (m : ℝ))
    (hm2 : (((Cpair : ℝ) + 1) * (S : ℝ) / (ε * (Real.log cX) ^ 2) + 1) *
      (Real.log (m : ℝ)) ^ 2 ≤ exp ((1 : ℝ) * Real.log (m : ℝ)))
    (hlen2 : len2 ≤ b * m * Cpair) :
    (len2 : ℝ) ≤ ε * Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ) := by
  rw [one_mul, exp_log hm_pos] at hm2
  set Ccoef : ℝ := ((Cpair : ℝ) + 1) * (S : ℝ) / (ε * (Real.log cX) ^ 2) + 1
  have h1 : (b : ℝ) * (Cpair : ℝ) * Real.log (m : ℝ) ≤ ε * Real.log cX * (m : ℝ) := by
    have hcp1 : (Cpair : ℝ) ≤ (Cpair : ℝ) + 1 := by linarith
    have hbc : (b : ℝ) * (Cpair : ℝ) * Real.log (m : ℝ) ≤
        (((Cpair : ℝ) + 1) * (S : ℝ) / Real.log cX) * (Real.log (m : ℝ)) ^ 2 :=
      calc (b : ℝ) * (Cpair : ℝ) * Real.log (m : ℝ)
          ≤ (((S : ℝ) / Real.log cX) * Real.log (m : ℝ)) * ((Cpair : ℝ) + 1) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hb_ub hcp1 (cast_nonneg _) (by positivity)) (le_of_lt hlogm)
        _ = _ := by ring
    have heq : ((Cpair : ℝ) + 1) * (S : ℝ) / Real.log cX =
        (ε * Real.log cX) * (((Cpair : ℝ) + 1) * (S : ℝ) / (ε * (Real.log cX) ^ 2)) := by
      field_simp [ne_of_gt hε0, ne_of_gt hlogX]
    have hleC : ((Cpair : ℝ) + 1) * (S : ℝ) / (ε * (Real.log cX) ^ 2) ≤ Ccoef := by
      simp only [Ccoef]; linarith
    calc (b : ℝ) * (Cpair : ℝ) * Real.log (m : ℝ)
        ≤ ((ε * Real.log cX) * (((Cpair : ℝ) + 1) * (S : ℝ) / (ε * (Real.log cX) ^ 2))) *
            (Real.log (m : ℝ)) ^ 2 := by rwa [← heq]
      _ ≤ ((ε * Real.log cX) * Ccoef) * (Real.log (m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hleC (by positivity)) (by positivity)
      _ = (ε * Real.log cX) * (Ccoef * (Real.log (m : ℝ)) ^ 2) := by ring
      _ ≤ (ε * Real.log cX) * (m : ℝ) := mul_le_mul_of_nonneg_left hm2 (by positivity)
  rw [le_div_iff₀ hlogm]
  have h2 : (len2 : ℝ) ≤ (b : ℝ) * (m : ℝ) * (Cpair : ℝ) := by exact_mod_cast hlen2
  calc (len2 : ℝ) * Real.log (m : ℝ)
      ≤ ((b : ℝ) * (m : ℝ) * (Cpair : ℝ)) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt hlogm)
    _ = (m : ℝ) * ((b : ℝ) * (Cpair : ℝ) * Real.log (m : ℝ)) := by ring
    _ ≤ (m : ℝ) * (ε * Real.log cX * (m : ℝ)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
    _ = ε * Real.log cX * (m : ℝ) ^ 2 := by ring

private lemma strip_div_ident {S ε lx lm : ℝ} (hS : S ≠ 0) (he : 1 - 3 * ε ≠ 0)
    (hlx : lx ≠ 0) (hlm : lm ≠ 0) (m2 : ℝ) :
    S * (1 + ε) * m2 / (S * (1 - 3 * ε) * lm / lx) =
      ((1 + ε) / (1 - 3 * ε)) * lx * m2 / lm := by
  have _ := he; field_simp [hS, hlx, hlm]

private lemma wordPerm_flatMap_fix {n : ℕ} {α : Type} (Lr : List α)
    (f : α → List (Move n)) (st : StickerPosition n)
    (h : ∀ a ∈ Lr, wordPerm (f a) st = st) :
    wordPerm (Lr.flatMap f) st = st := by
  induction Lr with
  | nil => rfl
  | cons a Lr ih =>
    rw [flatMap_cons, wordPerm_append, mul_apply,
      ih (fun a' ha' => h a' (mem_cons_of_mem _ ha')), h a mem_cons_self]

private lemma wordPerm_flatMap_unique {n : ℕ} {α : Type} (Lr : List α) (hnd : Lr.Nodup)
    (a₀ : α) (ha₀ : a₀ ∈ Lr) (f : α → List (Move n)) (st st' : StickerPosition n)
    (h0 : wordPerm (f a₀) st = st')
    (hoth : ∀ a ∈ Lr, a ≠ a₀ → wordPerm (f a) st = st ∧ wordPerm (f a) st' = st') :
    wordPerm (Lr.flatMap f) st = st' := by
  induction Lr with
  | nil => cases ha₀
  | cons a Lr ih =>
    rw [nodup_cons] at hnd
    rw [flatMap_cons, wordPerm_append, mul_apply]
    rcases mem_cons.mp ha₀ with rfl | haL
    · rw [wordPerm_flatMap_fix Lr f st fun a' ha' =>
        (hoth a' (mem_cons_of_mem _ ha') (fun e => hnd.1 (e ▸ ha'))).1, h0]
    · have hne : a ≠ a₀ := fun e => hnd.1 (e ▸ haL)
      rw [ih hnd.2 haL fun a' ha' h' => hoth a' (mem_cons_of_mem _ ha') h',
        (hoth a mem_cons_self hne).2]

private lemma strip_overhead_le {kX S m b : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 8) (hkX : 0 < (kX : ℝ)) (hlogX : 0 < Real.log (kX : ℝ))
    (hSpos : 0 < (S : ℝ)) (hm_pos : 0 < (m : ℝ)) (hlogm1 : 1 ≤ Real.log (m : ℝ))
    (hb_ub : (b : ℝ) ≤ ((S : ℝ) / Real.log (kX : ℝ)) * Real.log (m : ℝ))
    (hm1 : ((26 * ((S : ℝ) / Real.log (kX : ℝ)) + 2) *
        (2 * (((S : ℝ) / Real.log (kX : ℝ)) * (kX : ℝ) + 1)) +
        12 * ((S : ℝ) / Real.log (kX : ℝ)) + 1) / ε * (Real.log (m : ℝ)) ^ 2 ≤
      exp (ε * Real.log (m : ℝ))) :
    (((24 * b + 2) * ((b * kX + 1) * ⌈exp ((1 - ε) * Real.log (m : ℝ))⌉₊) +
      12 * b : ℕ) : ℝ) ≤ ε * (m : ℝ) := by
  let qSX : ℝ := (S : ℝ) / Real.log (kX : ℝ)
  have hqSX : 0 < qSX := div_pos hSpos hlogX
  set M₀ := ⌈exp ((1 - ε) * Real.log (m : ℝ))⌉₊
  set L := b * kX + 1
  have hM₀_ub : (M₀ : ℝ) ≤ 2 * exp ((1 - ε) * Real.log (m : ℝ)) := by
    have h1 := le_of_lt (ceil_lt_add_one (le_of_lt (exp_pos ((1 - ε) * Real.log (m : ℝ)))))
    have h2 : (1 : ℝ) ≤ exp ((1 - ε) * Real.log (m : ℝ)) := Real.one_le_exp (by nlinarith)
    linarith
  have hL_ub : (L : ℝ) ≤ (qSX * (kX : ℝ) + 1) * Real.log (m : ℝ) := by
    have : (L : ℝ) = (b : ℝ) * (kX : ℝ) + 1 := by simp [L]
    rw [this]; nlinarith [mul_le_mul_of_nonneg_right hb_ub (le_of_lt hkX)]
  have h24_ub : 24 * (b : ℝ) + 2 ≤ (26 * qSX + 2) * Real.log (m : ℝ) := by nlinarith
  have h12_ub : 12 * (b : ℝ) ≤ 12 * qSX * (Real.log (m : ℝ)) ^ 2 *
      exp ((1 - ε) * Real.log (m : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.log (m : ℝ) * exp ((1 - ε) * Real.log (m : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hlogm1 (Real.one_le_exp (by nlinarith))
    calc 12 * (b : ℝ) ≤ (12 * qSX * Real.log (m : ℝ)) * 1 := by linarith
      _ ≤ (12 * qSX * Real.log (m : ℝ)) *
            (Real.log (m : ℝ) * exp ((1 - ε) * Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hLM : (L : ℝ) * (M₀ : ℝ) ≤ 2 * (qSX * (kX : ℝ) + 1) *
      Real.log (m : ℝ) * exp ((1 - ε) * Real.log (m : ℝ)) := by
    have := mul_le_mul hL_ub hM₀_ub (cast_nonneg _) (by positivity)
    linarith [show (qSX * (kX : ℝ) + 1) * Real.log (m : ℝ) *
      (2 * exp ((1 - ε) * Real.log (m : ℝ))) = 2 * (qSX * (kX : ℝ) + 1) *
      Real.log (m : ℝ) * exp ((1 - ε) * Real.log (m : ℝ)) by ring]
  have hprod_ub : (24 * (b : ℝ) + 2) * ((L : ℝ) * (M₀ : ℝ)) ≤
      (26 * qSX + 2) * (2 * (qSX * (kX : ℝ) + 1)) *
        (Real.log (m : ℝ)) ^ 2 * exp ((1 - ε) * Real.log (m : ℝ)) := by
    have := mul_le_mul h24_ub hLM (by positivity) (by positivity)
    linarith [show (26 * qSX + 2) * Real.log (m : ℝ) *
      (2 * (qSX * (kX : ℝ) + 1) * Real.log (m : ℝ) * exp ((1 - ε) * Real.log (m : ℝ))) =
      (26 * qSX + 2) * (2 * (qSX * (kX : ℝ) + 1)) * (Real.log (m : ℝ)) ^ 2 *
      exp ((1 - ε) * Real.log (m : ℝ)) by ring]
  let Bcoef : ℝ := (26 * qSX + 2) * (2 * (qSX * (kX : ℝ) + 1)) + 12 * qSX + 1
  have htot_ub : (((24 * b + 2) * (L * M₀) + 12 * b : ℕ) : ℝ) ≤
      Bcoef * (Real.log (m : ℝ)) ^ 2 * exp ((1 - ε) * Real.log (m : ℝ)) := by
    push_cast
    have : 0 < (Real.log (m : ℝ)) ^ 2 * exp ((1 - ε) * Real.log (m : ℝ)) := by positivity
    simp only [Bcoef]; linarith
  have hm1_ineq : Bcoef * (Real.log (m : ℝ)) ^ 2 ≤ ε * exp (ε * Real.log (m : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hm1 (le_of_lt hε0)
    rwa [show ε * (Bcoef / ε * (Real.log (m : ℝ)) ^ 2) =
      Bcoef * (Real.log (m : ℝ)) ^ 2 by field_simp [ne_of_gt hε0]] at this
  calc (((24 * b + 2) * (L * M₀) + 12 * b : ℕ) : ℝ)
      ≤ (ε * exp (ε * Real.log (m : ℝ))) * exp ((1 - ε) * Real.log (m : ℝ)) :=
          le_trans htot_ub (mul_le_mul_of_nonneg_right hm1_ineq (le_of_lt (exp_pos _)))
    _ = ε * exp (Real.log (m : ℝ)) := by rw [mul_assoc, ← exp_add]; congr 2; ring
    _ = ε * (m : ℝ) := by rw [exp_log hm_pos]

private lemma disjoint_strips_qt_solver {X : Type*} [Fintype X]
    (hX2 : 2 ≤ card X)
    (act : G0 → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : G0, act g x = y) (x₀ : X)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ mStar : ℕ, 4 ≤ mStar ∧ ∀ (n : ℕ), 6 ≤ n →
      ∀ (U₁ U₂ : Finset ℕ) (hU₁ : U₁ ⊆ interiorDepths n) (hU₂ : U₂ ⊆ interiorDepths n)
        (hdisj : Disjoint U₁ U₂) (_ : U₁.card = U₂.card) (_ : mStar ≤ U₂.card)
        (target : (i : ℕ) → i ∈ U₁ → (j : ℕ) → j ∈ U₂ → X),
      ∃ ms : List (Move n), (∀ mv ∈ ms, mv.IsQuarterTurn) ∧ (ms.length : ℝ) ≤
          (1 + δ) * Real.log (card X : ℝ) * (U₂.card : ℝ) ^ 2 / Real.log (U₂.card : ℝ) ∧
        (∀ st : StickerPosition n, ¬ ((∃ i ∈ U₁, ∃ a : Fin 3, sliceDepth (st.1 a) = i) ∧
             (∃ j ∈ U₂, ∃ a : Fin 3, sliceDepth (st.1 a) = j)) →
          wordPerm ms st = st) ∧
        (∀ (i : ℕ) (hi : i ∈ U₁) (j : ℕ) (hj : j ∈ U₂),
          ∃ g : G0, act g x₀ = target i hi j hj ∧ ∀ (ch : Bool) (x : ObliqueIdx),
            wordPerm ms (liftSticker (pairEmbed i j (hU₁ hi) (hU₂ hj)
                (fun e => disjoint_left.mp hdisj hi (e ▸ hj)))
                (obliqueSticker ch x)) =
              liftSticker (pairEmbed i j (hU₁ hi) (hU₂ hj)
                (fun e => disjoint_left.mp hdisj hi (e ▸ hj)))
                (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) := by
  classical
  let cX : ℝ := card X
  have hcX_pos : 0 < cX := cast_pos.mpr (by omega)
  have hlogX : 0 < Real.log cX := log_pos (one_lt_cast.mpr (by omega))
  let δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  let ε : ℝ := min (1 / 10) (δ' / 16)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_alg : (1 + ε) / (1 - 3 * ε) + ε ≤ 1 + δ' := by
    have hεle : ε ≤ δ' / 16 := min_le_right _ _
    have hε10 : ε ≤ 1 / 10 := min_le_left _ _
    have hden : 0 < 1 - 3 * ε := by linarith
    have : (1 + ε) / (1 - 3 * ε) ≤ 1 + 6 * ε := by
      rw [div_le_iff₀ hden]; nlinarith [sq_nonneg ε]
    linarith
  rcases exists_covering_table hX2 act hone hmul htrans x₀ ε hε0 hε1 with ⟨R, m₀, hR1, hm₀, hcov⟩
  rcases exists_single_pair_qt_solver with ⟨Cpair, hCpair⟩
  let S := 12 * R
  have hSpos : (0 : ℝ) < S := by dsimp [S]; positivity
  let Bcoef : ℝ := (26 * ((S : ℝ) / Real.log cX) + 2) *
    (2 * (((S : ℝ) / Real.log cX) * cX + 1)) + 12 * ((S : ℝ) / Real.log cX) + 1
  rcases eventually_log_pow_le_exp 2 ε (Bcoef / ε) hε0 (by positivity) with ⟨m₁, hm₁⟩
  let Ccoef : ℝ := ((Cpair : ℝ) + 1) * (S : ℝ) / (ε * (Real.log cX) ^ 2) + 1
  rcases eventually_log_pow_le_exp 2 (1 : ℝ) Ccoef zero_lt_one (by positivity) with ⟨m₂, hm₂⟩
  let m₃ : ℕ := max 4 (⌈exp (max 1 (Real.log cX / ((S : ℝ) * ε)))⌉₊ + 1)
  let mStar : ℕ := max (max m₀ m₁) (max m₂ m₃)
  refine ⟨mStar, le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun n hn U₁ U₂ hU₁ hU₂ hdisj hm_eq hm_ge target => ?_⟩
  set m := U₂.card
  have hge0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge
  have hge1 : m₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge
  have hge2 : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
  have hge3 : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hge3
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_gt : max 1 (Real.log cX / ((S : ℝ) * ε)) < Real.log (m : ℝ) := by
    have : exp (max 1 (Real.log cX / ((S : ℝ) * ε))) < (m : ℝ) := lt_of_le_of_lt (le_ceil _)
        (by exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hge3))
    rw [← log_exp (max 1 _)]; exact Real.log_lt_log (exp_pos _) this
  have hlogm1 : 1 ≤ Real.log (m : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlogm_gt)
  have hlogm : 0 < Real.log (m : ℝ) := by linarith
  have hne12 : ∀ {i j : ℕ}, i ∈ U₁ → j ∈ U₂ → i ≠ j :=
    fun hi hj e => disjoint_left.mp hdisj hi (e ▸ hj)
  have hcovm := hcov m hge0
  dsimp only at hcovm
  set b := ⌊((12 * R : ℕ) : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ) / Real.log cX⌋₊
  set M₀ := ⌈exp ((1 - ε) * Real.log (m : ℝ))⌉₊
  set L := b * card X + 1
  set M := L * M₀
  rcases hcovm with ⟨hb1, table, htable⟩
  have hb_pos_nat : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_one hb1
  have hS_eq : ((12 * R : ℕ) : ℝ) = (S : ℝ) := rfl
  have hb_ub : (b : ℝ) ≤ ((S : ℝ) / Real.log cX) * Real.log (m : ℝ) := by
    have h1 : (b : ℝ) ≤ (S : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ) / Real.log cX := by
      rw [← hS_eq]
      exact Nat.floor_le (div_nonneg (mul_nonneg (mul_nonneg (cast_nonneg _) (by linarith))
        (le_of_lt hlogm)) (le_of_lt hlogX))
    refine le_trans h1 ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by have : 0 ≤ (S : ℝ) * Real.log (m : ℝ) := mul_nonneg (cast_nonneg S) (le_of_lt hlogm)
          nlinarith) (le_of_lt hlogX)
  have hb_lb : (S : ℝ) * (1 - 3 * ε) * Real.log (m : ℝ) / Real.log cX ≤ (b : ℝ) := by
    have h1 : (S : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ) / Real.log cX - 1 ≤ (b : ℝ) := by
      rw [← hS_eq]; exact le_of_lt (Nat.sub_one_lt_floor _)
    have h2 : 1 ≤ (S : ℝ) * ε * Real.log (m : ℝ) / Real.log cX := by
      have := (div_lt_iff₀ (mul_pos hSpos hε0)).mp
        (lt_of_le_of_lt (le_max_right _ _) hlogm_gt)
      rw [one_le_div hlogX]; linarith
    have : (S : ℝ) * (1 - 2 * ε) * Real.log (m : ℝ) / Real.log cX -
        (S : ℝ) * (1 - 3 * ε) * Real.log (m : ℝ) / Real.log cX =
        (S : ℝ) * ε * Real.log (m : ℝ) / Real.log cX := by ring
    linarith
  let rlist : List {i : ℕ // i ∈ U₁} := U₁.attach.toList
  have hr_len : rlist.length = m := by simp [rlist, hm_eq]
  have hr_nd : rlist.Nodup := Finset.nodup_toList _
  let cols : List {j : ℕ // j ∈ interiorDepths n} := U₂.attach.toList.map fun j => ⟨j.1, hU₂ j.2⟩
  have hc_len : cols.length = m := by simp [cols, m]
  have hc_nd : cols.Nodup :=
    (Finset.nodup_toList _).map fun j₁ j₂ h => Subtype.ext (Subtype.mk.inj h)
  have hc_mem : ∀ j : {j // j ∈ interiorDepths n}, j ∈ cols ↔ j.1 ∈ U₂ := by
    intro ⟨j, hj⟩; simp only [cols, mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨j', hj'⟩, h⟩ => (Subtype.mk.inj h) ▸ hj', fun h => ⟨⟨j, h⟩, rfl⟩⟩
  let qBlk := m / b
  have hqBlk_mul : qBlk * b ≤ m := Nat.div_mul_le_self m b
  have rowIdxLt : ∀ (k : Fin qBlk) (ℓ : Fin b), k.val * b + ℓ.val < rlist.length := fun k ℓ => by
    rw [hr_len]
    have : (k.val + 1) * b ≤ qBlk * b := mul_le_mul_right b k.isLt
    rw [add_mul, one_mul] at this; have := ℓ.isLt; omega
  let rowFn : Fin qBlk → Fin b → {i : ℕ // i ∈ U₁} := fun k ℓ =>
    rlist[k.val * b + ℓ.val]'(rowIdxLt k ℓ)
  have hOneBlk : ∀ k : Fin qBlk, ∃ ms_k : List (Move n), (∀ mv ∈ ms_k, mv.IsQuarterTurn) ∧
        ms_k.length ≤ S * (m + (24 * b + 2) * M + 12 * b) ∧
        (∀ st : StickerPosition n,
          ¬ ((∃ ℓ : Fin b, ∃ a : Fin 3, sliceDepth (st.1 a) = (rowFn k ℓ).1) ∧
             (∃ j ∈ U₂, ∃ a : Fin 3, sliceDepth (st.1 a) = j)) →
          wordPerm ms_k st = st) ∧
        (∀ (ℓ : Fin b) (j : ℕ) (hj : j ∈ U₂),
          ∃ g : G0, act g x₀ = target (rowFn k ℓ).1 (rowFn k ℓ).2 j hj ∧
            ∀ (ch : Bool) (x : ObliqueIdx),
              wordPerm ms_k (liftSticker (pairEmbed (rowFn k ℓ).1 j (hU₁ (rowFn k ℓ).2) (hU₂ hj)
                  (hne12 (rowFn k ℓ).2 hj)) (obliqueSticker ch x)) =
                liftSticker (pairEmbed (rowFn k ℓ).1 j (hU₁ (rowFn k ℓ).2) (hU₂ hj)
                  (hne12 (rowFn k ℓ).2 hj))
                  (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) := by
    intro k
    let rowAt : Fin b → {i : ℕ // i ∈ U₁} := rowFn k
    let A : Fin b → {i : ℕ // i ∈ interiorDepths n} := fun ℓ => ⟨(rowAt ℓ).1, hU₁ (rowAt ℓ).2⟩
    have hAinj : Function.Injective A := fun ℓ₁ ℓ₂ h => by
      have he : rowAt ℓ₁ = rowAt ℓ₂ := Subtype.ext (Subtype.mk.inj h)
      have hidx := (List.Nodup.getElem_inj_iff hr_nd).mp he
      exact Fin.ext (by omega)
    have hAdisj : ∀ (ℓ : Fin b), ∀ j ∈ cols, (A ℓ).1 ≠ j.1 := fun ℓ j hj =>
      hne12 (rowAt ℓ).2 ((hc_mem j).mp hj)
    have hsel_ex : ∀ j : {j // j ∈ interiorDepths n},
        ∃ selj : Fin (12 * R) → Fin M, ∀ (hj : j.1 ∈ U₂) (ℓ : Fin b),
          act (streamG0 R (fun s => table s (selj s) ℓ)) x₀ =
            target (rowAt ℓ).1 (rowAt ℓ).2 j.1 hj := by
      intro j
      by_cases hj : j.1 ∈ U₂
      · rcases htable (fun ℓ => target (rowAt ℓ).1 (rowAt ℓ).2 j.1 hj) with ⟨sj, hsj⟩
        exact ⟨sj, fun hj' ℓ => by cases Subsingleton.elim hj' hj; exact hsj ℓ⟩
      · rcases htable (fun _ => x₀) with ⟨sj, _⟩
        exact ⟨sj, fun h => False.elim (hj h)⟩
    choose sel hsel using hsel_ex
    rcases buildFullStream_spec (by omega) A hAinj cols hc_nd hAdisj table sel with
      ⟨msk, hqtk, hlenk, houtk, hink⟩
    rw [hc_len] at hlenk
    refine ⟨msk, hqtk, hlenk, fun st hst => houtk st fun ⟨h1, j, hj, h2⟩ =>
      hst ⟨h1, j.1, (hc_mem j).mp hj, h2⟩, fun ℓ j hj => ?_⟩
    let js : {j' : ℕ // j' ∈ interiorDepths n} := ⟨j, hU₂ hj⟩
    have hjs : js ∈ cols := (hc_mem js).mpr hj
    exact ⟨streamG0 R (fun s => table s (sel js s) ℓ), hsel js hj ℓ, hink ℓ js hjs⟩
  choose blkMs hblkQt hblkLen hblkOut hblkIn using hOneBlk
  let allBlkMs : List (Move n) := (finRange qBlk).flatMap blkMs
  let remRows : List {i : ℕ // i ∈ U₁} := rlist.drop (qBlk * b)
  have hrem_len : remRows.length = m - qBlk * b := by simp [remRows, hr_len]
  have hrem_lt : remRows.length < b := by
    rw [hrem_len]
    have hdm : qBlk * b + m % b = m := by rw [mul_comm]; exact Nat.div_add_mod m b
    have hmlt : m % b < b := Nat.mod_lt m hb_pos_nat
    omega
  let remPairs : List ({i : ℕ // i ∈ U₁} × {j : ℕ // j ∈ U₂}) :=
    remRows.flatMap fun i => U₂.attach.toList.map fun j => (i, j)
  have hremP_len : remPairs.length = remRows.length * m := by
    have : ∀ Lr : List {i : ℕ // i ∈ U₁},
        (Lr.flatMap fun i => U₂.attach.toList.map fun j => (i, j)).length = Lr.length * m := by
      intro Lr; induction Lr with
      | nil => simp
      | cons i Lr ih => simp [ih, m]; ring
    exact this remRows
  have hremOne : ∀ p : {i : ℕ // i ∈ U₁} × {j : ℕ // j ∈ U₂}, ∃ (g : G0) (sp : List (Move n)),
        act g x₀ = target p.1.1 p.1.2 p.2.1 p.2.2 ∧
        (∀ mv ∈ sp, mv.IsQuarterTurn) ∧ sp.length ≤ Cpair ∧
        (∀ ch x, wordPerm sp (liftSticker (pairEmbed p.1.1 p.2.1 (hU₁ p.1.2) (hU₂ p.2.2)
            (hne12 p.1.2 p.2.2)) (obliqueSticker ch x)) =
          liftSticker (pairEmbed p.1.1 p.2.1 (hU₁ p.1.2) (hU₂ p.2.2)
            (hne12 p.1.2 p.2.2))
            (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) ∧
        (∀ st : StickerPosition n,
          ¬ ((∃ a, sliceDepth (st.1 a) = p.1.1) ∧ (∃ a, sliceDepth (st.1 a) = p.2.1)) →
          wordPerm sp st = st) := by
    intro p
    rcases htrans x₀ (target p.1.1 p.1.2 p.2.1 p.2.2) with ⟨g, hg⟩
    rcases hCpair n p.1.1 p.2.1 (hU₁ p.1.2) (hU₂ p.2.2) (hne12 p.1.2 p.2.2) g with
      ⟨sp, hqt, hlen, hin, hout⟩
    exact ⟨g, sp, hg, hqt, hlen, hin, hout⟩
  choose remG remMs hremAct hremQt hremLen hremIn hremOut using hremOne
  let allRemMs : List (Move n) := remPairs.flatMap remMs
  let totMs : List (Move n) := allBlkMs ++ allRemMs
  have hflat_fix := @wordPerm_flatMap_fix n
  have hflat_unique := @wordPerm_flatMap_unique n
  have hremP_nd : remPairs.Nodup := by
    have hnd1 : remRows.Nodup := hr_nd.drop
    have hnd2 : U₂.attach.toList.Nodup := Finset.nodup_toList _
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => hnd2.map fun j₁ j₂ h => (Prod.mk.inj h).2, ?_⟩
    refine hnd1.pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
    intro p hp₁ hp₂
    rcases mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases mem_map.mp hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
  refine ⟨totMs, ?_, ?_, ?_, ?_⟩
  · intro mv hmv
    rcases mem_append.mp hmv with hmv | hmv
    · rcases mem_flatMap.mp hmv with ⟨k, _, hk⟩; exact hblkQt k mv hk
    · rcases mem_flatMap.mp hmv with ⟨p, _, hp⟩; exact hremQt p mv hp
  · -- Length bound <= (1 + δ) * log cX * m^2 / log m!
    have hlen1 : allBlkMs.length ≤ qBlk * (S * (m + (24 * b + 2) * M + 12 * b)) := by
      let B1 := S * (m + (24 * b + 2) * M + 12 * b)
      suffices ∀ Lr : List (Fin qBlk), (Lr.flatMap blkMs).length ≤ Lr.length * B1 by
        simpa [allBlkMs] using this (finRange qBlk)
      intro Lr; induction Lr with
      | nil => simp
      | cons k Lr ih =>
        simp only [flatMap_cons, length_append, List.length_cons]
        have := hblkLen k
        have hr : (Lr.length + 1) * B1 = B1 + Lr.length * B1 := by ring
        omega
    have hlen2 : allRemMs.length ≤ b * m * Cpair := by
      have h1 : ∀ Lr : List ({i : ℕ // i ∈ U₁} × {j : ℕ // j ∈ U₂}),
          (Lr.flatMap remMs).length ≤ Lr.length * Cpair := by
        intro Lr; induction Lr with
        | nil => simp
        | cons p Lr ih =>
          simp only [flatMap_cons, length_append, List.length_cons]
          have := hremLen p
          have hr : (Lr.length + 1) * Cpair = Cpair + Lr.length * Cpair := by ring
          omega
      refine le_trans (h1 remPairs) (mul_le_mul_right Cpair ?_)
      rw [hremP_len]; exact mul_le_mul_right m (le_of_lt hrem_lt)
    have hover : (((24 * b + 2) * M + 12 * b : ℕ) : ℝ) ≤ ε * (m : ℝ) :=
      strip_overhead_le hε0 hε1 hcX_pos hlogX hSpos hm_pos hlogm1 hb_ub (hm₁ m hge1)
    have hblk_r : (allBlkMs.length : ℝ) ≤
        ((1 + ε) / (1 - 3 * ε)) * Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ) := by
      have hq_ub : (qBlk : ℝ) ≤ (m : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ (cast_pos.mpr hb_pos_nat)]; exact_mod_cast hqBlk_mul
      have h1 : (allBlkMs.length : ℝ) ≤ (qBlk : ℝ) * ((S : ℝ) * ((1 + ε) * (m : ℝ))) := by
        have hlen1' : allBlkMs.length ≤ qBlk * (S * (m + ((24 * b + 2) * M + 12 * b))) := by
          rwa [← Nat.add_assoc]
        calc (allBlkMs.length : ℝ)
            ≤ (qBlk : ℝ) * ((S : ℝ) * ((m : ℝ) + (((24 * b + 2) * M + 12 * b : ℕ) : ℝ))) :=
                by exact_mod_cast hlen1'
          _ ≤ (qBlk : ℝ) * ((S : ℝ) * ((1 + ε) * (m : ℝ))) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (by linarith) (cast_nonneg S))
                  (cast_nonneg qBlk)
      have hden_pos : 0 < (S : ℝ) * (1 - 3 * ε) * Real.log (m : ℝ) / Real.log cX :=
        div_pos (mul_pos (mul_pos hSpos (by linarith)) hlogm) hlogX
      calc (allBlkMs.length : ℝ)
          ≤ ((m : ℝ) / (b : ℝ)) * ((S : ℝ) * ((1 + ε) * (m : ℝ))) :=
              le_trans h1 (mul_le_mul_of_nonneg_right hq_ub (by positivity))
        _ = (S : ℝ) * (1 + ε) * (m : ℝ) ^ 2 / (b : ℝ) := by ring
        _ ≤ (S : ℝ) * (1 + ε) * (m : ℝ) ^ 2 /
              ((S : ℝ) * (1 - 3 * ε) * Real.log (m : ℝ) / Real.log cX) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hb_lb
        _ = ((1 + ε) / (1 - 3 * ε)) * Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ) :=
              strip_div_ident (ne_of_gt hSpos) (by linarith) (ne_of_gt hlogX) (ne_of_gt hlogm) _
    have hrem_r : (allRemMs.length : ℝ) ≤ ε * Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ) :=
      strip_rem_bound hε0 hlogX hm_pos hlogm hb_ub (hm₂ m hge2) hlen2
    have hδ'le : δ' ≤ δ := min_le_left _ _
    have hcoef_tot : (1 + ε) / (1 - 3 * ε) + ε ≤ 1 + δ := le_trans hε_alg (by linarith)
    set Q := Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ)
    calc (totMs.length : ℝ)
        = (allBlkMs.length : ℝ) + (allRemMs.length : ℝ) := by simp [totMs]
      _ ≤ ((1 + ε) / (1 - 3 * ε)) * Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ) +
            ε * Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ) := add_le_add hblk_r hrem_r
      _ = ((1 + ε) / (1 - 3 * ε) + ε) * Q := by simp only [Q]; ring
      _ ≤ (1 + δ) * Q := mul_le_mul_of_nonneg_right hcoef_tot (by positivity)
      _ = (1 + δ) * Real.log cX * (m : ℝ) ^ 2 / Real.log (m : ℝ) := by simp only [Q]; ring
  · -- Outside stickers fixed
    intro st hst
    simp only [totMs, wordPerm_append, mul_apply]
    rw [hflat_fix remPairs remMs st fun p _ => hremOut p st fun ⟨h1, h2⟩ =>
          hst ⟨⟨p.1.1, p.1.2, h1⟩, ⟨p.2.1, p.2.2, h2⟩⟩,
        hflat_fix (finRange qBlk) blkMs st fun k _ => hblkOut k st fun ⟨⟨ℓ, h1⟩, h2⟩ =>
          hst ⟨⟨(rowFn k ℓ).1, (rowFn k ℓ).2, h1⟩, h2⟩]
  · -- Target pairs (i, j) ∈ U₁ x U₂ realized!
    intro i hi j hj
    have himem : (⟨i, hi⟩ : {i' // i' ∈ U₁}) ∈ rlist := by simp [rlist]
    rcases List.getElem_of_mem himem with ⟨idx, hidx, heqi⟩
    let φ := pairEmbed i j (hU₁ hi) (hU₂ hj) (hne12 hi hj)
    have hnot_other_row : ∀ i' : ℕ, i' ∈ U₁ → i' ≠ i → ∀ (ch : Bool) (y : ObliqueIdx),
        ¬ ∃ a : Fin 3, sliceDepth ((liftSticker φ (obliqueSticker ch y)).1 a) = i' := by
      intro i' hi' hne ch y hd
      have := pStDp (hU₁ hi) (hU₂ hj) (hne12 hi hj) ch y i' hd
      have hi'1 := (mem_interiorDepths.mp (hU₁ hi')).1
      have hne_j : i' ≠ j := hne12 hi' hj
      omega
    have hnot_other_col : ∀ j' : ℕ, j' ∈ U₂ → j' ≠ j → ∀ (ch : Bool) (y : ObliqueIdx),
        ¬ ∃ a : Fin 3, sliceDepth ((liftSticker φ (obliqueSticker ch y)).1 a) = j' := by
      intro j' hj' hne ch y hd
      have := pStDp (hU₁ hi) (hU₂ hj) (hne12 hi hj) ch y j' hd
      have hj'1 := (mem_interiorDepths.mp (hU₂ hj')).1
      have hne_i : i ≠ j' := hne12 hi hj'
      omega
    by_cases hfull : idx < qBlk * b
    · -- Falls in full block k = idx / b, slot ℓ = idx % b
      let k : Fin qBlk := ⟨idx / b, (div_lt_iff_lt_mul hb_pos_nat).mpr hfull⟩
      let ℓ : Fin b := ⟨idx % b, Nat.mod_lt _ hb_pos_nat⟩
      have hkℓ : k.val * b + ℓ.val = idx := by
        dsimp [k, ℓ]; rw [mul_comm]; exact Nat.div_add_mod idx b
      have hrow_eq : rowFn k ℓ = ⟨i, hi⟩ := by simp [rowFn, hkℓ, heqi]
      have hgk_all : ∃ g : G0, act g x₀ = target i hi j hj ∧ ∀ (ch : Bool) (x : ObliqueIdx),
            wordPerm (blkMs k) (liftSticker φ (obliqueSticker ch x)) =
              liftSticker φ (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x)) := by
        rcases hblkIn k ℓ j hj with ⟨g, hg, hgk⟩
        have h1 : ∀ (rv : {i' : ℕ // i' ∈ U₁}), rv = ⟨i, hi⟩ → act g x₀ = target rv.1 rv.2 j hj →
            (∀ (ch : Bool) (x : ObliqueIdx),
              wordPerm (blkMs k) (liftSticker (pairEmbed rv.1 j (hU₁ rv.2) (hU₂ hj)
                (hne12 rv.2 hj)) (obliqueSticker ch x)) =
              liftSticker (pairEmbed rv.1 j (hU₁ rv.2) (hU₂ hj) (hne12 rv.2 hj))
                (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) →
            act g x₀ = target i hi j hj ∧ ∀ (ch : Bool) (x : ObliqueIdx),
                wordPerm (blkMs k) (liftSticker φ (obliqueSticker ch x)) =
                  liftSticker φ (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x)) := by
          rintro _ rfl hga hgka; exact ⟨hga, hgka⟩
        exact ⟨g, h1 (rowFn k ℓ) hrow_eq hg hgk⟩
      rcases hgk_all with ⟨g, hg, hgk⟩
      refine ⟨g, hg, fun ch x => ?_⟩
      simp only [totMs, wordPerm_append, mul_apply]
      have hrem_fix : wordPerm allRemMs (liftSticker φ (obliqueSticker ch x)) =
          liftSticker φ (obliqueSticker ch x) :=
        hflat_fix remPairs remMs _ fun p hp => hremOut p _ fun ⟨h1, _⟩ => by
          rcases mem_flatMap.mp hp with ⟨ir, hir, hp'⟩
          rcases mem_map.mp hp' with ⟨_, _, rfl⟩
          rcases List.getElem_of_mem hir with ⟨t, ht, hteq⟩
          rw [List.getElem_drop] at hteq
          have hne_idx : qBlk * b + t ≠ idx := by omega
          have hne_i : ir.1 ≠ i := fun e => hne_idx ((List.Nodup.getElem_inj_iff hr_nd).mp
            (hteq.trans ((Subtype.ext e).trans heqi.symm)))
          exact hnot_other_row ir.1 ir.2 hne_i ch x h1
      rw [hrem_fix]
      refine hflat_unique (finRange qBlk) (nodup_finRange qBlk) k
        (mem_finRange k) blkMs _ _
        (hgk ch x) fun k' _ hk' => ?_
      have hne_all : ∀ ℓ' : Fin b, (rlist[k'.val * b + ℓ'.val]'(by
          rw [hr_len]
          have : (k'.val + 1) * b ≤ qBlk * b := mul_le_mul_right b k'.isLt
          rw [add_mul, one_mul] at this; have := ℓ'.isLt; omega)).1 ≠ i := fun ℓ' e => by
        have hidx_eq := (List.Nodup.getElem_inj_iff hr_nd).mp
          ((Subtype.ext e).trans heqi.symm)
        have hdiv : (k'.val * b + ℓ'.val) / b = k'.val := by
          rw [mul_comm, Nat.mul_add_div hb_pos_nat,
            Nat.div_eq_zero_iff.mpr (Or.inr ℓ'.isLt), add_zero]
        apply hk'; ext; dsimp [k]; rw [← hidx_eq, hdiv]
      exact ⟨hblkOut k' _ fun ⟨⟨ℓ', h1⟩, _⟩ =>
               hnot_other_row (rowFn k' ℓ').1 (rowFn k' ℓ').2 (hne_all ℓ') ch x h1,
             hblkOut k' _ fun ⟨⟨ℓ', h1⟩, _⟩ =>
               hnot_other_row (rowFn k' ℓ').1 (rowFn k' ℓ').2 (hne_all ℓ') ch _ h1⟩
    · -- Falls in remRows, so p₀ = (⟨i, hi⟩, ⟨j, hj⟩) ∈ remPairs!
      let p₀ : {i' : ℕ // i' ∈ U₁} × {j' : ℕ // j' ∈ U₂} := (⟨i, hi⟩, ⟨j, hj⟩)
      have hp₀ : p₀ ∈ remPairs := mem_flatMap.mpr ⟨⟨i, hi⟩, by
        have hsub : idx - qBlk * b < remRows.length := by rw [hrem_len, ← hr_len]; omega
        have hget : remRows[idx - qBlk * b]'hsub = ⟨i, hi⟩ := by
          simp [remRows, show qBlk * b + (idx - qBlk * b) = idx by omega, heqi]
        exact hget ▸ List.getElem_mem hsub,
        mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩⟩
      refine ⟨remG p₀, hremAct p₀, fun ch x => ?_⟩
      simp only [totMs, wordPerm_append, mul_apply]
      have hrem_act : wordPerm allRemMs (liftSticker φ (obliqueSticker ch x)) =
          liftSticker φ (obliqueSticker ch
            ((if ch then (remG p₀).1.2 else (remG p₀).1.1) x)) :=
        hflat_unique remPairs hremP_nd p₀ hp₀ remMs _ _ (hremIn p₀ ch x) fun p _ hp => by
          have hno : ∀ y, ¬ ((∃ a, sliceDepth ((liftSticker φ (obliqueSticker ch y)).1 a) = p.1.1) ∧
              (∃ a, sliceDepth ((liftSticker φ (obliqueSticker ch y)).1 a) = p.2.1)) := by
            intro y ⟨h1, h2⟩
            by_cases h1e : p.1.1 = i
            · have h2ne : p.2.1 ≠ j := fun e =>
                hp (Prod.ext (Subtype.ext h1e) (Subtype.ext e))
              exact hnot_other_col p.2.1 p.2.2 h2ne ch y h2
            · exact hnot_other_row p.1.1 p.1.2 h1e ch y h1
          exact ⟨hremOut p _ (hno x), hremOut p _ (hno _)⟩
      rw [hrem_act]
      refine hflat_fix (finRange qBlk) blkMs _ fun k _ =>
        hblkOut k _ fun ⟨⟨ℓ, h1⟩, _⟩ => ?_
      have hlt : k.val * b + ℓ.val < qBlk * b := by
        have : (k.val + 1) * b ≤ qBlk * b := mul_le_mul_right b k.isLt
        rw [add_mul, one_mul] at this; have := ℓ.isLt; omega
      have hne_i : (rlist[k.val * b + ℓ.val]'(by rw [hr_len]; omega)).1 ≠ i := fun e => by
        have := (List.Nodup.getElem_inj_iff hr_nd).mp ((Subtype.ext e).trans heqi.symm)
        omega
      exact hnot_other_row (rowFn k ℓ).1 (rowFn k ℓ).2 hne_i ch _ h1

/-! ## Section 7. Binary Divide-and-Conquer and Exact Asymptotic Upper Bounds -/

private lemma oblique_t1_bound {ε cX δ δ₂ u n Lmin : ℝ} {d : ℕ}
    (hε : 0 < ε) (hlogX : 0 < Real.log cX) (hlogn : 0 < Real.log n)
    (hδ : 0 < δ) (hδ₂ : 0 < δ₂)
    (hδ1 : δ ≤ 1 / 2) (hδ2 : δ ≤ 2 * ε / Real.log cX)
    (hδ₂1 : δ₂ ≤ 1 / 4) (hδ₂2 : δ₂ ≤ ε / (2 * Real.log cX))
    (hU_sq : u ^ 2 ≤ n ^ 2 / 4)
    (hLmin_lb : (1 - δ₂) * Real.log n ≤ Lmin) :
    (1 + δ) * Real.log cX * u ^ 2 / Lmin * ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) ≤
      (Real.log cX / 8 + ε / 2) * n ^ 2 / Real.log n := by
  have _ := hε
  have hhalf : (1 - (2 : ℝ) ^ (-(d : ℤ))) / 2 ≤ 1 / 2 := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(d : ℤ)) := by positivity
    linarith
  have hhalf_nn : 0 ≤ (1 - (2 : ℝ) ^ (-(d : ℤ))) / 2 := by
    have : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith
  have hden2 : 0 < (1 - δ₂) * Real.log n := mul_pos (by linarith) hlogn
  have h1 : (1 + δ) * Real.log cX * u ^ 2 / Lmin * ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) ≤
      ((1 + δ) / (1 - δ₂)) * (Real.log cX / 8) * n ^ 2 / Real.log n := by
    calc _ ≤ (1 + δ) * Real.log cX * (n ^ 2 / 4) / ((1 - δ₂) * Real.log n) * (1 / 2) := by
            refine mul_le_mul ?_ hhalf hhalf_nn (div_nonneg (by positivity) (le_of_lt hden2))
            exact le_trans (div_le_div_of_nonneg_left (by positivity) hden2 hLmin_lb)
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hU_sq (by positivity)) (le_of_lt hden2))
      _ = _ := by field_simp [ne_of_gt hlogn, show (1 - δ₂) ≠ 0 by linarith]; ring
  refine le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg n))
    (le_of_lt hlogn))
  have hδ_e : δ * Real.log cX ≤ 2 * ε := by
    have := mul_le_mul_of_nonneg_right hδ2 (le_of_lt hlogX)
    rwa [div_mul_cancel₀ _ (ne_of_gt hlogX)] at this
  have hδ₂_e : δ₂ * Real.log cX ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right hδ₂2 (le_of_lt hlogX)
    field_simp [ne_of_gt hlogX] at this; linarith
  have hrat : (1 + δ) / (1 - δ₂) ≤ 1 + δ + 2 * δ₂ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have := mul_le_mul_of_nonneg_right hrat (show 0 ≤ Real.log cX / 8 by positivity)
  linarith

private lemma solve_pair_finset {X : Type*} (act : G0 → X → X)
    (htrans : ∀ x y : X, ∃ g : G0, act g x = y) (x₀ : X) (Cpair : ℕ)
    (hCpair : ∀ (n i j : ℕ) (hi : i ∈ interiorDepths n) (hj : j ∈ interiorDepths n)
      (hij : i ≠ j) (g : G0), ∃ sol : List (Move n),
        (∀ m ∈ sol, m.IsQuarterTurn) ∧ sol.length ≤ Cpair ∧
        (∀ (ch : Bool) (x : ObliqueIdx),
          wordPerm sol (liftSticker (pairEmbed i j hi hj hij) (obliqueSticker ch x)) =
            liftSticker (pairEmbed i j hi hj hij)
              (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) ∧
        (∀ s : StickerPosition n,
          ¬ ((∃ a, sliceDepth (s.1 a) = i) ∧ (∃ a, sliceDepth (s.1 a) = j)) →
          wordPerm sol s = s))
    (n : ℕ) (U : Finset ℕ) (hU : U ⊆ interiorDepths n)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 < p.2)
    (tgt : (i j : ℕ) → i ∈ interiorDepths n → j ∈ interiorDepths n → i < j → X) :
    ∃ ms : List (Move n), (∀ mv ∈ ms, mv.IsQuarterTurn) ∧ ms.length ≤ Cpair * P.card ∧
      (∀ st : StickerPosition n,
        (∀ p ∈ P, ¬ ((∃ a, sliceDepth (st.1 a) = p.1) ∧ (∃ a, sliceDepth (st.1 a) = p.2))) →
        wordPerm ms st = st) ∧
      (∀ p ∈ P, ∀ (h1 : p.1 ∈ interiorDepths n) (h2 : p.2 ∈ interiorDepths n) (hlt : p.1 < p.2),
        ∃ g : G0, act g x₀ = tgt p.1 p.2 h1 h2 hlt ∧ ∀ ch x,
          wordPerm ms (liftSticker (pairEmbed p.1 p.2 h1 h2 (ne_of_lt hlt))
              (obliqueSticker ch x)) =
            liftSticker (pairEmbed p.1 p.2 h1 h2 (ne_of_lt hlt))
              (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨[], fun _ h => False.elim (not_mem_nil h), by simp,
      fun _ _ => rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert q P hqP ih =>
    have hqq := hP q (mem_insert_self q P)
    rcases ih (fun p hp => hP p (Finset.mem_insert_of_mem hp)) with
      ⟨msP, hqtP, hlenP, houtP, hinP⟩
    rcases htrans x₀ (tgt q.1 q.2 (hU hqq.1) (hU hqq.2.1) hqq.2.2) with ⟨gq, hgq⟩
    rcases hCpair n q.1 q.2 (hU hqq.1) (hU hqq.2.1) (ne_of_lt hqq.2.2) gq with
      ⟨msq, hqtq, hlenq, hinq, houtq⟩
    refine ⟨msP ++ msq, ?_, ?_, ?_, ?_⟩
    · intro mv hmv
      rcases mem_append.mp hmv with h | h <;> [exact hqtP mv h; exact hqtq mv h]
    · rw [Finset.card_insert_of_notMem hqP, length_append]
      have : Cpair * (P.card + 1) = Cpair * P.card + Cpair := by ring
      omega
    · intro st hst
      rw [wordPerm_append, mul_apply, houtq st (hst q (mem_insert_self q P)),
        houtP st (fun p hp => hst p (Finset.mem_insert_of_mem hp))]
    · intro p hp h1 h2 hlt
      rcases Finset.mem_insert.mp hp with rfl | hp
      · refine ⟨gq, hgq, fun ch x => ?_⟩
        rw [wordPerm_append, mul_apply, hinq ch x]
        refine houtP _ fun r hr ⟨d1, d2⟩ => ?_
        have hrr := hP r (Finset.mem_insert_of_mem hr)
        have c1 := pStDp h1 h2 (ne_of_lt hlt) ch _ r.1 d1
        have c2 := pStDp h1 h2 (ne_of_lt hlt) ch _ r.2 d2
        have := (mem_interiorDepths.mp (hU hrr.1)).1
        have := (mem_interiorDepths.mp (hU hrr.2.1)).1
        have : r = p := Prod.ext (by omega) (by omega)
        exact hqP (this ▸ hr)
      · rcases hinP p hp h1 h2 hlt with ⟨gp, hgp, hgp_act⟩
        refine ⟨gp, hgp, fun ch x => ?_⟩
        have hfix_q : wordPerm msq
            (liftSticker (pairEmbed p.1 p.2 h1 h2 (ne_of_lt hlt)) (obliqueSticker ch x)) =
            liftSticker (pairEmbed p.1 p.2 h1 h2 (ne_of_lt hlt)) (obliqueSticker ch x) := by
          refine houtq _ fun ⟨d1, d2⟩ => ?_
          have c1 := pStDp h1 h2 (ne_of_lt hlt) ch x q.1 d1
          have c2 := pStDp h1 h2 (ne_of_lt hlt) ch x q.2 d2
          have := (mem_interiorDepths.mp (hU hqq.1)).1
          have := (mem_interiorDepths.mp (hU hqq.2.1)).1
          exact hqP ((show q = p from Prod.ext (by omega) (by omega)) ▸ hp)
        rw [wordPerm_append, mul_apply, hfix_q, hgp_act ch x]

private lemma obT3B {Cpair d ucard n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hnpos : 0 < (n : ℝ)) (hlogn : 1 ≤ Real.log (n : ℝ))
    (hdd : d = ⌈2 * Real.log (Real.log (n : ℝ)) / Real.log 2⌉₊)
    (hU_ub : (ucard : ℝ) ≤ (n : ℝ) / 2)
    (h4in : 8 * ((Cpair : ℝ) + 1) / ε * (Real.log (n : ℝ)) ^ 2 ≤ exp (1 * Real.log (n : ℝ))) :
    (Cpair : ℝ) * (d : ℝ) * (ucard : ℝ) ≤ (ε / 4) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h3 := add_one_le_exp (-(1 / 2 : ℝ))
    have h4 : (1 / 2 : ℝ) ≤ (exp (1 / 2))⁻¹ := by rw [← exp_neg]; linarith
    have h5 : exp (1 / 2) ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h4
      rw [inv_inv] at this; linarith
    calc (1 / 2 : ℝ) = Real.log (exp (1 / 2)) := (log_exp _).symm
      _ ≤ Real.log 2 := log_le_log (exp_pos _) h5
  have hlog2 : 0 < Real.log 2 := by linarith
  have hlogn0 : 0 < Real.log (n : ℝ) := by linarith
  have hdd_nn : 0 ≤ 2 * Real.log (Real.log (n : ℝ)) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (log_nonneg hlogn)) (le_of_lt hlog2)
  have hd_ub : (d : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h1 : (d : ℝ) ≤ 2 * Real.log (Real.log (n : ℝ)) / Real.log 2 + 1 := by
      rw [hdd]; exact le_of_lt (ceil_lt_add_one hdd_nn)
    have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) - 1 := by
      have := add_one_le_exp (Real.log (n : ℝ) - 1)
      calc Real.log (Real.log (n : ℝ)) ≤ Real.log (exp (Real.log (n : ℝ) - 1)) :=
            log_le_log hlogn0 (by linarith)
        _ = Real.log (n : ℝ) - 1 := log_exp _
    have hdiv : 2 * Real.log (Real.log (n : ℝ)) / Real.log 2 ≤ 4 * (Real.log (n : ℝ) - 1) := by
      rw [div_le_iff₀ hlog2]
      have hsub : 0 ≤ Real.log (n : ℝ) - 1 := by linarith
      nlinarith
    linarith
  rw [one_mul, exp_log hnpos] at h4in
  have hlog_small : 2 * ((Cpair : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 ≤ (ε / 4) * (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h4in (le_of_lt (show 0 < ε / 4 by positivity))
    have hid : ε / 4 * (8 * ((Cpair : ℝ) + 1) / ε * (Real.log (n : ℝ)) ^ 2) =
        2 * ((Cpair : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hε]; ring
    rwa [hid] at hm
  rw [le_div_iff₀ hlogn0]
  have hcp1 : (Cpair : ℝ) ≤ (Cpair : ℝ) + 1 := by linarith
  calc (Cpair : ℝ) * (d : ℝ) * (ucard : ℝ) * Real.log (n : ℝ)
      ≤ ((Cpair : ℝ) + 1) * (4 * Real.log (n : ℝ)) * ((n : ℝ) / 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hcp1 hd_ub (cast_nonneg _) (by positivity))
              hU_ub (cast_nonneg _) (by positivity)) (le_of_lt hlogn0)
    _ = (2 * ((Cpair : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) := by ring
    _ ≤ ((ε / 4) * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hlog_small (le_of_lt hnpos)
    _ = (ε / 4) * (n : ℝ) ^ 2 := by ring

private lemma finset_halves_partition (U : Finset ℕ) :
    ∃ U₁ U₂ : Finset ℕ, U₁ ⊆ U ∧ U₂ ⊆ U ∧ U₁.card = U.card / 2 ∧ U₂.card = U.card / 2 ∧
      (∀ i ∈ U₁, ∀ j ∈ U₂, i < j) ∧ Disjoint U₁ U₂ ∧ (U \ (U₁ ∪ U₂)).card ≤ 1 ∧
      ((U₁ ∪ U₂) ×ˢ (U \ (U₁ ∪ U₂)) |>.filter fun p => p.1 < p.2).card ≤ U.card ∧
      (∀ i ∈ U₁ ∪ U₂, ∀ j ∈ U \ (U₁ ∪ U₂), i < j) := by
  classical
  let su : List ℕ := U.sort (· ≤ ·)
  have hsu_len : su.length = U.card := Finset.length_sort _
  have hsu_lt : su.Pairwise (· < ·) := pairwise_iff_getElem.mpr fun a b ha hb hab =>
    lt_of_le_of_ne (pairwise_iff_getElem.mp (U.pairwise_sort (· ≤ ·)) a b ha hb hab)
      (pairwise_iff_getElem.mp (U.sort_nodup (· ≤ ·)) a b ha hb hab)
  let h := U.card / 2
  have h2h : 2 * h ≤ su.length := by rw [hsu_len]; omega
  let U₁ : Finset ℕ := (su.take h).toFinset
  let U₂ : Finset ℕ := ((su.drop h).take h).toFinset
  have hU₁_sub : U₁ ⊆ U := fun x hx =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hU₂_sub : U₂ ⊆ U := fun x hx =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop
      (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  have hU₁_card : U₁.card = h := by
    rw [List.toFinset_card_of_nodup hsu_lt.nodup.take, List.length_take, min_eq_left (by omega)]
  have hU₂_card : U₂.card = h := by
    rw [List.toFinset_card_of_nodup ((hsu_lt.nodup.drop).take), List.length_take,
      List.length_drop, min_eq_left (by omega)]
  have hlt12 : ∀ i ∈ U₁, ∀ j ∈ U₂, i < j := by
    intro i hi j hj
    rcases List.getElem_of_mem (List.mem_toFinset.mp hi) with ⟨a, ha, rfl⟩
    rcases List.getElem_of_mem (List.mem_toFinset.mp hj) with ⟨b, hb, rfl⟩
    rw [List.length_take] at ha hb; simp only [List.getElem_take, List.getElem_drop]
    exact pairwise_iff_getElem.mp hsu_lt a (h + b) (by omega) (by omega) (by omega)
  have hdisj12 : Disjoint U₁ U₂ :=
    disjoint_left.mpr fun i hi1 hi2 => lt_irrefl i (hlt12 i hi1 i hi2)
  have hUrem_card : (U \ (U₁ ∪ U₂)).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hU₁_sub hU₂_sub),
      card_union_of_disjoint hdisj12, hU₁_card, hU₂_card]; omega
  have hPrem_card : (((U₁ ∪ U₂) ×ˢ (U \ (U₁ ∪ U₂))).filter fun p => p.1 < p.2).card ≤ U.card := by
    calc _ ≤ ((U₁ ∪ U₂) ×ˢ (U \ (U₁ ∪ U₂))).card := Finset.card_filter_le _ _
      _ = (U₁ ∪ U₂).card * (U \ (U₁ ∪ U₂)).card := card_product _ _
      _ ≤ U.card * 1 := Nat.mul_le_mul
          (card_le_card (Finset.union_subset hU₁_sub hU₂_sub)) hUrem_card
      _ = U.card := mul_one _
  refine ⟨U₁, U₂, hU₁_sub, hU₂_sub, hU₁_card, hU₂_card, hlt12, hdisj12, hUrem_card,
    hPrem_card, fun i hi j hj => ?_⟩
  rcases List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mp hj).1)
    with ⟨b, hb, rfl⟩
  have hb_ge : 2 * h ≤ b := by
    by_contra hlt
    refine (Finset.mem_sdiff.mp hj).2 ?_
    by_cases hbh : b < h
    · refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
      have ht : su[b] = (su.take h)[b]'(by rw [List.length_take]; omega) := by simp
      rw [ht]; exact List.getElem_mem _
    · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
      have hd : su[b] = ((su.drop h).take h)[b - h]'(by
        rw [List.length_take, List.length_drop]; omega) := by
        simp [show h + (b - h) = b by omega]
      rw [hd]; exact List.getElem_mem _
  rcases mem_union.mp hi with hi1 | hi2
  · rcases List.getElem_of_mem (List.mem_toFinset.mp hi1) with ⟨a, ha, rfl⟩
    rw [List.length_take] at ha; rw [List.getElem_take]
    exact pairwise_iff_getElem.mp hsu_lt a b (by omega) hb (by omega)
  · rcases List.getElem_of_mem (List.mem_toFinset.mp hi2) with ⟨a, ha, rfl⟩
    rw [List.length_take] at ha; simp only [List.getElem_take, List.getElem_drop]
    exact pairwise_iff_getElem.mp hsu_lt (h + a) b (by omega) hb (by omega)

private lemma full_oblique_qt_solver {X : Type*} [Fintype X]
    (hX2 : 2 ≤ card X)
    (act : G0 → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : G0, act g x = y) (x₀ : X) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (target : (i j : ℕ) → i ∈ interiorDepths n → j ∈ interiorDepths n → i < j → X),
      ∃ ms : List (Move n), (∀ mv ∈ ms, mv.IsQuarterTurn) ∧ (ms.length : ℝ) ≤
          (Real.log (card X : ℝ) / 8 + ε) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ∧
        (∀ st : StickerPosition n, (∀ i ∈ interiorDepths n, ∀ j ∈ interiorDepths n, i < j →
            ¬ ((∃ a, sliceDepth (st.1 a) = i) ∧ (∃ a, sliceDepth (st.1 a) = j))) →
          wordPerm ms st = st) ∧
        (∀ (i j : ℕ) (hi : i ∈ interiorDepths n) (hj : j ∈ interiorDepths n) (hij : i < j),
          ∃ g : G0, act g x₀ = target i j hi hj hij ∧ ∀ (ch : Bool) (x : ObliqueIdx),
            wordPerm ms (liftSticker (pairEmbed i j hi hj (ne_of_lt hij)) (obliqueSticker ch x)) =
              liftSticker (pairEmbed i j hi hj (ne_of_lt hij))
                (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) := by
  classical
  let cX : ℝ := card X
  have hlogX : 0 < Real.log cX := log_pos (one_lt_cast.mpr (by omega))
  intro ε hε
  let δ : ℝ := min (1 / 2) (2 * ε / Real.log cX)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  rcases disjoint_strips_qt_solver hX2 act hone hmul htrans x₀ δ hδ with ⟨mStar, hmStar, hDisj⟩
  rcases exists_single_pair_qt_solver with ⟨Cpair, hCpair⟩
  have hListPairs := solve_pair_finset act htrans x₀ Cpair hCpair
  have hRec : ∀ (d n : ℕ), 6 ≤ n → ∀ (U : Finset ℕ) (hU : U ⊆ interiorDepths n)
      (hsize : 2 ^ d * (2 * mStar) ≤ U.card)
      (tgt : (i j : ℕ) → i ∈ interiorDepths n → j ∈ interiorDepths n → i < j → X),
      let Lmin := Real.log ((U.card : ℝ) / (2 : ℝ) ^ (2 * d))
      0 < Lmin →
      ∃ ms : List (Move n), (∀ mv ∈ ms, mv.IsQuarterTurn) ∧ (ms.length : ℝ) ≤
          (1 + δ) * Real.log cX * (U.card : ℝ) ^ 2 / Lmin * ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) +
          (Cpair : ℝ) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ d +
          (Cpair : ℝ) * (d : ℝ) * (U.card : ℝ) ∧
        (∀ st : StickerPosition n, (∀ i ∈ U, ∀ j ∈ U, i < j →
            ¬ ((∃ a, sliceDepth (st.1 a) = i) ∧ (∃ a, sliceDepth (st.1 a) = j))) →
          wordPerm ms st = st) ∧
        (∀ (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (hij : i < j),
          ∃ g : G0, act g x₀ = tgt i j (hU hi) (hU hj) hij ∧ ∀ ch x,
            wordPerm ms (liftSticker (pairEmbed i j (hU hi) (hU hj) (ne_of_lt hij))
                (obliqueSticker ch x)) =
              liftSticker (pairEmbed i j (hU hi) (hU hj) (ne_of_lt hij))
                (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x))) := by
    intro d; induction d with
    | zero =>
      intro n hn U hU _ tgt Lmin _
      let P := (U ×ˢ U).filter fun p => p.1 < p.2
      have hPcard : P.card ≤ U.card ^ 2 := by
        rw [sq, ← card_product]; exact Finset.card_filter_le _ _
      rcases hListPairs n U hU P (fun p hp => by
        have h := mem_filter.mp hp; have h2 := mem_product.mp h.1
        exact ⟨h2.1, h2.2, h.2⟩) tgt with ⟨ms, hqt, hlen, hout, hin⟩
      refine ⟨ms, hqt, ?_, ?_, ?_⟩
      · simp only [cast_zero, neg_zero, zpow_zero, sub_self, zero_div, mul_zero, zero_mul,
          zero_add, add_zero, pow_zero, div_one]
        exact_mod_cast le_trans hlen (mul_le_mul_left Cpair hPcard)
      · exact fun st hst => hout st fun p hp => by
          have h := mem_filter.mp hp; have h2 := mem_product.mp h.1
          exact hst p.1 h2.1 p.2 h2.2 h.2
      · intro i j hi hj hij
        exact hin (i, j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩)
          (hU hi) (hU hj) hij
    | succ d ih =>
      intro n hn U hU hsize tgt Lmin hLmin
      let h := U.card / 2
      have hh_ge_rec : 2 ^ d * (2 * mStar) ≤ h := by
        rw [pow_succ', mul_assoc] at hsize; omega
      have hh_ge_mStar : mStar ≤ h := by
        have := mul_le_mul_right (2 * mStar) (Nat.one_le_two_pow (n := d)); omega
      rcases finset_halves_partition U with
        ⟨U₁, U₂, hU₁_sub, hU₂_sub, hU₁_card, hU₂_card, hlt12, hdisj12,
         hUrem_card, hPrem_card, hrem_gt⟩
      rcases hDisj n hn U₁ U₂ (hU₁_sub.trans hU) (hU₂_sub.trans hU) hdisj12
        (hU₁_card.trans hU₂_card.symm) (hU₂_card ▸ hh_ge_mStar)
        (fun i hi j hj => tgt i j (hU (hU₁_sub hi)) (hU (hU₂_sub hj)) (hlt12 i hi j hj)) with
        ⟨msCross, hqtC, hlenC, houtC, hinC⟩
      let Urem := U \ (U₁ ∪ U₂)
      let Prem := ((U₁ ∪ U₂) ×ˢ Urem).filter fun p => p.1 < p.2
      rcases hListPairs n U hU Prem (fun p hp => by
        have hf := mem_filter.mp hp; have hpr := mem_product.mp hf.1
        exact ⟨Finset.union_subset hU₁_sub hU₂_sub hpr.1, (Finset.mem_sdiff.mp hpr.2).1, hf.2⟩)
        tgt with ⟨msRem, hqtR, hlenR, houtR, hinR⟩
      have hh_lb : (U.card : ℝ) / 4 ≤ (h : ℝ) := by
        have : U.card ≤ 4 * h := by have := hmStar; omega
        have hr : (U.card : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_ge : (U.card : ℝ) / (2 : ℝ) ^ (2 * (d + 1)) ≤ (h : ℝ) / (2 : ℝ) ^ (2 * d) := by
        have : (2 : ℝ) ^ (2 * (d + 1)) = 4 * (2 : ℝ) ^ (2 * d) := by
          rw [show 2 * (d + 1) = 2 + 2 * d by omega, pow_add]; norm_num
        rw [this, show (U.card : ℝ) / (4 * (2 : ℝ) ^ (2 * d)) =
          ((U.card : ℝ) / 4) / (2 : ℝ) ^ (2 * d) by ring]
        exact div_le_div_of_nonneg_right hh_lb (by positivity)
      have hU_pos : (0 : ℝ) < U.card :=
        cast_pos.mpr (by have := hmStar; have := hh_ge_mStar; omega)
      have hh_pos : (0 : ℝ) < h := cast_pos.mpr (by have := hmStar; have := hh_ge_mStar; omega)
      have hLmin_le : Lmin ≤ Real.log ((h : ℝ) / (2 : ℝ) ^ (2 * d)) :=
        log_le_log (by positivity) hdiv_ge
      have hLmin_h : Lmin ≤ Real.log (h : ℝ) := le_trans hLmin_le (log_le_log (by positivity)
          (div_le_self (cast_nonneg h) (one_le_pow₀ (by norm_num))))
      rcases ih n hn U₁ (hU₁_sub.trans hU) (hU₁_card ▸ hh_ge_rec) tgt
        (by rw [hU₁_card]; exact lt_of_lt_of_le hLmin hLmin_le) with
        ⟨ms₁, hqt₁, hlen₁, hout₁, hin₁⟩
      rcases ih n hn U₂ (hU₂_sub.trans hU) (hU₂_card ▸ hh_ge_rec) tgt
        (by rw [hU₂_card]; exact lt_of_lt_of_le hLmin hLmin_le) with
        ⟨ms₂, hqt₂, hlen₂, hout₂, hin₂⟩
      refine ⟨(msCross ++ msRem) ++ (ms₁ ++ ms₂), ?_, ?_, ?_, ?_⟩
      · intro mv hmv
        simp only [mem_append] at hmv
        rcases hmv with (h | h) | (h | h)
        · exact hqtC mv h
        · exact hqtR mv h
        · exact hqt₁ mv h
        · exact hqt₂ mv h
      · -- Clean 6-line inductive move count!
        simp only [length_append, cast_add]
        rw [hU₂_card] at hlenC hlen₂; rw [hU₁_card] at hlen₁
        have hh_sq : (h : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 / 4 := by
          have : (h : ℝ) ≤ (U.card : ℝ) / 2 := by
            have hr : (2 * h : ℕ) ≤ U.card := by omega
            have : 2 * (h : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hr
            linarith
          nlinarith [show (0 : ℝ) ≤ (h : ℝ) from cast_nonneg h]
        have hC' : (msCross.length : ℝ) ≤
            (1 + δ) * Real.log cX * ((U.card : ℝ) ^ 2 / 4) / Lmin := by
          refine le_trans hlenC ?_
          calc (1 + δ) * Real.log cX * (h : ℝ) ^ 2 / Real.log (h : ℝ)
              ≤ (1 + δ) * Real.log cX * (h : ℝ) ^ 2 / Lmin :=
                div_le_div_of_nonneg_left (by positivity) hLmin hLmin_h
            _ ≤ _ := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hh_sq (by positivity)) (le_of_lt hLmin)
        have hsub_nn : 0 ≤ (1 - (2 : ℝ) ^ (-(d : ℤ))) / 2 := by
          have : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          linarith
        have hrec_bd : ∀ len : ℝ,
            len ≤ (1 + δ) * Real.log cX * (h : ℝ) ^ 2 / Real.log ((h : ℝ) / (2 : ℝ) ^ (2 * d)) *
                ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) +
              (Cpair : ℝ) * (h : ℝ) ^ 2 / (2 : ℝ) ^ d + (Cpair : ℝ) * (d : ℝ) * (h : ℝ) →
            len ≤ (1 + δ) * Real.log cX * ((U.card : ℝ) ^ 2 / 4) / Lmin *
                ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) +
              (Cpair : ℝ) * ((U.card : ℝ) ^ 2 / 4) / (2 : ℝ) ^ d +
              (Cpair : ℝ) * (d : ℝ) * ((U.card : ℝ) / 2) := by
          intro len hl
          have ht1 : (1 + δ) * Real.log cX * (h : ℝ) ^ 2 /
              Real.log ((h : ℝ) / (2 : ℝ) ^ (2 * d)) * ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) ≤
            (1 + δ) * Real.log cX * ((U.card : ℝ) ^ 2 / 4) / Lmin *
              ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) :=
            mul_le_mul_of_nonneg_right
              (le_trans (div_le_div_of_nonneg_left (by positivity) hLmin hLmin_le)
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hh_sq (by positivity)) (le_of_lt hLmin))) hsub_nn
          have ht2 : (Cpair : ℝ) * (h : ℝ) ^ 2 / (2 : ℝ) ^ d ≤
              (Cpair : ℝ) * ((U.card : ℝ) ^ 2 / 4) / (2 : ℝ) ^ d :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh_sq (cast_nonneg _))
              (by positivity)
          have hh2 : (h : ℝ) ≤ (U.card : ℝ) / 2 := by
            have : 2 * (h : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (show 2 * h ≤ U.card by omega)
            linarith
          have ht3 : (Cpair : ℝ) * (d : ℝ) * (h : ℝ) ≤
              (Cpair : ℝ) * (d : ℝ) * ((U.card : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hh2 (by positivity)
          linarith
        have h1' := hrec_bd _ hlen₁
        have h2' := hrec_bd _ hlen₂
        have hR' : (msRem.length : ℝ) ≤ (Cpair : ℝ) * (U.card : ℝ) :=
          by exact_mod_cast le_trans hlenR (mul_le_mul_left Cpair hPrem_card)
        have hzpow : (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(d : ℤ)) / 2 := by
          rw [show -((d + 1 : ℕ) : ℤ) = -(d : ℤ) - 1 by omega, zpow_sub₀ (by norm_num), zpow_one]
        have hpow_d : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := pow_succ' _ _
        simp only [cast_add, cast_one] at hzpow ⊢
        rw [hzpow, hpow_d]
        set A := (1 + δ) * Real.log cX * (U.card : ℝ) ^ 2 / Lmin
        have hid1 : (1 + δ) * Real.log cX * ((U.card : ℝ) ^ 2 / 4) / Lmin +
            2 * ((1 + δ) * Real.log cX * ((U.card : ℝ) ^ 2 / 4) / Lmin *
              ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2)) =
            A * ((1 - (2 : ℝ) ^ (-(d : ℤ)) / 2) / 2) := by simp only [A]; ring
        have hid2 : 2 * ((Cpair : ℝ) * ((U.card : ℝ) ^ 2 / 4) / (2 : ℝ) ^ d) =
            (Cpair : ℝ) * (U.card : ℝ) ^ 2 / (2 * (2 : ℝ) ^ d) := by ring
        have hid3 : (Cpair : ℝ) * (U.card : ℝ) + 2 * ((Cpair : ℝ) * (d : ℝ) * ((U.card : ℝ) / 2)) =
            (Cpair : ℝ) * ((d : ℝ) + 1) * (U.card : ℝ) := by ring
        linarith
      · -- Outside U x U fixed
        intro st hst
        simp only [wordPerm_append, mul_apply]
        rw [hout₂ st (fun i hi j hj hlt => hst i (hU₂_sub hi) j (hU₂_sub hj) hlt),
            hout₁ st (fun i hi j hj hlt => hst i (hU₁_sub hi) j (hU₁_sub hj) hlt),
            houtR st (fun p hp => by
              have hf := mem_filter.mp hp; have hpr := mem_product.mp hf.1
              exact hst p.1 (Finset.union_subset hU₁_sub hU₂_sub hpr.1)
                p.2 (Finset.mem_sdiff.mp hpr.2).1 hf.2),
            houtC st (fun ⟨⟨i, hi, d1⟩, ⟨j, hj, d2⟩⟩ =>
              hst i (hU₁_sub hi) j (hU₂_sub hj) (hlt12 i hi j hj) ⟨d1, d2⟩)]
      · -- Every (i, j) in U x U with i < j lies in a UNIQUE one of U₁xU₁, U₂xU₂, U₁xU₂, or Prem!
        intro i j hi hj hij
        let φ := pairEmbed i j (hU hi) (hU hj) (ne_of_lt hij)
        have hno_pair : ∀ (a b : ℕ), a ∈ U → b ∈ U → a < b → (a, b) ≠ (i, j) →
            ∀ ch y, ¬ ((∃ c, sliceDepth ((liftSticker φ (obliqueSticker ch y)).1 c) = a) ∧
                       (∃ c, sliceDepth ((liftSticker φ (obliqueSticker ch y)).1 c) = b)) := by
          intro a b ha hb hab hne ch y ⟨d1, d2⟩
          have c1 := pStDp (hU hi) (hU hj) (ne_of_lt hij) ch y a d1
          have c2 := pStDp (hU hi) (hU hj) (ne_of_lt hij) ch y b d2
          have := (mem_interiorDepths.mp (hU ha)).1
          have := (mem_interiorDepths.mp (hU hb)).1
          exact hne (Prod.ext (by omega) (by omega))
        have hpart : ∀ x ∈ U, x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ Urem := fun x hx => by
          by_cases h1 : x ∈ U₁
          · exact Or.inl h1
          · by_cases h2 : x ∈ U₂
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, by simp [h1, h2]⟩))
        have hnot_eq_rem : ∀ a ∈ Urem, ∀ b ∈ Urem, a = b := fun a ha b hb =>
          Finset.card_le_one.mp hUrem_card a ha b hb
        simp only [wordPerm_append, mul_apply]
        have hu1 := fun a (ha : a ∈ U₁) b (hb : b ∈ U₁) => hno_pair a b (hU₁_sub ha) (hU₁_sub hb)
        have hu2 := fun a (ha : a ∈ U₂) b (hb : b ∈ U₂) => hno_pair a b (hU₂_sub ha) (hU₂_sub hb)
        have hur := fun p (hp : p ∈ Prem) =>
          let hf := mem_filter.mp hp; let hpr := mem_product.mp hf.1
          hno_pair p.1 p.2 (Finset.union_subset hU₁_sub hU₂_sub hpr.1)
            (Finset.mem_sdiff.mp hpr.2).1 hf.2
        have huc : ∀ ch y, (∀ a ∈ U₁, ∀ b ∈ U₂, (a, b) ≠ (i, j)) →
            wordPerm msCross (liftSticker φ (obliqueSticker ch y)) =
              liftSticker φ (obliqueSticker ch y) := fun ch y h =>
          houtC _ fun ⟨⟨a, ha, d1⟩, ⟨b, hb, d2⟩⟩ =>
            hno_pair a b (hU₁_sub ha) (hU₂_sub hb) (hlt12 a ha b hb) (h a ha b hb) ch y ⟨d1, d2⟩
        have hdj : ∀ {a b}, a ∈ U₁ → b ∈ U₂ → a ≠ b :=
          fun ha hb e => disjoint_left.mp hdisj12 ha (e ▸ hb)
        have hnr1 : ∀ {a r}, a ∈ U₁ → r ∈ Urem → a ≠ r :=
          fun ha hr e => (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (e ▸ ha))
        have hnr2 : ∀ {a r}, a ∈ U₂ → r ∈ Urem → a ≠ r :=
          fun ha hr e => (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ (e ▸ ha))
        have hnr : ∀ {p r}, p ∈ Prem → r ∈ U₁ ∪ U₂ → p.2 ≠ r :=
          fun hp hr e => (Finset.mem_sdiff.mp (mem_product.mp
            (mem_filter.mp hp).1).2).2 (e ▸ hr)
        rcases hpart i hi with hi1 | hi2 | hir <;> rcases hpart j hj with hj1 | hj2 | hjr
        · rcases hin₁ i j hi1 hj1 hij with ⟨g, hg, hga⟩
          exact ⟨g, hg, fun ch x => by
            rw [hout₂ _ (fun a ha b hb hab => hu2 a ha b hb hab
                  (fun e => hdj hi1 ha (Prod.mk.inj e).1.symm) ch x), hga ch x,
                houtR _ (fun p hp => hur p hp
                  (fun e => hnr hp (Finset.mem_union_left _ hj1) (Prod.mk.inj e).2) ch _),
                huc ch _ (fun _ _ _ hb e => hdj hj1 hb (Prod.mk.inj e).2.symm)]⟩
        · rcases hinC i hi1 j hj2 with ⟨g, hg, hga⟩
          exact ⟨g, hg, fun ch x => by
            rw [hout₂ _ (fun a ha b hb hab => hu2 a ha b hb hab
                  (fun e => hdj hi1 ha (Prod.mk.inj e).1.symm) ch x),
                hout₁ _ (fun a ha b hb hab => hu1 a ha b hb hab
                  (fun e => hdj hb hj2 (Prod.mk.inj e).2) ch x),
                houtR _ (fun p hp => hur p hp
                  (fun e => hnr hp (Finset.mem_union_right _ hj2) (Prod.mk.inj e).2) ch x),
                hga ch x]⟩
        · rcases hinR (i, j) (mem_filter.mpr
            ⟨mem_product.mpr ⟨Finset.mem_union_left _ hi1, hjr⟩, hij⟩)
            (hU hi) (hU hj) hij with ⟨g, hg, hga⟩
          exact ⟨g, hg, fun ch x => by
            rw [hout₂ _ (fun a ha b hb hab => hu2 a ha b hb hab
                  (fun e => hnr2 hb hjr (Prod.mk.inj e).2) ch x),
                hout₁ _ (fun a ha b hb hab => hu1 a ha b hb hab
                  (fun e => hnr1 hb hjr (Prod.mk.inj e).2) ch x), hga ch x,
                huc ch _ (fun _ _ _ hb e => hnr2 hb hjr (Prod.mk.inj e).2)]⟩
        · exact False.elim (lt_asymm hij (hlt12 j hj1 i hi2))
        · rcases hin₂ i j hi2 hj2 hij with ⟨g, hg, hga⟩
          exact ⟨g, hg, fun ch x => by
            rw [hga ch x, hout₁ _ (fun a ha b hb hab => hu1 a ha b hb hab
                  (fun e => hdj ha hi2 (Prod.mk.inj e).1) ch _),
                houtR _ (fun p hp => hur p hp
                  (fun e => hnr hp (Finset.mem_union_right _ hj2) (Prod.mk.inj e).2) ch _),
                huc ch _ (fun _ ha _ _ e => hdj ha hi2 (Prod.mk.inj e).1)]⟩
        · rcases hinR (i, j) (mem_filter.mpr
            ⟨mem_product.mpr ⟨Finset.mem_union_right _ hi2, hjr⟩, hij⟩)
            (hU hi) (hU hj) hij with ⟨g, hg, hga⟩
          exact ⟨g, hg, fun ch x => by
            rw [hout₂ _ (fun a ha b hb hab => hu2 a ha b hb hab
                  (fun e => hnr2 hb hjr (Prod.mk.inj e).2) ch x),
                hout₁ _ (fun a ha b hb hab => hu1 a ha b hb hab
                  (fun e => hnr1 hb hjr (Prod.mk.inj e).2) ch x), hga ch x,
                huc ch _ (fun _ _ _ hb e => hnr2 hb hjr (Prod.mk.inj e).2)]⟩
        · exact False.elim (lt_asymm hij (hrem_gt j (Finset.mem_union_left _ hj1) i hir))
        · exact False.elim (lt_asymm hij (hrem_gt j (Finset.mem_union_right _ hj2) i hir))
        · exact False.elim ((ne_of_lt hij) (hnot_eq_rem i hir j hjr))
  let δ₂ : ℝ := min (1 / 4) (ε / (2 * Real.log cX))
  have hδ₂ : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hlog2 : 0 < Real.log 2 := log_pos (by norm_num)
  rcases eventually_log_pow_le_exp 4 (1 : ℝ) (16 * (2 * (mStar : ℝ) + 1)) zero_lt_one
    (by positivity) with ⟨N₁, hN₁⟩
  rcases eventually_log_pow_le_exp 5 δ₂ 128 hδ₂ (by norm_num) with ⟨N₂, hN₂⟩
  let A₃ : ℝ := max 4 (4 * ((Cpair : ℝ) + 1) / ε)
  let N₃ : ℕ := ⌈exp A₃⌉₊ + 1
  rcases eventually_log_pow_le_exp 2 (1 : ℝ) (8 * ((Cpair : ℝ) + 1) / ε) zero_lt_one
    (by positivity) with ⟨N₄', hN₄⟩
  let N₄ : ℕ := max 10 N₄'
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn target => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn4
  have hn4' : N₄' ≤ n := le_trans (le_max_right _ _) hn4
  have hnpos : (0 : ℝ) < n := by positivity
  have hlogn_gt : A₃ < Real.log (n : ℝ) := by
    have hex : exp A₃ < (n : ℝ) := lt_of_le_of_lt (le_ceil _)
      (by exact_mod_cast Nat.lt_of_succ_le hn3)
    rw [← log_exp A₃]; exact Real.log_lt_log (exp_pos _) hex
  have hlogn4 : 4 < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogn_gt
  have hlogn : 0 < Real.log (n : ℝ) := by linarith
  have hdd_nn : 0 ≤ 2 * Real.log (Real.log (n : ℝ)) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) (le_of_lt hlog2)
  let d : ℕ := ⌈2 * Real.log (Real.log (n : ℝ)) / Real.log 2⌉₊
  have h2d_lb : (Real.log (n : ℝ)) ^ 2 ≤ (2 : ℝ) ^ d := by
    have h1 : 2 * Real.log (Real.log (n : ℝ)) ≤ (d : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2).mp (le_ceil _)
    rw [← exp_log (sq_pos_of_pos hlogn), log_pow,
        ← exp_log (show (0 : ℝ) < (2 : ℝ) ^ d by positivity), log_pow]
    exact exp_le_exp.mpr (by push_cast; linarith)
  have h2d_ub : (2 : ℝ) ^ d ≤ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have hceil : (d : ℝ) < 2 * Real.log (Real.log (n : ℝ)) / Real.log 2 + 1 :=
      ceil_lt_add_one hdd_nn
    have h1 : ((d : ℝ) - 1) * Real.log 2 < 2 * Real.log (Real.log (n : ℝ)) :=
      (lt_div_iff₀ hlog2).mp (by linarith)
    have h2 : (d : ℝ) * Real.log 2 ≤ Real.log 2 + 2 * Real.log (Real.log (n : ℝ)) := by linarith
    rw [← exp_log (show (0 : ℝ) < (2 : ℝ) ^ d by positivity), log_pow,
        ← exp_log (show 0 < 2 * (Real.log (n : ℝ)) ^ 2 by positivity),
        log_mul (by norm_num) (ne_of_gt (sq_pos_of_pos hlogn)), log_pow]
    exact exp_le_exp.mpr (by push_cast; linarith)
  have h2_2d_ub : (2 : ℝ) ^ (2 * d) ≤ 4 * (Real.log (n : ℝ)) ^ 4 := by
    have : (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this]
    calc ((2 : ℝ) ^ d) ^ 2 ≤ (2 * (Real.log (n : ℝ)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2d_ub 2
      _ = 4 * (Real.log (n : ℝ)) ^ 4 := by ring
  let U := interiorDepths n
  have hU_lb : (n : ℝ) / 4 ≤ (U.card : ℝ) := by
    rw [card_interiorDepths]
    have : n ≤ 4 * (n / 2 - 1) := by omega
    have hr : (n : ℝ) ≤ 4 * ((n / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hU_ub : (U.card : ℝ) ≤ (n : ℝ) / 2 := by
    rw [card_interiorDepths]
    have : 2 * (n / 2 - 1) ≤ n := by omega
    have hr : 2 * ((n / 2 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hsize : 2 ^ d * (2 * mStar) ≤ U.card := by
    have h1 := hN₁ n hn1; rw [one_mul, exp_log hnpos] at h1
    have hr : ((2 ^ d * (2 * mStar) : ℕ) : ℝ) ≤ (U.card : ℝ) := by
      push_cast
      have h2m : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right (le_trans h2m h2_2d_ub)
        (show 0 ≤ 2 * (mStar : ℝ) + 1 by positivity)
      linarith
    exact_mod_cast hr
  have hLmin_lb : (1 - δ₂) * Real.log (n : ℝ) ≤ Real.log ((U.card : ℝ) / (2 : ℝ) ^ (2 * d)) := by
    have h2 := hN₂ n hn2
    have h16 : 16 * (Real.log (n : ℝ)) ^ 4 ≤ exp (δ₂ * Real.log (n : ℝ)) :=
      le_trans (by nlinarith [show 0 < (Real.log (n : ℝ)) ^ 4 by positivity] :
        16 * (Real.log (n : ℝ)) ^ 4 ≤ 128 * (Real.log (n : ℝ)) ^ 5) h2
    have hq : exp ((1 - δ₂) * Real.log (n : ℝ)) ≤ (U.card : ℝ) / (2 : ℝ) ^ (2 * d) := by
      rw [le_div_iff₀ (by positivity)]
      calc exp ((1 - δ₂) * Real.log (n : ℝ)) * (2 : ℝ) ^ (2 * d)
          ≤ exp ((1 - δ₂) * Real.log (n : ℝ)) * (4 * (Real.log (n : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_left h2_2d_ub (le_of_lt (exp_pos _))
        _ ≤ exp ((1 - δ₂) * Real.log (n : ℝ)) * (exp (δ₂ * Real.log (n : ℝ)) / 4) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (exp_pos _))
        _ = (n : ℝ) / 4 := by
              rw [← mul_div_assoc, ← exp_add,
                show (1 - δ₂) * Real.log (n : ℝ) + δ₂ * Real.log (n : ℝ) = Real.log (n : ℝ) by ring,
                exp_log hnpos]
        _ ≤ (U.card : ℝ) := hU_lb
    rw [← log_exp ((1 - δ₂) * Real.log (n : ℝ))]
    exact log_le_log (exp_pos _) hq
  have hδ₂_le : δ₂ ≤ 1 / 4 := min_le_left _ _
  have hLmin_pos : 0 < Real.log ((U.card : ℝ) / (2 : ℝ) ^ (2 * d)) :=
    lt_of_lt_of_le (by nlinarith) hLmin_lb
  rcases hRec d n (by omega) U (Finset.Subset.refl U) hsize target hLmin_pos with
    ⟨ms, hqt, hlen, hout, hin⟩
  refine ⟨ms, hqt, ?_, hout, hin⟩
  have hU_sq : (U.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by
    nlinarith [show (0 : ℝ) ≤ (U.card : ℝ) from cast_nonneg U.card]
  have hT1 : (1 + δ) * Real.log cX * (U.card : ℝ) ^ 2 /
      Real.log ((U.card : ℝ) / (2 : ℝ) ^ (2 * d)) * ((1 - (2 : ℝ) ^ (-(d : ℤ))) / 2) ≤
      (Real.log cX / 8 + ε / 2) * (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
    oblique_t1_bound hε hlogX hlogn hδ hδ₂ (min_le_left _ _) (min_le_right _ _)
      (min_le_left _ _) (min_le_right _ _) hU_sq hLmin_lb
  have hT2 : (Cpair : ℝ) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ d ≤
      (ε / 4) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
    have hcp : (Cpair : ℝ) / Real.log (n : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hlogn]
      have := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hlogn_gt)
      linarith
    calc (Cpair : ℝ) * (U.card : ℝ) ^ 2 / (2 : ℝ) ^ d
        ≤ (Cpair : ℝ) * ((n : ℝ) ^ 2 / 4) / (Real.log (n : ℝ)) ^ 2 :=
            le_trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogn) h2d_lb)
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hU_sq (cast_nonneg _)) (by positivity))
      _ = ((Cpair : ℝ) / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / (4 * Real.log (n : ℝ))) := by
            field_simp [ne_of_gt hlogn]
      _ ≤ (ε / 4) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
            refine mul_le_mul hcp (div_le_div_of_nonneg_left (by positivity) hlogn (by linarith))
              (by positivity) (by positivity)
      _ = _ := by ring
  have hT3 : (Cpair : ℝ) * (d : ℝ) * (U.card : ℝ) ≤ (ε / 4) * (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
    obT3B hε hnpos (by linarith) rfl hU_ub (hN₄ n hn4')
  calc (ms.length : ℝ)
      ≤ (Real.log cX / 8 + ε / 2) * (n : ℝ) ^ 2 / Real.log (n : ℝ) +
          (ε / 4) * (n : ℝ) ^ 2 / Real.log (n : ℝ) +
          (ε / 4) * (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
          le_trans hlen (add_le_add (add_le_add hT1 hT2) hT3)
    _ = (Real.log cX / 8 + ε) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
          simp only [← add_div, ← add_mul]; congr 2; linarith

end Helpers

/-! ### Complete Cube & Supercube Quarter-Turn Upper Bounds -/

/-- Every exterior sticker of the `n x n x n` cube (`n >= 6`) is EITHER a core sticker
(0 interior depths), a single-depth sticker (1 interior depth), OR an oblique sticker
`liftSticker (pairEmbed i j ...) (obliqueSticker ch x)` for some `i < j` in `interiorDepths n`! -/
private lemma exterior_sticker_trichotomy {n : ℕ} (s : StickerPosition n) (hext : IsExterior s) :
    (∀ a : Fin 3, sliceDepth (s.1 a) ∉ interiorDepths n) ∨
    (∃ i ∈ interiorDepths n, ∀ a : Fin 3,
      sliceDepth (s.1 a) ∈ interiorDepths n → sliceDepth (s.1 a) = i) ∨
    (∃ (i j : ℕ) (hi : i ∈ interiorDepths n) (hj : j ∈ interiorDepths n) (hij : i < j)
      (ch : Bool) (x : ObliqueIdx),
      s = liftSticker (pairEmbed i j hi hj (ne_of_lt hij)) (obliqueSticker ch x)) := by
  by_cases h0 : ∀ a : Fin 3, sliceDepth (s.1 a) ∉ interiorDepths n
  · exact Or.inl h0
  · have hex : ∃ a : Fin 3, sliceDepth (s.1 a) ∈ interiorDepths n :=
      Classical.byContradiction fun h => h0 fun a ha => h ⟨a, ha⟩
    rcases hex with ⟨a₁, ha₁⟩
    by_cases h1 : ∀ a : Fin 3,
        sliceDepth (s.1 a) ∈ interiorDepths n → sliceDepth (s.1 a) = sliceDepth (s.1 a₁)
    · exact Or.inr (Or.inl ⟨sliceDepth (s.1 a₁), ha₁, h1⟩)
    · right; right
      have hex2 : ∃ a₂ : Fin 3, sliceDepth (s.1 a₂) ∈ interiorDepths n ∧
          sliceDepth (s.1 a₂) ≠ sliceDepth (s.1 a₁) :=
        Classical.byContradiction fun h => h1 fun a ha =>
          Classical.byContradiction fun hne => h ⟨a, ha, hne⟩
      rcases hex2 with ⟨a₂, ha₂, hne⟩
      let d₁ := sliceDepth (s.1 a₁)
      let d₂ := sliceDepth (s.1 a₂)
      let i := min d₁ d₂
      let j := max d₁ d₂
      have hi : i ∈ interiorDepths n := by
        simp only [i]; rcases min_choice d₁ d₂ with h | h <;> rw [h] <;> assumption
      have hj : j ∈ interiorDepths n := by
        simp only [j]; rcases max_choice d₁ d₂ with h | h <;> rw [h] <;> assumption
      have hij : i < j := by simp only [i, j]; omega
      let φ := pairEmbed i j hi hj (ne_of_lt hij)
      -- s.1 (s.2.1) has sliceDepth 0, while a₁, a₂ are the other two coordinates!
      have hd0 : sliceDepth (s.1 s.2.1) = 0 := by
        rw [sliceDepth_eq_zero_iff]
        rcases s with ⟨pos, fax, fb⟩
        cases fb
        · exact Or.inl hext
        · exact Or.inr hext
      have hn0 : (0 : ℕ) ∉ interiorDepths n := by simp [mem_interiorDepths]
      have ha10 : a₁ ≠ s.2.1 := fun e => hn0 (hd0 ▸ e ▸ ha₁)
      have ha20 : a₂ ≠ s.2.1 := fun e => hn0 (hd0 ▸ e ▸ ha₂)
      have ha12 : a₁ ≠ a₂ := fun e => hne (e ▸ rfl)
      have hcoord : ∀ a : Fin 3, ∃ y : Fin 6, φ.toFun y = s.1 a := by
        intro a
        have hd_cases : sliceDepth (s.1 a) = 0 ∨ sliceDepth (s.1 a) = i ∨
            sliceDepth (s.1 a) = j := by
          have : a = s.2.1 ∨ a = a₁ ∨ a = a₂ := by
            generalize s.2.1 = f0 at ha10 ha20 ⊢
            fin_cases a <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases f0 <;>
              simp at ha10 ha20 ha12 ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl hd0
          · simp only [i, j]; right; change d₁ = min d₁ d₂ ∨ d₁ = max d₁ d₂; omega
          · simp only [i, j]; right; change d₂ = min d₁ d₂ ∨ d₂ = max d₁ d₂; omega
        rcases hd_cases with h | h | h
        · rcases (sliceDepth_eq_zero_iff (s.1 a)).mp h with hv | hv
          · exact ⟨0, Fin.ext (by simp [φ, pairEmbed, hv])⟩
          · exact ⟨5, Fin.ext (by simp [φ, pairEmbed]; omega)⟩
        · rcases (sliceDepth_eq_iff (s.1 a) (mem_interiorDepths.mp hi).2).mp h
            with hv | hv
          · exact ⟨1, Fin.ext (by simp [φ, pairEmbed, hv])⟩
          · exact ⟨4, Fin.ext (by simp [φ, pairEmbed]; omega)⟩
        · rcases (sliceDepth_eq_iff (s.1 a) (mem_interiorDepths.mp hj).2).mp h
            with hv | hv
          · exact ⟨2, Fin.ext (by simp [φ, pairEmbed, hv])⟩
          · exact ⟨3, Fin.ext (by simp [φ, pairEmbed]; omega)⟩
      choose p₆ hp₆ using hcoord
      let s₆ : StickerPosition 6 := (p₆, s.2)
      have hlifts : liftSticker φ s₆ = s := Prod.ext (funext hp₆) rfl
      have hext6 : IsExterior s₆ := (liftSticker_isExterior φ s₆).mp (hlifts ▸ hext)
      have hd6_of : ∀ a : Fin 3, sliceDepth (s.1 a) = i → depth6 (p₆ a) = 1 := by
        intro a ha; have hpa := hp₆ a
        have hi' := mem_interiorDepths.mp hi; have hj' := mem_interiorDepths.mp hj
        generalize hy : p₆ a = y; rw [hy] at hpa; rw [← hpa] at ha
        fin_cases y <;> simp [φ, pairEmbed, sliceDepth, Fin.val_rev] at ha <;> first | rfl | omega
      have hd6_of2 : ∀ a : Fin 3, sliceDepth (s.1 a) = j → depth6 (p₆ a) = 2 := by
        intro a ha; have hpa := hp₆ a
        have hi' := mem_interiorDepths.mp hi; have hj' := mem_interiorDepths.mp hj
        generalize hy : p₆ a = y; rw [hy] at hpa; rw [← hpa] at ha
        fin_cases y <;> simp [φ, pairEmbed, sliceDepth, Fin.val_rev] at ha <;> first | rfl | omega
      have hex_d1 : ∃ a : Fin 3, depth6 (s₆.1 a) = 1 := by
        rcases min_choice d₁ d₂ with hm | hm
        · exact ⟨a₁, hd6_of a₁ hm.symm⟩
        · exact ⟨a₂, hd6_of a₂ hm.symm⟩
      have hex_d2 : ∃ a : Fin 3, depth6 (s₆.1 a) = 2 := by
        rcases max_choice d₁ d₂ with hm | hm
        · exact ⟨a₁, hd6_of2 a₁ hm.symm⟩
        · exact ⟨a₂, hd6_of2 a₂ hm.symm⟩
      rcases obliqueSticker_surj_depth12 s₆ hext6 hex_d1 hex_d2 with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨i, j, hi, hj, hij, false, x, hlifts.symm.trans (by rw [← hx])⟩
      · exact ⟨i, j, hi, hj, hij, true, x, hlifts.symm.trans (by rw [← hx])⟩

/-- After `exists_core_depth1_qt_solver`, the induced permutation on every oblique pair `(i, j)`
(`i < j` in `interiorDepths n`) belongs to `G0`! -/
private lemma induced_pair_in_G0 {n : ℕ} (ms : List (Move n))
    (hcore : ∀ s : StickerPosition n,
      (∀ a : Fin 3, sliceDepth (s.1 a) ∉ interiorDepths n) → wordPerm ms s = s)
    (hdep1 : ∀ k ∈ interiorDepths n, ∀ s : StickerPosition n,
      (∀ a : Fin 3, sliceDepth (s.1 a) ∈ interiorDepths n → sliceDepth (s.1 a) = k) →
      wordPerm ms s = s)
    (i j : ℕ) (hi : i ∈ interiorDepths n) (hj : j ∈ interiorDepths n) (hij : i < j) :
    ∃ g : G0, ∀ (ch : Bool) (x : ObliqueIdx),
      wordPerm ms (liftSticker (pairEmbed i j hi hj (ne_of_lt hij)) (obliqueSticker ch x)) =
        liftSticker (pairEmbed i j hi hj (ne_of_lt hij))
          (obliqueSticker ch ((if ch then g.1.2 else g.1.1) x)) := by
  classical
  let φ := pairEmbed i j hi hj (ne_of_lt hij)
  let ms₆ := ms.flatMap (projMove φ)
  have hi' := mem_interiorDepths.mp hi
  have hj' := mem_interiorDepths.mp hj
  have hd_map : ∀ y : Fin 6,
      (depth6 y = 0 → sliceDepth (φ.toFun y) = 0) ∧
      (depth6 y = 1 → sliceDepth (φ.toFun y) = i) ∧
      (depth6 y = 2 → sliceDepth (φ.toFun y) = j) := by
    intro y; fin_cases y <;> simp [depth6, φ, pairEmbed, sliceDepth, Fin.val_rev] <;> omega
  have hfix6 : ∀ (s₆ : StickerPosition 6),
      wordPerm ms (liftSticker φ s₆) = liftSticker φ s₆ → wordPerm ms₆ s₆ = s₆ := fun s₆ h =>
    liftSticker_injective φ ((wordPerm_projMove φ ms s₆).symm.trans h)
  have hn0 : (0 : ℕ) ∉ interiorDepths n := by simp [mem_interiorDepths]
  have hmem : pairPermOfWord6 ms₆ ∈ evenPairSubgroup := by
    refine pairPermOfWord6_mem_G0 ms₆ ?_ ?_ ?_
    · intro p hp
      rw [hfix6 (p, (0, false)) (hcore _ fun a => by
        change sliceDepth (φ.toFun (p a)) ∉ _; rw [(hd_map (p a)).1 (hp a)]; exact hn0)]
    · intro p ⟨b, hb1, hb2, hb3⟩
      rw [hfix6 (p, (0, false)) (hdep1 i hi _ fun a ha => by
        change sliceDepth (φ.toFun (p a)) ∈ _ at ha
        change sliceDepth (φ.toFun (p a)) = _
        rcases fin3_trichotomy b a with ha' | rfl | rfl
        · rw [ha']; exact (hd_map (p b)).2.1 hb1
        · exact False.elim (hn0 ((hd_map _).1 hb2 ▸ ha))
        · exact False.elim (hn0 ((hd_map _).1 hb3 ▸ ha)))]
    · intro p ⟨b, hb1, hb2, hb3⟩
      rw [hfix6 (p, (0, false)) (hdep1 j hj _ fun a ha => by
        change sliceDepth (φ.toFun (p a)) ∈ _ at ha
        change sliceDepth (φ.toFun (p a)) = _
        rcases fin3_trichotomy b a with ha' | rfl | rfl
        · rw [ha']; exact (hd_map (p b)).2.2 hb1
        · exact False.elim (hn0 ((hd_map _).1 hb2 ▸ ha))
        · exact False.elim (hn0 ((hd_map _).1 hb3 ▸ ha)))]
  refine ⟨⟨pairPermOfWord6 ms₆, hmem⟩, fun ch x => ?_⟩
  rw [wordPerm_projMove, wordPerm6_obliqueSticker]

private lemma quarterTurnDiameter_asymptotic_upper :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (quarterTurnDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2 <
        Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4 + ε := by
  intro ε hε
  rcases exists_core_depth1_qt_solver with ⟨Clin, hClin⟩
  let X := BalancedCol × BalancedCol
  have hX2 : 2 ≤ Fintype.card X := by
    rw [Fintype.card_prod]; have := card_balancedCol_ge_two; nlinarith
  let actX : G0 → X → X := fun g c => (permActBal g.1.1 c.1, permActBal g.1.2 c.2)
  have hlogX : Real.log (Fintype.card X : ℝ) / 8 =
      Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4 := by
    rw [Fintype.card_prod, Nat.cast_mul, ← sq, Real.log_pow, card_balancedCol_real]; push_cast; ring
  rcases full_oblique_qt_solver hX2 actX
    (fun ⟨c₁, c₂⟩ => Prod.ext (permActBal_one c₁) (permActBal_one c₂))
    (fun g h ⟨c₁, c₂⟩ => Prod.ext (permActBal_mul _ _ c₁) (permActBal_mul _ _ c₂))
    (fun ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ => by
      rcases exists_even_perm_of_balanced c₁ with ⟨σ₁, hs₁, rfl⟩
      rcases exists_even_perm_of_balanced d₁ with ⟨τ₁, ht₁, rfl⟩
      rcases exists_even_perm_of_balanced c₂ with ⟨σ₂, hs₂, rfl⟩
      rcases exists_even_perm_of_balanced d₂ with ⟨τ₂, ht₂, rfl⟩
      refine ⟨⟨(τ₁ * σ₁⁻¹, τ₂ * σ₂⁻¹), by simp [map_mul, ht₁, hs₁],
        by simp [map_mul, ht₂, hs₂]⟩, ?_⟩
      ext1 <;> simp [actX, ← permActBal_mul])
    (solvedBal, solvedBal) (ε / 3) (by linarith) with ⟨N₁, hN₁⟩
  -- Choose N >= max 6 N₁ and big enough so (Clin * n + 1) * log n / n^2 < ε / 3!
  rcases eventually_log_pow_le_exp 1 1 (3 * ((Clin : ℝ) + 2) / ε) zero_lt_one (by positivity) with
    ⟨N₂, hN₂⟩
  refine ⟨max 6 (max N₁ N₂), fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let B : ℕ := Clin * n +
    ⌊(Real.log (Fintype.card X : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 / Real.log (n : ℝ)⌋₊
  have hqtd : quarterTurnDiameter n ≤ B := by
    refine diameter_le_of_qt_bound B fun ms => ?_
    rcases hClin n hn6 ms with ⟨sol₁, hqt₁, hlen₁, hcore, hdep1⟩
    let ms₁ := ms ++ sol₁
    have hgpair := fun i j hi hj hij => induced_pair_in_G0 ms₁ hcore hdep1 i j hi hj hij
    let target : (i j : ℕ) → i ∈ interiorDepths n → j ∈ interiorDepths n → i < j → X :=
      fun i j hi hj hij =>
        let g := Classical.choose (hgpair i j hi hj hij)
        actX g⁻¹ (solvedBal, solvedBal)
    rcases hN₁ n hn1 target with ⟨sol₂, hqt₂, hlen₂, hout₂, hin₂⟩
    have hlen₂_nat : sol₂.length ≤
        ⌊(Real.log (Fintype.card X : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 / Real.log (n : ℝ)⌋₊ :=
      Nat.le_floor hlen₂
    refine ⟨sol₁ ++ sol₂, fun m hm => ?_, ?_, Equiv.refl Face, fun s => ?_⟩
    · rcases List.mem_append.mp hm with h | h <;> [exact hqt₁ m h; exact hqt₂ m h]
    · rw [List.length_append]; dsimp [B]; omega
    · simp only [foldl_applyMove, Function.comp_apply]
      have hcomp : wordPerm ms (wordPerm (sol₁ ++ sol₂) s) = wordPerm ms₁ (wordPerm sol₂ s) := by
        simp [ms₁, wordPerm_append]
      rw [hcomp]
      by_cases hext : IsExterior s
      · have hext' : IsExterior (wordPerm ms₁ (wordPerm sol₂ s)) := by
          rwa [isExterior_wordPerm, isExterior_wordPerm]
        rw [solvedColoring_eq, if_pos hext', solvedColoring_eq, if_pos hext]
        simp only [Option.map_some, Equiv.refl_apply, Option.some.injEq]
        rcases exterior_sticker_trichotomy s hext with h0 | ⟨k, hk, h1⟩ |
          ⟨i, j, hi, hj, hij, ch, x, rfl⟩
        · rw [hout₂ s (fun i hi _ _ _ ⟨⟨a, ha⟩, _⟩ => h0 a (ha ▸ hi)), hcore s h0]
        · rw [hout₂ s (fun i hi j hj hij ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ =>
            (ne_of_lt hij) ((ha₁.symm.trans (h1 a₁ (ha₁.symm ▸ hi))).trans
              ((h1 a₂ (ha₂.symm ▸ hj)).symm.trans ha₂))),
            hdep1 k hk s h1]
        · rcases hin₂ i j hi hj hij with ⟨g₂, hg₂, hg₂_act⟩
          let g₁ := Classical.choose (hgpair i j hi hj hij)
          have hg₁_act := Classical.choose_spec (hgpair i j hi hj hij)
          rw [hg₂_act ch x, hg₁_act ch]
          have hbal : actX (g₁ * g₂) (solvedBal, solvedBal) = (solvedBal, solvedBal) := by
            have hact : actX (g₁ * g₂) (solvedBal, solvedBal) =
                actX g₁ (actX g₂ (solvedBal, solvedBal)) :=
              Prod.ext (permActBal_mul _ _ solvedBal) (permActBal_mul _ _ solvedBal)
            have h12 : g₁ * g₁⁻¹ = 1 := mul_inv_cancel g₁
            have h1l : g₁.1.1 * g₁⁻¹.1.1 = 1 := congrArg (fun u : G0 => u.1.1) h12
            have h1r : g₁.1.2 * g₁⁻¹.1.2 = 1 := congrArg (fun u : G0 => u.1.2) h12
            rw [hact, hg₂]
            refine Prod.ext ?_ ?_
            · change permActBal g₁.1.1 (permActBal g₁⁻¹.1.1 solvedBal) = solvedBal
              rw [← permActBal_mul, h1l, permActBal_one]
            · change permActBal g₁.1.2 (permActBal g₁⁻¹.1.2 solvedBal) = solvedBal
              rw [← permActBal_mul, h1r, permActBal_one]
          cases ch
          · have h1 := congrFun (congrArg Subtype.val (congrArg Prod.fst hbal))
              (g₁.1.1 (g₂.1.1 x))
            have h1' : x.1 = (g₁.1.1 (g₂.1.1 x)).1 := by
              simpa [actX, permActBal, solvedBal] using h1
            exact h1'.symm
          · have h2 := congrFun (congrArg Subtype.val (congrArg Prod.snd hbal))
              (g₁.1.2 (g₂.1.2 x))
            have h2' : x.1 = (g₁.1.2 (g₂.1.2 x)).1 := by
              simpa [actX, permActBal, solvedBal] using h2
            exact h2'.symm
      · have hext' : ¬ IsExterior (wordPerm ms₁ (wordPerm sol₂ s)) := by
          rwa [isExterior_wordPerm, isExterior_wordPerm]
        simp [solvedColoring_eq, hext, hext']
  have hB_ub : (B : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
      (Clin : ℝ) * Real.log (n : ℝ) / (n : ℝ) +
        (Real.log (Fintype.card X : ℝ) / 8 + ε / 3) := by
    have hfl : (⌊(Real.log (Fintype.card X : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 /
        Real.log (n : ℝ)⌋₊ : ℝ) ≤
        (Real.log (Fintype.card X : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
      Nat.floor_le (by
        have : 0 < Real.log (Fintype.card X : ℝ) := Real.log_pos (by exact_mod_cast hX2)
        positivity)
    dsimp only [B]; rw [Nat.cast_add, Nat.cast_mul, add_mul, add_div]
    have h1 : (Clin : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 =
        (Clin : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by field_simp [ne_of_gt hnpos]
    have h2 : (⌊(Real.log (Fintype.card X : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 /
        Real.log (n : ℝ)⌋₊ : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
        Real.log (Fintype.card X : ℝ) / 8 + ε / 3 := by
      calc _ ≤ ((Real.log (Fintype.card X : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) *
              Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfl (le_of_lt hlogn)) (by positivity)
        _ = _ := by field_simp [ne_of_gt hlogn, ne_of_gt hnpos]
    rw [h1]; exact add_le_add_right h2 _
  have hlin_small : (Clin : ℝ) * Real.log (n : ℝ) / (n : ℝ) < ε / 2 := by
    have h := hN₂ n hn2; rw [pow_one, one_mul, Real.exp_log hnpos] at h
    rw [div_lt_iff₀ hnpos]
    have := mul_le_mul_of_nonneg_left h (le_of_lt hε)
    rw [show ε * (3 * ((Clin : ℝ) + 2) / ε * Real.log (n : ℝ)) =
      3 * ((Clin : ℝ) + 2) * Real.log (n : ℝ) by field_simp [ne_of_gt hε]] at this
    have : 0 ≤ (Clin : ℝ) * Real.log (n : ℝ) := by positivity
    linarith
  have hle : (quarterTurnDiameter n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
      (B : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hqtd) (le_of_lt hlogn)) (by positivity)
  rw [← hlogX]; linarith

private lemma supercubeQTDiameter_asymptotic_upper :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (supercubeQTDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2 <
        Real.log ((Nat.factorial 24 : ℝ) / 2) / 4 + ε := by
  intro ε hε
  rcases exists_core_depth1_qt_solver with ⟨Clin, hClin⟩
  have hG0_2 : 2 ≤ Fintype.card G0 := by
    have h24 : 4 ≤ Nat.factorial 24 := by
      calc 4 ≤ Nat.factorial 4 := by norm_num
        _ ≤ Nat.factorial 24 := Nat.factorial_le (by norm_num)
    rw [card_G0]; have : 2 ≤ Nat.factorial 24 / 2 := by omega
    nlinarith
  have hlogG0 : Real.log (Fintype.card G0 : ℝ) / 8 =
      Real.log ((Nat.factorial 24 : ℝ) / 2) / 4 := by
    rw [card_G0_real, Real.log_pow]; push_cast; ring
  rcases full_oblique_qt_solver hG0_2 (· * ·) (fun x => one_mul x)
    (fun g h x => mul_assoc g h x) (fun x y => ⟨y * x⁻¹, by group⟩) (1 : G0)
    (ε / 3) (by linarith) with ⟨N₁, hN₁⟩
  rcases eventually_log_pow_le_exp 1 1 (3 * ((Clin : ℝ) + 2) / ε) zero_lt_one (by positivity) with
    ⟨N₂, hN₂⟩
  refine ⟨max 6 (max N₁ N₂), fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let B : ℕ := Clin * n +
    ⌊(Real.log (Fintype.card G0 : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 / Real.log (n : ℝ)⌋₊
  have hsqtd : supercubeQTDiameter n ≤ B := by
    refine supercubeQTDiameter_le_of_bound B fun ms => ?_
    rcases hClin n hn6 ms with ⟨sol₁, hqt₁, hlen₁, hcore, hdep1⟩
    let ms₁ := ms ++ sol₁
    have hgpair := fun i j hi hj hij => induced_pair_in_G0 ms₁ hcore hdep1 i j hi hj hij
    let target : (i j : ℕ) → i ∈ interiorDepths n → j ∈ interiorDepths n → i < j → G0 :=
      fun i j hi hj hij => (Classical.choose (hgpair i j hi hj hij))⁻¹
    rcases hN₁ n hn1 target with ⟨sol₂, hqt₂, hlen₂, hout₂, hin₂⟩
    have hlen₂_nat := Nat.le_floor hlen₂
    refine ⟨sol₁ ++ sol₂, fun m hm => ?_, ?_, fun s hext => ?_⟩
    · rcases List.mem_append.mp hm with h | h <;> [exact hqt₁ m h; exact hqt₂ m h]
    · rw [List.length_append]; dsimp [B]; omega
    · simp only [foldl_applyPermMove, Function.comp_apply, id_eq]
      have hcomp : wordPerm ms (wordPerm (sol₁ ++ sol₂) s) = wordPerm ms₁ (wordPerm sol₂ s) := by
        simp [ms₁, wordPerm_append]
      rw [hcomp]
      rcases exterior_sticker_trichotomy s hext with h0 | ⟨k, hk, h1⟩ |
        ⟨i, j, hi, hj, hij, ch, x, rfl⟩
      · rw [hout₂ s (fun i hi _ _ _ ⟨⟨a, ha⟩, _⟩ => h0 a (ha ▸ hi)), hcore s h0]
      · rw [hout₂ s (fun i hi j hj hij ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ =>
          (ne_of_lt hij) ((ha₁.symm.trans (h1 a₁ (ha₁.symm ▸ hi))).trans
            ((h1 a₂ (ha₂.symm ▸ hj)).symm.trans ha₂))),
          hdep1 k hk s h1]
      · rcases hin₂ i j hi hj hij with ⟨g₂, hg₂, hg₂_act⟩
        rw [mul_one] at hg₂
        let g₁ := Classical.choose (hgpair i j hi hj hij)
        have hg₁_act := Classical.choose_spec (hgpair i j hi hj hij)
        rw [hg₂_act ch x, hg₁_act ch]
        have h12 : g₁ * g₂ = 1 := by rw [hg₂]; exact mul_inv_cancel g₁
        cases ch
        · have hx : g₁.1.1 (g₂.1.1 x) = x :=
            Equiv.Perm.ext_iff.mp (congrArg (fun u : G0 => u.1.1) h12) x
          exact congrArg (liftSticker _) (congrArg (obliqueSticker false) hx)
        · have hx : g₁.1.2 (g₂.1.2 x) = x :=
            Equiv.Perm.ext_iff.mp (congrArg (fun u : G0 => u.1.2) h12) x
          exact congrArg (liftSticker _) (congrArg (obliqueSticker true) hx)
  have hfl : (⌊(Real.log (Fintype.card G0 : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 /
      Real.log (n : ℝ)⌋₊ : ℝ) ≤
      (Real.log (Fintype.card G0 : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 / Real.log (n : ℝ) :=
    Nat.floor_le (by
      have : 0 < Real.log (Fintype.card G0 : ℝ) := Real.log_pos (by exact_mod_cast hG0_2)
      positivity)
  have hB_ub : (B : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
      (Clin : ℝ) * Real.log (n : ℝ) / (n : ℝ) +
        (Real.log (Fintype.card G0 : ℝ) / 8 + ε / 3) := by
    dsimp only [B]; rw [Nat.cast_add, Nat.cast_mul, add_mul, add_div]
    have h1 : (Clin : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 =
        (Clin : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by field_simp [ne_of_gt hnpos]
    have h2 : (⌊(Real.log (Fintype.card G0 : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 /
        Real.log (n : ℝ)⌋₊ : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
        Real.log (Fintype.card G0 : ℝ) / 8 + ε / 3 := by
      calc _ ≤ ((Real.log (Fintype.card G0 : ℝ) / 8 + ε / 3) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) *
              Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfl (le_of_lt hlogn)) (by positivity)
        _ = _ := by field_simp [ne_of_gt hlogn, ne_of_gt hnpos]
    rw [h1]; exact add_le_add_right h2 _
  have hlin_small : (Clin : ℝ) * Real.log (n : ℝ) / (n : ℝ) < ε / 2 := by
    have h := hN₂ n hn2; rw [pow_one, one_mul, Real.exp_log hnpos] at h
    rw [div_lt_iff₀ hnpos]
    have := mul_le_mul_of_nonneg_left h (le_of_lt hε)
    rw [show ε * (3 * ((Clin : ℝ) + 2) / ε * Real.log (n : ℝ)) =
      3 * ((Clin : ℝ) + 2) * Real.log (n : ℝ) by field_simp [ne_of_gt hε]] at this
    have : 0 ≤ (Clin : ℝ) * Real.log (n : ℝ) := by positivity
    linarith
  have hle : (supercubeQTDiameter n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
      (B : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsqtd) (le_of_lt hlogn)) (by positivity)
  rw [← hlogG0]; linarith

/-! ## Section 8. Main Asymptotic Theorems -/

private lemma diameter_le_qt (n : ℕ) : diameter n ≤ quarterTurnDiameter n := by
  refine diameter_le_quarterTurnDiameter n ?_
  rcases exists_qt_word_bound n with ⟨C, hC⟩
  refine ⟨C, fun ms => ?_⟩
  rcases hC (invWord ms) with ⟨sol, hqt, hlen, hperm⟩
  refine ⟨sol, hqt, hlen, Equiv.refl Face, fun s => ?_⟩
  simp only [foldl_applyMove, Function.comp_apply, hperm, wordPerm_invWord,
    perm_apply_inv]
  cases solvedColoring n s <;> rfl

private lemma tendsto_of_sandwich (f : ℕ → ℕ) (L : ℝ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      L - ε < (f n : ℝ) * Real.log n / (n : ℝ) ^ 2)
    (hhigh : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (f n : ℝ) * Real.log n / (n : ℝ) ^ 2 < L + ε) :
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hlow ε hε with ⟨N₁, hN₁⟩
  rcases hhigh ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Exact asymptotic diameter of the `n x n x n` Rubik's cube in the quarter-turn slice metric**
(cf. OEIS A256573): `quarterTurnDiameter n * log n / n^2 -> log(24! / 4!^6) / 4`. -/
theorem quarterTurnDiameter_asymptotic :
    Filter.Tendsto (fun n : ℕ => (quarterTurnDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4)) := by
  refine tendsto_of_sandwich quarterTurnDiameter _ ?_ quarterTurnDiameter_asymptotic_upper
  intro ε hε
  rcases asymptotic_lower_from_card diameter (Fintype.card BalancedCol) 720
    card_balancedCol_ge_two (by norm_num) diameter_card_ineq ε hε with ⟨N, hN⟩
  refine ⟨max 2 N, fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_right _ _) hn)
  rw [card_balancedCol_real] at h1
  have hln : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg
      (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_left _ _) hn))
  exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast diameter_le_qt n) hln) (by positivity))

/-- **Exact asymptotic diameter (God's number) of the `n x n x n` Rubik's cube in the half-turn
slice metric** (OEIS A257401, resolving Whitmore's 2021 conjecture and the leading-constant
problem of Demaine, Demaine, Eisenstat, Lubiw, and Winslow, 2011):
`diameter n * log n / n^2 -> log(24! / 4!^6) / 4`. -/
theorem oeis_a257401 :
    Filter.Tendsto (fun n : ℕ => (diameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4)) := by
  refine tendsto_of_sandwich diameter _ ?_ ?_
  · intro ε hε
    rcases asymptotic_lower_from_card diameter (Fintype.card BalancedCol) 720
      card_balancedCol_ge_two (by norm_num) diameter_card_ineq ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => by simpa only [card_balancedCol_real] using hN n hn⟩
  · intro ε hε
    rcases quarterTurnDiameter_asymptotic_upper ε hε with ⟨N, hN⟩
    refine ⟨max 2 N, fun n hn => ?_⟩
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg
      (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_left _ _) hn))
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast diameter_le_qt n) hln) (by positivity))
      (hN n (le_trans (le_max_right _ _) hn))

/-- **Asymptotic equivalence of the quarter-turn and half-turn slice metrics** on the
`n x n x n` Rubik's cube: `quarterTurnDiameter n / diameter n -> 1` as `n -> ∞`. -/
theorem quarterTurnDiameter_div_diameter_tendsto_one :
    Filter.Tendsto (fun n : ℕ => (quarterTurnDiameter n : ℝ) / (diameter n : ℝ))
      Filter.atTop (nhds 1) := by
  let c : ℝ := Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4
  have hc_pos : 0 < c := by
    dsimp [c]; rw [← card_balancedCol_real]
    exact div_pos (Real.log_pos (by exact_mod_cast card_balancedCol_ge_two)) (by norm_num)
  have hdiv : Filter.Tendsto
      (fun n : ℕ => ((quarterTurnDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2) /
        ((diameter n : ℝ) * Real.log n / (n : ℝ) ^ 2))
      Filter.atTop (nhds (c / c)) :=
    quarterTurnDiameter_asymptotic.div oeis_a257401 (ne_of_gt hc_pos)
  rw [div_self (ne_of_gt hc_pos)] at hdiv
  refine hdiv.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ici 2, Filter.mem_atTop 2, fun n (hn : 2 ≤ n) => ?_⟩
  have hln : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hn2 : ((n : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (by positivity)
  field_simp [hln, hn2]

/-- **Exact asymptotic Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group
(supercube) in the half-turn slice metric**:
`supercubeDiameter n * log n / n^2 -> log(24! / 2) / 4`. -/
theorem supercubeDiameter_asymptotic :
    Filter.Tendsto (fun n : ℕ => (supercubeDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / 2) / 4)) := by
  have h24_2 : 2 ≤ Nat.factorial 24 / 2 := by
    have : 4 ≤ Nat.factorial 24 := le_trans (by norm_num) (Nat.factorial_le (by norm_num : 4 ≤ 24))
    omega
  have hcast : ((Nat.factorial 24 / 2 : ℕ) : ℝ) = (Nat.factorial 24 : ℝ) / 2 := by
    have hev : 2 * (Nat.factorial 24 / 2) = Nat.factorial 24 :=
      Nat.mul_div_cancel' ⟨12 * Nat.factorial 23, by rw [Nat.factorial_succ 23]; ring⟩
    rw [eq_div_iff (by norm_num)]
    have hr : (2 : ℝ) * ((Nat.factorial 24 / 2 : ℕ) : ℝ) = (Nat.factorial 24 : ℝ) := by
      exact_mod_cast hev
    linarith
  refine tendsto_of_sandwich supercubeDiameter _ ?_ ?_
  · intro ε hε
    rcases asymptotic_lower_from_card supercubeDiameter (Nat.factorial 24 / 2) 1
      h24_2 le_rfl supercubeDiameter_card_ineq ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => by simpa only [hcast] using hN n hn⟩
  · intro ε hε
    rcases supercubeQTDiameter_asymptotic_upper ε hε with ⟨N, hN⟩
    refine ⟨max 2 N, fun n hn => ?_⟩
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg
      (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_left _ _) hn))
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast supercubeDiameter_le_supercubeQTDiameter n) hln) (by positivity))
      (hN n (le_trans (le_max_right _ _) hn))

/-- **Exact asymptotic Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group
(supercube) in the quarter-turn slice metric**:
`supercubeQTDiameter n * log n / n^2 -> log(24! / 2) / 4`. -/
theorem supercubeQTDiameter_asymptotic :
    Filter.Tendsto (fun n : ℕ => (supercubeQTDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / 2) / 4)) := by
  have h24_2 : 2 ≤ Nat.factorial 24 / 2 := by
    have : 4 ≤ Nat.factorial 24 := le_trans (by norm_num) (Nat.factorial_le (by norm_num : 4 ≤ 24))
    omega
  have hcast : ((Nat.factorial 24 / 2 : ℕ) : ℝ) = (Nat.factorial 24 : ℝ) / 2 := by
    have hev : 2 * (Nat.factorial 24 / 2) = Nat.factorial 24 :=
      Nat.mul_div_cancel' ⟨12 * Nat.factorial 23, by rw [Nat.factorial_succ 23]; ring⟩
    rw [eq_div_iff (by norm_num)]
    have hr : (2 : ℝ) * ((Nat.factorial 24 / 2 : ℕ) : ℝ) = (Nat.factorial 24 : ℝ) := by
      exact_mod_cast hev
    linarith
  refine tendsto_of_sandwich supercubeQTDiameter _ ?_ supercubeQTDiameter_asymptotic_upper
  intro ε hε
  rcases asymptotic_lower_from_card supercubeDiameter (Nat.factorial 24 / 2) 1
    h24_2 le_rfl supercubeDiameter_card_ineq ε hε with ⟨N, hN⟩
  refine ⟨max 2 N, fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_right _ _) hn)
  rw [hcast] at h1
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg
    (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_left _ _) hn))
  exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (by exact_mod_cast supercubeDiameter_le_supercubeQTDiameter n) hln) (by positivity))

end OeisA257401

theorem OMA.solution : type_of% @OMA.S_oeis_a257401.main := by
  have heq : OMA.S_oeis_a257401.diameter = OeisA257401.diameter := by
    funext n
    let e : OMA.S_oeis_a257401.Move n ≃ OeisA257401.Move n :=
      { toFun := fun m => ⟨m.axis, m.layer, m.turns⟩
        invFun := fun m => ⟨m.axis, m.layer, m.turns⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hfold : ∀ (st : OMA.S_oeis_a257401.Coloring n)
        (ms : List (OMA.S_oeis_a257401.Move n)),
        ms.foldl OMA.S_oeis_a257401.applyMove st =
          (ms.map e).foldl OeisA257401.applyMove st := by
      intro st ms; induction ms generalizing st with
      | nil => rfl
      | cons m ms ih => exact ih _
    have hfold' : ∀ (st : OMA.S_oeis_a257401.Coloring n) (ms : List (OeisA257401.Move n)),
        ms.foldl OeisA257401.applyMove st =
          (ms.map e.symm).foldl OMA.S_oeis_a257401.applyMove st := by
      intro st ms; induction ms generalizing st with
      | nil => rfl
      | cons m ms ih => exact ih _
    have hsd : ∀ st : OMA.S_oeis_a257401.Coloring n,
        OMA.S_oeis_a257401.solveDistance st = OeisA257401.solveDistance st := fun st => by
      unfold OMA.S_oeis_a257401.solveDistance OeisA257401.solveDistance
      congr 1; ext d; constructor
      · rintro ⟨ms, rfl, hs⟩; exact ⟨ms.map e, List.length_map e, hfold st ms ▸ hs⟩
      · rintro ⟨ms, rfl, hs⟩; exact ⟨ms.map e.symm, List.length_map e.symm, hfold' st ms ▸ hs⟩
    unfold OMA.S_oeis_a257401.diameter OeisA257401.diameter
    congr 1; ext d; constructor
    · rintro ⟨ms, rfl⟩
      exact ⟨ms.map e,
        (hsd _).symm.trans (congrArg OMA.S_oeis_a257401.solveDistance (hfold _ ms).symm)⟩
    · rintro ⟨ms, rfl⟩
      exact ⟨ms.map e.symm,
        (hsd _).trans (congrArg OeisA257401.solveDistance (hfold' _ ms).symm)⟩
  simpa only [heq] using OeisA257401.oeis_a257401
