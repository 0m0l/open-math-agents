import OMAReductions.R_opg_a_game_on_an_n_x_n_grid_R1

/-!
# The first player wins on the 5 × 5 board

Step `opg-a-game-on-an-n-x-n-grid.R1.H1`.

The first player opens in the centre. Up to the symmetries of the board that fix the centre,
the second player has five replies. The strategy records the first player's moves in preorder.
Bit masks record the marks. If the opponent cannot win immediately, a single threat forces
a block and two threats force a win. The checker uses these facts to prune the search.
`check_sound` turns each successful check into a `FirstForcesWin` derivation, `play` assembles
the subtrees, and `ffw_map` carries wins across rotations and reflections.
-/

namespace OMA.GridGameH1

open OMA.S_opg_a_game_on_an_n_x_n_grid

/-- Index of a cell of the 5 × 5 board. -/
def idx (c : Cell 5) : ℕ := c.1.val * 5 + c.2.val

/-- The cell with index `i`. -/
def cellOf (i : ℕ) : Cell 5 :=
  (⟨i / 5 % 5, Nat.mod_lt _ (by decide)⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩)

theorem cellOf_idx : ∀ c : Cell 5, cellOf (idx c) = c := by decide

theorem idx_cellOf {i : ℕ} (h : i < 25) : idx (cellOf i) = i := by
  have key : ∀ j : Fin 25, idx (cellOf j.val) = j.val := by decide
  exact key ⟨i, h⟩

/-- The marks recorded by the bits of `m`. -/
def toFS (m : ℕ) : Finset (Cell 5) := Finset.univ.filter fun c => m.testBit (idx c) = true

theorem mem_toFS {m : ℕ} {c : Cell 5} : c ∈ toFS m ↔ m.testBit (idx c) = true := by
  simp [toFS]

theorem toFS_zero : toFS 0 = ∅ := by
  ext c; simp [mem_toFS]

theorem toFS_or {m i : ℕ} (hi : i < 25) : toFS (m ||| 2 ^ i) = insert (cellOf i) (toFS m) := by
  ext c
  rw [mem_toFS, Finset.mem_insert, mem_toFS, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by rw [h, cellOf_idx])
  · rintro (h | h)
    · exact Or.inr (by rw [h, idx_cellOf hi])
    · exact Or.inl h

/-- The 30 squares, as cell indices of their corners. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 5, 6), (0, 2, 10, 12), (0, 3, 15, 18), (0, 4, 20, 24), (1, 2, 6, 7), (1, 3, 11, 13), (1, 4, 16, 19), (2, 3, 7, 8), (2, 4, 12, 14), (3, 4, 8, 9), (5, 6, 10, 11), (5, 7, 15, 17), (5, 8, 20, 23), (6, 7, 11, 12), (6, 8, 16, 18), (6, 9, 21, 24), (7, 8, 12, 13), (7, 9, 17, 19), (8, 9, 13, 14), (10, 11, 15, 16), (10, 12, 20, 22), (11, 12, 16, 17), (11, 13, 21, 23), (12, 13, 17, 18), (12, 14, 22, 24), (13, 14, 18, 19), (15, 16, 20, 21), (16, 17, 21, 22), (17, 18, 22, 23), (18, 19, 23, 24)]

theorem quads_sound : ∀ q ∈ quads, ∃ x₁ x₂ y₁ y₂ : Fin 5, x₁ < x₂ ∧ y₁ < y₂ ∧
    x₂.val - x₁.val = y₂.val - y₁.val ∧ idx (x₁, y₁) = q.1 ∧ idx (x₁, y₂) = q.2.1 ∧
    idx (x₂, y₁) = q.2.2.1 ∧ idx (x₂, y₂) = q.2.2.2 := by
  unfold quads idx; decide

theorem quads_complete : ∀ x₁ x₂ y₁ y₂ : Fin 5, x₁ < x₂ → y₁ < y₂ →
    x₂.val - x₁.val = y₂.val - y₁.val →
    (idx (x₁, y₁), idx (x₁, y₂), idx (x₂, y₁), idx (x₂, y₂)) ∈ quads := by
  unfold quads idx; decide

/-- Whether the marks `m` contain a square. -/
def sqB (m : ℕ) : Bool :=
  quads.any fun q => m.testBit q.1 && m.testBit q.2.1 && m.testBit q.2.2.1 && m.testBit q.2.2.2

theorem sqB_iff (m : ℕ) : sqB m = true ↔ HasSquare (toFS m) := by
  constructor
  · intro h
    obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp h
    obtain ⟨x₁, x₂, y₁, y₂, h1, h2, h3, e1, e2, e3, e4⟩ := quads_sound q hq
    simp only [Bool.and_eq_true] at hb
    exact ⟨x₁, x₂, y₁, y₂, h1, h2, h3, mem_toFS.2 (e1 ▸ hb.1.1.1), mem_toFS.2 (e2 ▸ hb.1.1.2),
      mem_toFS.2 (e3 ▸ hb.1.2), mem_toFS.2 (e4 ▸ hb.2)⟩
  · rintro ⟨x₁, x₂, y₁, y₂, h1, h2, h3, m1, m2, m3, m4⟩
    refine List.any_eq_true.mpr ⟨_, quads_complete _ _ _ _ h1 h2 h3, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨mem_toFS.1 m1, mem_toFS.1 m2⟩, mem_toFS.1 m3⟩, mem_toFS.1 m4⟩

theorem not_sq {m : ℕ} (h : sqB m = false) : ¬ HasSquare (toFS m) := by
  rw [← sqB_iff, h]; decide

/-- Cell `i` is on the board and unmarked. -/
def free (f s i : ℕ) : Bool := decide (i < 25) && !f.testBit i && !s.testBit i

theorem unocc_of_free {f s i : ℕ} (h : free f s i = true) :
    i < 25 ∧ Unoccupied (cellOf i) (toFS f) (toFS s) := by
  simp only [free, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hi, hf⟩, hs⟩ := h
  refine ⟨hi, ?_, ?_⟩ <;> rw [mem_toFS, idx_cellOf hi] <;> simp [hf, hs]

theorem free_of_unocc {f s : ℕ} {c : Cell 5} (h : Unoccupied c (toFS f) (toFS s)) :
    free f s (idx c) = true := by
  obtain ⟨hf, hs⟩ := h
  rw [mem_toFS] at hf hs
  have hlt : idx c < 25 := by
    have key : ∀ c : Cell 5, idx c < 25 := by decide
    exact key c
  simp [free, hlt, hf, hs]

/-- A cell completing a square for the first player, if a quick scan finds one. -/
def threat (f : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Option ℕ :=
  let a := f.testBit q.1
  let b := f.testBit q.2.1
  let c := f.testBit q.2.2.1
  let d := f.testBit q.2.2.2
  if a then
    if b then
      if c then (if d then none else some q.2.2.2)
      else if d then some q.2.2.1 else none
    else if c && d then some q.2.1 else none
  else if b && c && d then some q.1 else none

/-- Replies that would complete a square. The list depends only on one
player's marks, so the same computation serves for every reply to a move. -/
def wins (s : ℕ) := quads.filterMap (threat s)

theorem distinct_corners : ∀ q ∈ quads, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧
    q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
  unfold quads
  decide

theorem safe_reply {s d : ℕ} (hs : sqB s = false) (hd : d ∉ wins s) :
    sqB (s ||| 2 ^ d) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp bad
  have hn : ¬(s.testBit q.1 && s.testBit q.2.1 && s.testBit q.2.2.1 &&
      s.testBit q.2.2.2) = true := by
    intro hc
    have he : sqB s = true := List.any_eq_true.mpr ⟨q, hq, hc⟩
    simp [hs] at he
  apply hd
  refine List.mem_filterMap.mpr ⟨q, hq, ?_⟩
  have hdist := distinct_corners q hq
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hn hb
  unfold threat
  grind

theorem win_sound {g d : ℕ} (h : d ∈ wins g) : sqB (g ||| 2 ^ d) = true := by
  obtain ⟨q, hq, hd⟩ := List.mem_filterMap.mp h
  refine List.any_eq_true.mpr ⟨q, hq, ?_⟩
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  unfold threat at hd
  grind

/-- With an immediate threat, only the blocking reply needs a continuation.
If there is another distinct threat, that reply loses immediately too. -/
theorem threat_sound {g s a : ℕ} {rest : List ℕ}
    (he : (wins g).filter (free g s) = a :: rest) (hn : (wins s).any (free g s) = false)
    (hg : sqB g = false) (hs : sqB s = false)
    (cont : (rest.any fun b => a != b) = true ∨
       FirstForcesWin 5 true (toFS g) (toFS (s ||| 2 ^ a))) :
    FirstForcesWin 5 false (toFS g) (toFS s) := by
  obtain ⟨hwa, hsa⟩ := List.mem_filter.mp (show a ∈ (wins g).filter (free g s) by rw [he]; simp)
  refine .secondMove (not_sq hg) (not_sq hs) ⟨_, (unocc_of_free hsa).2⟩ ?_
  intro cell hc
  have hd := free_of_unocc hc
  have hlt := (unocc_of_free hd).1
  have hsafe : idx cell ∉ wins s := by
    intro bad
    have ht : (wins s).any (free g s) = true := List.any_eq_true.mpr ⟨_, bad, hd⟩
    simp [ht] at hn
  have hss := safe_reply hs hsafe
  rw [← cellOf_idx cell, ← toFS_or hlt]
  have close : ∀ c, free g s c = true → c ≠ idx cell → sqB (g ||| 2 ^ c) = true →
      FirstForcesWin 5 true (toFS g) (toFS (s ||| 2 ^ idx cell)) := by
    intro c hcf hne hwin
    have hf' : free g (s ||| 2 ^ idx cell) c = true := by
      simpa [free, Nat.testBit_or, Nat.testBit_two_pow, hne, Ne.symm hne] using hcf
    obtain ⟨hi, hu⟩ := unocc_of_free hf'
    refine .firstMove (not_sq hg) (not_sq hss) hu ?_
    rw [← toFS_or hi]
    exact .won ((sqB_iff _).mp hwin) (not_sq hss)
  by_cases h : a = idx cell
  · rcases cont with hdbl | hcont
    · obtain ⟨b, hbr, hab⟩ := List.any_eq_true.mp hdbl
      obtain ⟨hwb, hsb⟩ := List.mem_filter.mp (show b ∈ (wins g).filter (free g s) by rw [he]; simp [hbr])
      exact close b hsb (by simpa [h, ne_comm] using hab) (win_sound hwb)
    · rwa [← h]
  · exact close a hsa h (win_sound hwa)

/-- One second-player reply, threading the certificate. -/
def reply (k : ℕ → List ℕ → Option (List ℕ)) (f s : ℕ) (acc : Option (List ℕ)) (d : ℕ) :
    Option (List ℕ) :=
  acc.bind fun cert =>
    if free f s d then (if d ∈ wins s then none else k (s ||| 2 ^ d) cert) else some cert

/-- Checks that the first player, to move at `(f, s)`, wins by the certificate. -/
def check : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | fuel + 1, f, s, cert =>
    match (wins f).filter (free f s) with
    | _ :: _ => some cert
    | [] =>
      match cert with
      | [] => none
      | c :: rest =>
        if free f s c then
          match (wins (f ||| 2 ^ c)).filter (free (f ||| 2 ^ c) s) with
          | a :: others =>
            if (wins s).any (free (f ||| 2 ^ c) s) then none
            else if others.any (fun b => a != b) then some rest
            else check fuel (f ||| 2 ^ c) (s ||| 2 ^ a) rest
          | [] =>
            if (List.range 25).any (free (f ||| 2 ^ c) s) then
              (List.range 25).foldl (reply (check fuel (f ||| 2 ^ c)) (f ||| 2 ^ c) s) (some rest)
            else none
        else none

theorem foldl_reply (k : ℕ → List ℕ → Option (List ℕ)) (f s : ℕ) :
    ∀ (l : List ℕ) (acc : Option (List ℕ)) (r : List ℕ), l.foldl (reply k f s) acc = some r →
      (∃ a, acc = some a) ∧ ∀ d ∈ l, free f s d = true →
        d ∉ wins s ∧ ∃ cert r', k (s ||| 2 ^ d) cert = some r' := by
  intro l
  induction l with
  | nil => intro acc r h; exact ⟨⟨r, h⟩, by simp⟩
  | cons d l ih =>
    intro acc r h
    obtain ⟨⟨a, ha⟩, hl⟩ := ih _ _ h
    obtain ⟨cert, rfl⟩ : ∃ cert, acc = some cert := by
      cases acc with
      | none => simp [reply] at ha
      | some cert => exact ⟨cert, rfl⟩
    refine ⟨⟨cert, rfl⟩, ?_⟩
    intro d' hd' hfree
    rcases List.mem_cons.mp hd' with rfl | hd'
    · simp only [reply, Option.bind_some, hfree, if_true] at ha
      split at ha
      · simp at ha
      · exact ⟨by assumption, cert, a, by simpa using ha⟩
    · exact hl d' hd' hfree

theorem check_sound : ∀ (fuel f s : ℕ) (cert r : List ℕ), check fuel f s cert = some r →
    sqB f = false → sqB s = false → FirstForcesWin 5 true (toFS f) (toFS s) := by
  intro fuel
  induction fuel with
  | zero => intro f s cert r h; simp [check] at h
  | succ fuel ih =>
    intro f s cert r h hf hs
    have hwin : ∀ c, free f s c = true → sqB (f ||| 2 ^ c) = true →
        FirstForcesWin 5 true (toFS f) (toFS s) := by
      intro c hc hsq
      obtain ⟨hi, hu⟩ := unocc_of_free hc
      refine FirstForcesWin.firstMove (not_sq hf) (not_sq hs) hu ?_
      rw [← toFS_or hi]
      exact FirstForcesWin.won ((sqB_iff _).1 hsq) (not_sq hs)
    unfold check at h
    split at h
    · rename_i c rest heq
      have hm : c ∈ (wins f).filter (free f s) := by rw [heq]; simp
      exact hwin c (List.mem_filter.mp hm).2 (win_sound (List.mem_filter.mp hm).1)
    · rename_i hnone
      split at h
      · simp at h
      · rename_i c rest
        split at h
        · rename_i hc
          obtain ⟨hi, hu⟩ := unocc_of_free hc
          have hf' : sqB (f ||| 2 ^ c) = false := by
            apply safe_reply hf
            intro hm
            have hin : c ∈ (wins f).filter (free f s) := List.mem_filter.mpr ⟨hm, hc⟩
            simp [hnone] at hin
          refine FirstForcesWin.firstMove (not_sq hf) (not_sq hs) hu ?_
          rw [← toFS_or hi]
          split at h
          · rename_i a others he
            split at h
            · contradiction
            rename_i hn
            refine threat_sound he (by simpa using hn) hf' hs ?_
            split at h
            · exact Or.inl (by assumption)
            · have ha : free (f ||| 2 ^ c) s a = true :=
                (List.mem_filter.mp (show a ∈ (wins (f ||| 2 ^ c)).filter (free (f ||| 2 ^ c) s) by rw [he]; simp)).2
              right
              exact ih _ _ _ _ h hf' (safe_reply hs fun bad => hn (List.any_eq_true.mpr ⟨a, bad, ha⟩))
          split at h
          · rename_i hex
            refine FirstForcesWin.secondMove (not_sq hf') (not_sq hs) ?_ ?_
            · obtain ⟨d, -, hd⟩ := List.any_eq_true.mp hex
              exact ⟨_, (unocc_of_free hd).2⟩
            · intro cell hcell
              have hfr := free_of_unocc hcell
              have hlt : idx cell < 25 := by
                simp only [free, Bool.and_eq_true, decide_eq_true_eq] at hfr; exact hfr.1.1
              obtain ⟨-, hall⟩ := foldl_reply _ _ _ _ _ _ h
              obtain ⟨hsq', cert', r', hk⟩ := hall (idx cell) (List.mem_range.2 hlt) hfr
              have := ih _ _ _ _ hk hf' (safe_reply hs hsq')
              rwa [toFS_or hlt, cellOf_idx] at this
          · simp at h
        · simp at h

/-- Reads a chunk: base-32 digits, least significant first, below a leading 1. -/
def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n ≤ 1 then [] else n % 32 :: decode k (n / 32)

theorem toFS_pow {i : ℕ} (hi : i < 25) : toFS (2 ^ i) = insert (cellOf i) ∅ := by
  have h := toFS_or (m := 0) hi
  rwa [Nat.zero_or, toFS_zero] at h

/-- The centre. -/
def c12 : Cell 5 := cellOf 12

/-- After the opening at the centre and the reply `d`, the first player wins. -/
def P (d : Cell 5) : Prop := FirstForcesWin 5 true (insert c12 ∅) (insert d ∅)

/-- A position with the first player to move, represented by the two bit masks. -/
def W (f s : ℕ) : Prop := FirstForcesWin 5 true (toFS f) (toFS s)

/-- A small subtree is checked in a single kernel computation. -/
theorem leaf {f s : ℕ} (n : ℕ)
    (h : (check 12 f s (decode 801 n)).isSome = true)
    (hf : sqB f = false) (hs : sqB s = false) : W f s := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact check_sound 12 _ _ _ x hx hf hs

/-- A continuation for one of the opponent's 25 possible reply cells. -/
def After (g s d : ℕ) : Prop := free g s d = true → W g (s ||| 2 ^ d)

theorem blocked {g s d : ℕ} (h : free g s d = false) : After g s d := by
  simp [After, h]

theorem play {f s : ℕ} (c : ℕ) (hc : free f s c = true)
    (hf : sqB f = false) (hs : sqB s = false) (hg : sqB (f ||| 2 ^ c) = false)
    (hex : (List.range 25).any (free (f ||| 2 ^ c) s) = true)
    (h0 : After (f ||| 2 ^ c) s 0) (h1 : After (f ||| 2 ^ c) s 1)
    (h2 : After (f ||| 2 ^ c) s 2) (h3 : After (f ||| 2 ^ c) s 3)
    (h4 : After (f ||| 2 ^ c) s 4) (h5 : After (f ||| 2 ^ c) s 5)
    (h6 : After (f ||| 2 ^ c) s 6) (h7 : After (f ||| 2 ^ c) s 7)
    (h8 : After (f ||| 2 ^ c) s 8) (h9 : After (f ||| 2 ^ c) s 9)
    (h10 : After (f ||| 2 ^ c) s 10) (h11 : After (f ||| 2 ^ c) s 11)
    (h12 : After (f ||| 2 ^ c) s 12) (h13 : After (f ||| 2 ^ c) s 13)
    (h14 : After (f ||| 2 ^ c) s 14) (h15 : After (f ||| 2 ^ c) s 15)
    (h16 : After (f ||| 2 ^ c) s 16) (h17 : After (f ||| 2 ^ c) s 17)
    (h18 : After (f ||| 2 ^ c) s 18) (h19 : After (f ||| 2 ^ c) s 19)
    (h20 : After (f ||| 2 ^ c) s 20) (h21 : After (f ||| 2 ^ c) s 21)
    (h22 : After (f ||| 2 ^ c) s 22) (h23 : After (f ||| 2 ^ c) s 23)
    (h24 : After (f ||| 2 ^ c) s 24) : W f s := by
  obtain ⟨hi, hu⟩ := unocc_of_free hc
  refine FirstForcesWin.firstMove (not_sq hf) (not_sq hs) hu ?_
  rw [← toFS_or hi]
  refine FirstForcesWin.secondMove (not_sq hg) (not_sq hs) ?_ ?_
  · obtain ⟨d, -, hd⟩ := List.any_eq_true.mp hex
    exact ⟨_, (unocc_of_free hd).2⟩
  · intro cell hcell
    have hfr := free_of_unocc hcell
    have hall : ∀ d : ℕ, d < 25 → After (f ||| 2 ^ c) s d := by
      intro d hd
      interval_cases d
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
      · exact h10
      · exact h11
      · exact h12
      · exact h13
      · exact h14
      · exact h15
      · exact h16
      · exact h17
      · exact h18
      · exact h19
      · exact h20
      · exact h21
      · exact h22
      · exact h23
      · exact h24
    have hlt : idx cell < 25 := by
      simp only [free, Bool.and_eq_true, decide_eq_true_eq] at hfr
      exact hfr.1.1
    have hw := hall (idx cell) hlt hfr
    unfold W at hw
    rwa [toFS_or hlt, cellOf_idx] at hw

theorem position {r : ℕ} (hr : r < 25) (hw : W (2 ^ 12) (2 ^ r)) : P (cellOf r) := by
  unfold W at hw
  rwa [toFS_pow (by decide), toFS_pow hr] at hw

/-- Rotation by a quarter turn. -/
def rot (c : Cell 5) : Cell 5 := (c.2, c.1.rev)

/-- The inverse rotation. -/
def rot' (c : Cell 5) : Cell 5 := (c.2.rev, c.1)

/-- Reflection in the main diagonal. -/
def tr (c : Cell 5) : Cell 5 := (c.2, c.1)

theorem hasSquare_rot {f : Finset (Cell 5)} (h : HasSquare f) : HasSquare (f.image rot) := by
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩ := h
  refine ⟨y₁, y₂, x₂.rev, x₁.rev, hy, ?_, ?_, Finset.mem_image.2 ⟨_, h21, rfl⟩,
    Finset.mem_image.2 ⟨_, h11, rfl⟩, Finset.mem_image.2 ⟨_, h22, rfl⟩,
    Finset.mem_image.2 ⟨_, h12, rfl⟩⟩
  · rw [Fin.lt_def] at hx ⊢; simp only [Fin.val_rev]; omega
  · rw [Fin.lt_def] at hx; simp only [Fin.val_rev]; omega

theorem hasSquare_rot' {f : Finset (Cell 5)} (h : HasSquare f) : HasSquare (f.image rot') := by
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩ := h
  refine ⟨y₂.rev, y₁.rev, x₁, x₂, ?_, hx, ?_, Finset.mem_image.2 ⟨_, h12, rfl⟩,
    Finset.mem_image.2 ⟨_, h22, rfl⟩, Finset.mem_image.2 ⟨_, h11, rfl⟩,
    Finset.mem_image.2 ⟨_, h21, rfl⟩⟩
  · rw [Fin.lt_def] at hy ⊢; simp only [Fin.val_rev]; omega
  · rw [Fin.lt_def] at hy; simp only [Fin.val_rev]; omega

theorem hasSquare_tr {f : Finset (Cell 5)} (h : HasSquare f) : HasSquare (f.image tr) := by
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩ := h
  exact ⟨y₁, y₂, x₁, x₂, hy, hx, hd.symm, Finset.mem_image.2 ⟨_, h11, rfl⟩,
    Finset.mem_image.2 ⟨_, h21, rfl⟩, Finset.mem_image.2 ⟨_, h12, rfl⟩,
    Finset.mem_image.2 ⟨_, h22, rfl⟩⟩

/-- A winning derivation moves along any square-preserving bijection of the board. -/
theorem ffw_map (g h : Cell 5 → Cell 5) (hgh : ∀ c, h (g c) = c) (hhg : ∀ c, g (h c) = c)
    (hg : ∀ f : Finset (Cell 5), HasSquare f → HasSquare (f.image g))
    (hh : ∀ f : Finset (Cell 5), HasSquare f → HasSquare (f.image h))
    {t : Bool} {f s : Finset (Cell 5)} (hw : FirstForcesWin 5 t f s) :
    FirstForcesWin 5 t (f.image g) (s.image g) := by
  have back : ∀ f : Finset (Cell 5), HasSquare (f.image g) → HasSquare f := by
    intro f H
    have := hh _ H
    rwa [Finset.image_image, show h ∘ g = id from funext hgh, Finset.image_id] at this
  have mem : ∀ (c : Cell 5) (f : Finset (Cell 5)), g c ∈ f.image g → c ∈ f := by
    intro c f hm
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hm
    have : a = c := by rw [← hgh a, he, hgh]
    exact this ▸ ha
  induction hw with
  | won hf hs => exact .won (hg _ hf) (fun H => hs (back _ H))
  | firstMove hf hs hc _ ih =>
    rw [Finset.image_insert] at ih
    exact .firstMove (fun H => hf (back _ H)) (fun H => hs (back _ H))
      ⟨fun hm => hc.1 (mem _ _ hm), fun hm => hc.2 (mem _ _ hm)⟩ ih
  | secondMove hf hs hex _ ih =>
    refine .secondMove (fun H => hf (back _ H)) (fun H => hs (back _ H)) ?_ ?_
    · obtain ⟨c, hc⟩ := hex
      exact ⟨g c, fun hm => hc.1 (mem _ _ hm), fun hm => hc.2 (mem _ _ hm)⟩
    · intro cell hcell
      have hc' : Unoccupied (h cell) _ _ :=
        ⟨fun hm => hcell.1 (Finset.mem_image.2 ⟨_, hm, hhg cell⟩),
          fun hm => hcell.2 (Finset.mem_image.2 ⟨_, hm, hhg cell⟩)⟩
      have := ih (h cell) hc'
      rwa [Finset.image_insert, hhg] at this

theorem P_rot (d : Cell 5) (hd : P d) : P (rot d) := by
  have := ffw_map rot rot' (fun c => by simp [rot, rot']) (fun c => by simp [rot, rot'])
    (fun _ => hasSquare_rot) (fun _ => hasSquare_rot') hd
  simpa [Finset.image_insert, P, show rot c12 = c12 from by decide] using this

theorem P_tr (d : Cell 5) (hd : P d) : P (tr d) := by
  have := ffw_map tr tr (fun c => rfl) (fun c => rfl)
    (fun _ => hasSquare_tr) (fun _ => hasSquare_tr) hd
  simpa [Finset.image_insert, P, show tr c12 = c12 from by decide] using this

/- The five strategies branch first at the largest subtrees. Each remaining leaf
is a separate certificate, so the kernel may discard its reduction cache before
checking the next leaf. Child suffixes give the reply cells in order. -/
set_option maxHeartbeats 0 in
theorem w24_0 : W 4100 16777217 :=
  leaf 0x1318c6318c63190631906320e4 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_1 : W 4100 16777218 :=
  leaf 0x283a0e83a0e83a0e83a0e83a0eb51ce739ce739ce419cee739ce739ce93a4e939cd39dcd3a10741d6a82d483a0eb520e6 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_3 : W 4100 16777224 :=
  leaf 0x2739ce739ce739c2039cf05a8e75a8e6 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_4 : W 4100 16777232 :=
  leaf 0x1318c6318c6318c831906320e0 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_5 : W 4100 16777248 :=
  leaf 0x26318c6318c63190631906320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_0 : W 4356 16777281 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_1 : W 4356 16777282 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_3 : W 4356 16777288 :=
  leaf 0x5cd (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_4 : W 4356 16777296 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_5 : W 4356 16777312 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_7 : W 4356 16777408 :=
  leaf 0x2d739a421084211525294a52a4a52952b1084235a4225cd6bad0539ae6da0ab414e6b9b06ae1082a4a5294a5494a52a56842165421084215736d2839ae6b9b1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_9 : W 4356 16777792 :=
  leaf 0x4e739ce739cf15aa318bd518d1518c6318c6073c1ab8420a9294a529525294a95a108595084210844e76b5ad835ad835b06b5ad89cf5 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_10 : W 4356 16778304 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_11 : W 4356 16779328 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_13 : W 4356 16785472 :=
  leaf 0x483 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_14 : W 4356 16793664 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_15 : W 4356 16810048 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_16 : W 4356 16842816 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_17 : W 4356 16908352 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_18 : W 4356 17039424 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_19 : W 4356 17301568 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_20 : W 4356 17825856 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_21 : W 4356 18874432 :=
  leaf 0x8c6318c6318c631906768c69 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_22 : W 4356 20971584 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_6_23 : W 4356 25165888 :=
  leaf 0x27 (by decide +kernel) (by decide) (by decide)

theorem w24_6 : W 4100 16777280 :=
  play 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w24_6_0) (fun _ => w24_6_1) (blocked (by decide))
    (fun _ => w24_6_3) (fun _ => w24_6_4) (fun _ => w24_6_5)
    (blocked (by decide)) (fun _ => w24_6_7) (blocked (by decide))
    (fun _ => w24_6_9) (fun _ => w24_6_10) (fun _ => w24_6_11)
    (blocked (by decide)) (fun _ => w24_6_13) (fun _ => w24_6_14)
    (fun _ => w24_6_15) (fun _ => w24_6_16) (fun _ => w24_6_17)
    (fun _ => w24_6_18) (fun _ => w24_6_19) (fun _ => w24_6_20)
    (fun _ => w24_6_21) (fun _ => w24_6_22) (fun _ => w24_6_23)
    (blocked (by decide))

set_option maxHeartbeats 0 in
theorem w24_7 : W 4100 16777344 :=
  leaf 0x152a128425084a10842108422a5294a52a128421284250842108422a5294a542508425084a1084210846c4 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_8 : W 4100 16777472 :=
  leaf 0x98c6318c6318d0840c632e8a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_9 : W 4100 16777728 :=
  leaf 0x139ce721ce739ce741cf059cf43acca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_10 : W 4100 16778240 :=
  leaf 0x26318c6318c631906320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_11 : W 4100 16779264 :=
  leaf 0x284210042108422529210842108421084225292108451ae (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_13 : W 4100 16785408 :=
  leaf 0x98c6318c6318d0840c632e8a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_14 : W 4100 16793600 :=
  leaf 0x26318c6318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_15 : W 4100 16809984 :=
  leaf 0x26318c6318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_16 : W 4100 16842752 :=
  leaf 0x26318c6318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_17 : W 4100 16908288 :=
  leaf 0x26318c6318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_18 : W 4100 17039360 :=
  leaf 0x1344c6318c6319063190631906b18c6320c6320c6320d3318c6318c6319a6720c6320c6320d7318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_19 : W 4100 17301504 :=
  leaf 0x98c6318c6320c6320c6320d2318c6318c6319a6720c6320c6320d7318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_20 : W 4100 17825792 :=
  leaf 0x1318c6318c631906320c6320e0 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_21 : W 4100 18874368 :=
  leaf 0x139ce439ce739ce839cf059cf43acca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_22 : W 4100 20971520 :=
  leaf 0x26318c6318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w24_23 : W 4100 25165824 :=
  leaf 0x4c6318c6318c6320c6320c6320d2344c6318c6319063190631906b18c6320c6320c6320d3318c6320c6320c6320c7 (by decide +kernel) (by decide) (by decide)

theorem w24 : W 4096 16777216 :=
  play 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w24_0) (fun _ => w24_1) (blocked (by decide))
    (fun _ => w24_3) (fun _ => w24_4) (fun _ => w24_5)
    (fun _ => w24_6) (fun _ => w24_7) (fun _ => w24_8)
    (fun _ => w24_9) (fun _ => w24_10) (fun _ => w24_11)
    (blocked (by decide)) (fun _ => w24_13) (fun _ => w24_14)
    (fun _ => w24_15) (fun _ => w24_16) (fun _ => w24_17)
    (fun _ => w24_18) (fun _ => w24_19) (fun _ => w24_20)
    (fun _ => w24_21) (fun _ => w24_22) (fun _ => w24_23)
    (blocked (by decide))

theorem rep24 : P (cellOf 24) := position (by decide) w24

set_option maxHeartbeats 0 in
theorem w15_0 : W 20480 32769 :=
  leaf 0x16b5a48a1ad845ad6b5ad6b68d6b656 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_1 : W 20480 32770 :=
  leaf 0x221084210842108421085615aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_2 : W 20480 32772 :=
  leaf 0x28421084210842252921084210d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_3 : W 20480 32776 :=
  leaf 0xaac2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_4 : W 20480 32784 :=
  leaf 0x28421084210842252921084210d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_5 : W 20480 32800 :=
  leaf 0xd942 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_6 : W 20480 32832 :=
  leaf 0x2210842108421084210ac2b0aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_7 : W 20480 32896 :=
  leaf 0xd942 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_8 : W 20480 33024 :=
  leaf 0x2210842108421084210ac2b0aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_9 : W 20480 33280 :=
  leaf 0x2210842108421084210ac2b0aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_0 : W 86016 33793 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_1 : W 86016 33794 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_2 : W 86016 33796 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_3 : W 86016 33800 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_4 : W 86016 33808 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_5 : W 86016 33824 :=
  leaf 0x636 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_6 : W 86016 33856 :=
  leaf 0x636 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_7 : W 86016 33920 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_8 : W 86016 34048 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_9 : W 86016 34304 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_11 : W 86016 35840 :=
  leaf 0xca36 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_13 : W 86016 41984 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_17 : W 86016 164864 :=
  leaf 0x4c6318c631906320c6418e2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_18 : W 86016 295936 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_19 : W 86016 558080 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_20 : W 86016 1082368 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_21 : W 86016 2130944 :=
  leaf 0xa1084210844631421084210d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_22 : W 86016 4228096 :=
  leaf 0xa1084210844631421084210d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_23 : W 86016 8422400 :=
  leaf 0x6d1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_10_24 : W 86016 16811008 :=
  leaf 0xa1084210844631421084210d (by decide +kernel) (by decide) (by decide)

theorem w15_10 : W 20480 33792 :=
  play 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w15_10_0) (fun _ => w15_10_1) (fun _ => w15_10_2)
    (fun _ => w15_10_3) (fun _ => w15_10_4) (fun _ => w15_10_5)
    (fun _ => w15_10_6) (fun _ => w15_10_7) (fun _ => w15_10_8)
    (fun _ => w15_10_9) (blocked (by decide)) (fun _ => w15_10_11)
    (blocked (by decide)) (fun _ => w15_10_13) (blocked (by decide))
    (blocked (by decide)) (blocked (by decide)) (fun _ => w15_10_17)
    (fun _ => w15_10_18) (fun _ => w15_10_19) (fun _ => w15_10_20)
    (fun _ => w15_10_21) (fun _ => w15_10_22) (fun _ => w15_10_23)
    (fun _ => w15_10_24)

set_option maxHeartbeats 0 in
theorem w15_11 : W 20480 34816 :=
  leaf 0x2210842108421084210ac2b0aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_13 : W 20480 40960 :=
  leaf 0x2210842108421084210ac2b0aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_16 : W 20480 98304 :=
  leaf 0xd942 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_17 : W 20480 163840 :=
  leaf 0xd942 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_18 : W 20480 294912 :=
  leaf 0xaac2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_19 : W 20480 557056 :=
  leaf 0x2210842108421084210ac2b0aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_20 : W 20480 1081344 :=
  leaf 0x5084210842108446314210842110421084210840842108421084240902428eb94a4842108422a844a52421084210d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_21 : W 20480 2129920 :=
  leaf 0xd942 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_22 : W 20480 4227072 :=
  leaf 0x28421084210844a52421084210d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_23 : W 20480 8421376 :=
  leaf 0x2210842108421084210ac2b0aca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w15_24 : W 20480 16809984 :=
  leaf 0x28421084210844a52421084210d (by decide +kernel) (by decide) (by decide)

theorem w15 : W 4096 32768 :=
  play 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w15_0) (fun _ => w15_1) (fun _ => w15_2)
    (fun _ => w15_3) (fun _ => w15_4) (fun _ => w15_5)
    (fun _ => w15_6) (fun _ => w15_7) (fun _ => w15_8)
    (fun _ => w15_9) (fun _ => w15_10) (fun _ => w15_11)
    (blocked (by decide)) (fun _ => w15_13) (blocked (by decide))
    (blocked (by decide)) (fun _ => w15_16) (fun _ => w15_17)
    (fun _ => w15_18) (fun _ => w15_19) (fun _ => w15_20)
    (fun _ => w15_21) (fun _ => w15_22) (fun _ => w15_23)
    (fun _ => w15_24)

theorem rep15 : P (cellOf 15) := position (by decide) w15

set_option maxHeartbeats 0 in
theorem w2_0 : W 6144 5 :=
  leaf 0x26318c6318c6318c634210318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_1 : W 6144 6 :=
  leaf 0xc146 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_3 : W 6144 12 :=
  leaf 0xc5a7 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_4 : W 6144 20 :=
  leaf 0x26318c6318c6318c634210318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_5 : W 6144 36 :=
  leaf 0x2739ce739ce739ce78c62739ced (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_6 : W 6144 68 :=
  leaf 0xd66e406ae9a03372035ad6b5acdd574e6eaa6b5aceb5aa035ad6a7ab5f0 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_0 : W 6208 133 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_1 : W 6208 134 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_3 : W 6208 140 :=
  leaf 0x30842108414a85cb275cb2755372dcb72dcb72d5372d5372dcb72b6108421084208 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_4 : W 6208 148 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_5 : W 6208 164 :=
  leaf 0x194a5292108422a845648426ad94821084210c832906756ca5568df0 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_8 : W 6208 388 :=
  leaf 0x2509425094250942509425094212c151684b16943054143 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_9 : W 6208 644 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_10 : W 6208 1156 :=
  leaf 0x291a4691a46918d291842108421086f7b94210842108437bdca91d5354d5291a1b1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_13 : W 6208 8324 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_14 : W 6208 16516 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_15 : W 6208 32900 :=
  leaf 0x16c425 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_16 : W 6208 65668 :=
  leaf 0x84a1284a1284a1284a1284a12de72096f390d09a8c25b964eb964eaa6e5b96e5b96e5aa6e5aa6e5b96e545e72bce4d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_0 : W 6240 131205 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_1 : W 6240 131206 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_3 : W 6240 131212 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_4 : W 6240 131220 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_8 : W 6240 131460 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_9 : W 6240 131716 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_0 : W 6496 132229 :=
  leaf 0xdd23ba46918d37bdef294a52bde5794a53bdeed (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_1 : W 6496 132230 :=
  leaf 0x16cef2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_3 : W 6496 132236 :=
  leaf 0x16cef2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_4 : W 6496 132244 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_9 : W 6496 132740 :=
  leaf 0xc0300c0300c02db86ed0c0300c0379403795e53 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_13 : W 6496 140420 :=
  leaf 0xc86090c121824304860a1014202840508090c14ac31406284a5609 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_14 : W 6496 148612 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_15 : W 6496 164996 :=
  leaf 0xb6e1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_16 : W 6496 197764 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_18 : W 6496 394372 :=
  leaf 0xb6e1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_19 : W 6496 656516 :=
  leaf 0x46118461184611846118461a100d0d5b56b469 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_20 : W 6496 1180804 :=
  leaf 0x84210852108421084210842194a530d5354a46d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_21 : W 6496 2229380 :=
  leaf 0x124061 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_22 : W 6496 4326532 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_23 : W 6496 8520836 :=
  leaf 0x1749a1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_10_24 : W 6496 16909444 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

theorem w2_7_17_10 : W 6240 132228 :=
  play 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w2_7_17_10_0) (fun _ => w2_7_17_10_1) (blocked (by decide))
    (fun _ => w2_7_17_10_3) (fun _ => w2_7_17_10_4) (blocked (by decide))
    (blocked (by decide)) (blocked (by decide)) (blocked (by decide))
    (fun _ => w2_7_17_10_9) (blocked (by decide)) (blocked (by decide))
    (blocked (by decide)) (fun _ => w2_7_17_10_13) (fun _ => w2_7_17_10_14)
    (fun _ => w2_7_17_10_15) (fun _ => w2_7_17_10_16) (blocked (by decide))
    (fun _ => w2_7_17_10_18) (fun _ => w2_7_17_10_19) (fun _ => w2_7_17_10_20)
    (fun _ => w2_7_17_10_21) (fun _ => w2_7_17_10_22) (fun _ => w2_7_17_10_23)
    (fun _ => w2_7_17_10_24)

set_option maxHeartbeats 0 in
theorem w2_7_17_13 : W 6240 139396 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_14 : W 6240 147588 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_15 : W 6240 163972 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_16 : W 6240 196740 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_18 : W 6240 393348 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_19 : W 6240 655492 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_20 : W 6240 1179780 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_21 : W 6240 2228356 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_22 : W 6240 4325508 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_23 : W 6240 8519812 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_17_24 : W 6240 16908420 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

theorem w2_7_17 : W 6208 131204 :=
  play 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w2_7_17_0) (fun _ => w2_7_17_1) (blocked (by decide))
    (fun _ => w2_7_17_3) (fun _ => w2_7_17_4) (blocked (by decide))
    (blocked (by decide)) (blocked (by decide)) (fun _ => w2_7_17_8)
    (fun _ => w2_7_17_9) (fun _ => w2_7_17_10) (blocked (by decide))
    (blocked (by decide)) (fun _ => w2_7_17_13) (fun _ => w2_7_17_14)
    (fun _ => w2_7_17_15) (fun _ => w2_7_17_16) (blocked (by decide))
    (fun _ => w2_7_17_18) (fun _ => w2_7_17_19) (fun _ => w2_7_17_20)
    (fun _ => w2_7_17_21) (fun _ => w2_7_17_22) (fun _ => w2_7_17_23)
    (fun _ => w2_7_17_24)

set_option maxHeartbeats 0 in
theorem w2_7_18 : W 6208 262276 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_19 : W 6208 524420 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_20 : W 6208 1048708 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_21 : W 6208 2097284 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_22 : W 6208 4194436 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_23 : W 6208 8388740 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_7_24 : W 6208 16777348 :=
  leaf 0x60a (by decide +kernel) (by decide) (by decide)

theorem w2_7 : W 6144 132 :=
  play 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w2_7_0) (fun _ => w2_7_1) (blocked (by decide))
    (fun _ => w2_7_3) (fun _ => w2_7_4) (fun _ => w2_7_5)
    (blocked (by decide)) (blocked (by decide)) (fun _ => w2_7_8)
    (fun _ => w2_7_9) (fun _ => w2_7_10) (blocked (by decide))
    (blocked (by decide)) (fun _ => w2_7_13) (fun _ => w2_7_14)
    (fun _ => w2_7_15) (fun _ => w2_7_16) (fun _ => w2_7_17)
    (fun _ => w2_7_18) (fun _ => w2_7_19) (fun _ => w2_7_20)
    (fun _ => w2_7_21) (fun _ => w2_7_22) (fun _ => w2_7_23)
    (fun _ => w2_7_24)

set_option maxHeartbeats 0 in
theorem w2_8 : W 6144 260 :=
  leaf 0x9950 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_9 : W 6144 516 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_10 : W 6144 1028 :=
  leaf 0x2739ce739ce739cf18c4e739ced (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_13 : W 6144 8196 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_14 : W 6144 16388 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_15 : W 6144 32772 :=
  leaf 0x2739ce739ce739cf18c4e739ced (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_16 : W 6144 65540 :=
  leaf 0x9ce739ce739ce73de72bce48748e739ced (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_0 : W 6208 131077 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_1 : W 6208 131078 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_3 : W 6208 131084 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_4 : W 6208 131092 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_5 : W 6208 131108 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_0 : W 6240 131205 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_1 : W 6240 131206 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_3 : W 6240 131212 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_4 : W 6240 131220 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_8 : W 6240 131460 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_9 : W 6240 131716 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_0 : W 6496 132229 :=
  leaf 0xdd23ba46918d37bdef294a52bde5794a53bdeed (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_1 : W 6496 132230 :=
  leaf 0x16cef2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_3 : W 6496 132236 :=
  leaf 0x16cef2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_4 : W 6496 132244 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_9 : W 6496 132740 :=
  leaf 0xc0300c0300c02db86ed0c0300c0379403795e53 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_13 : W 6496 140420 :=
  leaf 0xc86090c121824304860a1014202840508090c14ac31406284a5609 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_14 : W 6496 148612 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_15 : W 6496 164996 :=
  leaf 0xb6e1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_16 : W 6496 197764 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_18 : W 6496 394372 :=
  leaf 0xb6e1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_19 : W 6496 656516 :=
  leaf 0x46118461184611846118461a100d0d5b56b469 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_20 : W 6496 1180804 :=
  leaf 0x84210852108421084210842194a530d5354a46d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_21 : W 6496 2229380 :=
  leaf 0x124061 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_22 : W 6496 4326532 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_23 : W 6496 8520836 :=
  leaf 0x1749a1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_10_24 : W 6496 16909444 :=
  leaf 0xdda1 (by decide +kernel) (by decide) (by decide)

theorem w2_17_7_10 : W 6240 132228 :=
  play 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w2_17_7_10_0) (fun _ => w2_17_7_10_1) (blocked (by decide))
    (fun _ => w2_17_7_10_3) (fun _ => w2_17_7_10_4) (blocked (by decide))
    (blocked (by decide)) (blocked (by decide)) (blocked (by decide))
    (fun _ => w2_17_7_10_9) (blocked (by decide)) (blocked (by decide))
    (blocked (by decide)) (fun _ => w2_17_7_10_13) (fun _ => w2_17_7_10_14)
    (fun _ => w2_17_7_10_15) (fun _ => w2_17_7_10_16) (blocked (by decide))
    (fun _ => w2_17_7_10_18) (fun _ => w2_17_7_10_19) (fun _ => w2_17_7_10_20)
    (fun _ => w2_17_7_10_21) (fun _ => w2_17_7_10_22) (fun _ => w2_17_7_10_23)
    (fun _ => w2_17_7_10_24)

set_option maxHeartbeats 0 in
theorem w2_17_7_13 : W 6240 139396 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_14 : W 6240 147588 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_15 : W 6240 163972 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_16 : W 6240 196740 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_18 : W 6240 393348 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_19 : W 6240 655492 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_20 : W 6240 1179780 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_21 : W 6240 2228356 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_22 : W 6240 4325508 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_23 : W 6240 8519812 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_7_24 : W 6240 16908420 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

theorem w2_17_7 : W 6208 131204 :=
  play 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w2_17_7_0) (fun _ => w2_17_7_1) (blocked (by decide))
    (fun _ => w2_17_7_3) (fun _ => w2_17_7_4) (blocked (by decide))
    (blocked (by decide)) (blocked (by decide)) (fun _ => w2_17_7_8)
    (fun _ => w2_17_7_9) (fun _ => w2_17_7_10) (blocked (by decide))
    (blocked (by decide)) (fun _ => w2_17_7_13) (fun _ => w2_17_7_14)
    (fun _ => w2_17_7_15) (fun _ => w2_17_7_16) (blocked (by decide))
    (fun _ => w2_17_7_18) (fun _ => w2_17_7_19) (fun _ => w2_17_7_20)
    (fun _ => w2_17_7_21) (fun _ => w2_17_7_22) (fun _ => w2_17_7_23)
    (fun _ => w2_17_7_24)

set_option maxHeartbeats 0 in
theorem w2_17_8 : W 6208 131332 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_9 : W 6208 131588 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_10 : W 6208 132100 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_13 : W 6208 139268 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_14 : W 6208 147460 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_15 : W 6208 163844 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_16 : W 6208 196612 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_18 : W 6208 393220 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_19 : W 6208 655364 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_20 : W 6208 1179652 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_21 : W 6208 2228228 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_22 : W 6208 4325380 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_23 : W 6208 8519684 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_17_24 : W 6208 16908292 :=
  leaf 0x1 (by decide +kernel) (by decide) (by decide)

theorem w2_17 : W 6144 131076 :=
  play 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w2_17_0) (fun _ => w2_17_1) (blocked (by decide))
    (fun _ => w2_17_3) (fun _ => w2_17_4) (fun _ => w2_17_5)
    (blocked (by decide)) (fun _ => w2_17_7) (fun _ => w2_17_8)
    (fun _ => w2_17_9) (fun _ => w2_17_10) (blocked (by decide))
    (blocked (by decide)) (fun _ => w2_17_13) (fun _ => w2_17_14)
    (fun _ => w2_17_15) (fun _ => w2_17_16) (blocked (by decide))
    (fun _ => w2_17_18) (fun _ => w2_17_19) (fun _ => w2_17_20)
    (fun _ => w2_17_21) (fun _ => w2_17_22) (fun _ => w2_17_23)
    (fun _ => w2_17_24)

set_option maxHeartbeats 0 in
theorem w2_18 : W 6144 262148 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_19 : W 6144 524292 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_20 : W 6144 1048580 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_21 : W 6144 2097156 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_22 : W 6144 4194308 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_23 : W 6144 8388612 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w2_24 : W 6144 16777220 :=
  leaf 0x26318c6318c6318c684206318ca (by decide +kernel) (by decide) (by decide)

theorem w2 : W 4096 4 :=
  play 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w2_0) (fun _ => w2_1) (blocked (by decide))
    (fun _ => w2_3) (fun _ => w2_4) (fun _ => w2_5)
    (fun _ => w2_6) (fun _ => w2_7) (fun _ => w2_8)
    (fun _ => w2_9) (fun _ => w2_10) (blocked (by decide))
    (blocked (by decide)) (fun _ => w2_13) (fun _ => w2_14)
    (fun _ => w2_15) (fun _ => w2_16) (fun _ => w2_17)
    (fun _ => w2_18) (fun _ => w2_19) (fun _ => w2_20)
    (fun _ => w2_21) (fun _ => w2_22) (fun _ => w2_23)
    (fun _ => w2_24)

theorem rep2 : P (cellOf 2) := position (by decide) w2

set_option maxHeartbeats 0 in
theorem w6_0 : W 266240 65 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_1 : W 266240 66 :=
  leaf 0xa1cd (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_2 : W 266240 68 :=
  leaf 0xa1cd (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_3 : W 266240 72 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_4 : W 266240 80 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_5 : W 266240 96 :=
  leaf 0xa1cd (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_7 : W 266240 192 :=
  leaf 0xda11 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_8 : W 266240 320 :=
  leaf 0xda11 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_9 : W 266240 576 :=
  leaf 0xda11 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_10 : W 266240 1088 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_11 : W 266240 2112 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_13 : W 266240 8256 :=
  leaf 0xc22e12b17846115294e5294a5394a5294a53858bc2308e2f08c2308c2308c2308c2308c236 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_14 : W 266240 16448 :=
  leaf 0xda11 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_15 : W 266240 32832 :=
  leaf 0xa1cd (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_16 : W 266240 65600 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_17 : W 266240 131136 :=
  leaf 0xa1a86a1a86a1b65090d4344210842108421085615856521a86e2789e2686a1a86a1a86a1ae (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_19 : W 266240 524352 :=
  leaf 0xda11 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_20 : W 266240 1048640 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_21 : W 266240 2097216 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_22 : W 266240 4194368 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_23 : W 266240 8388672 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w6_24 : W 266240 16777280 :=
  leaf 0xb90d (by decide +kernel) (by decide) (by decide)

theorem w6 : W 4096 64 :=
  play 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w6_0) (fun _ => w6_1) (fun _ => w6_2)
    (fun _ => w6_3) (fun _ => w6_4) (fun _ => w6_5)
    (blocked (by decide)) (fun _ => w6_7) (fun _ => w6_8)
    (fun _ => w6_9) (fun _ => w6_10) (fun _ => w6_11)
    (blocked (by decide)) (fun _ => w6_13) (fun _ => w6_14)
    (fun _ => w6_15) (fun _ => w6_16) (fun _ => w6_17)
    (blocked (by decide)) (fun _ => w6_19) (fun _ => w6_20)
    (fun _ => w6_21) (fun _ => w6_22) (fun _ => w6_23)
    (fun _ => w6_24)

theorem rep6 : P (cellOf 6) := position (by decide) w6

set_option maxHeartbeats 0 in
theorem w7_0 : W 4198400 129 :=
  leaf 0x3084a1084a1084a108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_1 : W 4198400 130 :=
  leaf 0x2a529ca5294a5294e5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_0 : W 4329472 133 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_1 : W 4329472 134 :=
  leaf 0x3084a1084a1084a10842508425084250842101c2108421084a1052dcd8421082206 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_3 : W 4329472 140 :=
  leaf 0x3084a1084a1084a10842508425084250842100c2108421084a1052dcd8421081a08 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_4 : W 4329472 148 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_5 : W 4329472 164 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_6 : W 4329472 196 :=
  leaf 0xc21284212842128416b5ad7092d7092d6b5ac708421284212842128421082201 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_8 : W 4329472 388 :=
  leaf 0xc21284212842128416b5ad7092d7092d6b5ac308421284212842128421081a03 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_9 : W 4329472 644 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_10 : W 4329472 1156 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_11 : W 4329472 2180 :=
  leaf 0x32 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_13 : W 4329472 8324 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_14 : W 4329472 16516 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_15 : W 4329472 32900 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_16 : W 4329472 65668 :=
  leaf 0x32 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_18 : W 4329472 262276 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_19 : W 4329472 524420 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_20 : W 4329472 1048708 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_21 : W 4329472 2097284 :=
  leaf 0x32 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_23 : W 4329472 8388740 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_2_24 : W 4329472 16777348 :=
  leaf 0x30 (by decide +kernel) (by decide) (by decide)

theorem w7_2 : W 4198400 132 :=
  play 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w7_2_0) (fun _ => w7_2_1) (blocked (by decide))
    (fun _ => w7_2_3) (fun _ => w7_2_4) (fun _ => w7_2_5)
    (fun _ => w7_2_6) (blocked (by decide)) (fun _ => w7_2_8)
    (fun _ => w7_2_9) (fun _ => w7_2_10) (fun _ => w7_2_11)
    (blocked (by decide)) (fun _ => w7_2_13) (fun _ => w7_2_14)
    (fun _ => w7_2_15) (fun _ => w7_2_16) (blocked (by decide))
    (fun _ => w7_2_18) (fun _ => w7_2_19) (fun _ => w7_2_20)
    (fun _ => w7_2_21) (blocked (by decide)) (fun _ => w7_2_23)
    (fun _ => w7_2_24)

set_option maxHeartbeats 0 in
theorem w7_3 : W 4198400 136 :=
  leaf 0x2a529ca5294a5294e5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_4 : W 4198400 144 :=
  leaf 0x3084a1084a1084a108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_5 : W 4198400 160 :=
  leaf 0x3084a1084a1084a108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_6 : W 4198400 192 :=
  leaf 0x2a529ca5294a5294e5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_8 : W 4198400 384 :=
  leaf 0x2a529ca5294a5294e5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_9 : W 4198400 640 :=
  leaf 0x3084a1084a1084a108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_10 : W 4198400 1152 :=
  leaf 0x3084a1084a1084a108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_11 : W 4198400 2176 :=
  leaf 0x2a529ca5294a529ca5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_13 : W 4198400 8320 :=
  leaf 0x2a529ca5294a529ca5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_14 : W 4198400 16512 :=
  leaf 0x3084a1084a10942108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_15 : W 4198400 32896 :=
  leaf 0x3084a1084a10942108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_16 : W 4198400 65664 :=
  leaf 0x2a529ca5294a529ca5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_17 : W 4198400 131200 :=
  leaf 0xb84a (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_18 : W 4198400 262272 :=
  leaf 0x2a529ca5294a529ca5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_19 : W 4198400 524416 :=
  leaf 0x3084a1094210942108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_20 : W 4198400 1048704 :=
  leaf 0x3084a1094210942108421084211 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_21 : W 4198400 2097280 :=
  leaf 0x2a5394a5294a529ca5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_23 : W 4198400 8388736 :=
  leaf 0x2a5394a5294a529ca5294a529c2 (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
theorem w7_24 : W 4198400 16777344 :=
  leaf 0x309421094210942108421084211 (by decide +kernel) (by decide) (by decide)

theorem w7 : W 4096 128 :=
  play 22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => w7_0) (fun _ => w7_1) (fun _ => w7_2)
    (fun _ => w7_3) (fun _ => w7_4) (fun _ => w7_5)
    (fun _ => w7_6) (blocked (by decide)) (fun _ => w7_8)
    (fun _ => w7_9) (fun _ => w7_10) (fun _ => w7_11)
    (blocked (by decide)) (fun _ => w7_13) (fun _ => w7_14)
    (fun _ => w7_15) (fun _ => w7_16) (fun _ => w7_17)
    (fun _ => w7_18) (fun _ => w7_19) (fun _ => w7_20)
    (fun _ => w7_21) (blocked (by decide)) (fun _ => w7_23)
    (fun _ => w7_24)

theorem rep7 : P (cellOf 7) := position (by decide) w7

theorem allP (i : ℕ) (hi : i < 25) (hd : cellOf i ≠ c12) : P (cellOf i) := by
  interval_cases i
  · have h := P_rot _ (P_rot _ (rep24))
    rwa [show rot (rot (cellOf 24)) = cellOf 0 from by decide] at h
  · have h := P_rot _ (rep15)
    rwa [show rot (cellOf 15) = cellOf 1 from by decide] at h
  · exact rep2
  · have h := P_tr _ (rep15)
    rwa [show tr (cellOf 15) = cellOf 3 from by decide] at h
  · have h := P_tr _ (P_rot _ (rep24))
    rwa [show tr (rot (cellOf 24)) = cellOf 4 from by decide] at h
  · have h := P_tr _ (P_rot _ (rep15))
    rwa [show tr (rot (cellOf 15)) = cellOf 5 from by decide] at h
  · exact rep6
  · exact rep7
  · have h := P_rot _ (rep6)
    rwa [show rot (cellOf 6) = cellOf 8 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep15))
    rwa [show rot (rot (cellOf 15)) = cellOf 9 from by decide] at h
  · have h := P_tr _ (rep2)
    rwa [show tr (cellOf 2) = cellOf 10 from by decide] at h
  · have h := P_tr _ (rep7)
    rwa [show tr (cellOf 7) = cellOf 11 from by decide] at h
  · exact absurd rfl hd
  · have h := P_rot _ (rep7)
    rwa [show rot (cellOf 7) = cellOf 13 from by decide] at h
  · have h := P_rot _ (rep2)
    rwa [show rot (cellOf 2) = cellOf 14 from by decide] at h
  · exact rep15
  · have h := P_tr _ (P_rot _ (rep6))
    rwa [show tr (rot (cellOf 6)) = cellOf 16 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep7))
    rwa [show rot (rot (cellOf 7)) = cellOf 17 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep6))
    rwa [show rot (rot (cellOf 6)) = cellOf 18 from by decide] at h
  · have h := P_rot _ (P_tr _ (rep15))
    rwa [show rot (tr (cellOf 15)) = cellOf 19 from by decide] at h
  · have h := P_rot _ (rep24)
    rwa [show rot (cellOf 24) = cellOf 20 from by decide] at h
  · have h := P_tr _ (P_rot _ (P_rot _ (rep15)))
    rwa [show tr (rot (rot (cellOf 15))) = cellOf 21 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep2))
    rwa [show rot (rot (cellOf 2)) = cellOf 22 from by decide] at h
  · have h := P_rot _ (P_rot _ (P_rot _ (rep15)))
    rwa [show rot (rot (rot (cellOf 15))) = cellOf 23 from by decide] at h
  · exact rep24

theorem five_wins : FirstForcesWin 5 true ∅ ∅ := by
  have h0 : ¬ HasSquare (∅ : Finset (Cell 5)) := by rw [← toFS_zero]; exact not_sq (by decide)
  have h1 : ¬ HasSquare (insert c12 (∅ : Finset (Cell 5))) := by
    rw [c12, ← toFS_pow (by decide)]; exact not_sq (by decide)
  refine .firstMove (cell := c12) h0 h0 ⟨by simp, by simp⟩ (.secondMove h1 h0 ⟨cellOf 0, by unfold Unoccupied c12; decide⟩ ?_)
  intro d hd
  have hlt : idx d < 25 := by
    have key : ∀ c : Cell 5, idx c < 25 := by decide
    exact key d
  have := allP (idx d) hlt (by
    rw [cellOf_idx]; intro h; apply hd.1; rw [h]; exact Finset.mem_insert_self _ _)
  rwa [cellOf_idx] at this

end OMA.GridGameH1

theorem OMA.solution : OMA.R_opg_a_game_on_an_n_x_n_grid_R1.H1 :=
  ⟨by decide, OMA.GridGameH1.five_wins⟩
