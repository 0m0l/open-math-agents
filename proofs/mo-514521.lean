import OMAStatements.S_mo_514521

namespace OMA.S_mo_514521

private instance overDecidable (p : Pos) : Decidable p.over :=
  inferInstanceAs (Decidable (p.mover = (0, 0) ∨ p.other = (0, 0)))

private def index (p : Pos) : ℕ :=
  (((p.mover.1.val * 5 + p.mover.2.val) * 5 + p.other.1.val) * 5 + p.other.2.val) * 4
    + 2 * p.moverUsedSpecial.toNat + p.otherUsedSpecial.toNat

/-- A finite certificate describing the positions used by the two safety strategies.
The proof checks their transition conditions directly against the rules. -/
private def winSafety : ℕ := 0x101a05050080009400000000000000000000000000000000000000000000000000000000000004000040000004000040054500500004006005d4000000400001000000004040000440044000080000000e140090400000000000000000000000000000800000000000000000001005400004201105005544050040004040005005000700050005551544000445050451100100401140440840001aa041004000000000000000000000008005005501010005555354550550400000504550505050500510010510005445145014105040001540054000400500650000c000a4000d055410010e01005b00045405151555155f55a505550004450545544455547505d50001455145557555055455550505115515140504045714550450551504050515145654e5051401510115555555550551515110
private def lossSafety : ℕ := 0x22202220432162001361231102a220a200231129313710391202223231013120121021211122222237121212213333131102220322102111321333313111222220220023112131371031120220122220327070353100712222032304221621113313311032200220207132303321113102221132262233231333113312a220323309332a101a3529152622032300021223117533123032200262063302001321170123222222023216203333433152122113322333322133331323262a223f161a16213377131112aa208a228873129093a1999123220a220a321a001b134b3150628252a220833232321a513a23223332001717253172731572220322502511361337313511222201322222336313751133125a215b32213330a1313351b3232221320017112131223111320000000000000000000000000

private def noWin (p : Pos) : Bool := winSafety.testBit (index p)
private def noLoss (p : Pos) : Bool := lossSafety.testBit (index p)

private abbrev CanAttack (p : Pos) (i j : Fin 2) : Prop :=
  ¬ p.over ∧ hand p.mover i ≠ 0 ∧ hand p.other j ≠ 0

private def attackTarget (p : Pos) (i j : Fin 2) : Pos :=
  ⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩

private def secondHand (p : Pos) (c : ZMod 5) : ZMod 5 :=
  p.mover.1 + p.mover.2 - c

private abbrev CanSplit (p : Pos) (c : ZMod 5) : Prop :=
  ¬ p.over ∧ p.moverUsedSpecial = false ∧
    ¬ ((c = p.mover.1 ∧ secondHand p c = p.mover.2) ∨
       (c = p.mover.2 ∧ secondHand p c = p.mover.1))

private def splitTarget (p : Pos) (c : ZMod 5) : Pos :=
  ⟨p.other, (c, secondHand p c), p.otherUsedSpecial, true⟩

private theorem move_attack {p : Pos} {i j : Fin 2} (h : CanAttack p i j) :
    Move p (attackTarget p i j) :=
  .attack p i j h.1 h.2.1 h.2.2

private theorem move_split {p : Pos} {c : ZMod 5} (h : CanSplit p c) :
    Move p (splitTarget p c) := by
  apply Move.special p c (secondHand p c) h.1 h.2.1
  · dsimp [secondHand]
    ring
  · intro he
    exact h.2.2 (Set.pair_eq_pair_iff.mp he)

/-- Every position that cannot force a win has only successors that cannot force a loss.
Every nonterminal position that cannot force a loss has a successor that cannot force a win. -/
private abbrev Checked (p : Pos) : Prop :=
  (noWin p = true →
    (p.other = (0, 0) → p.mover = (0, 0)) ∧
    (∀ i j, CanAttack p i j → noLoss (attackTarget p i j) = true) ∧
    (∀ c, CanSplit p c → noLoss (splitTarget p c) = true)) ∧
  (noLoss p = true →
    p.mover ≠ (0, 0) ∧
    (p.over ∨
      (∃ i j, CanAttack p i j ∧ noWin (attackTarget p i j) = true) ∨
      (∃ c, CanSplit p c ∧ noWin (splitTarget p c) = true)))

private def attackOptions : List (Fin 2 × Fin 2) := [(0,0), (0,1), (1,0), (1,1)]

private def handOptions : List (ZMod 5) := [0,1,2,3,4]

private theorem attackOptions_complete (i j : Fin 2) : (i, j) ∈ attackOptions := by
  fin_cases i <;> fin_cases j <;> decide

private theorem handOptions_complete (c : ZMod 5) : c ∈ handOptions := by
  fin_cases c
  · change (0 : ZMod 5) ∈ handOptions
    decide
  · change (1 : ZMod 5) ∈ handOptions
    decide
  · change (2 : ZMod 5) ∈ handOptions
    decide
  · change (3 : ZMod 5) ∈ handOptions
    decide
  · change (4 : ZMod 5) ∈ handOptions
    decide

private def flags : List Bool := [false, true]

private theorem flags_complete (b : Bool) : b ∈ flags := by
  cases b <;> decide

private def audit (p : Pos) : Bool :=
  (if noWin p then
    (decide (p.other = (0, 0) → p.mover = (0, 0)) &&
      attackOptions.all (fun ij => if CanAttack p ij.1 ij.2 then
        noLoss (attackTarget p ij.1 ij.2) else true)) &&
      handOptions.all (fun c => if CanSplit p c then noLoss (splitTarget p c) else true)
  else true) &&
  (if noLoss p then
    decide (p.mover ≠ (0, 0)) &&
      ((decide p.over ||
        attackOptions.any (fun ij => decide (CanAttack p ij.1 ij.2) &&
          noWin (attackTarget p ij.1 ij.2))) ||
        handOptions.any (fun c => decide (CanSplit p c) && noWin (splitTarget p c)))
  else true)

private def auditSlice (a b : ZMod 5) : Bool :=
  handOptions.all fun c => handOptions.all fun d =>
    flags.all fun u => flags.all fun v => audit ⟨(a, b), (c, d), u, v⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem auditSlice_valid (a b : ZMod 5) : auditSlice a b = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem audit_valid (p : Pos) : audit p = true := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩, u, v⟩
  have h : auditSlice a b = true := auditSlice_valid a b
  unfold auditSlice at h
  have hc := List.all_eq_true.mp h c (handOptions_complete c)
  have hd := List.all_eq_true.mp hc d (handOptions_complete d)
  have hu := List.all_eq_true.mp hd u (flags_complete u)
  exact List.all_eq_true.mp hu v (flags_complete v)

private theorem checked (p : Pos) : Checked p := by
  have h := audit_valid p
  unfold audit at h
  simp only [Bool.and_eq_true] at h
  constructor
  · intro hw
    have hh := h.1
    rw [if_pos hw] at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    refine ⟨hh.1.1, ?_, ?_⟩
    · intro i j hm
      have hx := List.all_eq_true.mp hh.1.2 (i, j) (attackOptions_complete i j)
      simpa only [if_pos hm] using hx
    · intro c hm
      have hx := List.all_eq_true.mp hh.2 c (handOptions_complete c)
      simpa only [if_pos hm] using hx
  · intro hl
    have hh := h.2
    rw [if_pos hl] at hh
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
    refine ⟨hh.1, ?_⟩
    rcases hh.2 with (hover | ha) | hs
    · exact Or.inl hover
    · obtain ⟨⟨i,j⟩, _, ht⟩ := List.any_eq_true.mp ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact Or.inr (Or.inl ⟨i,j,ht.1,ht.2⟩)
    · obtain ⟨c, _, ht⟩ := List.any_eq_true.mp hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact Or.inr (Or.inr ⟨c,ht.1,ht.2⟩)

private theorem success_not_loss {p q : Pos} (hp : noWin p = true) (hm : Move p q) :
    noLoss q = true := by
  have h := (checked p).1 hp
  cases hm with
  | attack i j hover hi hj =>
      exact h.2.1 i j ⟨hover, hi, hj⟩
  | special c d hover hu hs ht =>
      have hd : d = secondHand p c := by
        dsimp [secondHand]
        linear_combination hs
      subst d
      exact h.2.2 c ⟨hover, hu, fun he => ht (Set.pair_eq_pair_iff.mpr he)⟩

private theorem exists_success_not_win {p : Pos} (hp : noLoss p = true) (hover : ¬ p.over) :
    ∃ q, Move p q ∧ noWin q = true := by
  rcases ((checked p).2 hp).2 with ht | ⟨i, j, hm, hw⟩ | ⟨c, hm, hw⟩
  · exact (hover ht).elim
  · exact ⟨_, move_attack hm, hw⟩
  · exact ⟨_, move_split hm, hw⟩

private theorem no_forced {b : Bool} {p : Pos} (h : Forced b p) :
    (if b then noWin p else noLoss p) ≠ true := by
  induction h with
  | otherLost p ho hm =>
      intro hno
      exact hm (((checked p).1 hno).1 ho)
  | moverLost p ho =>
      intro hno
      exact ((checked p).2 hno).1 ho
  | move p q hmove _ ih =>
      intro hno
      exact ih (success_not_loss hno hmove)
  | allMoves p hover _ ih =>
      intro hno
      obtain ⟨q, hq, hw⟩ := exists_success_not_win hno hover
      exact ih q hq hw

theorem start_draw : ¬ Forced true start ∧ ¬ Forced false start := by
  exact ⟨fun h => no_forced h (by decide), fun h => no_forced h (by decide)⟩

end OMA.S_mo_514521

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  rintro (h | h)
  · exact OMA.S_mo_514521.start_draw.1 h
  · exact OMA.S_mo_514521.start_draw.2 h
