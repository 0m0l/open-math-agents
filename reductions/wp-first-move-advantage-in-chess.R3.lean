import OMAStatements.S_wp_first_move_advantage_in_chess

-- Reduction of Outcome of perfectly played chess. Credit: @ipt01titus.
-- Each defender supplies one threshold label per position. A label above 150
-- excludes the position. Every other label needs one local test, at that label.
namespace OMA.R_wp_first_move_advantage_in_chess_R3
open OMA.S_wp_first_move_advantage_in_chess

def H1 : Prop :=
  ∃ L : Position → Nat, L initial.pos = 0 ∧ (∀ p, L p ≤ 151) ∧ ∀ p, L p ≤ 150 →
    (p.turn = .white → ¬ Checkmate p) ∧
      (L p < 150 → (∃ m, Legal p m) →
        let next := fun m : Move =>
          if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 0 else L p + 1
        if p.turn = .white then
          100 ≤ L p ∨ ∃ m, Legal p m ∧ (100 ≤ next m ∨ L (play p m) ≤ next m)
        else ∀ m, Legal p m → L (play p m) ≤ next m)

def H2 : Prop :=
  ∃ L : Position → Nat, L initial.pos = 0 ∧ (∀ p, L p ≤ 151) ∧ ∀ p, L p ≤ 150 →
    (p.turn = .black → ¬ Checkmate p) ∧
      (L p < 150 → (∃ m, Legal p m) →
        let next := fun m : Move =>
          if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 0 else L p + 1
        if p.turn = .black then
          100 ≤ L p ∨ ∃ m, Legal p m ∧ (100 ≤ next m ∨ L (play p m) ≤ next m)
        else ∀ m, Legal p m → L (play p m) ≤ next m)

theorem positions_finite : Finite Position := by
  let : Finite Color := Finite.of_injective
    (fun c : Color => match c with | .white => false | .black => true)
    (by intro a b h; cases a <;> cases b <;> simp_all)
  let : Finite Kind := Finite.of_injective
    (fun k : Kind => (match k with
      | .king => 0 | .queen => 1 | .rook => 2 | .bishop => 3 | .knight => 4 | .pawn => 5 : Fin 6))
    (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)
  let : Finite Piece := Finite.of_injective (fun p : Piece => (p.color, p.kind))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)
  exact Finite.of_injective
    (fun p : Position => (p.board, p.turn, p.castleShort, p.castleLong, p.enPassant))
    (by rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h; simpa using h)

-- Count unused visits to each exact position. Exact equality implies the project's
-- repetition equivalence, including en passant availability and castling rights.
theorem live_rank : ∃ rank : Game → ℕ, ∀ g, (∀ o, ¬ Ended g o) →
    ∀ m, rank (g.next m) < rank g := by
  classical
  let : Finite Position := positions_finite
  let : Fintype Position := Fintype.ofFinite Position
  refine ⟨fun g => ∑ p : Position, (4 - g.earlier.count p), ?_⟩
  intro g live m
  have room : g.earlier.count g.pos < 4 := by
    by_contra! h
    have copies : (List.replicate 5 g.pos).Sublist (g.pos :: g.earlier) := by
      apply (List.replicate_sublist_iff ..).2
      simpa using h
    have repeated : Repeated 5 g := by
      refine ⟨_, copies, List.length_replicate, ?_⟩
      intro q hq
      obtain rfl := List.eq_of_mem_replicate hq
      exact ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩
    by_cases hm : Checkmate g.pos
    · exact live _ (Or.inl ⟨hm, rfl⟩)
    · exact live .draw (Or.inr ⟨hm, rfl, Or.inr (Or.inr (Or.inl repeated))⟩)
  apply Finset.sum_lt_sum
  · intro p _
    by_cases eq : g.pos = p
    · subst p
      simp [Game.next]
      omega
    · simp [Game.next, eq]
  · refine ⟨g.pos, Finset.mem_univ _, ?_⟩
    simp [Game.next]
    omega

theorem clock_region_suffices (c : Color) (S : Position → Nat → Prop)
    (closed : ∀ p k, S p k →
      (p.turn = c → ¬ Checkmate p) ∧
      (k < 150 → (∃ m, Legal p m) →
        let next := fun m : Move =>
          if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 0 else k+1
        if p.turn = c then
          100 ≤ k ∨ ∃ m, Legal p m ∧ (100 ≤ next m ∨ S (play p m) (next m))
        else ∀ m, Legal p m → S (play p m) (next m))) :
    ∀ g : Game, S g.pos g.clock → Guarantees c (fun o => o ≠ winOf c.other) g := by
  obtain ⟨rank,decreases⟩ := live_rank
  intro g
  induction g using (measure rank).wf.induction with
  | h g ih =>
    intro member
    obtain ⟨safe,step⟩ := closed _ _ member
    have draw_ok : Outcome.draw ≠ winOf c.other := by cases c <;> simp [winOf,Color.other]
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      apply Guarantees.ended he
      rcases he with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
      · cases ht : g.pos.turn <;> cases c <;> first | exact (safe ht mate).elim | simp [winOf,Color.other]
      · exact draw_ok
    · have live : ∀ o, ¬ Ended g o := fun o ho => done ⟨o,ho⟩
      have nm : ¬ Checkmate g.pos := fun mat => live _ (.inl ⟨mat,rfl⟩)
      have under : g.clock < 150 := Nat.lt_of_not_ge (fun late => live .draw
        (.inr ⟨nm,rfl,.inr (.inr (.inr late))⟩))
      have has : ∃ m, Legal g.pos m := by
        by_contra absent
        by_cases ck : InCheck g.pos.board g.pos.turn
        · exact nm ⟨ck,absent⟩
        · exact live .draw (.inr ⟨nm,rfl,.inl ⟨ck,absent⟩⟩)
      have cont := step under has
      dsimp only at cont
      by_cases turn : g.pos.turn = c
      · rw [if_pos turn] at cont
        rcases cont with now | ⟨m,hm,early|inside⟩
        · exact .claim live turn (.inr (.inl now)) draw_ok
        · exact .claim live turn (.inr (.inr ⟨m,hm,.inr early⟩)) draw_ok
        · exact .move m live turn hm (ih _ (decreases g live m) inside)
      · rw [if_neg turn] at cont
        exact .reply live turn (fun _ => draw_ok)
          (fun m hm => ih _ (decreases g live m) (cont m hm))

theorem threshold_suffices (c : Color) (L : Position → Nat)
    (verified : ∀ p, L p ≤ 150 →
      (p.turn = c → ¬ Checkmate p) ∧
      (L p < 150 → (∃ m, Legal p m) →
        let next := fun m : Move =>
          if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 0 else L p + 1
        if p.turn = c then
          100 ≤ L p ∨ ∃ m, Legal p m ∧ (100 ≤ next m ∨ L (play p m) ≤ next m)
        else ∀ m, Legal p m → L (play p m) ≤ next m)) :
    ∀ g : Game, L g.pos ≤ g.clock ∧ L g.pos ≤ 150 → Guarantees c (fun o => o ≠ winOf c.other) g := by
  apply clock_region_suffices c (fun p k => L p ≤ k ∧ L p ≤ 150)
  intro p k member
  obtain ⟨lower,eligible⟩ := member
  obtain ⟨safe,step⟩ := verified p eligible
  refine ⟨safe,?_⟩
  intro under moves
  have atLabel : L p < 150 := lt_of_le_of_lt lower under
  have cont := step atLabel moves
  dsimp only at cont ⊢
  let tick (m : Move) (j : Nat) :=
    if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 0 else j+1
  have monotone (m : Move) : tick m (L p) ≤ tick m k := by unfold tick; split <;> omega
  have bounded (m : Move) : tick m (L p) ≤ 150 := by unfold tick; split <;> omega
  have liftMove (m : Move) (h : L (play p m) ≤ tick m (L p)) :
      L (play p m) ≤ tick m k ∧ L (play p m) ≤ 150 :=
    ⟨h.trans (monotone m),h.trans (bounded m)⟩
  by_cases turn : p.turn = c
  · rw [if_pos turn] at cont ⊢
    rcases cont with now | ⟨m,hm,early|inside⟩
    · exact .inl (now.trans lower)
    · exact .inr ⟨m,hm,.inl (early.trans (monotone m))⟩
    · exact .inr ⟨m,hm,.inr (liftMove m inside)⟩
  · rw [if_neg turn] at cont ⊢
    exact fun m hm => liftMove m (cont m hm)

theorem main : H1 → H2 → type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  rintro ⟨W,startW,_,white⟩ ⟨B,startB,_,black⟩
  apply And.intro
  · apply threshold_suffices .white W white initial
    rw [startW]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · apply threshold_suffices .black B black initial
    rw [startB]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩

end OMA.R_wp_first_move_advantage_in_chess_R3
