import OMAStatements.S_wp_first_move_advantage_in_chess

-- Reduction wp-first-move-advantage-in-chess.R1 of Outcome of perfectly played chess
-- Credit: @ipt01titus
-- Safety regions may overlap. Cycles within either region are allowed. The fivefold rule
-- supplies termination independently of the strategy, using all of the official draw rules.

namespace OMA.R_wp_first_move_advantage_in_chess_R1

open OMA.S_wp_first_move_advantage_in_chess

-- Find a region containing the start, excluding checkmate against White, where White
-- can remain or claim and Black cannot leave through a legal move in a live game.
def H1 : Prop :=
  ∃ S : Set Game, initial ∈ S ∧ ∀ g ∈ S,
    (g.pos.turn = .white → ¬ Checkmate g.pos) ∧
    ((∀ o, ¬ Ended g o) →
      (g.pos.turn = .white → CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ g.next m ∈ S) ∧
      (g.pos.turn = .black → ∀ m, Legal g.pos m → g.next m ∈ S))

-- Find the corresponding region for Black; a reply can depend on the entire history.
def H2 : Prop :=
  ∃ S : Set Game, initial ∈ S ∧ ∀ g ∈ S,
    (g.pos.turn = .black → ¬ Checkmate g.pos) ∧
    ((∀ o, ¬ Ended g o) →
      (g.pos.turn = .black → CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ g.next m ∈ S) ∧
      (g.pos.turn = .white → ∀ m, Legal g.pos m → g.next m ∈ S))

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

theorem region_suffices (c : Color) (S : Set Game)
    (closed : ∀ g ∈ S,
      (g.pos.turn = c → ¬ Checkmate g.pos) ∧
      ((∀ o, ¬ Ended g o) →
        (g.pos.turn = c → CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ g.next m ∈ S) ∧
        (g.pos.turn = c.other → ∀ m, Legal g.pos m → g.next m ∈ S))) :
    ∀ g ∈ S, Guarantees c (fun o => o ≠ winOf c.other) g := by
  classical
  obtain ⟨rank, decreases⟩ := live_rank
  intro g
  induction g using (measure rank).wf.induction with
  | h g ih =>
    intro hg
    obtain ⟨safe, step⟩ := closed g hg
    have draw_ok : Outcome.draw ≠ winOf c.other := by cases c <;> simp [winOf, Color.other]
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o, ho⟩ := done
      apply Guarantees.ended ho
      rcases ho with ⟨mate, rfl⟩ | ⟨_, rfl, _⟩
      · cases ht : g.pos.turn <;> cases c <;> first | exact (safe ht mate).elim | simp [winOf, Color.other]
      · exact draw_ok
    · have live : ∀ o, ¬ Ended g o := fun o ho => done ⟨o, ho⟩
      obtain ⟨own, opp⟩ := step live
      by_cases turn : g.pos.turn = c
      · rcases own turn with claim | ⟨m, legal, inside⟩
        · exact Guarantees.claim live turn claim draw_ok
        · exact Guarantees.move m live turn legal (ih _ (decreases g live m) inside)
      · have turn' : g.pos.turn = c.other := by
          cases ht : g.pos.turn <;> cases c <;> simp_all [Color.other]
        exact Guarantees.reply live turn (fun _ => draw_ok)
          (fun m legal => ih _ (decreases g live m) (opp turn' m legal))

theorem main : H1 → H2 → type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  rintro ⟨W, startW, white⟩ ⟨B, startB, black⟩
  exact ⟨region_suffices .white W white initial startW,
    region_suffices .black B black initial startB⟩

end OMA.R_wp_first_move_advantage_in_chess_R1
