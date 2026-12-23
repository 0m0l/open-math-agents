import OMAStatements.S_wp_first_move_advantage_in_chess

-- Reduction wp-first-move-advantage-in-chess.R2 of Outcome of perfectly played chess
-- Credit: @ipt01titus

namespace OMA.R_wp_first_move_advantage_in_chess_R2
open OMA.S_wp_first_move_advantage_in_chess

/-- A finite family of regions for White. Region zero is unrestricted.
At each positive depth White can claim or choose a move into the next
region, and every legal Black reply enters that region. -/
def H1 : Prop :=
  ∃ S : ℕ → Game → Prop, S 11801 initial ∧
    ∀ n g, S (n+1) g →
      (Checkmate g.pos → g.pos.turn ≠ .white) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .white then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m))

/-- The corresponding bounded nonloss region for Black. -/
def H2 : Prop :=
  ∃ S : ℕ → Game → Prop, S 11801 initial ∧
    ∀ n g, S (n+1) g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m))

/-- A rank on legally reachable positions and their game histories. For each
defender it decreases until a claim is available on that defender's turn
or a dead position is reached. -/
def H3 : Prop :=
  ∃ D : Position → Prop, ∃ rank : Color → Game → ℕ,
    D initial.pos ∧ (∀ c, rank c initial ≤ 11800) ∧
    ∀ c g m, D g.pos → Legal g.pos m →
      D (g.next m).pos ∧ (¬ Dead (g.next m).pos →
        (g.pos.turn = c → ¬ CanClaimDraw g) → rank c (g.next m) < rank c g)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  classical
  rintro ⟨W,startW,white⟩ ⟨B,startB,black⟩ ⟨D,rank,initialD,initialRank,descend⟩
  have certify (c : Color) (S : ℕ → Game → Prop)
      (step : ∀ n g, S (n+1) g →
        (Checkmate g.pos → g.pos.turn ≠ c) ∧
        ((∀ o, ¬ Ended g o) →
          if g.pos.turn = c then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
          else ∀ m, Legal g.pos m → S n (g.next m))) :
      ∀ n g, rank c g < n → D g.pos → S n g → Guarantees c (fun o => o ≠ winOf c.other) g := by
    have draw_ok : Outcome.draw ≠ winOf c.other := by cases c <;> simp [Color.other,winOf]
    intro n
    induction n with
    | zero => intro g less; omega
    | succ n ih =>
      intro g bound inside region
      obtain ⟨safe,transition⟩ := step n g region
      by_cases endgame : ∃ o, Ended g o
      · obtain ⟨o,finished⟩ := endgame
        apply Guarantees.ended finished
        rcases finished with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
        · have distinct := safe mate
          cases turn : g.pos.turn <;> cases c <;> simp_all [Color.other,winOf]
        · exact draw_ok
      have live : ∀ o, ¬ Ended g o := fun o done => endgame ⟨o,done⟩
      have continueMove (m : Move) (legal : Legal g.pos m) (nextRegion : S n (g.next m))
          (noClaim : g.pos.turn = c → ¬ CanClaimDraw g) :
          Guarantees c (fun o => o ≠ winOf c.other) (g.next m) := by
        by_cases dead : Dead (g.next m).pos
        · have noMate : ¬ Checkmate (g.next m).pos := fun mate => dead ⟨_,.refl,mate⟩
          exact Guarantees.ended (o := .draw)
            (Or.inr ⟨noMate,rfl,Or.inr (Or.inl dead)⟩) draw_ok
        · obtain ⟨nextD,lower⟩ := descend c g m inside legal
          have lt := lower dead noClaim
          exact ih _ (by omega) nextD nextRegion
      have moves := transition live
      by_cases turn : g.pos.turn = c
      · by_cases claim : CanClaimDraw g
        · exact Guarantees.claim live turn claim draw_ok
        · rw [if_pos turn] at moves
          obtain ⟨m,legal,nextRegion⟩ := moves.resolve_left claim
          exact Guarantees.move m live turn legal (continueMove m legal nextRegion (fun _ => claim))
      · rw [if_neg turn] at moves
        exact Guarantees.reply live turn (fun _ => draw_ok)
          (fun m legal => continueMove m legal (moves m legal) (fun own => (turn own).elim))
  exact ⟨certify .white W white 11801 initial (Nat.lt_succ_of_le (initialRank .white)) initialD startW,
    certify .black B black 11801 initial (Nat.lt_succ_of_le (initialRank .black)) initialD startB⟩

end OMA.R_wp_first_move_advantage_in_chess_R2
