import OMAReductions.R_wp_first_move_advantage_in_chess_R2

-- Credit: @ipt01titus

-- A finite rank for the official fifty-move draw claim, with eight initial pawn-file deductions.

namespace ChessMoveDecisions
open OMA.S_wp_first_move_advantage_in_chess

private def strictly (x y z : ℤ) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

private def middle (a m c : Square) : Prop :=
  (fileOf a = fileOf c ∧ fileOf m = fileOf a ∧ strictly (rankOf a) (rankOf m) (rankOf c)) ∨
  (strictly (fileOf a) (fileOf m) (fileOf c) ∧
    ((rankOf m = rankOf a ∧ rankOf c = rankOf a) ∨
    (rankOf m - rankOf a = fileOf m - fileOf a ∧ rankOf c - rankOf a = fileOf c - fileOf a) ∨
    (rankOf m - rankOf a = fileOf a - fileOf m ∧ rankOf c - rankOf a = fileOf a - fileOf c))) ∨
  (fileOf a = fileOf c ∧ rankOf a = rankOf c ∧ fileOf m = fileOf a ∧ rankOf m = rankOf a)

private theorem middle_iff (a m c : Square) : middle a m c ↔ Between a m c := by
  constructor
  · intro h
    rcases h with ⟨_, _, hi | hi⟩ | ⟨lo | lo, flat | up | down⟩ | same
    · exact ⟨0, 1, rankOf m - rankOf a, rankOf c - rankOf a, by simp_all⟩
    · exact ⟨0, -1, rankOf a - rankOf m, rankOf a - rankOf c, by simp_all⟩
    · exact ⟨1, 0, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all⟩
    · exact ⟨1, 1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨1, -1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨-1, 0, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all⟩
    · exact ⟨-1, -1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨-1, 1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨0, 0, 1, 2, by simp_all⟩
  · rintro ⟨dx, dy, k, n, hx, hy, hk, hkn, hm, hr, hc, hcr⟩
    have X : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have Y : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases X with rfl | rfl | rfl <;> rcases Y with rfl | rfl | rfl <;>
      simp only [Int.mul_neg, mul_one, mul_zero, add_zero] at * <;>
      unfold middle strictly <;> omega

instance (a m c : Square) : Decidable (Between a m c) := by
  let : Decidable (middle a m c) := by unfold middle strictly; infer_instance
  exact decidable_of_iff _ (middle_iff a m c)
instance (b : Board) (a c : Square) : Decidable (Clear b a c) := by unfold Clear; infer_instance
instance (b : Board) (pc : Piece) (a c : Square) : Decidable (Reaches b pc a c) := by
  cases pc with
  | mk color kind =>
    cases kind <;> simp only [Reaches, KingStep, RookLine, BishopLine, KnightJump, PawnDiagonal] <;> infer_instance

private def existsPiece (s : Option Piece) (P : Piece → Prop) [DecidablePred P] :
    Decidable (∃ q, s = some q ∧ P q) := by
  cases s with
  | none => exact isFalse (by simp)
  | some q => exact decidable_of_iff (P q) (by simp)
instance (b : Board) (col : Color) (c : Square) : Decidable (Attacked b col c) := by
  unfold Attacked
  let : DecidablePred (fun a => ∃ pc, b a = some pc ∧ pc.color = col ∧ Reaches b pc a c) :=
    fun a => existsPiece (b a) _
  infer_instance
instance (b : Board) (col : Color) : Decidable (InCheck b col) := by unfold InCheck; infer_instance
end ChessMoveDecisions

namespace ChessPawnHistory
open OMA.S_wp_first_move_advantage_in_chess

def advance (c : Color) (s : Square) : ℤ :=
  match c with
  | .white => rankOf s
  | .black => 7 - rankOf s

private theorem update_pawn {b : Board} {c : Color} {t s : Square} {v : Option Piece}
    (hv : v ≠ some ⟨c,.pawn⟩)
    (h : Function.update b s v t = some ⟨c,.pawn⟩) : b t = some ⟨c,.pawn⟩ := by
  by_cases e : t = s <;> simp_all

private theorem play_pawn_source {p : Position} {m : Move} {c : Color} {t : Square}
    (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
    (t = m.dst ∧ (p.board m.src).map (fun pc => match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece) | none => pc) = some ⟨c,.pawn⟩) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have hb : b₂ t = some ⟨c,.pawn⟩ := by
    change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _ at h
    split at h
    · exact update_pawn (by simp) (update_pawn (by simp) h)
    · split at h
      · exact update_pawn (by simp) (update_pawn (by simp) h)
      · exact h
  have hb₁ : b₁ t = some ⟨c,.pawn⟩ := by
    dsimp only [b₂] at hb
    split at hb
    · exact update_pawn (by simp) hb
    · exact hb
  by_cases ed : t = m.dst
  · exact Or.inr ⟨ed, by change moved = _; simpa only [b₁, ed, Function.update_self] using hb₁⟩
  · have hh : Function.update p.board m.src none t = some ⟨c,.pawn⟩ := by
      simpa only [b₁, Function.update_of_ne ed] using hb₁
    by_cases es : t = m.src
    · simp [es] at hh
    · exact Or.inl ⟨es, by simpa only [Function.update_of_ne es] using hh⟩

private theorem pawn_advanced {p : Position} {m : Move} (hm : PawnMove p m) :
    advance p.turn m.src < advance p.turn m.dst := by
  rcases hm.1 with a|a|a
  · have h := a.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.2.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.1.2
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega

private theorem no_pawn_promotion {p : Position} {m : Move} (hm : PseudoLegal p m) :
    m.promotion ≠ some .pawn := by
  obtain ⟨pc, _, _, _, how⟩ := hm
  split at how
  · have h := how.2
    split at h <;> simp_all
    rcases h with h | h | h | h <;> simp_all
  · simp [how.1]

/-- Every surviving pawn either already stood here or arrived from a strictly
earlier rank in its own direction. This covers promotion, en passant and castling. -/
theorem pawn_trace {p : Position} {m : Move} {c : Color} {t : Square}
    (hl : Legal p m) (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
      (t = m.dst ∧ p.board m.src = some ⟨c,.pawn⟩ ∧ advance c m.src < advance c t) := by
  rcases play_pawn_source h with ho | ⟨rfl, moved⟩
  · exact Or.inl ho
  have no := no_pawn_promotion hl.1
  obtain ⟨pc, hs, turn, _, how⟩ := hl.1
  cases pr : m.promotion with
  | some k =>
    simp [hs, pr] at moved
    obtain ⟨_, rfl⟩ := moved
    exact (no pr).elim
  | none =>
    have eq : pc = ⟨c,.pawn⟩ := by simpa [hs, pr] using moved
    subst pc
    have mp : PawnMove p m := by simpa using how
    change c = p.turn at turn
    exact Or.inr ⟨rfl, hs, turn.symm ▸ pawn_advanced mp⟩

end ChessPawnHistory

namespace ChessCaptureHistory
open OMA.S_wp_first_move_advantage_in_chess
open Finset

def occupied : Option Piece → ℤ
  | none => 0
  | some _ => 1
def material (b : Board) : ℤ := ∑ s, occupied (b s)

theorem occ_nonnegative (v : Option Piece) : 0 ≤ occupied v := by cases v <;> simp [occupied]
theorem occ_pos {v : Option Piece} (h : v ≠ none) : occupied v = 1 := by cases v <;> simp_all [occupied]
theorem material_update (b : Board) (s : Square) (v : Option Piece) :
    material (Function.update b s v) = material b + occupied v - occupied (b s) := by
  let f := fun t => occupied (Function.update b s v t)
  let k := fun t => occupied (b t)
  have he : (∑ t ∈ univ.erase s, f t) = ∑ t ∈ univ.erase s, k t := by
    apply sum_congr rfl
    intro t ht
    simp [f,k,Function.update_of_ne (mem_erase.mp ht).1]
  have h₁ := univ.sum_erase_add f (mem_univ s)
  have h₂ := univ.sum_erase_add k (mem_univ s)
  change (∑ t, f t) = (∑ t, k t) + _ - _
  have hf : f s = occupied v := by simp [f]
  have hk : k s = occupied (b s) := rfl
  omega

private theorem rook_shift (b : Board) (a t : Square) (c : Color)
    (h : b a = some ⟨c,.rook⟩) :
    material (Function.update (Function.update b a none) t (some ⟨c,.rook⟩)) ≤ material b := by
  rw [material_update, material_update, h]
  have := occ_nonnegative (Function.update b a none t)
  simp only [occupied] at *
  omega

theorem short_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (6, homeRank p.turn)) :
    p.board (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · exact castle.2.2.2.2.1
  · have := castle.2.1
    simp [t] at this

theorem long_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (2, homeRank p.turn)) :
    p.board (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · have := castle.2.1
    simp [t] at this
  · exact castle.2.2.2.2.1

theorem material_move {p : Position} {m : Move} (hm : Legal p m) :
    material (play p m).board ≤ material p.board - occupied (p.board m.dst) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : material b₁ = material p.board - occupied (p.board m.dst) := by
    dsimp only [b₁]
    rw [material_update, material_update, Function.update_of_ne sep, hs]
    simp [moved, hs, occupied]
  have ep : material b₂ ≤ material b₁ := by
    dsimp only [b₂]
    split
    · rw [material_update]
      have := occ_nonnegative (b₁ (m.dst.1,m.src.2))
      simp only [occupied] at *
      omega
    · rfl
  rw [← base]
  apply le_trans _ ep
  change material (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · rename_i h
    obtain ⟨hk, hsrc, hdst⟩ := h
    apply rook_shift
    have old := short_rook hm hk hsrc hdst
    have epOff : b₂ = b₁ := by simp [b₂, hk]
    simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
  · split
    · rename_i h
      obtain ⟨hk,hsrc,hdst⟩ := h
      apply rook_shift
      have old := long_rook hm hk hsrc hdst
      have epOff : b₂ = b₁ := by simp [b₂, hk]
      simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
    · rfl

end ChessCaptureHistory

namespace ChessBareKing
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory

def Allowed (c : Color) (v : Option Piece) : Prop :=
  ∀ pc, v = some pc → pc.color = c → pc.kind = .king
def Bare (c : Color) (b : Board) : Prop := ∀ s, Allowed c (b s)
def LastSafe (p : Position) : Prop := ¬ InCheck p.board p.turn.other

private theorem empty_allowed (c : Color) : Allowed c none := by simp [Allowed]
private theorem update_bare {b : Board} {c : Color} (bare : Bare c b) {v : Option Piece}
    (good : Allowed c v) (s : Square) : Bare c (Function.update b s v) := by
  intro t
  by_cases eq : t = s
  · simpa [eq] using good
  · simpa [Function.update_of_ne eq] using bare t

theorem bare_next {p : Position} {m : Move} {c : Color} (hm : Legal p m) (bare : Bare c p.board) :
    Bare c (play p m).board := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, _, how⟩ := hm.1
  have good : Allowed c moved := by
    intro q hq cq
    cases pr : m.promotion with
    | none =>
      have eq : pc = q := by simpa [moved, hs, pr] using hq
      subst q
      exact bare _ _ hs cq
    | some k =>
      have eq : (⟨pc.color,k⟩ : Piece) = q := by simpa [moved, hs, pr] using hq
      subst q
      have king := bare _ _ hs cq
      have notPawn : pc.kind ≠ .pawn := by simp [king]
      rw [if_neg notPawn] at how
      simp [how.1] at pr
  have b1good : Bare c b₁ := update_bare (update_bare bare (empty_allowed _) _) good _
  have b2good : Bare c b₂ := by
    dsimp only [b₂]
    split
    · exact update_bare b1good (empty_allowed _) _
    · exact b1good
  change Bare c (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂))
  split
  · rename_i h
    obtain ⟨hk,src,dst⟩ := h
    have rook := short_rook hm hk src dst
    apply update_bare (update_bare b2good (empty_allowed _) _)
    intro q eq col
    cases eq
    exact bare _ _ rook col
  · split
    · rename_i h
      obtain ⟨hk,src,dst⟩ := h
      have rook := long_rook hm hk src dst
      apply update_bare (update_bare b2good (empty_allowed _) _)
      intro q eq col
      cases eq
      exact bare _ _ rook col
    · exact b2good

theorem last_safe_next {p : Position} {m : Move} (hm : Legal p m) : LastSafe (play p m) := by
  have eq : p.turn.other.other = p.turn := by cases p.turn <;> rfl
  change ¬ InCheck (play p m).board p.turn.other.other
  rw [eq]
  exact hm.2

private theorem king_step_symm {s t : Square} (h : KingStep s t) : KingStep t s := by
  have swap (a b : ℤ) : (b-a).natAbs = (a-b).natAbs := by
    rw [show b-a = -(a-b) by omega, Int.natAbs_neg]
  exact ⟨h.1.symm, by simpa only [fileDist, swap (fileOf s) (fileOf t)] using h.2.1,
    by simpa only [rankDist, swap (rankOf s) (rankOf t)] using h.2.2⟩

theorem bare_check_is_mutual {b : Board} {c : Color} (bare : Bare c.other b) (check : InCheck b c) :
    InCheck b c.other := by
  obtain ⟨k, hk, s, pc, hs, col, att⟩ := check
  have kind := bare s pc hs col
  have eq : pc = ⟨c.other,.king⟩ := by cases pc; simp_all
  subst pc
  refine ⟨s,hs,k,⟨c,.king⟩,hk,?_,king_step_symm att⟩
  cases c <;> rfl

theorem both_bare_dead {p : Position} (w : Bare .white p.board) (b : Bare .black p.board)
    (safe : LastSafe p) : Dead p := by
  rintro ⟨q,path,mate⟩
  have all : Bare .white q.board ∧ Bare .black q.board ∧ LastSafe q := by
    clear mate
    induction path with
    | refl => exact ⟨w,b,safe⟩
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact ⟨bare_next hm ih.1,bare_next hm ih.2.1,last_safe_next hm⟩
  have bare : Bare q.turn.other q.board := by cases q.turn <;> first | exact all.1 | exact all.2.1
  exact all.2.2 (bare_check_is_mutual bare mate.1)

end ChessBareKing

namespace ChessKingsPersist
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory

/-- The extra square erased by an en-passant capture holds the last mover's pawn. -/
def EpSound (p : Position) : Prop :=
  ∀ s d : Square, p.enPassant = some d → PawnDiagonal p.turn s d →
    p.board (d.1,s.2) = some ⟨p.turn.other,.pawn⟩

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private theorem file_eq {s t : Square} (h : fileOf s = fileOf t) : s.1 = t.1 :=
  Fin.ext (by unfold fileOf at h; exact_mod_cast h)

private theorem ep_geometry {p : Position} {m : Move} (pawn : PawnMove p m)
    (rank : m.src.2 = pawnRank p.turn) (dist : rankDist m.src m.dst = 2) :
    m.dst.1 = m.src.1 ∧ m.promotion = none ∧
      ∀ s : Square, PawnDiagonal p.turn.other s (m.src.1,passedRank p.turn) →
        s.2 = m.dst.2 := by
  have two : fileOf m.dst = fileOf m.src ∧ rankOf m.dst = rankOf m.src + 2 * forward p.turn := by
    rcases pawn.1 with h | h | h
    · have step := h.2.1
      cases ht : p.turn <;> simp [ht,forward,rankDist,step] at dist
    · exact ⟨h.1,h.2.2.1⟩
    · have step := h.1.2
      cases ht : p.turn <;> simp [ht,forward,rankDist,step] at dist
  have step := two.2
  have src : m.src.2.val = (pawnRank p.turn).val := congrArg Fin.val rank
  have near : m.dst.2 ≠ lastRank p.turn := by
    intro eq
    have tar := congrArg Fin.val eq
    cases t : p.turn <;> simp [t,pawnRank,lastRank,rankOf,forward] at * <;> omega
  refine ⟨file_eq two.1,by simpa [near] using pawn.2,?_⟩
  intro s diag
  have relation := diag.2
  apply Fin.ext
  cases t : p.turn <;> simp [t,pawnRank,passedRank,rankOf,forward,Color.other] at * <;> omega

theorem ep_next {p : Position} {m : Move} (hm : Legal p m) : EpSound (play p m) := by
  intro s d ep diag
  change (if _ then some (m.src.1,passedRank p.turn) else none) = some d at ep
  split at ep
  · rename_i h
    obtain ⟨pawn,start,dist⟩ := h
    cases ep
    obtain ⟨file,prom,ranks⟩ := ep_geometry (as_pawn hm pawn) start dist
    have sq : (m.src.1,s.2) = m.dst := Prod.ext file.symm (ranks s diag)
    change (play p m).board (m.src.1,s.2) = some ⟨p.turn.other.other,.pawn⟩
    rw [sq]
    have other : p.turn.other.other = p.turn := by cases p.turn <;> rfl
    simp [play,pawn,prom,file,other]
  · contradiction

private theorem cannot_take_king {p : Position} {m : Move} (hm : Legal p m)
    (safe : ChessBareKing.LastSafe p) (c : Color) : p.board m.dst ≠ some ⟨c,.king⟩ := by
  intro h
  obtain ⟨pc, hs, turn, dst, how⟩ := hm.1
  have diff := dst _ h
  change c ≠ p.turn at diff
  have co : c = p.turn.other := by cases c <;> cases t : p.turn <;> simp_all [Color.other]
  subst c
  have other : p.turn.other.other = p.turn := by cases p.turn <;> rfl
  apply safe
  refine ⟨m.dst,h,m.src,pc,hs,turn.trans other.symm,?_⟩
  split at how
  · rename_i pawn
    change PawnMove p m at how
    rcases how.1 with straight | double | diagonal
    · simp [straight.2.2] at h
    · simp [double.2.2.2.1] at h
    · simpa [Reaches,pawn,turn] using diagonal.1
  · rcases how.2 with normal | ⟨_,short | long⟩
    · exact normal
    · rw [short.2.1,short.2.2.2.2.2.2.1] at h
      contradiction
    · rw [long.2.1,long.2.2.2.2.2.2.1] at h
      contradiction

theorem castle_short {p : Position} {m : Move} (hm : Legal p m)
    (king : p.board m.src = some ⟨p.turn,.king⟩) (src : m.src = (4,homeRank p.turn))
    (dst : m.dst = (6,homeRank p.turn)) : CastleShort p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [king] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (short | long)
  · have := step.2.1
    norm_num [src,dst,fileDist,fileOf] at this
  · exact short
  · have := long.2.1
    simp [dst] at this

theorem castle_long {p : Position} {m : Move} (hm : Legal p m)
    (king : p.board m.src = some ⟨p.turn,.king⟩) (src : m.src = (4,homeRank p.turn))
    (dst : m.dst = (2,homeRank p.turn)) : CastleLong p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [king] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (short | long)
  · have := step.2.1
    norm_num [src,dst,fileDist,fileOf] at this
  · have := short.2.1
    simp [dst] at this
  · exact long

theorem king_next {p : Position} {m : Move} (hm : Legal p m)
    (safe : ChessBareKing.LastSafe p) (ep : EpSound p) (c : Color)
    (king : ∃ k, p.board k = some ⟨c,.king⟩) :
    ∃ k, (play p m).board k = some ⟨c,.king⟩ := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨k,hk⟩ := king
  have base : ∃ t, b₁ t = some ⟨c,.king⟩ := by
    by_cases atSrc : k = m.src
    · subst k
      obtain ⟨pc, hs, _, _, how⟩ := hm.1
      rw [hk] at hs
      cases hs
      simp only [reduceCtorEq,if_false] at how
      exact ⟨m.dst,by simp [b₁,moved,hk,how.1]⟩
    · have atDst : k ≠ m.dst := fun e => cannot_take_king hm safe c (e ▸ hk)
      exact ⟨k,by simp [b₁,Function.update_of_ne atSrc,Function.update_of_ne atDst,hk]⟩
  obtain ⟨t,ht⟩ := base
  have mid : b₂ t = some ⟨c,.king⟩ := by
    dsimp only [b₂]
    split
    · rename_i h
      obtain ⟨pawn,file,empty⟩ := h
      have move := (as_pawn hm pawn).1
      have geom : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
        rcases move with straight | double | ⟨diag,capture | target⟩
        · exact (file (file_eq straight.1).symm).elim
        · exact (file (file_eq double.1).symm).elim
        · obtain ⟨_,h,_⟩ := capture
          simp [empty] at h
        · exact ⟨diag,target⟩
      have victim := ep m.src m.dst geom.2 geom.1
      have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
      have dd : (m.dst.1,m.src.2) ≠ m.dst := by
        intro eq
        have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
        have step := geom.1.2
        cases col : p.turn <;> simp [col,forward,rankOf] at * <;> omega
      have v : b₁ (m.dst.1,m.src.2) = some ⟨p.turn.other,.pawn⟩ := by
        simp [b₁,Function.update_of_ne dd,Function.update_of_ne ds,victim]
      have ne : t ≠ (m.dst.1,m.src.2) := by intro eq; subst t; simp [v] at ht
      rwa [Function.update_of_ne ne]
    · exact ht
  refine ⟨t,?_⟩
  change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _
  split
  · rename_i h
    obtain ⟨king,src,dst⟩ := h
    have castle := castle_short hm king src dst
    have noep : b₂ = b₁ := by simp [b₂,king]
    have rook : b₂ (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
      simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.1
    have empty : b₂ (5,homeRank p.turn) = none := by
      simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.2.1
    have a : t ≠ (7,homeRank p.turn) := by intro eq; subst t; simp [rook] at mid
    have b : t ≠ (5,homeRank p.turn) := by intro eq; subst t; simp [empty] at mid
    rwa [Function.update_of_ne b,Function.update_of_ne a]
  · split
    · rename_i h
      obtain ⟨king,src,dst⟩ := h
      have castle := castle_long hm king src dst
      have noep : b₂ = b₁ := by simp [b₂,king]
      have rook : b₂ (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
        simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.1
      have empty : b₂ (3,homeRank p.turn) = none := by
        simpa [noep,b₁,src,dst,Function.update_apply] using castle.2.2.2.2.2.2.2.1
      have a : t ≠ (0,homeRank p.turn) := by intro eq; subst t; simp [rook] at mid
      have b : t ≠ (3,homeRank p.turn) := by intro eq; subst t; simp [empty] at mid
      rwa [Function.update_of_ne b,Function.update_of_ne a]
    · exact mid

structure Valid (p : Position) : Prop where
  lastSafe : ChessBareKing.LastSafe p
  ep : EpSound p
  kings : ∀ c : Color, ∃ k, p.board k = some ⟨c,.king⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem initial_valid : Valid initial.pos := by
  constructor
  · change ¬ InCheck initial.pos.board .black
    decide
  · intro s d h
    cases h
  · intro c
    cases c with
    | white => exact ⟨(4,0),rfl⟩
    | black => exact ⟨(4,7),rfl⟩

theorem next_valid {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    Valid (play p m) :=
  ⟨ChessBareKing.last_safe_next hm,ep_next hm,fun c => king_next hm v.lastSafe v.ep c (v.kings c)⟩

theorem dead_of_material_le_two {p : Position} (v : Valid p) (few : material p.board ≤ 2) :
    Dead p := by
  obtain ⟨w,hw⟩ := v.kings .white
  obtain ⟨b,hb⟩ := v.kings .black
  have wb : w ≠ b := by intro eq; subst w; simp [hb] at hw
  have bare (c : Color) : ChessBareKing.Bare c p.board := by
    intro s pc eq _
    by_contra nonking
    have sw : s ≠ w := by intro e; subst s; rw [hw] at eq; cases eq; exact nonking rfl
    have sb : s ≠ b := by intro e; subst s; rw [hb] at eq; cases eq; exact nonking rfl
    have sub : ({s,w,b} : Finset Square) ⊆ Finset.univ := Finset.subset_univ _
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => occupied (p.board t)) sub
      (by intro t _ _; exact occ_nonnegative _)
    change _ ≤ material p.board at bound
    simp [sw,sb,wb,eq,hw,hb,occupied] at bound
    omega
  exact ChessBareKing.both_bare_dead (bare .white) (bare .black) v.lastSafe

end ChessKingsPersist

namespace ChessResourceBudget
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessCaptureHistory
open Finset

def distance (c : Color) (s : Square) : ℤ := 7 - advance c s

private theorem distance_nonnegative (c : Color) (s : Square) : 0 ≤ distance c s := by
  have := s.2.isLt
  cases c <;> dsimp [distance, advance, rankOf] <;> omega

private theorem pawn_advances {p : Position} {m : Move} (hm : PawnMove p m) :
    advance p.turn m.src < advance p.turn m.dst := by
  rcases hm.1 with h | h | h
  · have := h.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have := h.2.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have := h.1.2
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega

def squareDistance (c : Color) (p : Position) (s : Square) : ℤ :=
  if p.board s = some ⟨c,.pawn⟩ then distance c s else 0

def pawnMoves (c : Color) (p : Position) : ℤ := ∑ s, squareDistance c p s

theorem square_nonnegative (c : Color) (p : Position) (s : Square) : 0 ≤ squareDistance c p s := by
  unfold squareDistance
  split <;> first | exact distance_nonnegative _ _ | rfl

private theorem pairSum (f : Square → ℤ) {s d : Square} (hd : s ≠ d) :
    (∑ x, f x) = (∑ x ∈ (univ.erase s).erase d, f x) + f d + f s := by
  rw [((univ.erase s).sum_erase_add f (mem_erase.mpr ⟨hd.symm, mem_univ _⟩)),
      univ.sum_erase_add f (mem_univ _)]

private theorem outside {p : Position} {m : Move} {c : Color} (hm : Legal p m)
    (s : Square) (sd : s ≠ m.dst) : squareDistance c (play p m) s ≤ squareDistance c p s := by
  by_cases hp : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm hp with ⟨_, old⟩ | ⟨eq, _⟩
    · simp [squareDistance, hp, old]
    · exact (sd eq).elim
  · simpa [squareDistance, hp] using square_nonnegative c p s

theorem pawn_moves_strict {p : Position} {m : Move} {c : Color}
    (hm : Legal p m) (src : p.board m.src = some ⟨c,.pawn⟩) :
    pawnMoves c (play p m) < pawnMoves c p := by
  obtain ⟨pc, hs, turn, dst, how⟩ := hm.1
  rw [src] at hs
  cases hs
  change c = p.turn at turn
  have pm : PawnMove p m := by simpa using how
  have adv := pawn_advances pm
  rw [← turn] at adv
  have sep : m.src ≠ m.dst := fun e => dst _ (e ▸ src) turn
  have srcgone : (play p m).board m.src ≠ some ⟨c,.pawn⟩ := by
    intro hp
    rcases pawn_trace hm hp with ⟨bad,_⟩ | ⟨bad,_⟩
    · exact bad rfl
    · exact sep bad
  have impossible : p.board m.dst ≠ some ⟨c,.pawn⟩ := fun old => dst _ old turn
  have ss : 0 < distance c m.src := by
    have := distance_nonnegative c m.dst
    unfold distance at *
    omega
  have pair : squareDistance c (play p m) m.dst + squareDistance c (play p m) m.src <
      squareDistance c p m.dst + squareDistance c p m.src := by
    by_cases h : (play p m).board m.dst = some ⟨c,.pawn⟩
    · simp only [squareDistance, h, srcgone, impossible, src, if_false, if_true, distance]
      omega
    · simp only [squareDistance, h, srcgone, impossible, src, if_false, if_true]
      omega
  have rest : (∑ s ∈ (univ.erase m.src).erase m.dst, squareDistance c (play p m) s) ≤
      ∑ s ∈ (univ.erase m.src).erase m.dst, squareDistance c p s :=
    sum_le_sum (fun s hs => outside hm s (mem_erase.mp hs).1)
  unfold pawnMoves
  rw [pairSum _ sep, pairSum (squareDistance c p) sep]
  omega

theorem pawn_moves_le {p : Position} {m : Move} (hm : Legal p m) (c : Color) :
    pawnMoves c (play p m) ≤ pawnMoves c p := by
  by_cases src : p.board m.src = some ⟨c,.pawn⟩
  · exact (pawn_moves_strict hm src).le
  apply sum_le_sum
  intro s _
  by_cases h : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm h with ⟨_,old⟩ | ⟨_,bad,_⟩
    · simp [squareDistance, h, old]
    · exact (src bad).elim
  · simpa [squareDistance, h] using square_nonnegative c p s

/-- Each pawn move or capture spends at least one unit of this budget. -/
def budget (p : Position) : ℤ := pawnMoves .white p + pawnMoves .black p + material p.board

theorem budget_le {p : Position} {m : Move} (hm : Legal p m) :
    budget (play p m) ≤ budget p := by
  have w := pawn_moves_le hm .white
  have b := pawn_moves_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  omega

theorem reset_strict {p : Position} {m : Move} (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have w := pawn_moves_le hm .white
  have b := pawn_moves_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  rcases reset with pawn | capt
  · have s := pawn_moves_strict hm pawn
    cases t : p.turn <;> rw [t] at s <;> omega
  · rw [occ_pos capt] at d
    omega

theorem budget_initial : budget initial.pos = 128 := by decide

end ChessResourceBudget

namespace ChessFacingFiles
open OMA.S_wp_first_move_advantage_in_chess

/-- Some white pawn is strictly below some black pawn on this file. -/
def Facing (p : Position) (f : Fin 8) : Prop :=
  ∃ w b : Fin 8, w < b ∧ p.board (f,w) = some ⟨.white,.pawn⟩ ∧
    p.board (f,b) = some ⟨.black,.pawn⟩

instance (p : Position) (f : Fin 8) : Decidable (Facing p f) := by
  unfold Facing
  infer_instance

def DiagonalPawn (p : Position) (m : Move) : Prop :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1

def TakesPawn (p : Position) (m : Move) : Prop :=
  ∃ s : Square, (s = m.dst ∨ DiagonalPawn p m) ∧
    p.board s = some ⟨p.turn.other,.pawn⟩ ∧
    (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩ ∧
    0 < ChessResourceBudget.distance p.turn.other s

instance (p : Position) (m : Move) : Decidable (DiagonalPawn p m) := by
  unfold DiagonalPawn
  infer_instance

instance (p : Position) (m : Move) : Decidable (TakesPawn p m) := by
  unfold TakesPawn
  infer_instance

end ChessFacingFiles

namespace ChessFacingFiles
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessResourceBudget

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private def basic (p : Position) (m : Move) : Board :=
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  Function.update (Function.update p.board m.src none) m.dst moved

private def epBoard (p : Position) (m : Move) : Board :=
  if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
    Function.update (basic p m) (m.dst.1,m.src.2) none else basic p m

private theorem after_castle {p : Position} {m : Move} {c : Color} {t : Square}
    (hm : Legal p m) (havePawn : epBoard p m t = some ⟨c,.pawn⟩) :
    (play p m).board t = some ⟨c,.pawn⟩ := by
  let b₂ := epBoard p m
  change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _
  change b₂ t = _ at havePawn
  split
  · rename_i h
    obtain ⟨king,src,dst⟩ := h
    have castle := ChessKingsPersist.castle_short hm king src dst
    have noep : b₂ = basic p m := by simp [b₂,epBoard,king]
    have rook : b₂ (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
      simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.1
    have empty : b₂ (5,homeRank p.turn) = none := by
      simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.2.1
    have a : t ≠ (7,homeRank p.turn) := by intro eq; subst t; simp [rook] at havePawn
    have b : t ≠ (5,homeRank p.turn) := by intro eq; subst t; simp [empty] at havePawn
    rwa [Function.update_of_ne b,Function.update_of_ne a]
  · split
    · rename_i h
      obtain ⟨king,src,dst⟩ := h
      have castle := ChessKingsPersist.castle_long hm king src dst
      have noep : b₂ = basic p m := by simp [b₂,epBoard,king]
      have rook : b₂ (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
        simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.1
      have empty : b₂ (3,homeRank p.turn) = none := by
        simpa [noep,basic,src,dst,Function.update_apply] using castle.2.2.2.2.2.2.2.1
      have a : t ≠ (0,homeRank p.turn) := by intro eq; subst t; simp [rook] at havePawn
      have b : t ≠ (3,homeRank p.turn) := by intro eq; subst t; simp [empty] at havePawn
      rwa [Function.update_of_ne b,Function.update_of_ne a]
    · exact havePawn

private theorem diagonal_of_ep {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1)
    (empty : p.board m.dst = none) : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
  have move := (as_pawn hm pawn).1
  rcases move with straight | double | ⟨diag,capture | target⟩
  · have eq := straight.1
    unfold fileOf at eq
    exact (file (Fin.ext (by exact_mod_cast eq.symm))).elim
  · have eq := double.1
    unfold fileOf at eq
    exact (file (Fin.ext (by exact_mod_cast eq.symm))).elim
  · obtain ⟨_,h,_⟩ := capture
    simp [empty] at h
  · exact ⟨diag,target⟩

private theorem stationary_loss {p : Position} {m : Move} {c : Color} {t : Square}
    (hm : Legal p m) (ep : ChessKingsPersist.EpSound p)
    (src : t ≠ m.src) (old : p.board t = some ⟨c,.pawn⟩)
    (gone : (play p m).board t ≠ some ⟨c,.pawn⟩) :
    t.1 = m.dst.1 ∧ c = p.turn.other ∧ (t = m.dst ∨ DiagonalPawn p m) := by
  by_cases dst : t = m.dst
  · subst t
    have ne := hm.1.choose_spec.2.2.1 _ old
    have co : c = p.turn.other := by
      change c ≠ p.turn at ne
      cases c <;> cases h : p.turn <;> simp_all [Color.other]
    exact ⟨rfl,co,.inl rfl⟩
  · have base : basic p m t = some ⟨c,.pawn⟩ := by
      simp [basic,Function.update_of_ne src,Function.update_of_ne dst,old]
    have missing : epBoard p m t ≠ some ⟨c,.pawn⟩ := fun good => gone (after_castle hm good)
    unfold epBoard at missing
    split at missing
    · rename_i cond
      obtain ⟨pawn,file,empty⟩ := cond
      by_cases eq : t = (m.dst.1,m.src.2)
      · subst t
        obtain ⟨diag,target⟩ := diagonal_of_ep hm pawn file empty
        have victim := ep _ _ target diag
        rw [old] at victim
        cases victim
        exact ⟨rfl,rfl,.inr ⟨pawn,file⟩⟩
      · exact (missing (by rwa [Function.update_of_ne eq])).elim
    · exact (missing base).elim

private theorem straight_survives {p : Position} {m : Move} {t : Square}
    (hm : Legal p m) (pawn : p.board m.src = some ⟨p.turn,.pawn⟩)
    (straight : m.src.1 = m.dst.1) (col : m.src.1 = t.1)
    (occupied : p.board t ≠ none) (ahead : advance p.turn m.src < advance p.turn t) :
    advance p.turn m.dst < advance p.turn t ∧ (play p m).board m.dst = some ⟨p.turn,.pawn⟩ := by
  have pm := as_pawn hm pawn
  have file : m.dst.1 = t.1 := straight.symm.trans col
  have order : advance p.turn m.dst < advance p.turn t := by
    rcases pm.1 with single | double | diagonal
    · have dd : m.dst.2.val ≠ t.2.val :=
        fun e => occupied ((Prod.ext file (Fin.ext e) : m.dst = t) ▸ single.2.2)
      have step := single.2.1
      cases co : p.turn <;> simp only [co,advance,rankOf,forward] at * <;> omega
    · have dd : m.dst.2.val ≠ t.2.val :=
        fun e => occupied ((Prod.ext file (Fin.ext e) : m.dst = t) ▸ double.2.2.2.1)
      have mid : t.2.val ≠ (passedRank p.turn).val := by
        intro eq
        have square : t = (m.src.1,passedRank p.turn) := Prod.ext col.symm (Fin.ext eq)
        exact occupied (square ▸ double.2.2.2.2)
      have start := congrArg Fin.val double.2.1
      have step := double.2.2.1
      cases co : p.turn <;> simp [co,pawnRank,passedRank,advance,rankOf,forward] at * <;> omega
    · have bad := diagonal.1.1
      simp [fileDist,fileOf,straight] at bad
  have near : m.dst.2 ≠ lastRank p.turn := by
    intro far
    have edge := congrArg Fin.val far
    have low := t.2.isLt
    cases co : p.turn <;> simp [co,advance,rankOf,lastRank] at * <;> omega
  have prom : m.promotion = none := by simpa [near] using pm.2
  exact ⟨order,by simp [play,pawn,prom,straight]⟩

theorem lost {p : Position} {m : Move} {f : Fin 8} (hm : Legal p m)
    (ep : ChessKingsPersist.EpSound p) (before : Facing p f) (after : ¬ Facing (play p m) f) :
    (f = m.src.1 ∧ DiagonalPawn p m) ∨ (f = m.dst.1 ∧ TakesPawn p m) := by
  obtain ⟨w,b,lt,hw,hb⟩ := before
  by_contra failure
  apply after
  have keep (c : Color) (t : Square) (tf : t.1 = f) (old : p.board t = some ⟨c,.pawn⟩)
      (pos : 0 < distance c t) (src : t ≠ m.src) : (play p m).board t = some ⟨c,.pawn⟩ := by
    by_contra gone
    obtain ⟨dst,col,reason⟩ := stationary_loss hm ep src old gone
    subst c
    exact failure (.inr ⟨tf.symm.trans dst, t,reason,old,gone,pos⟩)
  have wpos : 0 < distance .white (f,w) := by
    have := b.isLt
    change w.val < b.val at lt
    simp [distance,advance,rankOf]; omega
  have bpos : 0 < distance .black (f,b) := by
    change w.val < b.val at lt
    simp [distance,advance,rankOf]; omega
  by_cases ws : (f,w) = m.src
  · have pawn : p.board m.src = some ⟨.white,.pawn⟩ := ws ▸ hw
    obtain ⟨pc,hs,turn,_,_⟩ := hm.1
    rw [pawn] at hs
    cases hs
    change .white = p.turn at turn
    have fsrc : f = m.src.1 := congrArg Prod.fst ws
    have straight : m.src.1 = m.dst.1 := by
      by_contra diff
      exact failure (.inl ⟨fsrc,turn ▸ pawn,diff⟩)
    have bs : (f,b) ≠ m.src := by
      intro eq
      have e : b = w := congrArg Prod.snd (eq.trans ws.symm)
      exact (ne_of_lt lt) e.symm
    have h := straight_survives (t := (f,b)) hm (turn ▸ pawn) straight fsrc.symm
      (by simp [hb]) (by rw [← turn,← ws]; simp [advance,rankOf]; exact_mod_cast lt)
    refine ⟨m.dst.2,b,?_,?_,keep _ _ rfl hb bpos bs⟩
    · have order := h.1
      rw [← turn] at order
      change m.dst.2.val < b.val
      change (m.dst.2.val : ℤ) < (b.val : ℤ) at order
      omega
    · have atDst : (f,m.dst.2) = m.dst := Prod.ext (fsrc.trans straight) rfl
      simpa only [atDst,← turn] using h.2
  · by_cases bs : (f,b) = m.src
    · have pawn : p.board m.src = some ⟨.black,.pawn⟩ := bs ▸ hb
      obtain ⟨pc,hs,turn,_,_⟩ := hm.1
      rw [pawn] at hs
      cases hs
      change .black = p.turn at turn
      have fsrc : f = m.src.1 := congrArg Prod.fst bs
      have straight : m.src.1 = m.dst.1 := by
        by_contra diff
        exact failure (.inl ⟨fsrc,turn ▸ pawn,diff⟩)
      have h := straight_survives (t := (f,w)) hm (turn ▸ pawn) straight fsrc.symm
        (by simp [hw]) (by rw [← turn,← bs]; simp [advance,rankOf]; exact_mod_cast lt)
      refine ⟨w,m.dst.2,?_,keep _ _ rfl hw wpos ws,?_⟩
      · have order := h.1
        rw [← turn] at order
        change w.val < m.dst.2.val
        change (7 : ℤ) - m.dst.2.val < 7 - w.val at order
        omega
      · have atDst : (f,m.dst.2) = m.dst := Prod.ext (fsrc.trans straight) rfl
        simpa only [atDst,← turn] using h.2
    · exact ⟨w,b,lt,keep _ _ rfl hw wpos ws,keep _ _ rfl hb bpos bs⟩

end ChessFacingFiles

namespace ChessPawnCaptureCost
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessCaptureHistory
open ChessResourceBudget ChessKingsPersist Finset

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private theorem file_eq {s t : Square} (h : fileOf s = fileOf t) : s.1 = t.1 :=
  Fin.ext (by unfold fileOf at h; exact_mod_cast h)

private theorem enemy_not_source {p : Position} {m : Move} (hm : Legal p m) :
    p.board m.src ≠ some ⟨p.turn.other,.pawn⟩ := by
  obtain ⟨pc,hs,turn,_,_⟩ := hm.1
  intro h
  rw [h] at hs
  cases hs
  change p.turn.other = p.turn at turn
  cases t : p.turn <;> simp [t,Color.other] at turn

/-- If the opponent's pawn disappears from a particular square, all its unused
rank advances are lost. Other opposing pawns cannot move on this turn. -/
theorem victim_distance {p : Position} {m : Move} (hm : Legal p m) {s : Square}
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩) :
    pawnMoves p.turn.other (play p m) + distance p.turn.other s ≤ pawnMoves p.turn.other p := by
  let c := p.turn.other
  have monotone (t : Square) : squareDistance c (play p m) t ≤ squareDistance c p t := by
    by_cases h : (play p m).board t = some ⟨c,.pawn⟩
    · rcases pawn_trace hm h with ⟨_,prev⟩ | ⟨_,src,_⟩
      · simp [squareDistance,h,prev]
      · exact (enemy_not_source hm src).elim
    · simpa [squareDistance,h] using square_nonnegative c p t
  have rest := sum_le_sum (s := (univ : Finset Square).erase s)
    (fun t _ => monotone t)
  have oldSum := univ.sum_erase_add (squareDistance c p) (mem_univ s)
  have newSum := univ.sum_erase_add (squareDistance c (play p m)) (mem_univ s)
  have here : squareDistance c p s = distance c s := by simp [squareDistance,c,old]
  have zero : squareDistance c (play p m) s = 0 := by simp [squareDistance,c,gone]
  change (∑ t, squareDistance c (play p m) t) + distance c s ≤ ∑ t, squareDistance c p t
  rw [here] at oldSum
  rw [zero] at newSum
  omega

/-- A legal diagonal pawn move, including en passant, removes an opposing unit. -/
theorem diagonal_material {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1) :
    material (play p m).board + 1 ≤ material p.board := by
  by_cases taken : p.board m.dst = none
  · have diag : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
      rcases (as_pawn hm pawn).1 with straight | double | ⟨diagonal,capture | target⟩
      · exact (file (file_eq straight.1).symm).elim
      · exact (file (file_eq double.1).symm).elim
      · obtain ⟨_,h,_⟩ := capture
        simp [taken] at h
      · exact ⟨diagonal,target⟩
    have last := v.ep m.src m.dst diag.2 diag.1
    have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    have dd : (m.dst.1,m.src.2) ≠ m.dst := by
      intro eq
      have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
      have step := diag.1.2
      cases col : p.turn <;> simp [col,forward,rankOf] at * <;> omega
    have dstsrc : m.dst ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    let moved : Option Piece := (p.board m.src).map fun pc => match m.promotion with
      | some k => ⟨pc.color,k⟩ | none => pc
    have board : (play p m).board = Function.update
        (Function.update (Function.update p.board m.src none) m.dst moved) (m.dst.1,m.src.2) none := by
      cases h : m.promotion <;> simp [play,pawn,file,taken,moved,h]
    rw [board,material_update,material_update,material_update,
      Function.update_of_ne dd,Function.update_of_ne ds,Function.update_of_ne dstsrc,last,taken,pawn]
    cases promo : m.promotion <;> simp [moved,pawn,promo,occupied]
  · have h := material_move hm
    rw [occ_pos taken] at h
    omega

private theorem total_eq (p : Position) (c : Color) :
    budget p = pawnMoves c p + pawnMoves c.other p + material p.board := by
  cases c <;> simp [budget,Color.other,add_comm]

theorem diagonal_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1) :
    budget (play p m) + 2 ≤ budget p := by
  have d := diagonal_material v hm pawn file
  have own := pawn_moves_strict hm pawn
  have opp := pawn_moves_le hm p.turn.other
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

/-- Capturing a pawn whose remaining promotion distance is positive saves an
additional unit even if the captor is a nonpawn. -/
theorem victim_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) {s : Square}
    (whereTaken : s = m.dst ∨
      (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1))
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩)
    (distance_pos : 0 < distance p.turn.other s) :
    budget (play p m) + 2 ≤ budget p := by
  have own := pawn_moves_le hm p.turn
  have opp := victim_distance hm old gone
  have mat : material (play p m).board + 1 ≤ material p.board := by
    rcases whereTaken with rfl | ⟨pawn,file⟩
    · have h := material_move hm
      rw [old] at h
      simp only [occupied] at h
      omega
    · exact diagonal_material v hm pawn file
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

/-- A pawn taking an opposing unpromoted pawn can pay for two independent
file obstructions with a single capture. -/
theorem both_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) {s : Square}
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1)
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩)
    (distance_pos : 0 < distance p.turn.other s) :
    budget (play p m) + 3 ≤ budget p := by
  have own := pawn_moves_strict hm pawn
  have opp := victim_distance hm old gone
  have mat := diagonal_material v hm pawn file
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

end ChessPawnCaptureCost

namespace ChessFacingBudget
open OMA.S_wp_first_move_advantage_in_chess ChessResourceBudget ChessCaptureHistory
open ChessFacingFiles ChessKingsPersist
open Finset

private def count (P : Fin 8 → Prop) [DecidablePred P] : ℤ :=
  ∑ f, if P f then 1 else 0

/-- A lost file is charged to its mover or its victim, each on one specified file. -/
private theorem count_drop (P Q : Fin 8 → Prop) [DecidablePred P] [DecidablePred Q]
    (s d : Fin 8) (A B : Prop) [Decidable A] [Decidable B]
    (lost : ∀ f, P f → ¬ Q f → (f = s ∧ A) ∨ (f = d ∧ B)) :
    count P ≤ count Q + (if A then 1 else 0) + (if B then 1 else 0) := by
  let charge (f t : Fin 8) (weight : ℤ) := if f = t then weight else 0
  let x : ℤ := if A then 1 else 0
  let y : ℤ := if B then 1 else 0
  have xpos : 0 ≤ x := by dsimp [x]; split <;> decide
  have ypos : 0 ≤ y := by dsimp [y]; split <;> decide
  have step (f : Fin 8) : (if P f then (1:ℤ) else 0) ≤
      (if Q f then 1 else 0) + charge f s x + charge f d y := by
    have l : 0 ≤ charge f s x := by dsimp [charge]; split <;> omega
    have r : 0 ≤ charge f d y := by dsimp [charge]; split <;> omega
    by_cases hp : P f
    · by_cases hq : Q f
      · simp only [hp,hq,if_true]; omega
      · rcases lost f hp hq with ⟨eq,a⟩ | ⟨eq,b⟩
        · have e : charge f s x = 1 := by simp [charge,eq,x,a]
          simp only [hp,hq,if_true,if_false]; omega
        · have e : charge f d y = 1 := by simp [charge,eq,y,b]
          simp only [hp,hq,if_true,if_false]; omega
    · simp only [hp,if_false]
      split <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun f _ => step f)
  simpa [count,charge,Finset.sum_add_distrib,Finset.sum_ite_eq',x,y] using h

private theorem count_distance (P : Fin 8 → Prop) [DecidablePred P] (p : Position)
    (witness : ∀ f, P f → ∃ w, 0 < distance .white (f,w) ∧ p.board (f,w) = some ⟨.white,.pawn⟩) :
    count P ≤ pawnMoves .white p := by
  unfold count pawnMoves
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro f _
  by_cases h : P f
  · obtain ⟨w,dist,pawn⟩ := witness f h
    have pos : 1 ≤ squareDistance .white p (f,w) := by simp [squareDistance,pawn]; omega
    have sub := Finset.single_le_sum (s := Finset.univ)
      (f := fun r => squareDistance .white p (f,r)) (fun r _ => square_nonnegative _ _ _) (Finset.mem_univ w)
    simpa [h] using pos.trans sub
  · simp only [h, if_false]
    exact Finset.sum_nonneg (fun _ _ => square_nonnegative _ _ _)

def facingCount (p : Position) : ℤ := count (Facing p)

def budget (p : Position) : ℤ := ChessResourceBudget.budget p - facingCount p

theorem material_le_budget (p : Position) : material p.board ≤ budget p := by
  have own : facingCount p ≤ pawnMoves .white p := by
    apply count_distance
    intro f h
    obtain ⟨w,b,above,white,_⟩ := h
    refine ⟨w,?_,white⟩
    change 0 < 7 - (w.val : ℤ)
    have less : w.val < b.val := above
    have := b.isLt
    omega
  have opp : 0 ≤ pawnMoves .black p := sum_nonneg (fun _ _ => square_nonnegative _ _ _)
  unfold budget ChessResourceBudget.budget
  omega

private theorem spend {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    budget (play p m) +
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 1 else 0) ≤ budget p := by
  let reset : Prop := p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
  let _ : Decidable reset := inferInstanceAs (Decidable (_ ∨ _))
  have loss : facingCount p ≤ facingCount (play p m) +
        (if DiagonalPawn p m then 1 else 0) + (if TakesPawn p m then 1 else 0) :=
    count_drop (Facing p) (Facing (play p m)) m.src.1 m.dst.1 _ _ (fun _ => lost hm v.ep)
  have cost : ChessResourceBudget.budget (play p m) + (if reset then 1 else 0) +
      (if DiagonalPawn p m then 1 else 0) + (if TakesPawn p m then 1 else 0) ≤
      ChessResourceBudget.budget p := by
    by_cases diag : DiagonalPawn p m
    · by_cases victim : TakesPawn p m
      · simp only [diag,victim,if_true]
        obtain ⟨_,_,old,gone,pos⟩ := victim
        have h := ChessPawnCaptureCost.both_cost v hm diag.1 diag.2 old gone pos
        split <;> omega
      · have h := ChessPawnCaptureCost.diagonal_cost v hm diag.1 diag.2
        simp only [diag,victim,if_true,if_false]
        split <;> omega
    · by_cases victim : TakesPawn p m
      · simp only [diag,victim,if_false,if_true]
        obtain ⟨_,loc,old,gone,pos⟩ := victim
        have h := ChessPawnCaptureCost.victim_cost v hm loc old gone pos
        split <;> omega
      · simp only [diag,victim,if_false,add_zero]
        split
        · rename_i h
          have := ChessResourceBudget.reset_strict hm h
          omega
        · simpa using ChessResourceBudget.budget_le hm
  change budget (play p m) + (if reset then 1 else 0) ≤ budget p
  unfold budget
  omega

theorem budget_le {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    budget (play p m) ≤ budget p := by
  have h := spend v hm
  split at h <;> omega

theorem reset_strict {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have h := spend v hm
  simp only [reset,if_true] at h
  omega

theorem facing_initial : facingCount initial.pos = 8 := by decide
theorem budget_initial : budget initial.pos = 120 := by
  rw [budget, ChessResourceBudget.budget_initial, facing_initial]
  decide

end ChessFacingBudget

namespace ChessFiftyMoveRank
open OMA.S_wp_first_move_advantage_in_chess ChessKingsPersist
open ChessCaptureHistory (material)

def countdown (c turn : Color) (clock : Nat) : Nat :=
  max (100 - clock) (if turn = c then 0 else 1)

def value (p : Position) : Nat := (ChessFacingBudget.budget p - 3).toNat

def rank (c : Color) (g : Game) : Nat := 100 * value g.pos + countdown c g.pos.turn g.clock

theorem initial_bound (c : Color) : rank c initial ≤ 11800 := by
  change 100 * (ChessFacingBudget.budget initial.pos - 3).toNat + countdown c .white 0 ≤ _
  rw [ChessFacingBudget.budget_initial]
  cases c <;> decide

theorem decreases {c : Color} {g : Game} {m : Move}
    (mem : Valid g.pos) (hm : Legal g.pos m)
    (live : ¬ Dead (g.next m).pos) (pass : g.pos.turn = c → ¬ CanClaimDraw g) :
    rank c (g.next m) < rank c g := by
  have monotone : value (play g.pos m) ≤ value g.pos := by
    have := ChessFacingBudget.budget_le mem hm
    unfold value
    omega
  have flip : (g.next m).pos.turn = g.pos.turn.other := rfl
  have pos : (g.next m).pos = play g.pos m := rfl
  unfold rank countdown
  rw [flip, pos]
  by_cases reset : g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none
  · have drop : value (play g.pos m) < value g.pos := by
      have nc : ¬ material ((g.next m).pos.board) ≤ 2 :=
        fun few => live (dead_of_material_le_two (next_valid mem hm) few)
      change ¬ material (play g.pos m).board ≤ 2 at nc
      have := ChessFacingBudget.material_le_budget (play g.pos m)
      have := ChessFacingBudget.reset_strict mem hm reset
      unfold value
      omega
    have hc : (g.next m).clock = 0 := by simp [Game.next, reset]
    rw [hc]
    by_cases turn : g.pos.turn = c
    · have small : g.clock < 100 := Nat.lt_of_not_ge (fun h => pass turn (.inr (.inl h)))
      simp only [turn, if_true]
      split <;> omega
    · simp only [if_neg turn]
      split <;> omega
  · have hc : (g.next m).clock = g.clock + 1 := by simp [Game.next, reset]
    rw [hc]
    by_cases turn : g.pos.turn = c
    · have small : (g.next m).clock < 100 :=
        Nat.lt_of_not_ge (fun h => pass turn (.inr (.inr ⟨m, hm, .inr h⟩)))
      rw [hc] at small
      simp only [if_pos turn]
      split <;> omega
    · have other : g.pos.turn.other = c := by
        cases t : g.pos.turn <;> cases c <;> simp_all [Color.other]
      simp only [other, if_true, if_neg turn]
      omega

end ChessFiftyMoveRank

theorem OMA.solution : OMA.R_wp_first_move_advantage_in_chess_R2.H3 := by
  refine ⟨ChessKingsPersist.Valid, ChessFiftyMoveRank.rank, ChessKingsPersist.initial_valid,
    ChessFiftyMoveRank.initial_bound, ?_⟩
  intro c g m valid legal
  exact ⟨ChessKingsPersist.next_valid valid legal, ChessFiftyMoveRank.decreases valid legal⟩
