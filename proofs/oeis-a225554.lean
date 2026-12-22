/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @retiredrats (upstream commit b4f35a6c192041687e5e5465e24180cdae264bc9).
Proof from @shubhamphal (PR #186527, commit 226b7ffa2f617cf9960d03e79e25cc31de78406b).
Source: https://github.com/shubhamphal/open-math-agents/blob/226b7ffa2f617cf9960d03e79e25cc31de78406b/proofs/oeis-a225554.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a225554

namespace OeisA225554

/-- A square on an `n x n` chessboard, indexed by `Fin n x Fin n`. -/
abbrev Square (n : ℕ) := Fin n × Fin n

/-- A configuration of White king, Black king, and optional White empress on an `n x n` board. -/
structure Position (n : ℕ) where
  /-- Coordinates of the White king. -/
  whiteKing : Square n
  /-- Coordinates of the Black king. -/
  blackKing : Square n
  /-- Coordinates of the White empress, or `none` once captured. -/
  empress : Option (Square n)

/-- Unsigned one-dimensional coordinate distance `max a b - min a b`. -/
def distance (a b : ℕ) : ℕ := max a b - min a b

/-- Strict betweenness of a natural coordinate `b` between `a` and `c`. -/
def between (a b c : ℕ) : Prop := min a c < b ∧ b < max a c

/-- One-square king step (orthogonal or diagonal) between distinct squares. -/
def kingStep {n : ℕ} (a b : Square n) : Prop :=
  a ≠ b ∧ distance a.1 b.1 ≤ 1 ∧ distance a.2 b.2 ≤ 1

/-- An empress can leap like a knight or slide like a rook without jumping occupied squares. -/
def empressStep {n : ℕ} (a b : Square n) (occupied : Square n → Prop) : Prop :=
  (distance a.1 b.1 = 1 ∧ distance a.2 b.2 = 2) ∨
  (distance a.1 b.1 = 2 ∧ distance a.2 b.2 = 1) ∨
  (a.1 = b.1 ∧ a.2 ≠ b.2 ∧
    ∀ j : Fin n, between a.2 j b.2 → ¬ occupied (a.1, j)) ∨
  (a.2 = b.2 ∧ a.1 ≠ b.1 ∧
    ∀ i : Fin n, between a.1 i b.1 → ¬ occupied (i, a.2))

/-- A position is legal if the kings are distinct and non-adjacent and any empress is disjoint
from both kings. -/
def Position.legal {n : ℕ} (p : Position n) : Prop :=
  p.whiteKing ≠ p.blackKing ∧ ¬ kingStep p.whiteKing p.blackKing ∧
    ∀ e, p.empress = some e → e ≠ p.whiteKing ∧ e ≠ p.blackKing

/-- Black is in check if White's empress is present and attacks Black's king (with White's king
blocking rook lines). -/
def Position.blackInCheck {n : ℕ} (p : Position n) : Prop :=
  ∃ e, p.empress = some e ∧ empressStep e p.blackKing (· = p.whiteKing)

/-- Legal White move: either a White king step or a White empress step blocked by either king. -/
def whiteMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.blackKing = p.blackKing ∧
    ((kingStep p.whiteKing q.whiteKing ∧ q.empress = p.empress) ∨
      (q.whiteKing = p.whiteKing ∧ ∃ e e', p.empress = some e ∧ q.empress = some e' ∧
        empressStep e e' (fun s => s = p.whiteKing ∨ s = p.blackKing)))

/-- Legal Black king move, capturing the empress if landing on its square and not ending in
check. -/
def blackMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.whiteKing = p.whiteKing ∧ kingStep p.blackKing q.blackKing ∧
    q.empress = (if p.empress = some q.blackKing then none else p.empress) ∧
    ¬ q.blackInCheck

/-- Black is checkmated if Black is in check and has no legal reply. -/
def checkmate {n : ℕ} (p : Position n) : Prop :=
  p.blackInCheck ∧ ¬ ∃ q, blackMove p q

/-- Starting with White to move, White can force mate within the given number of
White moves. Requiring a Black reply in the recursive case excludes stalemate. -/
def whiteMatesWithin {n : ℕ} : ℕ → Position n → Prop
  | 0, _ => False
  | m + 1, p => ∃ q, whiteMove p q ∧
      (checkmate q ∨
        ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → whiteMatesWithin m r))

/-- The maximum of the minimum mate lengths from winning positions with White
on move, counting the mating move and using no move-count draw cutoff. -/
noncomputable def longestMate (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ p : Position n, p.legal ∧ p.empress.isSome = true ∧
    ¬ p.blackInCheck ∧ IsLeast {k : ℕ | whiteMatesWithin k p} m}

end OeisA225554

namespace OeisA225554Impl

open OeisA225554

/-! ## Section 1: Board geometry, finiteness, interior escape, and constructive mate -/

private lemma sq_eq_iff {n : ℕ} (a b : Square n) :
    a = b ↔ (a.1 : ℤ) = b.1 ∧ (a.2 : ℤ) = b.2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma distance_int (a b : ℕ) : distance a b = ((a : ℤ) - (b : ℤ)).natAbs := by
  unfold distance; omega

private lemma between_int (a b c : ℕ) :
    between a b c ↔ ((a : ℤ) < b ∧ (b : ℤ) < c) ∨ ((c : ℤ) < b ∧ (b : ℤ) < a) := by
  unfold between; omega

private lemma kingStep_int {n : ℕ} (a b : Square n) :
    kingStep a b ↔
      ((a.1 : ℤ) ≠ b.1 ∨ (a.2 : ℤ) ≠ b.2) ∧
        ((a.1 : ℤ) - b.1).natAbs ≤ 1 ∧ ((a.2 : ℤ) - b.2).natAbs ≤ 1 := by
  unfold kingStep
  rw [ne_eq, sq_eq_iff]
  have h1 := distance_int a.1 b.1
  have h2 := distance_int a.2 b.2
  omega

private lemma kingSep_int {n : ℕ} (a b : Square n) :
    (a ≠ b ∧ ¬ kingStep a b) ↔ 2 ≤ ((a.1 : ℤ) - b.1).natAbs ∨ 2 ≤ ((a.2 : ℤ) - b.2).natAbs := by
  rw [ne_eq, sq_eq_iff, kingStep_int]; omega

private def mkSq {n : ℕ} (x y : ℤ) (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n) : Square n :=
  (⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩)

private lemma mkSq_fst {n : ℕ} (x y : ℤ) (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n) :
    ((mkSq x y hx hy).1 : ℤ) = x := by
  dsimp only [mkSq]; omega

private lemma mkSq_snd {n : ℕ} (x y : ℤ) (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n) :
    ((mkSq x y hx hy).2 : ℤ) = y := by
  dsimp only [mkSq]; omega

private def xXMv0 (fx fy tx ty : ℤ) : Prop :=
  fx = tx ∨ fy = ty ∨ ((fx - tx).natAbs = 1 ∧ (fy - ty).natAbs = 2) ∨
    ((fx - tx).natAbs = 2 ∧ (fy - ty).natAbs = 1)

private instance instDecidableXXMv0 (fx fy tx ty : ℤ) : Decidable (xXMv0 fx fy tx ty) := by
  unfold xXMv0; infer_instance

private lemma empressStep_imp_xXMv0 {n : ℕ} {a b : Square n} {occ : Square n → Prop}
    (h : empressStep a b occ) : xXMv0 a.1 a.2 b.1 b.2 := by
  have h1 := distance_int a.1 b.1
  have h2 := distance_int a.2 b.2
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl (by rw [ha])
  · exact Or.inr (Or.inl (by rw [ha]))

private lemma not_empressStep_of_not_xXMv0 {n : ℕ} {a b : Square n} {occ : Square n → Prop}
    (h : ¬ xXMv0 a.1 a.2 b.1 b.2) : ¬ empressStep a b occ :=
  fun hs => h (empressStep_imp_xXMv0 hs)

private lemma empressStep_vslide {n : ℕ} {a b : Square n} {occ : Square n → Prop}
    (hx : (a.1 : ℤ) = b.1) (hy : (a.2 : ℤ) ≠ b.2)
    (hblk : ∀ j : Fin n, between a.2 j b.2 → ¬ occ (a.1, j)) :
    empressStep a b occ :=
  Or.inr (Or.inr (Or.inl ⟨Fin.ext (by omega), fun h => hy (by rw [h]), hblk⟩))

private lemma empressStep_hslide {n : ℕ} {a b : Square n} {occ : Square n → Prop}
    (hy : (a.2 : ℤ) = b.2) (hx : (a.1 : ℤ) ≠ b.1)
    (hblk : ∀ i : Fin n, between a.1 i b.1 → ¬ occ (i, a.2)) :
    empressStep a b occ :=
  Or.inr (Or.inr (Or.inr ⟨Fin.ext (by omega), fun h => hx (by rw [h]), hblk⟩))

private lemma mk_blackMove_noncap {n : ℕ} {q : Position n} {eq : Square n} {nb : Square n}
    (hq : q.legal) (heq : q.empress = some eq)
    (hstep : kingStep q.blackKing nb)
    (hsep : 2 ≤ ((q.whiteKing.1 : ℤ) - nb.1).natAbs ∨ 2 ≤ ((q.whiteKing.2 : ℤ) - nb.2).natAbs)
    (hnc : ¬ xXMv0 eq.1 eq.2 nb.1 nb.2) :
    blackMove q ⟨q.whiteKing, nb, some eq⟩ := by
  have henb : eq ≠ nb := by
    rw [ne_eq, sq_eq_iff]; intro h; exact hnc (Or.inl h.1)
  have hew : eq ≠ q.whiteKing := (hq.2.2 eq heq).1
  have hleg : (⟨q.whiteKing, nb, some eq⟩ : Position n).legal := by
    refine ⟨((kingSep_int q.whiteKing nb).mpr hsep).1,
      ((kingSep_int q.whiteKing nb).mpr hsep).2, ?_⟩
    rintro e he; cases he; exact ⟨hew, henb⟩
  have hif : q.empress ≠ some nb := by rw [heq]; intro h; cases h; exact henb rfl
  refine ⟨hleg, rfl, hstep, by rw [if_neg hif, heq], ?_⟩
  rintro ⟨e, he, hs⟩; cases he
  exact not_empressStep_of_not_xXMv0 hnc hs

private lemma mk_blackMove_cap {n : ℕ} {q : Position n} {eq : Square n}
    (heq : q.empress = some eq)
    (hstep : kingStep q.blackKing eq)
    (hsep : 2 ≤ ((q.whiteKing.1 : ℤ) - eq.1).natAbs ∨ 2 ≤ ((q.whiteKing.2 : ℤ) - eq.2).natAbs) :
    blackMove q ⟨q.whiteKing, eq, none⟩ := by
  refine ⟨⟨((kingSep_int q.whiteKing eq).mpr hsep).1,
    ((kingSep_int q.whiteKing eq).mpr hsep).2, by rintro e ⟨⟩⟩,
    rfl, hstep, by rw [if_pos heq], ?_⟩
  rintro ⟨e, ⟨⟩, _⟩

private lemma not_whiteMatesWithin_none {n : ℕ} :
    ∀ {m : ℕ} {p : Position n}, p.empress = none → ¬ whiteMatesWithin m p
  | 0, _, _, h => h
  | m + 1, p, hp, ⟨q, hwm, hpost⟩ => by
    have hq : q.empress = none := by
      rcases hwm.2.2 with ⟨_, he⟩ | ⟨_, e, _, hpe, _, _⟩
      · rw [he, hp]
      · rw [hp] at hpe; cases hpe
    rcases hpost with ⟨⟨e, hqe, _⟩, _⟩ | ⟨⟨r, hbm⟩, hall⟩
    · rw [hq] at hqe; cases hqe
    · have hr : r.empress = none := by
        rw [hbm.2.2.2.1, hq]; split_ifs <;> rfl
      exact not_whiteMatesWithin_none hr (hall r hbm)

/-- No legal position with Black's king strictly inside the board is checkmate. -/
private lemma not_checkmate_interior {n : ℕ} {p : Position n} (hp : p.legal)
    (hbx1 : 1 ≤ (p.blackKing.1 : ℤ)) (hbx2 : (p.blackKing.1 : ℤ) + 2 ≤ n)
    (hby1 : 1 ≤ (p.blackKing.2 : ℤ)) (hby2 : (p.blackKing.2 : ℤ) + 2 ≤ n) :
    ¬ checkmate p := by
  rintro ⟨⟨e, he, hchk⟩, hno⟩
  let bx : ℤ := (p.blackKing.1 : ℕ)
  let by0 : ℤ := (p.blackKing.2 : ℕ)
  let wx : ℤ := (p.whiteKing.1 : ℕ)
  let wy : ℤ := (p.whiteKing.2 : ℕ)
  let ex : ℤ := (e.1 : ℕ)
  let ey : ℤ := (e.2 : ℕ)
  have hwsep : 2 ≤ (wx - bx).natAbs ∨ 2 ≤ (wy - by0).natAbs :=
    (kingSep_int p.whiteKing p.blackKing).mp ⟨hp.1, hp.2.1⟩
  have heb : ex ≠ bx ∨ ey ≠ by0 := by
    have := (hp.2.2 e he).2; rw [ne_eq, sq_eq_iff] at this; omega
  have hesc : ((ex - bx).natAbs ≤ 1 ∧ (ey - by0).natAbs ≤ 1 ∧
      (2 ≤ (wx - ex).natAbs ∨ 2 ≤ (wy - ey).natAbs)) ∨
      ∃ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) ∧ dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧
        (2 ≤ (wx - (bx + dx)).natAbs ∨ 2 ≤ (wy - (by0 + dy)).natAbs) ∧
        ¬ xXMv0 ex ey (bx + dx) (by0 + dy) := by
    have hxm := empressStep_imp_xXMv0 hchk
    by_cases hcap : (ex - bx).natAbs ≤ 1 ∧ (ey - by0).natAbs ≤ 1 ∧
        (2 ≤ (wx - ex).natAbs ∨ 2 ≤ (wy - ey).natAbs)
    · exact Or.inl hcap
    · right
      by_contra hall
      have htry : ∀ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) → dx.natAbs ≤ 1 → dy.natAbs ≤ 1 →
          ((wx - (bx + dx)).natAbs ≤ 1 ∧ (wy - (by0 + dy)).natAbs ≤ 1) ∨
            xXMv0 ex ey (bx + dx) (by0 + dy) := by
        intro dx dy h0 h1 h2
        by_cases hs : 2 ≤ (wx - (bx + dx)).natAbs ∨ 2 ≤ (wy - (by0 + dy)).natAbs
        · by_cases hc : xXMv0 ex ey (bx + dx) (by0 + dy)
          · exact Or.inr hc
          · exfalso; exact hall ⟨dx, dy, h0, h1, h2, hs, hc⟩
        · exact Or.inl (by omega)
      have ok : ∀ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) → dx.natAbs ≤ 1 → dy.natAbs ≤ 1 →
          ¬ xXMv0 ex ey (bx + dx) (by0 + dy) →
          (wx - (bx + dx)).natAbs ≤ 1 ∧ (wy - (by0 + dy)).natAbs ≤ 1 :=
        fun dx dy h0 h1 h2 hnc => (htry dx dy h0 h1 h2).resolve_right hnc
      rcases hxm with hex0 | hey0 | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
      · by_cases hd2 : (ey - by0).natAbs = 2
        · have := ok (-1) (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 1 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok (-1) 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          omega
        · have := ok (-1) 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 1 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          by_cases hd1 : (ey - by0).natAbs = 1
          · omega
          · have := ok (-1) 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
            have := ok (-1) (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
            omega
      · by_cases hd2 : (ex - bx).natAbs = 2
        · have := ok (-1) (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 1 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok (-1) 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          omega
        · have := ok 0 (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 0 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          by_cases hd1 : (ex - bx).natAbs = 1
          · omega
          · have := ok 1 (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
            have := ok (-1) (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
            omega
      · by_cases hsx : ex = bx + 1
        · have := ok (-1) 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 0 (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 0 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          omega
        · have := ok 1 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 0 (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 0 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          omega
      · by_cases hsy : ey = by0 + 1
        · have := ok 0 (-1) (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok (-1) 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 1 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          omega
        · have := ok 0 1 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok (-1) 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          have := ok 1 0 (by omega) (by omega) (by omega) (by dsimp only [xXMv0]; omega)
          omega
  rcases hesc with ⟨h1, h2, h3⟩ | ⟨dx, dy, hd0, hdx, hdy, hsep, hnc⟩
  · apply hno
    refine ⟨⟨p.whiteKing, e, none⟩, mk_blackMove_cap he ?_ h3⟩
    rw [kingStep_int]; exact ⟨by omega, by omega, by omega⟩
  · apply hno
    have hnbx : 0 ≤ bx + dx ∧ bx + dx < n := by omega
    have hnby : 0 ≤ by0 + dy ∧ by0 + dy < n := by omega
    set nb := mkSq (bx + dx) (by0 + dy) hnbx hnby
    have hf : (nb.1 : ℤ) = bx + dx := mkSq_fst _ _ hnbx hnby
    have hs : (nb.2 : ℤ) = by0 + dy := mkSq_snd _ _ hnbx hnby
    refine ⟨⟨p.whiteKing, nb, some e⟩, mk_blackMove_noncap hp he ?_ ?_ ?_⟩
    · rw [kingStep_int, hf, hs]; omega
    · rw [hf, hs]; exact hsep
    · rw [hf, hs]; exact hnc

private lemma whiteMatesWithin_mono {n : ℕ} :
    ∀ {k k2 : ℕ} {p : Position n}, k ≤ k2 → whiteMatesWithin k p → whiteMatesWithin k2 p
  | 0, _, _, _, h => False.elim h
  | _ + 1, 0, _, hle, _ => by omega
  | _ + 1, _ + 1, _, hle, ⟨q, hwm, hpost⟩ => by
    refine ⟨q, hwm, ?_⟩
    rcases hpost with hcm | ⟨hex, hall⟩
    · exact Or.inl hcm
    · exact Or.inr ⟨hex, fun r hr => whiteMatesWithin_mono (by omega) (hall r hr)⟩

private lemma whiteMatesWithin_stabilize {n k : ℕ}
    (hstab : ∀ p : Position n, whiteMatesWithin (k + 1) p → whiteMatesWithin k p) :
    ∀ {m : ℕ} {p : Position n}, whiteMatesWithin m p → whiteMatesWithin k p
  | 0, _, h => False.elim h
  | _ + 1, _, ⟨q, hwm, hpost⟩ => by
    apply hstab
    refine ⟨q, hwm, ?_⟩
    rcases hpost with hcm | ⟨hex, hall⟩
    · exact Or.inl hcm
    · exact Or.inr ⟨hex, fun r hr => whiteMatesWithin_stabilize hstab (hall r hr)⟩

private def posEquiv (n : ℕ) : Position n ≃ Square n × Square n × Option (Square n) where
  toFun p := (p.whiteKing, p.blackKing, p.empress)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv p := by cases p; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

private noncomputable def winFinset (n k : ℕ) :
    Finset (Square n × Square n × Option (Square n)) :=
  @Finset.filter _ (fun t => whiteMatesWithin k ((posEquiv n).symm t))
    (Classical.decPred _) Finset.univ

private lemma winFinset_subset (n k : ℕ) : winFinset n k ⊆ winFinset n (k + 1) := by
  intro t ht
  simp only [winFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact whiteMatesWithin_mono (Nat.le_succ k) ht

private lemma exists_stabilize (n : ℕ) :
    ∃ k ≤ Fintype.card (Square n × Square n × Option (Square n)),
      ∀ p : Position n, whiteMatesWithin (k + 1) p → whiteMatesWithin k p := by
  set N := Fintype.card (Square n × Square n × Option (Square n))
  by_contra hno
  have hlt : ∀ k ≤ N, (winFinset n k).card < (winFinset n (k + 1)).card := by
    intro k hk
    apply Finset.card_lt_card
    refine ssubset_iff_subset_ne.mpr ⟨winFinset_subset n k, fun heq => hno ⟨k, hk, ?_⟩⟩
    intro p hp
    have hmem : posEquiv n p ∈ winFinset n (k + 1) := by
      simp only [winFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply]
      exact hp
    rw [← heq] at hmem
    simp only [winFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply] at hmem
    exact hmem
  have hge : ∀ j ≤ N + 1, j ≤ (winFinset n j).card := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hlt j (by omega)
      omega
  have htop : N + 1 ≤ (winFinset n (N + 1)).card := hge (N + 1) le_rfl
  have hcap : (winFinset n (N + 1)).card ≤ N := Finset.card_le_univ _
  omega

private lemma longestMate_bddAbove (n : ℕ) :
    BddAbove {m : ℕ | ∃ p : Position n, p.legal ∧ p.empress.isSome = true ∧
      ¬ p.blackInCheck ∧ IsLeast {k : ℕ | whiteMatesWithin k p} m} := by
  obtain ⟨k, hk, hstab⟩ := exists_stabilize n
  refine ⟨Fintype.card (Square n × Square n × Option (Square n)), ?_⟩
  rintro m ⟨p, _, _, _, hleast⟩
  exact le_trans (hleast.2 (whiteMatesWithin_stabilize hstab hleast.1)) hk

private lemma exists_least_le_longestMate {n : ℕ} {p : Position n}
    (hleg : p.legal) (he : p.empress.isSome = true) (hnc : ¬ p.blackInCheck)
    (hwin : ∃ k, whiteMatesWithin k p) :
    ∃ m : ℕ, whiteMatesWithin m p ∧ m ≤ longestMate n := by
  let dec : DecidablePred (fun k : ℕ => whiteMatesWithin k p) := Classical.decPred _
  refine ⟨@Nat.find _ dec hwin, @Nat.find_spec _ dec hwin, ?_⟩
  apply le_csSup (longestMate_bddAbove n)
  exact ⟨p, hleg, he, hnc, @Nat.find_spec _ dec hwin,
    fun k hk => @Nat.find_min' _ dec hwin k hk⟩

/-- File-by-file barrier invariant for forcing checkmate on any `n x n` board (`n >= 13`). -/
private def MateInv {n : ℕ} (p : Position n) : Prop :=
  p.legal ∧ ¬ p.blackInCheck ∧ ∃ e : Square n, p.empress = some e ∧
    1 ≤ (e.1 : ℕ) ∧ (e.1 : ℕ) + 2 ≤ n ∧
    (e.1 : ℕ) + 1 ≤ (p.blackKing.1 : ℕ) ∧ (p.whiteKing.1 : ℕ) + 1 ≤ (e.1 : ℕ) ∧
    ((e.2 : ℕ) = 0 ∨ (e.2 : ℕ) = 1 ∨ (e.2 : ℕ) + 2 = n ∨ (e.2 : ℕ) + 1 = n)

private def mateMeas (n wx wy bx b ex ey : ℕ) : ℕ :=
  let S := 3 * n + 6
  let m1 := n - 2 - ex
  let m2 := ex - 1 - wx
  let sub :=
    if wx + 1 < ex then
      if (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4) then 1 else 0
    else if (ex + 2 ≤ bx ∨ wy = b ∨
        (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) ∧
        ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4)) then 0
    else if (wy = b ∨
        (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) ∧
        ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4)) then 3 * S
    else if wy < b then
      (if ey ≤ 1 ∧ wy + b ≤ 7 then 4 else if n ≤ ey + 2 then 2 else 0) * S +
        3 * (n - wy) +
        (if (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4) then 1
         else if wy + 1 = b then 2 else 0)
    else
      (if n ≤ ey + 2 ∧ 2 * n ≤ wy + b + 9 then 4 else if ey ≤ 1 then 2 else 0) * S +
        3 * (wy + 1) +
        (if (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4) then 1
         else if b + 1 = wy then 2 else 0)
  (m1 * n + m2) * (6 * S) + sub

private lemma mate_emove {n : ℕ} {p : Position n} {e ne : Square n}
    (hp : p.legal) (he : p.empress = some e)
    (hstep : empressStep e ne (fun s => s = p.whiteKing ∨ s = p.blackKing))
    (hnew : ne ≠ p.whiteKing) (hneb : ne ≠ p.blackKing) :
    whiteMove p ⟨p.whiteKing, p.blackKing, some ne⟩ :=
  ⟨⟨hp.1, hp.2.1, by rintro _ h; cases h; exact ⟨hnew, hneb⟩⟩, rfl,
    Or.inr ⟨rfl, e, ne, he, rfl, hstep⟩⟩

private lemma mate_wmove {n : ℕ} {p : Position n} {e nw : Square n}
    (he : p.empress = some e) (hstep : kingStep p.whiteKing nw)
    (hsep : 2 ≤ ((nw.1 : ℤ) - p.blackKing.1).natAbs ∨ 2 ≤ ((nw.2 : ℤ) - p.blackKing.2).natAbs)
    (henw : e ≠ nw) (heb : e ≠ p.blackKing) :
    whiteMove p ⟨nw, p.blackKing, some e⟩ :=
  ⟨⟨((kingSep_int nw p.blackKing).mpr hsep).1, ((kingSep_int nw p.blackKing).mpr hsep).2,
    by rintro _ h; cases h; exact ⟨henw, heb⟩⟩, rfl, Or.inl ⟨hstep, he.symm⟩⟩

private lemma mateMeas_sub_lt (n wx wy bx b ex ey : ℕ) (hw : wy < n) :
    mateMeas n wx wy bx b ex ey <
      ((n - 2 - ex) * n + (ex - 1 - wx) + 1) * (6 * (3 * n + 6)) := by
  have hmul : ((n - 2 - ex) * n + (ex - 1 - wx) + 1) * (6 * (3 * n + 6)) =
      ((n - 2 - ex) * n + (ex - 1 - wx)) * (6 * (3 * n + 6)) + 6 * (3 * n + 6) :=
    Nat.succ_mul _ _
  rw [hmul]; unfold mateMeas; dsimp only; split_ifs <;> omega

private lemma mateMeas_le_base (n wx wy bx b ex ey : ℕ) :
    ((n - 2 - ex) * n + (ex - 1 - wx)) * (6 * (3 * n + 6)) ≤ mateMeas n wx wy bx b ex ey :=
  Nat.le_add_right _ _

private lemma mate_has_reply {n : ℕ} (hn : 13 ≤ n) {q : Position n} {ne : Square n}
    (hql : q.legal) (hqne : q.empress = some ne)
    (hqwx : (q.whiteKing.1 : ℕ) + 1 ≤ (ne.1 : ℕ))
    (hqbx : (ne.1 : ℕ) + 1 ≤ (q.blackKing.1 : ℕ))
    (hqey : 3 ≤ ((ne.2 : ℤ) - (q.blackKing.2 : ℤ)).natAbs)
    (hq4 : (ne.2 : ℕ) = 0 ∨ (ne.2 : ℕ) = 1 ∨ (ne.2 : ℕ) + 2 = n ∨ (ne.2 : ℕ) + 1 = n) :
    ∃ r, blackMove q r := by
  let bx := (q.blackKing.1 : ℕ)
  let b := (q.blackKing.2 : ℕ)
  have hbxn : bx < n := q.blackKing.1.2
  have hbn : b < n := q.blackKing.2.2
  have hd : ∃ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) ∧ 0 ≤ dx ∧ dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧
      (0 ≤ (bx : ℤ) + dx ∧ (bx : ℤ) + dx < n) ∧ (0 ≤ (b : ℤ) + dy ∧ (b : ℤ) + dy < n) ∧
      2 ≤ ((q.whiteKing.1 : ℤ) - ((bx : ℤ) + dx)).natAbs ∧
      3 ≤ ((ne.2 : ℤ) - ((b : ℤ) + dy)).natAbs := by
    by_cases hxp : bx + 1 < n
    · exact ⟨1, 0, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, by omega, by omega⟩
    · by_cases hle : (ne.2 : ℕ) ≤ b
      · by_cases hbp : b + 1 < n
        · exact ⟨0, 1, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, by omega, by omega⟩
        · exact ⟨0, -1, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, by omega, by omega⟩
      · by_cases hb0 : 0 < b
        · exact ⟨0, -1, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, by omega, by omega⟩
        · exact ⟨0, 1, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, by omega, by omega⟩
  obtain ⟨dx, dy, _, _, _, _, hx0, hy0, hsep, hdy3⟩ := hd
  set nb := mkSq ((bx : ℤ) + dx) ((b : ℤ) + dy) hx0 hy0
  have hf := mkSq_fst ((bx : ℤ) + dx) ((b : ℤ) + dy) hx0 hy0
  have hs := mkSq_snd ((bx : ℤ) + dx) ((b : ℤ) + dy) hx0 hy0
  refine ⟨⟨q.whiteKing, nb, some ne⟩, mk_blackMove_noncap hql hqne ?_ ?_ ?_⟩
  · rw [kingStep_int, hf, hs]; omega
  · rw [hf]; exact Or.inl hsep
  · rw [hf, hs]; unfold xXMv0; omega

private lemma mate_vmove {n : ℕ} (hn : 13 ≤ n) {p : Position n} {e : Square n}
    (hinv : MateInv p) (he : p.empress = some e) {ney : ℕ} (hney : ney < n)
    (hne : ney ≠ (e.2 : ℕ)) (hney4 : ney = 0 ∨ ney = 1 ∨ ney + 2 = n ∨ ney + 1 = n)
    (hdist : 3 ≤ ((ney : ℤ) - (p.blackKing.2 : ℤ)).natAbs) :
    ∃ q : Position n, whiteMove p q ∧ (∃ r, blackMove q r) ∧
      ∀ r, blackMove q r → ∃ er, r.empress = some er ∧ MateInv r ∧
        (r.whiteKing = p.whiteKing ∧ er = (e.1, ⟨ney, hney⟩) ∧
          ((r.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ)).natAbs ≤ 1 ∧
          ((r.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ)).natAbs ≤ 1 ∧
          ((r.blackKing.1 : ℤ) ≠ p.blackKing.1 ∨ (r.blackKing.2 : ℤ) ≠ p.blackKing.2)) := by
  obtain ⟨hleg, _, e0, he0, hex1, hex2, hbx, hwx, _⟩ := hinv
  rw [he] at he0; cases he0
  set ne : Square n := (e.1, ⟨ney, hney⟩)
  have hstep : empressStep e ne (fun s => s = p.whiteKing ∨ s = p.blackKing) := by
    refine empressStep_vslide rfl (by dsimp only [ne]; omega) ?_
    intro j _ hocc
    rcases hocc with hw | hb
    · have h1 := congrArg (fun s : Square n => (s.1 : ℕ)) hw; dsimp only at h1; omega
    · have h1 := congrArg (fun s : Square n => (s.1 : ℕ)) hb; dsimp only at h1; omega
  have hnew : ne ≠ p.whiteKing := by rw [ne_eq, sq_eq_iff]; dsimp only [ne]; omega
  have hneb : ne ≠ p.blackKing := by rw [ne_eq, sq_eq_iff]; dsimp only [ne]; omega
  have hwm := mate_emove hleg he hstep hnew hneb
  set q : Position n := ⟨p.whiteKing, p.blackKing, some ne⟩
  have hex : ∃ r, blackMove q r :=
    mate_has_reply hn hwm.1 rfl hwx hbx hdist hney4
  refine ⟨q, hwm, hex, fun r hbm => ?_⟩
  obtain ⟨hrl, hrw, hrk, hre, hrnc⟩ := hbm
  rw [kingStep_int] at hrk; dsimp only [q] at hrw hrk hre
  have hnotcap : (some ne : Option (Square n)) ≠ some r.blackKing := by
    intro hc; injection hc with hc
    have : (ne.2 : ℕ) = (r.blackKing.2 : ℕ) := congrArg (fun s : Square n => (s.2 : ℕ)) hc
    dsimp only [ne] at this; omega
  rw [if_neg hnotcap] at hre
  have hnotfile : (r.blackKing.1 : ℕ) ≠ (e.1 : ℕ) := by
    intro hfx; apply hrnc
    refine ⟨ne, hre, empressStep_vslide (by dsimp only [ne]; omega)
      (by dsimp only [ne]; omega) ?_⟩
    intro j _ hocc
    have : ((ne.1, j).1 : ℕ) = (r.whiteKing.1 : ℕ) :=
      congrArg (fun s : Square n => (s.1 : ℕ)) hocc
    rw [hrw] at this; dsimp only [ne] at this; omega
  exact ⟨ne, hre, ⟨hrl, hrnc, ne, hre, hex1, hex2, by dsimp only [ne]; omega,
    by rw [hrw]; exact hwx, hney4⟩, hrw, rfl, by omega, by omega, by omega⟩

private lemma mate_hmove {n : ℕ} (hn : 13 ≤ n) {p : Position n} {e : Square n}
    (hinv : MateInv p) (he : p.empress = some e)
    (hncl : ¬ (((e.2 : ℕ) ≤ 1 ∧ (p.blackKing.2 : ℕ) ≤ 3) ∨
      (n ≤ (e.2 : ℕ) + 2 ∧ n ≤ (p.blackKing.2 : ℕ) + 4)))
    (hcond : (e.1 : ℕ) + 2 ≤ (p.blackKing.1 : ℕ) ∨
      ((p.whiteKing.1 : ℕ) + 1 = (e.1 : ℕ) ∧ ((p.whiteKing.2 : ℕ) = (p.blackKing.2 : ℕ) ∨
        ((p.blackKing.1 : ℕ) + 1 = n ∧
          (((p.blackKing.2 : ℕ) + 1 = n ∧ (p.whiteKing.2 : ℕ) + 2 = n) ∨
            ((p.blackKing.2 : ℕ) = 0 ∧ (p.whiteKing.2 : ℕ) = 1)))))) :
    ∃ q : Position n, whiteMove p q ∧ (checkmate q ∨
      ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → ∃ er, r.empress = some er ∧ MateInv r ∧
        mateMeas n r.whiteKing.1 r.whiteKing.2 r.blackKing.1 r.blackKing.2 er.1 er.2 <
          mateMeas n p.whiteKing.1 p.whiteKing.2 p.blackKing.1 p.blackKing.2 e.1 e.2)) := by
  obtain ⟨hleg, _, e0, he0, hex1, hex2, hbx, hwx, hey⟩ := hinv
  rw [he] at he0; cases he0
  have hbxn : (p.blackKing.1 : ℕ) < n := p.blackKing.1.2
  have hbn : (p.blackKing.2 : ℕ) < n := p.blackKing.2.2
  have hne1 : (e.1 : ℕ) + 1 < n := by omega
  set ne : Square n := (⟨(e.1 : ℕ) + 1, hne1⟩, e.2)
  have hstep : empressStep e ne (fun s => s = p.whiteKing ∨ s = p.blackKing) := by
    refine empressStep_hslide rfl (by dsimp only [ne]; omega) ?_
    intro i hi _; rw [between_int] at hi; dsimp only [ne] at hi; omega
  have hnew : ne ≠ p.whiteKing := by rw [ne_eq, sq_eq_iff]; dsimp only [ne]; omega
  have hneb : ne ≠ p.blackKing := by rw [ne_eq, sq_eq_iff]; dsimp only [ne]; omega
  have hwm := mate_emove hleg he hstep hnew hneb
  set q : Position n := ⟨p.whiteKing, p.blackKing, some ne⟩
  have hpost_all : ∀ r, blackMove q r → ∃ er, r.empress = some er ∧ MateInv r ∧
      mateMeas n r.whiteKing.1 r.whiteKing.2 r.blackKing.1 r.blackKing.2 er.1 er.2 <
        mateMeas n p.whiteKing.1 p.whiteKing.2 p.blackKing.1 p.blackKing.2 e.1 e.2 := by
    intro r hbm
    obtain ⟨hrl, hrw, hrk, hre, hrnc⟩ := hbm
    rw [kingStep_int] at hrk; dsimp only [q] at hrw hrk hre
    have hnotcap : (some ne : Option (Square n)) ≠ some r.blackKing := by
      intro hc; injection hc with hc
      have : (ne.2 : ℕ) = (r.blackKing.2 : ℕ) := congrArg (fun s : Square n => (s.2 : ℕ)) hc
      dsimp only [ne] at this; omega
    rw [if_neg hnotcap] at hre
    have hnotfile : (r.blackKing.1 : ℕ) ≠ (e.1 : ℕ) + 1 := by
      intro hfx; apply hrnc
      refine ⟨ne, hre, empressStep_vslide (by dsimp only [ne]; omega)
        (by dsimp only [ne]; omega) ?_⟩
      intro j _ hocc
      have : ((ne.1, j).1 : ℕ) = (r.whiteKing.1 : ℕ) :=
        congrArg (fun s : Square n => (s.1 : ℕ)) hocc
      rw [hrw] at this; dsimp only [ne] at this; omega
    have hsep := (kingSep_int r.whiteKing r.blackKing).mp ⟨hrl.1, hrl.2.1⟩
    rw [hrw] at hsep
    have hrbn : (r.blackKing.2 : ℕ) < n := r.blackKing.2.2
    have hrbx : (e.1 : ℕ) + 2 ≤ (r.blackKing.1 : ℕ) := by omega
    refine ⟨ne, hre, ⟨hrl, hrnc, ne, hre, by dsimp only [ne]; omega,
      by dsimp only [ne]; omega, by dsimp only [ne]; omega,
      by rw [hrw]; dsimp only [ne]; omega, hey⟩, ?_⟩
    rw [hrw]; dsimp only [ne]
    have hsub1 := mateMeas_sub_lt n p.whiteKing.1 p.whiteKing.2 r.blackKing.1 r.blackKing.2
      ((e.1 : ℕ) + 1) e.2 p.whiteKing.2.2
    have hbase : (n - 2 - ((e.1 : ℕ) + 1)) * n + ((e.1 : ℕ) + 1 - 1 - p.whiteKing.1) + 1 ≤
        (n - 2 - e.1) * n + ((e.1 : ℕ) - 1 - p.whiteKing.1) := by
      have hstep1 : n - 2 - (e.1 : ℕ) = (n - 2 - ((e.1 : ℕ) + 1)) + 1 := by omega
      rw [hstep1, Nat.succ_mul]; omega
    exact lt_of_lt_of_le hsub1 (le_trans (Nat.mul_le_mul_right _ hbase)
      (mateMeas_le_base n p.whiteKing.1 p.whiteKing.2 p.blackKing.1 p.blackKing.2 e.1 e.2))
  by_cases hlast : (e.1 : ℕ) + 1 = (p.blackKing.1 : ℕ)
  · have hqchk : q.blackInCheck := by
      refine ⟨ne, rfl, empressStep_vslide (by dsimp only [q, ne]; omega)
        (by dsimp only [q, ne]; omega) ?_⟩
      intro j _ hocc
      have := congrArg (fun s : Square n => (s.1 : ℕ)) hocc
      dsimp only [q, ne] at this; omega
    by_cases hex : ∃ r, blackMove q r
    · exact ⟨q, hwm, Or.inr ⟨hex, hpost_all⟩⟩
    · exact ⟨q, hwm, Or.inl ⟨hqchk, hex⟩⟩
  · have hex : ∃ r, blackMove q r :=
      mate_has_reply hn hwm.1 rfl (by dsimp only [q, ne]; omega)
        (by dsimp only [q, ne]; omega) (by dsimp only [q, ne]; omega) hey
    exact ⟨q, hwm, Or.inr ⟨hex, hpost_all⟩⟩

private lemma mate_wmove_step {n : ℕ} (hn : 13 ≤ n) {p : Position n} {e : Square n}
    (hinv : MateInv p) (he : p.empress = some e) {nwx nwy : ℕ} (hnwx : nwx < n) (hnwy : nwy < n)
    (hncl : ¬ (((e.2 : ℕ) ≤ 1 ∧ (p.blackKing.2 : ℕ) ≤ 3) ∨
      (n ≤ (e.2 : ℕ) + 2 ∧ n ≤ (p.blackKing.2 : ℕ) + 4)))
    (hne : ((p.whiteKing.1 : ℤ) ≠ nwx ∨ (p.whiteKing.2 : ℤ) ≠ nwy))
    (hdx : ((p.whiteKing.1 : ℤ) - nwx).natAbs ≤ 1)
    (hdy : ((p.whiteKing.2 : ℤ) - nwy).natAbs ≤ 1)
    (hnwx1 : nwx + 1 ≤ (e.1 : ℕ)) :
    ∃ q : Position n, whiteMove p q ∧ (∃ r, blackMove q r) ∧
      ∀ r, blackMove q r → ∃ er, r.empress = some er ∧ MateInv r ∧
        (r.whiteKing = (⟨nwx, hnwx⟩, ⟨nwy, hnwy⟩) ∧ er = e ∧
          ((r.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ)).natAbs ≤ 1 ∧
          ((r.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ)).natAbs ≤ 1 ∧
          ((r.blackKing.1 : ℤ) ≠ p.blackKing.1 ∨ (r.blackKing.2 : ℤ) ≠ p.blackKing.2)) := by
  obtain ⟨hleg, _, e0, he0, hex1, hex2, hbx, _, hey⟩ := hinv
  rw [he] at he0; cases he0
  set nw : Square n := (⟨nwx, hnwx⟩, ⟨nwy, hnwy⟩)
  have hwm : whiteMove p ⟨nw, p.blackKing, some e⟩ := by
    refine mate_wmove he ?_ ?_ ?_ (hleg.2.2 e he).2
    · rw [kingStep_int]; dsimp only [nw]; omega
    · dsimp only [nw]; omega
    · rw [ne_eq, sq_eq_iff]; dsimp only [nw]; omega
  have heyn : (e.2 : ℕ) < n := e.2.2
  set q : Position n := ⟨nw, p.blackKing, some e⟩
  have hex : ∃ r, blackMove q r :=
    mate_has_reply hn hwm.1 rfl hnwx1 hbx (by dsimp only [q]; omega) hey
  refine ⟨q, hwm, hex, fun r hbm => ?_⟩
  obtain ⟨hrl, hrw, hrk, hre, hrnc⟩ := hbm
  rw [kingStep_int] at hrk; dsimp only [q] at hrw hrk hre
  have hnotcap : (some e : Option (Square n)) ≠ some r.blackKing := by
    intro hc; injection hc with hc
    have : (e.2 : ℕ) = (r.blackKing.2 : ℕ) := congrArg (fun s : Square n => (s.2 : ℕ)) hc
    omega
  rw [if_neg hnotcap] at hre
  have hnotfile : (r.blackKing.1 : ℕ) ≠ (e.1 : ℕ) := by
    intro hfx; apply hrnc
    refine ⟨e, hre, empressStep_vslide (by omega) (by omega) ?_⟩
    intro j _ hocc
    have := congrArg (fun s : Square n => (s.1 : ℕ)) hocc
    rw [hrw] at this; dsimp only [nw] at this; omega
  exact ⟨e, hre, ⟨hrl, hrnc, e, hre, hex1, hex2, by omega,
    by rw [hrw]; exact hnwx1, hey⟩, hrw, rfl, by omega, by omega, by omega⟩

private def mateEpLo (n wy b ey : ℕ) : ℕ :=
  if ey ≤ 1 ∧ wy + b ≤ 7 then 4 else if n ≤ ey + 2 then 2 else 0

private def mateEpHi (n wy b ey : ℕ) : ℕ :=
  if n ≤ ey + 2 ∧ 2 * n ≤ wy + b + 9 then 4 else if ey ≤ 1 then 2 else 0

private lemma mateEpLo_mono {n wy b ey nwy rb ney : ℕ}
    (he1 : ney ≤ 1 → ey ≤ 1) (he2 : n ≤ ney + 2 → n ≤ ey + 2)
    (hsum : ney ≤ 1 → nwy + rb ≤ 7 → wy + b ≤ 7) :
    mateEpLo n nwy rb ney ≤ mateEpLo n wy b ey := by
  unfold mateEpLo; split_ifs <;> omega

private lemma mateEpHi_mono {n wy b ey nwy rb ney : ℕ}
    (he1 : ney ≤ 1 → ey ≤ 1) (he2 : n ≤ ney + 2 → n ≤ ey + 2)
    (hsum : n ≤ ney + 2 → 2 * n ≤ nwy + rb + 9 → 2 * n ≤ wy + b + 9) :
    mateEpHi n nwy rb ney ≤ mateEpHi n wy b ey := by
  unfold mateEpHi; split_ifs <;> omega

private lemma mateEpLo_strict {n wy b ey rb ney : ℕ} (hn : 13 ≤ n)
    (hcl : (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))
    (hwb : wy < b) (hdy : ((rb : ℤ) - b).natAbs ≤ 1)
    (hney : ney = if ey ≤ 1 then n - 1 else 0) :
    mateEpLo n wy rb ney + 2 ≤ mateEpLo n wy b ey := by
  subst hney; unfold mateEpLo; split_ifs <;> omega

private lemma mateEpHi_strict {n wy b ey rb ney : ℕ} (hn : 13 ≤ n) (hwyn : wy < n)
    (hcl : (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))
    (hwb : b < wy) (hdy : ((rb : ℤ) - b).natAbs ≤ 1)
    (hney : ney = if ey ≤ 1 then n - 1 else 0) :
    mateEpHi n wy rb ney + 2 ≤ mateEpHi n wy b ey := by
  subst hney; unfold mateEpHi; split_ifs <;> omega

private def mateSub1 (n wy bx b ex ey : ℕ) : ℕ :=
  let S := 3 * n + 6
  let cl := (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4)
  let rdy := wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))
  if (ex + 2 ≤ bx ∨ rdy) ∧ ¬ cl then 0
  else if rdy ∧ cl then 3 * S
  else if wy < b then
    mateEpLo n wy b ey * S + 3 * (n - wy) + (if cl then 1 else if wy + 1 = b then 2 else 0)
  else
    mateEpHi n wy b ey * S + 3 * (wy + 1) + (if cl then 1 else if b + 1 = wy then 2 else 0)

private lemma mateSub_eq (n wx wy bx b ex ey : ℕ) (h : ¬ (wx + 1 < ex)) :
    mateMeas n wx wy bx b ex ey =
      ((n - 2 - ex) * n + (ex - 1 - wx)) * (6 * (3 * n + 6)) + mateSub1 n wy bx b ex ey := by
  unfold mateMeas mateSub1 mateEpLo mateEpHi; dsimp only; rw [if_neg h]

private lemma mateSub1_le {n wy bx b ex ey v : ℕ}
    (h1 : ((wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) ∧
      ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))) → 3 * (3 * n + 6) ≤ v)
    (h2 : ¬ (ex + 2 ≤ bx ∧ ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))) →
      ¬ (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) →
      wy < b →
      mateEpLo n wy b ey * (3 * n + 6) + 3 * (n - wy) +
        (if (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4) then 1
         else if wy + 1 = b then 2 else 0) ≤ v)
    (h3 : ¬ (ex + 2 ≤ bx ∧ ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))) →
      ¬ (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) →
      b < wy →
      mateEpHi n wy b ey * (3 * n + 6) + 3 * (wy + 1) +
        (if (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4) then 1
         else if b + 1 = wy then 2 else 0) ≤ v) :
    mateSub1 n wy bx b ex ey ≤ v := by
  unfold mateSub1; dsimp only
  by_cases g0 : (ex + 2 ≤ bx ∨ wy = b ∨
      (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) ∧
      ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))
  · rw [if_pos g0]; exact Nat.zero_le _
  · rw [if_neg g0]
    by_cases g1 : (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) ∧
        ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))
    · rw [if_pos g1]; exact h1 g1
    · rw [if_neg g1]
      have hnr : ¬ (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) :=
        fun r => by
          by_cases hc : (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4)
          · exact g1 ⟨r, hc⟩
          · exact g0 ⟨Or.inr r, hc⟩
      have hnb : ¬ (ex + 2 ≤ bx ∧ ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))) :=
        fun ⟨a, c⟩ => g0 ⟨Or.inl a, c⟩
      by_cases g2 : wy < b
      · rw [if_pos g2]; exact h2 hnb hnr g2
      · rw [if_neg g2]
        exact h3 hnb hnr (by have : wy ≠ b := fun e => hnr (Or.inl e); omega)

private lemma mateSub1_eq_lo {n wy bx b ex ey : ℕ}
    (hbx : ¬ (ex + 2 ≤ bx ∧ ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))))
    (hrdy : ¬ (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))))
    (hw : wy < b) :
    mateSub1 n wy bx b ex ey = mateEpLo n wy b ey * (3 * n + 6) + 3 * (n - wy) +
      (if (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4) then 1
       else if wy + 1 = b then 2 else 0) := by
  have g0 : ¬ ((ex + 2 ≤ bx ∨ wy = b ∨
      (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) ∧
      ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))) := by
    rintro ⟨a | a, hc⟩
    · exact hbx ⟨a, hc⟩
    · exact hrdy a
  unfold mateSub1; dsimp only; rw [if_neg g0, if_neg (fun h => hrdy h.1), if_pos hw]

private lemma mateSub1_eq_hi {n wy bx b ex ey : ℕ}
    (hbx : ¬ (ex + 2 ≤ bx ∧ ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))))
    (hrdy : ¬ (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))))
    (hw : b < wy) :
    mateSub1 n wy bx b ex ey = mateEpHi n wy b ey * (3 * n + 6) + 3 * (wy + 1) +
      (if (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4) then 1
       else if b + 1 = wy then 2 else 0) := by
  have g0 : ¬ ((ex + 2 ≤ bx ∨ wy = b ∨
      (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) ∧
      ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))) := by
    rintro ⟨a | a, hc⟩
    · exact hbx ⟨a, hc⟩
    · exact hrdy a
  unfold mateSub1; dsimp only
  rw [if_neg g0, if_neg (fun h => hrdy h.1), if_neg (by omega)]

private lemma mateMeas_flip_lt {n wx wy bx b ex ey ney rbx rb : ℕ}
    (hn : 13 ≤ n) (hwyn : wy < n)
    (hcl : (ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4))
    (hney : ney = if ey ≤ 1 then n - 1 else 0)
    (hdy : ((rb : ℤ) - b).natAbs ≤ 1) :
    mateMeas n wx wy rbx rb ex ney < mateMeas n wx wy bx b ex ey := by
  have hnc1 : ¬ ((ney ≤ 1 ∧ rb ≤ 3) ∨ (n ≤ ney + 2 ∧ n ≤ rb + 4)) := by
    subst hney; split_ifs <;> omega
  by_cases hlt : wx + 1 < ex
  · unfold mateMeas; dsimp only; rw [if_pos hlt, if_pos hlt]
    exact Nat.add_lt_add_left (by rw [if_pos hcl, if_neg hnc1]; omega) _
  · rw [mateSub_eq n wx wy rbx rb ex ney hlt, mateSub_eq n wx wy bx b ex ey hlt]
    apply Nat.add_lt_add_left
    by_cases hrdy : wy = b ∨
        (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))
    · have hrhs : mateSub1 n wy bx b ex ey = 3 * (3 * n + 6) := by
        unfold mateSub1; dsimp only; rw [if_neg (fun h => h.2 hcl), if_pos ⟨hrdy, hcl⟩]
      rw [hrhs]; refine lt_of_le_of_lt (mateSub1_le (fun h => absurd h.2 hnc1) ?_ ?_)
        (show 2 * (3 * n + 6) + (3 * n + 5) < 3 * (3 * n + 6) by omega)
      · intro _ _ _
        have hep : mateEpLo n wy rb ney ≤ 2 := by
          subst hney; unfold mateEpLo; split_ifs <;> omega
        have hm := Nat.mul_le_mul_right (3 * n + 6) hep
        rw [if_neg hnc1]; split_ifs <;> omega
      · intro _ _ _
        have hep : mateEpHi n wy rb ney ≤ 2 := by
          subst hney; unfold mateEpHi; split_ifs <;> omega
        have hm := Nat.mul_le_mul_right (3 * n + 6) hep
        rw [if_neg hnc1]; split_ifs <;> omega
    · by_cases hwb : wy < b
      · rw [mateSub1_eq_lo (fun h => h.2 hcl) hrdy hwb, if_pos hcl]
        refine lt_of_le_of_lt (mateSub1_le (fun h => absurd h.2 hnc1) ?_ (fun _ _ _ => by omega))
          (Nat.lt_succ_self _)
        intro _ _ _
        have hm := Nat.mul_le_mul_right (3 * n + 6)
          (mateEpLo_strict hn hcl hwb hdy hney)
        rw [Nat.add_mul] at hm; rw [if_neg hnc1]; split_ifs <;> omega
      · have hbw : b < wy := by have : wy ≠ b := fun e => hrdy (Or.inl e); omega
        rw [mateSub1_eq_hi (fun h => h.2 hcl) hrdy hbw, if_pos hcl]
        refine lt_of_le_of_lt (mateSub1_le (fun h => absurd h.2 hnc1) (fun _ _ _ => by omega) ?_)
          (Nat.lt_succ_self _)
        intro _ _ _
        have hm := Nat.mul_le_mul_right (3 * n + 6)
          (mateEpHi_strict hn hwyn hcl hbw hdy hney)
        rw [Nat.add_mul] at hm; rw [if_neg hnc1]; split_ifs <;> omega

private lemma mateMeas_wait_lt {n wx wy bx b ex ey ney rbx rb : ℕ}
    (hn : 13 ≤ n) (hbx : bx = ex + 1) (hrbx : ex + 1 ≤ rbx) (hwx : wx + 1 = ex)
    (hey : ey = 0 ∨ ey = 1 ∨ ey + 2 = n ∨ ey + 1 = n)
    (hncl : ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4)))
    (hgap : wy + 1 = b ∨ b + 1 = wy)
    (hnrdy : ¬ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1))))
    (hney : ney = if ey ≤ 1 then 1 - ey else 2 * n - 3 - ey)
    (hdy : ((rb : ℤ) - b).natAbs ≤ 1)
    (hne : (rbx : ℤ) ≠ bx ∨ (rb : ℤ) ≠ b) :
    mateMeas n wx wy rbx rb ex ney < mateMeas n wx wy bx b ex ey := by
  have hlt : ¬ (wx + 1 < ex) := by omega
  have hrdy : ¬ (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) := by
    rintro (h | h)
    · omega
    · exact hnrdy h
  have hiff : (ney ≤ 1 ↔ ey ≤ 1) ∧ (n ≤ ney + 2 ↔ n ≤ ey + 2) := by
    subst hney; rcases hey with rfl | rfl | _ | _ <;> (split_ifs <;> omega)
  rw [mateSub_eq n wx wy rbx rb ex ney hlt, mateSub_eq n wx wy bx b ex ey hlt]
  apply Nat.add_lt_add_left
  rcases hgap with hgap1 | hgap1
  · have hwb : wy < b := by omega
    have hnrw : ¬ (rb < wy) := by clear hiff hncl hnrdy hrdy hey hne; omega
    rw [mateSub1_eq_lo (fun h => absurd h.1 (by omega)) hrdy hwb, if_neg hncl, if_pos hgap1]
    refine lt_of_le_of_lt (mateSub1_le ?_ ?_ (fun _ _ h => absurd h hnrw)) (Nat.lt_succ_self _)
    · rintro ⟨hr1, hcl1⟩
      have h7 : ey ≤ 1 ∧ wy + b ≤ 7 := by
        rcases hcl1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he1 := hiff.1.mp h1
          exact ⟨he1, by have : ¬ (b ≤ 3) := fun hb => hncl (Or.inl ⟨he1, hb⟩); omega⟩
        · have he2 := hiff.2.mp h1
          have : ¬ (n ≤ b + 4) := fun hb => hncl (Or.inr ⟨he2, hb⟩)
          exfalso; clear hiff hncl hnrdy hrdy hey hne
          rcases hr1 with _ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      have hep : 4 ≤ mateEpLo n wy b ey := by unfold mateEpLo; rw [if_pos h7]
      have hm := Nat.mul_le_mul_right (3 * n + 6) hep
      exact le_trans (Nat.mul_le_mul_right (3 * n + 6) (by omega : 3 ≤ 4))
        (le_trans hm (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    · intro hnb _ hwr
      have hsum : ney ≤ 1 → wy + rb ≤ 7 → wy + b ≤ 7 := fun _ _ => by
        clear hiff hncl hnrdy hrdy hey hne hnb; omega
      have hm := Nat.add_le_add_right (Nat.mul_le_mul_right (3 * n + 6)
        (mateEpLo_mono (wy := wy) (b := b) (nwy := wy) (rb := rb)
          hiff.1.mp hiff.2.mp hsum)) (3 * (n - wy))
      by_cases hc1 : (ney ≤ 1 ∧ rb ≤ 3) ∨ (n ≤ ney + 2 ∧ n ≤ rb + 4)
      · rw [if_pos hc1]; exact Nat.add_le_add_right hm 1
      · have h2 : ¬ (ex + 2 ≤ rbx) := fun h => hnb ⟨h, hc1⟩
        have hrx : rbx = bx := by clear hiff hncl hnrdy hrdy hey hne hnb hc1 hm hsum; omega
        have hrb : rb ≠ b := by
          rcases hne with h | h
          · exact absurd (congrArg (Nat.cast (R := ℤ)) hrx) h
          · exact fun e => h (congrArg (Nat.cast (R := ℤ)) e)
        have hng : ¬ (wy + 1 = rb) := fun e => hrb (e.symm.trans hgap1)
        rw [if_neg hc1, if_neg hng]; exact Nat.le_succ_of_le hm
  · have hbw : b < wy := by omega
    have hnwr : ¬ (wy < rb) := by clear hiff hncl hnrdy hrdy hey hne; omega
    rw [mateSub1_eq_hi (fun h => absurd h.1 (by omega)) hrdy hbw, if_neg hncl, if_pos hgap1]
    refine lt_of_le_of_lt (mateSub1_le ?_ (fun _ _ h => absurd h hnwr) ?_) (Nat.lt_succ_self _)
    · rintro ⟨hr1, hcl1⟩
      have h9 : n ≤ ey + 2 ∧ 2 * n ≤ wy + b + 9 := by
        rcases hcl1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he1 := hiff.1.mp h1
          have : ¬ (b ≤ 3) := fun hb => hncl (Or.inl ⟨he1, hb⟩)
          exfalso; clear hiff hncl hnrdy hrdy hey hne
          rcases hr1 with _ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
        · have he2 := hiff.2.mp h1
          exact ⟨he2, by have : ¬ (n ≤ b + 4) := fun hb => hncl (Or.inr ⟨he2, hb⟩); omega⟩
      have hep : 4 ≤ mateEpHi n wy b ey := by unfold mateEpHi; rw [if_pos h9]
      have hm := Nat.mul_le_mul_right (3 * n + 6) hep
      exact le_trans (Nat.mul_le_mul_right (3 * n + 6) (by omega : 3 ≤ 4))
        (le_trans hm (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    · intro hnb _ hrw
      have hsum : n ≤ ney + 2 → 2 * n ≤ wy + rb + 9 → 2 * n ≤ wy + b + 9 := fun _ _ => by
        clear hiff hncl hnrdy hrdy hey hne hnb; omega
      have hm := Nat.add_le_add_right (Nat.mul_le_mul_right (3 * n + 6)
        (mateEpHi_mono (wy := wy) (b := b) (nwy := wy) (rb := rb)
          hiff.1.mp hiff.2.mp hsum)) (3 * (wy + 1))
      by_cases hc1 : (ney ≤ 1 ∧ rb ≤ 3) ∨ (n ≤ ney + 2 ∧ n ≤ rb + 4)
      · rw [if_pos hc1]; exact Nat.add_le_add_right hm 1
      · have h2 : ¬ (ex + 2 ≤ rbx) := fun h => hnb ⟨h, hc1⟩
        have hrx : rbx = bx := by clear hiff hncl hnrdy hrdy hey hne hnb hc1 hm hsum; omega
        have hrb : rb ≠ b := by
          rcases hne with h | h
          · exact absurd (congrArg (Nat.cast (R := ℤ)) hrx) h
          · exact fun e => h (congrArg (Nat.cast (R := ℤ)) e)
        have hng : ¬ (rb + 1 = wy) := fun e => hrb (by omega)
        rw [if_neg hc1, if_neg hng]; exact Nat.le_succ_of_le hm

private lemma mateMeas_chase_lt {n wx wy bx b ex ey nwy rbx rb : ℕ}
    (hn : 13 ≤ n) (hbn : b < n) (hbx : bx = ex + 1) (hwx : wx + 1 = ex)
    (hncl : ¬ ((ey ≤ 1 ∧ b ≤ 3) ∨ (n ≤ ey + 2 ∧ n ≤ b + 4)))
    (hgap : wy + 2 ≤ b ∨ b + 2 ≤ wy)
    (hnwy : nwy = if wy < b then wy + 1 else wy - 1)
    (hdy : ((rb : ℤ) - b).natAbs ≤ 1) :
    mateMeas n wx nwy rbx rb ex ey < mateMeas n wx wy bx b ex ey := by
  have hlt : ¬ (wx + 1 < ex) := by omega
  have hrdy : ¬ (wy = b ∨ (bx + 1 = n ∧ ((b + 1 = n ∧ wy + 2 = n) ∨ (b = 0 ∧ wy = 1)))) := by
    omega
  rw [mateSub_eq n wx nwy rbx rb ex ey hlt, mateSub_eq n wx wy bx b ex ey hlt]
  apply Nat.add_lt_add_left
  by_cases hwb : wy < b
  · have hnw : nwy = wy + 1 := by rw [hnwy, if_pos hwb]
    rw [mateSub1_eq_lo (fun h => by omega) hrdy hwb, if_neg hncl, if_neg (by omega)]
    refine lt_of_le_of_lt (mateSub1_le ?_ ?_ (fun _ _ _ => by omega))
      (show mateEpLo n wy b ey * (3 * n + 6) + 3 * (n - wy) - 1 <
        mateEpLo n wy b ey * (3 * n + 6) + 3 * (n - wy) + 0 by omega)
    · rintro ⟨hr1, hcl1⟩
      have h7 : ey ≤ 1 ∧ wy + b ≤ 7 := by
        rcases hcl1 with ⟨_, _⟩ | ⟨_, _⟩
        · omega
        · exfalso; rcases hr1 with _ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
      have hep : 4 ≤ mateEpLo n wy b ey := by unfold mateEpLo; rw [if_pos h7]
      have hm := Nat.mul_le_mul_right (3 * n + 6) hep; omega
    · intro _ _ _
      have hm := Nat.mul_le_mul_right (3 * n + 6)
        (mateEpLo_mono (n := n) (wy := wy) (b := b) (ey := ey)
          (nwy := nwy) (rb := rb) (ney := ey) id id (by omega))
      split_ifs <;> omega
  · have hbw : b < wy := by omega
    have hnw : nwy = wy - 1 := by rw [hnwy, if_neg hwb]
    rw [mateSub1_eq_hi (fun h => by omega) hrdy hbw, if_neg hncl, if_neg (by omega)]
    refine lt_of_le_of_lt (mateSub1_le ?_ (fun _ _ _ => by omega) ?_)
      (show mateEpHi n wy b ey * (3 * n + 6) + 3 * (wy + 1) - 1 <
        mateEpHi n wy b ey * (3 * n + 6) + 3 * (wy + 1) + 0 by omega)
    · rintro ⟨hr1, hcl1⟩
      have h9 : n ≤ ey + 2 ∧ 2 * n ≤ wy + b + 9 := by
        rcases hcl1 with ⟨_, _⟩ | ⟨_, _⟩
        · exfalso; rcases hr1 with _ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
        · omega
      have hep : 4 ≤ mateEpHi n wy b ey := by unfold mateEpHi; rw [if_pos h9]
      have hm := Nat.mul_le_mul_right (3 * n + 6) hep; omega
    · intro _ _ _
      have hm := Nat.mul_le_mul_right (3 * n + 6)
        (mateEpHi_mono (n := n) (wy := wy) (b := b) (ey := ey)
          (nwy := nwy) (rb := rb) (ney := ey) id id (by omega))
      split_ifs <;> omega

private lemma mate_step {n : ℕ} (hn : 13 ≤ n) {p : Position n} {e : Square n}
    (hinv : MateInv p) (he : p.empress = some e) :
    ∃ q : Position n, whiteMove p q ∧ (checkmate q ∨
      ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → ∃ er, r.empress = some er ∧ MateInv r ∧
        mateMeas n r.whiteKing.1 r.whiteKing.2 r.blackKing.1 r.blackKing.2 er.1 er.2 <
          mateMeas n p.whiteKing.1 p.whiteKing.2 p.blackKing.1 p.blackKing.2 e.1 e.2)) := by
  obtain ⟨_, _, e0, he0, hex1, hex2, hbx, hwx, hey⟩ := id hinv
  rw [he] at he0; cases he0
  have hwxn : (p.whiteKing.1 : ℕ) < n := p.whiteKing.1.2
  have hwyn : (p.whiteKing.2 : ℕ) < n := p.whiteKing.2.2
  have hbxn : (p.blackKing.1 : ℕ) < n := p.blackKing.1.2
  have hbn : (p.blackKing.2 : ℕ) < n := p.blackKing.2.2
  have heyn : (e.2 : ℕ) < n := e.2.2
  by_cases hcl : ((e.2 : ℕ) ≤ 1 ∧ (p.blackKing.2 : ℕ) ≤ 3) ∨
      (n ≤ (e.2 : ℕ) + 2 ∧ n ≤ (p.blackKing.2 : ℕ) + 4)
  · set ney : ℕ := if (e.2 : ℕ) ≤ 1 then n - 1 else 0
    have hney : ney < n := by dsimp only [ney]; split_ifs <;> omega
    obtain ⟨q, hwm, hex, hall⟩ := mate_vmove hn hinv he hney
      (by dsimp only [ney]; split_ifs <;> omega)
      (by dsimp only [ney]; split_ifs <;> omega)
      (by dsimp only [ney]; split_ifs <;> omega)
    refine ⟨q, hwm, Or.inr ⟨hex, fun r hbm => ?_⟩⟩
    obtain ⟨er, her, hri, hrw, hre, _, hdy, _⟩ := hall r hbm
    refine ⟨er, her, hri, ?_⟩
    rw [hrw, hre]
    exact mateMeas_flip_lt hn hwyn hcl rfl hdy
  · by_cases hbx2 : (e.1 : ℕ) + 2 ≤ (p.blackKing.1 : ℕ)
    · exact mate_hmove hn hinv he hcl (Or.inl hbx2)
    · by_cases hwx2 : (p.whiteKing.1 : ℕ) + 1 < (e.1 : ℕ)
      · have hwx1n : (p.whiteKing.1 : ℕ) + 1 < n := by omega
        obtain ⟨q, hwm, hex, hall⟩ := mate_wmove_step hn hinv he hwx1n hwyn hcl
          (by omega) (by omega) (by omega) (by omega)
        refine ⟨q, hwm, Or.inr ⟨hex, fun r hbm => ?_⟩⟩
        obtain ⟨er, her, hri, hrw, hre, _, _, _⟩ := hall r hbm
        refine ⟨er, her, hri, ?_⟩
        rw [hrw, hre]; dsimp only
        have h1 := mateMeas_sub_lt n ((p.whiteKing.1 : ℕ) + 1) p.whiteKing.2
          r.blackKing.1 r.blackKing.2 e.1 e.2 hwyn
        have h2 : (n - 2 - (e.1 : ℕ)) * n + ((e.1 : ℕ) - 1 - ((p.whiteKing.1 : ℕ) + 1)) + 1 =
            (n - 2 - (e.1 : ℕ)) * n + ((e.1 : ℕ) - 1 - (p.whiteKing.1 : ℕ)) := by omega
        rw [h2] at h1
        exact lt_of_lt_of_le h1 (mateMeas_le_base n p.whiteKing.1 p.whiteKing.2
          p.blackKing.1 p.blackKing.2 e.1 e.2)
      · by_cases hrdy : (p.whiteKing.2 : ℕ) = (p.blackKing.2 : ℕ) ∨
            ((p.blackKing.1 : ℕ) + 1 = n ∧
              (((p.blackKing.2 : ℕ) + 1 = n ∧ (p.whiteKing.2 : ℕ) + 2 = n) ∨
                ((p.blackKing.2 : ℕ) = 0 ∧ (p.whiteKing.2 : ℕ) = 1)))
        · exact mate_hmove hn hinv he hcl (Or.inr ⟨by omega, hrdy⟩)
        · by_cases hgap1 : (p.whiteKing.2 : ℕ) + 1 = (p.blackKing.2 : ℕ) ∨
              (p.blackKing.2 : ℕ) + 1 = (p.whiteKing.2 : ℕ)
          · set ney : ℕ := if (e.2 : ℕ) ≤ 1 then 1 - (e.2 : ℕ) else 2 * n - 3 - (e.2 : ℕ)
            have hney : ney < n := by dsimp only [ney]; split_ifs <;> omega
            obtain ⟨q, hwm, hex, hall⟩ := mate_vmove hn hinv he hney
              (by dsimp only [ney]; split_ifs <;> omega)
              (by dsimp only [ney]; split_ifs <;> omega)
              (by dsimp only [ney]; split_ifs <;> omega)
            refine ⟨q, hwm, Or.inr ⟨hex, fun r hbm => ?_⟩⟩
            obtain ⟨er, her, hri, hrw, hre, _, hdy, hne⟩ := hall r hbm
            refine ⟨er, her, hri, ?_⟩
            have hrbx : (e.1 : ℕ) + 1 ≤ (r.blackKing.1 : ℕ) := by
              obtain ⟨_, _, e2, he2, _, _, h1, _, _⟩ := hri
              rw [her] at he2; cases he2; rw [hre] at h1; exact h1
            rw [hrw, hre]; dsimp only
            exact mateMeas_wait_lt hn (by omega) hrbx (by omega) hey hcl hgap1
              (fun h => hrdy (Or.inr h)) rfl hdy hne
          · set nwy : ℕ := if (p.whiteKing.2 : ℕ) < (p.blackKing.2 : ℕ) then
              (p.whiteKing.2 : ℕ) + 1 else (p.whiteKing.2 : ℕ) - 1
            have hnwy : nwy < n := by dsimp only [nwy]; split_ifs <;> omega
            obtain ⟨q, hwm, hex, hall⟩ := mate_wmove_step hn hinv he hwxn hnwy hcl
              (by dsimp only [nwy]; split_ifs <;> omega) (by omega)
              (by dsimp only [nwy]; split_ifs <;> omega) hwx
            refine ⟨q, hwm, Or.inr ⟨hex, fun r hbm => ?_⟩⟩
            obtain ⟨er, her, hri, hrw, hre, _, hdy, _⟩ := hall r hbm
            refine ⟨er, her, hri, ?_⟩
            rw [hrw, hre]; dsimp only
            exact mateMeas_chase_lt hn hbn (by omega) (by omega) hcl (by omega) rfl hdy

private lemma mate_of_inv {n : ℕ} (hn : 13 ≤ n) :
    ∀ M : ℕ, ∀ p : Position n, ∀ e : Square n, MateInv p → p.empress = some e →
      mateMeas n p.whiteKing.1 p.whiteKing.2 p.blackKing.1 p.blackKing.2 e.1 e.2 < M →
      whiteMatesWithin M p
  | 0, _, _, _, _, hlt => by omega
  | M + 1, p, e, hinv, he, hlt => by
    obtain ⟨q, hwm, hpost⟩ := mate_step hn hinv he
    refine ⟨q, hwm, ?_⟩
    rcases hpost with hcm | ⟨hex, hall⟩
    · exact Or.inl hcm
    · refine Or.inr ⟨hex, fun r hbm => ?_⟩
      obtain ⟨er, her, hri, hm⟩ := hall r hbm
      exact mate_of_inv hn M r er hri her (by omega)

/-- The canonical starting position: White king `(0, 0)`, Black king `(n / 2, n / 2)`, empress
`(1, 0)`. -/
private def centralPos (n : ℕ) (hn : 13 ≤ n) : Position n where
  whiteKing := (⟨0, by omega⟩, ⟨0, by omega⟩)
  blackKing := (⟨n / 2, by omega⟩, ⟨n / 2, by omega⟩)
  empress := some (⟨1, by omega⟩, ⟨0, by omega⟩)

private lemma centralPos_legal {n : ℕ} (hn : 13 ≤ n) : (centralPos n hn).legal := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ne_eq, sq_eq_iff]; dsimp only [centralPos]; omega
  · rw [kingStep_int]; dsimp only [centralPos]; omega
  · rintro e he; dsimp only [centralPos] at he; cases he
    rw [ne_eq, sq_eq_iff, ne_eq, sq_eq_iff]; dsimp only [centralPos]; omega

private lemma centralPos_not_check {n : ℕ} (hn : 13 ≤ n) :
    ¬ (centralPos n hn).blackInCheck := by
  rintro ⟨e, he, hs⟩
  dsimp only [centralPos] at he; cases he
  have h := empressStep_imp_xXMv0 hs
  dsimp only [centralPos, xXMv0] at h; omega

private lemma centralPos_mates {n : ℕ} (hn : 13 ≤ n) :
    ∃ k : ℕ, whiteMatesWithin k (centralPos n hn) := by
  set p := centralPos n hn
  set c := n / 2
  set ne : Square n := (⟨c - 1, by omega⟩, ⟨0, by omega⟩)
  have hstep : empressStep (⟨1, by omega⟩, ⟨0, by omega⟩) ne
      (fun s => s = p.whiteKing ∨ s = p.blackKing) := by
    refine empressStep_hslide rfl (by dsimp only [ne]; omega) ?_
    intro i hi hocc
    rw [between_int] at hi; dsimp only [ne] at hi
    rcases hocc with hw | hb
    · have : ((i, (⟨0, by omega⟩ : Fin n)).1 : ℕ) = (p.whiteKing.1 : ℕ) :=
        congrArg (fun s : Square n => (s.1 : ℕ)) hw
      dsimp only [p, centralPos] at this; omega
    · have : ((i, (⟨0, by omega⟩ : Fin n)).1 : ℕ) = (p.blackKing.1 : ℕ) :=
        congrArg (fun s : Square n => (s.1 : ℕ)) hb
      dsimp only [p, centralPos] at this; omega
  have hwm : whiteMove p ⟨p.whiteKing, p.blackKing, some ne⟩ :=
    mate_emove (centralPos_legal hn) rfl hstep
      (by rw [ne_eq, sq_eq_iff]; dsimp only [ne, p, centralPos]; omega)
      (by rw [ne_eq, sq_eq_iff]; dsimp only [ne, p, centralPos]; omega)
  set q : Position n := ⟨p.whiteKing, p.blackKing, some ne⟩
  have hex : ∃ r, blackMove q r := by
    have hx0 : 0 ≤ (c : ℤ) + 1 ∧ (c : ℤ) + 1 < n := by omega
    set nb := mkSq ((c : ℤ) + 1) ((c : ℤ) + 1) hx0 hx0
    refine ⟨⟨p.whiteKing, nb, some ne⟩, mk_blackMove_noncap hwm.1 rfl ?_ ?_ ?_⟩
    · rw [kingStep_int, mkSq_fst, mkSq_snd]; dsimp only [q, p, centralPos]; omega
    · rw [mkSq_fst, mkSq_snd]
      have hw0 : ((p.whiteKing.1 : ℕ) : ℤ) = 0 := rfl
      exact Or.inl (by rw [hw0]; omega)
    · rw [mkSq_fst, mkSq_snd]; unfold xXMv0; dsimp only [ne]; omega
  set K : ℕ := n * n * (6 * (3 * n + 6)) + 1
  refine ⟨K + 1, q, hwm, Or.inr ⟨hex, fun r hbm => ?_⟩⟩
  obtain ⟨hrl, hrw, hrk, hre, hrnc⟩ := hbm
  rw [kingStep_int] at hrk
  dsimp only [q, p, centralPos] at hrw hrk hre
  have hnotcap : (some ne : Option (Square n)) ≠ some r.blackKing := by
    intro hc; injection hc with hc
    have : (ne.2 : ℕ) = (r.blackKing.2 : ℕ) := congrArg (fun s : Square n => (s.2 : ℕ)) hc
    dsimp only [ne] at this; omega
  rw [if_neg hnotcap] at hre
  have hnotfile : (r.blackKing.1 : ℕ) ≠ c - 1 := by
    intro hfx; apply hrnc
    refine ⟨ne, hre, empressStep_vslide (by dsimp only [ne]; omega)
      (by dsimp only [ne]; omega) ?_⟩
    intro j _ hocc
    have : ((ne.1, j).1 : ℕ) = (r.whiteKing.1 : ℕ) :=
      congrArg (fun s : Square n => (s.1 : ℕ)) hocc
    rw [hrw] at this; dsimp only [ne, p, centralPos] at this; omega
  have hri : MateInv r := ⟨hrl, hrnc, ne, hre, by dsimp only [ne]; omega,
    by dsimp only [ne]; omega, by dsimp only [ne]; omega,
    by rw [hrw]; dsimp only [ne, p, centralPos]; omega, Or.inl rfl⟩
  apply mate_of_inv hn K r ne hri hre
  have hsub := mateMeas_sub_lt n r.whiteKing.1 r.whiteKing.2 r.blackKing.1 r.blackKing.2
    ne.1 ne.2 r.whiteKing.2.2
  have hbd : (n - 2 - (ne.1 : ℕ)) * n + ((ne.1 : ℕ) - 1 - (r.whiteKing.1 : ℕ)) + 1 ≤ n * n := by
    have ha : (n - 2 - (ne.1 : ℕ)) * n ≤ (n - 1) * n :=
      Nat.mul_le_mul_right n (by dsimp only [ne]; omega)
    have hb : (n - 1) * n + n = n * n := by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (by omega))]
    have hc : (ne.1 : ℕ) - 1 - (r.whiteKing.1 : ℕ) + 1 ≤ n := by dsimp only [ne]; omega
    omega
  exact lt_of_lt_of_le hsub (Nat.le_succ_of_le (Nat.mul_le_mul_right _ hbd))

/-! ## Section 2: Smooth `l_infinity` exponential potential -/

private lemma exp_quad_le {t : ℝ} (ht : |t| ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  have hb := Real.exp_bound ht (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    Nat.factorial, Nat.cast_one, div_one, zero_add] at hb
  have h1 := (abs_le.mp hb).2
  rw [sq_abs t] at h1
  have h3 : 0 ≤ t ^ 2 := sq_nonneg t
  norm_num at h1
  linarith

private noncomputable def mgf (β x y : ℝ) : ℝ :=
  Real.exp (β * x) + Real.exp (-(β * x)) + Real.exp (β * y) + Real.exp (-(β * y))

private noncomputable def gradX (β x y : ℝ) : ℝ :=
  (Real.exp (β * x) - Real.exp (-(β * x))) / mgf β x y

private noncomputable def gradY (β x y : ℝ) : ℝ :=
  (Real.exp (β * y) - Real.exp (-(β * y))) / mgf β x y

private lemma mgf_pos (β x y : ℝ) : 0 < mgf β x y := by
  unfold mgf
  linarith [Real.exp_pos (β * x), Real.exp_pos (-(β * x)),
    Real.exp_pos (β * y), Real.exp_pos (-(β * y))]

private lemma grad_l1_le_one (β x y : ℝ) : |gradX β x y| + |gradY β x y| ≤ 1 := by
  have hm := mgf_pos β x y
  unfold gradX gradY
  rw [abs_div, abs_div, abs_of_pos hm, ← add_div, div_le_one hm]
  have hx1 := Real.exp_pos (β * x)
  have hx2 := Real.exp_pos (-(β * x))
  have hy1 := Real.exp_pos (β * y)
  have hy2 := Real.exp_pos (-(β * y))
  have hax : |Real.exp (β * x) - Real.exp (-(β * x))| ≤
      Real.exp (β * x) + Real.exp (-(β * x)) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hay : |Real.exp (β * y) - Real.exp (-(β * y))| ≤
      Real.exp (β * y) + Real.exp (-(β * y)) := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold mgf; linarith

private lemma mgf_zero_le (β : ℝ) : mgf β 0 0 ≤ Real.exp 2 := by
  unfold mgf
  simp only [mul_zero, neg_zero, Real.exp_zero]
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private lemma exp_max_le_mgf {β : ℝ} (hβ : 0 ≤ β) (x y : ℝ) :
    Real.exp (β * max |x| |y|) ≤ mgf β x y := by
  have _ := hβ
  unfold mgf
  have hx1 := Real.exp_pos (β * x)
  have hx2 := Real.exp_pos (-(β * x))
  have hy1 := Real.exp_pos (β * y)
  have hy2 := Real.exp_pos (-(β * y))
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hy, mul_neg]; linarith
  · rw [max_eq_left hyx]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_nonpos hx, mul_neg]; linarith

private lemma mgf_block_step {β L x y dx dy : ℝ} (hβ : 0 < β) (hβL : β * L ≤ 1)
    (hdx : |dx| ≤ L) (hdy : |dy| ≤ L) :
    mgf β (x + dx) (y + dy) ≤
      mgf β x y * Real.exp (β * (gradX β x y * dx + gradY β x y * dy + β * L ^ 2)) := by
  have hbx : |β * dx| ≤ β * L := by
    rw [abs_mul, abs_of_pos hβ]; exact mul_le_mul_of_nonneg_left hdx hβ.le
  have hby : |β * dy| ≤ β * L := by
    rw [abs_mul, abs_of_pos hβ]; exact mul_le_mul_of_nonneg_left hdy hβ.le
  have hsqx : (β * dx) ^ 2 ≤ (β * L) ^ 2 := by
    rw [← sq_abs (β * dx)]; nlinarith [abs_nonneg (β * dx)]
  have hsqy : (β * dy) ^ 2 ≤ (β * L) ^ 2 := by
    rw [← sq_abs (β * dy)]; nlinarith [abs_nonneg (β * dy)]
  have e1 : Real.exp (β * (x + dx)) ≤
      Real.exp (β * x) * (1 + β * dx + (β * L) ^ 2) := by
    rw [mul_add, Real.exp_add]
    have := exp_quad_le (le_trans hbx hβL)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have e2 : Real.exp (-(β * (x + dx))) ≤
      Real.exp (-(β * x)) * (1 - β * dx + (β * L) ^ 2) := by
    have heq : -(β * (x + dx)) = -(β * x) + -(β * dx) := by ring
    rw [heq, Real.exp_add]
    have := exp_quad_le (t := -(β * dx)) (by rw [abs_neg]; exact le_trans hbx hβL)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
  have e3 : Real.exp (β * (y + dy)) ≤
      Real.exp (β * y) * (1 + β * dy + (β * L) ^ 2) := by
    rw [mul_add, Real.exp_add]
    have := exp_quad_le (le_trans hby hβL)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have e4 : Real.exp (-(β * (y + dy))) ≤
      Real.exp (-(β * y)) * (1 - β * dy + (β * L) ^ 2) := by
    have heq : -(β * (y + dy)) = -(β * y) + -(β * dy) := by ring
    rw [heq, Real.exp_add]
    have := exp_quad_le (t := -(β * dy)) (by rw [abs_neg]; exact le_trans hby hβL)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
  have hm := mgf_pos β x y
  have hsum : mgf β (x + dx) (y + dy) ≤
      mgf β x y * (1 + β * (gradX β x y * dx + gradY β x y * dy + β * L ^ 2)) := by
    have hgx : gradX β x y * mgf β x y = Real.exp (β * x) - Real.exp (-(β * x)) :=
      div_mul_cancel₀ _ (ne_of_gt hm)
    have hgy : gradY β x y * mgf β x y = Real.exp (β * y) - Real.exp (-(β * y)) :=
      div_mul_cancel₀ _ (ne_of_gt hm)
    have hlin : mgf β x y * (1 + β * (gradX β x y * dx + gradY β x y * dy + β * L ^ 2)) =
        mgf β x y * (1 + (β * L) ^ 2) + β * dx * (gradX β x y * mgf β x y) +
          β * dy * (gradY β x y * mgf β x y) := by ring
    rw [hlin, hgx, hgy]; unfold mgf at e1 e2 e3 e4 ⊢; linarith
  have hexp : 1 + β * (gradX β x y * dx + gradY β x y * dy + β * L ^ 2) ≤
      Real.exp (β * (gradX β x y * dx + gradY β x y * dy + β * L ^ 2)) := by
    linarith [Real.add_one_le_exp (β * (gradX β x y * dx + gradY β x y * dy + β * L ^ 2))]
  exact le_trans hsum (mul_le_mul_of_nonneg_left hexp hm.le)

private lemma max_le_of_mgf_le {β x y S : ℝ} (hβ : 0 < β)
    (h : mgf β x y ≤ Real.exp (2 + β * S)) :
    max |x| |y| ≤ S + 2 / β := by
  have h1 : β * max |x| |y| ≤ 2 + β * S :=
    Real.exp_le_exp.mp (le_trans (exp_max_le_mgf hβ.le x y) h)
  have h2 : β * (S + 2 / β) = 2 + β * S := by
    have hne : β ≠ 0 := ne_of_gt hβ
    field_simp; ring
  nlinarith

/-! ## Section 3: Dihedral octant normalization on relative integer coordinates -/

private abbrev Oct := Bool × Bool × Bool

private def octX (σ : Oct) (x y : ℤ) : ℤ :=
  let x1 := if σ.1 then -x else x
  let y1 := if σ.2.1 then -y else y
  if σ.2.2 then y1 else x1

private def octY (σ : Oct) (x y : ℤ) : ℤ :=
  let x1 := if σ.1 then -x else x
  let y1 := if σ.2.1 then -y else y
  if σ.2.2 then x1 else y1

private def unOctX (σ : Oct) (x y : ℤ) : ℤ :=
  let x1 := if σ.2.2 then y else x
  if σ.1 then -x1 else x1

private def unOctY (σ : Oct) (x y : ℤ) : ℤ :=
  let y1 := if σ.2.2 then x else y
  if σ.2.1 then -y1 else y1

private lemma oct_unOct (σ : Oct) (x y : ℤ) :
    octX σ (unOctX σ x y) (unOctY σ x y) = x ∧ octY σ (unOctX σ x y) (unOctY σ x y) = y := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [octX, octY, unOctX, unOctY]

private lemma oct_sub (σ : Oct) (x1 y1 x2 y2 : ℤ) :
    octX σ (x1 - x2) (y1 - y2) = octX σ x1 y1 - octX σ x2 y2 ∧
      octY σ (x1 - x2) (y1 - y2) = octY σ x1 y1 - octY σ x2 y2 := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;>
    simp [octX, octY] <;> omega

private lemma oct_add (σ : Oct) (x1 y1 x2 y2 : ℤ) :
    octX σ (x1 + x2) (y1 + y2) = octX σ x1 y1 + octX σ x2 y2 ∧
      octY σ (x1 + x2) (y1 + y2) = octY σ x1 y1 + octY σ x2 y2 := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;>
    simp [octX, octY] <;> omega

private lemma oct_sep (σ : Oct) (x y : ℤ) :
    (2 ≤ (octX σ x y).natAbs ∨ 2 ≤ (octY σ x y).natAbs) ↔ (2 ≤ x.natAbs ∨ 2 ≤ y.natAbs) := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [octX, octY] <;> omega

private lemma oct_le1 (σ : Oct) (x y : ℤ) :
    ((octX σ x y).natAbs ≤ 1 ∧ (octY σ x y).natAbs ≤ 1) ↔ (x.natAbs ≤ 1 ∧ y.natAbs ≤ 1) := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [octX, octY] <;> omega

private lemma oct_ne0 (σ : Oct) (x y : ℤ) :
    (octX σ x y ≠ 0 ∨ octY σ x y ≠ 0) ↔ (x ≠ 0 ∨ y ≠ 0) := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [octX, octY] <;> omega

private lemma oct_xmv0 (σ : Oct) (fx fy tx ty : ℤ) :
    xXMv0 (octX σ fx fy) (octY σ fx fy) (octX σ tx ty) (octY σ tx ty) ↔
      xXMv0 fx fy tx ty := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;>
    simp [octX, octY, xXMv0] <;> omega

private lemma unOct_dir (σ : Oct) {dx dy : ℤ}
    (h : (dx ≠ 0 ∨ dy ≠ 0) ∧ dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1) :
    (unOctX σ dx dy ≠ 0 ∨ unOctY σ dx dy ≠ 0) ∧
      (unOctX σ dx dy).natAbs ≤ 1 ∧ (unOctY σ dx dy).natAbs ≤ 1 := by
  rcases σ with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;>
    simp [unOctX, unOctY] at h ⊢ <;> omega

private lemma exists_sign_bool (u : ℝ) :
    ∃ s : Bool, ∀ d : ℤ, u * (d : ℝ) = |u| * ((if s then -d else d : ℤ) : ℝ) := by
  by_cases h : u < 0
  · refine ⟨true, fun d => ?_⟩
    simp only [if_true, Int.cast_neg, abs_of_neg h]; ring
  · refine ⟨false, fun d => ?_⟩
    simp only [Bool.false_eq_true, if_false, abs_of_nonneg (not_lt.mp h)]

private lemma exists_oct_norm (u1 u2 : ℝ) :
    ∃ (σ : Oct) (ux uy : ℝ), 0 ≤ uy ∧ uy ≤ ux ∧ ux + uy = |u1| + |u2| ∧
      ∀ dx dy : ℤ, u1 * (dx : ℝ) + u2 * (dy : ℝ) =
        ux * (octX σ dx dy : ℝ) + uy * (octY σ dx dy : ℝ) := by
  obtain ⟨sx, hsx⟩ := exists_sign_bool u1
  obtain ⟨sy, hsy⟩ := exists_sign_bool u2
  by_cases hsw : |u1| < |u2|
  · refine ⟨(sx, sy, true), |u2|, |u1|, abs_nonneg _, hsw.le, add_comm _ _, ?_⟩
    intro dx dy; rw [hsx dx, hsy dy]; simp only [octX, octY, if_true]; ring
  · refine ⟨(sx, sy, false), |u1|, |u2|, abs_nonneg _, not_lt.mp hsw, rfl, ?_⟩
    intro dx dy; rw [hsx dx, hsy dy]; simp only [octX, octY, Bool.false_eq_true, if_false]

/-! ## Section 4: Stage-1 lone-empress potential prior to king rendezvous -/

private noncomputable def s1Pot (lx ly : ℝ) (ex ey : ℤ) : ℝ :=
  if ly ≤ 1 then
    if ex = -1 ∧ ey = -3 then ly else 0
  else if ex = -1 ∧ ey = -3 then lx - ly
  else if xXMv0 ex ey (-1) (-3) then max 0 (lx - ly - 1)
  else 0

private lemma s1Pot_bounds {lx ly : ℝ} (h0 : 0 ≤ ly) (hle : ly ≤ lx) (hsum : lx + ly ≤ 18 / 5)
    (ex ey : ℤ) : 0 ≤ s1Pot lx ly ex ey ∧ s1Pot lx ly ex ey ≤ 2 := by
  unfold s1Pot; split_ifs
  · exact ⟨h0, by linarith⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  · exact ⟨by norm_num, by norm_num⟩

private lemma s1Pot_ne13 {lx ly : ℝ} {fx fy : ℤ} (hne : ¬ (fx = -1 ∧ fy = -3)) :
    (ly ≤ 1 → s1Pot lx ly fx fy = 0) ∧
      (1 < ly → s1Pot lx ly fx fy ≤ max 0 (lx - ly - 1)) := by
  constructor
  · intro h; unfold s1Pot; rw [if_pos h, if_neg hne]
  · intro h; unfold s1Pot; rw [if_neg (not_le.mpr h), if_neg hne]
    by_cases hm : xXMv0 fx fy (-1) (-3)
    · rw [if_pos hm]
    · rw [if_neg hm]; exact le_max_left _ _

private lemma s1_zero_reply {lx ly : ℝ} (h0 : 0 ≤ ly) (hle : ly ≤ lx) (hsum : lx + ly ≤ 18 / 5)
    {nex ney : ℤ} (hfar : 2 ≤ nex.natAbs ∨ 2 ≤ ney.natAbs)
    (h13 : ¬ (nex = -1 ∧ ney = -3)) (h14 : ¬ (nex = -1 ∧ ney = -4)) :
    ∃ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) ∧ dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧
      ¬ xXMv0 (nex - dx) (ney - dy) 0 0 ∧
      lx * (dx : ℝ) + ly * (dy : ℝ) + s1Pot lx ly (nex - dx) (ney - dy) ≤ 0 := by
  have hly_bd : ∀ fx fy : ℤ, ¬ (fx = -1 ∧ fy = -3) → s1Pot lx ly fx fy ≤ ly := by
    intro fx fy hne
    by_cases h1 : ly ≤ 1
    · rw [(s1Pot_ne13 hne).1 h1]; exact h0
    · refine le_trans ((s1Pot_ne13 hne).2 (not_le.mp h1)) ?_
      exact max_le h0 (by linarith)
  by_cases hmm : ¬ xXMv0 (nex + 1) (ney + 1) 0 0
  · refine ⟨-1, -1, by omega, by omega, by omega,
      by simpa only [sub_neg_eq_add] using hmm, ?_⟩
    simp only [sub_neg_eq_add, Int.cast_neg, Int.cast_one]
    by_cases h24 : nex + 1 = -1 ∧ ney + 1 = -3
    · unfold s1Pot; split_ifs <;> first | omega | linarith
    · have := hly_bd (nex + 1) (ney + 1) h24; linarith
  · have hmmc : xXMv0 (nex + 1) (ney + 1) 0 0 := not_not.mp hmm
    by_cases hnx : nex = -1
    · refine ⟨0, -1, by omega, by omega, by omega,
        by dsimp only [xXMv0]; omega, ?_⟩
      have := hly_bd (nex - 0) (ney - -1) (by omega)
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]; linarith
    · by_cases h31 : nex = -3 ∧ ney = -1
      · refine ⟨-1, 1, by omega, by omega, by omega,
          by dsimp only [xXMv0]; omega, ?_⟩
        have hzero : s1Pot lx ly (nex - -1) (ney - 1) = 0 := by
          rcases h31 with ⟨rfl, rfl⟩
          have hnm : ¬ xXMv0 (-3 - -1) (-1 - 1) (-1) (-3) := by dsimp only [xXMv0]; omega
          unfold s1Pot; split_ifs <;> first | rfl | omega
        rw [hzero]; simp only [Int.cast_neg, Int.cast_one]; linarith
      · by_cases hny : ney = -1
        · refine ⟨-1, 0, by omega, by omega, by omega,
            by dsimp only [xXMv0]; omega, ?_⟩
          have := hly_bd (nex - -1) (ney - 0) (by omega)
          simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]; linarith
        · by_cases hsp : (nex = -3 ∧ ney = 0) ∨ (nex = -2 ∧ ney = -3)
          · refine ⟨0, -1, by omega, by omega, by omega,
              by dsimp only [xXMv0]; omega, ?_⟩
            have := hly_bd (nex - 0) (ney - -1) (by omega)
            simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]; linarith
          · refine ⟨-1, 0, by omega, by omega, by omega,
              by dsimp only [xXMv0] at hmmc ⊢; omega, ?_⟩
            have := hly_bd (nex - -1) (ney - 0) (by dsimp only [xXMv0] at hmmc; omega)
            simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]; linarith

private lemma s1_wmove {lx ly : ℝ} (h0 : 0 ≤ ly) (hle : ly ≤ lx) (hsum : lx + ly ≤ 18 / 5)
    {ex ey : ℤ} (hfar : 2 ≤ ex.natAbs ∨ 2 ≤ ey.natAbs) :
    ∃ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) ∧ dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧
      ¬ xXMv0 (ex - dx) (ey - dy) 0 0 ∧
      lx * (dx : ℝ) + ly * (dy : ℝ) +
        s1Pot lx ly (ex - dx) (ey - dy) - s1Pot lx ly ex ey ≤ 0 := by
  by_cases h13 : ex = -1 ∧ ey = -3
  · rcases h13 with ⟨rfl, rfl⟩
    by_cases h1 : ly ≤ 1
    · refine ⟨0, 1, by omega, by omega, by omega, by dsimp only [xXMv0]; omega, ?_⟩
      have ha : s1Pot lx ly (-1 - 0) (-3 - 1) = 0 := by
        unfold s1Pot; rw [if_pos h1, if_neg (by omega)]
      have hb : s1Pot lx ly (-1) (-3) = ly := by
        unfold s1Pot; rw [if_pos h1, if_pos ⟨rfl, rfl⟩]
      rw [ha, hb]; simp only [Int.cast_zero, Int.cast_one]; linarith
    · refine ⟨1, -1, by omega, by omega, by omega, by dsimp only [xXMv0]; omega, ?_⟩
      have hnm : ¬ xXMv0 (-1 - 1) (-3 - -1) (-1) (-3) := by dsimp only [xXMv0]; omega
      have ha : s1Pot lx ly (-1 - 1) (-3 - -1) = 0 := by
        unfold s1Pot; rw [if_neg h1, if_neg (by omega), if_neg hnm]
      have hb : s1Pot lx ly (-1) (-3) = lx - ly := by
        unfold s1Pot; rw [if_neg h1, if_pos ⟨rfl, rfl⟩]
      rw [ha, hb]; simp only [Int.cast_one, Int.cast_neg]; linarith
  · by_cases h14 : ex = -1 ∧ ey = -4
    · rcases h14 with ⟨rfl, rfl⟩
      refine ⟨0, -1, by omega, by omega, by omega, by dsimp only [xXMv0]; omega, ?_⟩
      have hm14 : xXMv0 (-1) (-4) (-1) (-3) := Or.inl rfl
      have hsub : (-1 : ℤ) - 0 = -1 ∧ (-4 : ℤ) - -1 = -3 := by omega
      rw [hsub.1, hsub.2]
      by_cases h1 : ly ≤ 1
      · have ha : s1Pot lx ly (-1) (-3) = ly := by
          unfold s1Pot; rw [if_pos h1, if_pos ⟨rfl, rfl⟩]
        have hb : s1Pot lx ly (-1) (-4) = 0 := by
          unfold s1Pot; rw [if_pos h1, if_neg (by omega)]
        rw [ha, hb]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]; linarith
      · have ha : s1Pot lx ly (-1) (-3) = lx - ly := by
          unfold s1Pot; rw [if_neg h1, if_pos ⟨rfl, rfl⟩]
        have hb : lx - ly - 1 ≤ s1Pot lx ly (-1) (-4) := by
          unfold s1Pot; rw [if_neg h1, if_neg (by omega), if_pos hm14]; exact le_max_right _ _
        rw [ha]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]; linarith
    · obtain ⟨dx, dy, hd0, hdx, hdy, hnc, hval⟩ := s1_zero_reply h0 hle hsum hfar h13 h14
      have hge := (s1Pot_bounds h0 hle hsum ex ey).1
      exact ⟨dx, dy, hd0, hdx, hdy, hnc, by linarith⟩

private lemma s1_emove {lx ly : ℝ} (h0 : 0 ≤ ly) (hle : ly ≤ lx) (hsum : lx + ly ≤ 18 / 5)
    {ex ey nex ney : ℤ} (hmv : xXMv0 ex ey nex ney) (hfar : 2 ≤ nex.natAbs ∨ 2 ≤ ney.natAbs) :
    ∃ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) ∧ dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧
      ¬ xXMv0 (nex - dx) (ney - dy) 0 0 ∧
      lx * (dx : ℝ) + ly * (dy : ℝ) +
        s1Pot lx ly (nex - dx) (ney - dy) - s1Pot lx ly ex ey ≤ 1 := by
  have hge := (s1Pot_bounds h0 hle hsum ex ey).1
  by_cases h13 : nex = -1 ∧ ney = -3
  · rcases h13 with ⟨rfl, rfl⟩
    by_cases h1 : ly ≤ 1
    · refine ⟨0, 1, by omega, by omega, by omega, by dsimp only [xXMv0]; omega, ?_⟩
      have hz : s1Pot lx ly (-1 - 0) (-3 - 1) = 0 := by
        unfold s1Pot; rw [if_pos h1]; split_ifs <;> first | rfl | omega
      rw [hz]; simp only [Int.cast_zero, Int.cast_one]; linarith
    · refine ⟨1, -1, by omega, by omega, by omega, by dsimp only [xXMv0]; omega, ?_⟩
      have hz : s1Pot lx ly (-1 - 1) (-3 - -1) = 0 := by
        have hnm : ¬ xXMv0 (-1 - 1) (-3 - -1) (-1) (-3) := by dsimp only [xXMv0]; omega
        unfold s1Pot; rw [if_neg h1, if_neg (by omega), if_neg hnm]
      have hsrc : lx - ly - 1 ≤ s1Pot lx ly ex ey := by
        unfold s1Pot; rw [if_neg h1]
        by_cases he13 : ex = -1 ∧ ey = -3
        · rw [if_pos he13]; linarith
        · rw [if_neg he13, if_pos hmv]; exact le_max_right _ _
      rw [hz]; simp only [Int.cast_one, Int.cast_neg]; linarith
  · by_cases h14 : nex = -1 ∧ ney = -4
    · rcases h14 with ⟨rfl, rfl⟩
      refine ⟨0, -1, by omega, by omega, by omega, by dsimp only [xXMv0]; omega, ?_⟩
      have hsub : (-1 : ℤ) - 0 = -1 ∧ (-4 : ℤ) - -1 = -3 := by omega
      rw [hsub.1, hsub.2]
      by_cases h1 : ly ≤ 1
      · have hv : s1Pot lx ly (-1) (-3) = ly := by unfold s1Pot; simp [h1]
        rw [hv]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]; linarith
      · have hv : s1Pot lx ly (-1) (-3) = lx - ly := by unfold s1Pot; simp [h1]
        rw [hv]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]; linarith
    · obtain ⟨dx, dy, hd0, hdx, hdy, hnc, hval⟩ := s1_zero_reply h0 hle hsum hfar h13 h14
      exact ⟨dx, dy, hd0, hdx, hdy, hnc, by linarith⟩

private def s1Active (n : ℕ) (p : Position n) : Prop :=
  (4 ≤ ((p.whiteKing.1 : ℤ) - p.blackKing.1).natAbs ∨
    4 ≤ ((p.whiteKing.2 : ℤ) - p.blackKing.2).natAbs) ∧
    ((p.blackKing.1 : ℤ) - (n / 2 : ℕ)).natAbs + 2 ≤ n / 2 ∧
      ((p.blackKing.2 : ℤ) - (n / 2 : ℕ)).natAbs + 2 ≤ n / 2

private lemma abs_sub_le_of_natAbs {a b k : ℕ} (h : ((a : ℤ) - (b : ℤ)).natAbs ≤ k) :
    |(a : ℝ) - (b : ℝ)| ≤ (k : ℝ) := by
  rw [abs_le]; constructor
  · exact_mod_cast (show -(k : ℤ) ≤ (a : ℤ) - (b : ℤ) by omega)
  · exact_mod_cast (show (a : ℤ) - (b : ℤ) ≤ (k : ℤ) by omega)

private lemma le_abs_sub_of_not_inside {a c : ℕ} (h : ¬ (((a : ℤ) - (c : ℤ)).natAbs + 2 ≤ c)) :
    (c : ℝ) - 1 ≤ |(a : ℝ) - (c : ℝ)| := by
  rcases (show (c : ℤ) - 1 ≤ (a : ℤ) - (c : ℤ) ∨ (a : ℤ) - (c : ℤ) ≤ -((c : ℤ) - 1) by omega)
    with h1 | h1
  · exact le_trans (by exact_mod_cast h1) (le_abs_self _)
  · refine le_trans ?_ (neg_le_abs _)
    have h2 : (c : ℤ) - 1 ≤ (c : ℤ) - (a : ℤ) := by omega
    have h3 : (c : ℝ) - 1 ≤ (c : ℝ) - (a : ℝ) := by exact_mod_cast h2
    linarith

private lemma interior_of_center_rad {n : ℕ} (p : Position n)
    (hr : ((p.blackKing.1 : ℤ) - (n / 2 : ℕ)).natAbs + 2 ≤ n / 2 ∧
      ((p.blackKing.2 : ℤ) - (n / 2 : ℕ)).natAbs + 2 ≤ n / 2) :
    1 ≤ (p.blackKing.1 : ℤ) ∧ (p.blackKing.1 : ℤ) + 2 ≤ n ∧
      1 ≤ (p.blackKing.2 : ℤ) ∧ (p.blackKing.2 : ℤ) + 2 ≤ n := by
  omega

private lemma s1_one_step {n : ℕ} {u1 u2 : ℝ} {σ : Oct} {lx ly : ℝ}
    (h0 : 0 ≤ ly) (hle : ly ≤ lx) (hsum : lx + ly ≤ 18 / 5)
    (hdot : ∀ dx dy : ℤ, (18 / 5 : ℝ) * (u1 * (dx : ℝ) + u2 * (dy : ℝ)) =
      lx * (octX σ dx dy : ℝ) + ly * (octY σ dx dy : ℝ))
    {m0 : ℕ} {p : Position n} {e : Square n}
    (he : p.empress = some e) (hact : s1Active n p)
    (hwin : whiteMatesWithin (m0 + 1) p) :
    ∃ (dw de : ℕ) (r : Position n) (er : Square n),
      dw + de = 1 ∧ r.legal ∧ r.empress = some er ∧ ¬ r.blackInCheck ∧
      whiteMatesWithin m0 r ∧
      ((r.whiteKing.1 : ℤ) - p.whiteKing.1).natAbs ≤ dw ∧
      ((r.whiteKing.2 : ℤ) - p.whiteKing.2).natAbs ≤ dw ∧
      ((r.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ 1 ∧
      ((r.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ 1 ∧
      (18 / 5 : ℝ) * (u1 * ((r.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ) +
        u2 * ((r.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ)) +
        s1Pot lx ly (octX σ ((er.1 : ℤ) - r.blackKing.1) ((er.2 : ℤ) - r.blackKing.2))
          (octY σ ((er.1 : ℤ) - r.blackKing.1) ((er.2 : ℤ) - r.blackKing.2)) -
        s1Pot lx ly (octX σ ((e.1 : ℤ) - p.blackKing.1) ((e.2 : ℤ) - p.blackKing.2))
          (octY σ ((e.1 : ℤ) - p.blackKing.1) ((e.2 : ℤ) - p.blackKing.2)) ≤ (de : ℝ) := by
  obtain ⟨q, hwm, hpost⟩ := hwin
  obtain ⟨hql, hqbk, hchoice⟩ := hwm
  have hint := interior_of_center_rad p hact.2
  have hqncm : ¬ checkmate q := by
    apply not_checkmate_interior hql <;> rw [hqbk] <;> omega
  have hall : ∀ r, blackMove q r → whiteMatesWithin m0 r :=
    (hpost.resolve_left hqncm).2
  let bx : ℤ := (p.blackKing.1 : ℕ)
  let b : ℤ := (p.blackKing.2 : ℕ)
  set ex0 : ℤ := octX σ ((e.1 : ℤ) - bx) ((e.2 : ℤ) - b)
  set ey0 : ℤ := octY σ ((e.1 : ℤ) - bx) ((e.2 : ℤ) - b)
  have hwstep_q : ((q.whiteKing.1 : ℤ) - p.whiteKing.1).natAbs ≤ 1 ∧
      ((q.whiteKing.2 : ℤ) - p.whiteKing.2).natAbs ≤ 1 := by
    rcases hchoice with ⟨hks, _⟩ | ⟨hw, _⟩
    · rw [kingStep_int] at hks; omega
    · rw [hw]; simp
  have hqsep_all : ∀ tx ty : ℤ, (tx - bx).natAbs ≤ 1 → (ty - b).natAbs ≤ 1 →
      2 ≤ ((q.whiteKing.1 : ℤ) - tx).natAbs ∨ 2 ≤ ((q.whiteKing.2 : ℤ) - ty).natAbs := by
    intro tx ty h1 h2; have := hact.1; omega
  have hnot_adj : ∀ eq : Square n, q.empress = some eq →
      2 ≤ ((eq.1 : ℤ) - bx).natAbs ∨ 2 ≤ ((eq.2 : ℤ) - b).natAbs := by
    intro eq heq
    by_contra hcl
    have heb : (eq.1 : ℤ) ≠ bx ∨ (eq.2 : ℤ) ≠ b := by
      have := (hql.2.2 eq heq).2; rw [hqbk, ne_eq, sq_eq_iff] at this; omega
    have hbm : blackMove q ⟨q.whiteKing, eq, none⟩ := by
      refine mk_blackMove_cap heq ?_ (hqsep_all eq.1 eq.2 (by omega) (by omega))
      rw [hqbk, kingStep_int]; omega
    exact not_whiteMatesWithin_none rfl (hall _ hbm)
  have hz0 : octX σ 0 0 = 0 ∧ octY σ 0 0 = 0 := by
    rcases σ with ⟨a, b1, c⟩; cases a <;> cases b1 <;> cases c <;> simp [octX, octY]
  have hstep1 : ∃ (dw de : ℕ) (r : Position n) (er : Square n),
      dw + de = 1 ∧ r.legal ∧ r.empress = some er ∧ ¬ r.blackInCheck ∧
      whiteMatesWithin m0 r ∧
      ((r.whiteKing.1 : ℤ) - p.whiteKing.1).natAbs ≤ dw ∧
      ((r.whiteKing.2 : ℤ) - p.whiteKing.2).natAbs ≤ dw ∧
      ((r.blackKing.1 : ℤ) - bx).natAbs ≤ 1 ∧ ((r.blackKing.2 : ℤ) - b).natAbs ≤ 1 ∧
      (18 / 5 : ℝ) * (u1 * ((r.blackKing.1 : ℤ) - bx : ℝ) +
        u2 * ((r.blackKing.2 : ℤ) - b : ℝ)) +
        s1Pot lx ly (octX σ ((er.1 : ℤ) - r.blackKing.1) ((er.2 : ℤ) - r.blackKing.2))
          (octY σ ((er.1 : ℤ) - r.blackKing.1) ((er.2 : ℤ) - r.blackKing.2)) -
        s1Pot lx ly ex0 ey0 ≤ (de : ℝ) := by
    rcases hchoice with ⟨_, hqe⟩ | ⟨hqw, e2, eq, hpe, hqe, hes⟩
    · rw [he] at hqe
      have hfar : 2 ≤ ex0.natAbs ∨ 2 ≤ ey0.natAbs := (oct_sep σ _ _).mpr (hnot_adj e hqe)
      obtain ⟨dx1, dy1, hd0, hdx1, hdy1, hnc1, hval⟩ := s1_wmove h0 hle hsum hfar
      set dx := unOctX σ dx1 dy1
      set dy := unOctY σ dx1 dy1
      have hdd := unOct_dir σ ⟨hd0, hdx1, hdy1⟩
      have huv := oct_unOct σ dx1 dy1
      have hx0 : 0 ≤ bx + dx ∧ bx + dx < n := by omega
      have hy0 : 0 ≤ b + dy ∧ b + dy < n := by omega
      set nb := mkSq (bx + dx) (b + dy) hx0 hy0
      have hf := mkSq_fst (bx + dx) (b + dy) hx0 hy0
      have hs := mkSq_snd (bx + dx) (b + dy) hx0 hy0
      have hsub : octX σ ((e.1 : ℤ) - nb.1) ((e.2 : ℤ) - nb.2) = ex0 - dx1 ∧
          octY σ ((e.1 : ℤ) - nb.1) ((e.2 : ℤ) - nb.2) = ey0 - dy1 := by
        have he1 : (e.1 : ℤ) - nb.1 = ((e.1 : ℤ) - bx) - dx := by rw [hf]; ring
        have he2 : (e.2 : ℤ) - nb.2 = ((e.2 : ℤ) - b) - dy := by rw [hs]; ring
        rw [he1, he2]
        have hsb := oct_sub σ ((e.1 : ℤ) - bx) ((e.2 : ℤ) - b) dx dy
        exact ⟨by rw [hsb.1, huv.1], by rw [hsb.2, huv.2]⟩
      have hnc0 : ¬ xXMv0 e.1 e.2 nb.1 nb.2 := by
        intro hm
        have hm1 : xXMv0 ((e.1 : ℤ) - nb.1) ((e.2 : ℤ) - nb.2) 0 0 := by
          dsimp only [xXMv0] at hm ⊢; omega
        have hm2 := (oct_xmv0 σ ((e.1 : ℤ) - nb.1) ((e.2 : ℤ) - nb.2) 0 0).mpr hm1
        rw [hsub.1, hsub.2, hz0.1, hz0.2] at hm2; exact hnc1 hm2
      have hbm : blackMove q ⟨q.whiteKing, nb, some e⟩ := by
        refine mk_blackMove_noncap hql hqe ?_
          (hqsep_all nb.1 nb.2 (by rw [hf]; omega) (by rw [hs]; omega)) hnc0
        rw [hqbk, kingStep_int, hf, hs]; omega
      refine ⟨1, 0, ⟨q.whiteKing, nb, some e⟩, e, rfl, hbm.1, rfl, hbm.2.2.2.2,
        hall _ hbm, by simpa using hwstep_q.1, by simpa using hwstep_q.2,
        by rw [hf]; omega, by rw [hs]; omega, ?_⟩
      have hd1 : ((nb.1 : ℤ) - bx : ℝ) = (dx : ℝ) := by rw [hf]; push_cast; ring
      have hd2 : ((nb.2 : ℤ) - b : ℝ) = (dy : ℝ) := by rw [hs]; push_cast; ring
      rw [hd1, hd2, hdot dx dy, huv.1, huv.2, hsub.1, hsub.2, Nat.cast_zero]
      exact hval
    · rw [he] at hpe; cases hpe
      set nex0 : ℤ := octX σ ((eq.1 : ℤ) - bx) ((eq.2 : ℤ) - b)
      set ney0 : ℤ := octY σ ((eq.1 : ℤ) - bx) ((eq.2 : ℤ) - b)
      have hfar : 2 ≤ nex0.natAbs ∨ 2 ≤ ney0.natAbs := (oct_sep σ _ _).mpr (hnot_adj eq hqe)
      have hmv0 : xXMv0 ex0 ey0 nex0 ney0 := by
        apply (oct_xmv0 σ _ _ _ _).mpr
        have := empressStep_imp_xXMv0 hes
        dsimp only [xXMv0] at this ⊢; omega
      obtain ⟨dx1, dy1, hd0, hdx1, hdy1, hnc1, hval⟩ := s1_emove h0 hle hsum hmv0 hfar
      set dx := unOctX σ dx1 dy1
      set dy := unOctY σ dx1 dy1
      have hdd := unOct_dir σ ⟨hd0, hdx1, hdy1⟩
      have huv := oct_unOct σ dx1 dy1
      have hx0 : 0 ≤ bx + dx ∧ bx + dx < n := by omega
      have hy0 : 0 ≤ b + dy ∧ b + dy < n := by omega
      set nb := mkSq (bx + dx) (b + dy) hx0 hy0
      have hf := mkSq_fst (bx + dx) (b + dy) hx0 hy0
      have hs := mkSq_snd (bx + dx) (b + dy) hx0 hy0
      have hsub : octX σ ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) = nex0 - dx1 ∧
          octY σ ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) = ney0 - dy1 := by
        have he1 : (eq.1 : ℤ) - nb.1 = ((eq.1 : ℤ) - bx) - dx := by rw [hf]; ring
        have he2 : (eq.2 : ℤ) - nb.2 = ((eq.2 : ℤ) - b) - dy := by rw [hs]; ring
        rw [he1, he2]
        have hsb := oct_sub σ ((eq.1 : ℤ) - bx) ((eq.2 : ℤ) - b) dx dy
        exact ⟨by rw [hsb.1, huv.1], by rw [hsb.2, huv.2]⟩
      have hnc0 : ¬ xXMv0 eq.1 eq.2 nb.1 nb.2 := by
        intro hm
        have hm1 : xXMv0 ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) 0 0 := by
          dsimp only [xXMv0] at hm ⊢; omega
        have hm2 := (oct_xmv0 σ ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) 0 0).mpr hm1
        rw [hsub.1, hsub.2, hz0.1, hz0.2] at hm2; exact hnc1 hm2
      have hbm : blackMove q ⟨q.whiteKing, nb, some eq⟩ := by
        refine mk_blackMove_noncap hql hqe ?_
          (hqsep_all nb.1 nb.2 (by rw [hf]; omega) (by rw [hs]; omega)) hnc0
        rw [hqbk, kingStep_int, hf, hs]; omega
      refine ⟨0, 1, ⟨q.whiteKing, nb, some eq⟩, eq, rfl, hbm.1, rfl, hbm.2.2.2.2,
        hall _ hbm, by simp [hqw], by simp [hqw],
        by rw [hf]; omega, by rw [hs]; omega, ?_⟩
      have hd1 : ((nb.1 : ℤ) - bx : ℝ) = (dx : ℝ) := by rw [hf]; push_cast; ring
      have hd2 : ((nb.2 : ℤ) - b : ℝ) = (dy : ℝ) := by rw [hs]; push_cast; ring
      rw [hd1, hd2, hdot dx dy, huv.1, huv.2, hsub.1, hsub.2, Nat.cast_one]
      exact hval
  exact hstep1

private lemma natAbs_sub_add_le {a b c : ℤ} {k1 k2 : ℕ}
    (h1 : (a - b).natAbs ≤ k1) (h2 : (b - c).natAbs ≤ k2) : (a - c).natAbs ≤ k1 + k2 := by
  omega

private lemma s1_block_aux {n : ℕ} {u1 u2 : ℝ} {σ : Oct} {lx ly : ℝ}
    (h0 : 0 ≤ ly) (hle : ly ≤ lx) (hsum : lx + ly ≤ 18 / 5)
    (hdot : ∀ dx dy : ℤ, (18 / 5 : ℝ) * (u1 * (dx : ℝ) + u2 * (dy : ℝ)) =
      lx * (octX σ dx dy : ℝ) + ly * (octY σ dx dy : ℝ)) :
    ∀ (rem m : ℕ) (p : Position n) (e : Square n),
      p.legal → p.empress = some e → ¬ p.blackInCheck → whiteMatesWithin m p →
      ∃ (kw ke : ℕ) (p1 : Position n) (e1 : Square n),
        kw + ke ≤ rem ∧ kw + ke ≤ m ∧
        p1.legal ∧ p1.empress = some e1 ∧ ¬ p1.blackInCheck ∧
        whiteMatesWithin (m - (kw + ke)) p1 ∧
        ((p1.whiteKing.1 : ℤ) - p.whiteKing.1).natAbs ≤ kw ∧
        ((p1.whiteKing.2 : ℤ) - p.whiteKing.2).natAbs ≤ kw ∧
        ((p1.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ kw + ke ∧
        ((p1.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ kw + ke ∧
        (18 / 5 : ℝ) * (u1 * ((p1.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ) +
          u2 * ((p1.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ)) +
          s1Pot lx ly (octX σ ((e1.1 : ℤ) - p1.blackKing.1) ((e1.2 : ℤ) - p1.blackKing.2))
            (octY σ ((e1.1 : ℤ) - p1.blackKing.1) ((e1.2 : ℤ) - p1.blackKing.2)) -
          s1Pot lx ly (octX σ ((e.1 : ℤ) - p.blackKing.1) ((e.2 : ℤ) - p.blackKing.2))
            (octY σ ((e.1 : ℤ) - p.blackKing.1) ((e.2 : ℤ) - p.blackKing.2)) ≤ (ke : ℝ) ∧
        (kw + ke = rem ∨ ¬ s1Active n p1)
  | 0, m, p, e, hleg, he, hnc, hwin =>
    ⟨0, 0, p, e, le_rfl, Nat.zero_le _, hleg, he, hnc, hwin,
      by simp, by simp, by simp, by simp, by simp, Or.inl rfl⟩
  | rem + 1, m, p, e, hleg, he, hnc, hwin => by
    by_cases hact : s1Active n p
    · rcases m with _ | m0
      · exact False.elim hwin
      have hstep1 := s1_one_step h0 hle hsum hdot he hact hwin
      obtain ⟨dw, de, r, er, hdwe, hrl, hre, hrnc, hrwin, hrwx, hrwy, hrbx, hrby, hrpot⟩ := hstep1
      obtain ⟨kw, ke, p1, e1, hrem, hm1, hp1l, hp1e, hp1nc, hp1w, hwx1, hwy1, hbx1, hby1,
        hpot1, hend⟩ := s1_block_aux h0 hle hsum hdot rem m0 r er hrl hre hrnc hrwin
      have htot : dw + kw + (de + ke) = kw + ke + 1 := by
        calc dw + kw + (de + ke) = kw + ke + (dw + de) := by ring
          _ = kw + ke + 1 := by rw [hdwe]
      have hsubm : m0 + 1 - (dw + kw + (de + ke)) = m0 - (kw + ke) := by
        rw [htot, Nat.succ_sub_succ_eq_sub]
      have hdb : ((r.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ dw + de ∧
          ((r.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ dw + de := by
        rw [hdwe]; exact ⟨hrbx, hrby⟩
      have hadd4 : dw + de + (kw + ke) = dw + kw + (de + ke) := by ring
      refine ⟨dw + kw, de + ke, p1, e1,
        by rw [htot]; exact Nat.succ_le_succ hrem,
        by rw [htot]; exact Nat.succ_le_succ hm1, hp1l, hp1e, hp1nc,
        by rwa [hsubm],
        by simpa only [Nat.add_comm kw dw] using natAbs_sub_add_le hwx1 hrwx,
        by simpa only [Nat.add_comm kw dw] using natAbs_sub_add_le hwy1 hrwy,
        by simpa only [hadd4, Nat.add_comm (kw + ke) (dw + de)] using
          natAbs_sub_add_le hbx1 hdb.1,
        by simpa only [hadd4, Nat.add_comm (kw + ke) (dw + de)] using
          natAbs_sub_add_le hby1 hdb.2, ?_, ?_⟩
      · push_cast at hrpot hpot1 ⊢; linarith
      · rcases hend with heq | hna
        · exact Or.inl (by rw [htot, heq])
        · exact Or.inr hna
    · exact ⟨0, 0, p, e, Nat.zero_le _, Nat.zero_le _, hleg, he, hnc, hwin,
        by simp, by simp, by simp, by simp, by simp, Or.inr hact⟩

private lemma s1_block {n : ℕ} (L : ℕ) (hL : 1 ≤ L) {m : ℕ} {p : Position n} {e : Square n}
    (hleg : p.legal) (he : p.empress = some e) (hnc : ¬ p.blackInCheck)
    (hwin : whiteMatesWithin m p) :
    let β : ℝ := ((L : ℝ) ^ 2)⁻¹
    let cx : ℝ := ((n / 2 : ℕ) : ℝ)
    ∃ (kw ke : ℕ) (p1 : Position n) (e1 : Square n),
      kw + ke ≤ L ∧ kw + ke ≤ m ∧
      p1.legal ∧ p1.empress = some e1 ∧ ¬ p1.blackInCheck ∧
      whiteMatesWithin (m - (kw + ke)) p1 ∧
      ((p1.whiteKing.1 : ℤ) - p.whiteKing.1).natAbs ≤ kw ∧
      ((p1.whiteKing.2 : ℤ) - p.whiteKing.2).natAbs ≤ kw ∧
      mgf β ((p1.blackKing.1 : ℝ) - cx) ((p1.blackKing.2 : ℝ) - cx) ≤
        mgf β ((p.blackKing.1 : ℝ) - cx) ((p.blackKing.2 : ℝ) - cx) *
          Real.exp (β * ((5 / 18 : ℝ) * (ke : ℝ) + 2)) ∧
      (kw + ke = L ∨ ¬ s1Active n p1) := by
  set β : ℝ := ((L : ℝ) ^ 2)⁻¹
  set cx : ℝ := ((n / 2 : ℕ) : ℝ)
  set x0 : ℝ := (p.blackKing.1 : ℝ) - cx
  set y0 : ℝ := (p.blackKing.2 : ℝ) - cx
  set u1 : ℝ := gradX β x0 y0
  set u2 : ℝ := gradY β x0 y0
  have hl1 : |u1| + |u2| ≤ 1 := grad_l1_le_one β x0 y0
  obtain ⟨σ, ux, uy, huy0, huyx, husum, hdot0⟩ := exists_oct_norm u1 u2
  obtain ⟨kw, ke, p1, e1, hrem, hm1, hp1l, hp1e, hp1nc, hp1w, hwx1, hwy1, hbx1, hby1,
    hpot, hend⟩ := s1_block_aux (n := n) (u1 := u1) (u2 := u2) (σ := σ)
    (lx := (18 / 5) * ux) (ly := (18 / 5) * uy)
    (by linarith) (by linarith) (by linarith)
    (fun dx dy => by rw [hdot0 dx dy]; ring) L m p e hleg he hnc hwin
  refine ⟨kw, ke, p1, e1, hrem, hm1, hp1l, hp1e, hp1nc, hp1w, hwx1, hwy1, ?_, hend⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hβpos : 0 < β := inv_pos.mpr (sq_pos_of_pos hLpos)
  have hβL2 : β * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hLpos))
  have hβL : β * (L : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : β * (L : ℝ) ≤ β * (L : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hβpos.le
    linarith
  set dx : ℝ := (p1.blackKing.1 : ℝ) - (p.blackKing.1 : ℝ)
  set dy : ℝ := (p1.blackKing.2 : ℝ) - (p.blackKing.2 : ℝ)
  have hdxL : |dx| ≤ (L : ℝ) := abs_sub_le_of_natAbs (by omega)
  have hdyL : |dy| ≤ (L : ℝ) := abs_sub_le_of_natAbs (by omega)
  have hshx : (p1.blackKing.1 : ℝ) - cx = x0 + dx := by dsimp only [x0, dx]; ring
  have hshy : (p1.blackKing.2 : ℝ) - cx = y0 + dy := by dsimp only [y0, dy]; ring
  rw [hshx, hshy]
  have hb0 := s1Pot_bounds (lx := (18 / 5) * ux) (ly := (18 / 5) * uy)
    (by linarith) (by linarith) (by linarith)
    (octX σ ((e.1 : ℤ) - p.blackKing.1) ((e.2 : ℤ) - p.blackKing.2))
    (octY σ ((e.1 : ℤ) - p.blackKing.1) ((e.2 : ℤ) - p.blackKing.2))
  have hb1 := s1Pot_bounds (lx := (18 / 5) * ux) (ly := (18 / 5) * uy)
    (by linarith) (by linarith) (by linarith)
    (octX σ ((e1.1 : ℤ) - p1.blackKing.1) ((e1.2 : ℤ) - p1.blackKing.2))
    (octY σ ((e1.1 : ℤ) - p1.blackKing.1) ((e1.2 : ℤ) - p1.blackKing.2))
  have hdot_le : u1 * dx + u2 * dy + β * (L : ℝ) ^ 2 ≤ (5 / 18 : ℝ) * (ke : ℝ) + 2 := by
    have hpot1 : (18 / 5 : ℝ) * (u1 * dx + u2 * dy) ≤ (ke : ℝ) + 2 := by
      push_cast at hpot; linarith [hb0.2, hb1.1]
    linarith
  refine le_trans (mgf_block_step hβpos hβL hdxL hdyL)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mgf_pos _ _ _).le)
  exact mul_le_mul_of_nonneg_left hdot_le hβpos.le

private lemma stage1_run {n : ℕ} (L : ℕ) (hL : 1 ≤ L) :
    ∀ (m : ℕ) (p : Position n) (e : Square n),
      p.legal → p.empress = some e → ¬ p.blackInCheck → whiteMatesWithin m p →
      let β : ℝ := ((L : ℝ) ^ 2)⁻¹
      let cx : ℝ := ((n / 2 : ℕ) : ℝ)
      ∃ (kw ke : ℕ) (p1 : Position n) (e1 : Square n),
        kw + ke ≤ m ∧ p1.legal ∧ p1.empress = some e1 ∧ ¬ p1.blackInCheck ∧
        whiteMatesWithin (m - (kw + ke)) p1 ∧
        ((p1.whiteKing.1 : ℤ) - p.whiteKing.1).natAbs ≤ kw ∧
        ((p1.whiteKing.2 : ℤ) - p.whiteKing.2).natAbs ≤ kw ∧
        ¬ s1Active n p1 ∧
        mgf β ((p1.blackKing.1 : ℝ) - cx) ((p1.blackKing.2 : ℝ) - cx) ≤
          mgf β ((p.blackKing.1 : ℝ) - cx) ((p.blackKing.2 : ℝ) - cx) *
            Real.exp (β * ((5 / 18 : ℝ) * (ke : ℝ) +
              (2 / (L : ℝ)) * ((kw + ke : ℕ) : ℝ) + 2)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p e hleg he hnc hwin
    set β : ℝ := ((L : ℝ) ^ 2)⁻¹
    set cx : ℝ := ((n / 2 : ℕ) : ℝ)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hβpos : 0 < β := inv_pos.mpr (sq_pos_of_pos hLpos)
    obtain ⟨kw, ke, p1, e1, _, hm1, hp1l, hp1e, hp1nc, hp1w, hwx1, hwy1, hmgf1, hend⟩ :=
      s1_block L hL hleg he hnc hwin
    by_cases hact1 : s1Active n p1
    · have hfull : kw + ke = L := hend.resolve_right (not_not.mpr hact1)
      have hlt : m - (kw + ke) < m := by omega
      obtain ⟨kw2, ke2, p2, e2, hm2, hp2l, hp2e, hp2nc, hp2w, hwx2, hwy2, hna2, hmgf2⟩ :=
        ih (m - (kw + ke)) hlt p1 e1 hp1l hp1e hp1nc hp1w
      have hsub : m - (kw + ke) - (kw2 + ke2) = m - (kw + kw2 + (ke + ke2)) := by omega
      refine ⟨kw + kw2, ke + ke2, p2, e2, by omega, hp2l, hp2e, hp2nc,
        by rwa [← hsub], by omega, by omega, hna2, ?_⟩
      have h2L : (2 : ℝ) = (2 / (L : ℝ)) * ((kw + ke : ℕ) : ℝ) := by
        rw [hfull]; field_simp
      have hcomb := le_trans hmgf2 (mul_le_mul_of_nonneg_right hmgf1 (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add] at hcomb
      refine le_trans hcomb (le_of_eq ?_)
      refine congrArg (mgf β ((p.blackKing.1 : ℝ) - cx) ((p.blackKing.2 : ℝ) - cx) * ·)
        (congrArg Real.exp ?_)
      rw [← mul_add]; apply congrArg (β * ·); push_cast at h2L ⊢; linarith
    · refine ⟨kw, ke, p1, e1, hm1, hp1l, hp1e, hp1nc, hp1w, hwx1, hwy1, hact1, ?_⟩
      have hnn : 0 ≤ (2 / (L : ℝ)) * ((kw + ke : ℕ) : ℝ) :=
        mul_nonneg (div_nonneg (by norm_num) hLpos.le) (Nat.cast_nonneg _)
      refine le_trans hmgf1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mgf_pos _ _ _).le)
      exact mul_le_mul_of_nonneg_left (by linarith) hβpos.le

/-! ## Section 5: Stage-2 five-interval X-ray afterstate certificates -/

private def xCl (R z : ℤ) : ℤ := if z ≤ -R then -R else if R ≤ z then R else z

private def xChk (ex ey dx dy : ℤ) : Prop :=
  ex = dx ∨ ey = dy ∨
  ((ex - dx).natAbs = 1 ∧ (ey - dy).natAbs = 2) ∨
  ((ex - dx).natAbs = 2 ∧ (ey - dy).natAbs = 1)

private def xBOk (wx wy ex ey dx dy : ℤ) : Prop :=
  ¬ (-1 ≤ dx - wx ∧ dx - wx ≤ 1 ∧ -1 ≤ dy - wy ∧ dy - wy ≤ 1) ∧ ¬ xChk ex ey dx dy

private def xSh (R c d n : ℤ) : Prop :=
  -R ≤ n ∧ n ≤ R ∧
  ((c = -R ∧ ((d = -1 ∧ n ≤ -R + 1) ∨ (d ≠ -1 ∧ n = -R))) ∨
   (c = R ∧ ((d = 1 ∧ R - 1 ≤ n) ∨ (d ≠ 1 ∧ n = R))) ∨
   (-R < c ∧ c < R ∧ ((c - d ≤ -R ∧ n = -R) ∨ (R ≤ c - d ∧ n = R) ∨
     (-R ≤ c - d ∧ c - d ≤ R ∧ n = c - d))))

private def xCanK (f k t : ℤ) : Prop :=
  (f = -5 ∧ ((0 ≤ k ∧ t ≤ -5 + k) ∨ (k < 0 ∧ t = -5))) ∨
  (f = 5 ∧ ((k ≤ 0 ∧ 5 + k ≤ t) ∨ (0 < k ∧ t = 5))) ∨
  (-4 ≤ f ∧ f ≤ 4 ∧ ((f + k ≤ -5 ∧ t = -5) ∨ (5 ≤ f + k ∧ t = 5) ∨
    (-5 ≤ f + k ∧ f + k ≤ 5 ∧ f + k = t)))

private def xXMv (fx fy tx ty : ℤ) : Prop :=
  fx = tx ∨ fy = ty ∨
  (xCanK fx (-2) tx ∧ (xCanK fy (-1) ty ∨ xCanK fy 1 ty)) ∨
  (xCanK fx (-1) tx ∧ (xCanK fy (-2) ty ∨ xCanK fy 2 ty)) ∨
  (xCanK fx 1 tx ∧ (xCanK fy (-2) ty ∨ xCanK fy 2 ty)) ∨
  (xCanK fx 2 tx ∧ (xCanK fy (-1) ty ∨ xCanK fy 1 ty))

private def xValid (wx wy ex ey : ℤ) : Prop :=
  -4 ≤ wx ∧ wx ≤ 4 ∧ -4 ≤ wy ∧ wy ≤ 4 ∧ -5 ≤ ex ∧ ex ≤ 5 ∧ -5 ≤ ey ∧ ey ≤ 5 ∧
  ¬ (-1 ≤ wx ∧ wx ≤ 1 ∧ -1 ≤ wy ∧ wy ≤ 1) ∧ ¬ (ex = 0 ∧ ey = 0) ∧
  ¬ (-3 ≤ wx ∧ wx ≤ 3 ∧ -3 ≤ wy ∧ wy ≤ 3 ∧ wx = ex ∧ wy = ey) ∧
  ¬ (-1 ≤ ex ∧ ex ≤ 1 ∧ -1 ≤ ey ∧ ey ≤ 1 ∧
    ¬ (-1 ≤ ex - wx ∧ ex - wx ≤ 1 ∧ -1 ≤ ey - wy ∧ ey - wy ≤ 1))

private def xCost (S P a1 a2 dx dy : ℤ) : ℤ :=
  if a1 * dx + (S - a1) * dy ≤ a2 * dx + (S - a2) * dy then
    a2 * dx + (S - a2) * dy - P else a1 * dx + (S - a1) * dy - P

private def xDir (dx dy : ℤ) : Prop :=
  (dx ≠ 0 ∨ dy ≠ 0) ∧ dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1

private def xStepOk (g eB : ℤ → ℤ → ℤ → ℤ → ℕ) (S P a1 a2 wx wy ex ey : ℤ) : Prop :=
  ∃ dx dy : ℤ, xDir dx dy ∧ xBOk wx wy ex ey dx dy ∧
    ∃ T : ℕ, xCost S P a1 a2 dx dy + (T : ℤ) ≤ (g wx wy ex ey : ℤ) ∧
      ∀ rx ry fx fy : ℤ, xSh 4 wx dx rx → xSh 4 wy dy ry →
        xSh 5 ex dx fx → xSh 5 ey dy fy →
        eB rx ry fx fy ≤ T ∧
        ∀ nx ny : ℤ, (nx - rx).natAbs ≤ 1 → (ny - ry).natAbs ≤ 1 → g nx ny fx fy ≤ T

private lemma xCl_xSh {R z d : ℤ} (hR : 1 ≤ R) (hd : d.natAbs ≤ 1) :
    xSh R (xCl R z) d (xCl R (z - d)) := by
  dsimp only [xSh, xCl]; split_ifs <;> omega

private lemma xCl_adj {R z s : ℤ} (hR : 0 ≤ R) (hs : s.natAbs ≤ 1) :
    (xCl R (z + s) - xCl R z).natAbs ≤ 1 := by
  dsimp only [xCl]; split_ifs <;> omega

private lemma xCl_canK (z k : ℤ) : xCanK (xCl 5 z) k (xCl 5 (z + k)) := by
  dsimp only [xCanK, xCl]; split_ifs <;> omega

private lemma xCl_xmv {fx fy tx ty : ℤ} (h : xXMv0 fx fy tx ty) :
    xXMv (xCl 5 fx) (xCl 5 fy) (xCl 5 tx) (xCl 5 ty) := by
  rcases h with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · have hkx : tx = fx - 1 ∨ tx = fx + 1 := by omega
    have hky : ty = fy - 2 ∨ ty = fy + 2 := by omega
    rcases hkx with rfl | rfl <;> rcases hky with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xCl_canK _ (-1), Or.inl (xCl_canK _ (-2))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xCl_canK _ (-1), Or.inr (xCl_canK _ 2)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xCl_canK _ 1, Or.inl (xCl_canK _ (-2))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xCl_canK _ 1, Or.inr (xCl_canK _ 2)⟩))))
  · have hkx : tx = fx - 2 ∨ tx = fx + 2 := by omega
    have hky : ty = fy - 1 ∨ ty = fy + 1 := by omega
    rcases hkx with rfl | rfl <;> rcases hky with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨xCl_canK _ (-2), Or.inl (xCl_canK _ (-1))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨xCl_canK _ (-2), Or.inr (xCl_canK _ 1)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨xCl_canK _ 2, Or.inl (xCl_canK _ (-1))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨xCl_canK _ 2, Or.inr (xCl_canK _ 1)⟩))))

private lemma xCl_valid {wx wy ex ey : ℤ} (hw : 2 ≤ wx.natAbs ∨ 2 ≤ wy.natAbs)
    (he0 : ex ≠ 0 ∨ ey ≠ 0) (hew : ex ≠ wx ∨ ey ≠ wy)
    (hcap : ¬ (ex.natAbs ≤ 1 ∧ ey.natAbs ≤ 1 ∧
      (2 ≤ (ex - wx).natAbs ∨ 2 ≤ (ey - wy).natAbs))) :
    xValid (xCl 4 wx) (xCl 4 wy) (xCl 5 ex) (xCl 5 ey) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [xCl]
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · rintro ⟨_, _, _, _⟩; split_ifs at * <;> omega
  · rintro ⟨_, _⟩; split_ifs at * <;> omega
  · rintro ⟨_, _, _, _, _, _⟩; split_ifs at * <;> omega
  · rintro ⟨_, _, _, _, _⟩; apply hcap; split_ifs at * <;> omega

private lemma xCl_bok {wx wy ex ey dx dy : ℤ} (hd : xDir dx dy)
    (hb : xBOk (xCl 4 wx) (xCl 4 wy) (xCl 5 ex) (xCl 5 ey) dx dy) :
    (2 ≤ (wx - dx).natAbs ∨ 2 ≤ (wy - dy).natAbs) ∧ ¬ xXMv0 (ex - dx) (ey - dy) 0 0 := by
  rcases hd with ⟨_, _, _⟩; rcases hb with ⟨hbw, hbe⟩
  constructor
  · dsimp only [xCl] at hbw; split_ifs at hbw <;> omega
  · dsimp only [xChk, xXMv0, xCl] at hbe ⊢; split_ifs at hbe <;> omega

/-! ### Generic pure-Boolean finite-grid verifier on `{0..8}^2 x {0..10}^2` -/

private def xAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && xAll f k

private lemma xAll_true {f : ℕ → Bool} :
    ∀ {n k : ℕ}, xAll f n = true → k < n → f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, k, h, hk => by
    rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact xAll_true h2 hlt
    · exact h1

private def xDist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

private def xAdj1 (a b : ℕ) : Bool := Nat.ble (xDist a b) 1

private lemma xBle_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra h1; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr (by omega)))

private lemma xBeq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  fun e => Bool.false_ne_true (h.symm.trans (Nat.beq_eq.mpr e))

private def xGet : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => xGet xs k

private def xGet2 : List (List ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: _, 0, j => xGet r j
  | _ :: rs, i + 1, j => xGet2 rs i j

private def xGetG1 : List (List (List ℕ)) → ℕ → List (List ℕ)
  | [], _ => []
  | rv :: _, 0 => rv
  | _ :: rvs, v + 1 => xGetG1 rvs v

private def xGetG : List (List (List (List ℕ))) → ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | ru :: _, 0, v => xGetG1 ru v
  | _ :: rus, u + 1, v => xGetG rus u v

private def xGetR1 : List (List (ℕ × ℕ × ℕ) × ℕ) → ℕ → List (ℕ × ℕ × ℕ) × ℕ
  | [], _ => ([], 0)
  | x :: _, 0 => x
  | _ :: xs, k + 1 => xGetR1 xs k

private def xGetR : List (List (List (ℕ × ℕ × ℕ) × ℕ)) → ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ
  | [], _, _ => ([], 0)
  | ru :: _, 0, v => xGetR1 ru v
  | _ :: rus, u + 1, v => xGetR rus u v

private def xMin (m x : ℕ) : ℕ :=
  match Nat.ble m x with
  | true => m
  | false => x

private lemma xMin_eq (m x : ℕ) : xMin m x = min m x := by
  unfold xMin
  cases h : Nat.ble m x
  · have := xBle_false h; dsimp only; omega
  · have := Nat.le_of_ble_eq_true h; dsimp only; omega

private def xK1 (f t : ℕ) : Bool :=
  match Nat.beq f 0 with
  | true => Nat.ble t 1
  | false =>
    match Nat.beq f 10 with
    | true => Nat.ble 9 t
    | false => Nat.beq (xDist f t) 1

private def xK2 (f t : ℕ) : Bool :=
  match Nat.ble f 1 with
  | true =>
    match Nat.beq f 0 with
    | true => Nat.ble t 2
    | false => Nat.beq t 0 || Nat.beq t 3
  | false =>
    match Nat.ble 9 f with
    | true =>
      match Nat.beq f 10 with
      | true => Nat.ble 8 t
      | false => Nat.beq t 7 || Nat.beq t 10
    | false => Nat.beq (xDist f t) 2

private def xMvB (fa fb ta tb : ℕ) : Bool :=
  Nat.beq fa ta || Nat.beq fb tb || (xK2 fa ta && xK1 fb tb) || (xK1 fa ta && xK2 fb tb)

private lemma xK1_of_xCanK {fx tx : ℤ} (hf : -5 ≤ fx ∧ fx ≤ 5) (ht : -5 ≤ tx ∧ tx ≤ 5)
    (h : xCanK fx (-1) tx ∨ xCanK fx 1 tx) :
    xK1 (fx + 5).toNat (tx + 5).toNat = true := by
  unfold xCanK at h; unfold xK1
  cases c0 : Nat.beq (fx + 5).toNat 0
  · have := xBeq_false c0
    cases c10 : Nat.beq (fx + 5).toNat 10
    · have := xBeq_false c10
      dsimp only; rw [Nat.beq_eq]; unfold xDist; simp only [Nat.add_eq, Nat.sub_eq]
      rcases h with h | h <;> omega
    · have := Nat.beq_eq.mp c10
      dsimp only; rw [Nat.ble_eq]; rcases h with h | h <;> omega
  · have := Nat.beq_eq.mp c0
    dsimp only; rw [Nat.ble_eq]; rcases h with h | h <;> omega

private lemma xK2_of_xCanK {fx tx : ℤ} (hf : -5 ≤ fx ∧ fx ≤ 5) (ht : -5 ≤ tx ∧ tx ≤ 5)
    (h : xCanK fx (-2) tx ∨ xCanK fx 2 tx) :
    xK2 (fx + 5).toNat (tx + 5).toNat = true := by
  unfold xCanK at h; unfold xK2
  cases c1 : Nat.ble (fx + 5).toNat 1
  · have := xBle_false c1
    cases c9 : Nat.ble 9 (fx + 5).toNat
    · have := xBle_false c9
      dsimp only; rw [Nat.beq_eq]; unfold xDist; simp only [Nat.add_eq, Nat.sub_eq]
      rcases h with h | h <;> omega
    · have := Nat.le_of_ble_eq_true c9
      cases c10 : Nat.beq (fx + 5).toNat 10
      · have := xBeq_false c10
        dsimp only; simp only [Bool.or_eq_true, Nat.beq_eq]; rcases h with h | h <;> omega
      · have := Nat.beq_eq.mp c10
        dsimp only; rw [Nat.ble_eq]; rcases h with h | h <;> omega
  · have := Nat.le_of_ble_eq_true c1
    cases c0 : Nat.beq (fx + 5).toNat 0
    · have := xBeq_false c0
      dsimp only; simp only [Bool.or_eq_true, Nat.beq_eq]; rcases h with h | h <;> omega
    · have := Nat.beq_eq.mp c0
      dsimp only; rw [Nat.ble_eq]; rcases h with h | h <;> omega

private lemma xMvB_of_xXMv {fx fy tx ty : ℤ}
    (hfx : -5 ≤ fx ∧ fx ≤ 5) (hfy : -5 ≤ fy ∧ fy ≤ 5)
    (htx : -5 ≤ tx ∧ tx ≤ 5) (hty : -5 ≤ ty ∧ ty ≤ 5)
    (hm : xXMv fx fy tx ty) :
    xMvB (fx + 5).toNat (fy + 5).toNat (tx + 5).toNat (ty + 5).toNat = true := by
  unfold xMvB
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  rcases hm with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr rfl))
  · exact Or.inl (Or.inr ⟨xK2_of_xCanK hfx htx (Or.inl h1), xK1_of_xCanK hfy hty h2⟩)
  · exact Or.inr ⟨xK1_of_xCanK hfx htx (Or.inl h1), xK2_of_xCanK hfy hty h2⟩
  · exact Or.inr ⟨xK1_of_xCanK hfx htx (Or.inr h1), xK2_of_xCanK hfy hty h2⟩
  · exact Or.inl (Or.inr ⟨xK2_of_xCanK hfx htx (Or.inr h1), xK1_of_xCanK hfy hty h2⟩)

private def xLift (t : ℕ → ℕ → ℕ → ℕ → ℕ) (wx wy ex ey : ℤ) : ℕ :=
  if -4 ≤ wx ∧ wx ≤ 4 ∧ -4 ≤ wy ∧ wy ≤ 4 ∧ -5 ≤ ex ∧ ex ≤ 5 ∧ -5 ≤ ey ∧ ey ≤ 5 then
    t (wx + 4).toNat (wy + 4).toNat (ex + 5).toNat (ey + 5).toNat
  else 0

private def xLiftE (e : ℕ → ℕ → ℕ → ℕ → ℕ) (mx : ℕ) (rx ry fx fy : ℤ) : ℕ :=
  if -4 ≤ rx ∧ rx ≤ 4 ∧ -4 ≤ ry ∧ ry ≤ 4 then
    if -5 ≤ fx ∧ fx ≤ 5 ∧ -5 ≤ fy ∧ fy ≤ 5 then
      e (rx + 4).toNat (ry + 4).toNat (fx + 5).toNat (fy + 5).toNat
    else mx
  else 0

private def xChkRow (B : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.ble x B && xChkRow B xs

private def xChkGrid2 (B : ℕ) : List (List ℕ) → Bool
  | [] => true
  | r :: rs => xChkRow B r && xChkGrid2 B rs

private lemma xGet_le_of {B : ℕ} :
    ∀ (xs : List ℕ), xChkRow B xs = true → ∀ j, xGet xs j ≤ B
  | [], _, _ => Nat.zero_le _
  | _ :: _, h, 0 => Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1
  | _ :: xs, h, j + 1 => xGet_le_of xs (Bool.and_eq_true_iff.mp h).2 j

private lemma xGet2_le_of {B : ℕ} :
    ∀ (g : List (List ℕ)), xChkGrid2 B g = true → ∀ i j, xGet2 g i j ≤ B
  | [], _, _, _ => Nat.zero_le _
  | r :: _, h, 0, j => xGet_le_of r (Bool.and_eq_true_iff.mp h).1 j
  | _ :: rs, h, i + 1, j => xGet2_le_of rs (Bool.and_eq_true_iff.mp h).2 i j

private def xChkRM (g : ℕ → ℕ → List (List ℕ)) (rm : ℕ → ℕ → ℕ) (B : ℕ) : Bool :=
  xAll (fun u => xAll (fun v => Nat.ble (rm u v) B && xChkGrid2 (rm u v) (g u v)) 9) 9

private lemma xRM_le_of {g : ℕ → ℕ → List (List ℕ)} {rm : ℕ → ℕ → ℕ} {B : ℕ}
    (h : xChkRM g rm B = true) {u v : ℕ} (hu : u < 9) (hv : v < 9) (a b : ℕ) :
    xGet2 (g u v) a b ≤ rm u v ∧ rm u v ≤ B := by
  have h1 := xAll_true h hu
  have h2 := xAll_true h1 hv
  rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
  exact ⟨xGet2_le_of (g u v) hb a b, Nat.le_of_ble_eq_true ha⟩

private lemma xLift_le_of {g : ℕ → ℕ → List (List ℕ)} {rm : ℕ → ℕ → ℕ} {B : ℕ}
    (h : xChkRM g rm B = true) (wx wy ex ey : ℤ) :
    xLift (fun u v => xGet2 (g u v)) wx wy ex ey ≤ B := by
  unfold xLift; split_ifs with hb
  · have hr := xRM_le_of h (show (wx + 4).toNat < 9 by omega)
      (show (wy + 4).toNat < 9 by omega) (ex + 5).toNat (ey + 5).toNat
    exact le_trans hr.1 hr.2
  · exact Nat.zero_le _

private def xEvalE (fa fb : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], d => d
  | p :: rest, d =>
    match xMvB fa fb p.2.1 p.2.2 with
    | true => p.1
    | false => xEvalE fa fb rest d

private def xMono (hi d : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => Nat.ble d hi
  | p :: rest => Nat.ble p.1 hi && Nat.ble d p.1 && xMono p.1 d rest

private def xHas (tv ta tb : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | p :: rest => (Nat.beq p.2.1 ta && Nat.beq p.2.2 tb && Nat.ble tv p.1) || xHas tv ta tb rest

private lemma xEvalE_le {fa fb hi d : ℕ} :
    ∀ {ls : List (ℕ × ℕ × ℕ)}, xMono hi d ls = true → xEvalE fa fb ls d ≤ hi
  | [], h => Nat.le_of_ble_eq_true h
  | p :: rest, h => by
    unfold xMono at h
    rcases Bool.and_eq_true_iff.mp h with ⟨h12, h3⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, _⟩
    have hphi : p.1 ≤ hi := Nat.le_of_ble_eq_true h1
    unfold xEvalE; cases xMvB fa fb p.2.1 p.2.2
    · exact le_trans (xEvalE_le h3) hphi
    · exact hphi

private lemma xEvalE_ge_d {fa fb hi d : ℕ} :
    ∀ {ls : List (ℕ × ℕ × ℕ)}, xMono hi d ls = true → d ≤ xEvalE fa fb ls d
  | [], _ => le_rfl
  | p :: rest, h => by
    unfold xMono at h
    rcases Bool.and_eq_true_iff.mp h with ⟨h12, h3⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨_, h2⟩
    unfold xEvalE; cases xMvB fa fb p.2.1 p.2.2
    · exact xEvalE_ge_d h3
    · exact Nat.le_of_ble_eq_true h2

private lemma xEvalE_ge_has {fa fb tv ta tb hi d : ℕ} (hm : xMvB fa fb ta tb = true) :
    ∀ {ls : List (ℕ × ℕ × ℕ)}, xMono hi d ls = true → xHas tv ta tb ls = true →
      tv ≤ xEvalE fa fb ls d
  | [], _, hh => by cases hh
  | p :: rest, hmo, hh => by
    unfold xMono at hmo; unfold xHas at hh
    rcases Bool.and_eq_true_iff.mp hmo with ⟨_, h3⟩
    unfold xEvalE
    rcases Bool.or_eq_true_iff.mp hh with hhere | hrest
    · rcases Bool.and_eq_true_iff.mp hhere with ⟨hab, htv⟩
      rcases Bool.and_eq_true_iff.mp hab with ⟨ha, hb⟩
      rw [Nat.beq_eq.mp ha, Nat.beq_eq.mp hb, hm]
      exact Nat.le_of_ble_eq_true htv
    · cases xMvB fa fb p.2.1 p.2.2
      · exact xEvalE_ge_has hm h3 hrest
      · exact le_trans (xEvalE_ge_has hm h3 hrest) (xEvalE_le h3)

private def xERowB (r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)) (u v fa fb : ℕ) : ℕ :=
  let q := r u v
  xEvalE fa fb q.1 q.2

private def xEmvRow (ls : List (ℕ × ℕ × ℕ)) (d ta : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | tb, tv :: xs => (Nat.ble tv d || xHas tv ta tb ls) && xEmvRow ls d ta (tb + 1) xs

private def xEmvGrid (ls : List (ℕ × ℕ × ℕ)) (d : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | ta, r :: rs => xEmvRow ls d ta 0 r && xEmvGrid ls d (ta + 1) rs

private lemma xEmvRow_true {ls : List (ℕ × ℕ × ℕ)} {d ta : ℕ} :
    ∀ (xs : List ℕ) (tb j : ℕ), xEmvRow ls d ta tb xs = true →
      Nat.ble (xGet xs j) d = true ∨ xHas (xGet xs j) ta (tb + j) ls = true
  | [], _, _, _ => Or.inl rfl
  | _ :: _, _, 0, h => Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  | _ :: xs, tb, j + 1, h => by
    have ih := xEmvRow_true xs (tb + 1) j (Bool.and_eq_true_iff.mp h).2
    rwa [Nat.add_right_comm tb 1 j] at ih

private lemma xEmvGrid_true {ls : List (ℕ × ℕ × ℕ)} {d : ℕ} :
    ∀ (gr : List (List ℕ)) (ta i j : ℕ), xEmvGrid ls d ta gr = true →
      Nat.ble (xGet2 gr i j) d = true ∨ xHas (xGet2 gr i j) (ta + i) j ls = true
  | [], _, _, _, _ => Or.inl rfl
  | r :: _, ta, 0, j, h => by
    have hr := xEmvRow_true r 0 j (Bool.and_eq_true_iff.mp h).1
    rw [Nat.zero_add] at hr; rwa [Nat.add_zero]
  | _ :: rs, ta, i + 1, j, h => by
    have ih := xEmvGrid_true rs (ta + 1) i j (Bool.and_eq_true_iff.mp h).2
    rwa [Nat.add_right_comm ta 1 i] at ih

private def xEMax (q : List (ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  match q.1 with
  | [] => q.2
  | p :: _ => p.1

private def xEmvChk (g : ℕ → ℕ → List (List ℕ)) (r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ))
    (mx : ℕ) : Bool :=
  xAll (fun u => xAll (fun v =>
    let q := r u v
    Nat.ble (xEMax q) mx && xMono (xEMax q) q.2 q.1 && xEmvGrid q.1 q.2 0 (g u v)) 9) 9

private lemma xERowB_le_emax {g : ℕ → ℕ → List (List ℕ)} {r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)}
    {mx : ℕ} (hc : xEmvChk g r mx = true) {u v : ℕ} (hu : u < 9) (hv : v < 9) (fa fb : ℕ) :
    xERowB r u v fa fb ≤ xEMax (r u v) ∧ xEMax (r u v) ≤ mx := by
  have hu1 := xAll_true hc hu
  have hv1 := xAll_true hu1 hv
  rcases Bool.and_eq_true_iff.mp hv1 with ⟨h12, _⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
  exact ⟨xEvalE_le h2, Nat.le_of_ble_eq_true h1⟩

private lemma xLift_emv_of {g : ℕ → ℕ → List (List ℕ)} {rm : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)}
    {mx : ℕ} (hmx : xChkRM g rm mx = true) (hc : xEmvChk g r mx = true)
    {rx ry fx fy tx ty : ℤ} (hm : xXMv fx fy tx ty) :
    xLift (fun u v => xGet2 (g u v)) rx ry tx ty ≤ xLiftE (xERowB r) mx rx ry fx fy := by
  unfold xLift xLiftE; split_ifs with h1 h2 h3
  · have hu1 := xAll_true hc (show (rx + 4).toNat < 9 by omega)
    have hrow := xAll_true hu1 (show (ry + 4).toNat < 9 by omega)
    rcases Bool.and_eq_true_iff.mp hrow with ⟨h12, hgr⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨_, hmo⟩
    have htb := xEmvGrid_true (g (rx + 4).toNat (ry + 4).toNat) 0
      (tx + 5).toNat (ty + 5).toNat hgr
    rw [Nat.zero_add] at htb
    rcases htb with hle | hhas
    · exact le_trans (Nat.le_of_ble_eq_true hle) (xEvalE_ge_d hmo)
    · have hmb := xMvB_of_xXMv ⟨h3.1, h3.2.1⟩ ⟨h3.2.2.1, h3.2.2.2⟩
        ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1⟩ ⟨h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩ hm
      exact xEvalE_ge_has hmb hmo hhas
  · have hle := xLift_le_of hmx rx ry tx ty
    unfold xLift at hle; rwa [if_pos h1] at hle
  · exfalso; omega
  all_goals exact Nat.zero_le _

private lemma xBle_false_iff (a b : ℕ) : Nat.ble a b = false ↔ b < a :=
  ⟨xBle_false, fun h => by
    cases hb : Nat.ble a b
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega⟩

private lemma xBeq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b :=
  ⟨xBeq_false, fun h => by
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.beq_eq.mp hb) h⟩

private def xValidB (u v a b : ℕ) : Bool :=
  !(xAdj1 u 4 && xAdj1 v 4) &&
  !(Nat.beq a 5 && Nat.beq b 5) &&
  !(Nat.ble 1 u && Nat.ble u 7 && Nat.ble 1 v && Nat.ble v 7 &&
    Nat.beq (Nat.add u 1) a && Nat.beq (Nat.add v 1) b) &&
  !(xAdj1 a 5 && xAdj1 b 5 && !(xAdj1 a (Nat.add u 1) && xAdj1 b (Nat.add v 1)))

private lemma xValidB_of_xValid {wx wy ex ey : ℤ} (hv : xValid wx wy ex ey) :
    xValidB (wx + 4).toNat (wy + 4).toNat (ex + 5).toNat (ey + 5).toNat = true := by
  obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4⟩ := hv
  unfold xValidB xAdj1 xDist
  simp only [Nat.add_eq, Nat.sub_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.not_eq_false', Nat.ble_eq, xBle_false_iff, xBeq_false_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> omega

private def xBOkB (u v a b du dv : ℕ) : Bool :=
  !(xAdj1 (Nat.add du 3) u && xAdj1 (Nat.add dv 3) v) &&
  (fun da db => !(Nat.beq da 0 || Nat.beq db 0 ||
    (Nat.beq da 1 && Nat.beq db 2) || (Nat.beq da 2 && Nat.beq db 1)))
    (xDist a (Nat.add du 4)) (xDist b (Nat.add dv 4))

private lemma xBOk_of_xBOkB {wx wy ex ey : ℤ} {du dv : ℕ}
    (hw : -4 ≤ wx ∧ wx ≤ 4 ∧ -4 ≤ wy ∧ wy ≤ 4)
    (he : -5 ≤ ex ∧ ex ≤ 5 ∧ -5 ≤ ey ∧ ey ≤ 5)
    (hd : du < 3 ∧ dv < 3)
    (hb : xBOkB (wx + 4).toNat (wy + 4).toNat (ex + 5).toNat (ey + 5).toNat du dv = true) :
    xBOk wx wy ex ey ((du : ℤ) - 1) ((dv : ℤ) - 1) := by
  unfold xBOkB xAdj1 xDist at hb
  simp only [Nat.add_eq, Nat.sub_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, xBle_false_iff, xBeq_false_iff] at hb
  unfold xBOk xChk; omega

private def xShAll (M c d : ℕ) (p : ℕ → Bool) : Bool :=
  match d with
  | 0 => match Nat.beq c 0 with | true => p 0 && p 1 | false => p (xMin M (Nat.add c 1))
  | 1 => p c
  | _ => match Nat.beq c M with | true => p (Nat.sub M 1) && p M | false => p (Nat.sub c 1)

private lemma xShAll_true {R c n : ℤ} {d : ℕ} {p : ℕ → Bool}
    (hR : 1 ≤ R) (hc : -R ≤ c ∧ c ≤ R) (hd : d < 3)
    (ha : xShAll (2 * R).toNat (c + R).toNat d p = true)
    (hs : xSh R c ((d : ℤ) - 1) n) :
    p (n + R).toNat = true := by
  unfold xSh at hs
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
  · unfold xShAll at ha
    cases h0 : Nat.beq (c + R).toNat 0
    · rw [h0, xMin_eq] at ha
      have hq : (n + R).toNat = min (2 * R).toNat ((c + R).toNat + 1) := by
        have := xBeq_false h0; omega
      rwa [hq]
    · rw [h0] at ha
      rcases Bool.and_eq_true_iff.mp ha with ⟨ha0, ha1⟩
      rcases (show (n + R).toNat = 0 ∨ (n + R).toNat = 1 by rw [Nat.beq_eq] at h0; omega)
        with hq | hq <;> rwa [hq]
  · unfold xShAll at ha
    have hq : (n + R).toNat = (c + R).toNat := by omega
    rwa [hq]
  · unfold xShAll at ha
    cases hM : Nat.beq (c + R).toNat (2 * R).toNat
    · rw [hM] at ha
      have hq : (n + R).toNat = (c + R).toNat - 1 := by
        have := xBeq_false hM; omega
      rwa [hq]
    · rw [hM] at ha
      rcases Bool.and_eq_true_iff.mp ha with ⟨ha0, ha1⟩
      rcases (show (n + R).toNat = (2 * R).toNat - 1 ∨ (n + R).toNat = (2 * R).toNat by
        rw [Nat.beq_eq] at hM; omega) with hq | hq <;> rwa [hq]

private def xNbAll (r : ℕ) (p : ℕ → Bool) : Bool :=
  (Nat.beq r 0 || p (Nat.sub r 1)) && p r && (Nat.beq r 8 || p (Nat.add r 1))

private lemma xNbAll_true {rx nx : ℤ} {p : ℕ → Bool}
    (hr : -4 ≤ rx ∧ rx ≤ 4) (hn : -4 ≤ nx ∧ nx ≤ 4) (hadj : (nx - rx).natAbs ≤ 1)
    (ha : xNbAll (rx + 4).toNat p = true) :
    p (nx + 4).toNat = true := by
  unfold xNbAll at ha
  rcases Bool.and_eq_true_iff.mp ha with ⟨h12, h3⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
  have hcs : (nx + 4).toNat = (rx + 4).toNat - 1 ∧ (rx + 4).toNat ≠ 0 ∨
      (nx + 4).toNat = (rx + 4).toNat ∨
      (nx + 4).toNat = (rx + 4).toNat + 1 ∧ (rx + 4).toNat ≠ 8 := by omega
  rcases hcs with ⟨hq, hne⟩ | hq | ⟨hq, hne⟩
  · rcases Bool.or_eq_true_iff.mp h1 with he | hp
    · exact absurd (Nat.beq_eq.mp he) hne
    · rwa [hq]
  · rwa [hq]
  · rcases Bool.or_eq_true_iff.mp h3 with he | hp
    · exact absurd (Nat.beq_eq.mp he) hne
    · rwa [hq]

private def xEListOk (T a b du dv : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | p :: rest =>
    match Nat.ble p.1 T with
    | true => true
    | false =>
      xShAll 10 a du (fun fa => xShAll 10 b dv (fun fb => !xMvB fa fb p.2.1 p.2.2)) &&
      xEListOk T a b du dv rest

private lemma xEvalE_le_of_xEListOk {T a b du dv d : ℕ} {ex ey fx fy : ℤ}
    (he : -5 ≤ ex ∧ ex ≤ 5 ∧ -5 ≤ ey ∧ ey ≤ 5) (hd0 : du < 3 ∧ dv < 3)
    (h3 : xSh 5 ex ((du : ℤ) - 1) fx) (h4 : xSh 5 ey ((dv : ℤ) - 1) fy)
    (ha : a = (ex + 5).toNat) (hb : b = (ey + 5).toNat)
    (hd : Nat.ble d T = true) :
    ∀ {xs : List (ℕ × ℕ × ℕ)} {hi : ℕ}, xMono hi d xs = true →
      xEListOk T a b du dv xs = true →
      xEvalE (fx + 5).toNat (fy + 5).toNat xs d ≤ T
  | [], _, _, _ => Nat.le_of_ble_eq_true hd
  | p :: rest, _, hmo, hok => by
    rcases Bool.and_eq_true_iff.mp hmo with ⟨_, hmo2⟩
    unfold xEListOk at hok
    cases hle : Nat.ble p.1 T
    · rw [hle] at hok; dsimp only at hok
      rcases Bool.and_eq_true_iff.mp hok with ⟨hsh, hok2⟩
      rw [ha, hb] at hsh
      have s1 := xShAll_true (by omega) ⟨he.1, he.2.1⟩ hd0.1 hsh h3
      have hnm := xShAll_true (by omega) ⟨he.2.2.1, he.2.2.2⟩ hd0.2 s1 h4
      unfold xEvalE
      cases hmv : xMvB (fx + 5).toNat (fy + 5).toNat p.2.1 p.2.2
      · exact xEvalE_le_of_xEListOk he hd0 h3 h4 ha hb hd hmo2 hok2
      · rw [hmv] at hnm; exact absurd hnm Bool.false_ne_true
    · have hpT : p.1 ≤ T := Nat.le_of_ble_eq_true hle
      unfold xEvalE
      cases xMvB (fx + 5).toNat (fy + 5).toNat p.2.1 p.2.2
      · exact le_trans (xEvalE_le hmo2) hpT
      · exact hpT

private def xDirOk (g : ℕ → ℕ → List (List ℕ)) (rm : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)) (sm gv u v a b du dv cp cn : ℕ) : Bool :=
  Nat.ble cp (Nat.add gv cn) && xBOkB u v a b du dv &&
    (Nat.ble sm (Nat.sub (Nat.add gv cn) cp) ||
     (fun T => xShAll 8 u du (fun ru => xShAll 8 v dv (fun rv =>
       (match r ru rv with
        | (xs, d) => Nat.ble d T && xEListOk T a b du dv xs) &&
       xNbAll ru (fun nu => xNbAll rv (fun nv =>
         Nat.ble (rm nu nv) T ||
         xShAll 10 a du (fun fa => xShAll 10 b dv (fun fb =>
           Nat.ble (xGet2 (g nu nv) fa fb) T))))))) (Nat.sub (Nat.add gv cn) cp))

private lemma xStepOk_of_xDirOk {g : ℕ → ℕ → List (List ℕ)} {rm : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)} {mx : ℕ}
    {S P a1 a2 wx wy ex ey : ℤ} {du dv cp cn : ℕ}
    (htmx : xChkRM g rm mx = true)
    (hrmx : xEmvChk g r mx = true)
    (hw : -4 ≤ wx ∧ wx ≤ 4 ∧ -4 ≤ wy ∧ wy ≤ 4)
    (he : -5 ≤ ex ∧ ex ≤ 5 ∧ -5 ≤ ey ∧ ey ≤ 5)
    (hd : du < 3 ∧ dv < 3 ∧ (du ≠ 1 ∨ dv ≠ 1))
    (hc : xCost S P a1 a2 ((du : ℤ) - 1) ((dv : ℤ) - 1) = (cp : ℤ) - (cn : ℤ))
    (hok : xDirOk g rm r mx
      (xGet2 (g (wx + 4).toNat (wy + 4).toNat) (ex + 5).toNat (ey + 5).toNat)
      (wx + 4).toNat (wy + 4).toNat (ex + 5).toNat (ey + 5).toNat du dv cp cn = true) :
    xStepOk (xLift (fun u v => xGet2 (g u v))) (xLiftE (xERowB r) mx) S P a1 a2 wx wy ex ey := by
  set dx : ℤ := (du : ℤ) - 1
  set dy : ℤ := (dv : ℤ) - 1
  set u := (wx + 4).toNat
  set v := (wy + 4).toNat
  set a := (ex + 5).toNat
  set b := (ey + 5).toNat
  set gv := xGet2 (g u v) a b
  unfold xDirOk at hok
  rcases Bool.and_eq_true_iff.mp hok with ⟨hcb, hrest⟩
  rcases Bool.and_eq_true_iff.mp hcb with ⟨hcp0, hbok⟩
  have hcp : cp ≤ gv + cn := Nat.le_of_ble_eq_true hcp0
  set T : ℕ := gv + cn - cp
  have hg_eq : xLift (fun u v => xGet2 (g u v)) wx wy ex ey = gv := by
    unfold xLift; rw [if_pos ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, he.1, he.2.1, he.2.2.1, he.2.2.2⟩]
  refine ⟨dx, dy, ⟨by omega, by omega, by omega⟩,
    xBOk_of_xBOkB hw he ⟨hd.1, hd.2.1⟩ hbok, T, by rw [hg_eq, hc]; omega, ?_⟩
  intro rx ry fx fy h1 h2 h3 h4
  have hrb : -4 ≤ rx ∧ rx ≤ 4 ∧ -4 ≤ ry ∧ ry ≤ 4 := ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
  have hfb : -5 ≤ fx ∧ fx ≤ 5 ∧ -5 ≤ fy ∧ fy ≤ 5 := ⟨h3.1, h3.2.1, h4.1, h4.2.1⟩
  rcases Bool.or_eq_true_iff.mp hrest with hmxT | hsh
  · have hmle : mx ≤ T := Nat.le_of_ble_eq_true hmxT
    refine ⟨?_, fun nx ny _ _ => le_trans (xLift_le_of htmx nx ny fx fy) hmle⟩
    unfold xLiftE
    by_cases g1 : -4 ≤ rx ∧ rx ≤ 4 ∧ -4 ≤ ry ∧ ry ≤ 4
    · rw [if_pos g1]
      by_cases g2 : -5 ≤ fx ∧ fx ≤ 5 ∧ -5 ≤ fy ∧ fy ≤ 5
      · rw [if_pos g2]
        have her := xERowB_le_emax hrmx (show (rx + 4).toNat < 9 by omega)
          (show (ry + 4).toNat < 9 by omega) (fx + 5).toNat (fy + 5).toNat
        exact le_trans (le_trans her.1 her.2) hmle
      · rw [if_neg g2]; exact hmle
    · rw [if_neg g1]; exact Nat.zero_le _
  · have s1 := xShAll_true (by omega) ⟨hw.1, hw.2.1⟩ hd.1 hsh h1
    have s2 := xShAll_true (by omega) ⟨hw.2.2.1, hw.2.2.2⟩ hd.2.1 s1 h2
    have hru : (rx + 4).toNat < 9 := by omega
    have hrv : (ry + 4).toNat < 9 := by omega
    rcases Bool.and_eq_true_iff.mp s2 with ⟨heT, hkT⟩
    constructor
    · unfold xLiftE; rw [if_pos hrb, if_pos hfb]
      have hu1 := xAll_true hrmx hru
      have hrow := xAll_true hu1 hrv
      have hmo := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrow).1).2
      unfold xERowB
      cases hqr : r (rx + 4).toNat (ry + 4).toNat with
      | mk xs d =>
        rw [hqr] at heT hmo
        rcases Bool.and_eq_true_iff.mp heT with ⟨hdT, hel⟩
        exact xEvalE_le_of_xEListOk he ⟨hd.1, hd.2.1⟩ h3 h4 rfl rfl hdT hmo hel
    · intro nx ny hnx hny
      unfold xLift; split_ifs with hnb0
      · have n1 := xNbAll_true ⟨hrb.1, hrb.2.1⟩ ⟨hnb0.1, hnb0.2.1⟩ hnx hkT
        have n2 := xNbAll_true ⟨hrb.2.2.1, hrb.2.2.2⟩ ⟨hnb0.2.2.1, hnb0.2.2.2.1⟩ hny n1
        rcases Bool.or_eq_true_iff.mp n2 with hrm0 | hfa0
        · exact le_trans (xRM_le_of htmx (by omega) (by omega) _ _).1
            (Nat.le_of_ble_eq_true hrm0)
        · have s3 := xShAll_true (by omega) ⟨he.1, he.2.1⟩ hd.1 hfa0 h3
          exact Nat.le_of_ble_eq_true (xShAll_true (by omega) ⟨he.2.2.1, he.2.2.2⟩ hd.2.1 s3 h4)
      · exact Nat.zero_le _

private def xCp (S P a1 a2 du dv : ℕ) : ℕ :=
  match du, dv with
  | 0, 0 => 0
  | 0, 1 => 0
  | 1, 0 => 0
  | 0, _ => S - (2 * a1 + P)
  | 2, 0 => 2 * a2 - (S + P)
  | 1, _ => S - (a1 + P)
  | _, 1 => a2 - P
  | _, _ => S - P

private def xCn (S P a1 a2 du dv : ℕ) : ℕ :=
  match du, dv with
  | 0, 0 => S + P
  | 0, 1 => a1 + P
  | 1, 0 => S - a2 + P
  | 0, _ => 2 * a1 + P - S
  | 2, 0 => S + P - 2 * a2
  | 1, _ => a1 + P - S
  | _, 1 => P - a2
  | _, _ => P - S

private lemma xCost_eq_cp_cn {S P a1 a2 du dv : ℕ} (ha : a1 ≤ a2 ∧ a2 ≤ S ∧ S ≤ 2 * a1)
    (hd : du < 3 ∧ dv < 3 ∧ (du ≠ 1 ∨ dv ≠ 1)) :
    xCost S P a1 a2 ((du : ℤ) - 1) ((dv : ℤ) - 1) =
      (xCp S P a1 a2 du dv : ℤ) - (xCn S P a1 a2 du dv : ℤ) := by
  rcases (show (du = 0 ∧ dv = 0) ∨ (du = 0 ∧ dv = 1) ∨ (du = 1 ∧ dv = 0) ∨ (du = 0 ∧ dv = 2) ∨
      (du = 2 ∧ dv = 0) ∨ (du = 1 ∧ dv = 2) ∨ (du = 2 ∧ dv = 1) ∨ (du = 2 ∧ dv = 2) by omega)
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [xCost, xCp, xCn]; split_ifs <;> omega)

private def xTry8 (g : ℕ → ℕ → List (List ℕ)) (rm : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)) (mx u v a b gv : ℕ)
    (p00 n00 p01 n01 p10 n10 p02 n02 p20 n20 p12 n12 p21 n21 p22 n22 : ℕ) : Bool :=
  xDirOk g rm r mx gv u v a b 0 0 p00 n00 || xDirOk g rm r mx gv u v a b 0 1 p01 n01 ||
  xDirOk g rm r mx gv u v a b 1 0 p10 n10 || xDirOk g rm r mx gv u v a b 0 2 p02 n02 ||
  xDirOk g rm r mx gv u v a b 2 0 p20 n20 || xDirOk g rm r mx gv u v a b 1 2 p12 n12 ||
  xDirOk g rm r mx gv u v a b 2 1 p21 n21 || xDirOk g rm r mx gv u v a b 2 2 p22 n22

private def xGet1 : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, a + 1 => xGet1 rs a

private lemma xGet_xGet1 : ∀ (guv : List (List ℕ)) (a b : ℕ),
    xGet (xGet1 guv a) b = xGet2 guv a b
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: rs, a + 1, b => xGet_xGet1 rs a b

private def xChkV (g : ℕ → ℕ → List (List ℕ)) (rm : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)) (mx u v : ℕ) (guv : List (List ℕ))
    (p00 n00 p01 n01 p10 n10 p02 n02 p20 n20 p12 n12 p21 n21 p22 n22 : ℕ) : Bool :=
  xAll (fun a =>
    (fun ra => xAll (fun b =>
      !xValidB u v a b ||
      xTry8 g rm r mx u v a b (xGet ra b)
        p00 n00 p01 n01 p10 n10 p02 n02 p20 n20 p12 n12 p21 n21 p22 n22) 11)
    (xGet1 guv a)) 11

private def xSliceOk (g : ℕ → ℕ → List (List ℕ)) (rm : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)) (mx S P a1 a2 u : ℕ) : Bool :=
  (fun p00 n00 p01 n01 p10 n10 p02 n02 p20 n20 p12 n12 p21 n21 p22 n22 =>
    xAll (fun v => xChkV g rm r mx u v (g u v)
      p00 n00 p01 n01 p10 n10 p02 n02 p20 n20 p12 n12 p21 n21 p22 n22) 9)
    (xCp S P a1 a2 0 0) (xCn S P a1 a2 0 0) (xCp S P a1 a2 0 1) (xCn S P a1 a2 0 1)
    (xCp S P a1 a2 1 0) (xCn S P a1 a2 1 0) (xCp S P a1 a2 0 2) (xCn S P a1 a2 0 2)
    (xCp S P a1 a2 2 0) (xCn S P a1 a2 2 0) (xCp S P a1 a2 1 2) (xCn S P a1 a2 1 2)
    (xCp S P a1 a2 2 1) (xCn S P a1 a2 2 1) (xCp S P a1 a2 2 2) (xCn S P a1 a2 2 2)

private lemma xStepOk_of_slices {g : ℕ → ℕ → List (List ℕ)} {rm : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → (List (ℕ × ℕ × ℕ) × ℕ)} {mx S P a1 a2 : ℕ}
    (ha : a1 ≤ a2 ∧ a2 ≤ S ∧ S ≤ 2 * a1)
    (htmx : xChkRM g rm mx = true)
    (hrmx : xEmvChk g r mx = true)
    (hs : ∀ u, u < 9 → xSliceOk g rm r mx S P a1 a2 u = true)
    {wx wy ex ey : ℤ} (hv : xValid wx wy ex ey) :
    xStepOk (xLift (fun u v => xGet2 (g u v))) (xLiftE (xERowB r) mx) S P a1 a2 wx wy ex ey := by
  have hw : -4 ≤ wx ∧ wx ≤ 4 ∧ -4 ≤ wy ∧ wy ≤ 4 := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
  have hb0 := hv.2.2.2.2
  have he : -5 ≤ ex ∧ ex ≤ 5 ∧ -5 ≤ ey ∧ ey ≤ 5 := ⟨hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2.1⟩
  have h1 := hs (wx + 4).toNat (by omega)
  have h2 := xAll_true h1 (show (wy + 4).toNat < 9 by omega)
  have h3 := xAll_true h2 (show (ex + 5).toNat < 11 by omega)
  have h4 := xAll_true h3 (show (ey + 5).toNat < 11 by omega)
  dsimp only [xTry8] at h4
  rw [xValidB_of_xValid hv, xGet_xGet1] at h4
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h4
  have go : ∀ du dv, du < 3 → dv < 3 → (du ≠ 1 ∨ dv ≠ 1) →
      xDirOk g rm r mx
        (xGet2 (g (wx + 4).toNat (wy + 4).toNat) (ex + 5).toNat (ey + 5).toNat)
        (wx + 4).toNat (wy + 4).toNat (ex + 5).toNat (ey + 5).toNat
        du dv (xCp S P a1 a2 du dv) (xCn S P a1 a2 du dv) = true →
      xStepOk (xLift (fun u v => xGet2 (g u v))) (xLiftE (xERowB r) mx) S P a1 a2 wx wy ex ey :=
    fun du dv d1 d2 d3 hk =>
      xStepOk_of_xDirOk htmx hrmx hw he ⟨d1, d2, d3⟩ (xCost_eq_cp_cn ha ⟨d1, d2, d3⟩) hk
  rcases h4 with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact go 0 0 (by omega) (by omega) (by omega) h
  · exact go 0 1 (by omega) (by omega) (by omega) h
  · exact go 1 0 (by omega) (by omega) (by omega) h
  · exact go 0 2 (by omega) (by omega) (by omega) h
  · exact go 2 0 (by omega) (by omega) (by omega) h
  · exact go 1 2 (by omega) (by omega) (by omega) h
  · exact go 2 1 (by omega) (by omega) (by omega) h
  · exact go 2 2 (by omega) (by omega) (by omega) h

private def xD0_15 : List (List ℕ) := [[], [], [0, 0, 0, 0, 2]]
private def xD0_16 : List (List ℕ) := [[], [], [0, 0, 0, 0, 4]]
private def xD0_22 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 16]]
private def xD0_23 : List (List ℕ) := [[], [0, 0, 0, 0, 3], [], [0, 0, 0, 4], [0, 0, 0, 0, 20]]
private def xD0_24 : List (List ℕ) :=
  [[0, 0, 0, 0, 7], [0, 0, 0, 0, 7], [0, 0, 0, 0, 16], [0, 0, 0, 4, 7], [0, 0, 0, 0, 20],
  [0, 0, 4, 12], [0, 0, 3], [0, 0, 0, 0, 4], [0, 0, 0, 0, 7], [0, 0, 0, 0, 7], [0, 0, 0, 0, 7]]
private def xD0_25 : List (List ℕ) :=
  [[0, 0, 0, 0, 16], [0, 0, 0, 0, 15], [0, 0, 0, 0, 16], [0, 0, 0, 0, 15], [], [0, 0, 4], [],
  [0, 0, 0, 0, 6], [0, 0, 0, 0, 15], [0, 0, 0, 0, 15], [0, 0, 0, 0, 15]]
private def xD0_26 : List (List ℕ) := [[], [0, 0, 0, 0, 1], [0, 0, 0, 0, 16]]
private def xD0_27 : List (List ℕ) := [[], [0, 0, 0, 0, 1]]
private def xD0_32 : List (List ℕ) := [[], [], [], [0, 0, 0, 3], [0, 4, 0, 0, 19]]
private def xD0_36 : List (List ℕ) :=
  [[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 20], [0, 0, 0, 0, 1], [], [], [],
  [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1]]
private def xD0_37 : List (List ℕ) := [[], [0, 0, 0, 0, 1]]
private def xD0_42 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 3, 4], [0, 0, 0, 3, 0, 9], [8, 8, 16, 8, 19, 0, 0, 3, 7, 7, 7]]
private def xD0_46 : List (List ℕ) := [[], [0, 0, 0, 0, 1], [0, 0, 0, 0, 24]]
private def xD0_51 : List (List ℕ) := [[], [], [], [], [0, 0, 1]]
private def xD0_52 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 3], [], [16, 13, 16, 13, 0, 0, 0, 4, 13, 13, 13]]
private def xD0_61 : List (List ℕ) := [[], [], [], [], [0, 0, 3]]
private def xD0_62 : List (List ℕ) := [[], [], [], [], [0, 0, 16]]
private def xD0_63 : List (List ℕ) := [[], [], [], [], [0, 0, 19]]
private def xD0_64 : List (List ℕ) := [[], [], [], [], [0, 0, 22]]
private def xM0 : List (List (List (List ℕ))) :=
  [[],
   [[], [], [], [], [], xD0_15, xD0_16],
   [[], [], xD0_22, xD0_23, xD0_24, xD0_25, xD0_26, xD0_27],
   [[], [], xD0_32, [], [], [], xD0_36, xD0_37],
   [[], [], xD0_42, [], [], [], xD0_46],
   [[], xD0_51, xD0_52],
   [[], xD0_61, xD0_62, xD0_63, xD0_64]]
private def xG0 : ℕ → ℕ → List (List ℕ) := xGetG xM0
private def xRM0 : List (List ℕ) :=
  [[],
   [0, 0, 0, 0, 0, 2, 4],
   [0, 0, 16, 20, 20, 16, 16, 1],
   [0, 0, 19, 0, 0, 0, 20, 1],
   [0, 0, 19, 0, 0, 0, 24],
   [0, 1, 16],
   [0, 3, 16, 19, 22]]
private def xN0 : ℕ → ℕ → ℕ := xGet2 xRM0
private def xQ0_15 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 2, 4)], 0)
private def xQ0_16 : List (ℕ × ℕ × ℕ) × ℕ := ([], 4)
private def xQ0_22 : List (ℕ × ℕ × ℕ) × ℕ := ([(16, 4, 4)], 0)
private def xQ0_23 : List (ℕ × ℕ × ℕ) × ℕ := ([(20, 4, 4), (4, 3, 3), (3, 1, 4)], 0)
private def xQ0_24 : List (ℕ × ℕ × ℕ) × ℕ := ([(20, 4, 4), (16, 2, 4)], 12)
private def xQ0_25 : List (ℕ × ℕ × ℕ) × ℕ := ([], 16)
private def xQ0_26 : List (ℕ × ℕ × ℕ) × ℕ := ([(16, 2, 4)], 1)
private def xQ0_27 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ0_32 : List (ℕ × ℕ × ℕ) × ℕ := ([(19, 4, 4), (4, 4, 1), (3, 3, 3)], 0)
private def xQ0_36 : List (ℕ × ℕ × ℕ) × ℕ := ([(20, 2, 4)], 1)
private def xQ0_37 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ0_42 : List (ℕ × ℕ × ℕ) × ℕ := ([(19, 4, 4), (16, 4, 2)], 9)
private def xQ0_46 : List (ℕ × ℕ × ℕ) × ℕ := ([(24, 2, 4)], 1)
private def xQ0_51 : List (ℕ × ℕ × ℕ) × ℕ := ([(1, 4, 2)], 0)
private def xQ0_52 : List (ℕ × ℕ × ℕ) × ℕ := ([], 16)
private def xQ0_61 : List (ℕ × ℕ × ℕ) × ℕ := ([], 3)
private def xQ0_62 : List (ℕ × ℕ × ℕ) × ℕ := ([(16, 4, 2)], 0)
private def xQ0_63 : List (ℕ × ℕ × ℕ) × ℕ := ([(19, 4, 2)], 0)
private def xQ0_64 : List (ℕ × ℕ × ℕ) × ℕ := ([(22, 4, 2)], 0)
private def xL0 : List (List (List (ℕ × ℕ × ℕ) × ℕ)) :=
  [[],
   [([], 0), ([], 0), ([], 0), ([], 0), ([], 0), xQ0_15, xQ0_16],
   [([], 0), ([], 0), xQ0_22, xQ0_23, xQ0_24, xQ0_25, xQ0_26, xQ0_27],
   [([], 0), ([], 0), xQ0_32, ([], 0), ([], 0), ([], 0), xQ0_36, xQ0_37],
   [([], 0), ([], 0), xQ0_42, ([], 0), ([], 0), ([], 0), xQ0_46],
   [([], 0), xQ0_51, xQ0_52],
   [([], 0), xQ0_61, xQ0_62, xQ0_63, xQ0_64]]
private def xR0 : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ := xGetR xL0
private def xP0 (wx wy ex ey : ℤ) : ℕ := xLift (fun u v => xGet2 (xG0 u v)) wx wy ex ey
private def xE0 (rx ry fx fy : ℤ) : ℕ := xLiftE (xERowB xR0) 24 rx ry fx fy
private lemma xT0_mx : xChkRM xG0 xN0 24 = true := Eq.refl true
private lemma xR0_emv : xEmvChk xG0 xR0 24 = true := Eq.refl true
private lemma xP0_le (wx wy ex ey : ℤ) : xP0 wx wy ex ey ≤ 52 :=
  le_trans (xLift_le_of xT0_mx wx wy ex ey) (by omega)
private lemma xP0_emv {rx ry fx fy tx ty : ℤ} (hm : xXMv fx fy tx ty) :
    xP0 rx ry tx ty ≤ xE0 rx ry fx fy :=
  xLift_emv_of xT0_mx xR0_emv hm
private lemma xS0_0 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 0 = true := Eq.refl true
private lemma xS0_1 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 1 = true := Eq.refl true
private lemma xS0_2 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 2 = true := Eq.refl true
private lemma xS0_3 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 3 = true := Eq.refl true
private lemma xS0_4 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 4 = true := Eq.refl true
private lemma xS0_5 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 5 = true := Eq.refl true
private lemma xS0_6 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 6 = true := Eq.refl true
private lemma xS0_7 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 7 = true := Eq.refl true
private lemma xS0_8 : xSliceOk xG0 xN0 xR0 24 26 10 13 14 8 = true := Eq.refl true
private lemma xP0_step {wx wy ex ey : ℤ} (hv : xValid wx wy ex ey) :
    xStepOk xP0 xE0 26 10 13 14 wx wy ex ey := by
  refine xStepOk_of_slices (S := 26) (P := 10) (a1 := 13) (a2 := 14) ⟨by omega, by omega, by omega⟩
    xT0_mx xR0_emv (fun u _ => ?_) hv
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xS0_0
  · exact xS0_1
  · exact xS0_2
  · exact xS0_3
  · exact xS0_4
  · exact xS0_5
  · exact xS0_6
  · exact xS0_7
  · exact xS0_8

private def xD1_03 : List (List ℕ) := [[], [], [], [0, 0, 0, 0, 1]]
private def xD1_04 : List (List ℕ) := [[], [], [0, 0, 0, 0, 3], [0, 0, 0, 0, 2], [0, 0, 1]]
private def xD1_05 : List (List ℕ) := [[], [], [0, 0, 0, 0, 3], [0, 0, 0, 0, 3]]
private def xD1_06 : List (List ℕ) := [[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 3]]
private def xD1_07 : List (List ℕ) := [[], [0, 0, 0, 0, 1]]
private def xD1_11 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 1]]
private def xD1_12 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 3]]
private def xD1_13 : List (List ℕ) := [[], [], [], [0, 0, 0, 0, 4], [0, 0, 0, 4]]
private def xD1_14 : List (List ℕ) :=
  [[0, 0, 0, 0, 1], [0, 0, 0, 0, 5], [0, 0, 0, 3, 3], [0, 0, 0, 0, 5], [0, 0, 1, 5], [], [],
  [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1]]
private def xD1_15 : List (List ℕ) :=
  [[0, 0, 0, 0, 2], [0, 0, 0, 0, 4], [0, 0, 0, 2, 7], [0, 0, 0, 0, 5], [], [], [],
  [0, 0, 0, 0, 2], [0, 0, 0, 0, 2], [0, 0, 0, 0, 2], [0, 0, 0, 0, 2]]
private def xD1_16 : List (List ℕ) :=
  [[0, 0, 0, 0, 1], [0, 0, 0, 0, 4], [0, 0, 0, 0, 7], [0, 0, 0, 0, 1], [], [], [],
  [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1]]
private def xD1_17 : List (List ℕ) := [[], [0, 0, 0, 0, 4], [0, 0, 0, 0, 1]]
private def xD1_18 : List (List ℕ) := [[], [], [0, 0, 0, 0, 1]]
private def xD1_21 : List (List ℕ) := [[], [], [], [], [0, 0, 1, 1]]
private def xD1_22 : List (List ℕ) :=
  [[], [], [], [0, 0, 0, 0, 0, 2], [1, 1, 6, 6, 9, 0, 0, 1, 1, 1, 1]]
private def xD1_23 : List (List ℕ) :=
  [[0, 0, 2, 1], [0, 2, 3, 3, 3, 2], [2, 2, 3, 3, 3, 2, 2, 2], [0, 3, 3, 3, 0, 3],
  [3, 3, 7, 7, 11, 7, 0, 3, 3, 3, 3], [3, 3, 3, 3, 0, 0, 0, 0, 3], [0, 0, 3, 1], [0, 0, 2, 1],
  [0, 0, 2, 1], [0, 0, 2, 1], [0, 0, 2, 1]]
private def xD1_24 : List (List ℕ) :=
  [[0, 2, 3, 4, 8, 2], [0, 2, 4, 4, 8, 2], [2, 4, 3, 6, 12, 4, 2, 2, 2, 2, 2],
  [4, 4, 4, 9, 10, 0, 4, 4, 4, 4, 4], [0, 4, 7, 7, 17, 4, 3], [2, 5, 10, 15], [0, 0, 8, 4],
  [0, 3, 3, 5, 8], [1, 1, 3, 4, 8, 3], [0, 1, 2, 4, 8], [0, 0, 2, 4, 8]]
private def xD1_25 : List (List ℕ) :=
  [[0, 0, 0, 0, 13], [0, 0, 0, 1, 13], [0, 0, 0, 6, 13, 3], [0, 0, 0, 0, 14], [0, 0, 2, 3],
  [0, 0, 10], [0, 0, 0, 3], [0, 0, 0, 0, 10], [0, 0, 0, 0, 13], [0, 0, 0, 0, 13],
  [0, 0, 0, 0, 13]]
private def xD1_26 : List (List ℕ) :=
  [[0, 0, 0, 0, 4], [0, 0, 0, 0, 7], [0, 0, 0, 0, 13], [0, 0, 0, 0, 4], [0, 0, 2], [], [],
  [0, 0, 0, 0, 4], [0, 0, 0, 0, 4], [0, 0, 0, 0, 4], [0, 0, 0, 0, 4]]
private def xD1_27 : List (List ℕ) := [[], [0, 0, 0, 0, 7], [0, 0, 0, 0, 1]]
private def xD1_28 : List (List ℕ) := [[], [], [0, 0, 0, 0, 1]]
private def xD1_31 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 1]]
private def xD1_32 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 4], [5, 9, 7, 0, 9, 0, 0, 2, 2, 2, 2]]
private def xD1_36 : List (List ℕ) :=
  [[0, 0, 0, 0, 7], [0, 0, 0, 0, 7], [0, 0, 0, 0, 16], [0, 0, 0, 0, 7], [0, 0, 5], [], [],
  [0, 0, 0, 0, 7], [0, 0, 0, 0, 7], [0, 0, 0, 0, 7], [0, 0, 0, 0, 7]]
private def xD1_37 : List (List ℕ) := [[], [0, 0, 0, 0, 7], [0, 0, 0, 0, 1]]
private def xD1_41 : List (List ℕ) := [[], [], [], [], [0, 0, 1]]
private def xD1_42 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 1, 7], [0, 0, 0, 2, 0, 4], [8, 8, 9, 8, 10, 0, 0, 2, 7, 7, 7]]
private def xD1_46 : List (List ℕ) := [[], [0, 0, 0, 0, 7], [0, 0, 0, 0, 19], [], [0, 0, 5]]
private def xD1_51 : List (List ℕ) := [[], [], [], [], [0, 0, 1]]
private def xD1_52 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 1], [], [9, 9, 8, 9, 0, 0, 0, 2, 8, 8, 8]]
private def xD1_61 : List (List ℕ) := [[], [], [], [], [0, 0, 1]]
private def xD1_62 : List (List ℕ) := [[], [], [], [], [0, 1, 8]]
private def xD1_63 : List (List ℕ) := [[], [], [], [], [1, 1, 10, 1, 0, 0, 0, 1, 1, 1, 1]]
private def xD1_64 : List (List ℕ) := [[], [], [], [], [0, 1, 11]]
private def xD1_72 : List (List ℕ) := [[], [], [], [], [0, 1]]
private def xD1_73 : List (List ℕ) := [[], [], [], [], [0, 1]]
private def xM1 : List (List (List (List ℕ))) :=
  [[[], [], [], xD1_03, xD1_04, xD1_05, xD1_06, xD1_07],
   [[], xD1_11, xD1_12, xD1_13, xD1_14, xD1_15, xD1_16, xD1_17, xD1_18],
   [[], xD1_21, xD1_22, xD1_23, xD1_24, xD1_25, xD1_26, xD1_27, xD1_28],
   [[], xD1_31, xD1_32, [], [], [], xD1_36, xD1_37],
   [[], xD1_41, xD1_42, [], [], [], xD1_46],
   [[], xD1_51, xD1_52],
   [[], xD1_61, xD1_62, xD1_63, xD1_64],
   [[], [], xD1_72, xD1_73]]
private def xG1 : ℕ → ℕ → List (List ℕ) := xGetG xM1
private def xRM1 : List (List ℕ) :=
  [[0, 0, 0, 1, 3, 3, 3, 1],
   [0, 1, 3, 4, 5, 7, 7, 4, 1],
   [0, 1, 9, 11, 17, 14, 13, 7, 1],
   [0, 1, 9, 0, 0, 0, 16, 7],
   [0, 1, 10, 0, 0, 0, 19],
   [0, 1, 9],
   [0, 1, 8, 10, 11],
   [0, 0, 1, 1]]
private def xN1 : ℕ → ℕ → ℕ := xGet2 xRM1
private def xQ1_03 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_04 : List (ℕ × ℕ × ℕ) × ℕ := ([(3, 2, 4)], 2)
private def xQ1_05 : List (ℕ × ℕ × ℕ) × ℕ := ([], 3)
private def xQ1_06 : List (ℕ × ℕ × ℕ) × ℕ := ([(3, 2, 4)], 1)
private def xQ1_07 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_11 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_12 : List (ℕ × ℕ × ℕ) × ℕ := ([], 3)
private def xQ1_13 : List (ℕ × ℕ × ℕ) × ℕ := ([], 4)
private def xQ1_14 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(5, 4, 3), (5, 3, 4), (5, 1, 4), (3, 2, 4), (3, 2, 3)], 1)
private def xQ1_15 : List (ℕ × ℕ × ℕ) × ℕ := ([(7, 2, 4), (5, 3, 4), (4, 1, 4)], 2)
private def xQ1_16 : List (ℕ × ℕ × ℕ) × ℕ := ([(7, 2, 4), (4, 1, 4)], 1)
private def xQ1_17 : List (ℕ × ℕ × ℕ) × ℕ := ([(4, 1, 4)], 1)
private def xQ1_18 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_21 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_22 : List (ℕ × ℕ × ℕ) × ℕ := ([(9, 4, 4), (6, 4, 3), (6, 4, 2), (2, 3, 5)], 1)
private def xQ1_23 : List (ℕ × ℕ × ℕ) × ℕ := ([(11, 4, 4), (7, 4, 5), (7, 4, 3), (7, 4, 2)], 3)
private def xQ1_24 : List (ℕ × ℕ × ℕ) × ℕ := ([(17, 4, 4), (15, 5, 3), (12, 2, 4)], 10)
private def xQ1_25 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(14, 3, 4), (13, 10, 4), (13, 9, 4), (13, 8, 4), (13, 2, 4), (13, 1, 4), (13, 0, 4)], 10)
private def xQ1_26 : List (ℕ × ℕ × ℕ) × ℕ := ([(13, 2, 4)], 7)
private def xQ1_27 : List (ℕ × ℕ × ℕ) × ℕ := ([(7, 1, 4)], 1)
private def xQ1_28 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_31 : List (ℕ × ℕ × ℕ) × ℕ := ([(1, 4, 3)], 0)
private def xQ1_32 : List (ℕ × ℕ × ℕ) × ℕ := ([(9, 4, 4), (9, 4, 1), (7, 4, 2), (5, 4, 0)], 4)
private def xQ1_36 : List (ℕ × ℕ × ℕ) × ℕ := ([(16, 2, 4)], 7)
private def xQ1_37 : List (ℕ × ℕ × ℕ) × ℕ := ([(7, 1, 4)], 1)
private def xQ1_41 : List (ℕ × ℕ × ℕ) × ℕ := ([(1, 4, 2)], 0)
private def xQ1_42 : List (ℕ × ℕ × ℕ) × ℕ := ([], 10)
private def xQ1_46 : List (ℕ × ℕ × ℕ) × ℕ := ([(19, 2, 4)], 7)
private def xQ1_51 : List (ℕ × ℕ × ℕ) × ℕ := ([(1, 4, 2)], 0)
private def xQ1_52 : List (ℕ × ℕ × ℕ) × ℕ := ([], 9)
private def xQ1_61 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_62 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 4, 2)], 1)
private def xQ1_63 : List (ℕ × ℕ × ℕ) × ℕ := ([(10, 4, 2)], 1)
private def xQ1_64 : List (ℕ × ℕ × ℕ) × ℕ := ([(11, 4, 2)], 1)
private def xQ1_72 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xQ1_73 : List (ℕ × ℕ × ℕ) × ℕ := ([], 1)
private def xL1 : List (List (List (ℕ × ℕ × ℕ) × ℕ)) :=
  [[([], 0), ([], 0), ([], 0), xQ1_03, xQ1_04, xQ1_05, xQ1_06, xQ1_07],
   [([], 0), xQ1_11, xQ1_12, xQ1_13, xQ1_14, xQ1_15, xQ1_16, xQ1_17, xQ1_18],
   [([], 0), xQ1_21, xQ1_22, xQ1_23, xQ1_24, xQ1_25, xQ1_26, xQ1_27, xQ1_28],
   [([], 0), xQ1_31, xQ1_32, ([], 0), ([], 0), ([], 0), xQ1_36, xQ1_37],
   [([], 0), xQ1_41, xQ1_42, ([], 0), ([], 0), ([], 0), xQ1_46],
   [([], 0), xQ1_51, xQ1_52],
   [([], 0), xQ1_61, xQ1_62, xQ1_63, xQ1_64],
   [([], 0), ([], 0), xQ1_72, xQ1_73]]
private def xR1 : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ := xGetR xL1
private def xP1 (wx wy ex ey : ℤ) : ℕ := xLift (fun u v => xGet2 (xG1 u v)) wx wy ex ey
private def xE1 (rx ry fx fy : ℤ) : ℕ := xLiftE (xERowB xR1) 19 rx ry fx fy
private lemma xT1_mx : xChkRM xG1 xN1 19 = true := Eq.refl true
private lemma xR1_emv : xEmvChk xG1 xR1 19 = true := Eq.refl true
private lemma xP1_le (wx wy ex ey : ℤ) : xP1 wx wy ex ey ≤ 26 :=
  le_trans (xLift_le_of xT1_mx wx wy ex ey) (by omega)
private lemma xP1_emv {rx ry fx fy tx ty : ℤ} (hm : xXMv fx fy tx ty) :
    xP1 rx ry tx ty ≤ xE1 rx ry fx fy :=
  xLift_emv_of xT1_mx xR1_emv hm
private lemma xS1_0 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 0 = true := Eq.refl true
private lemma xS1_1 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 1 = true := Eq.refl true
private lemma xS1_2 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 2 = true := Eq.refl true
private lemma xS1_3 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 3 = true := Eq.refl true
private lemma xS1_4 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 4 = true := Eq.refl true
private lemma xS1_5 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 5 = true := Eq.refl true
private lemma xS1_6 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 6 = true := Eq.refl true
private lemma xS1_7 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 7 = true := Eq.refl true
private lemma xS1_8 : xSliceOk xG1 xN1 xR1 19 13 5 7 8 8 = true := Eq.refl true
private lemma xP1_step {wx wy ex ey : ℤ} (hv : xValid wx wy ex ey) :
    xStepOk xP1 xE1 13 5 7 8 wx wy ex ey := by
  refine xStepOk_of_slices (S := 13) (P := 5) (a1 := 7) (a2 := 8) ⟨by omega, by omega, by omega⟩
    xT1_mx xR1_emv (fun u _ => ?_) hv
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xS1_0
  · exact xS1_1
  · exact xS1_2
  · exact xS1_3
  · exact xS1_4
  · exact xS1_5
  · exact xS1_6
  · exact xS1_7
  · exact xS1_8

private def xD2_03 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_04 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_05 : List (List ℕ) := [[], [0, 0, 0, 0, 3], [], [], [0, 0, 2]]
private def xD2_06 : List (List ℕ) := [[], [0, 0, 0, 0, 3], [], [], [0, 0, 2]]
private def xD2_07 : List (List ℕ) := [[], [0, 0, 0, 0, 3], [], [], [0, 0, 2]]
private def xD2_08 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_13 : List (List ℕ) := [[], [], [], [], [0, 2, 2, 5]]
private def xD2_14 : List (List ℕ) := [[], [], [], [0, 0, 0, 0, 3], [0, 2, 5, 5]]
private def xD2_15 : List (List ℕ) :=
  [[0, 0, 0, 0, 3], [0, 0, 0, 3, 8], [0, 0, 0, 3, 8], [0, 0, 0, 0, 3], [0, 2, 5], [0, 0, 2], [],
  [0, 0, 0, 0, 3], [0, 0, 0, 0, 3], [0, 0, 0, 0, 3], [0, 0, 0, 0, 3]]
private def xD2_16 : List (List ℕ) :=
  [[0, 0, 0, 0, 3], [0, 0, 0, 3, 8], [0, 0, 0, 0, 8], [0, 0, 0, 0, 3], [0, 2, 5], [], [],
  [0, 0, 0, 0, 3], [0, 0, 0, 0, 3], [0, 0, 0, 0, 3], [0, 0, 0, 0, 3]]
private def xD2_17 : List (List ℕ) := [[], [0, 0, 0, 0, 8], [0, 0, 0, 0, 5], [], [0, 0, 2]]
private def xD2_18 : List (List ℕ) := [[], [], [0, 0, 0, 0, 5], [], [0, 0, 2]]
private def xD2_22 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 8, 0, 0, 0, 0, 2, 2]]
private def xD2_23 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 2, 2], [], [8, 8, 8, 8, 8, 8, 0, 8, 8, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 10]]
private def xD2_24 : List (List ℕ) :=
  [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 0, 8, 8, 8, 8, 8],
  [7, 8, 8, 8, 16, 8, 10, 2, 2, 2, 2], [10, 12, 15, 16, 0, 0, 0, 7, 7, 7, 7], [7, 7, 8, 8],
  [7, 8, 8, 8, 8, 5, 5, 2, 2, 2, 2], [8, 8, 8, 8, 8, 8, 5, 5, 5, 5, 5],
  [8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]]
private def xD2_25 : List (List ℕ) :=
  [[0, 3, 3, 3, 16, 3], [3, 3, 3, 8, 16, 3, 3, 3, 3, 3, 3], [0, 3, 0, 13, 16, 8],
  [0, 0, 5, 3, 16], [2, 7, 10, 8, 0, 2, 5, 2, 2, 2, 2], [0, 0, 15, 3], [0, 0, 0, 8],
  [0, 0, 0, 3, 13], [0, 0, 0, 3, 16], [0, 0, 0, 3, 16], [0, 0, 0, 3, 16]]
private def xD2_26 : List (List ℕ) :=
  [[0, 0, 0, 0, 8], [0, 0, 0, 5, 13], [0, 0, 0, 0, 16, 5], [0, 0, 2, 0, 8],
  [0, 7, 10, 5, 0, 0, 2], [0, 0, 2], [], [0, 0, 0, 0, 8], [0, 0, 0, 0, 8], [0, 0, 0, 0, 8],
  [0, 0, 0, 0, 8]]
private def xD2_27 : List (List ℕ) := [[], [0, 0, 0, 0, 13], [0, 0, 0, 0, 5], [], [0, 0, 2]]
private def xD2_28 : List (List ℕ) := [[], [], [0, 0, 0, 0, 5], [], [0, 0, 2]]
private def xD2_32 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 0, 5], [], [0, 0, 0, 0, 8, 0, 0, 0, 7, 7, 7]]
private def xD2_36 : List (List ℕ) :=
  [[0, 0, 0, 0, 13], [0, 0, 0, 5, 13], [0, 0, 0, 0, 21, 5], [0, 0, 2, 0, 13],
  [0, 7, 15, 5, 0, 0, 2], [0, 0, 2], [], [0, 0, 0, 0, 13], [0, 0, 0, 0, 13], [0, 0, 0, 0, 13],
  [0, 0, 0, 0, 13]]
private def xD2_37 : List (List ℕ) := [[], [0, 0, 0, 0, 13], [0, 0, 0, 0, 5], [], [0, 0, 2]]
private def xD2_38 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_42 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 0, 10], [], [0, 0, 0, 0, 8, 0, 0, 0, 8, 8, 8]]
private def xD2_46 : List (List ℕ) :=
  [[], [0, 0, 0, 0, 13], [0, 0, 0, 0, 26], [], [0, 7, 15, 0, 0, 0, 2]]
private def xD2_47 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_48 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_52 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8]]
private def xD2_56 : List (List ℕ) := [[], [], [], [], [0, 4, 2]]
private def xD2_57 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_58 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_66 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_67 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD2_68 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xM2 : List (List (List (List ℕ))) :=
  [[[], [], [], xD2_03, xD2_04, xD2_05, xD2_06, xD2_07, xD2_08],
   [[], [], [], xD2_13, xD2_14, xD2_15, xD2_16, xD2_17, xD2_18],
   [[], [], xD2_22, xD2_23, xD2_24, xD2_25, xD2_26, xD2_27, xD2_28],
   [[], [], xD2_32, [], [], [], xD2_36, xD2_37, xD2_38],
   [[], [], xD2_42, [], [], [], xD2_46, xD2_47, xD2_48],
   [[], [], xD2_52, [], [], [], xD2_56, xD2_57, xD2_58],
   [[], [], [], [], [], [], xD2_66, xD2_67, xD2_68]]
private def xG2 : ℕ → ℕ → List (List ℕ) := xGetG xM2
private def xRM2 : List (List ℕ) :=
  [[0, 0, 0, 2, 2, 3, 3, 3, 2],
   [0, 0, 0, 5, 5, 8, 8, 8, 5],
   [0, 0, 8, 10, 16, 16, 16, 13, 5],
   [0, 0, 8, 0, 0, 0, 21, 13, 2],
   [0, 0, 10, 0, 0, 0, 26, 2, 2],
   [0, 0, 8, 0, 0, 0, 4, 2, 2],
   [0, 0, 0, 0, 0, 0, 2, 2, 2]]
private def xN2 : ℕ → ℕ → ℕ := xGet2 xRM2
private def xQ2_03 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_04 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_05 : List (ℕ × ℕ × ℕ) × ℕ := ([(3, 1, 4)], 2)
private def xQ2_06 : List (ℕ × ℕ × ℕ) × ℕ := ([], 3)
private def xQ2_07 : List (ℕ × ℕ × ℕ) × ℕ := ([], 3)
private def xQ2_08 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_13 : List (ℕ × ℕ × ℕ) × ℕ := ([], 5)
private def xQ2_14 : List (ℕ × ℕ × ℕ) × ℕ := ([], 5)
private def xQ2_15 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(8, 2, 4), (8, 1, 4), (5, 4, 2), (3, 10, 4), (3, 9, 4), (3, 8, 4), (3, 7, 4), (3, 3, 4),
  (3, 2, 3), (3, 1, 3), (3, 0, 4), (2, 5, 2), (2, 4, 1)], 0)
private def xQ2_16 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 2, 4), (8, 1, 4), (5, 4, 2)], 3)
private def xQ2_17 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 1, 4), (5, 2, 4), (2, 4, 2)], 0)
private def xQ2_18 : List (ℕ × ℕ × ℕ) × ℕ := ([(5, 2, 4), (2, 4, 2)], 0)
private def xQ2_22 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 4, 4), (2, 4, 10), (2, 4, 9)], 0)
private def xQ2_23 : List (ℕ × ℕ × ℕ) × ℕ := ([(10, 5, 8)], 8)
private def xQ2_24 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(16, 5, 3), (16, 4, 4), (15, 5, 2), (12, 5, 1), (10, 5, 0), (10, 4, 6)], 8)
private def xQ2_25 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(16, 10, 4), (16, 9, 4), (16, 8, 4), (16, 3, 4), (16, 2, 4), (16, 1, 4), (16, 0, 4),
  (15, 5, 2), (13, 7, 4), (13, 2, 3), (10, 4, 2)], 8)
private def xQ2_26 : List (ℕ × ℕ × ℕ) × ℕ := ([(16, 2, 4), (13, 1, 4)], 10)
private def xQ2_27 : List (ℕ × ℕ × ℕ) × ℕ := ([(13, 1, 4), (5, 2, 4), (2, 4, 2)], 0)
private def xQ2_28 : List (ℕ × ℕ × ℕ) × ℕ := ([(5, 2, 4), (2, 4, 2)], 0)
private def xQ2_32 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 4, 4), (7, 4, 10), (7, 4, 9), (7, 4, 8)], 5)
private def xQ2_36 : List (ℕ × ℕ × ℕ) × ℕ := ([(21, 2, 4), (15, 4, 2)], 13)
private def xQ2_37 : List (ℕ × ℕ × ℕ) × ℕ := ([(13, 1, 4), (5, 2, 4), (2, 4, 2)], 0)
private def xQ2_38 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_42 : List (ℕ × ℕ × ℕ) × ℕ := ([(10, 2, 6)], 8)
private def xQ2_46 : List (ℕ × ℕ × ℕ) × ℕ := ([(26, 2, 4), (15, 4, 2)], 13)
private def xQ2_47 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_48 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_52 : List (ℕ × ℕ × ℕ) × ℕ := ([], 8)
private def xQ2_56 : List (ℕ × ℕ × ℕ) × ℕ := ([], 4)
private def xQ2_57 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_58 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 2)], 0)
private def xQ2_66 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ2_67 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ2_68 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xL2 : List (List (List (ℕ × ℕ × ℕ) × ℕ)) :=
  [[([], 0), ([], 0), ([], 0), xQ2_03, xQ2_04, xQ2_05, xQ2_06, xQ2_07, xQ2_08],
   [([], 0), ([], 0), ([], 0), xQ2_13, xQ2_14, xQ2_15, xQ2_16, xQ2_17, xQ2_18],
   [([], 0), ([], 0), xQ2_22, xQ2_23, xQ2_24, xQ2_25, xQ2_26, xQ2_27, xQ2_28],
   [([], 0), ([], 0), xQ2_32, ([], 0), ([], 0), ([], 0), xQ2_36, xQ2_37, xQ2_38],
   [([], 0), ([], 0), xQ2_42, ([], 0), ([], 0), ([], 0), xQ2_46, xQ2_47, xQ2_48],
   [([], 0), ([], 0), xQ2_52, ([], 0), ([], 0), ([], 0), xQ2_56, xQ2_57, xQ2_58],
   [([], 0), ([], 0), ([], 0), ([], 0), ([], 0), ([], 0), xQ2_66, xQ2_67, xQ2_68]]
private def xR2 : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ := xGetR xL2
private def xP2 (wx wy ex ey : ℤ) : ℕ := xLift (fun u v => xGet2 (xG2 u v)) wx wy ex ey
private def xE2 (rx ry fx fy : ℤ) : ℕ := xLiftE (xERowB xR2) 26 rx ry fx fy
private lemma xT2_mx : xChkRM xG2 xN2 26 = true := Eq.refl true
private lemma xR2_emv : xEmvChk xG2 xR2 26 = true := Eq.refl true
private lemma xP2_le (wx wy ex ey : ℤ) : xP2 wx wy ex ey ≤ 26 :=
  le_trans (xLift_le_of xT2_mx wx wy ex ey) (by omega)
private lemma xP2_emv {rx ry fx fy tx ty : ℤ} (hm : xXMv fx fy tx ty) :
    xP2 rx ry tx ty ≤ xE2 rx ry fx fy :=
  xLift_emv_of xT2_mx xR2_emv hm
private lemma xS2_0 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 0 = true := Eq.refl true
private lemma xS2_1 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 1 = true := Eq.refl true
private lemma xS2_2 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 2 = true := Eq.refl true
private lemma xS2_3 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 3 = true := Eq.refl true
private lemma xS2_4 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 4 = true := Eq.refl true
private lemma xS2_5 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 5 = true := Eq.refl true
private lemma xS2_6 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 6 = true := Eq.refl true
private lemma xS2_7 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 7 = true := Eq.refl true
private lemma xS2_8 : xSliceOk xG2 xN2 xR2 26 13 5 8 10 8 = true := Eq.refl true
private lemma xP2_step {wx wy ex ey : ℤ} (hv : xValid wx wy ex ey) :
    xStepOk xP2 xE2 13 5 8 10 wx wy ex ey := by
  refine xStepOk_of_slices (S := 13) (P := 5) (a1 := 8) (a2 := 10) ⟨by omega, by omega, by omega⟩
    xT2_mx xR2_emv (fun u _ => ?_) hv
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xS2_0
  · exact xS2_1
  · exact xS2_2
  · exact xS2_3
  · exact xS2_4
  · exact xS2_5
  · exact xS2_6
  · exact xS2_7
  · exact xS2_8

private def xD3_13 : List (List ℕ) := [[], [], [], [], [1, 1, 4, 4]]
private def xD3_14 : List (List ℕ) := [[], [], [], [], [1, 1, 4, 4]]
private def xD3_15 : List (List ℕ) := [[], [0, 0, 0, 0, 2], [0, 0, 0, 0, 2], [], [1, 1, 5]]
private def xD3_16 : List (List ℕ) := [[], [], [0, 0, 0, 0, 2], [], [1, 0, 5]]
private def xD3_17 : List (List ℕ) := [[], [], [], [], [0, 0, 5]]
private def xD3_18 : List (List ℕ) := [[], [], [], [], [0, 0, 5]]
private def xD3_21 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2]]
private def xD3_22 : List (List ℕ) :=
  [[], [], [0, 0, 0, 0, 0, 0, 2], [], [0, 0, 0, 0, 8, 0, 0, 0, 2, 6, 4]]
private def xD3_23 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 5, 3], [0, 0, 0, 0, 0, 6, 6, 5],
  [0, 0, 0, 0, 0, 0, 5, 0, 4], [6, 6, 6, 6, 8, 6, 0, 6, 8, 6, 6], [0, 0, 0, 0, 0, 0, 0, 0, 12],
  [], [0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 5]]
private def xD3_24 : List (List ℕ) :=
  [[4, 4, 4, 4, 4, 6, 6, 4, 4, 6, 4], [4, 4, 4, 4, 4, 6, 6, 4, 4, 6, 4],
  [4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 6, 4, 0, 6, 6, 6, 6, 6],
  [6, 6, 6, 6, 14, 6, 12, 1, 1, 1, 1], [13, 13, 14, 14, 0, 0, 0, 11, 11, 11, 11], [4, 4, 4, 4],
  [4, 4, 4, 4, 4, 6, 3, 3, 3, 3, 3], [4, 4, 4, 4, 4, 6, 6, 4, 4, 6, 4],
  [4, 4, 4, 4, 4, 6, 6, 4, 4, 6, 4], [4, 4, 4, 4, 4, 6, 6, 4, 4, 6, 4]]
private def xD3_25 : List (List ℕ) :=
  [[0, 1, 1, 1, 12, 1], [1, 1, 1, 6, 12, 1, 1, 1, 1, 1, 1], [0, 1, 0, 12, 12, 4],
  [0, 0, 4, 1, 12], [3, 7, 7, 4, 0, 1, 6, 1, 1, 1, 1], [0, 0, 14, 1], [0, 0, 0, 4],
  [0, 0, 0, 1, 9], [0, 0, 0, 1, 12], [0, 0, 0, 1, 12], [0, 0, 0, 1, 12]]
private def xD3_26 : List (List ℕ) :=
  [[0, 0, 0, 0, 4], [0, 0, 0, 4, 10], [0, 0, 0, 0, 10, 1], [0, 0, 0, 0, 4],
  [3, 7, 6, 1, 0, 0, 6], [], [], [0, 0, 0, 0, 4], [0, 0, 0, 0, 4], [0, 0, 0, 0, 4],
  [0, 0, 0, 0, 4]]
private def xD3_27 : List (List ℕ) := [[], [0, 0, 0, 0, 7], [], [], [0, 0, 6]]
private def xD3_28 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xD3_31 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2]]
private def xD3_32 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 4, 2], [0, 0, 0, 0, 0, 0, 12],
  [0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 8, 0, 0, 0, 8, 6, 4], [], [], [0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 4]]
private def xD3_36 : List (List ℕ) :=
  [[0, 0, 0, 0, 11], [0, 0, 0, 5, 11], [0, 0, 0, 0, 19, 3], [0, 0, 0, 0, 11],
  [3, 9, 13, 3, 0, 0, 6], [], [], [0, 0, 0, 0, 11], [0, 0, 0, 0, 11], [0, 0, 0, 0, 11],
  [0, 0, 0, 0, 11]]
private def xD3_37 : List (List ℕ) := [[], [0, 0, 0, 0, 9], [], [], [0, 0, 6]]
private def xD3_38 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xD3_41 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2]]
private def xD3_42 : List (List ℕ) :=
  [[], [0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 19], [], [0, 0, 0, 0, 8, 0, 0, 0, 8, 6, 4]]
private def xD3_46 : List (List ℕ) :=
  [[], [0, 0, 0, 0, 11], [0, 0, 0, 0, 26], [], [3, 9, 15, 0, 0, 0, 6]]
private def xD3_47 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xD3_48 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xD3_51 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2]]
private def xD3_52 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 4]]
private def xD3_56 : List (List ℕ) := [[], [], [], [], [3, 9, 6]]
private def xD3_57 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xD3_58 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xD3_66 : List (List ℕ) := [[], [], [], [], [1, 0, 6]]
private def xD3_67 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xD3_68 : List (List ℕ) := [[], [], [], [], [0, 0, 6]]
private def xM3 : List (List (List (List ℕ))) :=
  [[],
   [[], [], [], xD3_13, xD3_14, xD3_15, xD3_16, xD3_17, xD3_18],
   [[], xD3_21, xD3_22, xD3_23, xD3_24, xD3_25, xD3_26, xD3_27, xD3_28],
   [[], xD3_31, xD3_32, [], [], [], xD3_36, xD3_37, xD3_38],
   [[], xD3_41, xD3_42, [], [], [], xD3_46, xD3_47, xD3_48],
   [[], xD3_51, xD3_52, [], [], [], xD3_56, xD3_57, xD3_58],
   [[], [], [], [], [], [], xD3_66, xD3_67, xD3_68]]
private def xG3 : ℕ → ℕ → List (List ℕ) := xGetG xM3
private def xRM3 : List (List ℕ) :=
  [[],
   [0, 0, 0, 4, 4, 5, 5, 5, 5],
   [0, 2, 8, 12, 14, 14, 10, 7, 6],
   [0, 2, 12, 0, 0, 0, 19, 9, 6],
   [0, 2, 19, 0, 0, 0, 26, 6, 6],
   [0, 2, 8, 0, 0, 0, 9, 6, 6],
   [0, 0, 0, 0, 0, 0, 6, 6, 6]]
private def xN3 : ℕ → ℕ → ℕ := xGet2 xRM3
private def xQ3_13 : List (ℕ × ℕ × ℕ) × ℕ := ([], 4)
private def xQ3_14 : List (ℕ × ℕ × ℕ) × ℕ := ([], 4)
private def xQ3_15 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(5, 4, 2), (2, 2, 4), (2, 1, 4), (1, 4, 1), (1, 4, 0)], 0)
private def xQ3_16 : List (ℕ × ℕ × ℕ) × ℕ := ([(5, 4, 2), (2, 2, 4), (1, 4, 0)], 0)
private def xQ3_17 : List (ℕ × ℕ × ℕ) × ℕ := ([(5, 4, 2)], 0)
private def xQ3_18 : List (ℕ × ℕ × ℕ) × ℕ := ([(5, 4, 2)], 0)
private def xQ3_21 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 8)], 0)
private def xQ3_22 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 4, 4), (6, 4, 9), (4, 4, 10)], 2)
private def xQ3_23 : List (ℕ × ℕ × ℕ) × ℕ := ([(12, 5, 8), (8, 4, 8), (8, 4, 4)], 6)
private def xQ3_24 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(14, 5, 3), (14, 5, 2), (14, 4, 4), (13, 5, 1), (13, 5, 0), (12, 4, 6)], 11)
private def xQ3_25 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(14, 5, 2), (12, 10, 4), (12, 9, 4), (12, 8, 4), (12, 3, 4), (12, 2, 4), (12, 2, 3),
  (12, 1, 4), (12, 0, 4), (9, 7, 4), (7, 4, 2), (7, 4, 1)], 6)
private def xQ3_26 : List (ℕ × ℕ × ℕ) × ℕ := ([(10, 2, 4), (10, 1, 4)], 7)
private def xQ3_27 : List (ℕ × ℕ × ℕ) × ℕ := ([(7, 1, 4), (6, 4, 2)], 0)
private def xQ3_28 : List (ℕ × ℕ × ℕ) × ℕ := ([(6, 4, 2)], 0)
private def xQ3_31 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 8)], 0)
private def xQ3_32 : List (ℕ × ℕ × ℕ) × ℕ := ([(12, 2, 6), (8, 4, 8), (8, 4, 4)], 6)
private def xQ3_36 : List (ℕ × ℕ × ℕ) × ℕ := ([(19, 2, 4), (13, 4, 2)], 11)
private def xQ3_37 : List (ℕ × ℕ × ℕ) × ℕ := ([(9, 1, 4), (6, 4, 2)], 0)
private def xQ3_38 : List (ℕ × ℕ × ℕ) × ℕ := ([(6, 4, 2)], 0)
private def xQ3_41 : List (ℕ × ℕ × ℕ) × ℕ := ([(2, 4, 8)], 0)
private def xQ3_42 : List (ℕ × ℕ × ℕ) × ℕ := ([(19, 2, 6)], 8)
private def xQ3_46 : List (ℕ × ℕ × ℕ) × ℕ := ([(26, 2, 4), (15, 4, 2)], 11)
private def xQ3_47 : List (ℕ × ℕ × ℕ) × ℕ := ([(6, 4, 2)], 0)
private def xQ3_48 : List (ℕ × ℕ × ℕ) × ℕ := ([(6, 4, 2)], 0)
private def xQ3_51 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ3_52 : List (ℕ × ℕ × ℕ) × ℕ := ([], 8)
private def xQ3_56 : List (ℕ × ℕ × ℕ) × ℕ := ([], 9)
private def xQ3_57 : List (ℕ × ℕ × ℕ) × ℕ := ([(6, 4, 2)], 0)
private def xQ3_58 : List (ℕ × ℕ × ℕ) × ℕ := ([(6, 4, 2)], 0)
private def xQ3_66 : List (ℕ × ℕ × ℕ) × ℕ := ([], 6)
private def xQ3_67 : List (ℕ × ℕ × ℕ) × ℕ := ([], 6)
private def xQ3_68 : List (ℕ × ℕ × ℕ) × ℕ := ([], 6)
private def xL3 : List (List (List (ℕ × ℕ × ℕ) × ℕ)) :=
  [[],
   [([], 0), ([], 0), ([], 0), xQ3_13, xQ3_14, xQ3_15, xQ3_16, xQ3_17, xQ3_18],
   [([], 0), xQ3_21, xQ3_22, xQ3_23, xQ3_24, xQ3_25, xQ3_26, xQ3_27, xQ3_28],
   [([], 0), xQ3_31, xQ3_32, ([], 0), ([], 0), ([], 0), xQ3_36, xQ3_37, xQ3_38],
   [([], 0), xQ3_41, xQ3_42, ([], 0), ([], 0), ([], 0), xQ3_46, xQ3_47, xQ3_48],
   [([], 0), xQ3_51, xQ3_52, ([], 0), ([], 0), ([], 0), xQ3_56, xQ3_57, xQ3_58],
   [([], 0), ([], 0), ([], 0), ([], 0), ([], 0), ([], 0), xQ3_66, xQ3_67, xQ3_68]]
private def xR3 : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ := xGetR xL3
private def xP3 (wx wy ex ey : ℤ) : ℕ := xLift (fun u v => xGet2 (xG3 u v)) wx wy ex ey
private def xE3 (rx ry fx fy : ℤ) : ℕ := xLiftE (xERowB xR3) 26 rx ry fx fy
private lemma xT3_mx : xChkRM xG3 xN3 26 = true := Eq.refl true
private lemma xR3_emv : xEmvChk xG3 xR3 26 = true := Eq.refl true
private lemma xP3_le (wx wy ex ey : ℤ) : xP3 wx wy ex ey ≤ 26 :=
  le_trans (xLift_le_of xT3_mx wx wy ex ey) (by omega)
private lemma xP3_emv {rx ry fx fy tx ty : ℤ} (hm : xXMv fx fy tx ty) :
    xP3 rx ry tx ty ≤ xE3 rx ry fx fy :=
  xLift_emv_of xT3_mx xR3_emv hm
private lemma xS3_0 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 0 = true := Eq.refl true
private lemma xS3_1 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 1 = true := Eq.refl true
private lemma xS3_2 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 2 = true := Eq.refl true
private lemma xS3_3 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 3 = true := Eq.refl true
private lemma xS3_4 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 4 = true := Eq.refl true
private lemma xS3_5 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 5 = true := Eq.refl true
private lemma xS3_6 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 6 = true := Eq.refl true
private lemma xS3_7 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 7 = true := Eq.refl true
private lemma xS3_8 : xSliceOk xG3 xN3 xR3 26 13 5 10 12 8 = true := Eq.refl true
private lemma xP3_step {wx wy ex ey : ℤ} (hv : xValid wx wy ex ey) :
    xStepOk xP3 xE3 13 5 10 12 wx wy ex ey := by
  refine xStepOk_of_slices (S := 13) (P := 5) (a1 := 10) (a2 := 12) ⟨by omega, by omega, by omega⟩
    xT3_mx xR3_emv (fun u _ => ?_) hv
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xS3_0
  · exact xS3_1
  · exact xS3_2
  · exact xS3_3
  · exact xS3_4
  · exact xS3_5
  · exact xS3_6
  · exact xS3_7
  · exact xS3_8

private def xD4_21 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 3]]
private def xD4_22 : List (List ℕ) :=
  [[], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 2], [], [0, 0, 0, 0, 8, 0, 0, 0, 3, 4]]
private def xD4_23 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 0, 6, 2], [0, 0, 0, 0, 0, 4, 6, 6],
  [0, 0, 0, 0, 0, 0, 6], [4, 4, 4, 4, 8, 4, 0, 4, 7, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 12], [],
  [0, 0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 0, 6]]
private def xD4_24 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 3, 3, 2, 2, 3, 2], [2, 2, 2, 2, 2, 3, 3, 2, 2, 3, 2],
  [2, 2, 2, 2, 4, 3, 3, 3, 3, 3, 3], [2, 2, 2, 4, 2, 0, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 12, 6, 11, 3, 3, 3, 3], [12, 12, 12, 12, 0, 0, 0, 11, 11, 11, 11], [],
  [2, 2, 2, 2, 2, 8, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 3, 3, 2, 2, 3, 2],
  [2, 2, 2, 2, 2, 3, 3, 2, 2, 3, 2], [2, 2, 2, 2, 2, 3, 3, 2, 2, 3, 2]]
private def xD4_25 : List (List ℕ) :=
  [[0, 0, 0, 0, 8], [0, 0, 0, 3, 8], [0, 0, 0, 8, 8, 3], [0, 0, 0, 0, 8],
  [3, 3, 8, 3, 0, 3, 8, 3, 3, 3, 3], [0, 0, 12], [], [0, 0, 0, 0, 8], [0, 0, 0, 0, 8],
  [0, 0, 0, 0, 8], [0, 0, 0, 0, 8]]
private def xD4_26 : List (List ℕ) :=
  [[], [0, 0, 0, 0, 4], [0, 0, 0, 0, 4], [], [1, 3, 4, 0, 0, 0, 8]]
private def xD4_27 : List (List ℕ) := [[], [], [], [], [0, 0, 4]]
private def xD4_28 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD4_31 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 3]]
private def xD4_32 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 5, 1], [0, 0, 0, 0, 0, 0, 14],
  [0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 8, 0, 0, 0, 8, 4], [], [], [0, 0, 0, 0, 0, 0, 5],
  [0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 5]]
private def xD4_36 : List (List ℕ) :=
  [[0, 0, 0, 0, 7], [0, 0, 0, 2, 7], [0, 0, 0, 0, 16], [0, 0, 0, 0, 7], [1, 6, 8, 0, 0, 0, 8],
  [], [], [0, 0, 0, 0, 7], [0, 0, 0, 0, 7], [0, 0, 0, 0, 7], [0, 0, 0, 0, 7]]
private def xD4_37 : List (List ℕ) := [[], [0, 0, 0, 0, 3], [], [], [0, 2, 4]]
private def xD4_38 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD4_41 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 3]]
private def xD4_42 : List (List ℕ) :=
  [[], [0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 22], [], [0, 0, 0, 0, 8, 0, 0, 0, 8, 4]]
private def xD4_46 : List (List ℕ) :=
  [[], [0, 0, 0, 0, 7], [0, 0, 0, 0, 24], [], [2, 6, 11, 2, 0, 0, 8, 2, 2, 2, 2]]
private def xD4_47 : List (List ℕ) := [[], [], [], [], [0, 2, 7]]
private def xD4_48 : List (List ℕ) := [[], [], [], [], [0, 2, 3]]
private def xD4_51 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 3]]
private def xD4_52 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 8, 4]]
private def xD4_56 : List (List ℕ) := [[], [], [], [], [1, 6, 10, 1, 0, 0, 0, 1, 1, 1, 1]]
private def xD4_57 : List (List ℕ) := [[], [], [], [], [0, 2, 6]]
private def xD4_58 : List (List ℕ) := [[], [], [], [], [0, 2, 2]]
private def xD4_66 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD4_67 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xD4_68 : List (List ℕ) := [[], [], [], [], [0, 0, 2]]
private def xM4 : List (List (List (List ℕ))) :=
  [[],
   [],
   [[], xD4_21, xD4_22, xD4_23, xD4_24, xD4_25, xD4_26, xD4_27, xD4_28],
   [[], xD4_31, xD4_32, [], [], [], xD4_36, xD4_37, xD4_38],
   [[], xD4_41, xD4_42, [], [], [], xD4_46, xD4_47, xD4_48],
   [[], xD4_51, xD4_52, [], [], [], xD4_56, xD4_57, xD4_58],
   [[], [], [], [], [], [], xD4_66, xD4_67, xD4_68]]
private def xG4 : ℕ → ℕ → List (List ℕ) := xGetG xM4
private def xRM4 : List (List ℕ) :=
  [[],
   [],
   [0, 3, 8, 12, 12, 12, 8, 4, 2],
   [0, 3, 14, 0, 0, 0, 16, 4, 2],
   [0, 3, 22, 0, 0, 0, 24, 7, 3],
   [0, 3, 8, 0, 0, 0, 10, 6, 2],
   [0, 0, 0, 0, 0, 0, 2, 2, 2]]
private def xN4 : ℕ → ℕ → ℕ := xGet2 xRM4
private def xQ4_21 : List (ℕ × ℕ × ℕ) × ℕ := ([(3, 4, 8)], 0)
private def xQ4_22 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 4, 4)], 4)
private def xQ4_23 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(12, 5, 8), (8, 4, 4), (7, 4, 8), (6, 10, 6), (6, 9, 6), (6, 8, 6), (6, 7, 6), (6, 3, 6),
  (6, 2, 7), (6, 2, 6), (6, 1, 6), (6, 0, 6)], 4)
private def xQ4_24 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(12, 5, 3), (12, 5, 2), (12, 5, 1), (12, 5, 0), (12, 4, 4)], 11)
private def xQ4_25 : List (ℕ × ℕ × ℕ) × ℕ :=
  ([(12, 5, 2), (8, 10, 4), (8, 9, 4), (8, 8, 4), (8, 7, 4), (8, 4, 6), (8, 4, 2), (8, 3, 4),
  (8, 2, 4), (8, 2, 3), (8, 1, 4), (8, 0, 4)], 3)
private def xQ4_26 : List (ℕ × ℕ × ℕ) × ℕ := ([(8, 4, 6)], 4)
private def xQ4_27 : List (ℕ × ℕ × ℕ) × ℕ := ([(4, 4, 2)], 0)
private def xQ4_28 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ4_31 : List (ℕ × ℕ × ℕ) × ℕ := ([(3, 4, 8)], 0)
private def xQ4_32 : List (ℕ × ℕ × ℕ) × ℕ := ([(14, 2, 6), (8, 4, 8), (8, 4, 4)], 5)
private def xQ4_36 : List (ℕ × ℕ × ℕ) × ℕ := ([(16, 2, 4), (8, 4, 6), (8, 4, 2)], 7)
private def xQ4_37 : List (ℕ × ℕ × ℕ) × ℕ := ([(4, 4, 2), (3, 1, 4), (2, 4, 1)], 0)
private def xQ4_38 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ4_41 : List (ℕ × ℕ × ℕ) × ℕ := ([(3, 4, 8)], 0)
private def xQ4_42 : List (ℕ × ℕ × ℕ) × ℕ := ([(22, 2, 6)], 8)
private def xQ4_46 : List (ℕ × ℕ × ℕ) × ℕ := ([(24, 2, 4)], 11)
private def xQ4_47 : List (ℕ × ℕ × ℕ) × ℕ := ([(7, 4, 2)], 2)
private def xQ4_48 : List (ℕ × ℕ × ℕ) × ℕ := ([], 3)
private def xQ4_51 : List (ℕ × ℕ × ℕ) × ℕ := ([], 3)
private def xQ4_52 : List (ℕ × ℕ × ℕ) × ℕ := ([], 8)
private def xQ4_56 : List (ℕ × ℕ × ℕ) × ℕ := ([], 10)
private def xQ4_57 : List (ℕ × ℕ × ℕ) × ℕ := ([(6, 4, 2)], 2)
private def xQ4_58 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ4_66 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ4_67 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xQ4_68 : List (ℕ × ℕ × ℕ) × ℕ := ([], 2)
private def xL4 : List (List (List (ℕ × ℕ × ℕ) × ℕ)) :=
  [[],
   [],
   [([], 0), xQ4_21, xQ4_22, xQ4_23, xQ4_24, xQ4_25, xQ4_26, xQ4_27, xQ4_28],
   [([], 0), xQ4_31, xQ4_32, ([], 0), ([], 0), ([], 0), xQ4_36, xQ4_37, xQ4_38],
   [([], 0), xQ4_41, xQ4_42, ([], 0), ([], 0), ([], 0), xQ4_46, xQ4_47, xQ4_48],
   [([], 0), xQ4_51, xQ4_52, ([], 0), ([], 0), ([], 0), xQ4_56, xQ4_57, xQ4_58],
   [([], 0), ([], 0), ([], 0), ([], 0), ([], 0), ([], 0), xQ4_66, xQ4_67, xQ4_68]]
private def xR4 : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ := xGetR xL4
private def xP4 (wx wy ex ey : ℤ) : ℕ := xLift (fun u v => xGet2 (xG4 u v)) wx wy ex ey
private def xE4 (rx ry fx fy : ℤ) : ℕ := xLiftE (xERowB xR4) 24 rx ry fx fy
private lemma xT4_mx : xChkRM xG4 xN4 24 = true := Eq.refl true
private lemma xR4_emv : xEmvChk xG4 xR4 24 = true := Eq.refl true
private lemma xP4_le (wx wy ex ey : ℤ) : xP4 wx wy ex ey ≤ 26 :=
  le_trans (xLift_le_of xT4_mx wx wy ex ey) (by omega)
private lemma xP4_emv {rx ry fx fy tx ty : ℤ} (hm : xXMv fx fy tx ty) :
    xP4 rx ry tx ty ≤ xE4 rx ry fx fy :=
  xLift_emv_of xT4_mx xR4_emv hm
private lemma xS4_0 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 0 = true := Eq.refl true
private lemma xS4_1 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 1 = true := Eq.refl true
private lemma xS4_2 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 2 = true := Eq.refl true
private lemma xS4_3 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 3 = true := Eq.refl true
private lemma xS4_4 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 4 = true := Eq.refl true
private lemma xS4_5 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 5 = true := Eq.refl true
private lemma xS4_6 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 6 = true := Eq.refl true
private lemma xS4_7 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 7 = true := Eq.refl true
private lemma xS4_8 : xSliceOk xG4 xN4 xR4 24 13 5 12 13 8 = true := Eq.refl true
private lemma xP4_step {wx wy ex ey : ℤ} (hv : xValid wx wy ex ey) :
    xStepOk xP4 xE4 13 5 12 13 wx wy ex ey := by
  refine xStepOk_of_slices (S := 13) (P := 5) (a1 := 12) (a2 := 13) ⟨by omega, by omega, by omega⟩
    xT4_mx xR4_emv (fun u _ => ?_) hv
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xS4_0
  · exact xS4_1
  · exact xS4_2
  · exact xS4_3
  · exact xS4_4
  · exact xS4_5
  · exact xS4_6
  · exact xS4_7
  · exact xS4_8
/-! ## Section 6: Stage-2 drift bound, rendezvous cancellation, and disproof of A225554 -/

private lemma xCost_convex {S P a1 a2 dx dy : ℤ} {α : ℝ}
    (hS : (0 : ℝ) < (S : ℝ)) (ha : a1 < a2)
    (h1 : (a1 : ℝ) / (S : ℝ) ≤ α) (h2 : α ≤ (a2 : ℝ) / (S : ℝ)) :
    (S : ℝ) * (α * (dx : ℝ) + (1 - α) * (dy : ℝ)) - (P : ℝ) ≤
      (xCost S P a1 a2 dx dy : ℝ) := by
  have hS1 : (a1 : ℝ) ≤ (S : ℝ) * α := by
    have := mul_le_mul_of_nonneg_left h1 hS.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hS)] at this
  have hS2 : (S : ℝ) * α ≤ (a2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2 hS.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hS)] at this
  have hda : (0 : ℝ) < (a2 : ℝ) - (a1 : ℝ) := by
    have : (a1 : ℝ) < (a2 : ℝ) := by exact_mod_cast ha
    linarith
  set t : ℝ := ((S : ℝ) * α - (a1 : ℝ)) / ((a2 : ℝ) - (a1 : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hda.le
  have ht1 : t ≤ 1 := (div_le_one hda).mpr (by linarith)
  set v1 : ℝ := (a1 : ℝ) * (dx : ℝ) + ((S : ℝ) - (a1 : ℝ)) * (dy : ℝ) - (P : ℝ)
  set v2 : ℝ := (a2 : ℝ) * (dx : ℝ) + ((S : ℝ) - (a2 : ℝ)) * (dy : ℝ) - (P : ℝ)
  set vm : ℝ := (xCost S P a1 a2 dx dy : ℝ)
  have hm1 : v1 ≤ vm := by
    have : a1 * dx + (S - a1) * dy - P ≤ xCost S P a1 a2 dx dy := by
      unfold xCost; split_ifs <;> omega
    have hle : ((a1 * dx + (S - a1) * dy - P : ℤ) : ℝ) ≤ vm := Int.cast_le.mpr this
    push_cast at hle; exact hle
  have hm2 : v2 ≤ vm := by
    have : a2 * dx + (S - a2) * dy - P ≤ xCost S P a1 a2 dx dy := by
      unfold xCost; split_ifs <;> omega
    have hle : ((a2 * dx + (S - a2) * dy - P : ℤ) : ℝ) ≤ vm := Int.cast_le.mpr this
    push_cast at hle; exact hle
  have hid : (S : ℝ) * (α * (dx : ℝ) + (1 - α) * (dy : ℝ)) - (P : ℝ) =
      (1 - t) * v1 + t * v2 := by
    have htm : t * ((a2 : ℝ) - (a1 : ℝ)) = (S : ℝ) * α - (a1 : ℝ) :=
      div_mul_cancel₀ _ (ne_of_gt hda)
    dsimp only [v1, v2]; nlinarith
  rw [hid]; nlinarith

private lemma exists_stage2_cert (α : ℝ) (h1 : 1 / 2 ≤ α) (h2 : α ≤ 1) :
    ∃ (g eB : ℤ → ℤ → ℤ → ℤ → ℕ) (S P a1 a2 : ℤ),
      0 < S ∧ a1 < a2 ∧ 13 * P = 5 * S ∧
      (a1 : ℝ) / (S : ℝ) ≤ α ∧ α ≤ (a2 : ℝ) / (S : ℝ) ∧
      (∀ wx wy ex ey, g wx wy ex ey ≤ (2 * S).toNat) ∧
      (∀ rx ry fx fy tx ty, xXMv fx fy tx ty → g rx ry tx ty ≤ eB rx ry fx fy) ∧
      (∀ wx wy ex ey, xValid wx wy ex ey → xStepOk g eB S P a1 a2 wx wy ex ey) := by
  by_cases c0 : α ≤ 14 / 26
  · exact ⟨xP0, xE0, 26, 10, 13, 14, by omega, by omega, by omega,
      by norm_num; linarith, by norm_num; linarith, xP0_le,
      fun _ _ _ _ _ _ => xP0_emv, fun _ _ _ _ => xP0_step⟩
  · by_cases c1 : α ≤ 8 / 13
    · exact ⟨xP1, xE1, 13, 5, 7, 8, by omega, by omega, by omega,
        by norm_num; linarith, by norm_num; linarith, xP1_le,
        fun _ _ _ _ _ _ => xP1_emv, fun _ _ _ _ => xP1_step⟩
    · by_cases c2 : α ≤ 10 / 13
      · exact ⟨xP2, xE2, 13, 5, 8, 10, by omega, by omega, by omega,
          by norm_num; linarith, by norm_num; linarith, xP2_le,
          fun _ _ _ _ _ _ => xP2_emv, fun _ _ _ _ => xP2_step⟩
      · by_cases c3 : α ≤ 12 / 13
        · exact ⟨xP3, xE3, 13, 5, 10, 12, by omega, by omega, by omega,
            by norm_num; linarith, by norm_num; linarith, xP3_le,
            fun _ _ _ _ _ _ => xP3_emv, fun _ _ _ _ => xP3_step⟩
        · exact ⟨xP4, xE4, 13, 5, 12, 13, by omega, by omega, by omega,
            by norm_num; linarith, by norm_num; linarith, xP4_le,
            fun _ _ _ _ _ _ => xP4_emv, fun _ _ _ _ => xP4_step⟩

private def s2Inside (n : ℕ) (p : Position n) : Prop :=
  ((p.blackKing.1 : ℤ) - (n / 2 : ℕ)).natAbs + 2 ≤ n / 2 ∧
    ((p.blackKing.2 : ℤ) - (n / 2 : ℕ)).natAbs + 2 ≤ n / 2

private def qPotVal {n : ℕ} (g : ℤ → ℤ → ℤ → ℤ → ℕ) (σ : Oct) (q : Position n) : ℕ :=
  match q.empress with
  | none => 0
  | some eq =>
    let wx := octX σ ((q.whiteKing.1 : ℤ) - q.blackKing.1) ((q.whiteKing.2 : ℤ) - q.blackKing.2)
    let wy := octY σ ((q.whiteKing.1 : ℤ) - q.blackKing.1) ((q.whiteKing.2 : ℤ) - q.blackKing.2)
    let ex := octX σ ((eq.1 : ℤ) - q.blackKing.1) ((eq.2 : ℤ) - q.blackKing.2)
    let ey := octY σ ((eq.1 : ℤ) - q.blackKing.1) ((eq.2 : ℤ) - q.blackKing.2)
    g (xCl 4 wx) (xCl 4 wy) (xCl 5 ex) (xCl 5 ey)

private lemma s2_one_step_algebra {u1 u2 s α : ℝ} {S P a1 a2 dx1 dy1 : ℤ} {T1 T0 : ℕ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hSr : (0 : ℝ) < (S : ℝ)) (ha : a1 < a2)
    (hPS : 13 * P = 5 * S) (ha1 : (a1 : ℝ) / (S : ℝ) ≤ α) (ha2 : α ≤ (a2 : ℝ) / (S : ℝ))
    (hdot1 : u1 + u2 = s * (α * (dx1 : ℝ) + (1 - α) * (dy1 : ℝ)))
    (hcost : xCost S P a1 a2 dx1 dy1 + (T1 : ℤ) ≤ (T0 : ℤ)) :
    u1 + u2 + (s / (S : ℝ)) * (T1 : ℝ) ≤ 5 / 13 + (s / (S : ℝ)) * (T0 : ℝ) := by
  have hcv := xCost_convex (P := P) hSr ha ha1 ha2 (dx := dx1) (dy := dy1)
  have hcr : (xCost S P a1 a2 dx1 dy1 : ℝ) + (T1 : ℝ) ≤ (T0 : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).mpr hcost; push_cast at h1; exact h1
  have hPSr : (P : ℝ) / (S : ℝ) = 5 / 13 := by
    have h1 : (13 : ℝ) * (P : ℝ) = 5 * (S : ℝ) := by exact_mod_cast hPS
    rw [div_eq_div_iff (ne_of_gt hSr) (by norm_num)]; linarith
  have hmul := mul_le_mul_of_nonneg_left (show
    (S : ℝ) * (α * (dx1 : ℝ) + (1 - α) * (dy1 : ℝ)) - (P : ℝ) + (T1 : ℝ) ≤ (T0 : ℝ)
    by linarith) (div_nonneg hs0.le hSr.le)
  have hsS : (s / (S : ℝ)) * (S : ℝ) = s := div_mul_cancel₀ s (ne_of_gt hSr)
  have hsimp : (s / (S : ℝ)) *
      ((S : ℝ) * (α * (dx1 : ℝ) + (1 - α) * (dy1 : ℝ)) - (P : ℝ) + (T1 : ℝ)) =
      s * (α * (dx1 : ℝ) + (1 - α) * (dy1 : ℝ)) - s * (5 / 13) +
        (s / (S : ℝ)) * (T1 : ℝ) := by
    calc (s / (S : ℝ)) *
          ((S : ℝ) * (α * (dx1 : ℝ) + (1 - α) * (dy1 : ℝ)) - (P : ℝ) + (T1 : ℝ))
        = ((s / (S : ℝ)) * (S : ℝ)) * (α * (dx1 : ℝ) + (1 - α) * (dy1 : ℝ)) -
            s * ((P : ℝ) / (S : ℝ)) + (s / (S : ℝ)) * (T1 : ℝ) := by ring
      _ = s * (α * (dx1 : ℝ) + (1 - α) * (dy1 : ℝ)) - s * (5 / 13) +
            (s / (S : ℝ)) * (T1 : ℝ) := by rw [hsS, hPSr]
  rw [hdot1]; rw [hsimp] at hmul; linarith

private lemma s2_cert_aux {n : ℕ} {u1 u2 s α : ℝ} {σ : Oct}
    {g eB : ℤ → ℤ → ℤ → ℤ → ℕ} {S P a1 a2 : ℤ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hS : 0 < S) (ha : a1 < a2) (hPS : 13 * P = 5 * S)
    (ha1 : (a1 : ℝ) / (S : ℝ) ≤ α) (ha2 : α ≤ (a2 : ℝ) / (S : ℝ))
    (hdot : ∀ dx dy : ℤ, u1 * (dx : ℝ) + u2 * (dy : ℝ) =
      s * (α * (octX σ dx dy : ℝ) + (1 - α) * (octY σ dx dy : ℝ)))
    (hemv : ∀ rx ry fx fy tx ty, xXMv fx fy tx ty → g rx ry tx ty ≤ eB rx ry fx fy)
    (hstep : ∀ wx wy ex ey, xValid wx wy ex ey → xStepOk g eB S P a1 a2 wx wy ex ey) :
    ∀ (rem m T0 : ℕ) (p : Position n) (e : Square n),
      p.legal → p.empress = some e → ¬ p.blackInCheck → whiteMatesWithin m p →
      (∀ q : Position n, whiteMove p q → qPotVal g σ q ≤ T0) →
      ∃ (k : ℕ) (p1 : Position n) (e1 : Square n),
        k ≤ rem ∧ k ≤ m ∧ p1.legal ∧ p1.empress = some e1 ∧ ¬ p1.blackInCheck ∧
        whiteMatesWithin (m - k) p1 ∧
        ((p1.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ k ∧
        ((p1.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ k ∧
        u1 * ((p1.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ) +
          u2 * ((p1.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ) ≤
          (5 / 13 : ℝ) * (k : ℝ) + (s / (S : ℝ)) * (T0 : ℝ) ∧
        (k = rem ∨ ¬ s2Inside n p1)
  | 0, m, T0, p, e, hleg, he, hnc, hwin, _ => by
    have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    refine ⟨0, p, e, le_rfl, Nat.zero_le _, hleg, he, hnc, hwin,
      by simp, by simp, ?_, Or.inl rfl⟩
    simp only [sub_self, mul_zero, add_zero, Nat.cast_zero, zero_add]
    exact mul_nonneg (div_nonneg hs0.le hSr.le) (Nat.cast_nonneg _)
  | rem + 1, m, T0, p, e, hleg, he, hnc, hwin, hwbd => by
    have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    by_cases hins : s2Inside n p
    · rcases m with _ | m0
      · exact False.elim hwin
      obtain ⟨q, hwm, hpost⟩ := hwin
      have hqT0 : qPotVal g σ q ≤ T0 := hwbd q hwm
      obtain ⟨hql, hqbk, hchoice⟩ := hwm
      have hint := interior_of_center_rad p hins
      have hqncm : ¬ checkmate q := by
        apply not_checkmate_interior hql <;> rw [hqbk] <;> omega
      have hall : ∀ r, blackMove q r → whiteMatesWithin m0 r :=
        (hpost.resolve_left hqncm).2
      have hqex : ∃ eq : Square n, q.empress = some eq := by
        rcases hchoice with ⟨_, hqe⟩ | ⟨_, _, eq, _, hqe, _⟩
        · exact ⟨e, hqe.trans he⟩
        · exact ⟨eq, hqe⟩
      obtain ⟨eq, hqe⟩ := hqex
      let bx : ℤ := (p.blackKing.1 : ℕ)
      let b : ℤ := (p.blackKing.2 : ℕ)
      let rwx : ℤ := (q.whiteKing.1 : ℕ) - bx
      let rwy : ℤ := (q.whiteKing.2 : ℕ) - b
      let rex : ℤ := (eq.1 : ℕ) - bx
      let rey : ℤ := (eq.2 : ℕ) - b
      set wx : ℤ := octX σ rwx rwy
      set wy : ℤ := octY σ rwx rwy
      set ex : ℤ := octX σ rex rey
      set ey : ℤ := octY σ rex rey
      have hqsep : 2 ≤ wx.natAbs ∨ 2 ≤ wy.natAbs := by
        apply (oct_sep σ rwx rwy).mpr
        have := (kingSep_int q.whiteKing q.blackKing).mp ⟨hql.1, hql.2.1⟩
        rw [hqbk] at this; exact this
      have he0 : ex ≠ 0 ∨ ey ≠ 0 := by
        apply (oct_ne0 σ rex rey).mpr
        have := (hql.2.2 eq hqe).2; rw [hqbk, ne_eq, sq_eq_iff] at this; omega
      have hew : ex ≠ wx ∨ ey ≠ wy := by
        have h1 : ex - wx ≠ 0 ∨ ey - wy ≠ 0 := by
          have hsb := oct_sub σ rex rey rwx rwy
          rw [← hsb.1, ← hsb.2]; apply (oct_ne0 σ _ _).mpr
          have := (hql.2.2 eq hqe).1; rw [ne_eq, sq_eq_iff] at this; omega
        omega
      have hnadj : ¬ (ex.natAbs ≤ 1 ∧ ey.natAbs ≤ 1 ∧
          (2 ≤ (ex - wx).natAbs ∨ 2 ≤ (ey - wy).natAbs)) := by
        rintro ⟨h1, h2, h3⟩
        have hle1 : rex.natAbs ≤ 1 ∧ rey.natAbs ≤ 1 := (oct_le1 σ rex rey).mp ⟨h1, h2⟩
        have hsb := oct_sub σ rex rey rwx rwy
        rw [← hsb.1, ← hsb.2] at h3
        have hsp : 2 ≤ (rex - rwx).natAbs ∨ 2 ≤ (rey - rwy).natAbs := (oct_sep σ _ _).mp h3
        have hbm : blackMove q ⟨q.whiteKing, eq, none⟩ := by
          refine mk_blackMove_cap hqe ?_ (by omega)
          rw [hqbk, kingStep_int]
          have heb := (hql.2.2 eq hqe).2; rw [hqbk, ne_eq, sq_eq_iff] at heb; omega
        exact not_whiteMatesWithin_none rfl (hall _ hbm)
      obtain ⟨dx1, dy1, hdir1, hbok1, T1, hcost, hnext⟩ :=
        hstep _ _ _ _ (xCl_valid hqsep he0 hew hnadj)
      obtain ⟨hwsep1, hnc1⟩ := xCl_bok hdir1 hbok1
      set dx := unOctX σ dx1 dy1
      set dy := unOctY σ dx1 dy1
      have hdd := unOct_dir σ ⟨hdir1.1, hdir1.2.1, hdir1.2.2⟩
      have huv := oct_unOct σ dx1 dy1
      have hx0 : 0 ≤ bx + dx ∧ bx + dx < n := by omega
      have hy0 : 0 ≤ b + dy ∧ b + dy < n := by omega
      set nb := mkSq (bx + dx) (b + dy) hx0 hy0
      have hf := mkSq_fst (bx + dx) (b + dy) hx0 hy0
      have hs := mkSq_snd (bx + dx) (b + dy) hx0 hy0
      have hwsub : octX σ ((q.whiteKing.1 : ℤ) - nb.1) ((q.whiteKing.2 : ℤ) - nb.2) = wx - dx1 ∧
          octY σ ((q.whiteKing.1 : ℤ) - nb.1) ((q.whiteKing.2 : ℤ) - nb.2) = wy - dy1 := by
        have h1 : (q.whiteKing.1 : ℤ) - nb.1 = rwx - dx := by rw [hf]; ring
        have h2 : (q.whiteKing.2 : ℤ) - nb.2 = rwy - dy := by rw [hs]; ring
        rw [h1, h2]
        have hsb := oct_sub σ rwx rwy dx dy
        exact ⟨by rw [hsb.1, huv.1], by rw [hsb.2, huv.2]⟩
      have hesub : octX σ ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) = ex - dx1 ∧
          octY σ ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) = ey - dy1 := by
        have h1 : (eq.1 : ℤ) - nb.1 = rex - dx := by rw [hf]; ring
        have h2 : (eq.2 : ℤ) - nb.2 = rey - dy := by rw [hs]; ring
        rw [h1, h2]
        have hsb := oct_sub σ rex rey dx dy
        exact ⟨by rw [hsb.1, huv.1], by rw [hsb.2, huv.2]⟩
      have hwsep0 : 2 ≤ ((q.whiteKing.1 : ℤ) - nb.1).natAbs ∨
          2 ≤ ((q.whiteKing.2 : ℤ) - nb.2).natAbs := by
        apply (oct_sep σ _ _).mp; rwa [hwsub.1, hwsub.2]
      have hnc0 : ¬ xXMv0 eq.1 eq.2 nb.1 nb.2 := by
        intro hm
        have hm1 : xXMv0 ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) 0 0 := by
          dsimp only [xXMv0] at hm ⊢; omega
        have hm2 := (oct_xmv0 σ ((eq.1 : ℤ) - nb.1) ((eq.2 : ℤ) - nb.2) 0 0).mpr hm1
        have hz0 : octX σ 0 0 = 0 ∧ octY σ 0 0 = 0 := by
          rcases σ with ⟨a, b1, c⟩; cases a <;> cases b1 <;> cases c <;> simp [octX, octY]
        rw [hesub.1, hesub.2, hz0.1, hz0.2] at hm2; exact hnc1 hm2
      set r : Position n := ⟨q.whiteKing, nb, some eq⟩
      have hbm : blackMove q r := by
        refine mk_blackMove_noncap hql hqe ?_ hwsep0 hnc0
        rw [hqbk, kingStep_int, hf, hs]; omega
      have hnxt := hnext (xCl 4 (wx - dx1)) (xCl 4 (wy - dy1))
        (xCl 5 (ex - dx1)) (xCl 5 (ey - dy1))
        (xCl_xSh (by omega) hdir1.2.1) (xCl_xSh (by omega) hdir1.2.2)
        (xCl_xSh (by omega) hdir1.2.1) (xCl_xSh (by omega) hdir1.2.2)
      have hrwbd : ∀ q2 : Position n, whiteMove r q2 → qPotVal g σ q2 ≤ T1 := by
        intro q2 hwm2
        obtain ⟨_, hq2b, hch2⟩ := hwm2
        rcases hch2 with ⟨hks2, hq2e⟩ | ⟨hq2w, e2, eq2, hre2, hq2e, hes2⟩
        · dsimp only [qPotVal]; rw [hq2e, hq2b]
          dsimp only [r] at hks2 ⊢
          rw [kingStep_int] at hks2
          set sx : ℤ := (q2.whiteKing.1 : ℤ) - q.whiteKing.1
          set sy : ℤ := (q2.whiteKing.2 : ℤ) - q.whiteKing.2
          have hs1a : (q2.whiteKing.1 : ℤ) - nb.1 = ((q.whiteKing.1 : ℤ) - nb.1) + sx := by ring
          have hs2a : (q2.whiteKing.2 : ℤ) - nb.2 = ((q.whiteKing.2 : ℤ) - nb.2) + sy := by ring
          rw [hs1a, hs2a, hesub.1, hesub.2]
          have had := oct_add σ ((q.whiteKing.1 : ℤ) - nb.1) ((q.whiteKing.2 : ℤ) - nb.2) sx sy
          rw [had.1, had.2, hwsub.1, hwsub.2]
          have hls := (oct_le1 σ sx sy).mpr ⟨by omega, by omega⟩
          exact hnxt.2 _ _ (xCl_adj (by omega) hls.1) (xCl_adj (by omega) hls.2)
        · dsimp only [r] at hre2; cases hre2
          dsimp only [qPotVal]; rw [hq2e, hq2w, hq2b]
          dsimp only [r]; rw [hwsub.1, hwsub.2]
          have hmv2 : xXMv0 (ex - dx1) (ey - dy1)
              (octX σ ((eq2.1 : ℤ) - nb.1) ((eq2.2 : ℤ) - nb.2))
              (octY σ ((eq2.1 : ℤ) - nb.1) ((eq2.2 : ℤ) - nb.2)) := by
            rw [← hesub.1, ← hesub.2]; apply (oct_xmv0 σ _ _ _ _).mpr
            have := empressStep_imp_xXMv0 hes2
            dsimp only [xXMv0] at this ⊢; omega
          exact le_trans (hemv _ _ _ _ _ _ (xCl_xmv hmv2)) hnxt.1
      obtain ⟨k0, p1, e1, hrem0, hm2, hp1l, hp1e, hp1nc, hp1w, hbx1, hby1, hdrift, hend⟩ :=
        s2_cert_aux hs0 hs1 hS ha hPS ha1 ha2 hdot hemv hstep rem m0 T1 r eq
          hbm.1 rfl hbm.2.2.2.2 (hall r hbm) hrwbd
      have hsubm : m0 + 1 - (k0 + 1) = m0 - k0 := Nat.succ_sub_succ_eq_sub m0 k0
      have htbx : ((p1.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ k0 + 1 := by
        dsimp only [r] at hbx1
        have h1 : ((nb.1 : ℤ) - p.blackKing.1).natAbs ≤ 1 := by
          rw [hf]; have := hdd.2.1; omega
        exact natAbs_sub_add_le hbx1 h1
      have htby : ((p1.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ k0 + 1 := by
        dsimp only [r] at hby1
        have h1 : ((nb.2 : ℤ) - p.blackKing.2).natAbs ≤ 1 := by
          rw [hs]; have := hdd.2.2; omega
        exact natAbs_sub_add_le hby1 h1
      refine ⟨k0 + 1, p1, e1, Nat.succ_le_succ hrem0, Nat.succ_le_succ hm2,
        hp1l, hp1e, hp1nc, by rwa [hsubm], htbx, htby, ?_, ?_⟩
      · have hgq : g (xCl 4 wx) (xCl 4 wy) (xCl 5 ex) (xCl 5 ey) ≤ T0 := by
          dsimp only [qPotVal] at hqT0
          rw [hqe, hqbk] at hqT0; exact hqT0
        have h1step := s2_one_step_algebra hs0 hs1 hSr ha hPS ha1 ha2
          (by rw [hdot dx dy, huv.1, huv.2])
          (le_trans hcost (Int.ofNat_le.mpr hgq))
        have hdx1 : ((p1.blackKing.1 : ℤ) - bx : ℝ) =
            ((p1.blackKing.1 : ℤ) - (nb.1 : ℤ) : ℝ) + (dx : ℝ) := by
          rw [hf]; push_cast; ring
        have hdy1 : ((p1.blackKing.2 : ℤ) - b : ℝ) =
            ((p1.blackKing.2 : ℤ) - (nb.2 : ℤ) : ℝ) + (dy : ℝ) := by
          rw [hs]; push_cast; ring
        dsimp only [r] at hdrift
        rw [hdx1, hdy1]; push_cast at hdrift ⊢; linarith
      · rcases hend with heq | hni
        · exact Or.inl (congrArg Nat.succ heq)
        · exact Or.inr hni
    · refine ⟨0, p, e, Nat.zero_le _, Nat.zero_le _, hleg, he, hnc, hwin,
        by simp, by simp, ?_, Or.inr hins⟩
      simp only [sub_self, mul_zero, add_zero, Nat.cast_zero, zero_add]
      exact mul_nonneg (div_nonneg hs0.le hSr.le) (Nat.cast_nonneg _)

private lemma s2_small_aux {n : ℕ} {u1 u2 : ℝ} (hsmall : |u1| + |u2| ≤ 5 / 13) :
    ∀ (rem m : ℕ) (p : Position n) (e : Square n),
      p.legal → p.empress = some e → ¬ p.blackInCheck → whiteMatesWithin m p →
      ∃ (k : ℕ) (p1 : Position n) (e1 : Square n),
        k ≤ rem ∧ k ≤ m ∧ p1.legal ∧ p1.empress = some e1 ∧ ¬ p1.blackInCheck ∧
        whiteMatesWithin (m - k) p1 ∧
        ((p1.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ k ∧
        ((p1.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ k ∧
        u1 * ((p1.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ) +
          u2 * ((p1.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ) ≤ (5 / 13 : ℝ) * (k : ℝ) ∧
        (k = rem ∨ ¬ s2Inside n p1)
  | 0, m, p, e, hleg, he, hnc, hwin =>
    ⟨0, p, e, le_rfl, Nat.zero_le _, hleg, he, hnc, hwin,
      by simp, by simp, by simp, Or.inl rfl⟩
  | rem + 1, m, p, e, hleg, he, hnc, hwin => by
    by_cases hins : s2Inside n p
    · rcases m with _ | m0
      · exact False.elim hwin
      obtain ⟨q, hwm, hpost⟩ := hwin
      have hint := interior_of_center_rad p hins
      have hqncm : ¬ checkmate q := by
        apply not_checkmate_interior hwm.1 <;> rw [hwm.2.1] <;> omega
      obtain ⟨⟨r, hbm⟩, hall⟩ := hpost.resolve_left hqncm
      have hrw := hall r hbm
      have hre : ∃ er, r.empress = some er := by
        cases h : r.empress with
        | none => exact False.elim (not_whiteMatesWithin_none h hrw)
        | some er => exact ⟨er, rfl⟩
      obtain ⟨er, hre⟩ := hre
      have hrk := (kingStep_int q.blackKing r.blackKing).mp hbm.2.2.1
      rw [hwm.2.1] at hrk
      obtain ⟨k0, p1, e1, _, _, hp1l, hp1e, hp1nc, hp1w, hbx1, hby1, hdrift, hend⟩ :=
        s2_small_aux hsmall rem m0 r er hbm.1 hre hbm.2.2.2.2 hrw
      have hsubm : m0 + 1 - (k0 + 1) = m0 - k0 := by omega
      have hrk1 : ((r.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ 1 ∧
          ((r.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ 1 := ⟨by omega, by omega⟩
      have h1x : |((r.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ)| ≤ 1 := by
        simpa using (abs_sub_le_of_natAbs hrk1.1)
      have h1y : |((r.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ)| ≤ 1 := by
        simpa using (abs_sub_le_of_natAbs hrk1.2)
      have h1s : u1 * ((r.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ) +
          u2 * ((r.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ) ≤ 5 / 13 := by
        have hx := le_trans (le_abs_self _) (abs_mul u1
          ((r.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ)).le
        have hy := le_trans (le_abs_self _) (abs_mul u2
          ((r.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ)).le
        have hx1 : |u1| * |((r.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ)| ≤ |u1| :=
          mul_le_of_le_one_right (abs_nonneg _) h1x
        have hy1 : |u2| * |((r.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ)| ≤ |u2| :=
          mul_le_of_le_one_right (abs_nonneg _) h1y
        linarith
      refine ⟨k0 + 1, p1, e1, by omega, by omega, hp1l, hp1e, hp1nc,
        by rwa [hsubm], by omega, by omega, by push_cast at h1s hdrift ⊢; linarith, ?_⟩
      rcases hend with heq | hni
      · exact Or.inl (by omega)
      · exact Or.inr hni
    · exact ⟨0, p, e, Nat.zero_le _, Nat.zero_le _, hleg, he, hnc, hwin,
        by simp, by simp, by simp, Or.inr hins⟩

private lemma s2_block {n : ℕ} (L : ℕ) (hL : 1 ≤ L) (ox oy : ℝ)
    {m : ℕ} {p : Position n} {e : Square n}
    (hleg : p.legal) (he : p.empress = some e) (hnc : ¬ p.blackInCheck)
    (hwin : whiteMatesWithin m p) :
    let β : ℝ := ((L : ℝ) ^ 2)⁻¹
    ∃ (k : ℕ) (p1 : Position n) (e1 : Square n),
      k ≤ L ∧ k ≤ m ∧ p1.legal ∧ p1.empress = some e1 ∧ ¬ p1.blackInCheck ∧
      whiteMatesWithin (m - k) p1 ∧
      mgf β ((p1.blackKing.1 : ℝ) - ox) ((p1.blackKing.2 : ℝ) - oy) ≤
        mgf β ((p.blackKing.1 : ℝ) - ox) ((p.blackKing.2 : ℝ) - oy) *
          Real.exp (β * ((5 / 13 : ℝ) * (k : ℝ) + 3)) ∧
      (k = L ∨ ¬ s2Inside n p1) := by
  set β : ℝ := ((L : ℝ) ^ 2)⁻¹
  set x0 : ℝ := (p.blackKing.1 : ℝ) - ox
  set y0 : ℝ := (p.blackKing.2 : ℝ) - oy
  set u1 : ℝ := gradX β x0 y0
  set u2 : ℝ := gradY β x0 y0
  set s : ℝ := |u1| + |u2|
  have hs1 : s ≤ 1 := grad_l1_le_one β x0 y0
  have hraw : ∃ (k : ℕ) (p1 : Position n) (e1 : Square n),
      k ≤ L ∧ k ≤ m ∧ p1.legal ∧ p1.empress = some e1 ∧ ¬ p1.blackInCheck ∧
      whiteMatesWithin (m - k) p1 ∧
      ((p1.blackKing.1 : ℤ) - p.blackKing.1).natAbs ≤ k ∧
      ((p1.blackKing.2 : ℤ) - p.blackKing.2).natAbs ≤ k ∧
      u1 * ((p1.blackKing.1 : ℤ) - (p.blackKing.1 : ℤ) : ℝ) +
        u2 * ((p1.blackKing.2 : ℤ) - (p.blackKing.2 : ℤ) : ℝ) ≤
        (5 / 13 : ℝ) * (k : ℝ) + 2 ∧
      (k = L ∨ ¬ s2Inside n p1) := by
    by_cases hsm : s ≤ 5 / 13
    · obtain ⟨k, p1, e1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        s2_small_aux hsm L m p e hleg he hnc hwin
      exact ⟨k, p1, e1, h1, h2, h3, h4, h5, h6, h7, h8, by linarith, h10⟩
    · have hs0 : 0 < s := by linarith
      obtain ⟨σ, ux, uy, huy0, huyx, husum, hdot0⟩ := exists_oct_norm u1 u2
      set α : ℝ := ux / s
      have hα1 : 1 / 2 ≤ α := by dsimp only [α]; rw [le_div_iff₀ hs0]; linarith
      have hα2 : α ≤ 1 := by dsimp only [α]; rw [div_le_one hs0]; linarith
      have hdot : ∀ dx dy : ℤ, u1 * (dx : ℝ) + u2 * (dy : ℝ) =
          s * (α * (octX σ dx dy : ℝ) + (1 - α) * (octY σ dx dy : ℝ)) := by
        intro dx dy; rw [hdot0 dx dy]
        have hux : s * α = ux := mul_div_cancel₀ ux (ne_of_gt hs0)
        have huy : s * (1 - α) = uy := by linarith
        calc ux * (octX σ dx dy : ℝ) + uy * (octY σ dx dy : ℝ)
            = (s * α) * (octX σ dx dy : ℝ) + (s * (1 - α)) * (octY σ dx dy : ℝ) := by
              rw [hux, huy]
          _ = s * (α * (octX σ dx dy : ℝ) + (1 - α) * (octY σ dx dy : ℝ)) := by ring
      obtain ⟨g, eB, S, P, a1, a2, hS, ha, hPS, ha1, ha2, hgle, hemv, hstep⟩ :=
        exists_stage2_cert α hα1 hα2
      set T0 : ℕ := (2 * S).toNat
      have hwbd : ∀ q : Position n, whiteMove p q → qPotVal g σ q ≤ T0 := by
        intro q _; unfold qPotVal
        cases q.empress with
        | none => exact Nat.zero_le _
        | some _ => exact hgle _ _ _ _
      obtain ⟨k, p1, e1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        s2_cert_aux hs0 hs1 hS ha hPS ha1 ha2 hdot hemv hstep L m T0 p e hleg he hnc hwin hwbd
      have hT0r : (T0 : ℝ) = 2 * (S : ℝ) := by
        have ht : ((T0 : ℤ) : ℝ) = ((2 * S : ℤ) : ℝ) := by congr 1; dsimp only [T0]; omega
        push_cast at ht; exact ht
      have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      have hpen : (s / (S : ℝ)) * (T0 : ℝ) ≤ 2 := by
        rw [hT0r]
        have : (s / (S : ℝ)) * (2 * (S : ℝ)) = 2 * s := by field_simp
        rw [this]; linarith
      exact ⟨k, p1, e1, h1, h2, h3, h4, h5, h6, h7, h8, by linarith, h10⟩
  obtain ⟨k, p1, e1, hrem, hm1, hp1l, hp1e, hp1nc, hp1w, hbx1, hby1, hdot_raw, hend⟩ := hraw
  refine ⟨k, p1, e1, hrem, hm1, hp1l, hp1e, hp1nc, hp1w, ?_, hend⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hβpos : 0 < β := inv_pos.mpr (sq_pos_of_pos hLpos)
  have hβL2 : β * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hLpos))
  have hβL : β * (L : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : β * (L : ℝ) ≤ β * (L : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hβpos.le
    linarith
  set dx : ℝ := (p1.blackKing.1 : ℝ) - (p.blackKing.1 : ℝ)
  set dy : ℝ := (p1.blackKing.2 : ℝ) - (p.blackKing.2 : ℝ)
  have hdxL : |dx| ≤ (L : ℝ) := abs_sub_le_of_natAbs (by omega)
  have hdyL : |dy| ≤ (L : ℝ) := abs_sub_le_of_natAbs (by omega)
  have hshx : (p1.blackKing.1 : ℝ) - ox = x0 + dx := by dsimp only [x0, dx]; ring
  have hshy : (p1.blackKing.2 : ℝ) - oy = y0 + dy := by dsimp only [y0, dy]; ring
  rw [hshx, hshy]
  refine le_trans (mgf_block_step hβpos hβL hdxL hdyL)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mgf_pos _ _ _).le)
  apply mul_le_mul_of_nonneg_left _ hβpos.le
  push_cast at hdot_raw; linarith

private lemma stage2_run {n : ℕ} (L : ℕ) (hL : 1 ≤ L) (ox oy : ℝ) :
    ∀ (m : ℕ) (p : Position n) (e : Square n),
      p.legal → p.empress = some e → ¬ p.blackInCheck → whiteMatesWithin m p →
      let β : ℝ := ((L : ℝ) ^ 2)⁻¹
      ∃ (k : ℕ) (p1 : Position n),
        k ≤ m ∧ ¬ s2Inside n p1 ∧
        mgf β ((p1.blackKing.1 : ℝ) - ox) ((p1.blackKing.2 : ℝ) - oy) ≤
          mgf β ((p.blackKing.1 : ℝ) - ox) ((p.blackKing.2 : ℝ) - oy) *
            Real.exp (β * ((5 / 13 : ℝ) * (k : ℝ) + (3 / (L : ℝ)) * (k : ℝ) + 3)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p e hleg he hnc hwin
    set β : ℝ := ((L : ℝ) ^ 2)⁻¹
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hβpos : 0 < β := inv_pos.mpr (sq_pos_of_pos hLpos)
    obtain ⟨k, p1, e1, _, hm1, hp1l, hp1e, hp1nc, hp1w, hmgf1, hend⟩ :=
      s2_block L hL ox oy hleg he hnc hwin
    by_cases hins1 : s2Inside n p1
    · have hfull : k = L := hend.resolve_right (not_not.mpr hins1)
      have hlt : m - k < m := by omega
      obtain ⟨k2, p2, hm2, hni2, hmgf2⟩ := ih (m - k) hlt p1 e1 hp1l hp1e hp1nc hp1w
      refine ⟨k + k2, p2, by omega, hni2, ?_⟩
      have h3L : (3 : ℝ) = (3 / (L : ℝ)) * (k : ℝ) := by rw [hfull]; field_simp
      have hcomb := le_trans hmgf2 (mul_le_mul_of_nonneg_right hmgf1 (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add] at hcomb
      refine le_trans hcomb (le_of_eq ?_)
      refine congrArg (mgf β ((p.blackKing.1 : ℝ) - ox) ((p.blackKing.2 : ℝ) - oy) * ·)
        (congrArg Real.exp ?_)
      rw [← mul_add]; apply congrArg (β * ·); push_cast at h3L ⊢; linarith
    · refine ⟨k, p1, hm1, hins1, ?_⟩
      have hnn : 0 ≤ (3 / (L : ℝ)) * (k : ℝ) :=
        mul_nonneg (div_nonneg (by norm_num) hLpos.le) (Nat.cast_nonneg _)
      refine le_trans hmgf1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mgf_pos _ _ _).le)
      exact mul_le_mul_of_nonneg_left (by linarith) hβpos.le

private lemma centralPos_horizon_lower {n L m : ℕ} (hn : 13 ≤ n) (hL : 10 ≤ L)
    (hnL : n ≤ (L + 1) ^ 3) (hwin : whiteMatesWithin m (centralPos n hn)) :
    (9 / 5 : ℝ) * (n : ℝ) - 32 * (L : ℝ) ^ 2 ≤ (m : ℝ) := by
  have hL1 : 1 ≤ L := by omega
  set β : ℝ := ((L : ℝ) ^ 2)⁻¹
  set c : ℕ := n / 2
  set cr : ℝ := (c : ℝ)
  have hLr : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hβpos : 0 < β := inv_pos.mpr (sq_pos_of_pos hLpos)
  have h2β : 2 / β = 2 * (L : ℝ) ^ 2 := by dsimp only [β]; rw [div_inv_eq_mul]
  obtain ⟨kw, ke, p1, e1, hm1, hp1l, hp1e, hp1nc, hp1w, hwx1, _, hna1, hmgf1⟩ :=
    stage1_run L hL1 m (centralPos n hn) (⟨1, by omega⟩, ⟨0, by omega⟩)
      (centralPos_legal hn) rfl (centralPos_not_check hn) hwin
  have h0mgf : mgf β (((centralPos n hn).blackKing.1 : ℝ) - cr)
      (((centralPos n hn).blackKing.2 : ℝ) - cr) ≤ Real.exp 2 := by
    dsimp only [centralPos, cr, c]; simp only [sub_self]; exact mgf_zero_le β
  have hmgf1a : mgf β ((p1.blackKing.1 : ℝ) - cr) ((p1.blackKing.2 : ℝ) - cr) ≤
      Real.exp (2 + β * ((5 / 18 : ℝ) * (ke : ℝ) +
        (2 / (L : ℝ)) * ((kw + ke : ℕ) : ℝ) + 2)) := by
    refine le_trans hmgf1 ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h0mgf (Real.exp_pos _).le
  set r : ℝ := max |(p1.blackKing.1 : ℝ) - cr| |(p1.blackKing.2 : ℝ) - cr|
  have hr_bd : r ≤ (5 / 18 : ℝ) * (ke : ℝ) + (2 / (L : ℝ)) * ((kw + ke : ℕ) : ℝ) +
      2 * (L : ℝ) ^ 2 + 2 := by
    have := max_le_of_mgf_le hβpos hmgf1a
    rw [h2β] at this; dsimp only [r]; linarith
  have hkw_bd : cr - r - 3 ≤ (kw : ℝ) := by
    dsimp only [centralPos] at hwx1
    have hwx_le : (p1.whiteKing.1 : ℝ) ≤ (kw : ℝ) := by
      exact_mod_cast (show (p1.whiteKing.1 : ℤ) ≤ kw by omega)
    by_cases hins : s2Inside n p1
    · have hclose : ((p1.whiteKing.1 : ℤ) - p1.blackKing.1).natAbs ≤ 3 ∧
          ((p1.whiteKing.2 : ℤ) - p1.blackKing.2).natAbs ≤ 3 := by
        by_contra hfar; exact hna1 ⟨by omega, hins⟩
      have hwb : (p1.blackKing.1 : ℝ) - (p1.whiteKing.1 : ℝ) ≤ 3 := by
        exact_mod_cast (show (p1.blackKing.1 : ℤ) - p1.whiteKing.1 ≤ 3 by omega)
      have hbr : cr - (p1.blackKing.1 : ℝ) ≤ r := by
        refine le_trans ?_ (le_max_left _ _)
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · have houtr : cr - 1 ≤ r := by
        by_cases hx : ((p1.blackKing.1 : ℤ) - (c : ℤ)).natAbs + 2 ≤ c
        · have hy : ¬ (((p1.blackKing.2 : ℤ) - (c : ℤ)).natAbs + 2 ≤ c) :=
            fun hy => hins ⟨hx, hy⟩
          exact le_trans (le_abs_sub_of_not_inside hy) (le_max_right _ _)
        · exact le_trans (le_abs_sub_of_not_inside hx) (le_max_left _ _)
      linarith [Nat.cast_nonneg (α := ℝ) kw]
  set m2 : ℕ := m - (kw + ke)
  set ox : ℝ := (p1.blackKing.1 : ℝ)
  set oy : ℝ := (p1.blackKing.2 : ℝ)
  obtain ⟨k2, p2, hk2m, hni2, hmgf2⟩ := stage2_run L hL1 ox oy m2 p1 e1 hp1l hp1e hp1nc hp1w
  have hmgf2a : mgf β ((p2.blackKing.1 : ℝ) - ox) ((p2.blackKing.2 : ℝ) - oy) ≤
      Real.exp (2 + β * ((5 / 13 : ℝ) * (k2 : ℝ) + (3 / (L : ℝ)) * (k2 : ℝ) + 3)) := by
    refine le_trans hmgf2 ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    dsimp only [ox, oy]; simp only [sub_self]; exact mgf_zero_le β
  have hd2_bd : max |(p2.blackKing.1 : ℝ) - ox| |(p2.blackKing.2 : ℝ) - oy| ≤
      (5 / 13 : ℝ) * (m2 : ℝ) + (3 / (L : ℝ)) * (m2 : ℝ) + 2 * (L : ℝ) ^ 2 + 3 := by
    have h1 := max_le_of_mgf_le hβpos hmgf2a
    rw [h2β] at h1
    have hkm : (k2 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hk2m
    have h3m : (3 / (L : ℝ)) * (k2 : ℝ) ≤ (3 / (L : ℝ)) * (m2 : ℝ) :=
      mul_le_mul_of_nonneg_left hkm (div_nonneg (by norm_num) hLpos.le)
    linarith
  have hp2_edge : cr - 1 ≤ max |(p2.blackKing.1 : ℝ) - cr| |(p2.blackKing.2 : ℝ) - cr| := by
    by_cases hx : ((p2.blackKing.1 : ℤ) - (c : ℤ)).natAbs + 2 ≤ c
    · have hy : ¬ (((p2.blackKing.2 : ℤ) - (c : ℤ)).natAbs + 2 ≤ c) := fun hy => hni2 ⟨hx, hy⟩
      exact le_trans (le_abs_sub_of_not_inside hy) (le_max_right _ _)
    · exact le_trans (le_abs_sub_of_not_inside hx) (le_max_left _ _)
  have htri : max |(p2.blackKing.1 : ℝ) - cr| |(p2.blackKing.2 : ℝ) - cr| ≤
      r + max |(p2.blackKing.1 : ℝ) - ox| |(p2.blackKing.2 : ℝ) - oy| := by
    apply max_le
    · have h1 := abs_add_le ((p2.blackKing.1 : ℝ) - ox) (ox - cr)
      have h2 : (p2.blackKing.1 : ℝ) - ox + (ox - cr) = (p2.blackKing.1 : ℝ) - cr := by ring
      rw [h2] at h1
      linarith [le_max_left |(p1.blackKing.1 : ℝ) - cr| |(p1.blackKing.2 : ℝ) - cr|,
        le_max_left |(p2.blackKing.1 : ℝ) - ox| |(p2.blackKing.2 : ℝ) - oy|]
    · have h1 := abs_add_le ((p2.blackKing.2 : ℝ) - oy) (oy - cr)
      have h2 : (p2.blackKing.2 : ℝ) - oy + (oy - cr) = (p2.blackKing.2 : ℝ) - cr := by ring
      rw [h2] at h1
      linarith [le_max_right |(p1.blackKing.1 : ℝ) - cr| |(p1.blackKing.2 : ℝ) - cr|,
        le_max_right |(p2.blackKing.1 : ℝ) - ox| |(p2.blackKing.2 : ℝ) - oy|]
  have hm_sum : (kw : ℝ) + (ke : ℝ) + (m2 : ℝ) = (m : ℝ) := by
    exact_mod_cast (show kw + ke + m2 = m by omega)
  have herr : (18 / 5 : ℝ) * ((2 / (L : ℝ)) * ((kw + ke : ℕ) : ℝ)) +
      (13 / 5 : ℝ) * ((3 / (L : ℝ)) * (m2 : ℝ)) ≤ (8 / (L : ℝ)) * (m : ℝ) := by
    have h5L : (0 : ℝ) < 5 * (L : ℝ) := by linarith
    have h1 : 36 / (5 * (L : ℝ)) ≤ 8 / (L : ℝ) := by
      rw [div_le_div_iff₀ h5L hLpos]; linarith
    have h2 : 39 / (5 * (L : ℝ)) ≤ 8 / (L : ℝ) := by
      rw [div_le_div_iff₀ h5L hLpos]; linarith
    have ha1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (kw + ke))
    have ha2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) m2)
    have heq1 : (18 / 5 : ℝ) * ((2 / (L : ℝ)) * ((kw + ke : ℕ) : ℝ)) =
        (36 / (5 * (L : ℝ))) * ((kw + ke : ℕ) : ℝ) := by ring
    have heq2 : (13 / 5 : ℝ) * ((3 / (L : ℝ)) * (m2 : ℝ)) =
        (39 / (5 * (L : ℝ))) * (m2 : ℝ) := by ring
    have hm8 : 8 / (L : ℝ) * ((kw : ℝ) + (ke : ℝ)) + 8 / (L : ℝ) * (m2 : ℝ) =
        8 / (L : ℝ) * (m : ℝ) := by rw [← hm_sum]; ring
    rw [heq1, heq2]; push_cast at ha1 ⊢; linarith
  have hcancel : (18 / 5 : ℝ) * cr ≤
      (m : ℝ) + (8 / (L : ℝ)) * (m : ℝ) + (62 / 5 : ℝ) * (L : ℝ) ^ 2 + 103 / 5 := by
    push_cast at hr_bd herr; linarith
  have hcn : (n : ℝ) - 1 ≤ 2 * cr := by
    have h1 : (n : ℤ) - 1 ≤ 2 * (c : ℤ) := by omega
    have h2 : (((n : ℤ) - 1 : ℤ) : ℝ) ≤ ((2 * (c : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h1
    push_cast at h2; exact h2
  have hL2 : (100 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  by_cases hbig : (9 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ)
  · linarith
  · have hnLr : (n : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := by exact_mod_cast hnL
    have hcube : ((L : ℝ) + 1) ^ 3 ≤ (1331 / 1000 : ℝ) * (L : ℝ) ^ 3 := by
      have h11 : (L : ℝ) + 1 ≤ (11 / 10 : ℝ) * (L : ℝ) := by linarith
      have h0a : (0 : ℝ) ≤ (L : ℝ) + 1 := by linarith
      have hsq : ((L : ℝ) + 1) ^ 2 ≤ ((11 / 10 : ℝ) * (L : ℝ)) ^ 2 :=
        by simpa only [sq] using mul_le_mul h11 h11 h0a (by linarith)
      have hc3 : ((L : ℝ) + 1) ^ 3 ≤ ((11 / 10 : ℝ) * (L : ℝ)) ^ 3 := by
        calc ((L : ℝ) + 1) ^ 3 = ((L : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) := by ring
          _ ≤ ((11 / 10 : ℝ) * (L : ℝ)) ^ 2 * ((11 / 10 : ℝ) * (L : ℝ)) :=
              mul_le_mul hsq h11 h0a (sq_nonneg _)
          _ = ((11 / 10 : ℝ) * (L : ℝ)) ^ 3 := by ring
      have heq : ((11 / 10 : ℝ) * (L : ℝ)) ^ 3 = (1331 / 1000 : ℝ) * (L : ℝ) ^ 3 := by ring
      linarith
    have hm_err : (8 / (L : ℝ)) * (m : ℝ) ≤ (192 / 10 : ℝ) * (L : ℝ) ^ 2 := by
      have hm_le : (m : ℝ) ≤ (9 / 5 : ℝ) * ((1331 / 1000 : ℝ) * (L : ℝ) ^ 3) := by linarith
      have h80 : (0 : ℝ) ≤ 8 / (L : ℝ) := div_nonneg (by norm_num) hLpos.le
      have h1 := mul_le_mul_of_nonneg_left hm_le h80
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
      have h2 : (8 / (L : ℝ)) * ((9 / 5 : ℝ) * ((1331 / 1000 : ℝ) * (L : ℝ) ^ 3)) =
          (23958 / 1250 : ℝ) * (L : ℝ) ^ 2 := by
        calc (8 / (L : ℝ)) * ((9 / 5 : ℝ) * ((1331 / 1000 : ℝ) * (L : ℝ) ^ 3))
            = ((8 / (L : ℝ)) * (L : ℝ)) * ((23958 / 10000 : ℝ) * (L : ℝ) ^ 2) := by ring
          _ = 8 * ((23958 / 10000 : ℝ) * (L : ℝ) ^ 2) := by rw [div_mul_cancel₀ 8 hLne]
          _ = (23958 / 1250 : ℝ) * (L : ℝ) ^ 2 := by ring
      rw [h2] at h1
      have h3 : (23958 / 1250 : ℝ) * (L : ℝ) ^ 2 ≤ (192 / 10 : ℝ) * (L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith
    linarith

private lemma exists_cube_root_interval {n : ℕ} (hn : 1000 ≤ n) :
    ∃ L : ℕ, 10 ≤ L ∧ L ^ 3 ≤ n ∧ n < (L + 1) ^ 3 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 999
    · subst hk0; exact ⟨10, le_rfl, by norm_num, by norm_num⟩
    · obtain ⟨L, hL10, hlo, hhi⟩ := ih (by omega)
      by_cases heq : k + 1 = (L + 1) ^ 3
      · refine ⟨L + 1, by omega, by omega, ?_⟩
        have hlt : (L + 1) ^ 3 < (L + 2) ^ 3 := by
          have : 0 < 3 * L ^ 2 + 9 * L + 7 := by omega
          linarith [show (L + 2) ^ 3 = (L + 1) ^ 3 + (3 * L ^ 2 + 9 * L + 7) by ring]
        rw [heq]; exact hlt
      · exact ⟨L, hL10, by omega, by omega⟩

end OeisA225554Impl

namespace OeisA225554

/-- Quantitative block-scale lower bound: for every board size `n >= 13` and block length
`L >= 10` with `n <= (L + 1)^3`, `longestMate n >= (9 / 5) n - 32 L^2`. -/
theorem longestMate_lower_bound {n L : ℕ} (hn : 13 ≤ n) (hL : 10 ≤ L) (hnL : n ≤ (L + 1) ^ 3) :
    (9 / 5 : ℝ) * (n : ℝ) - 32 * (L : ℝ) ^ 2 ≤ (longestMate n : ℝ) := by
  obtain ⟨m, hwin, hmle⟩ := OeisA225554Impl.exists_least_le_longestMate
    (OeisA225554Impl.centralPos_legal hn) rfl (OeisA225554Impl.centralPos_not_check hn)
    (OeisA225554Impl.centralPos_mates hn)
  exact le_trans (OeisA225554Impl.centralPos_horizon_lower hn hL hnL hwin)
    (by exact_mod_cast hmle)

/-- Explicit `O(n^{2/3})` lower bound for king and empress versus king: for every `n >= 1000`,
`((9 / 5) n - longestMate n)^3 <= 32768 n^2`, i.e., `longestMate n >= (9 / 5) n - 32 n^{2/3}`. -/
theorem longestMate_deficit_cube_le {n : ℕ} (hn : 1000 ≤ n) :
    ((9 / 5 : ℝ) * (n : ℝ) - (longestMate n : ℝ)) ^ 3 ≤ 32768 * (n : ℝ) ^ 2 := by
  obtain ⟨L, hL10, hlo, hhi⟩ := OeisA225554Impl.exists_cube_root_interval hn
  have hlb := longestMate_lower_bound (by omega) hL10 (le_of_lt hhi)
  set d : ℝ := (9 / 5 : ℝ) * (n : ℝ) - (longestMate n : ℝ)
  have hd : d ≤ 32 * (L : ℝ) ^ 2 := by dsimp only [d]; linarith
  by_cases hd0 : d ≤ 0
  · have hneg : d ^ 3 ≤ 0 := by nlinarith [sq_nonneg d]
    nlinarith [sq_nonneg (n : ℝ)]
  · have hdp : 0 < d := not_le.mp hd0
    have hsq : d ^ 2 ≤ (32 * (L : ℝ) ^ 2) ^ 2 := by nlinarith
    have hcb : d ^ 3 ≤ (32 * (L : ℝ) ^ 2) ^ 3 := by nlinarith
    have hLr : (L : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hlo
    have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg L) 3
    have hL6 : (L : ℝ) ^ 6 ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith

/-- The normalized longest mate length `longestMate n / n` eventually exceeds every real constant
strictly below `9 / 5`, establishing `liminf_{n -> infinity} longestMate n / n >= 9 / 5`. -/
theorem eventually_le_longestMate_div {c : ℝ} (hc : c < 9 / 5) :
    ∀ᶠ n : ℕ in Filter.atTop, c ≤ (longestMate n : ℝ) / (n : ℝ) := by
  set ε : ℝ := 9 / 5 - c
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hε3 : 0 < ε ^ 3 := pow_pos hε 3
  obtain ⟨N0, hN0⟩ := exists_nat_gt (32768 / ε ^ 3)
  rw [Filter.eventually_atTop]
  refine ⟨max 1000 N0, fun n hn => ?_⟩
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbig : 32768 < ε ^ 3 * (n : ℝ) := by
    have h1 : 32768 / ε ^ 3 < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
    rw [div_lt_iff₀ hε3] at h1; linarith
  by_contra hlt
  have hlta : (longestMate n : ℝ) < c * (n : ℝ) :=
    (div_lt_iff₀ hnpos).mp (not_le.mp hlt)
  set d : ℝ := (9 / 5 : ℝ) * (n : ℝ) - (longestMate n : ℝ)
  have hd : ε * (n : ℝ) < d := by dsimp only [d, ε]; linarith
  have hen : 0 < ε * (n : ℝ) := mul_pos hε hnpos
  have hd2 : (ε * (n : ℝ)) ^ 2 < d ^ 2 := by nlinarith
  have hd3 : (ε * (n : ℝ)) ^ 3 < d ^ 3 := by nlinarith
  have hcb := longestMate_deficit_cube_le hn1000
  have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hnpos
  have hmul : 32768 * (n : ℝ) ^ 2 < (ε * (n : ℝ)) ^ 3 := by
    have h1 := mul_lt_mul_of_pos_right hbig hn2
    have h2 : ε ^ 3 * (n : ℝ) * (n : ℝ) ^ 2 = (ε * (n : ℝ)) ^ 3 := by ring
    rwa [h2] at h1
  dsimp only [d] at hd3; linarith

/-- Disproof of Vaclav Kotesovec's conjecture (OEIS A225554, May 10, 2013): `longestMate n / n`
does not converge to `7 / 4` as `n -> infinity`. -/
theorem oeis_a225554 :
    ¬ Filter.Tendsto (fun n : ℕ => (longestMate n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (7 / 4 : ℝ)) := by
  intro h
  have hhi : ∀ᶠ n : ℕ in Filter.atTop, (longestMate n : ℝ) / (n : ℝ) < 71 / 40 :=
    h.eventually (gt_mem_nhds (by norm_num))
  have hlo : ∀ᶠ n : ℕ in Filter.atTop, (71 / 40 : ℝ) ≤ (longestMate n : ℝ) / (n : ℝ) :=
    eventually_le_longestMate_div (by norm_num)
  obtain ⟨_, h1, h2⟩ := (hhi.and hlo).exists
  linarith

end OeisA225554

namespace OeisA225554Bridge

private def toPub {n : ℕ} (p : OMA.S_oeis_a225554.Position n) : OeisA225554.Position n :=
  ⟨p.whiteKing, p.blackKing, p.empress⟩

private def ofPub {n : ℕ} (p : OeisA225554.Position n) : OMA.S_oeis_a225554.Position n :=
  ⟨p.whiteKing, p.blackKing, p.empress⟩

private lemma whiteMatesWithin_iff {n : ℕ} :
    ∀ (k : ℕ) (p : OMA.S_oeis_a225554.Position n),
      OMA.S_oeis_a225554.whiteMatesWithin k p ↔ OeisA225554.whiteMatesWithin k (toPub p)
  | 0, _ => Iff.rfl
  | k + 1, p => by
    have hbm : ∀ a b : OMA.S_oeis_a225554.Position n,
        OMA.S_oeis_a225554.blackMove a b ↔ OeisA225554.blackMove (toPub a) (toPub b) :=
      fun _ _ => Iff.rfl
    have hwm : ∀ a b : OMA.S_oeis_a225554.Position n,
        OMA.S_oeis_a225554.whiteMove a b ↔ OeisA225554.whiteMove (toPub a) (toPub b) :=
      fun _ _ => Iff.rfl
    have hcm : ∀ a : OMA.S_oeis_a225554.Position n,
        OMA.S_oeis_a225554.checkmate a ↔ OeisA225554.checkmate (toPub a) := by
      intro a; refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
      · rintro ⟨q, hq⟩; exact ⟨toPub q, (hbm a q).mp hq⟩
      · rintro ⟨q, hq⟩; exact ⟨ofPub q, hq⟩
    constructor
    · rintro ⟨q, h1, h2⟩
      refine ⟨toPub q, (hwm p q).mp h1, ?_⟩
      rcases h2 with hc | ⟨⟨r, hr⟩, hall⟩
      · exact Or.inl ((hcm q).mp hc)
      · exact Or.inr ⟨⟨toPub r, (hbm q r).mp hr⟩,
          fun r2 hr2 => (whiteMatesWithin_iff k (ofPub r2)).mp (hall (ofPub r2) hr2)⟩
    · rintro ⟨q, h1, h2⟩
      refine ⟨ofPub q, h1, ?_⟩
      rcases h2 with hc | ⟨⟨r, hr⟩, hall⟩
      · exact Or.inl ((hcm (ofPub q)).mpr hc)
      · exact Or.inr ⟨⟨ofPub r, hr⟩,
          fun r2 hr2 => (whiteMatesWithin_iff k r2).mpr (hall (toPub r2) hr2)⟩

lemma longestMate_eq (n : ℕ) : OMA.S_oeis_a225554.longestMate n = OeisA225554.longestMate n := by
  unfold OMA.S_oeis_a225554.longestMate OeisA225554.longestMate
  congr 1; ext m; constructor
  · rintro ⟨p, h1, h2, h3, h4, h5⟩
    exact ⟨toPub p, h1, h2, h3, (whiteMatesWithin_iff m p).mp h4,
      fun k hk => h5 ((whiteMatesWithin_iff k p).mpr hk)⟩
  · rintro ⟨p, h1, h2, h3, h4, h5⟩
    exact ⟨ofPub p, h1, h2, h3, (whiteMatesWithin_iff m (ofPub p)).mpr h4,
      fun k hk => h5 ((whiteMatesWithin_iff k (ofPub p)).mp hk)⟩

end OeisA225554Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225554.main) := by
  simpa only [OeisA225554Bridge.longestMate_eq] using OeisA225554.oeis_a225554
