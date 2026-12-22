import OMAStatements.S_oeis_a288520

namespace OMA.A288520
open OMA.S_oeis_a288520

private inductive Blk | A | B | C

private def bw : Blk → List Bool
  | .A => [false, true, false]
  | .B => [false, false, true, false]
  | .C => [true, false]

private def dec (bs : List Blk) : List Bool := bs.flatMap bw ++ [true]
private def sb : Blk → List Blk | .A => [.B] | .B => [.A, .C, .C] | .C => [.A]
private def st (bs : List Blk) : List Blk := bs.flatMap sb

private lemma sc_dec : ∀ bs, scan (dec bs) = dec (st bs)
  | [] => by simp [dec, st, scan]
  | .A :: bs => by simpa [dec, st, sb, bw, scan] using sc_dec bs
  | .B :: bs => by simpa [dec, st, sb, bw, scan] using sc_dec bs
  | .C :: bs => by simpa [dec, st, sb, bw, scan] using sc_dec bs

private def blks : ℕ → List Blk | 0 => [.A] | n + 1 => st (blks n)

private lemma ws : ∀ n, word (n + 1) = dec (blks n)
  | 0 => by simp [word, dec, blks, bw, scan]
  | n + 1 => by rw [word, ws n, sc_dec, blks]

private def l0 (bs : List Blk) : ℕ := (bs.flatMap bw).length

private lemma l0_st3 : ∀ bs, l0 (st (st (st bs))) = l0 (st bs) + 2 * l0 bs
  | [] => rfl
  | b :: bs => by
    have ih := l0_st3 bs
    have hb : l0 (st (st (sb b))) = l0 (sb b) + 2 * l0 [b] := by cases b <;> rfl
    have h1 : st (b :: bs) = sb b ++ st bs := by simp [st]
    have h2 : st (st (b :: bs)) = st (sb b) ++ st (st bs) := by simp [h1, st, List.flatMap_append]
    have h3 : st (st (st (b :: bs))) = st (st (sb b)) ++ st (st (st bs)) := by simp [h2, st, List.flatMap_append]
    have ha (x y : List Blk) : l0 (x ++ y) = l0 x + l0 y := by simp [l0, List.flatMap_append]
    have hl : l0 (b :: bs) = l0 [b] + l0 bs := by simp [l0]
    rw [h3, h1, ha, ha, hl]; omega

private lemma w3 (n : ℕ) : (word (n + 4)).length + 2 = (word (n + 2)).length + 2 * (word (n + 1)).length := by
  rw [ws (n + 3), ws (n + 1), ws n]
  have dl (bs : List Blk) : (dec bs).length = l0 bs + 1 := by simp [dec, l0]
  simp only [dl, blks]; have := l0_st3 (blks n); omega

lemma eq_a : ∀ n, (word n).length = a288523 n
  | 0 => rfl
  | 1 | 2 | 3 | 4 => by simp [word, scan, a288523]
  | n + 5 => by
    have h4 := eq_a (n + 4); have h3 := eq_a (n + 3); have h2 := eq_a (n + 2); have h1 := eq_a (n + 1)
    have s0 := w3 n
    have s1 : (word (n + 5)).length + 2 = (word (n + 3)).length + 2 * (word (n + 2)).length := w3 (n + 1)
    simp only [a288523]; omega

end OMA.A288520

theorem OMA.solution : type_of% @OMA.S_oeis_a288520.main := OMA.A288520.eq_a
