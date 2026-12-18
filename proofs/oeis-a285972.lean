import OMAStatements.S_oeis_a285972

/-!
# A285972: the {10->1}-transform of Thue-Morse is 0 followed by the {01->1}-transform

For every 0/1 word u, rep01(0 u) is rep10(u) followed by [] or [0] (induction on u), so the two
agree under getD with default 0; the first 2n+2 Thue-Morse letters are 0 u for such a word u.
-/

open OMA.S_oeis_a285972

lemma K : ∀ u : List ℕ, (∀ x ∈ u, x ≤ 1) → ∃ s ∈ [[], [0]], rep01 (0 :: u) = rep10 u ++ s
  | [], _ | [1], _ => by simp [rep01, rep10]
  | 0 :: u, h | 1 :: 0 :: u, h | 1 :: u@(1 :: _), h => by
    have := K u (by simp_all); simp_all [rep01, rep10]
  | 1 :: (c+2) :: _, h | (c+2) :: _, h => by simp at h

lemma F (u : List ℕ) (h : ∀ x ∈ u, x ≤ 1) (k : ℕ) :
    (rep10 u).getD k 0 = (rep01 (0 :: u)).getD k 0 := by
  grind [K u h]

theorem OMA.solution : type_of% @OMA.S_oeis_a285972.main := fun
  | m+2, _ => by
    rw [a, A285960, show 2*(m+2-1)+4 = 2*(m+2)+2 by omega, tmWord, List.range_succ_eq_map]
    simp [tm, rep10]
    apply F
    simp [tm]
    omega
  | 0, h | 1, h => by omega
