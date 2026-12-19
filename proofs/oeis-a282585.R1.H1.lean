import OMAReductions.R_oeis_a282585_R1

/-!
A finite interval certificate for the squarefree-palindrome conjecture.
Each certified pair `(a,b)` covers the interval `[a+b+2,a+b+14]`,
because the sums of two small squarefree palindromes cover `[2,14]`.
The interval kernel check verifies both palindromes and the overlap with
the covered prefix. No precomputed squarefree or coverage facts are assumed.
-/

namespace OMA.A282585Certificate

open OMA.S_oeis_a282585

private instance decPalindrome (a : ℕ) : Decidable (IsSquarefreePalindrome a) := by
  unfold IsSquarefreePalindrome
  infer_instance

private theorem small_pair (r : ℕ) (hl : 2 ≤ r) (hu : r ≤ 14) :
    ∃ c d : ℕ, IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ c + d = r := by
  have hc : ∀ t : Fin 15, 2 ≤ t.val → ∃ c d : Fin 8,
      IsSquarefreePalindrome c.val ∧ IsSquarefreePalindrome d.val ∧ c.val + d.val = t.val := by
    decide +kernel
  obtain ⟨c, d, h⟩ := hc ⟨r, by omega⟩ hl
  exact ⟨c.val, d.val, h⟩

private def Represented (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

private def cover (endAt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => endAt
  | (a, b) :: pairs =>
      if IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧ a + b + 2 ≤ endAt + 1
      then cover (max endAt (a + b + 14)) pairs
      else endAt

private theorem cover_sound (pairs : List (ℕ × ℕ)) (endAt : ℕ)
    (h : ∀ n : ℕ, 4 ≤ n → n ≤ endAt → Represented n) :
    ∀ n : ℕ, 4 ≤ n → n ≤ cover endAt pairs → Represented n := by
  induction pairs generalizing endAt with
  | nil => exact h
  | cons p tail ih =>
    obtain ⟨a, b⟩ := p
    rw [cover]
    split_ifs with hc
    · apply ih
      intro n hn hmax
      by_cases hle : n ≤ endAt
      · exact h n hn hle
      · let r := n - (a + b)
        have hhigh : n ≤ a + b + 14 :=
          (le_max_iff.mp hmax).resolve_left hle
        have hlow : a + b + 2 ≤ n := hc.2.2.trans (by omega)
        obtain ⟨c, d, hc', hd', hsum⟩ := small_pair r (by dsimp [r]; omega) (by dsimp [r]; omega)
        exact ⟨a, b, c, d, hc.1, hc.2.1, hc', hd', by dsimp [r] at hsum; omega⟩
    · exact h

private def intervals : List (ℕ × ℕ) :=
  [(1, 1), (3, 11), (5, 22), (7, 33), (11, 33), (2, 55), (3, 66), (5, 77),
   (11, 77), (22, 77), (1, 111), (22, 101), (5, 131), (7, 141), (7, 151), (7, 161),
   (77, 101), (7, 181), (7, 191), (7, 202), (111, 111), (33, 202), (66, 181), (77, 181),
   (7, 262), (101, 181), (33, 262), (5, 303), (7, 313), (111, 222), (33, 313), (6, 353),
   (181, 191), (2, 383), (5, 393), (55, 353), (66, 353), (77, 353), (161, 282), (2, 454),
   (33, 434), (6, 474), (55, 434), (7, 494), (131, 383), (22, 505), (5, 535), (7, 545),
   (111, 454), (33, 545), (55, 535), (7, 595), (141, 474), (2, 626), (33, 606), (6, 646),
   (191, 474), (111, 565), (131, 555), (101, 595), (2, 707), (5, 717), (7, 727), (101, 646),
   (3, 757), (6, 767), (191, 595), (2, 797), (55, 757), (7, 818), (101, 737), (33, 818),
   (6, 858), (282, 595), (11, 878), (3, 898), (55, 858), (7, 919), (101, 838), (3, 949),
   (6, 959), (181, 797), (2, 989), (3, 1001), (77, 939), (131, 898), (101, 939), (101, 949),
   (101, 959), (101, 969), (101, 979), (101, 989), (101, 1001), (3, 1111), (11, 1111), (22, 1111),
   (33, 1111), (151, 1001), (161, 1001), (202, 969), (181, 1001), (191, 1001), (202, 1001), (101, 1111),
   (3, 1221), (11, 1221), (22, 1221), (33, 1221), (262, 1001), (55, 1221), (66, 1221), (77, 1221),
   (303, 1001), (313, 1001), (323, 1001), (222, 1111), (505, 838), (353, 1001), (434, 929), (373, 1001),
   (383, 1001), (393, 1001), (434, 969), (303, 1111), (313, 1111), (434, 1001), (7, 1441), (454, 1001),
   (353, 1111), (474, 1001), (373, 1111), (55, 1441), (66, 1441), (77, 1441), (606, 919), (535, 1001),
   (545, 1001), (7, 1551), (565, 1001), (606, 969), (474, 1111), (595, 1001), (606, 1001), (66, 1551),
   (77, 1551), (707, 929), (646, 1001), (545, 1111), (7, 1661), (565, 1111), (707, 979), (707, 989),
   (707, 1001), (717, 1001), (727, 1001), (77, 1661), (818, 929), (757, 1001), (767, 1001), (7, 1771),
   (787, 1001), (797, 1001), (818, 989), (818, 1001), (717, 1111), (838, 1001), (191, 1661), (313, 1551),
   (898, 979), (777, 1111), (898, 1001), (141, 1771), (373, 1551), (494, 1441), (727, 1221), (959, 1001),
   (202, 1771), (545, 1441)]

private theorem coverage : 2000 ≤ cover 3 intervals := by
  decide +kernel

theorem finite_four_palindromes : OMA.R_oeis_a282585_R1.H1 := by
  intro n hn hN
  exact cover_sound intervals 3 (by omega) n (by omega) (hN.trans coverage)

end OMA.A282585Certificate

theorem OMA.solution : OMA.R_oeis_a282585_R1.H1 :=
  OMA.A282585Certificate.finite_four_palindromes
