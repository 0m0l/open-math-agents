import OMAReductions.R_oeis_a299794_R1

-- Step oeis-a299794.R1.H1: hypothesis H1 of reduction oeis-a299794.R1
-- Credit: @58trgrgy2s-oss
-- Explicit witness (x,y,z,w) with exponents for each 0 < n <= 100; the solution set is finite (bounded by n^2), so its ncard is positive.

namespace OMA.P_oeis_a299794_R1_H1
open OMA.S_oeis_a299794

theorem fin (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.Iic (n ^ 2)) ×ˢ (Set.Iic (n ^ 2)) ×ˢ (Set.Iic (n ^ 2)) ×ˢ (Set.Iic (n ^ 2))).toFinite.subset
  · rintro ⟨x, y, z, w⟩ ⟨h, -⟩
    simp only [Set.mem_prod, Set.mem_Iic]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.le_self_pow (two_ne_zero) x, Nat.le_self_pow (two_ne_zero) y,
      Nat.le_self_pow (two_ne_zero) z, Nat.le_self_pow (two_ne_zero) w]

theorem mk (n x y z w kx kt : ℕ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧ y ≤ x ∧ z ≤ w ∧
      (x = 4 ^ kx ∨ 2 * y = 4 ^ kx) ∧ x + 15 * y = 4 ^ kt) : 0 < a n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  apply (Set.ncard_pos (fin n)).mpr
  refine ⟨(x, y, z, w), h1, h2, h3, ?_, kt, h5⟩
  rcases h4 with h4 | h4
  · exact Or.inl ⟨kx, h4⟩
  · exact Or.inr ⟨kx, h4⟩

end OMA.P_oeis_a299794_R1_H1

open OMA.P_oeis_a299794_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a299794_R1.H1 := by
  intro n h0 h100
  interval_cases n
  · exact mk _ 1 0 0 0 0 0 (by decide)
  · exact mk _ 1 1 1 1 0 2 (by decide)
  · exact mk _ 1 0 2 2 0 0 (by decide)
  · exact mk _ 4 0 0 0 1 1 (by decide)
  · exact mk _ 4 0 0 3 1 1 (by decide)
  · exact mk _ 4 0 2 4 1 1 (by decide)
  · exact mk _ 4 4 1 4 1 3 (by decide)
  · exact mk _ 4 4 4 4 1 3 (by decide)
  · exact mk _ 1 0 4 8 0 0 (by decide)
  · exact mk _ 1 1 7 7 0 2 (by decide)
  · exact mk _ 4 4 5 8 1 3 (by decide)
  · exact mk _ 4 0 8 8 1 1 (by decide)
  · exact mk _ 4 0 3 12 1 1 (by decide)
  · exact mk _ 4 0 6 12 1 1 (by decide)
  · exact mk _ 4 4 7 12 1 3 (by decide)
  · exact mk _ 16 0 0 0 2 2 (by decide)
  · exact mk _ 1 0 12 12 0 0 (by decide)
  · exact mk _ 16 0 2 8 2 2 (by decide)
  · exact mk _ 1 0 6 18 0 0 (by decide)
  · exact mk _ 16 0 0 12 2 2 (by decide)
  · exact mk _ 4 0 5 20 1 1 (by decide)
  · exact mk _ 4 0 12 18 1 1 (by decide)
  · exact mk _ 16 16 1 4 2 4 (by decide)
  · exact mk _ 16 0 8 16 2 2 (by decide)
  · exact mk _ 16 0 12 15 2 2 (by decide)
  · exact mk _ 1 1 7 25 0 2 (by decide)
  · exact mk _ 4 4 11 24 1 3 (by decide)
  · exact mk _ 16 16 4 16 2 4 (by decide)
  · exact mk _ 16 0 3 24 2 2 (by decide)
  · exact mk _ 4 0 10 28 1 1 (by decide)
  · exact mk _ 4 4 20 23 1 3 (by decide)
  · exact mk _ 16 16 16 16 2 4 (by decide)
  · exact mk _ 1 0 8 32 0 0 (by decide)
  · exact mk _ 16 0 0 30 2 2 (by decide)
  · exact mk _ 1 0 18 30 0 0 (by decide)
  · exact mk _ 4 0 16 32 1 1 (by decide)
  · exact mk _ 16 16 4 29 2 4 (by decide)
  · exact mk _ 4 4 16 34 1 3 (by decide)
  · exact mk _ 34 2 0 19 1 3 (by decide)
  · exact mk _ 4 4 28 28 1 3 (by decide)
  · exact mk _ 4 0 12 39 1 1 (by decide)
  · exact mk _ 16 0 8 38 2 2 (by decide)
  · exact mk _ 34 2 8 25 1 3 (by decide)
  · exact mk _ 34 2 10 26 1 3 (by decide)
  · exact mk _ 4 0 28 35 1 1 (by decide)
  · exact mk _ 4 4 22 40 1 3 (by decide)
  · exact mk _ 34 2 5 32 1 3 (by decide)
  · exact mk _ 16 0 32 32 2 2 (by decide)
  · exact mk _ 4 0 9 48 1 1 (by decide)
  · exact mk _ 1 1 17 47 0 2 (by decide)
  · exact mk _ 1 0 10 50 0 0 (by decide)
  · exact mk _ 16 0 12 48 2 2 (by decide)
  · exact mk _ 34 2 7 40 1 3 (by decide)
  · exact mk _ 4 0 14 52 1 1 (by decide)
  · exact mk _ 34 2 4 43 1 3 (by decide)
  · exact mk _ 16 0 24 48 2 2 (by decide)
  · exact mk _ 4 0 23 52 1 1 (by decide)
  · exact mk _ 1 1 31 49 0 2 (by decide)
  · exact mk _ 4 4 40 43 1 3 (by decide)
  · exact mk _ 34 2 18 46 1 3 (by decide)
  · exact mk _ 34 2 25 44 1 3 (by decide)
  · exact mk _ 1 1 11 61 0 2 (by decide)
  · exact mk _ 34 2 0 53 1 3 (by decide)
  · exact mk _ 64 0 0 0 3 3 (by decide)
  · exact mk _ 16 0 0 63 2 2 (by decide)
  · exact mk _ 16 0 2 64 2 2 (by decide)
  · exact mk _ 34 2 25 52 1 3 (by decide)
  · exact mk _ 4 0 48 48 1 1 (by decide)
  · exact mk _ 4 0 11 68 1 1 (by decide)
  · exact mk _ 4 4 32 62 1 3 (by decide)
  · exact mk _ 34 2 20 59 1 3 (by decide)
  · exact mk _ 64 0 8 32 3 3 (by decide)
  · exact mk _ 1 0 12 72 0 0 (by decide)
  · exact mk _ 16 0 6 72 2 2 (by decide)
  · exact mk _ 16 16 48 53 2 4 (by decide)
  · exact mk _ 4 0 24 72 1 1 (by decide)
  · exact mk _ 4 0 27 72 1 1 (by decide)
  · exact mk _ 4 0 38 68 1 1 (by decide)
  · exact mk _ 34 2 40 59 1 3 (by decide)
  · exact mk _ 64 0 0 48 3 3 (by decide)
  · exact mk _ 1 0 28 76 0 0 (by decide)
  · exact mk _ 1 1 41 71 0 2 (by decide)
  · exact mk _ 34 2 20 73 1 3 (by decide)
  · exact mk _ 16 0 20 80 2 2 (by decide)
  · exact mk _ 4 0 45 72 1 1 (by decide)
  · exact mk _ 4 0 18 84 1 1 (by decide)
  · exact mk _ 34 2 3 80 1 3 (by decide)
  · exact mk _ 16 0 48 72 2 2 (by decide)
  · exact mk _ 64 0 15 60 3 3 (by decide)
  · exact mk _ 16 0 10 88 2 2 (by decide)
  · exact mk _ 34 2 55 64 1 3 (by decide)
  · exact mk _ 64 64 4 16 3 5 (by decide)
  · exact mk _ 4 0 13 92 1 1 (by decide)
  · exact mk _ 4 0 42 84 1 1 (by decide)
  · exact mk _ 34 2 11 88 1 3 (by decide)
  · exact mk _ 64 0 32 64 3 3 (by decide)
  · exact mk _ 16 0 63 72 2 2 (by decide)
  · exact mk _ 1 1 41 89 0 2 (by decide)
  · exact mk _ 1 0 14 98 0 0 (by decide)
  · exact mk _ 64 0 48 60 3 3 (by decide)
