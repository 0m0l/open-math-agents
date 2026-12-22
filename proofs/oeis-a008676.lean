import OMAStatements.S_oeis_a008676
import Mathlib

-- John W. Layman's formula, OEIS A008676.
-- Earlier proofs: @justusklocke-cloud (#9264) and @dreadloop (#258913).
-- The solutions of 3x + 5y = n are indexed by the integers k with
-- 3(n+3)/5 < k ≤ 2(n+3)/3, via x = 5k-3n-10 and y = 2n+6-3k.
open Finset OMA.S_oeis_a008676 in
theorem OMA.solution : type_of% @OMA.S_oeis_a008676.main := by
  intro n
  let l := 3 * ((n : ℤ) + 3) / 5
  let u := 2 * ((n : ℤ) + 3) / 3
  let code (p : ℕ × ℕ) := ((p.1 : ℤ) + 3 * n) / 5 + 2
  have count : (representations n).card = (Ioc l u).card := by
    refine card_bij (fun p _ => code p) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp [representations] at hp
      simp [code, l, u]
      omega
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq e
      simp [representations] at hp hq
      simp [code] at e
      congr <;> omega
    · intro k hk
      simp [l, u] at hk
      refine ⟨((5*k-3*n-10).toNat, (2*n+6-3*k).toNat), ?_, ?_⟩
      · simp [representations]
        omega
      · dsimp [code]
        omega
  rw [a, count]
  exact Int.card_Ioc_of_le (a := l) (b := u) (by dsimp [l, u]; omega)
