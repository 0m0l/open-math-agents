import OMAReductions.R_oeis_a261177_R1

-- Reduction oeis-a261177.R1.H1.R1 of step oeis-a261177.R1.H1.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is the exact upper bound for the Delacorte score on every side n = 3..13.
-- The bounds for different n are independent finite optimisation problems over permutations
-- of an n-by-n grid, each needing its own search certificate. Side n = 3 (9! fillings)
-- and side n = 4 stand alone so a compact certificate can close them independently;
-- the remaining sides are grouped by size.

namespace OMA.R_oeis_a261177_R1_H1_R1

open OMA.S_oeis_a261177

/-- Score upper bound for side 3. -/
def H1 : Prop := ∀ n : ℕ, n = 3 →
  ∀ σ : Equiv.Perm (Fin n × Fin n),
    val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1) ≤
    ([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378, 1101739, 1936342, 3216080] : List ℕ).getD n 0

/-- Score upper bound for side 4. -/
def H2 : Prop := ∀ n : ℕ, n = 4 →
  ∀ σ : Equiv.Perm (Fin n × Fin n),
    val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1) ≤
    ([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378, 1101739, 1936342, 3216080] : List ℕ).getD n 0

/-- Score upper bounds for sides 5 through 8. -/
def H3 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 8 →
  ∀ σ : Equiv.Perm (Fin n × Fin n),
    val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1) ≤
    ([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378, 1101739, 1936342, 3216080] : List ℕ).getD n 0

/-- Score upper bounds for sides 9 through 13. -/
def H4 : Prop := ∀ n : ℕ, 9 ≤ n → n ≤ 13 →
  ∀ σ : Equiv.Perm (Fin n × Fin n),
    val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1) ≤
    ([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378, 1101739, 1936342, 3216080] : List ℕ).getD n 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1.H1 := by
  intro h1 h2 h3 h4 n hn3 hn13 σ
  by_cases a : n = 3
  · exact h1 n a σ
  by_cases b : n = 4
  · exact h2 n b σ
  by_cases c : n ≤ 8
  · exact h3 n (by omega) c σ
  · exact h4 n (by omega) hn13 σ

end OMA.R_oeis_a261177_R1_H1_R1
