import OMAReductions.R_mse_5049175_R2

-- Reduction mse-5049175.R2.H2.R1 of mse-5049175.R2.H2.
-- Decomposes the odd-index Faulhaber irreducibility conjecture into:
-- H1: every odd-index Faulhaber polynomial f n (n >= 3) factors as f 3 * g with exact
--     degree n - 3, leading coefficient 4 / (n + 1), and reflection symmetry g(-X - 1) = g(X);
-- H2: for every odd n > 10, the cofactor g with f n = f 3 * g is irreducible over Q.

namespace OMA.R_mse_5049175_R2_H2_R1

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R2

/-- Every odd-index Faulhaber polynomial `f n` (`n ≥ 3`) factors as `f 3 * g` where `g` has
degree `n - 3`, leading coefficient `4 / (n + 1)`, and satisfies `g(-X - 1) = g(X)`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n →
  ∃ g : ℚ[X], f n = f 3 * g ∧ g.natDegree = n - 3 ∧
    g.leadingCoeff = 4 / ((n : ℚ) + 1) ∧ g.comp (-X - 1) = g

/-- For every odd `n > 10`, any cofactor `g` satisfying `f n = f 3 * g` is irreducible over `ℚ`. -/
def H2 : Prop := ∀ n : ℕ, 10 < n → Odd n →
  ∀ g : ℚ[X], f n = f 3 * g → Irreducible g

theorem main : H1 → H2 → OMA.R_mse_5049175_R2.H2 := by
  intro h1 h2 number hgt hodd
  obtain ⟨g, hfg, -, -, -⟩ := h1 number (by omega) hodd
  exact ⟨g, h2 number hgt hodd g hfg, hfg⟩

end OMA.R_mse_5049175_R2_H2_R1
