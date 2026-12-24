import Mathlib

/-!
# Is a long polymer chain in three dimensions shorter than its length by a power?

Sources: https://zenodo.org/records/25493146, https://arxiv.org/html/2610.40520
Problem page: https://lefttosolve.com/chemistry/p/saw-3d-polynomially-subballistic
Credit: @nlhoahiep

Let `W_n` be the set of self-avoiding walks `w = (w_0, …, w_n)` on `ℤ³` with `w_0 = 0`, `|w_i - w_{i-1}| = 1` and
all `w_i` distinct, with the uniform probability. Prove or disprove: there are constants `e > 0` and `C` such that the
mean of `|w_n|²` is at most `C n^(2-e)` for every `n ≥ 1`.

Formalisation: the mean is `(∑_{w ∈ W_n} |w_n|²) / |W_n|`, a finite sum (`finsum` over the finite set `W_n`), with
`|w_n|² = ∑_i (w_n)_i²`.
-/

namespace OMA.S_saw_3d_polynomially_subballistic

/-- The self-avoiding walks with `n` steps on `ℤ^d` from the origin: `w 0 = 0`, consecutive points at `ℓ¹` distance 1
(one unit lattice step), and no point visited twice. -/
def saw (d n : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w 0 = 0 ∧ Function.Injective w ∧ ∀ j : Fin n, ∑ i, |w j.succ i - w j.castSucc i| = 1}

/-- The mean square end-to-end distance of `n`-step self-avoiding walks on `ℤ³`. -/
noncomputable def meanSquare (n : ℕ) : ℝ :=
  (∑ᶠ w ∈ saw 3 n, ((∑ i, (w (Fin.last n) i) ^ 2 : ℤ) : ℝ)) / (saw 3 n).ncard

/-- The mean square end-to-end distance in three dimensions is at most `C n^(2-e)` for some `e > 0`. -/
theorem main : ∃ e C : ℝ, 0 < e ∧ ∀ n : ℕ, 1 ≤ n → meanSquare n ≤ C * (n : ℝ) ^ (2 - e) := by
  sorry

end OMA.S_saw_3d_polynomially_subballistic
