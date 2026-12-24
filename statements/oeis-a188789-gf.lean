import Mathlib

/-!
# OEIS A188789: Colin Barker's generating function for 6-vertex self-avoiding walks in a 4-cube

Source: https://oeis.org/A188789 (Colin Barker's conjectures, Apr 29 2018)
-- Credit: @pankajarm

`a(n)` (offset 1) is the number of "6-step" self-avoiding walks on an `n × n × n × n` grid, summed
over all starting positions. In R. H. Hardin's table A188784 (whose row 6 is this sequence) an
"`k`-step" walk has `k` vertices: row 1 is `n^4`, the number of one-point walks. So a walk here
is a sequence of 6 pairwise distinct points of `(Fin n)^4` in which consecutive points are at
`L¹` distance 1 (5 unit moves); a walk and its reverse are different walks. With this reading
the terms agree with the b-file: `a(1..4) = 0, 4224, 174720, 1141248`.

Barker conjectured the generating function
`∑_{n ≥ 1} a(n) x^n = 16x²(264 + 9600x + 19368x² - 1656x³ - 228x⁴ + 697x⁵ - 137x⁶ - 32x⁷)/(1 - x)⁵`
and the resulting recurrence `a(n) = 5a(n-1) - 10a(n-2) + 10a(n-3) - 5a(n-4) + a(n-5)`, which
holds for `n ≥ 10` (the numerator has degree 9). The generating function is stated with the
denominator cleared, as an identity in `ℤ⟦X⟧`; the term of index 0 is set to 0.
-/

namespace OMA.S_oeis_a188789_gf

/-- Two points of the grid `(Fin n)^4` are adjacent when their `L¹` distance is 1. -/
def Adj {n : ℕ} (p q : Fin 4 → Fin n) : Prop :=
  ∑ i, Int.natAbs ((p i : ℤ) - (q i : ℤ)) = 1

/-- Self-avoiding walks with 6 vertices (5 unit moves) in `(Fin n)^4`, any starting point. -/
def Walks (n : ℕ) : Set (Fin 6 → Fin 4 → Fin n) :=
  {w | Function.Injective w ∧ ∀ k : Fin 5, Adj (w k.castSucc) (w k.succ)}

/-- `a(n)` = A188789(n). -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Walks n)

/-- Barker's generating function (denominator cleared) and the recurrence for `n ≥ 10`. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - PowerSeries.X) ^ 5 =
      16 * PowerSeries.X ^ 2 * (264 + 9600 * PowerSeries.X + 19368 * PowerSeries.X ^ 2
        - 1656 * PowerSeries.X ^ 3 - 228 * PowerSeries.X ^ 4 + 697 * PowerSeries.X ^ 5
        - 137 * PowerSeries.X ^ 6 - 32 * PowerSeries.X ^ 7) ∧
    ∀ n : ℕ, 10 ≤ n →
      (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  sorry

end OMA.S_oeis_a188789_gf
