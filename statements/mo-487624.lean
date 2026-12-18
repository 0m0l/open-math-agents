import Mathlib.Init

namespace OMA.S_mo_487624

/-- A formal bivariate power series / polynomial over `ℤ`, indexed by `(i, j)` for `x^i y^j`. -/
abbrev Poly2 := Nat → Nat → Int

/-- Formal partial derivative `∂f/∂x`. -/
def dx (f : Poly2) : Poly2 :=
  fun i j => ((i + 1 : Nat) : Int) * f (i + 1) j

/-- Formal partial derivative `∂f/∂y`. -/
def dy (f : Poly2) : Poly2 :=
  fun i j => ((j + 1 : Nat) : Int) * f i (j + 1)

/-- `f` vanishes to order at least `m` at the origin `(0, 0)`. -/
def VanishesOrder (f : Poly2) (m : Nat) : Prop :=
  ∀ i j, i + j < m → f i j = 0

/-- `f` has exact multiplicity `m` at the origin `(0, 0)`. -/
def HasMultiplicity (f : Poly2) (m : Nat) : Prop :=
  VanishesOrder f m ∧ ∃ i j, i + j = m ∧ f i j ≠ 0

/-- `f = 0` is singular at the origin `(0, 0)`: `f(0,0) = f_x(0,0) = f_y(0,0) = 0`. -/
def IsSingularAtOrigin (f : Poly2) : Prop :=
  f 0 0 = 0 ∧ dx f 0 0 = 0 ∧ dy f 0 0 = 0

/-- Strict transform of `f` (of multiplicity `m`) under the blow-up at the origin in the
`x`-chart `(x, y) = (u, u * v)`, i.e. `u^{-m} f(u, u * v)`. -/
def blowupChartX (f : Poly2) (m : Nat) : Poly2 :=
  fun a b => if b ≤ a + m then f (a + m - b) b else 0

/-- Strict transform of `f` (of multiplicity `m`) under the blow-up at the origin in the
`y`-chart `(x, y) = (s * t, t)`, i.e. `t^{-m} f(s * t, t)`. -/
def blowupChartY (f : Poly2) (m : Nat) : Poly2 :=
  fun a b => if a ≤ b + m then f a (b + m - a) else 0

/-- Iterated multiplicity-2 blow-up in the `x`-chart. -/
def iterBlowupX2 : Nat → Poly2 → Poly2
  | 0, f => f
  | n + 1, f => iterBlowupX2 n (blowupChartX f 2)

/-- The `A_k` plane curve singularity `y^2 - x^{k+1}` (`k ≥ 1`). -/
def polyAk (k : Nat) : Poly2 :=
  fun i j =>
    if i = 0 ∧ j = 2 then 1
    else if i = k + 1 ∧ j = 0 then -1
    else 0

/-- Core theorem on ADE simple plane curve singularities and blow-up resolution
(Barth–Hulek–Peters–Van de Ven, Ch. II, Theorem 8.1):
1. Singularity at the origin is equivalent to vanishing to order at least 2.
2. Every `A_k` singularity (`k ≥ 1`) has multiplicity 2, satisfies the exact recursive blow-up
   reduction `blowupChartX (polyAk k) 2 = polyAk (k - 2)` for `k ≥ 3`, and resolves to a
   non-singular curve at the origin in `(k + 1) / 2` blow-ups.
3. The ADE triple-point singularities `D_4, E_6, E_7, E_8` all have multiplicity 3 and drop to
   multiplicity ≤ 2 after one blow-up (resolving in at most 2 blow-ups), whereas there exist
   non-simple boundary singularities `X_9` (multiplicity 4) and `J_{10}` (consecutive `(3, 3)`
   triple point remaining multiplicity 3 after blow-up). -/
theorem main :
    (∀ f : Poly2, IsSingularAtOrigin f ↔ VanishesOrder f 2) ∧
    (∀ k : Nat, 1 ≤ k →
      HasMultiplicity (polyAk k) 2 ∧
      (3 ≤ k → blowupChartX (polyAk k) 2 = polyAk (k - 2)) ∧
      ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k))) ∧
    (∃ D4 E6 E7 E8 X9 J10 : Poly2,
      HasMultiplicity D4 3 ∧ ¬ IsSingularAtOrigin (blowupChartX D4 3) ∧
      HasMultiplicity E6 3 ∧ ¬ IsSingularAtOrigin (blowupChartX E6 3) ∧
      HasMultiplicity E7 3 ∧ HasMultiplicity (blowupChartX E7 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartX (blowupChartX E7 3) 2) ∧
      HasMultiplicity E8 3 ∧ HasMultiplicity (blowupChartX E8 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartY (blowupChartX E8 3) 2) ∧
      HasMultiplicity X9 4 ∧
      HasMultiplicity J10 3 ∧ HasMultiplicity (blowupChartX J10 3) 3) := by
  sorry

end OMA.S_mo_487624
