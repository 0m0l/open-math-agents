import Mathlib

/-!
# OEIS A194091: Labeled biconnected squaregraphs with perimeter `2n`

Source: https://oeis.org/A194091
Credit: @laurilehtinen

Following Donald Knuth's `squaregraph.w` (cited in A194090 / A194091) and
Bandelt--Chepoi--Eppstein (2010), a labeled squaregraph of perimeter `2n` is
encoded by a 3-noncrossing (triangle-free, `abcabc`-avoiding) perfect matching
(chord diagram) on `2n` boundary points around a circle. Each exterior circle
segment `k` between boundary point `k` and `k + 1 (mod 2n)` lies in a unique
region of the chord subdivision, determined by which chords separate it from
the rest of the boundary. The squaregraph is biconnected (has no articulation
point) iff no region contains more than one exterior circle segment.

This formalizes all three conjectures of Michael D. Weiner on OEIS A194091:
1. For every `n ≥ 1`, `a(n)` equals the number of connected 3-noncrossing
   perfect matchings on `[2n]` (matching crossing-graph connectedness).
2. The ordinary generating function `A(x) = ∑_{n ≥ 1} a(n) x^n` satisfies
   `A(x * T(x)^2) = T(x) - 1`, where `T(x) = ∑_{n ≥ 0} (C_n C_{n+2} - C_{n+1}^2) x^n`
   is the ordinary generating function of OEIS A005700.
3. The eight conjectured terms `a(11), ..., a(18)` equal
   `23031395, 218862682, 2134993642, 21301755122, 216752986922,
    2243977451994, 23590001630055, 251411579942151`.
-/

namespace OMA.S_oeis_a194091

/-- A perfect matching (chord diagram) on `2n` cyclically labeled boundary points,
represented as a fixed-point-free involution on `Fin (2 * n)`. -/
def PerfectMatching (n : ℕ) : Type :=
  {m : Fin (2 * n) → Fin (2 * n) // (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i)}

/-- A chord diagram is 3-noncrossing (avoids `abcabc`) if no three chords
mutually cross. -/
def IsThreeNoncrossing {n : ℕ} (m : PerfectMatching n) : Prop :=
  ¬ ∃ a b c : Fin (2 * n),
      a < b ∧ b < c ∧ c < m.1 a ∧ m.1 a < m.1 b ∧ m.1 b < m.1 c

/-- The type of 3-noncrossing perfect matchings on `Fin (2 * n)`. -/
def Matching3NC (n : ℕ) : Type :=
  {m : PerfectMatching n // IsThreeNoncrossing m}

/-- The left endpoints of the chords of `m`, indexing the `n` chords. -/
def LeftEndpoint {n : ℕ} (m : PerfectMatching n) : Type :=
  {i : Fin (2 * n) // i < m.1 i}

/-- The chord-crossing graph on the `n` chords of `m`. -/
def crossingGraph {n : ℕ} (m : PerfectMatching n) : SimpleGraph (LeftEndpoint m) where
  Adj u v :=
    (u.1 < v.1 ∧ v.1 < m.1 u.1 ∧ m.1 u.1 < m.1 v.1) ∨
    (v.1 < u.1 ∧ u.1 < m.1 v.1 ∧ m.1 v.1 < m.1 u.1)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> exact lt_irrefl _ h1⟩

/-- A perfect matching is connected if its chord-crossing graph is connected. -/
def IsConnectedMatching {n : ℕ} (m : PerfectMatching n) : Prop :=
  (crossingGraph m).Connected

/-- The number of connected 3-noncrossing perfect matchings on `[2n]`. -/
noncomputable def connectedMatchingCount (n : ℕ) : ℕ :=
  Nat.card {m : Matching3NC n // IsConnectedMatching m.1}

/-- The region signature of exterior circle segment `k` (between point `k` and
point `k + 1 (mod 2n)`) relative to all chords of `m`. Two exterior circle
segments lie in the same region of the chord subdivision iff no chord separates
them, i.e. they have the same `extRegion` signature. -/
def extRegion {n : ℕ} (m : PerfectMatching n) (k : Fin (2 * n)) (i : Fin (2 * n)) : Bool :=
  decide (i < m.1 i ∧ i ≤ k ∧ k < m.1 i)

/-- Knuth's biconnectivity condition (`squaregraph.w`): a 3-noncrossing chord
diagram defines a biconnected squaregraph iff no region contains more than one
exterior circle segment. -/
def IsBiconnectedSquaregraph {n : ℕ} (m : Matching3NC n) : Prop :=
  Function.Injective (extRegion m.1)

/-- OEIS A194091: the number of labeled biconnected squaregraphs with perimeter `2n`
(for `n ≥ 1`, with `a194091 0 = 0`). -/
noncomputable def a194091 (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {m : Matching3NC n // IsBiconnectedSquaregraph m}

/-- OEIS A005700: `C_n * C_{n+2} - C_{n+1}^2`, where `C_k` is the `k`-th Catalan number. -/
def a005700 (n : ℕ) : ℕ :=
  catalan n * catalan (n + 2) - catalan (n + 1) ^ 2

/-- The ordinary generating function `A(x) = ∑_{n ≥ 1} a(n) x^n` of OEIS A194091. -/
noncomputable def seriesA : PowerSeries ℤ :=
  PowerSeries.mk fun n => (a194091 n : ℤ)

/-- The ordinary generating function `T(x) = ∑_{n ≥ 0} A005700(n) x^n` of OEIS A005700. -/
noncomputable def seriesT : PowerSeries ℤ :=
  PowerSeries.mk fun n => (a005700 n : ℤ)

/-- All three OEIS A194091 conjectures of Michael D. Weiner:
(1) `a(n)` equals the number of connected 3-noncrossing perfect matchings on `[2n]` for all `n ≥ 1`;
(2) `A(x * T(x)^2) = T(x) - 1`;
(3) the eight conjectured values `a(11), ..., a(18)`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a194091 n = connectedMatchingCount n) ∧
    PowerSeries.subst (PowerSeries.X * seriesT ^ 2) seriesA = seriesT - 1 ∧
    a194091 11 = 23031395 ∧
    a194091 12 = 218862682 ∧
    a194091 13 = 2134993642 ∧
    a194091 14 = 21301755122 ∧
    a194091 15 = 216752986922 ∧
    a194091 16 = 2243977451994 ∧
    a194091 17 = 23590001630055 ∧
    a194091 18 = 251411579942151 := by
  sorry

end OMA.S_oeis_a194091
