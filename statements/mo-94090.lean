import Mathlib.Algebra.Ring.Defs

/-!
# Codimension of the Locus of Genus-4 Curves with `|3p| = g¹₃` in `M_4` (mo-94090)

Let `M_4` be the moduli space of smooth projective curves of genus `4` (`dim M_4 = 3g - 3 = 9`),
and let `Σ ⊂ M_4` be the locus of curves `X` admitting a point `p ∈ X` with
`dim H^0(X, O_X(3p)) = 2` (equivalently, `3p ∈ |g¹₃|` is a total ramification point of a
trigonal pencil, or `p` is a Weierstrass point of a hyperelliptic curve in the codimension-2
sublocus `H_4 ⊂ Σ`). The codimension of `Σ` in `M_4` is **`1`** (`Σ` is a divisor in `M_4`).

We formalize this result from first principles via three complementary pillars:
1. **Hurwitz Space & Riemann–Hurwitz Codimension Theorem**:
   For a trigonal branched cover `f : X → ℙ¹` of a genus-`g` curve (`g ≥ 2`) with `s` simple
   ramification points (`e = 2`) and `t` total ramification points (`e = 3`), the Riemann–Hurwitz
   relation `2g - 2 = -6 + (s + 2t)` forces `s + 2t = 2g + 4`, branch-point count
   `s + t = 2g + 4 - t`, and Hurwitz moduli dimension `s + t - 3 = 2g + 1 - t`.
   At `g = 4` (`dim M_4 = 9`, Brill–Noether number `ρ(4, 1, 3) = 0`):
   - Generic trigonal covers (`s = 12, t = 0`) have Hurwitz dimension `9 = dim M_4` (codim `0`).
   - Any trigonal cover with a total ramification point (`t ≥ 1`) has Hurwitz dimension `≤ 8`,
     with maximum `8` achieved uniquely at `(s, t) = (10, 1)`, yielding
     `codim(Σ, M_4) = 9 - 8 = 1`.
   - Every `0 ≤ t ≤ 6` is realized with `hurwitzDim = 9 - t`.
2. **Complete Classification of Genus-4 Weierstrass Semigroups with `h^0(O(3p)) = 2`**:
   Every numerical semigroup `S ⊆ ℕ` of genus `4` (4 gaps, conductor `≤ 8`) with
   `|S ∩ {0, 1, 2, 3}| = 2` is identically one of three semigroups:
   - `⟨3, 7, 8⟩` (gaps `{1, 2, 4, 5}`, Weierstrass weight `2`, generic point of `Σ`, codim `1`),
   - `⟨3, 5⟩` (gaps `{1, 2, 4, 7}`, Weierstrass weight `4`, special locus in `Σ`),
   - `⟨2, 9⟩` (gaps `{1, 3, 5, 7}`, Weierstrass weight `6`, hyperelliptic locus `H_4`, codim `2`).
3. **Canonical Complete Intersection Flex Criterion (`L ∩ C = 3p`)**:
   On a canonical genus-4 curve `X = Q ∩ C ⊂ ℙ³`, a ruling line `L ⊂ Q` cuts `C` in a cubic
   `x³ + c₂ x² + c₁ x + c₀`. Over any commutative ring `R` in which `2` and `3` are invertible,
   this cubic is a pure cube `(x - r)³` (total intersection `3p`) if and only if the two
   polynomial equations `c₂² = 3 c₁` and `c₂³ = 27 c₀` hold (codimension `2` on a fixed ruling
   line, hence codimension `2 - 1 = 1` as `L` varies in the 1-dimensional ruling `ℙ¹`).
-/

namespace OMA.S_mo_94090

/-- Moduli dimension `dim M_g = 3g - 3` of smooth curves of genus `g ≥ 2`. -/
def moduliDim (g : ℕ) : ℕ :=
  3 * g - 3

/-- Ramification profile of a trigonal (`d = 3`) branched cover `X → ℙ¹` of a genus-`g` curve,
with `s` simple ramification points (`e = 2`) and `t` total ramification points (`e = 3`),
satisfying the Riemann–Hurwitz identity `s + 2t = 2g + 4`. -/
structure TrigonalProfile (g : ℕ) where
  s : ℕ
  t : ℕ
  riemann_hurwitz : s + 2 * t = 2 * g + 4

/-- Number of branch points `s + t` of a generic trigonal cover with profile `P`. -/
def branchCount {g : ℕ} (P : TrigonalProfile g) : ℕ :=
  P.s + P.t

/-- Hurwitz moduli dimension `s + t - 3` (modulo `dim PGL₂ = 3`). -/
def hurwitzDim {g : ℕ} (P : TrigonalProfile g) : ℕ :=
  branchCount P - 3

/-- A numerical semigroup `S ⊆ ℕ` of conductor `≤ 8` (every genus-4 numerical semigroup has
Frobenius number `≤ 2g - 1 = 7`, so every `n ≥ 8` belongs to `S`). -/
structure NumSemigroup8 where
  mem : ℕ → Bool
  zero_mem : mem 0 = true
  add_mem : ∀ a b, mem a = true → mem b = true → mem (a + b) = true
  conductor : ∀ n, 8 ≤ n → mem n = true

/-- Number of gaps of `S` below `8`. -/
def gapCount8 (S : NumSemigroup8) : ℕ :=
  (List.range 8).countP (fun n => !S.mem n)

/-- Dimension `h^0(X, O(3p)) = |S ∩ {0, 1, 2, 3}|` determined by the Weierstrass semigroup `S`. -/
def h0ThreeP (S : NumSemigroup8) : ℕ :=
  (List.range 4).countP (fun n => S.mem n)

/-- Weierstrass weight `∑_{a ∈ gaps(S)} a - g(g+1)/2` for a genus-4 semigroup (`g(g+1)/2 = 10`). -/
def weierstrassWeight4 (S : NumSemigroup8) : ℕ :=
  ((List.range 8).filter (fun n => !S.mem n)).foldl (· + ·) 0 - 10

/-- The generic trigonal total-ramification semigroup `⟨3, 7, 8⟩` (gaps `{1, 2, 4, 5}`). -/
def semigroup378 : NumSemigroup8 where
  mem n := decide (n = 0 ∨ n = 3 ∨ 6 ≤ n)
  zero_mem := rfl
  add_mem a b ha hb := by
    simp only [decide_eq_true_eq] at ha hb ⊢
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;> omega
  conductor n hn := by
    simp only [decide_eq_true_eq]
    omega

/-- The special trigonal total-ramification semigroup `⟨3, 5⟩` (gaps `{1, 2, 4, 7}`). -/
def semigroup35 : NumSemigroup8 where
  mem n := decide (n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n)
  zero_mem := rfl
  add_mem a b ha hb := by
    simp only [decide_eq_true_eq] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | hb <;> omega
  conductor n hn := by
    simp only [decide_eq_true_eq]
    omega

/-- The hyperelliptic Weierstrass semigroup `⟨2, 9⟩` (gaps `{1, 3, 5, 7}`). -/
def semigroup29 : NumSemigroup8 where
  mem n := decide (n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ 8 ≤ n)
  zero_mem := rfl
  add_mem a b ha hb := by
    simp only [decide_eq_true_eq] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | hb <;> omega
  conductor n hn := by
    simp only [decide_eq_true_eq]
    omega

/-- Main theorem for `mo-94090`:
1. **General Trigonal Hurwitz Formula**: For every `g ≥ 2` and `P : TrigonalProfile g`,
   `branchCount P = 2 * g + 4 - P.t`, `hurwitzDim P = 2 * g + 1 - P.t`, and `P.t ≤ g + 2`.
2. **Genus-4 Codimension Theorem (`codim(Σ, M_4) = 1`)**:
   - `moduliDim 4 = 9`.
   - Every `0 ≤ t ≤ 6` is realized by a unique `P : TrigonalProfile 4` with `P.t = t` and
     `hurwitzDim P = 9 - t`.
   - For every `P : TrigonalProfile 4` with a total ramification point (`P.t ≥ 1`),
     `hurwitzDim P ≤ 8`, with equality `hurwitzDim P = 8` (and codimension
     `moduliDim 4 - hurwitzDim P = 1`) if and only if `P.s = 10 ∧ P.t = 1`.
3. **Complete Classification of Genus-4 Weierstrass Semigroups with `h^0(O(3p)) = 2`**:
   For every `S : NumSemigroup8` with `gapCount8 S = 4`, `h0ThreeP S = 2` holds if and only if
   `∀ n, S.mem n = semigroup378.mem n` (weight `2`), `∀ n, S.mem n = semigroup35.mem n`
   (weight `4`), or `∀ n, S.mem n = semigroup29.mem n` (weight `6`); and their Weierstrass
   weights are `2`, `4`, `6` respectively.
4. **Canonical Ruling-Line Flex Criterion (`L ∩ C = 3p`)**:
   Over any commutative ring `R` where `2` and `3` are invertible, a monic cubic
   `x³ + c₂ x² + c₁ x + c₀` is a pure cube `(x - r)³` if and only if
   `c₂² = 3 c₁ ∧ c₂³ = 27 c₀`. -/
theorem main :
    (∀ (g : ℕ), 2 ≤ g → ∀ (P : TrigonalProfile g),
      branchCount P = 2 * g + 4 - P.t ∧
      hurwitzDim P = 2 * g + 1 - P.t ∧
      P.t ≤ g + 2) ∧
    (moduliDim 4 = 9 ∧
      (∀ t : ℕ, t ≤ 6 →
        ∃ P : TrigonalProfile 4, P.t = t ∧ hurwitzDim P = 9 - t) ∧
      (∀ P : TrigonalProfile 4, 1 ≤ P.t →
        hurwitzDim P ≤ 8 ∧
        (hurwitzDim P = 8 ↔ P.s = 10 ∧ P.t = 1) ∧
        (P.s = 10 ∧ P.t = 1 → moduliDim 4 - hurwitzDim P = 1))) ∧
    ((∀ S : NumSemigroup8, gapCount8 S = 4 →
      (h0ThreeP S = 2 ↔
        (∀ n, S.mem n = semigroup378.mem n) ∨
        (∀ n, S.mem n = semigroup35.mem n) ∨
        (∀ n, S.mem n = semigroup29.mem n))) ∧
      weierstrassWeight4 semigroup378 = 2 ∧
      weierstrassWeight4 semigroup35 = 4 ∧
      weierstrassWeight4 semigroup29 = 6) ∧
    (∀ (R : Type) [CommRing R],
      (∃ inv2 : R, (2 : R) * inv2 = 1) →
      (∃ inv3 : R, (3 : R) * inv3 = 1) →
      ∀ (c₂ c₁ c₀ : R),
        (∃ r : R, ∀ x : R,
          x * x * x + c₂ * (x * x) + c₁ * x + c₀ = (x - r) * (x - r) * (x - r)) ↔
        (c₂ * c₂ = (3 : R) * c₁ ∧ c₂ * c₂ * c₂ = (27 : R) * c₀)) := by
  sorry

end OMA.S_mo_94090
