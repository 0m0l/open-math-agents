import Mathlib

/-!
# Kirby diagram linking matrix and framing for gluing along the lens space `L(p, 1)`

Source: https://mathoverflow.net/questions/391644
- Question body: Given a knot `K` with framing `k`, a meridian `m = m_0` with framing `-1`,
  and a linear chain of unknots `m_1, ..., m_{p-1}` with framings `-2` linked as Hopf links,
  `Y = N(U_i S_i)` has boundary `L(p, -p + 1) ≅ L(p, 1)`, and `Z` is a 2-handle attached
  along an unknot with framing `+p` (also bounding `L(p, 1)`). Asks whether the framing of
  `m` in `(X - Y) ∪ Z` is `0` or `-1`.
- Comment [1]: answers that the framing is `0`, and notes this can be checked by a
  determinant computation (computing `|H_1(∂)|`) in the case when there is no `K`.

Formalized as exact self-contained theorems on the linking matrices:
1. `negCartanA n` (the `-2`-framed `A_n` plumbing matrix of `Y` for `n = p - 1`) satisfies
   `det (negCartanA n) = (-1)^n * (n + 1)` and has cokernel
   `(Fin n → ℤ) ⧸ range (negCartanA n).mulVecLin ≃+ ZMod (n + 1)` (modeling `H_1(L(p, 1)) ≅ ℤ/pℤ`).
2. `chainX p` (the linking matrix of `X` without `K`: `m_0` framed `-1`, `m_1..m_{p-1}` framed `-2`)
   satisfies `det (chainX p) = (-1)^p`, hence `|(chainX p).det| = 1` (modeling `H_1(∂X) = 0`).
3. `chainXK p k` (the linking matrix of `X` with `K` framed `k`) satisfies
   `det (chainXK p k) = (-1)^p * (k + p)`.
4. `gluedZ p f₀` (`![![f₀, 1], ![1, p]]`, the linking matrix of `(X - Y) ∪ Z` without `K`)
   satisfies `det (gluedZ p f₀) = f₀ * p - 1`. Thus for `p ≥ 3`,
   `|det (gluedZ p f₀)| = 1 ↔ f₀ = 0`; for `p ≥ 1`, `f₀ = -1` gives `|det| = p + 1 ≠ 1`;
   and for `p ≥ 3`, `f₀ = 1` gives `|det| = p - 1 ≠ 1`.
5. `gluedZK p f₀ k` (`![![k, 1, 0], ![1, f₀, 1], ![0, 1, p]]`, with knot `K` framed `k`)
   satisfies `det (gluedZK p 0 k) = -(k + p)` (matching `|det (chainXK p k)| = |k + p|` for all
   `p : ℕ, k : ℤ`), whereas for `p ≥ 3` and `k ≠ 0`, `|det (gluedZK p (-1) k)| ≠ |det (chainXK p k)|`.

Not formalized: the 3-manifold homeomorphism `∂Y ≅ L(p, 1)` or the full Kirby-calculus handle
slides for `(X - Y) ∪ Z`.

Credit: @yhay81
-/

namespace OMA.S_mo_391644

/-- Linking matrix of the linear chain of `n` unknots with framing `-2`. -/
def negCartanA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if i = j then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

/-- Linking matrix of `X` without `K`: `m_0` framed `-1` followed by `p - 1` unknots framed `-2`. -/
def chainX (p : ℕ) : Matrix (Fin p) (Fin p) ℤ :=
  fun i j =>
    if i = j then (if i.val = 0 then -1 else -2)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

/-- Linking matrix of `X` with `K` framed `k`, `m_0` framed `-1`, and `p - 1` unknots framed `-2`. -/
def chainXK (p : ℕ) (k : ℤ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
  fun i j =>
    if i = j then (if i.val = 0 then k else if i.val = 1 then -1 else -2)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

/-- Linking matrix of `(X - Y) ∪ Z` without `K`, meridian framing `f₀`, and `Z` framing `p`. -/
def gluedZ (p f₀ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![f₀, 1], ![1, p]]

/-- Linking matrix of `(X - Y) ∪ Z` with `K` framed `k`, meridian framing `f₀`, and `Z` framing `p`. -/
def gluedZK (p f₀ k : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![k, 1, 0], ![1, f₀, 1], ![0, 1, p]]

theorem main : (∀ n : ℕ, (negCartanA n).det = (-1 : ℤ) ^ n * (n + 1 : ℤ)) ∧ (∀ n : ℕ, Nonempty (((Fin n → ℤ) ⧸ LinearMap.range (negCartanA n).mulVecLin) ≃+ ZMod (n + 1))) ∧ (∀ p : ℕ, (chainX p).det = (-1 : ℤ) ^ p ∧ |(chainX p).det| = 1) ∧ (∀ (p : ℕ) (k : ℤ), (chainXK p k).det = (-1 : ℤ) ^ p * (k + (p : ℤ))) ∧ (∀ (p f₀ : ℤ), (gluedZ p f₀).det = f₀ * p - 1) ∧ (∀ (p f₀ : ℤ), 3 ≤ p → (|(gluedZ p f₀).det| = 1 ↔ f₀ = 0)) ∧ (∀ p : ℤ, 1 ≤ p → |(gluedZ p (-1)).det| ≠ 1) ∧ (∀ p : ℤ, 3 ≤ p → |(gluedZ p 1).det| ≠ 1) ∧ (∀ (p : ℕ) (k : ℤ), (gluedZK (p : ℤ) 0 k).det = -(k + (p : ℤ)) ∧ |(gluedZK (p : ℤ) 0 k).det| = |(chainXK p k).det|) ∧ (∀ (p : ℕ) (k : ℤ), 3 ≤ p → k ≠ 0 → |(gluedZK (p : ℤ) (-1) k).det| ≠ |(chainXK p k).det|) := by sorry

end OMA.S_mo_391644
