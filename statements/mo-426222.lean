import Mathlib

/-!
# Polarized K3 surfaces in Fano threefolds and weighted projective degrees

Source: https://mathoverflow.net/questions/426222
- Question body: If a smooth K3 surface `S` is an anticanonical section of a smooth index-1
  Fano threefold `V` of Picard rank `1` (`Pic(V) = ℤ H_V`), then `h = H_V|_S` is a primitive
  ample divisor on `S` with `4 ≤ h^2 ≤ 22`. For `h^2 = 4, 6, 8`, `|h|` embeds `S` as a quartic
  `V(4) ⊂ P^3`, a complete intersection `V(2, 3) ⊂ P^4`, and `V(2, 2, 2) ⊂ P^5`, respectively.
- Comments [0], [0], and [0]: discusses weighted projective space `P(1, 1, 1, 3)` and notes
  an error in computing `h^2 = 12` for an element of `|O(2)|` on `P(1, 1, 1, 3)` (which embeds
  as a hyperplane section of `|O(2)|` on `P(1, 1, 1, 1, 3)`).

Formalized as exact self-contained theorems:
1. Complete-intersection K3 invariants (`V(d_1, ..., d_r) ⊂ P^{2 + r}`): canonical degree
   `∑ d_i - (r + 3) = 0`, degree `∏ d_i`, and sectional genus `h^2 / 2 + 1` for
   `V(4) ⊂ P^3` (`h^2 = 4, g = 3`), `V(2, 3) ⊂ P^4` (`h^2 = 6, g = 4`), and
   `V(2, 2, 2) ⊂ P^5` (`h^2 = 8, g = 5`).
2. Primitivity in even lattices: in any abelian group `P` with a bilinear pairing `B` that is
   even (`∀ x, 2 ∣ B x x`), if `h ∈ P` satisfies `B h h = 2 * k` and `k` is squarefree, then
   `h` is primitive (`h = n • D → n = 1 ∨ n = -1`). Applied to the genus/degree range
   `h^2 ∈ {4, 6, 8, 10, 12, 14, 16, 18, 20, 22}`, this certifies automatic primitivity for
   `k ∈ {2, 3, 5, 6, 7, 10, 11}` (`h^2 ∈ {4, 6, 10, 12, 14, 20, 22}`), and conversely exhibits
   explicit square factors dividing `k ∈ {4, 8, 9}` (`h^2 ∈ {8, 16, 18}`: `2^2 ∣ 4, 2^2 ∣ 8, 3^2 ∣ 9`).
3. Also proves that in any abelian group `P` with a bilinear pairing `B`, if `∃ C, B h C = 1`,
   then `h` is primitive regardless of `h^2`.
4. Weighted projective adjunction & degree for `P(1, 1, 1, 3)`:
   `-K = ∑ w_i = 6`, so the anticanonical degree is `6^3 / (1*1*1*3) = 72 ≠ 12`, and a
   degree-`2` hypersurface `S ∈ |O(2)|` has `O(1)^2 = 2 / 3` (whereas a degree-`6` K3
   hypersurface `w^2 = f_6` in `P(1, 1, 1, 3)` has `O(1)^2 = 6 / 3 = 2`, not `12`).
   Moreover, any complete-intersection K3 in `P^{2 + r}` (`d_i ≥ 2`) satisfies
   `∏ d_i ∈ {4, 6, 8}` (so `h^2 ≥ 10` cannot be a projective complete intersection!).

Not formalized: moduli stacks of polarized K3 surfaces, Atiyah extensions, or smoothings of
singular Fano threefolds.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_426222

/-- Primitivity of an element `h` in an abelian group `P`: `h = n • D → n = ±1`. -/
def IsPrimitive {P : Type u} [AddCommGroup P] (h : P) : Prop :=
  ∀ (n : ℤ) (D : P), h = n • D → n = 1 ∨ n = -1

/-- Weighted degree `d / ∏ w_i` (as a rational number) of a hypersurface in weighted projective space. -/
def weightedHypDeg (w : List ℕ) (d : ℕ) : ℚ :=
  (d : ℚ) / (w.prod : ℚ)

theorem main : ((4 = 4 ∧ (4 : ℤ) - (1 + 3) = 0 ∧ (4 : ℤ) / 2 + 1 = 3) ∧ (2 * 3 = 6 ∧ (2 + 3 : ℤ) - (2 + 3) = 0 ∧ (6 : ℤ) / 2 + 1 = 4) ∧ (2 * 2 * 2 = 8 ∧ (2 + 2 + 2 : ℤ) - (3 + 3) = 0 ∧ (8 : ℤ) / 2 + 1 = 5)) ∧ (∀ (d : List ℕ), d ≠ [] → (∀ x ∈ d, 2 ≤ x) → d.sum = d.length + 3 → d.prod ∈ ({4, 6, 8} : Finset ℕ)) ∧ (∀ (P : Type u) [AddCommGroup P] (B : P →+ P →+ ℤ) (h : P) (k : ℤ), (∀ x : P, 2 ∣ B x x) → B h h = 2 * k → Squarefree k → IsPrimitive h) ∧ (∀ (P : Type u) [AddCommGroup P] (B : P →+ P →+ ℤ) (h C : P), B h C = 1 → IsPrimitive h) ∧ (Squarefree (2 : ℤ) ∧ Squarefree (3 : ℤ) ∧ Squarefree (5 : ℤ) ∧ Squarefree (6 : ℤ) ∧ Squarefree (7 : ℤ) ∧ Squarefree (10 : ℤ) ∧ Squarefree (11 : ℤ) ∧ (2 : ℤ) ^ 2 ∣ 4 ∧ (2 : ℤ) ^ 2 ∣ 8 ∧ (3 : ℤ) ^ 2 ∣ 9) ∧ (weightedHypDeg [1, 1, 1, 3] (6 ^ 3) = 72 ∧ weightedHypDeg [1, 1, 1, 3] (6 ^ 3) ≠ 12 ∧ weightedHypDeg [1, 1, 1, 3] 2 = 2 / 3 ∧ weightedHypDeg [1, 1, 1, 3] 6 = 2 ∧ weightedHypDeg [1, 1, 1, 3] 6 ≠ 12) := by sorry

end OMA.S_mo_426222
