import Mathlib

/-!
# Exceptional Mukai vector `v = (2, M, -1)` on a polarized K3 surface

Source: https://mathoverflow.net/questions/426238
- Question body: On a polarized K3 surface `(X, L)` with a line bundle `M` satisfying
  `M^2 = -6`, `M · L = 0`, and `h^0(M) = h^2(M) = 0` (`h^1(M) = 1`), the bundle `E = O_X ⊕ M`
  is `μ_L`-semistable with Mukai vector `v(E) = (2, M, -1)` satisfying `v(E)^2 = -2`
  (exceptional), `ext^i(E, E) = 2` for `i = 0, 1, 2`. By Kuleshov's result, there is also a
  simple `μ_L`-semistable bundle `F` with `v(F) = v(E)` (`ext^0 = ext^2 = 1`, `ext^1 = 0`),
  arising as a nontrivial extension `0 → O_X → F → M → 0`.

Formalized as exact self-contained theorems on the Mukai lattice `ℤ × L × ℤ` (for any
abelian group `L` with symmetric bilinear pairing `B : L →+ L →+ ℤ`):
1. `mukaiPair B (r₁, c₁, s₁) (r₂, c₂, s₂) = B c₁ c₂ - r₁ s₂ - r₂ s₁` is symmetric and
   biadditive.
2. For `M ∈ L` with `B M M = -6`, setting `vO = (1, 0, 1)`, `vM = (1, M, -2)`, and
   `vE = vO + vM = (2, M, -1)`:
   - `vO^2 = -2`, `vM^2 = -2`, `vE^2 = -2` (all three are exceptional), and `⟨vO, vM⟩ = 1`.
3. Uniqueness of `M^2 = -6`: for any `k : ℤ` and `M ∈ L` with `B M M = -2 k`, the direct-sum
   Mukai vector `vO + (1, M, 1 - k) = (2, M, 2 - k)` satisfies `v^2 = -2 ↔ k = 3` (i.e. `M^2 = -6`).
4. Euler-characteristic / `ext^i` arithmetic:
   - `h^0 - h^1 + h^2 = -⟨vO, vM⟩ = -1` with `h^0 = h^2 = 0` forces `h^1 = 1`;
   - `ext^i(E, E) = ext^i(O, O) + ext^i(O, M) + ext^i(M, O) + ext^i(M, M)` gives `(2, 2, 2)`
     with alternating sum `2 = -vE^2`;
   - for any simple sheaf `F` with `v(F) = vE` (`ext^0 = ext^2 = 1` and
     `ext^0 - ext^1 + ext^2 = -vE^2`), we get `ext^1 = 0` (rigidity).
5. Slope `μ_L(r, c) = (B c L : ℚ) / (r : ℚ)`: when `B M L = 0`, we have
   `μ_L(O) = μ_L(M) = μ_L(E) = 0`, so `O` destabilizes neither `E` nor any extension `F`
   of `M` by `O`, yet prevents both from being strictly `μ_L`-stable (`μ_L(O) = μ_L(F)`).

Not formalized: moduli stacks of semistable sheaves, Kuleshov's theorem, or S-equivalence /
non-reduced scheme structures on `M_L(v)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_426238

/-- Mukai pairing on `ℤ × L × ℤ` associated to a bilinear pairing `B` on `L`. -/
def mukaiPair {L : Type u} [AddCommGroup L] (B : L →+ L →+ ℤ)
    (v w : ℤ × L × ℤ) : ℤ :=
  B v.2.1 w.2.1 - v.1 * w.2.2 - w.1 * v.2.2

/-- Slope `μ_L(r, c) = (c · L) / r` as a rational number. -/
def slopeOf {L : Type u} [AddCommGroup L] (B : L →+ L →+ ℤ) (H : L) (r : ℤ) (c : L) : ℚ :=
  (B c H : ℚ) / (r : ℚ)

theorem main : (∀ (L : Type u) [AddCommGroup L] (B : L →+ L →+ ℤ), (∀ x y, B x y = B y x) → ∀ u v w : ℤ × L × ℤ, mukaiPair B u v = mukaiPair B v u ∧ mukaiPair B (u + v) w = mukaiPair B u w + mukaiPair B v w) ∧ (∀ (L : Type u) [AddCommGroup L] (B : L →+ L →+ ℤ) (M : L), B M M = -6 → let vO : ℤ × L × ℤ := (1, 0, 1); let vM : ℤ × L × ℤ := (1, M, -2); let vE : ℤ × L × ℤ := vO + vM; vE = (2, M, -1) ∧ mukaiPair B vO vO = -2 ∧ mukaiPair B vM vM = -2 ∧ mukaiPair B vE vE = -2 ∧ mukaiPair B vO vM = 1) ∧ (∀ (L : Type u) [AddCommGroup L] (B : L →+ L →+ ℤ) (M : L) (k : ℤ), B M M = -2 * k → (mukaiPair B (2, M, 2 - k) (2, M, 2 - k) = -2 ↔ k = 3)) ∧ (∀ h0 h1 h2 : ℤ, h0 = 0 → h2 = 0 → h0 - h1 + h2 = -1 → h1 = 1) ∧ (1 + 0 + 0 + 1 = 2 ∧ 0 + 1 + 1 + 0 = 2 ∧ (2 : ℤ) - 2 + 2 = 2) ∧ (∀ e0 e1 e2 : ℤ, e0 = 1 → e2 = 1 → e0 - e1 + e2 = 2 → e1 = 0) ∧ (∀ (L : Type u) [AddCommGroup L] (B : L →+ L →+ ℤ) (H M : L), B M H = 0 → slopeOf B H 1 0 = 0 ∧ slopeOf B H 1 M = 0 ∧ slopeOf B H 2 M = 0 ∧ ¬ (slopeOf B H 1 0 < slopeOf B H 2 M)) := by sorry

end OMA.S_mo_426238
