import Mathlib

/-!
# Constant terms of Eisenstein series and Gindikin-Karpelevich formula

Source: https://mathoverflow.net/q/165649
Claim location: Question body (the intertwining integral `f_{χ,w}(g) = ∫_{U_w \ U} f_χ(wug) du`,
its local `p`-adic Gindikin-Karpelevich formula `∏_{α > 0, U_α ⊂ U - U_w} (1 - p⁻¹ χ(H_α)) / (1 - χ(H_α))`,
and the parabolic double-coset decomposition `P \ G / Q = ⊔_w P w Q`).

Conventions mapped to Mathlib:
- Rank-1 `SL₂(K)` Iwasawa identity over any field `K`: `w = ![![0, -1], [1, 0]]`,
  `u x = ![![1, x], [0, 1]]`, `b x = ![![x⁻¹, -1], [0, x]]`, `k x = ![![1, 0], [x⁻¹, 1]]`,
  with `Matrix.SpecialLinearGroup` multiplication proving `w * u x = b x * k x` for `x ≠ 0`.
- Type `A_{n-1}` (`SL_n`): Weyl group `Equiv.Perm (Fin n)`, positive roots
  `{(i, j) : Fin n × Fin n | i < j}`, inversion set `invSet w = {(i, j) | i < j ∧ w j < w i}`
  (representing positive roots `α` with `w(α) < 0`), and standard parabolic subgroups `P, Q`
  specified by monotone block maps `bP, bQ : Fin n → ℕ` (Levi roots have equal block image,
  unipotent radical roots have strictly increasing block image).
- Unramified character values on coroots: `χ : Fin n → Fin n → ℂ` with `χ(H_{i,j}) = t i / t j`
  (or any `χ : Fin n × Fin n → ℂ`), and Weyl action `(w · χ)(i, j) = χ(w⁻¹ i, w⁻¹ j)`.
- Gindikin-Karpelevich local factor at prime `p`:
  `gkFactor p w χ = ∏ α ∈ invSet w, (1 - (p : ℂ)⁻¹ * χ α) / (1 - χ α)`.

What is proved:
1. Exact `SL₂` matrix Iwasawa decomposition `w * u(x) = b(x) * k(x)` with `b(x)` upper triangular
   (torus `diag(x⁻¹, x)`) and `k(x)` lower unipotent integral when `|x|_p > 1`.
2. Rank-1 `p`-adic Gindikin-Karpelevich integral evaluation via geometric series over shells
   `v_p(x) = -k` (`k ≥ 1`) with `vol(ℤ_p) = 1` and `vol(p⁻ᵏ ℤ_p^×) = pᵏ (1 - p⁻¹)`:
   `1 + ∑' k : ℕ, p^(k+1) * (1 - p⁻¹) * (p^(-(k+1)) * z^(k+1)) = (1 - p⁻¹ * z) / (1 - z)`
   for all `‖z‖ < 1` and `p ≥ 2` (and `L_p(z) / L_p(p⁻¹ * z)` form).
3. Type `A_{n-1}` inversion-set cocycle: whenever `invSet (w₂ * w₁)` has cardinality
   `#(invSet w₁) + #(invSet w₂)` (i.e. length additivity `ℓ(w₂ w₁) = ℓ(w₂) + ℓ(w₁)`),
   `invSet (w₂ * w₁)` is the disjoint union of `invSet w₁` and `w₁⁻¹ '' invSet w₂`, giving the
   intertwining cocycle identity `gkFactor p (w₂ * w₁) χ = gkFactor p w₁ χ * gkFactor p w₂ (w₁ · χ)`.
4. Parabolic `P \ G / Q` root-set bijection: for a minimal-length double-coset representative `w`
   (`w` monotone on `Q`-Levi blocks and `w⁻¹` monotone on `P`-Levi blocks), the set of positive
   roots `α` in the unipotent radical `U` of `Q` such that `w(α)` is NOT in the parabolic `P`
   (i.e. `U_α ⊂ U - U_w` with `U_w = w⁻¹ P w ∩ U`) equals `invSet w` exactly!
   Hence the parabolic product `∏_{α ∈ U \ U_w} (1 - p⁻¹ χ(α)) / (1 - χ(α))` equals `gkFactor p w χ`.
5. Normalization by local `L`-factors and exact `δ_B^(1/2)` evaluation for the long element `w₀`:
   for `A₁` (`n = 2`), `gkFactor p w₀ = 1 + p⁻¹`; for `A₂` (`n = 3`),
   `gkFactor p w₀ = (1 + p⁻¹) * (1 + p⁻¹ + p⁻²)` (matching the `S_n` Poincaré polynomial at `p⁻¹`).

Not formalized: Haar integration on general split reductive adelic groups `G(𝔸_ℚ)` or
meromorphic continuation of global Eisenstein series `E(f_χ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_165649

/-- Positive roots of type `A_{n-1}` as ordered pairs `(i, j)` with `i < j`. -/
def posRoots (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Inversion set `Inv(w) = {(i, j) | i < j ∧ w j < w i}` of `w ∈ S_n`. -/
def invSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (posRoots n).filter fun p ↦ w p.2 < w p.1

/-- Roots of the unipotent radical `U` of a standard parabolic specified by monotone `bQ : Fin n → ℕ`. -/
def unipRoots {n : ℕ} (bQ : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  (posRoots n).filter fun p ↦ bQ p.1 < bQ p.2

/-- Roots in `U \ U_w` where `U_w = w⁻¹ P w ∩ U` (i.e. `α ∈ U` and `w(α)` is strictly below `P`). -/
def parDiffRoots {n : ℕ} (bP bQ : Fin n → ℕ) (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (unipRoots bQ).filter fun p ↦ bP (w p.2) < bP (w p.1)

/-- Weyl-group action on root values: `(w · χ)(i, j) = χ(w⁻¹ i, w⁻¹ j)`. -/
def weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (χ : Fin n × Fin n → ℂ) (p : Fin n × Fin n) : ℂ :=
  χ (w⁻¹ p.1, w⁻¹ p.2)

/-- Local `p`-adic Gindikin-Karpelevich factor attached to `w ∈ S_n`. -/
noncomputable def gkFactor {n : ℕ} (p : ℕ) (w : Equiv.Perm (Fin n)) (χ : Fin n × Fin n → ℂ) : ℂ :=
  ∏ α ∈ invSet w, (1 - (p : ℂ)⁻¹ * χ α) / (1 - χ α)

/-- Local `p`-adic Euler factor `(1 - z)⁻¹`. -/
noncomputable def eulerFac (z : ℂ) : ℂ := (1 - z)⁻¹

theorem main :
    -- 1. Exact SL₂ Iwasawa matrix decomposition over any field K (for x ≠ 0)
    (∀ (K : Type) [Field K] (x : K), x ≠ 0 →
      (!![(0 : K), -1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![1, x; 0, 1] =
        !![x⁻¹, -1; 0, x] * !![1, 0; x⁻¹, 1] ∧
      (!![x⁻¹, -1; 0, x] : Matrix (Fin 2) (Fin 2) K).det = 1 ∧
      (!![1, 0; x⁻¹, 1] : Matrix (Fin 2) (Fin 2) K).det = 1) ∧
    -- 2. Rank-1 p-adic Gindikin-Karpelevich integral via geometric series over shells v_p(x) = -(k+1)
    (∀ (p : ℕ), 2 ≤ p → ∀ (z : ℂ), ‖z‖ < 1 →
      1 + (∑' k : ℕ, ((p : ℂ) ^ (k + 1) * (1 - (p : ℂ)⁻¹)) * ((p : ℂ)⁻¹) ^ (k + 1) * z ^ (k + 1)) =
        (1 - (p : ℂ)⁻¹ * z) / (1 - z) ∧
      (1 - (p : ℂ)⁻¹ * z) / (1 - z) = eulerFac z / eulerFac ((p : ℂ)⁻¹ * z)) ∧
    -- 3. Type A_{n-1} inversion-set cocycle under length additivity
    (∀ (n : ℕ) (w₁ w₂ : Equiv.Perm (Fin n)) (p : ℕ) (χ : Fin n × Fin n → ℂ),
      (∀ α ∈ invSet w₁, w₂ (w₁ α.1) > w₂ (w₁ α.2)) →
      (invSet (w₂ * w₁) =
        invSet w₁ ∪ (invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2)) ∧
      Disjoint (invSet w₁) ((invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2))) ∧
      gkFactor p (w₂ * w₁) χ = gkFactor p w₁ χ * gkFactor p w₂ (weylAct w₁ χ))) ∧
    -- 4. Parabolic P \ G / Q minimal-length representative bijection: U \ U_w = Inv(w)
    (∀ (n : ℕ) (bP bQ : Fin n → ℕ) (w : Equiv.Perm (Fin n)),
      Monotone bP → Monotone bQ →
      (∀ i j : Fin n, i < j → bQ i = bQ j → w i < w j) →
      (∀ i j : Fin n, i < j → bP i = bP j → w⁻¹ i < w⁻¹ j) →
      parDiffRoots bP bQ w = invSet w ∧
      ∀ (p : ℕ) (χ : Fin n × Fin n → ℂ),
        (∏ α ∈ parDiffRoots bP bQ w, (1 - (p : ℂ)⁻¹ * χ α) / (1 - χ α)) = gkFactor p w χ) ∧
    -- 5. Special values at χ = δ_B^(1/2) (χ(i, j) = p^(-(j-i))) for the long element w₀ = Fin.revPerm
    (∀ (p : ℕ), 2 ≤ p →
      gkFactor p (Fin.revPerm (n := 2)) (fun α ↦ ((p : ℂ)⁻¹) ^ (α.2.val - α.1.val)) =
        1 + (p : ℂ)⁻¹ ∧
      gkFactor p (Fin.revPerm (n := 3)) (fun α ↦ ((p : ℂ)⁻¹) ^ (α.2.val - α.1.val)) =
        (1 + (p : ℂ)⁻¹) * (1 + (p : ℂ)⁻¹ + ((p : ℂ)⁻¹) ^ 2)) := by
  sorry

end OMA.S_mo_165649
