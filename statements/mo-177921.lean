import Mathlib.Data.Matrix.Mul

/-!
# Formalization of MathOverflow 177921

Title: Does GKZ's reflexivity theorem imply the Plücker formula?

In `math/0111179` (*A general Plücker formula*), Conan Leung proves that for
projective subvarieties `S₁, S₂ ⊆ ℙⁿ` with conormal varieties
`C_{S₁}, C_{S₂} ⊆ T*ℙⁿ` and dual varieties `S₁∨, S₂∨ ⊆ ℙⁿ*`,
```
  C_{S₁} · C_{S₂} + (C_{S₁} · ℙⁿ)(C_{S₂} · ℙⁿ) / ((-1)^(n+1) (n+1))
    = C_{S₁∨} · C_{S₂∨} + (C_{S₁∨} · ℙⁿ*)(C_{S₂∨} · ℙⁿ*) / ((-1)^(n+1) (n+1)).
```
The question asks why this is not a tautological consequence of GKZ reflexivity
`ℙ(C_S) = ℙ(C_{S∨}) ⊆ I ⊆ ℙⁿ × ℙⁿ*`, and whether GKZ reflexivity together with
the Mukai-flop intersection geometry of `T*ℙⁿ` and `T*ℙⁿ*` implies both the
general formula and the classical plane-curve Plücker formula
`deg(S∨) = d(d - 1) - 2δ - 3κ`.

Working directly on the `n`-dimensional space `Fin n → ℚ` of projectivized
conormal multidegrees `c = (c₀, ..., c_{n-1})` in `A^{n+1}(ℙⁿ × ℙⁿ*) ⊗ ℚ`
(in the linear-subspace conormal basis `e_r = [ℙ(C_{ℙʳ})] = h₁^{n-r} h₂^{r+1}`):
1. **Non-tautology**: For every `n ≥ 2`, neither the cotangent intersection
   pairing `cotangentPairing n` in `T*ℙⁿ` nor the zero-section intersection
   `zeroSectionPairing n` is individually invariant under the GKZ reflexivity
   involution `gkzDual n` (which reverses `(c₀, ..., c_{n-1})`), because `T*ℙⁿ`
   and `T*ℙⁿ*` are related by a nontrivial Mukai flop rather than an isomorphism.
2. **General Plücker formula**: For every `n ≥ 1` and all `c, d : Fin n → ℚ`,
   the Mukai-flop corrected pairing `pluckerPairing n` (orthogonal projection
   onto `[ℙⁿ]⊥` using `ℙⁿ · ℙⁿ = (-1)ⁿ(n+1)`) is strictly invariant under
   `gkzDual n`.
3. **Non-degeneracy and explicit inverse**: Unlike the degenerate cotangent
   pairing, `pluckerMatrix n` is invertible for every `n ≥ 1` with explicit
   integer anti-tridiagonal inverse `pluckerInvMatrix n`, uniquely determining
   all dual polar multidegrees from cotangent intersection numbers.
4. **General Kleiman–Piene–Leung dual degree formula & classical Plücker
   formula**: For every `n ≥ 2` and every `c : Fin n → ℚ`,
   `c 0 = zeroSectionPairing n c + 2 * cotangentPairing n c (e_{n-1}) + cotangentPairing n c (e_{n-2})`.
   In particular, for `n = 2` and a plane curve of degree `d = c 1` with `δ`
   nodes and `κ` cusps (so `zeroSectionPairing 2 c = (d^2 - 3d) - 2δ - 3κ`),
   this yields `c 0 = d * (d - 1) - 2 * δ - 3 * κ`.
-/

namespace OMA.S_mo_177921

/-- Standard basis vector `e_r = [ℙ(C_{ℙʳ})] = h₁^{n-r} h₂^{r+1}` in
`A^{n+1}(ℙⁿ × ℙⁿ*) ⊗ ℚ ≅ (Fin n → ℚ)`. -/
def stdBasis (n : ℕ) (r : Fin n) : Fin n → ℚ :=
  fun i => if i = r then 1 else 0

/-- GKZ reflexivity involution on projectivized conormal multidegrees induced by
the factor swap `ℙⁿ × ℙⁿ* ≃ ℙⁿ* × ℙⁿ` (`h₁ ↔ h₂`), reversing
`(c₀, ..., c_{n-1}) ↦ (c_{n-1}, ..., c₀)`. -/
def gkzDual (n : ℕ) (c : Fin n → ℚ) : Fin n → ℚ :=
  fun i => c ⟨n - 1 - i.1, by omega⟩

/-- Transverse intersection number `C_{ℙⁱ} ·_{T*ℙⁿ} C_{ℙʲ}` in `T*ℙⁿ`:
`(-1)^{i+j-n} χ(ℙ^{i+j-n}) = (-1)^{i+j-n} (i + j - n + 1)` when `i + j ≥ n`,
and `0` when `i + j < n` (disjoint generic subspaces). -/
def cotangentEntry (n : ℕ) (i j : Fin n) : ℚ :=
  if n ≤ i.1 + j.1 then
    (-1 : ℚ) ^ (i.1 + j.1 - n) * ((i.1 + j.1 - n + 1 : ℕ) : ℚ)
  else 0

/-- Intersection number `C_{ℙⁱ} ·_{T*ℙⁿ} ℙⁿ = (-1)ⁱ χ(ℙⁱ) = (-1)ⁱ (i + 1)`
with the zero section `ℙⁿ ⊆ T*ℙⁿ`. -/
def zeroSectionWeight (n : ℕ) (i : Fin n) : ℚ :=
  (-1 : ℚ) ^ i.1 * ((i.1 + 1 : ℕ) : ℚ)

/-- Bilinear conormal intersection pairing `C_{S₁} ·_{T*ℙⁿ} C_{S₂}` on
projectivized conormal multidegree vectors. -/
def cotangentPairing (n : ℕ) (c d : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, c i * cotangentEntry n i j * d j

/-- Linear zero-section intersection functional `C_S ·_{T*ℙⁿ} ℙⁿ` (equal to
`(-1)^{dim S} χ̄(S)`, the signed Euler obstruction characteristic). -/
def zeroSectionPairing (n : ℕ) (c : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, zeroSectionWeight n i * c i

/-- Mukai-flop corrected pairing appearing in Conan Leung's general Plücker
formula:
`C_{S₁} · C_{S₂} + (C_{S₁} · ℙⁿ)(C_{S₂} · ℙⁿ) / ((-1)^{n+1} (n + 1))`. -/
def pluckerPairing (n : ℕ) (c d : Fin n → ℚ) : ℚ :=
  cotangentPairing n c d +
    zeroSectionPairing n c * zeroSectionPairing n d /
      ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))

/-- Matrix of `pluckerPairing n` in the linear-subspace conormal basis. -/
def pluckerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j =>
    cotangentEntry n i j +
      zeroSectionWeight n i * zeroSectionWeight n j /
        ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))

/-- Explicit anti-tridiagonal integer inverse of `pluckerMatrix n`:
`2` on the anti-diagonal `i + j = n - 1`, `1` on the two adjacent
anti-diagonals `i + j + 2 = n` and `i + j = n`, and `0` elsewhere. -/
def pluckerInvMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j =>
    if i.1 + j.1 + 1 = n then 2
    else if i.1 + j.1 + 2 = n ∨ i.1 + j.1 = n then 1
    else 0

theorem main :
    -- (1) Non-tautology: for every n ≥ 2, neither cotangentPairing nor
    --     zeroSectionPairing is individually invariant under GKZ reflexivity.
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let eH := stdBasis n ⟨n - 1, by omega⟩
      cotangentPairing n eH eH ≠ cotangentPairing n (gkzDual n eH) (gkzDual n eH) ∧
      zeroSectionPairing n eH ≠ zeroSectionPairing n (gkzDual n eH)) ∧
    -- (2) Conan Leung's general Plücker formula: for every n ≥ 1, the
    --     Mukai-flop corrected pairing is strictly invariant under GKZ reflexivity.
    (∀ (n : ℕ) (c d : Fin n → ℚ), 1 ≤ n →
      pluckerPairing n c d = pluckerPairing n (gkzDual n c) (gkzDual n d)) ∧
    -- (3) Exact non-degeneracy: pluckerInvMatrix n is the two-sided matrix
    --     inverse of pluckerMatrix n for every n ≥ 1.
    (∀ n : ℕ, 1 ≤ n →
      pluckerInvMatrix n * pluckerMatrix n = 1 ∧
      pluckerMatrix n * pluckerInvMatrix n = 1) ∧
    -- (4) General Kleiman–Piene–Leung dual degree formula for all n ≥ 2,
    --     and the classical plane-curve Plücker formula for n = 2.
    ((∀ (n : ℕ) (hn : 2 ≤ n) (c : Fin n → ℚ),
        c ⟨0, by omega⟩ =
          zeroSectionPairing n c +
          2 * cotangentPairing n c (stdBasis n ⟨n - 1, by omega⟩) +
          cotangentPairing n c (stdBasis n ⟨n - 2, by omega⟩)) ∧
     (∀ (c : Fin 2 → ℚ) (d δ κ : ℚ),
        c ⟨1, by omega⟩ = d →
        zeroSectionPairing 2 c = d ^ 2 - 3 * d - 2 * δ - 3 * κ →
        c ⟨0, by omega⟩ = d * (d - 1) - 2 * δ - 3 * κ)) := by
  sorry

end OMA.S_mo_177921
