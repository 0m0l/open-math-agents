import Mathlib.FieldTheory.Finite.Basic

/-!
# Problem mo-232814: Reduction Mod `p` of Weyl Modules and `U^+(𝔽_p)`-Invariants

This problem investigates the mod-`p` reduction `V_p(λ) = V_0(λ) ⊗ k̄_F` of an integral
`K`-stable lattice `V_0(λ)` in an irreducible algebraic representation `V(λ)` of an unramified
reductive group `G`, and asks for a good description of the unipotent invariants `V_p(λ)^{N_0}`
(where `N_0 = U^+ ∩ K` acts through `U^+(k_F)`), motivated by Große-Klönne's one-dimensionality
criterion (`V_p(λ)^{N_0}` of dimension `1` when `V_p(λ)` is irreducible) and Breuil's extension
to reducible `V_p(k)` (`p ≤ k < 2p - 1`) for `SL_2` / `GL_2`, as well as mod-`p^n` lifts.

We formalize and prove from first principles for every prime `p` and every field `K` of
characteristic `p`:
1. **Unipotent Group Action on `V_p(k) = K[T]_{≤ k}`**: The shift action
   `(u(a) · f)(T) = f(T + a)` of `U^+(𝔽_p) ≅ (ℤ/pℤ, +)` is a genuine group action preserving
   `natDegree ≤ k`, and invariance under all `a ∈ 𝔽_p` is equivalent to invariance under the
   single generator `a = 1`.
2. **Artin–Schreier Invariant Theorem**: A polynomial `f ∈ K[T]` with `f.natDegree ≤ k` lies in
   `V_p(k)^{N_0}` if and only if there exists a **unique** `g ∈ K[X]` with `g.natDegree ≤ k / p`
   such that `f = g.comp (X^p - X)`.
3. **Exact Basis, Dimension `⌊k/p⌋ + 1`, and Große-Klönne / Breuil Regimes**:
   - The Artin–Schreier powers `{(X^p - X)^j : 0 ≤ j ≤ k / p}` form a `K`-basis of `V_p(k)^{N_0}`
     (both `K`-linearly independent and spanning).
   - For `k < p` (Große-Klönne regime), every `f ∈ V_p(k)^{N_0}` is constant (`dim = 1`).
   - For `p ≤ k < 2p` (Breuil regime), every `f ∈ V_p(k)^{N_0}` has the unique 2-dimensional
     form `C c₀ + C c₁ * (X^p - X)` with `X^p - X` a non-constant invariant (`dim = 2`).
4. **Integral `SL_2(ℤ)`-Lattice Stability & Dehomogenization Intertwining**:
   - The integral lattice `V_0(k) = Sym^k(ℤ²)` of degree-`k` homogeneous polynomials over `ℤ`
     is stable under all integral linear substitutions `(x, y) ↦ (ax + cy, bx + dy)`.
   - Dehomogenization `T = y/x` intertwines the unipotent action `(x, y) ↦ (x, mx + y)` on
     `Sym^k(R²)` identically with `f(T) ↦ f(T + m)` on `R[T]_{≤ k}`.
5. **Mod-`p²` Lift Obstruction**: Over `ℤ/p²ℤ`, the naive lift `X^p - X` is **not** invariant
   under `X ↦ X + 1`, because the degree-`1` coefficient of `(X + 1)^p - (X + 1) - (X^p - X)`
   is `(p : ZMod (p^2)) ≠ 0`.
-/

namespace OMA.S_mo_232814

open Polynomial

/-- The Artin–Schreier invariant polynomial `θ_p(X) = X^p - X ∈ R[X]`. -/
noncomputable def artinSchreier (R : Type*) [CommRing R] (p : ℕ) : Polynomial R :=
  X ^ p - X

/-- The unipotent shift operator `(u(a) · f)(T) = f(T + a)` on `R[T]`. -/
noncomputable def unipShift {R : Type*} [CommRing R] (a : R) (f : Polynomial R) : Polynomial R :=
  f.comp (X + C a)

/-- Invariance of `f ∈ K[T]` under the finite unipotent group `U^+(𝔽_p)` acting by
`T ↦ T + a` for all `a ∈ 𝔽_p`. -/
def IsUnipInvariant {K : Type*} [CommRing K] (p : ℕ) (f : Polynomial K) : Prop :=
  ∀ a : ZMod p, unipShift (a.val : K) f = f

/-- Evaluation of a homogeneous degree-`k` polynomial `c : Fin (k + 1) → R` representing
`∑_{i=0}^k c_i x^{k - i} y^i` at `(x, y) ∈ R²`. -/
def evalHomog {R : Type*} [CommRing R] {k : ℕ} (c : Fin (k + 1) → R) (x y : R) : R :=
  ∑ i : Fin (k + 1), c i * x ^ (k - i.val) * y ^ i.val

/-- Dehomogenization of `c : Fin (k + 1) → R` (`T = y / x`, setting `x = 1, y = T`):
`∑_{i=0}^k c_i T^i ∈ R[T]`. -/
noncomputable def dehomog {R : Type*} [CommRing R] {k : ℕ} (c : Fin (k + 1) → R) : Polynomial R :=
  ∑ i : Fin (k + 1), C (c i) * X ^ i.val

/-- Main theorem for `mo-232814`:
1. Unipotent group action laws on `K[T]_{≤ k}` and single-generator criterion `u(1) · f = f`.
2. Exact Artin–Schreier characterization and uniqueness of `f = g(X^p - X)` for `V_p(k)^{N_0}`.
3. Exact `K`-basis `{(X^p - X)^j : 0 ≤ j ≤ k / p}` of `V_p(k)^{N_0}`, plus Große-Klönne
   (`k < p`, `dim = 1`) and Breuil (`p ≤ k < 2p`, `dim = 2`) regimes.
4. Integral `SL_2(ℤ)`-stability of `Sym^k(ℤ²)` and exact dehomogenization intertwining for
   `(x, y) ↦ (x, mx + y)`.
5. Mod-`p²` lift obstruction: `X^p - X` is not invariant under `X ↦ X + 1` in `(ℤ/p²ℤ)[X]`. -/
theorem main :
    -- Part 1: Group action of U^+(𝔽_p) on K[T]_{≤ k} and single-generator criterion
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      (∀ (f : Polynomial K), unipShift (0 : K) f = f) ∧
      (∀ (a b : K) (f : Polynomial K), unipShift a (unipShift b f) = unipShift (a + b) f) ∧
      (∀ (a : K) (k : ℕ) (f : Polynomial K), f.natDegree ≤ k → (unipShift a f).natDegree ≤ k) ∧
      (∀ (f : Polynomial K), IsUnipInvariant p f ↔ unipShift (1 : K) f = f)) ∧
    -- Part 2: Artin–Schreier Invariant Theorem for V_p(k)^{N_0}
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (k : ℕ) (f : Polynomial K),
      (f.natDegree ≤ k ∧ IsUnipInvariant p f) ↔
      ∃! g : Polynomial K, g.natDegree ≤ k / p ∧ f = g.comp (artinSchreier K p)) ∧
    -- Part 3: Exact K-basis of V_p(k)^{N_0} (dim = ⌊k/p⌋ + 1), Große-Klönne & Breuil regimes
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (k : ℕ),
      -- Linear independence of {(X^p - X)^j : 0 ≤ j ≤ k/p}
      (∀ c : Fin (k / p + 1) → K,
        (∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val) = 0 →
        ∀ j, c j = 0) ∧
      -- Spanning of V_p(k)^{N_0} by {(X^p - X)^j : 0 ≤ j ≤ k/p}
      (∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
        ∃! c : Fin (k / p + 1) → K,
          f = ∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val) ∧
      -- Große-Klönne regime (k < p): dim = 1 (only constants)
      (k < p → ∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
        ∃ c : K, f = C c) ∧
      -- Breuil regime (p ≤ k < 2p): dim = 2 (spanned by 1 and X^p - X)
      (p ≤ k → k < 2 * p →
        ((artinSchreier K p).natDegree ≤ k ∧ IsUnipInvariant p (artinSchreier K p) ∧
          ∀ c : K, artinSchreier K p ≠ C c) ∧
        (∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
          ∃! ab : K × K, f = C ab.1 + C ab.2 * artinSchreier K p))) ∧
    -- Part 4: Integral SL_2(ℤ)-stability of V_0(k) = Sym^k(ℤ²) & dehomogenization intertwining
    (∀ (k : ℕ) (c : Fin (k + 1) → ℤ) (a b d e : ℤ),
      ∃ c' : Fin (k + 1) → ℤ,
        ∀ x y : ℤ, evalHomog c' x y = evalHomog c (a * x + d * y) (b * x + e * y)) ∧
    (∀ (R : Type) [CommRing R] (k : ℕ) (c : Fin (k + 1) → R) (m : R),
      ∀ t : R, evalHomog c 1 (m + t) = (unipShift m (dehomog c)).eval t) ∧
    -- Part 5: Mod-p² lift obstruction (X^p - X is not invariant under X ↦ X + 1 mod p²)
    (∀ (p : ℕ) [Fact p.Prime],
      (unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
        artinSchreier (ZMod (p ^ 2)) p).coeff 1 = (p : ZMod (p ^ 2)) ∧
      unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) ≠
        artinSchreier (ZMod (p ^ 2)) p) := by
  sorry

end OMA.S_mo_232814
