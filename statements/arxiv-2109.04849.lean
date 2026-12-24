import Mathlib

/-!
# Uniqueness of the Monodromy Weight Filtration and the Shifted Perverse Leray Filtration

Source: https://arxiv.org/abs/2109.04849
Charles F. Doran and Alan Thompson, *The Mirror Clemens-Schmid Sequence*,
Section 2 (`lem:Uvanishing`, `prop:cupproduct`, and `prop:cupperverse`).

What is stated:
Let `R` be a commutative ring, `m : ℕ`, and `n : ℤ`.
1. (Uniqueness of Deligne's monodromy weight filtration, cited in the proof of
   Proposition `prop:cupperverse` from Peters-Steenbrink Lemma-Definition 11.9.)
   For any `R`-module `V` and endomorphism `N : Module.End R V`, call an increasing
   filtration `W : ℤ → Submodule R V` a monodromy weight filtration centered at `n` of
   index `m + 1` if `W i = ⊥` for `i < n - m`, `W i = ⊤` for `i ≥ n + m`,
   `N (W i) ⊆ W (i - 2)` for all `i`, and for every `r ≥ 1`, `N ^ r` induces a bijection
   `Gr_{n+r}^W V → Gr_{n-r}^W V` (stated directly via surjectivity and injectivity modulo
   lower filtration steps). Any two such filtrations coincide: `W = W'`. (In particular,
   when `m ≥ 1`, `W (n + m - 1) = LinearMap.ker (N ^ m)` and `W (n - m) = LinearMap.range (N ^ m)`.)
2. (Proposition `prop:cupperverse`.) For any `ℤ`-graded `R`-module `H : ℤ → Type` with
   `Subsingleton (H k)` for `k < 0`, a degree-`+2` linear operator
   `L : ∀ k, H k →ₗ[R] H (k + 2)`, a graded monodromy weight filtration `K` centered at `n`
   of index `m + 1` for `L`, and a perverse filtration `P : ∀ k, ℤ → Submodule R (H k)`
   satisfying the vanishing bounds of Lemma `lem:Yvanishing` (`P k p = ⊥` for `p < k - m`,
   `P k p = ⊤` for `p ≥ k + m`, and `P k p = P k (p - 1)` for `2 * p < k`), preservation by
   `L` (`L k (P k p) ⊆ P (k + 2) p`), and the Hard Lefschetz isomorphism of
   Proposition `prop:cupproduct` (`L^r : Gr_p^P H^{p-r} ≃ Gr_p^P H^{p+r}` for `1 ≤ r ≤ m` and
   `r ≤ p`), the shifted perverse filtration coincides identically with `K`:
   `∀ k l, K k l = P k (l + k - n)`.
   Consequently, for all `k, l : ℤ`, the graded pieces `Gr_l^K H^k` and `Gr_{l+k-n}^P H^k`
   are defined by the exact same pair of submodules (`K k l = P k (l + k - n)` and
   `K k (l - 1) = P k (l + k - n - 1)`).
3. (Lemma `lem:Uvanishing`.) For any monotone filtration `U : ℤ → ℤ → Submodule R V`
   with `U k l = ⊥` for `l < k` and `U k l = ⊤` for `l ≥ k + m`, the graded step collapses
   (`U k l = U k (l - 1)`) whenever `l < k` or `l > k + m`.

Not stated:
- Geometric construction of the quasi-projective degeneration `Y → B`, constructible
  sheaves, perverse t-structure, Poincaré-Verdier duality, mixed Hodge structures, and
  Tate twists.
- Existence of the monodromy weight filtration (only uniqueness, which is what
  Proposition `prop:cupperverse` uses), the Mirror Clemens-Schmid exact sequence itself,
  and the K3 / Calabi-Yau examples in Sections 4-5.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2109_04849

def shiftEq {R : Type} [CommRing R] {H : ℤ → Type}
    [∀ k, AddCommGroup (H k)] [∀ k, Module R (H k)] {a b : ℤ} (h : a = b) :
    H a ≃ₗ[R] H b := by
  subst h
  exact LinearEquiv.refl R _

def Lpow {R : Type} [CommRing R] (H : ℤ → Type)
    [∀ k, AddCommGroup (H k)] [∀ k, Module R (H k)]
    (L : ∀ k, H k →ₗ[R] H (k + 2)) :
    ∀ (r : ℕ) (k : ℤ), H k →ₗ[R] H (k + 2 * (r : ℤ))
  | 0, k => (shiftEq (R := R) (by omega : k = k + 2 * (0 : ℤ))).toLinearMap
  | r + 1, k =>
    (shiftEq (R := R) (by omega : (k + 2 * (r : ℤ)) + 2 = k + 2 * ((r + 1 : ℕ) : ℤ))).toLinearMap.comp
      ((L (k + 2 * (r : ℤ))).comp (Lpow H L r k))

def IsWeightFilt {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (m : ℕ) (n : ℤ) (W : ℤ → Submodule R V) : Prop :=
  Monotone W ∧
  (∀ i : ℤ, i < n - m → W i = ⊥) ∧
  (∀ i : ℤ, n + m ≤ i → W i = ⊤) ∧
  (∀ i : ℤ, ∀ v ∈ W i, N v ∈ W (i - 2)) ∧
  (∀ r : ℕ, 1 ≤ r →
    (∀ u ∈ W (n - r), ∃ v ∈ W (n + r), (N ^ r) v - u ∈ W (n - r - 1)) ∧
    (∀ v ∈ W (n + r), (N ^ r) v ∈ W (n - r - 1) → v ∈ W (n + r - 1)))

def IsGradedWeightFilt {R : Type} [CommRing R] (H : ℤ → Type)
    [∀ k, AddCommGroup (H k)] [∀ k, Module R (H k)]
    (L : ∀ k, H k →ₗ[R] H (k + 2)) (m : ℕ) (n : ℤ)
    (W : ∀ k : ℤ, ℤ → Submodule R (H k)) : Prop :=
  (∀ k : ℤ, Monotone (W k)) ∧
  (∀ k i : ℤ, i < n - m → W k i = ⊥) ∧
  (∀ k i : ℤ, n + m ≤ i → W k i = ⊤) ∧
  (∀ k i : ℤ, ∀ v ∈ W k i, L k v ∈ W (k + 2) (i - 2)) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ k : ℤ,
    (∀ u ∈ W (k + 2 * (r : ℤ)) (n - r),
      ∃ v ∈ W k (n + r), Lpow H L r k v - u ∈ W (k + 2 * (r : ℤ)) (n - r - 1)) ∧
    (∀ v ∈ W k (n + r),
      Lpow H L r k v ∈ W (k + 2 * (r : ℤ)) (n - r - 1) → v ∈ W k (n + r - 1)))

def MainClaim : Prop :=
  (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (m : ℕ) (n : ℤ) (W W' : ℤ → Submodule R V),
    IsWeightFilt N m n W → IsWeightFilt N m n W' →
    W = W' ∧
    (1 ≤ m →
      W (n + m - 1) = LinearMap.ker (N ^ m) ∧
      W (n - m) = LinearMap.range (N ^ m))) ∧
  (∀ (R : Type) [CommRing R] (H : ℤ → Type)
    [∀ k, AddCommGroup (H k)] [∀ k, Module R (H k)]
    (L : ∀ k, H k →ₗ[R] H (k + 2)) (m : ℕ) (n : ℤ)
    (K P : ∀ k : ℤ, ℤ → Submodule R (H k)),
    (∀ k : ℤ, k < 0 → Subsingleton (H k)) →
    IsGradedWeightFilt H L m n K →
    (∀ k : ℤ, Monotone (P k)) →
    (∀ k p : ℤ, p < k - m → P k p = ⊥) →
    (∀ k p : ℤ, k + m ≤ p → P k p = ⊤) →
    (∀ k p : ℤ, 2 * p < k → P k p = P k (p - 1)) →
    (∀ k p : ℤ, ∀ v ∈ P k p, L k v ∈ P (k + 2) p) →
    (∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ p : ℤ, (r : ℤ) ≤ p →
      (∀ u ∈ P (p + r) p,
        ∃ v ∈ P (p - r) p,
          shiftEq (R := R) (by omega : (p - r) + 2 * (r : ℤ) = p + r) (Lpow H L r (p - r) v) - u ∈
            P (p + r) (p - 1)) ∧
      (∀ v ∈ P (p - r) p,
        shiftEq (R := R) (by omega : (p - r) + 2 * (r : ℤ) = p + r) (Lpow H L r (p - r) v) ∈
          P (p + r) (p - 1) →
        v ∈ P (p - r) (p - 1))) →
    ∀ k l : ℤ, K k l = P k (l + k - n)) ∧
  (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (m : ℕ) (U : ℤ → ℤ → Submodule R V),
    (∀ k l : ℤ, l < k → U k l = ⊥) →
    (∀ k l : ℤ, k + m ≤ l → U k l = ⊤) →
    ∀ k l : ℤ, (l < k ∨ k + (m : ℤ) < l) → U k l = U k (l - 1))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2109_04849
