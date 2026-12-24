import Mathlib

/-!
# Virasoro Lie Algebra, Cocycle Uniqueness, and Discrete-Series Discriminants

Source: https://mathoverflow.net/q/147366
- Question body: defines the Virasoro algebra `Vir = W ⊕ C · K` as the central extension of
  the Witt algebra `W` with bracket `[L_m, L_n] = (m - n) L_{m+n} + (C / 12)(m^3 - m) δ_{m+n,0}`,
  states the highest-weight relations `C Ω = c Ω`, `L_0 Ω = h Ω`, computes the quadratic
  discriminant `Δ = (c - 1)(c - 25)` of `c = 1 - 6/(x(x+1))` vanishing iff `c = 1` or `25`,
  and records the `N = 1` discrete-series central charge `c_m = (3/2)(1 - 8/(m(m+2)))`.

What is formalized (over any field `K` of characteristic `0`):
1. The Virasoro algebra `Vir K = (ℤ →₀ K) × K` with explicit bracket `virBracket` forms a
   `LieRing` and `LieAlgebra K` with basis generators `L m = (Finsupp.single m 1, 0)` and
   central element `C = (0, 1)` satisfying the exact Virasoro commutation relations
   `[L m, L n] = (m - n) • L (m + n) + ((1/12) * (m^3 - m) * δ_{m+n,0}) • C` and `[C, x] = 0`.
2. The quotient map `virProj : Vir K → (ℤ →₀ K)` forgets the central term and carries the
   Virasoro bracket to the Witt bracket `wittBracket` (`[d_m, d_n] = (m - n) d_{m+n}`).
3. The Virasoro 2-cocycle `virCocycle m n = (1/12) * (m^3 - m) * δ_{m+n,0}` is NOT a
   coboundary on the Witt algebra, and every graded skew-symmetric 2-cocycle `ψ : ℤ → ℤ → K`
   supported on `m + n = 0` is uniquely a linear combination of `virCocycle` and a graded
   coboundary `(m, n) ↦ (m - n) * f (m + n)` (i.e., `H^2_0(W, K)` is 1-dimensional,
   spanned by `virCocycle`).
4. Highest-weight grading: in any module/representation with operators `L_n, C` satisfying
   the Virasoro bracket, if `C v = c • v` and `L_0 v = h • v`, then `C (L_n v) = c • (L_n v)`
   and `L_0 (L_n v) = (h - n) • (L_n v)`.
5. Discrete-series quadratic equivalences and discriminants:
   - `N = 0`: for `x ≠ 0, -1`, `c = 1 - 6/(x(x+1)) ↔ (c - 1) x^2 + (c - 1) x + 6 = 0`;
     its discriminant `(c - 1)^2 - 4(c - 1)·6 = (c - 1)(c - 25)` vanishes iff `c = 1 ∨ c = 25`;
     and for all integers `m ≥ 2`, `0 ≤ 1 - 6/(m(m+1)) < 1` (with `c_2 = 0`).
   - `N = 1`: for `x ≠ 0, -2`, `c = (3/2)(1 - 8/(x(x+2))) ↔ (2c - 3) x^2 + 2(2c - 3) x + 24 = 0`;
     its discriminant `(2(2c - 3))^2 - 4(2c - 3)·24 = 16(c - 3/2)(c - 27/2)` vanishes iff
     `c = 3/2 ∨ c = 27/2`; and for all integers `m ≥ 2`, `0 ≤ (3/2)(1 - 8/(m(m+2))) < 3/2`
     (with `c_2 = 0`).

What is NOT formalized:
- The FQS/Kac-determinant classification of unitary highest-weight representations, the
  explicit construction of Neveu-Schwarz and Ramond superalgebras, and the physical
  space-time dimension interpretations for `N`-extended superstrings.

Credit: @yhay81
-/

namespace OMA.S_mo_147366

/-- Witt Lie bracket on `ℤ →₀ K`: `[d_m, d_n] = (m - n) d_{m+n}`. -/
noncomputable def wittBracket {K : Type} [Field K] (a b : ℤ →₀ K) : ℤ →₀ K :=
  a.sum fun m x => b.sum fun n y => Finsupp.single (m + n) (((m : K) - (n : K)) * x * y)

/-- Virasoro 2-cocycle `ω(m, n) = (1/12)(m^3 - m) δ_{m+n, 0}`. -/
noncomputable def virCocycle {K : Type} [Field K] (m n : ℤ) : K :=
  if m + n = 0 then ((1 : K) / 12) * ((m : K) ^ 3 - (m : K)) else 0

/-- Central pairing induced by `virCocycle`. -/
noncomputable def virCentral {K : Type} [Field K] (a b : ℤ →₀ K) : K :=
  a.sum fun m x => b.sum fun n y => virCocycle m n * x * y

/-- Underlying vector space of the Virasoro algebra `Vir K = W ⊕ K · C`. -/
abbrev Vir (K : Type) [Zero K] : Type := (ℤ →₀ K) × K

/-- Basis generator `L_m` of `Vir K`. -/
noncomputable def genL {K : Type} [Field K] (m : ℤ) : Vir K := (Finsupp.single m 1, 0)

/-- Central element `C` of `Vir K`. -/
def genC {K : Type} [Field K] : Vir K := (0, 1)

/-- Virasoro Lie bracket on `(ℤ →₀ K) × K`. -/
noncomputable def virBracket {K : Type} [Field K] (u v : Vir K) : Vir K :=
  (wittBracket u.1 v.1, virCentral u.1 v.1)

/-- A graded 2-cocycle on the Witt algebra supported in degree `m + n = 0`. -/
def IsGradedWittCocycle {K : Type} [Field K] (ψ : ℤ → ℤ → K) : Prop :=
  (∀ m n : ℤ, m + n ≠ 0 → ψ m n = 0) ∧
  (∀ m n : ℤ, ψ m n = -ψ n m) ∧
  (∀ m n k : ℤ,
    ((n : K) - (k : K)) * ψ m (n + k) +
    ((k : K) - (m : K)) * ψ n (k + m) +
    ((m : K) - (n : K)) * ψ k (m + n) = 0)

theorem main :
    (∀ (K : Type) [Field K] [CharZero K],
      (∀ u : Vir K, virBracket u u = 0) ∧
      (∀ u v : Vir K, virBracket u v = -virBracket v u) ∧
      (∀ u v w : Vir K,
        virBracket u (virBracket v w) + virBracket v (virBracket w u) +
          virBracket w (virBracket u v) = 0) ∧
      (∀ u v w : Vir K,
        virBracket u (v + w) = virBracket u v + virBracket u w) ∧
      (∀ (c : K) (u v : Vir K),
        virBracket u (c • v) = c • virBracket u v) ∧
      (∀ (m n : ℤ),
        virBracket (genL (K := K) m) (genL n) =
          ((m : K) - (n : K)) • genL (m + n) + virCocycle (K := K) m n • (genC : Vir K)) ∧
      (∀ u : Vir K, virBracket (genC (K := K)) u = 0) ∧
      (∀ u v : Vir K, (virBracket u v).1 = wittBracket u.1 v.1)) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      IsGradedWittCocycle (virCocycle (K := K)) ∧
      (¬ ∃ f : ℤ → K, ∀ m n : ℤ, virCocycle m n = ((m : K) - (n : K)) * f (m + n)) ∧
      (∀ ψ : ℤ → ℤ → K, IsGradedWittCocycle ψ →
        ∃ (lam : K) (f : ℤ → K),
          ∀ m n : ℤ, ψ m n = lam * virCocycle m n + ((m : K) - (n : K)) * f (m + n))) ∧
    (∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      (L : ℤ → Module.End K V) (C : Module.End K V),
      (∀ m n : ℤ, L m * L n - L n * L m =
        ((m : K) - (n : K)) • L (m + n) + virCocycle (K := K) m n • C) →
      (∀ n : ℤ, C * L n = L n * C) →
      ∀ (v : V) (c h : K), C v = c • v → L 0 v = h • v →
        ∀ n : ℤ, C (L n v) = c • (L n v) ∧ L 0 (L n v) = (h - (n : K)) • (L n v)) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      (∀ x c : K, x ≠ 0 → x + 1 ≠ 0 →
        (c = 1 - 6 / (x * (x + 1)) ↔ (c - 1) * x ^ 2 + (c - 1) * x + 6 = 0)) ∧
      (∀ c : K, (c - 1) ^ 2 - 4 * (c - 1) * 6 = (c - 1) * (c - 25)) ∧
      (∀ c : K, (c - 1) ^ 2 - 4 * (c - 1) * 6 = 0 ↔ c = 1 ∨ c = 25) ∧
      (∀ m : ℕ, 2 ≤ m →
        (0 : ℚ) ≤ 1 - 6 / ((m : ℚ) * ((m : ℚ) + 1)) ∧
        1 - 6 / ((m : ℚ) * ((m : ℚ) + 1)) < 1) ∧
      (∀ x c : K, x ≠ 0 → x + 2 ≠ 0 →
        (c = (3 / 2) * (1 - 8 / (x * (x + 2))) ↔
          (2 * c - 3) * x ^ 2 + 2 * (2 * c - 3) * x + 24 = 0)) ∧
      (∀ c : K, (2 * (2 * c - 3)) ^ 2 - 4 * (2 * c - 3) * 24 =
        16 * (c - 3 / 2) * (c - 27 / 2)) ∧
      (∀ c : K, (2 * (2 * c - 3)) ^ 2 - 4 * (2 * c - 3) * 24 = 0 ↔
        c = 3 / 2 ∨ c = 27 / 2) ∧
      (∀ m : ℕ, 2 ≤ m →
        (0 : ℚ) ≤ (3 / 2) * (1 - 8 / ((m : ℚ) * ((m : ℚ) + 2))) ∧
        (3 / 2) * (1 - 8 / ((m : ℚ) * ((m : ℚ) + 2))) < 3 / 2)) := by
  sorry

end OMA.S_mo_147366
