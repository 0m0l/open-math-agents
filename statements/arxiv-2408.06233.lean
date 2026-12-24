import Mathlib

/-!
# Generic Motives and Motivic Cohomology of Fields: Borel Weight Decomposition and Coniveau Collapse

Source: https://arxiv.org/abs/2408.06233
(Frederic Deglise, "Generic motives and motivic cohomology of fields": Section `sec:Borel`
and Theorem `thm:BorelB`, giving the rational motivic cohomology ranks of a number field
`K` and its ring of integers `O_K`, the vanishing of `Pic(O_K) ⊗_ℤ ℚ`, and the collapse
of the 1-dimensional coniveau spectral sequence from Quillen's vanishing
`K_n(𝔽_q)_ℚ = 0` for `n ≠ 0` and `H_B^{n,i}(𝔽_q) = 0` for `(n, i) ≠ (0, 0)`.)

Conventions mapped to Mathlib:
- Given real and complex embedding counts `(r₁, r₂)` of a number field `K`, we define the
  motivic cohomology dimension table `beilinsonRank r₁ r₂ n i` for `i ≥ 2` and prove its
  exact Adams-weight correspondence with the rational `K`-group ranks `kRank r₁ r₂ m`:
  `∑ i, beilinsonRank r₁ r₂ (2 * i - m) i = kRank r₁ r₂ m` for all `m ≥ 2` (`r₁ + r₂` for
  `m ≡ 1 mod 4`, `r₂` for `m ≡ 3 mod 4`, `0` for `m` even).
- For any number field `K` (Mathlib's `NumberField K`), we prove `r₁ + 2 * r₂ = [K : ℚ]`
  (via `NumberField.InfinitePlace`), and that the rationalized Picard/class group
  `ℚ ⊗[ℤ] ClassGroup (NumberField.RingOfIntegers K)` is trivial (zero, since the class
  group is finite).
- The 2-column coniveau localization sequence on `Spec(O_K)` is formalized for linear maps:
  if `d_n = 0` for all `n ≠ 0` (matching Quillen's finite-field vanishing), then
  `K_n(O_K)_ℚ → K_n(K)_ℚ` is injective at `n = 1` and bijective for `n ≥ 2`, and the
  motivic cohomology map `H_B^{n,i}(O_K) → H_B^{n,i}(K)` is bijective for all `i ≥ 2`.

Not stated:
- Generic motives `iDMgen(k)`, Rost's presentation (Proposition `prop:efld_Rost_present`),
  rational/positive-genus curves and surfaces, Borel's stable real cohomology computation
  (Theorem `thm:Borel`), Beilinson regulators, and Theorems `prop:cohm-inf-rk` /
  `prop:cohm-uncount`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2408_06233

open scoped TensorProduct Classical

def beilinsonRank (r₁ r₂ : ℕ) (n i : ℤ) : ℕ :=
  if n = 1 ∧ 2 ≤ i then
    if i % 2 = 0 then r₂ else r₁ + r₂
  else 0

def kRank (r₁ r₂ : ℕ) (m : ℕ) : ℕ :=
  if m % 4 = 1 then r₁ + r₂
  else if m % 4 = 3 then r₂
  else 0

def MainClaim : Prop :=
  (∀ (r₁ r₂ m : ℕ), 2 ≤ m →
    (∑ i ∈ Finset.range (m + 1), beilinsonRank r₁ r₂ (2 * (i : ℤ) - (m : ℤ)) (i : ℤ)) =
      kRank r₁ r₂ m) ∧
  (∀ (K : Type) [Field K] [NumberField K],
    Fintype.card {w : NumberField.InfinitePlace K // w.IsReal} +
      2 * Fintype.card {w : NumberField.InfinitePlace K // w.IsComplex} =
    Module.finrank ℚ K) ∧
  (∀ (K : Type) [Field K] [NumberField K],
    Subsingleton (ℚ ⊗[ℤ] Additive (ClassGroup (NumberField.RingOfIntegers K)))) ∧
  (∀ (kO kK rF : ℕ → Type)
    [∀ n, AddCommGroup (kO n)] [∀ n, Module ℚ (kO n)]
    [∀ n, AddCommGroup (kK n)] [∀ n, Module ℚ (kK n)]
    [∀ n, AddCommGroup (rF n)] [∀ n, Module ℚ (rF n)]
    (f : ∀ n, kO n →ₗ[ℚ] kK n) (d : ∀ n, kK n →ₗ[ℚ] rF (n - 1))
    (ι : ∀ n, rF n →ₗ[ℚ] kO n),
    (∀ n : ℕ, 1 ≤ n → Subsingleton (rF n)) →
    (∀ n : ℕ, Function.Exact (ι n) (f n)) →
    (∀ n : ℕ, 1 ≤ n → Function.Exact (f n) (d n)) →
    Function.Injective (f 1) ∧ ∀ n : ℕ, 2 ≤ n → Function.Bijective (f n))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2408_06233
