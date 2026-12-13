import Mathlib

/-!
# Schreier's formula and descending chains

Source: https://mathoverflow.net/questions/167585
Credit: @Andyi955

For a finitely generated group `G`, let `d(G)` denote the minimum cardinality of a generating set
of `G`. A finite-index subgroup `H` of `G` violates Schreier's formula in `G` if
`d(H) - 1 ≠ [G : H] * (d(G) - 1)`.

For a finitely generated free group `F` of rank `m ≥ 2` and `r ≥ 1`, let `Q_r = F / F^(r)` be the
quotient of `F` by the `r`-th term of its derived series. MathOverflow question 167585 asks whether
every infinite strictly descending chain `H_0 > H_1 > ...` of finite-index subgroups of `Q_r`
contains some `H_n` violating Schreier's formula in `Q_r`.

Conventions:
* `m ≥ 2` excludes the trivial (`m = 0`) and cyclic (`m = 1`, `Q_r ≅ ℤ`) cases where `d(Q_r) ≤ 1`
  and Schreier's formula holds vacuously for all finite-index subgroups.
* `r ≥ 1` follows the source's `r ∈ ℕ` with `F^(1) = F'` (where the source notes `r = 1` is trivial
  and `r = 2` is already nontrivial); in Mathlib `derivedSeries F 0 = ⊤` and
  `derivedSeries F 1 = commutator F`.
* Every `H n` is assumed to have finite index in `Q_r`, so both `Q_r` and `H n` are finitely
  generated and `minGenCount` is well-defined as a natural-number infimum over nonempty sets.
* Schreier's formula is stated in `ℤ` to avoid truncated natural-number subtraction.
-/

namespace OMA.S_mo_167585

/-- The minimum cardinality of a finite generating set of a group `G`. -/
noncomputable def minGenCount (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | ∃ s : Finset G, s.card = k ∧ Subgroup.closure (s : Set G) = ⊤}

/-- A finite-index subgroup `H` of `G` violates Schreier's formula in `G` if
`d(H) - 1 ≠ [G : H] * (d(G) - 1)`. -/
def violatesSchreier {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ((minGenCount H : ℤ) - 1) ≠ (H.index : ℤ) * ((minGenCount G : ℤ) - 1)

/-- Does every infinite strictly descending chain of finite-index subgroups of
`Q_r = F_m / F_m^(r)` (`m ≥ 2`, `r ≥ 1`) contain a subgroup violating Schreier's formula? -/
theorem main :
    ∀ (m r : ℕ), 2 ≤ m → 1 ≤ r →
      ∀ (H : ℕ → Subgroup (FreeGroup (Fin m) ⧸ derivedSeries (FreeGroup (Fin m)) r)),
        (∀ n, (H n).FiniteIndex) →
        (∀ n, H (n + 1) < H n) →
        ∃ n, violatesSchreier (H n) := by
  sorry

end OMA.S_mo_167585
