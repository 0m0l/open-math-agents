import Mathlib

/-!
# Largest permutation groups without "non-mixing" subgroups

Source: https://mathoverflow.net/questions/155661

A subgroup `H ≤ Sym(ℕ)` has *sparse orbit representatives* if `H` has infinitely many orbits
on `ℕ` while the set `smallestOrbitReps H = {n : ℕ | ∀ h ∈ H, n ≤ h n}` of least elements of
its orbits has natural density `0`.

We characterize the inclusion-maximal subgroups `M ≤ Sym(ℕ)` having no finitely generated
subgroup with sparse orbit representatives (denoted `IsMaximalGood M`):
1. `Sym(ℕ)` itself is not good, and by Zorn's lemma every good subgroup is contained in a
   maximal good subgroup.
2. Every good subgroup `G` remains good upon adjoining the finitary symmetric group `finSym`
   of finitely supported permutations (`IsGood (G ⊔ finSym)`), so every maximal good subgroup
   contains `finSym`.
3. For every ultrafilter `U` on `ℕ` containing no set of natural density `0`, the subgroup
   `ultrafilterGroup U = {g ∈ Sym(ℕ) | {n | g n = n} ∈ U}` is maximal good, and the map
   `U ↦ ultrafilterGroup U` is injective on such ultrafilters.
4. The family of all maximal good subgroups has exact cardinality `2 ^ (2 ^ ℵ₀)`.
5. Not every maximal good subgroup is of the form `ultrafilterGroup U`: there exists a maximal
   good subgroup `M` containing a fixed-point-free single infinite cycle `g₀` (so `M` differs
   from every `ultrafilterGroup U`), and there exists a density-`0`-supported permutation `h`
   lying in every `ultrafilterGroup U` yet excluded from `M`.
-/

namespace OMA.S_mo_155661

/-- The set of smallest orbit representatives of a subgroup `H ≤ Sym(ℕ)`. -/
def smallestOrbitReps (H : Subgroup (Equiv.Perm ℕ)) : Set ℕ :=
  {n : ℕ | ∀ h ∈ H, n ≤ h n}

open Classical in
/-- A subset `A ⊆ ℕ` has natural density `0`. -/
def HasDensityZero (A : Set ℕ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter (· ∈ A)).card : ℝ) / (N : ℝ))
    Filter.atTop
    (nhds 0)

/-- `H ≤ Sym(ℕ)` has sparse orbit representatives: infinitely many orbits on `ℕ`,
and its set of smallest orbit representatives has natural density `0`. -/
def HasSparseOrbitReps (H : Subgroup (Equiv.Perm ℕ)) : Prop :=
  Infinite (MulAction.orbitRel.Quotient H ℕ) ∧ HasDensityZero (smallestOrbitReps H)

/-- `G ≤ Sym(ℕ)` has no finitely generated subgroup with sparse orbit representatives. -/
def IsGood (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ H : Subgroup (Equiv.Perm ℕ), H ≤ G → H.FG → ¬ HasSparseOrbitReps H

/-- `M ≤ Sym(ℕ)` is inclusion-maximal among good subgroups. -/
def IsMaximalGood (M : Subgroup (Equiv.Perm ℕ)) : Prop :=
  Maximal IsGood M

/-- The finitary symmetric group on `ℕ` (permutations with finite support). -/
def finSym : Subgroup (Equiv.Perm ℕ) :=
  Subgroup.closure {g : Equiv.Perm ℕ | {n : ℕ | g n ≠ n}.Finite}

/-- An ultrafilter on `ℕ` avoiding the ideal of natural-density-`0` sets. -/
def AvoidsDensityZero (U : Ultrafilter ℕ) : Prop :=
  ∀ A : Set ℕ, A ∈ U → ¬ HasDensityZero A

/-- The subgroup of permutations fixing a set in `U` pointwise. -/
def ultrafilterGroup (U : Ultrafilter ℕ) : Subgroup (Equiv.Perm ℕ) :=
  Subgroup.closure {g : Equiv.Perm ℕ | {n : ℕ | g n = n} ∈ U}

theorem main :
    -- (1) Sym(ℕ) is not good, and every good subgroup extends to a maximal good subgroup
    (¬ IsGood ⊤ ∧
      ∀ G : Subgroup (Equiv.Perm ℕ), IsGood G → ∃ M, G ≤ M ∧ IsMaximalGood M) ∧
    -- (2) Universal finitary core: adjoining finSym preserves IsGood, so finSym ≤ M for all M
    ((∀ g : Equiv.Perm ℕ, g ∈ finSym ↔ {n : ℕ | g n ≠ n}.Finite) ∧
      (∀ G : Subgroup (Equiv.Perm ℕ), IsGood G → IsGood (G ⊔ finSym)) ∧
      (∀ M : Subgroup (Equiv.Perm ℕ), IsMaximalGood M → finSym ≤ M)) ∧
    -- (3) Explicit ultrafilter family of maximal good subgroups and injectivity
    ((∀ U : Ultrafilter ℕ, ∀ g : Equiv.Perm ℕ, g ∈ ultrafilterGroup U ↔ {n : ℕ | g n = n} ∈ U) ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → IsMaximalGood (ultrafilterGroup U)) ∧
      (∀ U₁ U₂ : Ultrafilter ℕ, AvoidsDensityZero U₁ → AvoidsDensityZero U₂ →
        ultrafilterGroup U₁ = ultrafilterGroup U₂ → U₁ = U₂)) ∧
    -- (4) Exact cardinality 2^(2^ℵ₀) of all maximal good subgroups
    (Cardinal.mk {M : Subgroup (Equiv.Perm ℕ) // IsMaximalGood M} =
      (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0.{0})) ∧
    -- (5) Maximal good subgroups strictly beyond the ultrafilter family, and strict core separation
    (∃ (M : Subgroup (Equiv.Perm ℕ)) (g₀ h : Equiv.Perm ℕ),
      IsMaximalGood M ∧ g₀ ∈ M ∧ (∀ n : ℕ, g₀ n ≠ n) ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → M ≠ ultrafilterGroup U) ∧
      HasDensityZero {n : ℕ | h n ≠ n} ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → h ∈ ultrafilterGroup U) ∧
      h ∉ M) := by sorry

end OMA.S_mo_155661
