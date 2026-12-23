import FormalConjectures.GreensOpenProblems.«43»

/-!
# A finite-set reduction for Green's linear sieve bound

The sieved set contains a full residue class within `[1, N]` for every prime in the sieving range.
The reduction applies a density bound for finite sets with this property.
-/

namespace OMA.R_Green43_green_43_variants_range_N051_N052_linear_R1

open Filter Green43

/-- A subset of `[1, N]` containing a full residue class within that interval for each prime
in the specified range has cardinality at least a fixed positive multiple of `N`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℤ,
    S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) →
    (∀ p : ℕ, p.Prime → (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) →
      (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ) →
      ∃ b : ℤ, ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (p : ℤ) ∣ n - b → n ∈ S) →
    c * N ≤ (S.card : ℝ)

/-- The sieved set lies in the integer interval and contains each selected residue class
within that interval. -/
def H2 : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ),
    sievedSet N a lo hi ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
    ∀ p : ℕ, p.Prime → lo ≤ (p : ℝ) → (p : ℝ) < hi →
      ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (p : ℤ) ∣ n - a p → n ∈ sievedSet N a lo hi

theorem main : H1 → H2 → type_of% @Green43.green_43.variants.range_N051_N052_linear := by
  intro h1 h2
  obtain ⟨c, hc, hlarge⟩ := h1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlarge] with N hN
  intro a
  obtain ⟨hsubset, hclasses⟩ := h2 N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))
  unfold sievedCard
  exact hN _ hsubset (fun p hp hlo hhi => ⟨a p, hclasses p hp hlo hhi⟩)

end OMA.R_Green43_green_43_variants_range_N051_N052_linear_R1
