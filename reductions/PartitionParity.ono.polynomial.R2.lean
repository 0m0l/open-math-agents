import FormalConjectures.Paper.PartitionParity

/-!
# A single parity change on a normalized progression

On any tail, translate until all Taylor coefficients are positive. Dilate the
variable to clear their denominators and factor out the starting value b.
This leaves a primitive polynomial with constant term one and no missing powers.
A single deviation from the parity at b then gives both parities on that tail.
-/

namespace OMA.R_PartitionParity_ono_polynomial_R2

open Filter Polynomial Nat

/-- Affine normalization beyond an arbitrary cutoff, preserving the degree. -/
def H1 : Prop :=
  ∀ g : ℚ[X], 0 < g.natDegree →
    (∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) →
    (∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) →
    ∀ N : ℕ, ∃ (a s b : ℕ) (c : ℕ → ℕ),
      N < a ∧ 0 < s ∧ 0 < b ∧ (∀ i ∈ Finset.range g.natDegree, 0 < c i) ∧
      ∀ n : ℕ, g.eval ((a + s * n : ℕ) : ℚ) =
        ↑(b * (1 + ∑ i ∈ Finset.range g.natDegree, c i * n ^ (i + 1)))

/-- A dilated primitive polynomial with positive coefficients admits a parity change. -/
def H2 : Prop :=
  ∀ b d : ℕ, 0 < b → 0 < d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      partitionNumber b % 2

theorem main : H1 → H2 → type_of% @PartitionParity.ono.polynomial := by
  intro normalize flipParity g hg hint hpos
  let f := fun n : ℕ => partitionNumber ⌊g.eval (n : ℚ)⌋₊
  have hit (N r : ℕ) (hr : r < 2) : ∃ m : ℕ, f m % 2 = r ∧ N < m := by
    obtain ⟨a, s, b, c, ha, _, hb, hc, heval⟩ := normalize g hg hint hpos N
    obtain ⟨n, hn⟩ := flipParity b g.natDegree hb hg c hc
    have h₀ : f a = partitionNumber b := by
      have h := heval 0
      simp at h
      simp [f, h]
    have hdiff : f (a + s * n) % 2 ≠ f a % 2 := by
      rw [h₀]
      simpa only [f, heval, Nat.floor_natCast] using hn
    by_cases h : f a % 2 = r
    · exact ⟨a, h, ha⟩
    · exact ⟨a + s * n, by omega, by omega⟩
  constructor
  · apply Set.infinite_iff_exists_gt.mpr
    intro N
    obtain ⟨m, hm, hN⟩ := hit N 0 (by decide)
    exact ⟨m, Nat.even_iff.mpr hm, hN⟩
  · apply Set.infinite_iff_exists_gt.mpr
    intro N
    obtain ⟨m, hm, hN⟩ := hit N 1 (by decide)
    exact ⟨m, Nat.odd_iff.mpr hm, hN⟩

end OMA.R_PartitionParity_ono_polynomial_R2
