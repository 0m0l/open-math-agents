import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1
-- Credit: @chunter18

/-!
Major/minor arc split of the short-interval Fourier energy, uniform in the frequency.

* `H1` (major arcs): frequencies `α = a/q + β` with `q ≤ Q` and `q m |β| ≤ Q`. This is the
  deep part. Partial summation in `β` cuts the window `r < 2m` into about `Q` blocks of length
  `m/Q`, and the twist `e(ar/q)` splits by residue classes mod `q`. So `H1` follows from the
  Matomäki–Radziwiłł theorem along arithmetic progressions with bounded modulus, at scale `m/Q`.
* `H2` (minor arcs): frequencies at distance more than `Q/(q m)` from every `a/q` with `q ≤ Q`.
  This is elementary (Matomäki–Radziwiłł–Tao, arXiv:1503.05121, §3). The ingredients:
  - a Turán–Kubilius / Ramaré decomposition over a finite set of primes with large `∑ 1/p`;
  - `λ(pm) = -λ(m)` and Cauchy–Schwarz;
  - Vinogradov's lemma `∑_{d ≤ D} min(H, 1/‖αd‖) ≪ (D/q + 1)(H + q log q)`, applied after
    Dirichlet approximation gives `q ≤ m/Q` and hence `q > Q` on the minor arcs.

`main` is the case split. Either some `a/q` with `q ≤ Q₀` lies within `Q₀/(q m)` of `α`
(apply `H1` with `β = α - a/q`), or none does (apply `H2`).
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1

open Finset Filter
open scoped Topology

/-- Major arcs: frequencies within `Q/(q m)` of a rational `a/q` with `q ≤ Q`. -/
def H1 : Prop :=
  ∀ Q : ℕ, ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N →
    ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → ∀ β : ℝ, (q : ℝ) * m * |β| ≤ Q →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * ((a : ℝ) / q + β) * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ)

/-- Minor arcs: frequencies at distance more than `Q/(q m)` from every `a/q` with `q ≤ Q`. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∃ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N → ∀ α : ℝ,
      (∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → (Q : ℝ) < (q : ℝ) * m * |α - (a : ℝ) / q|) →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1.H1 := by
  intro hmaj hmin e he
  obtain ⟨Q₀, hQ⟩ := hmin e he
  obtain ⟨M₂, hM₂⟩ := hQ Q₀ le_rfl
  obtain ⟨M₁, hM₁⟩ := hmaj Q₀ e he
  refine ⟨max M₁ M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with N h1 h2
  intro m hm hm0 hmN b hb α
  by_cases hc : ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q₀ ∧ (q : ℝ) * m * |α - (a : ℝ) / q| ≤ Q₀
  · obtain ⟨a, q, hq1, hqQ, hle⟩ := hc
    have h := h1 m (le_of_max_le_left hm) hm0 hmN b hb a q hq1 hqQ (α - (a : ℝ) / q) hle
    have hα : (a : ℝ) / q + (α - (a : ℝ) / q) = α := by ring
    rwa [hα] at h
  · simp only [not_exists, not_and, not_le] at hc
    exact h2 m (le_of_max_le_right hm) hm0 hmN b hb α (fun a q hq1 hqQ => hc a q hq1 hqQ)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1
