import Mathlib

/-!
# Riemann Constant Vector Equation `2K ≡ -A(C)` and `2^{2g}` Half-Period Solutions

Source: https://mathoverflow.net/q/212505 (question body: given a compact
genus-`g` Riemann surface `X`, Jacobian `J(X) = C^g / Lambda` with
`Lambda = Z^g + Omega Z^g`, and canonical divisor `C`, the equation
`2K ≡ -A(C) (mod Lambda)` has exactly `2^{2g}` solutions
`K_j = h_j - (1/2) A(C)` where `h_j = alpha_j + Omega beta_j` ranges over the
`2^{2g}` half-periods `alpha_j, beta_j ∈ {0, 1/2}^g`).

This statement formalizes four exact algebraic pillars directly from the
question:

1. Exact lattice bijection and `2^{2g}` count of half-periods on the
   complex torus `ℂ^g / Λ` (modeled cleanly over any `ℝ`-linearly independent
   period basis `e : Fin (2 * g) → V` of a real vector space `V` — including
   `e_k, Ω e_k` for `Im Ω` invertible!):
   - `2 • v ∈ Λ ↔ ∃ c : Fin (2 * g) → ℤ, v = ∑ i, ((c i : ℝ) / 2) • e i`,
   - two such vectors differ by an element of `Λ` iff their integer vectors
     `c₁, c₂` are congruent modulo `2` componentwise,
   - the `2^{2g}` half-period representatives `h(ε) = ∑ i, ((ε i : ℝ) / 2) • e i`
     for `ε : Fin (2 * g) → ZMod 2` are pairwise distinct modulo `Λ`,
     exhaust all `2`-torsion classes, and satisfy `Fintype.card (Fin (2 * g) → ZMod 2) = 2 ^ (2 * g)`!
2. Exact torsor classification of all solutions to `2 • K ≡ -a (mod Λ)`
   for any fixed canonical image `a : V`:
   - `K₀ := -(1 / 2 : ℝ) • a` is a particular solution,
   - `K` satisfies `2 • K - (-a) ∈ Λ` iff there exists a unique
     `ε : Fin (2 * g) → ZMod 2` such that `K - (h(ε) + K₀) ∈ Λ`!
3. Even/odd theta characteristic parity counting:
   for the Arf/theta-characteristic quadratic form
   `q(α, β) = 4 * ∑ k : Fin g, α k * β k ∈ ZMod 2` on
   `Fin g → ZMod 2 × ZMod 2` (`(α_k, β_k) ∈ {0, 1}^2`):
   - `q(α, β) = 0` (even) holds for exactly `2^{g-1} * (2^g + 1)` half-periods,
   - `q(α, β) = 1` (odd) holds for exactly `2^{g-1} * (2^g - 1)` half-periods,
   - their sum equals `2^{2g}` (check `g = 1`: `3` even + `1` odd = `4`;
     `g = 2`: `10` even + `6` odd = `16`; `g = 3`: `36` even + `28` odd = `64`!).
4. Canonical divisor degree `2g - 2` and translation invariance of `2K ≡ -A(C)`:
   changing `C` by a principal divisor `P` with `A(P) ∈ Λ` (Abel's theorem)
   leaves the solution set `{K mod Λ | 2K + A(C) ∈ Λ}` completely unchanged!

What is not formalized: Riemann's theta-vanishing theorem characterizing the
unique Riemann constant vector `K` via `θ(W, Ω) = 0 ⇔ W = A(D) - K`.

Credit: @yhay81
-/

namespace OMA.S_mo_212505

/-- Arf / theta-characteristic parity `∑ k, α k * β k` in `ZMod 2`. -/
def thetaParity (g : ℕ) (α β : Fin g → ZMod 2) : ZMod 2 :=
  ∑ k : Fin g, α k * β k

/-- Lattice `Λ = ℤ-span` of a period basis `e : Fin m → V`. -/
def periodLattice {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ} (e : Fin m → V) :
    AddSubgroup V where
  carrier := {v | ∃ n : Fin m → ℤ, v = ∑ i : Fin m, (n i : ℝ) • e i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    refine ⟨n₁ + n₂, ?_⟩
    simp [add_smul, Finset.sum_add_distrib]
  neg_mem' := by
    rintro _ ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    simp [Finset.sum_neg_distrib]

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (g : ℕ) (e : Fin (2 * g) → V),
      LinearIndependent ℝ e →
      let half : (Fin (2 * g) → ZMod 2) → V := fun ε ↦
        ∑ i : Fin (2 * g), (((ε i).val : ℝ) / 2) • e i
      Fintype.card (Fin (2 * g) → ZMod 2) = 2 ^ (2 * g) ∧
      (∀ ε : Fin (2 * g) → ZMod 2, (2 : ℕ) • half ε ∈ periodLattice e) ∧
      (∀ ε₁ ε₂ : Fin (2 * g) → ZMod 2,
        half ε₁ - half ε₂ ∈ periodLattice e ↔ ε₁ = ε₂) ∧
      (∀ (a K : V),
        (2 : ℕ) • K + a ∈ periodLattice e ↔
          ∃! ε : Fin (2 * g) → ZMod 2,
            K - (half ε - (1 / 2 : ℝ) • a) ∈ periodLattice e)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (g : ℕ) (e : Fin (2 * g) → V) (a p K : V),
      p ∈ periodLattice e →
      ((2 : ℕ) • K + (a + p) ∈ periodLattice e ↔ (2 : ℕ) • K + a ∈ periodLattice e)) ∧
    (∀ g : ℕ, 1 ≤ g →
      let evenC := ((Finset.univ : Finset ((Fin g → ZMod 2) × (Fin g → ZMod 2))).filter
        fun p ↦ thetaParity g p.1 p.2 = 0).card
      let oddC := ((Finset.univ : Finset ((Fin g → ZMod 2) × (Fin g → ZMod 2))).filter
        fun p ↦ thetaParity g p.1 p.2 = 1).card
      evenC = 2 ^ (g - 1) * (2 ^ g + 1) ∧
      oddC = 2 ^ (g - 1) * (2 ^ g - 1) ∧
      evenC + oddC = 2 ^ (2 * g)) := by
  sorry

end OMA.S_mo_212505
