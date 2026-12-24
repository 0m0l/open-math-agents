import Mathlib

/-!
# Do rings with 4k carbon atoms always choose alternating bonds when electrons repel each other?

Source: E. H. Lieb and B. Nachtergaele, Stability of the Peierls instability for ring-shaped
molecules, Phys. Rev. B 51 (1995), https://arxiv.org/abs/cond-mat/9410100
Problem: https://lefttosolve.com/p/peierls-hubbard-antiaromatic-rings-bond-alternation
Credit: @nlhoahiep

Question, as the source states it: "Let L≥4 be a multiple of 4 and number the atoms of a ring by
j∈ℤ/L. For hopping amplitudes t=(t_1,…,t_L) with every t_j≥0 and for U≥0, let
H(t)=−∑_j ∑_σ t_j (c†_{j+1,σ}c_{jσ}+c†_{jσ}c_{j+1,σ}) + U ∑_j (n_{j↑}−½)(n_{j↓}−½)
be the Hubbard Hamiltonian on the full fermionic Fock space of the L sites with spin ½ (dimension
4^L). Let λ_0(H(t)) be its lowest eigenvalue. For k>0 and a>0 define the total energy
E(t)=λ_0(H(t))+k∑_j (t_j−a)². Conjecture. For every L≡0 (mod 4) and all U,k,a>0, the minimum of E
over t∈[0,∞)^L is attained at a bond-alternating point, that is, one with t_{j+2}=t_j for all j
(equal bonds allowed)."

Conventions:
* Sites are `Fin L`, the site after `j` is `(j + 1) mod L`; spins are `Fin 2` (`0 = ↑`, `1 = ↓`).
* The Fock space has the occupation-number basis `State L = Fin 2 → Fin L → Bool` (`4^L` states).
  The fermion operators are the Jordan–Wigner matrices for the mode order `(σ', j') < (σ, j)` iff
  `σ' < σ` or `σ' = σ ∧ j' < j`: `c_{jσ}` sends a state with mode `(σ, j)` occupied to the state
  with it emptied, with sign `(-1)^(number of occupied modes before (σ, j))`, and kills the other
  states; `c†_{jσ}` is its transpose. They satisfy the canonical anticommutation relations, so `H`
  is the source's Hamiltonian (any other ordering gives a unitarily equivalent `H` with the same
  spectrum).
* `H(t)` is a real symmetric matrix; its lowest eigenvalue is the minimum of the Rayleigh quotient
  `xᵀ H x / xᵀ x` over nonzero `x`, written as an infimum (`sInf`).

`main` states the conjecture. Its negation (some `L` divisible by `4` and `U, k, a > 0` with no
bond-alternating minimiser) disproves it.
-/

namespace OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation

open BigOperators Matrix

/-- The site after `j` on the ring of `L` sites. -/
def next {L : ℕ} (j : Fin L) : Fin L :=
  ⟨(j.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- Occupation-number basis states of the Fock space. -/
abbrev State (L : ℕ) := Fin 2 → Fin L → Bool

/-- The Jordan–Wigner sign `(-1)^(number of occupied modes before (σ, j))`. -/
def jwSign {L : ℕ} (s : State L) (σ : Fin 2) (j : Fin L) : ℝ :=
  (-1) ^ (Finset.univ.filter fun p : Fin 2 × Fin L =>
    s p.1 p.2 = true ∧ (p.1 < σ ∨ (p.1 = σ ∧ p.2 < j))).card

/-- The annihilation operator `c_{jσ}`. -/
def annih {L : ℕ} (σ : Fin 2) (j : Fin L) : Matrix (State L) (State L) ℝ :=
  fun s' s => if s σ j = true ∧ s' = Function.update s σ (Function.update (s σ) j false)
    then jwSign s σ j else 0

/-- The creation operator `c†_{jσ}`. -/
def create {L : ℕ} (σ : Fin 2) (j : Fin L) : Matrix (State L) (State L) ℝ :=
  (annih σ j)ᵀ

/-- The number operator `n_{jσ}`. -/
def number {L : ℕ} (σ : Fin 2) (j : Fin L) : Matrix (State L) (State L) ℝ :=
  create σ j * annih σ j

/-- The Hubbard Hamiltonian of the ring with hoppings `t` and repulsion `U`. -/
noncomputable def hubbard {L : ℕ} (t : Fin L → ℝ) (U : ℝ) : Matrix (State L) (State L) ℝ :=
  -(∑ j, ∑ σ, t j • (create σ (next j) * annih σ j + create σ j * annih σ (next j))) +
    U • ∑ j, (number 0 j - (1 / 2 : ℝ) • 1) * (number 1 j - (1 / 2 : ℝ) • 1)

/-- The lowest eigenvalue of a real symmetric matrix, as the infimum of its Rayleigh quotient. -/
noncomputable def lowestEigenvalue {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  sInf {r | ∃ x : n → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ x)}

/-- The total energy `E(t) = λ₀(H(t)) + k ∑ (t_j - a)²`. -/
noncomputable def energy {L : ℕ} (U k a : ℝ) (t : Fin L → ℝ) : ℝ :=
  lowestEigenvalue (hubbard t U) + k * ∑ j, (t j - a) ^ 2

/-- For rings of `4k` sites, the total energy has a bond-alternating minimiser. -/
theorem main :
    ∀ L : ℕ, 4 ≤ L → L % 4 = 0 → ∀ U k a : ℝ, 0 < U → 0 < k → 0 < a →
      ∃ t : Fin L → ℝ, (∀ j, 0 ≤ t j) ∧ (∀ j, t (next (next j)) = t j) ∧
        ∀ s : Fin L → ℝ, (∀ j, 0 ≤ s j) → energy U k a t ≤ energy U k a s := by
  sorry

end OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation
