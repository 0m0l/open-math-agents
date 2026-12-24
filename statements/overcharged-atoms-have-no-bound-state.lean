import Mathlib

/-!
# Do strongly overcharged atoms have no bound state at all, even an excited one?

Source: https://arxiv.org/abs/2206.15393
Problem: https://lefttosolve.com/p/overcharged-atoms-have-no-bound-state
Credit: @nlhoahiep

Question, as the source states it: "For integers Z,N≥1 let H_{N,Z}=∑_i(−½Δ_{x_i}−Z/|x_i|)+∑_{i<j}1/|x_i−x_j| act on the
antisymmetric subspace of L²((ℝ³×{↑,↓})^N), as a self-adjoint operator. Conjecture (Nam,
Conjecture 7). There is a constant C>0 such that for all integers Z≥1 and N>Z+C the operator
H_{N,Z} has no eigenvalue. That is, there are no real E and Ψ≠0 in the operator domain with
H_{N,Z}Ψ=EΨ, whether E lies below, at or inside the continuous spectrum."

Conventions:
* Electron positions are `x : Fin N → ℝ³` (`ℝ³ = EuclideanSpace ℝ (Fin 3)`), spins
  `s : Fin N → Fin 2`; a wave function is `ψ : (Fin N → Fin 2) → (Fin N → ℝ³) → ℂ`. It lies in `H¹`
  when each `ψ s` is in `L²` with weak first derivatives `g s i a = ∂_{x_i^a} ψ s` in `L²`.
* `H_{N,Z}` is the self-adjoint operator of the closed form `q` on `H¹` (Friedrichs/KLMN; the
  Coulomb terms are form-bounded with bound `0`). By the representation theorem, `Ψ` is in its
  domain with `HΨ = EΨ` iff `Ψ ∈ H¹` and `q(φ, Ψ) = E ⟨φ, Ψ⟩` for every `φ` in the form domain,
  and it suffices to test `C¹` functions of compact support (a form core). The operator commutes
  with permutations, so testing against all such `φ`, not only antisymmetric ones, gives the same
  condition for antisymmetric `Ψ`.
* `q(φ, Ψ) = ½ ∑_{s,i,a} ∫ conj(∂_{x_i^a} φ s) · g s i a + ∑_s ∫ V · conj(φ s) · Ψ s`, with
  `V(x) = −∑_i Z / |x_i| + ∑_{i<j} 1 / |x_i − x_j|`.
* "`N > Z + C`" with a real constant `C > 0`.

`main` states the conjecture. Its negation (no constant works) disproves it.
-/

namespace OMA.S_overcharged_atoms_have_no_bound_state

open BigOperators MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit vector along coordinate `a` of particle `i`. -/
noncomputable def dir {N : ℕ} (i : Fin N) (a : Fin 3) : Fin N → E3 :=
  Pi.single i (EuclideanSpace.single a 1)

/-- `g` is a weak gradient of `ψ`: `∫ ψ ∂_{i,a} φ = -∫ g_{i,a} φ` for all `C¹` test functions. -/
def IsWeakGrad {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    (g : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ) : Prop :=
  ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ s i a,
    ∫ x, ψ s x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, g s i a x * (φ x : ℂ)

/-- `ψ ∈ H¹`. -/
def H1 {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : Prop :=
  (∀ s, MemLp (ψ s) 2) ∧ ∃ g, (∀ s i a, MemLp (g s i a) 2) ∧ IsWeakGrad ψ g

/-- The Coulomb potential of an atom of charge `Z` with `N` electrons. -/
noncomputable def potential {N : ℕ} (Z : ℝ) (x : Fin N → E3) : ℝ :=
  (∑ i, -(Z / ‖x i‖)) + ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0

/-- `Ψ` is an eigenfunction of `H_{N,Z}` with eigenvalue `E`: a nonzero antisymmetric `H¹` function
with weak gradient `g` solving `q(φ, Ψ) = E ⟨φ, Ψ⟩` for all `C¹` test functions `φ`. -/
def IsEigenfunction {N : ℕ} (Z E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : Prop :=
  (∃ s, ¬ ψ s =ᵐ[volume] 0) ∧
  (∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin 2),
    ∀ᵐ x, ψ (s ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * ψ s x) ∧
  ∃ g, (∀ s, MemLp (ψ s) 2) ∧ (∀ s i a, MemLp (g s i a) 2) ∧ IsWeakGrad ψ g ∧
    ∀ φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, (∀ s, ContDiff ℝ 1 (φ s) ∧ HasCompactSupport (φ s)) →
      (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φ s) x (dir i a)) * g s i a x) +
          (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x) =
        (E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x

/-- Strongly overcharged atoms have no eigenvalue at all. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ Z N : ℕ, 1 ≤ Z → (Z : ℝ) + C < N →
      ∀ (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ), ¬ IsEigenfunction (Z : ℝ) E ψ := by
  sorry

end OMA.S_overcharged_atoms_have_no_bound_state
