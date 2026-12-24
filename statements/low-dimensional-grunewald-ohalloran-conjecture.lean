import Mathlib

/-!
# Grunewald–O'Halloran degeneration conjecture for characteristically nilpotent non-filiform Lie algebras of dimensions 8 and 9

Source: https://arxiv.org/abs/2612.25385
Credit: @SkylerIreland

Let `V` be a complex vector space of dimension `n ∈ {8, 9}`, and let `𝓛_n` be the affine variety
of complex Lie algebra laws on `V` (skew-symmetric bilinear maps `μ : Λ²V → V` satisfying the
Jacobi identity), with the change-of-basis action of `GL(V)` and orbit closure in the Zariski
topology. A Lie algebra `μ` is a proper degeneration of `λ` if `μ` lies in the closure of
`GL(V) · λ` but not in `GL(V) · λ`. A Lie algebra is characteristically nilpotent if all of its
derivations are nilpotent, and filiform if it has maximal nilpotency index `n - 1`. Is every
complex characteristically nilpotent, non-filiform nilpotent Lie algebra of dimension `8` or `9` a
proper degeneration of another (nonisomorphic) complex Lie algebra?

`V` is `ℂⁿ` and a law is given by its structure constants, `c i j k` being the `k`-th coordinate of
`[e_i, e_j]`, so `𝓛_n` sits in the affine space `ℂ^{n³}`; it is Zariski closed there, so the
closure of an orbit in `𝓛_n` is its closure in `ℂ^{n³}`, the common zero set of the polynomials
vanishing on the orbit. `GL(V)` acts by `(g · μ)(x, y) = g μ(g⁻¹ x, g⁻¹ y)`. Derivations are the
matrices `D` with `D[x, y] = [Dx, y] + [x, Dy]`. The lower central series is `C¹ = V`,
`C^{k+1} = [V, C^k]`; the nilpotency index is the least `s` with `C^{s+1} = 0`, and `lcs c k`
below is `C^{k+1}`.
-/

namespace OMA.S_low_dimensional_grunewald_ohalloran_conjecture

open Matrix

/-- Structure constants on `ℂⁿ`: `c i j k` is the `k`-th coordinate of `[e_i, e_j]`. -/
abbrev Law (n : ℕ) := Fin n → Fin n → Fin n → ℂ

/-- The bracket of the law `c`. -/
def br {n : ℕ} (c : Law n) (x y : Fin n → ℂ) : Fin n → ℂ :=
  fun k => ∑ i, ∑ j, x i * y j * c i j k

/-- `c` is a Lie algebra law: alternating and satisfying the Jacobi identity. -/
def IsLieLaw {n : ℕ} (c : Law n) : Prop :=
  (∀ x, br c x x = 0) ∧ ∀ x y z, br c x (br c y z) + br c y (br c z x) + br c z (br c x y) = 0

/-- The change-of-basis action `(g · c)(x, y) = g c(g⁻¹ x, g⁻¹ y)`. -/
def act {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (c : Law n) : Law n :=
  fun i j => (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ
    br c ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ (Pi.single i 1 : Fin n → ℂ))
      ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ (Pi.single j 1 : Fin n → ℂ))

/-- The orbit `GL(V) · c`. -/
def orbit {n : ℕ} (c : Law n) : Set (Law n) :=
  Set.range fun g => act g c

/-- The Zariski closure in `ℂ^{n³}`: the common zeros of the polynomials vanishing on `S`. -/
def zariskiClosure {n : ℕ} (S : Set (Law n)) : Set (Law n) :=
  {c | ∀ p : MvPolynomial (Fin n × Fin n × Fin n) ℂ,
    (∀ d ∈ S, MvPolynomial.eval (fun t => d t.1 t.2.1 t.2.2) p = 0) →
      MvPolynomial.eval (fun t => c t.1 t.2.1 t.2.2) p = 0}

/-- `D` is a derivation of `c`. -/
def IsDerivation {n : ℕ} (c : Law n) (D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x y, D *ᵥ br c x y = br c (D *ᵥ x) y + br c x (D *ᵥ y)

/-- `c` is characteristically nilpotent: all of its derivations are nilpotent. -/
def IsCharNilpotent {n : ℕ} (c : Law n) : Prop :=
  ∀ D, IsDerivation c D → IsNilpotent D

/-- The lower central series, `lcs c k = C^{k+1}`. -/
def lcs {n : ℕ} (c : Law n) : ℕ → Submodule ℂ (Fin n → ℂ)
  | 0 => ⊤
  | k + 1 => Submodule.span ℂ {z | ∃ x y, y ∈ lcs c k ∧ z = br c x y}

/-- `c` is nilpotent. -/
def IsNilpotentLaw {n : ℕ} (c : Law n) : Prop :=
  ∃ k, lcs c k = ⊥

/-- `c` is filiform: its nilpotency index is `n - 1`. -/
def IsFiliform {n : ℕ} (c : Law n) : Prop :=
  lcs c (n - 1) = ⊥ ∧ lcs c (n - 2) ≠ ⊥

theorem main : ∀ n : ℕ, (n = 8 ∨ n = 9) → ∀ c : Law n, IsLieLaw c → IsCharNilpotent c →
    ¬ IsFiliform c → IsNilpotentLaw c →
      ∃ d : Law n, IsLieLaw d ∧ c ∈ zariskiClosure (orbit d) ∧ c ∉ orbit d := by
  sorry

end OMA.S_low_dimensional_grunewald_ohalloran_conjecture
