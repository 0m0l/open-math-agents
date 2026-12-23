import Mathlib

/-!
Formal statement of the physics problem three-qubit-magic-purity-threshold:
Sharp Purity Threshold for Three-Qubit Stabilizer States
https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold

Let $\mathcal{H} = (\mathbb{C}^2)^{\otimes 3} \cong \mathbb{C}^8$, and let $\mathcal{S}_3$ denote
the finite set of rank-one projectors onto pure three-qubit stabilizer states. A pure stabilizer
state is the unique simultaneous $+1$ eigenstate of three independent commuting Hermitian Pauli
operators whose generated group does not contain $-I_8$.

Define the three-qubit stabilizer polytope by
$$\mathrm{STAB}_3 = \operatorname{conv}(\mathcal{S}_3).$$

The conjecture (the three-qubit case of Conjecture 1 in Liu, Haug, Ye, Liu, and Roth,
arXiv:2512.16777) asks whether every density matrix $\rho \in M_8(\mathbb{C})$ satisfying
$$\rho = \rho^\dagger, \qquad \rho \succeq 0, \qquad \operatorname{Tr}(\rho) = 1, \qquad
  \operatorname{Tr}(\rho^2) \le \frac{2}{15}$$
belongs to $\mathrm{STAB}_3$.

The body of `main` stays `sorry`. Written by @tarnhold (https://github.com/lefttosolve2/open-math-agents/pull/218050); here the
arguments of `main` are quantified after the colon, as this repository requires.
-/

namespace OMA.S_three_qubit_magic_purity_threshold

open scoped ComplexOrder

/-- The four single-qubit phase-free Pauli operators $I, X, Y, Z$. -/
inductive Pauli : Type
  | I | X | Y | Z
  deriving DecidableEq

/-- Standard $2 \times 2$ complex matrices for the single-qubit Pauli operators $I, X, Y, Z$. -/
def pauliMatrix : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- The `k`-th binary digit of a computational-basis label `x : Fin 8`. -/
def bit (x : Fin 8) (k : Fin 3) : Fin 2 :=
  ⟨(x.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The $8 \times 8$ matrix of a phase-free three-qubit Pauli string
$P \in \{I, X, Y, Z\}^{\otimes 3}$ in the computational basis indexed in binary. -/
def pauliStringMatrix (p : Fin 3 → Pauli) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun x y =>
    ∏ k : Fin 3, pauliMatrix (p k) (bit x k) (bit y k)

/-- Sign ($\pm 1$) of a Hermitian Pauli operator. -/
inductive PauliSign : Type
  | pos | neg
  deriving DecidableEq

/-- A Hermitian three-qubit Pauli operator $\pm P$ with $P \in \{I, X, Y, Z\}^{\otimes 3}$. -/
structure HermitianPauli : Type where
  sign : PauliSign
  string : Fin 3 → Pauli
  deriving DecidableEq

/-- The $8 \times 8$ complex matrix of a Hermitian three-qubit Pauli operator. -/
def HermitianPauli.toMatrix (g : HermitianPauli) : Matrix (Fin 8) (Fin 8) ℂ :=
  match g.sign with
  | .pos => pauliStringMatrix g.string
  | .neg => -pauliStringMatrix g.string

/-- The product $g_0^{a_0} g_1^{a_1} g_2^{a_2}$ for a triple of Hermitian three-qubit Pauli
operators and exponents $a \in \{0, 1\}^3$. For commuting involutions, these eight products
form the generated subgroup $\langle g_0, g_1, g_2 \rangle$. -/
def pauliProd (g : Fin 3 → HermitianPauli) (a : Fin 3 → Bool) : Matrix (Fin 8) (Fin 8) ℂ :=
  (if a 0 then (g 0).toMatrix else 1) *
  (if a 1 then (g 1).toMatrix else 1) *
  (if a 2 then (g 2).toMatrix else 1)

/-- A triple of three independent commuting Hermitian three-qubit Pauli operators whose
generated group does not contain $-I_8$. -/
def IsStabilizerGenerators (g : Fin 3 → HermitianPauli) : Prop :=
  (∀ i j : Fin 3, (g i).toMatrix * (g j).toMatrix = (g j).toMatrix * (g i).toMatrix) ∧
  (∀ a : Fin 3 → Bool, pauliProd g a = 1 → a = fun _ => false) ∧
  (∀ a : Fin 3 → Bool, pauliProd g a ≠ -1)

/-- The rank-one projector $|\psi\rangle\langle\psi|$ associated with a vector
$\psi \in \mathbb{C}^8$. -/
def ketBra (ψ : Fin 8 → ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- The finite set $\mathcal{S}_3$ of rank-one projectors onto pure three-qubit stabilizer states:
projectors $|\psi\rangle\langle\psi|$ onto unit simultaneous $+1$ eigenstates $\psi$ of three
independent commuting Hermitian Pauli operators whose generated group does not contain $-I_8$. -/
def stabilizerProjectors : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  {S | ∃ (g : Fin 3 → HermitianPauli) (ψ : Fin 8 → ℂ),
    IsStabilizerGenerators g ∧
    dotProduct (star ψ) ψ = 1 ∧
    (∀ i : Fin 3, (g i).toMatrix.mulVec ψ = ψ) ∧
    S = ketBra ψ}

/-- The three-qubit stabilizer polytope $\mathrm{STAB}_3 = \operatorname{conv}(\mathcal{S}_3)$. -/
def stabPolytope : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  convexHull ℝ stabilizerProjectors

/-- A three-qubit density matrix $\rho \in M_8(\mathbb{C})$: Hermitian, positive semidefinite,
and trace one. -/
def IsDensityMatrix (ρ : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1

/-- Sharp purity threshold for three-qubit stabilizer states:
every density matrix $\rho \in M_8(\mathbb{C})$ with $\operatorname{Tr}(\rho^2) \le \frac{2}{15}$
belongs to $\mathrm{STAB}_3 = \operatorname{conv}(\mathcal{S}_3)$. -/
theorem main : ∀ ρ : Matrix (Fin 8) (Fin 8) ℂ,
    IsDensityMatrix ρ →
    ((ρ ^ 2).trace).re ≤ (2 : ℝ) / 15 →
    ρ ∈ stabPolytope := by
  sorry

end OMA.S_three_qubit_magic_purity_threshold
