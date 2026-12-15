import Mathlib

/-!
# T-fixed parts of t_i Z_λ Z_λ^* for a partition λ

Source: https://arxiv.org/abs/2602.00984, Lemma lem:comb (Noah Arbesfeld, Martijn Kool and
Woonam Lim, "The geometry of Nekrasov's gauge origami theory").

Let λ be an integer partition and Z_λ = Σ_{(i,j) ∈ λ} t_1^i t_2^j, a Laurent polynomial in
t_1, t_2, t_3, t_4, with dual Z_λ^* = Σ_{(i,j) ∈ λ} t_1^{-i} t_2^{-j}. With (-)^T the T-fixed
part for the torus T = Z(t_1 t_2 t_3 t_4 - 1), the lemma states
* dim (t_2 Z_λ Z_λ^*)^T = |λ| - ℓ(λ),
* dim (t_3 Z_λ Z_λ^*)^T = 0,
* dim (t_1 t_2 Z_λ Z_λ^*)^T = |λ| - h_λ(0,0),
* dim (t_1 t_3 Z_λ Z_λ^*)^T = 0,
where ℓ(λ) is the length and h_λ(0,0) the hook length at (0,0).

Encoding: a Laurent polynomial in t_1, ..., t_4 with integer coefficients is an element of
`AddMonoidAlgebra ℤ (Fin 4 → ℤ)`, the monomial t^v being `single v 1`. A character t^v is
trivial on T exactly when v is a multiple of (1,1,1,1), i.e. v 0 = v 1 = v 2 = v 3; the
dimension of the T-fixed part of a class f = Σ c_v t^v is Σ c_v over those v (`dimT`).
The partition λ is a Mathlib `YoungDiagram`, its cell (i, j) is in row i and column j, so
|λ| = `λ.cells.card`, ℓ(λ) = `λ.colLen 0` (the number of rows), and the hook length at (0,0)
is `λ.rowLen 0 + λ.colLen 0 - 1` (arm, leg and the cell itself); the third identity is stated
for nonempty λ, where h_λ(0,0) is defined.

Credit: @yhay81

Not stated: the abstract's conjecture on framed sheaves and the other results of the paper.
-/

namespace OMA.S_arxiv_2602_00984

/-- The exponent vector of t_1^i t_2^j. -/
def ex (c : ℕ × ℕ) : Fin 4 → ℤ := ![(c.1 : ℤ), (c.2 : ℤ), 0, 0]

/-- Z_λ = Σ_{(i,j) ∈ λ} t_1^i t_2^j. -/
noncomputable def Z (μ : YoungDiagram) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  ∑ c ∈ μ.cells, AddMonoidAlgebra.single (ex c) 1

/-- Z_λ^* = Σ_{(i,j) ∈ λ} t_1^{-i} t_2^{-j}. -/
noncomputable def Zdual (μ : YoungDiagram) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  ∑ c ∈ μ.cells, AddMonoidAlgebra.single (-ex c) 1

/-- The monomial t^v. -/
noncomputable def mono (v : Fin 4 → ℤ) : AddMonoidAlgebra ℤ (Fin 4 → ℤ) :=
  AddMonoidAlgebra.single v 1

/-- t^v is trivial on T = {t_1 t_2 t_3 t_4 = 1} iff v is a multiple of (1,1,1,1). -/
def TFixed (v : Fin 4 → ℤ) : Prop := v 0 = v 1 ∧ v 1 = v 2 ∧ v 2 = v 3

instance (v : Fin 4 → ℤ) : Decidable (TFixed v) := by unfold TFixed; infer_instance

/-- dim (f)^T: the sum of the coefficients of the T-fixed monomials of f. -/
noncomputable def dimT (f : AddMonoidAlgebra ℤ (Fin 4 → ℤ)) : ℤ :=
  f.coeff.sum fun v c => if TFixed v then c else 0

theorem main :
    ∀ μ : YoungDiagram,
      dimT (mono ![0, 1, 0, 0] * Z μ * Zdual μ) = (μ.cells.card : ℤ) - μ.colLen 0 ∧
      dimT (mono ![0, 0, 1, 0] * Z μ * Zdual μ) = 0 ∧
      ((0, 0) ∈ μ → dimT (mono ![1, 1, 0, 0] * Z μ * Zdual μ) =
        (μ.cells.card : ℤ) - (μ.rowLen 0 + μ.colLen 0 - 1 : ℕ)) ∧
      dimT (mono ![1, 0, 1, 0] * Z μ * Zdual μ) = 0 := by
  sorry

end OMA.S_arxiv_2602_00984
