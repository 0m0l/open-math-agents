import Mathlib

/-!
# Is √(216/13) the largest crystal-field splitting of a J = 4 level, in units of its root-mean-square width?

Source: https://arxiv.org/abs/0907.1989
Problem page: https://lefttosolve.com/chemistry/p/maximal-crystal-field-splitting-j-four
Credit: @SpicyTrading

The question: is `max ΔE(H) / σ(H) = √(216/13)`, the maximum being over the nonzero Hermitian matrices `H` in
`V₂ ⊕ V₄ ⊕ V₆`, where `V_k` is spanned by the matrices got from `J₊ ^ k` by applying `X ↦ J₋ X - X J₋` repeatedly,
`0, 1, …, 2k` times? Here `E₁ ≤ … ≤ E₉` are the eigenvalues of `H` (with multiplicity), `ΔE = E₉ - E₁` and
`σ = √((1/9) ∑ Eₙ²)`.

`IsGreatest` says both halves of `max`: the value `√(216/13)` is attained by some such `H`, and no such `H` exceeds
it. Since `∑ Eₙ² = Tr H²`, the second half is the inequality `(E₉ - E₁)² ≤ (24/13) Tr H²` of the problem page.
-/

namespace OMA.S_maximal_crystal_field_splitting_j_four

open Matrix

/-- The raising operator `J₊` of the spin-4 representation, in the basis `|M⟩` with `M = 4, 3, …, -4`: the index
`i : Fin 9` stands for `M = 4 - i`. The only nonzero entries are
`⟨M + 1| J₊ |M⟩ = √(4·5 - M(M + 1))`, in the row just above the column `j` of `M = 4 - j`. -/
noncomputable def Jplus : Matrix (Fin 9) (Fin 9) ℂ := Matrix.of fun i j =>
  if i.val + 1 = j.val then ((√(20 - (4 - (j.val : ℝ)) * (4 - (j.val : ℝ) + 1)) : ℝ) : ℂ) else 0

/-- The lowering operator `J₋`, the adjoint of `J₊`. -/
noncomputable def Jminus : Matrix (Fin 9) (Fin 9) ℂ := Jplusᴴ

/-- `V k`: the complex span of the `2k + 1` matrices obtained from `J₊ ^ k` by applying `X ↦ J₋ X - X J₋`
repeatedly, `0, 1, …, 2k` times (the tensor operators of rank `k`). -/
noncomputable def V (k : ℕ) : Submodule ℂ (Matrix (Fin 9) (Fin 9) ℂ) :=
  Submodule.span ℂ (Set.range fun n : Fin (2 * k + 1) =>
    (fun X : Matrix (Fin 9) (Fin 9) ℂ => Jminus * X - X * Jminus)^[n.val] (Jplus ^ k))

/-- The crystal fields: the Hermitian matrices in `V 2 ⊕ V 4 ⊕ V 6`. -/
def IsCrystalField (H : Matrix (Fin 9) (Fin 9) ℂ) : Prop := H.IsHermitian ∧ H ∈ V 2 ⊔ V 4 ⊔ V 6

/-- The total splitting `ΔE = E₉ - E₁`: the largest eigenvalue minus the smallest. -/
noncomputable def splitting {H : Matrix (Fin 9) (Fin 9) ℂ} (hH : H.IsHermitian) : ℝ :=
  (⨆ n, hH.eigenvalues n) - ⨅ n, hH.eigenvalues n

/-- The root-mean-square width `σ = √((1/9) ∑ Eₙ²)`, the sum being over the nine eigenvalues with multiplicity. -/
noncomputable def width {H : Matrix (Fin 9) (Fin 9) ℂ} (hH : H.IsHermitian) : ℝ :=
  √(1 / 9 * ∑ n, hH.eigenvalues n ^ 2)

/-- The largest value of `ΔE(H) / σ(H)` over the nonzero crystal fields `H` of a `J = 4` level is `√(216/13)`. -/
theorem main : IsGreatest
    {r : ℝ | ∃ (H : Matrix (Fin 9) (Fin 9) ℂ) (hH : IsCrystalField H), H ≠ 0 ∧ r = splitting hH.1 / width hH.1}
    √(216 / 13) := by
  sorry

end OMA.S_maximal_crystal_field_splitting_j_four
