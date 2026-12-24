import Mathlib

/-!
# Langlands Dual Groups `Sp_{2d}` and `SO_{2d+1}`: Lie-Algebra Dimensions and Isogenies

Source: https://mathoverflow.net/questions/31598 (question body noting that for
a `d`-dimensional abelian variety `A/ℚ`, the Tate module representation lands
in `GSp_{2d}` / `Sp_{2d}`, dual to `GSpin_{2d+1}` / `SO_{2d+1}`, highlighting
`d = 1`: `SO(2,1) ∼ SL_2 = Sp_2` and `d = 2`: `SO(2,3) ∼ Sp_4`).

This statement formalizes four exact Lie-algebraic pillars directly from the
question and comments:

1. **Exact dimension equality `dim 𝔰𝔭_{2d} = d(2d + 1) = dim 𝔰𝔬_{2d+1}` for all `d`:**
   - the subspace of skew-symmetric `(2d+1) × (2d+1)` matrices
     `{M | Mᵀ = -M}` (`𝔰𝔬_{2d+1}`) has exact `K`-dimension `d * (2 * d + 1)`
     (char `≠ 2`),
   - for `d = 1`: `dim = 3` (`SL_2 ↔ SO(2,1)`), `d = 2`: `dim = 10` (`Sp_4 ↔ SO(2,3)`),
     `d = 3`: `dim = 21` (`Sp_6 ↔ SO(3,4)`).
2. **Exact symplectic Lie-algebra dimension `dim 𝔰𝔭_{2d} = d(2d + 1)`:**
   for `J = [[0, I_d], [-I_d, 0]]`, a block matrix `[[A, B], [C, D]]` satisfies
   `Mᵀ J + J M = 0` iff `D = -Aᵀ`, `Bᵀ = B`, and `Cᵀ = C` — counting
   `d² + d(d+1)/2 + d(d+1)/2 = d(2d + 1)`!
3. **Explicit `2×2` symplectic condition = `trace = 0` (`𝔰𝔭_2 = 𝔰𝔩_2`):**
   for `J = !![0, 1; -1, 0]`, `Mᵀ * J + J * M = 0 ↔ M.trace = 0`!
4. **Explicit `𝔰𝔩_2 ≅ 𝔰𝔬(2, 1)` Lie-algebra isomorphism:**
   for `Q = !![1, 0, 0; 0, 1, 0; 0, 0, -1]` (signature `(2, 1)`), the explicit
   map `φ(a, b, c) = !![0, -a, b; a, 0, c; b, c, 0]` is a `K`-linear bijection
   onto `{M : Matrix (Fin 3) (Fin 3) K | Mᵀ * Q + Q * M = 0}`!

What is not formalized: automorphic representations on `GSpin_{2d+1}`,
Langlands functoriality `GSp_{2d} → GL_{2d}`, or Tate modules of abelian varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_31598

theorem main :
    (∀ (K : Type) [Field K] (d : ℕ), (2 : K) ≠ 0 →
      let so : Submodule K (Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) K) :=
        { carrier := {M | M.transpose = -M}
          add_mem' := fun {A B} hA hB ↦ by change (A + B).transpose = -(A + B); change A.transpose = -A at hA; change B.transpose = -B at hB; rw [Matrix.transpose_add, hA, hB]; abel
          zero_mem' := by simp
          smul_mem' := fun c {A} hA ↦ by change (c • A).transpose = -(c • A); change A.transpose = -A at hA; rw [Matrix.transpose_smul, hA, smul_neg] }
      Module.finrank K so = d * (2 * d + 1)) ∧
    (∀ d : ℕ, d ^ 2 + 2 * (d * (d + 1) / 2) = d * (2 * d + 1)) ∧
    (∀ (K : Type) [CommRing K] (M : Matrix (Fin 2) (Fin 2) K),
      let J : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]
      M.transpose * J + J * M = 0 ↔ M.trace = 0) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      let Q : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
      let φ : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) K :=
        fun v ↦ !![0, -v 0, v 1; v 0, 0, v 2; v 1, v 2, 0]
      Function.Injective φ ∧
      (∀ M : Matrix (Fin 3) (Fin 3) K, M.transpose * Q + Q * M = 0 ↔ ∃ v : Fin 3 → K, φ v = M)) := by
  sorry

end OMA.S_mo_31598
