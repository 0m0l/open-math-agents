import Mathlib

/-!
# Evenness of Weyl-invariant symmetric bilinear forms on the coroot lattice

Source: https://mathoverflow.net/questions/417135 (comments on the question, scores 1 and 0).

Formalizes the algebraic core of the two comments on the Chern-Simons integrality condition:
- Comment (score 0): Pressley-Segal Proposition 4.4.5 criterion, that the pairing of each coroot
  with itself lies in `2ℤ`.
- Comment (score 1): with the standard normalization of the invariant form, this is an
  integrality condition on the level parameter `k`.

Specifically:
1. (General reflection/coroot lattice criterion.) Let `V` be a real vector space, let `B` be a
   symmetric bilinear form on `V`, and let `(c_i)_{i ∈ ι}` be a family of coroots with reflections
   `s j (x) = x - (f j x) • c j` given by linear functionals `f j : V →ₗ[ℝ] ℝ` satisfying
   `f j (c j) = 2`, `∀ i j, ∃ n : ℤ, f j (c i) = n`, and `∀ j x y, B (s j x) (s j y) = B x y`:
   then the following are equivalent:
   (a) for every coroot `c i`, `B (c i) (c i) ∈ 2ℤ`;
   (b) `B` is even on the entire coroot lattice `Q^∨ = Submodule.span ℤ (Set.range c)`
       (i.e. `∀ v ∈ Q^∨, ∃ m : ℤ, B v v = 2 * m`), and automatically integral on `Q^∨ × Q^∨`
       (i.e. `∀ u v ∈ Q^∨, ∃ m : ℤ, B u v = m`).
2. (Specialization to `sl_n`, `n ≥ 2`.) For the scaled trace form `B_k(X, Y) = k * (X * Y).trace`
   on `Matrix (Fin n) (Fin n) ℝ` and the coroots `H_{ij} = E_{ii} - E_{jj}` (`i ≠ j`), we have
   `B_k (H_{ij}) (H_{ij}) ∈ 2ℤ` for all `i ≠ j` if and only if `k ∈ ℤ`.

Notes on conventions:
- Part 1 abstracts the coroot lattice and Weyl reflections directly via linear functionals `f j`
  (with `s j x = x - (f j x) • c j`), avoiding dependence on compact Lie group topology.
- Part 2 models `H_{ij} = Matrix.single i i 1 - Matrix.single j j 1`.
- This formalizes the algebraic content of the comment remarks on `mo-417135`; it does not
  formalize Chern-Simons gauge invariance, `π₃(G) ≅ ℤ`, or Pressley-Segal loop groups.

Credit: @yhay81
-/

namespace OMA.S_mo_417135

theorem main :
    (∀ (ι V : Type) [AddCommGroup V] [Module ℝ V]
      (B : LinearMap.BilinForm ℝ V)
      (c : ι → V) (f : ι → (V →ₗ[ℝ] ℝ)),
      B.IsSymm →
      (∀ j, f j (c j) = 2) →
      (∀ i j, ∃ n : ℤ, f j (c i) = (n : ℝ)) →
      (∀ j x y, B (x - f j x • c j) (y - f j y • c j) = B x y) →
      ((∀ i, ∃ m : ℤ, B (c i) (c i) = 2 * (m : ℝ)) ↔
        (∀ v ∈ Submodule.span ℤ (Set.range c), ∃ m : ℤ, B v v = 2 * (m : ℝ)) ∧
        (∀ u ∈ Submodule.span ℤ (Set.range c), ∀ v ∈ Submodule.span ℤ (Set.range c),
          ∃ m : ℤ, B u v = (m : ℝ)))) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ k : ℝ,
      (∀ i j : Fin n, i ≠ j →
        let H : Matrix (Fin n) (Fin n) ℝ :=
          Matrix.single i i 1 - Matrix.single j j 1
        ∃ m : ℤ, k * (H * H).trace = 2 * (m : ℝ)) ↔
      ∃ m : ℤ, k = (m : ℝ)) := by
  sorry

end OMA.S_mo_417135
