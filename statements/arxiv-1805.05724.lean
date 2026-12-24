import Mathlib

/-!
# Flor's Decomposition Theorem for Non-Negative Real Idempotent Matrices

Source: https://arxiv.org/abs/1805.05724
Paper: Simple transitive 2-representations of left cell 2-subcategories of projective functors
for star algebras, by Jakob Zimmermann.
Location: Theorem `Flor` (Section 2).

Claim formalized:
Let I be a non-negative real n x n idempotent matrix (I * I = I) of rank k. Then there exists a
permutation matrix P (coming from a permutation sigma of Fin n) such that
  P^{-1} * I * P = [[0, A*J, A*J*B], [0, J, J*B], [0, 0, 0]]
(up to the canonical identification of Fin p ⊕ Fin q ⊕ Fin r with Fin n where p + q + r = n),
where J = diag(J_1, ..., J_k) is a block-diagonal matrix whose k blocks J_c are non-negative
idempotent matrices of rank 1, and A, B are non-negative real matrices of dimensions p x q and
q x r respectively.

Conventions:
- Non-negativity of a matrix is entrywise `0 <= M i j`.
- `P = sigma.permMatrix R`, whose inverse equals its transpose `(sigma⁻¹).permMatrix R`.
- Block decomposition of `Fin n` uses `Fin p ⊕ Fin q ⊕ Fin r` via `finSumFinEquiv` and
  `finCongr hpqr`.
- Block-diagonal matrix `J` of size `q x q` is assembled from blocks `Jblk c` of size
  `s c x s c` (with `0 < s c` and `∑ c, s c = q`) via an equivalence
  `eJ : (Σ c : Fin k, Fin (s c)) ≃ Fin q`.

Not formalized here:
- The paper's 2-representation theory results (which invoke Flor's theorem).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1805_05724

theorem main :
    ∀ (n k : ℕ) (I : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ I i j) →
      I * I = I →
      I.rank = k →
      ∃ (p q r : ℕ) (hpqr : p + q + r = n)
        (s : Fin k → ℕ) (_ : ∀ c, 0 < s c) (_ : ∑ c, s c = q)
        (eJ : (Σ c : Fin k, Fin (s c)) ≃ Fin q)
        (Jblk : ∀ c : Fin k, Matrix (Fin (s c)) (Fin (s c)) ℝ)
        (A : Matrix (Fin p) (Fin q) ℝ)
        (B : Matrix (Fin q) (Fin r) ℝ)
        (σ : Equiv.Perm (Fin n)),
        (∀ c a b, 0 ≤ Jblk c a b) ∧
        (∀ c, Jblk c * Jblk c = Jblk c) ∧
        (∀ c, (Jblk c).rank = 1) ∧
        (∀ i j, 0 ≤ A i j) ∧
        (∀ i j, 0 ≤ B i j) ∧
        let P : Matrix (Fin n) (Fin n) ℝ := σ.permMatrix ℝ
        let J : Matrix (Fin q) (Fin q) ℝ := fun i j =>
          match eJ.symm i, eJ.symm j with
          | ⟨c₁, a₁⟩, ⟨c₂, a₂⟩ =>
            if h : c₁ = c₂ then Jblk c₁ a₁ (h ▸ a₂) else 0
        let e : (Fin p ⊕ Fin q ⊕ Fin r) ≃ Fin n :=
          ((Equiv.sumAssoc (Fin p) (Fin q) (Fin r)).symm.trans
            (finSumFinEquiv.sumCongr (Equiv.refl (Fin r)))).trans
            (finSumFinEquiv.trans (finCongr hpqr))
        let M : Matrix (Fin p ⊕ Fin q ⊕ Fin r) (Fin p ⊕ Fin q ⊕ Fin r) ℝ :=
          Matrix.fromBlocks 0
            (Matrix.of fun (i : Fin p) (jk : Fin q ⊕ Fin r) =>
              Sum.elim ((A * J) i) ((A * J * B) i) jk)
            0
            (Matrix.fromBlocks J (J * B) 0 0)
        Matrix.reindex e.symm e.symm (P⁻¹ * I * P) = M := by
  sorry

end OMA.S_arxiv_1805_05724
