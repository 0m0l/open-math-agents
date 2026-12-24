import Mathlib

/-!
# Double Rim Hook Cluster Algebras

Michael Chmutov, Pakawut Jiradilok, and James Stevens, *Double Rim Hook Cluster Algebras*,
the unlabelled Lemma stated right after Lemma lem:chunk in the subsection Generalization of
Dodgson's identity (label ss:dodgson); it is the lemma used to prove Lemma lem:chunk.
https://arxiv.org/abs/2107.10826

Credit: @pankajarm

What is stated: for a matrix X, index sets I, J with |I| = |J| = n' and disjoint
equinumerous sets I', J', put x~(i,j) = Delta({i} u I', {j} u J') for i in I, j in J.
Then Delta(I u I', J u J') * Delta(I', J')^(n'-1) = P_{I,J}(x~), the n' by n'
determinant of the matrix (x~(i,j)).
Reading choices: we order the rows as I first and then I', and the columns as J first
and then J' (the same reordering on both sides only multiplies both sides by the same
sign), so the matrix on rows I u I' and columns J u J' is the block matrix
fromBlocks A B C D with A on I x J, B on I x J', C on I' x J, D on I' x J'; x~(i,j)
is the determinant of the bordered matrix with corner A i j, row B i, column C j and
block D. n' = n + 1 >= 1 and |I'| = b. The paper's entries x_(i,j) are indeterminates;
an identity between integer polynomials holds iff it holds for all real values, so we
state it for real matrices.
How it is settled: proved; Schur complement when D is invertible, then a perturbation
D + t and continuity in t.
-/

namespace OMA.S_arxiv_2107_10826

open Matrix

theorem main : ∀ (n b : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (B : Matrix (Fin (n + 1)) (Fin b) ℝ) (C : Matrix (Fin b) (Fin (n + 1)) ℝ)
    (D : Matrix (Fin b) (Fin b) ℝ),
    (fromBlocks A B C D).det * D.det ^ n =
      (Matrix.of fun i j =>
        (fromBlocks (Matrix.of fun _ _ : Fin 1 => A i j) (Matrix.of fun _ l => B i l)
          (Matrix.of fun l _ => C l j) D).det).det := by
  sorry

end OMA.S_arxiv_2107_10826
