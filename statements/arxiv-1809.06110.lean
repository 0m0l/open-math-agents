import Mathlib

/-!
# A traceless quadrupole with scalar image must vanish

Ioannis Anapolitanos and Mathieu Lewin, *Compactness of molecular reaction
paths in quantum mechanics*, Lemma 4.6.
https://arxiv.org/abs/1809.06110

Let p project onto the first coordinate in three dimensions. A real symmetric
traceless matrix Q vanishes if 35pQp - 10pQ - 10Qp + 2Q is a scalar matrix.
-/

namespace OMA.S_arxiv_1809_06110

def firstProjection : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 0, 0]

theorem main : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : Q.IsSymm) (hTrace : Q.trace = 0)
    (hScalar : ∃ c : ℝ,
      (35 : ℝ) • (firstProjection * Q * firstProjection) -
        (10 : ℝ) • (firstProjection * Q) - (10 : ℝ) • (Q * firstProjection) +
        (2 : ℝ) • Q = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)),
    Q = 0 := by
  sorry

end OMA.S_arxiv_1809_06110
