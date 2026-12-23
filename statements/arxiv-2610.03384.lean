import Mathlib

/-!
# Nahm-Kirchhoff moduli spaces: quaternion relations and isometry of I_1, I_2, I_3

Source: https://arxiv.org/abs/2610.03384
Credit: @pankajarm

Mohamed Moussadek Maiza, Nahm-Kirchhoff Moduli Spaces, Hyperkahler Quotient and 2D Field
theories, Section 4.1, Definition de 4.1 and Lemma tri hlm (algebraic part).

What is stated: on B = V^4, where V is a real vector space (in the paper V = C^1(I, g)^E and
a quadruple is X_0 + X_1 i + X_2 j + X_3 k), the operators of Definition de 4.1
  I_1(X_0,X_1,X_2,X_3) = (-X_1,X_0,-X_3,X_2),
  I_2(X_0,X_1,X_2,X_3) = (-X_2,X_3,X_0,-X_1),
  I_3(X_0,X_1,X_2,X_3) = (-X_3,-X_2,X_1,X_0)
satisfy the quaternion relations I_1^2 = I_2^2 = I_3^2 = -id, I_1 I_2 = I_3, I_2 I_3 = I_1,
I_3 I_1 = I_2, and each I_a is an isometry of the metric
<X,Y> = sum over i of beta(X_i, Y_i), for any real bilinear form beta on V (in the paper beta
is the L^2 pairing of g-valued functions, giving the paper's constant L^2 metric).
Reading choices: composition I_a I_b means apply I_b first; operators are written as maps on
Fin 4 to V; the isometry claim is stated for every bilinear form beta, which covers the
paper's metric.
Asks left out: the non-degeneracy of the 2-forms omega_i and the hyperkahler Banach
manifold conclusion of the lemma.
How it is settled: proved in the proof file by componentwise computation.
-/

namespace OMA.S_arxiv_2610_03384

/-- Left multiplication by i. -/
def I₁ {V : Type*} [AddCommGroup V] (X : Fin 4 → V) : Fin 4 → V := ![-X 1, X 0, -X 3, X 2]

/-- Left multiplication by j. -/
def I₂ {V : Type*} [AddCommGroup V] (X : Fin 4 → V) : Fin 4 → V := ![-X 2, X 3, X 0, -X 1]

/-- Left multiplication by k. -/
def I₃ {V : Type*} [AddCommGroup V] (X : Fin 4 → V) : Fin 4 → V := ![-X 3, -X 2, X 1, X 0]

/-- The metric induced by a bilinear form on V. -/
def metric {V : Type*} [AddCommGroup V] [Module ℝ V] (β : LinearMap.BilinForm ℝ V)
    (X Y : Fin 4 → V) : ℝ := ∑ i, β (X i) (Y i)

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V],
    (∀ X : Fin 4 → V, I₁ (I₁ X) = -X ∧ I₂ (I₂ X) = -X ∧ I₃ (I₃ X) = -X ∧
      I₁ (I₂ X) = I₃ X ∧ I₂ (I₃ X) = I₁ X ∧ I₃ (I₁ X) = I₂ X) ∧
    (∀ (β : LinearMap.BilinForm ℝ V) (X Y : Fin 4 → V),
      metric β (I₁ X) (I₁ Y) = metric β X Y ∧ metric β (I₂ X) (I₂ Y) = metric β X Y ∧
      metric β (I₃ X) (I₃ Y) = metric β X Y) := by
  sorry

end OMA.S_arxiv_2610_03384
