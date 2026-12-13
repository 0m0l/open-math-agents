import Mathlib

namespace OMA.S_mo_442679

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

/--
https://mathoverflow.net/questions/442679

Can any of the proposed automatic multiplicative boundedness results hold in any fixed
arity at least two? An operator space is encoded by its matrix norms with Ruan's
direct-sum and scalar multiplication rules. The diagonal bound and the scalar-tensor
normalization spell out their usual consequences. Minimal and maximal mean the least
and greatest operator space structures on the given Banach space.

The first and last arguments are displayed separately, with k further arguments between
them. Summation along the intermediate matrix indices is the multiplicative amplification.
We ask even for a finite bound, as failure of this implies failure of norm equality.
It suffices to ask about all-minimal and all-maximal structures: the proposed result
for maximal inputs and arbitrary output implies the all-maximal case. The question
already explains failure for arbitrary inputs with minimal output.
There was no posted MathOverflow answer.
Credit: @mjkang-estrella
-/
structure OperatorNorms (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  size : ∀ {I : Type} [Fintype I] [DecidableEq I], Matrix I I E → ℝ
  nonneg : ∀ {I : Type} [Fintype I] [DecidableEq I] (a : Matrix I I E), 0 ≤ size a
  definite : ∀ {I : Type} [Fintype I] [DecidableEq I] (a : Matrix I I E), size a = 0 ↔ a = 0
  triangle : ∀ {I : Type} [Fintype I] [DecidableEq I] (a b : Matrix I I E),
    size (a+b) ≤ size a + size b
  directSum : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : Matrix I I E) (b : Matrix J J E), size (fromBlocks a 0 0 b) = max (size a) (size b)
  sandwich : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (l : Matrix I J ℂ) (a : Matrix J J E) (r : Matrix J I ℂ),
    size (of fun i j => ∑ u, ∑ v, (l i u * r v j) • a u v) ≤ ‖l‖ * size a * ‖r‖
  diagonalBound : ∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → E) (b : ℝ),
    0 ≤ b → (∀ i, ‖x i‖ ≤ b) → size (diagonal x) ≤ b
  scalarTensor : ∀ {I : Type} [Fintype I] [DecidableEq I] (a : Matrix I I ℂ) (x : E),
    size (of fun i j => a i j • x) = ‖a‖ * ‖x‖

def Extremal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (greatest : Bool) (u : OperatorNorms E) : Prop :=
  ∀ (v : OperatorNorms E) (I : Type) [Fintype I] [DecidableEq I] (a : Matrix I I E),
    if greatest then v.size a ≤ u.size a else u.size a ≤ v.size a

def Automatic (k : ℕ) (greatest : Bool) : Prop :=
  ∀ (X Y W : Type) (Z : Fin k → Type)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℂ (Z j)] [∀ j, CompleteSpace (Z j)]
    (T : X →L[ℂ] Y →L[ℂ] ContinuousMultilinearMap ℂ Z W),
  ∃ (u : OperatorNorms X) (v : OperatorNorms Y) (w : OperatorNorms W)
    (q : ∀ j, OperatorNorms (Z j)), Extremal greatest u ∧ Extremal greatest v ∧
    Extremal greatest w ∧ (∀ j, Extremal greatest (q j)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I]
      (A : Matrix I I X) (B : Matrix I I Y) (D : ∀ j, Matrix I I (Z j)),
      w.size (of fun r c => ∑ h : Fin (k+1) → I,
        T (A r (h 0)) (B (h (Fin.last k)) c) (fun j => D j (h j.castSucc) (h j.succ)))
        ≤ C * u.size A * v.size B * ∏ j, (q j).size (D j)

theorem main : ∃ k, Automatic k false ∨ Automatic k true := by
  sorry

end OMA.S_mo_442679
