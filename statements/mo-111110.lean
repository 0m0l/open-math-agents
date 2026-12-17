import Mathlib

/-!
# Embedding of F(4) in OSp(8|4)

Source: https://mathoverflow.net/questions/111110

Is the five-dimensional superconformal Lie superalgebra F(4) a subalgebra of the
maximal six-dimensional superconformal Lie superalgebra OSp(8|4)?

We use the spin realization of complex F(4). Its even part is so(7) plus sl(2),
and its odd part is the tensor product of the eight-dimensional spin module with
the natural two-dimensional module. The odd bracket uses the spin moment map
and the symplectic moment map with their F(4) relative normalization.
The real form uses so(2,5) and the compact su(2) R-symmetry. For the target we
use the defining orthosymplectic module of dimension 8|4, with the quaternionic
real structure giving osp(8*|4). The even orthogonal factor so*(8) is isomorphic
to so(2,6) by triality.

The question is expressed in complexified coordinates. An embedding of the
real forms is equivalent to a complex-linear parity-preserving embedding
which intertwines the real involutions. This uses extension of scalars in
one direction and restriction to the fixed points in the other direction.
See https://arxiv.org/abs/0810.1484 for the target and the nonembedding question,
and https://epub.ub.uni-muenchen.de/37418/ for the five-dimensional real form.
-/

namespace OMA.S_mo_111110

open Matrix
noncomputable section

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev So (n : ℕ) := LieAlgebra.Orthogonal.so (Fin n) ℂ
abbrev Sl₂ := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
abbrev FEven := So 7 × Sl₂
abbrev FOdd := Vec 8 × Vec 8
abbrev OEven := Mat 8 8 × Mat 4 4
abbrev OOdd := Mat 8 4

def plane (i j : Fin 7) : So 7 :=
  ⟨Matrix.single i j 1 - Matrix.single j i 1, by
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_sub]
    simp [Matrix.transpose_single, neg_sub]⟩

/-- The matrices I, X, Z and J for the real tensor realization of the spin module. -/
def pauli (a : Fin 4) (i j : Fin 2) : ℤ :=
  if a = 0 then if i = j then 1 else 0
  else if a = 1 then if i = j then 0 else 1
  else if a = 2 then if i ≠ j then 0 else if i = 0 then 1 else -1
  else if i = j then 0 else if i = 0 then 1 else -1

def tensorPauli (a b c : Fin 4) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j =>
    pauli a (Fin.ofNat 2 (i.val / 4)) (Fin.ofNat 2 (j.val / 4)) *
    pauli b (Fin.ofNat 2 (i.val / 2)) (Fin.ofNat 2 (j.val / 2)) *
    pauli c (Fin.ofNat 2 i.val) (Fin.ofNat 2 j.val)

def gamma : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![tensorPauli 0 0 3, tensorPauli 0 3 1, tensorPauli 1 3 2, tensorPauli 2 3 2,
    tensorPauli 3 0 2, tensorPauli 3 1 1, tensorPauli 3 2 1]

def castMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Mat m n :=
  M.map (Int.castRingHom ℂ)

def spinPlane (i j : Fin 7) : Mat 8 8 :=
  (- (1 / 2 : ℂ)) • castMat (gamma i * gamma j)

def spin (A : So 7) : Mat 8 8 :=
  ∑ i : Fin 7, ∑ j : Fin 7, if i < j then (A.val i j) • spinPlane i j else 0

def orthMoment (s t : Vec 8) : So 7 :=
  ∑ i : Fin 7, ∑ j : Fin 7, if i < j then
    (s ⬝ᵥ ((spinPlane i j) *ᵥ t)) • plane i j else 0

def fMixed (A : FEven) (x : FOdd) : FOdd :=
  (spin A.1 *ᵥ x.1 + A.2.val 0 0 • x.1 + A.2.val 0 1 • x.2,
   spin A.1 *ᵥ x.2 + A.2.val 1 0 • x.1 + A.2.val 1 1 • x.2)

def slMoment (x y : FOdd) : Sl₂ :=
  ⟨(3 / 4 : ℂ) •
    !![-(x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1), 2 * (x.1 ⬝ᵥ y.1);
       -(2 * (x.2 ⬝ᵥ y.2)), x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1], by
    change Matrix.trace ((3 / 4 : ℂ) • (!![-(x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1), 2 * (x.1 ⬝ᵥ y.1); -(2 * (x.2 ⬝ᵥ y.2)), x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1] : Mat 2 2)) = 0
    rw [Matrix.trace_smul, Matrix.trace_fin_two]
    simp⟩

def fOdd (x y : FOdd) : FEven :=
  (orthMoment x.1 y.2 - orthMoment x.2 y.1, slMoment x y)

def blockJ (n : ℕ) : Mat (2 * n) (2 * n) :=
  fun i j => if i.val + n = j.val then 1 else if j.val + n = i.val then -1 else 0

def lower (B : OOdd) : Mat 4 8 := blockJ 2 * Bᵀ

def oEven (A : OEven) : Prop :=
  A.1ᵀ = -A.1 ∧ A.2ᵀ * blockJ 2 + blockJ 2 * A.2 = 0

def oMixed (A : OEven) (B : OOdd) : OOdd := A.1 * B - B * A.2

def oOdd (B C : OOdd) : OEven :=
  (B * lower C + C * lower B, lower B * C + lower C * B)

def cMat {m n : ℕ} (A : Mat m n) : Mat m n := A.map star

def sig : Mat 7 7 :=
  Matrix.diagonal fun i => if i.val < 2 then -1 else 1

def spinReal : Mat 8 8 := castMat (gamma 0 * gamma 1)

def fRealEven (A : FEven) : Mat 7 7 × Mat 2 2 :=
  (sig * cMat A.1.val * sig, -(blockJ 1 * cMat A.2.val * blockJ 1))

def fRealOdd (x : FOdd) : FOdd :=
  (spinReal *ᵥ (fun i => star (x.2 i)), -(spinReal *ᵥ (fun i => star (x.1 i))))

def oRealEven (A : OEven) : OEven :=
  (-(blockJ 4 * cMat A.1 * blockJ 4), -(blockJ 2 * cMat A.2 * blockJ 2))

def oRealOdd (B : OOdd) : OOdd := -(blockJ 4 * cMat B * blockJ 2)

theorem main :
    ∃ (even : FEven →ₗ[ℂ] OEven) (odd : FOdd →ₗ[ℂ] OOdd),
      Function.Injective even ∧ Function.Injective odd ∧
      (∀ A, oEven (even A)) ∧
      (∀ A B, even ⁅A, B⁆ =
        ((even A).1 * (even B).1 - (even B).1 * (even A).1,
         (even A).2 * (even B).2 - (even B).2 * (even A).2)) ∧
      (∀ A x, odd (fMixed A x) = oMixed (even A) (odd x)) ∧
      (∀ x y, even (fOdd x y) = oOdd (odd x) (odd y)) ∧
      (∀ A B : FEven, (B.1.val, B.2.val) = fRealEven A →
        even B = oRealEven (even A)) ∧
      (∀ x, odd (fRealOdd x) = oRealOdd (odd x)) := by
  sorry

end

end OMA.S_mo_111110
