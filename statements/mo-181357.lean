import Mathlib
/-! # Tensor-word coefficient generation for Hopf comodules
https://mathoverflow.net/questions/181357

Matrices are written in bases for right comodules. Faithfulness means that
every element is a finite linear combination of coefficients of tensor words
in the given comodule and its dual. The word corepresentations are supplied
in bases with their standard ordered-product coefficients.
-/
namespace OMA.S_mo_181357
open scoped TensorProduct
variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
def Corep {I : Type} [Fintype I] [DecidableEq I] (a : I → I → H) : Prop :=
  (∀ i j, Coalgebra.counit (R := K) (a i j) = if i = j then 1 else 0) ∧
  ∀ i j, Coalgebra.comul (R := K) (a i j) = ∑ t, a i t ⊗ₜ[K] a t j

def WordIx (d : ℕ) : List Bool → Type
  | [] => Fin 1
  | _ :: l => Fin d × WordIx d l
instance wixFin (d : ℕ) (l : List Bool) : Fintype (WordIx d l) := by
  induction l with
  | nil => exact inferInstanceAs (Fintype (Fin 1))
  | cons b l ih => exact inferInstanceAs (Fintype (Fin d × WordIx d l))
noncomputable instance wixDec (d : ℕ) (l : List Bool) : DecidableEq (WordIx d l) := Classical.decEq _
def coeff {d : ℕ} (a : Fin d → Fin d → H) : (l : List Bool) → WordIx d l → WordIx d l → H
  | [], _, _ => 1
  | b :: l, i, j => (if b then HopfAlgebra.antipode K (a j.1 i.1) else a i.1 j.1) * coeff a l i.2 j.2

def act {I : Type} [Fintype I] (a : I → I → H) (f : H →ₗ[K] K) (x : I → K) (i : I) : K :=
  ∑ j, f (a i j) * x j

theorem main : ∀ (K H : Type) [Field K] [Ring H] [HopfAlgebra K H] (d : ℕ)
    (a : Fin d → Fin d → H), Corep (K := K) a →
    (∀ l, Corep (K := K) (coeff (K := K) a l)) →
    (∀ h : H, ∃ (m : ℕ) (l : Fin m → List Bool) (i j : (t : Fin m) → WordIx d (l t))
      (c : Fin m → K), h = ∑ t, c t • coeff (K := K) a (l t) (i t) (j t)) →
    ∀ (n : ℕ) (w : Fin n → Fin n → H), Corep (K := K) w →
    ∃ (T : Type) (_ : Fintype T) (l : T → List Bool)
      (S : Submodule K ((t : T) → WordIx d (l t) → K)) (q : S →ₗ[K] (Fin n → K)),
      Function.Surjective q ∧ ∀ (f : H →ₗ[K] K) (x : S),
        ∃ y : S, (y.val = fun t => act (coeff (K := K) a (l t)) f (x.val t)) ∧
          q y = act w f (q x) := by sorry
end OMA.S_mo_181357
