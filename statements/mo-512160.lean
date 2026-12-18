import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# MathOverflow 512160 — Derived quotients and the Koszul complex

For any commutative ring `A`, natural number `n`, and elements `f : Fin n → A`, the Koszul
complex `K_•(A; f)` has degree-`p` term `KoszulMod A n p := { I : Finset (Fin n) // I.card = p } → A`
with differential `koszulDiff A n f p : KoszulMod A n (p + 1) →ₗ[A] KoszulMod A n p`.

Following the conceptual explanation in the MathOverflow discussion:
1. For every `A`, `n`, `f`, `koszulDiff A n f` is a chain complex (`d_p ∘ d_{p+1} = 0`).
2. For the universal ring `R = ℤ[X_1, ..., X_n]` and `f = (X_1, ..., X_n)`, the Koszul complex
   `K_•(R; X)` is a free resolution of `ℤ` over `R`: each `KoszulMod R n p` is a free `R`-module,
   the complex is exact in every positive degree `p ≥ 1`, and the kernel of the augmentation
   `eval 0 : R → ℤ` equals the image of `koszulDiff R n X 0`.
3. For any commutative ring `A`, `n : ℕ`, `f : Fin n → A`, and `R`-algebra structure on `A`
   sending `X_i ↦ f_i`, the base-changed complex `A ⊗_R K_•(R; X)` is canonically `A`-linearly
   isomorphic to the Koszul complex `K_•(A; f)` commuting with the differentials.
-/

namespace OMA.S_mo_512160

open TensorProduct

/-- The degree-`p` term of the Koszul complex `K_•(A; f)` on `n` elements:
a free `A`-module of rank `n.choose p` indexed by `p`-element subsets of `Fin n`. -/
abbrev KoszulMod (A : Type) (n p : ℕ) : Type :=
  { I : Finset (Fin n) // I.card = p } → A

/-- The Koszul differential `d_p : K_{p+1}(A; f) →ₗ[A] K_p(A; f)`. -/
def koszulDiff (A : Type) [CommRing A] (n : ℕ) (f : Fin n → A) (p : ℕ) :
    KoszulMod A n (p + 1) →ₗ[A] KoszulMod A n p where
  toFun x J :=
    ∑ i : Fin n,
      if h : i ∉ J.1 then
        (-1 : A) ^ ((J.1.filter (· < i)).card) * f i *
          x ⟨insert i J.1, by rw [Finset.card_insert_of_notMem h, J.2]⟩
      else 0
  map_add' x y := by
    ext J
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' a x := by
    ext J
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

/-- The Koszul complex `K_•(ℤ[X_1, ..., X_n]; X)` is a free resolution of `ℤ` over
`ℤ[X_1, ..., X_n]`, and for every commutative ring `A` and `f : Fin n → A` with `ℤ[X_1, ..., X_n]`
acting via `X_i ↦ f_i`, tensoring this resolution with `A` over `ℤ[X_1, ..., X_n]` yields a complex
canonically isomorphic to `K_•(A; f)`. -/
theorem main :
    (∀ (A : Type) [CommRing A] (n : ℕ) (f : Fin n → A) (p : ℕ) (x : KoszulMod A n (p + 2)),
      koszulDiff A n f p (koszulDiff A n f (p + 1) x) = 0) ∧
    (∀ (n : ℕ),
      (∀ (p : ℕ) (x : KoszulMod (MvPolynomial (Fin n) ℤ) n (p + 1)),
        koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X p x = 0 →
        ∃ y : KoszulMod (MvPolynomial (Fin n) ℤ) n (p + 2),
          koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X (p + 1) y = x) ∧
      (∀ (x : KoszulMod (MvPolynomial (Fin n) ℤ) n 0),
        MvPolynomial.eval (0 : Fin n → ℤ) (x ⟨∅, Finset.card_empty⟩) = 0 ↔
        ∃ y : KoszulMod (MvPolynomial (Fin n) ℤ) n 1,
          koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X 0 y = x)) ∧
    (∀ (n : ℕ) (A : Type) [CommRing A] [Algebra (MvPolynomial (Fin n) ℤ) A] (f : Fin n → A),
      (∀ i, algebraMap (MvPolynomial (Fin n) ℤ) A (MvPolynomial.X i) = f i) →
      ∃ e : ∀ p : ℕ,
          (A ⊗[MvPolynomial (Fin n) ℤ] KoszulMod (MvPolynomial (Fin n) ℤ) n p) ≃ₗ[A]
            KoszulMod A n p,
        ∀ (p : ℕ) (z : A ⊗[MvPolynomial (Fin n) ℤ] KoszulMod (MvPolynomial (Fin n) ℤ) n (p + 1)),
          e p (LinearMap.lTensor A (koszulDiff (MvPolynomial (Fin n) ℤ) n MvPolynomial.X p) z) =
            koszulDiff A n f p (e (p + 1) z)) := by
  sorry

end OMA.S_mo_512160
