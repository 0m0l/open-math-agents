import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic

/-!
Source: https://mathoverflow.net/questions/392505
Credit: @Kay0k1

First coherence obstruction for the p-torsion Dieudonne relations over
the prime field, where the scalar Frobenius is trivial. X and Y stand
for two weights related by a factor p. F and V are chain maps between
two-term complexes (degrees 1 and 0); h and k are chosen nullhomotopies
of VF and FV. The calculation works over any field.

The two reductions of FVF and VFV must agree up to a degree-two homotopy.
There are no degree-two maps here. We show that both differences descend
from degree-zero homology to degree-one homology (expressed by killing
boundaries and landing in cycles). We classify the full set of changes
to the specified homotopies solving the overlap equations by two linear
equations on homology maps. Finally even zero differential allows a
nonzero obstruction for chosen witnesses. This concerns the first
overlaps, not an equivalence with derived Hopf algebras.
-/

namespace OMA.S_mo_392505

variable {K A B C D : Type} [Field K] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]

def Descends (d : A →ₗ[K] B) (e : C →ₗ[K] D) (u : B →ₗ[K] C) : Prop :=
  (∀ a, u (d a) = 0) ∧ ∀ b, e (u b) = 0

def Witness (d : A →ₗ[K] B) (f : A →ₗ[K] C) (g : B →ₗ[K] D)
    (v : C →ₗ[K] A) (w : D →ₗ[K] B) (h : B →ₗ[K] A) : Prop :=
  (∀ a, h (d a) = v (f a)) ∧ ∀ b, d (h b) = w (g b)

def Coherent (f : A →ₗ[K] C) (g : B →ₗ[K] D)
    (v : C →ₗ[K] A) (w : D →ₗ[K] B) (h : B →ₗ[K] A) (k : D →ₗ[K] C) : Prop :=
  (∀ b, f (h b) = k (g b)) ∧ ∀ z, v (k z) = h (w z)

theorem main :
    ∀ (K : Type) [Field K],
    (∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
      (d : A →ₗ[K] B) (e : C →ₗ[K] D) (f : A →ₗ[K] C) (g : B →ₗ[K] D)
      (v : C →ₗ[K] A) (w : D →ₗ[K] B) (h : B →ₗ[K] A) (k : D →ₗ[K] C),
      (∀ a, e (f a) = g (d a)) → (∀ c, d (v c) = w (e c)) →
      Witness d f g v w h → Witness e v w f g k →
      Descends d e (f.comp h - k.comp g) ∧ Descends e d (v.comp k - h.comp w) ∧
      ∀ (u : B →ₗ[K] A) (t : D →ₗ[K] C),
      (Witness d f g v w (h+u) ∧ Witness e v w f g (k+t) ∧
        Coherent f g v w (h+u) (k+t) ↔
       Descends d d u ∧ Descends e e t ∧
       (∀ b, f (h b) - k (g b) = t (g b) - f (u b)) ∧
       ∀ z, v (k z) - h (w z) = u (w z) - v (t z))) ∧
    (∃ f g v w h k : K →ₗ[K] K, Witness 0 f g v w h ∧ Witness 0 v w f g k ∧
      ¬ Coherent f g v w h k) := by
  sorry

end OMA.S_mo_392505
