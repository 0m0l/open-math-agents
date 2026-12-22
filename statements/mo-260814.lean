import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic.FinCases

/-!
# MO 260814. Prime-to-p torsion on a free quintic quotient

Use any algebraically closed k of characteristic p ≠ 5. Take the
Fermat quintic threefold Y in P⁴, and let the generator of C₅ act
diagonally with weights 0,1,2,3,4. We check the Jacobian condition
and that every nonidentity power preserves Y and has no fixed point
on Y. Thus X=Y/C₅ is smooth projective and Y → X is finite étale.

Here are the geometric inputs to the calculation for this quotient.
* H¹_dR(Y)=0 by the Hodge-to-de Rham spectral sequence: both H¹(O)
  and H⁰(Ω¹) vanish by the hypersurface, Euler and conormal sequences
  and the projective-space line bundle formula. No degeneration needed.
* Pullback and trace on H¹_dR compose to degree five. Crystalline
  reduction gives the exact segment H¹_dR(X) → H²_crys(X/W) → H²_crys(X/W)
  with last map multiplication by p.
* Étale Lefschetz gives π₁(Y)=1, hence π₁(X)=C₅. Thus H¹_et(X,A)
  is Hom(C₅,A) for A=ℤ₅ or ℤ/5. Use exactness for the coefficient
  sequence ℤ₅ → ℤ₅ → ℤ/5, at H¹ mod 5 and at integral H².

We use actual Witt vectors and 5-adic integers. Neither a torsion
decomposition nor the nonvanishing of any Bockstein is an input.
-/

namespace OMA.S_mo_260814

def onY {k : Type} [Field k] (x : Fin 5 → k) : Prop :=
  x ≠ 0 ∧ ∑ i, x i ^ 5 = 0


theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] [IsAlgClosed k] [NeZero (5 : k)],
    (∃ ζ : k, IsPrimitiveRoot ζ 5 ∧ ∀ x : Fin 5 → k, onY x →
      (∃ i, (5:k) * x i ^ 4 ≠ 0) ∧
      ∀ a : ℕ, 0 < a → a < 5 →
        (∑ i : Fin 5, ((ζ^a)^i.val * x i)^5) = 0 ∧
        ¬ ∃ c : k, ∀ i : Fin 5, (ζ^a)^i.val * x i = c * x i) ∧
    (∀ (U V : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
      [Subsingleton V] (pull : U →ₗ[k] V) (tr : V →ₗ[k] U)
      (C : Type) [AddCommGroup C] [Module (WittVector p k) C] (δ : U →+ C)
      (E : Type) [AddCommGroup E]
      (red : (ZMod 5 →+ (@PadicInt 5 ⟨by decide⟩)) →+ (ZMod 5 →+ ZMod 5))
      (β : (ZMod 5 →+ ZMod 5) →+ E),
      (∀ u, tr (pull u) = (5:k) • u) →
      Function.Exact δ (fun x : C => (p : WittVector p k) • x) →
      Function.Exact red β → Function.Exact β (fun e : E => (5:ℕ) • e) →
      (∀ r : WittVector p k, r ≠ 0 → ∀ x : C, r • x = 0 → x = 0) ∧
      ∃ e : E, e ≠ 0 ∧ (5:ℕ) • e = 0) := by
  sorry

end OMA.S_mo_260814
