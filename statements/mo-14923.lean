import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
Source: https://mathoverflow.net/questions/14923
Credit: @Kay0k1

Local obstruction to replacing ordinary differential operators by
crystalline ones on the rank-one flag variety. On the affine line
chart of SL2/B, submodules of the structure sheaf under multiplication
are ideals of k[X]. For the crystalline action one adds the ordinary
derivative; for the full differential action one adds every Hasse
derivative. We classify derivative-stable principal ideals (all ideals
on this chart are principal), prove simplicity for the full action,
and exhibit the Frobenius ideal distinguishing the two.

This is a local distinction on the very same module, not a claim
that a global derived localization equivalence is impossible.
-/

namespace OMA.S_mo_14923

open Polynomial

def Stable {k : Type} [Field k] (I : Ideal k[X]) : Prop :=
  ∀ f ∈ I, derivative f ∈ I

def FullStable {k : Type} [Field k] (I : Ideal k[X]) : Prop :=
  ∀ f ∈ I, ∀ n, hasseDeriv n f ∈ I

theorem main :
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      (∀ g : k[X], Stable (Ideal.span {g}) ↔ ∀ n, g.coeff n ≠ 0 → p ∣ n) ∧
      (∀ I : Ideal k[X], FullStable I → I = ⊥ ∨ I = ⊤) ∧
      (let J := Ideal.span {(X : k[X])^p}
       Stable J ∧ ¬ FullStable J) := by
  sorry

end OMA.S_mo_14923
