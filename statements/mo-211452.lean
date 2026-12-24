import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
Source: https://mathoverflow.net/questions/211452
Credit: @Kay0k1

Type C reduction for the Joseph quotient. Use the even Weyl algebra
presentation A inside W. The input e is even projection; for one Weyl
pair D,X with DX-XD=1 the three left coordinates of w are e(w),
a(w)=e(wD), b(w)=-e(wX). The reconstruction identity is exactly the
even/odd decomposition using that commutator on the odd part.

Given these presentation identities and a global dimension bound n for W,
we prove the same left global dimension bound for A, for all small modules.
In particular the reduction takes the Weyl bound two to two in rank two.
The theorem is stated for any rings with those identities. Identification
of the Joseph quotient with the even Weyl subalgebra and the Weyl dimension
theorem are external inputs, not proved here. No assertion for type D or
the exceptional types is made.
-/

namespace OMA.S_mo_211452

open CategoryTheory ModuleCat

noncomputable abbrev Res (A W : Type) [Ring A] [Ring W] (j : A →+* W) :=
  (restrictScalars.{0} j).obj (ModuleCat.of W W)

theorem main :
    ∀ (A W : Type) [Ring A] [Ring W] (j : A →+* W)
      (e a b : Res A W j →ₗ[A] A) (X D : W),
    e (1 : W) = 1 →
    (∀ (w : W) (r : A), e (w * j r) = e w * r) →
    (∀ w : Res A W j, e w • (show Res A W j from (1 : W)) +
      a w • (show Res A W j from X) + b w • (show Res A W j from D) = w) →
    ∀ n : ℕ, (∀ M : ModuleCat.{0} W, HasProjectiveDimensionLE M n) →
      ∀ N : ModuleCat.{0} A, HasProjectiveDimensionLE N n := by
  sorry

end OMA.S_mo_211452
