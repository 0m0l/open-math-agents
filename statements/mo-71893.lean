import Mathlib

/-!
# Cohomological dimension for coarser vs. finer Grothendieck topologies

Source: https://mathoverflow.net/questions/71893

The question asks whether, given a sheaf $\mathcal{F}$ with respect to some Grothendieck
topology, the cohomological dimension for this sheaf is less than or equal to the
cohomological dimension of a finer topology (citing $\mathrm{cd}_{\mathrm{Zar}} \le
\mathrm{cd}_{\mathrm{Nis}} \le \mathrm{cd}_{\text{ét}}$ as a motivating example).

Conventions: We work over a small category `C : Type` with finite limits and two
subcanonical Grothendieck topologies `J₁ ≤ J₂` (`J₂` finer than `J₁`). Any `J₂`-sheaf
`F : Sheaf J₂ AddCommGrpCat.{0}` restricts to a `J₁`-sheaf `toCoarserSheaf hle F`.
For a site `(C, J)` and an abelian sheaf `F`, `VanishesAbove J F n` asserts that the
sheaf cohomology groups `F.H' k U` vanish (are subsingletons) for every object `U : C`
and every degree `k > n`. The cohomological dimension inequality `cd_{J₁}(F) ≤ cd_{J₂}(F)`
is expressed as `∀ n : ℕ, VanishesAbove J₂ F n → VanishesAbove J₁ (toCoarserSheaf hle F) n`.

`main` states this affirmative inequality; the accompanying proof file disproves `main` by
constructing a finite subcanonical counterexample `(C, J₁ ≤ J₂)` with an abelian sheaf
`F` satisfying `cd_{J₂}(F) ≤ 1` while `H²_{J₁}(Top, F)` is nontrivial.
-/

namespace OMA.S_mo_71893

open CategoryTheory CategoryTheory.Limits

/-- Restrict a `J₂`-sheaf to a `J₁`-sheaf along `J₁ ≤ J₂`. -/
def toCoarserSheaf {C : Type} [Category.{0} C] {J₁ J₂ : GrothendieckTopology C}
    (hle : J₁ ≤ J₂) (F : Sheaf J₂ AddCommGrpCat.{0}) :
    Sheaf J₁ AddCommGrpCat.{0} where
  obj := F.obj
  property := fun E _ S hS => F.property E S (hle _ hS)

/-- Sheaf cohomology of `F` vanishes strictly above degree `n` on all objects of `(C, J)`. -/
def VanishesAbove {C : Type} [Category.{0} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{0}] (F : Sheaf J AddCommGrpCat.{0}) (n : ℕ) : Prop :=
  letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  ∀ (U : C) (k : ℕ), n < k → Subsingleton (F.H' k U)

/-- Affirmative statement of MO 71893: for any small site `C` with finite limits,
subcanonical Grothendieck topologies `J₁ ≤ J₂`, and `J₂`-sheaf `F` of abelian groups,
the cohomological dimension of `F` in `J₁` is at most its cohomological dimension in `J₂`. -/
theorem main :
    ∀ (C : Type) [Category.{0} C] [HasFiniteLimits C]
      (J₁ J₂ : GrothendieckTopology C) (hle : J₁ ≤ J₂)
      [J₁.Subcanonical] [J₂.Subcanonical]
      [HasSheafify J₁ AddCommGrpCat.{0}] [HasSheafify J₂ AddCommGrpCat.{0}]
      (F : Sheaf J₂ AddCommGrpCat.{0}) (n : ℕ),
      VanishesAbove J₂ F n → VanishesAbove J₁ (toCoarserSheaf hle F) n := by
  sorry

end OMA.S_mo_71893
