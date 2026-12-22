import Mathlib

/-!
# Can There be Rudin-Keisler Immediate Sucessors?

Source: https://mathoverflow.net/questions/236098
Credit: @bufoproover

Let ω be the natural numbers starting at zero, and let ω* be the set of
nonprincipal ultrafilters on ω, equivalently those containing every cofinite set.
For i = 1, 2, or 3, write U ≤ᵢ V if some function f : ω → ω of type (i)
pushes V forward to U. The three types are:

1. Arbitrary functions.
2. Finite-to-one functions, meaning every fiber is finite.
3. Finite-to-one functions that are weakly increasing.

Write U <ᵢ V if U ≤ᵢ V but not V ≤ᵢ U. An (i)-immediate successor of U is
a V in ω* with U <ᵢ V for which no W in ω* satisfies U <ᵢ W and W <ᵢ V.

Can an immediate successor occur in any of these three preorders? The affirmative
answer in the consistency sense is stated here with the continuum hypothesis
as a sufficient assumption: under CH, there is such a pair for at least one i.
-/

namespace OMA.S_mo_236098

abbrev OmegaStar := {U : Ultrafilter ℕ // (U : Filter ℕ) ≤ Filter.cofinite}

def WitnessType (i : ℕ) (f : ℕ → ℕ) : Prop :=
  match i with
  | 1 => True
  | 2 => Filter.TendstoCofinite f
  | 3 => Filter.TendstoCofinite f ∧ Monotone f
  | _ => False

def Reduces (i : ℕ) (U V : OmegaStar) : Prop :=
  ∃ f : ℕ → ℕ, WitnessType i f ∧ V.val.map f = U.val

def StrictlyReduces (i : ℕ) (U V : OmegaStar) : Prop :=
  Reduces i U V ∧ ¬ Reduces i V U

theorem main :
    Cardinal.continuum.{0} = Cardinal.aleph 1 →
      ∃ i : ℕ, (i = 1 ∨ i = 2 ∨ i = 3) ∧
        ∃ U V : OmegaStar, StrictlyReduces i U V ∧
          ¬ (∃ W : OmegaStar, StrictlyReduces i U W ∧ StrictlyReduces i W V) := by
  sorry

end OMA.S_mo_236098
