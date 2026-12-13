import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators

/-!
# A positive-distortion counterexample to zero-delay source-channel separation

Source: https://mathoverflow.net/questions/288863

Use a discrete-time i.i.d. Bernoulli source and one binary erasure channel
use per source sample, with immediate reconstruction. The source has
entropy less than the channel capacity and permits zero-distortion coding
over a noiseless channel. On the erasure channel, every zero-delay code
has squared-error distortion strictly above the chosen positive target.
The history variable accounts for feedback available before the input,
independent of the current i.i.d. source sample. The lower bound is sharp.
-/

open scoped BigOperators

namespace OMA.S_mo_288863

abbrev Bit := Fin 2

def IsLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def source (x : Bit) : ℝ := if x = 0 then 15 / 16 else 1 / 16
noncomputable def uniform (_ : Bit) : ℝ := 1 / 2
noncomputable def noiseless (x y : Bit) : ℝ := if x = y then 1 else 0

noncomputable def halfErasure (x : Bit) (y : Option Bit) : ℝ :=
  if y = none ∨ y = some x then 1 / 2 else 0

noncomputable def entropy {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

noncomputable def output {Y : Type*} (W : Bit → Y → ℝ) (p : Bit → ℝ) (y : Y) : ℝ :=
  ∑ x, p x * W x y

noncomputable def information {Y : Type*} [Fintype Y] (W : Bit → Y → ℝ) (p : Bit → ℝ) : ℝ :=
  entropy (output W p) - ∑ x, p x * entropy (W x)

noncomputable def squaredError (x : Bit) (estimate : ℝ) : ℝ := ((x.val : ℝ) - estimate) ^ 2

noncomputable def risk {H : Type*} [Fintype H] (history : H → ℝ)
    (encoder : H → Bit → Bit) (decoder : H → Option Bit → ℝ) : ℝ :=
  ∑ h, history h * ∑ x, source x *
    ∑ y, halfErasure (encoder h x) y * squaredError x (decoder h y)

theorem main :
    IsLaw source ∧ IsLaw uniform ∧
    (∀ x : Bit, IsLaw (noiseless x) ∧ IsLaw (halfErasure x)) ∧
    information noiseless source = entropy source ∧
    (∀ x : Bit, squaredError x x.val = 0) ∧
    entropy source < Real.log 2 / 2 ∧
    information halfErasure uniform = Real.log 2 / 2 ∧
    (∀ p : Bit → ℝ, IsLaw p → information halfErasure p ≤ Real.log 2 / 2) ∧
    ∀ (H : Type) [Fintype H] (history : H → ℝ), IsLaw history →
      (∀ encoder decoder, 15 / 512 ≤ risk history encoder decoder) ∧
      (∃ encoder decoder, risk history encoder decoder = 15 / 512) ∧ (1 / 64 : ℝ) < 15 / 512 := by
  sorry

end OMA.S_mo_288863
