import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# When exactly is the principal AGM equal to the optimal AGM?

Source: https://mathoverflow.net/questions/386363
Author: Wane

For nondegenerate complex pairs `(a, b) ∈ ℂ²` (`a ≠ 0`, `b ≠ 0`, `a ≠ b`, `a ≠ -b`), the principal
arithmetic-geometric mean `AGP(a, b)` iterates `(a, b) ↦ ((a + b) / 2, (a * b) ^ (1 / 2))` using
the principal square root in `H_+ = {z ∈ ℂ : 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)}`, while the optimal
arithmetic-geometric mean `AGO(a, b)` of Gauss and Cox selects the square root `b_{n+1}` with
`‖a_{n+1} - b_{n+1}‖ < ‖a_{n+1} + b_{n+1}‖`, or equality together with `0 < (b_{n+1} / a_{n+1}).im`.
Characterize the exact subset of nondegenerate pairs `(a, b)` on which `AGP(a, b) = AGO(a, b)`, and
show that no fixed finite prefix of iterates (even together with `AGO(a, b) ∈ H_+`) suffices.
-/

namespace OMA.S_mo_386363

/-- Strict principal square-root half-plane `{z ∈ ℂ : 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)}`. -/
def inPrincipalHalfPlane (z : ℂ) : Prop :=
  0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

/-- Principal complex square root `z ^ (1 / 2)`. -/
noncomputable def principalSqrt (z : ℂ) : ℂ :=
  z ^ ((1 : ℂ) / 2)

/-- Cox's right-choice predicate `‖a - b‖ < ‖a + b‖`, with tie-breaking `0 < (b / a).im` when
`‖a - b‖ = ‖a + b‖`. -/
def IsRightChoice (a b : ℂ) : Prop :=
  ‖a - b‖ < ‖a + b‖ ∨ (‖a - b‖ = ‖a + b‖ ∧ 0 < (b / a).im)

/-- Optimal square root of `prod` relative to arithmetic mean `a`. -/
noncomputable def optimalSqrt (a prod : ℂ) : ℂ :=
  open scoped Classical in
  let w := principalSqrt prod
  if IsRightChoice a w then w else -w

/-- One step of the principal complex arithmetic-geometric mean iteration. -/
noncomputable def agpStep (p : ℂ × ℂ) : ℂ × ℂ :=
  ((p.1 + p.2) / 2, principalSqrt (p.1 * p.2))

/-- The `n`-th iterate of the principal complex AGM starting from `(a, b)`. -/
noncomputable def agpSeq (a b : ℂ) (n : ℕ) : ℂ × ℂ :=
  agpStep^[n] (a, b)

/-- One step of the optimal complex arithmetic-geometric mean iteration. -/
noncomputable def agoStep (p : ℂ × ℂ) : ℂ × ℂ :=
  let a' := (p.1 + p.2) / 2
  (a', optimalSqrt a' (p.1 * p.2))

/-- The `n`-th iterate of the optimal complex AGM starting from `(a, b)`. -/
noncomputable def agoSeq (a b : ℂ) (n : ℕ) : ℂ × ℂ :=
  agoStep^[n] (a, b)

/-- Common limit `L ∈ ℂ` of the arithmetic and geometric components of an AGM sequence. -/
def HasAGM (seq : ℕ → ℂ × ℂ) (L : ℂ) : Prop :=
  Filter.Tendsto (fun n => (seq n).1) Filter.atTop (nhds L) ∧
    Filter.Tendsto (fun n => (seq n).2) Filter.atTop (nhds L)

/-- The first-crossing index `sInf {k ≥ 1 : ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}`, equal to
`0` (so `firstCrossing a b + 1 = 1`) via `Nat.sInf ∅ = 0` when `(agoSeq a b 1).2 / (agoSeq a b 1).1`
lies in the real interval `(0, 1)`. -/
noncomputable def firstCrossing (a b : ℂ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}

theorem main :
    (∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
      ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
        HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
        (Lp = Lo ↔
          inPrincipalHalfPlane (agoSeq a b 1).2 ∧
            inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
        (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2)) ∧
    (∀ K : ℕ, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ K → inPrincipalHalfPlane (agoSeq a b n).2) ∧
      (∃ Lo : ℂ, HasAGM (agoSeq a b) Lo ∧ inPrincipalHalfPlane Lo) ∧
      ¬ inPrincipalHalfPlane (agoSeq a b (K + 1)).2) := by
  sorry

end OMA.S_mo_386363
