import Mathlib

/-!
Source: https://mathoverflow.net/questions/222319

The Wigner symbol with magnetic row (0, m, -m) is specified by the
specialization of DLMF 34.3.5, 34.3.10, 34.3.14 and 34.3.15.
The even zero-magnetic seed is the standard factorial formula, written
using Gamma. Reflection makes the odd zero-magnetic seed zero and gives
the even seed at m = 1 from the magnetic recurrence. The odd seed at
m = 1 comes from the angular-momentum recurrence in the first column.
These seeds and the magnetic recurrence determine every admissible value
in the Condon–Shortley convention.

The two adjacent even seeds in the odd case lie on opposite sides of the
target and have opposite phases. Removing the appropriate phase leaves
two explicit continuous profiles. In particular the four branches can
be indexed by the total angular momentum modulo four, including at
zeros of a profile.
-/

namespace OMA.S_mo_222319

/-- The real triangle domain for the angular momenta. -/
def triangle (a b c : ℝ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

/-- The positive part of the zero-magnetic formula at even total momentum. -/
noncomputable def amplitude (a b c : ℝ) : ℝ :=
  let j := a + b + c
  let g := j / 2
  Real.sqrt ((Real.Gamma (j - 2 * a + 1) * Real.Gamma (j - 2 * b + 1) *
    Real.Gamma (j - 2 * c + 1)) / Real.Gamma (j + 2)) *
    (Real.Gamma (g + 1) / (Real.Gamma (g - a + 1) *
      Real.Gamma (g - b + 1) * Real.Gamma (g - c + 1)))

/-- The upper coefficient of the magnetic recurrence. -/
noncomputable def magneticWeight (b c m : ℝ) : ℝ :=
  Real.sqrt ((b - m) * (b + m + 1) * (c - m) * (c + m + 1))

/-- The diagonal coefficient of the magnetic recurrence. -/
def diagonal (a b c m : ℝ) : ℝ :=
  a * (a + 1) - b * (b + 1) - c * (c + 1) + 2 * m ^ 2

/-- The angular recurrence weight between first angular momenta x - 1 and x. -/
noncomputable def angularWeight (b c x : ℝ) : ℝ :=
  Real.sqrt ((x ^ 2 - (b - c) ^ 2) * ((b + c + 1) ^ 2 - x ^ 2))

/-- The even-total magnetic recurrence at zero. -/
noncomputable def firstMagnetic (a b c z : ℝ) : ℝ :=
  diagonal a b c 0 * z / (2 * magneticWeight b c 0)

/-- The odd-total angular recurrence at magnetic index one. -/
noncomputable def firstAngular (a b c left right : ℝ) : ℝ :=
  (angularWeight b c a * left + angularWeight b c (a + 1) * right) /
    (2 * (2 * a + 1))

/-- Extend the two seeds by the three-term magnetic recurrence. -/
noncomputable def extend (a b c z o : ℝ) : ℕ → ℝ
  | 0 => z
  | 1 => o
  | n + 2 =>
    (diagonal a b c (n + 1) * extend a b c z o (n + 1) -
      magneticWeight b c n * extend a b c z o n) / magneticWeight b c (n + 1)

/-- Phase of the even-total seed, continued to the adjacent odd total. -/
def phase (j : ℕ) : ℝ := (-1 : ℝ) ^ (j / 2)

/-- The zero-magnetic Wigner symbol given by DLMF 34.3.5. -/
noncomputable def zeroMagnetic (a b c : ℕ) : ℝ :=
  if (a + b + c) % 2 = 0 then phase (a + b + c) * amplitude a b c else 0

/-- The Wigner symbol on admissible angular momenta and nonnegative magnetic index. -/
noncomputable def wigner (a b c m : ℕ) : ℝ :=
  extend a b c (zeroMagnetic a b c)
    (if (a + b + c) % 2 = 0 then firstMagnetic a b c (zeroMagnetic a b c)
     else firstAngular a b c
       (firstMagnetic (a - 1 : ℕ) b c (zeroMagnetic (a - 1) b c))
       (firstMagnetic (a + 1 : ℕ) b c (zeroMagnetic (a + 1) b c))) m

/-- The Wigner symbol for either sign of the magnetic index. -/
noncomputable def signedWigner (a b c : ℕ) (m : ℤ) : ℝ :=
  (if m < 0 then (-1 : ℝ) ^ (a + b + c) else 1) * wigner a b c m.natAbs

/-- The interpolation profile indexed by the parity of the total angular momentum. -/
noncomputable def profile (odd : Bool) (a b c : ℝ) (m : ℕ) : ℝ :=
  if odd then
    extend a b c 0 (firstAngular a b c
      (firstMagnetic (a - 1) b c (amplitude (a - 1) b c))
      (-firstMagnetic (a + 1) b c (amplitude (a + 1) b c))) m
  else
    extend a b c (amplitude a b c) (firstMagnetic a b c (amplitude a b c)) m

/-- The four branch labels are the residues of the total modulo four. -/
abbrev branch (a b c : ℕ) : ℕ := (a + b + c) % 4

theorem main :
    (∀ (a b c : ℕ) (m : ℤ), triangle a b c → m.natAbs ≤ b → m.natAbs ≤ c →
      let r := branch a b c
      signedWigner a b c m =
        (if m < 0 ∧ r % 2 = 1 then -1 else 1) *
        (if r < 2 then 1 else -1) *
        profile (decide (r % 2 = 1)) a b c m.natAbs) ∧
    (∀ (a b : ℝ) (m : ℕ) (odd : Bool) (x : ℝ), 0 ≤ a → (m : ℝ) ≤ b →
      (m : ℝ) ≤ x → triangle a b x →
      (odd = true → triangle (a - 1) b x ∧ triangle (a + 1) b x) →
      ContinuousAt (fun y ↦ profile odd a b y m) x) := by
  sorry

end OMA.S_mo_222319
