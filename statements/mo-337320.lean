import Mathlib.Init

/-!
A homology-only obstruction for arbitrary finite-type CW complexes.
The input is the usual cellular rank formula over a field: the cycle
space has dimension c_i−rank d_i and the boundaries have dimension
rank d_{i+1}. No compatibility of the differential ranks for different
fields is assumed. We obtain a stronger cell lower bound than the one
in the question by combining *two* partial Euler characteristics, taken
over independently chosen fields, and eliminating all differential ranks.

Example: M(ℤ/2,2) ∨ M(ℤ/3,3), mapping cones of the degree two and
degree three sphere maps. In reduced cellular chains the two nonzero
arrows are (2,0) and (0,3)ᵀ. Thus the Betti numbers in degrees 0 to 4
are 1,0,1,1,0 in characteristic two and 1,0,0,1,1 in characteristic
three. Over all other fields only degree zero survives, and the
integral rank in degree three is zero. The proposed number of 3-cells
is one, but at least two are necessary, independently of CW model.
-/

namespace OMA.S_mo_337320

def alt (b : Nat → Nat) : Nat → Int
  | 0 => b 0
  | n + 1 => (b (n+1) : Int) - alt b n

def cellular (c b r : Nat → Nat) : Prop :=
  r 0 = 0 ∧ ∀ i, c i = b i + r i + r (i+1)

theorem main :
    (∀ (c b b' r r' : Nat → Nat), cellular c b r → cellular c b' r' →
      ∀ i, alt b (i+1) + alt b' i ≤ (c (i+1) : Int)) ∧
    (∀ (c b₂ b₃ r₂ r₃ : Nat → Nat), cellular c b₂ r₂ → cellular c b₃ r₃ →
      b₂ 0 = 1 → b₂ 1 = 0 → b₂ 2 = 1 → b₂ 3 = 1 →
      b₃ 0 = 1 → b₃ 1 = 0 → b₃ 2 = 0 → b₃ 3 = 1 →
      2 ≤ c 3) := by
  sorry
end OMA.S_mo_337320
