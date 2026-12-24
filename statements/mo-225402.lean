import Mathlib

/-!
# Fourier computation of correlations on dihedral groups

Source: https://mathoverflow.net/questions/225402

Write the dihedral group as cyclic rotations and a second coset of
reflections. The group law uses addition of the rotation parameter,
with its sign depending on the left factor. The transform of each
output coset is a sum of two pointwise products of cyclic transforms.
This works for arbitrary functions. When the rotation order is a
power of two, four forward FFTs and two inverse FFTs give the whole
correlation, and a linear scan gives the maximum for real inputs.
-/

namespace OMA.S_mo_225402

def signedIndex {n : ℕ} (s : Bool) (x : ZMod n) : ZMod n :=
  if s then -x else x

noncomputable def correlation {n : ℕ} [NeZero n]
    (a b : Bool → ZMod n → ℂ) (s : Bool) (x : ZMod n) : ℂ :=
  ∑ t : Bool, (∑ y : ZMod n, a t y * b (Bool.xor s t) (x + signedIndex s y))

theorem main :
    ∀ (n : ℕ) [NeZero n] (a b : Bool → ZMod n → ℂ) (s : Bool) (k : ZMod n),
      ZMod.dft (correlation a b s) k =
        ∑ t : Bool, (ZMod.dft (a t) (-(signedIndex s k)) *
          ZMod.dft (b (Bool.xor s t)) k) := by
  sorry

end OMA.S_mo_225402
