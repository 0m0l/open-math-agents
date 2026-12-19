import Mathlib

/-!
# Complex-base covering forces periodicity for every alphabet size

Source https://mathoverflow.net/questions/295430 by Jarek Duda.
Compare also J. Duda, *Complex base numeral systems*, arXiv:0712.1309.
We address all alphabets of size n ≥ 2, including the binary case.

The integer part is the union of the finite word sets, starting from
the empty word and appending a least significant digit. The fractional
part uses an infinite sequence after the radix point. The hypothesis
is surjectivity alone. In particular it applies to the nearly bijective
systems in the question. We do not assume finite local complexity of
a tiling. The conclusion is the requested relation z² ∈ ℤz + ℤ.
-/

namespace OMA.S_mo_295430
open Set
noncomputable section

def words (n : ℕ) (z : ℂ) : ℕ → Set ℂ
  | 0 => {0}
  | k+1 => {x | ∃ y ∈ words n z k, ∃ d : ℕ, d < n ∧ x = z*y+d}

def integers (n : ℕ) (z : ℂ) : Set ℂ := ⋃ k, words n z k

def digits {n : ℕ} (z : ℂ) (d : ℕ → Fin n) : ℂ :=
  ∑' j : ℕ, (d j).val * (z⁻¹)^(j+1)

def tile (n : ℕ) (z : ℂ) : Set ℂ := range (digits (n := n) z)

def Covers (n : ℕ) (z : ℂ) : Prop :=
  ∀ x : ℂ, ∃ a ∈ integers n z, x - a ∈ tile n z

theorem main :
    ∀ (n : ℕ) (z : ℂ), 2 ≤ n → ‖z‖^2 = n → Covers n z →
      ∃ a : ℤ, z^2 = a*z - n := by
  sorry

end
end OMA.S_mo_295430
