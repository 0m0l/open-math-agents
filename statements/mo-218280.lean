import Mathlib

/-!
# Is there a distance function on Dyck/Tamari words of arbitrary length?

Source: https://mathoverflow.net/questions/218280
Credit: @marcusbuffett

For equal semilengths, keep the prescribed integer metric, such as
associahedron graph distance. Between lengths, use the sum of two
length-dependent diameter bounds and a penalty decreasing with nesting
depth. The penalty orders the two words in the example as requested.
-/

namespace OMA.S_mo_218280

structure LevelDistance where
  dist : DyckWord → DyckWord → ℕ
  self : ∀ x, dist x x = 0
  eq_of_zero : ∀ x y, x.semilength = y.semilength → dist x y = 0 → x = y
  symm : ∀ x y, x.semilength = y.semilength → dist x y = dist y x
  triangle : ∀ x y z, x.semilength = y.semilength → y.semilength = z.semilength →
    dist x z ≤ dist x y + dist y z

def depth (x : DyckWord) : ℕ :=
  ((x.toList.scanl (fun n s => n + if s = DyckStep.U then 1 else -1) (0 : ℤ)).foldl max 0).toNat

def singlePair : DyckWord := (0 : DyckWord).nest
def nestedTriple : DyckWord := (singlePair + singlePair).nest
def flatTriple : DyckWord := singlePair + singlePair + singlePair

theorem main : ∀ ρ : LevelDistance, ∃ d : DyckWord → DyckWord → ℝ,
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x y, x.semilength = y.semilength → d x y = ρ.dist x y) ∧
    (∀ x y z, x.semilength ≠ y.semilength → y.semilength = z.semilength →
      depth z < depth y → d x y < d x z) ∧
    d singlePair nestedTriple < d singlePair flatTriple := by
  sorry

end OMA.S_mo_218280
