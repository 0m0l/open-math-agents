import OMAReductions.R_mo_513417_R1

-- Reduction mo-513417.R1.H2.R1 of step mo-513417.R1.H2
-- Credit: @MBimrose
/-!
H2 asks that the twisted 4x4 determinant is never a single monomial for parity-constrained
`f : Fin 4 → F_2[Z^3]` with total support `11 ≤ n ≤ 20`.  This reduction splits H2 by the parity of `n`.

`H1` (even `n`, any size) is a counting statement: every monomial of the entry `M i j` has exponent
class `B (i ^^^ j)` in `(Z/2)^3`, and `B` is additive over `F_2`, so every product over a permutation
has even exponent sum; hence `det M` lies in `F_2[(X^2)]`.  The total number of monomial occurrences
of `det M` is `∑_σ ∏_i n (i ^^^ σ i)`, the determinant of the xor-circulant `n (i ^^^ j)`, and this
is `∑_i n i = n` modulo 2; therefore the number of odd-multiplicity exponents of `det M` is `n`
modulo 2, which is `0` for even `n`.

`H2` (odd `n`) keeps the `11 ≤ n ≤ 20` range of the step and is the remaining open core.
-/

namespace OMA.R_mo_513417_R1_H2_R1

/-- Even total support: the determinant is never a single monomial (no range restriction). -/
def H1 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    let n := ∑ i, (f i).coeff.support.card
    Even n →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

/-- Odd total support in the range of the step: the remaining case. -/
def H2 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    let n := ∑ i, (f i).coeff.support.card
    Odd n → 11 ≤ n → n ≤ 20 →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

theorem main : H1 → H2 → OMA.R_mo_513417_R1.H2 := by
  intro h1 h2 f hpar
  dsimp only
  intro hle hge
  rcases Nat.even_or_odd (∑ i, (f i).coeff.support.card) with he | ho
  · exact h1 f hpar he
  · exact h2 f hpar ho hle hge

end OMA.R_mo_513417_R1_H2_R1
