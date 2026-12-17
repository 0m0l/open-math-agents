import Mathlib

/-!
# Exterior squares of type A fundamental representations

Source: https://mathoverflow.net/questions/504200

In type A the mth fundamental representation is the mth exterior
power of the defining representation. For the case k = 2, the
Littlewood–Richardson decomposition gives the partitions with
m-r parts equal to two and 2r parts equal to one, for odd r.
The length restriction m+r ≤ n discards zero terms. Multiplying
the character identity by the Weyl denominator gives an identity
of alternants. The surviving terms are multiplicity-free and
there is exactly one when min(m,n-m) is at most two, for 0 < m < n.
The final identity treats the iterated exterior square explicitly.
It applies the character formula for an exterior square twice,
clearing the integer denominators.
-/

namespace OMA.S_mo_504200

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ

noncomputable def elementary (n m step : ℕ) : Poly n :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
    (∏ j ∈ s, (MvPolynomial.X j : Poly n) ^ step)

noncomputable def alternant (n : ℕ) (weight : Fin n → ℕ) : Poly n :=
  Matrix.det (fun i j : Fin n => (MvPolynomial.X j : Poly n) ^ (weight i + (n - 1 - i.val)))

def shape (m r i : ℕ) : ℕ :=
  if i < m - r then 2 else if i < m + r then 1 else 0

noncomputable def doubleWedgeCharacter (n m : ℕ) : Poly n :=
  let basis := (Finset.univ : Finset (Fin n)).powersetCard m
  ∑ p ∈ (basis.powersetCard 2).powersetCard 2,
    (∏ q ∈ p, ∏ s ∈ q, ∏ i ∈ s, (MvPolynomial.X i : Poly n))

theorem main :
    ∀ (n m : ℕ), 0 < m → m < n →
      let indices := (Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n)
      alternant n (fun _ => 0) * (elementary n m 1 ^ 2 - elementary n m 2) =
        2 * (∑ r ∈ indices, alternant n (fun i => shape m r i.val)) ∧
      (indices.card = 1 ↔ min m (n - m) ≤ 2) ∧
      8 * doubleWedgeCharacter n m =
        (elementary n m 1 ^ 2 - elementary n m 2) ^ 2 -
          2 * (elementary n m 2 ^ 2 - elementary n m 4) := by
  sorry

end OMA.S_mo_504200
