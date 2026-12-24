import OMAStatements.S_oeis_a354971

/-!
For A354971 we prove that every block of length (q³+1)(2q²+2)
contains a value at least q². This gives an explicit bound on the
waiting time for a large term, even when starting arbitrarily late.

To fill the gaps it would suffice to find the integers between
successive squares by the first crossing of four times the larger
square. This is a stronger, finite test for each q. The general
gap claim remains open. The sequence is the one registered by
@trnorga, with initial terms 1 and 0.
-/

namespace OMA.R_oeis_a354971_R1
open OMA.S_oeis_a354971

/-- Uniform quantitative unboundedness on every interval. -/
def H1 : Prop :=
  ∀ q L : ℕ, 1 ≤ q → 1 ≤ L →
    ∃ t : ℕ, L ≤ t ∧ t < L + (q^3+1)*(2*q^2+2) ∧ q^2 ≤ a t

/-- The three initial square intervals. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 9 → ∃ n : ℕ, a n = m

/-- Coverage of each subsequent square interval at a bounded first crossing. -/
def H3 : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∀ t : ℕ, 1 ≤ t → t < 1 + ((2*q)^3+1)*(2*(2*q)^2+2) →
    (2*q)^2 ≤ a t → (∀ i : ℕ, 1 ≤ i → i < t → a i < (2*q)^2) →
    ∀ m : ℕ, (q-1)^2 < m → m ≤ q^2 → ∃ j : ℕ, j ≤ t ∧ a j = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354971.main := by
  classical
  intro growth initial cover m hm
  by_cases small : m ≤ 9
  · exact initial m hm small
  have sq : ∃ q : ℕ, m ≤ q^2 := ⟨m, by nlinarith⟩
  let q := Nat.find sq
  have hi : m ≤ q^2 := Nat.find_spec sq
  have hq : 4 ≤ q := by
    by_contra! h
    have := Nat.pow_le_pow_left (show q ≤ 3 by omega) 2
    norm_num at this
    omega
  have lo : (q-1)^2 < m := lt_of_not_ge (Nat.find_min sq (show q-1 < q by omega))
  obtain ⟨s,hs,hsb,hsa⟩ := growth (2*q) 1 (by omega) le_rfl
  have crosses : ∃ i : ℕ, 1 ≤ i ∧ (2*q)^2 ≤ a i := ⟨s,hs,hsa⟩
  let t := Nat.find crosses
  obtain ⟨ht,hta⟩ : 1 ≤ t ∧ (2*q)^2 ≤ a t := Nat.find_spec crosses
  have hts : t ≤ s := Nat.find_min' crosses ⟨hs,hsa⟩
  have earlier : ∀ i : ℕ, 1 ≤ i → i < t → a i < (2*q)^2 := by
    intro i hi' hit
    exact lt_of_not_ge fun h => Nat.find_min crosses hit ⟨hi',h⟩
  obtain ⟨j,_,hj⟩ := cover q hq t ht (lt_of_le_of_lt hts hsb) hta earlier m lo hi
  exact ⟨j,hj⟩

end OMA.R_oeis_a354971_R1
