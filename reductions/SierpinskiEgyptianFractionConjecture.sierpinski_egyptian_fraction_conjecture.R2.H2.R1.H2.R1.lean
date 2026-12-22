import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1

/-! Mixed divisor classes for the unbounded Sierpiński obligation.
Write n=(p+19)/20. Two factors of n with a suitable residue product
supply a pair of divisors of 4n whose sum is divisible by 19. -/
namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1

/-- A mixed cubic and noncubic factor of the shifted denominator gives the bounded witness. -/
def H1 : Prop :=
  ∀ p c a : ℕ, p%20=1 → 10≤p → c*a ∣ (p+19)/20 →
    (c%19=7 ∨ c%19=11) → (a%19≠1 ∧ a%19≠7 ∧ a%19≠11) →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

/-- The full registered unbounded problem for the remaining shifted factorizations. -/
def H2 : Prop :=
  ∀ k : ℕ, let p := 1260*k+1
    p.Prime → p%278460=1 → 100000000000000000 < p →
    (∀ q, q ∣ 252*k+1 → q%4 ≠ 3) →
    (∀ q, q ∣ 126*k+1 → q%9 = 1) →
    (∀ q, q ∣ 84*k+1 → q%14 = 1) →
    (∀ r : ℕ, r%5=4 → ¬(r ∣ p+1 ∨ r ∣ p+5 ∨ r ∣ p^2+5)) →
    (∀ s d : ℕ, 0<s → 0<d → d ∣ s*p+1 → ¬(5*s ∣ d+1 ∨ 5*s ∣ p+d)) →
    ([(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true →
    ¬(∃ c a : ℕ, c*a ∣ (p+19)/20 ∧ (c%19=7 ∨ c%19=11) ∧
      a%19≠1 ∧ a%19≠7 ∧ a%19≠11) →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1.H2 := by
  intro mixed remaining k p prime base low h4 h9 h14 adaptive nested masks
  by_cases factors : ∃ c a : ℕ, c*a ∣ (p+19)/20 ∧ (c%19=7 ∨ c%19=11) ∧
      a%19≠1 ∧ a%19≠7 ∧ a%19≠11
  · obtain ⟨c,a,hca,hc,ha⟩ := factors
    have base20 : p%20=1 := by
      rw [←Nat.mod_mod_of_dvd p (by decide : 20∣278460),base]
    exact mixed p c a base20 (by omega) hca hc ha
  · exact remaining k prime base low h4 h9 h14 adaptive nested masks factors

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1
