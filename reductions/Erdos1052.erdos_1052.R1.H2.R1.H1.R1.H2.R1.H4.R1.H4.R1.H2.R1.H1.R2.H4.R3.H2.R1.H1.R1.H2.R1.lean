import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H2.R1.H1.R1.H2.R1
-- Credit: @AmfixXx (Iloczyn).
-- Terminal transport adapted from @Pixelstorm44, PR77718.
-- Isolate prime and composite odd parts; the composite case gets the full terminal divisibility exclusion.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1_H2_R1

/-- The binary exponent has prime odd part. -/
def H1 : Prop :=
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  ∃ A : ℕ, ∀ a e : ℕ, a % 8 = 4 → 0 < e → (32768 ∣ e ∧ e % 131072 ≠ 65536 ∧ e % 262144 ≠ 131072 ∧ e % 33554432 ≠ 16777216) →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) →
    Nat.Prime (a/4) →
    (let X := terminal (2^a+1)
    let Y := terminal (1+17^e)
    69632*X < 77363*2^a ∧ 69632*Y < 77363*17^e ∧ 69632*X*Y = 77363*2^a*17^e) → a ≤ A

/-- Composite odd part, using the full terminal divisor obstruction. -/
def H2 : Prop :=
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  ∃ A : ℕ, ∀ a e : ℕ, a % 8 = 4 → 0 < e → (32768 ∣ e ∧ e % 131072 ≠ 65536 ∧ e % 262144 ≠ 131072 ∧ e % 33554432 ≠ 16777216) →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) →
    1 < a/4 → ¬ Nat.Prime (a/4) →
    (∀ q : ℕ, q ∣ 2^a+1 → ∀ d ∈ ({3,5,7,271} : Finset ℕ), ¬ d ∣ terminal q) →
    (let X := terminal (2^a+1)
    let Y := terminal (1+17^e)
    69632*X < 77363*2^a ∧ 69632*Y < 77363*17^e ∧ 69632*X*Y = 77363*2^a*17^e) → a ≤ A

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1.H2 := by
  intro hprime hcomp
  obtain ⟨A, hA⟩ := hprime
  obtain ⟨B, hB⟩ := hcomp
  refine ⟨max 4 (max A B), ?_⟩
  intro a e period ep levels rough balance
  by_cases hsmall : a ≤ 4
  · exact hsmall.trans (le_max_left _ _)
  by_cases hp : Nat.Prime (a/4)
  · exact (hA a e period ep levels rough hp balance).trans ((le_max_left A B).trans (le_max_right 4 _))
  have hlarge : 1 < a/4 := by omega
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  change 69632 * terminal (2^a+1) < 77363*2^a ∧
    69632 * terminal (1+17^e) < 77363*17^e ∧
    69632 * terminal (2^a+1) * terminal (1+17^e) = 77363 * 2^a * 17^e at balance
  have times {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      terminal (x*y) = terminal x * terminal y := by
    simpa [terminal] using ((Nat.perm_primeFactorsList_mul hx hy).map nodes).prod_eq
  have divides {d x : ℕ} (hd : d ∣ x) (hx : x ≠ 0) : terminal d ∣ terminal x := by
    obtain ⟨k,rfl⟩ := hd
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hx
    rw [times h1 h2]
    exact dvd_mul_right _ _
  have reject : ∀ q : ℕ, q ∣ 2^a+1 → ∀ d ∈ ({3,5,7,271} : Finset ℕ), ¬ d ∣ terminal q := by
    intro q source d hd bad
    have div : d ∣ 69632 * terminal (2^a+1) * terminal (1+17^e) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (bad.trans (divides source (by positivity))) _) _
    rw [balance.2.2,mul_assoc] at div
    have tab : ∀ j ∈ ({3,5,7,271} : Finset ℕ), j.Prime ∧ j.Coprime 77363 ∧ j.Coprime 2 ∧ j.Coprime 17 := by decide
    obtain ⟨pp,c1,c2,c3⟩ := tab d hd
    have c := c1.mul_right ((c2.pow_right a).mul_right (c3.pow_right e))
    exact pp.not_dvd_one (c.dvd_of_dvd_mul_left (by simpa using div : d ∣ 77363 * (2^a * 17^e) * 1))
  exact (hB a e period ep levels rough hlarge hp reject balance).trans ((le_max_right A B).trans (le_max_right 4 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1_H2_R1
