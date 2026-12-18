import OMAReductions.R_oeis_a113890_R1_H1_R1

/-! # The 151 witness via two progressions of possible small prime factors

For the specific 11,595-digit candidate, an ordinary order witness modulo N
and a Gaussian norm-one order witness restrict every prime divisor to two
residue classes. The first 850,000 possibilities in each class have been
checked by modular arithmetic. The remaining two searches stop at sqrt N.
-/
namespace OMA.R_oeis_a113890_R1_H1_R1_H1_R1
open OMA.S_oeis_a113890

/-- The order certificates and the initial finite division checks for the candidate. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ prefixed 11592 151 →
    10^50 < p ∧
    ((∃ j : ℕ, p = 118814414941279863055496239717352280663397800*j+1) ∨
     (∃ j : ℕ, p = 118814414941279863055496239717352280663397800*j+
       23037042074426660201992698721114458558274351))

/-- The remaining possible prime divisors in the residue class one. -/
def H2 : Prop :=
  ∀ j : ℕ, let p := 118814414941279863055496239717352280663397800*j+1
    10^50 < p → p ≤ Nat.sqrt (prefixed 11592 151) → p.Prime → ¬ p ∣ prefixed 11592 151

/-- The remaining possible prime divisors in the other Gaussian residue class. -/
def H3 : Prop :=
  ∀ j : ℕ, let p := 118814414941279863055496239717352280663397800*j+
      23037042074426660201992698721114458558274351
    10^50 < p → p ≤ Nat.sqrt (prefixed 11592 151) → p.Prime → ¬ p ∣ prefixed 11592 151

theorem main : H1 → H2 → H3 → OMA.R_oeis_a113890_R1_H1_R1.H1 := by
  intro cert first second
  refine ⟨11592,by decide,?_⟩
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide +kernel,?_⟩
  intro m hm hs hdiv
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pdm : p ∣ m := Nat.minFac_dvd m
  have pdN := pdm.trans hdiv
  have ps : p ≤ Nat.sqrt (prefixed 11592 151) :=
    (Nat.le_of_dvd (by omega) pdm).trans hs
  obtain ⟨lo,⟨j,hj⟩|⟨j,hj⟩⟩ := cert p hp pdN
  · exact first j (hj ▸ lo) (hj ▸ ps) (hj ▸ hp) (hj ▸ pdN)
  · exact second j (hj ▸ lo) (hj ▸ ps) (hj ▸ hp) (hj ▸ pdN)

end OMA.R_oeis_a113890_R1_H1_R1_H1_R1
