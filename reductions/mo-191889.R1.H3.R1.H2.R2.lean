import OMAReductions.R_mo_191889_R1_H3_R1

/-! Split the bounded search by the number of prime divisors of the squarefree part.
For five or more, divisibility by the cubes of four smaller primes already
restricts the primitive positive pairs to a short lattice calculation.
Credit: @Oceanswave. -/

namespace OMA.R_mo_191889_R1_H3_R1_H2_R2
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232849 → b.primeFactors.card≤2 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 337 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → (29155558369 < b → k=337) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232849 → (3≤b.primeFactors.card ∧ b.primeFactors.card≤4) → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 337 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → (29155558369 < b → k=337) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

def H3 : Prop := ∀ b k x y : ℕ, 10000<b → b≤30071232849 →
  (∀ p∈b.primeFactors,p%8=1) → 5≤b.primeFactors.card →
  0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=b^3*k^2 →
  x^4+y^4<3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R1_H3_R1.H2 := by
  intro first middle last b k x y lo hi sq bp hk kp tail filt triangle xp xy yp cop eq cap
  by_cases top : 5≤b.primeFactors.card
  · exact last b k x y lo hi bp top xp xy yp cop eq (eq ▸ cap)
  by_cases low : b.primeFactors.card≤2
  · exact first b k x y lo hi low sq bp hk kp tail filt triangle xp xy yp cop eq cap
  · exact middle b k x y lo hi (by omega) sq bp hk kp tail filt triangle xp xy yp cop eq cap
end OMA.R_mo_191889_R1_H3_R1_H2_R2
