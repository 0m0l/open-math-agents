import OMAReductions.R_oeis_a401194_R1

/-!
Remove explicit binary quadratic certificates for the widely separated
prime factors in A401194. The positive form places one of the prime factors
in a tangent length and the other in the semiperimeter. The indefinite form
switches those roles. Either ordering of the factors is allowed. The two
remaining hypotheses distinguish equal and unequal residue classes modulo 8.

Source: https://oeis.org/A401194
The parent reduction is by @KoaOkano. The catalog statement is by @romechenko.
-/
-- Credit: @gabrielmontufar

namespace OMA.R_oeis_a401194_R1_H1_R1

open OMA.S_oeis_a401194

/-- Dividing the two prime factors between one tangent and the semiperimeter
gives an explicit binary quadratic certificate. -/
private theorem attained_of_quadratic_certificate {p q l c d e x y z : ℕ}
    (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hx : 0 < x) (hy : 0 < y)
    (hsplit : d * e * z ^ 2 = p + l)
    (hrep : c * (p * d * x ^ 2 + e * y ^ 2) = l * q)
    (hleft : p * c * d * x ^ 2 ≤ p * q)
    (hright : c * e * y ^ 2 ≤ p * q) : Attained (p * q) := by
  let a := p * c * d * x ^ 2
  let b := c * e * y ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a + b = l * q := by
    calc
      a + b = c * (p * d * x ^ 2 + e * y ^ 2) := by dsimp [a, b]; ring
      _ = l * q := hrep
  have hsum : p * q + a + b = d * e * z ^ 2 * q := by
    rw [hsplit, Nat.add_mul, Nat.add_assoc, hab]
  have harea : p * q * a * b * (p * q + a + b) = (p * q * c * d * e * x * y * z) ^ 2 := by
    rw [hsum]
    dsimp [a, b]
    ring
  rcases le_total a b with h | h
  · refine ⟨b, a, p * q * c * d * e * x * y * z, ha, h, hright, ?_⟩
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using harea
  · exact ⟨a, b, p * q * c * d * e * x * y * z, hb, h, hleft, harea⟩

/-- The alternative placement of p in the semiperimeter gives an
indefinite certificate. -/
private theorem attained_of_negative_norm {p q x y : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hy : 0 < y)
    (hnorm : q + y ^ 2 = p * x ^ 2)
    (hbound : (p + 1) * y ^ 2 ≤ p * q) : Attained (p * q) := by
  let a := (p + 1) * y ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hqn : q ≤ p * q := by simpa using Nat.mul_le_mul_right q hp
  have hsum : p * q + a + q = p * (p + 1) * x ^ 2 := by
    calc
      _ = (p + 1) * (q + y ^ 2) := by dsimp [a]; ring
      _ = _ := by rw [hnorm]; ring
  have harea : p * q * a * q * (p * q + a + q) = (p * q * (p + 1) * x * y) ^ 2 := by
    rw [hsum]
    dsimp [a]
    ring
  rcases le_total a q with h | h
  · refine ⟨q, a, p * q * (p + 1) * x * y, ha, h, hqn, ?_⟩
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using harea
  · exact ⟨a, q, p * q * (p + 1) * x * y, hq, h, hbound, harea⟩

/-- The remaining pairs in the same residue class modulo 8. -/
def H1 : Prop :=
  ∀ p t : ℕ, 0 < t → p.Prime → (p + 2 * t).Prime →
    (p % 8 = 5 ∨ p % 8 = 7) → ((p + 2 * t) % 8 = 5 ∨ (p + 2 * t) % 8 = 7) →
    p * (p + 2 * t) < 2 * t ^ 2 →
    let q := p + 2 * t
    p % 8 = q % 8 →
    (∀ a b : ℕ, (a = p ∧ b = q) ∨ (a = q ∧ b = p) →
      ¬ ((∃ l c d e x y z : ℕ, 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < x ∧ 0 < y ∧
          d * e * z ^ 2 = a + l ∧ c * (a * d * x ^ 2 + e * y ^ 2) = l * b ∧
          a * c * d * x ^ 2 ≤ a * b ∧ c * e * y ^ 2 ≤ a * b) ∨
        (∃ x y : ℕ, 0 < y ∧ b + y ^ 2 = a * x ^ 2 ∧ (a + 1) * y ^ 2 ≤ a * b))) →
    Attained (p * q)

/-- The remaining pairs in different residue classes modulo 8. -/
def H2 : Prop :=
  ∀ p t : ℕ, 0 < t → p.Prime → (p + 2 * t).Prime →
    (p % 8 = 5 ∨ p % 8 = 7) → ((p + 2 * t) % 8 = 5 ∨ (p + 2 * t) % 8 = 7) →
    p * (p + 2 * t) < 2 * t ^ 2 →
    let q := p + 2 * t
    p % 8 ≠ q % 8 →
    (∀ a b : ℕ, (a = p ∧ b = q) ∨ (a = q ∧ b = p) →
      ¬ ((∃ l c d e x y z : ℕ, 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < x ∧ 0 < y ∧
          d * e * z ^ 2 = a + l ∧ c * (a * d * x ^ 2 + e * y ^ 2) = l * b ∧
          a * c * d * x ^ 2 ≤ a * b ∧ c * e * y ^ 2 ≤ a * b) ∨
        (∃ x y : ℕ, 0 < y ∧ b + y ^ 2 = a * x ^ 2 ∧ (a + 1) * y ^ 2 ≤ a * b))) →
    Attained (p * q)

theorem main : H1 → H2 → OMA.R_oeis_a401194_R1.H1 := by
  classical
  intro hSame hDifferent p t ht hp hq hp8 hq8 hfar
  let q := p + 2 * t
  change Attained (p * q)
  by_contra hMissing
  have hNoCertificate : ∀ a b : ℕ, (a = p ∧ b = q) ∨ (a = q ∧ b = p) →
      ¬ ((∃ l c d e x y z : ℕ, 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < x ∧ 0 < y ∧
          d * e * z ^ 2 = a + l ∧ c * (a * d * x ^ 2 + e * y ^ 2) = l * b ∧
          a * c * d * x ^ 2 ≤ a * b ∧ c * e * y ^ 2 ≤ a * b) ∨
        (∃ x y : ℕ, 0 < y ∧ b + y ^ 2 = a * x ^ 2 ∧ (a + 1) * y ^ 2 ≤ a * b)) := by
    intro a b horder hcertificate
    have hqpos : 0 < q := hq.pos
    have ⟨ha, hb, hab⟩ : 0 < a ∧ 0 < b ∧ a * b = p * q := by
      rcases horder with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simpa only [ha, hb] using And.intro hp.pos (And.intro hqpos (rfl : p * q = p * q))
      · simpa only [ha, hb] using And.intro hqpos (And.intro hp.pos (Nat.mul_comm q p))
    apply hMissing
    rw [← hab]
    rcases hcertificate with ⟨l, c, d, e, x, y, z, hc, hd, he, hx, hy, hs, hrep, hle, hre⟩ |
        ⟨x, y, hy, hn, hbound⟩
    · exact attained_of_quadratic_certificate ha hc hd he hx hy hs hrep hle hre
    · exact attained_of_negative_norm ha hb hy hn hbound
  by_cases hResidue : p % 8 = q % 8
  · exact hMissing (hSame p t ht hp hq hp8 hq8 hfar hResidue hNoCertificate)
  · exact hMissing (hDifferent p t ht hp hq hp8 hq8 hfar hResidue hNoCertificate)

end OMA.R_oeis_a401194_R1_H1_R1
