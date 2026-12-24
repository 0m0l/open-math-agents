import OMAReductions.R_oeis_a375345_R2_H2_R1

-- Reduction oeis-a375345.R2.H2.R1.H2.R1
-- Splits the small-minFac tail (`minFac (p * q + p - 1) < 2 * p + 1`) into
-- `minFac = 3` (which forces `p ≥ 5` and `3 ∣ p * q + p - 1`) and
-- `5 ≤ minFac < 2 * p + 1`.

namespace OMA.R_oeis_a375345_R2_H2_R1_H2_R1

/-- Branch `minFac (p * q + p - 1) = 3`. -/
def H1 : Prop := ∀ p q : ℕ, (p * q).minFac = p → p.Prime → Odd p → 1 < q → Odd q →
  ¬ (p * q + p - 1).Prime → (p * q + p - 1).minFac = 3 →
  let r := (p * q - p) / 2 - 1
  let x := (p * q + p) / 2 + p
  ((List.range r).foldl (fun z i => z + Nat.gcd z (r - i)) x).Prime

/-- Branch `5 ≤ minFac (p * q + p - 1) < 2 * p + 1`. -/
def H2 : Prop := ∀ p q : ℕ, (p * q).minFac = p → p.Prime → Odd p → 1 < q → Odd q →
  ¬ (p * q + p - 1).Prime → 5 ≤ (p * q + p - 1).minFac →
  (p * q + p - 1).minFac < 2 * p + 1 →
  let r := (p * q - p) / 2 - 1
  let x := (p * q + p) / 2 + p
  ((List.range r).foldl (fun z i => z + Nat.gcd z (r - i)) x).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375345_R2_H2_R1.H2 := by
  intro h1 h2 p q hpMin hp hpOdd hq hqOdd hComp hSmall
  let t := p * q + p - 1
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, hk⟩ := hpOdd
    omega
  have hpq9 : 9 ≤ p * q := by
    have : 3 ≤ q := by
      obtain ⟨k, hk⟩ := hqOdd
      omega
    exact Nat.mul_le_mul hp3 this
  have ht1 : t ≠ 1 := by dsimp [t]; omega
  have hmPrime : t.minFac.Prime := Nat.minFac_prime ht1
  have hmDvd : t.minFac ∣ t := Nat.minFac_dvd t
  have htOdd : Odd t := by
    obtain ⟨a, ha⟩ := (Nat.odd_mul.mpr ⟨hpOdd, hqOdd⟩ : Odd (p * q))
    obtain ⟨b, hb⟩ := hpOdd
    refine ⟨a + b, ?_⟩
    dsimp [t]
    omega
  have hmNe2 : t.minFac ≠ 2 := by
    intro h2
    rw [h2] at hmDvd
    obtain ⟨c, hc⟩ := hmDvd
    obtain ⟨k, hk⟩ := htOdd
    omega
  have hm3 : 3 ≤ t.minFac := by
    have := hmPrime.two_le
    omega
  rcases Nat.eq_or_lt_of_le hm3 with hmEq3 | hmGt3
  · exact h1 p q hpMin hp hpOdd hq hqOdd hComp hmEq3.symm
  · have hmNe4 : t.minFac ≠ 4 := by
      intro h4
      rw [h4] at hmPrime
      exact absurd hmPrime (by decide)
    have hm5 : 5 ≤ t.minFac := by omega
    exact h2 p q hpMin hp hpOdd hq hqOdd hComp hm5 hSmall

end OMA.R_oeis_a375345_R2_H2_R1_H2_R1
