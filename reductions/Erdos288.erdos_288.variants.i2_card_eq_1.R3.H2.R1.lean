import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3

/-!
Write M = L/P. Modulo P the cleared harmonic sum reduces to M times
the arithmetic derivative of the squarefree number P. Thus it suffices
to exclude an exponentially close approach from below to an integer by
M times the sum of reciprocals of upper-half primes. This stronger route
discards the divisor test entirely.
-/

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3_H2_R1

/-- For each prime p in P only the summand indexed by p survives modulo p. -/
def H1 : Prop :=
  ∀ b : ℕ+,
    let L := (Finset.Icc 1 (b : ℕ)).lcm id
    let S := (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let A := ∑ j ∈ Finset.Icc 1 (b : ℕ), L / j
    Nat.ModEq P A ((L / P) * ∑ p ∈ S, P / p)

/-- PNT estimate with slack since log(2)/6 is less than 1/6. -/
def H2 : Prop :=
  ∃ B : ℕ+, ∀ b : ℕ+, B ≤ b →
    let L := (Finset.Icc 1 (b : ℕ)).lcm id
    let P := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime, p
    let U := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 3) (b : ℕ)).filter Nat.Prime, p
    2 ^ ((b : ℕ) / 6) * L < U * P

/-- One-sided Diophantine separation for the prime reciprocal sum, scaled by L/P. -/
def H3 : Prop :=
  ∃ C : ℕ+, ∀ b : ℕ+, C ≤ b →
    let L := (Finset.Icc 1 (b : ℕ)).lcm id
    let S := (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let D := (L / P) * ∑ p ∈ S, P / p
    ∀ k : ℕ, D < P * k → P ≤ 2 ^ ((b : ℕ) / 6) * (P * k - D)

section Proof

theorem main : H1 → H2 → H3 → OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3.H2 := by
  rintro hA ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro b
  let L := (Finset.Icc 1 (b : ℕ)).lcm id
  let S := (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime
  let P := ∏ p ∈ S, p
  let U := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 3) (b : ℕ)).filter Nat.Prime, p
  let A := ∑ j ∈ Finset.Icc 1 (b : ℕ), L / j
  let s := ((P - 1) * A) % P
  let D := (L / P) * ∑ p ∈ S, P / p
  let T := 2 ^ ((b : ℕ) / 6)
  change 0 < s → s ∣ L → U * s ≤ L → b ≤ max B C
  intro hs _ hu
  by_contra! hb
  have hsize : T * L < U * P := hB b ((le_max_left B C).trans hb.le)
  have hp : 1 ≤ P := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero] at hsize
    exact Nat.not_lt_zero _ hsize
  have hm : Nat.ModEq P s ((P - 1) * A) := Nat.mod_mod _ _
  have ha : Nat.ModEq P A D := hA b
  have hd : P ∣ D + s := by
    apply Nat.dvd_of_mod_eq_zero
    calc
      (D + s) % P = (A + (P - 1) * A) % P := ha.symm.add hm
      _ = (P * A) % P := by rw [← one_add_mul, Nat.add_sub_of_le hp]
      _ = 0 := Nat.mul_mod_right _ _
  obtain ⟨k, hk⟩ := hd
  have gap : ∀ j : ℕ, D < P * j → P ≤ T * (P * j - D) :=
    hC b ((le_max_right B C).trans hb.le)
  have hg := gap k (by rw [← hk]; omega)
  rw [← hk, Nat.add_sub_cancel_left] at hg
  exact (not_le_of_gt hsize) (calc
    U * P ≤ U * (T * s) := Nat.mul_le_mul_left _ hg
    _ = T * (U * s) := mul_left_comm _ _ _
    _ ≤ T * L := Nat.mul_le_mul_left _ hu)

end Proof

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3_H2_R1
