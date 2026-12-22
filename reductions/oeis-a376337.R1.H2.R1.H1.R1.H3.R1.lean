import OMAReductions.R_oeis_a376337_R1_H2_R1_H1_R1

/-!
# Reduction of oeis-a376337.R1.H2.R1.H1.R1.H3

For `p.Prime`, `p % 32 = 27` (forcing `59 ≤ p`), `0 < a`, and `a % 4 = 2`,
any solution `IsTerm (2 * p ^ a)` satisfies `m = 2 * p ^ a + 1` odd and
`4 * m.totient < m`. Using the first 20 odd primes `3..73`, whose product of
`(q - 1) / q` exceeds `1 / 4`, this forces `21 ≤ m.primeFactors.card` and
hence `2 ^ 21 ∣ m.totient`, i.e. `2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2`.
In particular `64 ∣ (p - 1) * p ^ (a - 1) + 2` eliminates the residue pairs
`(a % 8 = 2, p % 64 = 59)` and `(a % 8 = 6, p % 64 = 27)` outright.
-/

-- Credit: @kili1

namespace OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1

open OMA.S_oeis_a376337
open scoped BigOperators

private def P20 : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}

private lemma P20_card : P20.card = 20 := by decide

private lemma P20_le {p : ℕ} (hp : p ∈ P20) : 3 ≤ p ∧ p ≤ 73 := by
  fin_cases hp <;> decide

private lemma not_mem_P20_ge_79 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hnot : q ∉ P20) :
    79 ≤ q := by
  by_contra! hlt
  have hmem : q ∈ (Finset.Ico 3 79).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := hq.two_le; omega, hlt⟩, hq⟩
  have hsub : (Finset.Ico 3 79).filter Nat.Prime = P20 := by decide +kernel
  rw [hsub] at hmem
  exact hnot hmem

private lemma P20_prod_ineq :
    ∏ p ∈ P20, p < 4 * ∏ p ∈ P20, (p - 1) := by
  decide +kernel

private lemma totient_lower_of_card_le_20 {m : ℕ} (hm : Odd m) (hcard : m.primeFactors.card ≤ 20) :
    m < 4 * m.totient := by
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
  let S := m.primeFactors
  have hPhi : m.totient = (m / ∏ q ∈ S, q) * ∏ q ∈ S, (q - 1) :=
    Nat.totient_eq_div_primeFactors_mul m
  have hScale : (m / ∏ q ∈ S, q) * ∏ q ∈ S, q = m :=
    Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  have hS_pos : 0 < ∏ q ∈ S, (q - 1) := by
    apply Finset.prod_pos
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have := hp.two_le
    omega
  -- Compare S \ P20 with P20 \ S
  let A := S \ P20
  let B := P20 \ S
  have hAB : A.card ≤ B.card := by
    have hScard : S.card ≤ 20 := hcard
    have h1 : (S ∩ P20).card + A.card = S.card := Finset.card_inter_add_card_sdiff S P20
    have h2 : (P20 ∩ S).card + B.card = P20.card := Finset.card_inter_add_card_sdiff P20 S
    rw [Finset.inter_comm] at h2
    rw [P20_card] at h2
    omega
  have hA_bound : 78 ^ A.card * ∏ q ∈ A, q ≤ 79 ^ A.card * ∏ q ∈ A, (q - 1) := by
    have hpt : ∀ q ∈ A, 78 * q ≤ 79 * (q - 1) := by
      intro q hq
      rw [Finset.mem_sdiff] at hq
      have hp := Nat.prime_of_mem_primeFactors hq.1
      have hq2 : q ≠ 2 := fun h => hm.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq.1)
      have h79 := not_mem_P20_ge_79 hp hq2 hq.2
      omega
    have hprod := Finset.prod_le_prod' hpt
    have hL : (∏ q ∈ A, 78 * q) = 78 ^ A.card * ∏ q ∈ A, q := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hR : (∏ q ∈ A, 79 * (q - 1)) = 79 ^ A.card * ∏ q ∈ A, (q - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    linarith [hprod]
  have hB_bound : 79 ^ B.card * ∏ p ∈ B, (p - 1) ≤ 78 ^ B.card * ∏ p ∈ B, p := by
    have hpt : ∀ p ∈ B, 79 * (p - 1) ≤ 78 * p := by
      intro p hp
      have hp' := P20_le (Finset.mem_sdiff.mp hp).1
      omega
    have hprod := Finset.prod_le_prod' hpt
    have hL : (∏ p ∈ B, 79 * (p - 1)) = 79 ^ B.card * ∏ p ∈ B, (p - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hR : (∏ p ∈ B, 78 * p) = 78 ^ B.card * ∏ p ∈ B, p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    linarith [hprod]
  have hPow : 78 ^ B.card * 79 ^ A.card ≤ 79 ^ B.card * 78 ^ A.card := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hAB
    rw [hk]
    have h78 : 78 ^ k ≤ 79 ^ k := Nat.pow_le_pow_left (by decide) k
    calc 78 ^ (A.card + k) * 79 ^ A.card
        = 78 ^ k * (78 ^ A.card * 79 ^ A.card) := by ring
      _ ≤ 79 ^ k * (78 ^ A.card * 79 ^ A.card) := Nat.mul_le_mul_right _ h78
      _ = 79 ^ (A.card + k) * 78 ^ A.card := by ring
  have hMul : (78 ^ A.card * 79 ^ B.card) * ((∏ q ∈ A, q) * ∏ p ∈ B, (p - 1)) ≤
      (78 ^ A.card * 79 ^ B.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) := by
    calc (78 ^ A.card * 79 ^ B.card) * ((∏ q ∈ A, q) * ∏ p ∈ B, (p - 1))
        = (78 ^ A.card * ∏ q ∈ A, q) * (79 ^ B.card * ∏ p ∈ B, (p - 1)) := by ring
      _ ≤ (79 ^ A.card * ∏ q ∈ A, (q - 1)) * (78 ^ B.card * ∏ p ∈ B, p) :=
          Nat.mul_le_mul hA_bound hB_bound
      _ = (78 ^ B.card * 79 ^ A.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) := by ring
      _ ≤ (79 ^ B.card * 78 ^ A.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) :=
          Nat.mul_le_mul_right _ hPow
      _ = (78 ^ A.card * 79 ^ B.card) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) := by ring
  have hAB_prod : (∏ q ∈ A, q) * ∏ p ∈ B, (p - 1) ≤ (∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p :=
    Nat.le_of_mul_le_mul_left hMul (by positivity)
  have hS_split : (∏ q ∈ S, q) = (∏ q ∈ S ∩ P20, q) * ∏ q ∈ A, q := by
    rw [← Finset.prod_inter_mul_prod_sdiff S P20]
  have hS1_split : (∏ q ∈ S, (q - 1)) = (∏ q ∈ S ∩ P20, (q - 1)) * ∏ q ∈ A, (q - 1) := by
    rw [← Finset.prod_inter_mul_prod_sdiff S P20]
  have hP_split : (∏ p ∈ P20, p) = (∏ p ∈ S ∩ P20, p) * ∏ p ∈ B, p := by
    rw [Finset.inter_comm, ← Finset.prod_inter_mul_prod_sdiff P20 S]
  have hP1_split : (∏ p ∈ P20, (p - 1)) = (∏ p ∈ S ∩ P20, (p - 1)) * ∏ p ∈ B, (p - 1) := by
    rw [Finset.inter_comm, ← Finset.prod_inter_mul_prod_sdiff P20 S]
  have hSP : (∏ q ∈ S, q) * (∏ p ∈ P20, (p - 1)) ≤ (∏ q ∈ S, (q - 1)) * (∏ p ∈ P20, p) := by
    rw [hS_split, hP1_split, hS1_split, hP_split]
    calc ((∏ q ∈ S ∩ P20, q) * ∏ q ∈ A, q) * ((∏ p ∈ S ∩ P20, (p - 1)) * ∏ p ∈ B, (p - 1))
        = ((∏ q ∈ S ∩ P20, q) * ∏ p ∈ S ∩ P20, (p - 1)) * ((∏ q ∈ A, q) * ∏ p ∈ B, (p - 1)) := by ring
      _ ≤ ((∏ q ∈ S ∩ P20, q) * ∏ p ∈ S ∩ P20, (p - 1)) * ((∏ q ∈ A, (q - 1)) * ∏ p ∈ B, p) :=
          Nat.mul_le_mul_left _ hAB_prod
      _ = ((∏ q ∈ S ∩ P20, (q - 1)) * ∏ q ∈ A, (q - 1)) * ((∏ p ∈ S ∩ P20, p) * ∏ p ∈ B, p) := by ring
  have hS_ineq : ∏ q ∈ S, q < 4 * ∏ q ∈ S, (q - 1) := by
    have hP20_pos : 0 < ∏ p ∈ P20, (p - 1) := by
      apply Finset.prod_pos
      intro p hp
      have := (P20_le hp).1
      omega
    have h1 : (∏ q ∈ S, q) * (∏ p ∈ P20, (p - 1)) < (4 * ∏ q ∈ S, (q - 1)) * (∏ p ∈ P20, (p - 1)) := by
      calc (∏ q ∈ S, q) * (∏ p ∈ P20, (p - 1))
          ≤ (∏ q ∈ S, (q - 1)) * (∏ p ∈ P20, p) := hSP
        _ < (∏ q ∈ S, (q - 1)) * (4 * ∏ p ∈ P20, (p - 1)) :=
            Nat.mul_lt_mul_of_pos_left P20_prod_ineq hS_pos
        _ = (4 * ∏ q ∈ S, (q - 1)) * (∏ p ∈ P20, (p - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hdiv_pos : 0 < m / ∏ q ∈ S, q :=
    Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m))
      (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  calc m = (m / ∏ q ∈ S, q) * ∏ q ∈ S, q := hScale.symm
    _ < (m / ∏ q ∈ S, q) * (4 * ∏ q ∈ S, (q - 1)) := Nat.mul_lt_mul_of_pos_left hS_ineq hdiv_pos
    _ = 4 * m.totient := by rw [hPhi]; ring

private theorem two_pow_card_dvd_odd_totient {m : ℕ} (hm : Odd m) :
    2 ^ m.primeFactors.card ∣ m.totient := by
  let s := m.primeFactors
  have hPhi : m.totient = (m / ∏ q ∈ s, q) * ∏ q ∈ s, (q - 1) :=
    Nat.totient_eq_div_primeFactors_mul m
  have hPoint (q : ℕ) (hq : q ∈ s) : 2 ∣ q - 1 := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => hm.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two hq2
    exact ⟨j, by omega⟩
  have hProduct : 2 ^ s.card ∣ ∏ q ∈ s, (q - 1) := by
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (s := s) (fun _ => (2 : ℕ)) (fun q => q - 1) hPoint)
  rw [hPhi]
  exact dvd_mul_of_dvd_right hProduct _

private lemma mod64_table (j : Fin 32) :
    ((j.val * (2 * j.val + 1) + 1) % 32 = 0 → j.val = 13) ∧
    ((j.val * (2 * j.val + 1) ^ 5 + 1) % 32 = 0 → j.val = 29) := by
  fin_cases j <;> decide +kernel

private lemma mod64_of_dvd {p a : ℕ} (_hp : p.Prime) (hp32 : p % 32 = 27) (ha : 0 < a)
    (ha4 : a % 4 = 2) (hdvd : 2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2) :
    (a % 8 = 2 ∧ p % 64 = 27) ∨ (a % 8 = 6 ∧ p % 64 = 59) := by
  have hd64 : 64 ∣ (p - 1) * p ^ (a - 1) + 2 :=
    (by decide : 64 ∣ 2 ^ 22).trans hdvd
  obtain ⟨j, hj⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by omega⟩
  have h32 : 32 ∣ j * p ^ (a - 1) + 1 := by
    have h1 : (p - 1) * p ^ (a - 1) + 2 = 2 * (j * p ^ (a - 1) + 1) := by
      rw [show p - 1 = 2 * j by omega]
      ring
    omega
  have hp8 : p ^ 8 ≡ 1 [MOD 32] := by
    have hmod : p ≡ 27 [MOD 32] := hp32
    have hpow := hmod.pow 8
    change p ^ 8 % 32 = 27 ^ 8 % 32 at hpow
    change p ^ 8 % 32 = 1 % 32
    omega
  have hjMod : j ≡ j % 32 [MOD 32] := by simp [Nat.ModEq]
  have hpMod : p ≡ 2 * (j % 32) + 1 [MOD 32] := by
    rw [hj]
    exact (hjMod.mul_left 2).add_right 1
  have hRes (t s : ℕ) (hb : a - 1 = 8 * t + s) :
      ((j % 32) * (2 * (j % 32) + 1) ^ s + 1) % 32 = 0 := by
    have hPow : p ^ (a - 1) ≡ p ^ s [MOD 32] := by
      rw [hb, pow_add, pow_mul]
      simpa using (hp8.pow t).mul_right (p ^ s)
    have hCong : j * p ^ (a - 1) + 1 ≡ j % 32 * (2 * (j % 32) + 1) ^ s + 1 [MOD 32] :=
      (hjMod.mul (hPow.trans (hpMod.pow s))).add_right 1
    change (j * p ^ (a - 1) + 1) % 32 = ((j % 32) * (2 * (j % 32) + 1) ^ s + 1) % 32 at hCong
    exact hCong.symm.trans (Nat.mod_eq_zero_of_dvd h32)
  let jj : Fin 32 := ⟨j % 32, Nat.mod_lt _ (by decide)⟩
  rcases (show a % 8 = 2 ∨ a % 8 = 6 by omega) with ha2 | ha6
  · have hJ := (mod64_table jj).1 (by simpa [jj] using hRes (a / 8) 1 (by omega))
    change j % 32 = 13 at hJ
    exact Or.inl ⟨ha2, by omega⟩
  · have hJ := (mod64_table jj).2 (by simpa [jj] using hRes (a / 8) 5 (by omega))
    change j % 32 = 29 at hJ
    exact Or.inr ⟨ha6, by omega⟩

/-- Branch `a % 8 = 2` and `p % 64 = 27`, with `59 ≤ p`, at least `21` distinct
odd prime factors of `2 * p ^ a + 1`, and `2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2`. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → 59 ≤ p → 0 < a → a % 8 = 2 → p % 64 = 27 →
    21 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2 →
    ¬ IsTerm (2 * p ^ a)

/-- Branch `a % 8 = 6` and `p % 64 = 59`, with `59 ≤ p`, at least `21` distinct
odd prime factors of `2 * p ^ a + 1`, and `2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2`. -/
def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → 59 ≤ p → 0 < a → a % 8 = 6 → p % 64 = 59 →
    21 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2 →
    ¬ IsTerm (2 * p ^ a)

private lemma no_prime_lt_59 :
    (Finset.Ico 2 59).filter (fun q => q.Prime ∧ q % 32 = 27) = ∅ := by
  decide

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 p a hp ha ha4 hp32 _ hTerm
  have hp59 : 59 ≤ p := by
    by_contra! hlt
    have hmem : p ∈ (Finset.Ico 2 59).filter (fun q => q.Prime ∧ q % 32 = 27) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le, hlt⟩, hp, hp32⟩
    rw [no_prime_lt_59] at hmem
    exact Finset.notMem_empty p hmem
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have h2pa : 2 * p ^ a = 2 * p ^ a := rfl
  have hcop : Nat.Coprime 2 (p ^ a) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by
      have hp2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hd
      have := (Nat.dvd_prime hp).mp hp2
      omega))
  have hPhi_lhs : (2 * p ^ a).totient = (p - 1) * p ^ (a - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul, Nat.totient_prime_pow hp ha, Nat.mul_comm]
  have hEq : 2 * (2 * p ^ a + 1).totient = (p - 1) * p ^ (a - 1) + 2 := by
    have hT := hTerm.2
    rw [hPhi_lhs] at hT
    have hq : (((p - 1) * p ^ (a - 1) : ℕ) : ℚ) / 2 + 1 = ((2 * p ^ a + 1).totient : ℚ) := hT
    have hq' : (((p - 1) * p ^ (a - 1) : ℕ) : ℚ) + 2 = 2 * ((2 * p ^ a + 1).totient : ℚ) := by
      linarith
    exact_mod_cast hq'.symm
  have ha2 : 2 ≤ a := by omega
  have hp_ge_pow : 59 ≤ p ^ (a - 1) := by
    calc 59 ≤ p := hp59
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hlt_m : 4 * (2 * p ^ a + 1).totient < 2 * p ^ a + 1 := by
    have hmul : (p - 1) * p ^ (a - 1) + p ^ (a - 1) = p ^ a := by
      calc (p - 1) * p ^ (a - 1) + p ^ (a - 1) = ((p - 1) + 1) * p ^ (a - 1) := by ring
        _ = p * p ^ (a - 1) := by rw [Nat.sub_add_cancel hp.pos]
        _ = p ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
    omega
  have hm_odd : Odd (2 * p ^ a + 1) := ⟨p ^ a, rfl⟩
  have h21 : 21 ≤ (2 * p ^ a + 1).primeFactors.card := by
    by_contra! hle
    exact hlt_m.not_ge (totient_lower_of_card_le_20 hm_odd (by omega)).le
  have hdvd21 : 2 ^ 21 ∣ (2 * p ^ a + 1).totient :=
    (Nat.pow_dvd_pow 2 h21).trans (two_pow_card_dvd_odd_totient hm_odd)
  have hdvd22 : 2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2 := by
    rw [← hEq, pow_succ']
    exact Nat.mul_dvd_mul_left 2 hdvd21
  rcases mod64_of_dvd hp hp32 ha ha4 hdvd22 with ⟨ha2', hp27⟩ | ⟨ha6, hp59'⟩
  · exact h1 p a hp hp59 ha ha2' hp27 h21 hdvd22 hTerm
  · exact h2 p a hp hp59 ha ha6 hp59' h21 hdvd22 hTerm

end OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1
