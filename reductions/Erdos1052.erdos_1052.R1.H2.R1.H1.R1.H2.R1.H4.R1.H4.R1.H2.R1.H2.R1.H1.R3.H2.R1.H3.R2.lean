import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1

-- Credit: @UlteriorAI. The unitary balance and uniqueness lemmas are from @adammcarter.
-- The five specified simple primes come from @Kay0k1's reduction of @aroth01's search.

/-!
# Multiplicities of 53 in the shifts of simple primes

Write `a = v₂(n)` and `e = v₅₃(n)`. The index bound excludes 53 from
`2^a + 1`. The shift `211 + 1` contributes one copy of 53 and leaves
an odd sum of valuations at the other shifts. A prime with an odd
contribution is 3 modulo 4 and has exactly one simple predecessor.
If all exterior contributions are one, there are exactly `e - 1`
such primes and their binary contributions give `2 * e + 18 ≤ a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts five_dvd_two_pow_add_one kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The order of 2 modulo 53 forces 13 into the odd index if 53 divides the binary component. -/
private theorem seed_free {a : ℕ}
    (hlarge : 281 < (if 3 ∣ a / 2 then a / 2 / 3 else a / 2).minFac) :
    ¬ 53 ∣ 2 ^ a + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) 53).mpr hd
  push_cast at hz
  have period : (2 : ZMod 53) ^ 52 = 1 := by decide
  have red : (2 : ZMod 53) ^ a = 2 ^ (a % 52) := by
    conv_lhs => rw [← Nat.mod_add_div a 52, pow_add, pow_mul, period, one_pow, mul_one]
  rw [red] at hz
  have test : ∀ r : Fin 52, (2 : ZMod 53) ^ (r : ℕ) + 1 = 0 → (r : ℕ) = 26 := by decide
  have rem := test ⟨a % 52, Nat.mod_lt _ (by decide)⟩ hz
  change a % 52 = 26 at rem
  have hd13 : 13 ∣ (if 3 ∣ a / 2 then a / 2 / 3 else a / 2) := by
    split <;> omega
  have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 13) hd13
  omega

/-- Neither component at an even exponent can supply a prime that is 3 modulo 4. -/
private theorem no_even_power {p x k : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) (he : 2 ∣ k) :
    ¬ p ∣ x ^ k + 1 := by
  rintro hd
  obtain ⟨j, rfl⟩ := he
  let : Fact p.Prime := ⟨hp⟩
  have hh := (ZMod.natCast_eq_zero_iff (x ^ (2 * j) + 1) p).mpr hd
  push_cast at hh
  rw [Nat.mul_comm 2 j, pow_mul] at hh
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hh)) h4

/-- A prime shift with an odd 53-adic valuation cannot have only one factor of 2.
The ordinary odd prime factors of the shift are all 1 modulo 3. -/
private theorem shift_mod_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hodd : Odd ((p + 1).factorization 53))
    (hres : ∀ q ∈ (p + 1).primeFactors, q ≠ 2 → q ≠ 53 → q % 3 = 1) :
    p % 4 = 3 := by
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2 : 2 ∣ p + 1 := by omega
  have ht : 2 ∈ (p + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
  have hf : 53 ∈ (p + 1).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨by decide, (by decide : Nat.Prime 53).dvd_iff_one_le_factorization (by omega) |>.mpr
      (by obtain ⟨k, hk⟩ := hodd; omega), by omega⟩
  by_contra h4
  have v2 : (p + 1).factorization 2 = 1 := by
    have hpos := Nat.prime_two.factorization_pos_of_dvd (by omega) h2
    have hsmall : ¬ 2 ^ 2 ∣ p + 1 := by omega
    have := mt (Nat.prime_two.pow_dvd_iff_le_factorization (n := p + 1) (by omega)).mpr hsmall
    omega
  have prod : ((p + 1 : ℕ) : ZMod 3) =
      ∏ q ∈ (p + 1).primeFactors, (q : ZMod 3) ^ (p + 1).factorization q := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ZMod 3))
        (Nat.prod_primeFactors_pow_factorization (n := p + 1) (by omega))
  have eval : (∏ q ∈ (p + 1).primeFactors, (q : ZMod 3) ^ (p + 1).factorization q) =
      ∏ q ∈ (p + 1).primeFactors,
        ((if q = 2 then (-1 : ZMod 3) else 1) * (if q = 53 then (-1 : ZMod 3) else 1)) := by
    apply Finset.prod_congr rfl
    intro q hq
    by_cases q2 : q = 2
    · subst q
      rw [v2]
      decide
    by_cases q53 : q = 53
    · subst q
      have hf53 : (53 : ZMod 3) = -1 := by decide
      simp [hf53, hodd.neg_one_pow]
    have hr := (ZMod.natCast_eq_natCast_iff' q 1 3).mpr (hres q hq q2 q53)
    simp [q2, q53, hr]
  rw [eval, Finset.prod_mul_distrib] at prod
  simp [ht, hf] at prod
  have hpval : (p : ZMod 3) = 1 :=
    (ZMod.natCast_eq_natCast_iff' p 1 3).mpr hp3
  exact one_ne_zero (hpval.symm.trans prod)


/-- Remove the contribution from 211 in the exact 53-adic balance. Every remaining
odd contribution comes from an internal simple prime with a unique predecessor. -/
private theorem exterior_shifts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (ha : padicValNat 2 n % 4 = 2)
    (h211 : 211 ∣ n)
    (hlarge : 281 < (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3
      else padicValNat 2 n / 2).minFac) :
    let T := n.primeFactors.filter (fun p => p ≠ 211 ∧ 53 ∣ p + 1)
    (∑ p ∈ T, (p + 1).factorization 53) + 1 = n.factorization 53 ∧
      ∀ p ∈ T, Odd ((p + 1).factorization 53) → p % 4 = 3 ∧
        ∃! r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 53 ∧ p ∣ r + 1 := by
  classical
  let T := n.primeFactors.filter (fun p => p ≠ 211 ∧ 53 ∣ p + 1)
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have p53 : Nat.Prime 53 := by decide
  have mz : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p53, hz, hn.2.ne'⟩
  have epos := p53.factorization_pos_of_dvd hn.2.ne' hz
  have fac2 := Nat.factorization_def n Nat.prime_two
  have b := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1 + p ^ n.factorization p).factorization 53 = (p + 1).factorization 53 := by
    by_cases h2 : p = 2
    · subst p
      rw [fac2, Nat.add_comm 1, Nat.factorization_eq_zero_of_not_dvd (seed_free hlarge)]
      exact (Nat.factorization_eq_zero_of_lt (by decide : 2 + 1 < 53)).symm
    by_cases h53 : p = 53
    · subst p
      have nd : ¬ 53 ∣ 1 + 53 ^ n.factorization 53 := by
        intro hd
        have divpow := dvd_pow_self 53 (Nat.ne_of_gt epos)
        have bad : 53 ∣ 1 := (Nat.dvd_add_left divpow).mp hd
        exact (by decide : ¬ 53 ∣ 1) bad
      rw [Nat.factorization_eq_zero_of_not_dvd nd]
      exact (Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 53 ∣ 53 + 1)).symm
    rw [hs p hp h2 h53, pow_one, Nat.add_comm]
  have total : ∑ p ∈ n.primeFactors, (p + 1).factorization 53 = n.factorization 53 := calc
    _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 53 := by
      rw [Nat.factorization_prod_apply (fun _ _ => by omega)]
      exact Finset.sum_congr rfl fun p hp => (hterm p hp).symm
    _ = _ := by
      rw [b, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_lt (by decide : 2 < 53), zero_add]
  have m211 : 211 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h211, hn.2.ne'⟩
  constructor
  · change (∑ p ∈ T, (p + 1).factorization 53) + 1 = _
    have hT : T = (n.primeFactors.erase 211).filter (fun p => 53 ∣ p + 1) := by
      ext p
      simp [T, and_assoc, and_left_comm, and_comm]
    have flat : (∑ p ∈ T, (p + 1).factorization 53) =
        ∑ p ∈ n.primeFactors.erase 211, (p + 1).factorization 53 := by
      rw [hT, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hd : 53 ∣ p + 1
      · simp [hd]
      · simp [hd, Nat.factorization_eq_zero_of_not_dvd hd]
    have v211 : (211 + 1 : ℕ).factorization 53 = 1 := by
      apply le_antisymm
      · have h := mt (p53.pow_dvd_iff_le_factorization (by decide : 211 + 1 ≠ 0)).mpr
          (by decide : ¬ 53 ^ 2 ∣ 211 + 1)
        omega
      · exact (p53.dvd_iff_one_le_factorization (by decide)).mp (by decide)
    have splitSum := Finset.sum_erase_add n.primeFactors (fun p => (p + 1).factorization 53) m211
    simpa only [← flat, v211, total] using splitSum
  · intro p hp hodd
    obtain ⟨hpn, -, hd53⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hpn
    have p2 : p ≠ 2 := by rintro rfl; norm_num at hd53
    have p3 : p ≠ 3 := by rintro rfl; norm_num at hd53
    have p5 : p ≠ 5 := by rintro rfl; norm_num at hd53
    have pz : p ≠ 53 := by rintro rfl; norm_num at hd53
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
    have memP {r : ℕ} : r ∈ P ↔ r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 53 := by
      simp [P, and_comm, and_left_comm, and_assoc]
    have hpP := memP.mpr ⟨hpn, p2, pz⟩
    obtain ⟨hP, E⟩ := kernel_balance_one hn mz (by decide) hs
    change (∀ r ∈ P, Nat.Prime r ∧ r ≠ 2) at hP
    rw [fac2] at E
    obtain ⟨down, seed, uniqueShift, noShift, -⟩ :=
      facts hP (prime_dvd_prime_pow (e := n.factorization 53) p53) E
    have h5b := five_dvd_two_pow_add_one ha
    have h5 := seed 5 (by decide) (by decide) (by decide) h5b
    have forbid5 := noShift 5 (by decide) (by decide) (by decide) h5b
    have forbid3 (r : ℕ) (hr : r ∈ P) (hr5 : r ≠ 5) : ¬ 3 ∣ r + 1 :=
      fun hd => hr5 (uniqueShift 3 Nat.prime_three (by decide) (by decide) r hr 5 h5 hd (by decide))
    have res (r : ℕ) (hr : r ∈ P) (hr3 : r ≠ 3) (hr5 : r ≠ 5) : r % 3 = 1 := by
      have nr : ¬ 3 ∣ r := fun hd =>
        hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP r hr).1).mp hd).symm
      have ns := forbid3 r hr hr5
      omega
    have p4 : p % 4 = 3 := by
      apply shift_mod_four pp p2 (res p hpP p3 p5) hodd
      intro q hq q2 q53
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqP := down q hqprime q2 (by simpa using q53) p hpP hqd
      exact res q hqP (fun h => forbid3 p hpP p5 (h ▸ hqd))
        (fun h => forbid5 p hpP (h ▸ hqd))
    refine ⟨p4, ?_⟩
    have divis : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
      rw [b]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpn) 2
    obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp divis
    have r2 : r ≠ 2 := by
      rintro rfl
      rw [fac2, Nat.add_comm] at hd
      exact no_even_power pp p4 (by omega : 2 ∣ padicValNat 2 n) hd
    have r53 : r ≠ 53 := by
      rintro rfl
      rw [Nat.add_comm] at hd
      exact no_even_power pp p4 (by omega : 2 ∣ n.factorization 53) hd
    rw [hs r hr r2 r53, pow_one, Nat.add_comm] at hd
    refine ⟨r, ⟨hr, r2, r53, hd⟩, ?_⟩
    rintro s ⟨hsm, hs2, hs53, hsd⟩
    exact uniqueShift p pp p2 (by simpa using pz) s (memP.mpr ⟨hsm, hs2, hs53⟩)
      r (memP.mpr ⟨hr, r2, r53⟩) hsd hd



/-- If each 53-shift has valuation one, its initial prime costs at least two factors
of 2. Count these together with the fixed prime factors of n. -/
private theorem binary_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (ha : padicValNat 2 n % 4 = 2)
    (core : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (T : Finset ℕ) (hT : T = n.primeFactors.filter (fun p => p ≠ 211 ∧ 53 ∣ p + 1))
    (hc : T.card + 1 = n.factorization 53) (h4 : ∀ p ∈ T, p % 4 = 3) :
    2 * n.factorization 53 + 18 ≤ padicValNat 2 n := by
  classical
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  let C : Finset ℕ := {3, 5, 7, 13, 53, 127, 211, 421}
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have b := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have component {p : ℕ} (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← b]
    exact Finset.dvd_prod_of_mem _ hp
  have m2 := mem Nat.prime_two (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  have h5b := five_dvd_two_pow_add_one ha
  have hb2 := component m2
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at hb2
  have m5 := mem (p := 5) (by decide) ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (h5b.trans hb2))
  have hb5 := component m5
  rw [hs 5 m5 (by decide) (by decide), pow_one] at hb5
  have m3 := mem Nat.prime_three ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
    ((by decide : 3 ∣ 1 + 5).trans hb5))
  have m53 := mem (p := 53) (by decide) hz
  have coreMem {p : ℕ} (hp : p.Prime) (hc : p ∈ ({7, 13, 127, 211, 421} : Finset ℕ)) :
      p ∈ n.primeFactors := mem hp (core p hc)
  have m7 := coreMem (p := 7) (by norm_num) (by decide)
  have m13 := coreMem (p := 13) (by norm_num) (by decide)
  have m127 := coreMem (p := 127) (by norm_num) (by decide)
  have m211 := coreMem (p := 211) (by norm_num) (by decide)
  have m421 := coreMem (p := 421) (by norm_num) (by decide)
  have csub : C ⊆ n.primeFactors := by
    intro p hp
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have basic {p k : ℕ} (hm : p ∈ n.primeFactors) (p2 : p ≠ 2) (p53 : p ≠ 53)
      (hd : 2 ^ k ∣ 1 + p) : k ≤ w p := by
    dsimp [w]
    rw [hs p hm p2 p53, pow_one]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
  have v3 := basic m3 (by decide) (by decide) (by decide : 2 ^ 2 ∣ 1 + 3)
  have v5 := basic m5 (by decide) (by decide) (by decide : 2 ^ 1 ∣ 1 + 5)
  have v7 := basic m7 (by decide) (by decide) (by decide : 2 ^ 3 ∣ 1 + 7)
  have v13 := basic m13 (by decide) (by decide) (by decide : 2 ^ 1 ∣ 1 + 13)
  have v127 := basic m127 (by decide) (by decide) (by decide : 2 ^ 7 ∣ 1 + 127)
  have v211 := basic m211 (by decide) (by decide) (by decide : 2 ^ 2 ∣ 1 + 211)
  have v421 := basic m421 (by decide) (by decide) (by decide : 2 ^ 1 ∣ 1 + 421)
  have v53 : 1 ≤ w 53 := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization (by positivity : 1 + 53 ^ n.factorization 53 ≠ 0)).mp
    have oddPower : Odd (53 ^ n.factorization 53) := (by decide : Odd (53 : ℕ)).pow
    simpa [Nat.add_comm] using even_iff_two_dvd.mp oddPower.add_one
  have cost : 18 ≤ ∑ p ∈ C, w p := by
    norm_num [C, Finset.sum_insert]
    omega
  have htmem {p : ℕ} (hp : p ∈ T) : p ∈ n.primeFactors ∧ p ≠ 211 ∧ 53 ∣ p + 1 :=
    Finset.mem_filter.mp (hT ▸ hp)
  have disj : Disjoint T C := by
    apply Finset.disjoint_left.mpr
    intro p hp hcp
    obtain ⟨_, hn211, hd⟩ := htmem hp
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hcp
    omega
  have outsideCost : T.card * 2 ≤ ∑ p ∈ T, w p := by
    have lower (p : ℕ) (hp : p ∈ T) : 2 ≤ w p := by
      have rem := h4 p hp
      exact basic (htmem hp).1 (by omega) (by omega) (by omega)
    simpa using Finset.sum_le_sum lower
  have sub : T ∪ C ⊆ n.primeFactors := Finset.union_subset (fun _ hp => (htmem hp).1) csub
  have bound : (∑ p ∈ T ∪ C, w p) ≤ ∑ p ∈ n.primeFactors, w p :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union disj] at bound
  have total : ∑ p ∈ n.primeFactors, w p = padicValNat 2 n + 1 := calc
    _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 :=
      (Nat.factorization_prod_apply (fun _ _ => by omega)).symm
    _ = _ := by
      rw [b, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two, Nat.add_comm]
  omega


/-- At least one exterior shift contains a square of 53. Some exterior shift has
odd valuation and comes from a prime with a unique simple predecessor. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) →
    let a := padicValNat 2 n
    let q := (if 3 ∣ a / 2 then a / 2 / 3 else a / 2).minFac
    281 < q → (q % 8 = 1 ∨ q % 8 = 3) →
    let T := n.primeFactors.filter (fun p => p ≠ 211 ∧ 53 ∣ p + 1)
    (∃ t ∈ T, 53 ^ 2 ∣ t + 1) →
    (∃ p ∈ T, Odd ((p + 1).factorization 53) ∧ p % 4 = 3 ∧
      ∃! r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 53 ∧ p ∣ r + 1) → q ≤ B

/-- The exterior shifts each supply one copy of 53. Their exact count, unique
predecessors and combined lower bound on the binary exponent are imposed. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) →
    let a := padicValNat 2 n
    let q := (if 3 ∣ a / 2 then a / 2 / 3 else a / 2).minFac
    281 < q → (q % 8 = 1 ∨ q % 8 = 3) →
    let T := n.primeFactors.filter (fun p => p ≠ 211 ∧ 53 ∣ p + 1)
    T.card + 1 = n.factorization 53 → 2 * n.factorization 53 + 18 ≤ a →
    (∀ p ∈ T, (p + 1).factorization 53 = 1 ∧ p % 4 = 3 ∧
      ∃! r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 53 ∧ p ∣ r + 1) → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1.H3 := by
  rintro ⟨B₁, high⟩ ⟨B₂, single⟩
  refine ⟨max B₁ B₂, fun n hn hS he h20 h28 ha core hlarge hrem => ?_⟩
  let T := n.primeFactors.filter (fun p => p ≠ 211 ∧ 53 ∣ p + 1)
  obtain ⟨sum53, shape⟩ := exterior_shifts hn hS he ha (core 211 (by decide)) hlarge
  change (∑ p ∈ T, (p + 1).factorization 53) + 1 = n.factorization 53 at sum53
  have hprime : Nat.Prime 53 := by decide
  by_cases heavy : ∃ p ∈ T, 53 ^ 2 ∣ p + 1
  · have uneven : ∃ p ∈ T, Odd ((p + 1).factorization 53) := by
      by_contra! allEven
      have evenSum : 2 ∣ ∑ p ∈ T, (p + 1).factorization 53 := by
        apply Finset.dvd_sum
        intro p hp
        have h := allEven p hp
        rw [Nat.odd_iff] at h
        omega
      omega
    obtain ⟨p, hp, ho⟩ := uneven
    exact (high n hn hS he h20 h28 ha core hlarge hrem heavy
      ⟨p, hp, ho, shape p hp ho⟩).trans (le_max_left _ _)
  · have one (p : ℕ) (hp : p ∈ T) : (p + 1).factorization 53 = 1 := by
      have hd := (Finset.mem_filter.mp hp).2.2
      have pos := hprime.factorization_pos_of_dvd (by omega) hd
      have lt : ¬ 2 ≤ (p + 1).factorization 53 := fun h => heavy
        ⟨p, hp, (hprime.pow_dvd_iff_le_factorization (by omega)).mpr h⟩
      omega
    have count : T.card + 1 = n.factorization 53 := by
      have same := Finset.sum_congr (s₁ := T) (s₂ := T) (g := fun _ => (1 : ℕ)) rfl one
      simpa only [same, Finset.sum_const, smul_eq_mul, mul_one] using sum53
    have internal (p : ℕ) (hp : p ∈ T) := shape p hp (by rw [one p hp]; decide)
    have budget := binary_budget hn hS he ha core T rfl count (fun p hp => (internal p hp).1)
    exact (single n hn hS he h20 h28 ha core hlarge hrem count budget
      (fun p hp => ⟨one p hp, internal p hp⟩)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R2

