import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1.R1.H1.R1.H2.R1
Credit: @peimanbb-dotcom

A proper-divisor certificate leaves two possible primes 7933 * 2^t - 1 below exponent 207.
For all exponents a periodic sieve leaves fifteen classes modulo 180. For an odd donor
exponent e, the order of -r modulo q either gives q dividing r+1 or an odd prime dividing
both e and q-1. In the two exceptional cases those possible divisors are explicit.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1_H2_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma certificate_7933 :
    ∀ t : Fin 207, t.val ≠ 3 → t.val ≠ 7 →
      ∃ d ∈ ([3,5,7,11,19,41,67,101,223,263,691,1049,1361,2801,10979,96059,1152317,5635219,57197401067,69582575269,15497463979171] : List ℕ),
        1 < d ∧ d < 7933 * 2^t.val - 1 ∧ d ∣ 7933 * 2^t.val - 1 := by
  decide

lemma receiver_7933_three_or_seven_or_large {q t : ℕ}
    (hq : q.Prime) (hqeq : 1 + q = 7933 * 2^t) :
    (t = 3 ∧ q = 63463) ∨ (t = 7 ∧ q = 1015423) ∨ 207 ≤ t := by
  by_cases h3 : t = 3
  · subst t
    exact Or.inl ⟨rfl, by norm_num at hqeq; omega⟩
  by_cases h7 : t = 7
  · subst t
    exact Or.inr (Or.inl ⟨rfl, by norm_num at hqeq; omega⟩)
  refine Or.inr (Or.inr ?_)
  by_contra! hsmall
  obtain ⟨d, _, hd1, hdq, hd⟩ := certificate_7933 ⟨t,hsmall⟩ h3 h7
  change d < 7933 * 2^t - 1 at hdq
  change d ∣ 7933 * 2^t - 1 at hd
  have hv : 7933 * 2^t - 1 = q := by omega
  rw [hv] at hd hdq
  rcases hq.eq_one_or_self_of_dvd d hd with h | h <;> omega

/-- An odd prime divisor shared by the exponent and the predecessor of the
modulus accounts for every failure of `q ∣ 1 + r`. -/
lemma odd_power_donor_order {q r e : ℕ} (hq : q.Prime) (he : Odd e)
    (hd : q ∣ 1 + r ^ e) :
    q ∣ 1 + r ∨ ∃ l : ℕ, l.Prime ∧ Odd l ∧ l ∣ e ∧ l ∣ q - 1 := by
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  have hcast : 1 + (r : ZMod q) ^ e = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (1 + r ^ e) q).2 hd
  have hpow : (-(r : ZMod q)) ^ e = 1 := by
    rw [he.neg_pow]
    linear_combination -hcast
  by_cases h : orderOf (-(r : ZMod q)) = 1
  · left
    have hr := orderOf_eq_one_iff.mp h
    apply (ZMod.natCast_eq_zero_iff (1 + r) q).1
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -hr
  · right
    have hne : -(r : ZMod q) ≠ 0 := by
      intro hz
      have he0 : e ≠ 0 := by
        obtain ⟨k, hk⟩ := he
        omega
      simp [hz, zero_pow he0] at hpow
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd h
    have hle := hld.trans (orderOf_dvd_of_pow_eq_one hpow)
    exact ⟨l, hl, he.of_dvd_nat hle, hle,
      hld.trans (ZMod.orderOf_dvd_card_sub_one hne)⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma sieve_180_table : ∀ a : Fin 180,
    a.val ∈ ([3,7,15,27,43,63,67,75,87,103,115,123,135,147,175] : List ℕ) ∨
    ∃ d ∈ ([3,5,7,11,19,41] : List ℕ), 7933 * 2^a.val ≡ 1 [MOD d] := by
  decide

lemma receiver_residue_classes {q t : ℕ} (hq : q.Prime) (ht : 1+q = 7933*2^t) :
    t%180 ∈ ([3,7,15,27,43,63,67,75,87,103,115,123,135,147,175] : List ℕ) := by
  let a : Fin 180 := ⟨t%180, Nat.mod_lt _ (by decide)⟩
  rcases sieve_180_table a with h | ⟨d, hd, h⟩
  · exact h
  · exfalso
    have hD : d ≤ 41 ∧ 1 < d ∧ (2:ℕ)^180 ≡ 1 [MOD d] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : (2:ℕ)^t ≡ 2^a.val [MOD d] := by
      calc
        (2:ℕ)^t = 2^a.val * (2^180)^(t/180) := by
          rw [← pow_mul, ← pow_add]
          exact congrArg ((2:ℕ)^·) (Nat.mod_add_div t 180).symm
        _ ≡ 2^a.val * 1^(t/180) [MOD d] := (hD.2.2.pow _).mul_left _
        _ = _ := by simp
    have hmod : 1+q ≡ 1+0 [MOD d] := by
      rw [ht, add_zero]
      exact (hper.mul_left 7933).trans h
    have hdq := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 hmod)
    have hge : 1 ≤ (2:ℕ)^t := Nat.one_le_two_pow
    rcases hq.eq_one_or_self_of_dvd d hdq with h1 | hq'
    · omega
    · omega
lemma odd_prime_four_factor {l a b c : ℕ} (hl : l.Prime) (ho : Odd l)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : l ∣ 2 * a * b * c) :
    l = a ∨ l = b ∨ l = c := by
  have resolve {s : ℕ} (hs : s.Prime) (h : l ∣ s) : l = s :=
    ((Nat.dvd_prime hs).1 h).resolve_left hl.ne_one
  rcases hl.dvd_mul.mp hd with hab | h
  · rcases hl.dvd_mul.mp hab with ha' | h
    · rcases hl.dvd_mul.mp ha' with ht | h
      · have h2 := resolve Nat.prime_two ht
        subst l
        exact False.elim ((by decide : ¬ Odd (2:ℕ)) ho)
      · exact Or.inl (resolve ha h)
    · exact Or.inr (Or.inl (resolve hb h))
  · exact Or.inr (Or.inr (resolve hc h))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
lemma possible_exponents_63463 {r e : ℕ} (he : Odd e) (hd : 63463 ∣ 1 + r ^ e) :
    63463 ∣ 1 + r ∨ 3 ∣ e ∨ 7 ∣ e ∨ 1511 ∣ e := by
  rcases odd_power_donor_order (by norm_num : Nat.Prime 63463) he hd with h | ⟨l, hl, ho, hle, hlq⟩
  · exact Or.inl h
  · rcases odd_prime_four_factor hl ho (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 7)
      (by norm_num : Nat.Prime 1511) hlq with rfl | rfl | rfl <;> tauto

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
lemma possible_exponents_1015423 {r e : ℕ} (he : Odd e) (hd : 1015423 ∣ 1 + r ^ e) :
    1015423 ∣ 1 + r ∨ 3 ∣ e ∨ 83 ∣ e ∨ 2039 ∣ e := by
  rcases odd_power_donor_order (by norm_num : Nat.Prime 1015423) he hd with h | ⟨l, hl, ho, hle, hlq⟩
  · exact Or.inl h
  · rcases odd_prime_four_factor hl ho (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 83)
      (by norm_num : Nat.Prime 2039) hlq with rfl | rfl | rfl <;> tauto

/-- The receiver 63463 permits only the listed exceptional exponent divisors. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    63463 ∈ n.primeFactors → n.factorization 63463 = 1 →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 63463 ∧ 3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧
      63463 ∣ 1 + r ^ n.factorization r ∧
      (63463 ∣ 1 + r ∨ 3 ∣ n.factorization r ∨ 7 ∣ n.factorization r ∨ 1511 ∣ n.factorization r)) →
    padicValNat 2 n ≤ A

/-- The receiver 1015423 permits a different list of exceptional exponent divisors. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    1015423 ∈ n.primeFactors → n.factorization 1015423 = 1 →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 1015423 ∧ 3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧
      1015423 ∣ 1 + r ^ n.factorization r ∧
      (1015423 ∣ 1 + r ∨ 3 ∣ n.factorization r ∨ 83 ∣ n.factorization r ∨ 2039 ∣ n.factorization r)) →
    padicValNat 2 n ≤ A

/-- All remaining receivers belong to the large filtered family. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q = 1 ∧
      (∃ t : ℕ, 207 ≤ t ∧ t % 180 ∈ ([3,7,15,27,43,63,67,75,87,103,115,123,135,147,175] : List ℕ) ∧ 1 + q = 7933 * 2^t) ∧
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ 3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧
        q ∣ 1 + r ^ n.factorization r ∧ (q ∣ 1+r ∨
          ∃ l : ℕ, l.Prime ∧ Odd l ∧ l ∣ n.factorization r ∧ l ∣ q-1)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1.H2 := by
  rintro ⟨A, f⟩ ⟨B, g⟩ ⟨C, h⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967 h48 hthin h8191 h7933 donor
  obtain ⟨q, hq, hq2, hqe, ⟨t, ht⟩, r, hr, hr2, hrq, he3, he, hd⟩ := donor
  have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases receiver_7933_three_or_seven_or_large hp ht with ⟨_, rfl⟩ | ⟨_,rfl⟩ | hlarge
  · have hex := possible_exponents_63463 he hd
    exact (f n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967 h48 hthin h8191 h7933 hq hqe
      ⟨r, hr, hr2, hrq, he3, he, hd, hex⟩).trans (le_max_left _ _)
  · have hex := possible_exponents_1015423 he hd
    exact (g n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967 h48 hthin h8191 h7933 hq hqe
      ⟨r, hr, hr2, hrq, he3, he, hd, hex⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967 h48 hthin h8191 h7933
      ⟨q, hq, hq2, hqe, ⟨t, hlarge, receiver_residue_classes hp ht, ht⟩,
        r, hr, hr2, hrq, he3, he, hd, odd_power_donor_order hp he hd⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1_H2_R1
