import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1

/-!
The exponent away from the binary part is written as t. Among its unmarked
prime powers outside residue class 1 modulo 3, the power of 3 and the
prime powers in class 2 can be bounded independently. The latter only
require primes that do not divide the binary seed. For binary valuations
4 and 6 the entire 3-part is 1: otherwise the seed forces 193 or 769
into n, contradicting the given list of small primes.

Both bounds may use a strict reciprocal-sum constraint on the remaining
simple primes. The product identity used to derive that constraint comes
from the owner's Claude Code draft. The separation of prime powers and
its proofs were developed with Codex. The modular obstructions 193 and
769 have also been used in other branches of this problem.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

namespace OffSeedAbundancy

theorem abundancy (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (big : ∀ q ∈ S, 2100 ≤ q)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n)
    (h607 : 607 ∣ n) (ha : 1 ≤ padicValNat 2 n) :
    (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ n.factorization z)) *
      ∏ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (1 + 1 / (p : ℚ)) =
      4196191 / 4194304 := by
  classical
  have n0 : n ≠ 0 := hn.2.ne'
  have simple (x : ℕ) (hx : x.Prime) (x2 : x ≠ 2) (xS : x ∉ S) (hd : x ∣ n) :
      n.factorization x = 1 := by
    have nsq : ¬ x ^ 2 ∣ n := fun sq => xS ((hS x).mpr ⟨hx, x2, sq⟩)
    have lo1 := hx.factorization_pos_of_dvd n0 hd
    have hi : ¬ 2 ≤ n.factorization x := fun le =>
      nsq ((hx.pow_dvd_iff_le_factorization n0).mpr le)
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
  have small (x : ℕ) (hx : x < 2100) : x ∉ S := fun xm => absurd hx (not_lt.mpr (big x xm))
  have n2 : 2 ∣ n := dvd_of_one_le_padicValNat ha
  let g : ℕ → ℚ := fun p => 1 + 1 / (p : ℚ) ^ n.factorization p
  have total : ∏ p ∈ n.primeFactors, g p = 2 := by
    have prod := prod_eq_two_mul hn
    have self : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self n0
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    have eq : ∀ p ∈ n.primeFactors, g p = ((1 + p ^ n.factorization p : ℕ) : ℚ) /
        ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have pz : ((p : ℚ) ^ n.factorization p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast pp.ne_zero)
      show 1 + 1 / (p : ℚ) ^ n.factorization p = _
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl eq, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      prod, self]
    have nq : (n : ℚ) ≠ 0 := by exact_mod_cast n0
    push_cast
    field_simp
  have K : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h19, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h31, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h223, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h607, n0⟩
  have SS : S ⊆ n.primeFactors := by
    intro x hx
    obtain ⟨xp, -, xsq⟩ := (hS x).mp hx
    exact Nat.mem_primeFactors.mpr ⟨xp, (dvd_pow_self x two_ne_zero).trans xsq, n0⟩
  have T : insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S) ⊆ n.primeFactors :=
    Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, n2, n0⟩) (Finset.union_subset K SS)
  have disj : Disjoint ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) S := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact small _ (by norm_num)
  have two_notin : (2 : ℕ) ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ∪ S := by
    rw [Finset.mem_union, not_or]
    exact ⟨by decide, small 2 (by norm_num)⟩
  rw [← Finset.prod_sdiff T, Finset.prod_insert two_notin, Finset.prod_union disj] at total
  have rest : ∏ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), g p =
      ∏ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, not_or, not_or] at hp
    obtain ⟨pm, p2, -, pS⟩ := hp
    show 1 + 1 / (p : ℚ) ^ n.factorization p = 1 + 1 / (p : ℚ)
    rw [simple p (Nat.prime_of_mem_primeFactors pm) p2 pS (Nat.dvd_of_mem_primeFactors pm), pow_one]
  have f3 := simple 3 Nat.prime_three (by decide) (small 3 (by norm_num)) h3
  have f5 := simple 5 (by norm_num) (by decide) (small 5 (by norm_num)) h5
  have f7 := simple 7 (by norm_num) (by decide) (small 7 (by norm_num)) h7
  have f19 := simple 19 (by norm_num) (by decide) (small 19 (by norm_num)) h19
  have f31 := simple 31 (by norm_num) (by decide) (small 31 (by norm_num)) h31
  have f223 := simple 223 (by norm_num) (by decide) (small 223 (by norm_num)) h223
  have f607 := simple 607 (by norm_num) (by decide) (small 607 (by norm_num)) h607
  have cK : ∏ x ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), g x = 8388608 / 4196191 := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    simp only [g, f3, f5, f7, f19, f31, f223, f607, pow_one]
    norm_num
  have g2 : g 2 = 1 + 1 / (2 : ℚ) ^ padicValNat 2 n := by
    show 1 + 1 / ((2 : ℕ) : ℚ) ^ n.factorization 2 = _
    rw [Nat.factorization_def n Nat.prime_two]
    norm_num
  rw [rest, cK, g2] at total
  have gS : ∏ z ∈ S, g z = ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ n.factorization z) := rfl
  rw [gS] at total
  linear_combination (4196191 / 8388608 : ℚ) * total

end OffSeedAbundancy


theorem reciprocal_product (P : Finset ℕ) :
    1 + ∑ q ∈ P, (1 : ℚ) / q ≤ ∏ q ∈ P, (1 + (1 : ℚ) / q) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hsum : 0 ≤ ∑ q ∈ P, (1 : ℚ) / q :=
      Finset.sum_nonneg fun q _ => by positivity
    have hx' : 0 ≤ (1 : ℚ) / x := by positivity
    calc
      _ ≤ (1 + 1 / (x : ℚ)) * (1 + ∑ q ∈ P, (1 : ℚ) / q) := by nlinarith [mul_nonneg hx' hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

theorem reciprocal_bound (a : ℕ) (S P : Finset ℕ) (e : ℕ → ℕ)
    (budget : (1 + 1 / (2 : ℚ)^a) * (∏ z ∈ S, (1 + 1 / (z : ℚ)^e z)) *
      (∏ q ∈ P, (1 + 1 / (q : ℚ))) = 4196191 / 4194304) :
    (∑ q ∈ P, (1 : ℚ) / q) < 1887 / 4194304 := by
  have hS : (1 : ℚ) ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)^e z) :=
    Finset.one_le_prod fun z _ => le_add_of_nonneg_right (by positivity)
  have hP : (1 : ℚ) ≤ ∏ q ∈ P, (1 + 1 / (q : ℚ)) :=
    Finset.one_le_prod fun q _ => le_add_of_nonneg_right (by positivity)
  have hseed : (1 : ℚ) < 1 + 1 / (2 : ℚ)^a := lt_add_of_pos_right _ (by positivity)
  have hextra : (1 : ℚ) < (1 + 1 / (2 : ℚ)^a) * ∏ z ∈ S, (1 + 1 / (z : ℚ)^e z) := by
    calc 1 < 1 + 1 / (2 : ℚ)^a := hseed
         _ ≤ _ := le_mul_of_one_le_right (le_trans zero_le_one hseed.le) hS
  have hlt := mul_lt_mul_of_pos_right hextra (lt_of_lt_of_le zero_lt_one hP)
  rw [one_mul, budget] at hlt
  linarith [reciprocal_product P]

theorem seed_factor {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = padicValNat 2 n) (hpos : 0 < a) :
    2^a + 1 ∣ 2*n := by
  have eqn : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans ha.symm
  have two : 2 ∈ n.primeFactors := by
    by_contra h
    have hz : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h
    omega
  have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) two
  rwa [eqn, Nat.add_comm 1, prod_eq_two_mul hn] at h

theorem third_exclusion {n a t k ℓ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = padicValNat 2 n) (hpos : 0 < a) (h : a = k * t) (ho : Odd t)
    (hl : ℓ.Prime) (hl2 : ¬ ℓ ∣ 2) (hln : ¬ ℓ ∣ n) (cert : ℓ ∣ 2^(k*3)+1) : ¬ 3 ∣ t := by
  rintro ⟨v, hv⟩
  have hvodd : Odd v := (Nat.odd_mul.mp (hv ▸ ho)).2
  have han : a = (k*3)*v := by rw [h,hv]; ring
  have hd : 2^(k*3)+1 ∣ 2^a+1 := by
    rw [han, pow_mul 2 (k * 3) v]
    simpa only [one_pow] using hvodd.nat_add_dvd_pow_add_pow (2^(k*3)) 1
  exact (hl.dvd_mul.mp (cert.trans (hd.trans (seed_factor hn ha hpos)))).elim hl2 hln

theorem split_unmarked (t M : ℕ) :
    (∏ q ∈ (t.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ q ∣ M))).filter
      (fun q => q % 3 ≠ 1), q ^ t.factorization q) ≤
    3 ^ t.factorization 3 *
    ∏ q ∈ t.primeFactors.filter (fun q => q % 3 = 2 ∧ ¬ q ∣ M), q ^ t.factorization q := by
  classical
  let A := (t.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ q ∣ M))).filter (fun q => q % 3 ≠ 1)
  let B := t.primeFactors.filter (fun q => q % 3 = 2 ∧ ¬ q ∣ M)
  change (∏ q ∈ A, q ^ t.factorization q) ≤ 3 ^ t.factorization 3 * ∏ q ∈ B, q ^ t.factorization q
  have supports : A.erase 3 = B := by
    ext q
    simp only [A,B,Finset.mem_erase,Finset.mem_filter]
    constructor
    · rintro ⟨hne, ⟨hq, hnot⟩, h1⟩
      have h0 : q % 3 ≠ 0 := by
        intro hz
        have hdiv := Nat.dvd_of_mod_eq_zero hz
        rcases (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hdiv with h' | h' <;> omega
      have h2 : q % 3 = 2 := by omega
      exact ⟨hq,h2,fun hm => hnot ⟨h2,hm⟩⟩
    · rintro ⟨hq,h2,hm⟩
      exact ⟨by omega, ⟨hq,fun h' => hm h'.2⟩,by omega⟩
  by_cases hm : 3 ∈ A
  · rw [← supports, Finset.mul_prod_erase A (fun q => q ^ t.factorization q) hm]
  · rw [Finset.erase_eq_of_notMem hm] at supports
    rw [supports]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem offseed_193 : 193 ∣ (2:ℕ) ^ (16*3) + 1 := by norm_num
theorem offseed_769 : 769 ∣ (2:ℕ) ^ (64*3) + 1 := by norm_num
theorem offseed_prime193 : Nat.Prime 193 := by norm_num
theorem offseed_prime769 : Nat.Prime 769 := by norm_num
theorem offseed_no193 : 193 ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ) := by decide
theorem offseed_no769 : 769 ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ) := by decide

theorem bound_three_primary {n a r V : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = padicValNat 2 n) (hpos : 0 < a) (rank : padicValNat 2 a = r)
    (hn193 : ¬193 ∣ n) (hn769 : ¬769 ∣ n)
    (hsmall : r ≠ 4 → r ≠ 6 → 3 ∣ a / 2^r → 3^(a / 2^r).factorization 3 ≤ V) :
    3^(a / 2^r).factorization 3 ≤ V+1 := by
  let t := a / 2^r
  have hr : a.factorization 2 = r := (Nat.factorization_def a Nat.prime_two).trans rank
  have hat : 2^r * t = a := by
    simpa only [t, ← hr] using Nat.ordProj_mul_ordCompl_eq_self a 2
  have hodd : Odd t := by
    apply Nat.odd_iff.mpr
    have hd : ¬ 2 ∣ t := by
      simpa only [t, ← hr] using Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
    omega
  show 3^t.factorization 3 ≤ V+1
  by_cases ht : 3 ∣ t
  · have h4 : r ≠ 4 := by
      intro he
      have hfixed := hat
      rw [he] at hfixed
      exact third_exclusion hn ha hpos hfixed.symm hodd offseed_prime193
        (by decide) hn193 offseed_193 ht
    have h6 : r ≠ 6 := by
      intro he
      have hfixed := hat
      rw [he] at hfixed
      exact third_exclusion hn ha hpos hfixed.symm hodd offseed_prime769
        (by decide) hn769 offseed_769 ht
    exact (hsmall h4 h6 ht).trans (by omega)
  · rw [Nat.factorization_eq_zero_of_not_dvd ht, pow_zero]
    omega

/-- Bound on the power of 3 in the binary exponent after removing its 2-part. -/
def H1 : Prop :=
  ∀ z r p : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
    (∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c) →
    (∑ q ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (1 : ℚ) / q) <
      1887 / 4194304 →
    r ≠ 4 → r ≠ 6 → 3 ∣ a / 2 ^ r → 3 ^ (a / 2 ^ r).factorization 3 ≤ U

/-- Bound on the remaining unmarked prime powers in class 2 modulo 3. -/
def H2 : Prop :=
  ∀ z r p : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
    (∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c) →
    (∑ q ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (1 : ℚ) / q) <
      1887 / 4194304 →
    let t := a / 2 ^ r
    (∏ q ∈ t.primeFactors.filter (fun q => q % 3 = 2 ∧ ¬ q ∣ 2 ^ a + 1),
       q ^ t.factorization q) ≤ U

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 z r p
  obtain ⟨V,hV⟩ := h1 z r p
  obtain ⟨W,hW⟩ := h2 z r p
  refine ⟨(V+1)*W, ?_⟩
  intro n hn a S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf miss supply sup3 sup5 sup7 sup19 bal src
  have big : ∀ q ∈ S, 2100 ≤ q := fun w hw => zlo.trans (zm w hw)
  have budget := OffSeedAbundancy.abundancy n hn S hS big h3 h5 h7 h19 h31 h223 h607 (le_trans (by decide : 1 ≤ 48) age)
  have cap := reciprocal_bound a S _ (fun b => n.factorization b) budget
  have hsmall := hV n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf miss supply sup3 sup5 sup7 sup19 bal src cap
  have hw := hW n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf miss supply sup3 sup5 sup7 sup19 bal src cap
  let t := a / 2^r
  have hpos : 0 < a := lt_of_lt_of_le (by decide : 0 < 48) age
  have h3part := bound_three_primary hn rfl hpos rank
    (fun h => offseed_no193 (excl 193 offseed_prime193 h (by decide)))
    (fun h => offseed_no769 (excl 769 offseed_prime769 h (by decide))) hsmall
  exact (split_unmarked t (2^a+1)).trans (Nat.mul_le_mul h3part hw)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
