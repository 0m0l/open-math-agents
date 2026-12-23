import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H2_R1

/-! Split the repeated-three branch by whether its exponent is two. At
exponent two, an odd power of five uses the remaining three-adic supply,
and an even power of five forces an additional donor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H2_R1_H1_R1

-- Prime-factor argument by @adammcarter in PR #1834.
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩



theorem seedModNine {a : ℕ} (ha : Odd a) (h3 : a % 3 = 2) :
    (2^a+1) % 9 = 6 := by
  have hmod2 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 6)).trans (Nat.odd_iff.mp ha)
  have hmod3 := (Nat.mod_mod_of_dvd a (by decide : 3 ∣ 6)).trans h3
  have low := Nat.mod_lt a (by decide : 0 < 6)
  have h6 : a % 6 = 5 := by omega
  have eqA : a = 6 * (a/6) + 5 := by omega
  have period : 2^(6*(a/6)) % 9 = 1 := by
    have pow_period := (by decide : (2 : ℕ)^6 ≡ 1 [MOD 9]).pow (a/6)
    rw [pow_mul]
    simpa only [Nat.ModEq, one_pow, show (1 : ℕ) % 9 = 1 by decide] using pow_period
  conv_lhs => rw [eqA, pow_add]
  rw [Nat.add_mod, Nat.mul_mod, period] <;> decide

theorem quotientModThree {a : ℕ} (ha : Odd a) (h3 : a % 3 = 2) :
    ((2^a+1)/3) % 3 = 2 := by
  rw [← Nat.mod_mul_right_div_self (2^a+1) 3 3]
  change ((2^a+1)%9)/3 = 2
  rw [seedModNine ha h3]

theorem seedPrime {a : ℕ} (ha : Odd a) (h3 : a % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q≠3 ∧ q % 3 = 2 ∧
      q ∣ (2^a+1)/3 ∧ q ∣ 2^a+1 := by
  obtain ⟨q, prime, divides, residue⟩ := exists_prime_mod3 _ (quotientModThree ha h3)
  have hdis : 3 ∣ 2^a+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h := (Nat.mod_mod_of_dvd (2^a+1) (by decide : 3 ∣ 9)).symm
    rw [seedModNine ha h3] at h
    exact h
  have hseed := divides.trans (Nat.div_dvd_of_dvd hdis)
  have a0 : a ≠ 0 := by have := Nat.odd_iff.mp ha; omega
  have not2 : q ≠ 2 := by
    rintro rfl
    have two : 2 ∣ 2^a := dvd_pow_self 2 a0
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right two).mpr hseed)
  exact ⟨q, prime, not2, by omega, residue, divides, hseed⟩

theorem notFive {a : ℕ} (ha : Odd a) : ¬ 5 ∣ 2^a+1 := by
  intro hd
  have neg : (2 : ZMod 5)^a = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (2^a+1) 5).mpr hd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at z
    exact eq_neg_of_add_eq_zero_left z
  have square := congrArg (fun v : ZMod 5 => v^2) neg
  change ((2 : ZMod 5)^a)^2 = (-1 : ZMod 5)^2 at square
  rw [← pow_mul, Nat.mul_comm a 2, pow_mul, show (2 : ZMod 5)^2 = -1 by decide,
    ha.neg_one_pow] at square
  exact (by decide : (-1 : ZMod 5) ≠ (-1)^2) square

theorem seedPrimeOtherThanFive {a : ℕ} (ha : Odd a) (h3 : a % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q % 3 = 2 ∧
      q ∣ (2^a+1)/3 ∧ q ∣ 2^a+1 := by
  obtain ⟨q, prime, ne2, ne3, residue, quotient, seed⟩ := seedPrime ha h3
  exact ⟨q, prime, ne2, ne3, fun h => notFive ha (h ▸ seed), residue, quotient, seed⟩

open Finset

private theorem valuation_odd_add_one {p b e : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (hit : p ∣ b+1) (odd : Odd e) :
    (b^e + 1).factorization p = (b+1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨pp⟩
  have unit : ¬p ∣ b := fun hb => pp.not_dvd_one ((Nat.dvd_add_iff_right hb).mpr hit)
  have v := padicValNat.pow_add_pow (pp.odd_of_ne_two p2) hit unit odd
  simpa only [one_pow, ← Nat.factorization_def _ pp] using v

private theorem twice_prime_valuation {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) :
    (2*p).factorization p = 1 := by
  have no : ¬p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  rw [Nat.factorization_mul (by decide) pp.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no, pp.factorization_self, zero_add]

theorem odd_binary_three_valuation {a : ℕ} (ha : Odd a) :
    (2^a+1).factorization 3 = 1 + a.factorization 3 := by
  simpa only [show (2+1 : ℕ).factorization 3 = 1 from Nat.prime_three.factorization_self] using
    valuation_odd_add_one Nat.prime_three (by decide) (show 3 ∣ 2+1 by decide) ha

theorem odd_five_three_valuation {f : ℕ} (hf : Odd f) :
    (5^f+1).factorization 3 = 1 + f.factorization 3 := by
  simpa only [show (5+1 : ℕ).factorization 3 = 1 from twice_prime_valuation Nat.prime_three (by decide)] using
    valuation_odd_add_one Nat.prime_three (by decide) (show 3 ∣ 5+1 by decide) hf

theorem repeated_three_five_valuation {e : ℕ} (he : e % 4 = 2) :
    (3^e+1).factorization 5 = 1 + e.factorization 5 := by
  let b := e/2
  have split : e = 2*b := by dsimp only [b]; omega
  have bo : Odd b := ⟨e/4, by dsimp only [b]; omega⟩
  have eh : e.factorization 5 = b.factorization 5 := by
    rw [split, Nat.factorization_mul (by decide) bo.pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2), zero_add]
  have v := valuation_odd_add_one Nat.prime_five (by decide) (show 5 ∣ 9+1 by decide) bo
  calc
    (3^e+1).factorization 5 = (9^b+1).factorization 5 := by
      rw [split, pow_mul, show (3 : ℕ)^2 = 9 by decide]
    _ = 1 + b.factorization 5 := by
      simpa only [show (9+1 : ℕ).factorization 5 = 1 from twice_prime_valuation Nat.prime_five (by decide)] using v
    _ = 1 + e.factorization 5 := by rw [eh]

/-- Valuations at an odd prime split between the binary seed and the odd donor factors. -/
theorem odd_ledger {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (p2 : p ≠ 2) (two : 2 ∈ n.primeFactors) :
    n.factorization p = (1+2^n.factorization 2).factorization p +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization p := by
  let F := fun q : ℕ => 1+q^n.factorization q
  have eq := congrArg (fun k : ℕ => k.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  have no : ¬p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  change (∏ q ∈ n.primeFactors, F q).factorization p = (2*n).factorization p at eq
  rw [Nat.factorization_prod_apply (fun q _ => by dsimp only [F]; positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no, zero_add] at eq
  rw [← eq, ← Finset.sum_erase_add _ _ two, add_comm]

/-- Saturating the binary contribution forbids any other prime from supplying a factor of three. -/
theorem saturated_three_ledger {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ho : Odd (n.factorization 2)) (sat : n.factorization 3 = 1 + (n.factorization 2).factorization 3)
    (hq : q ∈ n.primeFactors.erase 2) : ¬3 ∣ 1+q^n.factorization q := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ho.pos.ne', hn.2.ne'⟩
  have eq := odd_ledger hn Nat.prime_three (by decide) two
  rw [Nat.add_comm 1, odd_binary_three_valuation ho, sat] at eq
  have top : (1+q^n.factorization q).factorization 3 ≤
      ∑ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r).factorization 3 :=
    Finset.single_le_sum (f := fun r => (1+r^n.factorization r).factorization 3)
      (fun _ _ => Nat.zero_le _) hq
  intro d
  have pos := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp d
  omega

/-- In the repeated-three branch the supply from 3 alone bounds the required power of 5.
If the power of 5 is odd, its reverse supply adds one full unit to the lower bound for 3. -/
theorem paired_lower_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) (he : n.factorization 3 % 4 = 2)
    (five : 5 ∣ n) :
    1 + (n.factorization 3).factorization 5 ≤ n.factorization 5 ∧
    (Odd (n.factorization 5) →
      2 + (n.factorization 2).factorization 3 + (n.factorization 5).factorization 3 ≤ n.factorization 3) := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ha.pos.ne', hn.2.ne'⟩
  have three : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩⟩
  have hf : 5 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, five, hn.2.ne'⟩⟩
  have one (p q : ℕ) (hq : q ∈ n.primeFactors.erase 2) :
      (1+q^n.factorization q).factorization p ≤
      ∑ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r).factorization p :=
    Finset.single_le_sum (f := fun r => (1+r^n.factorization r).factorization p)
      (fun _ _ => Nat.zero_le _) hq
  constructor
  · have h := one 5 3 three
    rw [Nat.add_comm 1, repeated_three_five_valuation he] at h
    have e := odd_ledger hn Nat.prime_five (by decide) two
    omega
  · intro odd
    have h := one 3 5 hf
    rw [Nat.add_comm 1, odd_five_three_valuation odd] at h
    have e := odd_ledger hn Nat.prime_three (by decide) two
    rw [Nat.add_comm 1, odd_binary_three_valuation ha] at e
    omega

/-- At exponent two, an odd power of 5 spends the only extra factor of 3.
Both supplying exponents are prime to 3, and every other odd supply vanishes. -/
theorem only_five_three_supply {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) (he : n.factorization 3 = 2)
    (hf : Odd (n.factorization 5)) (five : 5 ∣ n)
    (hq : q ∈ n.primeFactors.erase 2) (q5 : q ≠ 5) :
    (n.factorization 2).factorization 3 = 0 ∧
    (n.factorization 5).factorization 3 = 0 ∧
    (1+q^n.factorization q).factorization 3 = 0 := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ha.pos.ne', hn.2.ne'⟩
  have hasFive : 5 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, five, hn.2.ne'⟩⟩
  let F := fun p : ℕ => (1+p^n.factorization p).factorization 3
  have e := odd_ledger hn Nat.prime_three (by decide) two
  change n.factorization 3 = (1+2^n.factorization 2).factorization 3 +
    ∑ p ∈ n.primeFactors.erase 2, F p at e
  have fv : F 5 = 1 + (n.factorization 5).factorization 3 := by
    simpa only [F, Nat.add_comm 1] using odd_five_three_valuation hf
  rw [he, Nat.add_comm 1, odd_binary_three_valuation ha,
    ← Finset.sum_erase_add _ _ hasFive, fv] at e
  have one : F q ≤ ∑ p ∈ (n.primeFactors.erase 2).erase 5, F p :=
    Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨q5,hq⟩)
  exact ⟨by omega, by omega, by change F q = 0; omega⟩

/-- A binary seed prime that is 2 modulo 3, other than 5, must be repeated
in the saturated minimal-exponent branch. -/
theorem repeated_seed_support {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) (he : n.factorization 3 = 2)
    (hf : Odd (n.factorization 5)) (five : 5 ∣ n)
    (qp : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (qmod : q % 3 = 2)
    (seed : q ∣ 2^n.factorization 2+1) :
    q^2 ∣ n ∧ Even (n.factorization q) := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ha.pos.ne', hn.2.ne'⟩
  have contributes : q ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (show q ∣ 1+2^n.factorization 2 by simpa only [Nat.add_comm 1] using seed).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) two)
  have qn := (qp.dvd_mul.mp contributes).resolve_left
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d))
  have inN : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨q2, Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩⟩
  have v := (only_five_three_supply hn ha he hf five inN q5).2.2
  have ev : Even (n.factorization q) := by
    apply Nat.not_odd_iff_even.mp
    intro o
    have modq : q ≡ 2 [MOD 3] := by simpa only [Nat.ModEq] using qmod
    have d : 3 ∣ 2^n.factorization q+1 := Nat.dvd_of_factorization_pos
      (by rw [odd_binary_three_valuation o]; omega)
    have qd := (((modq.pow (n.factorization q)).add_right 1).dvd_iff (dvd_refl 3)).mpr d
    rw [Nat.add_comm] at qd
    have bad := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp qd
    omega
  have pos := qp.factorization_pos_of_dvd hn.2.ne' qn
  exact ⟨(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by obtain ⟨r,hr⟩ := ev; omega), ev⟩

/-- At exponent two, an even power of 5 demands a second odd supplier. -/
theorem even_five_additional_donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) (he : n.factorization 3 = 2)
    (hf : Even (n.factorization 5)) (five : 5 ∣ n) (noSeed : ¬5 ∣ 2^n.factorization 2+1) :
    ∃ q ∈ n.primeFactors.erase 2, q ≠ 3 ∧ q ≠ 5 ∧ 5 ∣ 1+q^n.factorization q := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ha.pos.ne', hn.2.ne'⟩
  have three : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩⟩
  have vp := Nat.prime_five.factorization_pos_of_dvd hn.2.ne' five
  have f2 : 2 ≤ n.factorization 5 := by obtain ⟨k,hk⟩ := hf; omega
  let F := fun q : ℕ => (1+q^n.factorization q).factorization 5
  have h3 : F 3 = 1 := by
    dsimp only [F]
    rw [he]
    exact twice_prime_valuation Nat.prime_five (by decide)
  have e := odd_ledger hn Nat.prime_five (by decide) two
  change n.factorization 5 = (1+2^n.factorization 2).factorization 5 +
    ∑ p ∈ n.primeFactors.erase 2, F p at e
  rw [Nat.add_comm 1, Nat.factorization_eq_zero_of_not_dvd noSeed, zero_add,
    ← Finset.sum_erase_add _ _ three, h3] at e
  have pos : 0 < ∑ q ∈ (n.primeFactors.erase 2).erase 3, F q := by omega
  obtain ⟨q,hq,qv⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  have hit : 5 ∣ 1+q^n.factorization q := Nat.dvd_of_factorization_pos qv
  have neFive : q ≠ 5 := by
    rintro rfl
    exact Nat.prime_five.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self 5 vp.ne')).mp hit)
  exact ⟨q, (Finset.mem_erase.mp hq).2, (Finset.mem_erase.mp hq).1, neFive, hit⟩

/-- Distinct prime exponents have disjoint nontrivial odd binary seeds. -/
theorem distinct_prime_exponent_seeds {q l m : ℕ} (qp : q.Prime) (q3 : q ≠ 3)
    (lp : l.Prime) (mp : m.Prime) (left : q ∣ 2^l+1) (right : q ∣ 2^m+1) : l = m := by
  by_contra ne
  have coprime : l.Coprime m := lp.coprime_iff_not_dvd.mpr
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq lp mp).mp d))
  have orderDvd {e : ℕ} (d : q ∣ 2^e+1) : orderOf (2 : ZMod q) ∣ 2*e := by
    have z := (ZMod.natCast_eq_zero_iff (2^e+1) q).mpr d
    push_cast at z
    have neg : (2 : ZMod q)^e = -1 := eq_neg_of_add_eq_zero_left z
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 e, pow_mul, neg]
    norm_num
  have d := Nat.dvd_gcd (orderDvd left) (orderDvd right)
  rw [Nat.gcd_mul_left, coprime.gcd_eq_one, Nat.mul_one] at d
  have h := orderOf_dvd_iff_pow_eq_one.mp d
  have h4 : (4 : ZMod q) = 1 := by
    calc
      (4 : ZMod q) = 2^2 := by norm_num
      _ = 1 := h
  have h3 : (3 : ZMod q) = 0 := by linear_combination h4
  have dvdThree : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h3)
  exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp dvdThree)

theorem repeated_support_from_prime_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) (he : n.factorization 3 = 2)
    (hf : Odd (n.factorization 5)) (five : 5 ∣ n)
    (h3R : 3 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    1 + ((n.factorization 2).primeFactors.filter (fun l => l % 3 = 2)).card ≤
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card := by
  let B := (n.factorization 2).primeFactors.filter (fun l => l % 3 = 2)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have markers (l : ℕ) (hl : l ∈ B) :
      ∃ q ∈ R.erase 3, q.Prime ∧ q ∣ 2^l+1 := by
    obtain ⟨hlp, hl3⟩ := Finset.mem_filter.mp hl
    obtain ⟨k, hdiv⟩ := Nat.dvd_of_mem_primeFactors hlp
    have odds : Odd (l*k) := by rw [← hdiv]; exact ha
    obtain ⟨lo, ko⟩ := Nat.odd_mul.mp odds
    obtain ⟨q, qp, q2, q3, q5, residue, _, qseed⟩ :=
      seedPrimeOtherThanFive lo hl3
    have transfer : 2^l+1 ∣ 2^n.factorization 2+1 := by
      rw [hdiv, pow_mul]
      simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^l) 1
    have qq := (repeated_seed_support hn ha he hf five qp q2 q5 residue (qseed.trans transfer)).1
    have htwo := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp qq
    have hqN : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨qp, (dvd_pow_self q (by decide : 2 ≠ 0)).trans qq, hn.2.ne'⟩
    exact ⟨q, Finset.mem_erase.mpr ⟨q3, Finset.mem_filter.mpr ⟨hqN, q2, by omega⟩⟩, qp, qseed⟩
  classical
  choose! q hq using markers
  have hcard : B.card ≤ (R.erase 3).card := by
    refine Finset.card_le_card_of_injOn q (fun l hl => (hq l hl).1) ?_
    intro l hl m hm same
    obtain ⟨qR, qp, ls⟩ := hq l hl
    obtain ⟨_, _, ms⟩ := hq m hm
    rw [← same] at ms
    exact distinct_prime_exponent_seeds qp (Finset.mem_erase.mp qR).1
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hl).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hm).1) ls ms
  have three : 3 ∈ R := h3R
  change 1 + B.card ≤ R.card
  calc
    1 + B.card ≤ 1 + (R.erase 3).card := Nat.add_le_add_left hcard 1
    _ = R.card := by rw [Nat.add_comm 1, Finset.card_erase_add_one three]

/-- Minimal exponent of 3 with an odd power of 5. The repeated support contains
distinct witnesses for the binary exponent primes of residue two modulo three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → n.factorization 3 % 4 = 2 → 2 ≤ n.factorization 3 →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    1 + (n.factorization 3).factorization 5 ≤ n.factorization 5 →
    (Odd (n.factorization 5) →
      2 + (padicValNat 2 n).factorization 3 + (n.factorization 5).factorization 3 ≤
        n.factorization 3) →
    n.factorization 3 = 2 → Odd (n.factorization 5) →
    (padicValNat 2 n).factorization 3 = 0 → (n.factorization 5).factorization 3 = 0 →
    1 + ((padicValNat 2 n).primeFactors.filter (fun l => l % 3 = 2)).card ≤ R.card →
    padicValNat 2 n ≤ A

/-- Minimal exponent of 3 with an even power of 5 and an additional odd donor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → n.factorization 3 % 4 = 2 → 2 ≤ n.factorization 3 →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    1 + (n.factorization 3).factorization 5 ≤ n.factorization 5 →
    (Odd (n.factorization 5) →
      2 + (padicValNat 2 n).factorization 3 + (n.factorization 5).factorization 3 ≤
        n.factorization 3) →
    n.factorization 3 = 2 → Even (n.factorization 5) →
    (∃ q ∈ n.primeFactors.erase 2, q ≠ 3 ∧ q ≠ 5 ∧ 5 ∣ 1+q^n.factorization q) →
    padicValNat 2 n ≤ A

/-- Larger exponent of 3, carrying the valuation bounds in both directions. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → n.factorization 3 % 4 = 2 → 2 ≤ n.factorization 3 →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    1 + (n.factorization 3).factorization 5 ≤ n.factorization 5 →
    (Odd (n.factorization 5) →
      2 + (padicValNat 2 n).factorization 3 + (n.factorization 5).factorization 3 ≤
        n.factorization 3) →
    6 ≤ n.factorization 3 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H2_R1.H1 := by
  rintro ⟨A, lowOdd⟩ ⟨B, lowEven⟩ ⟨C, high⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn nonsq odd a5 d3 d9 residue e2 binaryOfThree incomingFive five noFive seedClasses
  dsimp only
  intro threeR binaryLedger budget nonempty lower upper simple
  have val : n.factorization 2 = padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have odd' : Odd (n.factorization 2) := val.symm ▸ odd
  obtain ⟨need5, reverse3⟩ := paired_lower_bounds hn odd' residue five
  have back : Odd (n.factorization 5) →
      2 + (padicValNat 2 n).factorization 3 + (n.factorization 5).factorization 3 ≤
        n.factorization 3 := by simpa only [val] using reverse3
  by_cases minimal : n.factorization 3 = 2
  · by_cases oddFive : Odd (n.factorization 5)
    · have many := repeated_support_from_prime_exponents hn odd' minimal oddFive five threeR
      rw [val] at many
      have exhausted := back oddFive
      have a3 : (padicValNat 2 n).factorization 3 = 0 := by omega
      have f3 : (n.factorization 5).factorization 3 = 0 := by omega
      exact (lowOdd n hn nonsq odd a5 d3 d9 residue e2 binaryOfThree incomingFive five noFive
        seedClasses threeR binaryLedger budget nonempty lower upper simple need5 back
        minimal oddFive a3 f3 many).trans (le_max_left A (max B C))
    · have evenFive := Nat.not_odd_iff_even.mp oddFive
      have supply := even_five_additional_donor hn odd' minimal evenFive five
        (by simpa only [val] using noFive)
      exact (lowEven n hn nonsq odd a5 d3 d9 residue e2 binaryOfThree incomingFive five noFive
        seedClasses threeR binaryLedger budget nonempty lower upper simple need5 back
        minimal evenFive supply).trans ((le_max_left B C).trans (le_max_right A (max B C)))
  · have six : 6 ≤ n.factorization 3 := by omega
    exact (high n hn nonsq odd a5 d3 d9 residue e2 binaryOfThree incomingFive five noFive
      seedClasses threeR binaryLedger budget nonempty lower upper simple need5 back
      six).trans ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H2_R1_H1_R1
