import OMAStatements.S_oeis_a381015
import Mathlib

open OMA.S_oeis_a381015

namespace OMA.A381015

private theorem factorization_pow_sub_one_five {a e : ℕ} (ha : 1 < a)
    (h5 : 5 ∣ a - 1) (he : e ≠ 0) :
    (a ^ e - 1).factorization 5 = (a - 1).factorization 5 + e.factorization 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5a : ¬ 5 ∣ a := by
    intro h
    have := Nat.dvd_sub h h5
    have heq : a - (a - 1) = 1 := by omega
    rw [heq] at this
    norm_num at this
  simpa [Nat.factorization_def, Nat.prime_five] using
    padicValNat.pow_sub_pow (p := 5) (by decide) ha h5 h5a he

private theorem factorization_pow_sub_one_two {a e : ℕ} (ha : 1 < a)
    (h4 : 4 ∣ a - 1) (he : e ≠ 0) :
    (a ^ e - 1).factorization 2 = (a - 1).factorization 2 + e.factorization 2 := by
  have h2a : ¬ 2 ∣ a := by omega
  have ha₁ : 1 ≤ a := ha.le
  have h4' : (4 : ℤ) ∣ (a : ℤ) - 1 := by
    exact_mod_cast h4
  have h2a' : ¬ (2 : ℤ) ∣ (a : ℤ) := by exact_mod_cast h2a
  have h := Int.two_pow_sub_pow' e h4' h2a'
  have hpow : 1 ≤ a ^ e := by simpa using pow_le_pow_left' ha₁ e
  have hcast : (↑(a ^ e - 1) : ℤ) = (a : ℤ) ^ e - 1 := by
    rw [Int.ofNat_sub hpow, Int.natCast_pow, Nat.cast_one]
  have hcast' : (↑(a - 1) : ℤ) = (a : ℤ) - 1 := Int.ofNat_sub ha₁
  rw [one_pow, ← hcast, ← hcast'] at h
  change emultiplicity ((2 : ℕ) : ℤ) (↑(a ^ e - 1) : ℤ) =
    emultiplicity ((2 : ℕ) : ℤ) (↑(a - 1) : ℤ) + emultiplicity ((2 : ℕ) : ℤ) (e : ℤ) at h
  simp only [Int.natCast_emultiplicity] at h
  rw [← padicValNat_eq_emultiplicity (by
      exact Nat.sub_ne_zero_of_lt (by simpa using Nat.pow_lt_pow_left ha he)),
    ← padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt ha),
    ← padicValNat_eq_emultiplicity he, ← Nat.cast_add, Nat.cast_inj] at h
  simpa [Nat.factorization_def, Nat.prime_two] using h

private theorem tower_lt_succ {a : ℕ} (ha : 1 < a) (h : ℕ) :
    tower a h < tower a (h + 1) := by
  induction h with
  | zero => simpa [tower] using ha
  | succ h ih =>
    simpa only [tower] using (pow_lt_pow_right₀ ha ih :
      a ^ tower a h < a ^ tower a (h + 1))

private theorem tower_succ_diff (a h : ℕ) (ha : 1 < a) :
    tower a (h + 1 + 1) - tower a (h + 1) =
      a ^ tower a h * (a ^ (tower a (h + 1) - tower a h) - 1) := by
  change a ^ tower a (h + 1) - a ^ tower a h = _
  rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (tower_lt_succ ha h).le]

private theorem tower_factorization_succ
    {a p : ℕ} (ha : 1 < a) (hpa : ¬ p ∣ a) (h : ℕ) :
    (tower a (h + 1 + 1) - tower a (h + 1)).factorization p =
      (a ^ (tower a (h + 1) - tower a h) - 1).factorization p := by
  rw [tower_succ_diff a h ha, Nat.factorization_mul (pow_ne_zero _ (by omega))
    (Nat.sub_ne_zero_of_lt (by
      simpa using Nat.pow_lt_pow_left ha (Nat.sub_ne_zero_of_lt (tower_lt_succ ha h)))),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd hpa, smul_zero, zero_add]

private theorem factorization_ten_two : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5), add_zero]

private theorem factorization_ten_five : (10 : ℕ).factorization 5 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_five.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add]

/-- At base eleven the 5-adic valuation controls the minimum at every height. -/
private theorem eleven_speed : HasConstantSpeed 11 1 := by
  have h11 : 1 < (11 : ℕ) := by decide
  have h5 (h : ℕ) :
      (tower 11 (h + 1 + 1) - tower 11 (h + 1)).factorization 5 =
        (tower 11 (h + 1) - tower 11 h).factorization 5 + 1 := by
    rw [tower_factorization_succ h11 (by decide : ¬ 5 ∣ 11),
      factorization_pow_sub_one_five h11 (by decide)
        (Nat.sub_ne_zero_of_lt (tower_lt_succ h11 h))]
    rw [factorization_ten_five, add_comm]
  have hodd (h : ℕ) : Odd (tower 11 h) := by
    cases h with
    | zero => simp [tower]
    | succ h => exact (show Odd (11 : ℕ) by decide).pow
  have hdom (h : ℕ) : (tower 11 (h + 1) - tower 11 h).factorization 5 ≤
      (tower 11 (h + 1) - tower 11 h).factorization 2 := by
    induction h with
    | zero =>
      change (10 : ℕ).factorization 5 ≤ (10 : ℕ).factorization 2
      rw [factorization_ten_two, factorization_ten_five]
    | succ h ih =>
      rw [h5, tower_factorization_succ h11 (by decide : ¬ 2 ∣ 11)]
      have he : Even (tower 11 (h + 1) - tower 11 h) :=
        (hodd (h + 1)).tsub_odd (hodd h)
      have hlte := padicValNat.pow_two_sub_one_ge h11 (by decide)
        (Nat.sub_ne_zero_of_lt (tower_lt_succ h11 h)) he
      rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two] at hlte
      omega
  refine ⟨0, fun h _ ↦ ?_⟩
  simpa only [agreeingDigits, min_eq_right (hdom h), min_eq_right (hdom (h + 1))] using h5 h

/-- Each tower step adds the valuation of the base minus one at both primes when the
base is one modulo twenty. -/
private theorem base_speed (n : ℕ) (hn : 1 ≤ n) :
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) := by
  by_cases hn1 : n = 1
  · subst n
    simpa [trailingZeros] using eleven_speed
  have hn2 : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  let b : ℕ := 10 ^ n + 1
  let a : ℕ := b ^ n
  have hb : 1 < b := by
    have hb0 : 0 < (10 : ℕ) ^ n := by positivity
    dsimp [b]
    omega
  have ha : 1 < a := Nat.one_lt_pow hn0 hb
  have hb4 : 4 ∣ b - 1 := by
    simp only [b, Nat.add_sub_cancel]
    exact (by decide : 4 ∣ 10 ^ 2).trans (pow_dvd_pow 10 hn2)
  have hb5 : 5 ∣ b - 1 := by
    simp only [b, Nat.add_sub_cancel]
    exact (by decide : 5 ∣ 10 ^ 1).trans (pow_dvd_pow 10 hn)
  have hba : b - 1 ∣ a - 1 := by
    simpa [a] using Nat.sub_dvd_pow_sub_pow b 1 n
  have ha4 := hb4.trans hba
  have ha5 := hb5.trans hba
  have h₂ : (a - 1).factorization 2 = n + n.factorization 2 := by
    rw [factorization_pow_sub_one_two hb hb4 hn0]
    simp [b, Nat.factorization_pow, factorization_ten_two]
  have h₅ : (a - 1).factorization 5 = n + n.factorization 5 := by
    rw [factorization_pow_sub_one_five hb hb5 hn0]
    simp [b, Nat.factorization_pow, factorization_ten_five]
  have hv (p : ℕ) (hpa : ¬ p ∣ a)
      (hlte : ∀ e : ℕ, e ≠ 0 → (a ^ e - 1).factorization p =
        (a - 1).factorization p + e.factorization p) (h : ℕ) :
      (tower a (h + 1) - tower a h).factorization p = (h + 1) * (a - 1).factorization p := by
    induction h with
    | zero => simp [tower]
    | succ h ih =>
      rw [tower_factorization_succ ha hpa, hlte _ (Nat.sub_ne_zero_of_lt (tower_lt_succ ha h)),
        ih, Nat.add_mul (h + 1) 1, one_mul, add_comm]
  have hv₂ := hv 2 (by omega) (fun _ ↦ factorization_pow_sub_one_two ha ha4)
  have hv₅ := hv 5 (by omega) (fun _ ↦ factorization_pow_sub_one_five ha ha5)
  have hdigits (h : ℕ) : agreeingDigits a h = (h + 1) * (n + trailingZeros n) := by
    simp only [agreeingDigits, trailingZeros, hv₂, hv₅, ← mul_min, h₂, h₅,
      ← min_add_add_left]
  refine ⟨0, fun h _ ↦ ?_⟩
  change agreeingDigits a (h + 1) = agreeingDigits a h + _
  rw [hdigits, hdigits, Nat.add_mul, one_mul]

-- adapted from `OMA.a062397_geom_mod` in oeis-a062397.lean
private theorem geom_mod (x d q : ℕ) (h : x % d = 1 % d) :
    (∑ i ∈ Finset.range q, x ^ i) % d = q % d := by
  rw [Finset.sum_nat_mod]
  have hi : ∀ i ∈ Finset.range q, x ^ i % d = 1 % d := fun i _ => by
    rw [Nat.pow_mod, h, ← Nat.pow_mod, one_pow]
  rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_one]

-- adapted from `OMA.a062397_not_prime_pow` in oeis-a062397.lean
private theorem not_prime_power {n x q : ℕ} (hn : 0 < n) (hq : q.Prime) :
    10 ^ n + 1 ≠ x ^ q := by
  intro h
  by_cases hq23 : q = 2 ∨ q = 3
  · have h9 := congrArg (Nat.cast : ℕ → ZMod 9) h
    push_cast at h9
    rw [show (10 : ZMod 9) = 1 from rfl, one_pow] at h9
    generalize (x : ZMod 9) = y at h9
    revert y h9
    rcases hq23 with rfl | rfl <;> decide
  have hq2 : q ≠ 2 := by omega
  have hq5 := hq.five_le_of_ne_two_of_ne_three hq2 (by omega)
  have hx2 : 2 ≤ x := by
    rcases x with _ | _ | x <;> simp [hq.ne_zero] at h ⊢
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  let S := ∑ i ∈ Finset.range q, (y + 1) ^ i
  have hS : S * y + 1 = (y + 1) ^ q := geom_sum_mul_add y q
  have hSy : S * y = 10 ^ n := by omega
  have hxodd : (y + 1) % 2 = 1 := by
    have hodd : Odd ((y + 1) ^ q) := by
      rw [← h]
      exact ((Nat.even_pow' hn.ne').mpr (by decide : Even 10)).add_one
    exact Nat.odd_iff.mp ((Nat.odd_pow_iff hq.ne_zero).mp hodd)
  have hSodd : Odd S := by
    apply Nat.odd_iff.mpr
    rw [show S = ∑ i ∈ Finset.range q, (y + 1) ^ i from rfl,
      geom_mod (y + 1) 2 q (by simpa using hxodd),
      Nat.odd_iff.mp (hq.odd_of_ne_two hq2)]
  -- The odd geometric sum leaves all factors of two in the base minus one.
  have hdiv : 2 ^ n ∣ S * y := by
    rw [hSy, show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    exact Nat.dvd_mul_right _ _
  have hy : 2 ^ n ∣ y :=
    ((Nat.coprime_two_right.mpr hSodd).symm.pow_left n).dvd_of_dvd_mul_left hdiv
  have hyle : 2 ^ n ≤ y := Nat.le_of_dvd (by omega) hy
  have hlarge : (2 ^ n) ^ 4 < (y + 1) ^ q :=
    (Nat.pow_lt_pow_left (by omega) (by decide : 4 ≠ 0)).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← pow_mul, mul_comm n 4, pow_mul] at hlarge
  norm_num at hlarge
  have hpow : 10 ^ n < 16 ^ n := Nat.pow_lt_pow_left (by decide) hn.ne'
  omega

/-- Cancelling the common divisor of two exponents leaves coprime exponents,
so the remaining exponent on the right divides every prime multiplicity on the left. -/
private theorem greatest_exponent (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} n := by
  refine ⟨⟨10 ^ n + 1, rfl⟩, ?_⟩
  rintro k ⟨m, h⟩
  by_contra hk
  let a : ℕ := 10 ^ n + 1
  have ha : a ≠ 0 := by positivity
  let d := Nat.gcd k n
  have hd : 0 < d := Nat.gcd_pos_of_pos_right k hn
  have hkdiv : k / d * d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k n)
  have hndiv : n / d * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right k n)
  have hcop : Nat.Coprime (k / d) (n / d) := Nat.coprime_div_gcd_div_gcd hd
  have hkdiv1 : k / d ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hkdiv
    have hdn := Nat.le_of_dvd hn (Nat.gcd_dvd_right k n)
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hkdiv1
  have hqf (p : ℕ) : q ∣ a.factorization p := by
    have hf := congrArg (fun x : ℕ ↦ x.factorization p) h
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
    change n * a.factorization p = k * m.factorization p at hf
    rw [← hndiv, ← hkdiv, mul_right_comm (n / d), mul_right_comm (k / d)] at hf
    have hc := Nat.eq_of_mul_eq_mul_right hd hf
    apply hqd.trans
    apply hcop.dvd_of_dvd_mul_left
    rw [hc]
    exact Nat.dvd_mul_right _ _
  apply not_prime_power (x := ∏ p ∈ a.primeFactors, p ^ (a.factorization p / q)) hn hq
  change a = _
  rw [← Finset.prod_pow]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ha]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← pow_mul, Nat.div_mul_cancel (hqf p)]

end OMA.A381015

open OMA.A381015 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381015.main := by
  intro n hn
  refine ⟨base_speed n hn, fun h ↦ ⟨greatest_exponent n hn, ?_⟩⟩
  have hz : trailingZeros n = 0 := by
    by_contra hzero
    have h2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mpr
      (by simp only [trailingZeros] at hzero; omega)
    have h5 : 5 ∣ n := (Nat.prime_five.dvd_iff_one_le_factorization (by omega)).mpr
      (by simp only [trailingZeros] at hzero; omega)
    exact h (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5)
  simpa [hz] using base_speed n hn
