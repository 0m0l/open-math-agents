import OMAStatements.S_oeis_a358318
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Reduction oeis-a358318.R1 of A358318: boundedness of the least k >= 1 such that inserting k zeros
-- before the ones digit of a prime p >= 11 produces a composite number.
-- Credit: @vmancier
-- Proves that 10 is a primitive root modulo every full-reptend prime l < 100
-- (l in {7, 17, 19, 23, 29, 47, 59, 61, 97}), so any prime p >= 11 outside {l} with l not dividing
-- p / 10 and l not dividing p % 10 has some k in [1, 95] making (p / 10) * 10^(k+1) + p % 10
-- composite (divisible by l and >= 100). Closes all 8 special primes in (10, 100) explicitly.
-- Reduces the full statement losslessly to H1 (p % 10 != 7 and 24744451710167 | p / 10) and
-- H2 (p % 10 = 7 and 3534921672881 | p / 10).

namespace OMA.R_oeis_a358318_R1

/-- Remaining primes p >= 11 with p % 10 != 7 and 7*17*19*23*29*47*59*61*97 dividing p / 10. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 11 ≤ p → p % 10 ≠ 7 → 24744451710167 ∣ p / 10 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ ¬ (p / 10 * 10 ^ (k + 1) + p % 10).Prime

/-- Remaining primes p >= 11 with p % 10 = 7 and 17*19*23*29*47*59*61*97 dividing p / 10. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 11 ≤ p → p % 10 = 7 → 3534921672881 ∣ p / 10 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ ¬ (p / 10 * 10 ^ (k + 1) + p % 10).Prime

section Helpers

private theorem natCast_ne_zero_of_pos_lt {p g : ℕ} (h0 : 0 < g) (hlt : g < p) :
    (g : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h
  exact absurd (Nat.le_of_dvd h0 hdvd) (not_le_of_gt hlt)

private theorem orderOf_eq_of_max_divisors {p g : ℕ} (hp : p.Prime)
    (hg0 : 0 < g) (hgp : g < p) (qs : List ℕ)
    (hcov : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs)
    (hpow : ∀ q ∈ qs, g ^ ((p - 1) / q) % p ≠ 1) :
    orderOf (g : ZMod p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : (g : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hg0 hgp
  have hdvd : orderOf (g : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hg)
  have hpos : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hle : orderOf (g : ZMod p) ≤ p - 1 := Nat.le_of_dvd hpos hdvd
  by_contra hne
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne_one : k ≠ 1 := by
    intro h1
    simp [h1] at hk
    omega
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk_ne_one
  have hqp : q ∣ p - 1 := hqk.trans ⟨orderOf (g : ZMod p), by rw [hk, mul_comm]⟩
  have hdvd_div : orderOf (g : ZMod p) ∣ (p - 1) / q := by
    obtain ⟨m, hm⟩ := hqk
    refine ⟨m, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [Nat.mul_div_cancel' hqp, hk, hm]
    ring
  have h1 : (g : ZMod p) ^ ((p - 1) / q) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hdvd_div
  have hmod : g ^ ((p - 1) / q) % p = 1 % p := by
    apply (ZMod.natCast_eq_natCast_iff' (g ^ ((p - 1) / q)) 1 p).mp
    simpa [Nat.cast_pow] using h1
  rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact hpow q (hcov q hq hqp) hmod

private theorem prime_eq_of_dvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) :
    q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).mp h

private theorem exists_pow_eq_of_orderOf_eq {l : ℕ} (hl : l.Prime) {g u : ZMod l}
    (hg : g ≠ 0) (hord : orderOf g = l - 1) (hu : u ≠ 0) :
    ∃ j : ℕ, j < l - 1 ∧ g ^ j = u := by
  have : Fact l.Prime := ⟨hl⟩
  let f : Fin (l - 1) → {x : ZMod l // x ≠ 0} := fun j => ⟨g ^ j.1, pow_ne_zero j.1 hg⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have heq : g ^ a.1 = g ^ b.1 := congrArg Subtype.val hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hmul : g ^ a.1 * g ^ (b.1 - a.1) = g ^ a.1 * 1 := by
        rw [← pow_add, show a.1 + (b.1 - a.1) = b.1 by omega, mul_one, heq]
      have h1 : g ^ (b.1 - a.1) = 1 := mul_left_cancel₀ (pow_ne_zero a.1 hg) hmul
      have hdvd : l - 1 ∣ b.1 - a.1 := by
        have hdo := orderOf_dvd_of_pow_eq_one h1
        rw [hord] at hdo
        exact hdo
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hmul : g ^ b.1 * g ^ (a.1 - b.1) = g ^ b.1 * 1 := by
        rw [← pow_add, show b.1 + (a.1 - b.1) = a.1 by omega, mul_one, heq]
      have h1 : g ^ (a.1 - b.1) = 1 := mul_left_cancel₀ (pow_ne_zero b.1 hg) hmul
      have hdvd : l - 1 ∣ a.1 - b.1 := by
        have hdo := orderOf_dvd_of_pow_eq_one h1
        rw [hord] at hdo
        exact hdo
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hcard : Fintype.card (Fin (l - 1)) = Fintype.card {x : ZMod l // x ≠ 0} := by
    rw [Fintype.card_fin]
    have hc := Fintype.card_subtype_compl (fun x : ZMod l => x = 0)
    have h0 : Fintype.card {x : ZMod l // x = 0} = 1 := by simp
    simp only [ZMod.card, h0] at hc
    exact hc.symm
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩ |>.2
  obtain ⟨j, hj⟩ := hsurj ⟨u, hu⟩
  exact ⟨j.1, j.2, congrArg Subtype.val hj⟩

private theorem composite_of_full_reptend {l p : ℕ} (hl : l.Prime) (hl7 : 7 ≤ l) (hl_le : l ≤ 97)
    (hord : orderOf (10 : ZMod l) = l - 1)
    (hp : p.Prime) (hp11 : 11 ≤ p) (hpl : p ≠ l)
    (hd1 : ¬ l ∣ p / 10) (hd2 : ¬ l ∣ p % 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (p / 10 * 10 ^ (k + 1) + p % 10).Prime := by
  have : Fact l.Prime := ⟨hl⟩
  have h10ne : (10 : ZMod l) ≠ 0 := by
    intro h
    have hd : l ∣ 10 := (ZMod.natCast_eq_zero_iff 10 l).mp h
    have h2 : l = 2 ∨ l = 5 := by
      have h10 : (10 : ℕ) = 2 * 5 := by norm_num
      rw [h10] at hd
      rcases hl.dvd_mul.mp hd with h' | h'
      · exact Or.inl (prime_eq_of_dvd_prime hl (by norm_num) h')
      · exact Or.inr (prime_eq_of_dvd_prime hl (by norm_num) h')
    omega
  have hqne : ((p / 10 : ℕ) : ZMod l) ≠ 0 := by
    intro h; exact hd1 ((ZMod.natCast_eq_zero_iff (p / 10) l).mp h)
  have hrne : ((p % 10 : ℕ) : ZMod l) ≠ 0 := by
    intro h; exact hd2 ((ZMod.natCast_eq_zero_iff (p % 10) l).mp h)
  let u : ZMod l := -((p % 10 : ℕ) : ZMod l) * ((p / 10 : ℕ) : ZMod l)⁻¹
  have hune : u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hrne) (inv_ne_zero hqne)
  have hu_ne10 : u ≠ (10 : ZMod l) := by
    intro heq
    have hmul : ((p / 10 : ℕ) : ZMod l) * u = ((p / 10 : ℕ) : ZMod l) * (10 : ZMod l) :=
      congrArg _ heq
    have hleft : ((p / 10 : ℕ) : ZMod l) * u = -((p % 10 : ℕ) : ZMod l) := by
      dsimp [u]
      rw [mul_comm (-((p % 10 : ℕ) : ZMod l)), ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
    rw [hleft] at hmul
    have hp0 : (p : ZMod l) = 0 := by
      have hp_eq : p = p / 10 * 10 + p % 10 := (Nat.div_add_mod' p 10).symm
      rw [hp_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← hmul, neg_add_cancel]
    have hdvd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp hp0
    exact hpl (prime_eq_of_dvd_prime hl hp hdvd).symm
  obtain ⟨j, hjlt, hjpow⟩ := exists_pow_eq_of_orderOf_eq hl h10ne hord hune
  have hj_ne1 : j ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hjpow
    exact hu_ne10 hjpow.symm
  let k : ℕ := if j = 0 then l - 2 else j - 1
  have hk1 : 1 ≤ k := by
    dsimp [k]; split_ifs <;> omega
  have hk95 : k ≤ 95 := by
    dsimp [k]; split_ifs <;> omega
  have hkpow : (10 : ZMod l) ^ (k + 1) = u := by
    dsimp [k]
    split_ifs with h0
    · rw [show l - 2 + 1 = l - 1 by omega, ZMod.pow_card_sub_one_eq_one h10ne]
      simpa [h0] using hjpow
    · rw [show j - 1 + 1 = j by omega]
      exact hjpow
  have hzero : ((p / 10 * 10 ^ (k + 1) + p % 10 : ℕ) : ZMod l) = 0 := by
    push_cast
    rw [hkpow]
    dsimp [u]
    rw [mul_comm (-((p % 10 : ℕ) : ZMod l)), ← mul_assoc, mul_inv_cancel₀ hqne, one_mul,
      neg_add_cancel]
  have hdvd : l ∣ p / 10 * 10 ^ (k + 1) + p % 10 :=
    (ZMod.natCast_eq_zero_iff _ l).mp hzero
  have hbig : l < p / 10 * 10 ^ (k + 1) + p % 10 := by
    have hq1 : 1 ≤ p / 10 := by omega
    have h10p : 100 ≤ 10 ^ (k + 1) := by
      have : 2 ≤ k + 1 := by omega
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by decide) this
    have hprod : 100 ≤ p / 10 * 10 ^ (k + 1) := by
      calc 100 = 1 * 100 := by norm_num
        _ ≤ p / 10 * 10 ^ (k + 1) := Nat.mul_le_mul hq1 h10p
    omega
  refine ⟨k, hk1, hk95, ?_⟩
  intro hpr
  have := prime_eq_of_dvd_prime hl hpr hdvd
  omega

private theorem ord10_7 : orderOf (10 : ZMod 7) = 6 := by
  have h10 : (10 : ZMod 7) = (3 : ZMod 7) := by decide
  rw [h10]
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 3] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 * 3 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem ord10_17 : orderOf (10 : ZMod 17) = 16 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 ^ 4 := hd
    have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow hd'); simp [this]
  · intro q hq; simp at hq; subst hq; norm_num

private theorem ord10_19 : orderOf (10 : ZMod 19) = 18 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 3] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 * 3 ^ 2 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem ord10_23 : orderOf (10 : ZMod 23) = 22 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 11] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 * 11 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem ord10_29 : orderOf (10 : ZMod 29) = 28 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 7] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 ^ 2 * 7 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem ord10_47 : orderOf (10 : ZMod 47) = 46 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 23] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 * 23 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem ord10_59 : orderOf (10 : ZMod 59) = 58 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 29] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 * 29 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem ord10_61 : orderOf (10 : ZMod 61) = 60 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 3, 5] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 ^ 2 * 3 * 5 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · rcases hq.dvd_mul.mp h with h1 | h2
      · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h1); simp [this]
      · have := prime_eq_of_dvd_prime hq (by norm_num) h2; simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num

private theorem ord10_97 : orderOf (10 : ZMod 97) = 96 := by
  refine orderOf_eq_of_max_divisors (by norm_num) (by norm_num) (by norm_num) [2, 3] ?_ ?_
  · intro q hq hd
    have hd' : q ∣ 2 ^ 5 * 3 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have := prime_eq_of_dvd_prime hq (by norm_num) (hq.dvd_of_dvd_pow h); simp [this]
    · have := prime_eq_of_dvd_prime hq (by norm_num) h; simp [this]
  · intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num

private theorem mod_ten_pos_lt_ten {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    0 < p % 10 ∧ p % 10 < 10 := by
  constructor
  · by_contra h0
    have h10 : 10 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 2 ∣ p := (by decide : 2 ∣ 10).trans h10
    have := prime_eq_of_dvd_prime (by norm_num) hp h2
    omega
  · exact Nat.mod_lt p (by decide)

private theorem not_dvd_mod_ten_of_gt {p l : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hl : 10 < l) :
    ¬ l ∣ p % 10 := by
  obtain ⟨hpos, hlt⟩ := mod_ten_pos_lt_ten hp hp11
  intro hd
  have := Nat.le_of_dvd hpos hd
  omega

private theorem special_prime_17 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (17 / 10 * 10 ^ (k + 1) + 17 % 10).Prime :=
  ⟨2, by decide, by decide, by norm_num⟩

private theorem special_prime_19 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (19 / 10 * 10 ^ (k + 1) + 19 % 10).Prime :=
  ⟨4, by decide, by decide, by norm_num⟩

private theorem special_prime_23 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (23 / 10 * 10 ^ (k + 1) + 23 % 10).Prime :=
  ⟨1, by decide, by decide, by norm_num⟩

private theorem special_prime_29 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (29 / 10 * 10 ^ (k + 1) + 29 % 10).Prime :=
  ⟨1, by decide, by decide, by norm_num⟩

private theorem special_prime_47 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (47 / 10 * 10 ^ (k + 1) + 47 % 10).Prime :=
  ⟨1, by decide, by decide, by norm_num⟩

private theorem special_prime_59 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (59 / 10 * 10 ^ (k + 1) + 59 % 10).Prime :=
  ⟨3, by decide, by decide, by norm_num⟩

private theorem special_prime_61 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (61 / 10 * 10 ^ (k + 1) + 61 % 10).Prime :=
  ⟨2, by decide, by decide, by norm_num⟩

private theorem special_prime_97 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (97 / 10 * 10 ^ (k + 1) + 97 % 10).Prime :=
  ⟨5, by decide, by decide, by norm_num⟩

private theorem prod8_dvd {m : ℕ}
    (h17 : 17 ∣ m) (h19 : 19 ∣ m) (h23 : 23 ∣ m) (h29 : 29 ∣ m)
    (h47 : 47 ∣ m) (h59 : 59 ∣ m) (h61 : 61 ∣ m) (h97 : 97 ∣ m) :
    3534921672881 ∣ m := by
  have d1 : 17 * 19 ∣ m := (by norm_num : Nat.Coprime 17 19).mul_dvd_of_dvd_of_dvd h17 h19
  have d2 : 17 * 19 * 23 ∣ m := (by norm_num : Nat.Coprime (17 * 19) 23).mul_dvd_of_dvd_of_dvd d1 h23
  have d3 : 17 * 19 * 23 * 29 ∣ m :=
    (by norm_num : Nat.Coprime (17 * 19 * 23) 29).mul_dvd_of_dvd_of_dvd d2 h29
  have d4 : 17 * 19 * 23 * 29 * 47 ∣ m :=
    (by norm_num : Nat.Coprime (17 * 19 * 23 * 29) 47).mul_dvd_of_dvd_of_dvd d3 h47
  have d5 : 17 * 19 * 23 * 29 * 47 * 59 ∣ m :=
    (by norm_num : Nat.Coprime (17 * 19 * 23 * 29 * 47) 59).mul_dvd_of_dvd_of_dvd d4 h59
  have d6 : 17 * 19 * 23 * 29 * 47 * 59 * 61 ∣ m :=
    (by norm_num : Nat.Coprime (17 * 19 * 23 * 29 * 47 * 59) 61).mul_dvd_of_dvd_of_dvd d5 h61
  have d7 : 17 * 19 * 23 * 29 * 47 * 59 * 61 * 97 ∣ m :=
    (by norm_num : Nat.Coprime (17 * 19 * 23 * 29 * 47 * 59 * 61) 97).mul_dvd_of_dvd_of_dvd d6 h97
  norm_num at d7
  exact d7

private theorem prod9_dvd {m : ℕ} (h7 : 7 ∣ m) (h8 : 3534921672881 ∣ m) :
    24744451710167 ∣ m := by
  have d := (by norm_num : Nat.Coprime 7 3534921672881).mul_dvd_of_dvd_of_dvd h7 h8
  norm_num at d
  exact d

private theorem widen_bound {p B B' : ℕ} (hBB : B ≤ B')
    (h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ ¬ (p / 10 * 10 ^ (k + 1) + p % 10).Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ B' ∧ ¬ (p / 10 * 10 ^ (k + 1) + p % 10).Prime := by
  obtain ⟨k, hk1, hkB, hc⟩ := h
  exact ⟨k, hk1, hkB.trans hBB, hc⟩

private theorem bounded_or_div8 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 95 ∧ ¬ (p / 10 * 10 ^ (k + 1) + p % 10).Prime) ∨
      3534921672881 ∣ p / 10 := by
  by_cases hp17 : p = 17
  · subst hp17; exact Or.inl special_prime_17
  by_cases hp19 : p = 19
  · subst hp19; exact Or.inl special_prime_19
  by_cases hp23 : p = 23
  · subst hp23; exact Or.inl special_prime_23
  by_cases hp29 : p = 29
  · subst hp29; exact Or.inl special_prime_29
  by_cases hp47 : p = 47
  · subst hp47; exact Or.inl special_prime_47
  by_cases hp59 : p = 59
  · subst hp59; exact Or.inl special_prime_59
  by_cases hp61 : p = 61
  · subst hp61; exact Or.inl special_prime_61
  by_cases hp97 : p = 97
  · subst hp97; exact Or.inl special_prime_97
  by_cases h17 : 17 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_17 hp hp11 hp17 h17 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  by_cases h19 : 19 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_19 hp hp11 hp19 h19 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  by_cases h23 : 23 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_23 hp hp11 hp23 h23 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  by_cases h29 : 29 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_29 hp hp11 hp29 h29 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  by_cases h47 : 47 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_47 hp hp11 hp47 h47 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  by_cases h59 : 59 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_59 hp hp11 hp59 h59 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  by_cases h61 : 61 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_61 hp hp11 hp61 h61 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  by_cases h97 : 97 ∣ p / 10
  swap; exact Or.inl (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num) ord10_97 hp hp11 hp97 h97 (not_dvd_mod_ten_of_gt hp hp11 (by norm_num)))
  exact Or.inr (prod8_dvd h17 h19 h23 h29 h47 h59 h61 h97)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358318.main := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max 95 (max B1 B2), ?_⟩
  intro p hp hp11
  have hb95 : 95 ≤ max 95 (max B1 B2) := le_max_left _ _
  have hb1 : B1 ≤ max 95 (max B1 B2) := (le_max_left _ _).trans (le_max_right _ _)
  have hb2 : B2 ≤ max 95 (max B1 B2) := (le_max_right _ _).trans (le_max_right _ _)
  rcases bounded_or_div8 hp hp11 with h | hp8
  · exact widen_bound hb95 h
  by_cases hm7 : p % 10 = 7
  · exact widen_bound hb2 (hB2 p hp hp11 hm7 hp8)
  by_cases h7 : 7 ∣ p / 10
  · exact widen_bound hb1 (hB1 p hp hp11 hm7 (prod9_dvd h7 hp8))
  have hnd7 : ¬ 7 ∣ p % 10 := by
    obtain ⟨hpos, hlt⟩ := mod_ten_pos_lt_ten hp hp11
    intro hd
    have := Nat.le_of_dvd hpos hd
    omega
  exact widen_bound hb95 (composite_of_full_reptend (by norm_num) (by norm_num) (by norm_num)
    ord10_7 hp hp11 (by omega) h7 hnd7)

end OMA.R_oeis_a358318_R1
