import OMAReductions.R_oeis_a002385_R2
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Log

open OMA.S_oeis_a002385

private theorem smallPalPrimeLength {p : ℕ} (hp100 : 100 ≤ p) (hp : IsPalindromicPrime p)
    (hlen : (Nat.digits 10 p).length ≤ 13) :
    (Nat.digits 10 p).length = 3 ∨ (Nat.digits 10 p).length = 5 ∨
    (Nat.digits 10 p).length = 7 ∨ (Nat.digits 10 p).length = 9 ∨
    (Nat.digits 10 p).length = 11 ∨ (Nat.digits 10 p).length = 13 := by
  have hlo : 2 < (Nat.digits 10 p).length :=
    (Nat.lt_digits_length_iff (b := 10) (k := 2) (by decide) p).2 hp100
  rcases Nat.even_or_odd (Nat.digits 10 p).length with he | ⟨k, hk⟩
  · have hd := Nat.eleven_dvd_of_palindrome hp.2 he
    have h := (hp.1.dvd_iff_eq (by decide : (11 : ℕ) ≠ 1)).mp hd
    omega
  · omega

private theorem sameLengthBounds {p d : ℕ}
    (hd : (Nat.digits 10 p).length = d)
    (he : (Nat.digits 10 p).length = (Nat.digits 10 p.primeCounting).length)
    (hdpos : 0 < d) : p < 10 ^ d ∧ 10 ^ (d - 1) ≤ p.primeCounting := by
  refine ⟨?_, ?_⟩
  · simpa only [hd] using Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
  · apply (Nat.lt_digits_length_iff (b := 10) (k := d - 1) (by decide) p.primeCounting).1
    rw [← he, hd]
    omega

private def trialFactors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def trialPrime (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ d ∈ trialFactors, n = d ∨ n % d ≠ 0

private instance (n : ℕ) : Decidable (trialPrime n) := by
  unfold trialPrime
  infer_instance

private theorem trialFactors_cover : ∀ d < 32, Nat.Prime d → d ∈ trialFactors := by
  unfold trialFactors
  decide +kernel

private theorem trialPrime_iff {n : ℕ} (hn : n < 1000) : trialPrime n ↔ Nat.Prime n := by
  constructor
  · intro hn'
    by_contra hp
    have hn2 := hn'.1
    have hpos : 0 < n := by omega
    have hne : n ≠ 1 := by omega
    have hsq := Nat.minFac_sq_le_self hpos hp
    have hsmall : n.minFac < 32 := by
      by_contra hout
      have h32 : 32 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) _
      omega
    have hpmin := Nat.minFac_prime hne
    rcases hn'.2 n.minFac (trialFactors_cover _ hsmall hpmin) with h | h
    · exact hp (h.symm ▸ hpmin)
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases h : d ∣ n
    · have hne : d ≠ 1 := by
        rintro rfl
        simp [trialFactors] at hd
      exact Or.inl ((hp.dvd_iff_eq hne).mp h)
    · exact Or.inr fun hm => h (Nat.dvd_of_mod_eq_zero hm)

private theorem primeCountingTrial {n : ℕ} (hn : n < 1000) :
    n.primeCounting = Nat.count trialPrime (n + 1) := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨hlt, (trialPrime_iff (by omega)).2 hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨hlt, (trialPrime_iff (by omega)).1 hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem trialCountBlocks :
    Nat.count trialPrime 548 = 101 ∧
    Nat.count (fun k => trialPrime (548 + k)) 192 = 30 ∧
    Nat.count (fun k => trialPrime (740 + k)) 138 = 20 ∧
    Nat.count (fun k => trialPrime (878 + k)) 122 = 17 := by
  decide +kernel

private theorem trialCounts :
    Nat.count trialPrime 548 = 101 ∧
    Nat.count trialPrime 740 = 131 ∧
    Nat.count trialPrime 878 = 151 ∧
    Nat.count trialPrime 1000 = 168 := by
  obtain ⟨h0, h1, h2, h3⟩ := trialCountBlocks
  have ha : Nat.count trialPrime 740 = Nat.count trialPrime 548 +
      Nat.count (fun k => trialPrime (548 + k)) 192 := Nat.count_add trialPrime 548 192
  have hb : Nat.count trialPrime 878 = Nat.count trialPrime 740 +
      Nat.count (fun k => trialPrime (740 + k)) 138 := Nat.count_add trialPrime 740 138
  have hc : Nat.count trialPrime 1000 = Nat.count trialPrime 878 +
      Nat.count (fun k => trialPrime (878 + k)) 122 := Nat.count_add trialPrime 878 122
  exact ⟨h0, by omega, by omega, by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smallPalIndex : ∀ q < 169, 100 ≤ q →
    trialPrime q → (Nat.digits 10 q).Palindrome → q = 101 ∨ q = 131 ∨ q = 151 := by
  decide +kernel

private theorem primeIndexInjective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p.primeCounting = q.primeCounting) : p = q := by
  apply Nat.count_injective hp hq
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hp, if_pos hq] at he
  omega

private theorem noThreeDigitPalPrime {p : ℕ} (h1000 : p < 1000)
    (hq100 : 100 ≤ p.primeCounting) (hp : IsPalindromicPrime p)
    (hq : IsPalindromicPrime p.primeCounting) : False := by
  have hc999 : Nat.primeCounting 999 = 168 :=
    (primeCountingTrial (by decide : 999 < 1000)).trans trialCounts.2.2.2
  have hidx : p.primeCounting < 169 := by
    have h := Nat.monotone_primeCounting (show p ≤ 999 by omega)
    omega
  have htrial : trialPrime p.primeCounting := (trialPrime_iff (by omega)).2 hq.1
  rcases smallPalIndex _ hidx hq100 htrial hq.2 with h | h | h
  · have hc : Nat.primeCounting 547 = 101 :=
      (primeCountingTrial (by decide : 547 < 1000)).trans trialCounts.1
    have he := primeIndexInjective hp.1 (by norm_num : Nat.Prime 547) (h.trans hc.symm)
    exact (by decide : ¬ (Nat.digits 10 547).Palindrome) (he ▸ hp.2)
  · have hc : Nat.primeCounting 739 = 131 :=
      (primeCountingTrial (by decide : 739 < 1000)).trans trialCounts.2.1
    have he := primeIndexInjective hp.1 (by norm_num : Nat.Prime 739) (h.trans hc.symm)
    exact (by decide : ¬ (Nat.digits 10 739).Palindrome) (he ▸ hp.2)
  · have hc : Nat.primeCounting 877 = 151 :=
      (primeCountingTrial (by decide : 877 < 1000)).trans trialCounts.2.2.1
    have he := primeIndexInjective hp.1 (by norm_num : Nat.Prime 877) (h.trans hc.symm)
    exact (by decide : ¬ (Nat.digits 10 877).Palindrome) (he ▸ hp.2)

open Finset Nat

private theorem dyadic_step (n m k : ℕ) (hn : n ≤ m + m)
    (hk : 0 < k) (hm : 2^k ≤ m) :
    n.primeCounting ≤ m.primeCounting + (2*m)/k := by
  let S := (primesLE (m + m)) \ (primesLE m)
  have spec {p : ℕ} (h : p ∈ S) : p.Prime ∧ m < p ∧ p ≤ m + m := by
    obtain ⟨hl, hr⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hupper, hprime⟩ := Nat.mem_primesLE.mp hl
    exact ⟨hprime, lt_of_not_ge (fun hp => hr (Nat.mem_primesLE.mpr ⟨hp, hprime⟩)), hupper⟩
  have hd : (∏ p ∈ S, p) ∣ (m+m).choose m := by
    apply prod_primes_dvd
    · intro p hp
      exact (spec hp).1.prime
    · intro p hp
      obtain ⟨hprime, hl, hr⟩ := spec hp
      exact hprime.dvd_choose_add hl hl hr
  have hC : (m+m).choose m = m.centralBinom := by simp [Nat.centralBinom, two_mul]
  rw [hC] at hd
  have bound : 2^(k*S.card) ≤ 2^(2*m) := by
    calc
      2^(k*S.card) = ∏ p ∈ S, 2^k := by simp [pow_mul]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun p hp => hm.trans (spec hp).2.1.le)
      _ ≤ m.centralBinom := Nat.le_of_dvd (Nat.centralBinom_pos _) hd
      _ ≤ 4^m := Nat.centralBinom_le_four_pow m
      _ = 2^(2*m) := by simp [pow_mul]
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  have hcard : S.card ≤ 2*m/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hexp)
  have hsum : S.card + m.primeCounting = (m+m).primeCounting := by
    simpa only [Nat.primesLE_card_eq_primeCounting, S] using
      (Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono (Nat.le_add_right m m)))
  have := Nat.monotone_primeCounting hn
  omega

/-- Sum the central binomial upper bounds on successive halves of the interval. -/
private def pcUpper : ℕ → ℕ → ℕ
  | 0, n => n+1
  | fuel+1, n =>
    let m := (n+1)/2
    let k := m.log2
    if 0 < k ∧ 2^k ≤ m ∧ 32 ≤ n then pcUpper fuel m + 2*m/k else n+1

private theorem pc_le_upper (fuel n : ℕ) : n.primeCounting ≤ pcUpper fuel n := by
  induction fuel generalizing n with
  | zero => exact Nat.count_le Nat.Prime
  | succ fuel ih =>
    simp only [pcUpper]
    split
    · rename_i h
      exact (dyadic_step n ((n+1)/2) ((n+1)/2).log2 (by omega) h.1 h.2.1).trans
        (Nat.add_le_add_right (ih _) _)
    · exact Nat.count_le Nat.Prime

private theorem pcTenPow7 : Nat.primeCounting (10^7) < 10^6 :=
  (pc_le_upper 45 _).trans_lt (by decide +kernel)

private theorem pcTenPow9 : Nat.primeCounting (10^9) < 10^8 :=
  (pc_le_upper 45 _).trans_lt (by decide +kernel)

private theorem pcTenPow11 : Nat.primeCounting (10^11) < 10^10 :=
  (pc_le_upper 45 _).trans_lt (by decide +kernel)

private theorem pcTenPow13 : Nat.primeCounting (10^13) < 10^12 :=
  (pc_le_upper 45 _).trans_lt (by decide +kernel)

private abbrev sieveBase : ℕ := 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270
private abbrev sievePass (n : ℕ) : Prop := n < 234 ∨ Nat.gcd n sieveBase = 1

private theorem sieve_covers (p : ℕ) (hp : p.Prime) : sievePass p := by
  by_cases h : p < 234
  · exact Or.inl h
  · apply Or.inr
    have hc := hp.coprime_factorial_of_lt (by omega : 233 < p)
    exact hc.of_dvd_right (by decide +kernel : sieveBase ∣ Nat.factorial 233)

/-- Use blocks of length 1000 to bound reduction depth during kernel evaluation. -/
private def sieveBlocks : ℕ → ℕ
  | 0 => 0
  | k+1 => sieveBlocks k + Nat.count (fun t => sievePass (1000*k + t)) 1000

private theorem sieveBlocks_spec (k : ℕ) : Nat.count sievePass (1000*k) = sieveBlocks k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, sieveBlocks]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem pcTenPow5 : Nat.primeCounting (10^5) < 10^4 := by
  have sub : Nat.count Nat.Prime 100001 ≤ Nat.count sievePass 100001 :=
    Nat.count_mono_left (fun p _ hp => sieve_covers p hp)
  change Nat.count Nat.Prime 100001 < 10000
  apply lt_of_le_of_lt sub
  have hc : Nat.count sievePass 100000 = sieveBlocks 100 := sieveBlocks_spec 100
  rw [show (100001:ℕ) = 100000+1 by decide, Nat.count_succ, hc]
  have tail : ¬sievePass 100000 := by decide +kernel
  rw [if_neg tail, Nat.add_zero]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002385_R2.H1 := by
  intro p hp100 hp hq he hlen
  rcases smallPalPrimeLength hp100 hp hlen with hd | hd | hd | hd | hd | hd
  · have h := sameLengthBounds hd he (by decide)
    exact noThreeDigitPalPrime (by simpa using h.1) (by simpa using h.2) hp hq
  · have h := sameLengthBounds hd he (by decide)
    exact (not_lt_of_ge h.2) ((Nat.monotone_primeCounting h.1.le).trans_lt pcTenPow5)
  · have h := sameLengthBounds hd he (by decide)
    exact (not_lt_of_ge h.2) ((Nat.monotone_primeCounting h.1.le).trans_lt pcTenPow7)
  · have h := sameLengthBounds hd he (by decide)
    exact (not_lt_of_ge h.2) ((Nat.monotone_primeCounting h.1.le).trans_lt pcTenPow9)
  · have h := sameLengthBounds hd he (by decide)
    exact (not_lt_of_ge h.2) ((Nat.monotone_primeCounting h.1.le).trans_lt pcTenPow11)
  · have h := sameLengthBounds hd he (by decide)
    exact (not_lt_of_ge h.2) ((Nat.monotone_primeCounting h.1.le).trans_lt pcTenPow13)
