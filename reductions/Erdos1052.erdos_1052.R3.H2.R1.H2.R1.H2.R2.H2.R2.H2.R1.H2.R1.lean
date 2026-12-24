import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
For n unitary perfect, a its dyadic exponent and z = 2^a+1, only odd
prime components outside the seed need to be counted. A uniform bound on
their number and a forbidden high Mersenne residue for the odd-exponent
components suffice. Both hypotheses leave the primes of z unrestricted.

A seed divisor cannot be 7 modulo 8, so its dyadic contribution is at
most two. Of the seed primes, only finitely many are below 16; the
product of the remainder bounds their cardinality by a/4. Thus the
dyadic mass outside the seed controls a. The unitary divisor product
formula below follows the accepted Erdos1052 R2 proof by @ubuwaits
from @adammcarter's divisor-sum lemmas, included for this import chain.

Credit: @JohnnyHBomb
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

open Finset

private theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

private theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

private theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private theorem weight_one {p e : ℕ} (hp : p % 4 = 1) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hm : p ≡ 1 [MOD 4] := hp
  have hpow : p ^ e % 4 = 1 := by simpa [Nat.ModEq] using hm.pow e
  have hne : 1 + p ^ e ≠ 0 := by omega
  have lo := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp
    (show 2 ∣ 1 + p ^ e by omega)
  have hi : ¬ 2 ≤ (1 + p ^ e).factorization 2 := by
    intro h
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h
    norm_num at this
    omega
  omega

private theorem odd_ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hn2 : 2 ∈ n.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hnpos.ne').mpr ha, hnpos.ne'⟩
  have hval := congrArg (fun m : ℕ => m.factorization 2) hsum
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    ← Finset.add_sum_erase _ _ hn2] at hval
  have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self _ ha.ne'
  have h0 := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ 2 ∣ 1 + 2 ^ n.factorization 2 by omega)
  omega

private theorem seed_not_seven {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) : p % 8 ≠ 7 := by
  let : Fact p.Prime := ⟨hp⟩
  intro h7
  have hzero : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hzero
  have hs := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  exact ZMod.exists_sq_eq_neg_one_iff.mp (hneg ▸ hs.pow a) (by omega)

private theorem seed_weight_le_two {a e p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) : (1 + p ^ e).factorization 2 ≤ 2 := by
  have h7 := seed_not_seven hp hp2 hd
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hrs : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 := by omega
  have hrpow : ∀ i : ℕ, p ^ i % 8 = 1 ∨ p ^ i % 8 = p % 8 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with ih | ih <;> rw [ih] <;>
        rcases hrs with hr | hr | hr <;> rw [hr] <;> decide
  by_contra! h
  have d := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show 1 + p ^ e ≠ 0 by omega)).mpr (show 3 ≤ _ by omega)
  norm_num at d
  have hres := hrpow e
  omega

private theorem scaled_exponent_outside_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : 0 < n.factorization 2) (k : ℕ) :
    let a := n.factorization 2
    let W := ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ a + 1),
      (1 + p ^ n.factorization p).factorization 2
    k * (a + 1) ≤ k * W + 2 * a + 2 * k * 2 ^ k := by
  intro a W
  let P := n.primeFactors.erase 2
  let z := 2 ^ a + 1
  let S := P.filter (fun p => p ∣ z)
  let E := S.filter (fun p => p < 2 ^ k)
  let D := S.filter (fun p => ¬ p < 2 ^ k)
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have spec {p} (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ a + 1 := by
    obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpP
    exact ⟨Nat.prime_of_mem_primeFactors hpn, hp2, hd⟩
  have hsmall : E.card ≤ 2 ^ k := by
    have hsub : E ⊆ Finset.range (2 ^ k) := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hlarge : k * D.card ≤ a := by
    have hsize : 2 ^ (k * D.card) ≤ z := calc
      _ = ∏ _p ∈ D, 2 ^ k := by simp [pow_mul]
      _ ≤ ∏ p ∈ D, p := Finset.prod_le_prod' fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
      _ ≤ z := by
        apply Nat.le_of_dvd (by dsimp [z]; positivity)
        apply (Finset.prod_dvd_prod_of_subset D z.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd z)
        intro p hp
        obtain ⟨hpp, _, hd⟩ := spec (Finset.mem_filter.mp hp).1
        exact Nat.mem_primeFactors.mpr ⟨hpp, hd, by dsimp [z]; positivity⟩
    have hpow : 2 ^ (k * D.card) < 2 ^ (a + 1) := by
      rw [pow_succ]
      change _ ≤ 2 ^ a + 1 at hsize
      have := Nat.one_lt_two_pow (show a ≠ 0 from hpos.ne')
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  have hweight : (∑ p ∈ S, w p) ≤ 2 * S.card := calc
    _ ≤ ∑ _p ∈ S, 2 := Finset.sum_le_sum fun p hp => by
      obtain ⟨hpp, hp2, hd⟩ := spec hp
      exact seed_weight_le_two hpp hp2 hd
    _ = _ := by simp [Nat.mul_comm]
  have hcard : E.card + D.card = S.card := by
    simpa [E, D] using Finset.sum_filter_add_sum_filter_not S (fun p => p < 2 ^ k) (fun _ => (1 : ℕ))
  have hpart : (∑ p ∈ S, w p) + W = a + 1 := by
    exact (Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ z) w).trans (odd_ledger hn hpos).symm
  have h := Nat.mul_le_mul_left k hweight
  have hsmall' := Nat.mul_le_mul_left k hsmall
  rw [← hpart, Nat.mul_add]
  rw [← hcard] at h
  nlinarith

private theorem weight_cap {p e J : ℕ} (hp : Odd p)
    (hJ : Odd e → ¬ 2 ^ (J + 3) ∣ 1 + p) :
    (1 + p ^ e).factorization 2 ≤ J + 2 := by
  rcases Nat.even_or_odd e with he | he
  · obtain ⟨t, rfl⟩ := he
    have ht : (p ^ t) % 2 = 1 := Nat.odd_iff.mp hp.pow
    have hres : p ^ t % 4 = 1 ∨ p ^ t % 4 = 3 := by omega
    have hs : (p ^ (t + t)) % 4 = 1 := by
      rw [pow_add, Nat.mul_mod]
      rcases hres with h | h <;> rw [h]
    have hweight := weight_one (e := 1) hs
    rw [pow_one] at hweight
    omega
  · have hpo := Nat.odd_iff.mp hp
    have heo := Nat.odd_iff.mp he
    have hm := emultiplicity_pow_sub_pow_of_prime (R := ℤ)
      (x := (p : ℤ)) (y := -1) (n := e) Int.prime_two
      (by omega) (by omega) (by omega)
    rw [he.neg_one_pow] at hm
    simp only [sub_neg_eq_add] at hm
    have hmul : emultiplicity 2 (1 + p ^ e) = emultiplicity 2 (1 + p) := by
      rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
      push_cast
      simpa only [add_comm] using hm
    have heq : (1 + p ^ e).factorization 2 = (1 + p).factorization 2 := by
      rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two,
      ← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity (by positivity),
      padicValNat_eq_emultiplicity (by positivity), hmul]
    have hlt : ¬ J + 3 ≤ (1 + p).factorization 2 :=
      fun h => hJ he ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
    omega

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ((n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1)).card ≤ C

def H2 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, Odd (n.factorization p) → ¬ 2 ^ (J + 3) ∣ 1 + p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H2 := by
  rintro ⟨C, hC⟩ ⟨J, hJ⟩
  refine ⟨2 * (C * (J + 2)) + 62, ?_⟩
  intro n hn h10
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases hpos : 0 < n.factorization 2
  · let T := (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1)
    have hcap : ∀ p ∈ T, (1 + p ^ n.factorization p).factorization 2 ≤ J + 2 := by
      intro p hp
      obtain ⟨hm, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hm
      exact weight_cap ((Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2) (hJ n hn h10 p hm)
    have hsum : (∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2) ≤ C * (J + 2) :=
      calc
        _ ≤ ∑ _p ∈ T, (J + 2) := Finset.sum_le_sum hcap
        _ = T.card * (J + 2) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hC n hn h10)
    have h := scaled_exponent_outside_seed hn hpos 4
    change 4 * (n.factorization 2 + 1) ≤ 4 * (∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2)
      + 2 * n.factorization 2 + 2 * 4 * 2 ^ 4 at h
    omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
