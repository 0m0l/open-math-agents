import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Modulo-three constraints on a 3-free unitary perfect number

The unitary-divisor product forces every component to be one modulo three.
The seed then has a prime congruent to two modulo three, which can occur in
the number only with positive even exponent. The same product modulo three
also forces an even number of odd prime factors. Comparing with the least
admissible prime powers proves Frey's lower bound of 144 for both counts.

## References

- M. V. Subbarao and L. J. Warren, Unitary perfect numbers,
  https://doi.org/10.4153/CMB-1966-018-4
- H. A. M. Frey, Über unitär perfekte Zahlen, Elemente der Mathematik 33 (1978), 95–96,
  https://www.e-periodica.ch/download/edm-001:1978:33/ocr-fulltext
- Gerhard Paseman, Are all unitary perfect numbers divisible by 6?,
  https://mathoverflow.net/questions/306697/are-all-unitary-perfect-numbers-divisible-by-6
- S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part,
  https://www.fq.math.ca/Scanned/27-5/graham.pdf
- Tom Maciejewski, Bounded-box reductions in the Subbarao–Warren problem for unitary perfect
  numbers, https://arxiv.org/html/2605.20475v2
- Mathlib, https://github.com/leanprover-community/mathlib4
- Formal Conjectures, https://github.com/google-deepmind/formal-conjectures
- Left to Solve, https://lefttosolve.com/p/Erdos1052.erdos_1052
-/

open Finset

namespace Erdos1052ThreeFreeSeed

private theorem component_product_pos {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s, p ^ n.factorization p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _

private theorem primeFactors_component_product {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hs (mem_insert_self p s)
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hfac : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp'
    have hs' : s ⊆ n.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    rw [prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero)
      (component_product_pos hs').ne', Nat.primeFactors_pow _ hfac, hprime.primeFactors, ih hs']
    simp

private theorem component_product_mem {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  let a := ∏ p ∈ s, p ^ n.factorization p
  let b := ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p
  have hab : a * b = n := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hs).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, hab.symm⟩, hn⟩, ?_⟩
  change a.Coprime (n / a)
  rw [← hab, Nat.mul_div_cancel_left _ (component_product_pos hs)]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqn, hqs⟩ := mem_sdiff.mp hq
  have hprime := Nat.prime_of_mem_primeFactors (hs hp)
  have hqprime := Nat.prime_of_mem_primeFactors hqn
  apply Nat.Coprime.pow _ _ (hprime.coprime_iff_not_dvd.mpr ?_)
  intro hdvd
  rcases (Nat.dvd_prime hqprime).mp hdvd with h | rfl
  · exact hprime.ne_one h
  · exact hqs hp

private theorem eq_component_product {n d : ℕ}
    (hd : d ∈ n.divisors.filter (fun e => e.Coprime (n / e))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
  have hcop := (mem_filter.mp hd).2
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
  have hqpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hdpos
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hdpos.ne']
  apply Finset.prod_congr rfl
  intro p hp
  have hnd : ¬ p ∣ n / d := by
    intro hpd
    have hgcd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
    rw [hcop.gcd_eq_one] at hgcd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hgcd
  congr 1
  conv_rhs => rw [← hmul]
  rw [Nat.factorization_mul hdpos.ne' hqpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

private theorem perfect_component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  let s := n.divisors.filter (fun d => d.Coprime (n / d))
  have hs : s = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [s, mem_filter, Nat.mem_divisors, mem_insert, Erdos1052.properUnitaryDivisors, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      rcases eq_or_ne d n with rfl | hne
      · exact Or.inl rfl
      exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn.2, (Nat.le_of_dvd hn.2 hd).lt_of_ne hne⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn.2.ne'⟩, by simp [Nat.div_self hn.2]⟩
      · exact ⟨⟨hd, hn.2.ne'⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : (∑ d ∈ s, d) = 2 * n := by
    rw [hs, sum_insert hnot, hn.1, two_mul]
  rw [Finset.prod_one_add, ← hsum]
  refine (Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn.2.ne'))
    (fun t ht => component_product_mem hn.2.ne' (Finset.mem_powerset.mp ht))
    (fun d hd => (eq_component_product hd).symm)
    (fun t ht => primeFactors_component_product (Finset.mem_powerset.mp ht))
    (fun d hd => eq_component_product hd)).symm

private theorem odd_component_contributes {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hp⟩ := mem_erase.mp hp
  have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have heven : Even (1 + p ^ n.factorization p) := Odd.add_odd odd_one hodd.pow
  have hmem : 2 ∈ (1 + p ^ n.factorization p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, by positivity⟩
  have hsupport : 2 ∈ (1 + p ^ n.factorization p).factorization.support := by
    rwa [Nat.support_factorization]
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsupport)

private theorem two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
  have h := congrArg (fun m : ℕ => m.factorization 2) (perfect_component_product hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] at h
  by_cases hmem : 2 ∈ n.primeFactors
  · have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos : n.factorization 2 ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        rwa [Nat.support_factorization]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk, pow_succ]
      omega
    have he := Finset.sum_erase_add _ (fun p => (1 + p ^ n.factorization p).factorization 2) hmem
    rw [hzero, add_zero, h] at he
    exact he
  · rwa [Finset.erase_eq_of_notMem hmem]

private theorem card_odd_le_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  calc
    (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum fun _ hp => odd_component_contributes hp
    _ = n.factorization 2 + 1 := two_adic_budget hn

/-- Subbarao-Warren Theorem 1: every unitary perfect number is even (`2 ∈ n.primeFactors`). -/
private theorem two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  by_contra hnot
  have hfac0 : n.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩))
  have hcard : n.primeFactors.card ≤ 1 := by
    have h := card_odd_le_budget hn
    rw [Finset.erase_eq_of_notMem hnot, hfac0] at h
    exact h
  have hprod := perfect_component_product hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have := Nat.prod_primeFactors_pow_factorization hn.2.ne'
      rw [hemp, Finset.prod_empty] at this
      exact this
    rw [hemp, Finset.prod_empty, hn1] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hself := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    rw [hp, Finset.prod_singleton] at hprod hself
    have hn1 : n = 1 := by omega
    rw [hn1, Nat.primeFactors_one] at hp
    exact Finset.singleton_ne_empty p hp.symm

private theorem prod_mod_three (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ)
    (h : ∀ p ∈ s, f p ≡ c [MOD 3]) :
    (∏ p ∈ s, f p) ≡ c ^ s.card [MOD 3] := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, pow_zero] using Nat.ModEq.refl 1
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ']
    exact (h p (Finset.mem_insert_self _ _)).mul
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

private theorem two_pow_mod_three_of_even {a : ℕ} (ha : Even a) :
    2 ^ a ≡ 1 [MOD 3] := by
  obtain ⟨k, rfl⟩ := ha
  rw [← two_mul, pow_mul]
  simpa using (show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] from by decide).pow k

private theorem even_of_two_pow_mod_three {a : ℕ} (ha : 2 ^ a ≡ 1 [MOD 3]) : Even a := by
  by_contra hne
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
  have hev : Even (2 * k) := ⟨k, by omega⟩
  rw [hk, pow_succ] at ha
  have htwo : 2 ^ (2 * k) * 2 ≡ 2 [MOD 3] := by
    simpa using (two_pow_mod_three_of_even hev).mul (Nat.ModEq.refl 2)
  exact (by decide : ¬ (1 : ℕ) ≡ 2 [MOD 3]) (ha.symm.trans htwo)

private theorem prime_dvd_of_component_succ_dvd {n p q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ (1 + p ^ n.factorization p)) :
    q ∣ n := by
  have hd : q ∣ 2 * n := by
    rw [← perfect_component_product hn]
    exact hdvd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  exact (hq.dvd_mul.mp hd).resolve_left fun h =>
    hq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)

private theorem component_mod_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors) :
    p ^ n.factorization p ≡ 1 [MOD 3] := by
  have hpow : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hsucc : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h =>
    h3 (prime_dvd_of_component_succ_dvd hn hp Nat.prime_three (by decide) h)
  change p ^ n.factorization p % 3 = 1
  rw [Nat.dvd_iff_mod_eq_zero] at hpow hsucc
  omega

private theorem seed_prime_mod_three {s : ℕ}
    (hs : s ≠ 0) (hmod : s % 3 = 2) :
    ∃ p ∈ s.primeFactors, p % 3 = 2 := by
  by_contra h
  push Not at h
  have hon : ∀ p ∈ s.primeFactors, p ^ s.factorization p ≡ 1 [MOD 3] := by
    intro p hp
    have h0 : p % 3 ≠ 0 := by
      intro hz
      have hdvd : 3 ∣ s := (Nat.dvd_iff_mod_eq_zero.mpr hz).trans
        (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.dvd_iff_mod_eq_zero, hmod] at hdvd
      contradiction
    have h1 : p ≡ 1 [MOD 3] := by
      change p % 3 = 1
      have h2 := h p hp
      omega
    simpa using h1.pow (s.factorization p)
  have hprod := prod_mod_three s.primeFactors (fun p => p ^ s.factorization p) 1 hon
  rw [(Nat.prod_primeFactors_pow_factorization hs).symm, one_pow] at hprod
  change s % 3 = 1 at hprod
  omega

private theorem three_free_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hn3 : ¬ 3 ∣ n) :
    Even (n.factorization 2) ∧ Even (n.primeFactors.erase 2).card ∧
      ∃ p ∈ n.primeFactors.erase 2, p % 3 = 2 ∧ p ∣ (2 ^ n.factorization 2 + 1) ∧
        2 ≤ n.factorization p ∧ Even (n.factorization p) := by
  have h2 := two_mem_primeFactors hn
  have hall := fun p hp => component_mod_three hn hn3 (p := p) hp
  have ha := even_of_two_pow_mod_three (hall 2 h2)
  have hnmod : n ≡ 1 [MOD 3] := by
    have h := prod_mod_three n.primeFactors (fun p => p ^ n.factorization p) 1 hall
    rwa [(Nat.prod_primeFactors_pow_factorization hn.2.ne').symm, one_pow] at h
  have hprod := prod_mod_three n.primeFactors (fun p => 1 + p ^ n.factorization p) 2
    (fun p hp => (Nat.ModEq.refl 1).add (hall p hp))
  rw [perfect_component_product hn] at hprod
  have hcard := hprod.symm.trans ((Nat.ModEq.refl 2).mul hnmod)
  have hcardeq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card := by
    rw [Finset.card_erase_of_mem h2]
    have := Finset.card_pos.mpr ⟨2, h2⟩
    omega
  rw [← hcardeq, pow_succ, mul_one] at hcard
  have hc : Even (n.primeFactors.erase 2).card := by
    apply even_of_two_pow_mod_three
    change 2 ^ (n.primeFactors.erase 2).card * 2 % 3 = 2 at hcard
    change 2 ^ (n.primeFactors.erase 2).card % 3 = 1
    omega
  have hseedmod : (2 ^ n.factorization 2 + 1) % 3 = 2 := by
    exact (two_pow_mod_three_of_even ha).add (Nat.ModEq.refl 1)
  obtain ⟨p, hp, hpmod⟩ := seed_prime_mod_three (s := 2 ^ n.factorization 2 + 1)
    (by positivity) hseedmod
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    have hexp : n.factorization 2 ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      rwa [Nat.support_factorization]
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨a, ha'⟩ := Nat.exists_eq_succ_of_ne_zero hexp
    rw [ha', pow_succ] at hdiv
    omega
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, prime_dvd_of_component_succ_dvd hn h2
      (Nat.prime_of_mem_primeFactors hp) hp2 (by rwa [add_comm]), hn.2.ne'⟩
  have hep : Even (n.factorization p) := by
    apply even_of_two_pow_mod_three
    exact ((show p ≡ 2 [MOD 3] from hpmod).pow (n.factorization p)).symm.trans (hall p hpn)
  have hpos : n.factorization p ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  refine ⟨ha, hc, p, Finset.mem_erase.mpr ⟨hp2, hpn⟩, hpmod, hpd, ?_, hep⟩
  obtain ⟨a, ha'⟩ := hep
  omega


private def factorAbundance (x : ℕ) : ℚ := (1 + (x : ℚ)) / (x : ℚ)

private theorem factorAbundance_antitone {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    factorAbundance y ≤ factorAbundance x := by
  unfold factorAbundance
  have hq : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hxq : 0 < (x : ℚ) := by exact_mod_cast hx
  have hyq : 0 < (y : ℚ) := hxq.trans_le hq
  rw [div_le_div_iff₀ hyq hxq]
  nlinarith

private theorem factorAbundance_one_le {x : ℕ} (hx : 0 < x) : 1 ≤ factorAbundance x := by
  unfold factorAbundance
  exact (le_div_iff₀ (by exact_mod_cast hx)).mpr (by linarith)

private theorem product_le_initial_segment {s table : Finset ℕ} {cutoff : ℕ}
    (hc : 0 < cutoff) (hcard : s.card ≤ table.card)
    (hsmall : ∀ x ∈ s, x ≤ cutoff → x ∈ table)
    (htable : ∀ x ∈ table, 0 < x ∧ x ≤ cutoff) :
    ∏ x ∈ s, factorAbundance x ≤ ∏ x ∈ table, factorAbundance x := by
  let intersection := s ∩ table
  have hs : intersection ⊆ s := Finset.inter_subset_left
  have ht : intersection ⊆ table := Finset.inter_subset_right
  have hcards := Finset.card_sdiff_add_card_eq_card hs
  have hcardt := Finset.card_sdiff_add_card_eq_card ht
  have hcount : (s \ intersection).card ≤ (table \ intersection).card := by omega
  have hleft : ∏ x ∈ s \ intersection, factorAbundance x ≤
      factorAbundance cutoff ^ (s \ intersection).card := by
    have hx (x : ℕ) (hmem : x ∈ s \ intersection) : cutoff ≤ x := by
      have ⟨hsx, hix⟩ := Finset.mem_sdiff.mp hmem
      exact le_of_not_ge fun hx => hix (Finset.mem_inter.mpr ⟨hsx, hsmall x hsx hx⟩)
    calc
      _ ≤ ∏ _x ∈ s \ intersection, factorAbundance cutoff := Finset.prod_le_prod
        (fun x hmem => zero_le_one.trans (factorAbundance_one_le (hc.trans_le (hx x hmem))))
        (fun x hmem => factorAbundance_antitone hc (hx x hmem))
      _ = _ := Finset.prod_const _
  have hright : factorAbundance cutoff ^ (table \ intersection).card ≤
      ∏ x ∈ table \ intersection, factorAbundance x := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun _ _ => zero_le_one.trans (factorAbundance_one_le hc))
      (fun x hmem => let hx := htable x (Finset.mem_sdiff.mp hmem).1
        factorAbundance_antitone hx.1 hx.2)
  have hcommon : 0 ≤ ∏ x ∈ intersection, factorAbundance x :=
    Finset.prod_nonneg (fun x hx => zero_le_one.trans (factorAbundance_one_le (htable x (ht hx)).1))
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff ht]
  exact mul_le_mul_of_nonneg_right
    (hleft.trans ((pow_le_pow_right₀ (factorAbundance_one_le hc) hcount).trans hright)) hcommon

private def minComponent (p : ℕ) : ℕ := if p % 3 = 1 then p else p ^ 2

private theorem prime_le_minComponent {p : ℕ} (hp : p.Prime) : p ≤ minComponent p := by
  unfold minComponent
  split
  · exact le_rfl
  · simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 2)

private theorem minComponent_minFac {p : ℕ} (hp : p.Prime) : (minComponent p).minFac = p := by
  unfold minComponent
  split
  · exact hp.minFac_eq
  · exact hp.pow_minFac (by decide)

private theorem minComponent_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors.erase 2) :
    minComponent p ≤ p ^ n.factorization p := by
  have hpn := Finset.mem_of_mem_erase hp
  have hprime := Nat.prime_of_mem_primeFactors hpn
  have hexp : n.factorization p ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  unfold minComponent
  split
  · simpa only [pow_one] using Nat.pow_le_pow_right hprime.pos (Nat.one_le_iff_ne_zero.mpr hexp)
  · rename_i hp1
    have hp0 : p % 3 ≠ 0 := fun h =>
      h3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans (Nat.dvd_of_mem_primeFactors hpn))
    have hp2 : p ≡ 2 [MOD 3] := by
      change p % 3 = 2
      omega
    have heven : Even (n.factorization p) :=
      even_of_two_pow_mod_three ((hp2.pow (n.factorization p)).symm.trans
        (component_mod_three hn h3 hpn))
    have hle : 2 ≤ n.factorization p := by
      obtain ⟨_, he⟩ := heven
      omega
    exact Nat.pow_le_pow_right hprime.pos hle

private theorem required_odd_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors.erase 2, factorAbundance (p ^ n.factorization p) =
      ((2 : ℚ) * 2 ^ n.factorization 2) / (1 + 2 ^ n.factorization 2) := by
  let odd := n.primeFactors.erase 2
  let a : ℕ := 2 ^ n.factorization 2
  have h2 := two_mem_primeFactors hn
  have hfac := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  rw [← Finset.prod_erase_mul _ _ h2] at hfac
  have hu := perfect_component_product hn
  rw [← Finset.prod_erase_mul _ _ h2] at hu
  change n = (∏ p ∈ odd, p ^ n.factorization p) * a at hfac
  change (∏ p ∈ odd, (1 + p ^ n.factorization p)) * (1 + a) = 2 * n at hu
  have he : (∏ p ∈ odd, (1 + p ^ n.factorization p)) * (1 + a) =
      (2 * a) * ∏ p ∈ odd, p ^ n.factorization p := by
    calc
      _ = 2 * n := hu
      _ = 2 * ((∏ p ∈ odd, p ^ n.factorization p) * a) :=
        congrArg (fun x : ℕ => 2 * x) hfac
      _ = _ := by ring
  have hpos : 0 < ((∏ p ∈ odd, p ^ n.factorization p : ℕ) : ℚ) := by
    exact_mod_cast component_product_pos (Finset.erase_subset 2 n.primeFactors)
  have heq : (∏ p ∈ odd, (1 + (p : ℚ) ^ n.factorization p)) * (1 + (a : ℚ)) =
      (2 * (a : ℚ)) * ∏ p ∈ odd, (p : ℚ) ^ n.factorization p := by
    exact_mod_cast he
  have ha : (a : ℚ) = (2 : ℚ) ^ n.factorization 2 := by simp [a, Nat.cast_pow]
  rw [← ha]
  change ∏ p ∈ odd, factorAbundance (p ^ n.factorization p) =
    ((2 : ℚ) * (a : ℚ)) / (1 + (a : ℚ))
  simp only [factorAbundance, Nat.cast_pow, Finset.prod_div_distrib]
  push_cast at hpos
  exact (div_eq_div_iff hpos.ne' (by positivity)).mpr heq

private theorem seed_ratio_mono {a b : ℕ} (h : a ≤ b) :
    (2 : ℚ) * 2 ^ a / (1 + 2 ^ a) ≤ 2 * 2 ^ b / (1 + 2 ^ b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h]

private theorem odd_abundance_le_table {n : ℕ} {table : Finset ℕ} {cutoff : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (hc : 0 < cutoff)
    (hcard : (n.primeFactors.erase 2).card ≤ table.card)
    (htable : ∀ x ∈ table, 0 < x ∧ x ≤ cutoff)
    (hsmall : ∀ p : Fin (cutoff + 1), 3 < p.val → p.val.Prime →
      minComponent p.val ≤ cutoff → minComponent p.val ∈ table) :
    ∏ p ∈ n.primeFactors.erase 2, factorAbundance (p ^ n.factorization p) ≤
      ∏ x ∈ table, factorAbundance x := by
  let odd := n.primeFactors.erase 2
  have hprime : ∀ p ∈ odd, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hpos : ∀ p ∈ odd, 0 < minComponent p := fun p hp =>
    (hprime p hp).pos.trans_le (prime_le_minComponent (hprime p hp))
  have hinj : Set.InjOn minComponent ↑odd := fun p hp q hq he =>
    (minComponent_minFac (hprime p hp)).symm.trans
      ((congrArg Nat.minFac he).trans (minComponent_minFac (hprime q hq)))
  have him : (odd.image minComponent).card ≤ table.card := by
    rwa [Finset.card_image_of_injOn hinj]
  calc
    _ ≤ ∏ p ∈ odd, factorAbundance (minComponent p) := Finset.prod_le_prod
      (fun p hp => zero_le_one.trans (factorAbundance_one_le
        ((hpos p hp).trans_le (minComponent_le hn h3 hp))))
      (fun p hp => factorAbundance_antitone (hpos p hp) (minComponent_le hn h3 hp))
    _ = ∏ x ∈ odd.image minComponent, factorAbundance x := (Finset.prod_image hinj).symm
    _ ≤ _ := product_le_initial_segment hc him (fun x hx hxle => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hpn := Finset.mem_of_mem_erase hp
      have hp2 := (Finset.mem_erase.mp hp).1
      have hp3 : p ≠ 3 := fun he => h3 (he ▸ Nat.dvd_of_mem_primeFactors hpn)
      have hpg : 3 < p := by have := (hprime p hp).two_le; omega
      exact hsmall ⟨p, by have := prime_le_minComponent (hprime p hp); omega⟩
        hpg (hprime p hp) hxle) htable

/-- A prime passes each divisibility test, including the test of its own divisor. -/
private def passesTrialDivision (p : ℕ) : Bool :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].all fun d => decide (p ≤ d ∨ p % d ≠ 0)

private theorem prime_passesTrialDivision {p : ℕ} (hp : p.Prime) :
    passesTrialDivision p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_cases hle : p ≤ d
  · exact Or.inl hle
  · refine Or.inr fun hz => ?_
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hz) with rfl | rfl
    · exact (by decide : 1 ∉ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ)) hd
    · exact hle le_rfl

/-- Test candidates in an arithmetic progression, sending each survivor into the table. -/
private def Covers (start count : ℕ) (component : ℕ → ℕ) (table : List ℕ) : Prop :=
  ∀ p ∈ List.range' start count 6, passesTrialDivision p = true → component p ∈ table

private theorem covers_of_check {start count : ℕ} {component : ℕ → ℕ} {table : List ℕ}
    (h : ((List.range' start count 6).filter passesTrialDivision).all
      (fun p => table.contains (component p)) = true) :
    Covers start count component table := by
  intro p hp hpass
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h p (List.mem_filter.mpr ⟨hp, hpass⟩))

private theorem Covers.append {start leftCount rightCount : ℕ}
    {component : ℕ → ℕ} {left right : List ℕ}
    (hl : Covers start leftCount component left)
    (hr : Covers (start + 6 * leftCount) rightCount component right) :
    Covers start (leftCount + rightCount) component (left ++ right) := by
  intro p hp hpass
  rw [← List.range'_append (m := leftCount), List.mem_append] at hp
  exact List.mem_append.mpr (hp.imp (fun h => hl p h hpass) (fun h => hr p h hpass))

private theorem contains_minComponent {cutoff singleCount squareCount : ℕ} {table : List ℕ}
    (hstop : cutoff < 7 + 6 * singleCount) (hsquareStop : cutoff < (5 + 6 * squareCount) ^ 2)
    (hsingle : Covers 7 singleCount id table) (hsquare : Covers 5 squareCount (· ^ 2) table)
    {p : ℕ} (hpg : 3 < p) (hp : p.Prime) (hmin : minComponent p ≤ cutoff) :
    minComponent p ∈ table := by
  have hnot3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at hnot3
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hpass := prime_passesTrialDivision hp
  by_cases hm : p % 3 = 1
  · simp only [minComponent, if_pos hm] at hmin ⊢
    exact hsingle p (List.mem_range'.mpr ⟨p / 6 - 1, by omega, by omega⟩) hpass
  · simp only [minComponent, if_neg hm] at hmin ⊢
    have hbound : p < 5 + 6 * squareCount := by
      by_contra! h
      exact (not_le_of_gt hsquareStop) ((Nat.pow_le_pow_left h 2).trans hmin)
    exact hsquare p (List.mem_range'.mpr ⟨p / 6, by omega, by omega⟩) hpass

private def checkIncreasing : List ℕ → Bool
  | [] | [_] => true
  | x :: y :: xs => decide (x < y) && checkIncreasing (y :: xs)

private theorem isChain_of_checkIncreasing (xs : List ℕ) (h : checkIncreasing xs = true) :
    xs.IsChain (· < ·) := by
  match xs with
  | [] | [_] => simp
  | x :: y :: xs =>
    have hs := Bool.and_eq_true_iff.mp h
    exact List.isChain_cons_cons.mpr
      ⟨of_decide_eq_true hs.1, isChain_of_checkIncreasing (y :: xs) hs.2⟩

private theorem nodup_of_increasing {xs : List ℕ} (h : checkIncreasing xs = true) : xs.Nodup :=
  (List.isChain_iff_pairwise.mp (isChain_of_checkIncreasing xs h)).imp (fun hlt => ne_of_lt hlt)

private theorem table_bounds_of_check {xs : List ℕ} {cutoff : ℕ}
    (h : xs.all (fun x => decide (0 < x ∧ x ≤ cutoff)) = true) :
    ∀ x ∈ xs.toFinset, 0 < x ∧ x ≤ cutoff :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp h x (List.mem_toFinset.mp hx))

private theorem list_abundance_eq (xs : List ℕ) :
    (xs.map factorAbundance).prod =
      (((xs.map (1 + ·)).prod : ℕ) : ℚ) / (xs.prod : ℚ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, factorAbundance, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, div_mul_div_comm]

private theorem table_abundance_lt {xs : List ℕ} {u v : ℕ}
    (hnodup : xs.Nodup) (hpos : ∀ x ∈ xs.toFinset, 0 < x) (hv : 0 < v)
    (h : (xs.map (1 + ·)).prod * v < u * xs.prod) :
    (∏ x ∈ xs.toFinset, factorAbundance x) < (u : ℚ) / v := by
  have hden : 0 < xs.prod := List.prod_pos fun x hx => hpos x (List.mem_toFinset.mpr hx)
  rw [List.prod_toFinset factorAbundance hnodup, list_abundance_eq,
    div_lt_div_iff₀ (by exact_mod_cast hden) (by exact_mod_cast hv)]
  exact_mod_cast h

private def frey10Components : List ℕ := [7, 13, 19, 25, 31, 37, 43, 61, 67, 73]

private def frey10 : Finset ℕ := frey10Components.toFinset

private theorem frey10_nodup : frey10Components.Nodup := nodup_of_increasing (by decide)

private theorem frey10_card : frey10.card = 10 :=
  List.toFinset_card_of_nodup frey10_nodup

private theorem frey10_positive : ∀ x ∈ frey10, 0 < x ∧ x ≤ 73 :=
  table_bounds_of_check (by decide)

private theorem frey10_singles : Covers 7 12 id frey10Components := covers_of_check (by decide)

private theorem frey10_squares : Covers 5 1 (· ^ 2) frey10Components := covers_of_check (by decide)

private theorem frey10_contains :
    ∀ p : Fin 74, 3 < p.val → p.val.Prime → minComponent p.val ≤ 73 →
      minComponent p.val ∈ frey10 := by
  intro p hpg hp hmin
  exact List.mem_toFinset.mpr
    (contains_minComponent (by norm_num) (by norm_num) frey10_singles frey10_squares hpg hp hmin)

private theorem frey10_abundance : (∏ x ∈ frey10, factorAbundance x) < 8 / 5 := by
  exact table_abundance_lt frey10_nodup (fun x hx => (frey10_positive x hx).1) (by norm_num)
    (by decide)

-- The consecutive blocks cover 20 candidates of the form 6k + 1 each, except the last (17).
-- Square components are placed in the block containing their value.
private def frey142Block01 : List ℕ :=
  [7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 121]

private def frey142Block02 : List ℕ :=
  [127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241]

private def frey142Block03 : List ℕ :=
  [271, 277, 283, 289, 307, 313, 331, 337, 349]

private def frey142Block04 : List ℕ :=
  [367, 373, 379, 397, 409, 421, 433, 439, 457, 463]

private def frey142Block05 : List ℕ :=
  [487, 499, 523, 529, 541, 547, 571, 577, 601]

private def frey142Block06 : List ℕ :=
  [607, 613, 619, 631, 643, 661, 673, 691, 709]

private def frey142Block07 : List ℕ :=
  [727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 841]

private def frey142Block08 : List ℕ :=
  [853, 859, 877, 883, 907, 919, 937]

private def frey142Block09 : List ℕ :=
  [967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069]

private def frey142Block10 : List ℕ :=
  [1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201]

private def frey142Block11 : List ℕ :=
  [1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321]

private def frey142Block12 : List ℕ :=
  [1327, 1381, 1399, 1423, 1429]

private def frey142Block13 : List ℕ :=
  [1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549]

private def frey142Block14 : List ℕ :=
  [1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1681]

private def frey142Block15 : List ℕ :=
  [1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783]

private def frey142Components : List ℕ :=
  frey142Block01 ++ frey142Block02 ++ frey142Block03 ++
  frey142Block04 ++ frey142Block05 ++ frey142Block06 ++
  frey142Block07 ++ frey142Block08 ++ frey142Block09 ++
  frey142Block10 ++ frey142Block11 ++ frey142Block12 ++
  frey142Block13 ++ frey142Block14 ++ frey142Block15

private def frey142 : Finset ℕ := frey142Components.toFinset

private theorem frey142_nodup : frey142Components.Nodup := nodup_of_increasing (by decide)

private theorem frey142_card : frey142.card = 142 :=
  List.toFinset_card_of_nodup frey142_nodup

private theorem frey142_positive : ∀ x ∈ frey142, 0 < x ∧ x ≤ 1783 :=
  table_bounds_of_check (by decide)

private theorem frey142Block01_covers : Covers 7 20 id frey142Block01 :=
  covers_of_check (by decide)

private theorem frey142Block02_covers : Covers 127 20 id frey142Block02 :=
  covers_of_check (by decide)

private theorem frey142Block03_covers : Covers 247 20 id frey142Block03 :=
  covers_of_check (by decide)

private theorem frey142Block04_covers : Covers 367 20 id frey142Block04 :=
  covers_of_check (by decide)

private theorem frey142Block05_covers : Covers 487 20 id frey142Block05 :=
  covers_of_check (by decide)

private theorem frey142Block06_covers : Covers 607 20 id frey142Block06 :=
  covers_of_check (by decide)

private theorem frey142Block07_covers : Covers 727 20 id frey142Block07 :=
  covers_of_check (by decide)

private theorem frey142Block08_covers : Covers 847 20 id frey142Block08 :=
  covers_of_check (by decide)

private theorem frey142Block09_covers : Covers 967 20 id frey142Block09 :=
  covers_of_check (by decide)

private theorem frey142Block10_covers : Covers 1087 20 id frey142Block10 :=
  covers_of_check (by decide)

private theorem frey142Block11_covers : Covers 1207 20 id frey142Block11 :=
  covers_of_check (by decide)

private theorem frey142Block12_covers : Covers 1327 20 id frey142Block12 :=
  covers_of_check (by decide)

private theorem frey142Block13_covers : Covers 1447 20 id frey142Block13 :=
  covers_of_check (by decide)

private theorem frey142Block14_covers : Covers 1567 20 id frey142Block14 :=
  covers_of_check (by decide)

private theorem frey142Block15_covers : Covers 1687 17 id frey142Block15 :=
  covers_of_check (by decide)

private theorem frey142_singles : Covers 7 297 id frey142Components :=
  frey142Block01_covers.append (
    frey142Block02_covers.append (
    frey142Block03_covers.append (
    frey142Block04_covers.append (
    frey142Block05_covers.append (
    frey142Block06_covers.append (
    frey142Block07_covers.append (
    frey142Block08_covers.append (
    frey142Block09_covers.append (
    frey142Block10_covers.append (
    frey142Block11_covers.append (
    frey142Block12_covers.append (
    frey142Block13_covers.append (
    frey142Block14_covers.append (
    frey142Block15_covers))))))))))))))

private theorem frey142_squares : Covers 5 7 (· ^ 2) frey142Components := covers_of_check (by decide)

private theorem frey142_contains :
    ∀ p : Fin 1784, 3 < p.val → p.val.Prime → minComponent p.val ≤ 1783 →
      minComponent p.val ∈ frey142 := by
  intro p hpg hp hmin
  exact List.mem_toFinset.mpr
    (contains_minComponent (by norm_num) (by norm_num) frey142_singles frey142_squares hpg hp hmin)

-- These are the products of the successors and of the components in each block.
private theorem frey142Block01_products :
    (frey142Block01.map (1 + ·)).prod = 10637555953346300346368000 ∧
    frey142Block01.prod = 6621285154821160041693475 :=
  ⟨by decide, by decide⟩

private theorem frey142Block02_products :
    (frey142Block02.map (1 + ·)).prod = 1317385027119751616266240000 ∧
    frey142Block02.prod = 1231435101682094882603842447 :=
  ⟨by decide, by decide⟩

private theorem frey142Block03_products :
    (frey142Block03.map (1 + ·)).prod = 23655559847974326272000 ∧
    frey142Block03.prod = 22966741001973772579117 :=
  ⟨by decide, by decide⟩

private theorem frey142Block04_products :
    (frey142Block04.map (1 + ·)).prod = 146153177519909435932672000 ∧
    frey142Block04.prod = 142646008670991625678715329 :=
  ⟨by decide, by decide⟩

private theorem frey142Block05_products :
    (frey142Block05.map (1 + ·)).prod = 4005873091090939228160000 ∧
    frey142Block05.prod = 3939651922515475621546339 :=
  ⟨by decide, by decide⟩

private theorem frey142Block06_products :
    (frey142Block06.map (1 + ·)).prod = 20651372230696136454963200 ∧
    frey142Block06.prod = 20366713446689224439140399 :=
  ⟨by decide, by decide⟩

private theorem frey142Block07_products :
    (frey142Block07.map (1 + ·)).prod = 63949414512620576490041114624000 ∧
    frey142Block07.prod = 63050847470923647466569963223393 :=
  ⟨by decide, by decide⟩

private theorem frey142Block08_products :
    (frey142Block08.map (1 + ·)).prod = 446662628277707878400 ∧
    frey142Block08.prod = 443164415941240922197 :=
  ⟨by decide, by decide⟩

private theorem frey142Block09_products :
    (frey142Block09.map (1 + ·)).prod = 1274045281770729165242761216000 ∧
    frey142Block09.prod = 1261658302706780472214943676439 :=
  ⟨by decide, by decide⟩

private theorem frey142Block10_products :
    (frey142Block10.map (1 + ·)).prod = 2747708541571270304235520 ∧
    frey142Block10.prod = 2728385841131236574233087 :=
  ⟨by decide, by decide⟩

private theorem frey142Block11_products :
    (frey142Block11.map (1 + ·)).prod = 8564781236051662615347200000 ∧
    frey142Block11.prod = 8504229816534614035784756581 :=
  ⟨by decide, by decide⟩

private theorem frey142Block12_products :
    (frey142Block12.map (1 + ·)).prod = 5232149931008000 ∧
    frey142Block12.prod = 5213380759591471 :=
  ⟨by decide, by decide⟩

private theorem frey142Block13_products :
    (frey142Block13.map (1 + ·)).prod = 36681878073916602401423360000 ∧
    frey142Block13.prod = 36461160995884692692596047421 :=
  ⟨by decide, by decide⟩

private theorem frey142Block14_products :
    (frey142Block14.map (1 + ·)).prod = 130434163560368005715248807936000 ∧
    frey142Block14.prod = 129634758290048114292636614019037 :=
  ⟨by decide, by decide⟩

private theorem frey142Block15_products :
    (frey142Block15.map (1 + ·)).prod = 148032826440951760731078656000 ∧
    frey142Block15.prod = 147269840703211309964512373179 :=
  ⟨by decide, by decide⟩

private theorem frey142_abundance : (∏ x ∈ frey142, factorAbundance x) < 8192 / 4097 := by
  apply table_abundance_lt frey142_nodup (fun x hx => (frey142_positive x hx).1) (by norm_num)
  simp only [frey142Components, List.map_append, List.prod_append,
    frey142Block01_products.1, frey142Block01_products.2,
    frey142Block02_products.1, frey142Block02_products.2,
    frey142Block03_products.1, frey142Block03_products.2,
    frey142Block04_products.1, frey142Block04_products.2,
    frey142Block05_products.1, frey142Block05_products.2,
    frey142Block06_products.1, frey142Block06_products.2,
    frey142Block07_products.1, frey142Block07_products.2,
    frey142Block08_products.1, frey142Block08_products.2,
    frey142Block09_products.1, frey142Block09_products.2,
    frey142Block10_products.1, frey142Block10_products.2,
    frey142Block11_products.1, frey142Block11_products.2,
    frey142Block12_products.1, frey142Block12_products.2,
    frey142Block13_products.1, frey142Block13_products.2,
    frey142Block14_products.1, frey142Block14_products.2,
    frey142Block15_products.1, frey142Block15_products.2]
  norm_num

private theorem frey_lower_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hn3 : ¬ 3 ∣ n) :
    144 ≤ n.factorization 2 ∧ 144 ≤ (n.primeFactors.erase 2).card := by
  obtain ⟨heven, hcountEven, _⟩ := three_free_seed hn hn3
  have hpos : 0 < n.factorization 2 := by
    apply Nat.pos_of_ne_zero
    apply Finsupp.mem_support_iff.mp
    rw [Nat.support_factorization]
    exact two_mem_primeFactors hn
  have htwo : 2 ≤ n.factorization 2 := by obtain ⟨_, h⟩ := heven; omega
  have hcard : (n.primeFactors.erase 2).card ≤ n.factorization 2 := by
    have hb := card_odd_le_budget hn
    obtain ⟨_, ha⟩ := heven
    obtain ⟨_, hc⟩ := hcountEven
    omega
  have habund := required_odd_abundance hn
  have htwelve : 12 ≤ n.factorization 2 := by
    by_contra hbad
    have hsmall : (n.primeFactors.erase 2).card ≤ 10 := by
      obtain ⟨_, ha⟩ := heven
      omega
    have hsmallCard : (n.primeFactors.erase 2).card ≤ frey10.card := by rwa [frey10_card]
    have hu := odd_abundance_le_table (table := frey10) hn hn3 (by decide : 0 < 73)
      hsmallCard frey10_positive frey10_contains
    have hl := seed_ratio_mono htwo
    norm_num at hl
    rw [habund] at hu
    exact (not_lt_of_ge hl) (hu.trans_lt frey10_abundance)
  have hlarge : 144 ≤ (n.primeFactors.erase 2).card := by
    by_contra hbad
    have hsmall : (n.primeFactors.erase 2).card ≤ 142 := by
      obtain ⟨_, hc⟩ := hcountEven
      omega
    have hsmallCard : (n.primeFactors.erase 2).card ≤ frey142.card := by rwa [frey142_card]
    have hu := odd_abundance_le_table (table := frey142) hn hn3 (by decide : 0 < 1783)
      hsmallCard frey142_positive frey142_contains
    have hl := seed_ratio_mono htwelve
    norm_num at hl
    rw [habund] at hu
    exact (not_lt_of_ge hl) (hu.trans_lt frey142_abundance)
  exact ⟨hlarge.trans hcard, hlarge⟩

end Erdos1052ThreeFreeSeed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hn h3
  obtain ⟨ha, hc, hs⟩ := Erdos1052ThreeFreeSeed.three_free_seed hn h3
  obtain ⟨hba, hbc⟩ := Erdos1052ThreeFreeSeed.frey_lower_bounds hn h3
  exact ⟨ha, hc, hba, hbc, fun _ hp =>
    Erdos1052ThreeFreeSeed.component_mod_three hn h3 (Finset.mem_of_mem_erase hp), hs⟩
