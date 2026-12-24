import OMAReductions.R_oeis_a386424_R1

/-! Powerful parts of odd squares and necessary conditions on the odd multiplier. -/

namespace Powerful26

open OMA.S_oeis_a386424 (pp)

theorem pp_factorization (n p : ℕ) :
    (pp n).factorization p = if 2 ≤ n.factorization p then n.factorization p else 0 := by
  let f := n.factorization.filter (fun q => 2 ≤ n.factorization q)
  have hle : f ≤ n.factorization := by
    intro q
    simp only [f, Finsupp.filter_apply]
    split <;> omega
  have hprod : f.prod (· ^ ·) = pp n := by
    rw [pp, Finsupp.prod]
    simp only [f, Finsupp.support_filter, Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro q hq
    simp only [Finsupp.filter_apply, if_pos (Finset.mem_filter.mp hq).2]
  rw [← hprod, Nat.factorization_prod_pow_eq_self_of_le_factorization hle]
  rfl

theorem pp_ne_zero (n : ℕ) : pp n ≠ 0 := by
  unfold pp
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem pp_dvd (n : ℕ) : pp n ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  apply (Nat.factorization_le_iff_dvd (pp_ne_zero n) hn).mp
  intro p
  rw [pp_factorization]
  split <;> omega

private theorem sq_factorization (w p : ℕ) : (w ^ 2).factorization p = 2 * w.factorization p := by
  simp [Nat.factorization_pow]

theorem pp_sq {w : ℕ} (hw : w ≠ 0) : pp (w ^ 2) = w ^ 2 := by
  apply Nat.eq_of_factorization_eq (pp_ne_zero _) (pow_ne_zero _ hw)
  intro p
  rw [pp_factorization, sq_factorization]
  split <;> omega

theorem pp_eq_pp_sq_iff {w n : ℕ} (hw : w ≠ 0) (hn : n ≠ 0) :
    pp n = pp (w ^ 2) ↔ ∃ k, n = w ^ 2 * k ∧ Squarefree k ∧ Nat.Coprime (w ^ 2) k := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero _ hw
  rw [pp_sq hw]
  constructor
  · intro hpp
    obtain ⟨k, hk⟩ : w ^ 2 ∣ n := hpp ▸ pp_dvd n
    have hk0 : k ≠ 0 := by
      intro h
      apply hn
      rw [hk, h, mul_zero]
    have hfac (p : ℕ) : n.factorization p = (w ^ 2).factorization p + k.factorization p := by
      rw [hk, Nat.factorization_mul hw2 hk0, Finsupp.add_apply]
    have hsplit (p : ℕ) : k.factorization p ≤ 1 ∧
        ((w ^ 2).factorization p = 0 ∨ k.factorization p = 0) := by
      have hp := pp_factorization n p
      rw [hpp] at hp
      by_cases hlarge : 2 ≤ n.factorization p
      · rw [if_pos hlarge] at hp
        have h := hfac p
        omega
      · rw [if_neg hlarge] at hp
        have h := hfac p
        omega
    refine ⟨k, hk, Nat.squarefree_of_factorization_le_one hk0 (fun p => (hsplit p).1), ?_⟩
    apply Nat.coprime_of_dvd
    intro p hp hpd hpk
    have hwpos := (hp.dvd_iff_one_le_factorization hw2).mp hpd
    have hkpos := (hp.dvd_iff_one_le_factorization hk0).mp hpk
    rcases (hsplit p).2 with h | h <;> omega
  · rintro ⟨k, rfl, hk, hc⟩
    apply Nat.eq_of_factorization_eq (pp_ne_zero _) hw2
    intro p
    rw [pp_factorization, Nat.factorization_mul hw2 hk.ne_zero, Finsupp.add_apply]
    by_cases hwp : (w ^ 2).factorization p = 0
    · have hkle := hk.natFactorization_le_one p
      rw [hwp, zero_add, if_neg (show ¬2 ≤ k.factorization p by omega)]
    · have hprime : Nat.Prime p := by
        by_contra hp
        exact hwp (Nat.factorization_eq_zero_of_not_prime _ hp)
      have hdvd : p ∣ w ^ 2 := (hprime.dvd_iff_one_le_factorization hw2).mpr (by omega)
      have hkzero : k.factorization p = 0 := by
        by_contra hkp
        have hkdiv : p ∣ k :=
          (hprime.dvd_iff_one_le_factorization hk.ne_zero).mpr (by omega)
        have hgcd := Nat.dvd_gcd hdvd hkdiv
        change Nat.gcd (w ^ 2) k = 1 at hc
        rw [hc] at hgcd
        exact hprime.not_dvd_one hgcd
      have hlarge : 2 ≤ (w ^ 2).factorization p := by
        rw [sq_factorization] at hwp ⊢
        omega
      rw [hkzero, add_zero, if_pos hlarge]

end Powerful26

namespace Abund26

open scoped BigOperators

theorem sum_divisors_mul_prod_sub_one_lt (n : ℕ) (hn : 1 < n) :
    (∑ d ∈ n.divisors, d) * (∏ p ∈ n.primeFactors, (p - 1)) <
      n * ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := by omega
  calc
    _ = ∏ p ∈ n.primeFactors,
        (∑ k ∈ Finset.range (n.factorization p + 1), p ^ k) * (p - 1) := by
      rw [Nat.sum_divisors hn0, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) := by
      refine Finset.prod_lt_prod_of_nonempty ?_ ?_ (Nat.nonempty_primeFactors.mpr hn)
      · intro p hp
        have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
        have hsum : 1 ≤ ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
          simpa only [pow_zero] using
            (Finset.single_le_sum
              (f := fun k => p ^ k)
              (fun i _ => Nat.zero_le (p ^ i))
              (Finset.mem_range.mpr (Nat.zero_lt_succ (n.factorization p))))
        exact Nat.mul_pos (by omega) (by omega)
      · intro p hp
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have he := geom_sum_mul_add (p - 1) (n.factorization p + 1)
        rw [Nat.sub_add_cancel hp1] at he
        omega
    _ = _ := by
      simp_rw [pow_succ]
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn0]

end Abund26

namespace Rank26

private lemma factor_one_le {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  have hd : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < p - 1 by omega)
  rw [le_div_iff₀ hd, one_mul]
  exact_mod_cast (Nat.sub_le p 1)

private lemma factor_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    (q : ℚ) / ((q - 1 : ℕ) : ℚ) ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  have hq : 2 ≤ q := hp.trans hpq
  have hpd : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < p - 1 by omega)
  have hqd : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < q - 1 by omega)
  have hc : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hpq
  rw [div_le_div_iff₀ hqd hpd]
  simp only [
    Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
  nlinarith

/-- Among sets of at most this cardinality, the permitted primes below the cutoff
maximize the product of the factors `p / (p - 1)`. -/
theorem primeProduct_le {S : Finset ℕ} {e B : ℕ} (hB : 2 ≤ B)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ e)
    (hcard : S.card ≤ ((Finset.range B).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ e)).card) :
    (∏ p ∈ S, (p : ℚ) / ((p - 1 : ℕ) : ℚ)) ≤
      ∏ p ∈ (Finset.range B).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ e),
        (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  let f : ℕ → ℚ := fun p => (p : ℚ) / ((p - 1 : ℕ) : ℚ)
  let T := (Finset.range B).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ e)
  change S.card ≤ T.card at hcard
  change (∏ p ∈ S, f p) ≤ ∏ p ∈ T, f p
  have hcardDiff : (S \ T).card ≤ (T \ S).card := by
    have hleft := Finset.card_sdiff_add_card_inter S T
    have hright := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at hright
    omega
  have houtside : ∀ p ∈ S \ T, B ≤ p := by
    intro p hp
    obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hp
    by_contra! h
    exact hpT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hS p hpS⟩)
  have hinside : ∀ p ∈ T, p.Prime ∧ p < B := by
    intro p hp
    change p ∈ (Finset.range B).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ e) at hp
    exact ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩
  have hdiff : (∏ p ∈ S \ T, f p) ≤ ∏ p ∈ T \ S, f p := by
    calc
      (∏ p ∈ S \ T, f p) ≤ ∏ _p ∈ S \ T, f B :=
        Finset.prod_le_prod
          (fun p hp => zero_le_one.trans (factor_one_le (hB.trans (houtside p hp))))
          (fun p hp => factor_antitone hB (houtside p hp))
      _ ≤ ∏ _p ∈ T \ S, f B := by
        simp only [Finset.prod_const]
        exact pow_le_pow_right₀ (factor_one_le hB) hcardDiff
      _ ≤ ∏ p ∈ T \ S, f p :=
        Finset.prod_le_prod (fun _ _ => zero_le_one.trans (factor_one_le hB)) (by
          intro p hp
          have hpT := hinside p (Finset.mem_sdiff.mp hp).1
          exact factor_antitone hpT.1.two_le hpT.2.le)
  have hcommon : 0 ≤ ∏ p ∈ S ∩ T, f p := Finset.prod_nonneg (by
    intro p hp
    exact zero_le_one.trans (factor_one_le (hS p (Finset.mem_inter.mp hp).1).1.two_le))
  calc
    (∏ p ∈ S, f p) = (∏ p ∈ S \ T, f p) * ∏ p ∈ S ∩ T, f p := by
      rw [← Finset.sdiff_inter_self_left S T]
      exact (Finset.prod_sdiff (f := f) Finset.inter_subset_left).symm
    _ ≤ (∏ p ∈ T \ S, f p) * ∏ p ∈ S ∩ T, f p :=
      mul_le_mul_of_nonneg_right hdiff hcommon
    _ = ∏ p ∈ T, f p := by
      rw [← Finset.sdiff_inter_self_right T S]
      exact Finset.prod_sdiff (f := f) Finset.inter_subset_right

end Rank26

namespace PrimeCut26

private theorem prod_lt_of_cross {s : Finset ℕ} {k : ℕ}
    (hprime : ∀ p ∈ s, p.Prime)
    (h : (∏ p ∈ s, p) < k * ∏ p ∈ s, (p - 1)) :
    (∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < k := by
  have hpos : 0 < ∏ p ∈ s, ((p - 1 : ℕ) : ℚ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (show 0 < p - 1 from Nat.sub_pos_of_lt (hprime p hp).one_lt)
  rw [Finset.prod_div_distrib, div_lt_iff₀ hpos, ← Nat.cast_prod, ← Nat.cast_prod]
  exact_mod_cast h

/-- Transfer a computation with the faster primality decision procedure to the
usual filtered finset, then clear the denominators. -/
private theorem cert_of_cross {B e n k : ℕ}
    (h : let s := @Finset.filter ℕ (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ e)
            (fun p => by
              letI : Decidable p.Prime := Nat.decidablePrime' p
              infer_instance)
            (Finset.range B)
         s.card = n ∧ (∏ p ∈ s, p) < k * ∏ p ∈ s, (p - 1)) :
    let s := (Finset.range B).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ e)
    s.card = n ∧ (∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < k := by
  dsimp only at h ⊢
  rw [Finset.filter_congr_decidable] at h
  exact ⟨h.1, prod_lt_of_cross (fun _ hp => (Finset.mem_filter.mp hp).2.1) h.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cert3 :
    let s := (Finset.range 149).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    s.card = 32 ∧ (∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 3 :=
  cert_of_cross (B := 149) (e := 3) (n := 32) (k := 3) (by decide +kernel)

theorem card3 :
    ((Finset.range 149).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 3)).card = 32 :=
  cert3.1

theorem prod3 :
    (∏ p ∈ (Finset.range 149).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 3),
      (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 3 :=
  cert3.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cert5 :
    let s := (Finset.range 1087).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    s.card = 178 ∧ (∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 5 :=
  cert_of_cross (B := 1087) (e := 5) (n := 178) (k := 5) (by decide +kernel)

theorem card5 :
    ((Finset.range 1087).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5)).card = 178 :=
  cert5.1

theorem prod5 :
    (∏ p ∈ (Finset.range 1087).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5),
      (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 5 :=
  cert5.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cert7 :
    let s := (Finset.range 2549).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 0)
    s.card = 371 ∧ (∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 7 :=
  cert_of_cross (B := 2549) (e := 0) (n := 371) (k := 7) (by decide +kernel)

theorem card7 :
    ((Finset.range 2549).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 0)).card = 371 :=
  cert7.1

theorem prod7 :
    (∏ p ∈ (Finset.range 2549).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 0),
      (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 7 :=
  cert7.2


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert7skip :
    let s := (Finset.range 9479).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 7)
    s.card = 1172 ∧ (∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 7 :=
  cert_of_cross (B := 9479) (e := 7) (n := 1172) (k := 7) (by decide +kernel)

theorem card7skip :
    ((Finset.range 9479).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 7)).card = 1172 :=
  cert7skip.1

theorem prod7skip :
    (∏ p ∈ (Finset.range 9479).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 7),
      (p : ℚ) / ((p - 1 : ℕ) : ℚ)) < 7 :=
  cert7skip.2

end PrimeCut26

namespace Parity26

open Finset ArithmeticFunction

private theorem odd_of_dvd_odd {p w : ℕ} (hd : p ∣ w) (hw : Odd w) : Odd p := by
  obtain ⟨t, rfl⟩ := hd
  exact (Nat.odd_mul.mp hw).1

private theorem sigma_square_prod {w : ℕ} (hw : w ≠ 0) :
    sigma 1 (w ^ 2) =
      ∏ p ∈ w.primeFactors, ∑ j ∈ range (2 * w.factorization p + 1), p ^ j := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hw)]
  simp [Nat.primeFactors_pow w (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply]

/-- An odd square has an odd sum of divisors. -/
theorem sigma_square_odd {w : ℕ} (hw : Odd w) : Odd (sigma 1 (w ^ 2)) := by
  have hw0 : w ≠ 0 := by
    have := Nat.odd_iff.mp hw
    omega
  rw [← ZMod.natCast_eq_one_iff_odd, sigma_square_prod hw0, Nat.cast_prod]
  apply prod_eq_one
  intro p hp
  have hpo := odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp) hw
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp [Nat.cast_sum, hpo.natCast_zmod_two, htwo]

theorem sigma_square_quotient {w k : ℕ} (hw : Odd w) (hw1 : 1 < w)
    (hk : sigma 1 (w ^ 2) = w ^ 2 * k) : Odd k ∧ 3 ≤ k := by
  have hodd := sigma_square_odd hw
  rw [hk] at hodd
  have hko := (Nat.odd_mul.mp hodd).2
  have hw2 : 1 < w ^ 2 := by nlinarith
  have hbound : w ^ 2 + 1 ≤ sigma 1 (w ^ 2) := by
    rw [sigma_one_apply]
    calc
      w ^ 2 + 1 = ∑ d ∈ ({w ^ 2, 1} : Finset ℕ), d := by
        rw [sum_insert (show w ^ 2 ∉ ({1} : Finset ℕ) by
          simpa only [mem_singleton] using hw2.ne'), sum_singleton]
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro d hd
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
        · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  refine ⟨hko, ?_⟩
  by_contra! h
  have hk1 : k = 1 := by have := Nat.odd_iff.mp hko; omega
  rw [hk1, mul_one] at hk
  omega

private theorem geom_neg_one_mod_four (a : ℕ) :
    (∑ j ∈ range (2 * a + 1), (-1 : ZMod 4) ^ j) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, pow_succ (-1) (2 * a + 1), mul_neg_one,
      add_assoc, add_neg_cancel, add_zero]

private theorem geom_even_mod_four {p : ℕ} (hp : Odd p) (a : ℕ) :
    ((∑ j ∈ range (2 * a + 1), p ^ j : ℕ) : ZMod 4) =
      if p % 4 = 1 then ((2 * a + 1 : ℕ) : ZMod 4) else 1 := by
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow]
  by_cases h : p % 4 = 1
  · rw [if_pos h]
    have hp1 : (p : ZMod 4) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      simpa using h
    simp [hp1]
  · rw [if_neg h]
    have hp3 : p % 4 = 3 := by
      have := Nat.odd_iff.mp hp
      omega
    have hpneg : (p : ZMod 4) = -1 := by
      rw [← ZMod.natCast_mod p 4, hp3]
      decide
    simpa only [hpneg] using geom_neg_one_mod_four a

/-- The divisor sum of an even power of an odd prime, modulo four. -/
theorem sigma_prime_even_power_mod_four {p : ℕ} (hp : p.Prime) (hpo : Odd p) (a : ℕ) :
    (sigma 1 (p ^ (2 * a)) : ZMod 4) =
      if p % 4 = 1 then ((2 * a + 1 : ℕ) : ZMod 4) else 1 := by
  rw [sigma_apply_prime_pow hp]
  simpa using geom_even_mod_four hpo a

/-- Each prime congruent to three contributes one to the divisor sum product modulo four. -/
theorem sigma_square_mod_four {w : ℕ} (hw : Odd w) :
    (sigma 1 (w ^ 2) : ZMod 4) =
      ∏ p ∈ w.primeFactors, if p % 4 = 1 then ((2 * w.factorization p + 1 : ℕ) : ZMod 4)
      else 1 := by
  have hw0 : w ≠ 0 := by
    have := Nat.odd_iff.mp hw
    omega
  rw [sigma_square_prod hw0, Nat.cast_prod]
  exact prod_congr rfl fun p hp =>
    geom_even_mod_four (odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp) hw) _

theorem sigma_square_quotient_mod_four {w k : ℕ} (hw : Odd w)
    (hk : sigma 1 (w ^ 2) = w ^ 2 * k) :
    (k : ZMod 4) =
      ∏ p ∈ w.primeFactors, if p % 4 = 1 then ((2 * w.factorization p + 1 : ℕ) : ZMod 4)
      else 1 := by
  have hw2 : (w : ZMod 4) ^ 2 = 1 := by
    have hw13 : w % 4 = 1 ∨ w % 4 = 3 := by
      have := Nat.odd_iff.mp hw
      omega
    rw [← ZMod.natCast_mod w 4]
    rcases hw13 with h | h <;> rw [h] <;> decide
  simpa only [hk, Nat.cast_mul, Nat.cast_pow, hw2, one_mul] using sigma_square_mod_four hw

/-- Only primes congruent to one with odd exponent in the square root affect the sign. -/
theorem sigma_square_quotient_mod_four_eq_neg_one_pow {w k : ℕ} (hw : Odd w)
    (hk : sigma 1 (w ^ 2) = w ^ 2 * k) :
    (k : ZMod 4) =
      (-1 : ZMod 4) ^ (w.primeFactors.filter
        (fun p => p % 4 = 1 ∧ Odd (w.factorization p))).card := by
  rw [sigma_square_quotient_mod_four hw hk, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro p _
  by_cases hp : p % 4 = 1
  · simp only [hp, if_true, true_and]
    by_cases ha : Odd (w.factorization p)
    · rw [if_pos ha]
      have hmod : (2 * w.factorization p + 1) % 4 = 3 := by
        have := Nat.odd_iff.mp ha
        omega
      rw [← ZMod.natCast_mod (2 * w.factorization p + 1) 4, hmod]
      decide
    · rw [if_neg ha]
      have hmod : (2 * w.factorization p + 1) % 4 = 1 := by
        have := Nat.not_odd_iff.mp ha
        omega
      rw [← ZMod.natCast_mod (2 * w.factorization p + 1) 4, hmod, Nat.cast_one]
  · simp [hp]

theorem five_le_sigma_square_quotient_of_even_count {w k : ℕ} (hw : Odd w) (hw1 : 1 < w)
    (hk : sigma 1 (w ^ 2) = w ^ 2 * k)
    (he : Even (w.primeFactors.filter (fun p => p % 4 = 1 ∧ Odd (w.factorization p))).card) :
    5 ≤ k := by
  have hmod := sigma_square_quotient_mod_four_eq_neg_one_pow hw hk
  obtain ⟨a, ha⟩ := he
  rw [ha, ← two_mul, pow_mul] at hmod
  have hsq : (-1 : ZMod 4) ^ 2 = 1 := by decide
  rw [hsq, one_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at hmod
  have hthree := (sigma_square_quotient hw hw1 hk).2
  omega

end Parity26

namespace Cyclo26

/-- A prime divisor of the third cyclotomic value is either 3 or 1 modulo 3. -/
theorem prime_dvd_cyclo {p q : ℕ} (hp : p.Prime) (hd : p ∣ q ^ 2 + q + 1) :
    p = 3 ∨ p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpoly : (q : ZMod p) ^ 2 + q + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (q ^ 2 + q + 1) p).2 hd
  by_cases hone : (q : ZMod p) = 1
  · left
    have hthree : (3 : ZMod p) = 0 := by
      calc
        (3 : ZMod p) = (q : ZMod p) ^ 2 + q + 1 := by
          rw [hone]
          ring
        _ = 0 := hpoly
    have hp3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 hthree
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hp3
  · right
    have hcube : (q : ZMod p) ^ 3 = 1 := by
      calc
        (q : ZMod p) ^ 3 = ((q : ZMod p) - 1) * ((q : ZMod p) ^ 2 + q + 1) + 1 := by
          ring
        _ = 1 := by rw [hpoly, mul_zero, zero_add]
    have hnonzero : (q : ZMod p) ≠ 0 := by
      intro hzero
      simp [hzero] at hcube
    have ho : orderOf (q : ZMod p) = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one hcube) with h | h
      · exact (hone (orderOf_eq_one_iff.1 h)).elim
      · exact h
    have hdiv : 3 ∣ p - 1 := by
      simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnonzero
    have htwo := hp.two_le
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    omega

/-- The third cyclotomic value is divisible by 3 exactly on the residue class 1. -/
theorem three_dvd_cyclo_iff (q : ℕ) : 3 ∣ q ^ 2 + q + 1 ↔ q % 3 = 1 := by
  have hmod := ((Nat.mod_modEq q 3).pow 2).add (Nat.mod_modEq q 3) |>.add_right 1
  change ((q % 3) ^ 2 + q % 3 + 1) % 3 = (q ^ 2 + q + 1) % 3 at hmod
  rw [Nat.dvd_iff_mod_eq_zero, ← hmod]
  have hlt : q % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases q % 3 <;> decide

theorem three_dvd_cyclo_not_nine {q : ℕ} (hq : q % 3 = 1) :
    3 ∣ q ^ 2 + q + 1 ∧ ¬ 9 ∣ q ^ 2 + q + 1 := by
  refine ⟨(three_dvd_cyclo_iff q).2 hq, ?_⟩
  have hmod := ((Nat.mod_modEq q 9).pow 2).add (Nat.mod_modEq q 9) |>.add_right 1
  change ((q % 9) ^ 2 + q % 9 + 1) % 9 = (q ^ 2 + q + 1) % 9 at hmod
  rw [Nat.dvd_iff_mod_eq_zero, ← hmod]
  have hlt : q % 9 < 9 := Nat.mod_lt _ (by decide)
  have hq' : (q % 9) % 3 = 1 :=
    (Nat.mod_mod_of_dvd q (by decide : 3 ∣ 9)).trans hq
  interval_cases q % 9 <;> norm_num at hq' <;> decide

theorem three_not_dvd_cyclo_three : ¬ 3 ∣ (3 : ℕ) ^ 2 + 3 + 1 := by
  decide

/-- The product over prime factors has no prime divisor congruent to 2 modulo 3. -/
theorem prime_not_dvd_cyclo_prod {p w : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) :
    ¬ p ∣ ∏ q ∈ w.primeFactors, (q ^ 2 + q + 1) := by
  intro hd
  obtain ⟨q, _, hq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
  rcases prime_dvd_cyclo hp hq with rfl | h
  · norm_num at hmod
  · omega

end Cyclo26

namespace Sqf26

open ArithmeticFunction
open scoped BigOperators

theorem sigma_square {w : ℕ} (hw : Squarefree w) :
    sigma 1 (w ^ 2) = ∏ q ∈ w.primeFactors, (q ^ 2 + q + 1) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hw.ne_zero)]
  simp only [Nat.primeFactors_pow w (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul, mul_one]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [Nat.factorization_eq_one_of_squarefree hw (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)]
  simp [Finset.sum_range_succ]
  ac_rfl

theorem three_pow_card_erase_dvd_sigma_square {w : ℕ} (hw : Squarefree w)
    (h : ∀ q ∈ w.primeFactors, q = 3 ∨ q % 3 = 1) :
    3 ^ (w.primeFactors.erase 3).card ∣ sigma 1 (w ^ 2) := by
  rw [sigma_square hw]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 3 _))
  rw [← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
  have hmod : q % 3 = 1 :=
    (h q (Finset.mem_of_mem_erase hq)).resolve_left (Finset.ne_of_mem_erase hq)
  rw [Nat.dvd_iff_mod_eq_zero]
  change q ^ 2 + q + 1 ≡ 0 [MOD 3]
  have hq1 : q ≡ 1 [MOD 3] := by simpa [Nat.ModEq] using hmod
  exact (((hq1.pow 2).add hq1).add (Nat.ModEq.refl 1)).trans (by decide)

end Sqf26

open Finset

namespace Fermat26

/-- For a prime with power-of-two predecessor, a geometric sum of odd length
vanishes modulo the prime exactly when the base is one and the length vanishes. -/
theorem geomSum_dvd_iff {p s q n : ℕ} (hp : p.Prime) (hs : p - 1 = 2 ^ s)
    (hn : Odd n) :
    p ∣ (∑ i ∈ range n, q ^ i) ↔ q ≡ 1 [MOD p] ∧ p ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : ((∑ i ∈ range n, q ^ i : ℕ) : ZMod p) =
      ∑ i ∈ range n, (q : ZMod p) ^ i := by simp
  rw [← ZMod.natCast_eq_zero_iff _ p, hz, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one, ← ZMod.natCast_eq_zero_iff _ p]
  have hlen : 0 < n := hn.pos
  constructor
  · intro hsum
    have hpow : (q : ZMod p) ^ n = 1 := by
      have hgeom := geom_sum_mul (q : ZMod p) n
      rw [hsum, zero_mul, eq_comm, sub_eq_zero] at hgeom
      exact hgeom
    have hq : (q : ZMod p) ≠ 0 := by
      intro h
      rw [h, zero_pow hlen.ne'] at hpow
      exact zero_ne_one hpow
    have hcard : (q : ZMod p) ^ (2 ^ s) = 1 := by
      rw [← hs]
      exact ZMod.pow_card_sub_one_eq_one hq
    have hco : Nat.Coprime n (2 ^ s) := (Nat.coprime_two_right.mpr hn).pow_right s
    have hd : orderOf (q : ZMod p) ∣ n.gcd (2 ^ s) :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpow)
        (orderOf_dvd_iff_pow_eq_one.mpr hcard)
    have hq1 : (q : ZMod p) = 1 := by
      rw [hco.gcd_eq_one, orderOf_dvd_iff_pow_eq_one, pow_one] at hd
      exact hd
    refine ⟨hq1, ?_⟩
    simpa [hq1] using hsum
  · rintro ⟨hq1, hn0⟩
    simpa [hq1] using hn0

/-- Lifting the exponent gives the valuation of the geometric sum when its base
is congruent to one modulo an odd prime. -/
theorem factorization_geomSum {p q n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : 1 < q) (hn : n ≠ 0) (hmod : q ≡ 1 [MOD p]) :
    (∑ i ∈ range n, q ^ i).factorization p = n.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq.le).mp hmod.symm
  have hnd : ¬ p ∣ q := by
    intro h
    have hone : 1 ≡ 0 [MOD p] := hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hone)
  have hgeom : q ^ n - 1 = (∑ i ∈ range n, q ^ i) * (q - 1) := by
    apply tsub_eq_of_eq_add
    simpa only [tsub_add_cancel_of_le hq.le, eq_comm] using geom_sum_mul_add (q - 1) n
  have hq0 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq
  have hpow : 1 < q ^ n := by
    simpa only [one_pow] using Nat.pow_lt_pow_left hq hn
  have hsum0 : (∑ i ∈ range n, q ^ i) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hgeom
    exact Nat.sub_ne_zero_of_lt hpow hgeom
  have hvaluation := padicValNat.pow_sub_pow hodd hq hd hnd hn
  rw [one_pow, hgeom, padicValNat.mul hsum0 hq0] at hvaluation
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  omega

end Fermat26

open Finset

namespace Fermat26

/-- Only prime factors of the square's root that are one modulo `p` can
contribute to the `p`-valuation of the sum of divisors. -/
theorem factorization_sum_divisors_sq {w p s : ℕ} (hw : w ≠ 0) (hp : p.Prime)
    (hodd : Odd p) (hs : p - 1 = 2 ^ s) :
    (∑ d ∈ (w ^ 2).divisors, d).factorization p =
      ∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
        (2 * w.factorization q + 1).factorization p := by
  rw [Nat.sum_divisors (pow_ne_zero _ hw), Nat.primeFactors_pow w (by decide : (2 : ℕ) ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Nat.factorization_prod_apply, Finset.sum_filter]
  · refine Finset.sum_congr rfl ?_
    intro q hq
    by_cases hmod : q ≡ 1 [MOD p]
    · rw [if_pos hmod]
      exact factorization_geomSum hp hodd (Nat.prime_of_mem_primeFactors hq).one_lt
        (by omega) hmod
    · rw [if_neg hmod]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hn : Odd (2 * w.factorization q + 1) := ⟨w.factorization q, rfl⟩
      exact hmod ((geomSum_dvd_iff hp hs hn).mp hd).1
  · intro q _
    have hone : 1 ≤ ∑ i ∈ range (2 * w.factorization q + 1), q ^ i := by
      simpa only [pow_zero] using
        (Finset.single_le_sum (f := fun i => q ^ i) (fun i _ => Nat.zero_le (q ^ i))
          (Finset.mem_range.mpr (Nat.zero_lt_succ (2 * w.factorization q))))
    omega

/-- The valuation balance when the sum of divisors of `w²` equals `w² * k`. -/
theorem factorization_balance {w k p s : ℕ} (hw : 0 < w) (hp : p.Prime)
    (hodd : Odd p) (hs : p - 1 = 2 ^ s)
    (hdiv : (∑ d ∈ (w ^ 2).divisors, d) = w ^ 2 * k) :
    2 * w.factorization p + k.factorization p =
      ∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
        (2 * w.factorization q + 1).factorization p := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero _ hw.ne'
  have hsum : w ^ 2 ≤ ∑ d ∈ (w ^ 2).divisors, d :=
    Finset.single_le_sum (f := id) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hw2⟩)
  have hk : k ≠ 0 := by
    intro h
    rw [hdiv, h, mul_zero] at hsum
    omega
  have hbalance := factorization_sum_divisors_sq hw.ne' hp hodd hs
  rw [hdiv, Nat.factorization_mul hw2 hk] at hbalance
  simpa only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
    using hbalance

end Fermat26

namespace Index26

/-- A nontrivial integral abundancy index is strictly below the product of
the Euler factors on its prime support. -/
theorem index_lt_euler {w k : ℕ} (hw : 1 < w)
    (hs : (∑ d ∈ (w^2).divisors, d) = w^2*k) :
    (k : ℚ) < ∏ p ∈ w.primeFactors, ((p : ℚ) / ((p-1 : ℕ) : ℚ)) := by
  have h := Abund26.sum_divisors_mul_prod_sub_one_lt (w^2) (by nlinarith)
  rw [hs,Nat.primeFactors_pow _ (by decide : 2≠0),Nat.mul_assoc] at h
  have hh := Nat.lt_of_mul_lt_mul_left h
  have pos : (0 : ℚ) < ∏ p ∈ w.primeFactors, ((p-1:ℕ):ℚ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  simp only [Finset.prod_div_distrib]
  apply (lt_div_iff₀ pos).2
  have hq := (Nat.cast_lt (α := ℚ)).2 hh
  push_cast at hq
  exact hq

/-- The three numerical thresholds come from taking the smallest possible
primes. A prime equal to the multiplier cannot occur in the root. -/
theorem support_bounds {w k : ℕ} (hw : 1 < w) (ho : Odd w)
    (hc : (w^2).Coprime k)
    (hs : (∑ d ∈ (w^2).divisors, d) = w^2*k) :
    (k = 3 → 33 ≤ w.primeFactors.card) ∧
    (k = 5 → 179 ≤ w.primeFactors.card) ∧
    (7 ≤ k → 372 ≤ w.primeFactors.card) := by
  have hk := index_lt_euler hw hs
  have eligible {p : ℕ} (hp : p ∈ w.primeFactors) : p.Prime ∧ p ≠ 2 := by
    refine ⟨Nat.prime_of_mem_primeFactors hp,?_⟩
    intro he
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [he] at hd
    exact ho.not_two_dvd_nat hd
  have neK {p : ℕ} (hp : p ∈ w.primeFactors) : p ≠ k := by
    intro he
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,(eligible hp).1,dvd_pow (Nat.dvd_of_mem_primeFactors hp) (by decide : 2 ≠ 0),
        he ▸ dvd_rfl⟩) hc
  refine ⟨?_,?_,?_⟩
  · intro he
    subst k
    by_contra! hsmall
    have lim := Rank26.primeProduct_le (e:=3) (B:=149) (by decide)
      (fun p hp => ⟨(eligible hp).1,(eligible hp).2,neK hp⟩)
      (show w.primeFactors.card ≤ (((Finset.range 149).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 3))).card by
        rw [PrimeCut26.card3]; omega)
    exact (not_lt_of_ge (le_of_lt PrimeCut26.prod3)) (hk.trans_le lim)
  · intro he
    subst k
    by_contra! hsmall
    have lim := Rank26.primeProduct_le (e:=5) (B:=1087) (by decide)
      (fun p hp => ⟨(eligible hp).1,(eligible hp).2,neK hp⟩)
      (show w.primeFactors.card ≤ (((Finset.range 1087).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5))).card by
        rw [PrimeCut26.card5]; omega)
    exact (not_lt_of_ge (le_of_lt PrimeCut26.prod5)) (hk.trans_le lim)
  · intro he
    by_contra! hsmall
    have lim := Rank26.primeProduct_le (e:=0) (B:=2549) (by decide)
      (fun p hp => ⟨(eligible hp).1,(eligible hp).2,(eligible hp).1.ne_zero⟩)
      (show w.primeFactors.card ≤ (((Finset.range 2549).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 0))).card by
        rw [PrimeCut26.card7]; omega)
    exact (not_lt_of_ge (by exact_mod_cast he : (7:ℚ) ≤ k)) ((hk.trans_le lim).trans PrimeCut26.prod7)

end Index26

namespace Index26

/-- At multiplier seven the support omits seven. At any larger odd
multiplier inserting the single factor 7/6 still leaves the product below nine. -/
theorem higher_support {w k : ℕ} (hw : 1 < w) (ho : Odd w) (hko : Odd k)
    (hge : 7 ≤ k) (hc : (w^2).Coprime k) (hs : (∑ d ∈ (w^2).divisors,d) = w^2*k) :
    1173 ≤ w.primeFactors.card := by
  by_contra! hsmall
  let S := w.primeFactors.erase 7
  have lt7 : (∏ p ∈ S, ((p : ℚ) / ((p-1 : ℕ) : ℚ))) < 7 := by
    apply lt_of_le_of_lt (Rank26.primeProduct_le (e:=7) (B:=9479) (by decide) ?_ ?_)
        PrimeCut26.prod7skip
    · intro p hp
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
      refine ⟨Nat.prime_of_mem_primeFactors hm,?_,hne⟩
      intro he
      exact ho.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hm)
    · rw [PrimeCut26.card7skip]
      have hh := Finset.card_le_card (Finset.erase_subset 7 w.primeFactors)
      change S.card ≤ w.primeFactors.card at hh
      omega
  have hrat := index_lt_euler hw hs
  by_cases mem : 7 ∈ w.primeFactors
  · have hne : k ≠ 7 := by
      intro he; subst k
      apply (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨7,by decide,dvd_pow (Nat.dvd_of_mem_primeFactors mem) (by decide : 2≠0),dvd_rfl⟩) hc
    have hk9 : 9 ≤ k := by obtain ⟨t,ht⟩ := hko; omega
    have eqp := Finset.mul_prod_erase w.primeFactors (fun p : ℕ => (p : ℚ) / ((p-1 : ℕ) : ℚ)) mem
    change ((7 : ℚ) / 6) * (∏ p ∈ S, ((p : ℚ) / ((p-1 : ℕ) : ℚ))) = _ at eqp
    rw [← eqp, show ((7 : ℚ) / 6) = 7/6 by norm_num] at hrat
    have h9 : (9:ℚ) ≤ k := by exact_mod_cast hk9
    linarith
  · have hS : S = w.primeFactors := Finset.erase_eq_of_notMem mem
    rw [hS] at lt7
    exact (not_lt_of_ge (by exact_mod_cast hge : (7:ℚ) ≤ k)) (hrat.trans lt7)

end Index26

namespace Index26

/-- For a squarefree root, each prime in the root has to occur in a
cyclotomic factor. All but 3 then contribute a factor of 3 to the divisor sum. -/
theorem small_support_of_squarefree {w k : ℕ} (hw : Squarefree w) (hk : Squarefree k)
    (he : ArithmeticFunction.sigma 1 (w^2) = w^2*k) :
    w.primeFactors.card ≤ 4 := by
  have allowed (p : ℕ) (hm : p ∈ w.primeFactors) : p=3 ∨ p%3=1 := by
    have hprime := Nat.prime_of_mem_primeFactors hm
    have hs : p ∣ ArithmeticFunction.sigma 1 (w^2) := by
      rw [he]
      exact (dvd_pow (Nat.dvd_of_mem_primeFactors hm) (by decide : 2≠0)).trans (dvd_mul_right _ _)
    rw [Sqf26.sigma_square hw] at hs
    obtain ⟨q,_,hd⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hs
    exact Cyclo26.prime_dvd_cyclo hprime hd
  have hd := Sqf26.three_pow_card_erase_dvd_sigma_square hw allowed
  rw [he] at hd
  have hh := Nat.factorization_le_iff_dvd
      (show 3^(w.primeFactors.erase 3).card ≠ 0 by positivity)
      (Nat.mul_ne_zero (pow_ne_zero _ hw.ne_zero) hk.ne_zero) |>.2 hd
  have h3 := hh 3
  rw [Nat.factorization_mul (pow_ne_zero _ hw.ne_zero) hk.ne_zero] at h3
  simp only [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 3),mul_one] at h3
  have hw3 := hw.natFactorization_le_one 3
  have hk3 := hk.natFactorization_le_one 3
  change (w.primeFactors.erase 3).card ≤ 2 * w.factorization 3 + k.factorization 3 at h3
  have hh' := Finset.card_erase_add_one (s:=w.primeFactors) (a:=3)
  by_cases hm : 3 ∈ w.primeFactors
  · have := hh' hm; omega
  · rw [Finset.erase_eq_of_notMem hm] at h3
    omega

end Index26

namespace OMA.R_oeis_a386424_R1_H1_R1

open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)

/-- A squarefree odd root greater than one cannot supply equal powerful parts. -/
theorem squarefree_root_excluded {w : ℕ} (ho : Odd w) (hw : 1 < w) (hf : Squarefree w) :
    pp (sigma 1 (w^2)) ≠ pp (w^2) := by
  intro he
  have hspos : 0 < sigma 1 (w^2) := by
    rw [sigma_one_apply]
    exact lt_of_lt_of_le (by positivity : 0 < w^2)
      (Finset.single_le_sum (fun i _ => Nat.zero_le i)
        (Nat.mem_divisors_self _ (by positivity : w^2 ≠ 0)))
  obtain ⟨k,hs,hk,hc⟩ := (Powerful26.pp_eq_pp_sq_iff (by omega) hspos.ne').1 he
  have hlow := Parity26.sigma_square_quotient ho hw hs
  have hcut := Index26.support_bounds hw ho hc (by rwa [← sigma_one_apply])
  have hshort := Index26.small_support_of_squarefree hf hk hs
  by_cases h3 : k=3
  · have := hcut.1 h3; omega
  by_cases h5 : k=5
  · have := hcut.2.1 h5; omega
  have := hcut.2.2 (show 7 ≤ k by obtain ⟨a,ha⟩ := hlow.1; omega)
  omega

/-- A prime multiplier forces exactly one unit of its valuation to come
from prime-power components whose base is one modulo the multiplier. -/
theorem prime_multiplier_balance {w k s : ℕ} (hw : 1 < w) (hp : k.Prime)
    (ho : Odd k) (hF : k-1=2^s) (hc : (w^2).Coprime k)
    (hs : sigma 1 (w^2) = w^2*k) :
    (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD k]),
      (2*w.factorization q+1).factorization k) = 1 := by
  have hn : ¬ k ∣ w := fun h =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨k,hp,dvd_pow h (by decide : 2≠0),dvd_rfl⟩) hc
  have hbal := Fermat26.factorization_balance (by omega : 0<w) hp ho hF
    (by rwa [← sigma_one_apply] : (∑ d ∈ (w^2).divisors, d) = w^2*k)
  simpa [Nat.factorization_eq_zero_of_not_dvd hn, hp.factorization_self] using hbal.symm

/-- The odd triperfect branch with the local constraints forced by its multiplier. -/
def H1 : Prop :=
  ∀ w : ℕ, Odd w → 1 < w → ¬ Squarefree w → (w^2).Coprime 3 →
    33 ≤ w.primeFactors.card →
    (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD 3]),
      (2*w.factorization q+1).factorization 3) = 1 →
    sigma 1 (w^2) ≠ w^2*3

/-- The multiplier-five branch. Its prime support omits five. -/
def H2 : Prop :=
  ∀ w : ℕ, Odd w → 1 < w → ¬ Squarefree w → (w^2).Coprime 5 →
    179 ≤ w.primeFactors.card →
    (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD 5]),
      (2*w.factorization q+1).factorization 5) = 1 →
    sigma 1 (w^2) ≠ w^2*5

/-- For larger multipliers, retain the valuation balance at every odd prime
whose predecessor is a power of two. -/
def H3 : Prop :=
  ∀ w k : ℕ, Odd w → 1 < w → ¬ Squarefree w → Odd k → 7 ≤ k →
    Squarefree k → (w^2).Coprime k → 1173 ≤ w.primeFactors.card →
    (∀ p s : ℕ, p.Prime → Odd p → p-1=2^s →
      2*w.factorization p+k.factorization p =
        ∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
          (2*w.factorization q+1).factorization p) →
    sigma 1 (w^2) ≠ w^2*k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a386424_R1.H1 := by
  intro three five large w ho hw _ he
  rw [← sigma_one_apply] at he
  have hn : sigma 1 (w^2) ≠ 0 := by
    rw [sigma_one_apply]
    have h := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self (w^2) (by positivity : w^2 ≠ 0))
    change w^2 ≤ ∑ d ∈ (w^2).divisors, d at h
    exact Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < w^2) h)
  obtain ⟨k,hs,hk,hc⟩ := (Powerful26.pp_eq_pp_sq_iff (by omega) hn).1 he
  have hns := fun hf => squarefree_root_excluded ho hw hf he
  have ⟨hodd,hmin⟩ := Parity26.sigma_square_quotient ho hw hs
  have hsum : (∑ d ∈ (w^2).divisors,d) = w^2*k := by rwa [← sigma_one_apply]
  obtain ⟨h3,h5,h7⟩ := Index26.support_bounds hw ho hc hsum
  by_cases ht : k=3
  · subst k
    exact three w ho hw hns hc (h3 rfl)
      (prime_multiplier_balance hw (by decide) hodd (s:=1) (by decide) hc hs) hs
  by_cases ht : k=5
  · subst k
    exact five w ho hw hns hc (h5 rfl)
      (prime_multiplier_balance hw (by decide) hodd (s:=2) (by decide) hc hs) hs
  have hge : 7≤k := by obtain ⟨a,ha⟩ := hodd; omega
  exact large w k ho hw hns hodd hge hk hc (Index26.higher_support hw ho hodd hge hc hsum)
    (fun p s hp hpo he => Fermat26.factorization_balance (by omega) hp hpo he hsum) hs

theorem necessary (old : OMA.R_oeis_a386424_R1.H1) : H1 ∧ H2 ∧ H3 := by
  have exclude {w k : ℕ} (ho : Odd w) (hw : 1 < w) (hf : Squarefree k)
      (hc : (w^2).Coprime k) (hcard : 2 ≤ w.primeFactors.card)
      (hs : sigma 1 (w^2)=w^2*k) : False := by
    have hnp : ¬ IsPrimePow w := by
      rw [isPrimePow_iff_card_primeFactors_eq_one]; omega
    apply old w ho hw hnp
    rw [← sigma_one_apply,hs]
    exact (Powerful26.pp_eq_pp_sq_iff (by omega) (Nat.mul_ne_zero (by positivity) hf.ne_zero)).2
      ⟨k,rfl,hf,hc⟩
  refine ⟨?_,?_,?_⟩
  · intro w ho hw _ hc hcard _ hs
    exact exclude ho hw Nat.prime_three.prime.squarefree hc (by omega) hs
  · intro w ho hw _ hc hcard _ hs
    exact exclude ho hw (by exact (by decide : Nat.Prime 5).prime.squarefree) hc (by omega) hs
  · intro w k ho hw _ _ _ hf hc hcard _ hs
    exact exclude ho hw hf hc (by omega) hs

end OMA.R_oeis_a386424_R1_H1_R1


namespace Twice26

open scoped BigOperators
open OMA.R_oeis_a386424_R1 (H1)
open OMA.S_oeis_a386424 (pp)
open Powerful26 (pp_eq_pp_sq_iff)

theorem h2_of_h1_of_not_three_dvd (h1 : H1) (w : ℕ) (hwOdd : Odd w) (hw : 1 < w)
    (hwPrimePow : ¬ IsPrimePow w) (h3w : ¬ 3 ∣ w) :
    pp (∑ d ∈ (2 * w ^ 2).divisors, d) ≠ pp (2 * w ^ 2) := by
  intro heq
  have hw0 : w ≠ 0 := by omega
  have hw20 : w ^ 2 ≠ 0 := pow_ne_zero _ hw0
  have hcop : Nat.Coprime 2 (w ^ 2) :=
    (Nat.coprime_two_left.mpr hwOdd).pow_right _
  have htwo : pp (2 * w ^ 2) = pp (w ^ 2) := by
    apply (pp_eq_pp_sq_iff hw0 (mul_ne_zero (by decide) hw20)).mpr
    exact ⟨2, Nat.mul_comm _ _, Nat.prime_two.squarefree, hcop.symm⟩
  let s := ∑ d ∈ (w ^ 2).divisors, d
  have hs0 : s ≠ 0 := by
    have hle : w ^ 2 ≤ s :=
      Finset.single_le_sum (fun d _ => Nat.zero_le d)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hw20⟩)
    omega
  have hsum2 : (∑ d ∈ (2 : ℕ).divisors, d) = 3 := by decide
  rw [hcop.sum_divisors_mul, hsum2, htwo] at heq
  change pp (3 * s) = pp (w ^ 2) at heq
  obtain ⟨k, hk, hkFree, hkCoprime⟩ :=
    (pp_eq_pp_sq_iff hw0 (mul_ne_zero (by decide) hs0)).mp heq
  have hd : 3 ∣ w ^ 2 * k := hk ▸ dvd_mul_right 3 s
  have h3w2 : ¬ 3 ∣ w ^ 2 := fun h => h3w (Nat.prime_three.dvd_of_dvd_pow h)
  obtain ⟨j, hj⟩ := (Nat.prime_three.dvd_mul.mp hd).resolve_left h3w2
  have hjk : j ∣ k := ⟨3, hj.trans (Nat.mul_comm _ _)⟩
  have hs : s = w ^ 2 * j := by
    rw [hj] at hk
    have he : 3 * s = 3 * (w ^ 2 * j) := hk.trans (by ac_rfl)
    omega
  exact h1 w hwOdd hw hwPrimePow
    ((pp_eq_pp_sq_iff hw0 hs0).mpr
      ⟨j, hs, hkFree.squarefree_of_dvd hjk, hkCoprime.coprime_dvd_right hjk⟩)

end Twice26

namespace TwiceSquarefree26

open OMA.S_oeis_a386424 (pp)
open Powerful26 (pp_eq_pp_sq_iff)
open ArithmeticFunction (sigma sigma_one_apply)

private theorem three_factorization_sigma {w s k : ℕ} (hw : Squarefree w)
    (hs : s ≠ 0) (h3w : 3 ∣ w) (hk : Squarefree k) (hc : Nat.Coprime (w ^ 2) k)
    (heq : 3 * s = w ^ 2 * k) : s.factorization 3 = 1 := by
  have h3w2 : 3 ∣ w ^ 2 := dvd_trans h3w (dvd_pow_self w (by decide))
  have h3k : ¬ 3 ∣ k := by
    intro h
    have hdiv := Nat.dvd_gcd h3w2 h
    change Nat.gcd (w ^ 2) k = 1 at hc
    rw [hc] at hdiv
    exact Nat.prime_three.not_dvd_one hdiv
  have hk3 : k.factorization 3 = 0 := by
    by_contra hn
    exact h3k ((Nat.prime_three.dvd_iff_one_le_factorization hk.ne_zero).mpr (by omega))
  have hw3 := Nat.factorization_eq_one_of_squarefree hw Nat.prime_three h3w
  have h := congrArg (fun n : ℕ => n.factorization 3) heq
  change (3 * s).factorization 3 = (w ^ 2 * k).factorization 3 at h
  rw [Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) hs,
    Nat.factorization_mul (pow_ne_zero _ hw.ne_zero) hk.ne_zero, Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hw3, hk3,
    Nat.prime_three.factorization_self] at h
  change 1 + s.factorization 3 = 2 + 0 at h
  omega

private theorem self_not_dvd_cyclo {q : ℕ} (hq : q.Prime) :
    ¬ q ∣ q ^ 2 + q + 1 := by
  intro hd
  have hzero : q ≡ 0 [MOD q] := Nat.dvd_iff_mod_eq_zero.mp dvd_rfl
  have hp := ((hzero.pow 2).add hzero).add_right 1
  have hd' : q ^ 2 + q + 1 ≡ 0 [MOD q] := Nat.dvd_iff_mod_eq_zero.mp hd
  have hone : 0 ≡ 1 [MOD q] := hd'.symm.trans hp
  have hq1 := Nat.mod_eq_of_lt (show 1 < q from hq.one_lt)
  simp [Nat.ModEq, hq1] at hone

private theorem three_case {w : ℕ} (hw : Squarefree w) (h3w : 3 ∣ w) {k : ℕ}
    (hk : Squarefree k) (hc : (w ^ 2).Coprime k) (hs : sigma 1 (w ^ 2) ≠ 0)
    (heq : 3 * sigma 1 (w ^ 2) = w ^ 2 * k) : False := by
  have hfac3 := three_factorization_sigma hw hs h3w hk hc heq
  have hw2 : w ^ 2 ∣ 3 * sigma 1 (w ^ 2) := ⟨k, heq⟩
  have hmods : ∀ q ∈ w.primeFactors, q = 3 ∨ q % 3 = 1 := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hqw := Nat.dvd_of_mem_primeFactors hq
    have hqws : q ∣ 3 * sigma 1 (w ^ 2) :=
      dvd_trans (dvd_trans hqw (dvd_pow_self w (by decide))) hw2
    rcases hp.dvd_mul.mp hqws with hq3 | hsig
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hq3)
    · rw [Sqf26.sigma_square hw] at hsig
      obtain ⟨r, _, hr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hsig
      exact Cyclo26.prime_dvd_cyclo hp hr
  have hcard := (Nat.prime_three.pow_dvd_iff_le_factorization hs).mp
    (Sqf26.three_pow_card_erase_dvd_sigma_square hw hmods)
  rw [hfac3] at hcard
  have h3mem : 3 ∈ w.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3w, hw.ne_zero⟩
  have hsig : sigma 1 (w ^ 2) = 13 * ∏ q ∈ w.primeFactors.erase 3, (q ^ 2 + q + 1) := by
    calc
      sigma 1 (w ^ 2) = ∏ q ∈ w.primeFactors, (q ^ 2 + q + 1) := Sqf26.sigma_square hw
      _ = _ := by
        conv_lhs => rw [← Finset.insert_erase h3mem]
        rw [Finset.prod_insert (Finset.notMem_erase _ _)]
        rfl
  by_cases hn : (w.primeFactors.erase 3).card = 0
  · have h3pow : 3 ^ 2 ∣ 3 * sigma 1 (w ^ 2) := (pow_dvd_pow_of_dvd h3w 2).trans hw2
    rw [hsig, Finset.card_eq_zero.mp hn, Finset.prod_empty] at h3pow
    exact (by decide : ¬ (3 : ℕ) ^ 2 ∣ 3 * (13 * 1)) h3pow
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (show (w.primeFactors.erase 3).card = 1 by omega)
    have hmem : q ∈ w.primeFactors := Finset.mem_of_mem_erase (by rw [hq]; simp)
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hqw := Nat.dvd_of_mem_primeFactors hmem
    have hqpow : q ^ 2 ∣ 3 * sigma 1 (w ^ 2) := (pow_dvd_pow_of_dvd hqw 2).trans hw2
    rw [hsig, hq, Finset.prod_singleton, ← mul_assoc] at hqpow
    have hcq := (hp.coprime_iff_not_dvd.mpr (self_not_dvd_cyclo hp)).pow_left 2
    have h39 : q ^ 2 ∣ 39 := hcq.dvd_of_dvd_mul_right hqpow
    have hfree : Squarefree (39 : ℕ) := by
      rw [show (39 : ℕ) = 3 * 13 by decide, Nat.squarefree_mul_iff]
      exact ⟨by decide, Nat.prime_three.squarefree, (show Nat.Prime 13 by decide).squarefree⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hfree q hp) (by simpa [pow_two] using h39)

theorem pp_twice_square_ne {w : ℕ} (hwOdd : Odd w) (hw : 1 < w) (hwFree : Squarefree w)
    (hsquare : pp (∑ d ∈ (w ^ 2).divisors, d) ≠ pp (w ^ 2)) :
    pp (∑ d ∈ (2 * w ^ 2).divisors, d) ≠ pp (2 * w ^ 2) := by
  intro heq
  have hw0 : w ≠ 0 := by omega
  have hw20 : w ^ 2 ≠ 0 := pow_ne_zero _ hw0
  have hcop : Nat.Coprime 2 (w ^ 2) := (Nat.coprime_two_left.mpr hwOdd).pow_right _
  have htwo : pp (2 * w ^ 2) = pp (w ^ 2) := by
    apply (pp_eq_pp_sq_iff hw0 (mul_ne_zero (by decide) hw20)).mpr
    exact ⟨2, Nat.mul_comm _ _, Nat.prime_two.squarefree, hcop.symm⟩
  let s := ∑ d ∈ (w ^ 2).divisors, d
  have hs0 : s ≠ 0 := by
    have hle : w ^ 2 ≤ s :=
      Finset.single_le_sum (fun d _ => Nat.zero_le d)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hw20⟩)
    omega
  have hsum2 : (∑ d ∈ (2 : ℕ).divisors, d) = 3 := by decide
  rw [hcop.sum_divisors_mul, hsum2, htwo] at heq
  change pp (3 * s) = pp (w ^ 2) at heq
  obtain ⟨k, hk, hkFree, hkCoprime⟩ :=
    (pp_eq_pp_sq_iff hw0 (mul_ne_zero (by decide) hs0)).mp heq
  by_cases h3w : 3 ∣ w
  · exact three_case hwFree h3w hkFree hkCoprime
      (by rw [sigma_one_apply]; exact hs0) (by rw [sigma_one_apply]; exact hk)
  · have hd : 3 ∣ w ^ 2 * k := hk ▸ dvd_mul_right 3 s
    have h3w2 : ¬ 3 ∣ w ^ 2 := fun h => h3w (Nat.prime_three.dvd_of_dvd_pow h)
    obtain ⟨j, hj⟩ := (Nat.prime_three.dvd_mul.mp hd).resolve_left h3w2
    have hjk : j ∣ k := ⟨3, hj.trans (Nat.mul_comm _ _)⟩
    have hs : s = w ^ 2 * j := by
      rw [hj] at hk
      have he : 3 * s = 3 * (w ^ 2 * j) := hk.trans (by ac_rfl)
      omega
    exact hsquare ((pp_eq_pp_sq_iff hw0 hs0).mpr
      ⟨j, hs, hkFree.squarefree_of_dvd hjk, hkCoprime.coprime_dvd_right hjk⟩)

end TwiceSquarefree26

namespace PowerFree26

open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)
open OMA.R_oeis_a386424_R1 (sigma_odd pp_ne_of not_four_dvd)

private theorem squarefree_root {a w : ℕ}
    (hfour : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ a * w ^ 2) : Squarefree w := by
  refine Nat.squarefree_iff_prime_squarefree.2 fun p hp hd => hfour p hp ?_
  have hsq := Nat.mul_dvd_mul hd hd
  have hpow : p ^ 4 ∣ w ^ 2 := by
    convert hsq using 1 <;> ring
  exact hpow.trans (dvd_mul_left _ _)

private theorem pp_ne_of_even_root {a w : ℕ}
    (ha : a = 1 ∨ a = 2) (hw : w ≠ 0) (he : Even w) :
    pp (sigma 1 (a * w ^ 2)) ≠ pp (a * w ^ 2) := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  have hn : a * w ^ 2 ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ hw)
  have hodd : Odd (sigma 1 (a * w ^ 2)) := by
    apply sigma_odd _ hn
    intro p _ hp2
    have haz : a.factorization p = 0 := by
      rcases ha with rfl | rfl
      · simp
      · simp [Nat.prime_two.factorization, Ne.symm hp2]
    rw [Nat.factorization_mul ha0 (pow_ne_zero _ hw), Finsupp.add_apply, haz, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact ⟨w.factorization p, by omega⟩
  refine pp_ne_of hn hodd.pos.ne' Nat.prime_two ?_ (not_four_dvd hodd)
  obtain ⟨r, rfl⟩ := he
  exact ⟨a * r ^ 2, by ring⟩

private theorem eq_one_of_pp_mul_square {a w : ℕ} (ha : a = 1 ∨ a = 2)
    (h : ∀ u : ℕ, Odd u → 1 < u → Squarefree u →
      pp (sigma 1 (a * u ^ 2)) ≠ pp (a * u ^ 2))
    (hw : w ≠ 0) (hfour : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ a * w ^ 2)
    (hpp : pp (sigma 1 (a * w ^ 2)) = pp (a * w ^ 2)) : w = 1 := by
  rcases Nat.even_or_odd w with he | ho
  · exact (pp_ne_of_even_root ha hw he hpp).elim
  · by_contra h1
    exact h w ho (by omega) (squarefree_root hfour) hpp

theorem conjecture_of_fourth_power_free
    (h1 : ∀ w : ℕ, Odd w → 1 < w → Squarefree w →
      pp (sigma 1 (w ^ 2)) ≠ pp (w ^ 2))
    (h2 : ∀ w : ℕ, Odd w → 1 < w → Squarefree w →
      pp (sigma 1 (2 * w ^ 2)) ≠ pp (2 * w ^ 2))
    (k : ℕ) (hk : 1 ≤ k) (hfour : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ k)
    (hpp : pp (∑ d ∈ k.divisors, d) = pp k) :
    (IsSquare k → k = 1) ∧ (∀ m : ℕ, k = 2 * m ^ 2 → k = 2) := by
  rw [← sigma_one_apply] at hpp
  constructor
  · rintro ⟨w, rfl⟩
    have hw : w ≠ 0 := by rintro rfl; simp at hk
    have h1' : ∀ u : ℕ, Odd u → 1 < u → Squarefree u →
        pp (sigma 1 (1 * u ^ 2)) ≠ pp (1 * u ^ 2) := by
      simpa using h1
    have hw1 := eq_one_of_pp_mul_square (.inl rfl) h1' hw
      (by simpa [sq] using hfour) (by simpa [sq] using hpp)
    simp [hw1]
  · intro m hm
    subst k
    have hm0 : m ≠ 0 := by rintro rfl; simp at hk
    have hm1 := eq_one_of_pp_mul_square (.inr rfl) h2 hm0 hfour hpp
    simp [hm1]


end PowerFree26

namespace OMA.R_oeis_a386424_R1_H1_R1
open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)

/-- Both parts of OEIS A386424 Conjecture 1 hold on the fourth-power-free integers. -/
theorem conjecture_on_fourth_power_free (n : ℕ) (hn : 1 ≤ n)
    (hfour : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ n)
    (he : pp (∑ d ∈ n.divisors, d) = pp n) :
    (IsSquare n → n = 1) ∧ (∀ w : ℕ, n = 2*w^2 → n = 2) := by
  apply PowerFree26.conjecture_of_fourth_power_free _ _ n hn hfour he
  · intro w ho hw hf
    exact squarefree_root_excluded ho hw hf
  · intro w ho hw hf
    rw [sigma_one_apply]
    apply TwiceSquarefree26.pp_twice_square_ne ho hw hf
    rw [← sigma_one_apply]
    exact squarefree_root_excluded ho hw hf

end OMA.R_oeis_a386424_R1_H1_R1
