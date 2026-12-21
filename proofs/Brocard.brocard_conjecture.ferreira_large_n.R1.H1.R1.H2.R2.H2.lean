import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2
import Mathlib

/-! # Counting and weighting composite prime powers above a square -/

open Finset

namespace Brocard


/-- At most one integral kth power can enter this interval when k ≥ 3. -/
theorem next_power_past_short_square_gap {p g a b k : ℕ}
    (hg : g^3 ≤ p) (ha : 1 ≤ a) (hab : a < b) (hk : 3 ≤ k)
    (hlo : p^2 < a^k) : (p+g)^2 ≤ b^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  let t := a^(1+j)
  have he : a^(3+j) = a^2*t := by
    rw [show 3+j = 2+(1+j) by omega, pow_add]
  have hcube : a^(3+j) ≤ t^3 := by
    dsimp [t]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha (by omega)
  have hg6 : (g^2)^3 ≤ p^2 := by
    calc
      _ = (g^3)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hg 2
  have hgt : g^2 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    omega
  have hpg : p*g ≤ a*t := by
    have hprod := Nat.mul_le_mul (hlo.le.trans he.le) hgt
    by_contra! h
    have bad := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith only [hprod, bad]
  have hend : b^(3+j) = b^2 * b^(1+j) := by
    rw [show 3+j = 2+(1+j) by omega, pow_add]
  have hs : (a+1)^2 * t ≤ b^2 * b^(1+j) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hab 2) (Nat.pow_le_pow_left hab.le _)
  rw [hend]
  apply le_trans _ hs
  rw [he] at hlo
  nlinarith only [hlo, hpg, hgt]

private theorem short_gap_exponent {p g n : ℕ}
    (consec : ∀ r : ℕ, p < r → r < p+g → ¬r.Prime)
    (hi : n ∈ Ioo (p^2) ((p+g)^2))
    (hp : IsPrimePow n) (hc : ¬n.Prime) :
    3 ≤ n.factorization n.minFac := by
  have he := hp.minFac_pow_factorization_eq
  have prime := Nat.minFac_prime hp.ne_one
  obtain ⟨lo,up⟩ := mem_Ioo.mp hi
  by_contra! h
  interval_cases n.factorization n.minFac
  · rw [pow_zero] at he
    exact hp.ne_one he.symm
  · rw [pow_one] at he
    exact hc (he ▸ prime)
  · exact consec n.minFac (by nlinarith) (by nlinarith) prime

private def reducedExponent (k : ℕ) :=
  if 4 ∣ k then 4 else (if 2 ∣ k then k/2 else k).minFac

private theorem reducedExponent_spec {k : ℕ} (hk : 3 ≤ k) :
    reducedExponent k ∣ k ∧ 3 ≤ reducedExponent k ∧
      (reducedExponent k = 4 ∨ (reducedExponent k).Prime) := by
  by_cases h4 : 4 ∣ k
  · simp [reducedExponent, h4]
  by_cases h2 : 2 ∣ k
  · let t := k/2
    have ht : 2 ≤ t := by dsimp [t]; omega
    have he : k = 2*t := by dsimp [t]; omega
    have prime := Nat.minFac_prime (by omega : t ≠ 1)
    have dvd := Nat.minFac_dvd t
    have odd : t.minFac ≠ 2 := by
      intro h
      rw [h] at dvd
      omega
    simp only [reducedExponent, if_neg h4, if_pos h2]
    exact ⟨dvd.trans ⟨2, by omega⟩, by change 3 ≤ t.minFac; have := prime.two_le; omega, Or.inr prime⟩
  · have prime := Nat.minFac_prime (by omega : k ≠ 1)
    have dvd := Nat.minFac_dvd k
    have odd : k.minFac ≠ 2 := by intro h; rw [h] at dvd; contradiction
    simp only [reducedExponent, if_neg h4, if_neg h2]
    exact ⟨dvd, by have := prime.two_le; omega, Or.inr prime⟩

/-- All composite powers in the short interval inject into a budget
of odd prime exponents and the single exceptional exponent four. -/
theorem short_gap_reduced_bound (p g : ℕ) (hg : g^3 ≤ p)
    (consec : ∀ r : ℕ, p < r → r < p+g → ¬r.Prime) :
    ((Ioo (p^2) ((p+g)^2)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)).card ≤
      ((Icc 3 (Nat.log 2 ((p+g)^2))).filter (fun d => d = 4 ∨ d.Prime)).card := by
  let S := (Ioo (p^2) ((p+g)^2)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  let k (n : ℕ) := n.factorization n.minFac
  let d (n : ℕ) := reducedExponent (k n)
  have rep {n : ℕ} (hn : n ∈ S) :
      ∃ a : ℕ, 1 ≤ a ∧ a^(d n) = n ∧ 3 ≤ d n ∧
        d n ≤ Nat.log 2 ((p+g)^2) ∧ (d n = 4 ∨ (d n).Prime) := by
    obtain ⟨hi,hp,hc⟩ := mem_filter.mp hn
    have he : n.minFac^(k n) = n := hp.minFac_pow_factorization_eq
    have hk : 3 ≤ k n := short_gap_exponent consec hi hp hc
    obtain ⟨dvd,lo,kind⟩ := reducedExponent_spec hk
    obtain ⟨t,ht⟩ := dvd
    refine ⟨n.minFac^t, Nat.one_le_pow _ _ (Nat.minFac_pos _), ?_, lo, ?_,kind⟩
    · rw [← pow_mul, Nat.mul_comm t]
      exact (congrArg (fun e : ℕ => n.minFac^e) ht.symm).trans he
    · apply (Nat.le_of_dvd (by omega : 0 < k n) ⟨t,ht⟩).trans
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left (Nat.minFac_prime hp.ne_one).two_le _).trans
        (he.le.trans (mem_Ioo.mp hi).2.le)
  apply card_le_card_of_injOn d
  · intro n hn
    obtain ⟨_,_,_,lo,hi,kind⟩ := rep hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,kind⟩
  · intro n hn m hm same
    obtain ⟨a,ha,en,hk,_,_⟩ := rep hn
    obtain ⟨b,hb,em,_,_,_⟩ := rep hm
    rw [← same] at em
    obtain ⟨nl,nu⟩ := mem_Ioo.mp (mem_filter.mp hn).1
    obtain ⟨ml,mu⟩ := mem_Ioo.mp (mem_filter.mp hm).1
    rcases lt_trichotomy a b with h | h | h
    · have := next_power_past_short_square_gap hg ha h hk (show p^2 < a^(d n) by rw [en]; exact nl)
      omega
    · exact en.symm.trans ((congrArg (fun z : ℕ => z^(d n)) h).trans em)
    · have := next_power_past_short_square_gap hg hb h hk (show p^2 < b^(d n) by rw [em]; exact ml)
      omega

/-- Li's short-window remainder is contained in the range of the spacing lemma. -/
theorem cube_gap_of_short_window {p g : ℕ} (hg : 2 ≤ g)
    (small : (((p+g)^2-p^2)^25) < (p+g)^26) : g^3 ≤ p := by
  let q := p+g
  have he : (p+g)^2-p^2 = (p+g)*g + p*g := by
    apply Nat.sub_eq_of_eq_add
    ring
  have hpow := Nat.pow_le_pow_left (show q*g ≤ (p+g)^2-p^2 by rw [he]; dsimp [q]; omega) 25
  have hsmall : q^25 * g^25 < q^25 * q := by
    rw [← mul_pow, ← pow_succ]
    exact hpow.trans_lt small
  have hgq : g^25 < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ h)) hsmall
  have hfour : g^4 ≤ g^25 := Nat.pow_le_pow_right (by omega) (by decide)
  have hc : g ≤ g^3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ g) (by decide : 1 ≤ 3)
  have hd : 2*g^3 ≤ g^4 := by
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left (g^3) hg]
  dsimp [q] at hgq
  omega

/-- A direct short-gap Brocard criterion counting powers throughout (p²,q²). -/
theorem four_primes_of_short_gap_power_count (p g : ℕ) (hg : g^3 ≤ p)
    (consec : ∀ r : ℕ, p < r → r < p+g → ¬r.Prime)
    (many : ((Icc 3 (Nat.log 2 ((p+g)^2))).filter (fun d => d = 4 ∨ d.Prime)).card + 4 ≤
      ((Ioo (p^2) ((p+g)^2)).filter IsPrimePow).card) :
    4 ≤ ((Ioo (p^2) ((p+g)^2)).filter Nat.Prime).card := by
  let W := Ioo (p^2) ((p+g)^2)
  have partition := card_filter_add_card_filter_not (s := W.filter IsPrimePow) Nat.Prime
  have comp : ((W.filter IsPrimePow).filter (fun n => ¬n.Prime)) =
      W.filter (fun n => IsPrimePow n ∧ ¬n.Prime) := by
    simp [filter_filter]
  have sub : (W.filter IsPrimePow).filter Nat.Prime ⊆ W.filter Nat.Prime := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hp⟩
  rw [comp] at partition
  have bound := short_gap_reduced_bound p g hg consec
  have le := card_le_card sub
  dsimp [W] at partition le
  omega


private abbrev compositeWindow (x : ℕ) :=
  (Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
private abbrev exponent (n : ℕ) := n.factorization n.minFac
private abbrev expDiv (n : ℕ) := (exponent n).minFac

private theorem window_rep {x : ℕ} {n : ℕ} (hn : n ∈ compositeWindow x) :
    ∃ a : ℕ, 1 ≤ a ∧ a^(expDiv n) = n ∧ (expDiv n).Prime ∧
      3 ≤ expDiv n ∧ expDiv n ≤ Nat.log 2 (x*(x+1)) := by
  obtain ⟨hi, hp, hc⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
  have he : n.minFac^(exponent n) = n := hp.minFac_pow_factorization_eq
  have hk : 2 ≤ exponent n := by
    by_contra! h
    rcases (show exponent n = 0 ∨ exponent n = 1 by omega) with hz | ho
    · rw [hz, pow_zero] at he
      exact hp.ne_one he.symm
    · rw [ho, pow_one] at he
      exact hc (he ▸ Nat.minFac_prime hp.ne_one)
  have hd : (expDiv n).Prime := Nat.minFac_prime (by omega : exponent n ≠ 1)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd (exponent n)
  let a := n.minFac^t
  have ha : a^(expDiv n) = n := by
    change (n.minFac^t)^(exponent n).minFac = n
    rw [← pow_mul, Nat.mul_comm t, ← ht]
    exact he
  have hodd : expDiv n ≠ 2 := by
    intro h
    rw [h] at ha
    have hxa : x < a := by nlinarith
    nlinarith [Nat.mul_self_le_mul_self (show x+1 ≤ a by omega)]
  refine ⟨a, Nat.one_le_pow _ _ (Nat.minFac_pos _), ha, hd, ?_, ?_⟩
  · have := hd.two_le
    omega
  · apply (Nat.minFac_le (by omega : 0 < exponent n)).trans
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left (Nat.minFac_prime hp.ne_one).two_le _).trans (he.le.trans hu.le)

private theorem expDiv_injective (x : ℕ) : Set.InjOn expDiv (compositeWindow x) := by
  intro n hn m hm same
  obtain ⟨a, ha, en, _, hk, _⟩ := window_rep hn
  obtain ⟨b, hb, em, _, _, _⟩ := window_rep hm
  rw [← same] at em
  have ni := mem_Ioo.mp (mem_filter.mp hn).1
  have mi := mem_Ioo.mp (mem_filter.mp hm).1
  have hunit : 1^3 ≤ x := by nlinarith [ni.1, ni.2]
  have hmid : x*(x+1) ≤ (x+1)^2 := by nlinarith
  rcases lt_trichotomy a b with h | h | h
  · have := next_power_past_short_square_gap hunit ha h hk (show x^2 < a^(expDiv n) by rw [en]; exact ni.1)
    omega
  · exact en.symm.trans ((congrArg (fun z : ℕ => z^(expDiv n)) h).trans em)
  · have := next_power_past_short_square_gap hunit hb h hk (show x^2 < b^(expDiv n) by rw [em]; exact mi.1)
    omega

/-- The window contains at most one composite prime power per odd prime
divisor selected from its exponent. The base after regrouping may be composite. -/
theorem composite_prime_power_odd_exponents (x : ℕ) :
    ((Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      ((Icc 3 (Nat.log 2 (x*(x+1)))).filter Nat.Prime).card := by
  apply card_le_card_of_injOn expDiv
  · intro n hn
    obtain ⟨_, _, _, prime, lo, hi⟩ := window_rep hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hi⟩, prime⟩
  · exact expDiv_injective x

/-- Exceeding the odd-exponent budget forces an actual prime in the window. -/
theorem prime_of_power_count (x : ℕ)
    (h : ((Icc 3 (Nat.log 2 (x*(x+1)))).filter Nat.Prime).card <
      ((Ioo (x^2) (x*(x+1))).filter IsPrimePow).card) :
    ∃ p : ℕ, x^2 < p ∧ p < x*(x+1) ∧ p.Prime := by
  by_contra! hnone
  have eq : ((Ioo (x^2) (x*(x+1))).filter IsPrimePow) =
      ((Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) := by
    ext n
    simp only [mem_filter, mem_Ioo]
    exact ⟨fun ⟨hi, hp⟩ => ⟨hi, hp, hnone n hi.1 hi.2⟩, fun ⟨hi, hp, _⟩ => ⟨hi, hp⟩⟩
  rw [eq] at h
  exact (not_lt_of_ge (composite_prime_power_odd_exponents x)) h

open ArithmeticFunction

private theorem weighted_contribution {x n : ℕ} (hn : n ∈ compositeWindow x) :
    vonMangoldt n ≤ Real.log (x*(x+1) : ℕ) / expDiv n := by
  obtain ⟨a, ha, he, prime, _, _⟩ := window_rep hn
  have hi := (mem_Ioo.mp (mem_filter.mp hn).1).2
  have pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hlog := Real.log_le_log (pow_pos pos (expDiv n))
    (by exact_mod_cast (he.le.trans hi.le) :
      (a : ℝ)^(expDiv n) ≤ ((x*(x+1) : ℕ) : ℝ))
  rw [Real.log_pow] at hlog
  have hw : vonMangoldt n ≤ Real.log a := by
    conv_lhs => rw [← he, vonMangoldt_apply_pow prime.ne_zero]
    exact vonMangoldt_le_log
  apply hw.trans
  apply (le_div_iff₀ (by exact_mod_cast prime.pos : (0 : ℝ) < expDiv n)).mpr
  rwa [mul_comm]

/-- With no prime in the open interval, its entire Chebyshev mass comes
from the bounded set of composite powers. -/
theorem prime_of_psi_mass (x : ℕ) (hx : 0 < x)
    (h : (∑ d ∈ (Icc 3 (Nat.log 2 (x*(x+1)))).filter Nat.Prime,
        Real.log (x*(x+1) : ℕ) / d) <
      Chebyshev.psi (x*(x+1)-1 : ℕ) - Chebyshev.psi (x^2 : ℕ)) :
    ∃ p : ℕ, x^2 < p ∧ p < x*(x+1) ∧ p.Prime := by
  by_contra! hnone
  let b := x*(x+1)
  have hlt : x^2 < b := by dsimp [b]; nlinarith
  have split := sum_Ioc_consecutive (fun n => vonMangoldt n) (Nat.zero_le (x^2))
    (show x^2 ≤ b-1 by omega)
  have eq : Ioc (x^2) (b-1) = Ioo (x^2) b := by ext n; simp only [mem_Ioc, mem_Ioo]; omega
  rw [eq] at split
  change _ < Chebyshev.psi (b-1 : ℕ) - Chebyshev.psi (x^2 : ℕ) at h
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  rw [← split, add_sub_cancel_left] at h
  let S := (Ioo (x^2) b).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have reduce : ∑ n ∈ Ioo (x^2) b, vonMangoldt n = ∑ n ∈ S, vonMangoldt n := by
    dsimp [S]
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hn
    have hc := hnone n hl hu
    by_cases hp : IsPrimePow n <;> simp [hp, hc, vonMangoldt_eq_zero_iff.mpr]
  rw [reduce] at h
  let w (d : ℕ) := Real.log b / d
  apply (not_lt_of_ge ?_) h
  calc
      _ ≤ ∑ n ∈ S, w (expDiv n) := sum_le_sum fun _ hn => weighted_contribution hn
      _ = ∑ d ∈ S.image expDiv, w d := (sum_image (expDiv_injective x)).symm
      _ ≤ ∑ d ∈ (Icc 3 (Nat.log 2 b)).filter Nat.Prime, w d := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
          obtain ⟨_, _, _, prime, lo, hi⟩ := window_rep hn
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hi⟩, prime⟩
        · intro d _ _
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))) (Nat.cast_nonneg _)



private abbrev oddBudget (L : ℕ) := (Icc 3 L).filter Nat.Prime

private theorem oddBudget_mono {u v : ℕ} (h : u ≤ v) : oddBudget u ⊆ oddBudget v := by
  intro d hd
  obtain ⟨hi,hp⟩ := mem_filter.mp hd
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,up.trans h⟩,hp⟩

/-- Two consecutive upper windows share a single composite-power budget.
There is no need to assume a prime in the lower Oppermann windows. -/
theorem four_primes_of_adjacent_upper_counts (p : ℕ) (hp : 64 ≤ p)
    (consec : ∀ r : ℕ, p < r → r < p+2 → ¬r.Prime)
    (counts : ∀ m ∈ Icc p (p+1), (oddBudget (Nat.log 2 (m*(m+1)))).card <
        ((Ioo (m^2) (m*(m+1))).filter IsPrimePow).card) :
    4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  let L := Nat.log 2 (p*(p+1))
  let U := Nat.log 2 ((p+2)^2)
  let A := (Ioo (p^2) (p*(p+1))).filter IsPrimePow
  let B := (Ioo ((p+1)^2) ((p+1)*(p+1+1))).filter IsPrimePow
  let W := (Ioo (p^2) ((p+2)^2)).filter IsPrimePow
  have hL : 11 ≤ L := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (by decide : 2^11 ≤ 64*65).trans (Nat.mul_le_mul hp (by omega))
  have four : 4 ≤ (oddBudget L).card :=
    (by decide : 4 ≤ (oddBudget 11).card).trans (card_le_card (oddBudget_mono hL))
  have hU : U ≤ L+1 := by
    have hu : (p+2)^2 ≤ p*(p+1)*2 := by nlinarith
    simpa [U, L, Nat.log_mul_base (by decide : 1 < 2) (by positivity : p*(p+1) ≠ 0)]
      using Nat.log_mono_right (b := 2) hu
  have subexp : (Icc 3 U).filter (fun d => d = 4 ∨ d.Prime) ⊆
      insert 4 (insert (L+1) (oddBudget L)) := by
    intro d hd
    obtain ⟨hi,rfl | prime⟩ := mem_filter.mp hd
    · simp
    · obtain ⟨lo,up⟩ := mem_Icc.mp hi
      by_cases last : d = L+1
      · simp [last]
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,prime⟩))
  have budget := (card_le_card subexp).trans (card_insert_le _ _)
  have plus := card_insert_le (L+1) (oddBudget L)
  have ha : (oddBudget L).card < A.card := counts p (by simp)
  have hb : (oddBudget L).card < B.card := by
    apply lt_of_le_of_lt _ (counts (p+1) (by simp))
    exact card_le_card (oddBudget_mono (Nat.log_mono_right (by nlinarith)))
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro r hr hs
    have := (mem_Ioo.mp (mem_filter.mp hr).1).2
    have := (mem_Ioo.mp (mem_filter.mp hs).1).1
    nlinarith
  have inc : A ∪ B ⊆ W := by
    intro r hr
    rcases mem_union.mp hr with h | h
    · obtain ⟨hi,hpow⟩ := mem_filter.mp h
      obtain ⟨lo,up⟩ := mem_Ioo.mp hi
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,by nlinarith⟩,hpow⟩
    · obtain ⟨hi,hpow⟩ := mem_filter.mp h
      obtain ⟨lo,up⟩ := mem_Ioo.mp hi
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by nlinarith,by nlinarith⟩,hpow⟩
  have total := card_le_card inc
  rw [card_union_of_disjoint ab] at total
  apply four_primes_of_short_gap_power_count p 2 (by omega) consec
  change ((Icc 3 U).filter (fun d => d = 4 ∨ d.Prime)).card + 4 ≤ W.card
  omega

private theorem count_four_witnesses {p a b c d : ℕ}
    (order : p^2 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < (p+2)^2)
    (pr : a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime) :
    4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {a,b,c,d}
  obtain ⟨hl,hab,hbc,hcd,hu⟩ := order
  have card : S.card = 4 := by
    simp [S,ne_of_lt hab,ne_of_lt (hab.trans hbc),ne_of_lt ((hab.trans hbc).trans hcd),
      ne_of_lt hbc,ne_of_lt (hbc.trans hcd),ne_of_lt hcd]
  rw [← card]
  apply card_le_card
  intro r hr
  simp only [S, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> apply mem_filter.mpr <;>
    constructor <;> first | exact mem_Ioo.mpr ⟨by omega,by omega⟩ | tauto

private theorem small_prime_square_windows (p : ℕ) (lo : 3 ≤ p) (hi : p < 64)
    (prime : p.Prime) : 4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  interval_cases p <;> norm_num at prime
  · exact count_four_witnesses (a := 11) (b := 13) (c := 17) (d := 19) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 29) (b := 31) (c := 37) (d := 41) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 53) (b := 59) (c := 61) (d := 67) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 127) (b := 131) (c := 137) (d := 139) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 173) (b := 179) (c := 181) (d := 191) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 293) (b := 307) (c := 311) (d := 313) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 367) (b := 373) (c := 379) (d := 383) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 541) (b := 547) (c := 557) (d := 563) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 853) (b := 857) (c := 859) (d := 863) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 967) (b := 971) (c := 977) (d := 983) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 1373) (b := 1381) (c := 1399) (d := 1409) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 1693) (b := 1697) (c := 1699) (d := 1709) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 1861) (b := 1867) (c := 1871) (d := 1873) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 2213) (b := 2221) (c := 2237) (d := 2239) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 2819) (b := 2833) (c := 2837) (d := 2843) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 3491) (b := 3499) (c := 3511) (d := 3517) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 3727) (b := 3733) (c := 3739) (d := 3761) (by decide) (by norm_num)

private theorem four_primes_for_index (n : ℕ) (hn : 1 ≤ n)
    (many : let p := Nat.nth Nat.Prime n
      64 ≤ p → ∀ m ∈ Icc p (p+1), (oddBudget (Nat.log 2 (m*(m+1)))).card <
        ((Ioo (m^2) (m*(m+1))).filter IsPrimePow).card) :
    4 ≤ ((Ioo ((Nat.nth Nat.Prime n)^2) ((Nat.nth Nat.Prime (n+1))^2)).filter Nat.Prime).card := by
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  have hnp : n+2 ≤ p := Nat.add_two_le_nth_prime n
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have pp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have qp : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := qp.odd_of_ne_two (by omega)
  have two : p+2 ≤ q := by omega
  have first : 4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
    by_cases large : 64 ≤ p
    · apply four_primes_of_adjacent_upper_counts p large
      · intro r lo hi prime
        exact (not_le_of_gt lo) (Nat.le_nth_of_lt_nth_succ (hi.trans_le two) prime)
      · intro m hm
        exact many large m hm
    · exact small_prime_square_windows p (by omega) (by omega) pp
  apply first.trans (card_le_card ?_)
  intro r hr
  obtain ⟨hi,pr⟩ := mem_filter.mp hr
  obtain ⟨lo,up⟩ := mem_Ioo.mp hi
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,up.trans_le (Nat.pow_le_pow_left two 2)⟩,pr⟩

/-- The remaining analytic hypothesis of the reduction implies eventual Brocard. -/
theorem eventual_brocard_of_upper_power_counts
    (many : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2.H1) :
    type_of% @brocard_conjecture.ferreira_large_n := by
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp many
  filter_upwards [Filter.eventually_ge_atTop (max 1 X)] with n hn
  apply four_primes_for_index n (by omega)
  dsimp only
  intro _ m hm
  have := (mem_Icc.mp hm).1
  have := Nat.add_two_le_nth_prime n
  exact hX m (by omega)

/-- For full Brocard the count bound is only needed at p and p+1 for
prime p ≥ 64. The smaller prime endpoints have explicit prime witnesses. -/
theorem brocard_of_upper_power_counts_from_64
    (many : ∀ p : ℕ, p.Prime → 64 ≤ p → ∀ m ∈ Icc p (p+1),
      ((Icc 3 (Nat.log 2 (m*(m+1)))).filter Nat.Prime).card <
        ((Ioo (m^2) (m*(m+1))).filter IsPrimePow).card) :
    type_of% @brocard_conjecture := by
  intro n hn
  exact four_primes_for_index n hn (many _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _))


private theorem window_minFac_injective (x : ℕ) :
    Set.InjOn Nat.minFac (compositeWindow x) := by
  have step {n m : ℕ} (hn : n ∈ compositeWindow x)
      (hm : m ∈ compositeWindow x) (same : n.minFac = m.minFac)
      (hlt : n < m) : False := by
    obtain ⟨ni, np, _⟩ := mem_filter.mp hn
    obtain ⟨mi, mp, _⟩ := mem_filter.mp hm
    obtain ⟨nl, nu⟩ := mem_Ioo.mp ni
    obtain ⟨_, mu⟩ := mem_Ioo.mp mi
    have en : n.minFac ^ exponent n = n := np.minFac_pow_factorization_eq
    have em : n.minFac ^ exponent m = m := by
      rw [same]; exact mp.minFac_pow_factorization_eq
    have base := (Nat.minFac_prime np.ne_one).two_le
    have exps : exponent n < exponent m := by
      by_contra! h
      have := Nat.pow_le_pow_right (by omega : 1 ≤ n.minFac) h
      rw [en, em] at this
      omega
    have twice : 2*n ≤ m := by
      calc
        2*n ≤ n.minFac*n := Nat.mul_le_mul_right _ base
        _ = n.minFac^(exponent n+1) := by rw [pow_succ, en, mul_comm]
        _ ≤ n.minFac^exponent m := Nat.pow_le_pow_right (by omega) exps
        _ = m := em
    have xpos : 1 ≤ x := by nlinarith
    nlinarith
  intro n hn m hm same
  rcases lt_trichotomy n m with h | h | h
  · exact (step hn hm same h).elim
  · exact h
  · exact (step hm hn same.symm h).elim

/-- Isolating bounded prime bases compresses the remaining exponent budget. -/
theorem composite_prime_power_split_exponents (x k : ℕ) (hk : 1 ≤ k) :
    ((Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      ((Icc 3 (Nat.log 2 (x*(x+1)) / k)).filter Nat.Prime).card + 2^k := by
  let S := compositeWindow x
  let small := S.filter (fun n => n.minFac < 2^k)
  let large := S.filter (fun n => ¬n.minFac < 2^k)
  have hs : small.card ≤ 2^k := by
    have bound : small.card ≤ (range (2^k)).card := by
      apply card_le_card_of_injOn Nat.minFac
      · intro n hn
        obtain ⟨_, hu⟩ := mem_filter.mp hn
        exact mem_range.mpr hu
      · intro n hn m hm same
        exact window_minFac_injective x (mem_filter.mp hn).1 (mem_filter.mp hm).1 same
    simpa using bound
  have hl : large.card ≤ (oddBudget (Nat.log 2 (x*(x+1)) / k)).card := by
    apply card_le_card_of_injOn expDiv
    · intro n hn
      obtain ⟨hn, hb⟩ := mem_filter.mp hn
      obtain ⟨_, _, _, prime, lo, _⟩ := window_rep hn
      have np := (mem_filter.mp hn).2.1
      have nu := (mem_Ioo.mp (mem_filter.mp hn).1).2
      have en : n.minFac ^ exponent n = n := np.minFac_pow_factorization_eq
      have kpos : 0 < exponent n := by
        by_contra! h
        have hz : exponent n = 0 := by omega
        rw [hz, pow_zero] at en
        exact np.ne_one en.symm
      have dk : expDiv n ≤ exponent n := Nat.minFac_le kpos
      have power : 2^(k*expDiv n) ≤ x*(x+1) := by
        calc
          2^(k*expDiv n) = (2^k)^expDiv n := by rw [pow_mul]
          _ ≤ n.minFac^expDiv n := Nat.pow_le_pow_left (by omega) _
          _ ≤ n.minFac^exponent n := Nat.pow_le_pow_right (Nat.minFac_pos _) dk
          _ = n := en
          _ ≤ x*(x+1) := nu.le
      have bound := Nat.le_log_of_pow_le (by decide : 1 < 2) power
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by simpa [mul_comm] using bound)⟩, prime⟩
    · intro n hn m hm same
      exact expDiv_injective x (mem_filter.mp hn).1 (mem_filter.mp hm).1 same
  have partition := card_filter_add_card_filter_not (s := S) (fun n => n.minFac < 2^k)
  change small.card + large.card = S.card at partition
  change S.card ≤ _
  dsimp only [oddBudget] at hl
  omega

open Nat Filter Real

/- The Chebyshev annulus argument adapts ordinarybob, open-math-agents PR 189816. -/
private theorem annulus_average : ∀ᶠ m : ℕ in atTop,
    (m^2).primeCounting + (m/128)*(2*m).primeCounting < ((2*m)^2).primeCounting := by
  have c : 0<Real.log 2 := Real.log_pos (by norm_num)
  have slow := Real.isLittleO_log_id_atTop.bound
    (show 0<Real.log 2 / (64) by positivity)
  have sqT : Tendsto (fun m : ℕ => ((m:ℝ)^2)) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2≠0)).comp tendsto_natCast_atTop_atTop
  have upper := sqT.eventually (Chebyshev.eventually_primeCounting_le c)
  have slowN := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually slow
  have doubleT : Tendsto (fun m : ℕ => 2*(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have mid := doubleT.eventually (Chebyshev.eventually_primeCounting_le c)
  filter_upwards [eventually_ge_atTop 16,upper,slowN,mid] with m hm up slowM midM
  let x : ℝ := m
  let L := Real.log x
  let c' := Real.log 2
  have xx : (16:ℝ)≤x := by dsimp [x]; exact_mod_cast hm
  have xp : 0<x := by linarith
  have lp : 0<L := Real.log_pos (by linarith)
  have log4 : Real.log 4=2*c' := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num [c']
  have lx : 4*c'≤L := by
    have z := Real.log_le_log (show 0<(2:ℝ)^4 by norm_num) (show (2:ℝ)^4≤x by norm_num; exact xx)
    simpa [Real.log_pow,c',L] using z
  have sl : L*(64)≤c'*x := by
    change ‖Real.log x‖ ≤ c'/(64)*‖x‖ at slowM
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos lp,abs_of_pos xp] at slowM
    apply (le_div_iff₀ (by positivity : 0<(64:ℝ))).mp
    calc L ≤ _ := slowM
         _ = _ := by ring
  have up' : ((m^2).primeCounting:ℝ)*(2*L) ≤ (3*c')*x^2 := by
    have ff : ⌊((m:ℝ)^2)⌋₊=m^2 := by
      have ee : (m:ℝ)^2 = ((m^2:ℕ):ℝ) := by norm_cast
      exact (congrArg (fun a : ℝ => ⌊a⌋₊) ee).trans (Nat.floor_natCast (R:=ℝ) (m^2))
    rw [ff,Real.log_pow,log4] at up
    apply (le_div_iff₀ (by positivity : 0<2*L)).mp
    simpa [x,L,c',show 2*Real.log 2+Real.log 2=3*Real.log 2 by ring] using up
  let Y : ℕ := (2*m)^2
  have yy : (Y:ℝ)=(2*x)^2 := by dsimp [Y,x]; norm_cast
  have logY : Real.log (Y:ℝ)=2*(Real.log 2+L) := by
    rw [yy,Real.log_pow,Real.log_mul (by norm_num) xp.ne']; norm_num [L]
  have yp : 0<Real.log (Y:ℝ) := by rw [logY]; positivity
  have ly : Real.log (Y:ℝ) ≤ (5/2)*L := by rw [logY]; change 2*(c'+L) ≤ _; linarith
  have err : Real.log ((Y:ℝ)+1) ≤ 4*L := by
    have h1 : (Y:ℝ)+1 ≤ (2*x)^3 := by rw [yy]; nlinarith [sq_nonneg (2*x),mul_nonneg (sub_nonneg.mpr xx) (sq_nonneg x)]
    apply (Real.log_le_log (by positivity) h1).trans
    rw [Real.log_pow,Real.log_mul (by norm_num) xp.ne']
    change (3:ℝ)*(c'+L) ≤ _
    linarith
  have low := (div_le_iff₀ yp).mp (Chebyshev.pi_ge Y)
  have lower : 4*x^2*c'-4*L ≤ (Y.primeCounting:ℝ)*((5/2)*L) := by
    calc _ ≤ (Y:ℝ)*Real.log 2-Real.log ((Y:ℝ)+1) := by rw [yy] at err ⊢; dsimp [c']; nlinarith only [err]
         _ ≤ _ := low
         _ ≤ _ := mul_le_mul_of_nonneg_left ly (by positivity)
  have mf : ⌊2*(m:ℝ)⌋₊ = 2*m := by
    rw [show 2*(m:ℝ) = ((2*m:ℕ):ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [mf, Real.log_mul (by norm_num) xp.ne', log4] at midM
  have middle : ((2*m).primeCounting:ℝ)*L ≤ 6*c'*x := by
    have mid' := (le_div_iff₀ (show 0 < Real.log 2 + Real.log (m:ℝ) by linarith)).mp midM
    nlinarith only [mid', mul_nonneg (show 0 ≤ ((2*m).primeCounting:ℝ) by positivity) c.le]
  have hb : ((m/128:ℕ):ℝ) ≤ x/128 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    dsimp [x]
    exact_mod_cast Nat.div_mul_le_self m 128
  have product := mul_le_mul hb middle (by positivity) (by positivity)
  by_contra! bad
  have bound : (Y.primeCounting:ℝ) ≤ (m^2).primeCounting +
      ((m/128:ℕ):ℝ)*(2*m).primeCounting := by exact_mod_cast bad
  have ub := mul_le_mul_of_nonneg_right bound (show 0≤(5/2)*L by positivity)
  have ex : c'*x ≤ c'*x^2 := by
    nlinarith [mul_nonneg (show 0≤c'*x by positivity) (show 0≤x-1 by linarith)]
  have cp : 0 < c'*x^2 := by positivity
  nlinarith only [lower, up', ub, product, sl, ex, cp]

theorem eventually_odd_prime_budget_gap (K : ℕ) : ∀ᶠ L : ℕ in atTop,
    ((Icc 3 (L/16)).filter Nat.Prime).card + K ≤ ((Icc 3 L).filter Nat.Prime).card := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp annulus_average
  apply eventually_atTop.mpr
  refine ⟨(2*(T+128*(K+1)+4))^2, ?_⟩
  intro L hL
  let m := L.sqrt/2
  have large := Nat.le_sqrt'.mpr hL
  have hm : T ≤ m := by dsimp [m]; omega
  have hk : K+1 ≤ m/128 := by dsimp [m]; omega
  have wm : 2*m ≤ L.sqrt := by dsimp [m]; omega
  have up : (2*m)^2 ≤ L := (Nat.pow_le_pow_left wm 2).trans (Nat.sqrt_le' L)
  have lower : L/16 ≤ m^2 := by
    have ws : L.sqrt+1 ≤ 2*m+2 := by dsimp [m]; omega
    have hs := (Nat.lt_succ_sqrt' L).trans_le (Nat.pow_le_pow_left ws 2)
    have hpos : 2 ≤ m := by dsimp [m]; omega
    have sq := Nat.mul_self_le_mul_self (show 2*m+2 ≤ 4*m by omega)
    rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0<16)]
    nlinarith
  have mpos : 2 ≤ 2*m := by dsimp [m]; omega
  have pc := Nat.monotone_primeCounting mpos
  have two : (2:ℕ).primeCounting = 1 := by decide
  rw [two] at pc
  have mul := Nat.mul_le_mul hk pc
  have big := hT m hm
  have low := Nat.monotone_primeCounting lower
  have high := Nat.monotone_primeCounting up
  have sub : (Icc 3 (L/16)).filter Nat.Prime ⊆ (L/16).primesLE := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hi).2,hp⟩
  have sub' : L.primesLE ⊆ insert 2 ((Icc 3 L).filter Nat.Prime) := by
    intro n hn
    obtain ⟨hi,hp⟩ := Nat.mem_primesLE.mp hn
    have := hp.two_le
    by_cases h : n=2
    · simp [h]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,hp⟩)
  have v := card_le_card sub
  have w := card_le_card sub'
  have ins := card_insert_le 2 ((Icc 3 L).filter Nat.Prime)
  rw [Nat.primesLE_card_eq_primeCounting] at v w
  omega
/-- For every fixed target count, a single sufficiently large upper window
satisfying the prime-power hypothesis already contains that many primes. -/
theorem primes_of_single_upper_count (K : ℕ) : ∀ᶠ x : ℕ in atTop,
    (oddBudget (Nat.log 2 (x*(x+1)))).card <
      ((Ioo (x^2) (x*(x+1))).filter IsPrimePow).card →
    K ≤ ((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_odd_prime_budget_gap (K+65536))
  apply eventually_atTop.mpr
  refine ⟨2^T, ?_⟩
  intro x hx many
  have xb : x ≤ x*(x+1) := by nlinarith
  have L := Nat.le_log_of_pow_le (by decide : 1 < 2) (hx.trans xb)
  have gap := hT _ L
  have bound := composite_prime_power_split_exponents x 16 (by decide)
  norm_num only at bound
  let W := Ioo (x^2) (x*(x+1))
  have partition := card_filter_add_card_filter_not (s := W.filter IsPrimePow) Nat.Prime
  rw [filter_filter] at partition
  have sub : (W.filter IsPrimePow).filter Nat.Prime ⊆ W.filter Nat.Prime := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hp⟩
  have le := card_le_card sub
  simp only [filter_filter] at partition le
  dsimp only [W,oddBudget] at *
  omega

/-- Only the window based at each sufficiently large prime is needed. -/
theorem eventual_brocard_of_prime_start_counts
    (many : ∀ᶠ p : ℕ in atTop, p.Prime →
      (oddBudget (Nat.log 2 (p*(p+1)))).card <
        ((Ioo (p^2) (p*(p+1))).filter IsPrimePow).card) :
    type_of% @brocard_conjecture.ferreira_large_n := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (many.and (primes_of_single_upper_count 4))
  filter_upwards [eventually_ge_atTop X] with n hn
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  have hp : n+2 ≤ p := Nat.add_two_le_nth_prime n
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have both := hX p (by omega)
  have count := both.2 (both.1 (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n))
  apply count.trans (card_le_card ?_)
  intro r hr
  obtain ⟨hi,pr⟩ := mem_filter.mp hr
  obtain ⟨lo,up⟩ := mem_Ioo.mp hi
  have sq := Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,up.trans_le (by nlinarith : p*(p+1) ≤ q^2)⟩,pr⟩

/-- Chebyshev's upper bound at powers of four, with the logarithm cancelled. -/
private theorem four_pow_prime_budget : ∀ᶠ k : ℕ in atTop,
    k * (4^k).primeCounting ≤ 2 * 4^k := by
  have pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have grow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)
  filter_upwards [grow.eventually (Chebyshev.eventually_primeCounting_le pos),
    eventually_ge_atTop 1] with k up hk
  have floor4 : ⌊(4:ℝ)^k⌋₊ = (4:ℕ)^k := by
    rw [show (4:ℝ)^k = ((4^k:ℕ):ℝ) by norm_cast, Nat.floor_natCast]
  rw [floor4, Real.log_pow] at up
  have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h := (le_div_iff₀ (mul_pos kpos pos)).mp up
  have z : ((k:ℝ) * (((4:ℕ)^k).primeCounting:ℝ)) * Real.log 4 ≤
      (2*(4:ℝ)^k) * Real.log 4 := by linarith only [h]
  exact_mod_cast (le_of_mul_le_mul_right z pos)

private theorem composite_budget_at_scale : ∀ᶠ k : ℕ in atTop, ∀ x : ℕ,
    Nat.log 2 (x*(x+1)) ≤ k*4^k → k*(compositeWindow x).card ≤ 3*4^k := by
  filter_upwards [four_pow_prime_budget, eventually_ge_atTop 1] with k pc hk
  intro x h
  have hdiv : Nat.log 2 (x*(x+1))/k ≤ 4^k := by
    calc _ ≤ (k*4^k)/k := Nat.div_le_div_right h
         _ = _ := Nat.mul_div_cancel_left _ (by omega)
  have sub : oddBudget (Nat.log 2 (x*(x+1))/k) ⊆ (4^k).primesLE := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hi).2.trans hdiv,hp⟩
  have count := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at count
  have split := composite_prime_power_split_exponents x k hk
  have combine := Nat.mul_le_mul_left k (split.trans (Nat.add_le_add_right count _))
  have small := Nat.mul_le_mul_right (2^k) ((show k < 2^k from Nat.lt_two_pow_self).le)
  have pow4 : 2^k * 2^k = (4:ℕ)^k := by rw [← mul_pow]; norm_num
  rw [pow4] at small
  change k*(compositeWindow x).card ≤ k*((4^k).primeCounting + 2^k) at combine
  exact combine.trans (by rw [Nat.mul_add]; omega)

/-- With L the binary logarithm of the right endpoint, the composite
prime-power count is eventually at most 216 L / (log₂ L)². -/
theorem composite_prime_power_log_budget : ∀ᶠ x : ℕ in atTop,
    let L := Nat.log 2 (x*(x+1))
    (compositeWindow x).card * (Nat.log 2 L)^2 ≤ 216*L := by
  obtain ⟨T,threshold⟩ := eventually_atTop.mp composite_budget_at_scale
  let B := T+2
  apply eventually_atTop.mpr
  refine ⟨2^(B*4^B+1), ?_⟩
  intro x hx
  let L := Nat.log 2 (x*(x+1))
  have high : B*4^B < L := Nat.le_log_of_pow_le (by decide)
    (hx.trans (by nlinarith : x ≤ x*(x+1)))
  have ex : ∃ k : ℕ, L ≤ k*4^k := ⟨L, Nat.le_mul_of_pos_right _ (by positivity)⟩
  let k := Nat.find ex
  have top : L ≤ k*4^k := Nat.find_spec ex
  have kb : B < k := by
    by_contra! h
    have := Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 4) h)
    omega
  have kt : T ≤ k := by dsimp [B] at kb; omega
  have two : 2 ≤ k := by dsimp [B] at kb; omega
  have prev := Nat.find_min ex (show k-1 < k by omega)
  have prev' : (k-1)*4^(k-1) < L := by simpa using prev
  have step : 4^k = (4:ℕ)^(k-1)*4 := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
  have spread : k*4^k ≤ 8*L := by
    have tmp := Nat.mul_le_mul_right (4^(k-1)) (show k ≤ 2*(k-1) by omega)
    rw [step]
    nlinarith only [tmp,prev']
  have plog : k*4^k ≤ 2^(3*k) := by
    calc _ ≤ 2^k * 4^k := Nat.mul_le_mul_right _ ((show k < 2^k from Nat.lt_two_pow_self).le)
         _ = 2^(3*k) := by rw [← mul_pow, pow_mul]; norm_num
  have logcap : Nat.log 2 L ≤ 3*k := by
    calc _ ≤ Nat.log 2 (2^(3*k)) := Nat.log_mono_right (top.trans plog)
         _ = _ := Nat.log_pow (by decide) _
  have estimate := threshold k kt x top
  have sq := Nat.mul_le_mul_left (compositeWindow x).card (Nat.pow_le_pow_left logcap 2)
  have prod := Nat.mul_le_mul_right (9*k) estimate
  change (compositeWindow x).card * (Nat.log 2 L)^2 ≤ 216*L
  nlinarith only [sq,prod,spread]

/-- Exceeding the explicit composite budget by K supplies K genuine primes. -/
private theorem uniform_log_budget : ∀ᶠ x : ℕ in atTop, ∀ K : ℕ,
    let L := Nat.log 2 (x*(x+1))
    216*L / (Nat.log 2 L)^2 + K ≤ ((Ioo (x^2) (x*(x+1))).filter IsPrimePow).card →
    K ≤ ((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card := by
  filter_upwards [composite_prime_power_log_budget,eventually_ge_atTop 4] with x cap hx
  intro K
  let L := Nat.log 2 (x*(x+1))
  have hl : 2 ≤ L := Nat.le_log_of_pow_le (by decide) (by nlinarith)
  have hd : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) (by simpa using hl)
  have bound : (compositeWindow x).card ≤ 216*L / (Nat.log 2 L)^2 :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr cap
  dsimp only
  intro many
  change 216*L / (Nat.log 2 L)^2 + K ≤ _ at many
  let W := Ioo (x^2) (x*(x+1))
  have partition := card_filter_add_card_filter_not (s := W.filter IsPrimePow) Nat.Prime
  rw [filter_filter] at partition
  have sub : (W.filter IsPrimePow).filter Nat.Prime ⊆ W.filter Nat.Prime := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hp⟩
  have le := card_le_card sub
  simp only [filter_filter] at partition le
  dsimp only [W,compositeWindow] at *
  omega

theorem primes_of_log_budget (K : ℕ) : ∀ᶠ x : ℕ in atTop,
    let L := Nat.log 2 (x*(x+1))
    216*L / (Nat.log 2 L)^2 + K ≤ ((Ioo (x^2) (x*(x+1))).filter IsPrimePow).card →
    K ≤ ((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card :=
  uniform_log_budget.mono (fun _ hx => hx K)

/-- A quantitative sufficient prime-power count in one window per large prime. -/
theorem eventual_brocard_of_log_budget
    (many : ∀ᶠ p : ℕ in atTop, p.Prime →
      let L := Nat.log 2 (p*(p+1))
      216*L / (Nat.log 2 L)^2 + 4 ≤ ((Ioo (p^2) (p*(p+1))).filter IsPrimePow).card) :
    type_of% @brocard_conjecture.ferreira_large_n := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (many.and (primes_of_log_budget 4))
  filter_upwards [eventually_ge_atTop X] with n hn
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  have hp : n+2 ≤ p := Nat.add_two_le_nth_prime n
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have both := hX p (by omega)
  have count := both.2 (both.1 (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n))
  apply count.trans (card_le_card ?_)
  intro r hr
  obtain ⟨hi,pr⟩ := mem_filter.mp hr
  obtain ⟨lo,up⟩ := mem_Ioo.mp hi
  have sq := Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,up.trans_le (by nlinarith : p*(p+1) ≤ q^2)⟩,pr⟩


/-- The nonnegative excess over the composite bound in one upper window. -/
def upperPowerSurplus (m : ℕ) : ℕ :=
  let L := Nat.log 2 (m*(m+1))
  ((Ioo (m^2) (m*(m+1))).filter IsPrimePow).card - 216*L / (Nat.log 2 L)^2

/-- Different square windows supply distinct primes, allowing their surpluses
to add even when no individual window supplies four. -/
theorem sum_upper_surplus_le : ∀ᶠ p : ℕ in atTop, ∀ q : ℕ,
    ∑ m ∈ Ico p q, upperPowerSurplus m ≤ ((Ioo (p^2) (q^2)).filter Nat.Prime).card := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp uniform_log_budget
  filter_upwards [eventually_ge_atTop X] with p hp
  intro q
  let f (m : ℕ) := (Ioo (m^2) (m*(m+1))).filter Nat.Prime
  have each (m : ℕ) (hm : m ∈ Ico p q) : upperPowerSurplus m ≤ (f m).card := by
    have low := (mem_Ico.mp hm).1
    by_cases zero : upperPowerSurplus m = 0
    · simp [zero]
    apply hX m (by omega) (upperPowerSurplus m)
    dsimp [upperPowerSurplus] at *
    omega
  calc
    _ ≤ ∑ m ∈ Ico p q, (f m).card := sum_le_sum each
    _ = ((Ico p q).biUnion f).card := by
      symm
      apply card_biUnion
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro r hi hj
      have ai := mem_Ioo.mp (mem_filter.mp hi).1
      have aj := mem_Ioo.mp (mem_filter.mp hj).1
      rcases lt_or_gt_of_ne ne with h | h
      · have := Nat.pow_le_pow_left (show i+1 ≤ j by omega) 2
        nlinarith
      · have := Nat.pow_le_pow_left (show j+1 ≤ i by omega) 2
        nlinarith
    _ ≤ _ := by
      apply card_le_card
      intro r hr
      obtain ⟨m, hm, h⟩ := mem_biUnion.mp hr
      obtain ⟨hi,pr⟩ := mem_filter.mp h
      obtain ⟨lo,up⟩ := mem_Ioo.mp hi
      obtain ⟨a,b⟩ := mem_Ico.mp hm
      have hq := Nat.pow_le_pow_left (show m+1 ≤ q by omega) 2
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(Nat.pow_le_pow_left a 2).trans_lt lo,by nlinarith⟩,pr⟩

end Brocard

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2.H2 :=
  Brocard.composite_prime_power_odd_exponents
