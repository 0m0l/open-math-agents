import OMAReductions.R_Erdos1052_erdos_1052_R45
import Mathlib

-- Step Erdos1052.erdos_1052.R45.H1 by faddat (claude-code, claude-opus-5-5)
-- Unitary divisors correspond to subsets S of the prime factors; summing (-1)^|S| times the divisor
-- (or times 1) over all S gives prod (1 - p^a) (or 0), which splits the unitary divisors into two
-- halves of equal size; |prod (1 - p^a)| = prod (p^a - 1) < n gives the bounds.

namespace O6e1052r45

open OMA.R_Erdos1052_erdos_1052_R45

def UD (n : ℕ) : Finset ℕ := Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors

theorem sum_U {n : ℕ} (hn : n ≠ 0) (g : ℕ → ℤ) :
    ∑ d ∈ UD n, g d = ∑ S ∈ n.primeFactors.powerset, g (∏ p ∈ S, p ^ n.factorization p) :=
  Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => congrArg g (eq_ppart_of_mem_udiv hd))

theorem signed (P : Finset ℕ) (x : ℕ → ℤ) :
    ∑ t ∈ P.powerset, (-1 : ℤ) ^ t.card * ∏ a ∈ t, x a = ∏ a ∈ P, (1 - x a) := by
  rw [show (∏ a ∈ P, (1 - x a)) = ∏ a ∈ P, (-x a + 1) from
    Finset.prod_congr rfl (fun a _ => by ring), Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

/-- the signed sum of `g` over unitary divisors -/
theorem sgn_sum {n : ℕ} (hn : n ≠ 0) (x : ℕ → ℤ) (y : ℕ → ℤ)
    (hx : ∀ S ⊆ n.primeFactors, x (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, y p) :
    ∑ d ∈ (UD n).filter (fun d => Even d.primeFactors.card), x d -
      ∑ d ∈ (UD n).filter (fun d => Odd d.primeFactors.card), x d =
      ∏ p ∈ n.primeFactors, (1 - y p) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (UD n) (fun d => Even d.primeFactors.card)
    (fun d => (-1 : ℤ) ^ d.primeFactors.card * x d)
  rw [Finset.filter_congr (p := fun d : ℕ => ¬ Even d.primeFactors.card)
    (q := fun d : ℕ => Odd d.primeFactors.card) (fun d _ => Nat.not_even_iff_odd)] at h1
  have hE' : ∑ d ∈ (UD n).filter (fun d => Even d.primeFactors.card),
      (-1 : ℤ) ^ d.primeFactors.card * x d =
      ∑ d ∈ (UD n).filter (fun d => Even d.primeFactors.card), x d :=
    Finset.sum_congr rfl (fun d hd => by rw [Even.neg_one_pow (Finset.mem_filter.mp hd).2, one_mul])
  have hO' : ∑ d ∈ (UD n).filter (fun d => Odd d.primeFactors.card),
      (-1 : ℤ) ^ d.primeFactors.card * x d =
      -∑ d ∈ (UD n).filter (fun d => Odd d.primeFactors.card), x d := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun d hd => by
      rw [Odd.neg_one_pow (Finset.mem_filter.mp hd).2, neg_one_mul])
  rw [hE', hO'] at h1
  rw [← signed, sub_eq_add_neg, h1, sum_U hn]
  apply Finset.sum_congr rfl
  intro S hS
  rw [primeFactors_ppart (Finset.mem_powerset.mp hS), hx S (Finset.mem_powerset.mp hS)]

theorem key (n : ℕ) (hn : 2 ≤ n) :
    ((UD n).filter (fun d => Even d.primeFactors.card)).card = 2 ^ (n.primeFactors.card - 1) ∧
    ((UD n).filter (fun d => Odd d.primeFactors.card)).card = 2 ^ (n.primeFactors.card - 1) ∧
    (∑ d ∈ (UD n).filter (fun d => Even d.primeFactors.card), (d : ℤ)) -
      (∑ d ∈ (UD n).filter (fun d => Odd d.primeFactors.card), (d : ℤ)) =
      ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) ∧
    (4 ≤ n.factorization 2 →
      ∏ p ∈ n.primeFactors, p ^ n.factorization p = n →
      ∑ d ∈ UD n, d = 2 * n →
      2 * (∑ d ∈ (UD n).filter (fun d => Even d.primeFactors.card), (d : ℤ)) =
        2 * (n : ℤ) + ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) ∧
      2 * (∑ d ∈ (UD n).filter (fun d => Odd d.primeFactors.card), (d : ℤ)) =
        2 * (n : ℤ) - ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) ∧
      n < 2 * ∑ d ∈ (UD n).filter (fun d => Even d.primeFactors.card), d ∧
      2 * ∑ d ∈ (UD n).filter (fun d => Even d.primeFactors.card), d < 3 * n ∧
      n < 2 * ∑ d ∈ (UD n).filter (fun d => Odd d.primeFactors.card), d ∧
      2 * ∑ d ∈ (UD n).filter (fun d => Odd d.primeFactors.card), d < 3 * n ∧
      2 ^ (n.primeFactors.card - 1) ∣ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) := by
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hω : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hne
  set E := (UD n).filter (fun d => Even d.primeFactors.card) with hE
  set O := (UD n).filter (fun d => Odd d.primeFactors.card) with hO
  -- cardinalities
  have hc1 : (E.card : ℤ) - O.card = 0 := by
    have := sgn_sum hn0 (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun S _ => by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans ?_
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero hq (by simp)
  have hc2 : E.card + O.card = 2 ^ n.primeFactors.card := by
    have h := Finset.card_filter_add_card_filter_not (s := UD n) (fun d => Even d.primeFactors.card)
    rw [Finset.filter_congr (p := fun d : ℕ => ¬ Even d.primeFactors.card)
      (q := fun d : ℕ => Odd d.primeFactors.card) (fun d _ => Nat.not_even_iff_odd)] at h
    rw [h, ← Finset.card_powerset]
    exact Finset.card_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn0))
      (fun S hS => ppart_mem_udiv hn0 (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
  have h2pow : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hEc : E.card = 2 ^ (n.primeFactors.card - 1) := by omega
  have hOc : O.card = 2 ^ (n.primeFactors.card - 1) := by omega
  have hsgn : (∑ d ∈ E, (d : ℤ)) - (∑ d ∈ O, (d : ℤ)) =
      ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) :=
    sgn_sum hn0 (fun d => (d : ℤ)) (fun p => (p : ℤ) ^ n.factorization p)
      (fun S _ => by push_cast; rfl)
  refine ⟨hEc, hOc, hsgn, ?_⟩
  intro h4 hpow hU
  -- E + O = 2 n
  have hsum : (∑ d ∈ E, (d : ℤ)) + (∑ d ∈ O, (d : ℤ)) = 2 * (n : ℤ) := by
    have h := Finset.sum_filter_add_sum_filter_not (UD n) (fun d => Even d.primeFactors.card)
      (fun d => (d : ℤ))
    rw [Finset.filter_congr (p := fun d : ℕ => ¬ Even d.primeFactors.card)
      (q := fun d : ℕ => Odd d.primeFactors.card) (fun d _ => Nat.not_even_iff_odd)] at h
    refine h.trans ?_
    have := congrArg (Nat.cast : ℕ → ℤ) hU
    push_cast at this
    exact this
  -- the product is smaller than n in absolute value
  have habs : |∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p)| < n := by
    rw [Finset.abs_prod]
    calc ∏ p ∈ n.primeFactors, |(1 : ℤ) - (p : ℤ) ^ n.factorization p|
        < ∏ p ∈ n.primeFactors, ((p : ℤ) ^ n.factorization p) := by
          apply Finset.prod_lt_prod_of_nonempty _ _ hne
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have ha := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
            have : (2 : ℤ) ≤ (p : ℤ) ^ n.factorization p := by
              have h2 : 2 ≤ p ^ n.factorization p :=
                le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
              exact_mod_cast h2
            rw [abs_of_nonpos (by linarith)]
            linarith
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have : (1 : ℤ) ≤ (p : ℤ) ^ n.factorization p := by
              have h1 : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpp.pos
              exact_mod_cast h1
            rw [abs_of_nonpos (by linarith)]
            linarith
      _ = n := by exact_mod_cast hpow
  generalize ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) = PP at hsgn habs ⊢
  have hEs : ((∑ d ∈ E, d : ℕ) : ℤ) = ∑ d ∈ E, (d : ℤ) := by push_cast; rfl
  have hOs : ((∑ d ∈ O, d : ℕ) : ℤ) = ∑ d ∈ O, (d : ℤ) := by push_cast; rfl
  have hab := abs_lt.mp habs
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have : (n : ℤ) < 2 * ((∑ d ∈ E, d : ℕ) : ℤ) := by rw [hEs]; linarith
    exact_mod_cast this
  · have : 2 * ((∑ d ∈ E, d : ℕ) : ℤ) < 3 * (n : ℤ) := by rw [hEs]; linarith
    exact_mod_cast this
  · have : (n : ℤ) < 2 * ((∑ d ∈ O, d : ℕ) : ℤ) := by rw [hOs]; linarith
    exact_mod_cast this
  · have : 2 * ((∑ d ∈ O, d : ℕ) : ℤ) < 3 * (n : ℤ) := by rw [hOs]; linarith
    exact_mod_cast this
  · have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
    rw [← Finset.mul_prod_erase _ _ h2mem]
    apply Dvd.dvd.mul_left
    rw [← Finset.card_erase_of_mem h2mem, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow
    have := Nat.odd_iff.mp hodd
    have := Nat.one_le_pow (n.factorization p) p hpp.pos
    exact Nat.dvd_of_mod_eq_zero (by omega)

end O6e1052r45

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R45.H1 := by
  intro n hn
  exact O6e1052r45.key n hn
