-- Credit: @MBimrose
-- Credit: reciprocal-budget idea from `reductions/oeis-a007850.R1.lean` (@frido22); the new certificate and Lean development are ours.
import OMAReductions.R_oeis_a007850_R1
import Mathlib

/-!
# Reduction of step `oeis-a007850.R1.H3`

The step asks for the reciprocal-sum bound `< 3` for odd Giuga numbers with an
even number of prime factors and at least 13202 such factors.  We discharge
the finite range `card ≤ 30676` by a freshly formalised reciprocal-sum
certificate, and leave only the genuinely open tail `card ≥ 30678`, split
according to the parity of `card / 2`, i.e. `card % 4 ∈ {0, 2}`.
-/

namespace OMA.R_oeis_a007850_R1_H3_R1

open Finset OMA.S_oeis_a007850 OMA.GiugaDeriv

/-! ## Fresh finite reciprocal-sum certificate for cards up to 30676 -/

private def cut : ℕ := 50000
private def scl : ℕ := 10000

/-- Primes up to 11.  Any integer prime has no smaller element of this list
as a divisor; hence the test below is a superset of the primes. -/
private def smallDivs : List ℕ := [2, 3, 5, 7, 11]

/-- True on all primes (and possibly on a few rough composites). -/
private def rough (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallDivs.all (fun d => decide (p ≤ d ∨ p % d ≠ 0))

/-- Excess of `cut * scl / p + 1` over `scl`. -/
private def surplus (p : ℕ) : ℕ := cut * scl / p + 1 - scl

private def sieveTotal : ℕ :=
  ∑ p ∈ (Finset.range cut).filter (fun p => 2 < p ∧ rough p = true), surplus p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma sieveTotal_cert : 30676 * scl + sieveTotal < 3 * (cut * scl) := by
  decide +kernel

private lemma rough_of_prime {p : ℕ} (hp : p.Prime) : rough p = true := by
  have hall : smallDivs.all (fun d => decide (p ≤ d ∨ p % d ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    apply decide_eq_true
    by_cases hp_le : p ≤ d
    · exact Or.inl hp_le
    · refine Or.inr ?_
      intro hmod
      have hlt : d < p := Nat.lt_of_not_ge hp_le
      have hd_big : 2 ≤ d := by
        have hcheck : smallDivs.all (fun x => decide (2 ≤ x)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hcheck d hd)
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hcases := (Nat.dvd_prime hp).mp hdvd
      omega
  unfold rough
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hp.two_le, hall⟩

/-- Pointwise comparison of `cut * scl` with the local weight. -/
private lemma pointwise_weight (p : ℕ) (hp : 0 < p) :
    cut * scl ≤ p * (scl + if p < cut then surplus p else 0) := by
  split_ifs with hlt
  · have hround : cut * scl < p * (cut * scl / p + 1) := by
      calc
        cut * scl = p * (cut * scl / p) + cut * scl % p :=
          (Nat.div_add_mod (cut * scl) p).symm
        _ < p * (cut * scl / p) + p :=
          Nat.add_lt_add_left (Nat.mod_lt _ hp) _
        _ = p * (cut * scl / p + 1) := by ring
    have hge : scl ≤ cut * scl / p + 1 := by
      have hmul : p * scl ≤ cut * scl :=
        Nat.mul_le_mul_right scl (Nat.le_of_lt hlt)
      have hdiv : scl ≤ cut * scl / p := by
        exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hmul)
      omega
    have heq : scl + surplus p = cut * scl / p + 1 := by
      unfold surplus
      omega
    rw [heq]
    exact hround.le
  · have hcle : cut ≤ p := Nat.le_of_not_gt hlt
    have hmul : cut * scl ≤ p * scl := Nat.mul_le_mul_right scl hcle
    simpa using hmul

/-- Each reciprocal is bounded by the corresponding integer weight. -/
private lemma single_reciprocal_bound (p : ℕ) (hp : p.Prime) :
    (1 / (p : ℚ)) ≤
      (((scl + if p < cut then surplus p else 0 : ℕ) : ℚ) /
        ((cut * scl : ℕ) : ℚ)) := by
  let W : ℕ := scl + if p < cut then surplus p else 0
  have hcast : ((cut * scl : ℕ) : ℚ) ≤ (p : ℚ) * (W : ℚ) := by
    exact_mod_cast pointwise_weight p hp.pos
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hcs : (0 : ℚ) < ((cut * scl : ℕ) : ℚ) := by norm_num [cut, scl]
  calc
    (1 : ℚ) / (p : ℚ)
        = ((cut * scl : ℕ) : ℚ) / ((p : ℚ) * ((cut * scl : ℕ) : ℚ)) := by
          field_simp [hp0.ne', hcs.ne']
    _ ≤ ((p : ℚ) * (W : ℚ)) / ((p : ℚ) * ((cut * scl : ℕ) : ℚ)) := by
          apply div_le_div_of_nonneg_right hcast
          exact le_of_lt (mul_pos hp0 hcs)
    _ = (W : ℚ) / ((cut * scl : ℕ) : ℚ) := by
          field_simp [hp0.ne']

private lemma surplus_sum_le_sieveTotal {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hno2 : ∀ p ∈ T, p ≠ 2) :
    (∑ p ∈ T.filter (fun p => p < cut), surplus p) ≤ sieveTotal := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpT, hp_cut⟩ := Finset.mem_filter.mp hp
    have hpp := hT p hpT
    have hp_ne2 := hno2 p hpT
    have hgt2 : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm hp_ne2)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hp_cut, hgt2, rough_of_prime hpp⟩
  · intro _ _ _; exact Nat.zero_le _

private lemma card_le_30676_sum_lt_three {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hno2 : ∀ p ∈ T, p ≠ 2)
    (hcard : T.card ≤ 30676) :
    (∑ p ∈ T, (1 / (p : ℚ))) < 3 := by
  let W : ℕ → ℕ := fun p => scl + if p < cut then surplus p else 0
  have hsum_le :
      (∑ p ∈ T, (1 / (p : ℚ))) ≤
        (∑ p ∈ T, (W p : ℚ)) / ((cut * scl : ℕ) : ℚ) := by
    calc
      (∑ p ∈ T, (1 / (p : ℚ)))
          ≤ ∑ p ∈ T, ((W p : ℚ) / ((cut * scl : ℕ) : ℚ)) := by
            apply Finset.sum_le_sum
            intro p hp
            exact single_reciprocal_bound p (hT p hp)
      _ = (∑ p ∈ T, (W p : ℚ)) / ((cut * scl : ℕ) : ℚ) := by
            rw [Finset.sum_div]
  have hW_le : (∑ p ∈ T, W p) ≤ T.card * scl + sieveTotal := by
    dsimp [W]
    rw [Finset.sum_add_distrib]
    have hconst : (∑ p ∈ T, scl : ℕ) = T.card * scl := by
      simp [Finset.sum_const, mul_comm]
    have hsplit :
        (∑ p ∈ T, (if p < cut then surplus p else 0 : ℕ)) =
          ∑ p ∈ T.filter (fun p => p < cut), surplus p := by
      rw [Finset.sum_filter]
    rw [hconst, hsplit]
    exact Nat.add_le_add_left (surplus_sum_le_sieveTotal hT hno2) _
  have hnum_le : (∑ p ∈ T, W p) ≤ 30676 * scl + sieveTotal :=
    hW_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right scl hcard) _)
  have hnum_lt :
      ((∑ p ∈ T, W p : ℕ) : ℚ) < ((3 * (cut * scl) : ℕ) : ℚ) := by
    exact_mod_cast (lt_of_le_of_lt hnum_le sieveTotal_cert)
  have hpos : (0 : ℚ) < ((cut * scl : ℕ) : ℚ) := by norm_num [cut, scl]
  have hquot_lt : (∑ p ∈ T, (W p : ℚ)) / ((cut * scl : ℕ) : ℚ) < 3 := by
    rw [div_lt_iff₀ hpos]
    simpa [Nat.cast_mul] using hnum_lt
  exact lt_of_le_of_lt hsum_le hquot_lt

/-- Finite-range theorem: an odd Giuga number with card at most 30676
has arithmetic derivative below `3 n`. -/
lemma oddEvenBound30676 {n : ℕ} (h : IsGiuga n) (odd : Odd n)
    (count : n.primeFactors.card ≤ 30676) :
    arithDeriv n < 3 * n := by
  have hsum : (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3 := by
    apply card_le_30676_sum_lt_three
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
    · intro p hp hp2
      subst hp2
      exact (Nat.not_even_iff_odd.mpr odd)
        (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    · exact count
  have sf := giuga_squarefree h
  have hsQ : ((arithDeriv n : ℕ) : ℚ) < ((3 * n : ℕ) : ℚ) := by
    rw [derivative_ratio sf]
    push_cast
    have hn : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt h.1
    have hm := mul_lt_mul_of_pos_right hsum hn
    simpa [mul_comm, mul_left_comm, mul_assoc] using hm
  exact_mod_cast hsQ

/-- Residual class `card ≡ 0 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, IsGiuga n → Odd n → Even n.primeFactors.card →
    30678 ≤ n.primeFactors.card → n.primeFactors.card % 4 = 0 →
      (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3

/-- Residual class `card ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, IsGiuga n → Odd n → Even n.primeFactors.card →
    30678 ≤ n.primeFactors.card → n.primeFactors.card % 4 = 2 →
      (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3

theorem main : H1 → H2 → OMA.R_oeis_a007850_R1.H3 := by
  intro h1 h2 n hg odd ec hcard
  by_cases hsmall : n.primeFactors.card ≤ 30676
  · have hsum : (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3 := by
      apply card_le_30676_sum_lt_three
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
      · intro p hp hp2
        subst hp2
        exact (Nat.not_even_iff_odd.mpr odd)
          (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
      · exact hsmall
    exact hsum
  · have hge : 30678 ≤ n.primeFactors.card := by
      obtain ⟨t, ht⟩ := ec
      omega
    have hmod : n.primeFactors.card % 4 = 0 ∨ n.primeFactors.card % 4 = 2 := by
      obtain ⟨t, ht⟩ := ec
      omega
    rcases hmod with hm | hm
    · exact h1 n hg odd ec hge hm
    · exact h2 n hg odd ec hge hm

end OMA.R_oeis_a007850_R1_H3_R1
