import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2
import Mathlib

/-!
# Unitary perfect numbers of bounded two-adic valuation

Keep the unitary-divisor product formula and valuation count from the original proof.
The formula is read off the bijection between unitary divisors and sets of prime factors,
computing the exponents of the divisor attached to a set with `Nat.factorization_prod`.
In the remaining product, a positive integer gap bounds the smallest prime-power
component. Removing this component at most squares a scaled numerator. Iteration
gives an explicit bound on the number itself.
-/

namespace OMA.Helpers

theorem upn1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  have hn := h.2.ne'
  have hF : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
    rw [← Nat.insert_self_properDivisors hn, Finset.filter_insert, if_pos, Finset.sum_insert,
      Nat.properDivisors, Finset.filter_filter]
    · exact (congrArg (n + ·) h.1).trans (two_mul n).symm
    all_goals simp [Nat.div_self h.2]
  rw [← hF, Finset.prod_add_one]
  -- the exponents of the unitary divisor attached to a set T of prime factors
  have key (T) (hT : T ⊆ n.primeFactors) (q : ℕ) : (∏ p ∈ T, p ^ n.factorization p).factorization q
      = if q ∈ T then n.factorization q else 0 := by
    rw [Nat.factorization_prod fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero,
      Finsupp.finsetSum_apply, Finset.sum_congr rfl fun p hp => by
        rw [(Nat.prime_of_mem_primeFactors (hT hp)).factorization_pow, Finsupp.single_apply]]
    exact Finset.sum_ite_eq' T q _
  refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) Nat.primeFactors
    (fun T hT => ?_) (fun d hd => ?_) (fun T hT => ?_) (fun d hd => ?_) fun _ _ => rfl
  all_goals simp only [Finset.mem_powerset, Finset.mem_filter, Nat.mem_divisors] at *
  · have h0 : ∏ p ∈ T, p ^ n.factorization p ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero
    have hd : ∏ p ∈ T, p ^ n.factorization p ∣ n :=
      (Nat.factorization_le_iff_dvd h0 hn).1 fun q => by rw [key T hT]; split_ifs <;> simp
    refine ⟨⟨hd, hn⟩, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have e1 := (hp.dvd_iff_one_le_factorization h0).1 h1
    have e2 := (hp.dvd_iff_one_le_factorization (Nat.div_ne_zero_iff_of_dvd hd |>.2 ⟨hn, h0⟩)).1 h2
    rw [key T hT] at e1
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, key T hT] at e2
    split_ifs at e1 e2 <;> omega
  · exact Nat.primeFactors_mono hd.1.1 hn
  · ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, key T hT]
    split_ifs with hq
    · simpa [hq, Nat.factorization_eq_zero_iff] using hT hq
    · simp [hq]
  · nth_rw 2 [Nat.prod_primeFactors_pow_factorization (ne_zero_of_dvd_ne_zero hn hd.1.1)]
    exact Finset.prod_congr rfl fun p hp => by
      rw [← Nat.factorization_eq_of_coprime_left hd.2 (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hp),
        Nat.mul_div_cancel' hd.1.1]

theorem upn1052_card (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h]
    calc 2 ^ (n.primeFactors.erase 2).card = ∏ p ∈ n.primeFactors.erase 2, 2 := by
          rw [Finset.prod_const]
      _ ∣ ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          have hp2 := Finset.ne_of_mem_erase hp
          have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
          have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp2
          exact even_iff_two_dvd.1 (hodd.pow.add_odd odd_one)
      _ ∣ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hle : (n.primeFactors.erase 2).card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le (by omega)).1 hdvd
  rw [padicValNat.mul (by norm_num) hn.ne', padicValNat.self (by norm_num)] at hle
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega

/-- If each factor is at least m + 1, the product of the successors differs
from the product of the factors by a controlled multiplicative amount. -/
private theorem tail_product (T : Finset ℕ) (x : ℕ → ℕ) (m : ℕ)
    (least : ∀ i ∈ T, m + 1 ≤ x i) :
    (m + 1) * (∏ i ∈ T, (x i + 1)) ≤ (m + 2 ^ T.card) * (∏ i ∈ T, x i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h := ih fun j hj => least j (Finset.mem_insert_of_mem hj)
    have hm := Nat.le_mul_of_pos_right m (by positivity : 0 < 2 ^ T.card)
    have hx := Nat.mul_le_mul_left (2 ^ T.card) (least i (Finset.mem_insert_self ..))
    have step : (m + 2 ^ T.card) * (x i + 1) ≤ (m + 2 ^ (T.card + 1)) * x i := by
      rw [pow_succ]
      nlinarith only [hm, hx]
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    calc
      _ = ((m + 1) * ∏ j ∈ T, (x j + 1)) * (x i + 1) := by ring
      _ ≤ ((m + 2 ^ T.card) * ∏ j ∈ T, x j) * (x i + 1) := Nat.mul_le_mul_right _ h
      _ = ((m + 2 ^ T.card) * (x i + 1)) * ∏ j ∈ T, x j := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏ j ∈ T, x j) step

/-- After removing a smallest component q, the new numerator is a * (q + 1).
Scaling both numerators by C makes the new one at most the square of the old one. -/
private theorem product_bound (T : Finset ℕ) (x : ℕ → ℕ) (a b C : ℕ)
    (ha : 0 < a) (hc : 2 ^ T.card ≤ C) (pos : ∀ i ∈ T, 0 < x i)
    (balance : a * (∏ i ∈ T, (x i + 1)) = b * (∏ i ∈ T, x i)) :
    b * (∏ i ∈ T, x i) * C ≤ (a * C) ^ (2 ^ T.card) := by
  induction T using Finset.strongInductionOn generalizing a b with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp_all
    obtain ⟨s, hs, least⟩ := T.exists_min_image x hT
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pos s hs).ne'
    let P := ∏ i ∈ T, x i
    let Q := ∏ i ∈ T, (x i + 1)
    change a * Q = b * P at balance
    have gap : a < b := by
      have h := Nat.mul_lt_mul_of_pos_left
        (Finset.prod_lt_prod_of_nonempty pos (fun i _ => Nat.lt_succ_self (x i)) hT) ha
      change a * P < a * Q at h
      rw [balance] at h
      exact lt_of_not_ge fun hba => (not_lt_of_ge (Nat.mul_le_mul_right P hba)) h
    have tail : (m + 1) * Q ≤ (m + 2 ^ T.card) * P :=
      tail_product T x m fun i hi => by simpa only [hm] using least i hi
    have ratio : (m + 1) * b ≤ a * (m + 2 ^ T.card) :=
      (Nat.mul_le_mul_right_iff (Finset.prod_pos pos)).mp (calc
        ((m + 1) * b) * P = (m + 1) * (b * P) := by ring
        _ = a * ((m + 1) * Q) := by rw [← balance]; ring
        _ ≤ a * ((m + 2 ^ T.card) * P) := Nat.mul_le_mul_left _ tail
        _ = _ := by ring)
    have small : x s + 1 ≤ a * C := by
      have h := Nat.mul_le_mul_left (m + 1) (show a + 1 ≤ b from gap)
      rw [hm]
      exact (show m + 1 + 1 ≤ a * 2 ^ T.card by nlinarith only [ratio, h, ha]).trans
        (Nat.mul_le_mul_left _ hc)
    have split : (a * (x s + 1)) * (∏ j ∈ T.erase s, (x j + 1)) =
        (b * x s) * (∏ j ∈ T.erase s, x j) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Finset.mul_prod_erase T (fun j => x j + 1) hs,
        Finset.mul_prod_erase T x hs]
      exact balance
    have rem := ih (T.erase s) (Finset.erase_ssubset hs) (a * (x s + 1)) (b * x s)
      (by positivity) ((Nat.pow_le_pow_right (by decide) (Finset.card_le_card (Finset.erase_subset s T))).trans hc)
      (fun j hj => pos j (Finset.mem_of_mem_erase hj)) split
    have square : a * (x s + 1) * C ≤ (a * C) ^ 2 := by
      simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_left (a * C) small
    calc
      _ = (b * x s) * (∏ j ∈ T.erase s, x j) * C := by
        rw [Nat.mul_assoc b (x s), Finset.mul_prod_erase T x hs]
      _ ≤ _ := rem
      _ ≤ ((a * C) ^ 2) ^ (2 ^ (T.erase s).card) := Nat.pow_le_pow_left square _
      _ = _ := by rw [← pow_mul, ← Finset.card_erase_add_one hs, pow_succ' 2]

/-- With K = V + 2, every unitary perfect number of two-adic valuation at most V
is bounded by 2^(K * 2^K) / 2^(K + 1). -/
theorem unitaryPerfect_le (V : ℕ) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hv : padicValNat 2 n ≤ V) : n ≤ 2 ^ ((V + 2) * 2 ^ (V + 2)) / 2 ^ (V + 3) := by
  let x (p : ℕ) := p ^ n.factorization p
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < x p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have form := upn1052_formula n h
  have card : n.primeFactors.card ≤ V + 2 := (upn1052_card n h.2 form).trans (by omega)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) card
  have eqn : 1 * (∏ p ∈ n.primeFactors, (x p + 1)) = 2 * (∏ p ∈ n.primeFactors, x p) := by
    simpa only [one_mul, x, ← Nat.prod_primeFactors_pow_factorization h.2.ne'] using form
  have bound := product_bound n.primeFactors x 1 2 (2 ^ (V + 2)) (by decide) hc pos eqn
  rw [one_mul, ← Nat.prod_primeFactors_pow_factorization h.2.ne'] at bound
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  calc
    n * 2 ^ (V + 3) = 2 * n * 2 ^ (V + 2) := by rw [pow_succ]; ring
    _ ≤ _ := bound
    _ ≤ (2 ^ (V + 2)) ^ (2 ^ (V + 2)) := Nat.pow_le_pow_right (by positivity) hc
    _ = _ := (pow_mul 2 _ _).symm

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R2.H1 := by
  intro V
  exact (Set.finite_Iic _).subset fun n hn => OMA.Helpers.unitaryPerfect_le V hn.1 hn.2.2
