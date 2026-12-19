import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3_H2_R1_H2_R1
import Mathlib

/-! Weight each term of the digit sum by the binary logarithm of p.
All the prime powers p^(T/p) together divide T!, so the sum of those
weights counted with multiplicity T/p is at most 2*T*log₂ T.
For R = log_p T - 1, the exponential saving absorbs the required
logarithm and constants. -/

open Finset
open scoped Classical

namespace OMA.Progression396

private lemma pow_upper (n : ℕ) (hn : 2 ≤ n) : n ≤ 2 ^ (2 * Nat.log 2 n) := by
  have := Nat.log_pos (by decide : 1 < 2) hn
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- Charge one log p for each multiple of p up to T. All charges fit into log(T!). -/
private lemma prime_sum (T : ℕ) (hT : 2 ≤ T) (P : Finset ℕ)
    (hP : P ⊆ T.factorial.primeFactors) :
    ∑ p ∈ P, T / p * Nat.log 2 p ≤ 2 * Nat.log 2 T * T := by
  have prime (p : ℕ) (hp : p ∈ T.factorial.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hp).1
  have val (p : ℕ) (hp : p.Prime) : T / p ≤ T.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p T < Nat.log p T + 2 by omega)]
    have h := single_le_sum (f := fun i => T / p^i) (fun i _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p T + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simpa using h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ p ∈ P, 2 ^ (T / p * Nat.log 2 p) := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ P, p ^ T.factorial.factorization p := by
      apply prod_le_prod'
      intro p hp
      have h := prime p (hP hp)
      rw [mul_comm (T/p), pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ h.ne_zero) _).trans
        (Nat.pow_le_pow_right h.pos (val p h))
    _ ≤ ∏ p ∈ T.factorial.primeFactors, p ^ T.factorial.factorization p := by
      apply prod_le_prod_of_subset_of_one_le' hP
      intro p hp _
      exact Nat.pow_pos (prime p hp).pos
    _ = T.factorial := (Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos T).ne').symm
    _ ≤ T^T := Nat.factorial_le_pow T
    _ ≤ 2^(2 * Nat.log 2 T * T) := by
      rw [pow_mul 2 (2 * Nat.log 2 T)]
      exact Nat.pow_le_pow_left (pow_upper T hT) _

/-- Enough digits to absorb the logarithmic weight and an arbitrary fixed constant. -/
private lemma ratio (p d A : ℕ) (hp : 6 ≤ p) (hd : 32 ≤ d) (ha : A ≤ d) :
    A * (d+2) * ((p+1)/2)^d ≤ p^d := by
  have expo : (d+2)^2 * 2^d ≤ 3^d := by
    clear ha
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      have h : (d+1+2)^2 * 2 ≤ (d+2)^2 * 3 := by nlinarith
      rw [pow_succ 2, pow_succ 3]
      calc
        _ = (d+1+2)^2 * 2 * 2^d := by ring
        _ ≤ (d+2)^2 * 3 * 2^d := Nat.mul_le_mul_right _ h
        _ = (d+2)^2 * 2^d * 3 := by ring
        _ ≤ 3^d * 3 := Nat.mul_le_mul_right _ ih
  have he := Nat.pow_le_pow_left (show 3 * ((p+1)/2) ≤ 2*p by omega) d
  rw [mul_pow, mul_pow] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
  calc
    _ = (A*(d+2)*2^d) * ((p+1)/2)^d := by ring
    _ ≤ ((d+2)^2*2^d) * ((p+1)/2)^d := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    _ ≤ 3^d * ((p+1)/2)^d := Nat.mul_le_mul_right _ expo
    _ ≤ _ := he

private lemma weighted_count {D B T p : ℕ} (hB : 16*D + 40 ≤ B) (hT : 2 ≤ T)
    (hpB : B < p) (hpow : p^B ≤ T) :
    let d := Nat.log p T - 1
    2 * Nat.log 2 T * D * ((T / p^(d+1)+1) * ((p+1)/2)^d) ≤ T/p * Nat.log 2 p := by
  intro d
  let L := Nat.log 2 p
  let q := p^(d+1)
  have hp : 1 < p := by omega
  have ht := Nat.lt_pow_succ_log_self hp T
  have hex := (Nat.pow_lt_pow_iff_right hp).mp (hpow.trans_lt ht)
  have hd : 16*D + 32 ≤ d := by dsimp [d]; omega
  have hq : q ≤ T := (Nat.pow_le_pow_right (by omega : 0 < p)
    (show d+1 ≤ Nat.log p T by dsimp [d]; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have hW : Nat.log 2 T ≤ 4 * (d+2) * L := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ T := Nat.pow_log_le_self _ (by omega)
      _ ≤ p^(Nat.log p T+1) := ht.le
      _ ≤ (2^(2*L))^(Nat.log p T+1) := Nat.pow_le_pow_left (pow_upper p hp) _
      _ = 2^(2*(Nat.log p T+1)*L) := by rw [← pow_mul]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by dsimp [d]; omega))
  have hblocks : T/q+1 ≤ 2*(T/q) := by
    have := (Nat.le_div_iff_mul_le (show 0 < q by dsimp [q]; positivity)).mpr
      (show 1*q ≤ T by simpa using hq)
    omega
  have hdiv : p^d*(T/q) ≤ T/p := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
    rw [show p^d*(T/q)*p = q*(T/q) by dsimp [q]; rw [pow_succ]; ring]
    exact Nat.mul_div_le _ _
  rw [mul_comm (T / p^(d+1)+1)]
  calc
    _ ≤ 2*(4*(d+2)*L)*D*(((p+1)/2)^d*(2*(T/q))) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hW))
        (Nat.mul_le_mul_left _ hblocks)
    _ = (16*D*(d+2)*((p+1)/2)^d)*(T/q)*L := by ring
    _ ≤ p^d*(T/q)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (ratio p d (16*D) (by omega) (by omega) (by omega)))
    _ ≤ _ := Nat.mul_le_mul_right L hdiv


end OMA.Progression396

open OMA.Progression396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1_H2_R1.H1 := by
  intro k C _
  let D := 2*C*(k+1)
  let m := 16*D + 40
  have hm : 0 < m := by dsimp [m]; omega
  refine ⟨m, m, hm, ?_⟩
  intro B hB
  let M := B.factorial ^ ((k + 1)^2)
  refine ⟨(4*D)^2*M + 4*D + 2, ?_⟩
  intro T hT Y hY
  let R (p : ℕ) := Nat.log p T - 1
  let P := (Ioc B Y).filter Nat.Prime
  let W (p : ℕ) := (T/p^(R p+1)+1) * ((p+1)/2)^R p
  have hT2 : 2 ≤ T := by omega
  have hY' : Y ≤ T := (Nat.le_self_pow hm.ne' _).trans hY
  have hP : P ⊆ T.factorial.primeFactors := by
    intro p hp
    obtain ⟨hpY, hprime⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime,
      Nat.dvd_factorial hprime.pos ((mem_Ioc.mp hpY).2.trans hY'), (Nat.factorial_pos T).ne'⟩
  have bound (p : ℕ) (hp : p ∈ P) : 2 * Nat.log 2 T * D * W p ≤ T/p * Nat.log 2 p := by
    obtain ⟨hpB, hpY⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact weighted_count (D := D) le_rfl hT2 (hB.trans_lt hpB)
      ((Nat.pow_le_pow_left hpY m).trans hY)
  have dig : D * (∑ p ∈ P, W p) ≤ T := by
    apply Nat.le_of_mul_le_mul_left _
      (show 0 < 2 * Nat.log 2 T from Nat.mul_pos (by decide) (Nat.log_pos (by decide) hT2))
    rw [← mul_assoc, mul_sum]
    exact (sum_le_sum bound).trans (prime_sum T hT2 P hP)
  have sqs : D * (T / B + Nat.sqrt (M * T) + 1) ≤ T := by
    have hd : 2*D ≤ B := by dsimp [m] at hB; omega
    have hf : 2*D*(T/B) ≤ T := (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le T B)
    have hs : 4*D*Nat.sqrt (M*T) < T := by
      have hh : (4*D*Nat.sqrt (M*T))^2 < T^2 := by
        rw [mul_pow]
        calc
          _ ≤ (4*D)^2 * (M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
          _ = (4*D)^2 * M * T := by rw [Nat.mul_assoc]
          _ < T^2 := by
            rw [sq T]
            exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      exact lt_of_not_ge (fun he => (not_le_of_gt hh) (Nat.pow_le_pow_left he 2))
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_assoc] at hf hs
    omega
  refine ⟨R, ?_⟩
  change C * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) + (k+1) * ∑ p ∈ P, W p) ≤ T
  dsimp [D] at dig sqs
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc C] at dig sqs
  rw [Nat.mul_add C]
  omega
