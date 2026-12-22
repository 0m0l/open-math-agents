import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Distinct primes `q > R` dividing `n` have product dividing `n`, so `(R + 1) ^ #primes ≤ n`.
With `R = nthRoot (2s) T` we have `T < (R + 1) ^ (2s)`. If there were more than `4s` such primes,
then `T ^ 2 < (R + 1) ^ (4s) ≤ n ≤ M * T ≤ T ^ 2` for `T ≥ M`, a contradiction. So `K = 4s` works.
-/

namespace OMA.E396R6Proof

lemma key (n R : ℕ) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime ∧ R < q ∧ q ∣ n) (hn : 0 < n) :
    (R + 1) ^ F.card ≤ n := by
  have hdvd : (∏ q ∈ F, q) ∣ n :=
    Finset.prod_primes_dvd n (fun q hq => (hF q hq).1.prime) (fun q hq => (hF q hq).2.2)
  calc (R + 1) ^ F.card ≤ ∏ q ∈ F, q :=
        Finset.pow_card_le_prod F (fun q => q) (R + 1)
          (fun q hq => Nat.succ_le_of_lt (hF q hq).2.1)
    _ ≤ n := Nat.le_of_dvd hn hdvd

lemma final (M s T n R : ℕ) (hT : M ≤ T) (hn : 0 < n) (hnT : n ≤ M * T)
    (hR : T < (R + 1) ^ (2 * s)) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime ∧ R < q ∧ q ∣ n) :
    F.card ≤ 4 * s := by
  by_contra hcon
  push_neg at hcon
  have hb := key n R F hF hn
  have h4 : (R + 1) ^ (4 * s) ≤ (R + 1) ^ F.card := Nat.pow_le_pow_right (Nat.succ_pos R) hcon.le
  have hsq : (R + 1) ^ (4 * s) = ((R + 1) ^ (2 * s)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  have h1 : T ^ 2 < ((R + 1) ^ (2 * s)) ^ 2 := Nat.pow_lt_pow_left hR (by norm_num)
  have h2 : M * T ≤ T ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right T hT
  have hlt : ((R + 1) ^ (2 * s)) ^ 2 < ((R + 1) ^ (2 * s)) ^ 2 :=
    calc ((R + 1) ^ (2 * s)) ^ 2 = (R + 1) ^ (4 * s) := hsq.symm
      _ ≤ (R + 1) ^ F.card := h4
      _ ≤ n := hb
      _ ≤ M * T := hnT
      _ ≤ T ^ 2 := h2
      _ < ((R + 1) ^ (2 * s)) ^ 2 := h1
  exact lt_irrefl _ hlt

end OMA.E396R6Proof

open OMA.E396R6Proof in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1.H2 := by
  intro M s hM hs
  refine ⟨4 * s, by omega, M, fun T hT n hn hnT => ?_⟩
  exact final M s T n (Nat.nthRoot (2 * s) T) hT hn hnT
    ((Nat.nthRoot_lt_iff (by omega)).mp (Nat.lt_succ_self _)) _
    (fun q hq => (Finset.mem_filter.mp hq).2)
