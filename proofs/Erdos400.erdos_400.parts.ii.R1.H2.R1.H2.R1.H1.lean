import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1
import Mathlib

/-!
# Prime digit test for Erdős 400(ii)

Legendre's formula converts factorial divisibility into digit inequalities.
The coordinate bounds make the supremum of the attainable excesses a maximum.
-/

open Finset Nat

private lemma coord_bound {k n : ℕ} (hn : 2 ≤ n) (a : Fin k → ℕ)
    (hd : (∏ i, (a i)!) ∣ n !) (i : Fin k) : a i ≤ n := by
  have hi := (dvd_prod_of_mem (fun j => (a j)!) (mem_univ i)).trans hd
  exact le_of_not_gt fun h =>
    (Nat.factorial_lt (show 0 < n by omega) |>.mpr h).not_ge
      (Nat.le_of_dvd (Nat.factorial_pos n) hi)

private lemma digit_test {k n : ℕ} (a : Fin k → ℕ) (ha : ∀ i, a i ≤ n) :
    (∏ i, (a i)!) ∣ n ! ↔
      ∀ p : ℕ, p.Prime → p ≤ n →
        (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum := by
  have nz : (∏ i, (a i)!) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => factorial_ne_zero _
  rw [← factorization_le_iff_dvd nz (factorial_ne_zero _)]
  have eq (p : ℕ) (hp : p.Prime) :
      (∏ i, (a i)!).factorization p ≤ (n !).factorization p ↔
        (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum := by
    rw [factorization_prod_apply (fun i _ => factorial_ne_zero _),
      ← Nat.mul_le_mul_left_iff (show 0 < p - 1 from Nat.sub_pos_of_lt hp.one_lt),
      Finset.mul_sum]
    simp only [sub_one_mul_factorization_factorial hp]
  constructor
  · exact fun h p hp _ => (eq p hp).mp (h p)
  intro h p
  by_cases hp : p.Prime
  · by_cases hl : p ≤ n
    · exact (eq p hp).mpr (h p hp hl)
    rw [factorization_prod_apply (fun i _ => factorial_ne_zero _)]
    have hz (i : Fin k) : (a i)!.factorization p = 0 :=
      factorization_factorial_eq_zero_of_lt ((ha i).trans_lt (lt_of_not_ge hl))
    simp [hz]
  simp [factorization_eq_zero_of_not_prime _ hp]

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro k n q t hn
  let S := { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i)!) ∣ n !) }
  have hb : BddAbove S := by
    refine ⟨k*n, ?_⟩
    rintro _ ⟨a,hd,rfl⟩
    apply (Nat.sub_le _ _).trans
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => coord_bound hn a hd i))
  constructor
  · intro h
    have hs : S.Nonempty := ⟨_, fun _ => 0, by simp, rfl⟩
    obtain ⟨a,hd,he⟩ := Nat.sSup_mem hs hb
    have ha := coord_bound hn a hd
    refine ⟨a,ha,(digit_test a ha).mp hd,?_⟩
    rw [he]
    exact h
  rintro ⟨a,ha,hp,ht⟩
  have h : (∑ i, a i) - n ≤ sSup S :=
    le_csSup hb ⟨a,(digit_test a ha).mpr hp,rfl⟩
  exact ht.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left q h))
