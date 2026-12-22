import OMAReductions.R_Erdos396_erdos_396_R45
import Mathlib

namespace OMA.R45H1Proof

open Nat Finset

lemma fac_v {p : ℕ} (hp : p.Prime) (m n : ℕ) (hmn : m ≤ 2 * n) :
    (m)!.factorization p = ∑ i ∈ Ico 1 (Nat.log p (2 * n) + 1), m / p ^ i :=
  Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right hmn) (Nat.lt_succ_self _))

lemma cb_v {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n.centralBinom).factorization p =
      ∑ j ∈ Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  have hc : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hf : (n)! ≠ 0 := Nat.factorial_ne_zero n
  have e : ((2 * n)!).factorization p =
      (n.centralBinom).factorization p + (n)!.factorization p + (n)!.factorization p := by
    rw [← h, ← Nat.centralBinom_eq_two_mul_choose, Nat.factorization_mul (mul_ne_zero hc hf) hf,
      Nat.factorization_mul hc hf]
    simp only [Finsupp.add_apply]
  rw [fac_v hp _ n le_rfl, fac_v hp n n (by omega)] at e
  rw [Finset.sum_tsub_distrib _ (fun j _ => Nat.mul_div_le_mul_div_assoc 2 n (p ^ j)),
    ← Finset.mul_sum]
  omega

lemma df_ne (k n : ℕ) (hk : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  intro h0
  rw [Nat.descFactorial_eq_zero_iff_lt] at h0
  omega

lemma df_v {p : ℕ} (hp : p.Prime) (k n : ℕ) (hk : k < n) :
    (n.descFactorial (k + 1)).factorization p =
      ∑ j ∈ Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) := by
  have h := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have e : (n)!.factorization p =
      ((n - (k + 1))!).factorization p + (n.descFactorial (k + 1)).factorization p := by
    rw [← h, Nat.factorization_mul (Nat.factorial_ne_zero _) (df_ne k n hk), Finsupp.add_apply]
  rw [fac_v hp n n (by omega), fac_v hp (n - (k + 1)) n (by omega)] at e
  rw [Finset.sum_tsub_distrib _ (fun j _ => Nat.div_le_div_right (by omega))]
  omega

lemma partA (n q : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) = (if q ≤ 2 * (n % q) then 1 else 0) := by
  have h0 := Nat.mod_add_div n q
  have h1 : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
    calc 2 * n = 2 * (n % q + q * (n / q)) := by rw [h0]
      _ = 2 * (n % q) + q * (2 * (n / q)) := by ring
  have hr : n % q < q := Nat.mod_lt n hq
  rw [h1, Nat.add_mul_div_left _ _ hq, Nat.add_sub_cancel]
  split_ifs with h
  · exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by omega)))
      ((Nat.le_div_iff_mul_le hq).mpr (by omega))
  · exact Nat.div_eq_of_lt (by omega)

lemma partB (n k q : ℕ) (hk : k < n) (hq : k + 1 < q) : n / q - (n - (k + 1)) / q ≤ 1 := by
  have h1 : n / q ≤ (n - (k + 1) + q) / q := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ (by omega : 0 < q)] at h1
  omega

end OMA.R45H1Proof

open OMA.R45H1Proof in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45.H1 := by
  refine ⟨fun p k n hp hk => ⟨fun j _ => ⟨partA n (p ^ j) (pow_pos hp.pos j),
    fun hkq => partB n k (p ^ j) hk hkq⟩, cb_v hp n, df_v hp k n hk⟩, ?_⟩
  intro k n hk
  have hd := df_ne k n hk
  have hc : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hd hc, Finsupp.le_def]
  constructor
  · intro hle p hp _
    rw [← cb_v hp n, ← df_v hp k n hk]
    exact hle p
  · intro h p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n.descFactorial (k + 1)
      · have := h p hp hpd
        rw [← cb_v hp n, ← df_v hp k n hk] at this
        exact this
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
