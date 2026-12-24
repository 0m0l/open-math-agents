-- Valuation lemmas adapted from the merged Apache-2.0 proof
-- Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R5.H1.
import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

/-! Put v equal to the valuation of (2k)!. Then p^(v+1) divides n+1.
This bounds each valuation of n-i by that of i+1. Their sum is at most v,
and every position from 1 through v gives a carry when n is doubled. -/

open Finset

private lemma sum_padicValNat_succ_eq_fac {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

private lemma padicValNat_sub_le {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hdvd_sub : p ^ (v + 1) ∣ n - i :=
    (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr (by omega)
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hd
  have : Fact p.Prime := ⟨hp⟩
  let F := (2 * k).factorial
  let v := padicValNat p F
  have hF : F ≠ 0 := Nat.factorial_ne_zero _
  have hp2 := hp.two_le
  have hv : 1 ≤ v := one_le_padicValNat_of_dvd hF (Nat.dvd_factorial hp.pos hpk)
  have hpow : p ^ (v + 1) ∣ n + 1 := by
    apply dvd_trans _ hd
    rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hF), sq, padicValNat.mul hF hF]
    change v + 1 ≤ v + v
    omega
  have hbound : ∀ m : ℕ, m ∣ F → padicValNat p m ≤ v :=
    fun _ hm ↦ (padicValNat_dvd_iff_le hF).mp (pow_padicValNat_dvd.trans hm)
  calc
    _ ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      have hvi := hbound (i + 1) (Nat.dvd_factorial (Nat.succ_pos i) (by omega))
      exact padicValNat_sub_le hp (by omega) hpow (by omega)
    _ = padicValNat p (k + 1).factorial := sum_padicValNat_succ_eq_fac hp _
    _ ≤ v := hbound _ (Nat.factorial_dvd_factorial (by omega))
    _ = (Icc 1 v).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨hj1, hjv⟩ := mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p (by omega : j ≤ v + 1)).trans hpow
      have hpj := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hjle := Nat.lt_pow_self hp.one_lt (n := j)
      have hj2 : 2 ≤ p ^ j := hp2.trans (Nat.le_self_pow (by omega) p)
      have hz := Nat.mod_eq_zero_of_dvd hdj
      rw [Nat.add_mod] at hz
      have hr := Nat.mod_lt n (by omega : 0 < p ^ j)
      rw [Nat.mod_eq_of_lt (by omega : 1 < p ^ j)] at hz
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
      by_contra hc
      rw [Nat.mod_eq_of_lt (by omega : n % p ^ j + 1 < p ^ j)] at hz
      omega
