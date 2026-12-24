import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4
import Mathlib

open Finset Nat

private lemma padicValNat_factorial_eq_sum (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, factorial_succ,
      padicValNat.mul (by positivity) (factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4.H1 := by
  intro k B hB2 hkB
  let P := ∏ q ∈ (range (B + 1)).filter Prime, q
  let M := (k + 1).factorial * P
  have h2mem : 2 ∈ (range (B + 1)).filter Prime :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), prime_two⟩
  have hPpos : 0 < P := prod_pos fun q hq => (mem_filter.mp hq).2.pos
  have hP2 : 2 ≤ P := le_of_dvd hPpos (dvd_prod_of_mem _ h2mem)
  have hMlt : k + 1 < M := by
    have h1 := mul_le_mul (self_le_factorial (k + 1)) hP2
    dsimp [M]
    omega
  refine ⟨hMlt, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac | hprim
    · exact (hp.dvd_factorial.mp hfac).trans (by omega)
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
      have hq_info := mem_filter.mp hq
      have heq : p = q := (prime_dvd_prime_iff_eq hp hq_info.2).mp hpq
      have hq_le : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_info.1)
      omega
  · intro t
    let n := M * (t + 1) - 1
    have hMge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hkn : k < n := by dsimp [n]; omega
    have hMdiv : M ∣ n + 1 := by rw [hn1]; exact dvd_mul_right M (t + 1)
    refine ⟨hkn, fun p hp hpB => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp_prim : p ∣ P :=
      dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
    have hstable : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
      rw [pow_succ]
      exact (mul_dvd_mul pow_padicValNat_dvd hp_prim).trans hMdiv
    have hsum : ∑ i ∈ range (k + 1), padicValNat p (n - i) =
        padicValNat p (k + 1).factorial := by
      rw [← padicValNat_factorial_eq_sum p (k + 1)]
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_ne : i + 1 ≠ 0 := by omega
      have hni_ne : n - i ≠ 0 := by omega
      set v := padicValNat p (i + 1)
      have hv_le : v ≤ padicValNat p (k + 1).factorial :=
        (padicValNat_dvd_iff_le (factorial_ne_zero (k + 1))).mp
          (pow_padicValNat_dvd.trans (dvd_factorial (by omega) (by omega)))
      have hps : p ^ (v + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hstable
      have hpi : p ^ v ∣ i + 1 := pow_padicValNat_dvd
      have hpi_not : ¬ p ^ (v + 1) ∣ i + 1 := by
        rw [padicValNat_dvd_iff_le hi_ne]; omega
      have hsplit : (n - i) + (i + 1) = n + 1 := by omega
      have hpni : p ^ v ∣ n - i := by
        have hsum' : p ^ v ∣ (n - i) + (i + 1) := by
          rw [hsplit]; exact (pow_dvd_pow p (le_succ v)).trans hps
        exact (Nat.dvd_add_iff_left hpi).2 hsum'
      have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
        intro h
        apply hpi_not
        rw [← hsplit] at hps
        exact (Nat.dvd_add_iff_right h).2 hps
      have hlow := (padicValNat_dvd_iff_le hni_ne).mp hpni
      have hup : ¬ v + 1 ≤ padicValNat p (n - i) := fun h =>
        hpni_not ((padicValNat_dvd_iff_le hni_ne).mpr h)
      omega
    change ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (centralBinom n).factorization p
    rw [hsum]
    have hsup : p ^ padicValNat p (k + 1).factorial ∣ centralBinom n :=
      ((pow_dvd_pow p (le_succ _)).trans hstable).trans (succ_dvd_centralBinom n)
    exact (hp.pow_dvd_iff_le_factorization (centralBinom_pos n).ne').1 hsup
