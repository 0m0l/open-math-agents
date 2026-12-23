import OMAReductions.R_mse_3206134_R1_H2_R1
import Mathlib

private lemma card_dvd_ap_ge (n a d M : ℕ) (hM : 0 < M) (hcop : Nat.Coprime d M) :
    n / M ≤ ((Finset.range n).filter (fun i => M ∣ a + i * d)).card := by
  have : NeZero M := ⟨hM.ne'⟩
  let u := ZMod.unitOfCoprime d hcop
  let r : ℕ := (-(a : ZMod M) * (u⁻¹ : (ZMod M)ˣ)).val
  have hr_lt : r < M := ZMod.val_lt _
  have hr_dvd : M ∣ a + r * d := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp only [r, ZMod.natCast_zmod_val]
    have hu : ((u : (ZMod M)ˣ) : ZMod M) = (d : ZMod M) := ZMod.coe_unitOfCoprime d hcop
    calc
      (a : ZMod M) + (-(a : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) * (d : ZMod M)
          = (a : ZMod M) + (-(a : ZMod M)) * (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u : (ZMod M)ˣ) : ZMod M)) := by
            rw [hu]; ring
      _ = (a : ZMod M) + (-(a : ZMod M)) * 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = 0 := by ring
  calc
    n / M = (Finset.range (n / M)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.range n).filter (fun i => M ∣ a + i * d)).card := by
      refine Finset.card_le_card_of_injOn (fun q => q * M + r) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_range] at hq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have h1 : (q + 1) * M ≤ (n / M) * M := Nat.mul_le_mul_right M hq
          have h2 : (n / M) * M ≤ n := Nat.div_mul_le_self n M
          linarith
        · have heq : a + (q * M + r) * d = (a + r * d) + M * (q * d) := by ring
          rw [heq]
          exact dvd_add hr_dvd (dvd_mul_right M _)
      · intro q₁ _ q₂ _ h
        have h' : q₁ * M = q₂ * M := Nat.add_right_cancel h
        exact Nat.eq_of_mul_eq_mul_right hM h'

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1.H2 := by
  intro n a d hd
  by_cases hzero : ∃ i ∈ Finset.range n, a + i * d = 0
  · obtain ⟨i, hi, hiz⟩ := hzero
    rw [Finset.prod_eq_zero hi hiz]
    exact dvd_zero _
  · push Not at hzero
    have hprod_ne : (∏ i ∈ Finset.range n, (a + i * d)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hzero
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hprod_ne]
    rw [Nat.factorization_prod hzero, Finsupp.finsetSum_apply]
    have hstep1 :
        ∑ m ∈ Finset.range n, n / 2 ^ (m + 1) ≤
          ∑ m ∈ Finset.range n, ((Finset.range n).filter (fun i => 2 ^ (m + 1) ∣ a + i * d)).card := by
      refine Finset.sum_le_sum (fun m _ => ?_)
      have hcop2 : Nat.Coprime d 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact card_dvd_ap_ge n a d (2 ^ (m + 1)) (by positivity) (hcop2.pow_right (m + 1))
    have hswap :
        ∑ m ∈ Finset.range n, ((Finset.range n).filter (fun i => 2 ^ (m + 1) ∣ a + i * d)).card =
          ∑ i ∈ Finset.range n, ((Finset.range n).filter (fun m => 2 ^ (m + 1) ∣ a + i * d)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hstep2 :
        ∑ i ∈ Finset.range n, ((Finset.range n).filter (fun m => 2 ^ (m + 1) ∣ a + i * d)).card ≤
          ∑ i ∈ Finset.range n, (a + i * d).factorization 2 := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hsub : (Finset.range n).filter (fun m => 2 ^ (m + 1) ∣ a + i * d) ⊆
          Finset.range ((a + i * d).factorization 2) := by
        intro m hm
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_range]
        have hdvd := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (hzero i hi)).mp hm.2
        omega
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    exact hstep1.trans (hswap.le.trans hstep2)
