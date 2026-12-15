import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1

/-! Proof of `OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H1`. -/

open Finset in
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H1 := by
  intro n ⟨hc, hd⟩
  have hk : n - 1 ≠ 0 := by have := hc.1; omega
  have core : ∀ p, p.Prime → p ∣ n → p - 1 ∣ n - 1 ∧ ¬ p * p ∣ n := by
    intro p hp hpn
    have : Fact p.Prime := ⟨hp⟩
    have h0 := (ZMod.natCast_eq_zero_iff _ p).2 (hpn.trans hd)
    have hI : ∑ i ∈ Ioo 0 n, (i : ZMod p) ^ (n - 1) = ∑ i ∈ range n, (i : ZMod p) ^ (n - 1) := by
      rw [sum_range_eq_add_Ico _ (by omega), Nat.cast_zero, zero_pow hk, zero_add]
      exact sum_congr (by ext; simp; omega) fun _ _ => rfl
    have hm : ∀ m, ∑ i ∈ range (p * m), (i : ZMod p) ^ (n - 1) =
        m * ∑ j ∈ range p, (j : ZMod p) ^ (n - 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => simp [Nat.mul_succ, sum_range_add, ih, add_mul]
    have hr : ∑ j ∈ range p, (j : ZMod p) ^ (n - 1) = ∑ x : ZMod p, x ^ (n - 1) := by
      cases p with
      | zero => cases hp.ne_zero rfl
      | succ p =>
        rw [← Fin.sum_univ_eq_sum_range]
        change ∑ x : ZMod (p + 1), (x.val : ZMod (p + 1)) ^ _ = _
        simp
    have hs : ∑ x : ZMod p, x ^ (n - 1) = if p - 1 ∣ n - 1 then -1 else 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, zero_pow hk, zero_add,
        ← (unitsEquivNeZero (G₀ := ZMod p)).sum_comp]
      simpa [ZMod.card] using FiniteField.sum_pow_units (ZMod p) (n - 1)
    obtain ⟨m, rfl⟩ := hpn
    push_cast at h0
    rw [hI, hm, hr, hs] at h0
    split_ifs at h0 with h1
    · refine ⟨h1, fun hpp => ?_⟩
      rw [(ZMod.natCast_eq_zero_iff m p).2 (Nat.dvd_of_mul_dvd_mul_left hp.pos hpp)] at h0
      simp at h0
    · simp at h0
  exact (AgohGiuga.korselts_criterion n hc).2
    ⟨Nat.squarefree_iff_prime_squarefree.2 fun p hp h => (core p hp ((dvd_mul_right p p).trans h)).2 h,
      fun p hp h => (core p hp h).1⟩
