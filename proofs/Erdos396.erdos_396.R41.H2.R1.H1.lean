import OMAReductions.R_Erdos396_erdos_396_R41_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R41_H2_R1.H1 := by
  intro k
  let L := k + 1
  let S := (Finset.range (k + 2)).filter Nat.Prime
  let E := fun p : ℕ => L + 1 + (k + 1).factorial.factorization p
  let M := fun p : ℕ => p ^ E p
  let B := fun p : ℕ => p ^ L - (k + 1)
  have prime : ∀ p ∈ S, Nat.Prime p := fun _ h => (Finset.mem_filter.mp h).2
  have pos : ∀ p ∈ S, 0 < M p := fun p h => pow_pos (prime p h).pos _
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset (fun p => M p - B p) M S
    (fun p h => (pos p h).ne') (by
      intro p hp q hq h
      exact ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr h).pow _ _)
  let d := ∏ p ∈ S, M p
  refine ⟨a, d, Finset.prod_pos pos, ?_, ?_⟩
  · intro p hp hd
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff M).mp hd
    have h := Nat.le_of_dvd (prime q hq).pos (hp.dvd_of_dvd_pow hdq)
    have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    omega
  intro t p hp hpk
  have hs : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hl : k + 1 < p ^ L := Nat.lt_pow_self hp.one_lt
  have he : L ≤ E p := by unfold E; omega
  have hb : B p ≤ M p :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right hp.pos he)
  have hd : M p ∣ d := Finset.dvd_prod_of_mem M hs
  let n := a + d * t
  have hz : M p ∣ n + B p := by
    have ht := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd t)
    have h := ((ha p hs).add ht).add_right (B p)
    rw [add_zero, Nat.sub_add_cancel hb] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans Nat.modulus_modEq_zero)
  have rem (i : ℕ) (hi : L ≤ i) (hi' : i ≤ E p) :
      n % p ^ i = p ^ i - B p := by
    have hpi := Nat.pow_le_pow_right hp.pos hi
    have hbi : B p ≤ p ^ i := (Nat.sub_le _ _).trans hpi
    have h : Nat.ModEq (p ^ i) n (p ^ i - B p) := by
      apply Nat.ModEq.add_right_cancel' (B p)
      rw [Nat.sub_add_cancel hbi]
      exact (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p hi').trans hz)).trans
        Nat.modulus_modEq_zero.symm
    unfold Nat.ModEq at h
    exact h.trans (Nat.mod_eq_of_lt (by unfold B; omega))
  refine ⟨L, hl, ?_, ?_⟩
  · change n % p ^ L = _
    rw [rem L le_rfl he]
    unfold B
    omega
  intro i hi
  obtain ⟨hi, hi'⟩ := Finset.mem_Ico.mp hi
  have hpow : p ^ L + p ^ L ≤ p ^ i := by
    calc
      _ = p ^ L * 2 := (mul_two _).symm
      _ ≤ p ^ L * p := Nat.mul_le_mul_left _ hp.two_le
      _ = p ^ (L + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.pos hi
  have carry : p ^ i ≤ n % p ^ i + n % p ^ i := by
    rw [rem i (by omega) hi'.le]
    unfold B
    omega
  have bound := carry.trans (Nat.add_le_add (Nat.mod_le n _) (Nat.mod_le n _))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt bound)⟩, carry⟩
