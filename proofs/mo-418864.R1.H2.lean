import OMAReductions.R_mo_418864_R1

/-!
Proof of `OMA.R_mo_418864_R1.H2`: Hensel / Lifting-The-Exponent (LTE) lifting for
modular powers modulo odd prime powers `p ^ m`.
-/

namespace OMA.Proof_mo_418864_R1_H2

private lemma lte_odd_step {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {t : ℕ} (ht : 1 ≤ t)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    ∃ c' : ℤ, ¬ (p : ℤ) ∣ c' ∧ (1 + (p : ℤ) ^ t * c) ^ p = 1 + (p : ℤ) ^ (t + 1) * c' := by
  have hsum : (1 + (p : ℤ) ^ t * c) ^ p =
      ∑ i ∈ Finset.range (p + 1), ((p : ℤ) ^ t * c) ^ i * 1 ^ (p - i) * (p.choose i : ℤ) := by
    rw [add_comm, add_pow]
  have hrange : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (p + 1)) := by simp
  have h1_not : (1 : ℕ) ∉ Finset.Ico 2 (p + 1) := by simp
  rw [hrange, Finset.sum_insert h0_not, Finset.sum_insert h1_not] at hsum
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one, Nat.choose_one_right, one_pow] at hsum
  have hdvd_tail : ∀ i ∈ Finset.Ico 2 (p + 1),
      (p : ℤ) ^ (t + 2) ∣ ((p : ℤ) ^ t * c) ^ i * (p.choose i : ℤ) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi.2) with hip | hpi
    · have hd_ch : (p : ℤ) ∣ (p.choose i : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hip)
      have hd_pow : (p : ℤ) ^ (t + 1) ∣ ((p : ℤ) ^ t * c) ^ i := by
        rw [mul_pow]
        refine dvd_mul_of_dvd_left ?_ _
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by nlinarith [hi.1, ht])
      rw [show t + 2 = (t + 1) + 1 by omega, pow_succ]
      exact mul_dvd_mul hd_pow hd_ch
    · rw [hpi, mul_pow]
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      rw [← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by nlinarith [hp2, ht])
  have htail_dvd : (p : ℤ) ^ (t + 2) ∣
      ∑ i ∈ Finset.Ico 2 (p + 1), ((p : ℤ) ^ t * c) ^ i * (p.choose i : ℤ) :=
    Finset.dvd_sum fun i hi => hdvd_tail i hi
  obtain ⟨R, hR⟩ := htail_dvd
  refine ⟨c + (p : ℤ) * R, ?_, ?_⟩
  · intro hd
    have hsub : (p : ℤ) ∣ (c + (p : ℤ) * R) - (p : ℤ) * R :=
      dvd_sub hd (dvd_mul_right (p : ℤ) R)
    simpa using hc (by simpa using hsub)
  · rw [hsum, hR]
    have hmul : (p : ℤ) ^ t * c * (p : ℤ) = (p : ℤ) ^ (t + 1) * c := by
      rw [pow_succ]; ring
    have hmul2 : (p : ℤ) ^ (t + 2) * R = (p : ℤ) ^ (t + 1) * ((p : ℤ) * R) := by
      rw [show t + 2 = (t + 1) + 1 by omega, pow_succ]; ring
    rw [hmul, hmul2]
    ring

private lemma lte_pow {a : ℤ} {p s : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hs : 1 ≤ s)
    {c0 : ℤ} (hc0 : ¬ (p : ℤ) ∣ c0) (hbase : a ^ (p - 1) = 1 + (p : ℤ) ^ s * c0) :
    ∀ j : ℕ, ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧ (a ^ (p - 1)) ^ (p ^ j) = 1 + (p : ℤ) ^ (s + j) * c
  | 0 => ⟨c0, hc0, by simpa using hbase⟩
  | j + 1 => by
    obtain ⟨cj, hcj, hj⟩ := lte_pow hp hp2 hs hc0 hbase j
    obtain ⟨c', hc', hstep⟩ := lte_odd_step hp hp2 (by omega : 1 ≤ s + j) hcj
    refine ⟨c', hc', ?_⟩
    rw [pow_succ, pow_mul, hj, hstep, add_assoc]

private lemma one_add_pow_mod (p : ℕ) {t : ℕ} (ht : 1 ≤ t) (c : ℤ) :
    ∀ r : ℕ, (1 + (p : ℤ) ^ t * c) ^ r ≡ 1 + (r : ℤ) * (p : ℤ) ^ t * c [ZMOD (p : ℤ) ^ (t + 1)]
  | 0 => by simp [Int.ModEq.refl]
  | r + 1 => by
    have ih := one_add_pow_mod p ht c r
    have hmul := ih.mul_right (1 + (p : ℤ) ^ t * c)
    rw [← pow_succ] at hmul
    have hdvd : (p : ℤ) ^ (t + 1) ∣ (r : ℤ) * c ^ 2 * ((p : ℤ) ^ t) ^ 2 := by
      refine dvd_mul_of_dvd_right ?_ _
      rw [← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)
    have hmod_extra : (1 + (r : ℤ) * (p : ℤ) ^ t * c) * (1 + (p : ℤ) ^ t * c) ≡
        1 + ((r + 1 : ℕ) : ℤ) * (p : ℤ) ^ t * c [ZMOD (p : ℤ) ^ (t + 1)] := by
      have heq : (1 + (r : ℤ) * (p : ℤ) ^ t * c) * (1 + (p : ℤ) ^ t * c) -
          (1 + ((r + 1 : ℕ) : ℤ) * (p : ℤ) ^ t * c) =
          (r : ℤ) * c ^ 2 * ((p : ℤ) ^ t) ^ 2 := by
        push_cast
        ring
      rw [Int.modEq_iff_dvd, ← neg_sub, heq]
      exact hdvd.neg_right
    exact hmul.trans hmod_extra

theorem H2_proof : OMA.R_mo_418864_R1.H2 := by
  intro a b p s hp hp2 hs hpa hpb hFermat hExact ⟨k0, hk0⟩ m
  have hc0_ex : ∃ c0 : ℤ, ¬ (p : ℤ) ∣ c0 ∧ a ^ (p - 1) = 1 + (p : ℤ) ^ s * c0 := by
    obtain ⟨c0, hc0⟩ := Int.modEq_iff_dvd.mp hFermat.symm
    refine ⟨c0, ?_, by linarith⟩
    intro hd
    obtain ⟨q, rfl⟩ := hd
    apply hExact
    rw [Int.modEq_iff_dvd]
    refine ⟨-q, ?_⟩
    rw [pow_succ']
    linarith
  obtain ⟨c0, hc0, hbase⟩ := hc0_ex
  have hlift : ∀ t : ℕ, s ≤ t → ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ t] := by
    intro t hst
    induction t, hst using Nat.le_induction with
    | base => exact ⟨k0, hk0⟩
    | succ t hst ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hk.symm
      have hak : a ^ k = b + (p : ℤ) ^ t * d := by linarith
      obtain ⟨cj, hcj, hj⟩ := lte_pow hp hp2 hs hc0 hbase (t - s)
      have hts : s + (t - s) = t := by omega
      rw [hts] at hj
      have : Fact p.Prime := ⟨hp⟩
      let u : ZMod p := ((b * cj : ℤ) : ZMod p)
      have hu : u ≠ 0 := by
        intro hu0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hu0
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_int.dvd_or_dvd hu0 with hb_dvd | hcj_dvd
        · exact hpb hb_dvd
        · exact hcj hcj_dvd
      let r : ℕ := (-(d : ZMod p) * u⁻¹).val
      have hd_dvd : (p : ℤ) ∣ d + b * cj * (r : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hr_cast : (r : ZMod p) = -(d : ZMod p) * u⁻¹ := by
          dsimp [r]
          simp
        push_cast
        have hu_eq : ((b : ZMod p) * (cj : ZMod p)) = u := by
          dsimp [u]; push_cast; rfl
        rw [hu_eq, hr_cast]
        calc (d : ZMod p) + u * (-(d : ZMod p) * u⁻¹)
            = (d : ZMod p) - (u * u⁻¹) * (d : ZMod p) := by ring
          _ = (d : ZMod p) - 1 * (d : ZMod p) := by rw [mul_inv_cancel₀ hu]
          _ = 0 := by ring
      refine ⟨k + (p - 1) * p ^ (t - s) * r, ?_⟩
      have hpow_eq : a ^ (k + (p - 1) * p ^ (t - s) * r) =
          a ^ k * ((a ^ (p - 1)) ^ (p ^ (t - s))) ^ r := by
        rw [pow_add, pow_mul, pow_mul]
      rw [hpow_eq, hak, hj]
      have ht1 : 1 ≤ t := le_trans hs hst
      have hmod_u := one_add_pow_mod p ht1 cj r
      have hmod1 : (b + (p : ℤ) ^ t * d) * (1 + (p : ℤ) ^ t * cj) ^ r ≡
          (b + (p : ℤ) ^ t * d) * (1 + (r : ℤ) * (p : ℤ) ^ t * cj) [ZMOD (p : ℤ) ^ (t + 1)] :=
        (Int.ModEq.refl _).mul hmod_u
      have hmod2 : (b + (p : ℤ) ^ t * d) * (1 + (r : ℤ) * (p : ℤ) ^ t * cj) ≡
          b [ZMOD (p : ℤ) ^ (t + 1)] := by
        rw [Int.modEq_iff_dvd]
        obtain ⟨q, hq⟩ := hd_dvd
        have h2t : (p : ℤ) ^ (t + 1) ∣ (p : ℤ) ^ (2 * t) :=
          pow_dvd_pow (p : ℤ) (by omega)
        obtain ⟨w, hw⟩ := h2t
        refine ⟨-(q + d * cj * (r : ℤ) * w), ?_⟩
        have hexp : (b + (p : ℤ) ^ t * d) * (1 + (r : ℤ) * (p : ℤ) ^ t * cj) - b =
            (p : ℤ) ^ t * (d + b * cj * (r : ℤ)) + d * cj * (r : ℤ) * (p : ℤ) ^ (2 * t) := by
          rw [show 2 * t = t + t by omega, pow_add]
          ring
        rw [← neg_sub, hexp, hq, hw]
        rw [pow_succ']
        ring
      exact hmod1.trans hmod2
  by_cases hm : m ≤ s
  · exact ⟨k0, hk0.of_dvd (pow_dvd_pow (p : ℤ) hm)⟩
  · exact hlift m (by omega)

end OMA.Proof_mo_418864_R1_H2

theorem OMA.solution : OMA.R_mo_418864_R1.H2 :=
  OMA.Proof_mo_418864_R1_H2.H2_proof
