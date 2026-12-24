import OMAReductions.R_oeis_a093811_R2_H2_R1

/-!
# Proof of reduction step oeis-a093811.R2.H2.R1.H1

Proves `recordAt (10 ^ 4 - 4)` (`recordAt 9996`) by showing `digitProductSum 9996 = 9119`
and certifying `digitProductSum m < 9119` for all `0 < m < 9996` via an `O(sqrt m)`
divisor-sum evaluator verified in 20 `Fin 500` kernel blocks.
-/

namespace OMA.Proof.oeis_a093811_R2_H2_R1_H1

open OMA.S_oeis_a093811

private def dpFast (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k < 10 then k else (k % 10) * dpFast (k / 10)

private lemma dpFast_eq (k : ℕ) : dpFast k = (Nat.digits 10 k).prod := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    unfold dpFast
    split_ifs with hk0 hk10
    · subst hk0; simp
    · rw [Nat.digits_of_lt 10 k hk0 hk10, List.prod_singleton]
    · have hkpos : 0 < k := by omega
      rw [Nat.digits_def' (by omega) hkpos, List.prod_cons, ih (k / 10) (Nat.div_lt_self hkpos (by omega))]

private def fastDPSAux (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
    let acc' :=
      if m % (d + 1) == 0 then
        acc + (if (d + 1) * (d + 1) ≤ m then dpFast (d + 1) else 0) +
              (if (d + 1) * (d + 1) < m then dpFast (m / (d + 1)) else 0)
      else acc
    fastDPSAux m d acc'

private lemma fastDPSAux_eq (m k acc : ℕ) :
    fastDPSAux m k acc = acc + ∑ d ∈ Finset.Icc 1 k,
      if d ∣ m then
        (if d * d ≤ m then dpFast d else 0) +
        (if d * d < m then dpFast (m / d) else 0)
      else 0 := by
  induction k generalizing acc with
  | zero => simp [fastDPSAux]
  | succ k ih =>
    rw [fastDPSAux, ih]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    by_cases hd : (k + 1) ∣ m
    · have hmod : (m % (k + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      simp only [hmod, ↓reduceIte, hd]
      omega
    · have hmod : (m % (k + 1) == 0) = false := beq_false_of_ne (fun h => hd (Nat.dvd_of_mod_eq_zero h))
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, hd, add_zero]

private lemma fastDPS_eq_digitProductSum {m : ℕ} (hm0 : 0 < m) (hm : m < 10000) :
    fastDPSAux m 99 0 = digitProductSum m := by
  rw [fastDPSAux_eq, zero_add]
  have hsplit1 :
      (∑ d ∈ Finset.Icc 1 99,
        if d ∣ m then (if d * d ≤ m then dpFast d else 0) + (if d * d < m then dpFast (m / d) else 0)
        else 0) =
      (∑ d ∈ Finset.Icc 1 99, if d ∣ m ∧ d * d ≤ m then dpFast d else 0) +
      (∑ d ∈ Finset.Icc 1 99, if d ∣ m ∧ d * d < m then dpFast (m / d) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ m
    · simp [hd]
    · simp [hd]
  rw [hsplit1]
  have hle :
      (∑ d ∈ Finset.Icc 1 99, if d ∣ m ∧ d * d ≤ m then dpFast d else 0) =
      ∑ d ∈ m.divisors.filter (fun d => d * d ≤ m), dpFast d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd, hsq⟩
      exact ⟨⟨hd, hm0.ne'⟩, hsq⟩
    · rintro ⟨⟨hd, _⟩, hsq⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm0
      have hd_lt : d < 100 := by nlinarith
      exact ⟨⟨hd_pos, by omega⟩, hd, hsq⟩
  have hgt :
      (∑ d ∈ Finset.Icc 1 99, if d ∣ m ∧ d * d < m then dpFast (m / d) else 0) =
      ∑ a ∈ m.divisors.filter (fun a => m < a * a), dpFast a := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hd1, _⟩, hdvd, hsq⟩
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hda : d < m / d := by nlinarith
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩, ?_⟩
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
      have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.2.1
      have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.2.1
      have hpos : 0 < m / d₁ := by nlinarith [hd₁.2.2]
      rw [← heq] at h2
      nlinarith
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      rcases ha with ⟨⟨ha_dvd, _⟩, ha_sq⟩
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hm0
      let d := m / a
      have hda : a * d = m := Nat.mul_div_cancel' ha_dvd
      have hd_pos : 0 < d := by nlinarith
      have hd_lt_a : d < a := by nlinarith
      have hd_sq : d * d < m := by nlinarith
      have hd_le99 : d ≤ 99 := by nlinarith
      have hd_dvd : d ∣ m := Nat.div_dvd_of_dvd ha_dvd
      refine ⟨d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hd_pos, hd_le99⟩, hd_dvd, hd_sq⟩
      · exact Nat.div_eq_of_eq_mul_left hd_pos hda.symm
  rw [hle, hgt]
  have hpart := Finset.sum_filter_add_sum_filter_not m.divisors (fun d => d * d ≤ m) dpFast
  have hnot :
      m.divisors.filter (fun d => ¬ d * d ≤ m) = m.divisors.filter (fun d => m < d * d) := by
    ext d; simp [not_le]
  rw [hnot] at hpart
  rw [hpart]
  unfold digitProductSum
  refine Finset.sum_congr rfl fun d _ => dpFast_eq d

private lemma dps_9996 : digitProductSum 9996 = 9119 := by
  have h := fastDPS_eq_digitProductSum (m := 9996) (by omega) (by omega)
  rw [← h]
  decide +kernel

private lemma blk0 : ∀ i : Fin 500, i.val = 0 ∨ fastDPSAux (500 * 0 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk1 : ∀ i : Fin 500, fastDPSAux (500 * 1 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk2 : ∀ i : Fin 500, fastDPSAux (500 * 2 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk3 : ∀ i : Fin 500, fastDPSAux (500 * 3 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk4 : ∀ i : Fin 500, fastDPSAux (500 * 4 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk5 : ∀ i : Fin 500, fastDPSAux (500 * 5 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk6 : ∀ i : Fin 500, fastDPSAux (500 * 6 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk7 : ∀ i : Fin 500, fastDPSAux (500 * 7 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk8 : ∀ i : Fin 500, fastDPSAux (500 * 8 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk9 : ∀ i : Fin 500, fastDPSAux (500 * 9 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk10 : ∀ i : Fin 500, fastDPSAux (500 * 10 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk11 : ∀ i : Fin 500, fastDPSAux (500 * 11 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk12 : ∀ i : Fin 500, fastDPSAux (500 * 12 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk13 : ∀ i : Fin 500, fastDPSAux (500 * 13 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk14 : ∀ i : Fin 500, fastDPSAux (500 * 14 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk15 : ∀ i : Fin 500, fastDPSAux (500 * 15 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk16 : ∀ i : Fin 500, fastDPSAux (500 * 16 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk17 : ∀ i : Fin 500, fastDPSAux (500 * 17 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk18 : ∀ i : Fin 500, fastDPSAux (500 * 18 + i.val) 99 0 < 9119 := by decide +kernel
private lemma blk19 : ∀ i : Fin 500, 496 ≤ i.val ∨ fastDPSAux (500 * 19 + i.val) 99 0 < 9119 := by decide +kernel

end OMA.Proof.oeis_a093811_R2_H2_R1_H1

open OMA.Proof.oeis_a093811_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1.H1 := by
  change OMA.S_oeis_a093811.recordAt 9996
  refine ⟨by omega, fun m hm0 hm9996 => ?_⟩
  rw [dps_9996, ← fastDPS_eq_digitProductSum hm0 (by omega)]
  have hq : m / 500 < 20 := by omega
  have hr : m % 500 < 500 := Nat.mod_lt _ (by norm_num)
  have hm_eq : m = 500 * (m / 500) + m % 500 := by omega
  rw [hm_eq]
  obtain ⟨j, hj⟩ : ∃ j : Fin 20, m / 500 = j.val := ⟨⟨m / 500, hq⟩, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 500, m % 500 = i.val := ⟨⟨m % 500, hr⟩, rfl⟩
  rw [hj, hi]
  fin_cases j
  · rcases blk0 i with hz | hlt
    · exfalso
      have hdiv : m / 500 = 0 := by simpa using hj
      have hmod : m % 500 = 0 := by rw [hi, hz]
      omega
    · exact hlt
  · exact blk1 i
  · exact blk2 i
  · exact blk3 i
  · exact blk4 i
  · exact blk5 i
  · exact blk6 i
  · exact blk7 i
  · exact blk8 i
  · exact blk9 i
  · exact blk10 i
  · exact blk11 i
  · exact blk12 i
  · exact blk13 i
  · exact blk14 i
  · exact blk15 i
  · exact blk16 i
  · exact blk17 i
  · exact blk18 i
  · rcases blk19 i with hge | hlt
    · exfalso
      have hdiv : m / 500 = 19 := by simpa using hj
      have hmod : 496 ≤ m % 500 := by rw [hi]; exact hge
      omega
    · exact hlt
