import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Pampasgras

/-!
# Proof of oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2

Proves the exact modulo `27` closed form for `centralBinom m * (1 + 9 * m ^ 3)` when `¬ 3 ∣ m`
and all base-3 digits of `m` lie in `{0, 1}`:
  `centralBinom m * (1 + 9 * m ^ 3) ≡ 2 ^ w * 4 ^ a * (1 + 9 * (b + w + 2 * a)) [MOD 27]`
by first proving the unrestricted induction formula for all base-3 `{0, 1}` numbers `m`:
  `centralBinom m ≡ 2 ^ w * 4 ^ a * (1 + 9 * (b + c)) [MOD 27]`
where `c` counts `01` transitions `(d_i = 0, d_{i+1} = 1)`, and then using `a + c + 1 = w`
when `d_0 = 1`.
-/

open Nat Finset

private lemma cb_three_mod27 (q : ℕ) :
    centralBinom (3 * q) ≡ centralBinom q * (1 + 9 * q ^ 3) [MOD 27] := by
  have h243 := OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.cb_three_mod243 q
  have h27 : centralBinom (3 * q) ≡
      centralBinom q * (1 + 9 * q ^ 3 + 81 * q + 162 * q ^ 2) [MOD 27] :=
    h243.of_dvd (by decide : 27 ∣ 243)
  have hpoly : 1 + 9 * q ^ 3 + 81 * q + 162 * q ^ 2 ≡ 1 + 9 * q ^ 3 [MOD 27] := by
    rw [Nat.ModEq]
    have : 1 + 9 * q ^ 3 + 81 * q + 162 * q ^ 2 =
        1 + 9 * q ^ 3 + 27 * (3 * q + 6 * q ^ 2) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  exact h27.trans (hpoly.mul_left _)

private lemma cb_three_succ_mod27 (q : ℕ) :
    centralBinom (3 * q + 1) ≡
      2 * centralBinom q * (1 + 3 * q + 18 * q ^ 2) * (1 + 9 * q ^ 3) [MOD 27] := by
  have hstep : (3 * q + 1) * centralBinom (3 * q + 1) = 2 * (6 * q + 1) * centralBinom (3 * q) := by
    have h := Nat.succ_mul_centralBinom_succ (3 * q)
    rw [show 2 * (3 * q) + 1 = 6 * q + 1 by ring] at h
    exact h
  have hcop : Nat.Coprime 27 (3 * q + 1) := by
    rw [show (27 : ℕ) = 3 ^ 3 by decide]
    refine (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).pow_left 3
    omega
  apply Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
  rw [hstep]
  have hinv : 6 * q + 1 ≡ (3 * q + 1) * (1 + 3 * q + 18 * q ^ 2) [MOD 27] := by
    rw [Nat.ModEq]
    have : (3 * q + 1) * (1 + 3 * q + 18 * q ^ 2) =
        (6 * q + 1) + 27 * (q ^ 2 + 2 * q ^ 3) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  have h1 : 2 * (6 * q + 1) * centralBinom (3 * q) ≡
      2 * ((3 * q + 1) * (1 + 3 * q + 18 * q ^ 2)) * (centralBinom q * (1 + 9 * q ^ 3)) [MOD 27] :=
    (hinv.mul_left 2).mul (cb_three_mod27 q)
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1

private lemma poly_step1_mod27 (q : ℕ) (hd1 : q % 3 ≤ 1) (hd2 : q / 3 % 3 ≤ 1) :
    (1 + 3 * q + 18 * q ^ 2) * (1 + 9 * q ^ 3) ≡
      4 ^ (q % 3) * (1 + 9 * (q / 3 % 3)) [MOD 27] := by
  set d1 := q % 3
  set d2 := q / 3 % 3
  set s := q / 9
  set r := 3 * d2 + d1
  have hq : q = 9 * s + r := by omega
  have hqr9 : q ≡ r [MOD 9] := by
    rw [hq, Nat.ModEq, add_comm, Nat.add_mul_mod_self_left]
  have h3q : 3 * q ≡ 3 * r [MOD 27] := by
    simpa using hqr9.mul_left' 3
  have h18q : 18 * q ^ 2 ≡ 18 * r ^ 2 [MOD 27] := by
    have hsq : q ^ 2 ≡ r ^ 2 [MOD 9] := hqr9.pow 2
    have h3sq : 3 * q ^ 2 ≡ 3 * r ^ 2 [MOD 27] := by simpa using hsq.mul_left' 3
    have h6 := h3sq.mul_left 6
    simpa [← mul_assoc] using h6
  have h9q : 9 * q ^ 3 ≡ 9 * r ^ 3 [MOD 27] := by
    have hqr3 : q ≡ r [MOD 3] := hqr9.of_dvd (by decide : 3 ∣ 9)
    have hcb : q ^ 3 ≡ r ^ 3 [MOD 3] := hqr3.pow 3
    simpa using hcb.mul_left' 9
  have hmod : (1 + 3 * q + 18 * q ^ 2) * (1 + 9 * q ^ 3) ≡
      (1 + 3 * r + 18 * r ^ 2) * (1 + 9 * r ^ 3) [MOD 27] :=
    (((h3q.add_left 1).add h18q).mul (h9q.add_left 1))
  dsimp only [r] at hmod
  interval_cases d1 <;> interval_cases d2 <;> exact hmod.trans (by decide)

private lemma filter_range_succ_card (L : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (L + 1)).filter P).card =
      (if P 0 then 1 else 0) + ((range L).filter fun i => P (i + 1)).card := by
  have hbij : ((range L).filter fun i => P (i + 1)).card =
      (((range (L + 1)).filter P).erase 0).card := by
    refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_ne_zero i, by omega, hi.2⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨j - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa [show j - 1 + 1 = j by omega] using hj.2.2⟩
  rw [hbij]
  by_cases h0 : P 0
  · have hmem : 0 ∈ (range (L + 1)).filter P := by simp [h0]
    rw [if_pos h0, ← Finset.card_erase_add_one hmem]
    omega
  · have hmem : 0 ∉ (range (L + 1)).filter P := by simp [h0]
    rw [if_neg h0, zero_add, Finset.erase_eq_of_notMem hmem]

private lemma cb_base3_all_mod27 :
    ∀ m : ℕ, (∀ d ∈ digits 3 m, d ≤ 1) →
      let L := (digits 3 m).length
      let w := (digits 3 m).sum
      let a := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card
      let b := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 2) % 3 = 1).card
      let c := ((range L).filter fun i => m / 3 ^ i % 3 = 0 ∧ m / 3 ^ (i + 1) % 3 = 1).card
      centralBinom m ≡ 2 ^ w * 4 ^ a * (1 + 9 * (b + c)) [MOD 27] := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hle
    dsimp only
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.ModEq]
    · set q := m / 3
      set d0 := m % 3
      have hdig_m : digits 3 m = d0 :: digits 3 q := Nat.digits_def' (by decide : 1 < 3) hm
      have hd0_le : d0 ≤ 1 := hle d0 (by rw [hdig_m]; exact List.mem_cons_self)
      have hle_q : ∀ d ∈ digits 3 q, d ≤ 1 := fun d hd =>
        hle d (by rw [hdig_m]; exact List.mem_cons_of_mem _ hd)
      have hq_lt : q < m := Nat.div_lt_self hm (by decide)
      have hih := ih q hq_lt hle_q
      dsimp only at hih
      have hL : (digits 3 m).length = (digits 3 q).length + 1 := by simp [hdig_m]
      have hw : (digits 3 m).sum = d0 + (digits 3 q).sum := by simp [hdig_m]
      have hdiv_shift : ∀ i : ℕ, m / 3 ^ (i + 1) = q / 3 ^ i := fun i => by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have ha :
          ((range (digits 3 m).length).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card =
            (if d0 = 1 ∧ q % 3 = 1 then 1 else 0) +
              ((range (digits 3 q).length).filter fun i => q / 3 ^ i % 3 = 1 ∧ q / 3 ^ (i + 1) % 3 = 1).card := by
        rw [hL, filter_range_succ_card]
        simp [hdiv_shift, d0, q]
      have hb :
          ((range (digits 3 m).length).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 2) % 3 = 1).card =
            (if d0 = 1 ∧ q / 3 % 3 = 1 then 1 else 0) +
              ((range (digits 3 q).length).filter fun i => q / 3 ^ i % 3 = 1 ∧ q / 3 ^ (i + 2) % 3 = 1).card := by
        rw [hL, filter_range_succ_card]
        have h02 : m / 9 = q / 3 := by
          rw [show (9 : ℕ) = 3 * 3 by decide, ← Nat.div_div_eq_div_mul]
        simp [hdiv_shift, h02, d0, q]
      have hc :
          ((range (digits 3 m).length).filter fun i => m / 3 ^ i % 3 = 0 ∧ m / 3 ^ (i + 1) % 3 = 1).card =
            (if d0 = 0 ∧ q % 3 = 1 then 1 else 0) +
              ((range (digits 3 q).length).filter fun i => q / 3 ^ i % 3 = 0 ∧ q / 3 ^ (i + 1) % 3 = 1).card := by
        rw [hL, filter_range_succ_card]
        simp [hdiv_shift, d0, q]
      have hd1_le : q % 3 ≤ 1 := by
        rcases Nat.eq_zero_or_pos q with hq0 | hqpos
        · simp [hq0]
        · exact hle_q (q % 3) (by rw [Nat.digits_def' (by decide : 1 < 3) hqpos]; exact List.mem_cons_self)
      have hd2_le : q / 3 % 3 ≤ 1 := by
        rcases Nat.eq_zero_or_pos (q / 3) with hq0 | hqpos
        · simp [hq0]
        · have hqpos' : 0 < q := by omega
          have h1 : q / 3 % 3 ∈ digits 3 (q / 3) := by
            rw [Nat.digits_def' (by decide : 1 < 3) hqpos]; exact List.mem_cons_self
          exact hle_q _ (by rw [Nat.digits_def' (by decide : 1 < 3) hqpos']; exact List.mem_cons_of_mem _ h1)
      have hm_eq : m = 3 * q + d0 := (Nat.div_add_mod m 3).symm
      set wq := (digits 3 q).sum
      set aq := ((range (digits 3 q).length).filter fun i => q / 3 ^ i % 3 = 1 ∧ q / 3 ^ (i + 1) % 3 = 1).card
      set bq := ((range (digits 3 q).length).filter fun i => q / 3 ^ i % 3 = 1 ∧ q / 3 ^ (i + 2) % 3 = 1).card
      set cq := ((range (digits 3 q).length).filter fun i => q / 3 ^ i % 3 = 0 ∧ q / 3 ^ (i + 1) % 3 = 1).card
      have hlin9 : ∀ x y : ℕ, (1 + 9 * x) * (1 + 9 * y) ≡ 1 + 9 * (x + y) [MOD 27] := fun x y => by
        rw [Nat.ModEq]
        have : (1 + 9 * x) * (1 + 9 * y) = 1 + 9 * (x + y) + 27 * (3 * x * y) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      have hd0_cases : d0 = 0 ∨ d0 = 1 := by omega
      rcases hd0_cases with hd0 | hd0
      · -- Case d0 = 0: m = 3 * q
        have hm3 : m = 3 * q := by omega
        have hq3 : 1 + 9 * q ^ 3 ≡ 1 + 9 * (q % 3) [MOD 27] := by
          have hq3_mod : q ^ 3 % 3 = q % 3 := by
            have := Nat.div_add_mod q 3
            have hq_cases : q % 3 = 0 ∨ q % 3 = 1 := by omega
            rcases hq_cases with h | h <;> rw [Nat.pow_mod, h]
          have hq3_eq : q ^ 3 = 3 * (q ^ 3 / 3) + q % 3 := by omega
          rw [hq3_eq, Nat.ModEq]
          have : 1 + 9 * (3 * (q ^ 3 / 3) + q % 3) = 1 + 9 * (q % 3) + 27 * (q ^ 3 / 3) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        have hstep1 : centralBinom m ≡
            (2 ^ wq * 4 ^ aq * (1 + 9 * (bq + cq))) * (1 + 9 * (q % 3)) [MOD 27] := by
          rw [hm3]
          exact (cb_three_mod27 q).trans (hih.mul hq3)
        have hstep2 : (2 ^ wq * 4 ^ aq * (1 + 9 * (bq + cq))) * (1 + 9 * (q % 3)) ≡
            2 ^ wq * 4 ^ aq * (1 + 9 * (bq + (q % 3 + cq))) [MOD 27] := by
          rw [mul_assoc, show bq + (q % 3 + cq) = (bq + cq) + q % 3 by ring]
          exact (hlin9 (bq + cq) (q % 3)).mul_left (2 ^ wq * 4 ^ aq)
        have hres := hstep1.trans hstep2
        have hif_a : (if d0 = 1 ∧ q % 3 = 1 then 1 else 0) = 0 := by simp [hd0]
        have hif_b : (if d0 = 1 ∧ q / 3 % 3 = 1 then 1 else 0) = 0 := by simp [hd0]
        have hif_c : (if d0 = 0 ∧ q % 3 = 1 then 1 else 0) = q % 3 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1_le with h1 | h1 <;> simp [hd0, h1]
        rw [hw, hd0, zero_add, ha, hif_a, zero_add, hb, hif_b, zero_add, hc, hif_c]
        exact hres
      · -- Case d0 = 1: m = 3 * q + 1
        have hm3 : m = 3 * q + 1 := by omega
        have hpoly := poly_step1_mod27 q hd1_le hd2_le
        have hstep1 : centralBinom m ≡
            2 * (2 ^ wq * 4 ^ aq * (1 + 9 * (bq + cq))) *
              (4 ^ (q % 3) * (1 + 9 * (q / 3 % 3))) [MOD 27] := by
          rw [hm3]
          have hc1 := cb_three_succ_mod27 q
          rw [mul_assoc (2 * centralBinom q)] at hc1
          exact hc1.trans ((hih.mul_left 2).mul hpoly)
        have hstep2 : 2 * (2 ^ wq * 4 ^ aq * (1 + 9 * (bq + cq))) *
              (4 ^ (q % 3) * (1 + 9 * (q / 3 % 3))) ≡
            2 ^ (1 + wq) * 4 ^ (q % 3 + aq) * (1 + 9 * ((q / 3 % 3 + bq) + cq)) [MOD 27] := by
          have hrew : 2 * (2 ^ wq * 4 ^ aq * (1 + 9 * (bq + cq))) *
              (4 ^ (q % 3) * (1 + 9 * (q / 3 % 3))) =
              2 ^ (1 + wq) * 4 ^ (q % 3 + aq) * ((1 + 9 * (bq + cq)) * (1 + 9 * (q / 3 % 3))) := by
            rw [pow_add, pow_one, pow_add]; ring
          rw [hrew, show q / 3 % 3 + bq + cq = (bq + cq) + q / 3 % 3 by ring]
          exact (hlin9 (bq + cq) (q / 3 % 3)).mul_left (2 ^ (1 + wq) * 4 ^ (q % 3 + aq))
        have hres := hstep1.trans hstep2
        have hif_a : (if d0 = 1 ∧ q % 3 = 1 then 1 else 0) = q % 3 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1_le with h1 | h1 <;> simp [hd0, h1]
        have hif_b : (if d0 = 1 ∧ q / 3 % 3 = 1 then 1 else 0) = q / 3 % 3 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd2_le with h2 | h2 <;> simp [hd0, h2]
        have hif_c : (if d0 = 0 ∧ q % 3 = 1 then 1 else 0) = 0 := by simp [hd0]
        rw [hw, hd0, ha, hif_a, hb, hif_b, hc, hif_c, zero_add]
        exact hres

private lemma digits3_sum_eq_card_ones (m : ℕ) (hle : ∀ d ∈ digits 3 m, d ≤ 1) :
    (digits 3 m).sum = ((range (digits 3 m).length).filter fun i => m / 3 ^ i % 3 = 1).card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hdig : digits 3 m = m % 3 :: digits 3 (m / 3) := Nat.digits_def' (by decide : 1 < 3) hm
      have hd0 : m % 3 ≤ 1 := hle (m % 3) (by rw [hdig]; exact List.mem_cons_self)
      have hle_q : ∀ d ∈ digits 3 (m / 3), d ≤ 1 := fun d hd =>
        hle d (by rw [hdig]; exact List.mem_cons_of_mem _ hd)
      have hih := ih (m / 3) (Nat.div_lt_self hm (by decide)) hle_q
      have hdiv_shift : ∀ i : ℕ, m / 3 ^ (i + 1) = (m / 3) / 3 ^ i := fun i => by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hdig, List.sum_cons, hih, List.length_cons, filter_range_succ_card]
      simp only [pow_zero, Nat.div_one, hdiv_shift]
      have : (if m % 3 = 1 then 1 else 0) = m % 3 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd0 with h0 | h0 <;> simp [h0]
      rw [this]

private lemma base3_ac_add_one_eq_w (m : ℕ) (hnd : ¬ 3 ∣ m) (hle : ∀ d ∈ digits 3 m, d ≤ 1) :
    let L := (digits 3 m).length
    ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card +
      ((range L).filter fun i => m / 3 ^ i % 3 = 0 ∧ m / 3 ^ (i + 1) % 3 = 1).card + 1 =
      (digits 3 m).sum := by
  dsimp only
  set L := (digits 3 m).length
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd (dvd_zero 3) hnd
    · exact h
  have hd0 : m % 3 = 1 := by
    have hmem : m % 3 ∈ digits 3 m := by
      rw [Nat.digits_def' (by decide : 1 < 3) hm_pos]; exact List.mem_cons_self
    have := hle _ hmem
    have hne : m % 3 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hall_le : ∀ i ∈ range L, m / 3 ^ i % 3 ≤ 1 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hget : (digits 3 m)[i] = m / 3 ^ i % 3 :=
      OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.digits_getElem_eq 3 (by decide) i m hi'
    rw [← hget]
    exact hle _ (List.getElem_mem hi')
  have hdisj : Disjoint
      ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1)
      ((range L).filter fun i => m / 3 ^ i % 3 = 0 ∧ m / 3 ^ (i + 1) % 3 = 1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    omega
  have hunion :
      ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1) ∪
        ((range L).filter fun i => m / 3 ^ i % 3 = 0 ∧ m / 3 ^ (i + 1) % 3 = 1) =
        (range L).filter fun i => m / 3 ^ (i + 1) % 3 = 1 := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨hi, h2⟩
      have := hall_le i hi
      by_cases h1 : m / 3 ^ i % 3 = 1
      · left; exact ⟨hi, h1, h2⟩
      · right; exact ⟨hi, by omega, h2⟩
  have hsum_ac :
      ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card +
        ((range L).filter fun i => m / 3 ^ i % 3 = 0 ∧ m / 3 ^ (i + 1) % 3 = 1).card =
        ((range L).filter fun i => m / 3 ^ (i + 1) % 3 = 1).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hsum_ac, digits3_sum_eq_card_ones m hle]
  have htop : m / 3 ^ L = 0 := by
    apply Nat.div_eq_of_lt
    exact Nat.lt_base_pow_length_digits (by decide : 1 < 3)
  have hL_pos : 0 < L := by
    have : digits 3 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm_pos.ne'
    exact List.length_pos_iff.mpr this
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hshift_eq :
      ((range L).filter fun i => m / 3 ^ (i + 1) % 3 = 1).card =
        ((range L').filter fun i => m / 3 ^ (i + 1) % 3 = 1).card := by
    congr 1
    rw [hL']
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h1⟩
      refine ⟨?_, h1⟩
      by_contra! hge
      have hi_eq : i = L' := by omega
      rw [hi_eq, ← hL', htop] at h1
      omega
    · rintro ⟨hi, h1⟩
      exact ⟨by omega, h1⟩
  rw [hshift_eq]
  change ((range L').filter fun i => m / 3 ^ (i + 1) % 3 = 1).card + 1 =
    ((range L).filter fun i => m / 3 ^ i % 3 = 1).card
  rw [hL', filter_range_succ_card]
  simp only [pow_zero, Nat.div_one, hd0, ↓reduceIte]
  omega

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro m hnd hle
  dsimp only
  set L := (digits 3 m).length
  set w := (digits 3 m).sum
  set a := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 1) % 3 = 1).card
  set b := ((range L).filter fun i => m / 3 ^ i % 3 = 1 ∧ m / 3 ^ (i + 2) % 3 = 1).card
  set c := ((range L).filter fun i => m / 3 ^ i % 3 = 0 ∧ m / 3 ^ (i + 1) % 3 = 1).card
  have hcb := cb_base3_all_mod27 m hle
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd (dvd_zero 3) hnd
    · exact h
  have hd0 : m % 3 = 1 := by
    have hmem : m % 3 ∈ digits 3 m := by
      rw [Nat.digits_def' (by decide : 1 < 3) hm_pos]; exact List.mem_cons_self
    have := hle _ hmem
    have hne : m % 3 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hm3 : 1 + 9 * m ^ 3 ≡ 1 + 9 * 1 [MOD 27] := by
    obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
    rw [ht, Nat.ModEq]
    have : 1 + 9 * (3 * t + 1) ^ 3 = 1 + 9 * 1 + 27 * (9 * t ^ 3 + 9 * t ^ 2 + 3 * t) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  have h1 : centralBinom m * (1 + 9 * m ^ 3) ≡
      (2 ^ w * 4 ^ a * (1 + 9 * (b + c))) * (1 + 9 * 1) [MOD 27] := hcb.mul hm3
  have h2 : (1 + 9 * (b + c)) * (1 + 9 * 1) ≡ 1 + 9 * (b + c + 1) [MOD 27] := by
    rw [Nat.ModEq]
    have : (1 + 9 * (b + c)) * (1 + 9 * 1) = 1 + 9 * (b + c + 1) + 27 * (3 * (b + c)) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  have hac : a + c + 1 = w := base3_ac_add_one_eq_w m hnd hle
  have h3 : 1 + 9 * (b + c + 1) ≡ 1 + 9 * (b + w + 2 * a) [MOD 27] := by
    have heq : b + w + 2 * a = (b + c + 1) + 3 * a := by omega
    rw [heq, Nat.ModEq]
    have : 1 + 9 * ((b + c + 1) + 3 * a) = 1 + 9 * (b + c + 1) + 27 * a := by ring
    rw [this, Nat.add_mul_mod_self_left]
  rw [mul_assoc (2 ^ w * 4 ^ a)] at h1
  exact h1.trans ((h2.trans h3).mul_left (2 ^ w * 4 ^ a))
