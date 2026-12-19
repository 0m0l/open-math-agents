import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1
import Mathlib

/-!
# Modular parity-density verification for Erdos1135.erdos_1135.R2.H1.R3.H2.R1.H1

For the accelerated Collatz map `T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2`,
the parity of `T^[i] n` for every `i < 12` depends only on `n % 4096` (`4096 = 2 ^ 12`).
A computable step checker verifies that every listed residue class modulo 4096 achieves
`27 * oddCount ≤ 17 * j` within `1 ≤ j ≤ 12` steps.
-/

namespace OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1

private def T (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private lemma mod_two_of_mod_two_pow {k n m : ℕ} (h : n % 2 ^ (k + 1) = m % 2 ^ (k + 1)) :
    n % 2 = m % 2 := by
  have hd : 2 ∣ 2 ^ (k + 1) := by
    rw [pow_succ']
    exact Nat.dvd_mul_right 2 (2 ^ k)
  rw [← Nat.mod_mod_of_dvd n hd, h, Nat.mod_mod_of_dvd m hd]

private lemma T_mod_two_pow {k n m : ℕ} (h : n % 2 ^ (k + 1) = m % 2 ^ (k + 1)) :
    T n % 2 ^ k = T m % 2 ^ k := by
  have h2 : n % 2 = m % 2 := mod_two_of_mod_two_pow h
  set qn := n / 2 ^ (k + 1)
  set qm := m / 2 ^ (k + 1)
  set r := n % 2 ^ (k + 1)
  have hn : n = 2 ^ (k + 1) * qn + r := (Nat.div_add_mod n (2 ^ (k + 1))).symm
  have hm : m = 2 ^ (k + 1) * qm + r := by
    rw [h]
    exact (Nat.div_add_mod m (2 ^ (k + 1))).symm
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  unfold T
  by_cases hp : n % 2 = 0
  · have hpm : m % 2 = 0 := h2.symm.trans hp
    rw [if_pos hp, if_pos hpm]
    have hnd : n / 2 = 2 ^ k * qn + r / 2 := by
      have h1 : n = 2 * (2 ^ k * qn) + r := by rw [hn, hpow]; ring
      rw [h1, Nat.mul_add_div (by omega)]
    have hmd : m / 2 = 2 ^ k * qm + r / 2 := by
      have h1 : m = 2 * (2 ^ k * qm) + r := by rw [hm, hpow]; ring
      rw [h1, Nat.mul_add_div (by omega)]
    rw [hnd, hmd, Nat.mul_add_mod, Nat.mul_add_mod]
  · have hpm : m % 2 ≠ 0 := fun h0 => hp (h2.trans h0)
    rw [if_neg hp, if_neg hpm]
    have hnd : (3 * n + 1) / 2 = 2 ^ k * (3 * qn) + (3 * r + 1) / 2 := by
      have h1 : 3 * n + 1 = 2 * (2 ^ k * (3 * qn)) + (3 * r + 1) := by rw [hn, hpow]; ring
      rw [h1, Nat.mul_add_div (by omega)]
    have hmd : (3 * m + 1) / 2 = 2 ^ k * (3 * qm) + (3 * r + 1) / 2 := by
      have h1 : 3 * m + 1 = 2 * (2 ^ k * (3 * qm)) + (3 * r + 1) := by rw [hm, hpow]; ring
      rw [h1, Nat.mul_add_div (by omega)]
    rw [hnd, hmd, Nat.mul_add_mod, Nat.mul_add_mod]

private lemma T_iter_mod_two_pow :
    ∀ i k n m : ℕ, i ≤ k → n % 2 ^ k = m % 2 ^ k →
      T^[i] n % 2 ^ (k - i) = T^[i] m % 2 ^ (k - i)
  | 0, _, _, _, _, h => by simpa using h
  | i + 1, k, n, m, hik, h => by
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : T n % 2 ^ k' = T m % 2 ^ k' := T_mod_two_pow h
      have ih := T_iter_mod_two_pow i k' (T n) (T m) (by omega) h1
      simpa [Function.iterate_succ_apply, Nat.succ_sub_succ] using ih

private lemma T_iter_mod_two {i k n : ℕ} (hik : i < k) :
    T^[i] n % 2 = T^[i] (n % 2 ^ k) % 2 := by
  have h0 : n % 2 ^ k = (n % 2 ^ k) % 2 ^ k := (Nat.mod_mod _ _).symm
  have h1 := T_iter_mod_two_pow i k n (n % 2 ^ k) (Nat.le_of_lt hik) h0
  have hpos : 1 ≤ k - i := by omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hpos
  rw [hr] at h1
  exact mod_two_of_mod_two_pow h1

private lemma filter_range_succ_T (v d : ℕ) :
    ((Finset.range (d + 1)).filter (fun i => T^[i] v % 2 = 1)).card =
      v % 2 + ((Finset.range d).filter (fun i => T^[i] (T v) % 2 = 1)).card := by
  have hpart : (Finset.range (d + 1)).filter (fun i => T^[i] v % 2 = 1) =
      ((Finset.range 1).filter (fun i => T^[i] v % 2 = 1)) ∪
        ((Finset.range d).filter (fun i => T^[i] (T v) % 2 = 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    cases x with
    | zero =>
      simp
    | succ y =>
      simp [Function.iterate_succ_apply]
  have hdisj : Disjoint ((Finset.range 1).filter (fun i => T^[i] v % 2 = 1))
      (((Finset.range d).filter (fun i => T^[i] (T v) % 2 = 1)).image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range] at hx1
    simp only [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, _, hy⟩
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Nat.succ_injective]
  have h0 : ((Finset.range 1).filter (fun i => T^[i] v % 2 = 1)).card = v % 2 := by
    by_cases hv : v % 2 = 0
    · simp [hv]
    · have hv1 : v % 2 = 1 := by omega
      simp [Finset.range_one, Finset.filter_singleton, hv1]
  rw [h0]

private def checkStep (v odds step : ℕ) : ℕ → Bool
  | 0 => false
  | lim + 1 =>
    let odds' := odds + v % 2
    let step' := step + 1
    if 27 * odds' ≤ 17 * step' then true
    else checkStep (T v) odds' step' lim

private lemma checkStep_sound :
    ∀ lim v odds step : ℕ, checkStep v odds step lim = true →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ lim ∧
        27 * (odds + ((Finset.range d).filter (fun i => T^[i] v % 2 = 1)).card) ≤ 17 * (step + d)
  | 0, _, _, _, h => by simp [checkStep] at h
  | lim + 1, v, odds, step, h => by
    unfold checkStep at h
    dsimp only at h
    split_ifs at h with hle
    · refine ⟨1, le_rfl, by omega, ?_⟩
      have h1 := filter_range_succ_T v 0
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.add_zero] at h1
      rw [h1]
      exact hle
    · obtain ⟨d, hd1, hdlim, hbd⟩ := checkStep_sound lim (T v) (odds + v % 2) (step + 1) h
      refine ⟨d + 1, by omega, by omega, ?_⟩
      rw [filter_range_succ_T v d]
      have ha : odds + (v % 2 + ((Finset.range d).filter (fun i => T^[i] (T v) % 2 = 1)).card) =
          odds + v % 2 + ((Finset.range d).filter (fun i => T^[i] (T v) % 2 = 1)).card := by omega
      have hb : step + (d + 1) = step + 1 + d := by omega
      rw [ha, hb]
      exact hbd

private def residues : List ℕ :=
  [231, 287, 347, 367, 383, 423, 463, 507, 575, 583, 615, 735, 815, 879, 923, 935, 975, 999,
   1019, 1087, 1231, 1311, 1371, 1391, 1435, 1447, 1531, 1599, 1607, 1647, 1703, 1759, 1787,
   1823, 1839, 1855, 1947, 1999, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555,
   2587, 2591, 2623, 2631, 2783, 2863, 2907, 2971, 2975, 3023, 3047, 3119, 3143, 3295, 3359,
   3419, 3439, 3495, 3559, 3579, 3647, 3655, 3675, 3807, 3887, 3911, 3995, 4047, 4063, 4071]

private lemma residues_all_ok : residues.all (fun r => checkStep r 0 0 12) = true := by
  decide

private theorem H1_proof : OMA.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1.H1 := by
  intro n hn
  have hchk : checkStep (n % 4096) 0 0 12 = true :=
    List.all_eq_true.mp residues_all_ok (n % 4096) hn
  obtain ⟨j, hj1, hj12, hbd⟩ := checkStep_sound 12 (n % 4096) 0 0 hchk
  simp only [Nat.zero_add] at hbd
  refine ⟨j, hj1, hj12, ?_⟩
  have hfilt : (Finset.range j).filter (fun i => T^[i] n % 2 = 1) =
      (Finset.range j).filter (fun i => T^[i] (n % 4096) % 2 = 1) := by
    apply Finset.filter_congr
    intro i hi
    have hij : i < 12 := lt_of_lt_of_le (Finset.mem_range.mp hi) hj12
    have hmod := T_iter_mod_two (k := 12) (n := n) hij
    have hpow : (2 : ℕ) ^ 12 = 4096 := by norm_num
    rw [hpow] at hmod
    rw [hmod]
  change 27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j
  rw [hfilt]
  exact hbd

end OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1.H1 :=
  OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1.H1_proof
