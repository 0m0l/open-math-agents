import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4
-- Credit: @danwahl

/-!
# Asymptotic Large-Speed Elimination for the 14-Consecutive + 4-Arbitrary 19-Runner Branch

Eliminates every `(m, a, b, c, d)` satisfying
`38 * m * (m + 13) * (b*c*d + a*c*d + a*b*d + a*b*c) < 11 * (17 * m - 13) * a * b * c * d`
(in particular, all `m ≥ 61` with `a, b, c, d ≥ m`) by exact discrete counting on the safe
interval `[1 / (19 * m), 18 / (19 * (m + 13))]` for the 14 consecutive speeds `m, ..., m + 13`.
This reduces `H4` to the two bounded-speed regimes `m ≤ 60` (`H1`) and `61 ≤ m` with a small
extra speed (`H2`).
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2

open Finset

private lemma unitAddCircle_dist_ge_of_mod19 (n Q : ℕ) (hQ : 0 < Q)
    (hlo : Q ≤ 19 * (n % Q)) (hhi : 19 * (n % Q) ≤ 18 * Q) :
    (1 : ℝ) / 19 ≤ dist (((n : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ)
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  set q : ℕ := n / Q
  set r : ℕ := n % Q
  have hdiv : Q * q + r = n := Nat.div_add_mod n Q
  have hreal : (n : ℝ) / (Q : ℝ) = (q : ℝ) + (r : ℝ) / (Q : ℝ) := by
    field_simp [hQ0]
    have hdivR : (Q : ℝ) * (q : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    linarith
  have hloR : (Q : ℝ) ≤ 19 * (r : ℝ) := by exact_mod_cast hlo
  have hhiR : 19 * (r : ℝ) ≤ 18 * (Q : ℝ) := by exact_mod_cast hhi
  have hr_ge : (1 : ℝ) / 19 ≤ (r : ℝ) / (Q : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hQpos]; linarith
  have hr_le : (r : ℝ) / (Q : ℝ) ≤ 18 / 19 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]; linarith
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  set k : ℤ := round ((n : ℝ) / (Q : ℝ))
  rcases le_or_gt k (q : ℤ) with hk | hk
  · have hkR : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk
    have hge : (1 : ℝ) / 19 ≤ (n : ℝ) / (Q : ℝ) - (k : ℝ) := by linarith
    exact le_trans hge (le_abs_self _)
  · have hk1 : (q : ℤ) + 1 ≤ k := by omega
    have hkR : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hge : (1 : ℝ) / 19 ≤ -((n : ℝ) / (Q : ℝ) - (k : ℝ)) := by linarith
    exact le_trans hge (neg_le_abs _)

private lemma unitAddCircle_dist_ge_of_Icc19 (x : ℝ)
    (hlo : (1 : ℝ) / 19 ≤ x) (hhi : x ≤ 18 / 19) :
    (1 : ℝ) / 19 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  set k : ℤ := round x
  rcases le_or_gt k 0 with hk | hk
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have hge : (1 : ℝ) / 19 ≤ x - (k : ℝ) := by linarith
    exact le_trans hge (le_abs_self _)
  · have hk1 : (1 : ℤ) ≤ k := by omega
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hge : (1 : ℝ) / 19 ≤ -(x - (k : ℝ)) := by linarith
    exact le_trans hge (neg_le_abs _)

private lemma card_bad_block (s Q : ℕ) (hQ : 0 < Q) (h19 : 19 ∣ Q) :
    ((Finset.Ico s (s + Q)).filter (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).card ≤
      2 * (Q / 19) := by
  have hQ19 : 19 * (Q / 19) = Q := Nat.mul_div_cancel' h19
  have hinj : Set.InjOn (fun n => n % Q) (Finset.Ico s (s + Q) : Set ℕ) := by
    intro a ha b hb hmod
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have hda := (Nat.div_add_mod a Q).symm
    have hdb := (Nat.div_add_mod b Q).symm
    have hqeq : a / Q = b / Q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : a / Q + 1 ≤ b / Q := hlt
        have : Q * (a / Q + 1) ≤ Q * (b / Q) := Nat.mul_le_mul_left Q h1
        have : a + Q ≤ b := by nlinarith
        omega
      · have h1 : b / Q + 1 ≤ a / Q := hgt
        have : Q * (b / Q + 1) ≤ Q * (a / Q) := Nat.mul_le_mul_left Q h1
        have : b + Q ≤ a := by nlinarith
        omega
    dsimp only at hmod
    rw [hda, hdb, hqeq, hmod]
  have hcard_img :
      (((Finset.Ico s (s + Q)).filter (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).image
        (fun n => n % Q)).card =
      ((Finset.Ico s (s + Q)).filter (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).card := by
    refine Finset.card_image_of_injOn fun a ha b hb => hinj ?_ ?_
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
  rw [← hcard_img]
  have hsub :
      ((Finset.Ico s (s + Q)).filter (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).image
        (fun n => n % Q) ⊆
      Finset.range (Q / 19) ∪ Finset.Ico (18 * (Q / 19) + 1) Q := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    have hcond := (Finset.mem_filter.mp hn).2
    have hlt : n % Q < Q := Nat.mod_lt n hQ
    rcases hcond with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
  have hle := Finset.card_le_card hsub
  have hu := Finset.card_union_le (Finset.range (Q / 19)) (Finset.Ico (18 * (Q / 19) + 1) Q)
  simp only [Finset.card_range, Nat.card_Ico] at hu
  omega

private lemma card_bad_in_Ico (L_start L_len Q : ℕ) (hQ : 0 < Q) (h19 : 19 ∣ Q) :
    ((Finset.Ico L_start (L_start + L_len)).filter
      (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).card ≤
      (L_len / Q + 1) * (2 * (Q / 19)) := by
  let k := L_len / Q + 1
  have hcov : Finset.Ico L_start (L_start + L_len) ⊆
      (Finset.range k).biUnion (fun j => Finset.Ico (L_start + j * Q) (L_start + j * Q + Q)) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    refine Finset.mem_biUnion.mpr ⟨(n - L_start) / Q, ?_, ?_⟩
    · refine Finset.mem_range.mpr ?_
      have : (n - L_start) / Q ≤ L_len / Q := Nat.div_le_div_right (by omega)
      omega
    · simp only [Finset.mem_Ico]
      have hdiv := Nat.div_add_mod (n - L_start) Q
      have hmod := Nat.mod_lt (n - L_start) hQ
      rw [mul_comm Q] at hdiv
      omega
  have h1 : ((Finset.Ico L_start (L_start + L_len)).filter
      (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).card ≤
      (((Finset.range k).biUnion (fun j => Finset.Ico (L_start + j * Q) (L_start + j * Q + Q))).filter
        (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hcov)
  rw [Finset.filter_biUnion] at h1
  have h2 := Finset.card_biUnion_le (s := Finset.range k)
    (t := fun j => (Finset.Ico (L_start + j * Q) (L_start + j * Q + Q)).filter
      (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q)))
  have h3 : (∑ j ∈ Finset.range k,
      ((Finset.Ico (L_start + j * Q) (L_start + j * Q + Q)).filter
        (fun n => 19 * (n % Q) < Q ∨ 18 * Q < 19 * (n % Q))).card) ≤
      ∑ _j ∈ Finset.range k, (2 * (Q / 19)) :=
    Finset.sum_le_sum fun j _ => card_bad_block (L_start + j * Q) Q hQ h19
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
  exact le_trans h1 (le_trans h2 h3)

private lemma solve_asymptotic (m a b c d : ℕ)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hasym : 38 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) <
      11 * (17 * m - 13) * a * b * c * d) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  let K : ℕ := a * b * c * d
  have hK : 0 < K := by positivity
  let D : ℕ := 19 * m * (m + 13) * K
  have hD : 0 < D := by positivity
  let L_start : ℕ := (m + 13) * K
  let L_len : ℕ := (17 * m - 13) * K
  let I := Finset.Ico L_start (L_start + L_len)
  let Qa : ℕ := 19 * m * (m + 13) * (b * c * d)
  let Qb : ℕ := 19 * m * (m + 13) * (a * c * d)
  let Qc : ℕ := 19 * m * (m + 13) * (a * b * d)
  let Qd : ℕ := 19 * m * (m + 13) * (a * b * c)
  have hQa : 0 < Qa := by positivity
  have hQb : 0 < Qb := by positivity
  have hQc : 0 < Qc := by positivity
  have hQd : 0 < Qd := by positivity
  have h19a : 19 ∣ Qa := ⟨m * (m + 13) * (b * c * d), by ring⟩
  have h19b : 19 ∣ Qb := ⟨m * (m + 13) * (a * c * d), by ring⟩
  have h19c : 19 ∣ Qc := ⟨m * (m + 13) * (a * b * d), by ring⟩
  have h19d : 19 ∣ Qd := ⟨m * (m + 13) * (a * b * c), by ring⟩
  let Ba := I.filter (fun n => 19 * (n % Qa) < Qa ∨ 18 * Qa < 19 * (n % Qa))
  let Bb := I.filter (fun n => 19 * (n % Qb) < Qb ∨ 18 * Qb < 19 * (n % Qb))
  let Bc := I.filter (fun n => 19 * (n % Qc) < Qc ∨ 18 * Qc < 19 * (n % Qc))
  let Bd := I.filter (fun n => 19 * (n % Qd) < Qd ∨ 18 * Qd < 19 * (n % Qd))
  have hmul_le : ∀ Q : ℕ, 19 ∣ Q → 19 * ((L_len / Q + 1) * (2 * (Q / 19))) ≤ 2 * L_len + 2 * Q := by
    intro Q h19
    have hQ19 : 19 * (Q / 19) = Q := Nat.mul_div_cancel' h19
    have hdiv : L_len / Q * Q ≤ L_len := Nat.div_mul_le_self L_len Q
    calc 19 * ((L_len / Q + 1) * (2 * (Q / 19)))
        = 2 * ((L_len / Q + 1) * (19 * (Q / 19))) := by ring
      _ = 2 * (L_len / Q * Q + Q) := by rw [hQ19]; ring
      _ ≤ 2 * L_len + 2 * Q := by omega
  have hBa : 19 * Ba.card ≤ 2 * L_len + 2 * Qa :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico L_start L_len Qa hQa h19a)) (hmul_le Qa h19a)
  have hBb : 19 * Bb.card ≤ 2 * L_len + 2 * Qb :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico L_start L_len Qb hQb h19b)) (hmul_le Qb h19b)
  have hBc : 19 * Bc.card ≤ 2 * L_len + 2 * Qc :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico L_start L_len Qc hQc h19c)) (hmul_le Qc h19c)
  have hBd : 19 * Bd.card ≤ 2 * L_len + 2 * Qd :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico L_start L_len Qd hQd h19d)) (hmul_le Qd h19d)
  have hsumQ : 2 * Qa + 2 * Qb + 2 * Qc + 2 * Qd =
      38 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) := by
    simp only [Qa, Qb, Qc, Qd]; ring
  have h11L : 11 * L_len = 11 * (17 * m - 13) * a * b * c * d := by
    simp only [L_len, K]; ring
  have hlt_tot : Ba.card + Bb.card + Bc.card + Bd.card < I.card := by
    have hIcard : I.card = L_len := by simp [I]
    omega
  have hlt_union : (Ba ∪ Bb ∪ Bc ∪ Bd).card < I.card := by
    have h1 := Finset.card_union_le (Ba ∪ Bb ∪ Bc) Bd
    have h2 := Finset.card_union_le (Ba ∪ Bb) Bc
    have h3 := Finset.card_union_le Ba Bb
    omega
  obtain ⟨n, hnI, hnNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_union
  have hn_lo : L_start ≤ n := (Finset.mem_Ico.mp hnI).1
  have hn_hi : n < L_start + L_len := (Finset.mem_Ico.mp hnI).2
  refine ⟨(n : ℝ) / (D : ℝ), by positivity, fun v hv => ?_⟩
  rw [List.mem_append] at hv
  rcases hv with hv1 | hv2
  · rw [List.mem_range'] at hv1
    obtain ⟨j, hj, rfl⟩ := hv1
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hv_lo : m ≤ m + 1 * j := by omega
    have hv_hi : m + 1 * j ≤ m + 13 := by omega
    have h1 : D ≤ 19 * n * (m + 1 * j) := by
      have hDeq : D = 19 * L_start * m := by simp only [D, L_start]; ring
      rw [hDeq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 19 hn_lo) hv_lo
    have h2 : 19 * n * (m + 1 * j) ≤ 18 * D := by
      have hU : n ≤ 18 * m * K := by
        have : L_start + L_len = 18 * m * K := by
          simp only [L_start, L_len]
          have : m + 13 + (17 * m - 13) = 18 * m := by omega
          calc (m + 13) * K + (17 * m - 13) * K = (m + 13 + (17 * m - 13)) * K := (Nat.add_mul ..).symm
            _ = 18 * m * K := by rw [this]
        omega
      have hDeq : 18 * D = 19 * (18 * m * K) * (m + 13) := by simp only [D]; ring
      rw [hDeq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 19 hU) hv_hi
    apply unitAddCircle_dist_ge_of_Icc19
    · have h1R : (D : ℝ) ≤ 19 * (n : ℝ) * ((m + 1 * j : ℕ) : ℝ) := by exact_mod_cast h1
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hDpos]; linarith
    · have h2R : 19 * (n : ℝ) * ((m + 1 * j : ℕ) : ℝ) ≤ 18 * (D : ℝ) := by exact_mod_cast h2
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hDpos (by norm_num)]; linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    rcases hv2 with rfl | rfl | rfl | rfl
    · have hnot : n ∉ Ba := fun h => hnNotBad (by simp [h])
      have hcond : Qa ≤ 19 * (n % Qa) ∧ 19 * (n % Qa) ≤ 18 * Qa := by
        simp only [Ba, Finset.mem_filter, hnI, true_and, not_or, not_lt] at hnot
        exact hnot
      have heq : (n : ℝ) / (D : ℝ) * (v : ℝ) = (n : ℝ) / (Qa : ℝ) := by
        have hQa0 : (Qa : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQa)
        have hDa : D = Qa * v := by simp only [D, Qa, K]; ring
        have hDaR : (D : ℝ) = (Qa : ℝ) * (v : ℝ) := by exact_mod_cast hDa
        field_simp [hD0, hQa0]; rw [hDaR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qa hQa hcond.1 hcond.2
    · have hnot : n ∉ Bb := fun h => hnNotBad (by simp [h])
      have hcond : Qb ≤ 19 * (n % Qb) ∧ 19 * (n % Qb) ≤ 18 * Qb := by
        simp only [Bb, Finset.mem_filter, hnI, true_and, not_or, not_lt] at hnot
        exact hnot
      have heq : (n : ℝ) / (D : ℝ) * (v : ℝ) = (n : ℝ) / (Qb : ℝ) := by
        have hQb0 : (Qb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQb)
        have hDb : D = Qb * v := by simp only [D, Qb, K]; ring
        have hDbR : (D : ℝ) = (Qb : ℝ) * (v : ℝ) := by exact_mod_cast hDb
        field_simp [hD0, hQb0]; rw [hDbR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qb hQb hcond.1 hcond.2
    · have hnot : n ∉ Bc := fun h => hnNotBad (by simp [h])
      have hcond : Qc ≤ 19 * (n % Qc) ∧ 19 * (n % Qc) ≤ 18 * Qc := by
        simp only [Bc, Finset.mem_filter, hnI, true_and, not_or, not_lt] at hnot
        exact hnot
      have heq : (n : ℝ) / (D : ℝ) * (v : ℝ) = (n : ℝ) / (Qc : ℝ) := by
        have hQc0 : (Qc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQc)
        have hDc : D = Qc * v := by simp only [D, Qc, K]; ring
        have hDcR : (D : ℝ) = (Qc : ℝ) * (v : ℝ) := by exact_mod_cast hDc
        field_simp [hD0, hQc0]; rw [hDcR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qc hQc hcond.1 hcond.2
    · have hnot : n ∉ Bd := fun h => hnNotBad (by simp [h])
      have hcond : Qd ≤ 19 * (n % Qd) ∧ 19 * (n % Qd) ≤ 18 * Qd := by
        simp only [Bd, Finset.mem_filter, hnI, true_and, not_or, not_lt] at hnot
        exact hnot
      have heq : (n : ℝ) / (D : ℝ) * (v : ℝ) = (n : ℝ) / (Qd : ℝ) := by
        have hQd0 : (Qd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQd)
        have hDd : D = Qd * v := by simp only [D, Qd, K]; ring
        have hDdR : (D : ℝ) = (Qd : ℝ) * (v : ℝ) := by exact_mod_cast hDd
        field_simp [hD0, hQd0]; rw [hDdR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qd hQd hcond.1 hcond.2

def H1 : Prop :=
  ∀ m a b c d : ℕ, 0 < m → m ≤ 60 → 0 < a → 0 < b → 0 < c → 0 < d →
    11 * (17 * m - 13) * a * b * c * d ≤
      38 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

def H2 : Prop :=
  ∀ m a b c d : ℕ, 61 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →
    11 * (17 * m - 13) * a * b * c * d ≤
      38 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

theorem main :
    H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.H4 := by
  intro hH1 hH2 m a b c d hm ha hb hc hd
  by_cases hasym :
      38 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) <
        11 * (17 * m - 13) * a * b * c * d
  · exact solve_asymptotic m a b c d hm ha hb hc hd hasym
  · have hle : 11 * (17 * m - 13) * a * b * c * d ≤
        38 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) := by omega
    by_cases hm60 : m ≤ 60
    · exact hH1 m a b c d hm hm60 ha hb hc hd hle
    · exact hH2 m a b c d (by omega) ha hb hc hd hle

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2
