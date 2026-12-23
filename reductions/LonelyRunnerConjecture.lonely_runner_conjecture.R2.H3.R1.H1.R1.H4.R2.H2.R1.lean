import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2
import Mathlib

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2
-- Credit: @Pampasgras

/-!
# Several block windows: an absolute bound for the four free speeds

Extends the counting of reduction `R2.H3.R1.H1.R1.H4.R2` (@danwahl) from the first block window
to the windows `k = 0, ..., K`, the `k`-th being `[(k + 1/19)/m, (k + 18/19)/(m + 13)]` (nonempty
while `247 k + 13 ≤ 17 m`). The grid points that are bad for a free speed are counted once over the
whole range of the windows, so each free speed costs one edge term instead of one per window. With
`K = ⌊9m/247⌋` this settles every case with `1/a + 1/b + 1/c + 1/d < 2/25`, for all `m ≥ 61`
(the bound of R2 was about `4.92/m`).

What is left has `1/a + 1/b + 1/c + 1/d ≥ 2/25`, so some free speed is at most `50`. It is split
like reduction `R2.H3.R1.H1.R1.H4.R1` (@strickvl): a bounded block with bounded speeds (`H1`), a block
from `m ≥ 1018` on (`H2`, the case `M = m + 6 ≥ 1024`, `e = m + 13` of its `H2`), and a bounded block
with a free speed at least `1024` (`H3`, a case of its `H3`).
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.lean (@danwahl)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.lean (@danwahl)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.lean (@danwahl)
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

/-- Distance at least `1/19` from `0` for any real in `[k + 1/19, k + 18/19]`. -/
private lemma unitAddCircle_dist_ge_of_shift19 (x : ℝ) (k : ℕ)
    (hlo : (k : ℝ) + 1 / 19 ≤ x) (hhi : x ≤ (k : ℝ) + 18 / 19) :
    (1 : ℝ) / 19 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  set r : ℤ := round x
  rcases le_or_gt r (k : ℤ) with hr | hr
  · have hrR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr
    have hge : (1 : ℝ) / 19 ≤ x - (r : ℝ) := by linarith
    exact le_trans hge (le_abs_self _)
  · have hr1 : (k : ℤ) + 1 ≤ r := by omega
    have hrR : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr1
    have hge : (1 : ℝ) / 19 ≤ -(x - (r : ℝ)) := by linarith
    exact le_trans hge (neg_le_abs _)

private lemma card_filter_Ico_split (p : ℕ → Prop) [DecidablePred p] {x y z : ℕ}
    (hxy : x ≤ y) (hyz : y ≤ z) :
    ((Finset.Ico x z).filter p).card =
      ((Finset.Ico x y).filter p).card + ((Finset.Ico y z).filter p).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico hxy hyz, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive x y z))]

/-- If every grid point of the block windows `0, ..., K` is bad, the bad points in the range of
those windows number at least the total window size. -/
private lemma windows_card (p : ℕ → Prop) [DecidablePred p] (m r P : ℕ) (hP : 0 < P)
    (hr : 17 * m = r + 13) :
    ∀ K : ℕ, 247 * K + 13 ≤ 17 * m →
      (∀ k ≤ K, ∀ n, (19 * k + 1) * (m + 13) * P ≤ n → n < (19 * k + 18) * m * P + 1 → p n) →
      2 * r * (K + 1) * P + 2 * (K + 1) ≤
        2 * ((Finset.Ico ((m + 13) * P) ((19 * K + 18) * m * P + 1)).filter p).card +
          247 * (K * (K + 1)) * P := by
  have hrP : 17 * m * P = r * P + 13 * P := by rw [hr]; ring
  intro K
  induction K with
  | zero =>
    intro _ hall
    have hfull : (Finset.Ico ((m + 13) * P) ((19 * 0 + 18) * m * P + 1)).filter p =
        Finset.Ico ((m + 13) * P) ((19 * 0 + 18) * m * P + 1) := by
      apply Finset.filter_true_of_mem
      intro n hn
      rw [Finset.mem_Ico] at hn
      exact hall 0 le_rfl n (by simpa using hn.1) hn.2
    have hle : (m + 13) * P ≤ (19 * 0 + 18) * m * P + 1 := by nlinarith
    have hcard := Nat.sub_add_cancel hle
    rw [hfull, Nat.card_Ico]
    nlinarith
  | succ j ih =>
    intro hK hall
    have ih' := ih (by omega) (fun k hk n h1 h2 => hall k (by omega) n h1 h2)
    have hS : (m + 13) * P ≤ (19 * j + 18) * m * P + 1 := by
      have h2 : m + 13 ≤ (19 * j + 18) * m := by nlinarith
      have h3 := Nat.mul_le_mul_right P h2
      omega
    have hmid : (19 * j + 18) * m * P + 1 ≤ (19 * (j + 1) + 1) * (m + 13) * P := by
      have h2 : (19 * j + 18) * m + 1 ≤ (19 * (j + 1) + 1) * (m + 13) := by nlinarith
      have h3 := Nat.mul_le_mul_right P h2
      have h4 : ((19 * j + 18) * m + 1) * P = (19 * j + 18) * m * P + P := by ring
      omega
    have hlast : (19 * (j + 1) + 1) * (m + 13) * P ≤ (19 * (j + 1) + 18) * m * P + 1 := by
      have h1 : 247 * (j + 1) + 13 ≤ 17 * m := hK
      have h2 : (19 * (j + 1) + 1) * (m + 13) ≤ (19 * (j + 1) + 18) * m := by nlinarith
      have h3 := Nat.mul_le_mul_right P h2
      omega
    rw [card_filter_Ico_split p hS (le_trans hmid hlast),
      card_filter_Ico_split p hmid hlast]
    have hfull : (Finset.Ico ((19 * (j + 1) + 1) * (m + 13) * P)
        ((19 * (j + 1) + 18) * m * P + 1)).filter p =
        Finset.Ico ((19 * (j + 1) + 1) * (m + 13) * P) ((19 * (j + 1) + 18) * m * P + 1) := by
      apply Finset.filter_true_of_mem
      intro n hn
      rw [Finset.mem_Ico] at hn
      exact hall (j + 1) le_rfl n hn.1 hn.2
    rw [hfull, Nat.card_Ico]
    have hcard := Nat.sub_add_cancel hlast
    nlinarith

set_option maxHeartbeats 1000000 in
private lemma solve_windows (m K a b c d : ℕ)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hK : 247 * K + 13 ≤ 17 * m)
    (hcnt : 76 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) +
        (4693 * (K * (K + 1)) + 16 * (19 * K + 17) * m) * (a * b * c * d) <
      (38 * (K + 1) * (17 * m - 13) + 208) * (a * b * c * d)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, 17 * m = r + 13 := ⟨17 * m - 13, by omega⟩
  have hr' : 17 * m - 13 = r := by omega
  rw [hr'] at hcnt
  have hrP0 : 17 * m * (a * b * c * d) = r * (a * b * c * d) + 13 * (a * b * c * d) := by
    rw [hr]; ring
  set P : ℕ := a * b * c * d with hPdef
  have hP : 0 < P := by positivity
  set D : ℕ := 19 * m * (m + 13) * P with hDdef
  have hD : 0 < D := by positivity
  set Qa : ℕ := 19 * m * (m + 13) * (b * c * d) with hQadef
  set Qb : ℕ := 19 * m * (m + 13) * (a * c * d) with hQbdef
  set Qc : ℕ := 19 * m * (m + 13) * (a * b * d) with hQcdef
  set Qd : ℕ := 19 * m * (m + 13) * (a * b * c) with hQddef
  have hQa : 0 < Qa := by positivity
  have hQb : 0 < Qb := by positivity
  have hQc : 0 < Qc := by positivity
  have hQd : 0 < Qd := by positivity
  have h19a : 19 ∣ Qa := ⟨m * (m + 13) * (b * c * d), by rw [hQadef]; ring⟩
  have h19b : 19 ∣ Qb := ⟨m * (m + 13) * (a * c * d), by rw [hQbdef]; ring⟩
  have h19c : 19 ∣ Qc := ⟨m * (m + 13) * (a * b * d), by rw [hQcdef]; ring⟩
  have h19d : 19 ∣ Qd := ⟨m * (m + 13) * (a * b * c), by rw [hQddef]; ring⟩
  have hsumQ : 2 * Qa + 2 * Qb + 2 * Qc + 2 * Qd =
      38 * m * (m + 13) * (b * c * d + a * c * d + a * b * d + a * b * c) := by
    rw [hQadef, hQbdef, hQcdef, hQddef]; ring
  have hSE : (m + 13) * P ≤ (19 * K + 18) * m * P + 1 := by
    have h2 : m + 13 ≤ (19 * K + 18) * m := by nlinarith
    have h3 := Nat.mul_le_mul_right P h2
    omega
  set S : ℕ := (m + 13) * P with hSdef
  set E : ℕ := (19 * K + 18) * m * P + 1 with hEdef
  set L : ℕ := E - S with hLdef
  have hSL : S + L = E := by omega
  have hmul_le : ∀ Q : ℕ, 19 ∣ Q → 19 * ((L / Q + 1) * (2 * (Q / 19))) ≤ 2 * L + 2 * Q := by
    intro Q h19
    have hQ19 : 19 * (Q / 19) = Q := Nat.mul_div_cancel' h19
    have hdiv : L / Q * Q ≤ L := Nat.div_mul_le_self L Q
    calc 19 * ((L / Q + 1) * (2 * (Q / 19)))
        = 2 * ((L / Q + 1) * (19 * (Q / 19))) := by ring
      _ = 2 * (L / Q * Q + Q) := by rw [hQ19]; ring
      _ ≤ 2 * L + 2 * Q := by omega
  set Ba := (Finset.Ico S (S + L)).filter (fun n => 19 * (n % Qa) < Qa ∨ 18 * Qa < 19 * (n % Qa))
    with hBa
  set Bb := (Finset.Ico S (S + L)).filter (fun n => 19 * (n % Qb) < Qb ∨ 18 * Qb < 19 * (n % Qb))
    with hBb
  set Bc := (Finset.Ico S (S + L)).filter (fun n => 19 * (n % Qc) < Qc ∨ 18 * Qc < 19 * (n % Qc))
    with hBc
  set Bd := (Finset.Ico S (S + L)).filter (fun n => 19 * (n % Qd) < Qd ∨ 18 * Qd < 19 * (n % Qd))
    with hBd
  have hcBa : 19 * Ba.card ≤ 2 * L + 2 * Qa :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico S L Qa hQa h19a)) (hmul_le Qa h19a)
  have hcBb : 19 * Bb.card ≤ 2 * L + 2 * Qb :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico S L Qb hQb h19b)) (hmul_le Qb h19b)
  have hcBc : 19 * Bc.card ≤ 2 * L + 2 * Qc :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico S L Qc hQc h19c)) (hmul_le Qc h19c)
  have hcBd : 19 * Bd.card ≤ 2 * L + 2 * Qd :=
    le_trans (Nat.mul_le_mul_left 19 (card_bad_in_Ico S L Qd hQd h19d)) (hmul_le Qd h19d)
  let bad : ℕ → Prop := fun n =>
    (19 * (n % Qa) < Qa ∨ 18 * Qa < 19 * (n % Qa)) ∨
    (19 * (n % Qb) < Qb ∨ 18 * Qb < 19 * (n % Qb)) ∨
    (19 * (n % Qc) < Qc ∨ 18 * Qc < 19 * (n % Qc)) ∨
    (19 * (n % Qd) < Qd ∨ 18 * Qd < 19 * (n % Qd))
  have key : ∃ k, k ≤ K ∧ ∃ n, (19 * k + 1) * (m + 13) * P ≤ n ∧
      n < (19 * k + 18) * m * P + 1 ∧ ¬ bad n := by
    by_contra hcon
    have hall : ∀ k ≤ K, ∀ n, (19 * k + 1) * (m + 13) * P ≤ n →
        n < (19 * k + 18) * m * P + 1 → bad n := by
      intro k hk n h1 h2
      by_contra hn
      exact hcon ⟨k, hk, n, h1, h2, hn⟩
    have hw : 2 * r * (K + 1) * P + 2 * (K + 1) ≤
        2 * ((Finset.Ico S E).filter bad).card + 247 * (K * (K + 1)) * P :=
      windows_card bad m r P hP hr K hK hall
    have hsub : (Finset.Ico S E).filter bad ⊆ Ba ∪ Bb ∪ Bc ∪ Bd := by
      intro n hn
      rw [hBa, hBb, hBc, hBd, hSL]
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      obtain ⟨hnI, hnb⟩ := hn
      rcases hnb with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hnI, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hnI, h⟩))
      · exact Or.inl (Or.inr ⟨hnI, h⟩)
      · exact Or.inr ⟨hnI, h⟩
    have hc1 := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (Ba ∪ Bb ∪ Bc) Bd
    have hu2 := Finset.card_union_le (Ba ∪ Bb) Bc
    have hu3 := Finset.card_union_le Ba Bb
    have hL : L + (m + 13) * P = (19 * K + 18) * m * P + 1 := by omega
    linarith [hw, hc1, hu1, hu2, hu3, hcBa, hcBb, hcBc, hcBd, hsumQ, hL, hcnt]
  obtain ⟨k, _, n, hn_lo, hn_hi, hgood⟩ := key
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨(n : ℝ) / (D : ℝ), by positivity, fun v hv => ?_⟩
  rw [List.mem_append] at hv
  rcases hv with hv1 | hv2
  · rw [List.mem_range'] at hv1
    obtain ⟨j, hj, rfl⟩ := hv1
    have hv_lo : m ≤ m + 1 * j := by omega
    have hv_hi : m + 1 * j ≤ m + 13 := by omega
    have h1 : (19 * k + 1) * D ≤ 19 * n * (m + 1 * j) := by
      have hDeq : (19 * k + 1) * D = 19 * ((19 * k + 1) * (m + 13) * P) * m := by
        rw [hDdef]; ring
      rw [hDeq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 19 hn_lo) hv_lo
    have h2 : 19 * n * (m + 1 * j) ≤ (19 * k + 18) * D := by
      have hU : n ≤ (19 * k + 18) * m * P := by omega
      have hDeq : (19 * k + 18) * D = 19 * ((19 * k + 18) * m * P) * (m + 13) := by
        rw [hDdef]; ring
      rw [hDeq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 19 hU) hv_hi
    have h1R : ((19 * k + 1 : ℕ) : ℝ) * (D : ℝ) ≤ 19 * (n : ℝ) * ((m + 1 * j : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2R : 19 * (n : ℝ) * ((m + 1 * j : ℕ) : ℝ) ≤ ((19 * k + 18 : ℕ) : ℝ) * (D : ℝ) := by
      exact_mod_cast h2
    push_cast at h1R h2R
    apply unitAddCircle_dist_ge_of_shift19 _ k
    · rw [div_mul_eq_mul_div, le_div_iff₀ hDpos]
      push_cast
      linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
      push_cast
      linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    simp only [bad, not_or, not_lt] at hgood
    obtain ⟨⟨ga1, ga2⟩, ⟨gb1, gb2⟩, ⟨gc1, gc2⟩, ⟨gd1, gd2⟩⟩ := hgood
    rcases hv2 with hv | hv | hv | hv
    · rw [hv]
      have heq : (n : ℝ) / (D : ℝ) * (a : ℝ) = (n : ℝ) / (Qa : ℝ) := by
        have hQ0 : (Qa : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQa)
        have hDv : D = Qa * a := by rw [hDdef, hQadef, hPdef]; ring
        have hDvR : (D : ℝ) = (Qa : ℝ) * (a : ℝ) := by exact_mod_cast hDv
        field_simp [hD0, hQ0]; rw [hDvR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qa hQa ga1 ga2
    · rw [hv]
      have heq : (n : ℝ) / (D : ℝ) * (b : ℝ) = (n : ℝ) / (Qb : ℝ) := by
        have hQ0 : (Qb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQb)
        have hDv : D = Qb * b := by rw [hDdef, hQbdef, hPdef]; ring
        have hDvR : (D : ℝ) = (Qb : ℝ) * (b : ℝ) := by exact_mod_cast hDv
        field_simp [hD0, hQ0]; rw [hDvR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qb hQb gb1 gb2
    · rw [hv]
      have heq : (n : ℝ) / (D : ℝ) * (c : ℝ) = (n : ℝ) / (Qc : ℝ) := by
        have hQ0 : (Qc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQc)
        have hDv : D = Qc * c := by rw [hDdef, hQcdef, hPdef]; ring
        have hDvR : (D : ℝ) = (Qc : ℝ) * (c : ℝ) := by exact_mod_cast hDv
        field_simp [hD0, hQ0]; rw [hDvR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qc hQc gc1 gc2
    · rw [hv]
      have heq : (n : ℝ) / (D : ℝ) * (d : ℝ) = (n : ℝ) / (Qd : ℝ) := by
        have hQ0 : (Qd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQd)
        have hDv : D = Qd * d := by rw [hDdef, hQddef, hPdef]; ring
        have hDvR : (D : ℝ) = (Qd : ℝ) * (d : ℝ) := by exact_mod_cast hDv
        field_simp [hD0, hQ0]; rw [hDvR]; ring
      rw [heq]
      exact unitAddCircle_dist_ge_of_mod19 n Qd hQd gd1 gd2

private lemma poly_ineq (m K : ℕ) (hm : 61 ≤ m) (hK1 : 247 * K ≤ 9 * m)
    (hK2 : 9 * m ≤ 247 * K + 246) :
    152 * (m * (m + 13)) + 117325 * (K * (K + 1)) + 400 * (19 * K + 17) * m + 12350 * (K + 1) ≤
      16150 * (K + 1) * m + 5200 := by
  have hm' : (61 : ℤ) ≤ m := by exact_mod_cast hm
  have h1 : (247 : ℤ) * K ≤ 9 * m := by exact_mod_cast hK1
  have h2 : (9 : ℤ) * m ≤ 247 * K + 246 := by exact_mod_cast hK2
  have hK0 : (0 : ℤ) ≤ K := Nat.cast_nonneg K
  zify
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg hK0 (sub_nonneg.mpr h1), sq_nonneg (K : ℤ)]

private lemma count_ineq (m K r σ P : ℕ) (hm : 61 ≤ m) (hr : 17 * m = r + 13)
    (hK1 : 247 * K ≤ 9 * m) (hK2 : 9 * m ≤ 247 * K + 246) (hσ : 25 * σ < 2 * P) :
    76 * m * (m + 13) * σ + (4693 * (K * (K + 1)) + 16 * (19 * K + 17) * m) * P <
      (38 * (K + 1) * r + 208) * P := by
  have hpoly := poly_ineq m K hm hK1 hK2
  have hpolyP := Nat.mul_le_mul_right P hpoly
  have hmm : 0 < 76 * m * (m + 13) := by positivity
  have hσ' := mul_lt_mul_of_pos_left hσ hmm
  have hrK : 16150 * (K + 1) * m * P = 950 * (K + 1) * r * P + 12350 * (K + 1) * P := by
    have h17 : 16150 * (K + 1) * m * P = 950 * (K + 1) * P * (17 * m) := by ring
    rw [h17, hr]; ring
  nlinarith [hpolyP, hσ', hrK]

/-- Bounded block (`61 ≤ m ≤ 1017`) and free speeds at most `1023`, with
`1/a + 1/b + 1/c + 1/d ≥ 2/25`: a finite family. -/
def H1 : Prop :=
  ∀ m a b c d : ℕ, 61 ≤ m → m ≤ 1017 → 0 < a → 0 < b → 0 < c → 0 < d →
    a ≤ 1023 → b ≤ 1023 → c ≤ 1023 → d ≤ 1023 →
    2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

/-- Block from `m ≥ 1018` on, with `1/a + 1/b + 1/c + 1/d ≥ 2/25`. -/
def H2 : Prop :=
  ∀ m a b c d : ℕ, 1018 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →
    2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

/-- Bounded block (`61 ≤ m ≤ 1017`) and some free speed at least `1024`, with
`1/a + 1/b + 1/c + 1/d ≥ 2/25`. -/
def H3 : Prop :=
  ∀ m a b c d : ℕ, 61 ≤ m → m ≤ 1017 → 0 < a → 0 < b → 0 < c → 0 < d →
    (1024 ≤ a ∨ 1024 ≤ b ∨ 1024 ≤ c ∨ 1024 ≤ d) →
    2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

theorem main : H1 → H2 → H3 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2.H2 := by
  intro h1 h2 h3 m a b c d hm ha hb hc hd _
  by_cases hsmall : 2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c)
  · by_cases hm1018 : 1018 ≤ m
    · exact h2 m a b c d hm1018 ha hb hc hd hsmall
    · by_cases hbig : 1024 ≤ a ∨ 1024 ≤ b ∨ 1024 ≤ c ∨ 1024 ≤ d
      · exact h3 m a b c d hm (by omega) ha hb hc hd hbig hsmall
      · simp only [not_or, not_le] at hbig
        exact h1 m a b c d hm (by omega) ha hb hc hd (by omega) (by omega) (by omega) (by omega)
          hsmall
  · have hσ := not_le.mp hsmall
    obtain ⟨r, hr⟩ : ∃ r, 17 * m = r + 13 := ⟨17 * m - 13, by omega⟩
    apply solve_windows m (9 * m / 247) a b c d (by omega) ha hb hc hd (by omega)
    have hr' : 17 * m - 13 = r := by omega
    rw [hr']
    exact count_ineq m (9 * m / 247) r _ _ hm hr (by omega) (by omega) hσ

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1
