import OMAStatements.S_mo_271214
import Mathlib

namespace OMA.MO271214

open OMA.S_mo_271214

open OMA.S_mo_271214

open Metric Set

theorem iter_cover {X : Type*} [MetricSpace X] (K : ℕ)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T) :
    ∀ (m : ℕ) (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ^ m ∧ Covers (r / 2 ^ m) (ball x r) T := by
  classical
  intro m
  induction m with
  | zero =>
    intro x r hr
    refine ⟨{x}, by simp, ?_⟩
    unfold Covers
    intro y hy
    exact ⟨x, Finset.mem_singleton_self x, by simpa using hy⟩
  | succ m ih =>
    intro x r hr
    obtain ⟨T, hT, hcov⟩ := ih x r hr
    have hr' : 0 < r / 2 ^ m := by positivity
    choose f hf using fun t : X => hd t (r / 2 ^ m) hr'
    refine ⟨T.biUnion f, ?_, ?_⟩
    · calc (T.biUnion f).card ≤ T.card * K :=
            Finset.card_biUnion_le_card_mul T f K (fun t _ => (hf t).1)
        _ ≤ K ^ m * K := Nat.mul_le_mul_right K hT
        _ = K ^ (m + 1) := (pow_succ K m).symm
    · unfold Covers
      intro y hy
      obtain ⟨t, ht, hyt⟩ := hcov y hy
      obtain ⟨s, hs, hys⟩ := (hf t).2 y hyt
      refine ⟨s, Finset.mem_biUnion.mpr ⟨t, ht, hs⟩, ?_⟩
      have e : r / 2 ^ (m + 1) = r / 2 ^ m / 2 := by
        rw [pow_succ, div_div]
      rw [e]
      exact hys

theorem geom_sum_le (K : ℕ) (hK : 2 ≤ K) :
    ∀ M : ℕ, ∑ j ∈ Finset.range (M + 1), K ^ j ≤ 2 * K ^ M := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 * K ^ M ≤ K ^ (M + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hK
    linarith

theorem rpow_half (K : ℕ) (hK : 0 < K) (n : ℕ) :
    ((1 / 2 : ℝ) ^ n) ^ (-Real.logb 2 (K : ℝ)) = (K : ℝ) ^ n := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  rw [Real.rpow_def_of_pos hpos, Real.log_pow, one_div, Real.log_inv, Real.logb]
  have e : (n : ℝ) * -Real.log 2 * -(Real.log K / Real.log 2) = n * Real.log K := by
    field_simp
  rw [e, Real.exp_nat_mul, Real.exp_log hK']

theorem not_countable {X : Type*} [MetricSpace X] [CompactSpace X] (K : ℕ) (hK : 2 ≤ K)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T)
    (hg : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ T : Finset X, Covers ε univ T →
        c * ε ^ (-Real.logb 2 (K : ℝ)) ≤ (T.card : ℝ))
    (hne : Nonempty X) : ¬ Countable X := by
  classical
  intro hcount
  obtain ⟨c, δ, hc, hδ, hgrow⟩ := hg
  obtain ⟨e, he⟩ := exists_surjective_nat X
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (lt_min hδ (half_pos hc))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hn0δ : (1 / 2 : ℝ) ^ n0 < δ := lt_of_lt_of_le hn0 (min_le_left _ _)
  have hn0c : (1 / 2 : ℝ) ^ n0 < c / 2 := lt_of_lt_of_le hn0 (min_le_right _ _)
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ℕ => ball (e i) ((1 / 2 : ℝ) ^ (i + n0))) (fun i => isOpen_ball) (by
      intro x _
      obtain ⟨i, rfl⟩ := he x
      exact mem_iUnion.mpr ⟨i, mem_ball_self (by positivity)⟩)
  obtain ⟨M, hIM⟩ : ∃ M : ℕ, ∀ i ∈ I, i ≤ M :=
    ⟨I.sup id, fun i hi => Finset.le_sup (f := id) hi⟩
  have key := iter_cover K hd
  choose f hf using fun i : ℕ => key (M - i) (e i) ((1 / 2 : ℝ) ^ (i + n0)) (by positivity)
  have hcov : Covers ((1 / 2 : ℝ) ^ (n0 + M)) univ (I.biUnion f) := by
    unfold Covers
    intro x _
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI (mem_univ x))
    obtain ⟨t, ht, hxt⟩ := (hf i).2 x hxi
    refine ⟨t, Finset.mem_biUnion.mpr ⟨i, hi, ht⟩, ?_⟩
    have e1 : (1 / 2 : ℝ) ^ (i + n0) / 2 ^ (M - i) = (1 / 2 : ℝ) ^ (n0 + M) := by
      have hiM := hIM i hi
      have h3 : n0 + M = (i + n0) + (M - i) := by omega
      have h4 : (1 / 2 : ℝ) ^ (M - i) = 1 / 2 ^ (M - i) := by rw [one_div_pow]
      rw [h3, pow_add (1 / 2 : ℝ) (i + n0) (M - i), h4, mul_one_div]
    rw [← e1]
    exact hxt
  have hcard : (I.biUnion f).card ≤ 2 * K ^ M := by
    calc (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ I, K ^ (M - i) := Finset.sum_le_sum (fun i _ => (hf i).1)
      _ ≤ ∑ i ∈ Finset.range (M + 1), K ^ (M - i) := by
          apply Finset.sum_le_sum_of_subset
          intro i hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hIM i hi))
      _ = ∑ j ∈ Finset.range (M + 1), K ^ j := Finset.sum_flip (fun j => K ^ j)
      _ ≤ 2 * K ^ M := geom_sum_le K hK M
  have hε : (1 / 2 : ℝ) ^ (n0 + M) < δ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n0 M)) hn0δ
  have h1 := hgrow ((1 / 2 : ℝ) ^ (n0 + M)) (by positivity) hε (I.biUnion f) hcov
  rw [rpow_half K (by omega) (n0 + M)] at h1
  have h2 : ((I.biUnion f).card : ℝ) ≤ 2 * (K : ℝ) ^ M := by exact_mod_cast hcard
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKM : (0 : ℝ) < (K : ℝ) ^ M := pow_pos hK0 M
  have h3 : c * (K : ℝ) ^ n0 ≤ 2 := by
    have h30 : c * (K : ℝ) ^ n0 * (K : ℝ) ^ M ≤ 2 * (K : ℝ) ^ M := by
      calc c * (K : ℝ) ^ n0 * (K : ℝ) ^ M = c * (K : ℝ) ^ (n0 + M) := by rw [pow_add]; ring
        _ ≤ ((I.biUnion f).card : ℝ) := h1
        _ ≤ 2 * (K : ℝ) ^ M := h2
    exact le_of_mul_le_mul_right h30 hKM
  have h4 : (2 : ℝ) ^ n0 ≤ (K : ℝ) ^ n0 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hK) n0
  have h5 : c * (2 : ℝ) ^ n0 ≤ 2 := le_trans (mul_le_mul_of_nonneg_left h4 hc.le) h3
  have h6 : (1 / 2 : ℝ) ^ n0 * (2 : ℝ) ^ n0 = 1 := by
    rw [← mul_pow]
    norm_num
  have h7 : (1 / 2 : ℝ) ^ n0 * (2 : ℝ) ^ n0 < c / 2 * (2 : ℝ) ^ n0 :=
    mul_lt_mul_of_pos_right hn0c (by positivity)
  linarith

theorem main' : ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (K : ℕ), 0 < K →
    (∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T) →
    (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ T : Finset X, Covers ε univ T →
        c * ε ^ (-Real.logb 2 (K : ℝ)) ≤ (T.card : ℝ)) →
    Cardinal.mk X = if K = 1 then 1 else Cardinal.continuum := by
  intro X _ _ K hK hd hg
  have hne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    obtain ⟨c, δ, hc, hδ, hgrow⟩ := hg
    have hcv : Covers (δ / 2) (univ : Set X) ∅ := by
      unfold Covers
      intro x _
      exact isEmptyElim x
    have h1 := hgrow (δ / 2) (by positivity) (by linarith) ∅ hcv
    have h2 : 0 < c * (δ / 2) ^ (-Real.logb 2 (K : ℝ)) :=
      mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
    have h3 : ((∅ : Finset X).card : ℝ) = 0 := by simp
    rw [h3] at h1
    linarith
  by_cases hK1 : K = 1
  · subst hK1
    rw [if_pos rfl, Cardinal.eq_one_iff_unique]
    refine ⟨⟨?_⟩, hne⟩
    intro x y
    by_contra hxy
    obtain ⟨r, hr, hyr⟩ : ∃ r : ℝ, 0 < r ∧ dist y x < r :=
      ⟨dist y x + 1, by positivity, by linarith⟩
    have step : ∀ n : ℕ, ∃ t : X, x ∈ ball t (r / 2 ^ n) ∧ y ∈ ball t (r / 2 ^ n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨x, ?_, ?_⟩
        · rw [pow_zero, div_one]
          exact mem_ball_self hr
        · rw [pow_zero, div_one]
          exact mem_ball.mpr hyr
      | succ n ih =>
        obtain ⟨t, hxt, hyt⟩ := ih
        obtain ⟨T, hT, hcov⟩ := hd t (r / 2 ^ n) (by positivity)
        obtain ⟨a, ha, hxa⟩ := hcov x hxt
        obtain ⟨b, hb, hyb⟩ := hcov y hyt
        have hab : a = b := Finset.card_le_one.mp hT a ha b hb
        subst hab
        refine ⟨a, ?_, ?_⟩
        · rw [pow_succ, ← div_div]
          exact hxa
        · rw [pow_succ, ← div_div]
          exact hyb
    have hdpos : 0 < dist x y := dist_pos.mpr hxy
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (div_pos hdpos (by positivity : (0 : ℝ) < 2 * r)) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨t, hxt, hyt⟩ := step n
    rw [mem_ball] at hxt hyt
    have h1 : dist x y ≤ dist x t + dist y t := dist_triangle_right x y t
    have h2 : r / 2 ^ n = r * (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [h2] at hxt hyt
    have h3 : (1 / 2 : ℝ) ^ n * (2 * r) < dist x y := (lt_div_iff₀ (by positivity)).mp hn
    linarith
  · rw [if_neg hK1]
    have hK2 : 2 ≤ K := by omega
    have hnc := not_countable K hK2 hd hg hne
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have e := PolishSpace.measurableEquivNatBoolOfNotCountable hnc
    have h1 := Cardinal.mk_congr_lift e.toEquiv
    rw [Cardinal.lift_uzero] at h1
    have h2 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
      rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
    rw [h1, h2, Cardinal.lift_continuum]

end OMA.MO271214

theorem OMA.solution : type_of% @OMA.S_mo_271214.main := by
  exact OMA.MO271214.main'
