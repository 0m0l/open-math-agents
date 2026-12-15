/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @0jz (upstream commit d803091d6e26789c459eafb3da7a95814485a495).
Proof from @bufoproover (PR #196544, commit 70368a6db1fb17afa28717322311a86cb9c3cdcb).
Source: https://github.com/bufoproover/open-math-agents/blob/70368a6db1fb17afa28717322311a86cb9c3cdcb/proofs/mo-423784.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_423784

open Set Filter
open scoped Classical Topology

namespace TwoLayers

inductive Point : Type where
  | upper (x : ℝ)
  | lower (x : ℝ) (n : ℕ)

noncomputable def fee (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma fee_pos (n : ℕ) : 0 < fee n := by
  unfold fee
  positivity

lemma fee_small {r : ℝ} (hr : 0 < r) : ∃ n, fee n < r := exists_nat_one_div_lt hr

noncomputable def gap (x y : ℝ) (a : ℝ) : ℝ := if x = y then a else 1

noncomputable def d : Point → Point → ℝ
  | .upper x, .upper y => gap x y 0
  | .upper x, .lower y n => gap x y (fee n)
  | .lower x n, .upper y => gap y x (fee n)
  | .lower x n, .lower y m => if x = y then (if n = m then 0 else 1) else dist y x

lemma d_symm (p q : Point) : d p q = d q p := by
  cases p <;> cases q <;> simp [d, gap, eq_comm, dist_comm]

lemma d_nonneg (p q : Point) : 0 ≤ d p q := by
  cases p <;> cases q <;> simp only [d, gap] <;> split
  all_goals first | exact (fee_pos _).le | exact dist_nonneg | exact le_rfl | exact zero_le_one | (split <;> norm_num)

lemma d_zero (p q : Point) : d p q = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [d, gap] <;>
    split <;> simp_all [dist_eq_zero, eq_comm, (fee_pos _).ne]

def ball (p : Point) (r : ℝ) : Set Point := OMA.S_mo_423784.Ball d p r

instance space : TopologicalSpace Point where
  IsOpen U := ∀ p ∈ U, ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U
  isOpen_univ := fun _ _ => ⟨1, one_pos, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV p hp
    obtain ⟨r, hr, h₁⟩ := hU p hp.1
    obtain ⟨s, hs, h₂⟩ := hV p hp.2
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro q hq
    have h : d p q < min r s := hq
    exact ⟨h₁ ((lt_min_iff.mp h).1), h₂ ((lt_min_iff.mp h).2)⟩
  isOpen_sUnion := by
    rintro S h p ⟨U, hU, hp⟩
    obtain ⟨r, hr, hsub⟩ := h U hU p hp
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hU)⟩

lemma open_iff_ball (U : Set Point) :
    IsOpen U ↔ ∀ p ∈ U, ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U := Iff.rfl

@[simp] lemma mem_ball {p q : Point} {r : ℝ} : q ∈ ball p r ↔ d p q < r := Iff.rfl

def punct (x : ℝ) (r : ℝ) : Set ℝ := Metric.ball x r \ {x}

def lane (S : Set ℝ) : Set Point := {p | ∃ y ∈ S, ∃ n, p = Point.lower y n}

def tail (x : ℝ) (r : ℝ) : Set Point := {p | ∃ n, fee n < r ∧ p = Point.lower x n}

@[simp] lemma lower_lane (x : ℝ) (n : ℕ) (S : Set ℝ) : Point.lower x n ∈ lane S ↔ x ∈ S := by
  simp [lane]

@[simp] lemma upper_lane (x : ℝ) (S : Set ℝ) : Point.upper x ∉ lane S := by
  simp [lane]

lemma lane_mono {S T : Set ℝ} (h : S ⊆ T) : lane S ⊆ lane T := by
  rintro _ ⟨y, hy, n, rfl⟩
  exact ⟨y, h hy, n, rfl⟩

lemma lower_ball (x : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) (h₂ : r ≤ fee n) :
    ball (.lower x n) r = {Point.lower x n} ∪ lane (punct x r) := by
  ext p
  cases p with
  | upper y =>
    by_cases h : y = x <;> simp [d, gap, h, not_lt_of_ge h₁, not_lt_of_ge h₂]
  | lower y m =>
    by_cases h : y = x
    · subst y
      by_cases e : n = m
      · subst m
        simp [d, hr, punct]
      · simp [d, e, Ne.symm e, punct, not_lt_of_ge h₁]
    · simp [d, h, Ne.symm h, punct, Metric.mem_ball]

lemma upper_ball (x : ℝ) {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) :
    ball (.upper x) r = {Point.upper x} ∪ tail x r := by
  ext p
  cases p with
  | upper y =>
    by_cases h : x = y
    · subst y
      simp [d, gap, hr]
    · simp [d, gap, h, Ne.symm h, tail, not_lt_of_ge h₁]
  | lower y m =>
    by_cases h : x = y
    · subst y
      simp [d, gap, tail, and_comm]
    · simp [d, gap, h, Ne.symm h, tail, not_lt_of_ge h₁]

lemma punct_mono (x : ℝ) {r s : ℝ} (h : r ≤ s) : punct x r ⊆ punct x s :=
  fun _ hy => ⟨Metric.ball_subset_ball h hy.1, hy.2⟩

lemma punct_open (x : ℝ) (r : ℝ) : IsOpen (punct x r) := by
  change IsOpen (Metric.ball x r ∩ {x}ᶜ)
  exact (Metric.isOpen_ball : IsOpen (Metric.ball x r)).inter isClosed_singleton.isOpen_compl

lemma lower_local {U : Set Point} {x : ℝ} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hp : Point.lower x n ∈ U) (hU : lane (punct x r) ⊆ U) :
    ∃ s : ℝ, 0 < s ∧ ball (.lower x n) s ⊆ U := by
  let s := min (min r 1) (fee n)
  have hs : 0 < s := lt_min (lt_min hr one_pos) (fee_pos n)
  have hsr : s ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hs₁ : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨s, hs, ?_⟩
  rw [lower_ball x n hs hs₁ (min_le_right _ _)]
  exact union_subset (singleton_subset_iff.mpr hp) ((lane_mono (punct_mono x hsr)).trans hU)

lemma lane_open {S : Set ℝ} (hS : IsOpen S) : IsOpen (lane S) := by
  apply (open_iff_ball _).mpr
  rintro p ⟨x, hx, n, rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hS x hx
  exact lower_local hr (by simpa using hx) (lane_mono fun _ hy => hsub hy.1)

def basic : Point → ℝ → Set Point
  | .lower x n, r => {Point.lower x n} ∪ lane (punct x r)
  | .upper x, r => ({Point.upper x} ∪ tail x r) ∪ lane (punct x r)

lemma mem_basic (p : Point) (r : ℝ) : p ∈ basic p r := by
  cases p <;> simp [basic]

lemma basic_mono (p : Point) {r s : ℝ} (h : r ≤ s) : basic p r ⊆ basic p s := by
  cases p with
  | lower x n => exact union_subset_union (Subset.rfl) (lane_mono (punct_mono x h))
  | upper x =>
    refine union_subset_union (union_subset_union (Subset.rfl) ?_) (lane_mono (punct_mono x h))
    rintro q ⟨n, hn, hq⟩
    exact ⟨n, hn.trans_le h, hq⟩

lemma basic_open (p : Point) {r : ℝ} (hr : 0 < r) : IsOpen (basic p r) := by
  apply (open_iff_ball _).mpr
  cases p with
  | lower x n =>
    rintro q (hq | hq)
    · have eq : q = Point.lower x n := hq
      subst q
      exact lower_local hr (mem_basic _ _) subset_union_right
    · obtain ⟨s, hs, hsub⟩ := (open_iff_ball _).mp (lane_open (punct_open x r)) q hq
      exact ⟨s, hs, hsub.trans subset_union_right⟩
  | upper x =>
    rintro q ((hq | ⟨n, hn, rfl⟩) | hq)
    · have eq : q = Point.upper x := hq
      subst q
      let s := min r 1
      have hs : 0 < s := lt_min hr one_pos
      refine ⟨s, hs, ?_⟩
      rw [upper_ball x hs (min_le_right _ _)]
      exact (show {Point.upper x} ∪ tail x s ⊆ basic (.upper x) s from subset_union_left).trans
        (basic_mono _ (min_le_left _ _))
    · exact lower_local hr (Or.inl (Or.inr ⟨n, hn, rfl⟩)) subset_union_right
    · obtain ⟨s, hs, hsub⟩ := (open_iff_ball _).mp (lane_open (punct_open x r)) q hq
      exact ⟨s, hs, hsub.trans subset_union_right⟩

lemma lower_has_lane {U : Set Point} (hU : IsOpen U) {x : ℝ} {n : ℕ}
    (hp : Point.lower x n ∈ U) : ∃ r : ℝ, 0 < r ∧ lane (punct x r) ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := (open_iff_ball U).mp hU _ hp
  refine ⟨r, hr, ?_⟩
  rintro q ⟨y, ⟨hy, hne⟩, m, rfl⟩
  have h : y ≠ x := hne
  apply hsub
  simpa [d, Ne.symm h] using hy

lemma basic_cofinal {U : Set Point} (hU : IsOpen U) {p : Point} (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ basic p r ⊆ U := by
  cases p with
  | lower x n =>
    obtain ⟨r, hr, hs⟩ := lower_has_lane hU hp
    exact ⟨r, hr, union_subset (singleton_subset_iff.mpr hp) hs⟩
  | upper x =>
    obtain ⟨r, hr, hsub⟩ := (open_iff_ball U).mp hU _ hp
    have h (k : ℕ) (hk : fee k < r) : Point.lower x k ∈ U := by
      apply hsub
      simpa [d, gap] using hk
    obtain ⟨n, hn⟩ := fee_small hr
    obtain ⟨s, hs, hnear⟩ := lower_has_lane hU (h n hn)
    refine ⟨min r s, lt_min hr hs, ?_⟩
    apply union_subset
    · apply union_subset (singleton_subset_iff.mpr hp)
      rintro q ⟨k, hk, rfl⟩
      exact h k (hk.trans_le (min_le_left _ _))
    · exact (lane_mono (punct_mono x (min_le_right _ _))).trans hnear

instance firstCountable : FirstCountableTopology Point where
  nhds_generated_countable p := by
    have h : (𝓝 p).HasBasis (fun _ : ℕ => True) (fun n => basic p (fee n)) := by
      constructor
      intro U
      constructor
      · intro hU
        obtain ⟨V, hVU, hV, hp⟩ := mem_nhds_iff.mp hU
        obtain ⟨r, hr, hs⟩ := basic_cofinal hV hp
        obtain ⟨n, hn⟩ := fee_small hr
        exact ⟨n, trivial, (basic_mono p hn.le).trans (hs.trans hVU)⟩
      · rintro ⟨n, _, hn⟩
        exact mem_of_superset ((basic_open p (fee_pos n)).mem_nhds (mem_basic p _)) hn
    exact h.isCountablyGenerated

lemma symmetrizable : OMA.S_mo_423784.Symmetrizable (X := Point) :=
  ⟨d, ⟨d_nonneg, d_zero, d_symm⟩, open_iff_ball⟩

def marks : Set Point := range Point.upper

lemma marks_closed : IsClosed marks := by
  have h : marksᶜ = lane (univ : Set ℝ) := by
    ext p
    cases p <;> simp [marks]
  exact isOpen_compl_iff.mp (h ▸ lane_open isOpen_univ)

def test (x : ℝ) : Point := .lower x 0

lemma test_open {U : Set Point} (hU : IsOpen U) : IsOpen (test ⁻¹' U) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨r, hr, hsub⟩ := lower_has_lane hU (show Point.lower x 0 ∈ U from hx)
  refine ⟨r, hr, ?_⟩
  intro y hy
  by_cases e : y = x
  · simpa [e] using hx
  · exact hsub ((lower_lane _ _ _).mpr ⟨hy, e⟩)

lemma test_dense {U : Set Point} (hU : IsOpen U) (hM : marks ⊆ U) : Dense (test ⁻¹' U) := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨s, hs, hsub⟩ := basic_cofinal hU (hM (mem_range_self x))
  let a := min r s / 2
  have ha : 0 < a := half_pos (lt_min hr hs)
  have har : a < r := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_left _ _)
  have has : a < s := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_right _ _)
  have dist_eq : dist (x + a) x = a := by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ha]
  refine ⟨x + a, ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_eq] using har
  · apply hsub
    apply Or.inr
    apply (lower_lane _ _ _).mpr
    exact ⟨by simpa [Metric.mem_ball, dist_eq] using has, by change x + a ≠ x; linarith⟩

lemma marks_not_gdelta : ¬ IsGδ marks := by
  intro h
  obtain ⟨U, hU, hEq⟩ := h.eq_iInter_nat
  have hM (n : ℕ) : marks ⊆ U n := hEq ▸ iInter_subset U n
  have hDense := dense_iInter_of_isOpen_nat (fun n => test_open (hU n)) (fun n => test_dense (hU n) (hM n))
  obtain ⟨x, hx⟩ := hDense.nonempty
  have hxM : test x ∈ marks := by
    rw [hEq]
    exact mem_iInter.mpr (fun n => (mem_iInter.mp hx n : x ∈ test ⁻¹' U n))
  obtain ⟨a, ha⟩ := hxM
  exact Point.noConfusion ha

end TwoLayers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423784.main) := by
  intro h
  exact TwoLayers.marks_not_gdelta (h.1 TwoLayers.Point TwoLayers.space TwoLayers.firstCountable TwoLayers.symmetrizable TwoLayers.marks TwoLayers.marks_closed)
