import OMAStatements.S_mo_279733
import Mathlib

-- Problem: Local upper estimates for Neumann heat kernels
-- Upstream: formal-conjectures statements/mo-279733.lean:0 (declaration OMA.S_mo_279733.main)
-- Credit: @meishijin10086
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO279733

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace

noncomputable section

abbrev Point := OMA.S_mo_279733.Point
abbrev L2 (D : Set Point) := OMA.S_mo_279733.L2 D
abbrev dx (D : Set Point) : Measure Point := volume.restrict D

/-! ### Stage 1: Dense connected spherical-slit domain in R^3 and room cutoffs -/

def pInf : Point := EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)

def roomCenter (k : ℕ) : Point :=
  EuclideanSpace.single (0 : Fin 3) (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))

def roomRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 4)

def roomPole (k : ℕ) : Point :=
  roomCenter k + EuclideanSpace.single (2 : Fin 3) (roomRadius k)

def windowRadius (k : ℕ) : ℝ := (roomRadius k) ^ 6

def roomWall (k : ℕ) : Set Point :=
  Metric.sphere (roomCenter k) (roomRadius k) \ Metric.ball (roomPole k) (windowRadius k)

def slitWall : Set Point := {pInf} ∪ ⋃ k : ℕ, roomWall k

def slitDomain : Set Point := slitWallᶜ

lemma roomRadius_pos (k : ℕ) : 0 < roomRadius k := by
  unfold roomRadius; positivity

lemma roomRadius_le (k : ℕ) : roomRadius k ≤ 1 / 16 := by
  unfold roomRadius
  have h : (1 / 2 : ℝ) ^ (k + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]

lemma windowRadius_pos (k : ℕ) : 0 < windowRadius k := by
  unfold windowRadius; exact pow_pos (roomRadius_pos k) 6

lemma windowRadius_le_quarter (k : ℕ) : 2 * windowRadius k ≤ roomRadius k / 4 := by
  unfold windowRadius
  have hr := roomRadius_pos k
  have hle := roomRadius_le k
  have h5 : (roomRadius k) ^ 5 ≤ (1 / 16 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hr.le hle 5
  have h6 : (roomRadius k) ^ 6 = (roomRadius k) ^ 5 * roomRadius k := by ring
  rw [h6]
  nlinarith [show (1 / 16 : ℝ) ^ 5 < 1 / 8 by norm_num]

lemma roomCenter_coord0 (k : ℕ) : (roomCenter k) 0 = 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) := by
  simp [roomCenter]

lemma roomCenter_coord1 (k : ℕ) : (roomCenter k) 1 = 0 := by
  simp [roomCenter]

lemma roomCenter_coord2 (k : ℕ) : (roomCenter k) 2 = 0 := by
  simp [roomCenter]

lemma pInf_coord0 : pInf 0 = 1 / 2 := by simp [pInf]
lemma pInf_coord1 : pInf 1 = 0 := by simp [pInf]
lemma pInf_coord2 : pInf 2 = 0 := by simp [pInf]

lemma norm_roomCenter_sub_pInf (k : ℕ) :
    ‖roomCenter k - pInf‖ = (1 / 2 : ℝ) ^ (k + 1) := by
  have hsub : roomCenter k - pInf = EuclideanSpace.single (0 : Fin 3) ((1 / 2 : ℝ) ^ (k + 1)) := by
    ext i
    fin_cases i <;> simp [roomCenter, pInf]
  rw [hsub, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma dist_roomCenter_lt_of_ne {j k : ℕ} (hjk : j < k) :
    2 * roomRadius j + 2 * roomRadius k < |(roomCenter j) 0 - (roomCenter k) 0| := by
  rw [roomCenter_coord0, roomCenter_coord0]
  unfold roomRadius
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow2 : (1 / 2 : ℝ) ^ (k + 4) ≤ (1 / 2 : ℝ) ^ (j + 5) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have h1 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by ring
  have h2 : (1 / 2 : ℝ) ^ (j + 2) = (1 / 2 : ℝ) ^ j / 4 := by ring
  have h4 : (1 / 2 : ℝ) ^ (j + 4) = (1 / 2 : ℝ) ^ j / 16 := by ring
  have h5 : (1 / 2 : ℝ) ^ (j + 5) = (1 / 2 : ℝ) ^ j / 32 := by ring
  have hdiff : 0 ≤ (1 / 2 + (1 / 2 : ℝ) ^ (j + 1)) - (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) := by
    linarith
  rw [abs_of_nonneg hdiff]
  linarith

lemma abs_coord_le_norm (v : Point) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma roomClosedBall_disjoint {j k : ℕ} (hne : j ≠ k) :
    Disjoint (Metric.closedBall (roomCenter j) (2 * roomRadius j))
      (Metric.closedBall (roomCenter k) (2 * roomRadius k)) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  have h1 : |x 0 - (roomCenter j) 0| ≤ 2 * roomRadius j := by
    have := abs_coord_le_norm (x - roomCenter j) 0
    simpa [dist_eq_norm] using this.trans (Metric.mem_closedBall.mp hxj)
  have h2 : |x 0 - (roomCenter k) 0| ≤ 2 * roomRadius k := by
    have := abs_coord_le_norm (x - roomCenter k) 0
    simpa [dist_eq_norm] using this.trans (Metric.mem_closedBall.mp hxk)
  have htri : |(roomCenter j) 0 - (roomCenter k) 0| ≤ 2 * roomRadius j + 2 * roomRadius k := by
    calc |(roomCenter j) 0 - (roomCenter k) 0|
        = |((roomCenter j) 0 - x 0) + (x 0 - (roomCenter k) 0)| := by ring_nf
      _ ≤ |(roomCenter j) 0 - x 0| + |x 0 - (roomCenter k) 0| := abs_add_le _ _
      _ = |x 0 - (roomCenter j) 0| + |x 0 - (roomCenter k) 0| := by rw [abs_sub_comm]
      _ ≤ 2 * roomRadius j + 2 * roomRadius k := add_le_add h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [dist_roomCenter_lt_of_ne hlt]
  · rw [abs_sub_comm] at htri
    linarith [dist_roomCenter_lt_of_ne hgt]

lemma roomClosedBall_subset_ball2 (k : ℕ) :
    Metric.closedBall (roomCenter k) (2 * roomRadius k) ⊆ Metric.ball (0 : Point) 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hc : ‖roomCenter k‖ = 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) := by
    rw [roomCenter, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.succ_pos k)
  have hdist : ‖x - roomCenter k‖ ≤ 2 * roomRadius k := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have htri : ‖x‖ ≤ ‖x - roomCenter k‖ + ‖roomCenter k‖ := by
    simpa using norm_add_le (x - roomCenter k) (roomCenter k)
  linarith [roomRadius_le k]

lemma roomPole_dist_center (k : ℕ) : dist (roomPole k) (roomCenter k) = roomRadius k := by
  rw [dist_eq_norm, roomPole, add_sub_cancel_left, EuclideanSpace.norm_single,
    Real.norm_eq_abs, abs_of_pos (roomRadius_pos k)]

lemma windowBall_subset_roomClosedBall (k : ℕ) :
    Metric.ball (roomPole k) (2 * windowRadius k) ⊆
      Metric.closedBall (roomCenter k) (2 * roomRadius k) := by
  intro x hx
  rw [Metric.mem_closedBall]
  have h1 : dist x (roomPole k) < 2 * windowRadius k := Metric.mem_ball.mp hx
  have h2 := dist_triangle x (roomPole k) (roomCenter k)
  rw [roomPole_dist_center] at h2
  linarith [windowRadius_le_quarter k, roomRadius_pos k]

lemma pInf_notMem_roomClosedBall (k : ℕ) :
    pInf ∉ Metric.closedBall (roomCenter k) (2 * roomRadius k) := by
  intro h
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_roomCenter_sub_pInf] at h
  unfold roomRadius at h
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have h1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by ring
  have h4 : (1 / 2 : ℝ) ^ (k + 4) = (1 / 2 : ℝ) ^ k / 16 := by ring
  linarith

lemma roomWall_subset_closedBall (k : ℕ) :
    roomWall k ⊆ Metric.closedBall (roomCenter k) (2 * roomRadius k) := by
  intro x hx
  rw [Metric.mem_closedBall]
  have hs : dist x (roomCenter k) = roomRadius k := Metric.mem_sphere.mp hx.1
  linarith [roomRadius_pos k]

lemma roomBall_subset_slitDomain (k : ℕ) :
    Metric.ball (roomCenter k) (roomRadius k) ⊆ slitDomain := by
  intro x hx hmem
  rcases hmem with rfl | hU
  · exact pInf_notMem_roomClosedBall k (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [roomRadius_pos k]) hx))
  · rw [Set.mem_iUnion] at hU
    rcases hU with ⟨j, hj⟩
    by_cases hjk : j = k
    · subst hjk
      have h1 : dist x (roomCenter j) < roomRadius j := Metric.mem_ball.mp hx
      have h2 : dist x (roomCenter j) = roomRadius j := Metric.mem_sphere.mp hj.1
      linarith
    · exact Set.disjoint_left.mp (roomClosedBall_disjoint hjk)
        (roomWall_subset_closedBall j hj)
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [roomRadius_pos k]) hx))

lemma windowBall_subset_slitDomain (k : ℕ) :
    Metric.ball (roomPole k) (windowRadius k) ⊆ slitDomain := by
  intro x hx hmem
  have hsub : x ∈ Metric.closedBall (roomCenter k) (2 * roomRadius k) :=
    windowBall_subset_roomClosedBall k (Metric.ball_subset_ball (by linarith [windowRadius_pos k]) hx)
  rcases hmem with rfl | hU
  · exact pInf_notMem_roomClosedBall k hsub
  · rw [Set.mem_iUnion] at hU
    rcases hU with ⟨j, hj⟩
    by_cases hjk : j = k
    · subst hjk; exact hj.2 hx
    · exact Set.disjoint_left.mp (roomClosedBall_disjoint hjk)
        (roomWall_subset_closedBall j hj) hsub

lemma isOpen_slitDomain : IsOpen slitDomain := by
  rw [Metric.isOpen_iff]
  intro x hx
  have hxne : x ≠ pInf := fun h => hx (Or.inl h)
  have hδ : 0 < dist x pInf / 2 := by positivity [dist_pos.mpr hxne]
  have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k)
        atTop (𝓝 ((1 / 2 : ℝ) * 0 + (1 / 16 : ℝ) * 0)) :=
      (h1.const_mul _).add (h1.const_mul _)
    rw [mul_zero, mul_zero, add_zero] at h2
    refine h2.congr fun k => ?_
    ring
  obtain ⟨K, hK⟩ := (tendsto_order.mp htend).2 (dist x pInf / 2) hδ |>.exists_forall_of_atTop
  have hfin_closed : IsClosed ({pInf} ∪ ⋃ k ∈ Finset.range K, roomWall k) := by
    refine isClosed_singleton.union (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun k _ => ?_)
    exact Metric.isClosed_sphere.sdiff Metric.isOpen_ball
  have hx_not_fin : x ∉ ({pInf} ∪ ⋃ k ∈ Finset.range K, roomWall k) := by
    intro hmem
    rcases hmem with rfl | hU
    · exact hxne rfl
    · rw [Set.mem_iUnion₂] at hU
      rcases hU with ⟨k, _, hk⟩
      exact hx (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hfin_closed.isOpen_compl x hx_not_fin
  refine ⟨min ε (dist x pInf / 2), lt_min hε_pos hδ, fun y hy hwy => ?_⟩
  have hy1 : y ∈ Metric.ball x ε := Metric.ball_subset_ball (min_le_left _ _) hy
  have hy2 : dist y x < dist x pInf / 2 := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hy)
  rcases hwy with rfl | hU
  · exact hε_sub hy1 (Or.inl rfl)
  · rw [Set.mem_iUnion] at hU
    rcases hU with ⟨k, hk⟩
    by_cases hlt : k < K
    · exact hε_sub hy1 (Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hlt, hk⟩))
    · push_neg at hlt
      have hdist_y : dist y pInf < dist x pInf / 2 := by
        have h1 := dist_triangle y (roomCenter k) pInf
        have h2 : dist y (roomCenter k) = roomRadius k := Metric.mem_sphere.mp hk.1
        have h3 : dist (roomCenter k) pInf = (1 / 2 : ℝ) ^ (k + 1) := by
          rw [dist_eq_norm, norm_roomCenter_sub_pInf]
        have h4 := hK k hlt
        unfold roomRadius at h2
        linarith
      have htri := dist_triangle x y pInf
      rw [dist_comm y x] at hy2
      linarith

lemma volume_slitWall : volume slitWall = 0 := by
  unfold slitWall
  refine measure_union_null (measure_singleton pInf) (measure_iUnion_null fun k => ?_)
  exact measure_mono_null Set.sdiff_subset (Measure.addHaar_sphere volume (roomCenter k) (roomRadius k))

lemma dense_slitDomain : Dense slitDomain := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hsub : U ⊆ slitWall := by
    intro x hx
    by_contra hnot
    exact Set.eq_empty_iff_forall_notMem.mp hEmpty x ⟨hx, hnot⟩
  have hpos : 0 < volume U := hU.measure_pos volume hUne
  have hzero : volume U = 0 := measure_mono_null hsub volume_slitWall
  exact hpos.ne' hzero

lemma slitWall_coord2_abs_le {y : Point} (hy : y ∈ slitWall) : |y 2| ≤ 1 / 16 := by
  rcases hy with rfl | hU
  · simp [pInf_coord2]
  · rw [Set.mem_iUnion] at hU
    rcases hU with ⟨k, hk⟩
    have h1 : |y 2 - (roomCenter k) 2| ≤ ‖y - roomCenter k‖ := by
      simpa using abs_coord_le_norm (y - roomCenter k) 2
    rw [roomCenter_coord2, sub_zero, ← dist_eq_norm, Metric.mem_sphere.mp hk.1] at h1
    exact h1.trans (roomRadius_le k)

lemma slitWall_coord0_ge {y : Point} (hy : y ∈ slitWall) : 7 / 16 ≤ y 0 := by
  rcases hy with rfl | hU
  · rw [pInf_coord0]; norm_num
  · rw [Set.mem_iUnion] at hU
    rcases hU with ⟨k, hk⟩
    have h1 : |y 0 - (roomCenter k) 0| ≤ ‖y - roomCenter k‖ := by
      simpa using abs_coord_le_norm (y - roomCenter k) 0
    rw [← dist_eq_norm, Metric.mem_sphere.mp hk.1] at h1
    have h2 : (roomCenter k) 0 - roomRadius k ≤ y 0 := by
      linarith [(abs_le.mp h1).1]
    rw [roomCenter_coord0] at h2
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [roomRadius_le k]

lemma seg_joinedIn {a b : Point} (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (1 - t) • a + t • b ∈ slitDomain) : JoinedIn slitDomain a b := by
  refine ⟨⟨⟨fun t : unitInterval => (1 - (t : ℝ)) • a + (t : ℝ) • b, ?_⟩, ?_, ?_⟩, ?_⟩
  · fun_prop
  · simp
  · simp
  · intro t; exact hseg t t.2.1 t.2.2

def basePt : Point := EuclideanSpace.single (2 : Fin 3) 1

lemma basePt_mem : basePt ∈ slitDomain := by
  intro h
  have := slitWall_coord2_abs_le h
  simp [basePt] at this
  norm_num at this

lemma joined_of_coord2_gt_half {x : Point} (hx : 1 / 2 < x 2) :
    JoinedIn slitDomain x basePt := by
  refine seg_joinedIn fun t ht0 ht1 hmem => ?_
  have h2 := slitWall_coord2_abs_le hmem
  have hval : ((1 - t) • x + t • basePt) 2 = (1 - t) * x 2 + t := by
    simp [basePt]
  have hgt : 1 / 2 < ((1 - t) • x + t • basePt) 2 := by
    rw [hval]
    have : 0 < (1 - t) * (x 2 - 1 / 2) + t * (1 / 2) := by
      by_cases ht : t = 0
      · subst ht; linarith
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have h1 : 0 ≤ (1 - t) * (x 2 - 1 / 2) := mul_nonneg (by linarith) (by linarith)
        linarith
    linarith
  have hle : ((1 - t) • x + t • basePt) 2 ≤ 1 / 16 := (abs_le.mp h2).2
  linarith

lemma joined_of_coord2_lt_neg_half {x : Point} (hx : x 2 < -(1 / 2 : ℝ)) :
    JoinedIn slitDomain x basePt := by
  let botPt : Point := EuclideanSpace.single (2 : Fin 3) (-1)
  have h1 : JoinedIn slitDomain x botPt := by
    refine seg_joinedIn fun t ht0 ht1 hmem => ?_
    have h2 := slitWall_coord2_abs_le hmem
    have hval : ((1 - t) • x + t • botPt) 2 = (1 - t) * x 2 + t * (-1) := by
      simp [botPt]
    have hlt : ((1 - t) • x + t • botPt) 2 < -(1 / 2 : ℝ) := by
      rw [hval]
      have : (1 - t) * (x 2 + 1 / 2) + t * (-(1 / 2 : ℝ)) < 0 := by
        by_cases ht : t = 0
        · subst ht; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          have h1 : (1 - t) * (x 2 + 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith
      linarith
    have hge : -(1 / 16 : ℝ) ≤ ((1 - t) • x + t • botPt) 2 := (abs_le.mp h2).1
    linarith
  have h2 : JoinedIn slitDomain botPt basePt := by
    refine seg_joinedIn fun t ht0 ht1 hmem => ?_
    have h0 := slitWall_coord0_ge hmem
    have hval : ((1 - t) • botPt + t • basePt) 0 = 0 := by
      simp [botPt, basePt]
    linarith
  exact h1.trans h2

lemma isConnected_slitDomain : IsConnected slitDomain := by
  refine IsPathConnected.isConnected ⟨basePt, basePt_mem, fun x hx => JoinedIn.symm ?_⟩
  by_cases hnear : ∃ k : ℕ, |x 0 - (roomCenter k) 0| ≤ roomRadius k
  · obtain ⟨k, hk0⟩ := hnear
    have hnot_other : ∀ (z : Point), z 0 = x 0 → z ≠ pInf ∧ ∀ j : ℕ, j ≠ k → z ∉ roomWall j := by
      intro z hz0
      refine ⟨fun h => ?_, fun j hjk hj => ?_⟩
      · rw [h, pInf_coord0] at hz0
        rw [← hz0, roomCenter_coord0] at hk0
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        unfold roomRadius at hk0
        have h1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by ring
        have h4 : (1 / 2 : ℝ) ^ (k + 4) = (1 / 2 : ℝ) ^ k / 16 := by ring
        linarith [(abs_le.mp hk0).1]
      · have hj0 : |z 0 - (roomCenter j) 0| ≤ roomRadius j := by
          have := abs_coord_le_norm (z - roomCenter j) 0
          rw [← dist_eq_norm, Metric.mem_sphere.mp hj.1] at this
          exact this
        rw [hz0] at hj0
        have htri : |(roomCenter k) 0 - (roomCenter j) 0| ≤ roomRadius k + roomRadius j := by
          calc |(roomCenter k) 0 - (roomCenter j) 0|
              = |((roomCenter k) 0 - x 0) + (x 0 - (roomCenter j) 0)| := by ring_nf
            _ ≤ |(roomCenter k) 0 - x 0| + |x 0 - (roomCenter j) 0| := abs_add_le _ _
            _ = |x 0 - (roomCenter k) 0| + |x 0 - (roomCenter j) 0| := by rw [abs_sub_comm]
            _ ≤ roomRadius k + roomRadius j := add_le_add hk0 hj0
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [abs_sub_comm] at htri
          linarith [dist_roomCenter_lt_of_ne hlt, roomRadius_pos j, roomRadius_pos k]
        · linarith [dist_roomCenter_lt_of_ne hgt, roomRadius_pos j, roomRadius_pos k]
    have hpole_to_base : JoinedIn slitDomain (roomPole k) basePt := by
      let topK : Point := roomCenter k + EuclideanSpace.single (2 : Fin 3) 1
      have hseg1 : JoinedIn slitDomain (roomPole k) topK := by
        refine seg_joinedIn fun t ht0 ht1 hmem => ?_
        let z := (1 - t) • roomPole k + t • topK
        have hz_eq : z = roomCenter k + EuclideanSpace.single (2 : Fin 3)
            ((1 - t) * roomRadius k + t) := by
          ext i; fin_cases i <;> simp [z, roomPole, topK] <;> ring
        have hz_dist : dist z (roomCenter k) = (1 - t) * roomRadius k + t := by
          rw [dist_eq_norm, hz_eq, add_sub_cancel_left, EuclideanSpace.norm_single,
            Real.norm_eq_abs, abs_of_nonneg (by nlinarith [roomRadius_pos k])]
        have hz_ne_pInf : z ≠ pInf := by
          intro heq
          have hz0 : z 0 = (roomCenter k) 0 := by rw [hz_eq]; simp
          rw [heq, pInf_coord0, roomCenter_coord0] at hz0
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
          linarith
        rcases hmem with hp | hU
        · exact hz_ne_pInf (Set.mem_singleton_iff.mp hp)
        · rw [Set.mem_iUnion] at hU
          rcases hU with ⟨j, hj⟩
          by_cases hjk : j = k
          · subst hjk
            have hsph : dist z (roomCenter j) = roomRadius j := Metric.mem_sphere.mp hj.1
            have ht0' : t = 0 := by nlinarith [roomRadius_le j]
            subst ht0'
            simp only [sub_zero, one_smul, zero_smul, add_zero] at hj
            exact hj.2 (Metric.mem_ball_self (windowRadius_pos j))
          · have hz0 : z 0 = (roomCenter k) 0 := by rw [hz_eq]; simp
            have hj0 : |z 0 - (roomCenter j) 0| ≤ roomRadius j := by
              have := abs_coord_le_norm (z - roomCenter j) 0
              rw [← dist_eq_norm, Metric.mem_sphere.mp hj.1] at this; exact this
            rw [hz0] at hj0
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · rw [abs_sub_comm] at hj0
              linarith [dist_roomCenter_lt_of_ne hlt, roomRadius_pos j, roomRadius_pos k]
            · linarith [dist_roomCenter_lt_of_ne hgt, roomRadius_pos j, roomRadius_pos k]
      have htop_coord2 : 1 / 2 < topK 2 := by
        simp [topK, roomCenter_coord2]; norm_num
      exact hseg1.trans (joined_of_coord2_gt_half htop_coord2)
    rcases lt_trichotomy (dist x (roomCenter k)) (roomRadius k) with hlt | heq | hgt
    · -- Inside room k: x -> roomCenter k -> roomPole k -> basePt
      have h1 : JoinedIn slitDomain x (roomCenter k) := by
        refine seg_joinedIn fun t ht0 ht1 => roomBall_subset_slitDomain k ?_
        exact (convex_ball (roomCenter k) (roomRadius k)) (Metric.mem_ball.mpr hlt)
          (Metric.mem_ball_self (roomRadius_pos k)) (by linarith) ht0 (by ring)
      have h2 : JoinedIn slitDomain (roomCenter k) (roomPole k) := by
        refine seg_joinedIn fun t ht0 ht1 => ?_
        by_cases ht_one : t = 1
        · subst ht_one
          simp only [sub_self, zero_smul, one_smul, zero_add]
          exact windowBall_subset_slitDomain k (Metric.mem_ball_self (windowRadius_pos k))
        · refine roomBall_subset_slitDomain k ?_
          have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_one
          rw [Metric.mem_ball, dist_eq_norm]
          have heq' : (1 - t) • roomCenter k + t • roomPole k - roomCenter k =
              t • EuclideanSpace.single (2 : Fin 3) (roomRadius k) := by
            ext i; fin_cases i <;> simp [roomPole] <;> ring
          rw [heq', norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
            EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (roomRadius_pos k)]
          nlinarith [roomRadius_pos k]
      exact (h1.trans h2).trans hpole_to_base
    · -- On sphere k cap slitDomain: inside windowBall k
      have hxwin : x ∈ Metric.ball (roomPole k) (windowRadius k) := by
        by_contra hnot
        exact hx (Or.inr (Set.mem_iUnion.mpr ⟨k, Metric.mem_sphere.mpr heq, hnot⟩))
      have h1 : JoinedIn slitDomain x (roomPole k) := by
        refine seg_joinedIn fun t ht0 ht1 => windowBall_subset_slitDomain k ?_
        exact (convex_ball (roomPole k) (windowRadius k)) hxwin
          (Metric.mem_ball_self (windowRadius_pos k)) (by linarith) ht0 (by ring)
      exact h1.trans hpole_to_base
    · -- Outside closedBall k: go vertically up if x 2 >= 0, else vertically down
      by_cases hx2 : 0 ≤ x 2
      · let topX : Point := x + EuclideanSpace.single (2 : Fin 3) 1
        have h1 : JoinedIn slitDomain x topX := by
          refine seg_joinedIn fun t ht0 ht1 hmem => ?_
          let z := (1 - t) • x + t • topX
          have hz_eq : z = x + EuclideanSpace.single (2 : Fin 3) t := by
            ext i; fin_cases i <;> simp [z, topX] <;> ring
          have hz0 : z 0 = x 0 := by rw [hz_eq]; simp
          obtain ⟨hz_p, hz_other⟩ := hnot_other z hz0
          rcases hmem with hp | hU
          · exact hz_p (Set.mem_singleton_iff.mp hp)
          · rw [Set.mem_iUnion] at hU
            rcases hU with ⟨j, hj⟩
            by_cases hjk : j = k
            · subst hjk
              have hsph : dist z (roomCenter j) = roomRadius j := Metric.mem_sphere.mp hj.1
              have hsq : ‖x - roomCenter j‖ ^ 2 ≤ ‖z - roomCenter j‖ ^ 2 := by
                simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
                  sq_abs, PiLp.sub_apply]
                have h0' : z 0 = x 0 := hz0
                have h1' : z 1 = x 1 := by rw [hz_eq]; simp
                have h2' : z 2 = x 2 + t := by rw [hz_eq]; simp
                rw [h0', h1', h2', roomCenter_coord2, sub_zero]
                nlinarith
              rw [← dist_eq_norm, ← dist_eq_norm, hsph] at hsq
              nlinarith [roomRadius_pos j, dist_nonneg (x := x) (y := roomCenter j)]
            · exact hz_other j hjk hj
        have htop2 : 1 / 2 < topX 2 := by simp [topX]; linarith
        exact h1.trans (joined_of_coord2_gt_half htop2)
      · push_neg at hx2
        let botX : Point := x + EuclideanSpace.single (2 : Fin 3) (-1)
        have h1 : JoinedIn slitDomain x botX := by
          refine seg_joinedIn fun t ht0 ht1 hmem => ?_
          let z := (1 - t) • x + t • botX
          have hz_eq : z = x + EuclideanSpace.single (2 : Fin 3) (-t) := by
            ext i; fin_cases i <;> simp [z, botX] <;> ring
          have hz0 : z 0 = x 0 := by rw [hz_eq]; simp
          obtain ⟨hz_p, hz_other⟩ := hnot_other z hz0
          rcases hmem with hp | hU
          · exact hz_p (Set.mem_singleton_iff.mp hp)
          · rw [Set.mem_iUnion] at hU
            rcases hU with ⟨j, hj⟩
            by_cases hjk : j = k
            · subst hjk
              have hsph : dist z (roomCenter j) = roomRadius j := Metric.mem_sphere.mp hj.1
              have hsq : ‖x - roomCenter j‖ ^ 2 ≤ ‖z - roomCenter j‖ ^ 2 := by
                simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
                  sq_abs, PiLp.sub_apply]
                have h0' : z 0 = x 0 := hz0
                have h1' : z 1 = x 1 := by rw [hz_eq]; simp
                have h2' : z 2 = x 2 - t := by rw [hz_eq]; simp; ring
                rw [h0', h1', h2', roomCenter_coord2, sub_zero]
                nlinarith
              rw [← dist_eq_norm, ← dist_eq_norm, hsph] at hsq
              nlinarith [roomRadius_pos j, dist_nonneg (x := x) (y := roomCenter j)]
            · exact hz_other j hjk hj
        have hbot2 : botX 2 < -(1 / 2 : ℝ) := by simp [botX]; linarith
        exact h1.trans (joined_of_coord2_lt_neg_half hbot2)
  · -- Not near any roomCenter in coord 0: go straight up if x 2 >= 0, else straight down
    push_neg at hnear
    have hnot_wall : ∀ z : Point, z 0 = x 0 → ∀ k : ℕ, z ∉ roomWall k := by
      intro z hz0 k hk
      have := abs_coord_le_norm (z - roomCenter k) 0
      rw [← dist_eq_norm, Metric.mem_sphere.mp hk.1, PiLp.sub_apply, hz0] at this
      linarith [hnear k]
    by_cases hx2 : 0 ≤ x 2
    · let topX : Point := x + EuclideanSpace.single (2 : Fin 3) 1
      have h1 : JoinedIn slitDomain x topX := by
        refine seg_joinedIn fun t ht0 ht1 hmem => ?_
        let z := (1 - t) • x + t • topX
        have hz_eq : z = x + EuclideanSpace.single (2 : Fin 3) t := by
          ext i; fin_cases i <;> simp [z, topX] <;> ring
        have hz0 : z 0 = x 0 := by rw [hz_eq]; simp
        rcases hmem with hp | hU
        · have hzp : z = pInf := Set.mem_singleton_iff.mp hp
          have hz2 : z 2 = x 2 + t := by rw [hz_eq]; simp
          rw [hzp, pInf_coord2] at hz2
          have ht0' : t = 0 := by linarith
          subst ht0'
          have : z = x := by simp [z]
          rw [this] at hzp
          exact hx (Or.inl hzp)
        · rw [Set.mem_iUnion] at hU
          rcases hU with ⟨k, hk⟩
          exact hnot_wall z hz0 k hk
      have htop2 : 1 / 2 < topX 2 := by simp [topX]; linarith
      exact h1.trans (joined_of_coord2_gt_half htop2)
    · push_neg at hx2
      let botX : Point := x + EuclideanSpace.single (2 : Fin 3) (-1)
      have h1 : JoinedIn slitDomain x botX := by
        refine seg_joinedIn fun t ht0 ht1 hmem => ?_
        let z := (1 - t) • x + t • botX
        have hz_eq : z = x + EuclideanSpace.single (2 : Fin 3) (-t) := by
          ext i; fin_cases i <;> simp [z, botX] <;> ring
        have hz0 : z 0 = x 0 := by rw [hz_eq]; simp
        rcases hmem with hp | hU
        · have hzp : z = pInf := Set.mem_singleton_iff.mp hp
          have hz2 : z 2 = x 2 - t := by rw [hz_eq]; simp; ring
          rw [hzp, pInf_coord2] at hz2
          linarith
        · rw [Set.mem_iUnion] at hU
          rcases hU with ⟨k, hk⟩
          exact hnot_wall z hz0 k hk
      have hbot2 : botX 2 < -(1 / 2 : ℝ) := by simp [botX]; linarith
      exact h1.trans (joined_of_coord2_lt_neg_half hbot2)

/-! ### Room test functions phi_k in H^1(slitDomain) -/

def unitBump : ContDiffBump (0 : Point) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def windowCutoff (k : ℕ) (x : Point) : ℝ :=
  unitBump ((windowRadius k)⁻¹ • (x - roomPole k))

def roomTest (k : ℕ) (x : Point) : ℝ := by
  classical
  exact if x ∈ Metric.ball (roomCenter k) (roomRadius k) then 1 - windowCutoff k x else 0

lemma roomTest_contDiffOn (k : ℕ) : ContDiffOn ℝ ∞ (roomTest k) slitDomain := by
  intro x hx
  have hcut : ContDiff ℝ ∞ (windowCutoff k) := by
    have hlin : ContDiff ℝ ∞ (fun y : Point => (windowRadius k)⁻¹ • (y - roomPole k)) :=
      (contDiff_id.sub contDiff_const).const_smul (windowRadius k)⁻¹
    exact unitBump.contDiff.comp hlin
  by_cases hball : x ∈ Metric.ball (roomCenter k) (roomRadius k)
  · refine (((contDiff_const (c := (1 : ℝ))).sub hcut).contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hball)] with y hy
      simp [roomTest, hy]
    · simp [roomTest, hball]
  · by_cases hwin : x ∈ Metric.ball (roomPole k) (windowRadius k)
    · refine (contDiff_const (c := (0 : ℝ))).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hwin)] with y hy
        unfold roomTest
        split_ifs
        · have hnorm : ‖(windowRadius k)⁻¹ • (y - roomPole k)‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (windowRadius_pos k)),
              ← dist_eq_norm, inv_mul_le_iff₀ (windowRadius_pos k), mul_one]
            exact (Metric.mem_ball.mp hy).le
          have hone : windowCutoff k y = 1 :=
            unitBump.one_of_mem_closedBall (by simpa [unitBump, Metric.mem_closedBall, dist_zero_right] using hnorm)
          linarith
        · rfl
      · simp [roomTest, hball]
    · have hout : x ∈ (Metric.closedBall (roomCenter k) (roomRadius k))ᶜ := by
        intro hcl
        rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hcl) with heq | hlt
        · exact hx (Or.inr (Set.mem_iUnion.mpr ⟨k, Metric.mem_sphere.mpr heq, hwin⟩))
        · exact hball (Metric.mem_ball.mpr hlt)
      refine (contDiff_const (c := (0 : ℝ))).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout)] with y hy
        have hy' : y ∉ Metric.ball (roomCenter k) (roomRadius k) := fun hb =>
          hy (Metric.ball_subset_closedBall hb)
        simp [roomTest, hy']
      · simp [roomTest, hball]

/-! ### Reusable 3D IBP and smooth mollifier infrastructure -/

lemma integral_fderiv_coord_eq_zero {h : Point → ℝ} (hh : ContDiff ℝ 1 h)
    (hsupp : HasCompactSupport h) (i : Fin 3) :
    ∫ x : Point, fderiv ℝ h x (EuclideanSpace.single i 1) = 0 := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hmp2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
      volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  let Φ : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Point :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasurePreserving Φ (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact hmp1.comp hmp2
  rw [← hmp.integral_comp']
  have hint_orig : Integrable (fun x : Point => fderiv ℝ h x (EuclideanSpace.single i 1)) volume := by
    have hcont : Continuous (fun x : Point => fderiv ℝ h x (EuclideanSpace.single i 1)) :=
      ((hh.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hcs : HasCompactSupport (fun x : Point => fderiv ℝ h x (EuclideanSpace.single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
      by_contra hnot
      have h0 : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ h x = 0 := by
        rw [h0.fderiv_eq]; simp
      exact hx (by simp [hfd])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      fderiv ℝ h (Φ p) (EuclideanSpace.single i 1)) (volume.prod volume) :=
    (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hint_orig
  rw [MeasureTheory.integral_prod_symm _ hint]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  let γ : ℝ → Point := fun t => Φ (t, y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single i 1) t := by
    intro t
    have hlin : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single i 1 := by
      intro t
      ext j
      simp only [γ, Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
        MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, EuclideanSpace.single_apply, WithLp.ofLp_toLp]
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.succAbove_ne]
    have h1 : HasDerivAt (fun t : ℝ => γ 0 + t • EuclideanSpace.single i 1)
        (0 + (1 : ℝ) • EuclideanSpace.single i 1) t :=
      (hasDerivAt_const t (γ 0)).add ((hasDerivAt_id t).smul_const _)
    rw [zero_add, one_smul] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hlin)
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun t => h (γ t))
      (fderiv ℝ h (γ t) (EuclideanSpace.single i 1)) t := fun t =>
    (hh.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : Point)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hR : tsupport h ⊆ Metric.closedBall (0 : Point) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hvanish : ∀ t : ℝ, R + ‖γ 0‖ + 1 < |t| → h (γ t) = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hbd : ‖γ t‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hlin : γ t = γ 0 + t • EuclideanSpace.single i 1 := by
      ext j
      simp only [γ, Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
        MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, EuclideanSpace.single_apply, WithLp.ofLp_toLp]
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.succAbove_ne]
    have hnorm : |t| ≤ ‖γ t‖ + ‖γ 0‖ := by
      have hsub : t • EuclideanSpace.single i 1 = γ t - γ 0 := by rw [hlin]; abel
      have := congrArg (fun z : Point => ‖z‖) hsub
      simp only [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] at this
      rw [this]
      exact norm_sub_le (γ t) (γ 0)
    linarith
  have htend_top : Tendsto (fun t => h (γ t)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (R + ‖γ 0‖ + 1)] with t ht
      exact (hvanish t (by rw [abs_of_pos (by linarith [norm_nonneg (γ 0)])]; linarith)).symm)
  have htend_bot : Tendsto (fun t => h (γ t)) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_lt_atBot (-(R + ‖γ 0‖ + 1))] with t ht
      have ht_neg : t < 0 := by linarith [norm_nonneg (γ 0)]
      exact (hvanish t (by rw [abs_of_neg ht_neg]; linarith)).symm)
  have hint_t : Integrable (fun t => fderiv ℝ h (γ t) (EuclideanSpace.single i 1)) volume := by
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
    have hcont : Continuous (fun t => fderiv ℝ h (γ t) (EuclideanSpace.single i 1)) :=
      ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).comp hγ_cont
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + ‖γ 0‖ + 2)) (b := R + ‖γ 0‖ + 2)) ?_
    intro t ht
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have hbig : R + ‖γ 0‖ + 1 < |t| := by
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith [norm_nonneg (γ 0)])]; linarith
      · rw [abs_of_pos (by linarith [norm_nonneg (γ 0)])]; linarith
    have hev : (fun s => h (γ s)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | R + ‖γ 0‖ + 1 < |s|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hbig] with s hs
      exact hvanish s hs
    have h0 : deriv (fun s => h (γ s)) t = 0 := by
      have := hev.deriv_eq
      rw [deriv_const] at this
      exact this
    exact ht (by dsimp only; rw [← (hcomp_deriv t).deriv]; exact h0)
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hcomp_deriv hint_t htend_bot htend_top
  simpa using hftc

lemma integral_fderiv_eq_zero {h : Point → ℝ} (hh : ContDiff ℝ 1 h)
    (hsupp : HasCompactSupport h) (v : Point) :
    ∫ x : Point, fderiv ℝ h x v = 0 := by
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three, EuclideanSpace.single_apply]
  have hint : ∀ i : Fin 3, Integrable (fun x : Point =>
      v i * fderiv ℝ h x (EuclideanSpace.single i 1)) volume := fun i => by
    have hcont : Continuous (fun x : Point => fderiv ℝ h x (EuclideanSpace.single i 1)) :=
      (hh.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x : Point => fderiv ℝ h x (EuclideanSpace.single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
      by_contra hnot
      have h0 : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ h x = 0 :=
        h0.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      exact hx (by simp [hfd])
    exact (hcont.integrable_of_hasCompactSupport hcs).const_mul (v i)
  have hfun : (fun x : Point => fderiv ℝ h x v) =
      fun x => ∑ i : Fin 3, v i * fderiv ℝ h x (EuclideanSpace.single i 1) := by
    ext x
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hfun, MeasureTheory.integral_finset_sum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, integral_fderiv_coord_eq_zero hh hsupp i, mul_zero]

lemma ibp_contDiffOn {D : Set Point} (hD : IsOpen D) {u : Point → ℝ} (hu : ContDiffOn ℝ 1 u D)
    {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (htsupp : tsupport φ ⊆ D) (v : Point) :
    (∫ x in D, u x * fderiv ℝ φ x v) =
      -(∫ x in D, fderiv ℝ u x v * φ x) := by
  classical
  let h : Point → ℝ := fun x => if x ∈ D then u x * φ x else 0
  have hh_eq : ∀ x ∈ D, h x = u x * φ x := fun x hx => if_pos hx
  have hh_zero : ∀ x ∉ tsupport φ, h x = 0 := fun x hx => by
    simp only [h]
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    · rfl
  have hh_cd : ContDiff ℝ 1 h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ D
    · have hu_at : ContDiffAt ℝ 1 u x := hu.contDiffAt (hD.mem_nhds hx)
      have hφ_at : ContDiffAt ℝ 1 φ x := (hφ.of_le (by simp)).contDiffAt
      refine (hu_at.mul hφ_at).congr_of_eventuallyEq ?_
      filter_upwards [hD.mem_nhds hx] with y hy
      exact hh_eq y hy
    · have hnot : x ∉ tsupport φ := fun hm => hx (htsupp hm)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact hh_zero y hy
  have hh_supp : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => by
      by_contra hnot; exact hx (hh_zero x hnot)
  have h0 := integral_fderiv_eq_zero hh_cd hh_supp v
  have hderiv_D : ∀ x ∈ D, fderiv ℝ h x v = fderiv ℝ u x v * φ x + u x * fderiv ℝ φ x v := by
    intro x hx
    have hev : h =ᶠ[𝓝 x] fun y => u y * φ y := by
      filter_upwards [hD.mem_nhds hx] with y hy; exact hh_eq y hy
    have hu_d : DifferentiableAt ℝ u x := (hu.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
    have hφ_d : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
    have hmul : HasFDerivAt (fun y => u y * φ y)
        (u x • fderiv ℝ φ x + φ x • fderiv ℝ u x) x :=
      hu_d.hasFDerivAt.mul hφ_d.hasFDerivAt
    rw [hev.fderiv_eq, hmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hderiv_out : ∀ x ∉ D, fderiv ℝ h x v = 0 := by
    intro x hx
    have hnot : x ∉ tsupport φ := fun hm => hx (htsupp hm)
    have hev : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact hh_zero y hy
    have hfd : fderiv ℝ h x = 0 :=
      hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    simp [hfd]
  have h0D : ∫ x in D, fderiv ℝ h x v = 0 := by
    rw [← h0, ← MeasureTheory.integral_indicator hD.measurableSet]
    congr 1; ext x
    by_cases hx : x ∈ D
    · simp [hx]
    · simp [hx, hderiv_out x hx]
  have h1 : IntegrableOn (fun x => fderiv ℝ u x v * φ x) D volume := by
    have hcont : ContinuousOn (fun x => fderiv ℝ u x v * φ x) (tsupport φ) := by
      have hu_f : ContinuousOn (fun x => fderiv ℝ u x v) D :=
        ((hu.continuousOn_fderiv_of_isOpen hD (by simp)).clm_apply continuousOn_const)
      exact (hu_f.mono htsupp).mul hφ.continuous.continuousOn
    rw [← MeasureTheory.integrable_indicator_iff hD.measurableSet]
    have heq_ind : Set.indicator D (fun x => fderiv ℝ u x v * φ x) =
        Set.indicator (tsupport φ) (fun x => fderiv ℝ u x v * φ x) := by
      ext x
      by_cases hx : x ∈ tsupport φ
      · rw [Set.indicator_of_mem (htsupp hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        by_cases hxD : x ∈ D
        · rw [Set.indicator_of_mem hxD, image_eq_zero_of_notMem_tsupport hx, mul_zero]
        · rw [Set.indicator_of_notMem hxD]
    rw [heq_ind, MeasureTheory.integrable_indicator_iff (isClosed_tsupport φ).measurableSet]
    exact hcont.integrableOn_compact hsupp
  have h2 : IntegrableOn (fun x => u x * fderiv ℝ φ x v) D volume := by
    have hcont : ContinuousOn (fun x => u x * fderiv ℝ φ x v) (tsupport φ) :=
      (hu.continuousOn.mono htsupp).mul
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
    rw [← MeasureTheory.integrable_indicator_iff hD.measurableSet]
    have heq_ind : Set.indicator D (fun x => u x * fderiv ℝ φ x v) =
        Set.indicator (tsupport φ) (fun x => u x * fderiv ℝ φ x v) := by
      ext x
      by_cases hx : x ∈ tsupport φ
      · rw [Set.indicator_of_mem (htsupp hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have h0φ : fderiv ℝ φ x = 0 := by
          have hev : φ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          rw [hev.fderiv_eq]; simp
        by_cases hxD : x ∈ D
        · rw [Set.indicator_of_mem hxD, h0φ]; simp
        · rw [Set.indicator_of_notMem hxD]
    rw [heq_ind, MeasureTheory.integrable_indicator_iff (isClosed_tsupport φ).measurableSet]
    exact hcont.integrableOn_compact hsupp
  have hsum : (∫ x in D, fderiv ℝ u x v * φ x) + (∫ x in D, u x * fderiv ℝ φ x v) = 0 := by
    rw [← MeasureTheory.integral_add h1 h2, ← h0D]
    refine MeasureTheory.setIntegral_congr_fun hD.measurableSet fun x hx => ?_
    exact (hderiv_D x hx).symm
  linarith

/-! ### Stage 1b: L^2 and gradient bounds for roomTest k -/

lemma roomTest_bounds (k : ℕ) (x : Point) : 0 ≤ roomTest k x ∧ roomTest k x ≤ 1 := by
  unfold roomTest
  split_ifs
  · have h0 := unitBump.nonneg (x := (windowRadius k)⁻¹ • (x - roomPole k))
    have h1 := unitBump.le_one (x := (windowRadius k)⁻¹ • (x - roomPole k))
    unfold windowCutoff
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, by norm_num⟩

lemma roomTest_one_on_interior (k : ℕ) {x : Point}
    (hx : x ∈ Metric.ball (roomCenter k) (roomRadius k) \ Metric.ball (roomPole k) (2 * windowRadius k)) :
    roomTest k x = 1 := by
  unfold roomTest
  rw [if_pos hx.1]
  have hge : 2 ≤ dist ((windowRadius k)⁻¹ • (x - roomPole k)) (0 : Point) := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (windowRadius_pos k)),
      ← dist_eq_norm, le_inv_mul_iff₀ (windowRadius_pos k)]
    have hnot : ¬ dist x (roomPole k) < 2 * windowRadius k := by
      simpa [Metric.mem_ball] using hx.2
    linarith
  have h0 : windowCutoff k x = 0 := unitBump.zero_of_le_dist (by simpa [unitBump] using hge)
  linarith

lemma roomTest_memLp (k : ℕ) : MemLp (roomTest k) 2 (dx slitDomain) := by
  have hmeas : AEStronglyMeasurable (roomTest k) (dx slitDomain) := by
    refine ((roomTest_contDiffOn k).continuousOn.aestronglyMeasurable isOpen_slitDomain.measurableSet)
  refine MemLp.mono' (g := Set.indicator (Metric.ball (roomCenter k) (roomRadius k)) (fun _ => (1 : ℝ))) ?_ hmeas ?_
  · exact (memLp_indicator_const 2 Metric.isOpen_ball.measurableSet (1 : ℝ)
      (Or.inr ((measure_ball_lt_top (μ := volume)).trans_le le_rfl |> fun h =>
        (Measure.restrict_apply_le _ _).trans_lt h |>.ne)))
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (roomTest_bounds k x).1]
    by_cases hx : x ∈ Metric.ball (roomCenter k) (roomRadius k)
    · rw [Set.indicator_of_mem hx]; exact (roomTest_bounds k x).2
    · rw [Set.indicator_of_notMem hx]
      simp [roomTest, hx]

def roomTestGrad (k : ℕ) (x : Point) : Point :=
  gradient (roomTest k) x

lemma roomTestGrad_eq_zero_of_not_mem (k : ℕ) {x : Point}
    (hx : x ∈ slitDomain)
    (hnot : x ∉ Metric.ball (roomPole k) (2 * windowRadius k)) :
    roomTestGrad k x = 0 := by
  unfold roomTestGrad gradient
  suffices hfd : fderiv ℝ (roomTest k) x = 0 by simp [hfd]
  by_cases hball : x ∈ Metric.ball (roomCenter k) (roomRadius k)
  · by_cases hgt : 2 * windowRadius k < dist x (roomPole k)
    · have hev : roomTest k =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        have hopen : IsOpen (Metric.ball (roomCenter k) (roomRadius k) ∩
            {y : Point | 2 * windowRadius k < dist y (roomPole k)}) :=
          Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))
        filter_upwards [hopen.mem_nhds ⟨hball, hgt⟩] with y hy
        exact roomTest_one_on_interior k ⟨hy.1, by
          intro hbm; exact absurd (Metric.mem_ball.mp hbm) (not_lt_of_ge hy.2.le)⟩
      rw [hev.fderiv_eq]; simp
    · have heq_dist : dist x (roomPole k) = 2 * windowRadius k := by
        have hge : 2 * windowRadius k ≤ dist x (roomPole k) := by
          simpa [Metric.mem_ball] using hnot
        linarith
      have hcut_ev : roomTest k =ᶠ[𝓝 x] fun y => 1 - windowCutoff k y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
        simp [roomTest, hy]
      rw [hcut_ev.fderiv_eq]
      have hsub : fderiv ℝ (fun y => 1 - windowCutoff k y) x = -fderiv ℝ (windowCutoff k) x := by
        rw [fderiv_const_sub]
      rw [hsub]
      suffices hzero : fderiv ℝ (windowCutoff k) x = 0 by rw [hzero, neg_zero]
      have hmin : IsLocalMin (windowCutoff k) x := by
        refine Filter.Eventually.of_forall fun y => ?_
        have h0x : windowCutoff k x = 0 := unitBump.zero_of_le_dist (by
          simp only [unitBump, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (windowRadius_pos k)), ← dist_eq_norm, heq_dist]
          field_simp [(windowRadius_pos k).ne']; norm_num)
        rw [h0x]
        exact unitBump.nonneg
      exact hmin.fderiv_eq_zero
  · have hnot_win : x ∉ Metric.ball (roomPole k) (windowRadius k) := fun hw =>
      hnot (Metric.ball_subset_ball (by linarith [windowRadius_pos k]) hw)
    have hout : x ∈ (Metric.closedBall (roomCenter k) (roomRadius k))ᶜ := by
      intro hcl
      rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hcl) with heq | hlt
      · exact hx (Or.inr (Set.mem_iUnion.mpr ⟨k, Metric.mem_sphere.mpr heq, hnot_win⟩))
      · exact hball (Metric.mem_ball.mpr hlt)
    have hev : roomTest k =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with y hy
      have hy' : y ∉ Metric.ball (roomCenter k) (roomRadius k) := fun hb =>
        hy (Metric.ball_subset_closedBall hb)
      simp [roomTest, hy']
    rw [hev.fderiv_eq]; simp

lemma exists_unitBump_grad_bound : ∃ M : ℝ, 0 < M ∧ ∀ z : Point, ‖fderiv ℝ unitBump z‖ ≤ M := by
  have hcd : ContDiff ℝ 1 (unitBump : Point → ℝ) := (unitBump.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hcont : Continuous (fun z : Point => ‖fderiv ℝ (unitBump : Point → ℝ) z‖) :=
    (hcd.continuous_fderiv (by norm_num)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) 3).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, by positivity, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : Point) 3
  · have hCz : ‖fderiv ℝ (unitBump : Point → ℝ) z‖ ≤ C := by
      have := hC z hz
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact hCz.trans (le_max_left _ _)
  · have hgt : 2 < dist z (0 : Point) := by
      have : 3 < dist z (0 : Point) := by simpa [Metric.mem_closedBall] using hz
      linarith
    have hev : (unitBump : Point → ℝ) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hgt] with y hy
      exact unitBump.zero_of_le_dist (by simpa [unitBump] using hy.le)
    have hfd : fderiv ℝ (unitBump : Point → ℝ) z = 0 :=
      hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    rw [hfd, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

lemma roomTestGrad_norm_le (k : ℕ) {M : ℝ} (hM : ∀ z : Point, ‖fderiv ℝ unitBump z‖ ≤ M)
    {x : Point} (hx : x ∈ slitDomain) :
    ‖roomTestGrad k x‖ ≤ M / windowRadius k := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases hball : x ∈ Metric.ball (roomCenter k) (roomRadius k)
  · have hev : roomTest k =ᶠ[𝓝 x] fun y => 1 - windowCutoff k y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
      simp [roomTest, hy]
    unfold roomTestGrad gradient
    rw [(InnerProductSpace.toDual ℝ Point).symm.norm_map, hev.fderiv_eq, fderiv_const_sub, norm_neg]
    have hcomp : HasFDerivAt (windowCutoff k)
        ((fderiv ℝ (unitBump : Point → ℝ) ((windowRadius k)⁻¹ • (x - roomPole k))).comp
          ((windowRadius k)⁻¹ • ContinuousLinearMap.id ℝ Point)) x := by
      have h1 : HasFDerivAt (fun y : Point => (windowRadius k)⁻¹ • (y - roomPole k))
          ((windowRadius k)⁻¹ • ContinuousLinearMap.id ℝ Point) x :=
        ((hasFDerivAt_id x).sub_const (roomPole k)).const_smul (windowRadius k)⁻¹
      have hcd : ContDiff ℝ ∞ (unitBump : Point → ℝ) := unitBump.contDiff
      exact (hcd.differentiable (by simp) _).hasFDerivAt.comp x h1
    rw [hcomp.fderiv]
    calc ‖(fderiv ℝ (unitBump : Point → ℝ) ((windowRadius k)⁻¹ • (x - roomPole k))).comp
            ((windowRadius k)⁻¹ • ContinuousLinearMap.id ℝ Point)‖
        ≤ ‖fderiv ℝ (unitBump : Point → ℝ) ((windowRadius k)⁻¹ • (x - roomPole k))‖ *
            ‖(windowRadius k)⁻¹ • ContinuousLinearMap.id ℝ Point‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * ((windowRadius k)⁻¹ * 1) := by
          refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (windowRadius_pos k))]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr (windowRadius_pos k).le)
      _ = M / windowRadius k := by ring
  · by_cases hwin : x ∈ Metric.ball (roomPole k) (windowRadius k)
    · have hev : roomTest k =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hwin] with y hy
        unfold roomTest
        split_ifs
        · have hnorm : ‖(windowRadius k)⁻¹ • (y - roomPole k)‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (windowRadius_pos k)),
              ← dist_eq_norm, inv_mul_le_iff₀ (windowRadius_pos k), mul_one]
            exact (Metric.mem_ball.mp hy).le
          have hone : windowCutoff k y = 1 :=
            unitBump.one_of_mem_closedBall (by simpa [unitBump, Metric.mem_closedBall, dist_zero_right] using hnorm)
          simp only [hone, sub_self]
        · rfl
      unfold roomTestGrad gradient
      have hfd : fderiv ℝ (roomTest k) x = 0 :=
        hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      rw [hfd, map_zero, norm_zero]
      exact div_nonneg hM0 (windowRadius_pos k).le
    · have hout : x ∈ (Metric.closedBall (roomCenter k) (roomRadius k))ᶜ := by
        intro hc
        rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hc) with heq | hlt
        · exact hx (Or.inr (Set.mem_iUnion.mpr ⟨k, Metric.mem_sphere.mpr heq, hwin⟩))
        · exact hball (Metric.mem_ball.mpr hlt)
      have hev : roomTest k =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with y hy
        have hy' : y ∉ Metric.ball (roomCenter k) (roomRadius k) := fun hb =>
          hy (Metric.ball_subset_closedBall hb)
        simp [roomTest, hy']
      unfold roomTestGrad gradient
      have hfd : fderiv ℝ (roomTest k) x = 0 :=
        hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      rw [hfd, map_zero, norm_zero]
      exact div_nonneg hM0 (windowRadius_pos k).le

lemma roomTestGrad_memLp (k : ℕ) : MemLp (roomTestGrad k) 2 (dx slitDomain) := by
  obtain ⟨M, hMpos, hM⟩ := exists_unitBump_grad_bound
  have hmeas : AEStronglyMeasurable (roomTestGrad k) (dx slitDomain) := by
    have hcont : ContinuousOn (roomTestGrad k) slitDomain := by
      unfold roomTestGrad gradient
      exact (InnerProductSpace.toDual ℝ Point).symm.continuous.comp_continuousOn
        (((roomTest_contDiffOn k).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_fderiv_of_isOpen isOpen_slitDomain (by norm_num))
    exact hcont.aestronglyMeasurable isOpen_slitDomain.measurableSet
  refine MemLp.mono'
    (g := Set.indicator (Metric.ball (roomPole k) (2 * windowRadius k)) (fun _ => M / windowRadius k)) ?_ hmeas ?_
  · exact memLp_indicator_const 2 Metric.isOpen_ball.measurableSet (M / windowRadius k)
      (Or.inr ((Measure.restrict_apply_le _ _).trans_lt (measure_ball_lt_top (μ := volume)) |>.ne))
  · refine (ae_restrict_mem isOpen_slitDomain.measurableSet).mono fun x hx => ?_
    by_cases hw : x ∈ Metric.ball (roomPole k) (2 * windowRadius k)
    · rw [Set.indicator_of_mem hw]
      exact roomTestGrad_norm_le k hM hx
    · rw [Set.indicator_of_notMem hw, roomTestGrad_eq_zero_of_not_mem k hx hw, norm_zero]

def roomTestL2 (k : ℕ) : L2 slitDomain := (roomTest_memLp k).toLp (roomTest k)

lemma roomTest_weakGradient (k : ℕ) :
    OMA.S_mo_279733.weakGradient slitDomain (roomTestL2 k) (roomTestGrad k) := by
  refine ⟨roomTestGrad_memLp k, fun φ v hφ hsupp htsupp => ?_⟩
  have hcoe : (roomTestL2 k : Point → ℝ) =ᵐ[dx slitDomain] roomTest k :=
    MemLp.coeFn_toLp (roomTest_memLp k)
  have hlhs : (∫ x in slitDomain, (roomTestL2 k) x * fderiv ℝ φ x v) =
      ∫ x in slitDomain, roomTest k x * fderiv ℝ φ x v := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
  rw [hlhs, ibp_contDiffOn isOpen_slitDomain ((roomTest_contDiffOn k).of_le (by simp)) hφ hsupp htsupp v]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun isOpen_slitDomain.measurableSet fun x _ => ?_
  unfold roomTestGrad gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma volume_ball_point (x : Point) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ 3) *
      ENNReal.ofReal (√Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have h := EuclideanSpace.volume_ball (Fin 3) x r
  simpa [Fintype.card_fin, ENNReal.ofReal_pow hr] using h

def ballConst : ℝ := √Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)

lemma ballConst_pos : 0 < ballConst := by
  unfold ballConst
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) 3)
    (Real.Gamma_pos_of_pos (by norm_num))

lemma volume_ball_toReal (x : Point) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal = r ^ 3 * ballConst := by
  rw [volume_ball_point x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr 3)]
  have hb : (ENNReal.ofReal (√Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))).toReal = ballConst :=
    ENNReal.toReal_ofReal ballConst_pos.le
  rw [hb]

lemma roomTest_norm_sq_ge (k : ℕ) :
    (1 / 2 : ℝ) * ((roomRadius k) ^ 3 * ballConst) ≤ ‖roomTestL2 k‖ ^ 2 := by
  have hcoe : (roomTestL2 k : Point → ℝ) =ᵐ[dx slitDomain] roomTest k :=
    MemLp.coeFn_toLp (roomTest_memLp k)
  have hnorm_eq : ‖roomTestL2 k‖ ^ 2 = ∫ x in slitDomain, (roomTest k x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq]
  let S : Set Point := Metric.ball (roomCenter k) (roomRadius k) \
    Metric.ball (roomPole k) (2 * windowRadius k)
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hS_sub : S ⊆ slitDomain := Set.diff_subset.trans (roomBall_subset_slitDomain k)
  have hS_fin : volume S ≠ ⊤ :=
    (measure_mono Set.diff_subset |>.trans_lt (measure_ball_lt_top (μ := volume))).ne
  have hint_sq : IntegrableOn (fun x => (roomTest k x) ^ 2) slitDomain volume :=
    (roomTest_memLp k).integrable_sq
  have hle1 : ∫ x in S, (1 : ℝ) ≤ ∫ x in slitDomain, (roomTest k x) ^ 2 := by
    calc ∫ x in S, (1 : ℝ)
        = ∫ x in S, (roomTest k x) ^ 2 := by
            refine MeasureTheory.setIntegral_congr_fun hS_meas fun x hx => ?_
            rw [roomTest_one_on_interior k hx, one_pow]
      _ ≤ ∫ x in slitDomain, (roomTest k x) ^ 2 :=
            MeasureTheory.setIntegral_mono_set hint_sq
              (Filter.Eventually.of_forall fun x => sq_nonneg _) hS_sub.eventuallyLE
  have hS_vol : (1 / 2 : ℝ) * ((roomRadius k) ^ 3 * ballConst) ≤ (volume S).toReal := by
    have hdiff : volume (Metric.ball (roomCenter k) (roomRadius k)) ≤
        volume S + volume (Metric.ball (roomPole k) (2 * windowRadius k)) := by
      have hsub : Metric.ball (roomCenter k) (roomRadius k) ⊆
          S ∪ Metric.ball (roomPole k) (2 * windowRadius k) := by
        intro x hx; by_cases hw : x ∈ Metric.ball (roomPole k) (2 * windowRadius k)
        · exact Or.inr hw
        · exact Or.inl ⟨hx, hw⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hS_fin, (measure_ball_lt_top (μ := volume)).ne⟩) hdiff
    have hwin_nn : 0 ≤ 2 * windowRadius k := mul_nonneg (by norm_num) (windowRadius_pos k).le
    rw [ENNReal.toReal_add hS_fin (measure_ball_lt_top (μ := volume)).ne,
      volume_ball_toReal _ (roomRadius_pos k).le,
      volume_ball_toReal _ hwin_nn] at hto
    have hwin_cub : (2 * windowRadius k) ^ 3 ≤ (1 / 2 : ℝ) * (roomRadius k) ^ 3 := by
      have hq := windowRadius_le_quarter k
      have hr := roomRadius_pos k
      have h1 : (2 * windowRadius k) ^ 3 ≤ (roomRadius k / 4) ^ 3 :=
        pow_le_pow_left₀ hwin_nn hq 3
      have h2 : (roomRadius k / 4) ^ 3 = (1 / 64 : ℝ) * (roomRadius k) ^ 3 := by ring
      nlinarith [pow_pos hr 3]
    nlinarith [ballConst_pos]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle1
  exact hS_vol.trans hle1

lemma roomTest_grad_sq_le (k : ℕ) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ j : ℕ,
      ∫ x in slitDomain, ‖roomTestGrad j x‖ ^ 2 ≤ C_g * (roomRadius j) ^ 6 := by
  obtain ⟨M, hMpos, hM⟩ := exists_unitBump_grad_bound
  refine ⟨8 * M ^ 2 * ballConst, by positivity [ballConst_pos], fun j => ?_⟩
  have hint_lhs : IntegrableOn (fun x => ‖roomTestGrad j x‖ ^ 2) slitDomain volume :=
    (roomTestGrad_memLp j).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (Filter.Eventually.of_forall fun x => by simp)
  let Bw := Metric.ball (roomPole j) (2 * windowRadius j)
  have hint_rhs : IntegrableOn (Set.indicator Bw (fun _ => (M / windowRadius j) ^ 2))
      slitDomain volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const (hs := ((Measure.restrict_apply_le _ _).trans_lt (measure_ball_lt_top (μ := volume))).ne))
  have hle : ∫ x in slitDomain, ‖roomTestGrad j x‖ ^ 2 ≤
      ∫ x in slitDomain, Set.indicator Bw (fun _ => (M / windowRadius j) ^ 2) x := by
    refine MeasureTheory.integral_mono_ae hint_lhs hint_rhs ?_
    refine (ae_restrict_mem isOpen_slitDomain.measurableSet).mono fun x hx => ?_
    dsimp only
    by_cases hw : x ∈ Bw
    · rw [Set.indicator_of_mem hw]
      exact pow_le_pow_left₀ (norm_nonneg _) (roomTestGrad_norm_le j hM hx) 2
    · rw [Set.indicator_of_notMem hw, roomTestGrad_eq_zero_of_not_mem j hx hw, norm_zero, zero_pow (by norm_num)]
  have hwin_nn : 0 ≤ 2 * windowRadius j := mul_nonneg (by norm_num) (windowRadius_pos j).le
  calc ∫ x in slitDomain, ‖roomTestGrad j x‖ ^ 2
      ≤ ∫ x in slitDomain, Set.indicator Bw (fun _ => (M / windowRadius j) ^ 2) x := hle
    _ = ∫ x in Bw, (M / windowRadius j) ^ 2 ∂(dx slitDomain) :=
          MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet
    _ = (dx slitDomain Bw).toReal * (M / windowRadius j) ^ 2 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ (volume Bw).toReal * (M / windowRadius j) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono (measure_ball_lt_top (μ := volume)).ne
              (Measure.restrict_apply_le slitDomain Bw))
            (sq_nonneg _)
    _ = (2 * windowRadius j) ^ 3 * ballConst * (M / windowRadius j) ^ 2 := by
          rw [volume_ball_toReal _ hwin_nn]
    _ = 8 * M ^ 2 * ballConst * windowRadius j := by
          have hw : windowRadius j ≠ 0 := (windowRadius_pos j).ne'
          field_simp [hw]; ring
    _ = 8 * M ^ 2 * ballConst * (roomRadius j) ^ 6 := rfl

/-! ### Stage 2: Closed Hilbert space H^1(D) and variational Neumann resolvents R_lam -/

abbrev L2Vec (D : Set Point) := Lp Point 2 (dx D)
abbrev H1Ambient (D : Set Point) := WithLp 2 (L2 D × L2Vec D)

lemma test_fderiv_memLp {D : Set Point} {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (v : Point) :
    MemLp (fun x => fderiv ℝ φ x v) 2 (dx D) := by
  have hcont : Continuous (fun x => fderiv ℝ φ x v) :=
    ((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => by
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ x = 0 :=
        hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      exact hx (by simp [hfd])
  exact (hcont.memLp_of_hasCompactSupport (p := 2) (μ := volume) hcs).mono_measure Measure.restrict_le_self

lemma test_vec_memLp {D : Set Point} {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (v : Point) :
    MemLp (fun x => φ x • v) 2 (dx D) := by
  have hcont : Continuous (fun x => φ x • v) := hφ.continuous.smul continuous_const
  have hcs : HasCompactSupport (fun x => φ x • v) :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => by
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
  exact (hcont.memLp_of_hasCompactSupport (p := 2) (μ := volume) hcs).mono_measure Measure.restrict_le_self

lemma weakGradient_iff_inner {D : Set Point} (u : L2 D) (g : L2Vec D) :
    OMA.S_mo_279733.weakGradient D u g ↔
      ∀ (φ : Point → ℝ) (v : Point) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ),
        tsupport φ ⊆ D →
        ⟪u, (test_fderiv_memLp hφ hsupp v).toLp (fun x => fderiv ℝ φ x v)⟫_ℝ +
          ⟪g, (test_vec_memLp hφ hsupp v).toLp (fun x => φ x • v)⟫_ℝ = 0 := by
  constructor
  · intro ⟨_, hwg⟩ φ v hφ hsupp htsupp
    have h1 : ⟪u, (test_fderiv_memLp hφ hsupp v).toLp (fun x => fderiv ℝ φ x v)⟫_ℝ =
        ∫ x in D, u x * fderiv ℝ φ x v := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (test_fderiv_memLp (D := D) hφ hsupp v)] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ⟪g, (test_vec_memLp hφ hsupp v).toLp (fun x => φ x • v)⟫_ℝ =
        ∫ x in D, ⟪g x, v⟫_ℝ * φ x := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (test_vec_memLp (D := D) hφ hsupp v)] with x hx
      rw [hx, real_inner_smul_right, mul_comm]
    rw [h1, h2, hwg φ v hφ hsupp htsupp, neg_add_cancel]
  · intro hall
    refine ⟨Lp.memLp g, fun φ v hφ hsupp htsupp => ?_⟩
    have h0 := hall φ v hφ hsupp htsupp
    have h1 : ⟪u, (test_fderiv_memLp hφ hsupp v).toLp (fun x => fderiv ℝ φ x v)⟫_ℝ =
        ∫ x in D, u x * fderiv ℝ φ x v := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (test_fderiv_memLp (D := D) hφ hsupp v)] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ⟪g, (test_vec_memLp hφ hsupp v).toLp (fun x => φ x • v)⟫_ℝ =
        ∫ x in D, ⟪g x, v⟫_ℝ * φ x := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (test_vec_memLp (D := D) hφ hsupp v)] with x hx
      rw [hx, real_inner_smul_right, mul_comm]
    rw [h1, h2] at h0
    linarith

/-- Scaled Sobolev Hilbert space: pairs (u, g) with weakGradient D u (sqrt(2 * lam) • g).
The ambient WithLp-2 inner product is <u, v> + <g, h> = <u, v> + (1 / (2 * lam)) <grad u, grad v>. -/
def H1Scaled (D : Set Point) (lam : ℝ) : Submodule ℝ (H1Ambient D) where
  carrier := {p | OMA.S_mo_279733.weakGradient D p.ofLp.1 ((Real.sqrt (2 * lam) • p.ofLp.2 : L2Vec D))}
  zero_mem' := by
    rw [Set.mem_setOf_eq, weakGradient_iff_inner]
    intro φ v hφ hsupp _
    simp
  add_mem' := by
    intro p q hp hq
    rw [Set.mem_setOf_eq, weakGradient_iff_inner] at hp hq ⊢
    intro φ v hφ hsupp htsupp
    have h1 := hp φ v hφ hsupp htsupp
    have h2 := hq φ v hφ hsupp htsupp
    change ⟪p.ofLp.1 + q.ofLp.1, _⟫_ℝ + ⟪Real.sqrt (2 * lam) • (p.ofLp.2 + q.ofLp.2), _⟫_ℝ = 0
    rw [smul_add, inner_add_left, inner_add_left]
    linarith
  smul_mem' := by
    intro c p hp
    rw [Set.mem_setOf_eq, weakGradient_iff_inner] at hp ⊢
    intro φ v hφ hsupp htsupp
    have h1 := hp φ v hφ hsupp htsupp
    change ⟪c • p.ofLp.1, _⟫_ℝ + ⟪Real.sqrt (2 * lam) • (c • p.ofLp.2), _⟫_ℝ = 0
    rw [smul_comm, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    rw [← mul_add, h1, mul_zero]

structure TestPair (D : Set Point) where
  φ : Point → ℝ
  v : Point
  hφ : ContDiff ℝ ∞ φ
  hsupp : HasCompactSupport φ
  htsupp : tsupport φ ⊆ D

lemma continuous_fst_H1 (D : Set Point) : Continuous (fun p : H1Ambient D => p.ofLp.1) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun q hq => ?_⟩
  rw [dist_eq_norm] at hq ⊢
  have hle : ‖q.ofLp.1 - p.ofLp.1‖ ≤ ‖q - p‖ := by
    have hsq : ‖q - p‖ ^ 2 = ‖q.ofLp.1 - p.ofLp.1‖ ^ 2 + ‖q.ofLp.2 - p.ofLp.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (q - p), norm_nonneg (q.ofLp.1 - p.ofLp.1), sq_nonneg ‖q.ofLp.2 - p.ofLp.2‖]
  exact hle.trans_lt hq

lemma continuous_snd_H1 (D : Set Point) : Continuous (fun p : H1Ambient D => p.ofLp.2) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun q hq => ?_⟩
  rw [dist_eq_norm] at hq ⊢
  have hle : ‖q.ofLp.2 - p.ofLp.2‖ ≤ ‖q - p‖ := by
    have hsq : ‖q - p‖ ^ 2 = ‖q.ofLp.1 - p.ofLp.1‖ ^ 2 + ‖q.ofLp.2 - p.ofLp.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (q - p), norm_nonneg (q.ofLp.2 - p.ofLp.2), sq_nonneg ‖q.ofLp.1 - p.ofLp.1‖]
  exact hle.trans_lt hq

lemma isClosed_H1Scaled (D : Set Point) (lam : ℝ) : IsClosed (H1Scaled D lam : Set (H1Ambient D)) := by
  have heq : (H1Scaled D lam : Set (H1Ambient D)) =
      ⋂ tp : TestPair D,
        {p : H1Ambient D |
          ⟪p.ofLp.1, (test_fderiv_memLp tp.hφ tp.hsupp tp.v).toLp (fun x => fderiv ℝ tp.φ x tp.v)⟫_ℝ +
            ⟪Real.sqrt (2 * lam) • p.ofLp.2, (test_vec_memLp tp.hφ tp.hsupp tp.v).toLp (fun x => tp.φ x • tp.v)⟫_ℝ = 0} := by
    ext p
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq]
    have hmem : p ∈ H1Scaled D lam ↔
        OMA.S_mo_279733.weakGradient D p.ofLp.1 ((Real.sqrt (2 * lam) • p.ofLp.2 : L2Vec D)) := Iff.rfl
    rw [hmem, weakGradient_iff_inner]
    exact ⟨fun h tp => h tp.φ tp.v tp.hφ tp.hsupp tp.htsupp,
      fun h φ v hφ hsupp htsupp => h ⟨φ, v, hφ, hsupp, htsupp⟩⟩
  rw [heq]
  refine isClosed_iInter fun tp => ?_
  have h1 : Continuous (fun p : H1Ambient D =>
      ⟪p.ofLp.1, (test_fderiv_memLp (D := D) tp.hφ tp.hsupp tp.v).toLp (fun x => fderiv ℝ tp.φ x tp.v)⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) (continuous_fst_H1 D) continuous_const
  have h2 : Continuous (fun p : H1Ambient D =>
      ⟪Real.sqrt (2 * lam) • p.ofLp.2, (test_vec_memLp (D := D) tp.hφ tp.hsupp tp.v).toLp (fun x => tp.φ x • tp.v)⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) ((continuous_snd_H1 D).const_smul (Real.sqrt (2 * lam))) continuous_const
  exact isClosed_eq (h1.add h2) continuous_const

instance instCompleteSpaceH1Scaled (D : Set Point) (lam : ℝ) : CompleteSpace (H1Scaled D lam) :=
  (isClosed_H1Scaled D lam).completeSpace_coe

/-- Variational resolvent (u, g_scaled) in H1Scaled D lam for lam > 0 and f in L2 D. -/
def resolventPair (D : Set Point) (lam : ℝ) (f : L2 D) : H1Scaled D lam :=
  let L : H1Scaled D lam →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun p => lam⁻¹ * ⟪f, p.1.ofLp.1⟫_ℝ
          map_add' := fun p q => by
            change lam⁻¹ * ⟪f, p.1.ofLp.1 + q.1.ofLp.1⟫_ℝ = _
            rw [inner_add_right, mul_add]
          map_smul' := fun c p => by
            change lam⁻¹ * ⟪f, c • p.1.ofLp.1⟫_ℝ = _
            rw [inner_smul_right]; simp; ring }
      cont := continuous_const.mul (continuous_const.inner ((continuous_fst_H1 D).comp continuous_subtype_val)) }
  (InnerProductSpace.toDual ℝ (H1Scaled D lam)).symm L

def resolventFun (D : Set Point) (lam : ℝ) (f : L2 D) : L2 D :=
  (resolventPair D lam f).1.ofLp.1

def resolventGrad (D : Set Point) (lam : ℝ) (f : L2 D) : L2Vec D :=
  Real.sqrt (2 * lam) • (resolventPair D lam f).1.ofLp.2

lemma resolvent_weakGradient (D : Set Point) (lam : ℝ) (f : L2 D) :
    OMA.S_mo_279733.weakGradient D (resolventFun D lam f) (resolventGrad D lam f) :=
  (resolventPair D lam f).2

lemma resolvent_var_eq (D : Set Point) {lam : ℝ} (hlam : 0 < lam) (f : L2 D)
    {v : L2 D} {h : Point → Point} (hvh : OMA.S_mo_279733.weakGradient D v h) :
    lam * ⟪resolventFun D lam f, v⟫_ℝ +
      (1 / 2 : ℝ) * (∫ x in D, ⟪resolventGrad D lam f x, h x⟫_ℝ) = ⟪f, v⟫_ℝ := by
  let hL2 : L2Vec D := hvh.1.toLp h
  have hs_pos : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (by positivity)
  let q : H1Ambient D := WithLp.toLp 2 (v, (Real.sqrt (2 * lam))⁻¹ • hL2)
  have hq_mem : q ∈ H1Scaled D lam := by
    change OMA.S_mo_279733.weakGradient D q.ofLp.1 ((Real.sqrt (2 * lam) • q.ofLp.2 : L2Vec D))
    simp only [q, WithLp.ofLp_toLp]
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    refine ⟨Lp.memLp hL2, fun φ w hφ hsupp htsupp => ?_⟩
    rw [hvh.2 φ w hφ hsupp htsupp]
    congr 1
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hvh.1] with x hx
    rw [hx]
  have heq : ⟪resolventPair D lam f, ⟨q, hq_mem⟩⟫_ℝ = lam⁻¹ * ⟪f, v⟫_ℝ := by
    unfold resolventPair
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hinner : ⟪resolventPair D lam f, ⟨q, hq_mem⟩⟫_ℝ =
      ⟪resolventFun D lam f, v⟫_ℝ +
        (2 * lam)⁻¹ * ⟪resolventGrad D lam f, hL2⟫_ℝ := by
    change ⟪(resolventPair D lam f).1, q⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
    simp only [q, WithLp.ofLp_toLp, resolventFun, resolventGrad]
    congr 1
    rw [inner_smul_right, inner_smul_left]
    simp only [conj_trivial]
    have hne : Real.sqrt (2 * lam) ≠ 0 := hs_pos.ne'
    field_simp [hne]
    rw [Real.sq_sqrt (by positivity)]
  rw [hinner] at heq
  have hgrad_int : ⟪resolventGrad D lam f, hL2⟫_ℝ = ∫ x in D, ⟪resolventGrad D lam f x, h x⟫_ℝ := by
    rw [L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hvh.1] with x hx
    rw [hx]
  rw [hgrad_int] at heq
  have hmul := congrArg (fun z : ℝ => lam * z) heq
  field_simp [hlam.ne'] at hmul
  linarith

lemma resolvent_var_eq_L2Vec (D : Set Point) {lam : ℝ} (hlam : 0 < lam) (f : L2 D)
    {v : L2 D} {h : L2Vec D} (hvh : OMA.S_mo_279733.weakGradient D v h) :
    lam * ⟪resolventFun D lam f, v⟫_ℝ + (1 / 2 : ℝ) * ⟪resolventGrad D lam f, h⟫_ℝ = ⟪f, v⟫_ℝ := by
  simpa [L2.inner_def] using resolvent_var_eq D hlam f hvh

lemma resolventFun_norm_le (D : Set Point) {lam : ℝ} (hlam : 0 < lam) (f : L2 D) :
    ‖resolventFun D lam f‖ ≤ lam⁻¹ * ‖f‖ := by
  have heq := resolvent_var_eq_L2Vec D hlam f (resolvent_weakGradient D lam f)
  have h1 : lam * ‖resolventFun D lam f‖ ^ 2 ≤ ⟪f, resolventFun D lam f⟫_ℝ := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪resolventGrad D lam f, resolventGrad D lam f⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]; positivity
    rw [real_inner_self_eq_norm_sq] at heq
    linarith
  have hcs : ⟪f, resolventFun D lam f⟫_ℝ ≤ ‖f‖ * ‖resolventFun D lam f‖ :=
    real_inner_le_norm _ _
  have hsq : lam * ‖resolventFun D lam f‖ ^ 2 ≤ ‖f‖ * ‖resolventFun D lam f‖ := h1.trans hcs
  by_cases hz : ‖resolventFun D lam f‖ = 0
  · rw [hz]; positivity
  · have hpos : 0 < ‖resolventFun D lam f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hle : lam * ‖resolventFun D lam f‖ ≤ ‖f‖ := by nlinarith
    rw [le_inv_mul_iff₀ hlam] at *
    · exact hle
    -- wait: we want ‖u‖ ≤ lam⁻¹ * ‖f‖, i.e., mul_le_mul_of_nonneg_left hle (inv_nonneg ...)
  all_goals exact (by
    have hle : lam * ‖resolventFun D lam f‖ ≤ ‖f‖ := by nlinarith
    calc ‖resolventFun D lam f‖ = lam⁻¹ * (lam * ‖resolventFun D lam f‖) := by field_simp [hlam.ne']
      _ ≤ lam⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlam.le))

lemma resolvent_add (D : Set Point) {lam : ℝ} (hlam : 0 < lam) (f g : L2 D) :
    resolventFun D lam (f + g) = resolventFun D lam f + resolventFun D lam g := by
  set du : L2 D := resolventFun D lam (f + g) - (resolventFun D lam f + resolventFun D lam g)
  set dg : L2Vec D := resolventGrad D lam (f + g) - (resolventGrad D lam f + resolventGrad D lam g)
  have hu : OMA.S_mo_279733.weakGradient D du dg := by
    rw [weakGradient_iff_inner]
    intro φ v hφ hsupp htsupp
    have h1 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D lam (f + g)) φ v hφ hsupp htsupp
    have h2 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D lam f) φ v hφ hsupp htsupp
    have h3 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D lam g) φ v hφ hsupp htsupp
    simp only [du, dg, inner_sub_left, inner_add_left]
    linarith
  have e1 := resolvent_var_eq_L2Vec D hlam (f + g) hu
  have e2 := resolvent_var_eq_L2Vec D hlam f hu
  have e3 := resolvent_var_eq_L2Vec D hlam g hu
  have hzero : lam * ‖du‖ ^ 2 + (1 / 2 : ℝ) * ‖dg‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hdu1 : ⟪du, du⟫_ℝ = ⟪resolventFun D lam (f + g), du⟫_ℝ -
        (⟪resolventFun D lam f, du⟫_ℝ + ⟪resolventFun D lam g, du⟫_ℝ) := by
      simp only [du, inner_sub_left, inner_add_left]
    have hdg1 : ⟪dg, dg⟫_ℝ = ⟪resolventGrad D lam (f + g), dg⟫_ℝ -
        (⟪resolventGrad D lam f, dg⟫_ℝ + ⟪resolventGrad D lam g, dg⟫_ℝ) := by
      simp only [dg, inner_sub_left, inner_add_left]
    have hf : ⟪f + g, du⟫_ℝ = ⟪f, du⟫_ℝ + ⟪g, du⟫_ℝ := inner_add_left _ _ _
    rw [hdu1, hdg1]
    linear_combination e1 - e2 - e3 + hf
  have hnorm0 : ‖du‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖dg‖, sq_nonneg ‖du‖])
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

lemma resolvent_smul (D : Set Point) {lam : ℝ} (hlam : 0 < lam) (c : ℝ) (f : L2 D) :
    resolventFun D lam (c • f) = c • resolventFun D lam f := by
  set du : L2 D := resolventFun D lam (c • f) - c • resolventFun D lam f
  set dg : L2Vec D := resolventGrad D lam (c • f) - c • resolventGrad D lam f
  have hu : OMA.S_mo_279733.weakGradient D du dg := by
    rw [weakGradient_iff_inner]
    intro φ v hφ hsupp htsupp
    have h1 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D lam (c • f)) φ v hφ hsupp htsupp
    have h2 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D lam f) φ v hφ hsupp htsupp
    simp only [du, dg, inner_sub_left, inner_smul_left, conj_trivial]
    have hmul : c * ⟪resolventFun D lam f, (test_fderiv_memLp hφ hsupp v).toLp (fun x => fderiv ℝ φ x v)⟫_ℝ +
        c * ⟪resolventGrad D lam f, (test_vec_memLp hφ hsupp v).toLp (fun x => φ x • v)⟫_ℝ = 0 := by
      rw [← mul_add, h2, mul_zero]
    linarith
  have e1 := resolvent_var_eq_L2Vec D hlam (c • f) hu
  have e2 := resolvent_var_eq_L2Vec D hlam f hu
  have hzero : lam * ‖du‖ ^ 2 + (1 / 2 : ℝ) * ‖dg‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hdu1 : ⟪du, du⟫_ℝ = ⟪resolventFun D lam (c • f), du⟫_ℝ - c * ⟪resolventFun D lam f, du⟫_ℝ := by
      simp only [du, inner_sub_left, inner_smul_left, conj_trivial]
    have hdg1 : ⟪dg, dg⟫_ℝ = ⟪resolventGrad D lam (c • f), dg⟫_ℝ - c * ⟪resolventGrad D lam f, dg⟫_ℝ := by
      simp only [dg, inner_sub_left, inner_smul_left, conj_trivial]
    have hf : ⟪c • f, du⟫_ℝ = c * ⟪f, du⟫_ℝ := by simp [inner_smul_left]
    rw [hdu1, hdg1]
    linear_combination e1 - c * e2 + hf
  have hnorm0 : ‖du‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖dg‖, sq_nonneg ‖du‖])
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

def Rop (D : Set Point) (lam : ℝ) (hlam : 0 < lam) : L2 D →L[ℝ] L2 D :=
  LinearMap.mkContinuous
    { toFun := resolventFun D lam
      map_add' := resolvent_add D hlam
      map_smul' := fun c f => by simpa using resolvent_smul D hlam c f }
    lam⁻¹ (resolventFun_norm_le D hlam)

lemma Rop_norm_le (D : Set Point) {lam : ℝ} (hlam : 0 < lam) : ‖Rop D lam hlam‖ ≤ lam⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hlam.le) _

lemma Rop_symm (D : Set Point) {lam : ℝ} (hlam : 0 < lam) (f g : L2 D) :
    ⟪Rop D lam hlam f, g⟫_ℝ = ⟪f, Rop D lam hlam g⟫_ℝ := by
  have e1 := resolvent_var_eq_L2Vec D hlam f (resolvent_weakGradient D lam g)
  have e2 := resolvent_var_eq_L2Vec D hlam g (resolvent_weakGradient D lam f)
  change ⟪resolventFun D lam f, g⟫_ℝ = ⟪f, resolventFun D lam g⟫_ℝ
  have h1 : ⟪resolventFun D lam g, resolventFun D lam f⟫_ℝ =
      ⟪resolventFun D lam f, resolventFun D lam g⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪resolventGrad D lam g, resolventGrad D lam f⟫_ℝ =
      ⟪resolventGrad D lam f, resolventGrad D lam g⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪resolventFun D lam f, g⟫_ℝ = ⟪g, resolventFun D lam f⟫_ℝ := real_inner_comm _ _
  nlinarith

lemma Rop_self_nonneg (D : Set Point) {lam : ℝ} (hlam : 0 < lam) (f : L2 D) :
    0 ≤ ⟪Rop D lam hlam f, f⟫_ℝ := by
  have e := resolvent_var_eq_L2Vec D hlam f (resolvent_weakGradient D lam f)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  rw [real_inner_comm]
  change 0 ≤ ⟪f, resolventFun D lam f⟫_ℝ
  nlinarith [sq_nonneg ‖resolventFun D lam f‖, sq_nonneg ‖resolventGrad D lam f‖]

lemma Rop_resolvent_eq (D : Set Point) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (f : L2 D) :
    Rop D lam hlam f - Rop D mu hmu f = (mu - lam) • Rop D lam hlam (Rop D mu hmu f) := by
  set du : L2 D := resolventFun D lam f - resolventFun D mu f - (mu - lam) • resolventFun D lam (resolventFun D mu f)
  set dg : L2Vec D := resolventGrad D lam f - resolventGrad D mu f - (mu - lam) • resolventGrad D lam (resolventFun D mu f)
  have hw_lhs : OMA.S_mo_279733.weakGradient D du dg := by
    rw [weakGradient_iff_inner]
    intro φ v hφ hsupp htsupp
    have h1 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D lam f) φ v hφ hsupp htsupp
    have h2 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D mu f) φ v hφ hsupp htsupp
    have h3 := (weakGradient_iff_inner _ _).mp (resolvent_weakGradient D lam (resolventFun D mu f)) φ v hφ hsupp htsupp
    simp only [du, dg, inner_sub_left, inner_smul_left, conj_trivial]
    have hm3 : (mu - lam) * ⟪resolventFun D lam (resolventFun D mu f), (test_fderiv_memLp hφ hsupp v).toLp (fun x => fderiv ℝ φ x v)⟫_ℝ +
        (mu - lam) * ⟪resolventGrad D lam (resolventFun D mu f), (test_vec_memLp hφ hsupp v).toLp (fun x => φ x • v)⟫_ℝ = 0 := by
      rw [← mul_add, h3, mul_zero]
    linarith
  have e1 := resolvent_var_eq_L2Vec D hlam f hw_lhs
  have e2 := resolvent_var_eq_L2Vec D hmu f hw_lhs
  have e3 := resolvent_var_eq_L2Vec D hlam (resolventFun D mu f) hw_lhs
  have hzero : lam * ‖du‖ ^ 2 + (1 / 2 : ℝ) * ‖dg‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hdu1 : ⟪du, du⟫_ℝ = ⟪resolventFun D lam f, du⟫_ℝ - ⟪resolventFun D mu f, du⟫_ℝ -
        (mu - lam) * ⟪resolventFun D lam (resolventFun D mu f), du⟫_ℝ := by
      simp only [du, inner_sub_left, inner_smul_left, conj_trivial]
    have hdg1 : ⟪dg, dg⟫_ℝ = ⟪resolventGrad D lam f, dg⟫_ℝ - ⟪resolventGrad D mu f, dg⟫_ℝ -
        (mu - lam) * ⟪resolventGrad D lam (resolventFun D mu f), dg⟫_ℝ := by
      simp only [dg, inner_sub_left, inner_smul_left, conj_trivial]
    rw [hdu1, hdg1]
    linear_combination e1 - e2 - (mu - lam) * e3
  have hnorm0 : ‖du‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖dg‖, sq_nonneg ‖du‖])
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

lemma Rop_comm (D : Set Point) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Commute (Rop D lam hlam) (Rop D mu hmu) := by
  refine ContinuousLinearMap.ext fun f => ?_
  change Rop D lam hlam (Rop D mu hmu f) = Rop D mu hmu (Rop D lam hlam f)
  by_cases hlm : lam = mu
  · subst hlm; rfl
  · have h1 := Rop_resolvent_eq D hlam hmu f
    have h2 := Rop_resolvent_eq D hmu hlam f
    have hsum : (mu - lam) • (Rop D lam hlam (Rop D mu hmu f) - Rop D mu hmu (Rop D lam hlam f)) = 0 := by
      rw [smul_sub, ← h1]
      have h2' : (mu - lam) • Rop D mu hmu (Rop D lam hlam f) =
          -(Rop D mu hmu f - Rop D lam hlam f) := by
        rw [h2, ← neg_smul, neg_sub]
      rw [h2']; abel
    have hne : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm)
    rcases smul_eq_zero.mp hsum with h0 | hdiff
    · exact absurd h0 hne
    · exact sub_eq_zero.mp hdiff

/-! ### Stage 2b: 3D smooth mollifiers, density of C_c^inf(D) and range(R_1), and n * R_n -> I -/

def stdBump : ContDiffBump (0 : Point) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def molMass (ε : ℝ) : ℝ := ∫ y : Point, stdBump (ε⁻¹ • y)

def molKernel (ε : ℝ) (y : Point) : ℝ := (molMass ε)⁻¹ * stdBump (ε⁻¹ • y)

def mol (ε : ℝ) (f : Point → ℝ) (x : Point) : ℝ := ∫ y : Point, molKernel ε y * f (x - y)

lemma stdBump_scaled_contDiff {ε : ℝ} : ContDiff ℝ ∞ (fun y : Point => stdBump (ε⁻¹ • y)) :=
  (stdBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul ε⁻¹)

lemma stdBump_scaled_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun y : Point => stdBump (ε⁻¹ • y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point) ε) fun y hy => ?_
  by_contra hnot
  have hgt : ε < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
  have hdist : 1 ≤ dist (ε⁻¹ • y) (0 : Point) := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε),
      le_inv_mul_iff₀ hε, mul_one]
    exact hgt.le
  exact hy (stdBump.zero_of_le_dist (by simpa [stdBump] using hdist))

lemma molMass_pos {ε : ℝ} (hε : 0 < ε) : 0 < molMass ε := by
  unfold molMass
  have hint : Integrable (fun y : Point => stdBump (ε⁻¹ • y)) volume :=
    stdBump_scaled_contDiff.continuous.integrable_of_hasCompactSupport
      (stdBump_scaled_hasCompactSupport hε)
  have hball_le : ∫ y in Metric.ball (0 : Point) (ε / 2), (1 : ℝ) ≤
      ∫ y : Point, stdBump (ε⁻¹ • y) := by
    calc ∫ y in Metric.ball (0 : Point) (ε / 2), (1 : ℝ)
        = ∫ y in Metric.ball (0 : Point) (ε / 2), stdBump (ε⁻¹ • y) := by
            refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
            symm
            refine stdBump.one_of_mem_closedBall ?_
            simp only [stdBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε]
            have h1 : ‖y‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
            linarith
      _ ≤ ∫ y : Point, stdBump (ε⁻¹ • y) :=
            MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => stdBump.nonneg)
  have hpos_ball : 0 < ∫ y in Metric.ball (0 : Point) (ε / 2), (1 : ℝ) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      volume_ball_toReal _ (by positivity)]
    exact mul_pos (pow_pos (by positivity) 3) ballConst_pos
  exact hpos_ball.trans_le hball_le

lemma molKernel_nonneg {ε : ℝ} (hε : 0 < ε) (y : Point) : 0 ≤ molKernel ε y :=
  mul_nonneg (inv_nonneg.mpr (molMass_pos hε).le) stdBump.nonneg

lemma molKernel_contDiff {ε : ℝ} : ContDiff ℝ ∞ (molKernel ε) :=
  contDiff_const.mul stdBump_scaled_contDiff

lemma molKernel_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (molKernel ε) :=
  (stdBump_scaled_hasCompactSupport hε).mul_left

lemma molKernel_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {y : Point} (hy : ε ≤ ‖y‖) :
    molKernel ε y = 0 := by
  unfold molKernel
  have hdist : 1 ≤ dist (ε⁻¹ • y) (0 : Point) := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε),
      le_inv_mul_iff₀ hε, mul_one]
    exact hy
  rw [stdBump.zero_of_le_dist (by simpa [stdBump] using hdist), mul_zero]

lemma molKernel_integral {ε : ℝ} (hε : 0 < ε) : ∫ y : Point, molKernel ε y = 1 := by
  unfold molKernel
  rw [MeasureTheory.integral_const_mul]
  exact inv_mul_cancel₀ (molMass_pos hε).ne'

lemma molKernel_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (molKernel ε) volume :=
  molKernel_contDiff.continuous.integrable_of_hasCompactSupport (molKernel_hasCompactSupport hε)

lemma mol_eq_sub {ε : ℝ} (f : Point → ℝ) (x : Point) :
    mol ε f x = ∫ y : Point, molKernel ε (x - y) * f y := by
  unfold mol
  have h := MeasureTheory.integral_sub_left_eq_self (fun y : Point => molKernel ε y * f (x - y)) volume x
  simpa [sub_sub_cancel] using h.symm

lemma measurePreserving_shear_sub :
    MeasurePreserving (fun p : Point × Point => (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (fun p : Point × Point => (p.1 - p.2, p.2)) :=
    (measurable_fst.sub measurable_snd).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  have h1 : (volume.prod volume) ((fun p : Point × Point => (p.1 - p.2, p.2)) ⁻¹' s) =
      ∫⁻ y : Point, ∫⁻ x : Point, s.indicator 1 (x - y, y) := by
    rw [← MeasureTheory.lintegral_indicator_one (hm hs),
      MeasureTheory.lintegral_prod_symm _ (measurable_one.indicator (hm hs)).aemeasurable]
    rfl
  have h2 : (volume.prod volume) s = ∫⁻ y : Point, ∫⁻ x : Point, s.indicator 1 (x, y) := by
    rw [← MeasureTheory.lintegral_indicator_one hs,
      MeasureTheory.lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
  rw [h1, h2]
  congr 1; ext y
  exact MeasureTheory.lintegral_sub_right_eq_self (fun x => s.indicator 1 (x, y)) y

lemma mol_memLp_and_norm_le {ε : ℝ} (hε : 0 < ε) {f : Point → ℝ} (hf : MemLp f 2 volume) :
    MemLp (mol ε f) 2 volume ∧
      (∫ x : Point, (mol ε f x) ^ 2) ≤ ∫ x : Point, (f x) ^ 2 := by
  have hker_int := molKernel_integrable hε
  have hbd : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, molKernel ε y ≤ K := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) ε).exists_bound_of_continuousOn
      molKernel_contDiff.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : Point) ε
    · have := hC y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (molKernel_nonneg hε y)] at this
      exact this.trans (le_max_left _ _)
    · have hgt : ε < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      rw [molKernel_zero_of_norm_ge hε hgt.le]
      exact le_max_right _ _
  obtain ⟨K, hK0, hK⟩ := hbd
  have hker_sq : ∀ x : Point, Integrable (fun y : Point => molKernel ε y * (f (x - y)) ^ 2) volume := by
    intro x
    have hf_sub : Integrable (fun y : Point => (f (x - y)) ^ 2) volume :=
      hf.integrable_sq.comp_sub_left x
    refine (hf_sub.const_mul K).mono' ?_ ?_
    · exact (molKernel_contDiff.continuous.aestronglyMeasurable).mul
        ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).pow 2)
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (molKernel_nonneg hε y) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hK y) (sq_nonneg _)
  have hcs_pt : ∀ x : Point, (mol ε f x) ^ 2 ≤ ∫ y : Point, molKernel ε y * (f (x - y)) ^ 2 := by
    intro x
    have hmul_int : Integrable (fun y : Point => molKernel ε y * f (x - y)) volume := by
      refine (hker_int.add (hker_sq x)).mono' ?_ ?_
      · exact (molKernel_contDiff.continuous.aestronglyMeasurable).mul
          (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      · filter_upwards with y
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molKernel_nonneg hε y)]
        have := sq_nonneg (|f (x - y)| - 1)
        nlinarith [sq_abs (f (x - y)), molKernel_nonneg hε y]
    set c := mol ε f x
    have hnn : 0 ≤ ∫ y : Point,
        (molKernel ε y * (f (x - y)) ^ 2 - 2 * c * (molKernel ε y * f (x - y)) + c ^ 2 * molKernel ε y) := by
      refine MeasureTheory.integral_nonneg fun y => ?_
      have heq : molKernel ε y * (f (x - y)) ^ 2 - 2 * c * (molKernel ε y * f (x - y)) + c ^ 2 * molKernel ε y =
          molKernel ε y * (f (x - y) - c) ^ 2 := by ring
      rw [heq]
      exact mul_nonneg (molKernel_nonneg hε y) (sq_nonneg _)
    have hsub_int : Integrable
        (fun y : Point => molKernel ε y * (f (x - y)) ^ 2 - 2 * c * (molKernel ε y * f (x - y))) volume :=
      (hker_sq x).sub (hmul_int.const_mul (2 * c))
    rw [MeasureTheory.integral_add hsub_int (hker_int.const_mul (c ^ 2)),
      MeasureTheory.integral_sub (hker_sq x) (hmul_int.const_mul (2 * c)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      molKernel_integral hε] at hnn
    have hmul_eq : (∫ y : Point, molKernel ε y * f (x - y)) = c := rfl
    rw [hmul_eq] at hnn
    linarith
  have hprod_int : Integrable (fun p : Point × Point => molKernel ε p.2 * (f (p.1 - p.2)) ^ 2)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Point × Point => molKernel ε p.2 * (f (p.1 - p.2)) ^ 2)
        (volume.prod volume) :=
      (molKernel_contDiff.continuous.comp continuous_snd).aestronglyMeasurable.mul
        (((hf.aestronglyMeasurable.pow 2).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
            measurePreserving_shear_sub.quasiMeasurePreserving)
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · exact ((hf.integrable_sq).comp_sub_right y).const_mul (molKernel ε y)
    · have hnorm_eq : ∀ y : Point,
          ∫ x : Point, ‖molKernel ε y * (f (x - y)) ^ 2‖ = molKernel ε y * ∫ x : Point, (f x) ^ 2 := by
        intro y
        have h1 : (fun x : Point => ‖molKernel ε y * (f (x - y)) ^ 2‖) =
            fun x => molKernel ε y * (f (x - y)) ^ 2 := by
          ext x
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (molKernel_nonneg hε y) (sq_nonneg _))]
        rw [h1, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => (f z) ^ 2) y]
      simp_rw [hnorm_eq]
      exact hker_int.mul_const _
  have hmeas_mol : AEStronglyMeasurable (mol ε f) volume := by
    have h1 : AEStronglyMeasurable (fun p : Point × Point => molKernel ε p.2 * f (p.1 - p.2))
        (volume.prod volume) :=
      (molKernel_contDiff.continuous.comp continuous_snd).aestronglyMeasurable.mul
        ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
            measurePreserving_shear_sub.quasiMeasurePreserving)
    exact h1.integral_prod_right'
  have hint_sq_mol : Integrable (fun x : Point => (mol ε f x) ^ 2) volume := by
    refine (hprod_int.integral_prod_left).mono' (hmeas_mol.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcs_pt x
  have hmem : MemLp (mol ε f) 2 volume := by
    rw [memLp_two_iff_integrable_sq hmeas_mol]
    exact hint_sq_mol
  refine ⟨hmem, ?_⟩
  calc ∫ x : Point, (mol ε f x) ^ 2
      ≤ ∫ x : Point, ∫ y : Point, molKernel ε y * (f (x - y)) ^ 2 :=
        MeasureTheory.integral_mono hint_sq_mol hprod_int.integral_prod_left hcs_pt
    _ = ∫ y : Point, ∫ x : Point, molKernel ε y * (f (x - y)) ^ 2 :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ y : Point, molKernel ε y * ∫ x : Point, (f x) ^ 2 := by
        congr 1; ext y
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => (f z) ^ 2) y]
    _ = (∫ y : Point, molKernel ε y) * ∫ x : Point, (f x) ^ 2 :=
        MeasureTheory.integral_mul_const _ _
    _ = ∫ x : Point, (f x) ^ 2 := by rw [molKernel_integral hε, one_mul]

lemma tendsto_mol_l2 {f : Point → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ => ∫ x : Point, (mol ((n + 1 : ℝ)⁻¹) f x - f x) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ' : 0 < Real.sqrt δ / 4 := by positivity
  obtain ⟨g, hg_supp, hg_err, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr hδ').ne'
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall (0 : Point)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 0]
  have hvol_pos : 0 < (volume (Metric.ball (0 : Point) (R + 1))).toReal := by
    rw [volume_ball_toReal _ (by positivity)]
    exact mul_pos (pow_pos (by positivity) 3) ballConst_pos
  have hη_pos : 0 < (Real.sqrt δ / 4) / Real.sqrt (volume (Metric.ball (0 : Point) (R + 1))).toReal := by
    positivity
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp hg_uc _ hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (max ρ⁻¹ 1)
  refine ⟨N, fun n hn => ?_⟩
  set ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_lt_ρ : ε < ρ := by
    have h1 : ρ⁻¹ < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [le_max_left ρ⁻¹ 1]
    rw [inv_lt_iff_one_lt_mul₀ hρ_pos] at h1
    rw [show ε = ((n : ℝ) + 1)⁻¹ from rfl, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  have hε_le_one : ε ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_le_one_of_one_le₀ h1
  have hmol_g_diff : ∫ x : Point, (mol ε g x - g x) ^ 2 ≤ (Real.sqrt δ / 4) ^ 2 := by
    have hpt : ∀ x : Point, |mol ε g x - g x| ≤
        Set.indicator (Metric.ball (0 : Point) (R + 1))
          (fun _ => (Real.sqrt δ / 4) / Real.sqrt (volume (Metric.ball (0 : Point) (R + 1))).toReal) x := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Point) (R + 1)
      · rw [Set.indicator_of_mem hx]
        have hdiff_eq : mol ε g x - g x = ∫ y : Point, molKernel ε y * (g (x - y) - g x) := by
          unfold mol
          have h1 : g x = ∫ y : Point, molKernel ε y * g x := by
            rw [MeasureTheory.integral_mul_const, molKernel_integral hε_pos, one_mul]
          conv_lhs => rw [h1]
          have hint1 : Integrable (fun y : Point => molKernel ε y * g (x - y)) volume := by
            obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_cont
            refine ((molKernel_integrable hε_pos).const_mul (max M 0)).mono' ?_ ?_
            · exact (molKernel_contDiff.continuous.mul (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
            · filter_upwards with y
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molKernel_nonneg hε_pos y), mul_comm]
              exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (molKernel_nonneg hε_pos y)
          have hint2 : Integrable (fun y : Point => molKernel ε y * g x) volume :=
            (molKernel_integrable hε_pos).mul_const (g x)
          rw [← MeasureTheory.integral_sub hint1 hint2]
          congr 1; ext y; ring
        rw [hdiff_eq]
        have hle_int : |∫ y : Point, molKernel ε y * (g (x - y) - g x)| ≤
            ∫ y : Point, molKernel ε y * ((Real.sqrt δ / 4) / Real.sqrt (volume (Metric.ball (0 : Point) (R + 1))).toReal) := by
          refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
          refine MeasureTheory.integral_mono_ae ?_ ((molKernel_integrable hε_pos).mul_const _) ?_
          · have hint1 : Integrable (fun y : Point => molKernel ε y * (g (x - y) - g x)) volume := by
              obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_cont
              refine ((molKernel_integrable hε_pos).const_mul (2 * max M 0)).mono' ?_ ?_
              · exact (molKernel_contDiff.continuous.mul ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).aestronglyMeasurable
              · filter_upwards with y
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molKernel_nonneg hε_pos y)]
                have hsub : |g (x - y) - g x| ≤ 2 * max M 0 := by
                  calc |g (x - y) - g x| ≤ |g (x - y)| + |g x| := abs_sub _ _
                    _ ≤ max M 0 + max M 0 := add_le_add ((hM _).trans (le_max_left _ _)) ((hM _).trans (le_max_left _ _))
                    _ = 2 * max M 0 := by ring
                nlinarith [molKernel_nonneg hε_pos y]
            exact hint1.abs
          · filter_upwards with y
            rw [abs_mul, abs_of_nonneg (molKernel_nonneg hε_pos y)]
            by_cases hy : ‖y‖ < ε
            · have hdist : dist (x - y) x < ρ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans hε_lt_ρ
              have hgd : |g (x - y) - g x| <
                  (Real.sqrt δ / 4) / Real.sqrt (volume (Metric.ball (0 : Point) (R + 1))).toReal := by
                simpa [Real.dist_eq] using hρ hdist
              exact mul_le_mul_of_nonneg_left hgd.le (molKernel_nonneg hε_pos y)
            · push Not at hy
              rw [molKernel_zero_of_norm_ge hε_pos hy, zero_mul, zero_mul]
        rw [MeasureTheory.integral_mul_const, molKernel_integral hε_pos, one_mul] at hle_int
        exact hle_int
      · rw [Set.indicator_of_notMem hx]
        have hx_big : R + 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hgx0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
          have : R₀ ≤ max R₀ 0 := le_max_left _ _
          dsimp only [R] at hx_big; linarith
        have hmol0 : mol ε g x = 0 := by
          unfold mol
          refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : ‖y‖ < ε
          · have hgx : g (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
              have h1 : ‖x - y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
              have h2 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
              have : R₀ ≤ max R₀ 0 := le_max_left _ _
              dsimp only [R] at hx_big; linarith
            simp [hgx]
          · push Not at hy
            simp [molKernel_zero_of_norm_ge hε_pos hy]
        rw [hmol0, hgx0, sub_zero, abs_zero]
    have hsq_int : Integrable (fun x : Point => (mol ε g x - g x) ^ 2) volume :=
      ((mol_memLp_and_norm_le hε_pos hg_mem).1.sub hg_mem).integrable_sq
    let η := (Real.sqrt δ / 4) / Real.sqrt (volume (Metric.ball (0 : Point) (R + 1))).toReal
    have hind_int : Integrable (Set.indicator (Metric.ball (0 : Point) (R + 1)) (fun _ => η ^ 2)) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const (hs := (measure_ball_lt_top (μ := volume)).ne))
    calc ∫ x : Point, (mol ε g x - g x) ^ 2
        ≤ ∫ x : Point, Set.indicator (Metric.ball (0 : Point) (R + 1)) (fun _ => η ^ 2) x := by
          refine MeasureTheory.integral_mono hsq_int hind_int fun x => ?_
          have hp := hpt x
          by_cases hx : x ∈ Metric.ball (0 : Point) (R + 1)
          · rw [Set.indicator_of_mem hx] at hp ⊢
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
          · rw [Set.indicator_of_notMem hx] at hp ⊢
            have h0 : mol ε g x - g x = 0 := abs_nonpos_iff.mp hp
            rw [h0, zero_pow (by norm_num)]
      _ = (volume (Metric.ball (0 : Point) (R + 1))).toReal * η ^ 2 := by
          rw [MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet,
            MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      _ = (Real.sqrt δ / 4) ^ 2 := by
          dsimp only [η]
          rw [div_pow, Real.sq_sqrt hvol_pos.le]
          field_simp [hvol_pos.ne']
  have hfg_sq : ∫ x : Point, (f x - g x) ^ 2 ≤ (Real.sqrt δ / 4) ^ 2 := by
    have hmem_fg : MemLp (f - g) 2 volume := hf.sub hg_mem
    have hsq_eq : ∫ x : Point, (f x - g x) ^ 2 = ((eLpNorm (f - g) 2 volume).toReal) ^ 2 := by
      have h1 : (eLpNorm (f - g) 2 volume) ^ 2 = ENNReal.ofReal (∫ x : Point, (f x - g x) ^ 2) := by
        rw [← ENNReal.rpow_two, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
        symm
        have hint_fg : Integrable (fun x : Point => (f x - g x) ^ 2) volume := hmem_fg.integrable_sq
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_fg
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine MeasureTheory.lintegral_congr fun x => ?_
        rw [← ofReal_norm_eq_enorm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
          Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      have hto := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hto
      exact hto.symm
    rw [hsq_eq]
    have hto_le : (eLpNorm (f - g) 2 volume).toReal ≤ Real.sqrt δ / 4 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_err
      rwa [ENNReal.toReal_ofReal hδ'.le] at this
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hto_le 2
  have hmol_sub : ∀ x : Point, mol ε f x - mol ε g x = mol ε (f - g) x := by
    intro x
    unfold mol
    have hint_of : ∀ h : Point → ℝ, MemLp h 2 volume →
        Integrable (fun y : Point => molKernel ε y * h (x - y)) volume := by
      intro h hh
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) ε).exists_bound_of_continuousOn
        molKernel_contDiff.continuous.continuousOn
      have hK : ∀ y, molKernel ε y ≤ max C 0 := fun y => by
        by_cases hy : y ∈ Metric.closedBall (0 : Point) ε
        · have := hC y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (molKernel_nonneg hε_pos y)] at this
          exact this.trans (le_max_left _ _)
        · rw [molKernel_zero_of_norm_ge hε_pos (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy))]
          exact le_max_right _ _
      have hsq : Integrable (fun y : Point => molKernel ε y * (h (x - y)) ^ 2) volume := by
        refine ((hh.integrable_sq.comp_sub_left x).const_mul (max C 0)).mono' ?_ ?_
        · exact molKernel_contDiff.continuous.aestronglyMeasurable.mul
            ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).pow 2)
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (molKernel_nonneg hε_pos y) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hK y) (sq_nonneg _)
      refine ((molKernel_integrable hε_pos).add hsq).mono' ?_ ?_
      · exact molKernel_contDiff.continuous.aestronglyMeasurable.mul
          (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      · filter_upwards with y
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molKernel_nonneg hε_pos y)]
        have := sq_nonneg (|h (x - y)| - 1)
        nlinarith [sq_abs (h (x - y)), molKernel_nonneg hε_pos y]
    rw [← MeasureTheory.integral_sub (hint_of f hf) (hint_of g hg_mem)]
    congr 1; ext y; simp [mul_sub]
  have hmol_fg_sq : ∫ x : Point, (mol ε (f - g) x) ^ 2 ≤ (Real.sqrt δ / 4) ^ 2 :=
    (mol_memLp_and_norm_le hε_pos (hf.sub hg_mem)).2.trans hfg_sq
  have htot : ∫ x : Point, (mol ε f x - f x) ^ 2 ≤ 3 * ((Real.sqrt δ / 4) ^ 2 + (Real.sqrt δ / 4) ^ 2 + (Real.sqrt δ / 4) ^ 2) := by
    have h1 : Integrable (fun x : Point => (mol ε (f - g) x) ^ 2) volume :=
      (mol_memLp_and_norm_le hε_pos (hf.sub hg_mem)).1.integrable_sq
    have h2 : Integrable (fun x : Point => (mol ε g x - g x) ^ 2) volume :=
      ((mol_memLp_and_norm_le hε_pos hg_mem).1.sub hg_mem).integrable_sq
    have h3 : Integrable (fun x : Point => (f x - g x) ^ 2) volume := (hf.sub hg_mem).integrable_sq
    have h0 : Integrable (fun x : Point => (mol ε f x - f x) ^ 2) volume :=
      ((mol_memLp_and_norm_le hε_pos hf).1.sub hf).integrable_sq
    calc ∫ x : Point, (mol ε f x - f x) ^ 2
        ≤ ∫ x : Point, 3 * ((mol ε (f - g) x) ^ 2 + (mol ε g x - g x) ^ 2 + (f x - g x) ^ 2) := by
          refine MeasureTheory.integral_mono h0 (((h1.add h2).add h3).const_mul 3) fun x => ?_
          have hsp : mol ε f x - f x = mol ε (f - g) x + (mol ε g x - g x) - (f x - g x) := by
            rw [← hmol_sub x]; ring
          rw [hsp]
          nlinarith [sq_nonneg (mol ε (f - g) x - (mol ε g x - g x)),
            sq_nonneg (mol ε (f - g) x + (f x - g x)),
            sq_nonneg ((mol ε g x - g x) + (f x - g x))]
      _ = 3 * ((∫ x, (mol ε (f - g) x) ^ 2) + (∫ x, (mol ε g x - g x) ^ 2) + ∫ x, (f x - g x) ^ 2) := by
          have h12 : Integrable (fun x : Point => (mol ε (f - g) x) ^ 2 + (mol ε g x - g x) ^ 2) volume :=
            h1.add h2
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add h12 h3,
            MeasureTheory.integral_add h1 h2]
      _ ≤ 3 * ((Real.sqrt δ / 4) ^ 2 + (Real.sqrt δ / 4) ^ 2 + (Real.sqrt δ / 4) ^ 2) := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)]
  have hcalc : 3 * ((Real.sqrt δ / 4) ^ 2 + (Real.sqrt δ / 4) ^ 2 + (Real.sqrt δ / 4) ^ 2) = 9 / 16 * δ := by
    ring_nf; rw [Real.sq_sqrt hδ.le]
  linarith

lemma eq_zero_of_forall_test_integral_eq_zero {D : Set Point} (hD : IsOpen D) (f : L2 D)
    (hf : ∀ (φ : Point → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      ∫ x in D, f x * φ x = 0) : f = 0 := by
  let F : Point → ℝ := Set.indicator D f
  have hF_mem : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet).mpr (Lp.memLp f)
  have hball_ae : ∀ x₀ ∈ D, ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ D ∧
      ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ r → f x = 0 := by
    intro x₀ hx₀
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
    have hsub_ball : Metric.ball x₀ (r₂ / 3) ⊆ D :=
      (Metric.ball_subset_ball (by linarith)).trans hsub₂
    have hcl_sub : Metric.closedBall x₀ (2 * (r₂ / 3)) ⊆ D :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub₂
    have hmol_zero : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Metric.ball x₀ (r₂ / 3),
        mol ((n + 1 : ℝ)⁻¹) F x = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (r₂ / 3)⁻¹
      filter_upwards [eventually_ge_atTop N] with n hn x hx
      set ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε_pos : 0 < ε := by positivity
      have hε_lt : ε < r₂ / 3 := by
        have h1 : (r₂ / 3)⁻¹ < (n : ℝ) + 1 := by
          have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at h1
        rw [show ε = ((n : ℝ) + 1)⁻¹ from rfl, inv_lt_iff_one_lt_mul₀ (by positivity)]
        linarith
      rw [mol_eq_sub]
      let φ : Point → ℝ := fun y => molKernel ε (x - y)
      have hφ_cd : ContDiff ℝ ∞ φ := molKernel_contDiff.comp (contDiff_const.sub contDiff_id)
      have hφ_supp : HasCompactSupport φ := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun y hy => ?_
        by_contra hnot
        have hgt : ε < ‖x - y‖ := by
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hnot
          exact hnot
        exact hy (molKernel_zero_of_norm_ge hε_pos hgt.le)
      have hφ_tsupp : tsupport φ ⊆ D := by
        have hsub_cl : tsupport φ ⊆ Metric.closedBall x ε := by
          refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
          by_contra hnot
          have hgt : ε < ‖x - y‖ := by
            rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hnot
            exact hnot
          exact hy (molKernel_zero_of_norm_ge hε_pos hgt.le)
        refine hsub_cl.trans (fun y hy => hcl_sub ?_)
        rw [Metric.mem_closedBall] at hy ⊢
        have h1 := dist_triangle y x x₀
        have h2 : dist x x₀ < r₂ / 3 := Metric.mem_ball.mp hx
        linarith
      have hrew : (∫ y : Point, molKernel ε (x - y) * F y) = ∫ y in D, f y * φ y := by
        rw [← MeasureTheory.integral_indicator hD.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ D
        · simp [F, φ, hy, mul_comm]
        · simp [F, hy]
      rw [hrew]
      exact hf φ hφ_cd hφ_supp hφ_tsupp
    have htend := tendsto_mol_l2 hF_mem
    have hle_zero : ∫ x in Metric.ball x₀ (r₂ / 3), (F x) ^ 2 ≤ 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [hmol_zero] with n hn
      have hε_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hint_diff : Integrable (fun x : Point => (mol ((n + 1 : ℝ)⁻¹) F x - F x) ^ 2) volume :=
        ((mol_memLp_and_norm_le hε_pos hF_mem).1.sub hF_mem).integrable_sq
      calc ∫ x in Metric.ball x₀ (r₂ / 3), (F x) ^ 2
          = ∫ x in Metric.ball x₀ (r₂ / 3), (mol ((n + 1 : ℝ)⁻¹) F x - F x) ^ 2 := by
            refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
            rw [hn x hx, zero_sub, neg_sq]
        _ ≤ ∫ x : Point, (mol ((n + 1 : ℝ)⁻¹) F x - F x) ^ 2 :=
            MeasureTheory.setIntegral_le_integral hint_diff (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hint_eq0 : ∫ x in Metric.ball x₀ (r₂ / 3), (F x) ^ 2 = 0 :=
      le_antisymm hle_zero (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    have hae_sq0 : (fun x : Point => (F x) ^ 2) =ᵐ[volume.restrict (Metric.ball x₀ (r₂ / 3))] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hF_mem.integrable_sq.integrableOn).mp hint_eq0
    refine ⟨r₂ / 3, by positivity, hsub_ball, ?_⟩
    have hae_sq0' : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (r₂ / 3)), (F x) ^ 2 = 0 := hae_sq0
    rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hae_sq0'
    filter_upwards [hae_sq0'] with x hx hxmem
    have hFx0 : F x = 0 := sq_eq_zero_iff.mp (hx hxmem)
    simpa [F, hsub_ball hxmem] using hFx0
  choose rad hrad_pos hrad_sub hrad_ae using fun (x : D) => hball_ae x.1 x.2
  have hcov : (⋃ x : D, Metric.ball x.1 (rad x)) = D := by
    ext y
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨x, hx⟩ => hrad_sub x hx, fun hy => ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad_pos ⟨y, hy⟩)⟩⟩
  obtain ⟨t, ht_count, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : D => Metric.ball x.1 (rad x)) (fun _ => Metric.isOpen_ball)
  have hae_all : ∀ᵐ y ∂volume, ∀ x ∈ t, y ∈ Metric.ball x.1 (rad x) → f y = 0 :=
    (MeasureTheory.ae_ball_iff ht_count).mpr fun x _ => hrad_ae x
  have hae_D : (f : Point → ℝ) =ᵐ[volume.restrict D] (0 : L2 D) := by
    have h0 : (0 : L2 D) =ᵐ[volume.restrict D] (0 : Point → ℝ) := Lp.coeFn_zero _ _ _
    filter_upwards [h0, (MeasureTheory.ae_restrict_iff' hD.measurableSet).mpr
      (hae_all.mono fun y hy hyD => by
        have hy_u : y ∈ ⋃ x ∈ t, Metric.ball x.1 (rad x) := by rw [ht_eq, hcov]; exact hyD
        rcases Set.mem_iUnion₂.mp hy_u with ⟨x, hxt, hxb⟩
        exact hy x hxt hxb)] with y hy0 hyf
    rw [hy0]; exact hyf
  exact Lp.ext hae_D

lemma Rop_injective {D : Set Point} (hD : IsOpen D) (lam : ℝ) (hlam : 0 < lam) :
    Function.Injective (Rop D lam hlam) := by
  intro f₁ f₂ hEq
  have hsub : Rop D lam hlam (f₁ - f₂) = 0 := by rw [map_sub, hEq, sub_self]
  suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
  set f := f₁ - f₂
  have hu0 : resolventFun D lam f = 0 := hsub
  have hg0 : resolventGrad D lam f = 0 := by
    have hvar := resolvent_var_eq_L2Vec D hlam f (resolvent_weakGradient D lam f)
    rw [hu0, inner_zero_right, inner_zero_right, mul_zero, zero_add] at hvar
    have hnorm : ‖resolventGrad D lam f‖ ^ 2 = 0 := by
      have hre := real_inner_self_eq_norm_sq (resolventGrad D lam f)
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  refine eq_zero_of_forall_test_integral_eq_zero hD f fun φ hφ_cd hφ_supp hφ_tsupp => ?_
  have hφ_mem : MemLp φ 2 (volume.restrict D) :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp).restrict D
  have hgrad_cont : Continuous (gradient φ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Point).symm.continuous.comp
      ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by norm_num))
  have hgrad_supp : HasCompactSupport (gradient φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx => ?_
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd0 : fderiv ℝ φ x = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    apply hx
    simp [gradient, hfd0]
  have hgrad_mem : MemLp (gradient φ) 2 (volume.restrict D) :=
    (hgrad_cont.memLp_of_hasCompactSupport hgrad_supp).restrict D
  have hwg : OMA.S_mo_279733.weakGradient D (hφ_mem.toLp φ) (hgrad_mem.toLp (gradient φ)) := by
    refine ⟨Lp.memLp _, fun ψ v hψ_cd hψ_supp hψ_tsupp => ?_⟩
    have hL : (∫ x in D, (hφ_mem.toLp φ) x * fderiv ℝ ψ x v) =
        ∫ x in D, φ x * fderiv ℝ ψ x v := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with x hx
      rw [hx]
    have hR : (∫ x in D, ⟪(hgrad_mem.toLp (gradient φ)) x, v⟫_ℝ * ψ x) =
        ∫ x in D, fderiv ℝ φ x v * ψ x := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hgrad_mem.coeFn_toLp] with x hx
      rw [hx, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hL, hR]
    exact ibp_contDiffOn hD ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn)
      hψ_cd hψ_supp hψ_tsupp v
  have hvar := resolvent_var_eq_L2Vec D hlam f hwg
  rw [hu0, hg0, inner_zero_left, inner_zero_left, mul_zero, mul_zero, add_zero] at hvar
  rw [L2.inner_def] at hvar
  have hcongr : (∫ x in D, inner ℝ (f x) ((hφ_mem.toLp φ) x)) = ∫ x in D, f x * φ x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hcongr]
  exact hvar.symm

lemma denseRange_Rop {D : Set Point} (hD : IsOpen D) (lam : ℝ) (hlam : 0 < lam) :
    DenseRange (Rop D lam hlam) := by
  let S : Submodule ℝ (L2 D) := LinearMap.range (Rop D lam hlam).toLinearMap
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have horth : ∀ g : L2 D, ⟪Rop D lam hlam f, g⟫_ℝ = 0 := by
      intro g
      rw [Rop_symm D hlam f g, real_inner_comm]
      exact (Submodule.mem_orthogonal S f).mp hf (Rop D lam hlam g) ⟨g, rfl⟩
    have hRf0 : Rop D lam hlam f = 0 := by
      have hsq := horth (Rop D lam hlam f)
      rw [real_inner_self_eq_norm_sq] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact Rop_injective hD lam hlam (hRf0.trans (map_zero _).symm)
  have hbot_cl : S.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hfS : f ∈ Sᗮ := Submodule.orthogonal_le S.le_topologicalClosure hf
    rwa [hbot] at hfS
  have hcl : S.topologicalClosure = ⊤ := by
    have h1 := Submodule.orthogonal_orthogonal S.topologicalClosure
    rw [hbot_cl, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  rw [DenseRange]
  intro f
  have hf_mem : f ∈ (S.topologicalClosure : Set (L2 D)) := by rw [hcl]; trivial
  have hset : (S : Set (L2 D)) = Set.range (Rop D lam hlam) := by
    ext x; simp [S]
  rw [Submodule.topologicalClosure_coe, hset] at hf_mem
  exact hf_mem

lemma nat_add_one_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

lemma tendsto_nat_smul_Rop_range {D : Set Point} (h : L2 D) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • Rop D ((n : ℝ) + 1) (nat_add_one_pos n) (Rop D 1 zero_lt_one h))
      atTop (𝓝 (Rop D 1 zero_lt_one h)) := by
  have hdiff : ∀ n : ℕ,
      ((n : ℝ) + 1) • Rop D ((n : ℝ) + 1) (nat_add_one_pos n) (Rop D 1 zero_lt_one h) - Rop D 1 zero_lt_one h =
      Rop D ((n : ℝ) + 1) (nat_add_one_pos n) (Rop D 1 zero_lt_one h - h) := by
    intro n
    have hres := Rop_resolvent_eq D zero_lt_one (nat_add_one_pos n) h
    have hcomm : Rop D 1 zero_lt_one (Rop D ((n : ℝ) + 1) (nat_add_one_pos n) h) =
        Rop D ((n : ℝ) + 1) (nat_add_one_pos n) (Rop D 1 zero_lt_one h) := by
      have := congrArg (fun T => T h) (Rop_comm D zero_lt_one (nat_add_one_pos n))
      simpa [ContinuousLinearMap.comp_apply] using this
    rw [hcomm, show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring] at hres
    rw [map_sub, add_smul, one_smul]
    have hres' : (n : ℝ) • Rop D ((n : ℝ) + 1) (nat_add_one_pos n) (Rop D 1 zero_lt_one h) =
        Rop D 1 zero_lt_one h - Rop D ((n : ℝ) + 1) (nat_add_one_pos n) h := hres.symm
    rw [hres', sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (‖Rop D 1 zero_lt_one h - h‖ / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, hdiff n]
  have hn1 := nat_add_one_pos n
  calc ‖Rop D ((n : ℝ) + 1) hn1 (Rop D 1 zero_lt_one h - h)‖
      ≤ ‖Rop D ((n : ℝ) + 1) hn1‖ * ‖Rop D 1 zero_lt_one h - h‖ :=
        (Rop D ((n : ℝ) + 1) hn1).le_opNorm _
    _ ≤ ((n : ℝ) + 1)⁻¹ * ‖Rop D 1 zero_lt_one h - h‖ :=
        mul_le_mul_of_nonneg_right (Rop_norm_le D hn1) (norm_nonneg _)
    _ < ε := by
        rw [inv_mul_lt_iff₀ hn1]
        have h1 : ‖Rop D 1 zero_lt_one h - h‖ / ε < (n : ℝ) + 1 := by
          have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 : ‖Rop D 1 zero_lt_one h - h‖ < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
        linarith

lemma tendsto_nat_smul_Rop {D : Set Point} (hD : IsOpen D) (f : L2 D) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • Rop D ((n : ℝ) + 1) (nat_add_one_pos n) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨h, hh⟩ : ∃ h : L2 D, dist (Rop D 1 zero_lt_one h) f < ε / 3 := by
    have hd := Metric.denseRange_iff.mp (denseRange_Rop hD 1 zero_lt_one) f (ε / 3) (by positivity)
    rcases hd with ⟨h, hh⟩
    exact ⟨h, by rwa [dist_comm]⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_nat_smul_Rop_range h) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hn1 := nat_add_one_pos n
  let RnOp := Rop D ((n : ℝ) + 1) hn1
  let g := Rop D 1 zero_lt_one h
  have h1 : ((n : ℝ) + 1) • RnOp f - f =
      ((n : ℝ) + 1) • RnOp (f - g) + (((n : ℝ) + 1) • RnOp g - g) + (g - f) := by
    rw [map_sub, smul_sub, sub_add_sub_cancel, sub_add_sub_cancel]
  have hnorm_Rn : ‖((n : ℝ) + 1) • RnOp (f - g)‖ ≤ ‖f - g‖ := by
    rw [norm_smul, Real.norm_of_nonneg hn1.le]
    calc ((n : ℝ) + 1) * ‖RnOp (f - g)‖
        ≤ ((n : ℝ) + 1) * (‖RnOp‖ * ‖f - g‖) :=
          mul_le_mul_of_nonneg_left (RnOp.le_opNorm _) hn1.le
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ‖f - g‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Rop_norm_le D hn1) (norm_nonneg _)) hn1.le
      _ = ‖f - g‖ := by field_simp
  have hgf : ‖g - f‖ < ε / 3 := by rwa [dist_eq_norm] at hh
  have hfg : ‖f - g‖ < ε / 3 := by rwa [norm_sub_rev]
  have hmid : ‖((n : ℝ) + 1) • RnOp g - g‖ < ε / 3 := by
    have := hN n hn
    rwa [dist_eq_norm] at this
  calc ‖((n : ℝ) + 1) • RnOp f - f‖
      ≤ ‖((n : ℝ) + 1) • RnOp (f - g) + (((n : ℝ) + 1) • RnOp g - g)‖ + ‖g - f‖ := by
        rw [h1]; exact norm_add_le _ _
    _ ≤ (‖((n : ℝ) + 1) • RnOp (f - g)‖ + ‖((n : ℝ) + 1) • RnOp g - g‖) + ‖g - f‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-! ### Stage 3: Yosida contraction semigroup, energy lower bound, and analytic smoothing -/

abbrev Op (D : Set Point) := L2 D →L[ℝ] L2 D

lemma norm_pow_op_le {D : Set Point} (A : Op D) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  cases k with
  | zero =>
    rw [pow_zero, pow_zero]
    change ‖ContinuousLinearMap.id ℝ (L2 D)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ m =>
    exact norm_pow_le' A (Nat.succ_pos m)

lemma norm_exp_op_le {D : Set Point} (A : Op D) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A)).trans ?_
  have hsum_R : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • ‖A‖ ^ k) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖A‖).of_norm
  refine Summable.tsum_le_tsum (fun k => ?_)
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A) hsum_R
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_op_le A k) (by positivity)

lemma exp_smul_one_op {D : Set Point} (c : ℝ) :
    NormedSpace.exp (c • (1 : Op D)) = Real.exp c • (1 : Op D) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsum_R : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • c ^ k) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) c).of_norm
  have hterm : (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (c • (1 : Op D)) ^ k) =
      fun k : ℕ => (((k.factorial : ℝ)⁻¹) • c ^ k) • (1 : Op D) := by
    ext k
    rw [smul_pow, one_pow, smul_smul, smul_eq_mul]
  dsimp only
  rw [hterm]
  exact (hsum_R.hasSum.smul_const (1 : Op D)).tsum_eq

lemma exp_add_of_commute_op {D : Set Point} {A B : Op D} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ (Op D)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Op D)).symm ▸ edist_lt_top _ _)

lemma commute_exp_left {D : Set Point} {A B : Op D} (h : Commute A B) :
    Commute (NormedSpace.exp A) B := by
  unfold Commute SemiconjBy
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A).of_norm
  have h1 : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹) • A ^ k) * B)
      ((∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k) * B) :=
    hs.hasSum.mul_right B
  have h2 : HasSum (fun k : ℕ => B * (((k.factorial : ℝ)⁻¹) • A ^ k))
      (B * (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k)) :=
    hs.hasSum.mul_left B
  have heq : (fun k : ℕ => (((k.factorial : ℝ)⁻¹) • A ^ k) * B) =
      fun k : ℕ => B * (((k.factorial : ℝ)⁻¹) • A ^ k) := by
    ext k
    rw [smul_mul_assoc, mul_smul_comm, (h.pow_left k).eq]
  rw [heq] at h1
  exact h1.unique h2

lemma commute_exp_exp {D : Set Point} {A B : Op D} (h : Commute A B) :
    Commute (NormedSpace.exp A) (NormedSpace.exp B) :=
  (commute_exp_left (commute_exp_left h).symm).symm

def Rn (D : Set Point) (n : ℕ) : Op D := Rop D ((n : ℝ) + 1) (nat_add_one_pos n)

def Bn (D : Set Point) (n : ℕ) : Op D :=
  ((n : ℝ) + 1) • (((n : ℝ) + 1) • Rn D n - 1)

lemma Bn_eq_sub (D : Set Point) (n : ℕ) :
    Bn D n = ((n : ℝ) + 1) ^ 2 • Rn D n - ((n : ℝ) + 1) • (1 : Op D) := by
  unfold Bn
  rw [smul_sub, smul_smul, sq]

lemma Rn_comm (D : Set Point) (n m : ℕ) : Commute (Rn D n) (Rn D m) :=
  Rop_comm D (nat_add_one_pos n) (nat_add_one_pos m)

lemma Bn_comm (D : Set Point) (n m : ℕ) : Commute (Bn D n) (Bn D m) := by
  rw [Bn_eq_sub, Bn_eq_sub]
  refine ((Rn_comm D n m).smul_left _ |>.smul_right _ |>.sub_left
    ((Commute.one_left _).smul_left _ |>.smul_right _)).sub_right ?_
  exact ((Commute.one_right _).smul_left _ |>.smul_right _).sub_left
    ((Commute.one_right _).smul_left _ |>.smul_right _)

lemma Bn_comm_Rop (D : Set Point) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Commute (Bn D n) (Rop D lam hlam) := by
  rw [Bn_eq_sub]
  exact ((Rop_comm D (nat_add_one_pos n) hlam).smul_left _).sub_left
    ((Commute.one_left _).smul_left _)

lemma Bn_symm (D : Set Point) (n : ℕ) (f g : L2 D) :
    ⟪Bn D n f, g⟫_ℝ = ⟪f, Bn D n g⟫_ℝ := by
  have h1 : Bn D n f = ((n : ℝ) + 1) ^ 2 • Rn D n f - ((n : ℝ) + 1) • f := by
    rw [Bn_eq_sub]; rfl
  have h2 : Bn D n g = ((n : ℝ) + 1) ^ 2 • Rn D n g - ((n : ℝ) + 1) • g := by
    rw [Bn_eq_sub]; rfl
  rw [h1, h2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, conj_trivial, conj_trivial]
  unfold Rn
  rw [Rop_symm D (nat_add_one_pos n) f g]

lemma Bn_nonpos (D : Set Point) (n : ℕ) (f : L2 D) : ⟪Bn D n f, f⟫_ℝ ≤ 0 := by
  have h1 : Bn D n f = ((n : ℝ) + 1) ^ 2 • Rn D n f - ((n : ℝ) + 1) • f := by
    rw [Bn_eq_sub]; rfl
  rw [h1, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
    real_inner_self_eq_norm_sq]
  have hcs : ⟪Rn D n f, f⟫_ℝ ≤ ((n : ℝ) + 1)⁻¹ * ‖f‖ ^ 2 := by
    calc ⟪Rn D n f, f⟫_ℝ
        ≤ ‖Rn D n f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖Rn D n‖ * ‖f‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right ((Rn D n).le_opNorm f) (norm_nonneg _)
      _ ≤ (((n : ℝ) + 1)⁻¹ * ‖f‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Rop_norm_le D (nat_add_one_pos n)) (norm_nonneg _))
            (norm_nonneg _)
      _ = ((n : ℝ) + 1)⁻¹ * ‖f‖ ^ 2 := by ring
  have hn1 := nat_add_one_pos n
  have hmul : ((n : ℝ) + 1) ^ 2 * ⟪Rn D n f, f⟫_ℝ ≤ ((n : ℝ) + 1) * ‖f‖ ^ 2 := by
    calc ((n : ℝ) + 1) ^ 2 * ⟪Rn D n f, f⟫_ℝ
        ≤ ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1)⁻¹ * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((n : ℝ) + 1) * ‖f‖ ^ 2 := by field_simp [hn1.ne']
  linarith

lemma Bn_R1_eq (D : Set Point) (n : ℕ) (h : L2 D) :
    Bn D n (Rop D 1 zero_lt_one h) =
      ((n : ℝ) + 1) • Rn D n (Rop D 1 zero_lt_one h - h) := by
  have hres := Rop_resolvent_eq D zero_lt_one (nat_add_one_pos n) h
  have hcomm : Rop D 1 zero_lt_one (Rn D n h) = Rn D n (Rop D 1 zero_lt_one h) := by
    have := congrArg (fun T => T h) (Rop_comm D zero_lt_one (nat_add_one_pos n))
    simpa [ContinuousLinearMap.comp_apply, Rn] using this
  rw [show Rop D ((n : ℝ) + 1) (nat_add_one_pos n) = Rn D n from rfl] at hres
  rw [hcomm, show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring] at hres
  have hsub : ((n : ℝ) + 1) • Rn D n (Rop D 1 zero_lt_one h) - Rop D 1 zero_lt_one h =
      Rn D n (Rop D 1 zero_lt_one h - h) := by
    rw [map_sub, add_smul, one_smul, ← hres, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
  change ((n : ℝ) + 1) • (((n : ℝ) + 1) • Rn D n (Rop D 1 zero_lt_one h) - Rop D 1 zero_lt_one h) = _
  rw [hsub]

lemma tendsto_Bn_R1 {D : Set Point} (hD : IsOpen D) (h : L2 D) :
    Tendsto (fun n : ℕ => Bn D n (Rop D 1 zero_lt_one h)) atTop (𝓝 (Rop D 1 zero_lt_one h - h)) := by
  simp_rw [Bn_R1_eq D _ h]
  exact tendsto_nat_smul_Rop hD (Rop D 1 zero_lt_one h - h)

def Tn (D : Set Point) (n : ℕ) (t : ℝ) : Op D := NormedSpace.exp (t • Bn D n)

lemma Tn_zero (D : Set Point) (n : ℕ) : Tn D n 0 = 1 := by
  simp [Tn, NormedSpace.exp_zero]

lemma Tn_add (D : Set Point) (n : ℕ) (s t : ℝ) : Tn D n (s + t) = Tn D n s * Tn D n t := by
  unfold Tn
  rw [add_smul]
  exact exp_add_of_commute_op ((Commute.refl (Bn D n)).smul_left s |>.smul_right t)

lemma Tn_comm (D : Set Point) (n m : ℕ) (s t : ℝ) : Commute (Tn D n s) (Tn D m t) :=
  commute_exp_exp (((Bn_comm D n m).smul_left s).smul_right t)

lemma Tn_comm_Bn (D : Set Point) (n m : ℕ) (t : ℝ) : Commute (Tn D n t) (Bn D m) :=
  commute_exp_left ((Bn_comm D n m).smul_left t)

lemma Tn_comm_Rop (D : Set Point) (n : ℕ) (t : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Commute (Tn D n t) (Rop D lam hlam) :=
  commute_exp_left ((Bn_comm_Rop D n hlam).smul_left t)

lemma Tn_norm_le (D : Set Point) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖Tn D n t‖ ≤ 1 := by
  unfold Tn
  have hsp : t • Bn D n = (-(t * ((n : ℝ) + 1))) • (1 : Op D) + (t * ((n : ℝ) + 1) ^ 2) • Rn D n := by
    rw [Bn_eq_sub, smul_sub, smul_smul, smul_smul, neg_smul, neg_add_eq_sub]
  rw [hsp, exp_add_of_commute_op (((Commute.one_left _).smul_left _).smul_right _),
    exp_smul_one_op]
  calc ‖(Real.exp (-(t * ((n : ℝ) + 1))) • (1 : Op D)) *
          NormedSpace.exp ((t * ((n : ℝ) + 1) ^ 2) • Rn D n)‖
      ≤ ‖Real.exp (-(t * ((n : ℝ) + 1))) • (1 : Op D)‖ *
          ‖NormedSpace.exp ((t * ((n : ℝ) + 1) ^ 2) • Rn D n)‖ := norm_mul_le _ _
    _ ≤ Real.exp (-(t * ((n : ℝ) + 1))) *
          Real.exp ‖(t * ((n : ℝ) + 1) ^ 2) • Rn D n‖ := by
        refine mul_le_mul ?_ (norm_exp_op_le _) (norm_nonneg _) (Real.exp_nonneg _)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _)
          (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := L2 D))
    _ ≤ Real.exp (-(t * ((n : ℝ) + 1))) * Real.exp (t * ((n : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
        have hn1 := nat_add_one_pos n
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc t * ((n : ℝ) + 1) ^ 2 * ‖Rn D n‖
            ≤ t * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left (Rop_norm_le D hn1) (by positivity)
          _ = t * ((n : ℝ) + 1) := by field_simp [hn1.ne']
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma Tn_symm (D : Set Point) (n : ℕ) (t : ℝ) (f g : L2 D) :
    ⟪Tn D n t f, g⟫_ℝ = ⟪f, Tn D n t g⟫_ℝ := by
  have hpow : ∀ k : ℕ, ⟪((t • Bn D n) ^ k) f, g⟫_ℝ = ⟪f, ((t • Bn D n) ^ k) g⟫_ℝ := by
    intro k
    induction k generalizing f g with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ']
      change ⟪(t • Bn D n) (((t • Bn D n) ^ m) f), g⟫_ℝ = ⟪f, (t • Bn D n) (((t • Bn D n) ^ m) g)⟫_ℝ
      have hB : ∀ u v : L2 D, ⟪(t • Bn D n) u, v⟫_ℝ = ⟪u, (t • Bn D n) v⟫_ℝ := fun u v => by
        change ⟪t • Bn D n u, v⟫_ℝ = ⟪u, t • Bn D n v⟫_ℝ
        rw [inner_smul_left, inner_smul_right, conj_trivial, Bn_symm]
      rw [hB, ih]
      have hcomm_pow : ((t • Bn D n) ^ m) ((t • Bn D n) g) = (t • Bn D n) (((t • Bn D n) ^ m) g) := by
        have h1 : (t • Bn D n) ^ m * (t • Bn D n) = (t • Bn D n) * (t • Bn D n) ^ m := by
          rw [← pow_succ, ← pow_succ']
        exact congrArg (fun T : Op D => T g) h1
      rw [hcomm_pow]
  have hs : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • Bn D n) ^ k) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • Bn D n)).of_norm
  let L1 : Op D →L[ℝ] ℝ := (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ (L2 D) f)
  let L2_map : Op D →L[ℝ] ℝ := (innerSL ℝ f).comp (ContinuousLinearMap.apply ℝ (L2 D) g)
  have hsum1 : HasSum (fun k : ℕ => L1 (((k.factorial : ℝ)⁻¹) • (t • Bn D n) ^ k)) (L1 (Tn D n t)) := by
    rw [Tn, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact hs.hasSum.map L1 L1.continuous
  have hsum2 : HasSum (fun k : ℕ => L2_map (((k.factorial : ℝ)⁻¹) • (t • Bn D n) ^ k)) (L2_map (Tn D n t)) := by
    rw [Tn, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact hs.hasSum.map L2_map L2_map.continuous
  have heq : (fun k : ℕ => L1 (((k.factorial : ℝ)⁻¹) • (t • Bn D n) ^ k)) =
      fun k : ℕ => L2_map (((k.factorial : ℝ)⁻¹) • (t • Bn D n) ^ k) := by
    ext k
    simp only [L1, L2_map, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [real_inner_comm _ g, hpow k]
  rw [heq] at hsum1
  have huniq := hsum1.unique hsum2
  simp only [L1, L2_map, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply] at huniq
  rwa [real_inner_comm _ g] at huniq

lemma hasDerivAt_Tn (D : Set Point) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Tn D n s) (Tn D n t * Bn D n) t :=
  hasDerivAt_exp_smul_const (Bn D n) t

lemma hasDerivAt_Tn_apply (D : Set Point) (n : ℕ) (t : ℝ) (f : L2 D) :
    HasDerivAt (fun s : ℝ => Tn D n s f) (Tn D n t (Bn D n f)) t :=
  ((ContinuousLinearMap.apply ℝ (L2 D) f).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_Tn D n t))

lemma Tn_sub_Tn_norm_le (D : Set Point) (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) (f : L2 D) :
    ‖Tn D n t f - Tn D m t f‖ ≤ t * ‖Bn D n f - Bn D m f‖ := by
  let φ : ℝ → L2 D := fun s => Tn D n (t - s) (Tn D m s f)
  let φ' : ℝ → L2 D := fun s => Tn D n (t - s) (Tn D m s (Bn D m f - Bn D n f))
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt φ (φ' s) (Set.Icc 0 t) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => Tn D n (t - u)) (-(Tn D n (t - s) * Bn D n)) s := by
      have hlin : HasDerivAt (fun u : ℝ => t - u) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_sub t
      exact ((hasDerivAt_Tn D n (t - s)).scomp s hlin).congr_deriv (by simp)
    have h2 : HasDerivAt (fun u : ℝ => Tn D m u f) (Tn D m s (Bn D m f)) s :=
      hasDerivAt_Tn_apply D m s f
    have hprod := HasDerivAt.clm_apply h1 h2
    refine hprod.hasDerivWithinAt.congr_deriv ?_
    change (-(Tn D n (t - s) * Bn D n)) (Tn D m s f) + Tn D n (t - s) (Tn D m s (Bn D m f)) = φ' s
    have hcomm : Bn D n (Tn D m s f) = Tn D m s (Bn D n f) :=
      (congrArg (fun T : Op D => T f) (Tn_comm_Bn D m n s).symm)
    simp only [φ', ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, hcomm, map_sub]
    abel
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖φ' s‖ ≤ ‖Bn D n f - Bn D m f‖ := by
    intro s hs
    have h1 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have h2 : 0 ≤ s := hs.1
    calc ‖φ' s‖
        ≤ ‖Tn D n (t - s)‖ * ‖Tn D m s (Bn D m f - Bn D n f)‖ := (Tn D n (t - s)).le_opNorm _
      _ ≤ 1 * (‖Tn D m s‖ * ‖Bn D m f - Bn D n f‖) :=
          mul_le_mul (Tn_norm_le D n h1) ((Tn D m s).le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖Bn D m f - Bn D n f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Tn_norm_le D m h2) (norm_nonneg _)) zero_le_one
      _ = ‖Bn D n f - Bn D m f‖ := by rw [one_mul, one_mul, norm_sub_rev]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hφ0 : φ 0 = Tn D n t f := by simp [φ, Tn_zero]
  have hφt : φ t = Tn D m t f := by simp [φ, Tn_zero]
  rw [hφt, hφ0, sub_zero, Real.norm_of_nonneg ht, norm_sub_rev, mul_comm] at hmvt
  exact hmvt

lemma cauchySeq_Tn_uniform {D : Set Point} (hD : IsOpen D) (f : L2 D) {M : ℝ} (hM : 0 ≤ M) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) M,
      ‖Tn D n t f - Tn D m t f‖ < ε := by
  intro ε hε
  obtain ⟨h, hh⟩ : ∃ h : L2 D, dist (Rop D 1 zero_lt_one h) f < ε / 3 := by
    have hd := Metric.denseRange_iff.mp (denseRange_Rop hD 1 zero_lt_one) f (ε / 3) (by positivity)
    rcases hd with ⟨h, hh⟩
    exact ⟨h, by rwa [dist_comm]⟩
  have hcs : CauchySeq (fun n : ℕ => Bn D n (Rop D 1 zero_lt_one h)) :=
    (tendsto_Bn_R1 hD h).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcs (ε / (3 * (M + 1))) (by positivity)
  refine ⟨N, fun n hn m hm t ht => ?_⟩
  let g := Rop D 1 zero_lt_one h
  have hsplit : Tn D n t f - Tn D m t f =
      Tn D n t (f - g) + (Tn D n t g - Tn D m t g) + Tn D m t (g - f) := by
    rw [map_sub (Tn D n t) f g, map_sub (Tn D m t) g f, sub_add_sub_cancel, sub_add_sub_cancel]
  have h1 : ‖Tn D n t (f - g)‖ ≤ ‖f - g‖ := by
    calc ‖Tn D n t (f - g)‖ ≤ ‖Tn D n t‖ * ‖f - g‖ := (Tn D n t).le_opNorm _
      _ ≤ 1 * ‖f - g‖ := mul_le_mul_of_nonneg_right (Tn_norm_le D n ht.1) (norm_nonneg _)
      _ = ‖f - g‖ := one_mul _
  have h3 : ‖Tn D m t (g - f)‖ ≤ ‖g - f‖ := by
    calc ‖Tn D m t (g - f)‖ ≤ ‖Tn D m t‖ * ‖g - f‖ := (Tn D m t).le_opNorm _
      _ ≤ 1 * ‖g - f‖ := mul_le_mul_of_nonneg_right (Tn_norm_le D m ht.1) (norm_nonneg _)
      _ = ‖g - f‖ := one_mul _
  have h2 : ‖Tn D n t g - Tn D m t g‖ < ε / 3 := by
    have hB : ‖Bn D n g - Bn D m g‖ < ε / (3 * (M + 1)) := by
      simpa [g, dist_eq_norm] using hN n hn m hm
    calc ‖Tn D n t g - Tn D m t g‖
        ≤ t * ‖Bn D n g - Bn D m g‖ := Tn_sub_Tn_norm_le D n m ht.1 g
      _ ≤ (M + 1) * ‖Bn D n g - Bn D m g‖ :=
          mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg _)
      _ < (M + 1) * (ε / (3 * (M + 1))) :=
          mul_lt_mul_of_pos_left hB (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : (M + 1) ≠ 0)]
  have hgf : ‖g - f‖ < ε / 3 := by rwa [dist_eq_norm] at hh
  have hfg : ‖f - g‖ < ε / 3 := by rwa [norm_sub_rev]
  calc ‖Tn D n t f - Tn D m t f‖
      ≤ ‖Tn D n t (f - g) + (Tn D n t g - Tn D m t g)‖ + ‖Tn D m t (g - f)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ (‖Tn D n t (f - g)‖ + ‖Tn D n t g - Tn D m t g‖) + ‖Tn D m t (g - f)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

lemma cauchySeq_Tn {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 ≤ t) (f : L2 D) :
    CauchySeq (fun n : ℕ => Tn D n t f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := cauchySeq_Tn_uniform hD f ht ε hε
  exact ⟨N, fun n hn m hm => by simpa [dist_eq_norm] using hN n hn m hm t ⟨ht, le_refl t⟩⟩

def TopFun (D : Set Point) (t : ℝ) (f : L2 D) : L2 D :=
  if 0 ≤ t then limUnder atTop (fun n : ℕ => Tn D n t f) else 0

lemma tendsto_Tn_TopFun {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 ≤ t) (f : L2 D) :
    Tendsto (fun n : ℕ => Tn D n t f) atTop (𝓝 (TopFun D t f)) := by
  rw [TopFun, if_pos ht]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_Tn hD ht f))

lemma TopFun_add {D : Set Point} (hD : IsOpen D) (t : ℝ) (f g : L2 D) :
    TopFun D t (f + g) = TopFun D t f + TopFun D t g := by
  by_cases ht : 0 ≤ t
  · have h1 := tendsto_Tn_TopFun hD ht (f + g)
    have h2 := (tendsto_Tn_TopFun hD ht f).add (tendsto_Tn_TopFun hD ht g)
    have heq : (fun n : ℕ => Tn D n t (f + g)) = fun n => Tn D n t f + Tn D n t g :=
      funext fun n => map_add (Tn D n t) f g
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · simp [TopFun, ht]

lemma TopFun_smul {D : Set Point} (hD : IsOpen D) (t : ℝ) (c : ℝ) (f : L2 D) :
    TopFun D t (c • f) = c • TopFun D t f := by
  by_cases ht : 0 ≤ t
  · have h1 := tendsto_Tn_TopFun hD ht (c • f)
    have h2 := (tendsto_Tn_TopFun hD ht f).const_smul c
    have heq : (fun n : ℕ => Tn D n t (c • f)) = fun n => c • Tn D n t f :=
      funext fun n => map_smul (Tn D n t) c f
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · simp [TopFun, ht]

lemma TopFun_norm_le {D : Set Point} (hD : IsOpen D) (t : ℝ) (f : L2 D) :
    ‖TopFun D t f‖ ≤ 1 * ‖f‖ := by
  by_cases ht : 0 ≤ t
  · have hlim := (tendsto_Tn_TopFun hD ht f).norm
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    calc ‖Tn D n t f‖ ≤ ‖Tn D n t‖ * ‖f‖ := (Tn D n t).le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (Tn_norm_le D n ht) (norm_nonneg _)
  · simp [TopFun, ht]

def Top {D : Set Point} (hD : IsOpen D) (t : ℝ) : Op D :=
  LinearMap.mkContinuous
    { toFun := TopFun D t
      map_add' := TopFun_add hD t
      map_smul' := fun c f => by simpa using TopFun_smul hD t c f }
    1 (TopFun_norm_le hD t)

lemma tendsto_Tn_Top {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 ≤ t) (f : L2 D) :
    Tendsto (fun n : ℕ => Tn D n t f) atTop (𝓝 (Top hD t f)) :=
  tendsto_Tn_TopFun hD ht f

lemma Top_zero {D : Set Point} (hD : IsOpen D) (f : L2 D) : Top hD 0 f = f := by
  have h1 := tendsto_Tn_Top hD (le_refl (0 : ℝ)) f
  have h2 : (fun n : ℕ => Tn D n 0 f) = fun _ => f := funext fun n => by simp [Tn_zero]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma Top_norm_le {D : Set Point} (hD : IsOpen D) (t : ℝ) : ‖Top hD t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma Top_add {D : Set Point} (hD : IsOpen D) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : L2 D) :
    Top hD (s + t) f = Top hD s (Top hD t f) := by
  have h1 := tendsto_Tn_Top hD (add_nonneg hs ht) f
  have h2 : Tendsto (fun n : ℕ => Tn D n s (Tn D n t f)) atTop (𝓝 (Top hD s (Top hD t f))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_Tn_Top hD ht f) (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_Tn_Top hD hs (Top hD t f)) (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hsp : Tn D n s (Tn D n t f) - Top hD s (Top hD t f) =
        Tn D n s (Tn D n t f - Top hD t f) + (Tn D n s (Top hD t f) - Top hD s (Top hD t f)) := by
      rw [map_sub, sub_add_sub_cancel]
    have hb1 : ‖Tn D n s (Tn D n t f - Top hD t f)‖ < ε / 2 := by
      calc ‖Tn D n s (Tn D n t f - Top hD t f)‖
          ≤ ‖Tn D n s‖ * ‖Tn D n t f - Top hD t f‖ := (Tn D n s).le_opNorm _
        _ ≤ 1 * ‖Tn D n t f - Top hD t f‖ :=
            mul_le_mul_of_nonneg_right (Tn_norm_le D n hs) (norm_nonneg _)
        _ < ε / 2 := by
            rw [one_mul]
            simpa [dist_eq_norm] using hN₁ n ((le_max_left _ _).trans hn)
    have hb2 : ‖Tn D n s (Top hD t f) - Top hD s (Top hD t f)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₂ n ((le_max_right _ _).trans hn)
    calc ‖Tn D n s (Tn D n t f) - Top hD s (Top hD t f)‖
        ≤ ‖Tn D n s (Tn D n t f - Top hD t f)‖ + ‖Tn D n s (Top hD t f) - Top hD s (Top hD t f)‖ := by
          rw [hsp]; exact norm_add_le _ _
      _ < ε := by linarith
  have heq : (fun n : ℕ => Tn D n (s + t) f) = fun n => Tn D n s (Tn D n t f) := by
    ext n; rw [Tn_add]; rfl
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma Top_symm {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 ≤ t) (f g : L2 D) :
    ⟪Top hD t f, g⟫_ℝ = ⟪f, Top hD t g⟫_ℝ := by
  have h1 := (tendsto_Tn_Top hD ht f).inner (𝕜 := ℝ) (tendsto_const_nhds (x := g))
  have h2 := (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) (tendsto_Tn_Top hD ht g)
  have heq : (fun n : ℕ => ⟪Tn D n t f, g⟫_ℝ) = fun n => ⟪f, Tn D n t g⟫_ℝ :=
    funext fun n => Tn_symm D n t f g
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma Top_comm_Rop {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 ≤ t)
    {lam : ℝ} (hlam : 0 < lam) (f : L2 D) :
    Top hD t (Rop D lam hlam f) = Rop D lam hlam (Top hD t f) := by
  have h1 := tendsto_Tn_Top hD ht (Rop D lam hlam f)
  have h2 := (Rop D lam hlam).continuous.continuousAt.tendsto.comp (tendsto_Tn_Top hD ht f)
  have heq : (fun n : ℕ => Tn D n t (Rop D lam hlam f)) =
      fun n => Rop D lam hlam (Tn D n t f) :=
    funext fun n => congrArg (fun T : Op D => T f) (Tn_comm_Rop D n t hlam)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma Top_continuousOn {D : Set Point} (hD : IsOpen D) (f : L2 D) :
    ContinuousOn (fun t : ℝ => Top hD t f) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let M : ℝ := t₀ + 1
  have hM : 0 ≤ M := by dsimp only [M]; linarith [Set.mem_Ici.mp ht₀]
  obtain ⟨N, hN⟩ := cauchySeq_Tn_uniform hD f hM (ε / 3) (by positivity)
  have hcontN : Continuous (fun t : ℝ => Tn D N t f) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Tn_apply D N s f).continuousAt
  obtain ⟨δ, hδ, hδN⟩ := Metric.continuousAt_iff.mp (hcontN.continuousAt (x := t₀)) (ε / 3) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht hdist => ?_⟩
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) M := by
    refine ⟨Set.mem_Ici.mp ht, ?_⟩
    have hdt1 : |t - t₀| < 1 := by
      have := hdist.trans_le (min_le_right δ 1)
      rwa [Real.dist_eq] at this
    dsimp only [M]; linarith [(abs_lt.mp hdt1).2]
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) M := ⟨Set.mem_Ici.mp ht₀, by dsimp only [M]; linarith⟩
  have hlim_le : ∀ s ∈ Set.Icc (0 : ℝ) M, ‖Tn D N s f - Top hD s f‖ ≤ ε / 3 := by
    intro s hs
    have hlim : Tendsto (fun m : ℕ => ‖Tn D N s f - Tn D m s f‖) atTop
        (𝓝 ‖Tn D N s f - Top hD s f‖) :=
      (tendsto_const_nhds.sub (tendsto_Tn_Top hD hs.1 f)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN N (le_refl N) m hm s hs).le
  have h1 := hlim_le t ht_Icc
  have h3 := hlim_le t₀ ht₀_Icc
  have h2 : ‖Tn D N t f - Tn D N t₀ f‖ < ε / 3 := by
    have := hδN (hdist.trans_le (min_le_left δ 1))
    rwa [dist_eq_norm] at this
  rw [dist_eq_norm]
  have hsp : Top hD t f - Top hD t₀ f =
      (Top hD t f - Tn D N t f) + (Tn D N t f - Tn D N t₀ f) + (Tn D N t₀ f - Top hD t₀ f) := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  have h1' : ‖Top hD t f - Tn D N t f‖ ≤ ε / 3 := by rwa [norm_sub_rev]
  calc ‖Top hD t f - Top hD t₀ f‖
      ≤ ‖(Top hD t f - Tn D N t f) + (Tn D N t f - Tn D N t₀ f)‖ + ‖Tn D N t₀ f - Top hD t₀ f‖ := by
        rw [hsp]; exact norm_add_le _ _
    _ ≤ (‖Top hD t f - Tn D N t f‖ + ‖Tn D N t f - Tn D N t₀ f‖) + ‖Tn D N t₀ f - Top hD t₀ f‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

lemma Top_laplace_one {D : Set Point} (hD : IsOpen D) (f : L2 D) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • Top hD t f) = Rop D 1 zero_lt_one f := by
  let w : ℕ → L2 D := fun n => Rop D 1 zero_lt_one f - Bn D n (Rop D 1 zero_lt_one f)
  have hw_lim : Tendsto w atTop (𝓝 f) := by
    have h1 := tendsto_const_nhds (x := Rop D 1 zero_lt_one f) |>.sub (tendsto_Bn_R1 hD f)
    simpa [w, sub_sub_cancel] using h1
  have hint_n : ∀ n : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • Tn D n t (w n)) = Rop D 1 zero_lt_one f := by
    intro n
    let F : ℝ → L2 D := fun t => -(Real.exp (-t) • Tn D n t (Rop D 1 zero_lt_one f))
    let F' : ℝ → L2 D := fun t => Real.exp (-t) • Tn D n t (w n)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
      intro t _
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hT : HasDerivAt (fun s : ℝ => Tn D n s (Rop D 1 zero_lt_one f))
          (Tn D n t (Bn D n (Rop D 1 zero_lt_one f))) t :=
        hasDerivAt_Tn_apply D n t (Rop D 1 zero_lt_one f)
      have hsm := (he.smul hT).neg
      refine hsm.congr_deriv ?_
      dsimp only [F', w]
      rw [map_sub (Tn D n t), smul_sub, neg_smul]
      abel
    have hF'int : IntegrableOn F' (Set.Ioi (0 : ℝ)) := by
      have hcont : Continuous F' :=
        (Real.continuous_exp.comp continuous_neg).smul
          (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Tn_apply D n s (w n)).continuousAt)
      have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖w n‖) (Set.Ioi (0 : ℝ)) :=
        IntegrableOn.congr_fun
          ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const ‖w n‖)
          (fun t _ => by simp [neg_one_mul]) measurableSet_Ioi
      refine hint_exp.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [F']
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-t) * ‖Tn D n t (w n)‖
          ≤ Real.exp (-t) * (‖Tn D n t‖ * ‖w n‖) :=
            mul_le_mul_of_nonneg_left ((Tn D n t).le_opNorm _) (Real.exp_nonneg _)
        _ ≤ Real.exp (-t) * (1 * ‖w n‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Tn_norm_le D n (le_of_lt ht)) (norm_nonneg _))
              (Real.exp_nonneg _)
        _ = Real.exp (-t) * ‖w n‖ := by rw [one_mul]
    have hlim0 : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle : ∀ᶠ t : ℝ in atTop, ‖F t‖ ≤ Real.exp (-t) * ‖Rop D 1 zero_lt_one f‖ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp only [F]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-t) * ‖Tn D n t (Rop D 1 zero_lt_one f)‖
            ≤ Real.exp (-t) * (‖Tn D n t‖ * ‖Rop D 1 zero_lt_one f‖) :=
              mul_le_mul_of_nonneg_left ((Tn D n t).le_opNorm _) (Real.exp_nonneg _)
          _ ≤ Real.exp (-t) * (1 * ‖Rop D 1 zero_lt_one f‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Tn_norm_le D n ht) (norm_nonneg _))
                (Real.exp_nonneg _)
          _ = Real.exp (-t) * ‖Rop D 1 zero_lt_one f‖ := by rw [one_mul]
      have h0 : Tendsto (fun t : ℝ => Real.exp (-t) * ‖Rop D 1 zero_lt_one f‖) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖Rop D 1 zero_lt_one f‖
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hle h0
    have hcalc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'int hlim0
    have hF0 : F 0 = -(Rop D 1 zero_lt_one f) := by simp [F, Tn_zero]
    rw [hF0, zero_sub, neg_neg] at hcalc
    exact hcalc
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C := by
    obtain ⟨C, hC⟩ := hw_lim.cauchySeq.isBounded_range.subset_closedBall (0 : L2 D)
    exact ⟨C, fun n => by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨n, rfl⟩⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hdom : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • Tn D n t (w n))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • Top hD t f)) := by
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ => Real.exp (-t) * max C 0) ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (fun t : ℝ => Real.exp (-t) • Tn D n t (w n)) :=
        (Real.continuous_exp.comp continuous_neg).smul
          (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Tn_apply D n s (w n)).continuousAt)
      exact hcont.aestronglyMeasurable
    · exact IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const (max C 0))
        (fun t _ => by simp [neg_one_mul]) measurableSet_Ioi
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-t) * ‖Tn D n t (w n)‖
          ≤ Real.exp (-t) * (‖Tn D n t‖ * ‖w n‖) :=
            mul_le_mul_of_nonneg_left ((Tn D n t).le_opNorm _) (Real.exp_nonneg _)
        _ ≤ Real.exp (-t) * (1 * max C 0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Tn_norm_le D n (le_of_lt ht)) ((hC n).trans (le_max_left _ _))
                (norm_nonneg _) zero_le_one) (Real.exp_nonneg _)
        _ = Real.exp (-t) * max C 0 := by rw [one_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine Tendsto.const_smul ?_ (Real.exp (-t))
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hw_lim (ε / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_Tn_Top hD (le_of_lt ht) f) (ε / 2) (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hsp : Tn D n t (w n) - Top hD t f =
          Tn D n t (w n - f) + (Tn D n t f - Top hD t f) := by
        rw [map_sub (Tn D n t) (w n) f, sub_add_sub_cancel]
      have hb1 : ‖Tn D n t (w n - f)‖ < ε / 2 := by
        calc ‖Tn D n t (w n - f)‖ ≤ ‖Tn D n t‖ * ‖w n - f‖ := (Tn D n t).le_opNorm _
          _ ≤ 1 * ‖w n - f‖ := mul_le_mul_of_nonneg_right (Tn_norm_le D n (le_of_lt ht)) (norm_nonneg _)
          _ < ε / 2 := by rw [one_mul]; simpa [dist_eq_norm] using hN₁ n ((le_max_left _ _).trans hn)
      have hb2 : ‖Tn D n t f - Top hD t f‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ n ((le_max_right _ _).trans hn)
      calc ‖Tn D n t (w n) - Top hD t f‖
          ≤ ‖Tn D n t (w n - f)‖ + ‖Tn D n t f - Top hD t f‖ := by rw [hsp]; exact norm_add_le _ _
        _ < ε := by linarith
  simp_rw [hint_n] at hdom
  exact (tendsto_nhds_unique hdom tendsto_const_nhds)

lemma neg_inner_Bn_le_half_grad_sq (D : Set Point) (n : ℕ) (u : L2 D) (g : L2Vec D)
    (hwg : OMA.S_mo_279733.weakGradient D u g) :
    -⟪Bn D n u, u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
  have hn1 := nat_add_one_pos n
  set lam : ℝ := (n : ℝ) + 1
  let un : L2 D := lam • Rn D n u
  let gn : L2Vec D := lam • resolventGrad D lam u
  have e1 := resolvent_var_eq_L2Vec D hn1 u hwg
  have e2 := resolvent_var_eq_L2Vec D hn1 u (resolvent_weakGradient D lam u)
  have hB : -⟪Bn D n u, u⟫_ℝ = (1 / 2 : ℝ) * ⟪gn, g⟫_ℝ := by
    have hBu : Bn D n u = lam • (un - u) := rfl
    rw [hBu, inner_smul_left, conj_trivial, inner_sub_left]
    have hun_inner : ⟪un, u⟫_ℝ = lam * ⟪resolventFun D lam u, u⟫_ℝ := by
      have hdef : un = lam • resolventFun D lam u := rfl
      rw [hdef, inner_smul_left, conj_trivial]
    have hgn_inner : ⟪gn, g⟫_ℝ = lam * ⟪resolventGrad D lam u, g⟫_ℝ := by
      simp only [gn, inner_smul_left, conj_trivial]
    rw [hun_inner, hgn_inner]
    linear_combination -lam * e1
  have hgn_sq : (1 / 2 : ℝ) * ‖gn‖ ^ 2 ≤ -⟪Bn D n u, u⟫_ℝ := by
    have h1 : lam * ‖un‖ ^ 2 + (1 / 2 : ℝ) * ‖gn‖ ^ 2 = lam * ⟪u, un⟫_ℝ := by
      have hun_norm : ‖un‖ ^ 2 = lam ^ 2 * ⟪resolventFun D lam u, resolventFun D lam u⟫_ℝ := by
        have hdef : un = lam • resolventFun D lam u := rfl
        rw [← real_inner_self_eq_norm_sq, hdef, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      have hgn_norm : ‖gn‖ ^ 2 = lam ^ 2 * ⟪resolventGrad D lam u, resolventGrad D lam u⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [gn, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      have huun : ⟪u, un⟫_ℝ = lam * ⟪u, resolventFun D lam u⟫_ℝ := by
        have hdef : un = lam • resolventFun D lam u := rfl
        rw [hdef, inner_smul_right]
      rw [hun_norm, hgn_norm, huun]
      linear_combination lam ^ 2 * e2
    have hBu : -⟪Bn D n u, u⟫_ℝ = lam * (‖u‖ ^ 2 - ⟪u, un⟫_ℝ) := by
      have h0 : Bn D n u = lam • (un - u) := rfl
      rw [h0, inner_smul_left, conj_trivial, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm un u]
      ring
    have hdiff_sq : ‖u - un‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, un⟫_ℝ + ‖un‖ ^ 2 := norm_sub_sq_real u un
    have hnn : 0 ≤ lam * ‖u - un‖ ^ 2 := mul_nonneg hn1.le (sq_nonneg _)
    nlinarith [h1, hBu, hdiff_sq, hnn]
  have hgn_le_g : ‖gn‖ ≤ ‖g‖ := by
    have hcs : ⟪gn, g⟫_ℝ ≤ ‖gn‖ * ‖g‖ := real_inner_le_norm gn g
    by_cases h0 : ‖gn‖ = 0
    · rw [h0]; exact norm_nonneg g
    · have hpos : 0 < ‖gn‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hcs : ⟪gn, g⟫_ℝ ≤ ‖gn‖ * ‖g‖ := real_inner_le_norm gn g
  nlinarith [norm_nonneg gn, norm_nonneg g]

lemma Top_one_energy_lower_bound {D : Set Point} (hD : IsOpen D) (u : L2 D) (g : L2Vec D)
    (hwg : OMA.S_mo_279733.weakGradient D u g) :
    ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖g‖ ^ 2 ≤ ⟪Top hD 1 u, u⟫_ℝ := by
  have hlim : Tendsto (fun n : ℕ => ⟪Tn D n 1 u, u⟫_ℝ) atTop (𝓝 ⟪Top hD 1 u, u⟫_ℝ) :=
    (tendsto_Tn_Top hD zero_le_one u).inner tendsto_const_nhds
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  let φ : ℝ → ℝ := fun s => ⟪Tn D n s u, u⟫_ℝ
  let φ' : ℝ → ℝ := fun s => ⟪Tn D n s (Bn D n u), u⟫_ℝ
  let φ'' : ℝ → ℝ := fun s => ⟪Tn D n s (Bn D n (Bn D n u)), u⟫_ℝ
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s =>
    ((hasDerivAt_Tn_apply D n s u).inner ℝ (hasDerivAt_const s u)).congr_deriv (by simp [φ'])
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := fun s =>
    ((hasDerivAt_Tn_apply D n s (Bn D n u)).inner ℝ (hasDerivAt_const s u)).congr_deriv (by simp [φ''])
  have hφ''_nonneg : ∀ s : ℝ, 0 ≤ φ'' s := fun s => by
    dsimp only [φ'']
    have hsp : s = s / 2 + s / 2 := by ring
    conv_rhs => rw [hsp, Tn_add]
    change 0 ≤ ⟪Tn D n (s / 2) (Tn D n (s / 2) (Bn D n (Bn D n u))), u⟫_ℝ
    rw [Tn_symm]
    have hcomm : Tn D n (s / 2) (Bn D n (Bn D n u)) = Bn D n (Tn D n (s / 2) (Bn D n u)) :=
      congrArg (fun T : Op D => T (Bn D n u)) (Tn_comm_Bn D n n (s / 2))
    rw [hcomm, Bn_symm]
    have hcomm2 : Tn D n (s / 2) (Bn D n u) = Bn D n (Tn D n (s / 2) u) :=
      congrArg (fun T : Op D => T u) (Tn_comm_Bn D n n (s / 2))
    rw [hcomm2, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hφ'_mono : Monotone φ' :=
    monotone_of_deriv_nonneg (fun s => (hφ'_deriv s).differentiableAt)
      (fun s => by rw [(hφ'_deriv s).deriv]; exact hφ''_nonneg s)
  let ψ : ℝ → ℝ := φ + fun s => (1 / 2 : ℝ) * ‖g‖ ^ 2 * s
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (φ' s + (1 / 2 : ℝ) * ‖g‖ ^ 2) s := fun s => by
    have h2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * ‖g‖ ^ 2 * y) ((1 / 2 : ℝ) * ‖g‖ ^ 2) s := by
      simpa using (hasDerivAt_id s).const_mul ((1 / 2 : ℝ) * ‖g‖ ^ 2)
    exact (hφ_deriv s).add h2
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hψ_deriv s).deriv]
    have h1 : φ' 0 ≤ φ' s := hφ'_mono (le_of_lt (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hs).1)
    have h0 : φ' 0 = ⟪Bn D n u, u⟫_ℝ := by simp [φ', Tn_zero]
    have hbd := neg_inner_Bn_le_half_grad_sq D n u g hwg
    linarith
  have hle := hψ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hψ0 : ψ 0 = ‖u‖ ^ 2 := by simp [ψ, φ, Tn_zero, real_inner_self_eq_norm_sq]
  have hψ1 : ψ 1 = ⟪Tn D n 1 u, u⟫_ℝ + (1 / 2 : ℝ) * ‖g‖ ^ 2 := by simp [ψ, φ]
  linarith

lemma norm_Bn_Tn_le (D : Set Point) (n : ℕ) {t : ℝ} (ht : 0 < t) (f : L2 D) :
    ‖Bn D n (Tn D n t f)‖ ≤ t⁻¹ * ‖f‖ := by
  let e : ℝ → ℝ := fun s => ⟪Tn D n s f, Tn D n s f⟫_ℝ
  let d : ℝ → ℝ := fun s => -⟪Bn D n (Tn D n s f), Tn D n s f⟫_ℝ
  let a : ℝ → ℝ := fun s => ⟪Bn D n (Tn D n s f), Bn D n (Tn D n s f)⟫_ℝ
  have hT_deriv : ∀ s : ℝ, HasDerivAt (fun u => Tn D n u f) (Bn D n (Tn D n s f)) s := fun s => by
    have h1 := hasDerivAt_Tn_apply D n s f
    have hcomm : Tn D n s (Bn D n f) = Bn D n (Tn D n s f) :=
      congrArg (fun T : Op D => T f) (Tn_comm_Bn D n n s)
    rwa [hcomm] at h1
  have hBT_deriv : ∀ s : ℝ, HasDerivAt (fun u => Bn D n (Tn D n u f))
      (Bn D n (Bn D n (Tn D n s f))) s := fun s => by
    exact (Bn D n).hasFDerivAt.comp_hasDerivAt s (hT_deriv s)
  have he_deriv : ∀ s : ℝ, HasDerivAt e (-2 * d s) s := fun s => by
    have h1 := (hT_deriv s).inner ℝ (hT_deriv s)
    refine h1.congr_deriv ?_
    dsimp only [d]
    rw [real_inner_comm (Tn D n s f) (Bn D n (Tn D n s f))]
    ring
  have hd_deriv : ∀ s : ℝ, HasDerivAt d (-2 * a s) s := fun s => by
    have h1 := ((hBT_deriv s).inner ℝ (hT_deriv s)).neg
    refine h1.congr_deriv ?_
    dsimp only [a]
    rw [Bn_symm D n (Bn D n (Tn D n s f)) (Tn D n s f)]
    ring
  have ha_deriv : ∀ s : ℝ, HasDerivAt a (2 * ⟪Bn D n (Bn D n (Tn D n s f)), Bn D n (Tn D n s f)⟫_ℝ) s :=
    fun s => by
      have h1 := (hBT_deriv s).inner ℝ (hBT_deriv s)
      refine h1.congr_deriv ?_
      rw [real_inner_comm (Bn D n (Tn D n s f))]
      ring
  have ha_anti : Antitone a :=
    antitone_of_deriv_nonpos (fun s => (ha_deriv s).differentiableAt) fun s => by
      rw [(ha_deriv s).deriv]
      linarith [Bn_nonpos D n (Bn D n (Tn D n s f))]
  have hd_anti : Antitone d :=
    antitone_of_deriv_nonpos (fun s => (hd_deriv s).differentiableAt) fun s => by
      rw [(hd_deriv s).deriv]
      have ha_nn : 0 ≤ a s := by rw [show a s = ‖Bn D n (Tn D n s f)‖ ^ 2 from real_inner_self_eq_norm_sq _]; positivity
      linarith
  have hd_half : t * d (t / 2) ≤ ‖f‖ ^ 2 := by
    let g₁ : ℝ → ℝ := e + fun s => 2 * d (t / 2) * s
    have hg₁_d : ∀ s : ℝ, HasDerivAt g₁ (-2 * d s + 2 * d (t / 2)) s := fun s => by
      have h2 : HasDerivAt (fun y : ℝ => 2 * d (t / 2) * y) (2 * d (t / 2)) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * d (t / 2))
      exact (he_deriv s).add h2
    have hg₁_anti : AntitoneOn g₁ (Set.Icc 0 (t / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (t / 2))
        (fun s _ => (hg₁_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hg₁_d s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [(hg₁_d s).deriv]
      have hle : s ≤ t / 2 := le_of_lt (interior_Icc (a := (0 : ℝ)) (b := t / 2) ▸ hs).2
      have := hd_anti hle
      linarith
    have h0le : (0 : ℝ) ≤ t / 2 := by positivity
    have hcomp := hg₁_anti (Set.left_mem_Icc.mpr h0le) (Set.right_mem_Icc.mpr h0le) h0le
    have he0 : e 0 = ‖f‖ ^ 2 := by simp [e, Tn_zero, real_inner_self_eq_norm_sq]
    have he_nn : 0 ≤ e (t / 2) := by rw [show e (t / 2) = ‖Tn D n (t / 2) f‖ ^ 2 from real_inner_self_eq_norm_sq _]; positivity
    dsimp only [g₁, Pi.add_apply] at hcomp
    linarith
  have ha_t : t * a t ≤ d (t / 2) := by
    let g₂ : ℝ → ℝ := d + fun s => 2 * a t * s
    have hg₂_d : ∀ s : ℝ, HasDerivAt g₂ (-2 * a s + 2 * a t) s := fun s => by
      have h2 : HasDerivAt (fun y : ℝ => 2 * a t * y) (2 * a t) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * a t)
      exact (hd_deriv s).add h2
    have hg₂_anti : AntitoneOn g₂ (Set.Icc (t / 2) t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (t / 2) t)
        (fun s _ => (hg₂_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hg₂_d s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [(hg₂_d s).deriv]
      have hle : s ≤ t := le_of_lt (interior_Icc (a := t / 2) (b := t) ▸ hs).2
      have := ha_anti hle
      linarith
    have hle : t / 2 ≤ t := by linarith
    have hcomp := hg₂_anti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    have hd_nn : 0 ≤ d t := by dsimp only [d]; linarith [Bn_nonpos D n (Tn D n t f)]
    dsimp only [g₂, Pi.add_apply] at hcomp
    linarith
  have hsq : t ^ 2 * ‖Bn D n (Tn D n t f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hat_eq : a t = ‖Bn D n (Tn D n t f)‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [← hat_eq]
    nlinarith
  have hmul : (t * ‖Bn D n (Tn D n t f)‖) ^ 2 ≤ ‖f‖ ^ 2 := by linarith
  have hlin : t * ‖Bn D n (Tn D n t f)‖ ≤ ‖f‖ := by
    have h1 := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_sq (mul_nonneg ht.le (norm_nonneg _)), Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  rw [inv_mul_eq_div, le_div_iff₀' ht]
  exact hlin

lemma tendsto_Bn_Tn_range {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (h : L2 D) :
    Tendsto (fun n : ℕ => Bn D n (Tn D n t (Rop D 1 zero_lt_one h)))
      atTop (𝓝 (Top hD t (Rop D 1 zero_lt_one h - h))) := by
  have hrew : (fun n : ℕ => Bn D n (Tn D n t (Rop D 1 zero_lt_one h))) =
      fun n => Tn D n t (Bn D n (Rop D 1 zero_lt_one h)) :=
    funext fun n => (congrArg (fun T : Op D => T (Rop D 1 zero_lt_one h)) (Tn_comm_Bn D n n t)).symm
  rw [hrew, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_Bn_R1 hD h) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_Tn_Top hD ht.le (Rop D 1 zero_lt_one h - h)) (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [dist_eq_norm]
  let w := Rop D 1 zero_lt_one h - h
  have hsp : Tn D n t (Bn D n (Rop D 1 zero_lt_one h)) - Top hD t w =
      Tn D n t (Bn D n (Rop D 1 zero_lt_one h) - w) + (Tn D n t w - Top hD t w) := by
    rw [map_sub (Tn D n t) (Bn D n (Rop D 1 zero_lt_one h)) w, sub_add_sub_cancel]
  have hb1 : ‖Tn D n t (Bn D n (Rop D 1 zero_lt_one h) - w)‖ < ε / 2 := by
    calc ‖Tn D n t (Bn D n (Rop D 1 zero_lt_one h) - w)‖
        ≤ ‖Tn D n t‖ * ‖Bn D n (Rop D 1 zero_lt_one h) - w‖ := (Tn D n t).le_opNorm _
      _ ≤ 1 * ‖Bn D n (Rop D 1 zero_lt_one h) - w‖ :=
          mul_le_mul_of_nonneg_right (Tn_norm_le D n ht.le) (norm_nonneg _)
      _ < ε / 2 := by rw [one_mul]; simpa [dist_eq_norm, w] using hN₁ n ((le_max_left _ _).trans hn)
  have hb2 : ‖Tn D n t w - Top hD t w‖ < ε / 2 := by
    simpa [dist_eq_norm, w] using hN₂ n ((le_max_right _ _).trans hn)
  calc ‖Tn D n t (Bn D n (Rop D 1 zero_lt_one h)) - Top hD t w‖
      ≤ ‖Tn D n t (Bn D n (Rop D 1 zero_lt_one h) - w)‖ + ‖Tn D n t w - Top hD t w‖ := by
        rw [hsp]; exact norm_add_le _ _
    _ < ε := by linarith

lemma cauchySeq_Bn_Tn {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (f : L2 D) :
    CauchySeq (fun n : ℕ => Bn D n (Tn D n t f)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨h, hh⟩ : ∃ h : L2 D, dist (Rop D 1 zero_lt_one h) f < (ε * t) / 3 := by
    have hd := Metric.denseRange_iff.mp (denseRange_Rop hD 1 zero_lt_one) f ((ε * t) / 3) (by positivity)
    rcases hd with ⟨h, hh⟩
    exact ⟨h, by rwa [dist_comm]⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_Bn_Tn_range hD ht h).cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  let g := Rop D 1 zero_lt_one h
  have hsp : Bn D n (Tn D n t f) - Bn D m (Tn D m t f) =
      Bn D n (Tn D n t (f - g)) + (Bn D n (Tn D n t g) - Bn D m (Tn D m t g)) +
        Bn D m (Tn D m t (g - f)) := by
    rw [map_sub (Tn D n t) f g, map_sub (Bn D n), map_sub (Tn D m t) g f, map_sub (Bn D m),
      sub_add_sub_cancel, sub_add_sub_cancel]
  have hgf : ‖g - f‖ < (ε * t) / 3 := by rwa [dist_eq_norm] at hh
  have hfg : ‖f - g‖ < (ε * t) / 3 := by rwa [norm_sub_rev]
  have h1 : ‖Bn D n (Tn D n t (f - g))‖ < ε / 3 := by
    calc ‖Bn D n (Tn D n t (f - g))‖ ≤ t⁻¹ * ‖f - g‖ := norm_Bn_Tn_le D n ht _
      _ < t⁻¹ * ((ε * t) / 3) := mul_lt_mul_of_pos_left hfg (inv_pos.mpr ht)
      _ = ε / 3 := by field_simp [ht.ne']
  have h3 : ‖Bn D m (Tn D m t (g - f))‖ < ε / 3 := by
    calc ‖Bn D m (Tn D m t (g - f))‖ ≤ t⁻¹ * ‖g - f‖ := norm_Bn_Tn_le D m ht _
      _ < t⁻¹ * ((ε * t) / 3) := mul_lt_mul_of_pos_left hgf (inv_pos.mpr ht)
      _ = ε / 3 := by field_simp [ht.ne']
  have h2 : ‖Bn D n (Tn D n t g) - Bn D m (Tn D m t g)‖ < ε / 3 := by
    simpa [dist_eq_norm, g] using hN n hn m hm
  calc ‖Bn D n (Tn D n t f) - Bn D m (Tn D m t f)‖
      ≤ ‖Bn D n (Tn D n t (f - g)) + (Bn D n (Tn D n t g) - Bn D m (Tn D m t g))‖ +
          ‖Bn D m (Tn D m t (g - f))‖ := by rw [hsp]; exact norm_add_le _ _
    _ ≤ (‖Bn D n (Tn D n t (f - g))‖ + ‖Bn D n (Tn D n t g) - Bn D m (Tn D m t g)‖) +
          ‖Bn D m (Tn D m t (g - f))‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

def ATop (D : Set Point) (t : ℝ) (f : L2 D) : L2 D :=
  -(limUnder atTop (fun n : ℕ => Bn D n (Tn D n t f)))

lemma tendsto_Bn_Tn_neg_ATop {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (f : L2 D) :
    Tendsto (fun n : ℕ => Bn D n (Tn D n t f)) atTop (𝓝 (-ATop D t f)) := by
  rw [ATop, neg_neg]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_Bn_Tn hD ht f))

lemma norm_ATop_le {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (f : L2 D) :
    ‖ATop D t f‖ ≤ t⁻¹ * ‖f‖ := by
  have hlim := (tendsto_Bn_Tn_neg_ATop hD ht f).norm
  rw [norm_neg] at hlim
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => norm_Bn_Tn_le D n ht f)

lemma ATop_sub {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (u v : L2 D) :
    ATop D t (u - v) = ATop D t u - ATop D t v := by
  have h1 := tendsto_Bn_Tn_neg_ATop hD ht (u - v)
  have h2 := (tendsto_Bn_Tn_neg_ATop hD ht u).sub (tendsto_Bn_Tn_neg_ATop hD ht v)
  have heq : (fun n : ℕ => Bn D n (Tn D n t (u - v))) =
      fun n => Bn D n (Tn D n t u) - Bn D n (Tn D n t v) :=
    funext fun n => by rw [map_sub (Tn D n t), map_sub (Bn D n)]
  rw [heq] at h1
  have hu := tendsto_nhds_unique h1 h2
  exact neg_injective (by rw [hu, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg])

lemma Top_eq_R1_add_ATop_range {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (h : L2 D) :
    Top hD t (Rop D 1 zero_lt_one h) =
      Rop D 1 zero_lt_one (Top hD t (Rop D 1 zero_lt_one h) + ATop D t (Rop D 1 zero_lt_one h)) := by
  have hA_eq : -ATop D t (Rop D 1 zero_lt_one h) = Top hD t (Rop D 1 zero_lt_one h - h) :=
    tendsto_nhds_unique (tendsto_Bn_Tn_neg_ATop hD ht (Rop D 1 zero_lt_one h))
      (tendsto_Bn_Tn_range hD ht h)
  have hsum : Top hD t (Rop D 1 zero_lt_one h) + ATop D t (Rop D 1 zero_lt_one h) = Top hD t h := by
    rw [map_sub (Top hD t)] at hA_eq
    have hA' : ATop D t (Rop D 1 zero_lt_one h) = Top hD t h - Top hD t (Rop D 1 zero_lt_one h) := by
      rw [neg_eq_iff_eq_neg.mp hA_eq, neg_sub]
    rw [hA', add_sub_cancel]
  rw [hsum, Top_comm_Rop hD ht.le zero_lt_one h]

lemma sub_eq_sub_sub_of_eq {E : Type*} [AddCommGroup E] {a b c d : E} (h : b = d) :
    a - c = (a - b) - (c - d) := by
  subst h; abel

lemma Top_eq_R1_add_ATop {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (f : L2 D) :
    Top hD t f = Rop D 1 zero_lt_one (Top hD t f + ATop D t f) := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨h, hh⟩ : ∃ h : L2 D, dist (Rop D 1 zero_lt_one h) f < ε / (2 + t⁻¹) := by
    have hd := Metric.denseRange_iff.mp (denseRange_Rop hD 1 zero_lt_one) f
      (ε / (2 + t⁻¹)) (by positivity)
    rcases hd with ⟨h, hh⟩
    exact ⟨h, by rwa [dist_comm]⟩
  let g := Rop D 1 zero_lt_one h
  have hfg : ‖f - g‖ < ε / (2 + t⁻¹) := by rwa [dist_eq_norm, norm_sub_rev] at hh
  have hdiff : Top hD t f - Rop D 1 zero_lt_one (Top hD t f + ATop D t f) =
      Top hD t (f - g) - Rop D 1 zero_lt_one (Top hD t (f - g) + ATop D t (f - g)) := by
    have hR : Rop D 1 zero_lt_one (Top hD t f + ATop D t f) -
        Rop D 1 zero_lt_one (Top hD t g + ATop D t g) =
        Rop D 1 zero_lt_one (Top hD t (f - g) + ATop D t (f - g)) := by
      rw [← map_sub (Rop D 1 zero_lt_one), map_sub (Top hD t) f g, ATop_sub hD ht f g]
      congr 1
      exact add_sub_add_comm _ _ _ _
    rw [sub_eq_sub_sub_of_eq (Top_eq_R1_add_ATop_range hD ht h), ← map_sub (Top hD t) f g, hR]
  rw [hdiff]
  have hbT : ‖Top hD t (f - g)‖ ≤ ‖f - g‖ := by
    calc ‖Top hD t (f - g)‖ ≤ ‖Top hD t‖ * ‖f - g‖ := (Top hD t).le_opNorm _
      _ ≤ 1 * ‖f - g‖ := mul_le_mul_of_nonneg_right (Top_norm_le hD t) (norm_nonneg _)
      _ = ‖f - g‖ := one_mul _
  have hbA : ‖ATop D t (f - g)‖ ≤ t⁻¹ * ‖f - g‖ := norm_ATop_le hD ht (f - g)
  have hbR : ‖Rop D 1 zero_lt_one (Top hD t (f - g) + ATop D t (f - g))‖ ≤
      ‖Top hD t (f - g)‖ + ‖ATop D t (f - g)‖ := by
    calc ‖Rop D 1 zero_lt_one (Top hD t (f - g) + ATop D t (f - g))‖
        ≤ ‖Rop D 1 zero_lt_one‖ * ‖Top hD t (f - g) + ATop D t (f - g)‖ :=
          (Rop D 1 zero_lt_one).le_opNorm _
      _ ≤ 1⁻¹ * (‖Top hD t (f - g)‖ + ‖ATop D t (f - g)‖) :=
          mul_le_mul (Rop_norm_le D zero_lt_one) (norm_add_le _ _) (norm_nonneg _) (by norm_num)
      _ = ‖Top hD t (f - g)‖ + ‖ATop D t (f - g)‖ := by norm_num
  calc ‖Top hD t (f - g) - Rop D 1 zero_lt_one (Top hD t (f - g) + ATop D t (f - g))‖
      ≤ ‖Top hD t (f - g)‖ + ‖Rop D 1 zero_lt_one (Top hD t (f - g) + ATop D t (f - g))‖ :=
        norm_sub_le _ _
    _ ≤ (2 + t⁻¹) * ‖f - g‖ := by linarith
    _ ≤ (2 + t⁻¹) * (ε / (2 + t⁻¹)) :=
        mul_le_mul_of_nonneg_left hfg.le (by positivity)
    _ = ε := by field_simp [(by positivity : (2 + t⁻¹) ≠ 0)]

lemma Top_weakGradient_and_bound {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) (f : L2 D) :
    ∃ g : L2Vec D,
      OMA.S_mo_279733.weakGradient D (Top hD t f) g ∧
      ‖g‖ ^ 2 ≤ (2 / t) * ‖f‖ ^ 2 ∧
      ∀ (v : L2 D) (h : Point → Point), OMA.S_mo_279733.weakGradient D v h →
        (1 / 2 : ℝ) * (∫ x in D, ⟪g x, h x⟫_ℝ) = ⟪ATop D t f, v⟫_ℝ := by
  let w : L2 D := Top hD t f + ATop D t f
  have hTw : Top hD t f = resolventFun D 1 w := Top_eq_R1_add_ATop hD ht f
  refine ⟨resolventGrad D 1 w, ?_, ?_, ?_⟩
  · rw [hTw]; exact resolvent_weakGradient D 1 w
  · have hvar := resolvent_var_eq_L2Vec D zero_lt_one w (resolvent_weakGradient D 1 w)
    rw [← hTw] at hvar
    have hinner : ⟪w, Top hD t f⟫_ℝ = ⟪Top hD t f, Top hD t f⟫_ℝ + ⟪ATop D t f, Top hD t f⟫_ℝ :=
      inner_add_left _ _ _
    have hgrad_eq : (1 / 2 : ℝ) * ‖resolventGrad D 1 w‖ ^ 2 = ⟪ATop D t f, Top hD t f⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      linarith
    have hAT : ⟪ATop D t f, Top hD t f⟫_ℝ ≤ t⁻¹ * ‖f‖ ^ 2 := by
      calc ⟪ATop D t f, Top hD t f⟫_ℝ
          ≤ ‖ATop D t f‖ * ‖Top hD t f‖ := real_inner_le_norm _ _
        _ ≤ (t⁻¹ * ‖f‖) * (‖Top hD t‖ * ‖f‖) :=
            mul_le_mul (norm_ATop_le hD ht f) ((Top hD t).le_opNorm f) (norm_nonneg _) (by positivity)
        _ ≤ (t⁻¹ * ‖f‖) * (1 * ‖f‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Top_norm_le hD t) (norm_nonneg _)) (by positivity)
        _ = t⁻¹ * ‖f‖ ^ 2 := by ring
    rw [div_eq_mul_inv]
    linarith
  · intro v h hwg
    have hvar := resolvent_var_eq D zero_lt_one w hwg
    rw [← hTw] at hvar
    have hinner : ⟪w, v⟫_ℝ = ⟪Top hD t f, v⟫_ℝ + ⟪ATop D t f, v⟫_ℝ := inner_add_left _ _ _
    linarith

/-! ### Stage 4: Beurling-Deny positivity of the resolvent and semigroup -/

lemma conv_hasFDerivAt_and_cont {K : Point → ℝ} (hK_cd : ContDiff ℝ ∞ K)
    (hK_supp : HasCompactSupport K) {F : Point → ℝ} (hF : MemLp F 2 volume) :
    (∀ x₀ : Point, HasFDerivAt (fun x : Point => ∫ y : Point, K (x - y) * F y)
      (∫ y : Point, F y • fderiv ℝ K (x₀ - y)) x₀) ∧
    Continuous (fun x : Point => ∫ y : Point, F y • fderiv ℝ K (x - y)) := by
  obtain ⟨R₀, hR₀⟩ := hK_supp.isBounded.subset_closedBall (0 : Point)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hK_zero : ∀ z : Point, R < ‖z‖ → K z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have h1 : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
      have : R₀ ≤ R := le_max_left _ _
      linarith
  have hfderiv_zero : ∀ z : Point, R < ‖z‖ → fderiv ℝ K z = 0 := fun z hz => by
    have hev : K =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      exact hK_zero w hw
    exact hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
  have hK_cd1 : ContDiff ℝ 1 K := hK_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hfd_cont : Continuous (fderiv ℝ K) := hK_cd1.continuous_fderiv (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Point) R).exists_bound_of_continuousOn hfd_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hfd_le : ∀ z : Point, ‖fderiv ℝ K z‖ ≤ M := fun z => by
    by_cases hz : ‖z‖ ≤ R
    · exact (hM₀ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans (le_max_left _ _)
    · push Not at hz
      rw [hfderiv_zero z hz, norm_zero]
      exact hM_nn
  obtain ⟨MK₀, hMK₀⟩ := (isCompact_closedBall (0 : Point) R).exists_bound_of_continuousOn
    hK_cd.continuous.continuousOn
  let MK : ℝ := max MK₀ 0
  have hMK_nn : 0 ≤ MK := le_max_right _ _
  have hK_le : ∀ z : Point, |K z| ≤ MK := fun z => by
    by_cases hz : ‖z‖ ≤ R
    · have := hMK₀ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · push Not at hz
      rw [hK_zero z hz, abs_zero]
      exact hMK_nn
  have hint_ind : ∀ (x₀ : Point) (r : ℝ),
      Integrable (Set.indicator (Metric.closedBall x₀ r) (fun y : Point => |F y|)) volume := by
    intro x₀ r
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall x₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact (hF.restrict _).integrable one_le_two |>.norm
  have hfd_bound : ∀ (x₀ : Point), ∀ x ∈ Metric.ball x₀ 1, ∀ y : Point,
      ‖F y • fderiv ℝ K (x - y)‖ ≤
        Set.indicator (Metric.closedBall x₀ (R + 1)) (fun y => M * |F y|) y := by
    intro x₀ x hx y
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ Metric.closedBall x₀ (R + 1)
    · rw [Set.indicator_of_mem hy, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfd_le (x - y)) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy]
      have hgt : R + 1 < ‖y - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hx1 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxy : R < ‖x - y‖ := by
        have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - x₀)
        have hrev : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
        linarith
      rw [hfderiv_zero (x - y) hxy, norm_zero, mul_zero]
  have hderiv : ∀ x₀ : Point, HasFDerivAt (fun x : Point => ∫ y : Point, K (x - y) * F y)
      (∫ y : Point, F y • fderiv ℝ K (x₀ - y)) x₀ := by
    intro x₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => K (x - y) * F y)
      (F' := fun x y => F y • fderiv ℝ K (x - y))
      (bound := Set.indicator (Metric.closedBall x₀ (R + 1)) (fun y => M * |F y|))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (hK_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hF.aestronglyMeasurable
    · refine ((hint_ind x₀ R).const_mul MK).mono'
        ((hK_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hF.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ Metric.closedBall x₀ R
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_right (hK_le (x₀ - y)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hgt : R < ‖x₀ - y‖ := by
          have : R < ‖y - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
          rwa [norm_sub_rev]
        rw [hK_zero (x₀ - y) hgt, abs_zero, zero_mul]
    · exact hF.aestronglyMeasurable.smul
        (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y x hx => hfd_bound x₀ x hx y
    · have heq : Set.indicator (Metric.closedBall x₀ (R + 1)) (fun y => M * |F y|) =
          fun y => M * Set.indicator (Metric.closedBall x₀ (R + 1)) (fun y => |F y|) y := by
        ext y; by_cases hy : y ∈ Metric.closedBall x₀ (R + 1) <;> simp [hy]
      rw [heq]
      exact (hint_ind x₀ (R + 1)).const_mul M
    · refine Filter.Eventually.of_forall fun y x _ => ?_
      have h1 : HasFDerivAt (fun w : Point => K (w - y)) (fderiv ℝ K (x - y)) x := by
        have hsub : HasFDerivAt (fun w : Point => w - y) (ContinuousLinearMap.id ℝ Point) x :=
          (hasFDerivAt_id x).sub_const y
        have ha := (hK_cd1.differentiable one_ne_zero (x - y)).hasFDerivAt.comp x hsub
        rw [ContinuousLinearMap.comp_id] at ha
        exact ha
      simpa [mul_comm] using h1.mul_const (F y)
  refine ⟨hderiv, continuous_iff_continuousAt.mpr fun x₀ => ?_⟩
  refine continuousAt_of_dominated
    (bound := Set.indicator (Metric.closedBall x₀ (R + 1)) (fun y => M * |F y|)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x =>
      hF.aestronglyMeasurable.smul (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with x hx
    exact Filter.Eventually.of_forall fun y => hfd_bound x₀ x hx y
  · have heq : Set.indicator (Metric.closedBall x₀ (R + 1)) (fun y => M * |F y|) =
        fun y => M * Set.indicator (Metric.closedBall x₀ (R + 1)) (fun y => |F y|) y := by
      ext y; by_cases hy : y ∈ Metric.closedBall x₀ (R + 1) <;> simp [hy]
    rw [heq]
    exact (hint_ind x₀ (R + 1)).const_mul M
  · refine Filter.Eventually.of_forall fun y => ?_
    have hc : Continuous (fun x : Point => F y • fderiv ℝ K (x - y)) := by fun_prop
    exact hc.continuousAt

lemma mol_contDiff_one {ε : ℝ} (hε : 0 < ε) {F : Point → ℝ} (hF : MemLp F 2 volume) :
    ContDiff ℝ 1 (mol ε F) := by
  have h1 := conv_hasFDerivAt_and_cont (molKernel_contDiff (ε := ε)) (molKernel_hasCompactSupport hε) hF
  rw [contDiff_one_iff_fderiv]
  have heq_mol : (mol ε F) = fun x : Point => ∫ y : Point, molKernel ε (x - y) * F y :=
    funext fun x => mol_eq_sub F x
  rw [heq_mol]
  refine ⟨fun x => (h1.1 x).differentiableAt, ?_⟩
  have hfd_eq : fderiv ℝ (fun x : Point => ∫ y : Point, molKernel ε (x - y) * F y) =
      fun x => ∫ y : Point, F y • fderiv ℝ (molKernel ε) (x - y) :=
    funext fun x => (h1.1 x).fderiv
  rw [hfd_eq]
  exact h1.2

lemma mol_fderiv_apply {ε : ℝ} (hε : 0 < ε) {F : Point → ℝ} (hF : MemLp F 2 volume)
    (x v : Point) :
    fderiv ℝ (mol ε F) x v = ∫ y : Point, F y * fderiv ℝ (molKernel ε) (x - y) v := by
  have h1 := conv_hasFDerivAt_and_cont (molKernel_contDiff (ε := ε)) (molKernel_hasCompactSupport hε) hF
  have heq_mol : (mol ε F) = fun z : Point => ∫ y : Point, molKernel ε (z - y) * F y :=
    funext fun z => mol_eq_sub F z
  rw [heq_mol, (h1.1 x).fderiv]
  have hint : Integrable (fun y : Point => F y • fderiv ℝ (molKernel ε) (x - y)) volume := by
    have hK_cd1 : ContDiff ℝ 1 (molKernel ε) :=
      molKernel_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hfd_cont : Continuous (fderiv ℝ (molKernel ε)) := hK_cd1.continuous_fderiv (by norm_num)
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Point) ε).exists_bound_of_continuousOn hfd_cont.continuousOn
    have hfd_zero : ∀ z : Point, ε < ‖z‖ → fderiv ℝ (molKernel ε) z = 0 := fun z hz => by
      have hev : molKernel ε =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact molKernel_zero_of_norm_ge hε hw.le
      exact hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    have hint_ind : Integrable (Set.indicator (Metric.closedBall x ε) (fun y : Point => |F y|)) volume := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall x ε)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact (hF.restrict _).integrable one_le_two |>.norm
    refine (hint_ind.const_mul (max M₀ 0)).mono'
      (hF.aestronglyMeasurable.smul (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ Metric.closedBall x ε
    · rw [Set.indicator_of_mem hy, mul_comm]
      have hxy : x - y ∈ Metric.closedBall (0 : Point) ε := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      exact mul_le_mul_of_nonneg_right ((hM₀ _ hxy).trans (le_max_left _ _)) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have hgt : ε < ‖x - y‖ := by
        have : ε < ‖y - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        rwa [norm_sub_rev]
      rw [hfd_zero (x - y) hgt, norm_zero, mul_zero]
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint
  simpa using hcomp.symm

def negSmooth (s : ℝ) : ℝ := if s < 0 then -(Real.sqrt (s ^ 2 + 1) - 1) else 0

def negSmooth' (s : ℝ) : ℝ := if s < 0 then -s / Real.sqrt (s ^ 2 + 1) else 0

lemma negSmooth_nonpos (s : ℝ) : negSmooth s ≤ 0 := by
  unfold negSmooth
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ Real.sqrt (s ^ 2 + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg s]
    linarith
  · exact le_refl 0

lemma negSmooth_mul_nonneg (s : ℝ) : 0 ≤ s * negSmooth s := by
  unfold negSmooth
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ Real.sqrt (s ^ 2 + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg s]
    nlinarith
  · simp

lemma negSmooth_mul_pos_of_neg {s : ℝ} (hs : s < 0) : 0 < s * negSmooth s := by
  unfold negSmooth
  rw [if_pos hs]
  have h1 : (1 : ℝ) < Real.sqrt (s ^ 2 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  nlinarith

lemma negSmooth'_bounds (s : ℝ) : 0 ≤ negSmooth' s ∧ negSmooth' s ≤ 1 := by
  unfold negSmooth'
  split_ifs with h
  · have hpos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr ?_⟩
    rw [Real.le_sqrt (by linarith) (by positivity)]; nlinarith
  · exact ⟨le_refl 0, zero_le_one⟩

lemma negSmooth_hasDerivAt (s : ℝ) : HasDerivAt negSmooth (negSmooth' s) s := by
  by_cases hlt : s < 0
  · have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
    have hrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + 1)) (2 * s / (2 * Real.sqrt (s ^ 2 + 1))) s :=
      hsq.sqrt (by positivity)
    have hneg : HasDerivAt (fun x : ℝ => -(Real.sqrt (x ^ 2 + 1) - 1)) (-s / Real.sqrt (s ^ 2 + 1)) s := by
      refine (hrt.sub_const 1).neg.congr_deriv ?_
      have hpos : Real.sqrt (s ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpos]
    rw [show negSmooth' s = -s / Real.sqrt (s ^ 2 + 1) by simp [negSmooth', hlt]]
    refine hneg.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
    simp [negSmooth, Set.mem_Iio.mp hx]
  · push Not at hlt
    by_cases hgt : 0 < s
    · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
      rw [show negSmooth' s = 0 by simp [negSmooth', not_lt.mpr hlt]]
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
      simp [negSmooth, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hx))]
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hgt) hlt
      subst hs0
      rw [show negSmooth' 0 = 0 by simp [negSmooth']]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hnorm_le : ∀ t : ℝ, ‖t⁻¹ • (negSmooth t - negSmooth 0)‖ ≤ |t| := by
        intro t
        simp only [negSmooth, lt_self_iff_false, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
        split_ifs with ht
        · have hpos : 0 < Real.sqrt (t ^ 2 + 1) + 1 := by positivity
          have hmul : (Real.sqrt (t ^ 2 + 1) - 1) * (Real.sqrt (t ^ 2 + 1) + 1) = t ^ 2 := by
            have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ t ^ 2 + 1)
            nlinarith
          have hle_t2 : Real.sqrt (t ^ 2 + 1) - 1 ≤ t ^ 2 := by nlinarith
          have hnn : 0 ≤ Real.sqrt (t ^ 2 + 1) - 1 := by
            have : (1 : ℝ) ≤ Real.sqrt (t ^ 2 + 1) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg t]
            linarith
          rw [abs_mul, abs_inv, abs_neg, abs_of_nonneg hnn]
          have hne : |t| ≠ 0 := abs_ne_zero.mpr (ne_of_lt ht)
          calc |t|⁻¹ * (Real.sqrt (t ^ 2 + 1) - 1)
              ≤ |t|⁻¹ * t ^ 2 := mul_le_mul_of_nonneg_left hle_t2 (by positivity)
            _ = |t|⁻¹ * |t| ^ 2 := by rw [sq_abs]
            _ = |t| := by field_simp [hne]
        · simp
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by simpa [zero_add] using hnorm_le t)
        (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)

lemma negSmooth'_lipschitz : ∀ a b : ℝ, |negSmooth' a - negSmooth' b| ≤ |a - b| := by
  have hneg_lip : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |negSmooth' a - negSmooth' b| ≤ |a - b| := by
    intro a b ha hb
    let g : ℝ → ℝ := fun x => -x / Real.sqrt (x ^ 2 + 1)
    have hge : ∀ x ≤ 0, negSmooth' x = g x := fun x hx => by
      by_cases h0 : x = 0
      · subst h0; simp [negSmooth', g]
      · simp [negSmooth', g, lt_of_le_of_ne hx h0]
    rw [hge a ha, hge b hb]
    have hg_d : ∀ x : ℝ, HasDerivAt g (-(x ^ 2 + 1)⁻¹ / Real.sqrt (x ^ 2 + 1)) x := fun x => by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
      have hrt : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 1)) (2 * x / (2 * Real.sqrt (x ^ 2 + 1))) x :=
        hsq.sqrt (by positivity)
      have hd := (hasDerivAt_neg x).div hrt (Real.sqrt_pos.mpr (by positivity)).ne'
      refine hd.congr_deriv ?_
      have hpos : Real.sqrt (x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq_rt : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
      field_simp [hpos, (by positivity : x ^ 2 + 1 ≠ 0)]
      nlinarith [hsq_rt]
    have hbd : ∀ x ∈ Set.univ, ‖-(x ^ 2 + 1)⁻¹ / Real.sqrt (x ^ 2 + 1)‖ ≤ 1 := fun x _ => by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (inv_pos.mpr (by positivity)),
        abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have h1 : (x ^ 2 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
      have h2 : (1 : ℝ) ≤ Real.sqrt (x ^ 2 + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg x]
      rw [div_le_one (by positivity)]
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hg_d x).hasDerivWithinAt) hbd convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using hmvt
  intro a b
  have hmin : ∀ x : ℝ, negSmooth' x = negSmooth' (min x 0) := fun x => by
    by_cases hx : x < 0
    · rw [min_eq_left hx.le]
    · rw [min_eq_right (not_lt.mp hx)]; simp [negSmooth', hx]
  rw [hmin a, hmin b]
  refine (hneg_lip (min a 0) (min b 0) (min_le_right _ _) (min_le_right _ _)).trans ?_
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · simp only [min_eq_left ha, min_eq_right hb, sub_zero, abs_of_nonpos ha]
    rw [abs_of_nonpos (by linarith)]; linarith
  · simp only [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg, abs_of_nonpos hb]
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp [min_eq_right ha, min_eq_right hb]

lemma negSmooth_lipschitz : ∀ a b : ℝ, |negSmooth a - negSmooth b| ≤ |a - b| := by
  intro a b
  have hbd : ∀ x ∈ Set.univ, ‖negSmooth' x‖ ≤ 1 := fun x _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (negSmooth'_bounds x).1]
    exact (negSmooth'_bounds x).2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (negSmooth_hasDerivAt x).hasDerivWithinAt) hbd convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hmvt

lemma negSmooth_abs_le (s : ℝ) : |negSmooth s| ≤ |s| := by
  have h := negSmooth_lipschitz s 0
  simpa [negSmooth] using h

lemma weakGradient_negSmooth_lhs_lim {D : Set Point} (hD : IsOpen D) (u : L2 D)
    {φ : Point → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (w : Point) :
    Tendsto (fun n : ℕ => ∫ x in D, negSmooth (mol ((n : ℝ) + 1)⁻¹ (Set.indicator D u) x) * fderiv ℝ φ x w)
      atTop (𝓝 (∫ x in D, negSmooth (u x) * fderiv ℝ φ x w)) := by
  let U : Point → ℝ := Set.indicator D u
  have hU_mem : MemLp U 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet).mpr (Lp.memLp u)
  have hv_mem : MemLp (fun x : Point => negSmooth (u x)) 2 (dx D) := by
    have hcont : Continuous negSmooth := continuous_iff_continuousAt.mpr fun s => (negSmooth_hasDerivAt s).continuousAt
    refine (Lp.memLp u).mono (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact negSmooth_abs_le (u x)
  have hfd_cont : Continuous (fun x : Point => fderiv ℝ φ x w) :=
    ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by norm_num)).clm_apply
      continuous_const
  obtain ⟨Mφ₀, hMφ₀⟩ := hφ_supp.exists_bound_of_continuousOn hfd_cont.continuousOn
  let Mφ : ℝ := max Mφ₀ 0
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hfd_zero : ∀ x ∉ tsupport φ, fderiv ℝ φ x w = 0 := fun x hx => by
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd0 : fderiv ℝ φ x = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    rw [hfd0]; rfl
  have hV_lt : volume (tsupport φ) < ⊤ := hφ_supp.measure_lt_top
  have hV_nn : 0 ≤ (volume (tsupport φ)).toReal := ENNReal.toReal_nonneg
  have hbound : ∀ n : ℕ,
      |((∫ x in D, negSmooth (mol ((n : ℝ) + 1)⁻¹ U x) * fderiv ℝ φ x w) -
        ∫ x in D, negSmooth (u x) * fderiv ℝ φ x w)| ≤
      Mφ * Real.sqrt (volume (tsupport φ)).toReal *
        Real.sqrt (∫ x : Point, (mol ((n : ℝ) + 1)⁻¹ U x - U x) ^ 2) := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    have hmem1 : MemLp (fun x => negSmooth (mol ε U x)) 2 (dx D) := by
      have hcont : Continuous negSmooth := continuous_iff_continuousAt.mpr fun s => (negSmooth_hasDerivAt s).continuousAt
      refine ((mol_memLp_and_norm_le hε_pos hU_mem).1.restrict D).mono
        (hcont.comp_aestronglyMeasurable ((mol_memLp_and_norm_le hε_pos hU_mem).1.aestronglyMeasurable.restrict)) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact negSmooth_abs_le _
    have hmem_fd : MemLp (fun x : Point => fderiv ℝ φ x w) 2 (dx D) := by
      refine (hfd_cont.memLp_of_hasCompactSupport ?_).restrict D
      exact HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx => by
        by_contra hnot; exact hx (hfd_zero x hnot)
    have hint1 : IntegrableOn (fun x => negSmooth (mol ε U x) * fderiv ℝ φ x w) D :=
      hmem1.integrable_mul hmem_fd
    have hint2 : IntegrableOn (fun x => negSmooth (u x) * fderiv ℝ φ x w) D :=
      hv_mem.integrable_mul hmem_fd
    rw [← MeasureTheory.integral_sub hint1 hint2]
    have hL2_1 : MemLp (fun x : Point => |mol ε U x - U x|) 2 volume :=
      ((mol_memLp_and_norm_le hε_pos hU_mem).1.sub hU_mem).norm
    have hL2_2 : MemLp (Set.indicator (tsupport φ) (fun _ => Mφ)) 2 volume :=
      memLp_indicator_const 2 (isClosed_tsupport φ).measurableSet Mφ (Or.inr hV_lt.ne)
    have hdiff_int : Integrable (fun x : Point => |mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) volume :=
      hL2_1.integrable_mul hL2_2
    have hcs_err : (∫ x : Point, |mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) ≤
        Mφ * Real.sqrt (volume (tsupport φ)).toReal *
          Real.sqrt (∫ x : Point, (mol ε U x - U x) ^ 2) := by
      have hinner := real_inner_le_norm (hL2_1.toLp _) (hL2_2.toLp _)
      have hI_eq : ⟪hL2_1.toLp _, hL2_2.toLp _⟫_ℝ =
          ∫ x : Point, |mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x := by
        rw [L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hL2_1.coeFn_toLp, hL2_2.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hn1 : ‖hL2_1.toLp _‖ = Real.sqrt (∫ x : Point, (mol ε U x - U x) ^ 2) := by
        have hsq : ‖hL2_1.toLp _‖ ^ 2 = ∫ x : Point, (mol ε U x - U x) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hL2_1.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : ‖hL2_2.toLp _‖ = Mφ * Real.sqrt (volume (tsupport φ)).toReal := by
        have hsq : ‖hL2_2.toLp _‖ ^ 2 = Mφ ^ 2 * (volume (tsupport φ)).toReal := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : (∫ x : Point, inner ℝ ((hL2_2.toLp _) x) ((hL2_2.toLp _) x)) =
              ∫ x : Point, Set.indicator (tsupport φ) (fun _ => Mφ ^ 2) x := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [hL2_2.coeFn_toLp] with x hx
            rw [hx, RCLike.inner_apply, conj_trivial]
            by_cases hxm : x ∈ tsupport φ <;> simp [hxm, sq]
          rw [hcongr, MeasureTheory.integral_indicator (isClosed_tsupport φ).measurableSet,
            MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        have h2 : (Mφ * Real.sqrt (volume (tsupport φ)).toReal) ^ 2 = Mφ ^ 2 * (volume (tsupport φ)).toReal := by
          rw [mul_pow, Real.sq_sqrt hV_nn]
        rw [← Real.sqrt_sq (norm_nonneg (hL2_2.toLp _)), hsq, ← h2,
          Real.sqrt_sq (mul_nonneg hMφ_nn (Real.sqrt_nonneg _))]
      rw [hI_eq, hn1, hn2, mul_comm] at hinner
      exact hinner
    calc |∫ x in D, (negSmooth (mol ε U x) * fderiv ℝ φ x w - negSmooth (u x) * fderiv ℝ φ x w)|
        ≤ ∫ x in D, |negSmooth (mol ε U x) * fderiv ℝ φ x w - negSmooth (u x) * fderiv ℝ φ x w| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x in D, |mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x := by
          refine MeasureTheory.setIntegral_mono_on (hint1.sub hint2).abs hdiff_int.integrableOn
            hD.measurableSet fun x hx => ?_
          rw [← sub_mul, abs_mul]
          by_cases hxm : x ∈ tsupport φ
          · rw [Set.indicator_of_mem hxm]
            have hle1 : |negSmooth (mol ε U x) - negSmooth (u x)| ≤ |mol ε U x - U x| := by
              simpa [U, hx] using negSmooth_lipschitz (mol ε U x) (u x)
            have hle2 : |fderiv ℝ φ x w| ≤ Mφ := by
              have := hMφ₀ x hxm; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
            exact mul_le_mul hle1 hle2 (abs_nonneg _) (abs_nonneg _)
          · rw [Set.indicator_of_notMem hxm, hfd_zero x hxm, abs_zero, mul_zero, mul_zero]
      _ ≤ ∫ x : Point, |mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x :=
          MeasureTheory.setIntegral_le_integral hdiff_int (Filter.Eventually.of_forall fun x =>
            mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => hMφ_nn) x))
      _ ≤ Mφ * Real.sqrt (volume (tsupport φ)).toReal *
            Real.sqrt (∫ x : Point, (mol ε U x - U x) ^ 2) := hcs_err
  have h0 : Tendsto (fun n : ℕ => Mφ * Real.sqrt (volume (tsupport φ)).toReal *
      Real.sqrt (∫ x : Point, (mol ((n : ℝ) + 1)⁻¹ U x - U x) ^ 2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp (tendsto_mol_l2 hU_mem)).const_mul
      (Mφ * Real.sqrt (volume (tsupport φ)).toReal)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hbound n) h0

lemma weakGradient_negSmooth_rhs_lim {D : Set Point} (hD : IsOpen D) (u : L2 D) (g : L2Vec D)
    {φ : Point → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (w : Point) :
    Tendsto
      (fun n : ℕ => -(∫ x in D, negSmooth' (mol ((n : ℝ) + 1)⁻¹ (Set.indicator D u) x) *
        mol ((n : ℝ) + 1)⁻¹ (Set.indicator D (fun x => ⟪g x, w⟫_ℝ)) x * φ x))
      atTop (𝓝 (-(∫ x in D, ⟪negSmooth' (u x) • g x, w⟫_ℝ * φ x))) := by
  let U : Point → ℝ := Set.indicator D u
  let Gw : Point → ℝ := Set.indicator D (fun x => ⟪g x, w⟫_ℝ)
  have hU_mem : MemLp U 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet).mpr (Lp.memLp u)
  have hGw_mem : MemLp Gw 2 volume := by
    rw [memLp_indicator_iff_restrict hD.measurableSet]
    refine (Lp.memLp g).norm.const_mul ‖w‖ |>.mono'
      ((Lp.aestronglyMeasurable g).inner (aestronglyMeasurable_const)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, mul_comm]
    exact abs_real_inner_le_norm (g x) w
  refine Tendsto.neg ?_
  have heq_target : (∫ x in D, ⟪negSmooth' (u x) • g x, w⟫_ℝ * φ x) =
      ∫ x in D, negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x := by
    refine MeasureTheory.setIntegral_congr_fun hD.measurableSet fun x _ => ?_
    rw [inner_smul_left, conj_trivial]
  rw [heq_target]
  obtain ⟨Mφ₀, hMφ₀⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
  let Mφ : ℝ := max Mφ₀ 0
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hV_lt : volume (tsupport φ) < ⊤ := hφ_supp.measure_lt_top
  have hV_nn : 0 ≤ (volume (tsupport φ)).toReal := ENNReal.toReal_nonneg
  have hφ_le : ∀ x : Point, |φ x| ≤ Set.indicator (tsupport φ) (fun _ => Mφ) x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hx]
      have := hMφ₀ x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, abs_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let Gsq : ℝ := ∫ x : Point, (Gw x) ^ 2
  have hGsq_nn : 0 ≤ Gsq := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  let R : ℝ := (4 * Mφ * (Gsq + 1)) / δ + 1
  have hR_pos : 0 < R := by positivity
  have htail_lt : Mφ * (2 / R) * Gsq < δ / 2 := by
    have h1 : (4 * Mφ * (Gsq + 1)) / δ < R := by dsimp only [R]; linarith
    have h2 : 4 * Mφ * (Gsq + 1) < R * δ := (div_lt_iff₀ hδ).mp h1
    have h3 : 2 * Mφ * Gsq < (δ / 2) * R := by nlinarith
    rw [show Mφ * (2 / R) * Gsq = (2 * Mφ * Gsq) / R by ring, div_lt_iff₀ hR_pos]
    linarith
  have hlim_err : Tendsto (fun n : ℕ =>
      Mφ * Real.sqrt (volume (tsupport φ)).toReal *
        (Real.sqrt (∫ x : Point, (mol ((n : ℝ) + 1)⁻¹ Gw x - Gw x) ^ 2) +
          R * Real.sqrt (∫ x : Point, (mol ((n : ℝ) + 1)⁻¹ U x - U x) ^ 2)))
      atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_mol_l2 hGw_mem)
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp (tendsto_mol_l2 hU_mem)).const_mul R
    simpa using (h1.add h2).const_mul (Mφ * Real.sqrt (volume (tsupport φ)).toReal)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_err (δ / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  set ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hcont' : Continuous negSmooth' := by
    rw [Metric.continuous_iff]
    intro x η hη
    exact ⟨η, hη, fun y hy => lt_of_le_of_lt (negSmooth'_lipschitz y x) (by simpa [Real.dist_eq] using hy)⟩
  have hmem_φ : MemLp φ 2 (dx D) :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp).restrict D
  have hint1 : IntegrableOn (fun x => negSmooth' (mol ε U x) * mol ε Gw x * φ x) D := by
    have hm1 : MemLp (fun x => negSmooth' (mol ε U x) * mol ε Gw x) 2 (dx D) := by
      refine ((mol_memLp_and_norm_le hε_pos hGw_mem).1.restrict D).mono
        ((hcont'.comp_aestronglyMeasurable
          ((mol_memLp_and_norm_le hε_pos hU_mem).1.aestronglyMeasurable.restrict)).mul
          ((mol_memLp_and_norm_le hε_pos hGw_mem).1.aestronglyMeasurable.restrict)) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (negSmooth'_bounds _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (negSmooth'_bounds _).2
    exact hm1.integrable_mul hmem_φ
  have hint2 : IntegrableOn (fun x => negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x) D := by
    have hm2 : MemLp (fun x => negSmooth' (u x) * ⟪g x, w⟫_ℝ) 2 (dx D) := by
      refine ((hGw_mem.restrict D).mono
        ((hcont'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
          ((Lp.aestronglyMeasurable g).inner aestronglyMeasurable_const)) ?_)
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (negSmooth'_bounds _).1]
      simpa [Gw, hx] using mul_le_of_le_one_left (abs_nonneg ⟪g x, w⟫_ℝ) (negSmooth'_bounds (u x)).2
    exact hm2.integrable_mul hmem_φ
  have hL2_ind : MemLp (Set.indicator (tsupport φ) (fun _ => Mφ)) 2 volume :=
    memLp_indicator_const 2 (isClosed_tsupport φ).measurableSet Mφ (Or.inr hV_lt.ne)
  have hcs_fun : ∀ (h : Point → ℝ), MemLp h 2 volume →
      (∫ x : Point, |h x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) ≤
      Mφ * Real.sqrt (volume (tsupport φ)).toReal * Real.sqrt (∫ x : Point, (h x) ^ 2) := by
    intro h hh
    have hL2_h : MemLp (fun x => |h x|) 2 volume := hh.norm
    have hinner := real_inner_le_norm (hL2_h.toLp _) (hL2_ind.toLp _)
    have hI_eq : ⟪hL2_h.toLp _, hL2_ind.toLp _⟫_ℝ =
        ∫ x : Point, |h x| * Set.indicator (tsupport φ) (fun _ => Mφ) x := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hL2_h.coeFn_toLp, hL2_ind.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hn1 : ‖hL2_h.toLp _‖ = Real.sqrt (∫ x : Point, (h x) ^ 2) := by
      have hsq : ‖hL2_h.toLp _‖ ^ 2 = ∫ x : Point, (h x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hL2_h.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn2 : ‖hL2_ind.toLp _‖ = Mφ * Real.sqrt (volume (tsupport φ)).toReal := by
      have hsq : ‖hL2_ind.toLp _‖ ^ 2 = Mφ ^ 2 * (volume (tsupport φ)).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : (∫ x : Point, inner ℝ ((hL2_ind.toLp _) x) ((hL2_ind.toLp _) x)) =
            ∫ x : Point, Set.indicator (tsupport φ) (fun _ => Mφ ^ 2) x := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hL2_ind.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial]
          by_cases hxm : x ∈ tsupport φ <;> simp [hxm, sq]
        rw [hcongr, MeasureTheory.integral_indicator (isClosed_tsupport φ).measurableSet,
          MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      have h2 : (Mφ * Real.sqrt (volume (tsupport φ)).toReal) ^ 2 = Mφ ^ 2 * (volume (tsupport φ)).toReal := by
        rw [mul_pow, Real.sq_sqrt hV_nn]
      rw [← Real.sqrt_sq (norm_nonneg (hL2_ind.toLp _)), hsq, ← h2,
        Real.sqrt_sq (mul_nonneg hMφ_nn (Real.sqrt_nonneg _))]
    rw [hI_eq, hn1, hn2, mul_comm] at hinner
    exact hinner
  have hint_A : Integrable (fun x : Point => |mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) volume :=
    (((mol_memLp_and_norm_le hε_pos hGw_mem).1.sub hGw_mem).norm).integrable_mul hL2_ind
  have hint_B : Integrable (fun x : Point => R * (|mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x)) volume :=
    ((((mol_memLp_and_norm_le hε_pos hU_mem).1.sub hU_mem).norm).integrable_mul hL2_ind).const_mul R
  have hint_C : Integrable (fun x : Point => (Mφ * (2 / R)) * (Gw x) ^ 2) volume :=
    hGw_mem.integrable_sq.const_mul (Mφ * (2 / R))
  have hint_sum : Integrable (fun x : Point =>
      |mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x +
      R * (|mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) +
      (Mφ * (2 / R)) * (Gw x) ^ 2) volume := (hint_A.add hint_B).add hint_C
  have hpt_bound : ∀ x ∈ D,
      |negSmooth' (mol ε U x) * mol ε Gw x * φ x - negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x| ≤
      |mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x +
      R * (|mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) +
      (Mφ * (2 / R)) * (Gw x) ^ 2 := by
    intro x hx
    have hGw_x : Gw x = ⟪g x, w⟫_ℝ := Set.indicator_of_mem hx _
    have hU_x : U x = u x := Set.indicator_of_mem hx _
    have hsp : negSmooth' (mol ε U x) * mol ε Gw x * φ x - negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x =
        (negSmooth' (mol ε U x) * (mol ε Gw x - Gw x) +
          (negSmooth' (mol ε U x) - negSmooth' (U x)) * Gw x) * φ x := by
      rw [hGw_x, hU_x]; ring
    rw [hsp, abs_mul]
    have h1 : |negSmooth' (mol ε U x) * (mol ε Gw x - Gw x)| ≤ |mol ε Gw x - Gw x| := by
      rw [abs_mul, abs_of_nonneg (negSmooth'_bounds _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (negSmooth'_bounds _).2
    have h2 : |(negSmooth' (mol ε U x) - negSmooth' (U x)) * Gw x| ≤
        R * |mol ε U x - U x| + (2 / R) * (Gw x) ^ 2 := by
      rw [abs_mul]
      have hdiff_le2 : |negSmooth' (mol ε U x) - negSmooth' (U x)| ≤ 2 := by
        have hb1 := negSmooth'_bounds (mol ε U x)
        have hb2 := negSmooth'_bounds (U x)
        rw [abs_le]; constructor <;> linarith
      have hdiff_lip : |negSmooth' (mol ε U x) - negSmooth' (U x)| ≤ |mol ε U x - U x| :=
        negSmooth'_lipschitz _ _
      by_cases hG : |Gw x| ≤ R
      · have hleR : |negSmooth' (mol ε U x) - negSmooth' (U x)| * |Gw x| ≤ R * |mol ε U x - U x| := by
          calc |negSmooth' (mol ε U x) - negSmooth' (U x)| * |Gw x|
              ≤ |mol ε U x - U x| * R := mul_le_mul hdiff_lip hG (abs_nonneg _) (abs_nonneg _)
            _ = R * |mol ε U x - U x| := mul_comm _ _
        nlinarith [sq_nonneg (Gw x), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR_pos.le]
      · push Not at hG
        have hsqG : R * |Gw x| ≤ (Gw x) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Gw x)]
        have hleG : |negSmooth' (mol ε U x) - negSmooth' (U x)| * |Gw x| ≤ (2 / R) * (Gw x) ^ 2 := by
          have h2G : 2 * |Gw x| ≤ (2 / R) * (Gw x) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hR_pos]; linarith
          calc |negSmooth' (mol ε U x) - negSmooth' (U x)| * |Gw x|
              ≤ 2 * |Gw x| := mul_le_mul_of_nonneg_right hdiff_le2 (abs_nonneg _)
            _ ≤ (2 / R) * (Gw x) ^ 2 := h2G
        nlinarith [abs_nonneg (mol ε U x - U x)]
    have hφ_x : |φ x| ≤ Set.indicator (tsupport φ) (fun _ => Mφ) x := hφ_le x
    have hφ_M : |φ x| ≤ Mφ := hφ_x.trans (Set.indicator_le_self' (fun _ _ => hMφ_nn) x)
    calc |negSmooth' (mol ε U x) * (mol ε Gw x - Gw x) +
          (negSmooth' (mol ε U x) - negSmooth' (U x)) * Gw x| * |φ x|
        ≤ (|mol ε Gw x - Gw x| + (R * |mol ε U x - U x| + (2 / R) * (Gw x) ^ 2)) * |φ x| :=
          mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
      _ = |mol ε Gw x - Gw x| * |φ x| + R * (|mol ε U x - U x| * |φ x|) +
            (2 / R) * (Gw x) ^ 2 * |φ x| := by ring
      _ ≤ |mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x +
            R * (|mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) +
            (Mφ * (2 / R)) * (Gw x) ^ 2 := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hφ_x (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_x (abs_nonneg _)) hR_pos.le
          · calc (2 / R) * (Gw x) ^ 2 * |φ x|
                ≤ (2 / R) * (Gw x) ^ 2 * Mφ := mul_le_mul_of_nonneg_left hφ_M (by positivity)
              _ = (Mφ * (2 / R)) * (Gw x) ^ 2 := by ring
  have hInt_bound : |∫ x in D, (negSmooth' (mol ε U x) * mol ε Gw x * φ x - negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x)| ≤
      Mφ * Real.sqrt (volume (tsupport φ)).toReal *
        (Real.sqrt (∫ x : Point, (mol ε Gw x - Gw x) ^ 2) +
          R * Real.sqrt (∫ x : Point, (mol ε U x - U x) ^ 2)) +
      Mφ * (2 / R) * Gsq := by
    have hAB : Integrable (fun x : Point =>
        |mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x +
        R * (|mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x)) volume :=
      hint_A.add hint_B
    calc |∫ x in D, (negSmooth' (mol ε U x) * mol ε Gw x * φ x - negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x)|
        ≤ ∫ x in D, |negSmooth' (mol ε U x) * mol ε Gw x * φ x - negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x in D, (|mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x +
            R * (|mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) +
            (Mφ * (2 / R)) * (Gw x) ^ 2) :=
          MeasureTheory.setIntegral_mono_on (hint1.sub hint2).abs hint_sum.integrableOn
            hD.measurableSet hpt_bound
      _ ≤ ∫ x : Point, (|mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x +
            R * (|mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) +
            (Mφ * (2 / R)) * (Gw x) ^ 2) :=
          MeasureTheory.setIntegral_le_integral hint_sum (Filter.Eventually.of_forall fun x =>
            add_nonneg (add_nonneg
              (mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => hMφ_nn) x))
              (mul_nonneg hR_pos.le (mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => hMφ_nn) x))))
              (by positivity))
      _ = (∫ x : Point, |mol ε Gw x - Gw x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) +
            R * (∫ x : Point, |mol ε U x - U x| * Set.indicator (tsupport φ) (fun _ => Mφ) x) +
            (Mφ * (2 / R)) * Gsq := by
          rw [MeasureTheory.integral_add hAB hint_C, MeasureTheory.integral_add hint_A hint_B,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ Mφ * Real.sqrt (volume (tsupport φ)).toReal * Real.sqrt (∫ x : Point, (mol ε Gw x - Gw x) ^ 2) +
            R * (Mφ * Real.sqrt (volume (tsupport φ)).toReal * Real.sqrt (∫ x : Point, (mol ε U x - U x) ^ 2)) +
            (Mφ * (2 / R)) * Gsq := by
          have hcs1 := hcs_fun (fun x => mol ε Gw x - Gw x) ((mol_memLp_and_norm_le hε_pos hGw_mem).1.sub hGw_mem)
          have hcs2 := hcs_fun (fun x => mol ε U x - U x) ((mol_memLp_and_norm_le hε_pos hU_mem).1.sub hU_mem)
          exact add_le_add (add_le_add hcs1 (mul_le_mul_of_nonneg_left hcs2 hR_pos.le)) le_rfl
      _ = Mφ * Real.sqrt (volume (tsupport φ)).toReal *
            (Real.sqrt (∫ x : Point, (mol ε Gw x - Gw x) ^ 2) +
              R * Real.sqrt (∫ x : Point, (mol ε U x - U x) ^ 2)) +
          Mφ * (2 / R) * Gsq := by ring
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
  change Mφ * Real.sqrt (volume (tsupport φ)).toReal *
    (Real.sqrt (∫ x : Point, (mol ε Gw x - Gw x) ^ 2) +
      R * Real.sqrt (∫ x : Point, (mol ε U x - U x) ^ 2)) < δ / 2 at hNn
  rw [Real.dist_eq]
  change |((∫ x in D, negSmooth' (mol ε U x) * mol ε Gw x * φ x) -
      ∫ x in D, negSmooth' (u x) * ⟪g x, w⟫_ℝ * φ x)| < δ
  rw [← MeasureTheory.integral_sub hint1 hint2]
  linarith

lemma weakGradient_negSmooth {D : Set Point} (hD : IsOpen D) (u : L2 D) (g : L2Vec D)
    (hwg : OMA.S_mo_279733.weakGradient D u g) :
    ∃ (v : L2 D) (h : Point → Point),
      (v : Point → ℝ) =ᵐ[dx D] (fun x => negSmooth (u x)) ∧
      h = (fun x => negSmooth' (u x) • g x) ∧
      OMA.S_mo_279733.weakGradient D v h := by
  have hv_mem : MemLp (fun x : Point => negSmooth (u x)) 2 (dx D) := by
    have hcont : Continuous negSmooth := continuous_iff_continuousAt.mpr fun s => (negSmooth_hasDerivAt s).continuousAt
    refine (Lp.memLp u).mono (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact negSmooth_abs_le (u x)
  have hh_mem : MemLp (fun x : Point => negSmooth' (u x) • g x) 2 (dx D) := by
    have hcont' : Continuous negSmooth' := by
      rw [Metric.continuous_iff]
      intro x ε hε
      exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (negSmooth'_lipschitz y x) (by simpa [Real.dist_eq] using hy)⟩
    refine (Lp.memLp g).mono
      ((hcont'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (negSmooth'_bounds (u x)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (negSmooth'_bounds (u x)).2
  refine ⟨hv_mem.toLp _, fun x => negSmooth' (u x) • g x, hv_mem.coeFn_toLp, rfl, hh_mem, ?_⟩
  intro φ w hφ_cd hφ_supp hφ_tsupp
  have hLHS_eq : (∫ x in D, (hv_mem.toLp _) x * fderiv ℝ φ x w) =
      ∫ x in D, negSmooth (u x) * fderiv ℝ φ x w := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hv_mem.coeFn_toLp] with x hx
    rw [hx]
  rw [hLHS_eq]
  have hdist_pos : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ tsupport φ, Metric.closedBall x ε₀ ⊆ D := by
    by_cases hne : (tsupport φ).Nonempty
    · have hopen_ball : ∀ x ∈ tsupport φ, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ D := by
        intro x hx
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hD x (hφ_tsupp hx)
        exact ⟨r / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
      choose rad hrad_pos hrad_sub using fun (x : tsupport φ) => hopen_ball x.1 x.2
      obtain ⟨s, hs⟩ := hφ_supp.elim_finite_subcover
        (fun x : tsupport φ => Metric.ball x.1 (rad x)) (fun _ => Metric.isOpen_ball)
        (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos ⟨x, hx⟩)⟩)
      have hs_ne : s.Nonempty := by
        rcases hne with ⟨x, hx⟩
        rcases Set.mem_iUnion₂.mp (hs hx) with ⟨y, hy, _⟩
        exact ⟨y, hy⟩
      let ε₀ : ℝ := s.inf' hs_ne rad
      have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hs_ne).mpr fun y _ => hrad_pos y
      refine ⟨ε₀, hε₀_pos, fun x hx y hy => ?_⟩
      rcases Set.mem_iUnion₂.mp (hs hx) with ⟨z, hzs, hxz⟩
      have hε_le : ε₀ ≤ rad z := Finset.inf'_le rad hzs
      refine hrad_sub z ?_
      rw [Metric.mem_closedBall] at hy ⊢
      have h1 : dist x z.1 < rad z := Metric.mem_ball.mp hxz
      linarith [dist_triangle y x z.1]
    · refine ⟨1, zero_lt_one, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hdist_pos
  let U : Point → ℝ := Set.indicator D u
  let Gw : Point → ℝ := Set.indicator D (fun x => ⟪g x, w⟫_ℝ)
  have hU_mem : MemLp U 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet).mpr (Lp.memLp u)
  have hstep : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ < ε₀ →
      (∫ x in D, negSmooth (mol ((n : ℝ) + 1)⁻¹ U x) * fderiv ℝ φ x w) =
      -(∫ x in D, negSmooth' (mol ((n : ℝ) + 1)⁻¹ U x) * mol ((n : ℝ) + 1)⁻¹ Gw x * φ x) := by
    intro n hn_lt
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    have hcomp_cd : ContDiff ℝ 1 (fun x : Point => negSmooth (mol ε U x)) := by
      have hns_cd : ContDiff ℝ 1 negSmooth := by
        rw [contDiff_one_iff_deriv]
        refine ⟨fun s => (negSmooth_hasDerivAt s).differentiableAt, ?_⟩
        have hdeq : deriv negSmooth = negSmooth' := funext fun s => (negSmooth_hasDerivAt s).deriv
        rw [hdeq, Metric.continuous_iff]
        intro x δ hδ
        exact ⟨δ, hδ, fun y hy => lt_of_le_of_lt (negSmooth'_lipschitz y x) (by simpa [Real.dist_eq] using hy)⟩
      exact hns_cd.comp (mol_contDiff_one hε_pos hU_mem)
    rw [ibp_contDiffOn hD hcomp_cd.contDiffOn hφ_cd hφ_supp hφ_tsupp w]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun hD.measurableSet fun x _ => ?_
    by_cases hx : x ∈ tsupport φ
    · have hsub_x : Metric.closedBall x ε ⊆ D :=
        (Metric.closedBall_subset_closedBall hn_lt.le).trans (hε₀_sub x hx)
      let ψ : Point → ℝ := fun y => molKernel ε (x - y)
      have hψ_cd : ContDiff ℝ ∞ ψ := molKernel_contDiff.comp (contDiff_const.sub contDiff_id)
      have hψ_supp : HasCompactSupport ψ := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun y hy => ?_
        by_contra hnot
        have hgt : ε < ‖x - y‖ := by
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hnot; exact hnot
        exact hy (molKernel_zero_of_norm_ge hε_pos hgt.le)
      have hψ_tsupp : tsupport ψ ⊆ D := by
        refine (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall).trans hsub_x
        by_contra hnot
        have hgt : ε < ‖x - y‖ := by
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hnot; exact hnot
        exact hy (molKernel_zero_of_norm_ge hε_pos hgt.le)
      have hfd_mol : fderiv ℝ (mol ε U) x w = mol ε Gw x := by
        rw [mol_fderiv_apply hε_pos hU_mem x w, mol_eq_sub]
        have h1 : (∫ y : Point, U y * fderiv ℝ (molKernel ε) (x - y) w) =
            -(∫ y in D, u y * fderiv ℝ ψ y w) := by
          have hsub_fd : ∀ y : Point, fderiv ℝ ψ y w = -(fderiv ℝ (molKernel ε) (x - y) w) := fun y => by
            have hK1 : ContDiff ℝ 1 (molKernel ε) :=
              molKernel_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
            have hsub : HasFDerivAt (fun z : Point => x - z) (-(ContinuousLinearMap.id ℝ Point)) y :=
              (hasFDerivAt_id y).const_sub x
            have hd : HasFDerivAt ψ (-(fderiv ℝ (molKernel ε) (x - y))) y := by
              have hcomp := (hK1.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hsub
              rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hcomp
              exact hcomp
            rw [hd.fderiv]; rfl
          rw [← MeasureTheory.integral_indicator hD.measurableSet, ← MeasureTheory.integral_neg]
          congr 1; ext y
          by_cases hy : y ∈ D
          · simp [U, hy, hsub_fd y]
          · simp [U, hy]
        have h2 := hwg.2 ψ w hψ_cd hψ_supp hψ_tsupp
        rw [h1, h2, neg_neg, ← MeasureTheory.integral_indicator hD.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ D
        · simp [Gw, ψ, hy, mul_comm]
        · simp [Gw, hy]
      have hchain : fderiv ℝ (fun z : Point => negSmooth (mol ε U z)) x w =
          negSmooth' (mol ε U x) * fderiv ℝ (mol ε U) x w := by
        have h1 : HasFDerivAt (fun z : Point => negSmooth (mol ε U z))
            (negSmooth' (mol ε U x) • fderiv ℝ (mol ε U) x) x := by
          have hc := (negSmooth_hasDerivAt (mol ε U x)).hasFDerivAt.comp x
            ((mol_contDiff_one hε_pos hU_mem).differentiable one_ne_zero x).hasFDerivAt
          refine hc.congr_fderiv ?_
          ext v; simp [ContinuousLinearMap.smulRight_apply, mul_comm]
        rw [h1.fderiv]; rfl
      rw [hchain, hfd_mol]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hφ0]
  have hev_eq : (fun n : ℕ => ∫ x in D, negSmooth (mol ((n : ℝ) + 1)⁻¹ U x) * fderiv ℝ φ x w) =ᶠ[atTop]
      fun n => -(∫ x in D, negSmooth' (mol ((n : ℝ) + 1)⁻¹ U x) * mol ((n : ℝ) + 1)⁻¹ Gw x * φ x) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ε₀⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    refine hstep n ?_
    have h1 : ε₀⁻¹ < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [inv_lt_iff_one_lt_mul₀ hε₀_pos] at h1
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  exact tendsto_nhds_unique (weakGradient_negSmooth_lhs_lim hD u hφ_cd hφ_supp w)
    ((weakGradient_negSmooth_rhs_lim hD u g hφ_cd hφ_supp w).congr' hev_eq.symm)

lemma Rop_nonneg_ae {D : Set Point} (hD : IsOpen D) {lam : ℝ} (hlam : 0 < lam)
    (f : L2 D) (hf : ∀ᵐ x ∂dx D, 0 ≤ f x) :
    ∀ᵐ x ∂dx D, 0 ≤ (Rop D lam hlam f) x := by
  let u : L2 D := Rop D lam hlam f
  let g : L2Vec D := resolventGrad D lam f
  obtain ⟨v, h, hv_ae, hh_eq, hwg⟩ := weakGradient_negSmooth hD u g (resolvent_weakGradient D lam f)
  have hvar := resolvent_var_eq D hlam f hwg
  have h1 : ⟪u, v⟫_ℝ = ∫ x in D, u x * negSmooth (u x) := by
    rw [L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hv_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 : (∫ x in D, ⟪g x, h x⟫_ℝ) = ∫ x in D, negSmooth' (u x) * ‖g x‖ ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun hD.measurableSet fun x _ => ?_
    rw [hh_eq, inner_smul_right, real_inner_self_eq_norm_sq]
  have h3 : ⟪f, v⟫_ℝ ≤ 0 := by
    rw [L2.inner_def]
    refine neg_nonneg.mp ?_
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [hf, hv_ae] with x hfx hvx
    change 0 ≤ -inner ℝ (f x) (v x)
    rw [hvx, RCLike.inner_apply, conj_trivial]
    have hnp : negSmooth (u x) * f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (negSmooth_nonpos (u x)) hfx
    linarith
  have hgrad_nn : 0 ≤ ∫ x in D, negSmooth' (u x) * ‖g x‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun x => mul_nonneg (negSmooth'_bounds (u x)).1 (sq_nonneg _)
  have hu_nn : 0 ≤ ∫ x in D, u x * negSmooth (u x) :=
    MeasureTheory.integral_nonneg fun x => negSmooth_mul_nonneg (u x)
  have hu_zero : ∫ x in D, u x * negSmooth (u x) = 0 := by
    have hvar' : lam * (∫ x in D, u x * negSmooth (u x)) +
        (1 / 2 : ℝ) * (∫ x in D, negSmooth' (u x) * ‖g x‖ ^ 2) = ⟪f, v⟫_ℝ := by
      rw [← h1, ← h2]; exact hvar
    nlinarith
  have hint_u : Integrable (fun x : Point => u x * negSmooth (u x)) (dx D) := by
    have hint_uv : Integrable (fun x : Point => u x * v x) (dx D) :=
      (Lp.memLp u).integrable_mul (Lp.memLp v)
    refine hint_uv.congr ?_
    filter_upwards [hv_ae] with x hx; rw [hx]
  have hae0 : (fun x : Point => u x * negSmooth (u x)) =ᵐ[dx D] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => negSmooth_mul_nonneg (u x)) hint_u).mp hu_zero
  filter_upwards [hae0] with x hx
  by_contra hlt
  push Not at hlt
  have hpos := negSmooth_mul_pos_of_neg hlt
  have h0 : u x * negSmooth (u x) = 0 := hx
  linarith

lemma nonneg_ae_of_tendsto_L2 {D : Set Point} {seq : ℕ → L2 D} {f : L2 D}
    (hlim : Tendsto seq atTop (𝓝 f))
    (hnn : ∀ n : ℕ, ∀ᵐ x ∂dx D, 0 ≤ seq n x) :
    ∀ᵐ x ∂dx D, 0 ≤ f x := by
  have hmem_neg : MemLp (fun x : Point => max (-f x) 0) 2 (dx D) := by
    refine (Lp.memLp f).mono
      ((Lp.aestronglyMeasurable f).neg.sup aestronglyMeasurable_const) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs (f x)) (abs_nonneg _)
  have hsq_le : ∀ n : ℕ, ∫ x in D, (max (-f x) 0) ^ 2 ≤ ‖f - seq n‖ ^ 2 := by
    intro n
    have hnorm_sq : ‖f - seq n‖ ^ 2 = ∫ x in D, (f x - seq n x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (seq n)] with x hx
      rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
    rw [hnorm_sq]
    refine MeasureTheory.integral_mono_ae hmem_neg.integrable_sq ((Lp.memLp f).sub (Lp.memLp (seq n))).integrable_sq ?_
    filter_upwards [hnn n] with x hxn
    have h1 : max (-f x) 0 ≤ |f x - seq n x| := by
      refine max_le ?_ (abs_nonneg _)
      have : -f x ≤ seq n x - f x := by linarith
      exact this.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
    rw [← sq_abs (f x - seq n x)]
    exact pow_le_pow_left₀ (le_max_right _ _) h1 2
  have hlim0 : Tendsto (fun n : ℕ => ‖f - seq n‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ‖f - seq n‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := f)).sub hlim).norm
    simpa using h1.pow 2
  have hint_le0 : ∫ x in D, (max (-f x) 0) ^ 2 ≤ 0 :=
    ge_of_tendsto hlim0 (Filter.Eventually.of_forall hsq_le)
  have hint_eq0 : ∫ x in D, (max (-f x) 0) ^ 2 = 0 :=
    le_antisymm hint_le0 (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hae0 : (fun x : Point => (max (-f x) 0) ^ 2) =ᵐ[dx D] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hmem_neg.integrable_sq).mp hint_eq0
  filter_upwards [hae0] with x hx
  have h0 : max (-f x) 0 = 0 := sq_eq_zero_iff.mp hx
  have hle : -f x ≤ 0 := h0 ▸ le_max_left (-f x) 0
  linarith

lemma Top_nonneg_ae {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 ≤ t)
    (f : L2 D) (hf : ∀ᵐ x ∂dx D, 0 ≤ f x) :
    ∀ᵐ x ∂dx D, 0 ≤ (Top hD t f) x := by
  refine nonneg_ae_of_tendsto_L2 (tendsto_Tn_Top hD ht f) fun n => ?_
  have hsp : Tn D n t = (Real.exp (-(t * ((n : ℝ) + 1))) • (1 : Op D)) *
      NormedSpace.exp ((t * ((n : ℝ) + 1) ^ 2) • Rn D n) := by
    unfold Tn
    have h1 : t • Bn D n = (-(t * ((n : ℝ) + 1))) • (1 : Op D) + (t * ((n : ℝ) + 1) ^ 2) • Rn D n := by
      rw [Bn_eq_sub, smul_sub, smul_smul, smul_smul, neg_smul, neg_add_eq_sub]
    rw [h1, exp_add_of_commute_op (((Commute.one_left _).smul_left _).smul_right _), exp_smul_one_op]
  set A : Op D := (t * ((n : ℝ) + 1) ^ 2) • Rn D n
  have hA_pos : ∀ (u : L2 D), (∀ᵐ x ∂dx D, 0 ≤ u x) → ∀ᵐ x ∂dx D, 0 ≤ (A u) x := by
    intro u hu
    have hRu := Rop_nonneg_ae hD (nat_add_one_pos n) u hu
    filter_upwards [Lp.coeFn_smul (t * ((n : ℝ) + 1) ^ 2) (Rn D n u), hRu] with x hsm hrx
    change 0 ≤ ((t * ((n : ℝ) + 1) ^ 2) • Rn D n u) x
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) hrx
  have hpow_pos : ∀ k : ℕ, ∀ᵐ x ∂dx D, 0 ≤ ((A ^ k) f) x := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ m ih =>
      rw [pow_succ']
      exact hA_pos ((A ^ m) f) ih
  have hs : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A).of_norm
  have hsum_f : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹) • A ^ k) f) ((NormedSpace.exp A) f) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact hs.hasSum.map (ContinuousLinearMap.apply ℝ (L2 D) f)
      (ContinuousLinearMap.apply ℝ (L2 D) f).continuous
  have hlim_exp : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (((k.factorial : ℝ)⁻¹) • A ^ k) f)
      atTop (𝓝 ((NormedSpace.exp A) f)) :=
    hsum_f.tendsto_sum_nat
  have hexp_pos : ∀ᵐ x ∂dx D, 0 ≤ ((NormedSpace.exp A) f) x := by
    refine nonneg_ae_of_tendsto_L2 hlim_exp fun N => ?_
    induction N with
    | zero =>
      rw [Finset.sum_range_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (dx D)] with x hx
      rw [hx]; exact le_refl 0
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hterm : ∀ᵐ x ∂dx D, 0 ≤ ((((m.factorial : ℝ)⁻¹) • A ^ m) f) x := by
        filter_upwards [Lp.coeFn_smul ((m.factorial : ℝ)⁻¹) ((A ^ m) f), hpow_pos m] with x hsm hpm
        change 0 ≤ (((m.factorial : ℝ)⁻¹) • (A ^ m) f) x
        rw [hsm, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (by positivity) hpm
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m, (((k.factorial : ℝ)⁻¹) • A ^ k) f)
          ((((m.factorial : ℝ)⁻¹) • A ^ m) f), ih, hterm] with x hadd hm ht_x
      rw [hadd, Pi.add_apply]
      exact add_nonneg hm ht_x
  have hT_eq : Tn D n t f = Real.exp (-(t * ((n : ℝ) + 1))) • (NormedSpace.exp A) f := by
    simp [hsp]
  rw [hT_eq]
  filter_upwards [Lp.coeFn_smul (Real.exp (-(t * ((n : ℝ) + 1)))) ((NormedSpace.exp A) f), hexp_pos] with x hsm hpx
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_nonneg _) hpx

/-! ### Stage 5a: 3D Gaussian heat kernel, L2 translation modulus, and Gaussian FTC identity -/

def gauss1 (s u : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(4 * s)⁻¹ * u ^ 2)

def gauss3 (s : ℝ) (z : Point) : ℝ :=
  ∏ i : Fin 3, gauss1 s (z.ofLp i)

def lap3 (w : Point → ℝ) (y : Point) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z : Point => fderiv ℝ w z (EuclideanSpace.single i 1)) y
    (EuclideanSpace.single i 1)

lemma gauss1_pos {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 < gauss1 s u := by
  unfold gauss1
  have hpi : 0 < 4 * Real.pi * s := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

lemma gauss1_nonneg {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 ≤ gauss1 s u :=
  (gauss1_pos hs u).le

lemma gauss3_pos {s : ℝ} (hs : 0 < s) (z : Point) : 0 < gauss3 s z :=
  Finset.prod_pos fun i _ => gauss1_pos hs (z.ofLp i)

lemma gauss3_nonneg {s : ℝ} (hs : 0 < s) (z : Point) : 0 ≤ gauss3 s z :=
  (gauss3_pos hs z).le

lemma gauss1_integral {s : ℝ} (hs : 0 < s) : ∫ u : ℝ, gauss1 s u = 1 := by
  unfold gauss1
  rw [MeasureTheory.integral_const_mul, integral_gaussian (4 * s)⁻¹]
  have h1 : Real.pi / (4 * s)⁻¹ = 4 * Real.pi * s := by field_simp [hs.ne']
  rw [h1]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma gauss1_integrable {s : ℝ} (hs : 0 < s) : Integrable (gauss1 s) volume :=
  (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (4 * s)⁻¹)).const_mul _

lemma gauss1_mul_shift_integral {s : ℝ} (hs : 0 < s) (h : ℝ) :
    ∫ u : ℝ, gauss1 s u * gauss1 s (u + h) =
      (Real.sqrt (8 * Real.pi * s))⁻¹ * Real.exp (-(h ^ 2 / (8 * s))) := by
  have hrew : ∀ u : ℝ, gauss1 s u * gauss1 s (u + h) =
      ((4 * Real.pi * s)⁻¹ * Real.exp (-(h ^ 2 / (8 * s)))) *
        Real.exp (-(2 * s)⁻¹ * (u + h / 2) ^ 2) := by
    intro u
    unfold gauss1
    have hsq : Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * s) = 4 * Real.pi * s :=
      Real.mul_self_sqrt (by positivity)
    have hinv : (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * s))⁻¹ = (4 * Real.pi * s)⁻¹ := by
      rw [← mul_inv, hsq]
    have hexp_eq : -(4 * s)⁻¹ * u ^ 2 + -(4 * s)⁻¹ * (u + h) ^ 2 =
        -(h ^ 2 / (8 * s)) + -(2 * s)⁻¹ * (u + h / 2) ^ 2 := by
      field_simp [hs.ne']; ring
    calc (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(4 * s)⁻¹ * u ^ 2) *
          ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(4 * s)⁻¹ * (u + h) ^ 2))
        = ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * s))⁻¹) *
            (Real.exp (-(4 * s)⁻¹ * u ^ 2) * Real.exp (-(4 * s)⁻¹ * (u + h) ^ 2)) := by ring
      _ = (4 * Real.pi * s)⁻¹ * Real.exp (-(4 * s)⁻¹ * u ^ 2 + -(4 * s)⁻¹ * (u + h) ^ 2) := by
          rw [hinv, ← Real.exp_add]
      _ = (4 * Real.pi * s)⁻¹ * Real.exp (-(h ^ 2 / (8 * s)) + -(2 * s)⁻¹ * (u + h / 2) ^ 2) := by
          rw [hexp_eq]
      _ = ((4 * Real.pi * s)⁻¹ * Real.exp (-(h ^ 2 / (8 * s)))) *
            Real.exp (-(2 * s)⁻¹ * (u + h / 2) ^ 2) := by rw [Real.exp_add]; ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun v : ℝ => Real.exp (-(2 * s)⁻¹ * v ^ 2)) (h / 2),
    integral_gaussian (2 * s)⁻¹]
  have hpi : Real.pi / (2 * s)⁻¹ = 2 * Real.pi * s := by field_simp [hs.ne']
  rw [hpi]
  have hrt : (4 * Real.pi * s)⁻¹ * Real.sqrt (2 * Real.pi * s) = (Real.sqrt (8 * Real.pi * s))⁻¹ := by
    have hpos1 : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
    have hpos2 : 0 < Real.sqrt (8 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
    have hprod : Real.sqrt (2 * Real.pi * s) * Real.sqrt (8 * Real.pi * s) = 4 * Real.pi * s := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * Real.pi * s) * (8 * Real.pi * s) = (4 * Real.pi * s) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have h4ne : (4 * Real.pi * s) ≠ 0 := by positivity
    refine eq_inv_of_mul_eq_one_left ?_
    calc (4 * Real.pi * s)⁻¹ * Real.sqrt (2 * Real.pi * s) * Real.sqrt (8 * Real.pi * s)
        = (4 * Real.pi * s)⁻¹ * (Real.sqrt (2 * Real.pi * s) * Real.sqrt (8 * Real.pi * s)) := by ring
      _ = (4 * Real.pi * s)⁻¹ * (4 * Real.pi * s) := by rw [hprod]
      _ = 1 := inv_mul_cancel₀ h4ne
  calc (4 * Real.pi * s)⁻¹ * Real.exp (-(h ^ 2 / (8 * s))) * Real.sqrt (2 * Real.pi * s)
      = ((4 * Real.pi * s)⁻¹ * Real.sqrt (2 * Real.pi * s)) * Real.exp (-(h ^ 2 / (8 * s))) := by ring
    _ = (Real.sqrt (8 * Real.pi * s))⁻¹ * Real.exp (-(h ^ 2 / (8 * s))) := by rw [hrt]

lemma gauss3_eq_exp {s : ℝ} (hs : 0 < s) (z : Point) :
    gauss3 s z = ((Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 * Real.exp (-(4 * s)⁻¹ * ‖z‖ ^ 2) := by
  unfold gauss3 gauss1
  rw [Fin.prod_univ_three]
  have hnorm : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 + (z.ofLp 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hexp : Real.exp (-(4 * s)⁻¹ * (z.ofLp 0) ^ 2) * Real.exp (-(4 * s)⁻¹ * (z.ofLp 1) ^ 2) *
      Real.exp (-(4 * s)⁻¹ * (z.ofLp 2) ^ 2) =
      Real.exp (-(4 * s)⁻¹ * ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 + (z.ofLp 2) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(4 * s)⁻¹ * (z.ofLp 0) ^ 2) *
        ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(4 * s)⁻¹ * (z.ofLp 1) ^ 2)) *
        ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(4 * s)⁻¹ * (z.ofLp 2) ^ 2))
      = ((Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 *
          (Real.exp (-(4 * s)⁻¹ * (z.ofLp 0) ^ 2) * Real.exp (-(4 * s)⁻¹ * (z.ofLp 1) ^ 2) *
            Real.exp (-(4 * s)⁻¹ * (z.ofLp 2) ^ 2)) := by ring
    _ = ((Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 *
          Real.exp (-(4 * s)⁻¹ * ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 + (z.ofLp 2) ^ 2)) := by rw [hexp]

lemma gauss3_contDiff {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (gauss3 s) := by
  have heq : gauss3 s = fun z : Point =>
      ((Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 * Real.exp (-(4 * s)⁻¹ * ‖z‖ ^ 2) :=
    funext fun z => gauss3_eq_exp hs z
  rw [heq]
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma integral_point_prod {f : Fin 3 → ℝ → ℝ} :
    (∫ z : Point, ∏ i : Fin 3, f i (z.ofLp i)) = ∏ i : Fin 3, ∫ u : ℝ, f i u := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 := hmp.integral_comp' (g := fun x : Fin 3 → ℝ => ∏ i : Fin 3, f i (x i))
  have heq : (fun z : Point => ∏ i : Fin 3, f i (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm z) i)) =
      fun z : Point => ∏ i : Fin 3, f i (z.ofLp i) := by
    ext z; rfl
  rw [heq] at h1
  rw [h1]
  exact MeasureTheory.integral_fintype_prod_eq_prod f

lemma gauss3_integral {s : ℝ} (hs : 0 < s) : ∫ z : Point, gauss3 s z = 1 := by
  unfold gauss3
  rw [integral_point_prod]
  simp [gauss1_integral hs]

lemma gauss3_integrable {s : ℝ} (hs : 0 < s) : Integrable (gauss3 s) volume := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hint : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3, gauss1 s (x i)) volume :=
    Integrable.fintype_prod (fun _ => gauss1_integrable hs)
  have hcomp := (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr hint
  exact hcomp

lemma gauss3_inner_shift {s : ℝ} (hs : 0 < s) (x₁ x₂ : Point) :
    (∫ y : Point, gauss3 s (x₁ - y) * gauss3 s (x₂ - y)) =
      ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s))) := by
  have hshift := MeasureTheory.integral_sub_left_eq_self
    (fun z : Point => gauss3 s z * gauss3 s (z + (x₂ - x₁))) volume x₁
  have hrew : (fun y : Point => gauss3 s (x₁ - y) * gauss3 s (x₂ - y)) =
      fun y : Point => gauss3 s (x₁ - y) * gauss3 s ((x₁ - y) + (x₂ - x₁)) := by
    ext y; congr 2; abel
  rw [hrew, hshift]
  have hprod : (fun z : Point => gauss3 s z * gauss3 s (z + (x₂ - x₁))) =
      fun z : Point => ∏ i : Fin 3, (gauss1 s (z.ofLp i) * gauss1 s (z.ofLp i + (x₂ - x₁).ofLp i)) := by
    ext z; unfold gauss3; rw [← Finset.prod_mul_distrib]; rfl
  rw [hprod, integral_point_prod (f := fun i u => gauss1 s u * gauss1 s (u + (x₂ - x₁).ofLp i))]
  simp_rw [gauss1_mul_shift_integral hs]
  rw [Fin.prod_univ_three]
  have hnorm : ‖x₁ - x₂‖ ^ 2 = ((x₂ - x₁).ofLp 0) ^ 2 + ((x₂ - x₁).ofLp 1) ^ 2 + ((x₂ - x₁).ofLp 2) ^ 2 := by
    rw [norm_sub_rev, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hexp : Real.exp (-(((x₂ - x₁).ofLp 0) ^ 2 / (8 * s))) *
      Real.exp (-(((x₂ - x₁).ofLp 1) ^ 2 / (8 * s))) *
      Real.exp (-(((x₂ - x₁).ofLp 2) ^ 2 / (8 * s))) =
      Real.exp (-((((x₂ - x₁).ofLp 0) ^ 2 + ((x₂ - x₁).ofLp 1) ^ 2 + ((x₂ - x₁).ofLp 2) ^ 2) / (8 * s))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (Real.sqrt (8 * Real.pi * s))⁻¹ * Real.exp (-(((x₂ - x₁).ofLp 0) ^ 2 / (8 * s))) *
        ((Real.sqrt (8 * Real.pi * s))⁻¹ * Real.exp (-(((x₂ - x₁).ofLp 1) ^ 2 / (8 * s)))) *
        ((Real.sqrt (8 * Real.pi * s))⁻¹ * Real.exp (-(((x₂ - x₁).ofLp 2) ^ 2 / (8 * s))))
      = ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
          (Real.exp (-(((x₂ - x₁).ofLp 0) ^ 2 / (8 * s))) *
            Real.exp (-(((x₂ - x₁).ofLp 1) ^ 2 / (8 * s))) *
            Real.exp (-(((x₂ - x₁).ofLp 2) ^ 2 / (8 * s)))) := by ring
    _ = ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
          Real.exp (-((((x₂ - x₁).ofLp 0) ^ 2 + ((x₂ - x₁).ofLp 1) ^ 2 + ((x₂ - x₁).ofLp 2) ^ 2) / (8 * s))) := by
        rw [hexp]

lemma gauss3_memLp {s : ℝ} (hs : 0 < s) (x : Point) :
    MemLp (fun y : Point => gauss3 s (x - y)) 2 volume := by
  have hcont : Continuous (fun y : Point => gauss3 s (x - y)) :=
    (gauss3_contDiff hs).continuous.comp (continuous_const.sub continuous_id)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hsq : (fun y : Point => (gauss3 s (x - y)) ^ 2) =
      fun y : Point => ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * gauss3 (s / 2) (x - y) := by
    ext y
    rw [sq, gauss3_eq_exp hs, gauss3_eq_exp (by positivity : 0 < s / 2)]
    have h4 : (Real.sqrt (4 * Real.pi * s))⁻¹ ^ 3 * (Real.sqrt (4 * Real.pi * s))⁻¹ ^ 3 =
        ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * ((Real.sqrt (4 * Real.pi * (s / 2)))⁻¹) ^ 3 := by
      have h1 : (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * s))⁻¹ =
          (Real.sqrt (8 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * (s / 2)))⁻¹ := by
        rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 2; ring
      calc (Real.sqrt (4 * Real.pi * s))⁻¹ ^ 3 * (Real.sqrt (4 * Real.pi * s))⁻¹ ^ 3
          = ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 := by ring
        _ = ((Real.sqrt (8 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * (s / 2)))⁻¹) ^ 3 := by rw [h1]
        _ = ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * ((Real.sqrt (4 * Real.pi * (s / 2)))⁻¹) ^ 3 := by ring
    have hexp : Real.exp (-(4 * s)⁻¹ * ‖x - y‖ ^ 2) * Real.exp (-(4 * s)⁻¹ * ‖x - y‖ ^ 2) =
        Real.exp (-(4 * (s / 2))⁻¹ * ‖x - y‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [hs.ne']; ring
    calc ((Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 * Real.exp (-(4 * s)⁻¹ * ‖x - y‖ ^ 2) *
          (((Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 * Real.exp (-(4 * s)⁻¹ * ‖x - y‖ ^ 2))
        = ((Real.sqrt (4 * Real.pi * s))⁻¹ ^ 3 * (Real.sqrt (4 * Real.pi * s))⁻¹ ^ 3) *
            (Real.exp (-(4 * s)⁻¹ * ‖x - y‖ ^ 2) * Real.exp (-(4 * s)⁻¹ * ‖x - y‖ ^ 2)) := by ring
      _ = ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
            (((Real.sqrt (4 * Real.pi * (s / 2)))⁻¹) ^ 3 * Real.exp (-(4 * (s / 2))⁻¹ * ‖x - y‖ ^ 2)) := by
          rw [h4, hexp]; ring
  rw [hsq]
  exact ((gauss3_integrable (by positivity : 0 < s / 2)).comp_sub_left x).const_mul _

lemma gauss3_sq_integral {s : ℝ} (hs : 0 < s) (x : Point) :
    (∫ y : Point, (gauss3 s (x - y)) ^ 2) = ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 := by
  have h := gauss3_inner_shift hs x x
  simpa [sq] using h

lemma gauss3_sub_sq_integral {s : ℝ} (hs : 0 < s) (x₁ x₂ : Point) :
    (∫ y : Point, (gauss3 s (x₁ - y) - gauss3 s (x₂ - y)) ^ 2) =
      2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s)))) := by
  have h1 : Integrable (fun y : Point => (gauss3 s (x₁ - y)) ^ 2) volume :=
    (gauss3_memLp hs x₁).integrable_sq
  have h2 : Integrable (fun y : Point => (gauss3 s (x₂ - y)) ^ 2) volume :=
    (gauss3_memLp hs x₂).integrable_sq
  have h12 : Integrable (fun y : Point => 2 * (gauss3 s (x₁ - y) * gauss3 s (x₂ - y))) volume :=
    ((gauss3_memLp hs x₁).integrable_mul (gauss3_memLp hs x₂)).const_mul 2
  have hexp : (fun y : Point => (gauss3 s (x₁ - y) - gauss3 s (x₂ - y)) ^ 2) =
      fun y => ((gauss3 s (x₁ - y)) ^ 2 - 2 * (gauss3 s (x₁ - y) * gauss3 s (x₂ - y))) +
        (gauss3 s (x₂ - y)) ^ 2 := by
    ext y; ring
  have hsub12 : Integrable (fun y : Point => (gauss3 s (x₁ - y)) ^ 2 - 2 * (gauss3 s (x₁ - y) * gauss3 s (x₂ - y))) volume :=
    h1.sub h12
  rw [hexp, MeasureTheory.integral_add hsub12 h2, MeasureTheory.integral_sub h1 h12,
    MeasureTheory.integral_const_mul, gauss3_sq_integral hs x₁, gauss3_sq_integral hs x₂,
    gauss3_inner_shift hs x₁ x₂]
  ring

lemma sqrt_gauss3_sq_eq {s : ℝ} (hs : 0 < s) :
    Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3) =
      (8 * Real.pi) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ)) := by
  have hpos : 0 < 8 * Real.pi * s := by positivity
  have h1 : ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 = (8 * Real.pi * s) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1; norm_num
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le,
    show -(3 / 2 : ℝ) * (1 / 2) = -(3 / 4 : ℝ) by norm_num,
    Real.mul_rpow (by positivity) hs.le]

lemma integrableOn_sqrt_gauss3_norm :
    IntegrableOn (fun s : ℝ => Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3))
      (Set.Ioc (0 : ℝ) 1) := by
  have hrpow : IntegrableOn (fun s : ℝ => (8 * Real.pi) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(3 / 4 : ℝ)) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1 |>.const_mul _
  refine hrpow.congr_fun (fun s hs => (sqrt_gauss3_sq_eq hs.1).symm) measurableSet_Ioc

def gaussModulus (r : ℝ) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) 1,
    Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * (1 - Real.exp (-(r ^ 2 / (8 * s)))))

lemma tendsto_gaussModulus_zero : Tendsto gaussModulus (𝓝 (0 : ℝ)) (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ) 1, (0 : ℝ) := by simp
  rw [h0]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => Real.sqrt 2 * Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3)) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun r => ?_
    have hm : Measurable (fun s : ℝ =>
        Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * (1 - Real.exp (-(r ^ 2 / (8 * s)))))) := by
      fun_prop
    exact hm.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun r => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    have h1_le : 1 - Real.exp (-(r ^ 2 / (8 * s))) ≤ 1 := by linarith [Real.exp_pos (-(r ^ 2 / (8 * s)))]
    have h1_nn : 0 ≤ 1 - Real.exp (-(r ^ 2 / (8 * s))) := by
      have : Real.exp (-(r ^ 2 / (8 * s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg r) (by positivity)))
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_of_le_one_right (by positivity) h1_le
  · exact integrableOn_sqrt_gauss3_norm.const_mul (Real.sqrt 2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    have hc : Continuous (fun r : ℝ =>
        Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 * (1 - Real.exp (-(r ^ 2 / (8 * s)))))) := by
      fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto

lemma ibp_univ_contDiff_one {u φ : Point → ℝ} (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (v : Point) :
    (∫ x : Point, u x * fderiv ℝ φ x v) = -(∫ x : Point, fderiv ℝ u x v * φ x) := by
  have hprod_cd : ContDiff ℝ 1 (fun x : Point => u x * φ x) := hu.mul hφ
  have hprod_supp : HasCompactSupport (fun x : Point => u x * φ x) := hsupp.mul_left
  have h0 := integral_fderiv_eq_zero hprod_cd hprod_supp v
  have hrule : ∀ x : Point, fderiv ℝ (fun y : Point => u y * φ y) x v =
      fderiv ℝ u x v * φ x + u x * fderiv ℝ φ x v := fun x => by
    have hd := (hu.differentiable one_ne_zero x).hasFDerivAt.mul (hφ.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (u * φ) x v = _
    rw [hd.fderiv]
    simp [add_comm, mul_comm]
  have hint1 : Integrable (fun x : Point => fderiv ℝ u x v * φ x) volume :=
    (((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      hsupp.mul_left
  have hint2 : Integrable (fun x : Point => u x * fderiv ℝ φ x v) volume := by
    have hfd_supp : HasCompactSupport (fun x : Point => fderiv ℝ φ x v) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd0 : fderiv ℝ φ x = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      exact hx (by dsimp only; rw [hfd0]; rfl)
    exact (hu.continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hfd_supp.mul_left
  simp_rw [hrule] at h0
  rw [MeasureTheory.integral_add hint1 hint2] at h0
  linarith

lemma gauss1_heat_derivs {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun r : ℝ => gauss1 r u) ((u ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s u) s ∧
    HasDerivAt (fun v : ℝ => gauss1 s v) (-(u / (2 * s)) * gauss1 s u) u ∧
    HasDerivAt (fun v : ℝ => -(v / (2 * s)) * gauss1 s v)
      ((u ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s u) u := by
  have hpi : 0 < 4 * Real.pi * s := by positivity
  have hrt_pos : 0 < Real.sqrt (4 * Real.pi * s) := Real.sqrt_pos.mpr hpi
  have hd_u : HasDerivAt (fun v : ℝ => gauss1 s v) (-(u / (2 * s)) * gauss1 s u) u := by
    unfold gauss1
    have h1 : HasDerivAt (fun v : ℝ => -(4 * s)⁻¹ * v ^ 2) (-(4 * s)⁻¹ * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul (-(4 * s)⁻¹)
    have h2 := (h1.exp).const_mul (Real.sqrt (4 * Real.pi * s))⁻¹
    refine h2.congr_deriv ?_
    field_simp [hs.ne', hrt_pos.ne']; ring
  refine ⟨?_, hd_u, ?_⟩
  · unfold gauss1
    have hlin : HasDerivAt (fun r : ℝ => 4 * Real.pi * r) (4 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
    have hrt : HasDerivAt (fun r : ℝ => Real.sqrt (4 * Real.pi * r))
        (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * s))) s := hlin.sqrt hpi.ne'
    have hinv : HasDerivAt (fun r : ℝ => (Real.sqrt (4 * Real.pi * r))⁻¹)
        (-(4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * s))) / (Real.sqrt (4 * Real.pi * s)) ^ 2) s :=
      hrt.inv hrt_pos.ne'
    have hexp_arg : HasDerivAt (fun r : ℝ => -(4 * r)⁻¹ * u ^ 2) (u ^ 2 / (4 * s ^ 2)) s := by
      have h4r : HasDerivAt (fun r : ℝ => 4 * r) 4 s := by simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
      have h4i := h4r.inv (by positivity : 4 * s ≠ 0)
      have hm := (h4i.neg).mul_const (u ^ 2)
      refine hm.congr_deriv ?_
      field_simp [hs.ne']
    have hprod := hinv.mul hexp_arg.exp
    refine hprod.congr_deriv ?_
    have hsq : Real.sqrt (4 * Real.pi * s) ^ 2 = 4 * Real.pi * s := Real.sq_sqrt hpi.le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hs.ne', hrt_pos.ne', hpi_ne]
    nlinarith [hsq]
  · have hlin : HasDerivAt (fun v : ℝ => -(v / (2 * s))) (-(1 / (2 * s))) u := by
      have h1 : HasDerivAt (fun v : ℝ => (-(1 / (2 * s))) * v) (-(1 / (2 * s))) u := by
        simpa using (hasDerivAt_id u).const_mul (-(1 / (2 * s)))
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by ring)
    have hprod := hlin.mul hd_u
    refine hprod.congr_deriv ?_
    field_simp [hs.ne']; ring

lemma gauss3_heat_eq {s : ℝ} (hs : 0 < s) (z : Point) :
    HasDerivAt (fun r : ℝ => gauss3 r z) (lap3 (gauss3 s) z) s := by
  have hd := fun i : Fin 3 => gauss1_heat_derivs hs (z.ofLp i)
  have hdt : HasDerivAt (fun r : ℝ => gauss3 r z)
      (((z.ofLp 0 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) +
        (z.ofLp 1 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) +
        (z.ofLp 2 ^ 2 / (4 * s ^ 2) - 1 / (2 * s))) * gauss3 s z) s := by
    have heq : (fun r : ℝ => gauss3 r z) =
        fun r => gauss1 r (z.ofLp 0) * gauss1 r (z.ofLp 1) * gauss1 r (z.ofLp 2) := by
      ext r; unfold gauss3; rw [Fin.prod_univ_three]
    rw [heq]
    have h012 : HasDerivAt (fun r : ℝ => gauss1 r (z.ofLp 0) * gauss1 r (z.ofLp 1) * gauss1 r (z.ofLp 2))
        ((((z.ofLp 0 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s (z.ofLp 0)) * gauss1 s (z.ofLp 1) +
          gauss1 s (z.ofLp 0) * ((z.ofLp 1 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s (z.ofLp 1))) *
            gauss1 s (z.ofLp 2) +
          (gauss1 s (z.ofLp 0) * gauss1 s (z.ofLp 1)) *
            ((z.ofLp 2 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s (z.ofLp 2))) s :=
      ((hd 0).1.mul (hd 1).1).mul (hd 2).1
    refine h012.congr_deriv ?_
    unfold gauss3; rw [Fin.prod_univ_three]; ring
  have hlap_i : ∀ i : Fin 3,
      fderiv ℝ (fun y : Point => fderiv ℝ (gauss3 s) y (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single i 1) =
      ((z.ofLp i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss3 s z := by
    intro i
    have hfirst : ∀ y : Point, fderiv ℝ (gauss3 s) y (EuclideanSpace.single i 1) =
        -(y.ofLp i / (2 * s)) * gauss3 s y := by
      intro y
      have hline : HasDerivAt (fun t : ℝ => gauss3 s (y + t • EuclideanSpace.single i 1))
          (-(y.ofLp i / (2 * s)) * gauss3 s y) 0 := by
        have hfun : (fun t : ℝ => gauss3 s (y + t • EuclideanSpace.single i 1)) =
            fun t => (∏ j ∈ Finset.univ.erase i, gauss1 s (y.ofLp j)) * gauss1 s (y.ofLp i + t) := by
          ext t
          unfold gauss3
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp [PiLp.single_apply, hne]
          · simp [PiLp.single_apply]
        rw [hfun]
        have hadd : HasDerivAt (fun t : ℝ => y.ofLp i + t) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (y.ofLp i)
        have hbase := (gauss1_heat_derivs hs (y.ofLp i)).2.1
        rw [← add_zero (y.ofLp i)] at hbase
        have h1 : HasDerivAt (fun t : ℝ => gauss1 s (y.ofLp i + t))
            (-(y.ofLp i / (2 * s)) * gauss1 s (y.ofLp i)) 0 := by
          have ha := hbase.comp (0 : ℝ) hadd
          simpa [Function.comp_def, add_zero] using ha
        refine (h1.const_mul _).congr_deriv ?_
        unfold gauss3
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        ring
      have hray : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
        exact h1.const_add y
      have hfd0 := ((gauss3_contDiff hs).differentiable (by simp) y).hasFDerivAt
      have hpt0 : y = y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by simp
      rw [hpt0] at hfd0
      have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hray
      have huniq := hfd.unique hline
      rw [← hpt0] at huniq
      simpa using huniq
    have hline2 : HasDerivAt (fun t : ℝ =>
        fderiv ℝ (gauss3 s) (z + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        (((z.ofLp i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss3 s z) 0 := by
      simp_rw [hfirst]
      have hfun : (fun t : ℝ => -(((z + t • EuclideanSpace.single i 1).ofLp i) / (2 * s)) *
            gauss3 s (z + t • EuclideanSpace.single i 1)) =
          fun t => (∏ j ∈ Finset.univ.erase i, gauss1 s (z.ofLp j)) *
            (-((z.ofLp i + t) / (2 * s)) * gauss1 s (z.ofLp i + t)) := by
        ext t
        unfold gauss3
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hprod_eq : (∏ j ∈ Finset.univ.erase i, gauss1 s ((z + t • EuclideanSpace.single i 1).ofLp j)) =
            ∏ j ∈ Finset.univ.erase i, gauss1 s (z.ofLp j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          simp [PiLp.single_apply, hne]
        rw [hprod_eq]
        simp [PiLp.single_apply]
        ring
      rw [hfun]
      have hadd : HasDerivAt (fun t : ℝ => z.ofLp i + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.ofLp i)
      have hbase2 := (gauss1_heat_derivs hs (z.ofLp i)).2.2
      rw [← add_zero (z.ofLp i)] at hbase2
      have h2 : HasDerivAt (fun t : ℝ => -((z.ofLp i + t) / (2 * s)) * gauss1 s (z.ofLp i + t))
          (((z.ofLp i) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s (z.ofLp i)) 0 := by
        have ha := hbase2.comp (0 : ℝ) hadd
        simpa [Function.comp_def, add_zero] using ha
      refine (h2.const_mul _).congr_deriv ?_
      unfold gauss3
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      ring
    have hdiff_first : DifferentiableAt ℝ (fun y : Point => fderiv ℝ (gauss3 s) y (EuclideanSpace.single i 1)) z := by
      have h1 : ContDiff ℝ 1 (fun y : Point => fderiv ℝ (gauss3 s) y (EuclideanSpace.single i 1)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
          ((gauss3_contDiff hs).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      exact h1.differentiable one_ne_zero z
    have hray2 : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
      exact h1.const_add z
    have hfd0 := hdiff_first.hasFDerivAt
    have hpt0 : z = z + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by simp
    rw [hpt0] at hfd0
    have hfd2 := hfd0.comp_hasDerivAt (0 : ℝ) hray2
    have huniq := hfd2.unique hline2
    rw [← hpt0] at huniq
    simpa using huniq
  refine hdt.congr_deriv ?_
  unfold lap3
  rw [Fin.sum_univ_three, hlap_i 0, hlap_i 1, hlap_i 2]
  ring

lemma gauss3_lap_eq {s : ℝ} (hs : 0 < s) (z : Point) :
    lap3 (gauss3 s) z = (‖z‖ ^ 2 / (4 * s ^ 2) - 3 / (2 * s)) * gauss3 s z := by
  have h1 := gauss3_heat_eq hs z
  have hd := fun i : Fin 3 => gauss1_heat_derivs hs (z.ofLp i)
  have hdt : HasDerivAt (fun r : ℝ => gauss3 r z)
      (((z.ofLp 0 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) +
        (z.ofLp 1 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) +
        (z.ofLp 2 ^ 2 / (4 * s ^ 2) - 1 / (2 * s))) * gauss3 s z) s := by
    have heq : (fun r : ℝ => gauss3 r z) =
        fun r => gauss1 r (z.ofLp 0) * gauss1 r (z.ofLp 1) * gauss1 r (z.ofLp 2) := by
      ext r; unfold gauss3; rw [Fin.prod_univ_three]
    rw [heq]
    have h012 : HasDerivAt (fun r : ℝ => gauss1 r (z.ofLp 0) * gauss1 r (z.ofLp 1) * gauss1 r (z.ofLp 2))
        ((((z.ofLp 0 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s (z.ofLp 0)) * gauss1 s (z.ofLp 1) +
          gauss1 s (z.ofLp 0) * ((z.ofLp 1 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s (z.ofLp 1))) *
            gauss1 s (z.ofLp 2) +
          (gauss1 s (z.ofLp 0) * gauss1 s (z.ofLp 1)) *
            ((z.ofLp 2 ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gauss1 s (z.ofLp 2))) s :=
      ((hd 0).1.mul (hd 1).1).mul (hd 2).1
    refine h012.congr_deriv ?_
    unfold gauss3; rw [Fin.prod_univ_three]; ring
  rw [h1.unique hdt]
  have hnorm : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 + (z.ofLp 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]; ring

lemma gauss3_conv_hasDerivAt {w : Point → ℝ} (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w)
    (x : Point) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => ∫ y : Point, gauss3 r (x - y) * w y)
      (∫ y : Point, gauss3 s (x - y) * lap3 w y) s := by
  obtain ⟨R₀, hR₀⟩ := hw_supp.isBounded.subset_closedBall (0 : Point)
  let R : ℝ := max R₀ 0 + ‖x‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 0, norm_nonneg x]
  have hdt : HasDerivAt (fun r : ℝ => ∫ y : Point, gauss3 r (x - y) * w y)
      (∫ y : Point, lap3 (gauss3 s) (x - y) * w y) s := by
    let C : ℝ := ((Real.sqrt (4 * Real.pi * (s / 2)))⁻¹) ^ 3 *
      (3 * (R ^ 2 / (4 * (s / 2) ^ 2) + 1 / (2 * (s / 2))))
    have hC_nn : 0 ≤ C := by positivity
    have hs_mem : s ∈ Set.Ioo (s / 2) (2 * s) := ⟨by linarith, by linarith⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r y => gauss3 r (x - y) * w y)
      (F' := fun r y => lap3 (gauss3 r) (x - y) * w y)
      (bound := fun y => C * |w y|)
      (s := Set.Ioo (s / 2) (2 * s))
      (x₀ := s)
      (isOpen_Ioo.mem_nhds hs_mem) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds hs_mem] with r hr
      exact ((gauss3_contDiff (by linarith [hr.1])).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hw_cd.continuous.aestronglyMeasurable
    · exact (((gauss3_contDiff hs).continuous.comp (continuous_const.sub continuous_id)).mul
        hw_cd.continuous).integrable_of_hasCompactSupport hw_supp.mul_left
    · have hlap_cont : Continuous (fun y : Point => lap3 (gauss3 s) (x - y)) := by
        unfold lap3
        refine continuous_finset_sum _ fun i _ => ?_
        have h1 : ContDiff ℝ 1 (fun z : Point => fderiv ℝ (gauss3 s) z (EuclideanSpace.single i 1)) :=
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
            ((gauss3_contDiff hs).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
              (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        exact ((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
          (continuous_const.sub continuous_id)
      exact (hlap_cont.mul hw_cd.continuous).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y r hr => ?_
      have hr_pos : 0 < r := by linarith [hr.1]
      by_cases hy : y ∈ tsupport w
      · have hxy_le : ‖x - y‖ ≤ R := by
          have hy_le : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy
          have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          have : R₀ ≤ max R₀ 0 := le_max_left _ _
          dsimp only [R]; linarith
        have hlap_eq : lap3 (gauss3 r) (x - y) =
            (‖x - y‖ ^ 2 / (4 * r ^ 2) - 3 / (2 * r)) * gauss3 r (x - y) :=
          gauss3_lap_eq hr_pos (x - y)
        rw [Real.norm_eq_abs, abs_mul, hlap_eq, abs_mul, abs_of_nonneg (gauss3_nonneg hr_pos _)]
        have hg_le : gauss3 r (x - y) ≤ ((Real.sqrt (4 * Real.pi * (s / 2)))⁻¹) ^ 3 := by
          rw [gauss3_eq_exp hr_pos]
          have hexp1 : Real.exp (-(4 * r)⁻¹ * ‖x - y‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y‖, inv_pos.mpr (by positivity : (0 : ℝ) < 4 * r)])
          have hrt_le : (Real.sqrt (4 * Real.pi * r))⁻¹ ≤ (Real.sqrt (4 * Real.pi * (s / 2)))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hr.1]))
          calc ((Real.sqrt (4 * Real.pi * r))⁻¹) ^ 3 * Real.exp (-(4 * r)⁻¹ * ‖x - y‖ ^ 2)
              ≤ ((Real.sqrt (4 * Real.pi * r))⁻¹) ^ 3 * 1 :=
                mul_le_mul_of_nonneg_left hexp1 (by positivity)
            _ ≤ ((Real.sqrt (4 * Real.pi * (s / 2)))⁻¹) ^ 3 := by
                rw [mul_one]; exact pow_le_pow_left₀ (by positivity) hrt_le 3
        have hfac_le : |‖x - y‖ ^ 2 / (4 * r ^ 2) - 3 / (2 * r)| ≤
            3 * (R ^ 2 / (4 * (s / 2) ^ 2) + 1 / (2 * (s / 2))) := by
          have h1 : ‖x - y‖ ^ 2 / (4 * r ^ 2) ≤ R ^ 2 / (4 * (s / 2) ^ 2) := by
            have hnum : ‖x - y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy_le 2
            have hden : 4 * (s / 2) ^ 2 ≤ 4 * r ^ 2 := by nlinarith [hr.1]
            exact div_le_div₀ (sq_nonneg R) hnum (by positivity) hden
          have h2 : 3 / (2 * r) ≤ 3 * (1 / (2 * (s / 2))) := by
            rw [show 3 * (1 / (2 * (s / 2))) = 3 / (2 * (s / 2)) by ring]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hr.1])
          rw [abs_le]
          constructor <;> linarith [div_nonneg (sq_nonneg ‖x - y‖) (by positivity : (0 : ℝ) ≤ 4 * r ^ 2),
            div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ 2 * r),
            div_nonneg (sq_nonneg R) (by positivity : (0 : ℝ) ≤ 4 * (s / 2) ^ 2)]
        have hprod_le : |‖x - y‖ ^ 2 / (4 * r ^ 2) - 3 / (2 * r)| * gauss3 r (x - y) ≤ C := by
          dsimp only [C]
          rw [mul_comm]
          exact mul_le_mul hg_le hfac_le (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
      · have hw0 : w y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [hw0]
    · exact (hw_cd.continuous.abs.integrable_of_hasCompactSupport hw_supp.abs).const_mul C
    · refine Filter.Eventually.of_forall fun y r hr => ?_
      exact (gauss3_heat_eq (by linarith [hr.1]) (x - y)).mul_const (w y)
  refine hdt.congr_deriv ?_
  have hterm_eq : ∀ i : Fin 3,
      (∫ y : Point, fderiv ℝ (fun z : Point => fderiv ℝ (gauss3 s) z (EuclideanSpace.single i 1)) (x - y)
          (EuclideanSpace.single i 1) * w y) =
      ∫ y : Point, gauss3 s (x - y) *
        fderiv ℝ (fun z : Point => fderiv ℝ w z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) := by
    intro i
    let e := EuclideanSpace.single i (1 : ℝ)
    let G₁ : Point → ℝ := fun y => fderiv ℝ (gauss3 s) (x - y) e
    let G₀ : Point → ℝ := fun y => gauss3 s (x - y)
    have hG₀_cd : ContDiff ℝ 1 G₀ :=
      ((gauss3_contDiff hs).comp (contDiff_const.sub contDiff_id)).of_le (by simp)
    have hG₁_cd : ContDiff ℝ 1 G₁ := by
      have h1 : ContDiff ℝ ∞ (fun z : Point => fderiv ℝ (gauss3 s) z e) :=
        (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp ((gauss3_contDiff hs).fderiv_right (by simp))
      exact (h1.comp (contDiff_const.sub contDiff_id)).of_le (by simp)
    have hw_cd1 : ContDiff ℝ 1 w := hw_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)
    have hdw_cd1 : ContDiff ℝ 1 (fun y : Point => fderiv ℝ w y e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp
        (hw_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hdw_supp : HasCompactSupport (fun y : Point => fderiv ℝ w y e) := by
      refine HasCompactSupport.of_support_subset_isCompact hw_supp fun y hy => ?_
      by_contra hnot
      have hev : w =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hfd0 : fderiv ℝ w y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      exact hy (by dsimp only; rw [hfd0]; rfl)
    have hfd_G₀ : ∀ y : Point, fderiv ℝ G₀ y e = -(G₁ y) := fun y => by
      have hsub : HasFDerivAt (fun z : Point => x - z) (-(ContinuousLinearMap.id ℝ Point)) y :=
        (hasFDerivAt_id y).const_sub x
      have hd : HasFDerivAt G₀ (-(fderiv ℝ (gauss3 s) (x - y))) y := by
        have hcomp := ((gauss3_contDiff hs).differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub
        rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hcomp
        exact hcomp
      rw [hd.fderiv]; rfl
    have hfd_G₁ : ∀ y : Point, fderiv ℝ G₁ y e =
        -(fderiv ℝ (fun z : Point => fderiv ℝ (gauss3 s) z e) (x - y) e) := fun y => by
      have hsub : HasFDerivAt (fun z : Point => x - z) (-(ContinuousLinearMap.id ℝ Point)) y :=
        (hasFDerivAt_id y).const_sub x
      have h1 : ContDiff ℝ 1 (fun z : Point => fderiv ℝ (gauss3 s) z e) :=
        ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
          ((gauss3_contDiff hs).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hd : HasFDerivAt G₁ (-(fderiv ℝ (fun z : Point => fderiv ℝ (gauss3 s) z e) (x - y))) y := by
        have hcomp := (h1.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hsub
        rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hcomp
        exact hcomp
      rw [hd.fderiv]; rfl
    have hstep1 := ibp_univ_contDiff_one hG₁_cd hw_cd1 hw_supp e
    have hstep2 := ibp_univ_contDiff_one hG₀_cd hdw_cd1 hdw_supp e
    have hrew1 : (∫ y : Point, fderiv ℝ (fun z : Point => fderiv ℝ (gauss3 s) z e) (x - y) e * w y) =
        -(∫ y : Point, fderiv ℝ G₁ y e * w y) := by
      rw [← MeasureTheory.integral_neg]; congr 1; ext y; rw [hfd_G₁ y]; ring
    have hrew2 : (∫ y : Point, G₁ y * fderiv ℝ w y e) = -(∫ y : Point, fderiv ℝ G₀ y e * fderiv ℝ w y e) := by
      rw [← MeasureTheory.integral_neg]; congr 1; ext y; rw [hfd_G₀ y]; ring
    linarith [hstep1, hstep2, hrew1, hrew2]
  have hint_L : ∀ i : Fin 3, Integrable
      (fun y : Point => fderiv ℝ (fun z : Point => fderiv ℝ (gauss3 s) z (EuclideanSpace.single i 1)) (x - y)
        (EuclideanSpace.single i 1) * w y) volume := by
    intro i
    have h1 : ContDiff ℝ 1 (fun z : Point => fderiv ℝ (gauss3 s) z (EuclideanSpace.single i 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        ((gauss3_contDiff hs).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    exact ((((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)).mul hw_cd.continuous).integrable_of_hasCompactSupport hw_supp.mul_left
  have hint_R : ∀ i : Fin 3, Integrable
      (fun y : Point => gauss3 s (x - y) *
        fderiv ℝ (fun z : Point => fderiv ℝ w z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) volume := by
    intro i
    let e := EuclideanSpace.single i (1 : ℝ)
    have hdw_cd1 : ContDiff ℝ 1 (fun y : Point => fderiv ℝ w y e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp
        (hw_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have h2_supp : HasCompactSupport (fun y : Point => fderiv ℝ (fun z : Point => fderiv ℝ w z e) y e) := by
      refine HasCompactSupport.of_support_subset_isCompact hw_supp fun y hy => ?_
      by_contra hnot
      have hev : (fun z : Point => fderiv ℝ w z e) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hnot] with z hz
        have hevw : w =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with u hu
          exact image_eq_zero_of_notMem_tsupport hu
        have hfd0 : fderiv ℝ w z = 0 := hevw.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        rw [hfd0]; rfl
      have hfd0 : fderiv ℝ (fun z : Point => fderiv ℝ w z e) y = 0 :=
        hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      exact hy (by dsimp only; rw [hfd0]; rfl)
    exact (((gauss3_contDiff hs).continuous.comp (continuous_const.sub continuous_id)).mul
      ((hdw_cd1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        h2_supp.mul_left
  unfold lap3
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => hint_L i),
    MeasureTheory.integral_finset_sum _ (fun i _ => hint_R i)]
  exact Finset.sum_congr rfl fun i _ => hterm_eq i

lemma gauss3_conv_tendsto_zero {w : Point → ℝ} (hw_cont : Continuous w) (hw_supp : HasCompactSupport w)
    (x : Point) :
    Tendsto (fun s : ℝ => ∫ y : Point, gauss3 s (x - y) * w y) (𝓝[>] (0 : ℝ)) (𝓝 (w x)) := by
  obtain ⟨M₀, hM₀⟩ := hw_supp.exists_bound_of_continuous hw_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hw_le : ∀ y : Point, |w y| ≤ M := fun y => (hM₀ y).trans (le_max_left _ _)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hw_cont.continuousAt (x := x)) (ε / 2) (by positivity)
  have htail_lim : Tendsto (fun s : ℝ => 2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -(ρ ^ 2 / (8 * s))) (𝓝[>] (0 : ℝ)) atBot := by
      have hinv : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
      have hmul : Tendsto (fun s : ℝ => (ρ ^ 2 / 8) * s⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
        hinv.const_mul_atTop (by positivity)
      have heq : (fun s : ℝ => -(ρ ^ 2 / (8 * s))) = fun s => -((ρ ^ 2 / 8) * s⁻¹) := by
        ext s; ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp hmul
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * M * Real.sqrt 8)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htail_lim (ε / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun s hs_gt hs_dist => ?_⟩
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs_gt
  have hshift : (∫ y : Point, gauss3 s (x - y) * w y) = ∫ z : Point, gauss3 s z * w (x - z) := by
    have h := MeasureTheory.integral_sub_left_eq_self (fun z : Point => gauss3 s z * w (x - z)) volume x
    simpa [sub_sub_cancel] using h
  rw [Real.dist_eq, hshift]
  have hwx : w x = ∫ z : Point, gauss3 s z * w x := by
    rw [MeasureTheory.integral_mul_const, gauss3_integral hs_pos, one_mul]
  have hint1 : Integrable (fun z : Point => gauss3 s z * w (x - z)) volume := by
    refine ((gauss3_integrable hs_pos).const_mul M).mono'
      ((gauss3_contDiff hs_pos).continuous.mul (hw_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3_nonneg hs_pos z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_le _) (gauss3_nonneg hs_pos z)
  have hint2 : Integrable (fun z : Point => gauss3 s z * w x) volume :=
    (gauss3_integrable hs_pos).mul_const (w x)
  have hdiff_eq : (∫ z : Point, gauss3 s z * w (x - z)) - w x =
      ∫ z : Point, gauss3 s z * (w (x - z) - w x) := by
    conv_lhs => arg 2; rw [hwx]
    rw [← MeasureTheory.integral_sub hint1 hint2]
    congr 1; ext z; ring
  rw [hdiff_eq]
  have hdom : Integrable (fun z : Point =>
      gauss3 s z * (ε / 2) + (2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s)))) * gauss3 (2 * s) z) volume :=
    ((gauss3_integrable hs_pos).mul_const (ε / 2)).add
      ((gauss3_integrable (by positivity : 0 < 2 * s)).const_mul _)
  have hpt : ∀ z : Point, |gauss3 s z * (w (x - z) - w x)| ≤
      gauss3 s z * (ε / 2) + (2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s)))) * gauss3 (2 * s) z := by
    intro z
    rw [abs_mul, abs_of_nonneg (gauss3_nonneg hs_pos z)]
    by_cases hz : ‖z‖ < ρ
    · have hd : dist (x - z) x < ρ := by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have hwd : |w (x - z) - w x| < ε / 2 := by simpa [Real.dist_eq] using hρ hd
      have hnn : 0 ≤ (2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s)))) * gauss3 (2 * s) z :=
        mul_nonneg (by positivity) (gauss3_nonneg (by positivity) z)
      linarith [mul_le_mul_of_nonneg_left hwd.le (gauss3_nonneg hs_pos z)]
    · push Not at hz
      have hwd : |w (x - z) - w x| ≤ 2 * M := by
        calc |w (x - z) - w x| ≤ |w (x - z)| + |w x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hw_le _) (hw_le _)
          _ = 2 * M := by ring
      have hg_le : gauss3 s z ≤ Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s))) * gauss3 (2 * s) z := by
        rw [gauss3_eq_exp hs_pos, gauss3_eq_exp (by positivity : 0 < 2 * s)]
        have hrt_eq : ((Real.sqrt (4 * Real.pi * s))⁻¹) ^ 3 =
            Real.sqrt 8 * ((Real.sqrt (4 * Real.pi * (2 * s)))⁻¹) ^ 3 := by
          have h1 : Real.sqrt (4 * Real.pi * (2 * s)) = Real.sqrt 2 * Real.sqrt (4 * Real.pi * s) := by
            rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
          have h2 : (Real.sqrt 2) ^ 3 = Real.sqrt 8 := by
            have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
              rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            rw [h8, pow_succ, pow_two, Real.mul_self_sqrt (by norm_num)]
          have hp8 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 8)).ne'
          rw [h1, mul_inv, mul_pow, inv_pow, inv_pow, h2]
          field_simp [hp8]
        have hexp_le : Real.exp (-(4 * s)⁻¹ * ‖z‖ ^ 2) ≤
            Real.exp (-(ρ ^ 2 / (8 * s))) * Real.exp (-(4 * (2 * s))⁻¹ * ‖z‖ ^ 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq : ρ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hρ_pos.le hz 2
          have hrew1 : -(4 * s)⁻¹ * ‖z‖ ^ 2 = -(‖z‖ ^ 2 / (8 * s)) + -(4 * (2 * s))⁻¹ * ‖z‖ ^ 2 := by
            field_simp [hs_pos.ne']; ring
          rw [hrew1]
          have hdiv : ρ ^ 2 / (8 * s) ≤ ‖z‖ ^ 2 / (8 * s) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          linarith
        rw [hrt_eq]
        calc Real.sqrt 8 * ((Real.sqrt (4 * Real.pi * (2 * s)))⁻¹) ^ 3 * Real.exp (-(4 * s)⁻¹ * ‖z‖ ^ 2)
            ≤ Real.sqrt 8 * ((Real.sqrt (4 * Real.pi * (2 * s)))⁻¹) ^ 3 *
                (Real.exp (-(ρ ^ 2 / (8 * s))) * Real.exp (-(4 * (2 * s))⁻¹ * ‖z‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s))) *
                (((Real.sqrt (4 * Real.pi * (2 * s)))⁻¹) ^ 3 * Real.exp (-(4 * (2 * s))⁻¹ * ‖z‖ ^ 2)) := by ring
      have hmul : gauss3 s z * |w (x - z) - w x| ≤
          (2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s)))) * gauss3 (2 * s) z := by
        calc gauss3 s z * |w (x - z) - w x|
            ≤ gauss3 s z * (2 * M) := mul_le_mul_of_nonneg_left hwd (gauss3_nonneg hs_pos z)
          _ ≤ (Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s))) * gauss3 (2 * s) z) * (2 * M) :=
              mul_le_mul_of_nonneg_right hg_le (by positivity)
          _ = (2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s)))) * gauss3 (2 * s) z := by ring
      linarith [mul_nonneg (gauss3_nonneg hs_pos z) (by positivity : (0 : ℝ) ≤ ε / 2)]
  have hbound : |∫ z : Point, gauss3 s z * (w (x - z) - w x)| ≤
      ε / 2 + 2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s))) := by
    calc |∫ z : Point, gauss3 s z * (w (x - z) - w x)|
        ≤ ∫ z : Point, |gauss3 s z * (w (x - z) - w x)| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ z : Point, (gauss3 s z * (ε / 2) +
            (2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s)))) * gauss3 (2 * s) z) :=
          MeasureTheory.integral_mono
            ((hint1.sub hint2).congr (Filter.Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)).abs
            hdom hpt
      _ = (∫ z : Point, gauss3 s z * (ε / 2)) +
            ∫ z : Point, (2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s)))) * gauss3 (2 * s) z :=
          MeasureTheory.integral_add ((gauss3_integrable hs_pos).mul_const _)
            ((gauss3_integrable (s := 2 * s) (by positivity)).const_mul _)
      _ = ε / 2 + 2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s))) := by
          rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
            gauss3_integral hs_pos, gauss3_integral (s := 2 * s) (by positivity), one_mul, mul_one]
  have htail_lt : 2 * M * Real.sqrt 8 * Real.exp (-(ρ ^ 2 / (8 * s))) < ε / 2 := by
    have := hδ hs_gt hs_dist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  linarith

lemma gauss3_ftc_rep {w : Point → ℝ} (hw_cd : ContDiff ℝ 2 w) (hw_supp : HasCompactSupport w)
    (x : Point) :
    w x = (∫ y : Point, gauss3 1 (x - y) * w y) -
      ∫ s in Set.Ioc (0 : ℝ) 1, (∫ y : Point, gauss3 s (x - y) * lap3 w y) := by
  let L : Point → ℝ := lap3 w
  have hL_cont : Continuous L := by
    unfold L lap3
    refine continuous_finset_sum _ fun i _ => ?_
    let e := EuclideanSpace.single i (1 : ℝ)
    have hdw_cd1 : ContDiff ℝ 1 (fun y : Point => fderiv ℝ w y e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp
        (hw_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    exact (hdw_cd1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hL_supp : HasCompactSupport L := by
    refine HasCompactSupport.of_support_subset_isCompact hw_supp fun y hy => ?_
    by_contra hnot
    apply hy
    unfold L lap3
    refine Finset.sum_eq_zero fun i _ => ?_
    let e := EuclideanSpace.single i (1 : ℝ)
    have hev : (fun z : Point => fderiv ℝ w z e) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hnot] with z hz
      have hevw : w =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hz] with u hu
        exact image_eq_zero_of_notMem_tsupport hu
      have hfd0 : fderiv ℝ w z = 0 := hevw.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      rw [hfd0]; rfl
    have hfd0 : fderiv ℝ (fun z : Point => fderiv ℝ w z e) y = 0 :=
      hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    rw [hfd0]; rfl
  have hL_mem : MemLp L 2 volume := hL_cont.memLp_of_hasCompactSupport hL_supp
  let normL : ℝ := Real.sqrt (∫ y : Point, (L y) ^ 2)
  have hcs_s : ∀ s : ℝ, 0 < s →
      |∫ y : Point, gauss3 s (x - y) * L y| ≤
        Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3) * normL := by
    intro s hs
    have hG := gauss3_memLp hs x
    have hinner := abs_real_inner_le_norm (hG.toLp _) (hL_mem.toLp L)
    have hI : ⟪hG.toLp _, hL_mem.toLp L⟫_ℝ = ∫ y : Point, gauss3 s (x - y) * L y := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp, hL_mem.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnG : ‖hG.toLp _‖ = Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3) := by
      have hsq : ‖hG.toLp _‖ ^ 2 = ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← gauss3_sq_integral hs x]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hG.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hnL : ‖hL_mem.toLp L‖ = normL := by
      have hsq : ‖hL_mem.toLp L‖ ^ 2 = ∫ y : Point, (L y) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hL_mem.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, conj_trivial, sq]
      dsimp only [normL]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rwa [hI, hnG, hnL] at hinner
  let g : ℝ → ℝ := fun s => ∫ y : Point, gauss3 s (x - y) * L y
  have hg_contOn : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    refine continuousOn_iff_continuous_restrict.mpr (continuous_iff_continuousAt.mpr fun s => ?_)
    have hs : 0 < (s : ℝ) := s.2
    obtain ⟨M_L, hM_L⟩ := hL_supp.exists_bound_of_continuous hL_cont
    have hcontAt : ContinuousAt g s.1 := by
      refine continuousAt_of_dominated
        (bound := fun y : Point => ((Real.sqrt (4 * Real.pi * (s.1 / 2)))⁻¹) ^ 3 * |L y|) ?_ ?_ ?_ ?_
      · filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
        exact (((gauss3_contDiff hr).continuous.comp (continuous_const.sub continuous_id)).mul hL_cont).aestronglyMeasurable
      · filter_upwards [isOpen_Ioi.mem_nhds (show s.1 / 2 < s.1 by linarith)] with r hr
        refine Filter.Eventually.of_forall fun y => ?_
        have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3_nonneg hr_pos _)]
        have hg_le : gauss3 r (x - y) ≤ ((Real.sqrt (4 * Real.pi * (s.1 / 2)))⁻¹) ^ 3 := by
          rw [gauss3_eq_exp hr_pos]
          have hexp1 : Real.exp (-(4 * r)⁻¹ * ‖x - y‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y‖, inv_pos.mpr (by positivity : (0 : ℝ) < 4 * r)])
          have hrt_le : (Real.sqrt (4 * Real.pi * r))⁻¹ ≤ (Real.sqrt (4 * Real.pi * (s.1 / 2)))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, Set.mem_Ioi.mp hr]))
          calc ((Real.sqrt (4 * Real.pi * r))⁻¹) ^ 3 * Real.exp (-(4 * r)⁻¹ * ‖x - y‖ ^ 2)
              ≤ ((Real.sqrt (4 * Real.pi * r))⁻¹) ^ 3 * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
            _ ≤ ((Real.sqrt (4 * Real.pi * (s.1 / 2)))⁻¹) ^ 3 := by
                rw [mul_one]; exact pow_le_pow_left₀ (by positivity) hrt_le 3
        exact mul_le_mul_of_nonneg_right hg_le (abs_nonneg _)
      · exact (hL_cont.abs.integrable_of_hasCompactSupport hL_supp.abs).const_mul _
      · refine Filter.Eventually.of_forall fun y => ?_
        have heq : (fun r : ℝ => gauss3 r (x - y) * L y) =ᶠ[𝓝 s.1]
            fun r => ((Real.sqrt (4 * Real.pi * r))⁻¹) ^ 3 * Real.exp (-(4 * r)⁻¹ * ‖x - y‖ ^ 2) * L y := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
          rw [gauss3_eq_exp hr]
        have hc : ContinuousAt (fun r : ℝ =>
            ((Real.sqrt (4 * Real.pi * r))⁻¹) ^ 3 * Real.exp (-(4 * r)⁻¹ * ‖x - y‖ ^ 2) * L y) s.1 := by
          have h1 : ContinuousAt (fun r : ℝ => 4 * Real.pi * r) s.1 := by fun_prop
          have h2 : ContinuousAt (fun r : ℝ => (Real.sqrt (4 * Real.pi * r))⁻¹) s.1 :=
            (Real.continuous_sqrt.continuousAt.comp h1).inv₀ (Real.sqrt_pos.mpr (by positivity)).ne'
          have h3 : ContinuousAt (fun r : ℝ => -(4 * r)⁻¹ * ‖x - y‖ ^ 2) s.1 := by
            have h4 : ContinuousAt (fun r : ℝ => (4 * r)⁻¹) s.1 :=
              (continuous_const.mul continuous_id).continuousAt.inv₀ (by positivity : 4 * s.1 ≠ 0)
            exact (h4.neg).mul continuousAt_const
          exact ((h2.pow 3).mul (Real.continuous_exp.continuousAt.comp h3)).mul continuousAt_const
        exact hc.congr heq.symm
    exact hcontAt.comp continuous_subtype_val.continuousAt
  have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_sqrt_gauss3_norm.mul_const normL).mono'
      ((hg_contOn.mono (fun s (hs : s ∈ Set.Ioc (0 : ℝ) 1) => hs.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hcs_s s hs.1
  have hftc : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫ y : Point, gauss3 1 (x - y) * w y) - (∫ y : Point, gauss3 δ (x - y) * w y) =
      ∫ s in Set.Ioc δ 1, g s := by
    intro δ hδ hδ1
    rw [← intervalIntegral.integral_of_le hδ1]
    symm
    dsimp only [g]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => ∫ y : Point, gauss3 r (x - y) * w y) (fun s hs => ?_) ?_
    · have hs_pos : 0 < s := by
        rw [Set.uIcc_of_le hδ1] at hs; linarith [hs.1]
      exact gauss3_conv_hasDerivAt hw_cd hw_supp x hs_pos
    · exact (hg_contOn.mono (fun s hs => by
        rw [Set.uIcc_of_le hδ1] at hs; exact lt_of_lt_of_le hδ hs.1)).intervalIntegrable
  have hlim_L : Tendsto (fun n : ℕ => (∫ y : Point, gauss3 1 (x - y) * w y) -
        (∫ y : Point, gauss3 ((n : ℝ) + 1)⁻¹ (x - y) * w y))
      atTop (𝓝 ((∫ y : Point, gauss3 1 (x - y) * w y) - w x)) := by
    refine tendsto_const_nhds.sub ?_
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity))
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (gauss3_conv_tendsto_zero hw_cd.continuous hw_supp x).comp h1
  have hlim_R : Tendsto (fun n : ℕ => ∫ s in Set.Ioc ((n : ℝ) + 1)⁻¹ 1, g s)
      atTop (𝓝 (∫ s in Set.Ioc (0 : ℝ) 1, g s)) := by
    have hrew : ∀ n : ℕ, (∫ s in Set.Ioc ((n : ℝ) + 1)⁻¹ 1, g s) =
        ∫ s in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc ((n : ℝ) + 1)⁻¹ 1) g s := by
      intro n
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by positivity))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun s : ℝ => ‖g s‖) ?_ hg_int.norm ?_ ?_
    · intro n
      exact hg_int.aestronglyMeasurable.indicator measurableSet_Ioc
    · intro n
      refine Filter.Eventually.of_forall fun s => ?_
      by_cases hs : s ∈ Set.Ioc ((n : ℝ) + 1)⁻¹ 1 <;> simp [hs]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hev : (fun n : ℕ => Set.indicator (Set.Ioc ((n : ℝ) + 1)⁻¹ 1) g s) =ᶠ[atTop] fun _ => g s := by
        filter_upwards [hinv.eventually (gt_mem_nhds hs.1)] with n hn
        exact Set.indicator_of_mem (show s ∈ Set.Ioc ((n : ℝ) + 1)⁻¹ 1 from ⟨hn, hs.2⟩) g
      exact tendsto_const_nhds.congr' hev.symm
  have heq_seq : (fun n : ℕ => (∫ y : Point, gauss3 1 (x - y) * w y) -
        (∫ y : Point, gauss3 ((n : ℝ) + 1)⁻¹ (x - y) * w y)) =
      fun n : ℕ => ∫ s in Set.Ioc ((n : ℝ) + 1)⁻¹ 1, g s :=
    funext fun n => hftc ((n : ℝ) + 1)⁻¹ (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  rw [heq_seq] at hlim_L
  have huniq := tendsto_nhds_unique hlim_L hlim_R
  linarith

/-! ### Stage 5b: Weak Laplacian Gaussian representation, Riesz kernel, and Neumann heat kernel -/

lemma mol_contDiff_two_and_lap {ε : ℝ} (hε : 0 < ε) {W : Point → ℝ} (hW : MemLp W 2 volume) :
    ContDiff ℝ 2 (mol ε W) ∧
    ∀ x : Point, lap3 (mol ε W) x = ∫ y : Point, lap3 (molKernel ε) (x - y) * W y := by
  have hfd1 := fun i : Fin 3 =>
    conv_hasFDerivAt_and_cont (K := fun z : Point => fderiv ℝ (molKernel ε) z (EuclideanSpace.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        (molKernel_contDiff.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))))
      (by
        refine HasCompactSupport.of_support_subset_isCompact (molKernel_hasCompactSupport hε) fun z hz => ?_
        by_contra hnot
        have hev : molKernel ε =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport (molKernel ε)).isOpen_compl.mem_nhds hnot] with u hu
          exact image_eq_zero_of_notMem_tsupport hu
        have hfd0 : fderiv ℝ (molKernel ε) z = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        exact hz (by dsimp only; rw [hfd0]; rfl))
      hW
  have hcoord_cd1 : ∀ i : Fin 3, ContDiff ℝ 1
      (fun x : Point => fderiv ℝ (mol ε W) x (EuclideanSpace.single i 1)) := by
    intro i
    have heq : (fun x : Point => fderiv ℝ (mol ε W) x (EuclideanSpace.single i 1)) =
        fun x => ∫ y : Point, fderiv ℝ (molKernel ε) (x - y) (EuclideanSpace.single i 1) * W y := by
      ext x
      rw [mol_fderiv_apply hε hW x (EuclideanSpace.single i 1)]
      congr 1; ext y; ring
    rw [heq, contDiff_one_iff_fderiv]
    refine ⟨fun x => ((hfd1 i).1 x).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ (fun x : Point => ∫ y : Point, fderiv ℝ (molKernel ε) (x - y) (EuclideanSpace.single i 1) * W y) =
        fun x => ∫ y : Point, W y • fderiv ℝ (fun z : Point => fderiv ℝ (molKernel ε) z (EuclideanSpace.single i 1)) (x - y) :=
      funext fun x => ((hfd1 i).1 x).fderiv
    rw [hfd_eq]
    exact (hfd1 i).2
  have hcd2 : ContDiff ℝ 2 (mol ε W) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨(mol_contDiff_one hε hW).differentiable one_ne_zero, by intro h; simp at h, ?_⟩
    have hdecomp : fderiv ℝ (mol ε W) = fun x : Point =>
        ∑ i : Fin 3, (fderiv ℝ (mol ε W) x (EuclideanSpace.single i 1)) •
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
      ext x v
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, innerSL_apply_apply]
      have hv_eq : v = ∑ i : Fin 3, (v.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        fin_cases j <;> simp [Fin.sum_univ_three, PiLp.single_apply]
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      congr 1
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [hdecomp]
    exact ContDiff.sum fun i _ => (hcoord_cd1 i).smul contDiff_const
  refine ⟨hcd2, fun x => ?_⟩
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun z : Point => fderiv ℝ (mol ε W) z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      ∫ y : Point, fderiv ℝ (fun z : Point => fderiv ℝ (molKernel ε) z (EuclideanSpace.single i 1)) (x - y)
        (EuclideanSpace.single i 1) * W y := by
    intro i
    let Ki : Point → ℝ := fun z => fderiv ℝ (molKernel ε) z (EuclideanSpace.single i 1)
    have heq : (fun z : Point => fderiv ℝ (mol ε W) z (EuclideanSpace.single i 1)) =
        fun z => ∫ y : Point, Ki (z - y) * W y := by
      ext z; rw [mol_fderiv_apply hε hW z (EuclideanSpace.single i 1)]
      congr 1; ext y; ring
    rw [heq, ((hfd1 i).1 x).fderiv]
    have hKi_cd1 : ContDiff ℝ 1 Ki :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        (molKernel_contDiff.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hKi_zero : ∀ z : Point, ε < ‖z‖ → fderiv ℝ Ki z = 0 := fun z hz => by
      have hev : Ki =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with u hu
        have hev0 : molKernel ε =ᶠ[𝓝 u] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with v hv
          exact molKernel_zero_of_norm_ge hε hv.le
        have hfd0 : fderiv ℝ (molKernel ε) u = 0 := hev0.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        dsimp only [Ki]; rw [hfd0]; rfl
      exact hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Point) ε).exists_bound_of_continuousOn
      (hKi_cd1.continuous_fderiv (by norm_num)).continuousOn
    have hint : Integrable (fun y : Point => W y • fderiv ℝ Ki (x - y)) volume := by
      have hint_ind : Integrable (Set.indicator (Metric.closedBall x ε) (fun y : Point => |W y|)) volume := by
        rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
        haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall x ε)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
        exact (hW.restrict _).integrable one_le_two |>.norm
      refine (hint_ind.const_mul (max M₀ 0)).mono'
        (hW.aestronglyMeasurable.smul
          ((hKi_cd1.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hy : y ∈ Metric.closedBall x ε
      · rw [Set.indicator_of_mem hy, mul_comm]
        have hxy : x - y ∈ Metric.closedBall (0 : Point) ε := by
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
        exact mul_le_mul_of_nonneg_right ((hM₀ _ hxy).trans (le_max_left _ _)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hgt : ε < ‖x - y‖ := by
          have : ε < ‖y - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
          rwa [norm_sub_rev]
        rw [hKi_zero (x - y) hgt, norm_zero, mul_zero]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm hint
    change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (∫ y : Point, W y • fderiv ℝ Ki (x - y)) = _
    rw [← hcomp]
    congr 1; ext y; simp [Ki, mul_comm]
  have hint_term : ∀ i : Fin 3, Integrable
      (fun y : Point => fderiv ℝ (fun z : Point => fderiv ℝ (molKernel ε) z (EuclideanSpace.single i 1)) (x - y)
        (EuclideanSpace.single i 1) * W y) volume := by
    intro i
    let Ki : Point → ℝ := fun z => fderiv ℝ (molKernel ε) z (EuclideanSpace.single i 1)
    have hKi_cd1 : ContDiff ℝ 1 Ki :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        (molKernel_contDiff.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hK2_cont : Continuous (fun z : Point => fderiv ℝ Ki z (EuclideanSpace.single i 1)) :=
      (hKi_cd1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hK2_supp : HasCompactSupport (fun z : Point => fderiv ℝ Ki z (EuclideanSpace.single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact (molKernel_hasCompactSupport hε) fun z hz => ?_
      by_contra hnot
      have hev : Ki =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport (molKernel ε)).isOpen_compl.mem_nhds hnot] with u hu
        have hev0 : molKernel ε =ᶠ[𝓝 u] 0 := by
          filter_upwards [(isClosed_tsupport (molKernel ε)).isOpen_compl.mem_nhds hu] with v hv
          exact image_eq_zero_of_notMem_tsupport hv
        have hfd0 : fderiv ℝ (molKernel ε) u = 0 := hev0.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        dsimp only [Ki]; rw [hfd0]; rfl
      have hfd0 : fderiv ℝ Ki z = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      exact hz (by dsimp only; rw [hfd0]; rfl)
    have hmemK : MemLp (fun y : Point => fderiv ℝ Ki (x - y) (EuclideanSpace.single i 1)) 2 volume := by
      have hm := hK2_cont.memLp_of_hasCompactSupport hK2_supp (μ := volume) (p := 2)
      exact hm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    exact hmemK.integrable_mul hW
  unfold lap3
  simp_rw [Finset.sum_mul]
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => hint_term i)]
  exact Finset.sum_congr rfl fun i _ => hterm i

lemma lap3_sub_left {K : Point → ℝ} (hK : ContDiff ℝ ∞ K) (x y : Point) :
    lap3 (fun z : Point => K (x - z)) y = lap3 K (x - y) := by
  unfold lap3
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := EuclideanSpace.single i (1 : ℝ)
  have h1 : ∀ z : Point, fderiv ℝ (fun w : Point => K (x - w)) z e = -(fderiv ℝ K (x - z) e) := fun z => by
    have hsub : HasFDerivAt (fun w : Point => x - w) (-(ContinuousLinearMap.id ℝ Point)) z :=
      (hasFDerivAt_id z).const_sub x
    have hd : HasFDerivAt (fun w : Point => K (x - w)) (-(fderiv ℝ K (x - z))) z := by
      have hcomp := (hK.differentiable (by simp) (x - z)).hasFDerivAt.comp z hsub
      rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    rw [hd.fderiv]; rfl
  have h2 : fderiv ℝ (fun z : Point => -(fderiv ℝ K (x - z) e)) y e =
      fderiv ℝ (fun w : Point => fderiv ℝ K w e) (x - y) e := by
    have hsub : HasFDerivAt (fun w : Point => x - w) (-(ContinuousLinearMap.id ℝ Point)) y :=
      (hasFDerivAt_id y).const_sub x
    have hK1 : ContDiff ℝ 1 (fun w : Point => fderiv ℝ K w e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
        (hK.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hd : HasFDerivAt (fun z : Point => fderiv ℝ K (x - z) e)
        (-(fderiv ℝ (fun w : Point => fderiv ℝ K w e) (x - y))) y := by
      have hcomp := (hK1.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hsub
      rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    have hneg := hd.neg
    rw [neg_neg] at hneg
    have hneg' : HasFDerivAt (fun z : Point => -(fderiv ℝ K (x - z) e))
        (fderiv ℝ (fun w : Point => fderiv ℝ K w e) (x - y)) y := hneg
    rw [hneg'.fderiv]
  have heq : (fun z : Point => fderiv ℝ (fun w : Point => K (x - w)) z e) =
      fun z => -(fderiv ℝ K (x - z) e) := funext h1
  rw [heq]
  exact h2

def gaussRep (W H : Point → ℝ) (x : Point) : ℝ :=
  (∫ y : Point, gauss3 1 (x - y) * W y) -
    ∫ s in Set.Ioc (0 : ℝ) 1, (∫ y : Point, gauss3 s (x - y) * H y)

def gaussC : ℝ :=
  Real.sqrt (((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3) +
    ∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3)

def gaussFullMod (r : ℝ) : ℝ :=
  Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3 * (1 - Real.exp (-(r ^ 2 / 8)))) +
    gaussModulus r

lemma gaussC_nonneg : 0 ≤ gaussC := by
  unfold gaussC
  exact add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _)

lemma tendsto_gaussFullMod_zero : Tendsto gaussFullMod (𝓝 (0 : ℝ)) (𝓝 0) := by
  unfold gaussFullMod
  have h1 : Tendsto (fun r : ℝ =>
      Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3 * (1 - Real.exp (-(r ^ 2 / 8)))))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ =>
        Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3 * (1 - Real.exp (-(r ^ 2 / 8))))) := by
      fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  simpa using h1.add tendsto_gaussModulus_zero

lemma gauss3_cs_bound {s : ℝ} (hs : 0 < s) (x : Point) {F : Point → ℝ} (hF : MemLp F 2 volume) :
    |∫ y : Point, gauss3 s (x - y) * F y| ≤
      Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3) * Real.sqrt (∫ y : Point, (F y) ^ 2) := by
  have hG := gauss3_memLp hs x
  have hinner := abs_real_inner_le_norm (hG.toLp _) (hF.toLp F)
  have hI : ⟪hG.toLp _, hF.toLp F⟫_ℝ = ∫ y : Point, gauss3 s (x - y) * F y := by
    rw [L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp, hF.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnG : ‖hG.toLp _‖ = Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3) := by
    have hsq : ‖hG.toLp _‖ ^ 2 = ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← gauss3_sq_integral hs x]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnF : ‖hF.toLp F‖ = Real.sqrt (∫ y : Point, (F y) ^ 2) := by
    have hsq : ‖hF.toLp F‖ ^ 2 = ∫ y : Point, (F y) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rwa [hI, hnG, hnF] at hinner

lemma gauss3_sub_cs_bound {s : ℝ} (hs : 0 < s) (x₁ x₂ : Point) {F : Point → ℝ} (hF : MemLp F 2 volume) :
    |(∫ y : Point, gauss3 s (x₁ - y) * F y) - (∫ y : Point, gauss3 s (x₂ - y) * F y)| ≤
      Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
        (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s))))) * Real.sqrt (∫ y : Point, (F y) ^ 2) := by
  have hG1 := gauss3_memLp hs x₁
  have hG2 := gauss3_memLp hs x₂
  have hGd := hG1.sub hG2
  have hinner := abs_real_inner_le_norm (hGd.toLp _) (hF.toLp F)
  have hI : ⟪hGd.toLp _, hF.toLp F⟫_ℝ =
      (∫ y : Point, gauss3 s (x₁ - y) * F y) - (∫ y : Point, gauss3 s (x₂ - y) * F y) := by
    have hi1 : Integrable (fun y : Point => gauss3 s (x₁ - y) * F y) volume := hG1.integrable_mul hF
    have hi2 : Integrable (fun y : Point => gauss3 s (x₂ - y) * F y) volume := hG2.integrable_mul hF
    rw [← MeasureTheory.integral_sub hi1 hi2, L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hGd.coeFn_toLp, hF.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, conj_trivial, Pi.sub_apply]; ring
  have hnG : ‖hGd.toLp _‖ = Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
      (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s))))) := by
    have hsq : ‖hGd.toLp _‖ ^ 2 = 2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
        (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s)))) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← gauss3_sub_sq_integral hs x₁ x₂]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hGd.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, Pi.sub_apply, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnF : ‖hF.toLp F‖ = Real.sqrt (∫ y : Point, (F y) ^ 2) := by
    have hsq : ‖hF.toLp F‖ ^ 2 = ∫ y : Point, (F y) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rwa [hI, hnG, hnF] at hinner

lemma gauss3_conv_integrableOn_Ioc {F : Point → ℝ} (hF : MemLp F 2 volume) (x : Point) :
    IntegrableOn (fun s : ℝ => ∫ y : Point, gauss3 s (x - y) * F y) (Set.Ioc (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ => ∫ y : Point, gauss3 s (x - y) * F y)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hprod : AEStronglyMeasurable (fun p : ℝ × Point => gauss3 p.1 (x - p.2) * F p.2)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
      have hm1 : Measurable (fun p : ℝ × Point => gauss3 p.1 (x - p.2)) := by
        unfold gauss3 gauss1
        refine Finset.measurable_prod _ fun i _ => ?_
        have hcoord : Measurable (fun p : ℝ × Point => (x - p.2).ofLp i) :=
          ((EuclideanSpace.proj i).continuous.comp (continuous_const.sub continuous_snd)).measurable
        fun_prop
      exact hm1.aestronglyMeasurable.mul
        (hF.aestronglyMeasurable.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd)
    exact hprod.integral_prod_right'
  refine (integrableOn_sqrt_gauss3_norm.mul_const (Real.sqrt (∫ y : Point, (F y) ^ 2))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact gauss3_cs_bound hs.1 x hF

lemma gaussRep_bound {W H : Point → ℝ} (hW : MemLp W 2 volume) (hH : MemLp H 2 volume) (x : Point) :
    |gaussRep W H x| ≤ gaussC * (Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2)) := by
  unfold gaussRep gaussC
  have h1 := gauss3_cs_bound zero_lt_one x hW
  have h2 : |∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x - y) * H y| ≤
      (∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3)) *
        Real.sqrt (∫ y : Point, (H y) ^ 2) := by
    calc |∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x - y) * H y|
        ≤ ∫ s in Set.Ioc (0 : ℝ) 1, |∫ y : Point, gauss3 s (x - y) * H y| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3) *
            Real.sqrt (∫ y : Point, (H y) ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on (gauss3_conv_integrableOn_Ioc hH x).abs
            (integrableOn_sqrt_gauss3_norm.mul_const _) measurableSet_Ioc fun s hs =>
              gauss3_cs_bound hs.1 x hH
      _ = (∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3)) *
            Real.sqrt (∫ y : Point, (H y) ^ 2) :=
          MeasureTheory.integral_mul_const _ _
  have hnn1 : 0 ≤ Real.sqrt (((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3) :=
    MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _
  have hnnW : 0 ≤ Real.sqrt (∫ y : Point, (W y) ^ 2) := Real.sqrt_nonneg _
  have hnnH : 0 ≤ Real.sqrt (∫ y : Point, (H y) ^ 2) := Real.sqrt_nonneg _
  calc |(∫ y : Point, gauss3 1 (x - y) * W y) - ∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x - y) * H y|
      ≤ |∫ y : Point, gauss3 1 (x - y) * W y| + |∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x - y) * H y| :=
        abs_sub _ _
    _ ≤ Real.sqrt (((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3) * Real.sqrt (∫ y : Point, (W y) ^ 2) +
          (∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3)) *
            Real.sqrt (∫ y : Point, (H y) ^ 2) := add_le_add h1 h2
    _ ≤ (Real.sqrt (((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3) +
          ∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3)) *
          (Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2)) := by
        nlinarith

lemma gaussRep_sub {W₁ W₂ H₁ H₂ : Point → ℝ} (hW₁ : MemLp W₁ 2 volume) (hW₂ : MemLp W₂ 2 volume)
    (hH₁ : MemLp H₁ 2 volume) (hH₂ : MemLp H₂ 2 volume) (x : Point) :
    gaussRep W₁ H₁ x - gaussRep W₂ H₂ x = gaussRep (W₁ - W₂) (H₁ - H₂) x := by
  unfold gaussRep
  have hW_eq : (∫ y : Point, gauss3 1 (x - y) * W₁ y) - (∫ y : Point, gauss3 1 (x - y) * W₂ y) =
      ∫ y : Point, gauss3 1 (x - y) * (W₁ - W₂) y := by
    have hi1 : Integrable (fun y : Point => gauss3 1 (x - y) * W₁ y) volume :=
      (gauss3_memLp zero_lt_one x).integrable_mul hW₁
    have hi2 : Integrable (fun y : Point => gauss3 1 (x - y) * W₂ y) volume :=
      (gauss3_memLp zero_lt_one x).integrable_mul hW₂
    rw [← MeasureTheory.integral_sub hi1 hi2]
    congr 1; ext y; simp [mul_sub]
  have hH_eq : (∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x - y) * H₁ y) -
      (∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x - y) * H₂ y) =
      ∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x - y) * (H₁ - H₂) y := by
    rw [← MeasureTheory.integral_sub (gauss3_conv_integrableOn_Ioc hH₁ x)
      (gauss3_conv_integrableOn_Ioc hH₂ x)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hi1 : Integrable (fun y : Point => gauss3 s (x - y) * H₁ y) volume :=
      (gauss3_memLp hs.1 x).integrable_mul hH₁
    have hi2 : Integrable (fun y : Point => gauss3 s (x - y) * H₂ y) volume :=
      (gauss3_memLp hs.1 x).integrable_mul hH₂
    rw [← MeasureTheory.integral_sub hi1 hi2]
    congr 1; ext y; simp [mul_sub]
  linarith

lemma gaussRep_modulus {W H : Point → ℝ} (hW : MemLp W 2 volume) (hH : MemLp H 2 volume) (x₁ x₂ : Point) :
    |gaussRep W H x₁ - gaussRep W H x₂| ≤
      gaussFullMod ‖x₁ - x₂‖ * (Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2)) := by
  unfold gaussRep gaussFullMod gaussModulus
  have h1 := gauss3_sub_cs_bound zero_lt_one x₁ x₂ hW
  have h1' : |(∫ y : Point, gauss3 1 (x₁ - y) * W y) - ∫ y : Point, gauss3 1 (x₂ - y) * W y| ≤
      Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3 * (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / 8)))) *
        Real.sqrt (∫ y : Point, (W y) ^ 2) := by
    simpa [mul_one] using h1
  have hmod_int : IntegrableOn (fun s : ℝ =>
      Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
        (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s)))))) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_sqrt_gauss3_norm.const_mul (Real.sqrt 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1_le : 1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s))) ≤ 1 := by
      linarith [Real.exp_pos (-(‖x₁ - x₂‖ ^ 2 / (8 * s)))]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) h1_le)
  have h2 : |(∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₁ - y) * H y) -
        (∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₂ - y) * H y)| ≤
      (∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
        (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s)))))) * Real.sqrt (∫ y : Point, (H y) ^ 2) := by
    rw [← MeasureTheory.integral_sub (gauss3_conv_integrableOn_Ioc hH x₁)
      (gauss3_conv_integrableOn_Ioc hH x₂)]
    calc |∫ s in Set.Ioc (0 : ℝ) 1, ((∫ y : Point, gauss3 s (x₁ - y) * H y) -
            ∫ y : Point, gauss3 s (x₂ - y) * H y)|
        ≤ ∫ s in Set.Ioc (0 : ℝ) 1, |(∫ y : Point, gauss3 s (x₁ - y) * H y) -
            ∫ y : Point, gauss3 s (x₂ - y) * H y| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
            (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s))))) * Real.sqrt (∫ y : Point, (H y) ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on
            ((gauss3_conv_integrableOn_Ioc hH x₁).sub (gauss3_conv_integrableOn_Ioc hH x₂)).abs
            (hmod_int.mul_const _) measurableSet_Ioc fun s hs => gauss3_sub_cs_bound hs.1 x₁ x₂ hH
      _ = _ := MeasureTheory.integral_mul_const _ _
  have hnn1 : 0 ≤ Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * 1))⁻¹) ^ 3 * (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / 8)))) :=
    Real.sqrt_nonneg _
  have hnn2 : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) 1, Real.sqrt (2 * ((Real.sqrt (8 * Real.pi * s))⁻¹) ^ 3 *
      (1 - Real.exp (-(‖x₁ - x₂‖ ^ 2 / (8 * s))))) :=
    MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _
  have hnnW : 0 ≤ Real.sqrt (∫ y : Point, (W y) ^ 2) := Real.sqrt_nonneg _
  have hnnH : 0 ≤ Real.sqrt (∫ y : Point, (H y) ^ 2) := Real.sqrt_nonneg _
  have hsp : ((∫ y : Point, gauss3 1 (x₁ - y) * W y) - ∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₁ - y) * H y) -
      ((∫ y : Point, gauss3 1 (x₂ - y) * W y) - ∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₂ - y) * H y) =
      ((∫ y : Point, gauss3 1 (x₁ - y) * W y) - ∫ y : Point, gauss3 1 (x₂ - y) * W y) -
      ((∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₁ - y) * H y) -
        ∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₂ - y) * H y) := by ring
  rw [hsp]
  calc |((∫ y : Point, gauss3 1 (x₁ - y) * W y) - ∫ y : Point, gauss3 1 (x₂ - y) * W y) -
        ((∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₁ - y) * H y) -
          ∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₂ - y) * H y)|
      ≤ |(∫ y : Point, gauss3 1 (x₁ - y) * W y) - ∫ y : Point, gauss3 1 (x₂ - y) * W y| +
        |(∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₁ - y) * H y) -
          ∫ s in Set.Ioc (0 : ℝ) 1, ∫ y : Point, gauss3 s (x₂ - y) * H y| := abs_sub _ _
    _ ≤ _ := by nlinarith [h1', h2]

lemma gaussRep_continuous {W H : Point → ℝ} (hW : MemLp W 2 volume) (hH : MemLp H 2 volume) :
    Continuous (gaussRep W H) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let M : ℝ := Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2) + 1
  have hM_pos : 0 < M := by
    have h1 := Real.sqrt_nonneg (∫ y : Point, (W y) ^ 2)
    have h2 := Real.sqrt_nonneg (∫ y : Point, (H y) ^ 2)
    dsimp only [M]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp tendsto_gaussFullMod_zero (ε / M) (by positivity)
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  rw [Real.dist_eq]
  have hmod_lt : gaussFullMod ‖x - x₀‖ < ε / M := by
    have hdist : dist ‖x - x₀‖ 0 < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), dist_eq_norm] using hx
    have := hδ hdist
    have hnn : 0 ≤ gaussFullMod ‖x - x₀‖ :=
      add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
  calc |gaussRep W H x - gaussRep W H x₀|
      ≤ gaussFullMod ‖x - x₀‖ * (Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2)) :=
        gaussRep_modulus hW hH x x₀
    _ ≤ gaussFullMod ‖x - x₀‖ * M := by
        refine mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) ?_
        exact add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hmod_lt hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

lemma gaussRep_ae_eq_of_weak_lap {W H : Point → ℝ} (hW : MemLp W 2 volume) (hH : MemLp H 2 volume)
    {R : ℝ} (hR : 0 ≤ R) (hW_supp : ∀ y : Point, R < ‖y‖ → W y = 0)
    (hwlap : ∀ ψ : Point → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y : Point, W y * lap3 ψ y) = ∫ y : Point, H y * ψ y) :
    gaussRep W H =ᵐ[volume] W := by
  have hmol_rep : ∀ n : ℕ, ∀ x : Point,
      mol ((n : ℝ) + 1)⁻¹ W x = gaussRep (mol ((n : ℝ) + 1)⁻¹ W) (mol ((n : ℝ) + 1)⁻¹ H) x := by
    intro n x
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    have hsupp_mol : HasCompactSupport (mol ε W) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point) (R + ε)) fun z hz => ?_
      by_contra hnot
      have hgt : R + ε < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      apply hz
      unfold mol
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : ‖y‖ < ε
      · have hzy : R < ‖z - y‖ := by
          have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
          linarith
        simp [hW_supp (z - y) hzy]
      · push Not at hy
        simp [molKernel_zero_of_norm_ge hε_pos hy]
    have h2 := mol_contDiff_two_and_lap hε_pos hW
    have hlap_eq : lap3 (mol ε W) = mol ε H := by
      ext z
      rw [h2.2 z, mol_eq_sub]
      let ψ : Point → ℝ := fun y => molKernel ε (z - y)
      have hψ_cd : ContDiff ℝ ∞ ψ := molKernel_contDiff.comp (contDiff_const.sub contDiff_id)
      have hψ_supp : HasCompactSupport ψ := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z ε) fun y hy => ?_
        by_contra hnot
        have hgt : ε < ‖z - y‖ := by
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hnot; exact hnot
        exact hy (molKernel_zero_of_norm_ge hε_pos hgt.le)
      have hL : (∫ y : Point, lap3 (molKernel ε) (z - y) * W y) = ∫ y : Point, W y * lap3 ψ y := by
        congr 1; ext y; rw [← lap3_sub_left molKernel_contDiff z y, mul_comm]
      have hR' : (∫ y : Point, molKernel ε (z - y) * H y) = ∫ y : Point, H y * ψ y := by
        congr 1; ext y; rw [mul_comm]
      rw [hL, hR']
      exact hwlap ψ hψ_cd hψ_supp
    have hftc := gauss3_ftc_rep h2.1 hsupp_mol x
    rw [hlap_eq] at hftc
    exact hftc
  have hball_ae : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Point) ((k : ℝ) + 1) →
      gaussRep W H x = W x := by
    intro k
    let B := Metric.ball (0 : Point) ((k : ℝ) + 1)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hB_vol : volume B < ⊤ := measure_ball_lt_top
    have hdiff_int : IntegrableOn (fun x : Point => (gaussRep W H x - W x) ^ 2) B := by
      haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB_vol⟩
      have hcont_mem : MemLp (gaussRep W H) 2 (volume.restrict B) := by
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Point) ((k : ℝ) + 1)).exists_bound_of_continuousOn
          (gaussRep_continuous hW hH).continuousOn
        refine MemLp.of_bound (gaussRep_continuous hW hH).aestronglyMeasurable (max M 0) ?_
        filter_upwards [ae_restrict_mem hB_meas] with x hx
        exact (hM x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
      exact (hcont_mem.sub (hW.restrict B)).integrable_sq
    let err : ℕ → ℝ := fun n =>
      gaussC * (Real.sqrt (∫ y : Point, (mol ((n : ℝ) + 1)⁻¹ W y - W y) ^ 2) +
        Real.sqrt (∫ y : Point, (mol ((n : ℝ) + 1)⁻¹ H y - H y) ^ 2))
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_mol_l2 hW)
      have h2 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_mol_l2 hH)
      simpa [err] using (h1.add h2).const_mul gaussC
    have hle_n : ∀ n : ℕ, ∫ x in B, (gaussRep W H x - W x) ^ 2 ≤
        2 * (volume B).toReal * (err n) ^ 2 + 2 * ∫ x : Point, (mol ((n : ℝ) + 1)⁻¹ W x - W x) ^ 2 := by
      intro n
      set ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε_pos : 0 < ε := by positivity
      have hpt : ∀ x : Point, (gaussRep W H x - W x) ^ 2 ≤
          2 * (err n) ^ 2 + 2 * (mol ε W x - W x) ^ 2 := by
        intro x
        have h1 : |mol ε W x - gaussRep W H x| ≤ err n := by
          rw [hmol_rep n x, gaussRep_sub (mol_memLp_and_norm_le hε_pos hW).1 hW
            (mol_memLp_and_norm_le hε_pos hH).1 hH x]
          exact gaussRep_bound ((mol_memLp_and_norm_le hε_pos hW).1.sub hW)
            ((mol_memLp_and_norm_le hε_pos hH).1.sub hH) x
        have h1sq : (gaussRep W H x - mol ε W x) ^ 2 ≤ (err n) ^ 2 := by
          rw [← sq_abs, abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hsp : gaussRep W H x - W x = (gaussRep W H x - mol ε W x) + (mol ε W x - W x) := by ring
        rw [hsp]
        nlinarith [sq_nonneg ((gaussRep W H x - mol ε W x) - (mol ε W x - W x))]
      have hint_mol : Integrable (fun x : Point => (mol ε W x - W x) ^ 2) volume :=
        ((mol_memLp_and_norm_le hε_pos hW).1.sub hW).integrable_sq
      have hint_c : Integrable (fun _ : Point => 2 * (err n) ^ 2) (volume.restrict B) :=
        integrableOn_const (C := 2 * (err n) ^ 2) (hs := hB_vol.ne)
      have hint_2mol : Integrable (fun x : Point => 2 * (mol ε W x - W x) ^ 2) (volume.restrict B) :=
        (hint_mol.const_mul 2).integrableOn
      have hint_rhs : IntegrableOn (fun x : Point => 2 * (err n) ^ 2 + 2 * (mol ε W x - W x) ^ 2) B :=
        hint_c.add hint_2mol
      calc ∫ x in B, (gaussRep W H x - W x) ^ 2
          ≤ ∫ x in B, (2 * (err n) ^ 2 + 2 * (mol ε W x - W x) ^ 2) :=
            MeasureTheory.setIntegral_mono_on hdiff_int hint_rhs hB_meas (fun x _ => hpt x)
        _ = (∫ _ in B, (2 * (err n) ^ 2 : ℝ)) + 2 * (∫ x in B, (mol ε W x - W x) ^ 2) := by
            rw [MeasureTheory.integral_add hint_c hint_2mol]
            congr 1
            exact MeasureTheory.integral_const_mul 2 (fun x : Point => (mol ε W x - W x) ^ 2)
        _ ≤ 2 * (volume B).toReal * (err n) ^ 2 + 2 * ∫ x : Point, (mol ε W x - W x) ^ 2 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
            have hle_full := MeasureTheory.setIntegral_le_integral (s := B) hint_mol
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            linarith
    have hlim0 : Tendsto (fun n : ℕ =>
        2 * (volume B).toReal * (err n) ^ 2 + 2 * ∫ x : Point, (mol ((n : ℝ) + 1)⁻¹ W x - W x) ^ 2)
        atTop (𝓝 0) := by
      have h1 := ((herr_lim.pow 2).const_mul (2 * (volume B).toReal))
      have h2 := (tendsto_mol_l2 hW).const_mul 2
      simpa using h1.add h2
    have hle0 : ∫ x in B, (gaussRep W H x - W x) ^ 2 ≤ 0 :=
      ge_of_tendsto hlim0 (Filter.Eventually.of_forall hle_n)
    have heq0 : ∫ x in B, (gaussRep W H x - W x) ^ 2 = 0 :=
      le_antisymm hle0 (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    have hae0 : ∀ᵐ x ∂volume.restrict B, (gaussRep W H x - W x) ^ 2 = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdiff_int).mp heq0
    rw [MeasureTheory.ae_restrict_iff' hB_meas] at hae0
    filter_upwards [hae0] with x hx hxB
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hx hxB))
  filter_upwards [ae_all_iff.mpr hball_ae] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact hx k (by rw [Metric.mem_ball, dist_zero_right]; linarith)

lemma lap3_mul {η ψ : Point → ℝ} (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) (y : Point) :
    lap3 (fun z : Point => η z * ψ z) y =
      η y * lap3 ψ y + 2 * ⟪gradient η y, gradient ψ y⟫_ℝ + lap3 η y * ψ y := by
  have h1 : ∀ i : Fin 3, ∀ z : Point,
      fderiv ℝ (fun w : Point => η w * ψ w) z (EuclideanSpace.single i 1) =
        fderiv ℝ η z (EuclideanSpace.single i 1) * ψ z + η z * fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
    intro i z
    have hd := (hη.differentiable (by simp) z).hasFDerivAt.mul (hψ.differentiable (by simp) z).hasFDerivAt
    change fderiv ℝ (η * ψ) z (EuclideanSpace.single i 1) = _
    rw [hd.fderiv]
    simp [add_comm, mul_comm]
  have h2 : ∀ i : Fin 3,
      fderiv ℝ (fun z : Point => fderiv ℝ (fun w : Point => η w * ψ w) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) =
      η y * fderiv ℝ (fun z : Point => fderiv ℝ ψ z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) +
        2 * (fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1)) +
        fderiv ℝ (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) * ψ y := by
    intro i
    let e := EuclideanSpace.single i (1 : ℝ)
    simp_rw [h1 i]
    have hηi_cd : ContDiff ℝ 1 (fun z : Point => fderiv ℝ η z e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
        (hη.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hψi_cd : ContDiff ℝ 1 (fun z : Point => fderiv ℝ ψ z e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
        (hψ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have ha := (hηi_cd.differentiable one_ne_zero y).hasFDerivAt.mul (hψ.differentiable (by simp) y).hasFDerivAt
    have hb := (hη.differentiable (by simp) y).hasFDerivAt.mul (hψi_cd.differentiable one_ne_zero y).hasFDerivAt
    have hab := ha.add hb
    change fderiv ℝ ((fun z => fderiv ℝ η z e) * ψ + η * (fun z => fderiv ℝ ψ z e)) y e = _
    rw [hab.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hinner : ⟪gradient η y, gradient ψ y⟫_ℝ =
      ∑ i : Fin 3, fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgi : ∀ (φ : Point → ℝ), (gradient φ y).ofLp i = fderiv ℝ φ y (EuclideanSpace.single i 1) := fun φ => by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Point) (y := fderiv ℝ φ y)
        (x := EuclideanSpace.single i (1 : ℝ))
      unfold gradient
      rw [real_inner_comm, EuclideanSpace.inner_single_left, conj_trivial, one_mul] at h
      exact h
    rw [star_trivial, hgi η, hgi ψ, mul_comm]
  unfold lap3
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, hinner]

lemma Top_cutoff_weak_lap {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    {η : Point → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) (hη_tsupp : tsupport η ⊆ D)
    (f : L2 D) (g : L2Vec D)
    (hwg : OMA.S_mo_279733.weakGradient D (Top hD t f) g)
    (hg_var : ∀ (v : L2 D) (h : Point → Point), OMA.S_mo_279733.weakGradient D v h →
      (1 / 2 : ℝ) * (∫ x in D, ⟪g x, h x⟫_ℝ) = ⟪ATop D t f, v⟫_ℝ)
    {ψ : Point → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ y : Point, Set.indicator D (fun z => η z * Top hD t f z) y * lap3 ψ y) =
    ∫ y : Point, Set.indicator D
      (fun z => -2 * η z * ATop D t f z + 2 * ⟪g z, gradient η z⟫_ℝ + Top hD t f z * lap3 η z) y * ψ y := by
  let u : L2 D := Top hD t f
  let a : L2 D := ATop D t f
  have hη_grad_cont : Continuous (gradient η) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Point).symm.continuous.comp
      ((hη_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by norm_num))
  have hη_lap_cont : Continuous (lap3 η) := by
    unfold lap3
    refine continuous_finset_sum _ fun i _ => ?_
    let e := EuclideanSpace.single i (1 : ℝ)
    have h1 : ContDiff ℝ 1 (fun z : Point => fderiv ℝ η z e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
        (hη_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    exact (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M₀, hM₀⟩ := hη_supp.exists_bound_of_continuous hη_cd.continuous
  obtain ⟨M₁, hM₁⟩ := (HasCompactSupport.of_support_subset_isCompact hη_supp fun y hy => by
    by_contra hnot
    have hev : η =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hfd0 : fderiv ℝ η y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    exact hy (by simp [gradient, hfd0])).exists_bound_of_continuous hη_grad_cont
  obtain ⟨M₂, hM₂⟩ := (HasCompactSupport.of_support_subset_isCompact hη_supp fun y hy => by
    by_contra hnot; apply hy; unfold lap3; refine Finset.sum_eq_zero fun i _ => ?_
    let e := EuclideanSpace.single i (1 : ℝ)
    have hev : (fun z : Point => fderiv ℝ η z e) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with z hz
      have hevz : η =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hz] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hfd0 : fderiv ℝ η z = 0 := hevz.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      rw [hfd0]; rfl
    have hfd0 : fderiv ℝ (fun z : Point => fderiv ℝ η z e) y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    rw [hfd0]; rfl).exists_bound_of_continuous hη_lap_cont
  have hH1_mem : MemLp (fun y : Point => -2 * η y * a y) 2 (dx D) := by
    refine ((Lp.memLp a).norm.const_mul (2 * max M₀ 0)).mono'
      ((continuous_const.mul hη_cd.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable a)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : |η y| ≤ max M₀ 0 := (hM₀ y).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (abs_nonneg _)
  have hH2_mem : MemLp (fun y : Point => 2 * ⟪g y, gradient η y⟫_ℝ) 2 (dx D) := by
    refine ((Lp.memLp g).norm.const_mul (2 * max M₁ 0)).mono'
      (aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable g).inner hη_grad_cont.aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : |⟪g y, gradient η y⟫_ℝ| ≤ ‖g y‖ * max M₁ 0 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hM₁ y).trans (le_max_left _ _)) (norm_nonneg _))
    linarith
  have hH3_mem : MemLp (fun y : Point => u y * lap3 η y) 2 (dx D) := by
    refine ((Lp.memLp u).norm.const_mul (max M₂ 0)).mono'
      ((Lp.aestronglyMeasurable u).mul hη_lap_cont.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM₂ y).trans (le_max_left _ _)) (abs_nonneg _)
  have hL : (∫ y : Point, Set.indicator D (fun z => η z * u z) y * lap3 ψ y) =
      ∫ y in D, u y * (η y * lap3 ψ y) := by
    rw [← MeasureTheory.integral_indicator hD.measurableSet]
    congr 1; ext y; by_cases hy : y ∈ D <;> simp [hy]; ring
  have hR : (∫ y : Point, Set.indicator D
        (fun z => -2 * η z * a z + 2 * ⟪g z, gradient η z⟫_ℝ + u z * lap3 η z) y * ψ y) =
      ∫ y in D, (-2 * η y * a y + 2 * ⟪g y, gradient η y⟫_ℝ + u y * lap3 η y) * ψ y := by
    rw [← MeasureTheory.integral_indicator hD.measurableSet]
    congr 1; ext y; by_cases hy : y ∈ D <;> simp [hy]
  rw [hL, hR]
  let φ : Point → ℝ := fun y => η y * ψ y
  have hφ_cd : ContDiff ℝ ∞ φ := hη_cd.mul hψ_cd
  have hφ_supp : HasCompactSupport φ := hη_supp.mul_right
  have hφ_tsupp : tsupport φ ⊆ D := (tsupport_mul_subset_left (f := η) (g := ψ)).trans hη_tsupp
  have hφ_mem : MemLp φ 2 (dx D) := (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp).restrict D
  have hgrad_φ_cont : Continuous (gradient φ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Point).symm.continuous.comp
      ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by norm_num))
  have hgrad_φ_supp : HasCompactSupport (gradient φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
    by_contra hnot
    have hev : φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hfd0 : fderiv ℝ φ y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    exact hy (by simp [gradient, hfd0])
  have hφ_wg : OMA.S_mo_279733.weakGradient D (hφ_mem.toLp φ) (gradient φ) := by
    refine ⟨(hgrad_φ_cont.memLp_of_hasCompactSupport hgrad_φ_supp).restrict D,
      fun ξ v hξ_cd hξ_supp hξ_tsupp => ?_⟩
    have hl : (∫ y in D, (hφ_mem.toLp φ) y * fderiv ℝ ξ y v) = ∫ y in D, φ y * fderiv ℝ ξ y v := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with y hy; rw [hy]
    rw [hl, ibp_contDiffOn hD ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn)
      hξ_cd hξ_supp hξ_tsupp v]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun hD.measurableSet fun y _ => ?_
    unfold gradient; rw [InnerProductSpace.toDual_symm_apply]
  have hvar_φ := hg_var (hφ_mem.toLp φ) (gradient φ) hφ_wg
  have hgi_eval : ∀ (ξ : Point → ℝ) (y : Point) (i : Fin 3),
      (gradient ξ y).ofLp i = fderiv ℝ ξ y (EuclideanSpace.single i 1) := fun ξ y i => by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Point) (y := fderiv ℝ ξ y)
      (x := EuclideanSpace.single i (1 : ℝ))
    unfold gradient
    rw [real_inner_comm, EuclideanSpace.inner_single_left, conj_trivial, one_mul] at h
    exact h
  have hterm_lap : (∫ y in D, u y * lap3 φ y) = -2 * ∫ y in D, a y * φ y := by
    have h1 : (∫ y in D, u y * lap3 φ y) = -(∫ y in D, ⟪g y, gradient φ y⟫_ℝ) := by
      have hsum : ∀ i : Fin 3,
          (∫ y in D, u y * fderiv ℝ (fun z : Point => fderiv ℝ φ z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single i 1)) =
          -(∫ y in D, ⟪g y, EuclideanSpace.single i 1⟫_ℝ * fderiv ℝ φ y (EuclideanSpace.single i 1)) := by
        intro i
        let e := EuclideanSpace.single i (1 : ℝ)
        let φi : Point → ℝ := fun z => fderiv ℝ φ z e
        have hφi_cd : ContDiff ℝ ∞ φi :=
          (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
            (hφ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
        have hφi_supp : HasCompactSupport φi := by
          refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz => ?_
          by_contra hnot
          have hev : φ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          have hfd0 : fderiv ℝ φ z = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
          exact hz (by dsimp only [φi]; rw [hfd0]; rfl)
        have hφi_tsupp : tsupport φi ⊆ D := by
          refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)).trans hφ_tsupp
          by_contra hnot
          have hev : φ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          have hfd0 : fderiv ℝ φ z = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
          exact hz (by dsimp only [φi]; rw [hfd0]; rfl)
        exact hwg.2 φi e hφi_cd hφi_supp hφi_tsupp
      have hint_l : ∀ i : Fin 3, IntegrableOn (fun y : Point =>
          u y * fderiv ℝ (fun z : Point => fderiv ℝ φ z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single i 1)) D := by
        intro i
        let e := EuclideanSpace.single i (1 : ℝ)
        have hcd : ContDiff ℝ ∞ (fun y : Point => fderiv ℝ (fun z : Point => fderiv ℝ φ z e) y e) :=
          (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
            (((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
              (hφ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).fderiv_right
                (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
        have hsupp : HasCompactSupport (fun y : Point => fderiv ℝ (fun z : Point => fderiv ℝ φ z e) y e) := by
          refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
          by_contra hnot
          have hev : (fun z : Point => fderiv ℝ φ z e) =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
            have hevz : φ =ᶠ[𝓝 z] 0 := by
              filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
              exact image_eq_zero_of_notMem_tsupport hw
            have hfd0 : fderiv ℝ φ z = 0 := hevz.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
            rw [hfd0]; rfl
          have hfd0 : fderiv ℝ (fun z : Point => fderiv ℝ φ z e) y = 0 :=
            hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
          exact hy (by dsimp only; rw [hfd0]; rfl)
        exact (Lp.memLp u).integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hsupp (p := 2)).restrict D)
      have hint_r : ∀ i : Fin 3, IntegrableOn (fun y : Point =>
          ⟪g y, EuclideanSpace.single i 1⟫_ℝ * fderiv ℝ φ y (EuclideanSpace.single i 1)) D := by
        intro i
        let e := EuclideanSpace.single i (1 : ℝ)
        have hcd : ContDiff ℝ ∞ (fun y : Point => fderiv ℝ φ y e) :=
          (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
            (hφ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
        have hsupp : HasCompactSupport (fun y : Point => fderiv ℝ φ y e) := by
          refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
          by_contra hnot
          have hev : φ =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hfd0 : fderiv ℝ φ y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
          exact hy (by dsimp only; rw [hfd0]; rfl)
        have hmg : MemLp (fun y : Point => ⟪g y, e⟫_ℝ) 2 (dx D) := by
          refine ((Lp.memLp g).norm.const_mul ‖e‖).mono'
            ((Lp.aestronglyMeasurable g).inner aestronglyMeasurable_const) ?_
          filter_upwards with y; rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm (g y) e
        exact hmg.integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hsupp (p := 2)).restrict D)
      have hinner_eq : ∀ y : Point, ⟪g y, gradient φ y⟫_ℝ =
          ∑ i : Fin 3, ⟪g y, EuclideanSpace.single i 1⟫_ℝ * fderiv ℝ φ y (EuclideanSpace.single i 1) := by
        intro y
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hgy : ⟪g y, EuclideanSpace.single i 1⟫_ℝ = (g y).ofLp i := by
          rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
        rw [star_trivial, hgi_eval φ y i, hgy, mul_comm]
      unfold lap3
      simp_rw [Finset.mul_sum, hinner_eq]
      rw [MeasureTheory.integral_finset_sum _ (fun i _ => hint_l i),
        MeasureTheory.integral_finset_sum _ (fun i _ => hint_r i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hsum i
    have h2 : ⟪a, hφ_mem.toLp φ⟫_ℝ = ∫ y in D, a y * φ y := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
    linarith [h1, h2, hvar_φ]
  have hterm_cross : (∫ y in D, u y * (2 * ⟪gradient η y, gradient ψ y⟫_ℝ)) =
      -2 * (∫ y in D, ⟪g y, gradient η y⟫_ℝ * ψ y) - 2 * (∫ y in D, u y * lap3 η y * ψ y) := by
    have hcross_i : ∀ i : Fin 3,
        (∫ y in D, u y * (fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1))) =
        -(∫ y in D, ⟪g y, EuclideanSpace.single i 1⟫_ℝ * (fderiv ℝ η y (EuclideanSpace.single i 1) * ψ y)) -
        ∫ y in D, u y * fderiv ℝ (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) * ψ y := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      let ξ : Point → ℝ := fun z => fderiv ℝ η z e * ψ z
      have hηi_cd : ContDiff ℝ ∞ (fun z : Point => fderiv ℝ η z e) :=
        (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
          (hη_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
      have hξ_cd : ContDiff ℝ ∞ ξ := hηi_cd.mul hψ_cd
      have hηi_tsupp : tsupport (fun z : Point => fderiv ℝ η z e) ⊆ D := by
        refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport η)).trans hη_tsupp
        by_contra hnot
        have hev : η =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd0 : fderiv ℝ η z = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        exact hz (by dsimp only; rw [hfd0]; rfl)
      have hξ_supp : HasCompactSupport ξ := hψ_supp.mul_left
      have hξ_tsupp : tsupport ξ ⊆ D := (tsupport_mul_subset_left (g := ψ)).trans hηi_tsupp
      have hwg_ξ := hwg.2 ξ e hξ_cd hξ_supp hξ_tsupp
      have hprod_fd : ∀ y : Point, fderiv ℝ ξ y e =
          fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y + fderiv ℝ η y e * fderiv ℝ ψ y e := fun y => by
        have hd := (hηi_cd.differentiable (by simp) y).hasFDerivAt.mul (hψ_cd.differentiable (by simp) y).hasFDerivAt
        change fderiv ℝ ((fun z => fderiv ℝ η z e) * ψ) y e = _
        rw [hd.fderiv]; simp [add_comm, mul_comm]
      have hintA : IntegrableOn (fun y : Point =>
          u y * (fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y)) D := by
        have hcd : ContDiff ℝ ∞ (fun y : Point => fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y) :=
          ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
            (hηi_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).mul hψ_cd
        exact (Lp.memLp u).integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hψ_supp.mul_left (p := 2)).restrict D)
      have hintB : IntegrableOn (fun y : Point => u y * (fderiv ℝ η y e * fderiv ℝ ψ y e)) D := by
        have hcd : ContDiff ℝ ∞ (fun y : Point => fderiv ℝ η y e * fderiv ℝ ψ y e) :=
          hηi_cd.mul ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
            (hψ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))))
        have hsupp : HasCompactSupport (fun y : Point => fderiv ℝ η y e * fderiv ℝ ψ y e) := by
          refine HasCompactSupport.of_support_subset_isCompact hη_supp fun y hy => ?_
          by_contra hnot
          have hev : η =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          have hfd0 : fderiv ℝ η y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
          exact hy (by dsimp only; rw [hfd0]; simp)
        exact (Lp.memLp u).integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hsupp (p := 2)).restrict D)
      have hrew : (∫ y in D, u y * fderiv ℝ ξ y e) =
          (∫ y in D, u y * (fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y)) +
          (∫ y in D, u y * (fderiv ℝ η y e * fderiv ℝ ψ y e)) := by
        rw [← MeasureTheory.integral_add hintA hintB]
        refine MeasureTheory.setIntegral_congr_fun hD.measurableSet fun y _ => ?_
        rw [hprod_fd y]; ring
      have hmul_assoc : (∫ y in D, u y * (fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y)) =
          ∫ y in D, u y * fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y := by
        congr 1; ext y; ring
      linarith [hwg_ξ, hrew, hmul_assoc]
    have hgrad_inner : ∀ y : Point, ⟪gradient η y, gradient ψ y⟫_ℝ =
        ∑ i : Fin 3, fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1) := by
      intro y
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_trivial, hgi_eval η y i, hgi_eval ψ y i, mul_comm]
    have hg_inner : ∀ y : Point, ⟪g y, gradient η y⟫_ℝ * ψ y =
        ∑ i : Fin 3, ⟪g y, EuclideanSpace.single i 1⟫_ℝ * (fderiv ℝ η y (EuclideanSpace.single i 1) * ψ y) := by
      intro y
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgy : ⟪g y, EuclideanSpace.single i 1⟫_ℝ = (g y).ofLp i := by
        rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      rw [star_trivial, hgi_eval η y i, hgy]; ring
    have hint1 : ∀ i : Fin 3, IntegrableOn (fun y : Point =>
        u y * (fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1))) D := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      have hcd : ContDiff ℝ ∞ (fun y : Point => fderiv ℝ η y e * fderiv ℝ ψ y e) :=
        ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
          (hη_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).mul
          ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
            (hψ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))))
      have hsupp : HasCompactSupport (fun y : Point => fderiv ℝ η y e * fderiv ℝ ψ y e) := by
        refine HasCompactSupport.of_support_subset_isCompact hη_supp fun y hy => ?_
        by_contra hnot
        have hev : η =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd0 : fderiv ℝ η y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        exact hy (by dsimp only; rw [hfd0]; simp)
      exact (Lp.memLp u).integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hsupp (p := 2)).restrict D)
    have hint2 : ∀ i : Fin 3, IntegrableOn (fun y : Point =>
        ⟪g y, EuclideanSpace.single i 1⟫_ℝ * (fderiv ℝ η y (EuclideanSpace.single i 1) * ψ y)) D := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      have hcd : ContDiff ℝ ∞ (fun y : Point => fderiv ℝ η y e * ψ y) :=
        ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
          (hη_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).mul hψ_cd
      have hmg : MemLp (fun y : Point => ⟪g y, e⟫_ℝ) 2 (dx D) := by
        refine ((Lp.memLp g).norm.const_mul ‖e‖).mono'
          ((Lp.aestronglyMeasurable g).inner aestronglyMeasurable_const) ?_
        filter_upwards with y; rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm (g y) e
      exact hmg.integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hψ_supp.mul_left (p := 2)).restrict D)
    have hint3 : ∀ i : Fin 3, IntegrableOn (fun y : Point =>
        u y * fderiv ℝ (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) * ψ y) D := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      have hcd : ContDiff ℝ ∞ (fun y : Point =>
          fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y) :=
        ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
          (((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
            (hη_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).fderiv_right
              (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).mul hψ_cd
      have hmul : (fun y : Point => u y * fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y) =
          fun y => u y * (fderiv ℝ (fun z : Point => fderiv ℝ η z e) y e * ψ y) := by ext y; ring
      rw [hmul]
      exact (Lp.memLp u).integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hψ_supp.mul_left (p := 2)).restrict D)
    have hLHS_rew : (∫ y in D, u y * (2 * ⟪gradient η y, gradient ψ y⟫_ℝ)) =
        2 * ∑ i : Fin 3, ∫ y in D, u y *
          (fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1)) := by
      have h1 : (fun y : Point => u y * (2 * ⟪gradient η y, gradient ψ y⟫_ℝ)) =
          fun y => 2 * ∑ i : Fin 3, u y *
            (fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1)) := by
        ext y; rw [hgrad_inner y, ← Finset.mul_sum]; ring
      rw [h1, MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum _ (fun i _ => hint1 i)]
    have hRHS1 : (∫ y in D, ⟪g y, gradient η y⟫_ℝ * ψ y) =
        ∑ i : Fin 3, ∫ y in D, ⟪g y, EuclideanSpace.single i 1⟫_ℝ *
          (fderiv ℝ η y (EuclideanSpace.single i 1) * ψ y) := by
      simp_rw [hg_inner]
      exact MeasureTheory.integral_finset_sum _ (fun i _ => hint2 i)
    have hRHS2 : (∫ y in D, u y * lap3 η y * ψ y) =
        ∑ i : Fin 3, ∫ y in D, u y *
          fderiv ℝ (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single i 1) * ψ y := by
      have h1 : (fun y : Point => u y * lap3 η y * ψ y) =
          fun y => ∑ i : Fin 3, u y *
            fderiv ℝ (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) y
              (EuclideanSpace.single i 1) * ψ y := by
        ext y; unfold lap3; rw [Finset.mul_sum, Finset.sum_mul]
      rw [h1]
      exact MeasureTheory.integral_finset_sum _ (fun i _ => hint3 i)
    rw [hLHS_rew, hRHS1, hRHS2]
    have hsum_eq : (∑ i : Fin 3, ∫ y in D, u y *
          (fderiv ℝ η y (EuclideanSpace.single i 1) * fderiv ℝ ψ y (EuclideanSpace.single i 1))) =
        -(∑ i : Fin 3, ∫ y in D, ⟪g y, EuclideanSpace.single i 1⟫_ℝ *
          (fderiv ℝ η y (EuclideanSpace.single i 1) * ψ y)) -
        ∑ i : Fin 3, ∫ y in D, u y *
          fderiv ℝ (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single i 1) * ψ y := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hcross_i i
    linarith
  have hint_uηψ : IntegrableOn (fun y : Point => u y * (η y * lap3 ψ y)) D := by
    have hcd : ContDiff ℝ ∞ (fun y : Point => η y * lap3 ψ y) := by
      refine hη_cd.mul ?_
      unfold lap3
      refine ContDiff.sum fun i _ => ?_
      let e := EuclideanSpace.single i (1 : ℝ)
      exact (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
        (((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
          (hψ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).fderiv_right
            (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
    exact (Lp.memLp u).integrable_mul ((hcd.continuous.memLp_of_hasCompactSupport hη_supp.mul_right (p := 2)).restrict D)
  have hint_cross : IntegrableOn (fun y : Point => u y * (2 * ⟪gradient η y, gradient ψ y⟫_ℝ)) D := by
    have hgrad_ψ_cont : Continuous (gradient ψ) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ Point).symm.continuous.comp
        ((hψ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by norm_num))
    have hsupp : HasCompactSupport (fun y : Point => 2 * ⟪gradient η y, gradient ψ y⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact hη_supp fun y hy => ?_
      by_contra hnot
      have hev : η =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hfd0 : fderiv ℝ η y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      exact hy (by simp [gradient, hfd0])
    exact (Lp.memLp u).integrable_mul
      (((continuous_const.mul (hη_grad_cont.inner hgrad_ψ_cont)).memLp_of_hasCompactSupport hsupp (p := 2)).restrict D)
  have hint_lapη : IntegrableOn (fun y : Point => u y * (lap3 η y * ψ y)) D :=
    (Lp.memLp u).integrable_mul
      (((hη_lap_cont.mul hψ_cd.continuous).memLp_of_hasCompactSupport hψ_supp.mul_left (p := 2)).restrict D)
  have hsplit : (∫ y in D, u y * lap3 φ y) =
      (∫ y in D, u y * (η y * lap3 ψ y)) +
      (∫ y in D, u y * (2 * ⟪gradient η y, gradient ψ y⟫_ℝ)) +
      (∫ y in D, u y * (lap3 η y * ψ y)) := by
    have hint12 : IntegrableOn (fun y : Point => u y * (η y * lap3 ψ y) + u y * (2 * ⟪gradient η y, gradient ψ y⟫_ℝ)) D :=
      hint_uηψ.add hint_cross
    rw [← MeasureTheory.integral_add hint_uηψ hint_cross, ← MeasureTheory.integral_add hint12 hint_lapη]
    refine MeasureTheory.setIntegral_congr_fun hD.measurableSet fun y _ => ?_
    rw [lap3_mul hη_cd hψ_cd y]; ring
  have hR_split : (∫ y in D, (-2 * η y * a y + 2 * ⟪g y, gradient η y⟫_ℝ + u y * lap3 η y) * ψ y) =
      -2 * (∫ y in D, a y * φ y) + 2 * (∫ y in D, ⟪g y, gradient η y⟫_ℝ * ψ y) +
      (∫ y in D, u y * lap3 η y * ψ y) := by
    have hψ_mem : MemLp ψ 2 (dx D) := (hψ_cd.continuous.memLp_of_hasCompactSupport hψ_supp).restrict D
    have h1 : IntegrableOn (fun y : Point => (-2 * η y * a y) * ψ y) D := hH1_mem.integrable_mul hψ_mem
    have h2 : IntegrableOn (fun y : Point => (2 * ⟪g y, gradient η y⟫_ℝ) * ψ y) D := hH2_mem.integrable_mul hψ_mem
    have h3 : IntegrableOn (fun y : Point => (u y * lap3 η y) * ψ y) D := hH3_mem.integrable_mul hψ_mem
    have h12 : IntegrableOn (fun y : Point => (-2 * η y * a y) * ψ y + (2 * ⟪g y, gradient η y⟫_ℝ) * ψ y) D :=
      h1.add h2
    have heq1 : (fun y : Point => (-2 * η y * a y + 2 * ⟪g y, gradient η y⟫_ℝ + u y * lap3 η y) * ψ y) =
        fun y => ((-2 * η y * a y) * ψ y + (2 * ⟪g y, gradient η y⟫_ℝ) * ψ y) + (u y * lap3 η y) * ψ y := by
      ext y; ring
    rw [heq1, MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2]
    have ha1 : (∫ y in D, (-2 * η y * a y) * ψ y) = -2 * ∫ y in D, a y * φ y := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext y; simp [φ]; ring
    have ha2 : (∫ y in D, (2 * ⟪g y, gradient η y⟫_ℝ) * ψ y) = 2 * ∫ y in D, ⟪g y, gradient η y⟫_ℝ * ψ y := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext y; ring
    rw [ha1, ha2]
  have hassoc : (∫ y in D, u y * (lap3 η y * ψ y)) = ∫ y in D, u y * lap3 η y * ψ y := by
    congr 1; ext y; ring
  linarith [hterm_lap, hterm_cross, hsplit, hR_split, hassoc]

lemma Top_local_continuous_rep {D : Set Point} (hD : IsOpen D) {x₀ : Point} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall x₀ (2 * r) ⊆ D) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2 D, ∃ F : Point → ℝ,
      Continuous F ∧
      (∀ᵐ x ∂volume, x ∈ Metric.ball x₀ r → F x = (Top hD t f) x) ∧
      (∀ x : Point, |F x| ≤ C * ‖f‖) ∧
      (∀ x₁ x₂ : Point, |F x₁ - F x₂| ≤ C * gaussFullMod ‖x₁ - x₂‖ * ‖f‖) := by
  let b : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  let η : Point → ℝ := b
  have hη_cd : ContDiff ℝ ∞ η := b.contDiff
  have hη_supp : HasCompactSupport η := b.hasCompactSupport
  have hη_tsupp : tsupport η ⊆ D := by
    refine (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall).trans hsub
    by_contra hnot
    have hgt : 2 * r < dist y x₀ := by simpa [Metric.mem_closedBall] using hnot
    exact hy (b.zero_of_le_dist (by simpa [b] using hgt.le))
  have hη_one : ∀ y ∈ Metric.ball x₀ r, η y = 1 := fun y hy =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hη_grad_cont : Continuous (gradient η) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Point).symm.continuous.comp
      ((hη_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv (by norm_num))
  have hη_lap_cont : Continuous (lap3 η) := by
    unfold lap3
    refine continuous_finset_sum _ fun i _ => ?_
    let e := EuclideanSpace.single i (1 : ℝ)
    have h1 : ContDiff ℝ 1 (fun z : Point => fderiv ℝ η z e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
        (hη_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    exact (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn hη_cd.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn hη_grad_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn hη_lap_cont.continuousOn
  let M : ℝ := max (max M₀ M₁) (max M₂ 1)
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ max M₂ 1 := le_max_right _ _
    have : max M₂ 1 ≤ M := le_max_right _ _
    linarith
  have hη_le : ∀ y : Point, |η y| ≤ M := fun y => by
    by_cases hy : y ∈ Metric.closedBall x₀ (2 * r)
    · have h := hM₀ y hy; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hgt : 2 * r < dist y x₀ := by simpa [Metric.mem_closedBall] using hy
      rw [show η y = 0 from b.zero_of_le_dist (by simpa [b] using hgt.le), abs_zero]; exact hM_pos.le
  have hgrad_le : ∀ y : Point, ‖gradient η y‖ ≤ M := fun y => by
    by_cases hy : y ∈ Metric.closedBall x₀ (2 * r)
    · exact (hM₁ y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hgt : 2 * r < dist y x₀ := by simpa [Metric.mem_closedBall] using hy
      have hev : η =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hgt] with z hz
        exact b.zero_of_le_dist (by simpa [b] using (le_of_lt hz))
      have hfd0 : fderiv ℝ η y = 0 := hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      simp [gradient, hfd0, hM_pos.le]
  have hlap_le : ∀ y : Point, |lap3 η y| ≤ M := fun y => by
    by_cases hy : y ∈ Metric.closedBall x₀ (2 * r)
    · have h := hM₂ y hy; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hgt : 2 * r < dist y x₀ := by simpa [Metric.mem_closedBall] using hy
      have hlap0 : lap3 η y = 0 := by
        unfold lap3
        refine Finset.sum_eq_zero fun i _ => ?_
        have hev1 : (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hgt] with z hz
          have hevz : η =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hz] with w hw
            exact b.zero_of_le_dist (by simpa [b] using (le_of_lt hw))
          have hfd0 : fderiv ℝ η z = 0 := hevz.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
          rw [hfd0]; rfl
        have hfd0 : fderiv ℝ (fun z : Point => fderiv ℝ η z (EuclideanSpace.single i 1)) y = 0 :=
          hev1.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        rw [hfd0]; rfl
      rw [hlap0, abs_zero]; exact hM_pos.le
  let K : ℝ := M * (2 + 2 * t⁻¹ + 2 * Real.sqrt (2 / t))
  have hK_pos : 0 < K := mul_pos hM_pos (by positivity)
  have hC_pos : 0 < (gaussC + 1) * K := mul_pos (by linarith [gaussC_nonneg]) hK_pos
  refine ⟨(gaussC + 1) * K, hC_pos, fun f => ?_⟩
  obtain ⟨g, hwg, hg_bd, hg_var⟩ := Top_weakGradient_and_bound hD ht f
  let u : L2 D := Top hD t f
  let a : L2 D := ATop D t f
  let W : Point → ℝ := Set.indicator D (fun y => η y * u y)
  let H : Point → ℝ := Set.indicator D (fun y => -2 * η y * a y + 2 * ⟪g y, gradient η y⟫_ℝ + u y * lap3 η y)
  have hW_mem : MemLp W 2 volume := by
    rw [memLp_indicator_iff_restrict hD.measurableSet]
    refine ((Lp.memLp u).norm.const_mul M).mono'
      (hη_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hη_le y) (abs_nonneg _)
  have hH1_mem : MemLp (fun y : Point => -2 * η y * a y) 2 (dx D) := by
    refine ((Lp.memLp a).norm.const_mul (2 * M)).mono'
      ((continuous_const.mul hη_cd.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable a)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left (hη_le y) (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hH2_mem : MemLp (fun y : Point => 2 * ⟪g y, gradient η y⟫_ℝ) 2 (dx D) := by
    refine ((Lp.memLp g).norm.const_mul (2 * M)).mono'
      (aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable g).inner hη_grad_cont.aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : |⟪g y, gradient η y⟫_ℝ| ≤ ‖g y‖ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgrad_le y) (norm_nonneg _))
    linarith
  have hH3_mem : MemLp (fun y : Point => u y * lap3 η y) 2 (dx D) := by
    refine ((Lp.memLp u).norm.const_mul M).mono'
      ((Lp.aestronglyMeasurable u).mul hη_lap_cont.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hlap_le y) (abs_nonneg _)
  have hH_mem : MemLp H 2 volume := by
    rw [memLp_indicator_iff_restrict hD.measurableSet]
    exact (hH1_mem.add hH2_mem).add hH3_mem
  have hwlap : ∀ ψ : Point → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y : Point, W y * lap3 ψ y) = ∫ y : Point, H y * ψ y :=
    fun ψ hψ_cd hψ_supp => Top_cutoff_weak_lap hD ht hη_cd hη_supp hη_tsupp f g hwg hg_var hψ_cd hψ_supp
  have hnorm_WH : Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2) ≤ K * ‖f‖ := by
    have hW_norm : Real.sqrt (∫ y : Point, (W y) ^ 2) ≤ M * ‖f‖ := by
      have hu_norm : ‖u‖ ≤ ‖f‖ := by
        calc ‖Top hD t f‖ ≤ ‖Top hD t‖ * ‖f‖ := (Top hD t).le_opNorm f
          _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (Top_norm_le hD t) (norm_nonneg _)
          _ = ‖f‖ := one_mul _
      have hsq : ∫ y : Point, (W y) ^ 2 ≤ (M * ‖f‖) ^ 2 := by
        have h1 : ∫ y : Point, (W y) ^ 2 = ∫ y in D, (η y * u y) ^ 2 := by
          rw [← MeasureTheory.integral_indicator hD.measurableSet]
          congr 1; ext y; by_cases hy : y ∈ D <;> simp [W, hy]
        have hu_sq : ∫ y in D, (u y) ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; ext y; rw [RCLike.inner_apply, conj_trivial, sq]
        rw [h1]
        calc ∫ y in D, (η y * u y) ^ 2
            ≤ ∫ y in D, M ^ 2 * (u y) ^ 2 := by
              refine MeasureTheory.setIntegral_mono_on (hW_mem.integrable_sq.integrableOn.congr_fun
                (fun y hy => by simp [W, hy]) hD.measurableSet)
                ((Lp.memLp u).integrable_sq.const_mul (M ^ 2)) hD.measurableSet fun y _ => ?_
              rw [mul_pow, ← sq_abs (η y)]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hη_le y) 2) (sq_nonneg _)
          _ = M ^ 2 * ‖u‖ ^ 2 := by rw [MeasureTheory.integral_const_mul, hu_sq]
          _ ≤ M ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2) (sq_nonneg _)
          _ = (M * ‖f‖) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (mul_nonneg hM_pos.le (norm_nonneg _))])
    have hH_norm : Real.sqrt (∫ y : Point, (H y) ^ 2) ≤ (2 * M * t⁻¹ + 2 * M * Real.sqrt (2 / t) + M) * ‖f‖ := by
      have hL2_eq : Real.sqrt (∫ y : Point, (H y) ^ 2) = ‖(hH1_mem.add hH2_mem |>.add hH3_mem).toLp _‖ := by
        have hsq : ‖(hH1_mem.add hH2_mem |>.add hH3_mem).toLp _‖ ^ 2 = ∫ y : Point, (H y) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : (∫ y in D, inner ℝ (((hH1_mem.add hH2_mem |>.add hH3_mem).toLp _) y)
              (((hH1_mem.add hH2_mem |>.add hH3_mem).toLp _) y)) =
              ∫ y in D, (-2 * η y * a y + 2 * ⟪g y, gradient η y⟫_ℝ + u y * lap3 η y) ^ 2 := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [(hH1_mem.add hH2_mem |>.add hH3_mem).coeFn_toLp] with y hy
            rw [hy, RCLike.inner_apply, conj_trivial, Pi.add_apply, Pi.add_apply, sq]
          rw [hcongr, ← MeasureTheory.integral_indicator hD.measurableSet]
          congr 1; ext y; by_cases hy : y ∈ D <;> simp [H, hy]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have htri : ‖(hH1_mem.add hH2_mem |>.add hH3_mem).toLp _‖ ≤
          ‖hH1_mem.toLp _‖ + ‖hH2_mem.toLp _‖ + ‖hH3_mem.toLp _‖ := by
        have heq : (hH1_mem.add hH2_mem |>.add hH3_mem).toLp _ =
            (hH1_mem.toLp _ + hH2_mem.toLp _) + hH3_mem.toLp _ := by
          rw [MemLp.toLp_add (hH1_mem.add hH2_mem) hH3_mem, MemLp.toLp_add hH1_mem hH2_mem]
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hb1 : ‖hH1_mem.toLp _‖ ≤ 2 * M * t⁻¹ * ‖f‖ := by
        have ha_norm : ‖a‖ ≤ t⁻¹ * ‖f‖ := norm_ATop_le hD ht f
        have hsq : ‖hH1_mem.toLp _‖ ^ 2 ≤ (2 * M * t⁻¹ * ‖f‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : (∫ y in D, inner ℝ ((hH1_mem.toLp _) y) ((hH1_mem.toLp _) y)) =
              ∫ y in D, (-2 * η y * a y) ^ 2 := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [hH1_mem.coeFn_toLp] with y hy; rw [hy, RCLike.inner_apply, conj_trivial, sq]
          have ha_sq : ∫ y in D, (a y) ^ 2 = ‖a‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            congr 1; ext y; rw [RCLike.inner_apply, conj_trivial, sq]
          rw [hcongr]
          calc ∫ y in D, (-2 * η y * a y) ^ 2
              ≤ ∫ y in D, (2 * M) ^ 2 * (a y) ^ 2 := by
                refine MeasureTheory.setIntegral_mono_on hH1_mem.integrable_sq
                  ((Lp.memLp a).integrable_sq.const_mul _) hD.measurableSet fun y _ => ?_
                have : (-2 * η y * a y) ^ 2 = (2 * |η y|) ^ 2 * (a y) ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
                rw [this]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) (by linarith [hη_le y]) 2) (sq_nonneg _)
            _ = (2 * M) ^ 2 * ‖a‖ ^ 2 := by rw [MeasureTheory.integral_const_mul, ha_sq]
            _ ≤ (2 * M) ^ 2 * (t⁻¹ * ‖f‖) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha_norm 2) (sq_nonneg _)
            _ = (2 * M * t⁻¹ * ‖f‖) ^ 2 := by ring
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
      have hb2 : ‖hH2_mem.toLp _‖ ≤ 2 * M * Real.sqrt (2 / t) * ‖f‖ := by
        have hsq : ‖hH2_mem.toLp _‖ ^ 2 ≤ (2 * M * Real.sqrt (2 / t) * ‖f‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : (∫ y in D, inner ℝ ((hH2_mem.toLp _) y) ((hH2_mem.toLp _) y)) =
              ∫ y in D, (2 * ⟪g y, gradient η y⟫_ℝ) ^ 2 := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [hH2_mem.coeFn_toLp] with y hy; rw [hy, RCLike.inner_apply, conj_trivial, sq]
          have hg_sq : ∫ y in D, ‖g y‖ ^ 2 = ‖g‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            congr 1; ext y; exact real_inner_self_eq_norm_sq (g y) |>.symm
          rw [hcongr]
          calc ∫ y in D, (2 * ⟪g y, gradient η y⟫_ℝ) ^ 2
              ≤ ∫ y in D, (2 * M) ^ 2 * ‖g y‖ ^ 2 := by
                refine MeasureTheory.setIntegral_mono_on hH2_mem.integrable_sq
                  ((Lp.memLp g).norm.integrable_sq.const_mul _) hD.measurableSet fun y _ => ?_
                have hcs : |2 * ⟪g y, gradient η y⟫_ℝ| ≤ (2 * M) * ‖g y‖ := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  have := (abs_real_inner_le_norm (g y) (gradient η y)).trans
                    (mul_le_mul_of_nonneg_left (hgrad_le y) (norm_nonneg _))
                  linarith
                rw [← sq_abs (2 * ⟪g y, gradient η y⟫_ℝ), ← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
            _ = (2 * M) ^ 2 * ‖g‖ ^ 2 := by rw [MeasureTheory.integral_const_mul, hg_sq]
            _ ≤ (2 * M) ^ 2 * ((2 / t) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hg_bd (sq_nonneg _)
            _ = (2 * M * Real.sqrt (2 / t) * ‖f‖) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
      have hb3 : ‖hH3_mem.toLp _‖ ≤ M * ‖f‖ := by
        have hu_norm : ‖u‖ ≤ ‖f‖ := by
          calc ‖Top hD t f‖ ≤ ‖Top hD t‖ * ‖f‖ := (Top hD t).le_opNorm f
            _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (Top_norm_le hD t) (norm_nonneg _)
            _ = ‖f‖ := one_mul _
        have hsq : ‖hH3_mem.toLp _‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : (∫ y in D, inner ℝ ((hH3_mem.toLp _) y) ((hH3_mem.toLp _) y)) =
              ∫ y in D, (u y * lap3 η y) ^ 2 := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [hH3_mem.coeFn_toLp] with y hy; rw [hy, RCLike.inner_apply, conj_trivial, sq]
          have hu_sq : ∫ y in D, (u y) ^ 2 = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            congr 1; ext y; rw [RCLike.inner_apply, conj_trivial, sq]
          rw [hcongr]
          calc ∫ y in D, (u y * lap3 η y) ^ 2
              ≤ ∫ y in D, M ^ 2 * (u y) ^ 2 := by
                refine MeasureTheory.setIntegral_mono_on hH3_mem.integrable_sq
                  ((Lp.memLp u).integrable_sq.const_mul _) hD.measurableSet fun y _ => ?_
                rw [mul_pow, ← sq_abs (lap3 η y), mul_comm ((u y) ^ 2)]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hlap_le y) 2) (sq_nonneg _)
            _ = M ^ 2 * ‖u‖ ^ 2 := by rw [MeasureTheory.integral_const_mul, hu_sq]
            _ ≤ M ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2) (sq_nonneg _)
            _ = (M * ‖f‖) ^ 2 := by ring
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
      rw [hL2_eq]
      linarith
    dsimp only [K]
    linarith
  have hW_supp : ∀ y : Point, (‖x₀‖ + 2 * r) < ‖y‖ → W y = 0 := fun y hy => by
    have hgt : 2 * r < dist y x₀ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (y - x₀) x₀
      rw [dist_eq_norm]; linarith
    have hη0 : η y = 0 := b.zero_of_le_dist (by simpa [b] using hgt.le)
    by_cases hyD : y ∈ D <;> simp [W, hyD, hη0]
  have hae_rep := gaussRep_ae_eq_of_weak_lap hW_mem hH_mem (by positivity) hW_supp hwlap
  refine ⟨gaussRep W H, gaussRep_continuous hW_mem hH_mem, ?_, ?_, ?_⟩
  · filter_upwards [hae_rep] with x hx hxB
    have hxD : x ∈ D := hsub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxB))
    rw [hx]
    dsimp only [W]
    rw [Set.indicator_of_mem hxD, hη_one x hxB, one_mul]
  · intro x
    calc |gaussRep W H x|
        ≤ gaussC * (Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2)) :=
          gaussRep_bound hW_mem hH_mem x
      _ ≤ gaussC * (K * ‖f‖) := mul_le_mul_of_nonneg_left hnorm_WH gaussC_nonneg
      _ ≤ (gaussC + 1) * K * ‖f‖ := by nlinarith [norm_nonneg f, hK_pos]
  · intro x₁ x₂
    have hmod_nn : 0 ≤ gaussFullMod ‖x₁ - x₂‖ :=
      add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _)
    calc |gaussRep W H x₁ - gaussRep W H x₂|
        ≤ gaussFullMod ‖x₁ - x₂‖ * (Real.sqrt (∫ y : Point, (W y) ^ 2) + Real.sqrt (∫ y : Point, (H y) ^ 2)) :=
          gaussRep_modulus hW_mem hH_mem x₁ x₂
      _ ≤ gaussFullMod ‖x₁ - x₂‖ * (K * ‖f‖) := mul_le_mul_of_nonneg_left hnorm_WH hmod_nn
      _ ≤ (gaussC + 1) * K * gaussFullMod ‖x₁ - x₂‖ * ‖f‖ := by
          have h1 : 1 ≤ gaussC + 1 := by linarith [gaussC_nonneg]
          nlinarith [mul_nonneg hK_pos.le (mul_nonneg hmod_nn (norm_nonneg f))]

lemma eq_on_open_of_ae_eq {U : Set Point} (hU : IsOpen U) {F₁ F₂ : Point → ℝ}
    (hF₁ : ContinuousOn F₁ U) (hF₂ : ContinuousOn F₂ U)
    (hae : ∀ᵐ x ∂volume, x ∈ U → F₁ x = F₂ x) :
    ∀ x ∈ U, F₁ x = F₂ x := by
  intro x hx
  by_contra hne
  have hopen : IsOpen {y ∈ U | F₁ y ≠ F₂ y} := by
    have hcont : ContinuousOn (fun y => F₁ y - F₂ y) U := hF₁.sub hF₂
    have h1 := hcont.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℝ)))
    convert h1 using 1
    ext y; simp [sub_ne_zero]
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, hne⟩
  have hvol_pos : 0 < volume (Metric.ball x r) := by
    rw [volume_ball_point x hr.le]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr 3)).ne'
      (ENNReal.ofReal_pos.mpr ballConst_pos).ne'
  have hzero : volume {y : Point | y ∈ Metric.ball x r ∧ ¬ (y ∈ U → F₁ y = F₂ y)} = 0 := by
    refine measure_mono_null (fun y hy => hy.2) ?_
    exact hae
  have hsub_null : Metric.ball x r ⊆ {y : Point | y ∈ Metric.ball x r ∧ ¬ (y ∈ U → F₁ y = F₂ y)} := by
    intro y hy
    have hmem := hsub hy
    exact ⟨hy, fun h => hmem.2 (h hmem.1)⟩
  have hvol0 : volume (Metric.ball x r) = 0 := measure_mono_null hsub_null hzero
  exact hvol_pos.ne' hvol0

lemma Top_global_continuous_rep {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) :
    ∃ E : Point → L2 D →L[ℝ] ℝ,
      ContinuousOn E D ∧
      ∀ f : L2 D, (∀ᵐ x ∂dx D, E x f = (Top hD t f) x) ∧
        ContinuousOn (fun x => E x f) D := by
  classical
  have hloc : ∀ x : D, ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧ Metric.ball x.1 r ⊆ D ∧
      ∀ f : L2 D, ∃ F : Point → ℝ, Continuous F ∧
        (∀ᵐ y ∂volume, y ∈ Metric.ball x.1 r → F y = (Top hD t f) y) ∧
        (∀ y : Point, |F y| ≤ C * ‖f‖) ∧
        (∀ y₁ y₂ : Point, |F y₁ - F y₂| ≤ C * gaussFullMod ‖y₁ - y₂‖ * ‖f‖) := by
    intro x
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hD x.1 x.2
    have hcl : Metric.closedBall x.1 (2 * (ρ / 3)) ⊆ D :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    obtain ⟨C, hC, hrep⟩ := Top_local_continuous_rep hD (by positivity : 0 < ρ / 3) hcl ht
    exact ⟨ρ / 3, C, by positivity, hC, (Metric.ball_subset_ball (by linarith)).trans hsub, hrep⟩
  choose rad C_loc hrad_pos hC_pos hrad_sub hrep using hloc
  choose F_loc hF_cont hF_ae hF_bd hF_mod using hrep
  have hagree : ∀ (x₁ x₂ : D) (f : L2 D) (y : Point),
      y ∈ Metric.ball x₁.1 (rad x₁) → y ∈ Metric.ball x₂.1 (rad x₂) →
      F_loc x₁ f y = F_loc x₂ f y := by
    intro x₁ x₂ f y hy₁ hy₂
    have hU : IsOpen (Metric.ball x₁.1 (rad x₁) ∩ Metric.ball x₂.1 (rad x₂)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    refine eq_on_open_of_ae_eq hU (hF_cont x₁ f).continuousOn (hF_cont x₂ f).continuousOn ?_ y ⟨hy₁, hy₂⟩
    filter_upwards [hF_ae x₁ f, hF_ae x₂ f] with z hz₁ hz₂ hz_inter
    rw [hz₁ hz_inter.1, hz₂ hz_inter.2]
  let Efun : Point → L2 D → ℝ := fun x f => if hx : x ∈ D then F_loc ⟨x, hx⟩ f x else 0
  have hE_eq_loc : ∀ (x₀ : D) (f : L2 D) (y : Point), y ∈ Metric.ball x₀.1 (rad x₀) →
      Efun y f = F_loc x₀ f y := by
    intro x₀ f y hy
    have hyD : y ∈ D := hrad_sub x₀ hy
    simp only [Efun, dif_pos hyD]
    exact hagree ⟨y, hyD⟩ x₀ f y (Metric.mem_ball_self (hrad_pos ⟨y, hyD⟩)) hy
  have hE_cont : ∀ f : L2 D, ContinuousOn (fun x => Efun x f) D := by
    intro f
    rw [continuousOn_iff_continuous_restrict]
    rw [continuous_iff_continuousAt]
    intro x₀
    have hmem : Metric.ball x₀.1 (rad x₀) ∈ 𝓝 x₀.1 :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrad_pos x₀))
    have hev : (fun y : Point => Efun y f) =ᶠ[𝓝 x₀.1] F_loc x₀ f := by
      filter_upwards [hmem] with y hy
      exact hE_eq_loc x₀ f y hy
    have hca : ContinuousAt (fun y : Point => Efun y f) x₀.1 :=
      (hF_cont x₀ f).continuousAt.congr hev.symm
    exact hca.comp continuous_subtype_val.continuousAt
  have hE_ae : ∀ f : L2 D, ∀ᵐ x ∂dx D, Efun x f = (Top hD t f) x := by
    intro f
    have hcov : (⋃ x : D, Metric.ball x.1 (rad x)) = D := by
      ext y; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨x, hx⟩ => hrad_sub x hx, fun hy => ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad_pos ⟨y, hy⟩)⟩⟩
    obtain ⟨s, hs_count, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : D => Metric.ball x.1 (rad x)) (fun _ => Metric.isOpen_ball)
    have hae_all : ∀ᵐ y ∂volume, ∀ x ∈ s, y ∈ Metric.ball x.1 (rad x) → Efun y f = (Top hD t f) y := by
      refine (MeasureTheory.ae_ball_iff hs_count).mpr fun x _ => ?_
      filter_upwards [hF_ae x f] with y hy hyB
      rw [hE_eq_loc x f y hyB, hy hyB]
    rw [MeasureTheory.ae_restrict_iff' hD.measurableSet]
    filter_upwards [hae_all] with y hy hyD
    have hyu : y ∈ ⋃ x ∈ s, Metric.ball x.1 (rad x) := by rw [hs_eq, hcov]; exact hyD
    rcases Set.mem_iUnion₂.mp hyu with ⟨x, hxs, hyB⟩
    exact hy x hxs hyB
  have hE_add : ∀ x : Point, ∀ f₁ f₂ : L2 D, Efun x (f₁ + f₂) = Efun x f₁ + Efun x f₂ := by
    intro x f₁ f₂
    by_cases hx : x ∈ D
    · refine eq_on_open_of_ae_eq hD (hE_cont (f₁ + f₂)) ((hE_cont f₁).add (hE_cont f₂)) ?_ x hx
      have h1 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp (hE_ae (f₁ + f₂))
      have h2 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp (hE_ae f₁)
      have h3 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp (hE_ae f₂)
      have h4 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp
        (Lp.coeFn_add (Top hD t f₁) (Top hD t f₂))
      filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4 hyD
      dsimp only [Pi.add_apply]
      rw [hy1 hyD, map_add, hy4 hyD, Pi.add_apply, hy2 hyD, hy3 hyD]
    · simp [Efun, dif_neg hx]
  have hE_smul : ∀ x : Point, ∀ (c : ℝ) (f : L2 D), Efun x (c • f) = c * Efun x f := by
    intro x c f
    by_cases hx : x ∈ D
    · refine eq_on_open_of_ae_eq hD (hE_cont (c • f)) (continuousOn_const.mul (hE_cont f)) ?_ x hx
      have h1 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp (hE_ae (c • f))
      have h2 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp (hE_ae f)
      have h3 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp
        (Lp.coeFn_smul c (Top hD t f))
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3 hyD
      dsimp only [Pi.mul_apply]
      rw [hy1 hyD, map_smul, hy3 hyD, Pi.smul_apply, smul_eq_mul, hy2 hyD]
    · simp [Efun, dif_neg hx]
  have hE_bd : ∀ x : Point, ∃ M : ℝ, 0 ≤ M ∧ ∀ f : L2 D, ‖Efun x f‖ ≤ M * ‖f‖ := by
    intro x
    by_cases hx : x ∈ D
    · refine ⟨C_loc ⟨x, hx⟩, (hC_pos ⟨x, hx⟩).le, fun f => ?_⟩
      simp only [Efun, dif_pos hx, Real.norm_eq_abs]
      exact hF_bd ⟨x, hx⟩ f x
    · refine ⟨0, le_refl 0, fun f => by simp [Efun, dif_neg hx]⟩
  let Eop : Point → L2 D →L[ℝ] ℝ := fun x =>
    LinearMap.mkContinuous
      { toFun := Efun x
        map_add' := hE_add x
        map_smul' := fun c f => by simpa [smul_eq_mul] using hE_smul x c f }
      (hE_bd x).choose (hE_bd x).choose_spec.2
  refine ⟨Eop, ?_, fun f => ⟨hE_ae f, hE_cont f⟩⟩
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  let x₀' : D := ⟨x₀, hx₀⟩
  have hC1_pos : 0 < C_loc x₀' + 1 := by linarith [hC_pos x₀']
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp tendsto_gaussFullMod_zero
    (ε / (C_loc x₀' + 1)) (div_pos hε hC1_pos)
  refine ⟨min δ (rad x₀'), lt_min hδ_pos (hrad_pos x₀'), fun x _ hdist => ?_⟩
  have hxB : x ∈ Metric.ball x₀ (rad x₀') := hdist.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  have hmod_lt : gaussFullMod ‖x - x₀‖ < ε / (C_loc x₀' + 1) := by
    have hd : dist ‖x - x₀‖ 0 < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), dist_eq_norm] using
        hdist.trans_le (min_le_left _ _)
    have := hδ hd
    have hnn : 0 ≤ gaussFullMod ‖x - x₀‖ :=
      add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
  have hop_le : ‖Eop x - Eop x₀‖ ≤ C_loc x₀' * gaussFullMod ‖x - x₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hC_pos x₀').le
      (add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _))) fun f => ?_
    change |Efun x f - Efun x₀ f| ≤ C_loc x₀' * gaussFullMod ‖x - x₀‖ * ‖f‖
    have h1 : Efun x f = F_loc x₀' f x := hE_eq_loc x₀' f x hxB
    have h2 : Efun x₀ f = F_loc x₀' f x₀ := hE_eq_loc x₀' f x₀ (Metric.mem_ball_self (hrad_pos x₀'))
    rw [h1, h2]
    exact hF_mod x₀' f x x₀
  calc ‖Eop x - Eop x₀‖
      ≤ C_loc x₀' * gaussFullMod ‖x - x₀‖ := hop_le
    _ ≤ (C_loc x₀' + 1) * gaussFullMod ‖x - x₀‖ := by
        refine mul_le_mul_of_nonneg_right (by linarith) ?_
        exact add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => Real.sqrt_nonneg _)
    _ < (C_loc x₀' + 1) * (ε / (C_loc x₀' + 1)) :=
        mul_lt_mul_of_pos_left hmod_lt (by linarith [hC_pos x₀'])
    _ = ε := mul_div_cancel₀ ε (by linarith [hC_pos x₀'])

lemma exists_riesz_kernel {D : Set Point} (hD : IsOpen D) {t : ℝ} (ht : 0 < t) :
    ∃ k : Point → L2 D,
      ContinuousOn k D ∧
      (∀ x ∈ D, ∀ᵐ y ∂dx D, 0 ≤ (k x) y) ∧
      ∀ f : L2 D, ∀ᵐ x ∂dx D, ⟪k x, f⟫_ℝ = (Top hD t f) x := by
  obtain ⟨E, hE_cont, hE_prop⟩ := Top_global_continuous_rep hD ht
  let k : Point → L2 D := fun x => (InnerProductSpace.toDual ℝ (L2 D)).symm (E x)
  have hk_inner : ∀ x : Point, ∀ f : L2 D, ⟪k x, f⟫_ℝ = E x f := fun x f =>
    InnerProductSpace.toDual_symm_apply
  have hk_cont : ContinuousOn k D :=
    (InnerProductSpace.toDual ℝ (L2 D)).symm.continuous.comp_continuousOn hE_cont
  have hk_nonneg : ∀ x ∈ D, ∀ᵐ y ∂dx D, 0 ≤ (k x) y := by
    intro x hx
    have hE_pos : ∀ f : L2 D, (∀ᵐ y ∂dx D, 0 ≤ f y) → 0 ≤ E x f := by
      intro f hf
      have hTf_nn : ∀ᵐ y ∂dx D, 0 ≤ (Top hD t f) y := Top_nonneg_ae hD ht.le f hf
      have hEf_nn : ∀ᵐ y ∂volume, y ∈ D → min (E y f) 0 = 0 := by
        have h1 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp (hE_prop f).1
        have h2 := (MeasureTheory.ae_restrict_iff' hD.measurableSet).mp hTf_nn
        filter_upwards [h1, h2] with y hy1 hy2 hyD
        rw [hy1 hyD]
        exact min_eq_right (hy2 hyD)
      have heq0 := eq_on_open_of_ae_eq hD ((hE_prop f).2.inf continuousOn_const) continuousOn_const hEf_nn x hx
      exact le_of_eq_of_le heq0.symm (min_le_left (E x f) 0)
    have hmem_neg : MemLp (fun y : Point => max (-(k x) y) 0) 2 (dx D) := by
      refine (Lp.memLp (k x)).mono
        ((Lp.aestronglyMeasurable (k x)).neg.sup aestronglyMeasurable_const) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    let fneg : L2 D := hmem_neg.toLp _
    have hfneg_nn : ∀ᵐ y ∂dx D, 0 ≤ fneg y := by
      filter_upwards [hmem_neg.coeFn_toLp] with y hy
      rw [hy]; exact le_max_right _ _
    have hge0 : 0 ≤ ⟪k x, fneg⟫_ℝ := by rw [hk_inner]; exact hE_pos fneg hfneg_nn
    have hinner_eq : ⟪k x, fneg⟫_ℝ = -(∫ y in D, (max (-(k x) y) 0) ^ 2) := by
      rw [L2.inner_def, ← MeasureTheory.integral_neg]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hmem_neg.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial]
      by_cases hky : (k x) y ≤ 0
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -(k x) y)]; ring
      · push Not at hky
        rw [max_eq_right (by linarith : -(k x) y ≤ 0)]; ring
    have hint_eq0 : ∫ y in D, (max (-(k x) y) 0) ^ 2 = 0 :=
      le_antisymm (by linarith) (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    have hae0 : (fun y : Point => (max (-(k x) y) 0) ^ 2) =ᵐ[dx D] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hmem_neg.integrable_sq).mp hint_eq0
    filter_upwards [hae0] with y hy
    have h0 : max (-(k x) y) 0 = 0 := sq_eq_zero_iff.mp hy
    have hle : -(k x) y ≤ 0 := h0 ▸ le_max_left _ 0
    linarith
  refine ⟨k, hk_cont, hk_nonneg, fun f => ?_⟩
  filter_upwards [(hE_prop f).1] with x hx
  rw [hk_inner, hx]

lemma exists_neumannHeatKernel {D : Set Point} (hD : IsOpen D) :
    ∃ p : ℝ → Point → Point → ℝ,
      OMA.S_mo_279733.neumannHeatKernel D (Top hD) p := by
  classical
  let kHalf : ∀ t : ℝ, 0 < t → Point → L2 D := fun t ht =>
    (exists_riesz_kernel hD (half_pos ht)).choose
  have hkHalf_spec : ∀ (t : ℝ) (ht : 0 < t),
      ContinuousOn (kHalf t ht) D ∧
      (∀ x ∈ D, ∀ᵐ y ∂dx D, 0 ≤ (kHalf t ht x) y) ∧
      ∀ f : L2 D, ∀ᵐ x ∂dx D, ⟪kHalf t ht x, f⟫_ℝ = (Top hD (t / 2) f) x :=
    fun t ht => (exists_riesz_kernel hD (half_pos ht)).choose_spec
  let p : ℝ → Point → Point → ℝ := fun t x y =>
    if ht : 0 < t then
      Set.indicator (D ×ˢ D) (fun xy : Point × Point => ⟪kHalf t ht xy.1, kHalf t ht xy.2⟫_ℝ) (x, y)
    else 0
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    exact ⟨Top_zero hD f, Top_continuousOn hD f⟩
  · intro t _
    exact Top_norm_le hD t
  · intro s t hs ht f
    exact Top_add hD hs ht f
  · intro f
    refine ⟨resolventGrad D 1 f, ?_, ?_⟩
    · rw [Top_laplace_one hD f]
      exact resolvent_weakGradient D 1 f
    · intro v h hwg
      rw [Top_laplace_one hD f]
      have hvar := resolvent_var_eq D zero_lt_one f hwg
      change ⟪resolventFun D 1 f, v⟫_ℝ + (1 / 2 : ℝ) * (∫ x in D, ⟪resolventGrad D 1 f x, h x⟫_ℝ) = ⟪f, v⟫_ℝ
      simpa using hvar
  · intro t ht
    have hcont_prod : ContinuousOn (fun xy : Point × Point => ⟪kHalf t ht xy.1, kHalf t ht xy.2⟫_ℝ) (D ×ˢ D) :=
      ((hkHalf_spec t ht).1.comp continuousOn_fst (fun xy hxy => hxy.1)).inner
        ((hkHalf_spec t ht).1.comp continuousOn_snd (fun xy hxy => hxy.2))
    have hmeas_p : Measurable (Function.uncurry (p t)) := by
      have heq : Function.uncurry (p t) =
          Set.indicator (D ×ˢ D) (fun xy : Point × Point => ⟪kHalf t ht xy.1, kHalf t ht xy.2⟫_ℝ) := by
        ext ⟨x, y⟩; simp [p, ht]
      rw [heq]
      refine measurable_of_isOpen fun s hs => ?_
      have hpre : (Set.indicator (D ×ˢ D) (fun xy : Point × Point => ⟪kHalf t ht xy.1, kHalf t ht xy.2⟫_ℝ)) ⁻¹' s =
          ((D ×ˢ D) ∩ (fun xy : Point × Point => ⟪kHalf t ht xy.1, kHalf t ht xy.2⟫_ℝ) ⁻¹' s) ∪
          (if (0 : ℝ) ∈ s then (D ×ˢ D)ᶜ else ∅) := by
        ext xy; by_cases hxy : xy ∈ D ×ˢ D <;> simp [hxy]
      rw [hpre]
      refine (hcont_prod.isOpen_inter_preimage (hD.prod hD) hs).measurableSet.union ?_
      split_ifs
      · exact (hD.prod hD).measurableSet.compl
      · exact MeasurableSet.empty
    have hp_nn : ∀ x y : Point, 0 ≤ p t x y := by
      intro x y
      simp only [p, dif_pos ht]
      by_cases hxy : (x, y) ∈ D ×ˢ D
      · rw [Set.indicator_of_mem hxy, L2.inner_def]
        refine MeasureTheory.integral_nonneg_of_ae ?_
        filter_upwards [(hkHalf_spec t ht).2.1 x hxy.1, (hkHalf_spec t ht).2.1 y hxy.2] with z hxz hyz
        rw [RCLike.inner_apply, conj_trivial]
        exact mul_nonneg hyz hxz
      · rw [Set.indicator_of_notMem hxy]
    refine ⟨hmeas_p, Filter.Eventually.of_forall fun xy => hp_nn xy.1 xy.2, fun f => ?_⟩
    have hae_T : ∀ᵐ x ∂dx D, ⟪kHalf t ht x, Top hD (t / 2) f⟫_ℝ = (Top hD t f) x := by
      have h1 := (hkHalf_spec t ht).2.2 (Top hD (t / 2) f)
      have h2 : Top hD (t / 2) (Top hD (t / 2) f) = Top hD t f := by
        rw [← Top_add hD (half_pos ht).le (half_pos ht).le f, add_halves]
      rwa [h2] at h1
    filter_upwards [ae_restrict_mem hD.measurableSet, hae_T] with x hx hxT
    have hy_ae : ∀ᵐ y ∂dx D, p t x y = (Top hD (t / 2) (kHalf t ht x)) y := by
      have h1 := (hkHalf_spec t ht).2.2 (kHalf t ht x)
      filter_upwards [ae_restrict_mem hD.measurableSet, h1] with y hy hyk
      simp only [p, dif_pos ht, Set.indicator_of_mem (show (x, y) ∈ D ×ˢ D from ⟨hx, hy⟩)]
      rw [real_inner_comm, hyk]
    have hint_pf : IntegrableOn (fun y : Point => p t x y * f y) D := by
      have hint_Tf : IntegrableOn (fun y : Point => (Top hD (t / 2) (kHalf t ht x)) y * f y) D :=
        (Lp.memLp (Top hD (t / 2) (kHalf t ht x))).integrable_mul (Lp.memLp f)
      refine hint_Tf.congr ?_
      filter_upwards [hy_ae] with y hy
      rw [hy]
    refine ⟨hint_pf, ?_⟩
    have hint_eq : (∫ y in D, p t x y * f y) = ⟪Top hD (t / 2) (kHalf t ht x), f⟫_ℝ := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hy_ae] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hint_eq, Top_symm hD (half_pos ht).le, hxT]

/-! ### Stage 6: Essential unboundedness of p(1, x, y) on (slitDomain ∩ closedBall 0 2)^2 -/

lemma roomBall_subset_patch (k : ℕ) :
    Metric.ball (roomCenter k) (roomRadius k) ⊆ slitDomain ∩ Metric.closedBall 0 2 := by
  intro x hx
  refine ⟨?_, ?_⟩
  · -- Inside open ball(roomCenter k, roomRadius k), disjoint from slitWall
    by_contra hnot
    have hx_wall : x ∈ slitWall := by simpa [slitDomain] using hnot
    rcases hx_wall with hp | hmem_u
    · have hx_eq : x = pInf := Set.mem_singleton_iff.mp hp
      subst hx_eq
      have hd : dist pInf (roomCenter k) < roomRadius k := Metric.mem_ball.mp hx
      have hdist_eq : dist pInf (roomCenter k) = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [dist_eq_norm, show pInf - roomCenter k = -EuclideanSpace.single (0 : Fin 3) ((1 / 2 : ℝ) ^ (k + 1)) by
          ext i; simp [pInf, roomCenter, PiLp.single_apply]; split_ifs <;> ring,
          norm_neg, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
      rw [hdist_eq, roomRadius] at hd
      have hpow : (1 / 2 : ℝ) ^ (k + 4) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 8) := by ring
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith
    · rcases Set.mem_iUnion.mp hmem_u with ⟨j, hj⟩
      have hsph : dist x (roomCenter j) = roomRadius j := Metric.mem_sphere.mp hj.1
      have hlt : dist x (roomCenter k) < roomRadius k := Metric.mem_ball.mp hx
      by_cases hkj : k = j
      · subst hkj; linarith
      · have htri : dist (roomCenter k) (roomCenter j) ≤ dist (roomCenter k) x + dist x (roomCenter j) :=
          dist_triangle _ _ _
        rw [dist_comm (roomCenter k) x] at htri
        have hsep : roomRadius k + roomRadius j < dist (roomCenter k) (roomCenter j) := by
          have h1 : ∀ a b : ℕ, a < b → roomRadius a + roomRadius b < dist (roomCenter a) (roomCenter b) := by
            intro a b hab
            have hdeq : dist (roomCenter a) (roomCenter b) = (1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (b + 1) := by
              rw [dist_eq_norm,
                show roomCenter a - roomCenter b =
                  EuclideanSpace.single (0 : Fin 3) ((1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (b + 1)) by
                  ext i; simp [roomCenter, PiLp.single_apply]; split_ifs <;> ring,
                PiLp.norm_single, Real.norm_of_nonneg]
              have hle : (1 / 2 : ℝ) ^ (b + 1) ≤ (1 / 2 : ℝ) ^ (a + 1) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
            rw [hdeq, roomRadius, roomRadius]
            have hba : (1 / 2 : ℝ) ^ (b + 1) ≤ (1 / 2 : ℝ) ^ (a + 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hrb : (1 / 2 : ℝ) ^ (b + 4) ≤ (1 / 2 : ℝ) ^ (a + 4) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h1 : (1 / 2 : ℝ) ^ (a + 2) = (1 / 2) * (1 / 2 : ℝ) ^ (a + 1) := by ring
            have h2 : (1 / 2 : ℝ) ^ (a + 4) = (1 / 8) * (1 / 2 : ℝ) ^ (a + 1) := by ring
            have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + 1) := by positivity
            linarith
          rcases lt_or_gt_of_ne hkj with hlt' | hgt'
          · exact h1 k j hlt'
          · rw [dist_comm, add_comm]; exact h1 j k hgt'
        linarith
  · rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x - roomCenter k‖ < roomRadius k := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : ‖roomCenter k‖ = 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) := by
      unfold roomCenter
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (show 1 ≤ k + 1 by omega)
      simpa using this
    have h4 : roomRadius k ≤ 1 / 16 := roomRadius_le k
    have htri : ‖x‖ ≤ ‖x - roomCenter k‖ + ‖roomCenter k‖ := by simpa using norm_add_le (x - roomCenter k) (roomCenter k)
    linarith

lemma heatKernel_unbounded (p : ℝ → Point → Point → ℝ)
    (hp : OMA.S_mo_279733.neumannHeatKernel slitDomain (Top isOpen_slitDomain) p) :
    ∀ C : ℝ, 0 < C →
      ¬ (∀ᵐ xy ∂((volume.restrict (slitDomain ∩ Metric.closedBall 0 2)).prod
          (volume.restrict (slitDomain ∩ Metric.closedBall 0 2))), p 1 xy.1 xy.2 ≤ C) := by
  intro C hC hbd
  set S : Set Point := slitDomain ∩ Metric.closedBall 0 2
  have hS_meas : MeasurableSet S := isOpen_slitDomain.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  obtain ⟨Cg, hCg_pos, hCg⟩ := roomTest_grad_sq_le 0
  have hbound_k : ∀ k : ℕ,
      (1 / 2 : ℝ) * (roomRadius k) ^ 3 * ballConst - (1 / 2 : ℝ) * (Cg * (roomRadius k) ^ 6) ≤
        C * ((roomRadius k) ^ 3 * ballConst) ^ 2 := by
    intro k
    let u := roomTestL2 k
    let gL2 : L2Vec slitDomain := (roomTestGrad_memLp k).toLp (roomTestGrad k)
    have hwg_L2 : OMA.S_mo_279733.weakGradient slitDomain u gL2 := by
      refine ⟨Lp.memLp gL2, fun φ v hφ hsupp htsupp => ?_⟩
      rw [(roomTest_weakGradient k).2 φ v hφ hsupp htsupp]
      congr 1
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(roomTestGrad_memLp k).coeFn_toLp] with x hx
      rw [hx]
    have henergy := Top_one_energy_lower_bound isOpen_slitDomain u gL2 hwg_L2
    have hu_sq : (1 / 2 : ℝ) * (roomRadius k) ^ 3 * ballConst ≤ ‖u‖ ^ 2 := by
      have h := roomTest_norm_sq_ge k
      dsimp only [u]; linarith
    have hg_sq : ‖gL2‖ ^ 2 ≤ Cg * (roomRadius k) ^ 6 := by
      have h1 : ‖gL2‖ ^ 2 = ∫ x in slitDomain, ‖roomTestGrad k x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [(roomTestGrad_memLp k).coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [h1]
      exact hCg k
    have hlower : (1 / 2 : ℝ) * (roomRadius k) ^ 3 * ballConst - (1 / 2 : ℝ) * (Cg * (roomRadius k) ^ 6) ≤
        ⟪Top isOpen_slitDomain 1 u, u⟫_ℝ := by linarith
    have hp1 := hp.2.2.2.2 1 zero_lt_one
    have hker_rep := hp1.2.2 u
    have hu_zero_out : ∀ x : Point, x ∉ Metric.ball (roomCenter k) (roomRadius k) → roomTest k x = 0 := by
      intro x hx
      unfold roomTest
      rw [if_neg hx]
    have hu_bounds : ∀ x : Point, 0 ≤ roomTest k x ∧ roomTest k x ≤ 1 := by
      intro x
      unfold roomTest
      split_ifs with h1
      · unfold windowCutoff
        exact ⟨by linarith [unitBump.le_one (x := (windowRadius k)⁻¹ • (x - roomPole k))],
          by linarith [unitBump.nonneg (x := (windowRadius k)⁻¹ • (x - roomPole k))]⟩
      · exact ⟨le_refl 0, zero_le_one⟩
    have hB_sub_S : Metric.ball (roomCenter k) (roomRadius k) ⊆ S := roomBall_subset_patch k
    have hB_sub_D : Metric.ball (roomCenter k) (roomRadius k) ⊆ slitDomain :=
      hB_sub_S.trans Set.inter_subset_left
    have hbd_ae_x : ∀ᵐ x ∂volume.restrict S, ∀ᵐ y ∂volume.restrict S, p 1 x y ≤ C :=
      Measure.ae_ae_of_ae_prod hbd
    have hupper : ⟪Top isOpen_slitDomain 1 u, u⟫_ℝ ≤ C * ((roomRadius k) ^ 3 * ballConst) ^ 2 := by
      rw [L2.inner_def]
      have h1 : (∫ x in slitDomain, inner ℝ ((Top isOpen_slitDomain 1 u) x) (u x)) =
          ∫ x in Metric.ball (roomCenter k) (roomRadius k),
            (∫ y in Metric.ball (roomCenter k) (roomRadius k), p 1 x y * roomTest k y) * roomTest k x := by
        have hcongr1 : (∫ x in slitDomain, inner ℝ ((Top isOpen_slitDomain 1 u) x) (u x)) =
            ∫ x in slitDomain, (∫ y in slitDomain, p 1 x y * u y) * roomTest k x := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hker_rep, (roomTest_memLp k).coeFn_toLp] with x hxk hxu
          dsimp only [u, roomTestL2] at hxk ⊢
          rw [hxu, hxk.2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hcongr1]
        have hzero_out : ∀ x ∈ slitDomain, x ∉ Metric.ball (roomCenter k) (roomRadius k) →
            (∫ y in slitDomain, p 1 x y * u y) * roomTest k x = 0 := fun x _ hx => by
          rw [hu_zero_out x hx, mul_zero]
        rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_diff_eq_zero
          isOpen_slitDomain.measurableSet.nullMeasurableSet
          hB_sub_D (Filter.Eventually.of_forall fun x hx => hzero_out x hx.1 hx.2)]
        refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
        congr 1
        have hcongr_y : (∫ y in slitDomain, p 1 x y * u y) = ∫ y in slitDomain, p 1 x y * roomTest k y := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [(roomTest_memLp k).coeFn_toLp] with y hy
          dsimp only [u, roomTestL2]; rw [hy]
        rw [hcongr_y]
        exact MeasureTheory.setIntegral_eq_of_subset_of_ae_diff_eq_zero
          (f := fun y => p 1 x y * roomTest k y)
          isOpen_slitDomain.measurableSet.nullMeasurableSet
          hB_sub_D (Filter.Eventually.of_forall fun y hy => by simp [hu_zero_out y hy.2])
      rw [h1]
      have hinner_le : ∀ᵐ x ∂volume.restrict (Metric.ball (roomCenter k) (roomRadius k)),
          (∫ y in Metric.ball (roomCenter k) (roomRadius k), p 1 x y * roomTest k y) * roomTest k x ≤
            C * ((roomRadius k) ^ 3 * ballConst) := by
        have hbd_B := ae_restrict_of_ae_restrict_of_subset hB_sub_S hbd_ae_x
        have hker_B := ae_restrict_of_ae_restrict_of_subset hB_sub_D hker_rep
        filter_upwards [hbd_B, hker_B] with x hbx hkx
        have hby_B := ae_restrict_of_ae_restrict_of_subset hB_sub_S hbx
        have hint_y : IntegrableOn (fun y : Point => p 1 x y * roomTest k y)
            (Metric.ball (roomCenter k) (roomRadius k)) := by
          have h1' : IntegrableOn (fun y : Point => p 1 x y * roomTest k y) slitDomain := by
            refine hkx.1.congr ?_
            filter_upwards [(roomTest_memLp k).coeFn_toLp] with y hy
            dsimp only [u, roomTestL2]; rw [hy]
          exact h1'.mono_set hB_sub_D
        have hint_C : IntegrableOn (fun _ : Point => C) (Metric.ball (roomCenter k) (roomRadius k)) :=
          integrableOn_const (hs := (measure_ball_lt_top (μ := volume)).ne)
        have h_int_y_le : (∫ y in Metric.ball (roomCenter k) (roomRadius k), p 1 x y * roomTest k y) ≤
            C * ((roomRadius k) ^ 3 * ballConst) := by
          calc ∫ y in Metric.ball (roomCenter k) (roomRadius k), p 1 x y * roomTest k y
              ≤ ∫ _ in Metric.ball (roomCenter k) (roomRadius k), C := by
                refine MeasureTheory.integral_mono_ae hint_y hint_C ?_
                filter_upwards [hby_B] with y hy
                have hpy_le : p 1 x y ≤ C := hy
                have hu_y := hu_bounds y
                nlinarith [hC]
            _ = (volume (Metric.ball (roomCenter k) (roomRadius k))).toReal * C := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
            _ = C * ((roomRadius k) ^ 3 * ballConst) := by
                rw [volume_ball_toReal _ (roomRadius_pos k).le]; ring
        have hux := hu_bounds x
        have hCvol_nn : 0 ≤ C * ((roomRadius k) ^ 3 * ballConst) :=
          mul_nonneg hC.le (mul_nonneg (pow_nonneg (roomRadius_pos k).le 3) ballConst_pos.le)
        nlinarith
      have hint_outer : IntegrableOn (fun x : Point =>
          (∫ y in Metric.ball (roomCenter k) (roomRadius k), p 1 x y * roomTest k y) * roomTest k x)
          (Metric.ball (roomCenter k) (roomRadius k)) := by
        have hint_D : IntegrableOn (fun x : Point => inner ℝ ((Top isOpen_slitDomain 1 u) x) (u x)) slitDomain :=
          L2.integrable_inner (Top isOpen_slitDomain 1 u) u
        have hsub_D := hint_D.mono_set hB_sub_D
        refine hsub_D.congr ?_
        have hker_B := ae_restrict_of_ae_restrict_of_subset hB_sub_D hker_rep
        have hcoe_B := ae_restrict_of_ae_restrict_of_subset hB_sub_D (roomTest_memLp k).coeFn_toLp
        filter_upwards [hker_B, hcoe_B] with x hxk hxu
        dsimp only [u, roomTestL2] at hxk ⊢
        rw [hxu, hxk.2, RCLike.inner_apply, conj_trivial, mul_comm]
        congr 1
        have hcongr_y : (∫ y in slitDomain, p 1 x y * (roomTest_memLp k).toLp (roomTest k) y) =
            ∫ y in slitDomain, p 1 x y * roomTest k y := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [(roomTest_memLp k).coeFn_toLp] with y hy; rw [hy]
        rw [hcongr_y]
        exact MeasureTheory.setIntegral_eq_of_subset_of_ae_diff_eq_zero
          (f := fun y => p 1 x y * roomTest k y)
          isOpen_slitDomain.measurableSet.nullMeasurableSet
          hB_sub_D (Filter.Eventually.of_forall fun y hy => by simp [hu_zero_out y hy.2])
      calc ∫ x in Metric.ball (roomCenter k) (roomRadius k),
            (∫ y in Metric.ball (roomCenter k) (roomRadius k), p 1 x y * roomTest k y) * roomTest k x
          ≤ ∫ _ in Metric.ball (roomCenter k) (roomRadius k), C * ((roomRadius k) ^ 3 * ballConst) :=
            MeasureTheory.integral_mono_ae hint_outer
              (integrableOn_const (hs := (measure_ball_lt_top (μ := volume)).ne)) hinner_le
        _ = (volume (Metric.ball (roomCenter k) (roomRadius k))).toReal * (C * ((roomRadius k) ^ 3 * ballConst)) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
        _ = C * ((roomRadius k) ^ 3 * ballConst) ^ 2 := by
            rw [volume_ball_toReal _ (roomRadius_pos k).le]; ring
    linarith
  have hdiv_k : ∀ k : ℕ,
      (1 / 2 : ℝ) * ballConst ≤ ((1 / 2 : ℝ) * Cg + C * ballConst ^ 2) * (roomRadius k) ^ 3 := by
    intro k
    have hpos : 0 < (roomRadius k) ^ 3 := pow_pos (roomRadius_pos k) 3
    have hb := hbound_k k
    have h6 : (roomRadius k) ^ 6 = (roomRadius k) ^ 3 * (roomRadius k) ^ 3 := by ring
    nlinarith
  have hlim0 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) * Cg + C * ballConst ^ 2) * (roomRadius k) ^ 3)
      atTop (𝓝 0) := by
    have hr_lim : Tendsto roomRadius atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : roomRadius = fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 4 := by
        ext k; unfold roomRadius; rw [pow_add]
      rw [heq]
      have h2 := h1.mul_const ((1 / 2 : ℝ) ^ 4)
      rwa [zero_mul] at h2
    simpa using (hr_lim.pow 3).const_mul ((1 / 2 : ℝ) * Cg + C * ballConst ^ 2)
  have hle0 : (1 / 2 : ℝ) * ballConst ≤ 0 := ge_of_tendsto hlim0 (Filter.Eventually.of_forall hdiv_k)
  linarith [ballConst_pos]

end

end MO279733

theorem OMA.solution : type_of% @OMA.S_mo_279733.main := by
  obtain ⟨p, hp⟩ := MO279733.exists_neumannHeatKernel MO279733.isOpen_slitDomain
  exact ⟨MO279733.slitDomain, MO279733.Top MO279733.isOpen_slitDomain, p,
    MO279733.isOpen_slitDomain, MO279733.isConnected_slitDomain, MO279733.dense_slitDomain,
    hp, MO279733.heatKernel_unbounded p hp⟩
