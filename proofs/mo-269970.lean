import OMAStatements.S_mo_269970
import Mathlib

/-! Proof following the construction in the statement's docstring:
`d x y = max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖|` with `ψ s = (1 + ε) * dist(s, {0} ∪ {q ^ k})` and
`q = ε / (4 + 2 ε)`. For suitable small `r` the metric sphere `{d x 0 = r}` contains points of
two norms that no path inside the set joins, while Euclidean spheres are path connected. -/

namespace OMA.P269970

open Metric

/-- The set `{0} ∪ {q ^ k}`. -/
def T (q : ℝ) : Set ℝ := insert 0 (Set.range fun k : ℕ => q ^ k)

/-- The sawtooth function. -/
noncomputable def ψ (ε q s : ℝ) : ℝ := (1 + ε) * infDist s (T q)

/-- The metric. -/
noncomputable def dd (n : ℕ) (ε q : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max ‖x - y‖ |ψ ε q ‖x‖ - ψ ε q ‖y‖|

/-- The profile of the distance to the origin. -/
noncomputable def phi (ε q s : ℝ) : ℝ := max s (ψ ε q s)

lemma ψ_lip {ε q : ℝ} (hε : 0 < ε) (u v : ℝ) : |ψ ε q u - ψ ε q v| ≤ (1 + ε) * |u - v| := by
  unfold ψ
  rw [← mul_sub, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [abs_sub_le_iff]
  constructor
  · have := infDist_le_infDist_add_dist (x := u) (y := v) (s := T q)
    rw [Real.dist_eq] at this
    linarith
  · have := infDist_le_infDist_add_dist (x := v) (y := u) (s := T q)
    rw [Real.dist_eq, abs_sub_comm] at this
    linarith

lemma zero_mem_T (q : ℝ) : (0 : ℝ) ∈ T q := Set.mem_insert 0 _

lemma ψ_zero (ε q : ℝ) : ψ ε q 0 = 0 := by
  unfold ψ
  rw [infDist_zero_of_mem (zero_mem_T q), mul_zero]

lemma ψ_nonneg {ε q : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ ψ ε q s :=
  mul_nonneg (by linarith) infDist_nonneg

lemma dd_zero {n : ℕ} {ε q : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    dd n ε q x 0 = phi ε q ‖x‖ := by
  unfold dd phi
  rw [sub_zero, norm_zero, ψ_zero, sub_zero, abs_of_nonneg (ψ_nonneg hε _)]

lemma phi_cont (ε q : ℝ) : Continuous (phi ε q) :=
  continuous_id.max (continuous_const.mul (continuous_infDist_pt _))

lemma joined_of_he {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (p p' : X) : Joined p p' := by
  obtain ⟨H⟩ := e.left_inv
  have h1 : Joined (e.invFun (e.toFun p)) p := ⟨H.evalAt p⟩
  have h3 : Joined (e.invFun (e.toFun p')) p' := ⟨H.evalAt p'⟩
  have h2 : Joined (e.invFun (e.toFun p)) (e.invFun (e.toFun p')) :=
    (PathConnectedSpace.joined _ _).map e.invFun.continuous
  exact h1.symm.trans (h2.trans h3)

lemma sphere_pc {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 hρ)

/-- Two points of the level set whose norms straddle a norm with a different level cannot be
joined inside the level set. -/
lemma not_joined {n : ℕ} {ε q r s1 s2 s3 : ℝ} (hε : 0 < ε) (h12 : s1 ≤ s2) (h23 : s2 ≤ s3)
    (h2 : phi ε q s2 ≠ r)
    (p1 p3 : {x : EuclideanSpace ℝ (Fin n) | dd n ε q x 0 = r})
    (hp1 : ‖(p1 : EuclideanSpace ℝ (Fin n))‖ = s1) (hp3 : ‖(p3 : EuclideanSpace ℝ (Fin n))‖ = s3) :
    ¬ Joined p1 p3 := by
  rintro ⟨γ⟩
  let f : unitInterval → ℝ := fun t => ‖((γ t : {x : EuclideanSpace ℝ (Fin n) | dd n ε q x 0 = r}) :
    EuclideanSpace ℝ (Fin n))‖
  have hf : Continuous f := continuous_norm.comp (continuous_subtype_val.comp γ.continuous)
  have hmem : s2 ∈ Set.Icc (f 0) (f 1) := by
    simp only [f, Path.source, Path.target, hp1, hp3]
    exact ⟨h12, h23⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hf hmem
  have := (γ t).2
  simp only [Set.mem_setOf_eq] at this
  rw [dd_zero hε] at this
  exact h2 (by rw [← this]; exact congrArg _ ht.symm)

end OMA.P269970

open OMA.P269970 Metric in
theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  set q : ℝ := ε / (4 + 2 * ε) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hqε : q * (2 + ε) < ε := by
    rw [hqdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨dd n ε q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [dd]
  · intro x y h
    have : ‖x - y‖ ≤ dd n ε q x y := le_max_left _ _
    rw [h] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  · intro x y; unfold dd; rw [norm_sub_rev, abs_sub_comm]
  · intro x y z
    unfold dd
    apply max_le
    · calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
        _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc |ψ ε q ‖x‖ - ψ ε q ‖z‖| ≤ |ψ ε q ‖x‖ - ψ ε q ‖y‖| + |ψ ε q ‖y‖ - ψ ε q ‖z‖| :=
            abs_sub_le _ _ _
        _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)
  · intro x y
    have hd : dd n ε q x y ≤ (1 + ε) * ‖x - y‖ := by
      unfold dd
      apply max_le
      · nlinarith [norm_nonneg (x - y)]
      · calc |ψ ε q ‖x‖ - ψ ε q ‖y‖| ≤ (1 + ε) * |‖x‖ - ‖y‖| := ψ_lip hε _ _
          _ ≤ (1 + ε) * ‖x - y‖ := by gcongr; exact abs_norm_sub_norm_le x y
    have hd2 : ‖x - y‖ ≤ dd n ε q x y := le_max_left _ _
    have hpos : (0 : ℝ) < 1 + ε := by linarith
    constructor
    · rw [inv_mul_le_iff₀ hpos]; exact hd
    · nlinarith [norm_nonneg (x - y)]
  · intro r0 hr0
    have hpos : (0 : ℝ) < 1 + ε := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr0 hpos) hq1
    set b : ℝ := q ^ k with hb
    have hb0 : 0 < b := pow_pos hq0 k
    set a : ℝ := q * b with ha
    have ha0 : 0 < a := mul_pos hq0 hb0
    have hab : a < b := by rw [ha]; nlinarith
    set m : ℝ := (a + b) / 2 with hm
    set ss : ℝ := (1 + ε) * b / (2 + ε) with hss
    -- lower bound for ψ at the midpoint
    have hlow : (b - a) / 2 ≤ infDist m (T q) := by
      rw [le_infDist ⟨0, zero_mem_T q⟩]
      intro y hy
      simp only [T, Set.mem_insert_iff, Set.mem_range] at hy
      rcases hy with rfl | ⟨j, rfl⟩
      · rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      · rw [Real.dist_eq]
        rcases le_or_gt j k with hj | hj
        · have : q ^ k ≤ q ^ j := pow_le_pow_of_le_one hq0.le hq1.le hj
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith
        · have : q ^ j ≤ q ^ (k + 1) := pow_le_pow_of_le_one hq0.le hq1.le hj
          have hqa : q ^ (k + 1) = a := by rw [ha, hb, pow_succ, mul_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith
    have hbT : b ∈ T q := Set.mem_insert_of_mem _ ⟨k, rfl⟩
    -- upper bound at ss
    have hss_lt_b : ss < b := by
      rw [hss, div_lt_iff₀ (by positivity)]; nlinarith
    have hss0 : 0 < ss := by positivity
    have hup : ψ ε q ss ≤ ss := by
      unfold ψ
      have := infDist_le_dist_of_mem (x := ss) hbT
      rw [Real.dist_eq, abs_of_neg (by linarith)] at this
      calc (1 + ε) * infDist ss (T q) ≤ (1 + ε) * -(ss - b) := by gcongr
        _ = ss := by rw [hss]; field_simp; ring
    have hphiss : phi ε q ss = ss := max_eq_left hup
    set r : ℝ := phi ε q m with hr
    have hm0 : 0 < m := by rw [hm]; linarith
    have hrm : m ≤ r := le_max_left _ _
    have hrψ : (1 + ε) * ((b - a) / 2) ≤ r := le_trans (by unfold ψ; gcongr) (le_max_right _ _)
    have hssr : ss < r := by
      refine lt_of_lt_of_le ?_ hrψ
      rw [hss, div_lt_iff₀ (by positivity), ha]
      have : 0 < (1 + ε) * b := by positivity
      nlinarith
    have hmss : m ≤ ss := by
      rw [hss, le_div_iff₀ (by positivity), hm, ha]
      nlinarith
    have hr0' : r < r0 := by
      have h1 : ψ ε q m ≤ (1 + ε) * b := by
        unfold ψ
        have := infDist_le_dist_of_mem (x := m) hbT
        rw [Real.dist_eq, abs_of_neg (by rw [hm]; linarith)] at this
        gcongr
        linarith
      have h2 : (1 + ε) * b < r0 := by rwa [lt_div_iff₀ hpos, mul_comm] at hk
      apply max_lt
      · nlinarith
      · linarith
    -- the third norm, by the intermediate value theorem
    have hivt : r ∈ Set.Icc (phi ε q ss) (phi ε q r) := ⟨by rw [hphiss]; exact hssr.le, le_max_left _ _⟩
    obtain ⟨s3, ⟨hs3a, -⟩, hs3⟩ := intermediate_value_Icc hssr.le (phi_cont ε q).continuousOn hivt
    have hs30 : 0 < s3 := by linarith
    -- the two points
    have hn0 : 0 < n := by omega
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn0⟩ 1
    have hnorm : ∀ c : ℝ, 0 ≤ c → ‖c • e‖ = c := by
      intro c hc
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hc]
    have hp1 : dd n ε q (m • e) 0 = r := by rw [dd_zero hε, hnorm m hm0.le]
    have hp3 : dd n ε q (s3 • e) 0 = r := by rw [dd_zero hε, hnorm s3 hs30.le, hs3]
    have hnj : ¬ Joined (⟨m • e, hp1⟩ : {x : EuclideanSpace ℝ (Fin n) | dd n ε q x 0 = r})
        ⟨s3 • e, hp3⟩ :=
      not_joined hε hmss hs3a (by rw [hphiss]; exact hssr.ne) _ _ (hnorm m hm0.le) (hnorm s3 hs30.le)
    have hr0 : 0 < r := by linarith
    refine ⟨r, hr0, hr0', ⟨fun E => ?_⟩, ⟨fun E => ?_⟩⟩
    · haveI := sphere_pc hn (ρ := (1 + ε) * r) (by positivity)
      exact hnj (joined_of_he E _ _)
    · haveI := sphere_pc hn (ρ := (1 + ε)⁻¹ * r) (by positivity)
      exact hnj (joined_of_he E _ _)
