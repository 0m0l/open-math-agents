import OMAStatements.S_mo_483655
import Mathlib

namespace OMA.S_mo_483655

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/mo-352741.lean#L86-L93 (via LTS Wiki)
-- Adapted to separate two sets, with the separating vector normalized.
private theorem unit_separator {d : ℕ} {K L : Set (Space d)}
    (hK : WidthOne K) (hLc : Convex ℝ L) (hLcl : IsClosed L) (hL : L.Nonempty)
    (h : Disjoint K L) :
    ∃ u : Space d, ‖u‖ = 1 ∧ ∀ x ∈ K, ∀ y ∈ L, inner ℝ x u < inner ℝ y u := by
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    geometric_hahn_banach_compact_closed hK.2.1 hK.1 hLc hLcl h
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
  have hv (x : Space d) : inner ℝ x v = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hsep (x) (hx : x ∈ K) (y) (hy : y ∈ L) : inner ℝ x v < inner ℝ y v := by
    rw [hv, hv]
    exact (hfa x hx).trans (hab.trans (hfb y hy))
  have hv0 : v ≠ 0 := by
    obtain ⟨x, hx⟩ := hK.2.2.1
    obtain ⟨y, hy⟩ := hL
    intro he
    simpa only [he, inner_zero_right, lt_self_iff_false] using hsep x (interior_subset hx) y hy
  refine ⟨(‖v‖⁻¹ : ℝ) • v, norm_smul_inv_norm hv0, ?_⟩
  intro x hx y hy
  rw [real_inner_smul_right, real_inner_smul_right]
  exact mul_lt_mul_of_pos_left (hsep x hx y hy) (inv_pos.mpr (norm_pos_iff.mpr hv0))

theorem width_full {d : ℕ} {K : Set (Space d)} (hK : WidthOne K) {z : Space d}
    (hz : ∀ x ∈ K, dist z x ≤ 1) : z ∈ K := by
  by_contra hout
  obtain ⟨u, hu, hsep⟩ := unit_separator hK (convex_singleton z) isClosed_singleton
    (Set.singleton_nonempty z) (Set.disjoint_singleton_right.mpr hout)
  obtain ⟨x, hx, y, hy, hxy⟩ := (hK.2.2.2 u hu).1
  have hzy := real_inner_le_norm (z - y) u
  rw [hu, mul_one, ← dist_eq_norm, inner_sub_left] at hzy
  rw [inner_sub_left] at hxy
  linarith [hsep x hx z rfl, hz y hy]

theorem width_far {d : ℕ} {K L : Set (Space d)} (hK : WidthOne K) (hL : WidthOne L)
    (h : Disjoint K L) : ∃ x ∈ K, ∃ y ∈ L, 2 < dist x y := by
  obtain ⟨u, hu, hsep⟩ := unit_separator hK hL.2.1 hL.1.isClosed
    (hL.2.2.1.mono interior_subset) h
  obtain ⟨a, ha, x, hx, hax⟩ := (hK.2.2.2 u hu).1
  obtain ⟨y, hy, b, hb, hyb⟩ := (hL.2.2.2 u hu).1
  refine ⟨x, hx, y, hy, ?_⟩
  have hyx := real_inner_le_norm (y - x) u
  rw [hu, mul_one, ← dist_eq_norm, dist_comm, inner_sub_left] at hyx
  rw [inner_sub_left] at hax hyb
  linarith [hsep a ha b hb]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/mo-134407.lean#L477-L501 (via LTS Wiki)
-- Adapted to arbitrary dimensions with the given width attained as a greatest value.
theorem width_diam {d : ℕ} {K : Set (Space d)} (hK : WidthOne K) :
    ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1 := by
  intro x hx y hy
  by_cases hxy : x = y
  · simp [hxy]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let u : Space d := ‖x - y‖⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hxy)
  apply (hK.2.2.2 u hu).2
  refine ⟨x, hx, y, hy, ?_⟩
  dsimp only [u]
  rw [dist_eq_norm, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']

/-- A diametral midpoint has circumradius at most √3/2, leaving room for an inball. -/
theorem midpoint_ball {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    (diam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (full : ∀ z : Space d, (∀ x ∈ K, dist z x ≤ 1) → z ∈ K)
    (hw : ∀ u : Space d, ‖u‖ = 1 →
      IsGreatest {t : ℝ | ∃ x ∈ K, ∃ y ∈ K, t = inner ℝ (x - y) u} 1) :
    ∃ c ∈ K, Metric.ball c (1/8) ⊆ K := by
  let u : Space d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨a, ha, b, hb, hab⟩ := (hw u hu).1
  have dab : dist a b = 1 := by
    have h := real_inner_le_norm (a - b) u
    rw [hu, mul_one, ← dist_eq_norm, ← hab] at h
    exact le_antisymm (diam a ha b hb) h
  let c := midpoint ℝ a b
  have radius (x : Space d) (hx : x ∈ K) : dist c x ≤ 7/8 := by
    have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq x a b
    rw [dab] at h
    have hxa := pow_le_pow_left₀ dist_nonneg (diam x hx a ha) 2
    have hxb := pow_le_pow_left₀ dist_nonneg (diam x hx b hb) 2
    rw [dist_comm]
    apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 7/8)
    dsimp only [c]
    linarith
  refine ⟨c, full c (fun x hx => (radius x hx).trans (by norm_num)), ?_⟩
  intro z hz
  apply full z
  intro x hx
  apply (dist_triangle z c x).trans
  linarith [Metric.mem_ball.mp hz, radius x hx]

theorem width_ball {d : ℕ} (hd : 0 < d) {K : Set (Space d)} (hK : WidthOne K) :
    ∃ c ∈ K, Metric.ball c (1/8) ⊆ K :=
  midpoint_ball hd (width_diam hK) (fun _ => width_full hK) hK.2.2.2

/-- A maximal diameter-one extension contains every point that could be added
without enlarging the diameter. -/
private theorem extend_seed {d : ℕ} (S : Set (Space d))
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    ∃ K : Set (Space d), S ⊆ K ∧ (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) ∧
      ∀ z, (∀ x ∈ K, dist z x ≤ 1) → z ∈ K := by
  let A : Set (Set (Space d)) := {T | ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1}
  have chain : ∀ C ⊆ A, IsChain (· ⊆ ·) C → C.Nonempty → ∃ T ∈ A, ∀ t ∈ C, t ⊆ T := by
    intro C hC hc _
    refine ⟨⋃₀ C, ?_, fun _ ht => Set.subset_sUnion_of_mem ht⟩
    intro x hx y hy
    obtain ⟨X,hX,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨Y,hY,hy⟩ := Set.mem_sUnion.mp hy
    obtain ⟨T,hT,hXT,hYT⟩ := hc.directedOn X hX Y hY
    exact hC hT x (hXT hx) y (hYT hy)
  obtain ⟨K, hS, hK⟩ := zorn_subset_nonempty A chain S h
  refine ⟨K, hS, hK.1, ?_⟩
  intro z hz
  have hin : insert z K ∈ A := by
    intro x hx y hy
    rcases Set.mem_insert_iff.mp hx with ex | hxK
    · subst x
      rcases Set.mem_insert_iff.mp hy with ey | hyK
      · simp [ey]
      · exact hz y hyK
    · rcases Set.mem_insert_iff.mp hy with ey | hyK
      · rw [ey, dist_comm]
        exact hz x hxK
      · exact hK.1 x hxK y hyK
  exact hK.2 hin (Set.subset_insert z K) (Set.mem_insert z K)

/-- At a supporting point x of a complete body the opposite endpoint x-u
also belongs to the body. Otherwise a small move toward an obstructing point
plus a larger normal displacement improves the support value. -/
private theorem opposite_mem {d : ℕ} {K : Set (Space d)}
    (diam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (full : ∀ z, (∀ x ∈ K, dist z x ≤ 1) → z ∈ K)
    {u x : Space d} (hu : ‖u‖ = 1) (hx : x ∈ K)
    (hs : ∀ y ∈ K, inner ℝ y u ≤ inner ℝ x u) : x - u ∈ K := by
  apply full
  intro y hy
  by_contra! bad
  rw [dist_eq_norm, show x - u - y = x - y - u by abel] at bad
  have gap : inner ℝ (x-y) u < ‖x-y‖^2 / 2 := by
    have hsq : 1 < ‖x-y-u‖^2 := by nlinarith
    rw [norm_sub_sq_real, hu] at hsq
    linarith
  obtain ⟨a, ha, hsmall⟩ := exists_between gap
  have ha0 : 0 < a := by rw [inner_sub_left] at ha; linarith [hs y hy]
  let v := y - x + a • u
  let t := (‖x-y‖^2 - 2*a) / (‖v‖^2 + 1)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have te : t * (‖v‖^2 + 1) = ‖x-y‖^2 - 2*a :=
    div_mul_cancel₀ _ (by positivity)
  have hxy : ‖x-y‖ ≤ 1 := by simpa only [dist_eq_norm] using diam x hx y hy
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < ‖v‖^2 + 1)).mpr
    nlinarith [norm_nonneg (x-y), sq_nonneg ‖v‖]
  have hf : x + t • v ∈ K := by
    apply full
    intro z hz
    have hxz : ‖x-z‖ ≤ 1 := by simpa only [dist_eq_norm] using diam x hx z hz
    have hyz : ‖y-z‖ ≤ 1 := by simpa only [dist_eq_norm] using diam y hy z hz
    have hx2 : ‖x-z‖^2 ≤ 1 := by nlinarith [norm_nonneg (x-z)]
    have hy2 : ‖x-z + (y-x)‖^2 ≤ 1 := by
      rw [show x-z + (y-x) = y-z by abel]
      nlinarith [norm_nonneg (y-z)]
    rw [norm_add_sq_real, norm_sub_rev y x] at hy2
    have hu' := real_inner_le_norm (x-z) u
    rw [hu, mul_one] at hu'
    have hv : 2 * inner ℝ (x-z) v + t * ‖v‖^2 ≤ 1 - ‖x-z‖^2 := by
      dsimp only [v] at *
      rw [inner_add_right, real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left (hu'.trans hxz) ha0.le]
    rw [dist_eq_norm, show x + t • v - z = x-z + t • v by abel]
    have hsq : ‖x-z + t • v‖^2 ≤ 1 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      linarith [mul_le_mul_of_nonneg_left hv ht.le,
        mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr hx2)]
    nlinarith
  have improve : 0 < inner ℝ v u := by
    rw [inner_sub_left] at ha
    dsimp only [v]
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    linarith
  have hmax := hs _ hf
  rw [inner_add_left, real_inner_smul_left] at hmax
  linarith [mul_pos ht improve]

private theorem seed_width {d : ℕ} {K : Set (Space d)}
    (diam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (full : ∀ z, (∀ x ∈ K, dist z x ≤ 1) → z ∈ K)
    (hc : IsCompact K) (hne : K.Nonempty) :
    ∀ u : Space d, ‖u‖ = 1 →
      IsGreatest {t : ℝ | ∃ x ∈ K, ∃ y ∈ K, t = inner ℝ (x-y) u} 1 := by
  intro u hu
  obtain ⟨x, hx, hs⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun y => inner ℝ y u) K by fun_prop)
  refine ⟨⟨x,hx,x-u,opposite_mem diam full hu hx (fun _ h => hs h),?_⟩, ?_⟩
  · rw [sub_sub_cancel, real_inner_self_eq_norm_sq, hu, one_pow]
  · rintro t ⟨y,hy,z,hz,rfl⟩
    exact (real_inner_le_norm (y-z) u).trans (by rw [hu, mul_one, ← dist_eq_norm]; exact diam y hy z hz)

theorem complete_seed {d : ℕ} (hd : 0 < d) (S : Set (Space d))
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) : ∃ K, S ⊆ K ∧ WidthOne K := by
  obtain ⟨K, hs, diam, full⟩ := extend_seed S h
  have hne : K.Nonempty := by
    by_contra hn
    exact hn ⟨0, full 0 (fun x hx => (hn ⟨x,hx⟩).elim)⟩
  have heq : K = ⋂ x ∈ K, Metric.closedBall x 1 := by
    ext z
    simp only [Set.mem_iInter, Metric.mem_closedBall]
    exact ⟨diam z, full z⟩
  have hcl : IsClosed K := heq.symm ▸ isClosed_biInter (fun _ _ => Metric.isClosed_closedBall)
  have hconv : Convex ℝ K := by
    rw [heq]
    exact convex_iInter₂ fun x _ => convex_closedBall x 1
  obtain ⟨x,hx⟩ := hne
  have hb : K ⊆ Metric.closedBall x 1 := fun y hy => Metric.mem_closedBall.mpr (diam y hy x hx)
  have hc := Metric.isCompact_of_isClosed_isBounded hcl (Metric.isBounded_closedBall.subset hb)
  have hw := seed_width diam full hc ⟨x,hx⟩
  obtain ⟨c,_,hball⟩ := midpoint_ball hd diam full hw
  exact ⟨K, hs, hc, hconv, ⟨c, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds c (by norm_num : (0:ℝ) < 1/8)) hball)⟩, hw⟩

open Metric MeasureTheory

theorem width_bound {d n : ℕ} (hd : 0 < d) (ha : Attainable d n) : n ≤ 17 ^ d := by
  classical
  obtain ⟨F, B, hF, hB, hdis, hmeet⟩ := ha
  obtain ⟨z, hz⟩ := hF.2.2.1.mono interior_subset
  choose c hc hball using fun i => width_ball hd (hB i)
  have hcent (i : Fin n) : dist (c i) z ≤ 2 := by
    obtain ⟨x, hx, hi⟩ := hmeet i
    exact (dist_triangle (c i) x z).trans
      (by linarith [width_diam (hB i) (c i) (hc i) x hi, width_diam hF x hx z hz])
  have hsep : Pairwise fun i j => Disjoint (ball (c i) (1/8)) (ball (c j) (1/8)) :=
    fun i j hij => (hdis hij).mono (hball i) (hball j)
  have hsub : (⋃ i, ball (c i) (1/8)) ⊆ ball z (17 * (1/8)) := by
    apply Set.iUnion_subset
    intro i
    exact ball_subset_ball' (by linarith [hcent i])
  let μ : Measure (Space d) := volume
  have h := measure_mono (μ := μ) hsub
  rw [measure_iUnion hsep (fun _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos z (show (0 : ℝ) < 17 by norm_num)] at h
  simp only [μ.addHaar_ball_center, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, finrank_euclideanSpace_fin] at h
  have h' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : Space d)
    (show (0 : ℝ) < 1/8 by norm_num)).ne' measure_ball_lt_top.ne).mp h
  have h'' := ENNReal.toReal_le_of_le_ofReal (show 0 ≤ (17 : ℝ) ^ d by positivity) h'
  rw [ENNReal.toReal_natCast] at h''
  exact_mod_cast h''

theorem pointTest_of_attainable {d n : ℕ} (ha : Attainable d n) : PointTest d n := by
  classical
  obtain ⟨F, B, hF, hB, hdis, hmeet⟩ := ha
  have pair (i j : Fin n) : ∃ a b : Space d, a ∈ B i ∧ b ∈ B j ∧
      (i = j → a ∈ F) ∧ (i ≠ j → 2 < dist a b) := by
    by_cases hij : i = j
    · subst j
      obtain ⟨x, hx, hi⟩ := hmeet i
      exact ⟨x, x, hi, hi, fun _ => hx, fun h => (h rfl).elim⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := width_far (hB i) (hB j) (hdis hij)
      exact ⟨a, b, ha, hb, fun h => (hij h).elim, fun _ => hab⟩
  choose a b ha hb hc hf using pair
  let p (i j : Fin n) := if i ≤ j then a i j else b j i
  have hrow (i j) : p i j ∈ B i := by
    unfold p
    split
    · exact ha i j
    · exact hb j i
  have hdiag (i) : p i i ∈ F := by simpa [p] using hc i i rfl
  refine ⟨p, fun i j => width_diam hF _ (hdiag i) _ (hdiag j),
    fun i j k => width_diam (hB i) _ (hrow i j) _ (hrow i k), ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · simpa [p, h.le, h.not_ge] using hf i j hij
  · rw [dist_comm]
    simpa [p, h.le, h.not_ge] using hf j i hij.symm

theorem attainable_of_pointTest {d n : ℕ} (hd : 0 < d) (hp : PointTest d n) :
    Attainable d n := by
  obtain ⟨p, hc, hr, hf⟩ := hp
  obtain ⟨F, hFsub, hF⟩ := complete_seed hd (Set.range (fun i => p i i)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hc i j)
  choose B hBsub hB using fun i => complete_seed hd (Set.range (p i)) (by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    exact hr i j k)
  have hrow (i j) : p i j ∈ B i := hBsub i ⟨j, rfl⟩
  refine ⟨F, B, hF, hB, ?_, fun i => ⟨p i i, hFsub ⟨i, rfl⟩, hrow i i⟩⟩
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  have hu := (dist_triangle (p i j) x (p j i)).trans
    (add_le_add (width_diam (hB i) _ (hrow i j) x hi) (width_diam (hB j) x hj _ (hrow j i)))
  linarith [hf i j hij]

end OMA.S_mo_483655

open OMA.S_mo_483655 in
theorem OMA.solution : type_of% @OMA.S_mo_483655.main := by
  classical
  intro d hd
  have hz : PointTest d 0 :=
    ⟨fun _ _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  unfold answer
  refine ⟨attainable_of_pointTest hd (Nat.findGreatest_spec (Nat.zero_le _) hz), ?_⟩
  intro n ha
  exact Nat.le_findGreatest (width_bound hd ha) (pointTest_of_attainable ha)
