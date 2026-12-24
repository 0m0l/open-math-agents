import OMAStatements.S_wp_lebesgue_s_universal_covering_problem
import Mathlib

namespace OMA.wp_lebesgue_s_universal_covering_problem_proof

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise
open OMA.S_wp_lebesgue_s_universal_covering_problem

lemma ediam_cb : Metric.ediam (closedBall (0:Plane) (1/2)) = 1 := by
  have h1 := Metric.diam_closedBall_eq (0:Plane) (r := 1/2) (by norm_num)
  have h2 : Metric.ediam (closedBall (0:Plane) (1/2)) ≠ ⊤ := isBounded_closedBall.ediam_ne_top
  rw [← ENNReal.ofReal_toReal h2]
  rw [show (Metric.ediam (closedBall (0:Plane) (1/2))).toReal
      = Metric.diam (closedBall (0:Plane) (1/2)) from rfl, h1]
  norm_num

lemma nonempty_of_ediam {A : Set Plane} (hA : Metric.ediam A = 1) : A.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  rw [Metric.ediam_empty] at hA
  exact zero_ne_one hA

lemma disk_cover : IsUniversalCover (closedBall (0:Plane) 1) := by
  refine ⟨convex_closedBall 0 1, fun A hA => ?_⟩
  obtain ⟨a0, ha0⟩ := nonempty_of_ediam hA
  refine ⟨IsometryEquiv.addLeft (-a0), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := Metric.edist_le_ediam_of_mem hx ha0
  rw [hA, edist_dist, ENNReal.ofReal_le_one] at h
  rw [mem_closedBall, dist_zero_right, IsometryEquiv.addLeft_apply, neg_add_eq_sub,
    ← dist_eq_norm]
  exact h

lemma cover_translate {U : Set Plane} (h : IsUniversalCover U) (z : Plane) :
    IsUniversalCover (z +ᵥ U) := by
  refine ⟨h.1.vadd z, fun A hA => ?_⟩
  obtain ⟨e, he⟩ := h.2 A hA
  refine ⟨e.trans (IsometryEquiv.addLeft z), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [IsometryEquiv.trans_apply, IsometryEquiv.addLeft_apply]
  exact Set.vadd_mem_vadd_set (he ⟨x, hx, rfl⟩)

lemma thick_sub_smul {K : Set Plane} (hK : Convex ℝ K) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hB : closedBall (0:Plane) r ⊆ K) : thickening δ K ⊆ (1 + δ / r) • K := by
  intro x hx
  rw [mem_thickening_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hl : 0 < 1 + δ / r := by positivity
  rw [Set.mem_smul_set]
  refine ⟨(1 + δ / r)⁻¹ • x, ?_, ?_⟩
  · have hw : (r / δ) • (x - y) ∈ K := by
      apply hB
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hδ), ← dist_eq_norm]
      calc r / δ * dist x y ≤ r / δ * δ := by gcongr
        _ = r := by field_simp
    have hab : (1 + δ / r)⁻¹ + δ / r * (1 + δ / r)⁻¹ = 1 := by
      rw [show (1 + δ / r)⁻¹ + δ / r * (1 + δ / r)⁻¹ = (1 + δ / r) * (1 + δ / r)⁻¹ by ring,
        mul_inv_cancel₀ hl.ne']
    have := hK hy hw (by positivity) (by positivity) hab
    convert this using 1
    rw [smul_smul]
    have : δ / r * (1 + δ / r)⁻¹ * (r / δ) = (1 + δ / r)⁻¹ := by
      field_simp
    rw [this, ← smul_add]
    congr 1
    abel
  · rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

lemma bdd_of_vol {U : Set Plane} (hU : Convex ℝ U) {r : ℝ} (hr : 0 < r)
    (hB : closedBall (0:Plane) r ⊆ U) (N : ℕ)
    (hN : volume U < N * volume (ball (0:Plane) (r/2))) : U ⊆ closedBall 0 (2 * N * r) := by
  intro p hp
  rw [mem_closedBall, dist_zero_right]
  by_contra hcon
  push_neg at hcon
  have hLpos : 0 < ‖p‖ := lt_of_le_of_lt (by positivity) hcon
  have hsub : ∀ i ∈ Finset.range N, ball ((((i:ℕ):ℝ) * r / ‖p‖) • p) (r/2) ⊆ U := by
    intro i hi x hx
    have hiN : (i:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
    have ht0 : 0 ≤ (i:ℝ) * r / ‖p‖ := by positivity
    have ht1 : (i:ℝ) * r / ‖p‖ ≤ 1/2 := by
      rw [div_le_iff₀ hLpos]
      nlinarith [mul_le_mul_of_nonneg_right hiN hr.le]
    set t := (i:ℝ) * r / ‖p‖ with ht
    have hw : (1 - t)⁻¹ • (x - t • p) ∈ U := by
      apply hB
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0:ℝ) < 1 - t)]
      rw [mem_ball, dist_eq_norm] at hx
      rw [inv_mul_le_iff₀ (by linarith)]
      nlinarith
    have := hU hw hp (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
    convert this using 1
    rw [smul_smul, mul_inv_cancel₀ (by linarith : (1:ℝ) - t ≠ 0), one_smul]
    abel
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint
      (fun i : ℕ => ball ((((i:ℕ):ℝ) * r / ‖p‖) • p) (r/2)) := by
    intro i _ j _ hij
    apply ball_disjoint_ball
    have key : ∀ a b : ℝ, dist (a • p) (b • p) = |a - b| * ‖p‖ := by
      intro a b
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [key]
    have h1 : (1:ℝ) ≤ |(i:ℝ) - j| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h2 : (i:ℝ) * r / ‖p‖ - j * r / ‖p‖ = (i - j) * (r / ‖p‖) := by ring
    rw [h2, abs_mul, abs_of_pos (div_pos hr hLpos)]
    calc r / 2 + r / 2 = 1 * (r / ‖p‖) * ‖p‖ := by
          rw [one_mul, div_mul_cancel₀ _ hLpos.ne']
          ring
      _ ≤ |(i:ℝ) - j| * (r / ‖p‖) * ‖p‖ := by gcongr
  have hvol : volume (⋃ i ∈ Finset.range N, ball ((((i:ℕ):ℝ) * r / ‖p‖) • p) (r/2))
      = N * volume (ball (0:Plane) (r/2)) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    simp [Measure.addHaar_ball_center]
  have hle : volume (⋃ i ∈ Finset.range N, ball ((((i:ℕ):ℝ) * r / ‖p‖) • p) (r/2))
      ≤ volume U := measure_mono (iUnion₂_subset hsub)
  rw [hvol] at hle
  exact absurd hN (not_lt.2 hle)

def limSet (K : ℕ → Set Plane) (F : Filter ℕ) : Set Plane :=
  {x | ∀ δ > 0, ∀ᶠ n in F, x ∈ thickening δ (K n)}

lemma limSet_convex {K : ℕ → Set Plane} {F : Filter ℕ} (hK : ∀ n, Convex ℝ (K n)) :
    Convex ℝ (limSet K F) := by
  intro x hx y hy s t hs ht hst δ hδ
  filter_upwards [hx δ hδ, hy δ hδ] with n h1 h2
  exact (hK n).thickening δ h1 h2 hs ht hst

lemma limSet_bdd {K : ℕ → Set Plane} {F : Filter ℕ} [F.NeBot] {R : ℝ}
    (h : ∀ᶠ n in F, K n ⊆ closedBall 0 R) : limSet K F ⊆ closedBall 0 R := by
  intro x hx
  rw [mem_closedBall]
  by_contra hcon
  push_neg at hcon
  obtain ⟨n, hn1, hn2⟩ := ((hx (dist x 0 - R) (by linarith)).and h).exists
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hn1
  have h3 := hn2 hy
  rw [mem_closedBall] at h3
  have h4 := dist_triangle x y 0
  linarith

lemma limSet_unif {K : ℕ → Set Plane} {F : Filter ℕ} [F.NeBot] {R : ℝ}
    (h : ∀ᶠ n in F, K n ⊆ closedBall 0 R) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in F, limSet K F ⊆ thickening δ (K n) := by
  have htb : TotallyBounded (limSet K F) :=
    TotallyBounded.subset (limSet_bdd h) (isCompact_closedBall (0:Plane) R).totallyBounded
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded htb (δ/2) (by linarith)
  have hev : ∀ᶠ n in F, ∀ y ∈ t, y ∈ thickening (δ/2) (K n) :=
    (htf.eventually_all).2 (fun y hy => hts hy (δ/2) (by linarith))
  filter_upwards [hev] with n hn x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 (hn y hyt)
  rw [mem_thickening_iff]
  refine ⟨z, hz, ?_⟩
  rw [mem_ball] at hxy
  linarith [dist_triangle x y z]

lemma isometry_surj {f : Plane → Plane} (hf : Isometry f) : Function.Surjective f := by
  intro y
  set L := hf.affineIsometryOfStrictConvexSpace
  set Le := L.linearIsometry.toLinearIsometryEquiv rfl
  have h2 : L.linearIsometry (Le.symm (y - f 0)) = y - f 0 := Le.apply_symm_apply _
  refine ⟨Le.symm (y - f 0), ?_⟩
  have h1 := L.map_vadd (0:Plane) (Le.symm (y - f 0))
  rw [vadd_eq_add, add_zero, vadd_eq_add, h2] at h1
  have h3 : ∀ q, L q = f q := fun q => rfl
  rw [h3, h3] at h1
  rw [h1]
  abel

lemma limSet_cover {K : ℕ → Set Plane} (𝒰 : Ultrafilter ℕ) {R : ℝ}
    (hcov : ∀ n, IsUniversalCover (K n)) (h : ∀ᶠ n in (𝒰 : Filter ℕ), K n ⊆ closedBall 0 R) :
    IsUniversalCover (limSet K 𝒰) := by
  refine ⟨limSet_convex (fun n => (hcov n).1), fun A hA => ?_⟩
  obtain ⟨a0, ha0⟩ := nonempty_of_ediam hA
  choose e he using fun n => (hcov n).2 A hA
  have hCc : IsCompact (Set.univ.pi (fun x : Plane => closedBall (0:Plane) (R + dist x a0))) :=
    isCompact_univ_pi (fun x => isCompact_closedBall _ _)
  have hev : ∀ᶠ n in (𝒰 : Filter ℕ),
      (⇑(e n) : Plane → Plane) ∈ Set.univ.pi (fun x : Plane => closedBall (0:Plane) (R + dist x a0)) := by
    filter_upwards [h] with n hn
    rw [Set.mem_univ_pi]
    intro x
    have h1 : e n a0 ∈ closedBall (0:Plane) R := hn (he n (Set.mem_image_of_mem _ ha0))
    rw [mem_closedBall] at h1 ⊢
    have h2 := dist_triangle (e n x) (e n a0) 0
    rw [(e n).dist_eq] at h2
    linarith
  obtain ⟨f, -, hf⟩ := hCc.ultrafilter_le_nhds (Ultrafilter.map (fun n => ⇑(e n)) 𝒰) (by
    rw [Ultrafilter.coe_map, le_principal_iff]; exact hev)
  have hT : Tendsto (fun n => ⇑(e n)) (𝒰 : Filter ℕ) (𝓝 f) := by
    rw [Ultrafilter.coe_map] at hf; exact hf
  have hTx : ∀ x, Tendsto (fun n => e n x) (𝒰 : Filter ℕ) (𝓝 (f x)) :=
    fun x => tendsto_pi_nhds.1 hT x
  have hfi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    have h1 := (hTx x).dist (hTx y)
    have h2 : (fun n => dist (e n x) (e n y)) = fun _ => dist x y :=
      funext fun n => (e n).dist_eq x y
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hsurj : Function.Surjective f := isometry_surj hfi
  refine ⟨{ Equiv.ofBijective f ⟨hfi.injective, hsurj⟩ with isometry_toFun := hfi }, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  show f x ∈ limSet K 𝒰
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.1 (hTx x) δ hδ] with n hn
  rw [mem_thickening_iff]
  exact ⟨e n x, he n (Set.mem_image_of_mem _ hx), by rw [dist_comm]; exact hn⟩

theorem main_thm : ∃ a : ℝ≥0∞, IsLeast (volume '' {U : Set Plane | IsUniversalCover U}) a := by
  have hD : IsUniversalCover (closedBall (0:Plane) 1) := disk_cover
  have hSne : (volume '' {U : Set Plane | IsUniversalCover U}).Nonempty := ⟨_, ⟨_, hD, rfl⟩⟩
  obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hSne (OrderBot.bddBelow _)
  set a := sInf (volume '' {U : Set Plane | IsUniversalCover U}) with ha_def
  have ha_top : a ≠ ⊤ := by
    have : a ≤ volume (closedBall (0:Plane) 1) := sInf_le ⟨_, hD, rfl⟩
    exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne this
  choose U hU hUv using hu_mem
  have hc : ∀ n, ∃ c : Plane, closedBall c (1/2) ⊆ U n := by
    intro n
    obtain ⟨e, he⟩ := (hU n).2 _ ediam_cb
    exact ⟨e 0, by rw [← e.image_closedBall]; exact he⟩
  choose c hcU using hc
  have hKcov : ∀ n, IsUniversalCover ((-(c n)) +ᵥ U n) := fun n => cover_translate (hU n) _
  have hKvol : ∀ n, volume ((-(c n)) +ᵥ U n) = u n := fun n => by
    rw [measure_vadd, hUv]
  have hKball : ∀ n, closedBall (0:Plane) (1/2) ⊆ (-(c n)) +ᵥ U n := by
    intro n x hx
    refine ⟨c n + x, hcU n ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.1 hx
    · show -c n + (c n + x) = x
      exact neg_add_cancel_left _ _
  have hball_pos : volume (ball (0:Plane) ((1/2:ℝ)/2)) ≠ 0 :=
    (measure_ball_pos volume _ (by norm_num)).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hball_pos
    (b := a + 1) (ENNReal.add_ne_top.2 ⟨ha_top, ENNReal.one_ne_top⟩)
  have hev_bdd : ∀ᶠ n in atTop, (-(c n)) +ᵥ U n ⊆ closedBall 0 (2 * N * (1/2)) := by
    have : ∀ᶠ n in atTop, u n < a + 1 :=
      hu_tend.eventually (gt_mem_nhds (ENNReal.lt_add_right ha_top one_ne_zero))
    filter_upwards [this] with n hn
    exact bdd_of_vol (hKcov n).1 (by norm_num) (hKball n) N (by rw [hKvol n]; exact hn.trans hN)
  have hFle : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hbddF := hFle hev_bdd
  set K : ℕ → Set Plane := fun n => (-(c n)) +ᵥ U n with hK_def
  set F : Filter ℕ := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) with hF_def
  have hKl_cov : IsUniversalCover (limSet K F) := limSet_cover (hyperfilter ℕ) hKcov hbddF
  have hfr : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hKl_le : volume (limSet K F) ≤ a := by
    have hKl_top : volume (limSet K F) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono (limSet_bdd hbddF))
    have H : ∀ δ : ℝ, 0 < δ →
        (volume (limSet K F)).toReal ≤ (1 + δ / (1/2)) ^ 2 * (a.toReal + δ) := by
      intro δ hδ
      have hu_ev : ∀ᶠ n in F, u n < a + ENNReal.ofReal δ :=
        hFle (hu_tend.eventually (gt_mem_nhds
          (ENNReal.lt_add_right ha_top (ENNReal.ofReal_pos.2 hδ).ne')))
      obtain ⟨n, hn1, hn2⟩ := ((limSet_unif hbddF δ hδ).and hu_ev).exists
      have h1 : volume (limSet K F) ≤ ENNReal.ofReal ((1 + δ / (1/2)) ^ 2) * u n := by
        calc volume (limSet K F) ≤ volume ((1 + δ / (1/2)) • K n) :=
              measure_mono (hn1.trans (thick_sub_smul (hKcov n).1 (by norm_num) hδ (hKball n)))
          _ = ENNReal.ofReal ((1 + δ / (1/2)) ^ 2) * u n := by
              rw [Measure.addHaar_smul, hfr, abs_of_nonneg (by positivity), hKvol n]
      have h2 : volume (limSet K F) ≤ ENNReal.ofReal ((1 + δ / (1/2)) ^ 2 * (a.toReal + δ)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
          ENNReal.ofReal_toReal ha_top]
        exact h1.trans (by gcongr)
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    have hc : Tendsto (fun δ : ℝ => (1 + δ / (1/2)) ^ 2 * (a.toReal + δ)) (𝓝[>] 0)
        (𝓝 a.toReal) := by
      have hcont : Continuous (fun δ : ℝ => (1 + δ / (1/2)) ^ 2 * (a.toReal + δ)) := by
        fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
    have hle : (volume (limSet K F)).toReal ≤ a.toReal :=
      ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun δ hδ => H δ hδ)
    exact (ENNReal.toReal_le_toReal hKl_top ha_top).1 hle
  refine ⟨volume (limSet K F), ⟨_, hKl_cov, rfl⟩, ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  exact hKl_le.trans (sInf_le ⟨V, hV, rfl⟩)

end OMA.wp_lebesgue_s_universal_covering_problem_proof

theorem OMA.solution : type_of% @OMA.S_wp_lebesgue_s_universal_covering_problem.main := by
  exact OMA.wp_lebesgue_s_universal_covering_problem_proof.main_thm
