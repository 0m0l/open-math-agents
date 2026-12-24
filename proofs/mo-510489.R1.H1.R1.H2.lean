import OMAReductions.R_mo_510489_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-510489.R1.H1.R1.H2`

Given extension of boundary homeomorphisms over the closed bounded side `L K` of every planar
Jordan curve `K`, we deduce extension over the closed unbounded side `R K` by circle inversion
about interior points `a ∈ L C \ C` and `b ∈ L D \ D`, followed by an explicit radial-stretch
self-homeomorphism of the closed unit disk fixing the unit circle pointwise to align the images of
the origin.
-/

namespace OMA.MO510489H2

open Set Metric Topology
open OMA.S_mo_510489 (Plane)

private def Lset (K : Set Plane) : Set Plane :=
  K ∪ {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}

private def Rset (K : Set Plane) : Set Plane :=
  K ∪ {x | x ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)}

private noncomputable def e0 : Plane := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma isConnected_sphere_plane (c : Plane) {r : ℝ} (hr : 0 < r) :
    IsConnected (sphere c r) := by
  let f : ℝ → Plane := fun θ =>
    c + WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
  have hf_cont : Continuous f := by
    refine continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_)
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · change Continuous (fun θ : ℝ => r * Real.cos θ); fun_prop
    · change Continuous (fun θ : ℝ => r * Real.sin θ); fun_prop
  have hrange : Set.range f = sphere c r := by
    ext x
    simp only [Set.mem_range, mem_sphere_iff_norm]
    constructor
    · rintro ⟨θ, rfl⟩
      rw [add_sub_cancel_left]
      have hsq : ‖WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]‖ ^ 2 = r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])]
    · intro hx
      let z : ℂ := ⟨(x - c) 0, (x - c) 1⟩
      have hznorm : ‖z‖ = r := by
        have hsq : ‖z‖ ^ 2 = r ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hxsq : ‖x - c‖ ^ 2 = r ^ 2 := by rw [hx]
          rw [EuclideanSpace.norm_sq_eq] at hxsq
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hxsq
          dsimp only [z]
          nlinarith
        nlinarith [norm_nonneg z]
      refine ⟨z.arg, ?_⟩
      have hexp := Complex.norm_mul_exp_arg_mul_I z
      rw [hznorm] at hexp
      have hre : r * Real.cos z.arg = (x - c) 0 := by
        have := congrArg Complex.re hexp
        simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, z] using this
      have him : r * Real.sin z.arg = (x - c) 1 := by
        have := congrArg Complex.im hexp
        simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, z] using this
      ext i
      fin_cases i
      · simp [f, hre]
      · simp [f, him]
  rw [← hrange]
  exact isConnected_range hf_cont

private lemma isConnected_iUnion_common {α ι : Type*} [TopologicalSpace α]
    (s : ι → Set α) (i₀ : ι) (x₀ : α)
    (hconn : ∀ i, IsConnected (s i)) (hmem : ∀ i, x₀ ∈ s i) :
    IsConnected (⋃ i, s i) := by
  refine ⟨⟨x₀, Set.mem_iUnion.mpr ⟨i₀, hmem i₀⟩⟩, ?_⟩
  intro U V hU hV hcov ⟨a, haU, ha⟩ ⟨b, hbV, hb⟩
  rcases Set.mem_iUnion.mp haU with ⟨ia, hia⟩
  rcases Set.mem_iUnion.mp hbV with ⟨ib, hib⟩
  rcases hcov (Set.mem_iUnion.mpr ⟨i₀, hmem i₀⟩) with hxU | hxV
  · rcases (hconn ib).isPreconnected U V hU hV
        (fun z hz => hcov (Set.mem_iUnion.mpr ⟨ib, hz⟩))
        ⟨x₀, hmem ib, hxU⟩ ⟨b, hib, hb⟩ with ⟨w, hw1, hw2⟩
    exact ⟨w, Set.mem_iUnion.mpr ⟨ib, hw1⟩, hw2⟩
  · rcases (hconn ia).isPreconnected U V hU hV
        (fun z hz => hcov (Set.mem_iUnion.mpr ⟨ia, hz⟩))
        ⟨a, hia, ha⟩ ⟨x₀, hmem ia, hxV⟩ with ⟨w, hw1, hw2⟩
    exact ⟨w, Set.mem_iUnion.mpr ⟨ia, hw1⟩, hw2⟩

private lemma isConnected_exterior (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected {x : Plane | r < ‖x - c‖} := by
  let ray : Set Plane := (fun t : ℝ => c + t • e0) '' Set.Ioi r
  have hray_conn : IsConnected ray :=
    (isConnected_Ioi (a := r)).image _ (by fun_prop)
  have hray_sub : ray ⊆ {x : Plane | r < ‖x - c‖} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left, norm_smul, norm_e0, mul_one,
      Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hr ht)]
    exact ht
  have hunion : {x : Plane | r < ‖x - c‖} = ⋃ t : {t : ℝ // r < t}, (ray ∪ sphere c t.1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, mem_sphere_iff_norm]
    constructor
    · intro hx
      exact ⟨⟨‖x - c‖, hx⟩, Or.inr rfl⟩
    · rintro ⟨⟨t, ht⟩, hx | hx⟩
      · exact hray_sub hx
      · rwa [hx]
  rw [hunion]
  refine isConnected_iUnion_common _ ⟨r + 1, lt_add_one r⟩ (c + (r + 1) • e0) ?_ ?_
  · intro t
    have hsp := isConnected_sphere_plane c (lt_of_le_of_lt hr t.2)
    exact IsConnected.union ⟨c + t.1 • e0, ⟨t.1, t.2, rfl⟩,
      by simp [mem_sphere_iff_norm, norm_smul, norm_e0, abs_of_pos (lt_of_le_of_lt hr t.2)]⟩
      hray_conn hsp
  · intro _
    exact Or.inl ⟨r + 1, lt_add_one r, rfl⟩

private lemma not_isBounded_exterior (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ¬ Bornology.IsBounded {x : Plane | r < ‖x - c‖} := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_ball c
  let t : ℝ := max r R + 1
  have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_left r R]
  have hmem : c + t • e0 ∈ {x : Plane | r < ‖x - c‖} := by
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left, norm_smul, norm_e0, mul_one,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    dsimp [t]; linarith [le_max_left r R]
  have hlt := hR hmem
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e0, mul_one,
    Real.norm_eq_abs, abs_of_pos ht_pos] at hlt
  dsimp [t] at hlt
  linarith [le_max_right r R]

private lemma isConnected_punctured_ball :
    IsConnected (ball (0 : Plane) 1 \ {0}) := by
  let ray : Set Plane := (fun t : ℝ => t • e0) '' Set.Ioo (0 : ℝ) 1
  have hray_conn : IsConnected ray :=
    (isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).image _ (by fun_prop)
  have hray_sub : ray ⊆ ball (0 : Plane) 1 \ {0} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [mem_ball, dist_zero_right, norm_smul, norm_e0, abs_of_pos ht.1, ht.2]
    · intro h0
      have := congrArg norm h0
      simp [norm_smul, norm_e0, abs_of_pos ht.1] at this
      linarith [ht.1]
  have hunion : ball (0 : Plane) 1 \ {0} =
      ⋃ t : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1}, (ray ∪ sphere (0 : Plane) t.1) := by
    ext x
    simp only [Set.mem_sdiff, mem_ball, dist_zero_right, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_union, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨hx1, hx0⟩
      exact ⟨⟨‖x‖, norm_pos_iff.mpr hx0, hx1⟩, Or.inr rfl⟩
    · rintro ⟨⟨t, ht⟩, hx | hx⟩
      · have h := hray_sub hx
        exact ⟨mem_ball_zero_iff.mp h.1, h.2⟩
      · refine ⟨by rw [hx]; exact ht.2, fun h0 => ?_⟩
        rw [h0, norm_zero] at hx
        linarith [ht.1]
  rw [hunion]
  refine isConnected_iUnion_common _ ⟨1 / 2, by norm_num, by norm_num⟩ ((1 / 2 : ℝ) • e0) ?_ ?_
  · intro t
    have hsp := isConnected_sphere_plane 0 t.2.1
    exact IsConnected.union ⟨t.1 • e0, ⟨t.1, t.2, rfl⟩,
      by simp [norm_smul, norm_e0, abs_of_pos t.2.1]⟩
      hray_conn hsp
  · intro _
    exact Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma Lset_sphere_eq_closedBall :
    Lset (sphere (0 : Plane) 1) = closedBall (0 : Plane) 1 := by
  ext x
  simp only [Lset, Set.mem_union, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm,
    mem_closedBall_zero_iff]
  by_cases h1 : ‖x‖ = 1
  · simp [h1]
  · simp only [h1, false_or, not_false_eq_true, true_and]
    constructor
    · intro hb
      by_contra hgt
      push Not at hgt
      have hext_conn : IsConnected {y : Plane | 1 < ‖y - 0‖} :=
        isConnected_exterior 0 (by norm_num)
      have hext_sub : {y : Plane | 1 < ‖y - 0‖} ⊆ (sphere (0 : Plane) 1)ᶜ := by
        intro y hy
        simp only [Set.mem_ofPred_eq, sub_zero] at hy
        simp only [Set.mem_compl_iff, mem_sphere_zero_iff_norm]
        linarith
      have hmem : x ∈ {y : Plane | 1 < ‖y - 0‖} := by simpa using hgt
      have hsub : {y : Plane | 1 < ‖y - 0‖} ⊆ connectedComponentIn (sphere (0 : Plane) 1)ᶜ x :=
        hext_conn.isPreconnected.subset_connectedComponentIn hmem hext_sub
      exact not_isBounded_exterior 0 (by norm_num) (hb.subset hsub)
    · intro hle
      have hlt : ‖x‖ < 1 := lt_of_le_of_ne hle h1
      have hball_sub : ball (0 : Plane) 1 ⊆ (sphere (0 : Plane) 1)ᶜ := by
        intro y hy
        rw [mem_ball_zero_iff] at hy
        simp only [Set.mem_compl_iff, mem_sphere_zero_iff_norm]
        linarith
      have hcomp_sub : connectedComponentIn (sphere (0 : Plane) 1)ᶜ x ⊆ ball (0 : Plane) 1 := by
        intro y hy
        by_contra hnot
        rw [mem_ball_zero_iff, not_lt] at hnot
        have hy_compl : y ∈ (sphere (0 : Plane) 1)ᶜ := connectedComponentIn_subset _ _ hy
        simp only [Set.mem_compl_iff, mem_sphere_zero_iff_norm] at hy_compl
        have hy_gt : 1 < ‖y‖ := lt_of_le_of_ne hnot (Ne.symm hy_compl)
        have hconn := isConnected_connectedComponentIn_iff.mpr (hball_sub (mem_ball_zero_iff.mpr hlt))
        have himg : IsPreconnected (norm '' connectedComponentIn (sphere (0 : Plane) 1)ᶜ x) :=
          hconn.isPreconnected.image norm continuous_norm.continuousOn
        have h1mem : (1 : ℝ) ∈ norm '' connectedComponentIn (sphere (0 : Plane) 1)ᶜ x := by
          have hord := himg.ordConnected
          exact hord.out ⟨x, mem_connectedComponentIn (hball_sub (mem_ball_zero_iff.mpr hlt)), rfl⟩
            ⟨y, hy, rfl⟩ ⟨hlt.le, hy_gt.le⟩
        rcases h1mem with ⟨z, hz, hz1⟩
        exact connectedComponentIn_subset _ _ hz (by simpa [mem_sphere_zero_iff_norm] using hz1)
      exact isBounded_ball.subset hcomp_sub

-- ## Section 2: Explicit disk self-homeomorphism fixing the unit sphere pointwise

private noncomputable def diskShiftRad (p y : Plane) : ℝ :=
  let c := 1 - ‖p‖ ^ 2
  let b := inner ℝ (y - p) p
  (b + Real.sqrt (b ^ 2 + c * ‖y - p‖ ^ 2)) / c

private lemma diskShiftRad_bounds {p y : Plane} (hp : ‖p‖ < 1) (hy : ‖y‖ ≤ 1) :
    0 ≤ diskShiftRad p y ∧ diskShiftRad p y ≤ 1 ∧
      ‖y - (1 - diskShiftRad p y) • p‖ = diskShiftRad p y := by
  dsimp only [diskShiftRad]
  set c : ℝ := 1 - ‖p‖ ^ 2
  set w : Plane := y - p
  set b : ℝ := inner ℝ w p
  have hc : 0 < c := by dsimp [c]; nlinarith [norm_nonneg p]
  have hdisc : 0 ≤ b ^ 2 + c * ‖w‖ ^ 2 := by positivity
  set s : ℝ := Real.sqrt (b ^ 2 + c * ‖w‖ ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = b ^ 2 + c * ‖w‖ ^ 2 := Real.sq_sqrt hdisc
  set r : ℝ := (b + s) / c
  have hr_nn : 0 ≤ r := by
    have h1 : |b| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖w‖])
    have h2 : -b ≤ s := (neg_le_abs b).trans h1
    exact div_nonneg (by linarith) hc.le
  have hnorm_y : ‖y‖ ^ 2 = ‖w‖ ^ 2 + 2 * b + ‖p‖ ^ 2 := by
    have heq : y = w + p := by simp [w]
    conv_lhs => rw [heq]
    rw [norm_add_sq_real]
  have hcb_nn : 0 ≤ c - b := by
    have hcs : inner ℝ y p ≤ ‖y‖ * ‖p‖ := real_inner_le_norm y p
    have hbp : b = inner ℝ y p - ‖p‖ ^ 2 := by
      dsimp only [b, w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hprod : ‖y‖ * ‖p‖ ≤ 1 := by nlinarith [norm_nonneg y, norm_nonneg p]
    dsimp only [c]; linarith
  have hr_le : r ≤ 1 := by
    rw [div_le_one hc]
    have hsq_le : s ^ 2 ≤ (c - b) ^ 2 := by
      have : (c - b) ^ 2 - s ^ 2 = c * (1 - ‖y‖ ^ 2) := by
        rw [hs_sq]; dsimp only [c]; nlinarith [hnorm_y]
      have hy2 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      nlinarith
    nlinarith
  have hquad : c * r ^ 2 - 2 * b * r - ‖w‖ ^ 2 = 0 := by
    have hcr : c * r = b + s := mul_div_cancel₀ _ hc.ne'
    have h1 : (c * r - b) ^ 2 = b ^ 2 + c * ‖w‖ ^ 2 := by rw [hcr]; ring_nf; linarith [hs_sq]
    have h2 : c * (c * r ^ 2 - 2 * b * r - ‖w‖ ^ 2) = 0 := by nlinarith
    exact (mul_eq_zero.mp h2).resolve_left hc.ne'
  have hgnorm : ‖y - (1 - r) • p‖ = r := by
    have heq : y - (1 - r) • p = w + r • p := by
      dsimp only [w]; rw [sub_smul, one_smul]; abel
    rw [heq]
    have hsq : ‖w + r • p‖ ^ 2 = r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn,
        inner_smul_right, mul_pow]
      dsimp only [c] at hquad
      nlinarith
    nlinarith [norm_nonneg (w + r • p)]
  exact ⟨hr_nn, hr_le, hgnorm⟩

private lemma diskShiftRad_left_inv {p x : Plane} (hp : ‖p‖ < 1) :
    diskShiftRad p ((1 - ‖x‖) • p + x) = ‖x‖ := by
  dsimp only [diskShiftRad]
  set c : ℝ := 1 - ‖p‖ ^ 2
  have hc : 0 < c := by dsimp [c]; nlinarith [norm_nonneg p]
  have hw : (1 - ‖x‖) • p + x - p = x - ‖x‖ • p := by
    rw [sub_smul, one_smul]; abel
  rw [hw]
  set b : ℝ := inner ℝ (x - ‖x‖ • p) p
  have hb_eq : b = inner ℝ x p - ‖x‖ * ‖p‖ ^ 2 := by
    dsimp only [b]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  have hw_sq : ‖x - ‖x‖ • p‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖x‖ * inner ℝ x p + ‖x‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
      mul_pow]
    ring
  have hcb : c * ‖x‖ - b = ‖x‖ - inner ℝ x p := by
    dsimp only [c]; linarith [hb_eq]
  have hcb_nn : 0 ≤ c * ‖x‖ - b := by
    rw [hcb]
    have hcs : inner ℝ x p ≤ ‖x‖ * ‖p‖ := real_inner_le_norm x p
    nlinarith [norm_nonneg x]
  have hsq : b ^ 2 + c * ‖x - ‖x‖ • p‖ ^ 2 = (c * ‖x‖ - b) ^ 2 := by
    rw [hcb, hb_eq, hw_sq]; dsimp only [c]; ring
  rw [hsq, Real.sqrt_sq hcb_nn]
  field_simp [hc.ne']
  ring

private noncomputable def diskShift (p : Plane) (hp : ‖p‖ < 1) :
    closedBall (0 : Plane) 1 ≃ₜ closedBall (0 : Plane) 1 where
  toFun x := ⟨(1 - ‖x.1‖) • p + x.1, by
    rw [mem_closedBall_zero_iff]
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    calc ‖(1 - ‖x.1‖) • p + x.1‖
        ≤ ‖(1 - ‖x.1‖) • p‖ + ‖x.1‖ := norm_add_le _ _
      _ = (1 - ‖x.1‖) * ‖p‖ + ‖x.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ (1 - ‖x.1‖) * 1 + ‖x.1‖ := by nlinarith
      _ = 1 := by ring⟩
  invFun y := ⟨y.1 - (1 - diskShiftRad p y.1) • p, by
    rw [mem_closedBall_zero_iff]
    have h := diskShiftRad_bounds hp (mem_closedBall_zero_iff.mp y.2)
    linarith [h.2.1, h.2.2]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    rw [diskShiftRad_left_inv hp]
    abel
  right_inv y := by
    apply Subtype.ext
    dsimp only
    have h := diskShiftRad_bounds hp (mem_closedBall_zero_iff.mp y.2)
    rw [h.2.2]
    abel
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hrad : Continuous (fun y : closedBall (0 : Plane) 1 => diskShiftRad p y.1) := by
      unfold diskShiftRad
      fun_prop
    exact continuous_subtype_val.sub ((continuous_const.sub hrad).smul continuous_const)

private lemma diskShift_apply_sphere {p : Plane} (hp : ‖p‖ < 1) (x : closedBall (0 : Plane) 1)
    (hx : ‖x.1‖ = 1) : (diskShift p hp x : Plane) = x.1 := by
  simp [diskShift, hx]

private lemma diskShift_apply_zero {p : Plane} (hp : ‖p‖ < 1) :
    (diskShift p hp ⟨0, by simp⟩ : Plane) = p := by
  simp [diskShift]

-- ## Section 3: Circle inversion homeomorphism

private noncomputable def invAt (a x : Plane) : Plane :=
  (‖x - a‖ ^ 2)⁻¹ • (x - a)

private noncomputable def invFrom (a y : Plane) : Plane :=
  a + (‖y‖ ^ 2)⁻¹ • y

private lemma norm_invAt {a x : Plane} (hx : x ≠ a) : ‖invAt a x‖ = ‖x - a‖⁻¹ := by
  have hpos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  unfold invAt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp [hpos.ne']

private lemma invAt_ne_zero {a x : Plane} (hx : x ≠ a) : invAt a x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_invAt hx]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

private lemma norm_invFrom_sub {a y : Plane} (hy : y ≠ 0) : ‖invFrom a y - a‖ = ‖y‖⁻¹ := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  unfold invFrom
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp [hpos.ne']

private lemma invFrom_ne {a y : Plane} (hy : y ≠ 0) : invFrom a y ≠ a := by
  rw [← sub_ne_zero, ← norm_ne_zero_iff, norm_invFrom_sub hy]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hy)

private lemma invFrom_invAt {a x : Plane} (hx : x ≠ a) : invFrom a (invAt a x) = x := by
  have hne : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  unfold invFrom
  rw [norm_invAt hx]
  unfold invAt
  rw [smul_smul, inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 hne), one_smul, add_sub_cancel]

private lemma invAt_invFrom {a y : Plane} (hy : y ≠ 0) : invAt a (invFrom a y) = y := by
  have hne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  unfold invAt
  rw [norm_invFrom_sub hy]
  unfold invFrom
  rw [add_sub_cancel_left, smul_smul, inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 hne), one_smul]

private noncomputable def invHomeo (a : Plane) :
    ({x : Plane | x ≠ a} : Set Plane) ≃ₜ ({y : Plane | y ≠ 0} : Set Plane) where
  toFun x := ⟨invAt a x.1, invAt_ne_zero x.2⟩
  invFun y := ⟨invFrom a y.1, invFrom_ne y.2⟩
  left_inv x := Subtype.ext (invFrom_invAt x.2)
  right_inv y := Subtype.ext (invAt_invFrom y.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hsc : Continuous (fun x : ({x : Plane | x ≠ a} : Set Plane) => (‖x.1 - a‖ ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.2))
    exact hsc.smul (continuous_subtype_val.sub continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hsc : Continuous (fun y : ({y : Plane | y ≠ 0} : Set Plane) => (‖y.1‖ ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun y => pow_ne_zero 2 (norm_ne_zero_iff.mpr y.2)
    exact continuous_const.add (hsc.smul continuous_subtype_val)

-- ## Section 4: Circle inversion swaps bounded and unbounded sides of a Jordan curve

private lemma isOpen_comp_filter {K : Set Plane} (hK : IsClosed K) (p : Set Plane → Prop) :
    IsOpen {x : Plane | x ∉ K ∧ p (connectedComponentIn Kᶜ x)} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hx, hp⟩
  refine ⟨connectedComponentIn Kᶜ x, ?_, hK.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hx⟩
  intro y hy
  exact ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).symm ▸ hp⟩

private lemma inversion_swaps_sides
    (hL : ∀ {C D : Set Plane}, Nonempty (sphere (0 : Plane) 1 ≃ₜ C) →
      Nonempty (sphere (0 : Plane) 1 ≃ₜ D) → ∀ e : C ≃ₜ D,
        ∃ F : Lset C ≃ₜ Lset D, ∀ x : C, (F ⟨x, Or.inl x.property⟩ : Plane) = (e x : Plane))
    {C : Set Plane} (hC : Nonempty (sphere (0 : Plane) 1 ≃ₜ C)) :
    ∃ a : Plane, a ∉ C ∧
      (∀ x ∈ Rset C, x ≠ a) ∧
      Nonempty (sphere (0 : Plane) 1 ≃ₜ (invAt a '' C)) ∧
      (0 : Plane) ∈ Lset (invAt a '' C) ∧
      (0 : Plane) ∉ (invAt a '' C) ∧
      Lset (invAt a '' C) = (invAt a '' Rset C) ∪ {0} := by
  obtain ⟨φ⟩ := hC
  have hC_comp : IsCompact C := by
    have : CompactSpace (sphere (0 : Plane) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
    have : IsCompact (Set.range (Subtype.val ∘ φ)) :=
      isCompact_range (continuous_subtype_val.comp φ.continuous)
    have hr : Set.range (Subtype.val ∘ φ) = C := by
      ext x
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨s, rfl⟩; exact (φ s).2
      · intro hx; exact ⟨φ.symm ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩
    rwa [hr] at this
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hC_bdd : Bornology.IsBounded C := hC_comp.isBounded
  -- Extend φ to a homeomorphism closedBall 0 1 ≃ₜ Lset C
  obtain ⟨F0, hF0⟩ := hL ⟨Homeomorph.refl (sphere (0 : Plane) 1)⟩ ⟨φ⟩ φ
  let eBall : closedBall (0 : Plane) 1 ≃ₜ Lset (sphere (0 : Plane) 1) :=
    Homeomorph.setCongr Lset_sphere_eq_closedBall.symm
  let FC : closedBall (0 : Plane) 1 ≃ₜ Lset C := eBall.trans F0
  have hFC_sphere : ∀ s : sphere (0 : Plane) 1,
      (FC ⟨s.1, sphere_subset_closedBall s.2⟩ : Plane) = (φ s : Plane) := by
    intro s
    exact hF0 s
  let a : Plane := (FC ⟨0, by simp⟩ : Plane)
  have ha_mem_LC : a ∈ Lset C := (FC ⟨0, by simp⟩).2
  have ha_not_C : a ∉ C := by
    intro haC
    let s : sphere (0 : Plane) 1 := φ.symm ⟨a, haC⟩
    have h1 : (FC ⟨s.1, sphere_subset_closedBall s.2⟩ : Plane) = a := by
      rw [hFC_sphere s]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨a, haC⟩)
    have h2 : (⟨s.1, sphere_subset_closedBall s.2⟩ : closedBall (0 : Plane) 1) = ⟨0, by simp⟩ :=
      FC.injective (Subtype.ext h1)
    have h3 : s.1 = 0 := congrArg Subtype.val h2
    have h4 : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
    rw [h3, norm_zero] at h4
    norm_num at h4
  let V : Set Plane := {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}
  let U : Set Plane := {x | x ∉ C ∧ ¬ Bornology.IsBounded (connectedComponentIn Cᶜ x)}
  have hV_open : IsOpen V := isOpen_comp_filter hC_closed Bornology.IsBounded
  have hU_open : IsOpen U := isOpen_comp_filter hC_closed (fun s => ¬ Bornology.IsBounded s)
  have ha_mem_V : a ∈ V := by
    rcases ha_mem_LC with h | h
    · exact absurd h ha_not_C
    · exact h
  have hR_ne_a : ∀ x ∈ Rset C, x ≠ a := by
    intro x hx hxa
    subst hxa
    rcases hx with h | h
    · exact ha_not_C h
    · exact h.2 ha_mem_V.2
  -- Show V = (Subtype.val ∘ FC) '' (ball 0 1) and V \ {a} is connected
  have hV_eq_img : V = (fun p : closedBall (0 : Plane) 1 => (FC p : Plane)) ''
      {p : closedBall (0 : Plane) 1 | p.1 ∈ ball (0 : Plane) 1} := by
    ext x
    constructor
    · intro hxV
      have hxLC : x ∈ Lset C := Or.inr hxV
      let p : closedBall (0 : Plane) 1 := FC.symm ⟨x, hxLC⟩
      have hp_eq : (FC p : Plane) = x := congrArg Subtype.val (FC.apply_symm_apply ⟨x, hxLC⟩)
      refine ⟨p, ?_, hp_eq⟩
      change p.1 ∈ ball (0 : Plane) 1
      have hp_le : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne hp_le fun h1 => ?_
      have hs : p.1 ∈ sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.mpr h1
      have hxs : x = (φ ⟨p.1, hs⟩ : Plane) := by
        rw [← hp_eq]
        exact hFC_sphere ⟨p.1, hs⟩
      exact hxV.1 (hxs ▸ (φ ⟨p.1, hs⟩).2)
    · rintro ⟨p, hp, rfl⟩
      have hnotC : (FC p : Plane) ∉ C := by
        intro hmem
        let s : sphere (0 : Plane) 1 := φ.symm ⟨(FC p : Plane), hmem⟩
        have h1 : (FC ⟨s.1, sphere_subset_closedBall s.2⟩ : Plane) = (FC p : Plane) := by
          rw [hFC_sphere s]
          exact congrArg Subtype.val (φ.apply_symm_apply _)
        have h2 : (⟨s.1, sphere_subset_closedBall s.2⟩ : closedBall (0 : Plane) 1) = p :=
          FC.injective (Subtype.ext h1)
        have h3 : ‖p.1‖ = 1 := by
          rw [← congrArg Subtype.val h2]; exact mem_sphere_zero_iff_norm.mp s.2
        have h4 : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp
        linarith
      rcases (FC p).2 with h | h
      · exact absurd h hnotC
      · exact h
  have hVa_eq_img : V \ {a} = (fun p : closedBall (0 : Plane) 1 => (FC p : Plane)) ''
      {p : closedBall (0 : Plane) 1 | p.1 ∈ ball (0 : Plane) 1 \ {0}} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
    rw [hV_eq_img]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hne⟩
      refine ⟨p, ⟨hp, fun hp0 => hne ?_⟩, rfl⟩
      have : p = ⟨0, by simp⟩ := Subtype.ext hp0
      rw [this]
    · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, fun hEq => hp0 ?_⟩
      have : p = ⟨0, by simp⟩ := FC.injective (Subtype.ext hEq)
      exact congrArg Subtype.val this
  have hVa_conn : IsConnected (V \ {a}) := by
    classical
    let g : Plane → Plane := fun p =>
      if hp : p ∈ closedBall (0 : Plane) 1 then (FC ⟨p, hp⟩ : Plane) else 0
    have hg_cont : ContinuousOn g (ball (0 : Plane) 1 \ {0}) := by
      let emb : (ball (0 : Plane) 1 \ {0} : Set Plane) → closedBall (0 : Plane) 1 :=
        fun q => ⟨q.1, ball_subset_closedBall q.2.1⟩
      have hemb_cont : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (ball (0 : Plane) 1 \ {0}).domRestrict g = fun q => (FC (emb q) : Plane) := by
        funext q
        change (if hp : q.1 ∈ closedBall (0 : Plane) 1 then (FC ⟨q.1, hp⟩ : Plane) else 0) = (FC (emb q) : Plane)
        rw [dif_pos (ball_subset_closedBall q.2.1)]
      rw [heq]
      exact continuous_subtype_val.comp (FC.continuous.comp hemb_cont)
    have hVa_img2 : V \ {a} = g '' (ball (0 : Plane) 1 \ {0}) := by
      rw [hVa_eq_img]
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, hp, by dsimp only [g]; rw [dif_pos p.2]⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, ball_subset_closedBall hp.1⟩, hp, by dsimp only [g]; rw [dif_pos (ball_subset_closedBall hp.1)]⟩
    rw [hVa_img2]
    exact isConnected_punctured_ball.image g hg_cont
  -- Find r > 0 with ball a r ⊆ V and M > 0 with C ⊆ closedBall a M
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open a ha_mem_V
  obtain ⟨M0, hM0⟩ := hC_bdd.subset_ball a
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right M0 1]
  have hC_sub_M : C ⊆ closedBall a M := by
    intro x hx
    have h1 := hM0 hx
    rw [mem_ball] at h1
    rw [mem_closedBall]
    exact le_trans h1.le (le_max_left M0 1)
  let EM : Set Plane := {x : Plane | M < ‖x - a‖}
  have hEM_conn : IsConnected EM := isConnected_exterior a hM_pos.le
  have hEM_sub_Cc : EM ⊆ Cᶜ := by
    intro x hx hxC
    have h1 := hC_sub_M hxC
    rw [mem_closedBall, dist_eq_norm] at h1
    simp only [EM, Set.mem_ofPred_eq] at hx
    linarith
  have hEM_sub_U : EM ⊆ U := by
    intro x hx
    refine ⟨hEM_sub_Cc hx, fun hb => not_isBounded_exterior a hM_pos.le ?_⟩
    exact hb.subset (hEM_conn.isPreconnected.subset_connectedComponentIn hx hEM_sub_Cc)
  have hU_conn : IsConnected U := by
    let x0 : Plane := a + (M + 1) • e0
    have hx0_EM : x0 ∈ EM := by
      simp [EM, x0, norm_smul, norm_e0, abs_of_pos (by linarith : 0 < M + 1)]
    have hU_eq : U = connectedComponentIn Cᶜ x0 := by
      ext x
      constructor
      · intro hxU
        have hnotbdd : ¬ Bornology.IsBounded (connectedComponentIn Cᶜ x) := hxU.2
        have hex : ∃ z ∈ connectedComponentIn Cᶜ x, z ∈ EM := by
          by_contra hno
          push Not at hno
          apply hnotbdd
          refine (isBounded_closedBall (x := a) (r := M)).subset ?_
          intro z hz
          have := hno z hz
          simp only [EM, Set.mem_ofPred_eq, not_lt] at this
          rwa [mem_closedBall, dist_eq_norm]
        obtain ⟨z, hz_comp, hz_EM⟩ := hex
        have h1 : connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ z := connectedComponentIn_eq hz_comp
        have h2 : connectedComponentIn Cᶜ z = connectedComponentIn Cᶜ x0 := by
          have hz0 : z ∈ connectedComponentIn Cᶜ x0 :=
            hEM_conn.isPreconnected.subset_connectedComponentIn hx0_EM hEM_sub_Cc hz_EM
          exact (connectedComponentIn_eq hz0).symm
        rw [← h2, ← h1]
        exact mem_connectedComponentIn hxU.1
      · intro hx
        refine ⟨connectedComponentIn_subset _ _ hx, ?_⟩
        rw [← connectedComponentIn_eq hx]
        exact (hEM_sub_U hx0_EM).2
    rw [hU_eq]
    exact isConnected_connectedComponentIn_iff.mpr (hEM_sub_Cc hx0_EM)
  -- Now study C' = invAt a '' C
  let C' : Set Plane := invAt a '' C
  have h0_not_C' : (0 : Plane) ∉ C' := by
    rintro ⟨x, hxC, hx0⟩
    exact invAt_ne_zero (fun h => by subst h; exact ha_not_C hxC) hx0
  have hC'_homeo : Nonempty (sphere (0 : Plane) 1 ≃ₜ C') := by
    let ψ : C ≃ₜ C' :=
      { toFun := fun x => ⟨invAt a x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨invFrom a y.1, by
          rcases y.2 with ⟨x, hxC, hxy⟩
          rw [← hxy, invFrom_invAt (fun h => by subst h; exact ha_not_C hxC)]
          exact hxC⟩
        left_inv := fun x => Subtype.ext (invFrom_invAt (fun h => by exact ha_not_C (h ▸ x.2)))
        right_inv := fun y => Subtype.ext (invAt_invFrom (fun h => by exact h0_not_C' (h ▸ y.2)))
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have h1 : (fun x : C => invAt a x.1) =
              fun x : C => (invHomeo a ⟨x.1, fun h => ha_not_C (h ▸ x.2)⟩ : Plane) := rfl
          rw [h1]
          exact continuous_subtype_val.comp
            ((invHomeo a).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          have h1 : (fun y : C' => invFrom a y.1) =
              fun y : C' => ((invHomeo a).symm ⟨y.1, fun h => h0_not_C' (h ▸ y.2)⟩ : Plane) := rfl
          rw [h1]
          exact continuous_subtype_val.comp
            ((invHomeo a).symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) }
    exact ⟨φ.trans ψ⟩
  let Wout : Set Plane := invAt a '' (V \ {a})
  let Win : Set Plane := (invAt a '' U) ∪ {0}
  have hinv_cont_on : ∀ S : Set Plane, a ∉ S → ContinuousOn (invAt a) S := by
    intro S haS
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp
      ((invHomeo a).continuous.comp (Continuous.subtype_mk continuous_subtype_val (by
        intro x h; exact haS (h ▸ x.2))))
  have hWout_conn : IsConnected Wout :=
    hVa_conn.image (invAt a) (hinv_cont_on (V \ {a}) (fun h => h.2 rfl))
  have hWout_sub_compl : Wout ⊆ C'ᶜ := by
    rintro _ ⟨x, hxVa, rfl⟩ ⟨z, hzC, hxz⟩
    have hxa : x ≠ a := hxVa.2
    have hza : z ≠ a := fun h => ha_not_C (h ▸ hzC)
    have : z = x := by
      have := congrArg (invFrom a) hxz
      rwa [invFrom_invAt hza, invFrom_invAt hxa] at this
    exact hxVa.1.1 (this ▸ hzC)
  have hWout_unbdd : ¬ Bornology.IsBounded Wout := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_ball (0 : Plane)
    let t : ℝ := min (r / 2) ((max R 1 + 1)⁻¹)
    have ht_pos : 0 < t := by
      dsimp only [t]
      apply lt_min (by linarith)
      have : 0 < max R 1 + 1 := by linarith [le_max_right R 1]
      exact inv_pos.mpr this
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hx_ball : a + t • e0 ∈ ball a r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e0, mul_one,
        Real.norm_eq_abs, abs_of_pos ht_pos]
      exact ht_lt_r
    have hx_ne : a + t • e0 ≠ a := by
      intro h
      have := congrArg (fun p => ‖p - a‖) h
      simp [norm_smul, norm_e0, abs_of_pos ht_pos] at this
      linarith
    have hy_mem : invAt a (a + t • e0) ∈ Wout := ⟨a + t • e0, ⟨hr_sub hx_ball, hx_ne⟩, rfl⟩
    have hlt := hR hy_mem
    rw [mem_ball_zero_iff, norm_invAt hx_ne, add_sub_cancel_left, norm_smul, norm_e0, mul_one,
      Real.norm_eq_abs, abs_of_pos ht_pos] at hlt
    have htle : t ≤ (max R 1 + 1)⁻¹ := min_le_right _ _
    have hinv : max R 1 + 1 ≤ t⁻¹ := by
      have hpos1 : 0 < max R 1 + 1 := by linarith [le_max_right R 1]
      rw [le_inv_comm₀ hpos1 ht_pos]
      exact htle
    linarith [le_max_left R 1]
  have hWout_open : IsOpen Wout := by
    have hopen_sub : IsOpen {p : ({x : Plane | x ≠ a} : Set Plane) | p.1 ∈ V \ {a}} :=
      (hV_open.sdiff isClosed_singleton).preimage continuous_subtype_val
    have himg_open : IsOpen ((invHomeo a) '' {p : ({x : Plane | x ≠ a} : Set Plane) | p.1 ∈ V \ {a}}) :=
      (invHomeo a).isOpenMap _ hopen_sub
    have hopen_zero : IsOpen ({y : Plane | y ≠ 0} : Set Plane) := isClosed_singleton.isOpen_compl
    have hemb : IsOpenEmbedding (Subtype.val : ({y : Plane | y ≠ 0} : Set Plane) → Plane) :=
      hopen_zero.isOpenEmbedding_subtypeVal
    have hEq : Wout = Subtype.val '' ((invHomeo a) '' {p : ({x : Plane | x ≠ a} : Set Plane) | p.1 ∈ V \ {a}}) := by
      ext y
      simp only [Wout, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨x, hxVa, rfl⟩
        exact ⟨invAt a x, invAt_ne_zero hxVa.2, ⟨x, hxVa.2, hxVa, rfl⟩, rfl⟩
      · rintro ⟨_, _, ⟨x, _, hxVa, h1⟩, rfl⟩
        exact ⟨x, hxVa, congrArg Subtype.val h1⟩
    rw [hEq]
    exact hemb.isOpenMap _ himg_open
  have hball_sub_Win : ball (0 : Plane) M⁻¹ ⊆ Win := by
    intro y hy
    by_cases hy0 : y = 0
    · exact Or.inr hy0
    · left
      rw [mem_ball_zero_iff] at hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hx_EM : invFrom a y ∈ EM := by
        simp only [EM, Set.mem_ofPred_eq, norm_invFrom_sub hy0]
        exact (lt_inv_comm₀ hM_pos hy_pos).mpr hy
      exact ⟨invFrom a y, hEM_sub_U hx_EM, invAt_invFrom hy0⟩
  have hWin_eq_union : Win = (invAt a '' U) ∪ ball (0 : Plane) M⁻¹ := by
    apply subset_antisymm
    · rintro y (hy | rfl)
      · exact Or.inl hy
      · exact Or.inr (mem_ball_self (inv_pos.mpr hM_pos))
    · rintro y (hy | hy)
      · exact Or.inl hy
      · exact hball_sub_Win hy
  have hWin_conn : IsConnected Win := by
    rw [hWin_eq_union]
    have ha_not_U : a ∉ U := fun h => h.2 ha_mem_V.2
    have h1 : IsConnected (invAt a '' U) := hU_conn.image (invAt a) (hinv_cont_on U ha_not_U)
    have h2 : IsConnected (ball (0 : Plane) M⁻¹) :=
      (convex_ball (0 : Plane) M⁻¹).isConnected (nonempty_ball.mpr (inv_pos.mpr hM_pos))
    let w0 : Plane := (2 * M)⁻¹ • e0
    have hw0_ball : w0 ∈ ball (0 : Plane) M⁻¹ := by
      rw [mem_ball_zero_iff, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact inv_strictAnti₀ hM_pos (by linarith)
    have hw0_ne : w0 ≠ 0 := by
      intro h
      have hnorm := congrArg norm h
      simp [w0, norm_smul, norm_e0] at hnorm
      exact hM_pos.ne' hnorm
    have hw0_invU : w0 ∈ invAt a '' U := by
      have hx_EM : invFrom a w0 ∈ EM := by
        simp only [EM, Set.mem_ofPred_eq, norm_invFrom_sub hw0_ne]
        rw [mem_ball_zero_iff] at hw0_ball
        exact (lt_inv_comm₀ hM_pos (norm_pos_iff.mpr hw0_ne)).mpr hw0_ball
      exact ⟨invFrom a w0, hEM_sub_U hx_EM, invAt_invFrom hw0_ne⟩
    exact IsConnected.union ⟨w0, hw0_invU, hw0_ball⟩ h1 h2
  have hWin_bdd : Bornology.IsBounded Win := by
    refine isBounded_closedBall (x := (0 : Plane)) (r := r⁻¹).subset ?_
    rintro y (⟨x, hxU, rfl⟩ | rfl)
    · rw [mem_closedBall_zero_iff]
      have hx_not_ball : x ∉ ball a r := fun hb => hxU.2 (hr_sub hb).2
      rw [mem_ball, dist_eq_norm, not_lt] at hx_not_ball
      have hxa : x ≠ a := fun h => by subst h; simp at hx_not_ball; linarith
      rw [norm_invAt hxa]
      exact inv_anti₀ hr_pos hx_not_ball
    · rw [mem_closedBall_zero_iff, norm_zero]
      exact inv_nonneg.mpr hr_pos.le
  have hWin_sub_compl : Win ⊆ C'ᶜ := by
    rintro y (⟨x, hxU, rfl⟩ | rfl)
    · rintro ⟨z, hzC, hxz⟩
      have hxa : x ≠ a := fun h => hxU.2 (h ▸ ha_mem_V.2)
      have hza : z ≠ a := fun h => ha_not_C (h ▸ hzC)
      have : z = x := by
        have := congrArg (invFrom a) hxz
        rwa [invFrom_invAt hza, invFrom_invAt hxa] at this
      exact hxU.1 (this ▸ hzC)
    · exact h0_not_C'
  have hWin_disj_Wout : Disjoint Win Wout := by
    rw [Set.disjoint_left]
    rintro y (⟨x, hxU, rfl⟩ | rfl) ⟨z, hzVa, hzx⟩
    · have hxa : x ≠ a := fun h => hxU.2 (h ▸ ha_mem_V.2)
      have hza : z ≠ a := hzVa.2
      have : z = x := by
        have := congrArg (invFrom a) hzx
        rwa [invFrom_invAt hza, invFrom_invAt hxa] at this
      exact hxU.2 (this ▸ hzVa.1.2)
    · exact invAt_ne_zero hzVa.2 hzx
  have hcompl_eq : C'ᶜ = Win ∪ Wout := by
    ext y
    constructor
    · intro hy
      by_cases hy0 : y = 0
      · exact Or.inl (Or.inr hy0)
      · let x := invFrom a y
        have hxa : x ≠ a := invFrom_ne hy0
        have hxC : x ∉ C := fun hxC => hy ⟨x, hxC, invAt_invFrom hy0⟩
        by_cases hxb : Bornology.IsBounded (connectedComponentIn Cᶜ x)
        · exact Or.inr ⟨x, ⟨⟨hxC, hxb⟩, hxa⟩, invAt_invFrom hy0⟩
        · exact Or.inl (Or.inl ⟨x, ⟨hxC, hxb⟩, invAt_invFrom hy0⟩)
    · rintro (hy | hy)
      · exact hWin_sub_compl hy
      · exact hWout_sub_compl hy
  have hWin_comp : ∀ y ∈ Win, connectedComponentIn C'ᶜ y = Win := by
    intro y hy
    apply subset_antisymm
    · intro z hz
      by_contra hz_not
      have hz_compl : z ∈ C'ᶜ := connectedComponentIn_subset _ _ hz
      rw [hcompl_eq] at hz_compl
      have hz_Wout : z ∈ Wout := hz_compl.resolve_left hz_not
      have hconn := isConnected_connectedComponentIn_iff.mpr (hWin_sub_compl hy)
      have hsub_union : connectedComponentIn C'ᶜ y ⊆ Win ∪ Wout := hcompl_eq ▸ connectedComponentIn_subset _ _
      have hWin_open : IsOpen Win := by
        rw [hWin_eq_union]
        have hinvU_open : IsOpen (invAt a '' U) := by
          have hopen_sub : IsOpen {p : ({x : Plane | x ≠ a} : Set Plane) | p.1 ∈ U} :=
            hU_open.preimage continuous_subtype_val
          have himg_open := (invHomeo a).isOpenMap _ hopen_sub
          have hemb : IsOpenEmbedding (Subtype.val : ({y : Plane | y ≠ 0} : Set Plane) → Plane) :=
            isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
          have hEq : invAt a '' U = Subtype.val '' ((invHomeo a) '' {p : ({x : Plane | x ≠ a} : Set Plane) | p.1 ∈ U}) := by
            ext w
            simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
            constructor
            · rintro ⟨x, hxU, rfl⟩
              have hxa : x ≠ a := fun h => hxU.2 (h ▸ ha_mem_V.2)
              exact ⟨invAt a x, invAt_ne_zero hxa, ⟨x, hxa, hxU, rfl⟩, rfl⟩
            · rintro ⟨_, _, ⟨x, _, hxU, h1⟩, rfl⟩
              exact ⟨x, hxU, congrArg Subtype.val h1⟩
          rw [hEq]
          exact hemb.isOpenMap _ himg_open
        exact hinvU_open.union isOpen_ball
      have hsplit := hconn.isPreconnected Win Wout hWin_open hWout_open hsub_union
        ⟨y, mem_connectedComponentIn (hWin_sub_compl hy), hy⟩ ⟨z, hz, hz_Wout⟩
      rcases hsplit with ⟨w, _, hw1, hw2⟩
      exact Set.disjoint_left.mp hWin_disj_Wout hw1 hw2
    · exact hWin_conn.isPreconnected.subset_connectedComponentIn hy hWin_sub_compl
  have hLC'_eq : Lset C' = (invAt a '' Rset C) ∪ {0} := by
    have hR_img : (invAt a '' Rset C) ∪ {0} = C' ∪ Win := by
      simp only [Rset, C', Win, Set.image_union, Set.union_assoc]
      rfl
    rw [hR_img]
    ext y
    simp only [Lset, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hyC' : y ∈ C'
    · simp [hyC']
    · simp only [hyC', false_or, not_false_eq_true, true_and]
      have hy_compl : y ∈ C'ᶜ := hyC'
      rw [hcompl_eq] at hy_compl
      rcases hy_compl with hyWin | hyWout
      · simp only [hyWin, iff_true]
        rw [hWin_comp y hyWin]
        exact hWin_bdd
      · have hy_not_Win : y ∉ Win := fun h => Set.disjoint_left.mp hWin_disj_Wout h hyWout
        simp only [hy_not_Win, iff_false]
        intro hb
        exact hWout_unbdd (hb.subset (hWout_conn.isPreconnected.subset_connectedComponentIn hyWout hWout_sub_compl))
  refine ⟨a, ha_not_C, hR_ne_a, hC'_homeo, ?_, h0_not_C', hLC'_eq⟩
  rw [hLC'_eq]
  exact Or.inr rfl

-- ## Section 5: Main theorem

private theorem main_proof : OMA.R_mo_510489_R1_H1_R1.H2 := by
  intro hL C D hC hD e
  obtain ⟨a, ha_not_C, hRC_ne_a, hC', h0_LC', h0_not_C', hLC'_eq⟩ := inversion_swaps_sides hL hC
  obtain ⟨b, hb_not_D, hRD_ne_b, hD', h0_LD', h0_not_D', hLD'_eq⟩ := inversion_swaps_sides hL hD
  let C' : Set Plane := invAt a '' C
  let D' : Set Plane := invAt b '' D
  have hinvFrom_C : ∀ y : C', invFrom a y.1 ∈ C := by
    intro y
    rcases y.2 with ⟨x0, hx0, hxy⟩
    rw [← hxy, invFrom_invAt (fun h => by subst h; exact ha_not_C hx0)]
    exact hx0
  have hinvFrom_D : ∀ z : D', invFrom b z.1 ∈ D := by
    intro z
    rcases z.2 with ⟨w0, hw0, hwz⟩
    rw [← hwz, invFrom_invAt (fun h => by subst h; exact hb_not_D hw0)]
    exact hw0
  -- Build induced boundary homeomorphism e' : C' ≃ₜ D'
  let e' : C' ≃ₜ D' :=
    { toFun := fun y =>
        let x : C := ⟨invFrom a y.1, hinvFrom_C y⟩
        ⟨invAt b (e x : Plane), ⟨(e x : Plane), (e x).2, rfl⟩⟩
      invFun := fun z =>
        let w : D := ⟨invFrom b z.1, hinvFrom_D z⟩
        ⟨invAt a (e.symm w : Plane), ⟨(e.symm w : Plane), (e.symm w).2, rfl⟩⟩
      left_inv := fun y => by
        apply Subtype.ext
        dsimp only
        let x : C := ⟨invFrom a y.1, hinvFrom_C y⟩
        have he_ne : (e x : Plane) ≠ b := fun h => hb_not_D (h ▸ (e x).2)
        have h1 : (⟨invFrom b (invAt b (e x : Plane)),
            hinvFrom_D ⟨invAt b (e x : Plane), ⟨(e x : Plane), (e x).2, rfl⟩⟩⟩ : D) = e x :=
          Subtype.ext (invFrom_invAt he_ne)
        rw [h1, e.symm_apply_apply]
        exact invAt_invFrom (fun h => h0_not_C' (h ▸ y.2))
      right_inv := fun z => by
        apply Subtype.ext
        dsimp only
        let w : D := ⟨invFrom b z.1, hinvFrom_D z⟩
        have he_ne : (e.symm w : Plane) ≠ a := fun h => ha_not_C (h ▸ (e.symm w).2)
        have h1 : (⟨invFrom a (invAt a (e.symm w : Plane)),
            hinvFrom_C ⟨invAt a (e.symm w : Plane), ⟨(e.symm w : Plane), (e.symm w).2, rfl⟩⟩⟩ : C) =
            e.symm w :=
          Subtype.ext (invFrom_invAt he_ne)
        rw [h1, e.apply_symm_apply]
        exact invAt_invFrom (fun h => h0_not_D' (h ▸ z.2))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hinvC : Continuous (fun y : C' => (⟨invFrom a y.1, hinvFrom_C y⟩ : C)) := by
          refine Continuous.subtype_mk ?_ _
          have : (fun y : C' => invFrom a y.1) =
              fun y : C' => ((invHomeo a).symm ⟨y.1, fun h => h0_not_C' (h ▸ y.2)⟩ : Plane) := rfl
          rw [this]
          exact continuous_subtype_val.comp
            ((invHomeo a).symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
        have hmap : Continuous (fun y : C' =>
            (⟨(e ⟨invFrom a y.1, hinvFrom_C y⟩ : Plane), fun h => hb_not_D (h ▸ (e _).2)⟩ :
              {x : Plane | x ≠ b})) :=
          Continuous.subtype_mk (continuous_subtype_val.comp (e.continuous.comp hinvC)) _
        exact continuous_subtype_val.comp ((invHomeo b).continuous.comp hmap)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hinvD : Continuous (fun z : D' => (⟨invFrom b z.1, hinvFrom_D z⟩ : D)) := by
          refine Continuous.subtype_mk ?_ _
          have : (fun z : D' => invFrom b z.1) =
              fun z : D' => ((invHomeo b).symm ⟨z.1, fun h => h0_not_D' (h ▸ z.2)⟩ : Plane) := rfl
          rw [this]
          exact continuous_subtype_val.comp
            ((invHomeo b).symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
        have hmap : Continuous (fun z : D' =>
            (⟨(e.symm ⟨invFrom b z.1, hinvFrom_D z⟩ : Plane), fun h => ha_not_C (h ▸ (e.symm _).2)⟩ :
              {x : Plane | x ≠ a})) :=
          Continuous.subtype_mk (continuous_subtype_val.comp (e.symm.continuous.comp hinvD)) _
        exact continuous_subtype_val.comp ((invHomeo a).continuous.comp hmap) }
  -- Extend e' to F' : Lset C' ≃ₜ Lset D'
  obtain ⟨F', hF'⟩ := hL hC' hD' e'
  -- Get a homeomorphism FD' : closedBall 0 1 ≃ₜ Lset D' extending φD'
  obtain ⟨φD'⟩ := hD'
  obtain ⟨F0D, hF0D⟩ := hL ⟨Homeomorph.refl (sphere (0 : Plane) 1)⟩ ⟨φD'⟩ φD'
  let FD' : closedBall (0 : Plane) 1 ≃ₜ Lset D' :=
    (Homeomorph.setCongr Lset_sphere_eq_closedBall.symm).trans F0D
  have hFD'_sphere : ∀ s : sphere (0 : Plane) 1,
      (FD' ⟨s.1, sphere_subset_closedBall s.2⟩ : Plane) = (φD' s : Plane) := fun s => hF0D s
  -- Preimages of F'(0) and 0 lie in the open ball 0 1
  have hF'0_not_D' : (F' ⟨0, h0_LC'⟩ : Plane) ∉ D' := by
    intro hmem
    let y : C' := e'.symm ⟨(F' ⟨0, h0_LC'⟩ : Plane), hmem⟩
    have h1 : (F' ⟨y.1, Or.inl y.2⟩ : Plane) = (F' ⟨0, h0_LC'⟩ : Plane) := by
      rw [hF' y]
      exact congrArg Subtype.val (e'.apply_symm_apply _)
    have h2 : (⟨y.1, Or.inl y.2⟩ : Lset C') = ⟨0, h0_LC'⟩ := F'.injective (Subtype.ext h1)
    have hval : y.1 = 0 := congrArg Subtype.val h2
    exact h0_not_C' (hval ▸ y.2)
  have hpre_ball : ∀ w : Lset D', (w : Plane) ∉ D' → ‖(FD'.symm w : Plane)‖ < 1 := by
    intro w hw
    have hle : ‖(FD'.symm w : Plane)‖ ≤ 1 := mem_closedBall_zero_iff.mp (FD'.symm w).2
    refine lt_of_le_of_ne hle fun h1 => ?_
    have hs : (FD'.symm w : Plane) ∈ sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.mpr h1
    have hEq : (w : Plane) = (φD' ⟨(FD'.symm w : Plane), hs⟩ : Plane) := by
      have h2 := hFD'_sphere ⟨(FD'.symm w : Plane), hs⟩
      have h3 : (⟨(FD'.symm w : Plane), sphere_subset_closedBall hs⟩ : closedBall (0 : Plane) 1) = FD'.symm w :=
        Subtype.ext rfl
      rw [h3] at h2
      rw [← h2]
      exact (congrArg Subtype.val (FD'.apply_symm_apply w)).symm
    exact hw (hEq ▸ (φD' _).2)
  let u : Plane := (FD'.symm (F' ⟨0, h0_LC'⟩) : Plane)
  let v : Plane := (FD'.symm ⟨0, h0_LD'⟩ : Plane)
  have hu : ‖u‖ < 1 := hpre_ball (F' ⟨0, h0_LC'⟩) hF'0_not_D'
  have hv : ‖v‖ < 1 := hpre_ball ⟨0, h0_LD'⟩ h0_not_D'
  let ψ : closedBall (0 : Plane) 1 ≃ₜ closedBall (0 : Plane) 1 :=
    (diskShift u hu).symm.trans (diskShift v hv)
  let Φ : Lset D' ≃ₜ Lset D' := (FD'.symm.trans ψ).trans FD'
  have hΦ_fix : ∀ w : D', (Φ ⟨w.1, Or.inl w.2⟩ : Plane) = w.1 := by
    intro w
    let s : sphere (0 : Plane) 1 := φD'.symm w
    have h1 : FD' ⟨s.1, sphere_subset_closedBall s.2⟩ = ⟨w.1, Or.inl w.2⟩ := by
      apply Subtype.ext
      rw [hFD'_sphere s]
      exact congrArg Subtype.val (φD'.apply_symm_apply w)
    have h2 : FD'.symm ⟨w.1, Or.inl w.2⟩ = ⟨s.1, sphere_subset_closedBall s.2⟩ := by
      rw [← h1, FD'.symm_apply_apply]
    have hs1 : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
    have hψs : ψ ⟨s.1, sphere_subset_closedBall s.2⟩ = ⟨s.1, sphere_subset_closedBall s.2⟩ := by
      let sp : closedBall (0 : Plane) 1 := ⟨s.1, sphere_subset_closedBall s.2⟩
      change diskShift v hv ((diskShift u hu).symm sp) = sp
      have hsu : diskShift u hu sp = sp := Subtype.ext (diskShift_apply_sphere hu sp hs1)
      have hsu' : (diskShift u hu).symm sp = sp := by
        calc (diskShift u hu).symm sp = (diskShift u hu).symm (diskShift u hu sp) := by rw [hsu]
          _ = sp := (diskShift u hu).symm_apply_apply sp
      rw [hsu']
      exact Subtype.ext (diskShift_apply_sphere hv sp hs1)
    have hΦw : Φ ⟨w.1, Or.inl w.2⟩ = ⟨w.1, Or.inl w.2⟩ := by
      change FD' (ψ (FD'.symm ⟨w.1, Or.inl w.2⟩)) = ⟨w.1, Or.inl w.2⟩
      rw [h2, hψs, h1]
    exact congrArg Subtype.val hΦw
  have hΦ_0 : Φ (F' ⟨0, h0_LC'⟩) = ⟨0, h0_LD'⟩ := by
    change FD' (diskShift v hv ((diskShift u hu).symm (FD'.symm (F' ⟨0, h0_LC'⟩)))) = ⟨0, h0_LD'⟩
    have h1 : (diskShift u hu).symm (FD'.symm (F' ⟨0, h0_LC'⟩)) = ⟨0, by simp⟩ := by
      have hu_eq : diskShift u hu ⟨0, by simp⟩ = FD'.symm (F' ⟨0, h0_LC'⟩) :=
        Subtype.ext (diskShift_apply_zero hu)
      rw [← hu_eq, (diskShift u hu).symm_apply_apply]
    rw [h1]
    have hv_eq : diskShift v hv ⟨0, by simp⟩ = FD'.symm ⟨0, h0_LD'⟩ :=
      Subtype.ext (diskShift_apply_zero hv)
    rw [hv_eq, FD'.apply_symm_apply]
  let F'' : Lset C' ≃ₜ Lset D' := F'.trans Φ
  have hF''_0 : F'' ⟨0, h0_LC'⟩ = ⟨0, h0_LD'⟩ := hΦ_0
  have hF''_bdry : ∀ y : C', (F'' ⟨y.1, Or.inl y.2⟩ : Plane) = (e' y : Plane) := by
    intro y
    change (Φ (F' ⟨y.1, Or.inl y.2⟩) : Plane) = (e' y : Plane)
    have h1 : F' ⟨y.1, Or.inl y.2⟩ = ⟨(e' y : Plane), Or.inl (e' y).2⟩ := Subtype.ext (hF' y)
    rw [h1]
    exact hΦ_fix (e' y)
  -- Conjugate F'' back by circle inversions to get G : Rset C ≃ₜ Rset D
  have hinv_RC_mem : ∀ x : Rset C, invAt a x.1 ∈ Lset C' := by
    intro x; rw [hLC'_eq]; exact Or.inl ⟨x.1, x.2, rfl⟩
  have hinv_RD_mem : ∀ w : Rset D, invAt b w.1 ∈ Lset D' := by
    intro w; rw [hLD'_eq]; exact Or.inl ⟨w.1, w.2, rfl⟩
  have hF''_ne0 : ∀ x : Rset C, (F'' ⟨invAt a x.1, hinv_RC_mem x⟩ : Plane) ≠ 0 := by
    intro x h0
    have h1 : F'' ⟨invAt a x.1, hinv_RC_mem x⟩ = F'' ⟨0, h0_LC'⟩ := by
      rw [hF''_0]; exact Subtype.ext h0
    have h2 : invAt a x.1 = 0 := congrArg Subtype.val (F''.injective h1)
    exact invAt_ne_zero (hRC_ne_a x.1 x.2) h2
  have hF''symm_ne0 : ∀ w : Rset D, (F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ : Plane) ≠ 0 := by
    intro w h0
    have h1 : F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ = ⟨0, h0_LC'⟩ := Subtype.ext h0
    have h2 : (⟨invAt b w.1, hinv_RD_mem w⟩ : Lset D') = ⟨0, h0_LD'⟩ := by
      have := congrArg F'' h1
      rwa [F''.apply_symm_apply, hF''_0] at this
    exact invAt_ne_zero (hRD_ne_b w.1 w.2) (congrArg Subtype.val h2)
  have hF''_to_RD : ∀ x : Rset C, invFrom b (F'' ⟨invAt a x.1, hinv_RC_mem x⟩ : Plane) ∈ Rset D := by
    intro x
    have hmem : (F'' ⟨invAt a x.1, hinv_RC_mem x⟩ : Plane) ∈ (invAt b '' Rset D) ∪ {0} :=
      hLD'_eq ▸ (F'' ⟨invAt a x.1, hinv_RC_mem x⟩).2
    rcases hmem with ⟨w, hw, hEq⟩ | h0
    · rw [← hEq, invFrom_invAt (hRD_ne_b w hw)]; exact hw
    · exact absurd h0 (hF''_ne0 x)
  have hF''_to_RC : ∀ w : Rset D, invFrom a (F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ : Plane) ∈ Rset C := by
    intro w
    have hmem : (F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ : Plane) ∈ (invAt a '' Rset C) ∪ {0} :=
      hLC'_eq ▸ (F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩).2
    rcases hmem with ⟨x, hx, hEq⟩ | h0
    · rw [← hEq, invFrom_invAt (hRC_ne_a x hx)]; exact hx
    · exact absurd h0 (hF''symm_ne0 w)
  let G : Rset C ≃ₜ Rset D :=
    { toFun := fun x => ⟨invFrom b (F'' ⟨invAt a x.1, hinv_RC_mem x⟩ : Plane), hF''_to_RD x⟩
      invFun := fun w => ⟨invFrom a (F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ : Plane), hF''_to_RC w⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        have h1 : (⟨invAt b (invFrom b (F'' ⟨invAt a x.1, hinv_RC_mem x⟩ : Plane)),
            hinv_RD_mem ⟨invFrom b (F'' ⟨invAt a x.1, hinv_RC_mem x⟩ : Plane), hF''_to_RD x⟩⟩ : Lset D') =
            F'' ⟨invAt a x.1, hinv_RC_mem x⟩ := Subtype.ext (invAt_invFrom (hF''_ne0 x))
        rw [h1, F''.symm_apply_apply]
        exact invFrom_invAt (hRC_ne_a x.1 x.2)
      right_inv := fun w => by
        apply Subtype.ext
        dsimp only
        have h1 : (⟨invAt a (invFrom a (F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ : Plane)),
            hinv_RC_mem ⟨invFrom a (F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ : Plane), hF''_to_RC w⟩⟩ : Lset C') =
            F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ := Subtype.ext (invAt_invFrom (hF''symm_ne0 w))
        rw [h1, F''.apply_symm_apply]
        exact invFrom_invAt (hRD_ne_b w.1 w.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun x : Rset C => (⟨invAt a x.1, hinv_RC_mem x⟩ : Lset C')) := by
          refine Continuous.subtype_mk ?_ _
          have : (fun x : Rset C => invAt a x.1) =
              fun x : Rset C => (invHomeo a ⟨x.1, hRC_ne_a x.1 x.2⟩ : Plane) := rfl
          rw [this]
          exact continuous_subtype_val.comp
            ((invHomeo a).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
        have h2 : Continuous (fun x : Rset C =>
            (⟨(F'' ⟨invAt a x.1, hinv_RC_mem x⟩ : Plane), hF''_ne0 x⟩ : {y : Plane | y ≠ 0})) :=
          Continuous.subtype_mk (continuous_subtype_val.comp (F''.continuous.comp h1)) _
        exact continuous_subtype_val.comp ((invHomeo b).symm.continuous.comp h2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun w : Rset D => (⟨invAt b w.1, hinv_RD_mem w⟩ : Lset D')) := by
          refine Continuous.subtype_mk ?_ _
          have : (fun w : Rset D => invAt b w.1) =
              fun w : Rset D => (invHomeo b ⟨w.1, hRD_ne_b w.1 w.2⟩ : Plane) := rfl
          rw [this]
          exact continuous_subtype_val.comp
            ((invHomeo b).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
        have h2 : Continuous (fun w : Rset D =>
            (⟨(F''.symm ⟨invAt b w.1, hinv_RD_mem w⟩ : Plane), hF''symm_ne0 w⟩ : {y : Plane | y ≠ 0})) :=
          Continuous.subtype_mk (continuous_subtype_val.comp (F''.symm.continuous.comp h1)) _
        exact continuous_subtype_val.comp ((invHomeo a).symm.continuous.comp h2) }
  refine ⟨G, fun x => ?_⟩
  change invFrom b (F'' ⟨invAt a x.1, hinv_RC_mem ⟨x.1, Or.inl x.2⟩⟩ : Plane) = (e x : Plane)
  have h1 : (⟨invAt a x.1, hinv_RC_mem ⟨x.1, Or.inl x.2⟩⟩ : Lset C') =
      ⟨invAt a x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩ := rfl
  rw [h1, hF''_bdry ⟨invAt a x.1, ⟨x.1, x.2, rfl⟩⟩]
  change invFrom b (invAt b (e ⟨invFrom a (invAt a x.1),
    hinvFrom_C ⟨invAt a x.1, ⟨x.1, x.2, rfl⟩⟩⟩ : Plane)) = (e x : Plane)
  have h2 : (⟨invFrom a (invAt a x.1), hinvFrom_C ⟨invAt a x.1, ⟨x.1, x.2, rfl⟩⟩⟩ : C) = x :=
    Subtype.ext (invFrom_invAt (fun h => ha_not_C (h ▸ x.2)))
  rw [h2]
  exact invFrom_invAt (fun h => hb_not_D (h ▸ (e x).2))

end OMA.MO510489H2

theorem OMA.solution : OMA.R_mo_510489_R1_H1_R1.H2 :=
  OMA.MO510489H2.main_proof
