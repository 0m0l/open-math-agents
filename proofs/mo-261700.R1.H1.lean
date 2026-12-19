import OMAReductions.R_mo_261700_R1
import Mathlib

/-!
# Proof of `mo-261700.R1.H1`

We construct a sequence of Jordan regions `S k` given by the union of two overlapping closed unit
disks centered at `(± cos (α k), 0)` with `α k = 1 / (k + 2) → 0`, parametrized along the boundary
by two circular arcs `γ k` meeting at `(0, ± sin (α k))`.

- Each `(S k, γ k)` satisfies `IsJordanRegion (S k) (γ k)` with exact perimeter
  `perimeter (γ k) = 4 * (π - α k) → 4 * π`.
- The overlap `diskL k ∩ diskR k` lies in a closed ball of radius `√(2 * (1 - cos (α k)))`, so
  `(volume (S k)).toReal → 2 * π`.
- Since each disk is convex, `invisiblePairs (S k)` is contained in
  `(diskL k ×ˢ diskR k) ∪ (diskR k ×ˢ diskL k)` (giving the upper bound `2 * π²`), while every pair
  in `(B((-1, 0), 1) ×ˢ B((1, 0), 1)) ∪ (B((1, 0), 1) ×ˢ B((-1, 0), 1))` outside the measure-zero
  collinear locus `p 0 * q 1 = p 1 * q 0` eventually lies in `invisiblePairs (S k)`, giving the
  matching lower bound `2 * π²` by monotone continuity of measure.
-/

namespace MO261700H1

open Set MeasureTheory Filter Topology Metric Real OMA.S_mo_261700

private noncomputable def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

private lemma mkPt_zero (x y : ℝ) : (mkPt x y) 0 = x := rfl

private lemma mkPt_one (x y : ℝ) : (mkPt x y) 1 = y := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dist_sq_plane (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma dist_mkPt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 :=
  dist_sq_plane (mkPt x₁ y₁) (mkPt x₂ y₂)

private lemma continuous_mkPt {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => mkPt (f a) (g a)) := by
  have hpi : Continuous (fun a => (![f a, g a] : Fin 2 → ℝ)) :=
    continuous_pi fun i => by fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).comp hpi

private noncomputable def α (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 2)

private lemma α_pos (k : ℕ) : 0 < α k := by
  unfold α; positivity

private lemma α_le_half (k : ℕ) : α k ≤ 1 / 2 := by
  unfold α
  have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma α_lt_pi_div_two (k : ℕ) : α k < π / 2 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  linarith [α_le_half k]

private lemma cos_α_pos (k : ℕ) : 0 < Real.cos (α k) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [α_pos k, pi_pos], α_lt_pi_div_two k⟩

private lemma sin_α_pos (k : ℕ) : 0 < Real.sin (α k) :=
  Real.sin_pos_of_pos_of_lt_pi (α_pos k) (by linarith [α_lt_pi_div_two k, pi_pos])

private lemma pi_sub_α_pos (k : ℕ) : 0 < π - α k := by
  linarith [α_lt_pi_div_two k, pi_pos]

private lemma tendsto_α : Tendsto α atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  show Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0)
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h

private noncomputable def cR (k : ℕ) : Plane := mkPt (Real.cos (α k)) 0

private noncomputable def cL (k : ℕ) : Plane := mkPt (-Real.cos (α k)) 0

private noncomputable def diskR (k : ℕ) : Set Plane := Metric.closedBall (cR k) 1

private noncomputable def diskL (k : ℕ) : Set Plane := Metric.closedBall (cL k) 1

private noncomputable def S (k : ℕ) : Set Plane := diskL k ∪ diskR k

private noncomputable def θR (k : ℕ) (t : ℝ) : ℝ :=
  -(π - α k) + 4 * (π - α k) * t

private noncomputable def θL (k : ℕ) (t : ℝ) : ℝ :=
  α k + 4 * (π - α k) * (t - 1 / 2)

private noncomputable def γR (k : ℕ) (t : ℝ) : Plane :=
  mkPt (Real.cos (α k) + Real.cos (θR k t)) (Real.sin (θR k t))

private noncomputable def γL (k : ℕ) (t : ℝ) : Plane :=
  mkPt (-Real.cos (α k) + Real.cos (θL k t)) (Real.sin (θL k t))

private noncomputable def γ0 (k : ℕ) (t : ℝ) : Plane :=
  if t ≤ 1 / 2 then γR k t else γL k t

private noncomputable def γ (k : ℕ) : Loop :=
  fun t => γ0 k (Int.fract t)

private lemma γR_zero (k : ℕ) : γR k 0 = mkPt 0 (-Real.sin (α k)) := by
  have hθ : θR k 0 = -(π - α k) := by unfold θR; ring
  apply plane_ext
  · rw [γR, mkPt_zero, mkPt_zero, hθ, Real.cos_neg, Real.cos_pi_sub]; ring
  · rw [γR, mkPt_one, mkPt_one, hθ, Real.sin_neg, Real.sin_pi_sub]

private lemma γR_half (k : ℕ) : γR k (1 / 2) = mkPt 0 (Real.sin (α k)) := by
  have hθ : θR k (1 / 2) = π - α k := by unfold θR; ring
  apply plane_ext
  · rw [γR, mkPt_zero, mkPt_zero, hθ, Real.cos_pi_sub]; ring
  · rw [γR, mkPt_one, mkPt_one, hθ, Real.sin_pi_sub]

private lemma γL_half (k : ℕ) : γL k (1 / 2) = mkPt 0 (Real.sin (α k)) := by
  have hθ : θL k (1 / 2) = α k := by unfold θL; ring
  apply plane_ext
  · rw [γL, mkPt_zero, mkPt_zero, hθ]; ring
  · rw [γL, mkPt_one, mkPt_one, hθ]

private lemma γL_one (k : ℕ) : γL k 1 = mkPt 0 (-Real.sin (α k)) := by
  have hθ : θL k 1 = 2 * π - α k := by unfold θL; ring
  apply plane_ext
  · rw [γL, mkPt_zero, mkPt_zero, hθ, Real.cos_two_pi_sub]; ring
  · rw [γL, mkPt_one, mkPt_one, hθ, Real.sin_two_pi_sub]

private lemma γ0_zero (k : ℕ) : γ0 k 0 = mkPt 0 (-Real.sin (α k)) := by
  simp only [γ0, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), γR_zero]

private lemma γ0_half (k : ℕ) : γ0 k (1 / 2) = mkPt 0 (Real.sin (α k)) := by
  simp only [γ0, if_pos le_rfl, γR_half]

private lemma γ0_one (k : ℕ) : γ0 k 1 = mkPt 0 (-Real.sin (α k)) := by
  simp only [γ0, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), γL_one]

private lemma continuous_γ0 (k : ℕ) : Continuous (γ0 k) := by
  have hR : Continuous (γR k) :=
    continuous_mkPt (continuous_const.add (Real.continuous_cos.comp (by unfold θR; fun_prop)))
      (Real.continuous_sin.comp (by unfold θR; fun_prop))
  have hL : Continuous (γL k) :=
    continuous_mkPt (continuous_const.add (Real.continuous_cos.comp (by unfold θL; fun_prop)))
      (Real.continuous_sin.comp (by unfold θL; fun_prop))
  refine Continuous.if_le hR hL continuous_id continuous_const fun t ht => ?_
  rw [ht, γR_half, γL_half]

private lemma periodic_γ (k : ℕ) : Function.Periodic (γ k) 1 := by
  intro t
  unfold γ
  rw [Int.fract_add_one]

private lemma continuous_γ (k : ℕ) : Continuous (γ k) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h0 : Continuous (γ0 k) := continuous_γ0 k
  by_cases hInt : ∃ n : ℤ, t = (n : ℝ)
  · rcases hInt with ⟨n, rfl⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont0 := Metric.continuousAt_iff.mp (h0.continuousAt (x := 0)) ε hε
    have hcont1 := Metric.continuousAt_iff.mp (h0.continuousAt (x := 1)) ε hε
    obtain ⟨δ0, hδ0pos, hδ0⟩ := hcont0
    obtain ⟨δ1, hδ1pos, hδ1⟩ := hcont1
    refine ⟨min (min δ0 δ1) (1 / 2), lt_min (lt_min hδ0pos hδ1pos) (by norm_num), fun x hx => ?_⟩
    have hγn : γ k (n : ℝ) = γ0 k 0 := by simp [γ, Int.fract_intCast]
    rw [hγn]
    have hx_dist : |x - (n : ℝ)| < min (min δ0 δ1) (1 / 2) := by simpa [Real.dist_eq] using hx
    have hx_half : |x - (n : ℝ)| < 1 / 2 := lt_of_lt_of_le hx_dist (min_le_right _ _)
    by_cases hge : (n : ℝ) ≤ x
    · have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hge, by linarith [(abs_lt.mp hx_half).2]⟩
      have hfr : Int.fract x = x - (n : ℝ) := by rw [Int.fract, hfl]
      unfold γ
      rw [hfr]
      refine hδ0 ?_
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hx_dist ((min_le_left _ _).trans (min_le_left _ _))
    · push Not at hge
      have hfl : ⌊x⌋ = n - 1 := by
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · push_cast; linarith [(abs_lt.mp hx_half).1]
        · push_cast; linarith
      have hfr : Int.fract x = x - (n : ℝ) + 1 := by rw [Int.fract, hfl]; push_cast; ring
      unfold γ
      rw [hfr, γ0_zero, ← γ0_one]
      refine hδ1 ?_
      rw [Real.dist_eq]
      have hsub : x - (n : ℝ) + 1 - 1 = x - (n : ℝ) := by ring
      rw [hsub]
      exact lt_of_lt_of_le hx_dist ((min_le_left _ _).trans (min_le_right _ _))
  · have hfr_cont : ContinuousAt Int.fract t := by
      have hfloor : ∃ n : ℤ, (n : ℝ) < t ∧ t < (n : ℝ) + 1 := by
        refine ⟨⌊t⌋, ?_, Int.lt_floor_add_one t⟩
        have hle := Int.floor_le t
        exact lt_of_le_of_ne hle fun heq => hInt ⟨⌊t⌋, heq.symm⟩
      rcases hfloor with ⟨n, hn1, hn2⟩
      have hev : Int.fract =ᶠ[𝓝 t] fun x : ℝ => x - (n : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hn1, hn2⟩] with x hx
        have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
        rw [Int.fract, hfl]
      exact ((continuousAt_id.sub continuousAt_const).congr hev.symm)
    exact (h0.continuousAt).comp hfr_cont

private lemma cos_eq_one_of_abs_lt_two_pi {u : ℝ} (hu : |u| < 2 * π) (hc : Real.cos u = 1) :
    u = 0 := by
  have hsin : Real.sin (u / 2) = 0 := by
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    nlinarith [sq_nonneg (Real.sin (u / 2))]
  have hu2 : |u / 2| < π := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rcases lt_trichotomy (u / 2) 0 with hneg | hzero | hpos
  · have hsin_pos : 0 < Real.sin (-(u / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hu2).1])
    rw [Real.sin_neg] at hsin_pos
    linarith
  · linarith
  · have hsin_pos : 0 < Real.sin (u / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [(abs_lt.mp hu2).2])
    linarith

private lemma γR_x_pos (k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    0 < (γR k t) 0 := by
  simp only [γR, mkPt_zero]
  have hpiα := pi_sub_α_pos k
  have hθ1 : -(π - α k) < θR k t := by unfold θR; nlinarith
  have hθ2 : θR k t < π - α k := by unfold θR; nlinarith
  have habs : |θR k t| < π - α k := abs_lt.mpr ⟨hθ1, hθ2⟩
  have hcos : Real.cos (π - α k) < Real.cos |θR k t| :=
    Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [α_pos k]⟩
      ⟨by linarith, by linarith [α_pos k]⟩ habs
  rw [Real.cos_abs, Real.cos_pi_sub] at hcos
  linarith

private lemma γL_x_neg (k : ℕ) {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t < 1) :
    (γL k t) 0 < 0 := by
  simp only [γL, mkPt_zero]
  have hpiα := pi_sub_α_pos k
  have hθ1 : α k < θL k t := by unfold θL; nlinarith
  have hθ2 : θL k t < 2 * π - α k := by unfold θL; nlinarith
  have hcos : Real.cos (θL k t) < Real.cos (α k) := by
    by_cases hle : θL k t ≤ π
    · exact Real.strictAntiOn_cos ⟨(α_pos k).le, by linarith [α_lt_pi_div_two k, pi_pos]⟩
        ⟨by linarith [α_pos k], hle⟩ hθ1
    · push Not at hle
      have h2pi : 2 * π - θL k t ∈ Set.Icc (0 : ℝ) π := ⟨by linarith [α_pos k], by linarith⟩
      have hα_mem : α k ∈ Set.Icc (0 : ℝ) π := ⟨(α_pos k).le, by linarith [α_lt_pi_div_two k, pi_pos]⟩
      have hlt : α k < 2 * π - θL k t := by linarith
      have hc := Real.strictAntiOn_cos hα_mem h2pi hlt
      rwa [Real.cos_two_pi_sub] at hc
  linarith

private lemma injOn_γ (k : ℕ) : Set.InjOn (γ k) (Set.Ico (0 : ℝ) 1) := by
  intro s hs t ht heq
  have hfr_s : Int.fract s = s := Int.fract_eq_self.mpr hs
  have hfr_t : Int.fract t = t := Int.fract_eq_self.mpr ht
  unfold γ at heq
  rw [hfr_s, hfr_t] at heq
  have hx : (γ0 k s) 0 = (γ0 k t) 0 := congrArg (fun p : Plane => p 0) heq
  have hy : (γ0 k s) 1 = (γ0 k t) 1 := congrArg (fun p : Plane => p 1) heq
  have hpiα := pi_sub_α_pos k
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rfl
    · by_cases ht_half : t < 1 / 2
      · exfalso
        have hpos := γR_x_pos k ht0 ht_half
        rw [γ0_zero, mkPt_zero] at hx
        have : (γ0 k t) 0 = (γR k t) 0 := by simp only [γ0, if_pos ht_half.le]
        linarith
      · push Not at ht_half
        rcases eq_or_lt_of_le ht_half with rfl | ht_gt
        · exfalso
          rw [γ0_zero, γ0_half, mkPt_one, mkPt_one] at hy
          linarith [sin_α_pos k]
        · exfalso
          have hneg := γL_x_neg k ht_gt ht.2
          rw [γ0_zero, mkPt_zero] at hx
          have : (γ0 k t) 0 = (γL k t) 0 := by simp only [γ0, if_neg (not_le.mpr ht_gt)]
          linarith
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · by_cases hs_half : s < 1 / 2
      · exfalso
        have hpos := γR_x_pos k hs0 hs_half
        rw [γ0_zero, mkPt_zero] at hx
        have : (γ0 k s) 0 = (γR k s) 0 := by simp only [γ0, if_pos hs_half.le]
        linarith
      · push Not at hs_half
        rcases eq_or_lt_of_le hs_half with rfl | hs_gt
        · exfalso
          rw [γ0_zero, γ0_half, mkPt_one, mkPt_one] at hy
          linarith [sin_α_pos k]
        · exfalso
          have hneg := γL_x_neg k hs_gt hs.2
          rw [γ0_zero, mkPt_zero] at hx
          have : (γ0 k s) 0 = (γL k s) 0 := by simp only [γ0, if_neg (not_le.mpr hs_gt)]
          linarith
    · by_cases hs_lt : s < 1 / 2
      · have hs_pos := γR_x_pos k hs0 hs_lt
        have hγs : γ0 k s = γR k s := by simp only [γ0, if_pos hs_lt.le]
        have ht_lt : t < 1 / 2 := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | ht_gt
          · rw [hγs, γ0_half, mkPt_zero] at hx; linarith
          · have hneg := γL_x_neg k ht_gt ht.2
            have hγt : γ0 k t = γL k t := by simp only [γ0, if_neg (not_le.mpr ht_gt)]
            rw [hγs, hγt] at hx; linarith
        have hγt : γ0 k t = γR k t := by simp only [γ0, if_pos ht_lt.le]
        rw [hγs, hγt] at hx hy
        simp only [γR, mkPt_zero, mkPt_one] at hx hy
        have hcos_eq : Real.cos (θR k s) = Real.cos (θR k t) := by linarith
        have hcos1 : Real.cos (θR k s - θR k t) = 1 := by
          rw [Real.cos_sub, hcos_eq, hy]
          nlinarith [Real.sin_sq_add_cos_sq (θR k t)]
        have habs : |θR k s - θR k t| < 2 * π := by
          have hs1 : -(π - α k) < θR k s := by unfold θR; nlinarith
          have hs2 : θR k s < π - α k := by unfold θR; nlinarith
          have ht1 : -(π - α k) < θR k t := by unfold θR; nlinarith
          have ht2 : θR k t < π - α k := by unfold θR; nlinarith
          rw [abs_lt]; constructor <;> linarith [α_pos k]
        have hθeq := cos_eq_one_of_abs_lt_two_pi habs hcos1
        unfold θR at hθeq
        nlinarith
      · push Not at hs_lt
        rcases eq_or_lt_of_le hs_lt with rfl | hs_gt
        · rw [γ0_half, mkPt_zero] at hx
          by_cases ht_lt : t < 1 / 2
          · exfalso
            have hpos := γR_x_pos k ht0 ht_lt
            have hγt : γ0 k t = γR k t := by simp only [γ0, if_pos ht_lt.le]
            rw [hγt] at hx; linarith
          · push Not at ht_lt
            rcases eq_or_lt_of_le ht_lt with rfl | ht_gt
            · rfl
            · exfalso
              have hneg := γL_x_neg k ht_gt ht.2
              have hγt : γ0 k t = γL k t := by simp only [γ0, if_neg (not_le.mpr ht_gt)]
              rw [hγt] at hx; linarith
        · have hs_neg := γL_x_neg k hs_gt hs.2
          have hγs : γ0 k s = γL k s := by simp only [γ0, if_neg (not_le.mpr hs_gt)]
          have ht_gt : 1 / 2 < t := by
            by_contra hle
            push Not at hle
            rcases eq_or_lt_of_le hle with rfl | ht_lt
            · rw [hγs, γ0_half, mkPt_zero] at hx; linarith
            · have hpos := γR_x_pos k ht0 ht_lt
              have hγt : γ0 k t = γR k t := by simp only [γ0, if_pos ht_lt.le]
              rw [hγs, hγt] at hx; linarith
          have hγt : γ0 k t = γL k t := by simp only [γ0, if_neg (not_le.mpr ht_gt)]
          rw [hγs, hγt] at hx hy
          simp only [γL, mkPt_zero, mkPt_one] at hx hy
          have hcos_eq : Real.cos (θL k s) = Real.cos (θL k t) := by linarith
          have hcos1 : Real.cos (θL k s - θL k t) = 1 := by
            rw [Real.cos_sub, hcos_eq, hy]
            nlinarith [Real.sin_sq_add_cos_sq (θL k t)]
          have habs : |θL k s - θL k t| < 2 * π := by
            have hs1 : α k < θL k s := by unfold θL; nlinarith
            have hs2 : θL k s < 2 * π - α k := by unfold θL; nlinarith [hs.2]
            have ht1 : α k < θL k t := by unfold θL; nlinarith
            have ht2 : θL k t < 2 * π - α k := by unfold θL; nlinarith [ht.2]
            rw [abs_lt]; constructor <;> linarith [α_pos k]
          have hθeq := cos_eq_one_of_abs_lt_two_pi habs hcos1
          unfold θL at hθeq
          nlinarith

private lemma interior_S (k : ℕ) :
    interior (S k) = Metric.ball (cL k) 1 ∪ Metric.ball (cR k) 1 := by
  apply Set.Subset.antisymm
  · intro p hp
    have hpS : p ∈ S k := interior_subset hp
    by_contra hnot
    simp only [Set.mem_union, Metric.mem_ball, not_or, not_lt] at hnot
    obtain ⟨hL_ge, hR_ge⟩ := hnot
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hcos := cos_α_pos k
    rcases lt_trichotomy (p 0) 0 with hxneg | hxzero | hxpos
    · have hL_le : dist p (cL k) ≤ 1 := by
        rcases hpS with hL | hR
        · exact Metric.mem_closedBall.mp hL
        · have hRle : dist p (cR k) ≤ 1 := Metric.mem_closedBall.mp hR
          have hsq : dist p (cL k) ^ 2 < dist p (cR k) ^ 2 := by
            rw [dist_sq_plane, dist_sq_plane]
            simp only [cL, cR, mkPt_zero, mkPt_one]
            nlinarith
          nlinarith [dist_nonneg (x := p) (y := cL k), dist_nonneg (x := p) (y := cR k)]
      have hL_eq : dist p (cL k) = 1 := le_antisymm hL_le hL_ge
      set δ : ℝ := min (ε / 2) (|p 0| / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (div_pos (abs_pos.mpr hxneg.ne) (by norm_num))
      set q : Plane := cL k + (1 + δ) • (p - cL k)
      have hqp : dist q p = δ := by
        rw [dist_eq_norm]
        have hsub : q - p = δ • (p - cL k) := by dsimp [q]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg hδpos.le, ← dist_eq_norm, hL_eq, mul_one]
      have hq_mem : q ∈ S k := interior_subset (hball (by
        rw [Metric.mem_ball, hqp]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))
      have hqL : dist q (cL k) = 1 + δ := by
        rw [dist_eq_norm]
        have hsub : q - cL k = (1 + δ) • (p - cL k) := by dsimp [q]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hL_eq, mul_one]
      have hq0 : q 0 < 0 := by
        have hdist0 : |q 0 - p 0| ≤ dist q p := by
          have := dist_sq_plane q p
          nlinarith [sq_abs (q 0 - p 0), sq_nonneg (q 1 - p 1), dist_nonneg (x := q) (y := p)]
        rw [hqp] at hdist0
        have hδle : δ ≤ -p 0 / 2 := by
          have hmin : δ ≤ |p 0| / 2 := min_le_right (ε / 2) (|p 0| / 2)
          rwa [abs_of_neg hxneg] at hmin
        linarith [(abs_le.mp hdist0).2]
      rcases hq_mem with hqL' | hqR'
      · have := Metric.mem_closedBall.mp hqL'; linarith
      · have hqRle : dist q (cR k) ≤ 1 := Metric.mem_closedBall.mp hqR'
        have hsq : dist q (cL k) ^ 2 < dist q (cR k) ^ 2 := by
          rw [dist_sq_plane, dist_sq_plane]
          simp only [cL, cR, mkPt_zero, mkPt_one]
          nlinarith
        nlinarith [dist_nonneg (x := q) (y := cR k)]
    · have hL_eq : dist p (cL k) = 1 := by
        have hsame : dist p (cL k) ^ 2 = dist p (cR k) ^ 2 := by
          rw [dist_sq_plane, dist_sq_plane, hxzero]
          simp only [cL, cR, mkPt_zero, mkPt_one]; ring
        have hle : dist p (cL k) ≤ 1 := by
          rcases hpS with hL | hR
          · exact Metric.mem_closedBall.mp hL
          · have hRle := Metric.mem_closedBall.mp hR
            nlinarith [dist_nonneg (x := p) (y := cL k), dist_nonneg (x := p) (y := cR k)]
        exact le_antisymm hle hL_ge
      have hy2 : p 1 ^ 2 = Real.sin (α k) ^ 2 := by
        have hsq := dist_sq_plane p (cL k)
        rw [hL_eq, one_pow, hxzero] at hsq
        simp only [cL, mkPt_zero, mkPt_one] at hsq
        linarith [Real.sin_sq_add_cos_sq (α k)]
      have hy_ne : p 1 ≠ 0 := by
        intro h0; rw [h0] at hy2; nlinarith [sin_α_pos k]
      set δ : ℝ := ε / 2
      have hδpos : 0 < δ := by dsimp [δ]; linarith
      set q : Plane := mkPt 0 (if 0 < p 1 then p 1 + δ else p 1 - δ)
      have hq0 : q 0 = 0 := rfl
      have hqp : dist q p = δ := by
        have hsq := dist_sq_plane q p
        rw [hq0, hxzero] at hsq
        have hdiff : q 1 - p 1 = if 0 < p 1 then δ else -δ := by
          simp only [q, mkPt_one]; split_ifs <;> ring
        rw [hdiff] at hsq
        have hsq2 : dist q p ^ 2 = δ ^ 2 := by
          split_ifs at hsq <;> linarith
        nlinarith [dist_nonneg (x := q) (y := p)]
      have hq_mem : q ∈ S k := interior_subset (hball (by
        rw [Metric.mem_ball, hqp]; dsimp [δ]; linarith))
      have hqy2 : p 1 ^ 2 < q 1 ^ 2 := by
        simp only [q, mkPt_one]
        split_ifs with hp1
        · nlinarith
        · have hp1_neg : p 1 < 0 := lt_of_le_of_ne (not_lt.mp hp1) hy_ne
          nlinarith
      have hqL : 1 < dist q (cL k) ^ 2 := by
        rw [dist_sq_plane, hq0]; simp only [cL, mkPt_zero, mkPt_one]
        linarith [Real.sin_sq_add_cos_sq (α k)]
      have hqR : 1 < dist q (cR k) ^ 2 := by
        rw [dist_sq_plane, hq0]; simp only [cR, mkPt_zero, mkPt_one]
        linarith [Real.sin_sq_add_cos_sq (α k)]
      rcases hq_mem with hqL' | hqR'
      · have := Metric.mem_closedBall.mp hqL'
        nlinarith [dist_nonneg (x := q) (y := cL k)]
      · have := Metric.mem_closedBall.mp hqR'
        nlinarith [dist_nonneg (x := q) (y := cR k)]
    · have hR_le : dist p (cR k) ≤ 1 := by
        rcases hpS with hL | hR
        · have hLle : dist p (cL k) ≤ 1 := Metric.mem_closedBall.mp hL
          have hsq : dist p (cR k) ^ 2 < dist p (cL k) ^ 2 := by
            rw [dist_sq_plane, dist_sq_plane]
            simp only [cL, cR, mkPt_zero, mkPt_one]
            nlinarith
          nlinarith [dist_nonneg (x := p) (y := cL k), dist_nonneg (x := p) (y := cR k)]
        · exact Metric.mem_closedBall.mp hR
      have hR_eq : dist p (cR k) = 1 := le_antisymm hR_le hR_ge
      set δ : ℝ := min (ε / 2) (p 0 / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      set q : Plane := cR k + (1 + δ) • (p - cR k)
      have hqp : dist q p = δ := by
        rw [dist_eq_norm]
        have hsub : q - p = δ • (p - cR k) := by dsimp [q]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg hδpos.le, ← dist_eq_norm, hR_eq, mul_one]
      have hq_mem : q ∈ S k := interior_subset (hball (by
        rw [Metric.mem_ball, hqp]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))
      have hqR : dist q (cR k) = 1 + δ := by
        rw [dist_eq_norm]
        have hsub : q - cR k = (1 + δ) • (p - cR k) := by dsimp [q]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hR_eq, mul_one]
      have hq0 : 0 < q 0 := by
        have hdist0 : |q 0 - p 0| ≤ dist q p := by
          have := dist_sq_plane q p
          nlinarith [sq_abs (q 0 - p 0), sq_nonneg (q 1 - p 1), dist_nonneg (x := q) (y := p)]
        rw [hqp] at hdist0
        have hδle : δ ≤ p 0 / 2 := min_le_right _ _
        linarith [(abs_le.mp hdist0).1]
      rcases hq_mem with hqL' | hqR'
      · have hqLle : dist q (cL k) ≤ 1 := Metric.mem_closedBall.mp hqL'
        have hsq : dist q (cR k) ^ 2 < dist q (cL k) ^ 2 := by
          rw [dist_sq_plane, dist_sq_plane]
          simp only [cL, cR, mkPt_zero, mkPt_one]
          nlinarith
        nlinarith [dist_nonneg (x := q) (y := cL k)]
      · have := Metric.mem_closedBall.mp hqR'; linarith
  · refine interior_maximal ?_ (isOpen_ball.union isOpen_ball)
    exact Set.union_subset_union Metric.ball_subset_closedBall Metric.ball_subset_closedBall

private lemma frontier_S (k : ℕ) :
    frontier (S k) = {p : Plane | (dist p (cR k) = 1 ∧ 0 ≤ p 0) ∨ (dist p (cL k) = 1 ∧ p 0 ≤ 0)} := by
  have hclosed : IsClosed (S k) := isClosed_closedBall.union isClosed_closedBall
  rw [frontier, hclosed.closure_eq, interior_S]
  ext p
  simp only [Set.mem_sdiff, S, diskL, diskR, Set.mem_union, Metric.mem_closedBall, Metric.mem_ball,
    not_or, not_lt, Set.mem_ofPred_eq]
  have hcos := cos_α_pos k
  constructor
  · rintro ⟨hmem, hLge, hRge⟩
    by_cases hx : 0 ≤ p 0
    · left
      refine ⟨le_antisymm ?_ hRge, hx⟩
      rcases hmem with hL | hR
      · have hsq : dist p (cR k) ^ 2 ≤ dist p (cL k) ^ 2 := by
          rw [dist_sq_plane, dist_sq_plane]
          simp only [cL, cR, mkPt_zero, mkPt_one]
          nlinarith
        nlinarith [dist_nonneg (x := p) (y := cR k), dist_nonneg (x := p) (y := cL k)]
      · exact hR
    · push Not at hx
      right
      refine ⟨le_antisymm ?_ hLge, hx.le⟩
      rcases hmem with hL | hR
      · exact hL
      · have hsq : dist p (cL k) ^ 2 ≤ dist p (cR k) ^ 2 := by
          rw [dist_sq_plane, dist_sq_plane]
          simp only [cL, cR, mkPt_zero, mkPt_one]
          nlinarith
        nlinarith [dist_nonneg (x := p) (y := cR k), dist_nonneg (x := p) (y := cL k)]
  · rintro (⟨hR, hx⟩ | ⟨hL, hx⟩)
    · have hLge : 1 ≤ dist p (cL k) := by
        have hsq : dist p (cR k) ^ 2 ≤ dist p (cL k) ^ 2 := by
          rw [dist_sq_plane, dist_sq_plane]
          simp only [cL, cR, mkPt_zero, mkPt_one]
          nlinarith
        rw [hR, one_pow] at hsq
        nlinarith [dist_nonneg (x := p) (y := cL k)]
      exact ⟨Or.inr hR.le, hLge, hR.ge⟩
    · have hRge : 1 ≤ dist p (cR k) := by
        have hsq : dist p (cL k) ^ 2 ≤ dist p (cR k) ^ 2 := by
          rw [dist_sq_plane, dist_sq_plane]
          simp only [cL, cR, mkPt_zero, mkPt_one]
          nlinarith
        rw [hL, one_pow] at hsq
        nlinarith [dist_nonneg (x := p) (y := cR k)]
      exact ⟨Or.inl hL.le, hL.ge, hRge⟩

private lemma range_γ (k : ℕ) : Set.range (γ k) = frontier (S k) := by
  rw [frontier_S]
  ext p
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  have hpiα := pi_sub_α_pos k
  constructor
  · rintro ⟨t, rfl⟩
    set u := Int.fract t
    have hu0 : 0 ≤ u := Int.fract_nonneg t
    have hu1 : u < 1 := Int.fract_lt_one t
    unfold γ γ0
    change (dist (if u ≤ 1 / 2 then γR k u else γL k u) (cR k) = 1 ∧
        0 ≤ (if u ≤ 1 / 2 then γR k u else γL k u) 0) ∨
      (dist (if u ≤ 1 / 2 then γR k u else γL k u) (cL k) = 1 ∧
        (if u ≤ 1 / 2 then γR k u else γL k u) 0 ≤ 0)
    split_ifs with hu_half
    · left
      constructor
      · have hsq : dist (γR k u) (cR k) ^ 2 = 1 := by
          rw [dist_sq_plane]
          simp only [γR, cR, mkPt_zero, mkPt_one]
          have h1 : Real.cos (α k) + Real.cos (θR k u) - Real.cos (α k) = Real.cos (θR k u) := by ring
          rw [h1, sub_zero]
          linarith [Real.sin_sq_add_cos_sq (θR k u)]
        nlinarith [dist_nonneg (x := γR k u) (y := cR k)]
      · rcases eq_or_lt_of_le hu0 with h0 | h0
        · rw [← h0, γR_zero, mkPt_zero]
        · rcases eq_or_lt_of_le hu_half with h12 | h12
          · rw [h12, γR_half, mkPt_zero]
          · exact (γR_x_pos k h0 h12).le
    · push Not at hu_half
      right
      constructor
      · have hsq : dist (γL k u) (cL k) ^ 2 = 1 := by
          rw [dist_sq_plane]
          simp only [γL, cL, mkPt_zero, mkPt_one]
          have h1 : -Real.cos (α k) + Real.cos (θL k u) - -Real.cos (α k) = Real.cos (θL k u) := by ring
          rw [h1, sub_zero]
          linarith [Real.sin_sq_add_cos_sq (θL k u)]
        nlinarith [dist_nonneg (x := γL k u) (y := cL k)]
      · exact (γL_x_neg k hu_half hu1).le
  · rintro (⟨hR, hx⟩ | ⟨hL, hx⟩)
    · set u := p 0 - Real.cos (α k)
      set v := p 1
      have huv : u ^ 2 + v ^ 2 = 1 := by
        have hsq := dist_sq_plane p (cR k)
        rw [hR, one_pow] at hsq
        simp only [cR, mkPt_zero, mkPt_one, sub_zero] at hsq
        linarith
      have hu_ge : -Real.cos (α k) ≤ u := by dsimp [u]; linarith
      have hu_le : u ≤ 1 := by nlinarith [sq_nonneg v]
      have hu_ge1 : -1 ≤ u := by nlinarith [sq_nonneg v]
      set ψ := Real.arccos u
      have hψ0 : 0 ≤ ψ := Real.arccos_nonneg u
      have hψ_le : ψ ≤ π - α k := by
        have h1 : Real.cos (π - α k) ≤ u := by rw [Real.cos_pi_sub]; exact hu_ge
        calc ψ = Real.arccos u := rfl
          _ ≤ Real.arccos (Real.cos (π - α k)) := Real.arccos_le_arccos h1
          _ = π - α k := Real.arccos_cos (by linarith) (by linarith [α_pos k])
      set θ := if 0 ≤ v then ψ else -ψ
      have hθ_lo : -(π - α k) ≤ θ := by dsimp [θ]; split_ifs <;> linarith
      have hθ_hi : θ ≤ π - α k := by dsimp [θ]; split_ifs <;> linarith
      have hcosθ : Real.cos θ = u := by
        dsimp [θ]; split_ifs
        · exact Real.cos_arccos hu_ge1 hu_le
        · rw [Real.cos_neg]; exact Real.cos_arccos hu_ge1 hu_le
      have hsinθ : Real.sin θ = v := by
        have hsinψ : Real.sin ψ = Real.sqrt (1 - u ^ 2) := Real.sin_arccos u
        have h1u : 1 - u ^ 2 = v ^ 2 := by linarith
        rw [h1u] at hsinψ
        dsimp [θ]; split_ifs with hv
        · rw [hsinψ, Real.sqrt_sq hv]
        · push Not at hv; rw [Real.sin_neg, hsinψ, Real.sqrt_sq_eq_abs, abs_of_neg hv, neg_neg]
      set t : ℝ := (θ + (π - α k)) / (4 * (π - α k))
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
      have ht_half : t ≤ 1 / 2 := by
        dsimp [t]; rw [div_le_iff₀ (by positivity)]; linarith
      refine ⟨t, ?_⟩
      have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, by linarith⟩
      unfold γ γ0
      rw [hfr, if_pos ht_half]
      have hθ_eq : θR k t = θ := by
        unfold θR; dsimp [t]; field_simp [hpiα.ne']; ring
      apply plane_ext
      · simp only [γR, mkPt_zero, hθ_eq, hcosθ, u]; ring
      · simp only [γR, mkPt_one, hθ_eq, hsinθ, v]
    · set u := p 0 + Real.cos (α k)
      set v := p 1
      have huv : u ^ 2 + v ^ 2 = 1 := by
        have hsq := dist_sq_plane p (cL k)
        rw [hL, one_pow] at hsq
        simp only [cL, mkPt_zero, mkPt_one, sub_zero, sub_neg_eq_add] at hsq
        linarith
      have hu_le_cos : u ≤ Real.cos (α k) := by dsimp [u]; linarith
      have hu_le : u ≤ 1 := by nlinarith [sq_nonneg v]
      have hu_ge1 : -1 ≤ u := by nlinarith [sq_nonneg v]
      set ψ := Real.arccos u
      have hψ_le_pi : ψ ≤ π := Real.arccos_le_pi u
      have hψ_ge : α k ≤ ψ := by
        calc α k = Real.arccos (Real.cos (α k)) :=
              (Real.arccos_cos (α_pos k).le (by linarith [α_lt_pi_div_two k, pi_pos])).symm
          _ ≤ Real.arccos u := Real.arccos_le_arccos hu_le_cos
      by_cases hv : 0 ≤ v
      · set φ := ψ
        have hφ_lo : α k ≤ φ := hψ_ge
        have hφ_hi : φ ≤ 2 * π - α k := by linarith [α_lt_pi_div_two k, pi_pos]
        set t : ℝ := 1 / 2 + (φ - α k) / (4 * (π - α k))
        have ht_ge : 1 / 2 ≤ t := by dsimp [t]; linarith [div_nonneg (show 0 ≤ φ - α k by linarith) (by positivity : (0 : ℝ) ≤ 4 * (π - α k))]
        have ht_lt : t < 1 := by
          dsimp [t]
          have hdiv : (φ - α k) / (4 * (π - α k)) < 1 / 2 := by
            rw [div_lt_iff₀ (by positivity)]
            linarith [α_pos k]
          linarith
        refine ⟨t, ?_⟩
        have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith, ht_lt⟩
        have hcosφ : Real.cos φ = u := Real.cos_arccos hu_ge1 hu_le
        have hsinφ : Real.sin φ = v := by
          rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq hv]
        rcases eq_or_lt_of_le ht_ge with h12 | h12
        · have hφeq : φ = α k := by
            dsimp [t] at h12
            have h0 : (φ - α k) / (4 * (π - α k)) = 0 := by linarith
            have := (div_eq_zero_iff.mp h0).resolve_right (by positivity)
            linarith
          unfold γ γ0
          rw [hfr, ← h12, if_pos le_rfl, γR_half]
          apply plane_ext
          · simp only [mkPt_zero]; rw [hφeq] at hcosφ; dsimp [u] at hcosφ; linarith
          · simp only [mkPt_one]; rw [hφeq] at hsinφ; exact hsinφ
        · unfold γ γ0
          rw [hfr, if_neg (not_le.mpr h12)]
          have hθ_eq : θL k t = φ := by
            unfold θL; dsimp [t]; field_simp [hpiα.ne']; ring
          apply plane_ext
          · simp only [γL, mkPt_zero, hθ_eq, hcosφ, u]; ring
          · simp only [γL, mkPt_one, hθ_eq, hsinφ, v]
      · push Not at hv
        set φ := 2 * π - ψ
        have hφ_lo : α k < φ := by linarith [α_lt_pi_div_two k, pi_pos]
        have hφ_hi : φ ≤ 2 * π - α k := by linarith
        have hcosφ : Real.cos φ = u := by rw [Real.cos_two_pi_sub]; exact Real.cos_arccos hu_ge1 hu_le
        have hsinφ : Real.sin φ = v := by
          rw [Real.sin_two_pi_sub, Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith,
            Real.sqrt_sq_eq_abs, abs_of_neg hv, neg_neg]
        rcases eq_or_lt_of_le hφ_hi with htop | htop
        · refine ⟨0, ?_⟩
          have hfr : Int.fract (0 : ℝ) = 0 := Int.fract_zero
          unfold γ γ0
          rw [hfr, if_pos (by norm_num), γR_zero]
          apply plane_ext
          · simp only [mkPt_zero]
            rw [htop, Real.cos_two_pi_sub] at hcosφ; dsimp [u] at hcosφ; linarith
          · simp only [mkPt_one]
            rw [htop, Real.sin_two_pi_sub] at hsinφ; exact hsinφ
        · set t : ℝ := 1 / 2 + (φ - α k) / (4 * (π - α k))
          have ht_gt : 1 / 2 < t := by
            dsimp [t]
            have : 0 < (φ - α k) / (4 * (π - α k)) := div_pos (by linarith) (by positivity)
            linarith
          have ht_lt : t < 1 := by
            dsimp [t]
            have : (φ - α k) / (4 * (π - α k)) < 1 / 2 := by
              rw [div_lt_iff₀ (by positivity)]; linarith
            linarith
          refine ⟨t, ?_⟩
          have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith, ht_lt⟩
          unfold γ γ0
          rw [hfr, if_neg (not_le.mpr ht_gt)]
          have hθ_eq : θL k t = φ := by
            unfold θL; dsimp [t]; field_simp [hpiα.ne']; ring
          apply plane_ext
          · simp only [γL, mkPt_zero, hθ_eq, hcosφ, u]; ring
          · simp only [γL, mkPt_one, hθ_eq, hsinφ, v]

/-
### Part 2: Exact perimeter `perimeter (γ k) = 4 * (π - α k)`
-/

private lemma dist_circle_pts (c a b : ℝ) :
    dist (mkPt (c + Real.cos a) (Real.sin a)) (mkPt (c + Real.cos b) (Real.sin b)) =
      2 * |Real.sin ((a - b) / 2)| := by
  have hsq : dist (mkPt (c + Real.cos a) (Real.sin a)) (mkPt (c + Real.cos b) (Real.sin b)) ^ 2 =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    rw [dist_mkPt_sq, mul_pow, sq_abs]
    have hcos_sub : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
      Real.cos_sub a b
    have hcos_half : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at h2
      linarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b, hcos_sub, hcos_half]
  nlinarith [dist_nonneg (x := mkPt (c + Real.cos a) (Real.sin a))
    (y := mkPt (c + Real.cos b) (Real.sin b)), abs_nonneg (Real.sin ((a - b) / 2))]

private lemma γ0_lipschitz (k : ℕ) (s t : ℝ) :
    dist (γ0 k s) (γ0 k t) ≤ 4 * (π - α k) * |t - s| := by
  have hpiα := pi_sub_α_pos k
  have hR : ∀ x y : ℝ, dist (γR k x) (γR k y) ≤ 4 * (π - α k) * |y - x| := by
    intro x y
    unfold γR
    rw [dist_circle_pts]
    have h1 : |Real.sin ((θR k x - θR k y) / 2)| ≤ |(θR k x - θR k y) / 2| := Real.abs_sin_le_abs
    have h2 : θR k x - θR k y = -(4 * (π - α k) * (y - x)) := by unfold θR; ring
    rw [h2] at h1 ⊢
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (π - α k)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hL : ∀ x y : ℝ, dist (γL k x) (γL k y) ≤ 4 * (π - α k) * |y - x| := by
    intro x y
    unfold γL
    rw [dist_circle_pts]
    have h1 : |Real.sin ((θL k x - θL k y) / 2)| ≤ |(θL k x - θL k y) / 2| := Real.abs_sin_le_abs
    have h2 : θL k x - θL k y = -(4 * (π - α k) * (y - x)) := by unfold θL; ring
    rw [h2] at h1 ⊢
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (π - α k)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  by_cases hs1 : s ≤ 1 / 2
  · by_cases ht1 : t ≤ 1 / 2
    · simp only [γ0, if_pos hs1, if_pos ht1]; exact hR s t
    · push Not at ht1
      simp only [γ0, if_pos hs1, if_neg (not_le.mpr ht1)]
      calc dist (γR k s) (γL k t)
          ≤ dist (γR k s) (γR k (1 / 2)) + dist (γR k (1 / 2)) (γL k t) := dist_triangle _ _ _
        _ = dist (γR k s) (γR k (1 / 2)) + dist (γL k (1 / 2)) (γL k t) := by rw [γR_half, γL_half]
        _ ≤ 4 * (π - α k) * |1 / 2 - s| + 4 * (π - α k) * |t - 1 / 2| := add_le_add (hR _ _) (hL _ _)
        _ = 4 * (π - α k) * |t - s| := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
            ring
  · push Not at hs1
    by_cases ht1 : t ≤ 1 / 2
    · simp only [γ0, if_neg (not_le.mpr hs1), if_pos ht1]
      calc dist (γL k s) (γR k t)
          ≤ dist (γL k s) (γL k (1 / 2)) + dist (γL k (1 / 2)) (γR k t) := dist_triangle _ _ _
        _ = dist (γL k s) (γL k (1 / 2)) + dist (γR k (1 / 2)) (γR k t) := by rw [γL_half, γR_half]
        _ ≤ 4 * (π - α k) * |1 / 2 - s| + 4 * (π - α k) * |t - 1 / 2| := add_le_add (hL _ _) (hR _ _)
        _ = 4 * (π - α k) * |t - s| := by
            rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
            ring
    · push Not at ht1
      simp only [γ0, if_neg (not_le.mpr hs1), if_neg (not_le.mpr ht1)]
      exact hL s t

private lemma γ_eq_γ0_on_Icc (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    γ k t = γ0 k t := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · unfold γ; rw [Int.fract_one, γ0_zero, γ0_one]
  · unfold γ; rw [Int.fract_eq_self.mpr ⟨ht.1, ht1⟩]

private lemma fin_sum_sub : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
    (∑ i : Fin n, (t i.succ - t i.castSucc)) = t (Fin.last n) - t 0
  | 0, t => by simp
  | n + 1, t => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [fin_sum_sub n (fun i => t i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

private lemma partitionLengths_le (k : ℕ) :
    ∀ l ∈ partitionLengths (γ k), l ≤ 4 * (π - α k) := by
  rintro l ⟨n, t, hmono, ht0, htn, rfl⟩
  have hpiα := pi_sub_α_pos k
  have hmem : ∀ j : Fin (n + 1), t j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le j), htn ▸ hmono.monotone (Fin.le_last j)⟩
  have hterm : ∀ i : Fin n,
      dist (γ k (t i.castSucc)) (γ k (t i.succ)) ≤
        4 * (π - α k) * (t i.succ - t i.castSucc) := by
    intro i
    rw [γ_eq_γ0_on_Icc k (hmem i.castSucc), γ_eq_γ0_on_Icc k (hmem i.succ)]
    have hlt : t i.castSucc < t i.succ := hmono (Fin.castSucc_lt_succ)
    have hlip := γ0_lipschitz k (t i.castSucc) (t i.succ)
    rwa [abs_of_pos (sub_pos.mpr hlt)] at hlip
  calc ∑ i : Fin n, dist (γ k (t i.castSucc)) (γ k (t i.succ))
      ≤ ∑ i : Fin n, 4 * (π - α k) * (t i.succ - t i.castSucc) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 4 * (π - α k) * ∑ i : Fin n, (t i.succ - t i.castSucc) := (Finset.mul_sum _ _ _).symm
    _ = 4 * (π - α k) * (t (Fin.last n) - t 0) := by
        congr 1
        exact fin_sum_sub n t
    _ = 4 * (π - α k) := by rw [htn, ht0]; ring

private lemma bddAbove_partitionLengths (k : ℕ) : BddAbove (partitionLengths (γ k)) :=
  ⟨4 * (π - α k), partitionLengths_le k⟩

private lemma uniform_partition_mem (k m : ℕ) (hm : 0 < m) :
    4 * (m : ℝ) * Real.sin ((π - α k) / (m : ℝ)) ∈ partitionLengths (γ k) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpiα := pi_sub_α_pos k
  refine ⟨2 * m, fun i : Fin (2 * m + 1) => (i : ℝ) / (2 * (m : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
  · simp
  · simp only [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hmpos.ne']
  · have hterm : ∀ i : Fin (2 * m),
        dist (γ k ((i.castSucc : ℝ) / (2 * (m : ℝ)))) (γ k ((i.succ : ℝ) / (2 * (m : ℝ)))) =
          2 * Real.sin ((π - α k) / (m : ℝ)) := by
      intro i
      have hi1 : (i.castSucc : ℝ) / (2 * (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one (by positivity)]; exact_mod_cast (show i.1 ≤ 2 * m by omega)
      have hi2 : (i.succ : ℝ) / (2 * (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one (by positivity)]; exact_mod_cast (show i.1 + 1 ≤ 2 * m by omega)
      rw [γ_eq_γ0_on_Icc k hi1, γ_eq_γ0_on_Icc k hi2]
      have hsin_pos : 0 ≤ Real.sin ((π - α k) / (m : ℝ)) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
        rw [div_le_iff₀ hmpos]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith [α_pos k]
      by_cases hi : i.1 < m
      · have hle1 : (i.1 : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (i.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le
          linarith
        have hle2 : (((i.1 + 1 : ℕ) : ℝ)) / (2 * (m : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : ((i.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
          linarith
        simp only [Fin.val_castSucc, Fin.val_succ, γ0, if_pos hle1, if_pos hle2, γR]
        rw [dist_circle_pts]
        have hdiff : (θR k ((i.1 : ℝ) / (2 * (m : ℝ))) -
            θR k (((i.1 + 1 : ℕ) : ℝ) / (2 * (m : ℝ)))) / 2 =
            -((π - α k) / (m : ℝ)) := by
          unfold θR; push_cast; field_simp [hmpos.ne']; ring
        rw [hdiff, Real.sin_neg, abs_neg, abs_of_nonneg hsin_pos]
      · push Not at hi
        have hge1 : 1 / 2 ≤ (i.1 : ℝ) / (2 * (m : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi
          linarith
        have hgt2 : 1 / 2 < (((i.1 + 1 : ℕ) : ℝ)) / (2 * (m : ℝ)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          have : (m : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < i.1 + 1)
          linarith
        have hγ0_1 : γ0 k ((i.1 : ℝ) / (2 * (m : ℝ))) = γL k ((i.1 : ℝ) / (2 * (m : ℝ))) := by
          rcases eq_or_lt_of_le hge1 with heq | hlt
          · rw [← heq, γ0_half, γL_half]
          · simp only [γ0, if_neg (not_le.mpr hlt)]
        have hγ0_2 : γ0 k (((i.1 + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) =
            γL k (((i.1 + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) := by
          simp only [γ0, if_neg (not_le.mpr hgt2)]
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [hγ0_1, hγ0_2]
        unfold γL
        rw [dist_circle_pts]
        have hdiff : (θL k ((i.1 : ℝ) / (2 * (m : ℝ))) -
            θL k (((i.1 + 1 : ℕ) : ℝ) / (2 * (m : ℝ)))) / 2 =
            -((π - α k) / (m : ℝ)) := by
          unfold θL; push_cast; field_simp [hmpos.ne']; ring
        rw [hdiff, Real.sin_neg, abs_neg, abs_of_nonneg hsin_pos]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    ring

private lemma perimeter_γ (k : ℕ) : perimeter (γ k) = 4 * (π - α k) := by
  apply le_antisymm
  · refine csSup_le ⟨_, uniform_partition_mem k 1 one_pos⟩ (partitionLengths_le k)
  · have hlim : Tendsto (fun m : ℕ => 4 * (m : ℝ) * Real.sin ((π - α k) / (m : ℝ)))
        atTop (𝓝 (4 * (π - α k))) := by
      have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul, inv_mul_eq_div] at hderiv
      have hseq : Tendsto (fun m : ℕ => (π - α k) / (m : ℝ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.eventually_atTop.mpr ⟨1, fun m hm =>
          (div_pos (pi_sub_α_pos k) (by exact_mod_cast hm)).ne'⟩⟩
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := π - α k)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hcomp := (hderiv.comp hseq).const_mul (4 * (π - α k))
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hpiα : π - α k ≠ 0 := (pi_sub_α_pos k).ne'
      dsimp [Function.comp_def]
      field_simp [hm0, hpiα]
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact le_csSup (bddAbove_partitionLengths k) (uniform_partition_mem k m hm)

private lemma isJordanRegion_S (k : ℕ) : IsJordanRegion (S k) (γ k) := by
  refine ⟨?_, ?_, ?_, continuous_γ k, periodic_γ k, injOn_γ k, range_γ k,
    bddAbove_partitionLengths k, ?_⟩
  · exact (isCompact_closedBall (cL k) 1).union (isCompact_closedBall (cR k) 1)
  · rw [interior_S]
    exact ⟨cR k, Or.inr (Metric.mem_ball_self one_pos)⟩
  · rw [interior_S, closure_union, closure_ball (cL k) one_ne_zero, closure_ball (cR k) one_ne_zero]
    rfl
  · rw [perimeter_γ]; linarith [pi_sub_α_pos k]

private lemma tendsto_perimeter_γ : Tendsto (fun k : ℕ => perimeter (γ k)) atTop (𝓝 (4 * π)) := by
  simp_rw [perimeter_γ]
  simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
    ((tendsto_const_nhds (x := π)).sub tendsto_α)

/-
### Part 3: Area limit `(volume (S k)).toReal → 2 * π`
-/

private lemma volume_diskL (k : ℕ) : volume (diskL k) = ENNReal.ofReal π := by
  simp [diskL, EuclideanSpace.volume_closedBall_fin_two]

private lemma volume_diskR (k : ℕ) : volume (diskR k) = ENNReal.ofReal π := by
  simp [diskR, EuclideanSpace.volume_closedBall_fin_two]

private lemma diskL_inter_diskR_subset (k : ℕ) :
    diskL k ∩ diskR k ⊆ Metric.closedBall (0 : Plane) (Real.sqrt (2 * (1 - Real.cos (α k)))) := by
  intro p ⟨hpL, hpR⟩
  rw [diskL, Metric.mem_closedBall] at hpL
  rw [diskR, Metric.mem_closedBall] at hpR
  rw [Metric.mem_closedBall]
  have hsqL : (p 0 + Real.cos (α k)) ^ 2 + p 1 ^ 2 ≤ 1 := by
    have h := dist_sq_plane p (cL k)
    have h0 : (cL k) 0 = -Real.cos (α k) := rfl
    have h1 : (cL k) 1 = 0 := rfl
    rw [h0, h1, sub_neg_eq_add, sub_zero] at h
    nlinarith [dist_nonneg (x := p) (y := cL k)]
  have hsqR : (p 0 - Real.cos (α k)) ^ 2 + p 1 ^ 2 ≤ 1 := by
    have h := dist_sq_plane p (cR k)
    have h0 : (cR k) 0 = Real.cos (α k) := rfl
    have h1 : (cR k) 1 = 0 := rfl
    rw [h0, h1, sub_zero] at h
    nlinarith [dist_nonneg (x := p) (y := cR k)]
  have hcos := cos_α_pos k
  have hcos_le : Real.cos (α k) ≤ 1 := Real.cos_le_one (α k)
  have hx1 : p 0 + Real.cos (α k) ≤ 1 := by nlinarith [sq_nonneg (p 1)]
  have hx2 : Real.cos (α k) - p 0 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
  have hx_sq : p 0 ^ 2 ≤ (1 - Real.cos (α k)) ^ 2 := by nlinarith
  have hy_sq : p 1 ^ 2 ≤ 1 - Real.cos (α k) ^ 2 := by
    by_cases hp0 : 0 ≤ p 0
    · nlinarith
    · nlinarith
  have hdist0 : dist p (0 : Plane) ^ 2 ≤ 2 * (1 - Real.cos (α k)) := by
    rw [dist_sq_plane]
    simp only [PiLp.zero_apply, sub_zero]
    nlinarith
  have hnn : 0 ≤ 2 * (1 - Real.cos (α k)) := by linarith
  calc dist p (0 : Plane) = Real.sqrt (dist p (0 : Plane) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (2 * (1 - Real.cos (α k))) := Real.sqrt_le_sqrt hdist0

private lemma tendsto_volume_S :
    Tendsto (fun k : ℕ => (volume (S k)).toReal) atTop (𝓝 (2 * π)) := by
  have hupper : ∀ k : ℕ, (volume (S k)).toReal ≤ 2 * π := fun k => by
    have hle : volume (S k) ≤ ENNReal.ofReal (2 * π) := by
      calc volume (S k) ≤ volume (diskL k) + volume (diskR k) := measure_union_le _ _
        _ = ENNReal.ofReal π + ENNReal.ofReal π := by rw [volume_diskL, volume_diskR]
        _ = ENNReal.ofReal (2 * π) := by rw [← ENNReal.ofReal_add pi_pos.le pi_pos.le, two_mul]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
      ENNReal.ofReal_ne_top).mpr hle |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hlower : ∀ k : ℕ, 2 * π - 2 * (1 - Real.cos (α k)) * π ≤ (volume (S k)).toReal := fun k => by
    have hadd := measure_union_add_inter (μ := volume) (diskL k) (isClosed_closedBall.measurableSet)
      (t := diskR k)
    change volume (S k) + volume (diskL k ∩ diskR k) = volume (diskL k) + volume (diskR k) at hadd
    rw [volume_diskL, volume_diskR, ← ENNReal.ofReal_add pi_pos.le pi_pos.le, ← two_mul] at hadd
    have hS_fin : volume (S k) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by rw [← hadd]; exact le_self_add)
    have hI_le : volume (diskL k ∩ diskR k) ≤ ENNReal.ofReal (2 * (1 - Real.cos (α k)) * π) := by
      calc volume (diskL k ∩ diskR k)
          ≤ volume (Metric.closedBall (0 : Plane) (Real.sqrt (2 * (1 - Real.cos (α k))))) :=
            measure_mono (diskL_inter_diskR_subset k)
        _ = ENNReal.ofReal (Real.sqrt (2 * (1 - Real.cos (α k)))) ^ 2 * ENNReal.ofReal π :=
            EuclideanSpace.volume_closedBall_fin_two _ _
        _ = ENNReal.ofReal (2 * (1 - Real.cos (α k)) * π) := by
            have hnn : 0 ≤ 2 * (1 - Real.cos (α k)) := by linarith [Real.cos_le_one (α k)]
            rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hnn,
              ← ENNReal.ofReal_mul hnn]
    have hI_fin : volume (diskL k ∩ diskR k) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_le
    have haddR := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hS_fin hI_fin, ENNReal.toReal_ofReal (by positivity)] at haddR
    have hI_R : (volume (diskL k ∩ diskR k)).toReal ≤ 2 * (1 - Real.cos (α k)) * π :=
      (ENNReal.toReal_le_toReal hI_fin ENNReal.ofReal_ne_top).mpr hI_le |>.trans_eq
        (ENNReal.toReal_ofReal (by have := Real.cos_le_one (α k); nlinarith [pi_pos]))
    linarith
  have hlo_lim : Tendsto (fun k : ℕ => 2 * π - 2 * (1 - Real.cos (α k)) * π) atTop (𝓝 (2 * π)) := by
    have hcos : Tendsto (fun k : ℕ => Real.cos (α k)) atTop (𝓝 1) := by
      simpa [Real.cos_zero, Function.comp_def] using (Real.continuous_cos.tendsto 0).comp tendsto_α
    have h := (tendsto_const_nhds (x := 2 * π)).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos)).mul
        (tendsto_const_nhds (x := π)))
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hlower hupper

/-
### Part 4: Invisible-pair measure limit `((volume.prod volume) (invisiblePairs (S k))).toReal → 2 * π²`
-/

private noncomputable def uL : Set Plane := Metric.ball (mkPt (-1) 0) 1

private noncomputable def uR : Set Plane := Metric.ball (mkPt 1 0) 1

private lemma uL_x_neg {p : Plane} (hp : p ∈ uL) : p 0 < 0 := by
  rw [uL, Metric.mem_ball] at hp
  have hsq : (p 0 + 1) ^ 2 + p 1 ^ 2 < 1 := by
    have h := dist_sq_plane p (mkPt (-1) 0)
    simp only [mkPt_zero, mkPt_one, sub_neg_eq_add, sub_zero] at h
    nlinarith [dist_nonneg (x := p) (y := mkPt (-1) 0)]
  nlinarith [sq_nonneg (p 1)]

private lemma uR_x_pos {p : Plane} (hp : p ∈ uR) : 0 < p 0 := by
  rw [uR, Metric.mem_ball] at hp
  have hsq : (p 0 - 1) ^ 2 + p 1 ^ 2 < 1 := by
    have h := dist_sq_plane p (mkPt 1 0)
    simp only [mkPt_zero, mkPt_one, sub_zero] at h
    nlinarith [dist_nonneg (x := p) (y := mkPt 1 0)]
  nlinarith [sq_nonneg (p 1)]

private lemma invisiblePairs_subset (k : ℕ) :
    invisiblePairs (S k) ⊆ (diskL k ×ˢ diskR k) ∪ (diskR k ×ˢ diskL k) := by
  rintro ⟨p, q⟩ ⟨hp, hq, t, ht, hout⟩
  rcases hp with hpL | hpR <;> rcases hq with hqL | hqR
  · exfalso
    have hconv := (convex_closedBall (cL k) (1 : ℝ)) hpL hqL (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hout (Or.inl hconv)
  · exact Or.inl ⟨hpL, hqR⟩
  · exact Or.inr ⟨hpR, hqL⟩
  · exfalso
    have hconv := (convex_closedBall (cR k) (1 : ℝ)) hpR hqR (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hout (Or.inr hconv)

private lemma volume_invisiblePairs_le (k : ℕ) :
    (volume.prod volume) (invisiblePairs (S k)) ≤ ENNReal.ofReal (2 * π ^ 2) := by
  calc (volume.prod volume) (invisiblePairs (S k))
      ≤ (volume.prod volume) ((diskL k ×ˢ diskR k) ∪ (diskR k ×ˢ diskL k)) :=
        measure_mono (invisiblePairs_subset k)
    _ ≤ (volume.prod volume) (diskL k ×ˢ diskR k) + (volume.prod volume) (diskR k ×ˢ diskL k) :=
        measure_union_le _ _
    _ = volume (diskL k) * volume (diskR k) + volume (diskR k) * volume (diskL k) := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = ENNReal.ofReal (2 * π ^ 2) := by
        rw [volume_diskL, volume_diskR, ← ENNReal.ofReal_mul pi_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma volume_collinear_zero :
    (volume.prod volume) ({z : Plane × Plane | z.1 0 ≠ 0 ∧ z.1 0 * z.2 1 = z.1 1 * z.2 0}) = 0 := by
  set Z : Set (Plane × Plane) := {z : Plane × Plane | z.1 0 ≠ 0 ∧ z.1 0 * z.2 1 = z.1 1 * z.2 0}
  have hmeas : MeasurableSet Z := by
    have hc1 : Continuous (fun z : Plane × Plane => z.1 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
    have hc2 : Continuous (fun z : Plane × Plane => z.1 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst
    have hc3 : Continuous (fun z : Plane × Plane => z.2 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
    have hc4 : Continuous (fun z : Plane × Plane => z.2 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
    have hm1 : MeasurableSet {z : Plane × Plane | z.1 0 ≠ 0} :=
      (isClosed_eq hc1 continuous_const).measurableSet.compl
    have hm2 : MeasurableSet {z : Plane × Plane | z.1 0 * z.2 1 = z.1 1 * z.2 0} :=
      (isClosed_eq (hc1.mul hc4) (hc2.mul hc3)).measurableSet
    exact hm1.inter hm2
  rw [Measure.prod_apply hmeas]
  calc (∫⁻ p : Plane, volume (Prod.mk p ⁻¹' Z))
      = ∫⁻ _ : Plane, (0 : ENNReal) := by
        refine lintegral_congr fun p => ?_
        by_cases hp0 : p 0 = 0
        · have hemp : Prod.mk p ⁻¹' Z = ∅ := by
            ext q; simp [Z, hp0]
          rw [hemp, measure_empty]
        · let L : Plane →ₗ[ℝ] ℝ :=
            { toFun := fun q => p 0 * q 1 - p 1 * q 0
              map_add' := fun x y => by simp; ring
              map_smul' := fun r x => by simp; ring }
          have hslice : Prod.mk p ⁻¹' Z = (LinearMap.ker L : Set Plane) := by
            ext q
            simp only [Set.mem_preimage, Z, Set.mem_ofPred_eq, hp0, ne_eq, not_false_eq_true, true_and,
              SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
          have hker_ne : LinearMap.ker L ≠ ⊤ := by
            intro htop
            have hmem : mkPt 0 1 ∈ LinearMap.ker L := by rw [htop]; trivial
            simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one,
              mul_one, mul_zero, sub_zero] at hmem
            exact hp0 hmem
          rw [hslice]
          exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne
    _ = 0 := lintegral_zero

private noncomputable def wLR (k : ℕ) : Set (Plane × Plane) :=
  {z : Plane × Plane | z.1 ∈ uL ∧ z.2 ∈ uR ∧ z.1 ∈ diskL k ∧ z.2 ∈ diskR k ∧
    Real.sin (α k) < |z.2 0 * z.1 1 - z.1 0 * z.2 1| / (z.2 0 - z.1 0)}

private noncomputable def wRL (k : ℕ) : Set (Plane × Plane) :=
  {z : Plane × Plane | z.1 ∈ uR ∧ z.2 ∈ uL ∧ z.1 ∈ diskR k ∧ z.2 ∈ diskL k ∧
    Real.sin (α k) < |z.1 0 * z.2 1 - z.2 0 * z.1 1| / (z.1 0 - z.2 0)}

private lemma wLR_subset_invisible (k : ℕ) : wLR k ⊆ invisiblePairs (S k) := by
  rintro ⟨p, q⟩ ⟨hpU, hqU, hpD, hqD, hsin⟩
  refine ⟨Or.inl hpD, Or.inr hqD, ?_⟩
  have hp0 : p 0 < 0 := uL_x_neg hpU
  have hq0 : 0 < q 0 := uR_x_pos hqU
  have hden : 0 < q 0 - p 0 := by linarith
  set t : ℝ := -p 0 / (q 0 - p 0)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  set m : Plane := (1 - t) • p + t • q
  have hm0 : m 0 = 0 := by
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    field_simp [hden.ne']
    ring
  have hm1 : m 1 = (q 0 * p 1 - p 0 * q 1) / (q 0 - p 0) := by
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    field_simp [hden.ne']
    ring
  have habs_m1 : Real.sin (α k) < |m 1| := by
    rw [hm1, abs_div, abs_of_pos hden]
    exact hsin
  have hm1_sq : Real.sin (α k) ^ 2 < m 1 ^ 2 := by
    nlinarith [sq_abs (m 1), sin_α_pos k]
  intro hmS
  rcases hmS with hmL | hmR
  · have hle : dist m (cL k) ≤ 1 := Metric.mem_closedBall.mp hmL
    have hsq := dist_sq_plane m (cL k)
    have h0 : (cL k) 0 = -Real.cos (α k) := rfl
    have h1 : (cL k) 1 = 0 := rfl
    rw [hm0, h0, h1] at hsq
    nlinarith [Real.sin_sq_add_cos_sq (α k), dist_nonneg (x := m) (y := cL k)]
  · have hle : dist m (cR k) ≤ 1 := Metric.mem_closedBall.mp hmR
    have hsq := dist_sq_plane m (cR k)
    have h0 : (cR k) 0 = Real.cos (α k) := rfl
    have h1 : (cR k) 1 = 0 := rfl
    rw [hm0, h0, h1] at hsq
    nlinarith [Real.sin_sq_add_cos_sq (α k), dist_nonneg (x := m) (y := cR k)]

private lemma wRL_subset_invisible (k : ℕ) : wRL k ⊆ invisiblePairs (S k) := by
  rintro ⟨p, q⟩ ⟨hpU, hqU, hpD, hqD, hsin⟩
  have hmem : (q, p) ∈ wLR k := ⟨hqU, hpU, hqD, hpD, hsin⟩
  obtain ⟨hqS, hpS, t, ht, hout⟩ := wLR_subset_invisible k hmem
  refine ⟨hpS, hqS, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  have heq : (1 - (1 - t)) • p + (1 - t) • q = (1 - t) • q + t • p := by
    rw [sub_sub_cancel, add_comm]
  rwa [heq]

private lemma eventually_mem_wLR {p q : Plane} (hp : p ∈ uL) (hq : q ∈ uR)
    (hnc : p 0 * q 1 ≠ p 1 * q 0) : ∀ᶠ k in atTop, (p, q) ∈ wLR k := by
  have hp0 : p 0 < 0 := uL_x_neg hp
  have hq0 : 0 < q 0 := uR_x_pos hq
  have hden : 0 < q 0 - p 0 := by linarith
  have hcL_lim : Tendsto (fun k : ℕ => dist p (cL k)) atTop (𝓝 (dist p (mkPt (-1) 0))) := by
    have hcos : Tendsto (fun k : ℕ => Real.cos (α k)) atTop (𝓝 1) := by
      simpa [Real.cos_zero, Function.comp_def] using (Real.continuous_cos.tendsto 0).comp tendsto_α
    have hc_lim : Tendsto cL atTop (𝓝 (mkPt (-1) 0)) := by
      have hcont : Continuous (fun x : ℝ => mkPt (-x) 0) :=
        continuous_mkPt continuous_id.neg continuous_const
      show Tendsto (fun k : ℕ => mkPt (-Real.cos (α k)) 0) atTop (𝓝 (mkPt (-1) 0))
      simpa [Function.comp_def] using (hcont.tendsto 1).comp hcos
    exact (continuous_const.dist continuous_id).tendsto _ |>.comp hc_lim
  have hcR_lim : Tendsto (fun k : ℕ => dist q (cR k)) atTop (𝓝 (dist q (mkPt 1 0))) := by
    have hcos : Tendsto (fun k : ℕ => Real.cos (α k)) atTop (𝓝 1) := by
      simpa [Real.cos_zero, Function.comp_def] using (Real.continuous_cos.tendsto 0).comp tendsto_α
    have hc_lim : Tendsto cR atTop (𝓝 (mkPt 1 0)) := by
      have hcont : Continuous (fun x : ℝ => mkPt x 0) :=
        continuous_mkPt continuous_id continuous_const
      show Tendsto (fun k : ℕ => mkPt (Real.cos (α k)) 0) atTop (𝓝 (mkPt 1 0))
      simpa [Function.comp_def] using (hcont.tendsto 1).comp hcos
    exact (continuous_const.dist continuous_id).tendsto _ |>.comp hc_lim
  have hsin_lim : Tendsto (fun k : ℕ => Real.sin (α k)) atTop (𝓝 0) := by
    simpa [Real.sin_zero, Function.comp_def] using (Real.continuous_sin.tendsto 0).comp tendsto_α
  have hpos_val : 0 < |q 0 * p 1 - p 0 * q 1| / (q 0 - p 0) := by
    refine div_pos (abs_pos.mpr ?_) hden
    intro h0
    apply hnc
    linarith
  have hev1 : ∀ᶠ k in atTop, dist p (cL k) < 1 := hcL_lim (Iio_mem_nhds (Metric.mem_ball.mp hp))
  have hev2 : ∀ᶠ k in atTop, dist q (cR k) < 1 := hcR_lim (Iio_mem_nhds (Metric.mem_ball.mp hq))
  have hev3 : ∀ᶠ k in atTop, Real.sin (α k) < |q 0 * p 1 - p 0 * q 1| / (q 0 - p 0) :=
    hsin_lim (Iio_mem_nhds hpos_val)
  filter_upwards [hev1, hev2, hev3] with k hk1 hk2 hk3
  exact ⟨hp, hq, Metric.mem_closedBall.mpr hk1.le, Metric.mem_closedBall.mpr hk2.le, hk3⟩

private lemma tendsto_volume_invisiblePairs :
    Tendsto (fun k : ℕ => ((volume.prod volume) (invisiblePairs (S k))).toReal)
      atTop (𝓝 (2 * π ^ 2)) := by
  let eLR : ℕ → Set (Plane × Plane) := fun n => ⋂ k ≥ n, wLR k
  let eRL : ℕ → Set (Plane × Plane) := fun n => ⋂ k ≥ n, wRL k
  let eBoth : ℕ → Set (Plane × Plane) := fun n => eLR n ∪ eRL n
  have hmono : Monotone eBoth := by
    intro m n hmn z hz
    rcases hz with h1 | h2
    · left
      simp only [eLR, Set.mem_iInter] at h1 ⊢
      intro k hk; exact h1 k (hmn.trans hk)
    · right
      simp only [eRL, Set.mem_iInter] at h2 ⊢
      intro k hk; exact h2 k (hmn.trans hk)
  have hsub_inv : ∀ n : ℕ, eBoth n ⊆ invisiblePairs (S n) := by
    intro n z hz
    rcases hz with h1 | h2
    · exact wLR_subset_invisible n (by simp only [eLR, Set.mem_iInter] at h1; exact h1 n le_rfl)
    · exact wRL_subset_invisible n (by simp only [eRL, Set.mem_iInter] at h2; exact h2 n le_rfl)
  set G : Set (Plane × Plane) := (uL ×ˢ uR) ∪ (uR ×ˢ uL)
  set Z : Set (Plane × Plane) := {z : Plane × Plane | z.1 0 ≠ 0 ∧ z.1 0 * z.2 1 = z.1 1 * z.2 0}
  have hG_sub : G \ Z ⊆ ⋃ n : ℕ, eBoth n := by
    rintro ⟨p, q⟩ ⟨hG, hnotZ⟩
    rcases hG with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hp0 : p 0 ≠ 0 := (uL_x_neg hp).ne
      have hnc : p 0 * q 1 ≠ p 1 * q 0 := fun h => hnotZ ⟨hp0, h⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_mem_wLR hp hq hnc)
      refine Set.mem_iUnion.mpr ⟨N, Or.inl ?_⟩
      simp only [eLR, Set.mem_iInter]
      exact hN
    · have hp0 : p 0 ≠ 0 := (uR_x_pos hp).ne'
      have hnc : q 0 * p 1 ≠ q 1 * p 0 := fun h => hnotZ ⟨hp0, by linarith⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_mem_wLR hq hp hnc)
      refine Set.mem_iUnion.mpr ⟨N, Or.inr ?_⟩
      simp only [eRL, Set.mem_iInter]
      intro k hk
      obtain ⟨hqU, hpU, hqD, hpD, hsin⟩ := hN k hk
      exact ⟨hpU, hqU, hpD, hqD, hsin⟩
  have hvol_G : (volume.prod volume) G = ENNReal.ofReal (2 * π ^ 2) := by
    have hdisj : Disjoint (uL ×ˢ uR) (uR ×ˢ uL) := by
      rw [Set.disjoint_left]
      rintro ⟨p, q⟩ ⟨hpL, _⟩ ⟨hpR, _⟩
      linarith [uL_x_neg hpL, uR_x_pos hpR]
    have hm1 : MeasurableSet (uL ×ˢ uR) := isOpen_ball.measurableSet.prod isOpen_ball.measurableSet
    have hm2 : MeasurableSet (uR ×ˢ uL) := isOpen_ball.measurableSet.prod isOpen_ball.measurableSet
    rw [measure_union hdisj hm2, Measure.prod_prod, Measure.prod_prod]
    simp only [uL, uR, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul]
    rw [← ENNReal.ofReal_mul pi_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hvol_GZ : (volume.prod volume) (G \ Z) = ENNReal.ofReal (2 * π ^ 2) := by
    have hle1 : (volume.prod volume) (G \ Z) ≤ (volume.prod volume) G := measure_mono Set.sdiff_subset
    have hle2 : (volume.prod volume) G ≤ (volume.prod volume) (G \ Z) + (volume.prod volume) Z := by
      calc (volume.prod volume) G
          ≤ (volume.prod volume) ((G \ Z) ∪ Z) := measure_mono (by intro x hx; by_cases h : x ∈ Z <;> simp [hx, h])
        _ ≤ (volume.prod volume) (G \ Z) + (volume.prod volume) Z := measure_union_le _ _
    rw [volume_collinear_zero, add_zero] at hle2
    rw [le_antisymm hle1 hle2, hvol_G]
  have hvol_iUnion : (volume.prod volume) (⋃ n : ℕ, eBoth n) = ENNReal.ofReal (2 * π ^ 2) := by
    apply le_antisymm
    · have hsubG : (⋃ n : ℕ, eBoth n) ⊆ G := by
        refine Set.iUnion_subset fun n z hz => ?_
        rcases hz with h1 | h2
        · simp only [eLR, Set.mem_iInter] at h1
          obtain ⟨hp, hq, _, _, _⟩ := h1 n le_rfl
          exact Or.inl ⟨hp, hq⟩
        · simp only [eRL, Set.mem_iInter] at h2
          obtain ⟨hp, hq, _, _, _⟩ := h2 n le_rfl
          exact Or.inr ⟨hp, hq⟩
      exact (measure_mono hsubG).trans_eq hvol_G
    · rw [← hvol_GZ]
      exact measure_mono hG_sub
  have hlim_e : Tendsto (fun n : ℕ => ((volume.prod volume) (eBoth n)).toReal)
      atTop (𝓝 (2 * π ^ 2)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := volume.prod volume) hmono
    rw [hvol_iUnion] at ht
    have hcont := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp ht
    rw [ENNReal.toReal_ofReal (by positivity)] at hcont
    exact hcont
  have hlower : ∀ k : ℕ, ((volume.prod volume) (eBoth k)).toReal ≤
      ((volume.prod volume) (invisiblePairs (S k))).toReal := fun k =>
    (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (hsub_inv k)).trans (volume_invisiblePairs_le k)))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_invisiblePairs_le k))).mpr
      (measure_mono (hsub_inv k))
  have hupper : ∀ k : ℕ, ((volume.prod volume) (invisiblePairs (S k))).toReal ≤ 2 * π ^ 2 := fun k =>
    (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_invisiblePairs_le k))
      ENNReal.ofReal_ne_top).mpr (volume_invisiblePairs_le k) |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_e tendsto_const_nhds hlower hupper

end MO261700H1

theorem OMA.solution : OMA.R_mo_261700_R1.H1 :=
  ⟨MO261700H1.S, MO261700H1.γ, MO261700H1.isJordanRegion_S, MO261700H1.tendsto_volume_S,
    MO261700H1.tendsto_perimeter_γ, MO261700H1.tendsto_volume_invisiblePairs⟩
