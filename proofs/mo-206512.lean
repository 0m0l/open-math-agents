import OMAStatements.S_mo_206512
import Mathlib
-- Credit: @pankajarm

namespace OMA.X185w3C

open intervalIntegral Set
open OMA.S_mo_206512

theorem ftc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    f x - f y = ∫ t in y..x, deriv f t := by
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => (hf.differentiable one_ne_zero t).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)]

theorem int_diff {f : ℝ → ℝ} (hc : Continuous f) (a b x : ℝ) :
    (∫ y in a..b, (f x - f y)) = (b - a) * f x - ∫ y in a..b, f y := by
  rw [integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), integral_const,
    smul_eq_mul]

theorem int_abs {a b x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in a..b, |x - y|) = ((x - a) ^ 2 + (b - x) ^ 2) / 2 := by
  have hc : Continuous (fun y : ℝ => |x - y|) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable a x) (hc.intervalIntegrable x b)]
  have h1 : (∫ y in a..x, |x - y|) = ∫ y in a..x, (x - y) := by
    refine integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hx.1] at hy
    rw [abs_of_nonneg (by linarith [hy.2])]
  have h2 : (∫ y in x..b, |x - y|) = ∫ y in x..b, (y - x) := by
    refine integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hx.2] at hy
    rw [abs_of_nonpos (by linarith [hy.1])]; ring
  rw [h1, h2, integral_sub intervalIntegrable_const intervalIntegrable_id,
    integral_sub intervalIntegrable_id intervalIntegrable_const]
  simp only [integral_id, integral_const, smul_eq_mul]
  ring

theorem core1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b K : ℝ} (hab : a < b)
    (h0 : ∫ x in a..b, f x = 0) (hK : ∀ x ∈ Icc a b, |deriv f x| ≤ K) :
    ∀ x ∈ Icc a b, |f x| ≤ (b - a) / 2 * K := by
  intro x hx
  have hc := hf.continuous
  have e := int_diff hc a b x
  rw [h0, sub_zero] at e
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a ⟨le_rfl, hab.le⟩)
  have hb : ∀ y ∈ Icc a b, |f x - f y| ≤ K * |x - y| := by
    intro y hy
    have := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hf.differentiable one_ne_zero t) (fun t ht => by
        rw [Real.norm_eq_abs]; exact hK t ht) hy hx
    simpa [Real.norm_eq_abs] using this
  have hle : |∫ y in a..b, (f x - f y)| ≤ ∫ y in a..b, K * |x - y| := by
    refine (abs_integral_le_integral_abs hab.le).trans ?_
    refine integral_mono_on hab.le ((continuous_const.sub hc).abs.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun y hy => hb y hy)
  rw [e, integral_const_mul, int_abs hx, abs_mul, abs_of_pos (by linarith)] at hle
  have hq : (x - a) ^ 2 + (b - x) ^ 2 ≤ (b - a) ^ 2 := by nlinarith [hx.1, hx.2]
  have : (b - a) * |f x| ≤ (b - a) * ((b - a) / 2 * K) := by
    calc (b - a) * |f x| ≤ K * (((x - a) ^ 2 + (b - x) ^ 2) / 2) := hle
      _ ≤ K * ((b - a) ^ 2 / 2) := by gcongr
      _ = (b - a) * ((b - a) / 2 * K) := by ring
  exact le_of_mul_le_mul_left this (by linarith)

theorem diff_le_L1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ} :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, y ≤ x → |f x - f y| ≤ ∫ t in a..b, |deriv f t| := by
  intro x hx y hy hyx
  have hd := hf.continuous_deriv le_rfl
  rw [ftc hf]
  refine (abs_integral_le_integral_abs hyx).trans ?_
  exact integral_mono_interval hy.1 hyx hx.2
    (Filter.Eventually.of_forall (fun t => abs_nonneg _)) (hd.abs.intervalIntegrable _ _)

theorem core3 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a < b)
    (h0 : ∫ x in a..b, f x = 0) :
    (∫ x in a..b, |f x|) ≤ (b - a) * ∫ x in a..b, |deriv f x| := by
  set D := ∫ x in a..b, |deriv f x|
  have hc := hf.continuous
  have hpt : ∀ x ∈ Icc a b, |f x| ≤ D := by
    intro x hx
    have e := int_diff hc a b x
    rw [h0, sub_zero] at e
    have hb : ∀ y ∈ Icc a b, |f x - f y| ≤ D := by
      intro y hy
      rcases le_total y x with h | h
      · exact diff_le_L1 hf x hx y hy h
      · rw [abs_sub_comm]; exact diff_le_L1 hf y hy x hx h
    have hle : |∫ y in a..b, (f x - f y)| ≤ ∫ y in a..b, D := by
      refine (abs_integral_le_integral_abs hab.le).trans ?_
      exact integral_mono_on hab.le ((continuous_const.sub hc).abs.intervalIntegrable _ _)
        intervalIntegrable_const hb
    rw [e, integral_const, smul_eq_mul, abs_mul, abs_of_pos (by linarith)] at hle
    exact le_of_mul_le_mul_left hle (by linarith)
  calc (∫ x in a..b, |f x|) ≤ ∫ x in a..b, D :=
        integral_mono_on hab.le (hc.abs.intervalIntegrable _ _) intervalIntegrable_const hpt
    _ = (b - a) * D := by rw [integral_const, smul_eq_mul]

theorem cs_one {g : ℝ → ℝ} (hg : Continuous g) {c d : ℝ} (hcd : c ≤ d) :
    (∫ t in c..d, g t) ^ 2 ≤ (d - c) * ∫ t in c..d, g t ^ 2 := by
  set I := ∫ t in c..d, g t
  have h := integral_nonneg (μ := MeasureTheory.volume) hcd (fun t _ => sq_nonneg (g t * (d - c) - I))
  have ex : (fun t => (g t * (d - c) - I) ^ 2) =
      fun t => (d - c) ^ 2 * g t ^ 2 - (2 * (d - c) * I) * g t + I ^ 2 := by
    funext t; ring
  rw [ex, integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const,
    smul_eq_mul] at h
  · have hI : (∫ x in c..d, g x) = I := rfl
    rw [hI] at h
    have : 0 ≤ (d - c) * ((d - c) * (∫ t in c..d, g t ^ 2) - I ^ 2) := by
      have e2 : (d - c) * ((d - c) * (∫ t in c..d, g t ^ 2) - I ^ 2) =
        (((d - c) ^ 2 * ∫ t in c..d, g t ^ 2) - 2 * (d - c) * I * I) + (d - c) * I ^ 2 := by ring
      linarith
    rcases eq_or_lt_of_le hcd with e | e
    · subst e; simp [I]
    · nlinarith [(mul_nonneg_iff_of_pos_left (sub_pos.mpr e)).mp this]
  all_goals first
    | exact intervalIntegrable_const
    | exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem diff_sq_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ} :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, y ≤ x →
      (f x - f y) ^ 2 ≤ |x - y| * ∫ t in a..b, deriv f t ^ 2 := by
  intro x hx y hy hyx
  have hd := hf.continuous_deriv le_rfl
  rw [ftc hf, abs_of_nonneg (by linarith)]
  refine (cs_one hd hyx).trans ?_
  gcongr
  exact integral_mono_interval hy.1 hyx hx.2
    (Filter.Eventually.of_forall (fun t => sq_nonneg _)) ((hd.pow 2).intervalIntegrable _ _)

theorem core2 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a < b)
    (h0 : ∫ x in a..b, f x = 0) :
    (∫ x in a..b, f x ^ 2) ≤ (b - a) ^ 2 / 6 * ∫ x in a..b, deriv f x ^ 2 := by
  set D := ∫ x in a..b, deriv f x ^ 2
  set S := ∫ x in a..b, f x ^ 2
  have hc := hf.continuous
  have hpt : ∀ x ∈ Icc a b, (b - a) * f x ^ 2 + S ≤
      D * (x ^ 2 - (a + b) * x + (a ^ 2 + b ^ 2) / 2) := by
    intro x hx
    have ex : (fun y => (f x - f y) ^ 2) =
        fun y => f x ^ 2 - (2 * f x) * f y + f y ^ 2 := by funext y; ring
    have e : (∫ y in a..b, (f x - f y) ^ 2) = (b - a) * f x ^ 2 + S := by
      rw [ex, integral_add, integral_sub, integral_const_mul, h0, integral_const, smul_eq_mul]
      · ring
      all_goals first
        | exact intervalIntegrable_const
        | exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hb : ∀ y ∈ Icc a b, (f x - f y) ^ 2 ≤ D * |x - y| := by
      intro y hy
      rcases le_total y x with h | h
      · rw [mul_comm]; exact diff_sq_le hf x hx y hy h
      · rw [mul_comm, abs_sub_comm, ← neg_sub, neg_sq]; exact diff_sq_le hf y hy x hx h
    have hle : (∫ y in a..b, (f x - f y) ^ 2) ≤ ∫ y in a..b, D * |x - y| :=
      integral_mono_on hab.le
      (((continuous_const.sub hc).pow 2).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hb
    rw [e, integral_const_mul, int_abs hx] at hle
    linarith [show ((x - a) ^ 2 + (b - x) ^ 2) / 2 = x ^ 2 - (a + b) * x + (a ^ 2 + b ^ 2) / 2
      by ring]
  have hle := integral_mono_on (μ := MeasureTheory.volume) hab.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [integral_add, integral_const_mul, integral_const, smul_eq_mul, integral_const_mul,
    integral_add, integral_sub, integral_const_mul, integral_pow, integral_id, integral_const,
    smul_eq_mul] at hle
  · have hS : (∫ x in a..b, f x ^ 2) = S := rfl
    rw [hS] at hle
    have h5 : 2 * (b - a) * S ≤ D * ((b - a) ^ 3 / 3) := by
      convert hle using 1 <;> push_cast <;> ring
    have h4 : (b - a) * (2 * S) ≤ (b - a) * ((b - a) ^ 2 / 3 * D) := by
      linarith [show D * ((b - a) ^ 3 / 3) = (b - a) * ((b - a) ^ 2 / 3 * D) by ring,
        show 2 * (b - a) * S = (b - a) * (2 * S) by ring]
    linarith [le_of_mul_le_mul_left h4 (by linarith : (0:ℝ) < b - a)]
  all_goals first
    | exact intervalIntegrable_const
    | exact Continuous.intervalIntegrable (by fun_prop) _ _

end OMA.X185w3C
namespace OMA.X185w3C

open intervalIntegral Set
open OMA.S_mo_206512

theorem cd_iter {u : ℝ → ℝ} {m j : ℕ} (hu : ContDiff ℝ m u) (hj : j < m) :
    ContDiff ℝ 1 (iteratedDeriv j u) := by
  rw [iteratedDeriv_eq_iterate]
  apply ContDiff.iterate_deriv' 1 j
  exact hu.of_le (by exact_mod_cast (by omega : 1 + j ≤ m))

theorem down_ind {m : ℕ} {P : ℕ → Prop} (hm : P m) (hs : ∀ j < m, P (j + 1) → P j) :
    ∀ j ≤ m, P j := by
  have key : ∀ i j, j + i = m → P j := by
    intro i
    induction i with
    | zero => intro j hj; simp at hj; exact hj ▸ hm
    | succ i ih => intro j hj; exact hs j (by omega) (ih (j + 1) (by omega))
  intro j hj
  exact key (m - j) j (by omega)

theorem part1a (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ) (M : ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hz : HasZeroMoments m a b u)
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDeriv m u x| ≤ M) :
    ∀ j ≤ m, ∀ x ∈ Set.Icc a b, |iteratedDeriv j u x| ≤ ((b - a) / 2) ^ (m - j) * M := by
  refine down_ind (by simpa using hM) ?_
  intro j hj ih
  have h := core1 (cd_iter hu hj) hab (hz j hj) (K := ((b - a) / 2) ^ (m - (j + 1)) * M)
    (by rw [← iteratedDeriv_succ]; exact ih)
  intro x hx
  refine (h x hx).trans (le_of_eq ?_)
  rw [show m - j = m - (j + 1) + 1 by omega, pow_succ]; ring

theorem part1b (a b : ℝ) (hab : a < b) :
    let v : ℝ → ℝ := fun x => x - (a + b) / 2
    ContDiff ℝ (1 : ℕ) v ∧ HasZeroMoments 1 a b v ∧
    (∀ x ∈ Set.Icc a b, |iteratedDeriv 1 v x| ≤ 1) ∧
    |iteratedDeriv 0 v b| = (b - a) / 2 := by
  intro v
  refine ⟨by fun_prop, ?_, ?_, ?_⟩
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp only [iteratedDeriv_zero, v]
    rw [integral_sub intervalIntegrable_id intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · intro x _
    simp [v, iteratedDeriv_one]
  · simp only [iteratedDeriv_zero, v]
    rw [abs_of_nonneg (by linarith)]; ring

theorem part2 (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hz : HasZeroMoments m a b u) :
    ∀ j ≤ m, sobolevL2SeminormSq j a b u ≤
      ((b - a) ^ 2 / 6) ^ (m - j) * sobolevL2SeminormSq m a b u := by
  refine down_ind (by simp) ?_
  intro j hj ih
  have h := core2 (cd_iter hu hj) hab (hz j hj)
  rw [← iteratedDeriv_succ] at h
  unfold sobolevL2SeminormSq at ih ⊢
  refine h.trans ?_
  have hc : 0 ≤ (b - a) ^ 2 / 6 := by positivity
  calc (b - a) ^ 2 / 6 * ∫ x in a..b, iteratedDeriv (j + 1) u x ^ 2
      ≤ (b - a) ^ 2 / 6 * (((b - a) ^ 2 / 6) ^ (m - (j + 1)) *
          ∫ x in a..b, iteratedDeriv m u x ^ 2) := mul_le_mul_of_nonneg_left ih hc
    _ = _ := by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ]; ring

theorem part3 (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hz : HasZeroMoments m a b u) :
    ∀ j ≤ m, sobolevL1Seminorm j a b u ≤
      (b - a) ^ (m - j) * sobolevL1Seminorm m a b u := by
  refine down_ind (by simp) ?_
  intro j hj ih
  have h := core3 (cd_iter hu hj) hab (hz j hj)
  rw [← iteratedDeriv_succ] at h
  unfold sobolevL1Seminorm at ih ⊢
  refine h.trans ?_
  calc (b - a) * ∫ x in a..b, |iteratedDeriv (j + 1) u x|
      ≤ (b - a) * ((b - a) ^ (m - (j + 1)) *
          ∫ x in a..b, |iteratedDeriv m u x|) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
    _ = _ := by rw [show m - j = m - (j + 1) + 1 by omega, pow_succ]; ring

theorem iderivWithin_Icc_eq {g : ℝ → ℝ} {n : ℕ} {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin n g (Icc 0 1) ξ = iteratedDeriv n g ξ := by
  rw [← iteratedDerivWithin_univ]
  unfold iteratedDerivWithin
  have hn : Ioo (0 : ℝ) 1 ∈ nhds ξ := Ioo_mem_nhds hξ.1 hξ.2
  rw [← iteratedFDerivWithin_inter (s := Icc 0 1) hn,
    ← iteratedFDerivWithin_inter (s := univ) hn,
    inter_eq_right.mpr Ioo_subset_Icc_self, univ_inter]

theorem part4 (d m : ℕ) (hm : 1 ≤ m) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (G : Set (Fin d → ℝ))
    (hG : ∀ x ∈ G, ∀ y ∈ G, euclidDistSq x y ≤ R ^ 2)
    (u : (Fin d → ℝ) → ℝ)
    (hu : ∀ x ∈ G, ∀ y ∈ G,
      ContDiffOn ℝ (m : ℕ) (fun t => u (lineSegment y x t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv m (fun s => u (lineSegment y x s)) t| ≤
          M * (Real.sqrt (euclidDistSq x y)) ^ m) :
    ∀ x ∈ G, ∀ y ∈ G,
      |u x - taylorWithinEval (fun t => u (lineSegment y x t))
          (m - 1) (Set.Icc 0 1) 0 1| ≤
        M * R ^ m / (m.factorial : ℝ) := by
  intro x hx y hy
  obtain ⟨hcd, hbd⟩ := hu x hx y hy
  set g : ℝ → ℝ := fun t => u (lineSegment y x t) with hg
  have g1 : g 1 = u x := by
    show u (lineSegment y x 1) = u x
    congr 1; funext i; unfold lineSegment; ring
  have hf : ContDiffOn ℝ (m - 1 : ℕ) g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hcd.of_le (by exact_mod_cast (Nat.sub_le m 1))
  have hf' : DifferentiableOn ℝ (iteratedDerivWithin (m - 1) g (uIcc 0 1)) (uIoo 0 1) := by
    rw [uIcc_of_le zero_le_one, uIoo_of_le zero_le_one]
    exact (hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : m - 1 < m))
      (uniqueDiffOn_Icc zero_lt_one)).mono Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, he⟩ := taylor_mean_remainder_lagrange (x₀ := 0) (x := 1) zero_ne_one hf hf'
  rw [uIcc_of_le zero_le_one, g1, Nat.sub_add_cancel hm] at he
  rw [uIoo_of_le zero_le_one] at hξ
  rw [he, iderivWithin_Icc_eq hξ, sub_zero, one_pow, mul_one, abs_div,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos m : (0:ℝ) < m.factorial)]
  gcongr
  refine (hbd ξ (Ioo_subset_Icc_self hξ)).trans ?_
  gcongr
  calc Real.sqrt (euclidDistSq x y) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (hG x hx y hy)
    _ = R := Real.sqrt_sq hR

end OMA.X185w3C
namespace OMA.X185w3C

open intervalIntegral Set
open OMA.S_mo_206512

theorem antideriv_hasDeriv {m : ℕ} (c : Fin m → ℝ) (x : ℝ) :
    HasDerivAt (fun x => ∑ i : Fin m, c i / ((i : ℕ) + 1) * x ^ ((i : ℕ) + 1))
      (∑ i : Fin m, c i * x ^ (i : ℕ)) x := by
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_pow ((i : ℕ) + 1) x).const_mul (c i / ((i : ℕ) + 1))
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp

theorem poly_smooth {m : ℕ} (c : Fin m → ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => ∑ i : Fin m, c i * x ^ (i : ℕ)) := by
  apply ContDiff.sum
  intro i _
  fun_prop

theorem proj_exists (a b : ℝ) (hab : a < b) : ∀ (m : ℕ) (u : ℝ → ℝ), ContDiff ℝ (m : ℕ) u →
    ∃ c : Fin m → ℝ,
      HasZeroMoments m a b (fun x => u x - ∑ i : Fin m, c i * x ^ (i : ℕ)) ∧
      iteratedDeriv m (fun x : ℝ => ∑ i : Fin m, c i * x ^ (i : ℕ)) = 0 := by
  intro m
  induction m with
  | zero =>
    intro u _
    refine ⟨Fin.elim0, fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    funext x; simp
  | succ m ih =>
    intro u hu
    have hu' : ContDiff ℝ (m : ℕ) (deriv u) := by
      apply ContDiff.deriv'
      exact_mod_cast hu
    have hud : Differentiable ℝ u := hu.differentiable (by simp)
    obtain ⟨c, hz, hd⟩ := ih (deriv u) hu'
    set A : ℝ → ℝ := fun x => ∑ i : Fin m, c i / ((i : ℕ) + 1) * x ^ ((i : ℕ) + 1) with hA
    have hAc : Continuous A := by
      have : ContDiff ℝ ⊤ A := by
        apply ContDiff.sum; intro i _; fun_prop
      exact this.continuous
    set κ : ℝ := (∫ x in a..b, (u x - A x)) / (b - a) with hκ
    refine ⟨Fin.cons κ (fun i => c i / ((i : ℕ) + 1)), ?_, ?_⟩
    · have hQ : ∀ x : ℝ, (∑ i : Fin (m + 1), (Fin.cons κ (fun i : Fin m => c i / ((i : ℕ) + 1)) :
          Fin (m + 1) → ℝ) i * x ^ (i : ℕ)) = κ + A x := by
        intro x
        rw [Fin.sum_univ_succ]
        simp [A]
      have hderiv : deriv (fun x => u x - ∑ i : Fin (m + 1), (Fin.cons κ
          (fun i : Fin m => c i / ((i : ℕ) + 1)) : Fin (m + 1) → ℝ) i * x ^ (i : ℕ)) =
          fun x => deriv u x - ∑ i : Fin m, c i * x ^ (i : ℕ) := by
        funext x
        simp only [hQ]
        exact ((hud x).hasDerivAt.sub ((antideriv_hasDeriv c x).const_add κ)).deriv
      intro k hk
      rcases k with _ | k
      · simp only [iteratedDeriv_zero, hQ]
        rw [show (fun x => u x - (κ + A x)) = fun x => (u x - A x) - κ by funext x; ring,
          integral_sub (f := fun x => u x - A x) ((hu.continuous.sub hAc).intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, hκ]
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
        field_simp
        ring
      · rw [iteratedDeriv_succ', hderiv]
        exact hz k (by omega)
    · have hQ' : (fun x : ℝ => ∑ i : Fin (m + 1), (Fin.cons κ (fun i : Fin m => c i / ((i : ℕ) + 1)) :
          Fin (m + 1) → ℝ) i * x ^ (i : ℕ)) = fun x => κ + A x := by
        funext x
        rw [Fin.sum_univ_succ]
        simp [A]
      rw [hQ', iteratedDeriv_succ']
      have : deriv (fun x => κ + A x) = fun x => ∑ i : Fin m, c i * x ^ (i : ℕ) := by
        funext x
        exact ((antideriv_hasDeriv c x).const_add κ).deriv
      rw [this, hd]

end OMA.X185w3C
namespace OMA.X185w3C

open intervalIntegral Set
open OMA.S_mo_206512

theorem part5 (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ) (hu : ContDiff ℝ (m : ℕ) u) :
    (∃ q : ℝ → ℝ, IsPolyDegLt m q ∧
      ContDiff ℝ (m : ℕ) (fun x => u x - q x) ∧
      HasZeroMoments m a b (fun x => u x - q x) ∧
      ∀ x : ℝ,
        iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x) ∧
    (∀ (F : (ℝ → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
      (∀ (v q : ℝ → ℝ), IsPolyDegLt m q → F (fun x => v x - q x) = F v) →
      (∀ v : ℝ → ℝ, ContDiff ℝ (m : ℕ) v →
        |F v| ≤ K * ∑ j ∈ Finset.range (m + 1),
          Real.sqrt (sobolevL2SeminormSq j a b v)) →
      |F u| ≤ K *
        (∑ j ∈ Finset.range (m + 1),
          Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j))) *
        Real.sqrt (sobolevL2SeminormSq m a b u)) := by
  obtain ⟨c, hz, hd⟩ := proj_exists a b hab m u hu
  set q : ℝ → ℝ := fun x => ∑ i : Fin m, c i * x ^ (i : ℕ) with hqdef
  have hq : ContDiff ℝ (m : ℕ) q := (poly_smooth c).of_le le_top
  have hpoly : IsPolyDegLt m q := ⟨c, fun x => rfl⟩
  have hcd : ContDiff ℝ (m : ℕ) (fun x => u x - q x) := hu.sub hq
  have hdiff : ∀ x : ℝ, iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x := by
    intro x
    have := iteratedDerivWithin_sub (n := m) (s := univ) (x := x) (hx := mem_univ _)
      (h := uniqueDiffOn_univ) hu.contDiffWithinAt hq.contDiffWithinAt
    simp only [iteratedDerivWithin_univ] at this
    rw [show (fun y => u y - q y) = u - q from rfl, this, hd]
    simp
  refine ⟨⟨q, hpoly, hcd, hz, hdiff⟩, ?_⟩
  intro F K hK hF hB
  have e1 : F u = F (fun x => u x - q x) := (hF u q hpoly).symm
  have hsem : sobolevL2SeminormSq m a b (fun x => u x - q x) = sobolevL2SeminormSq m a b u := by
    unfold sobolevL2SeminormSq
    simp only [hdiff]
  have p2 := part2 a b hab m (fun x => u x - q x) hcd hz
  rw [e1]
  refine (hB _ hcd).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc Real.sqrt (sobolevL2SeminormSq j a b (fun x => u x - q x))
      ≤ Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j) *
          sobolevL2SeminormSq m a b (fun x => u x - q x)) := Real.sqrt_le_sqrt (p2 j hj')
    _ = _ := by rw [hsem, Real.sqrt_mul (by positivity)]

theorem final206512 : type_of% @OMA.S_mo_206512.main :=
  ⟨⟨fun a b hab m u M hu hz _ hM => part1a a b hab m u M hu hz hM, part1b⟩,
    part2, part3, part4, part5⟩

end OMA.X185w3C

theorem OMA.solution : type_of% @OMA.S_mo_206512.main := OMA.X185w3C.final206512
