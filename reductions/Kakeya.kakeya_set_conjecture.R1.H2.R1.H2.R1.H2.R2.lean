import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Projection onto low-dimensional coordinate planes: the 2D and 3D Kakeya theorems settle `s < 3`

Reduces the dyadic-cover core `OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1.H2`
(exponents `1 < s < n`) to the two solved low-dimensional cases of the Kakeya set conjecture
together with the remaining range `3 ≤ s < n`, `4 ≤ n`.

The orthogonal projection `π : ℝ^(m+k) → ℝ^m` onto the first `m` coordinates is `1`-Lipschitz,
and it maps a Kakeya set onto a Kakeya set: a unit direction `v ∈ ℝ^m` extended by zeros is a
unit direction of `ℝ^(m+k)`, and `π` carries the corresponding unit segment onto a unit segment
in direction `v`. Hence the dimension-`m` Kakeya theorem gives `m ≤ dimH F` for every Kakeya set
`F ⊆ ℝ^n` with `m ≤ n`. For `0 < s < dimH F` the `s`-dimensional Hausdorff measure of `F` is
infinite, while covers by dyadic balls with arbitrarily small `s`-weight would force it to vanish
(each radius is then small, so these covers witness the Hausdorff measure). This gives a uniform
positive lower bound on the `s`-weight of every dyadic ball cover of `F`.

* the first hypothesis is the two-dimensional Kakeya theorem (proved in 1971), exactly the
  statement `Kakeya.kakeya_2d` (a formal proof of it is already in this repository);
* the second hypothesis is the three-dimensional Kakeya theorem (proved in 2025), exactly
  the statement `Kakeya.kakeya_3d`;
* the third hypothesis is the remaining open core: dimensions `n ≥ 4` and exponents `3 ≤ s < n`.

The range `1 < s < 2` (every `n ≥ 2`) is reduced to the plane case, and `2 ≤ s < 3` (every
`n ≥ 3`) to the case of space.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R2

open MeasureTheory AffineMap Metric Filter
open scoped ENNReal Topology

/-- The projection onto the first `m` coordinates does not increase the Euclidean norm. -/
lemma proj_norm_le {m k : ℕ} (z : EuclideanSpace ℝ (Fin (m + k))) :
    ‖(WithLp.toLp 2 (fun i : Fin m => z (Fin.castAdd k i)) : EuclideanSpace ℝ (Fin m))‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

lemma proj_lipschitz (m k : ℕ) :
    LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin (m + k)) =>
      (WithLp.toLp 2 (fun i : Fin m => z (Fin.castAdd k i)) : EuclideanSpace ℝ (Fin m))) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have h : (WithLp.toLp 2 (fun i : Fin m => x (Fin.castAdd k i)) : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 (fun i : Fin m => y (Fin.castAdd k i)) =
      WithLp.toLp 2 (fun i : Fin m => (x - y) (Fin.castAdd k i)) := by
    ext i
    simp
  rw [h]
  exact proj_norm_le (x - y)

lemma extend_norm {m k : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (Fin.append (fun i : Fin m => v i) (fun _ : Fin k => (0 : ℝ))) :
      EuclideanSpace ℝ (Fin (m + k)))‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- The projection of a Kakeya set in `ℝ^(m+k)` onto the first `m` coordinates is a Kakeya set. -/
lemma isKakeya_proj {m k : ℕ} {F : Set (EuclideanSpace ℝ (Fin (m + k)))}
    (hF : Kakeya.IsKakeya F) :
    Kakeya.IsKakeya ((fun z : EuclideanSpace ℝ (Fin (m + k)) =>
      (WithLp.toLp 2 (fun i : Fin m => z (Fin.castAdd k i)) : EuclideanSpace ℝ (Fin m))) '' F) := by
  intro v hv
  obtain ⟨a, ha⟩ := hF (WithLp.toLp 2 (Fin.append (fun i : Fin m => v i) (fun _ : Fin k => (0 : ℝ))))
    (by rw [extend_norm, hv])
  refine ⟨WithLp.toLp 2 (fun i : Fin m => a (Fin.castAdd k i)), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨_, ha ⟨t, ht, rfl⟩, ?_⟩
  ext i
  simp [lineMap_apply, Fin.append_left]

/-- The dimension-`m` Kakeya theorem bounds below the dimension of Kakeya sets in `ℝ^n`, `m ≤ n`. -/
lemma natCast_le_dimH {m n : ℕ} (hmn : m ≤ n) (hD : Kakeya.KakeyaSetConjectureDim m)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : Kakeya.IsKakeya F) :
    (m : ℝ≥0∞) ≤ dimH F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  calc (m : ℝ≥0∞)
      = dimH ((fun z : EuclideanSpace ℝ (Fin (m + k)) =>
          (WithLp.toLp 2 (fun i : Fin m => z (Fin.castAdd k i)) : EuclideanSpace ℝ (Fin m))) '' F) :=
        (hD _ (isKakeya_proj hF)).symm
    _ ≤ dimH F := (proj_lipschitz m k).dimH_image_le F

/-- Below the Hausdorff dimension, dyadic ball covers have `s`-weight bounded away from zero. -/
lemma dyadic_cover_lower_bound {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) {s : ℝ}
    (hs : 0 < s) (hdim : ENNReal.ofReal s < dimH F) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s := by
  have htop : μH[s] F = ⊤ := by
    have h := hausdorffMeasure_of_lt_dimH (s := F) (d := s.toNNReal) hdim
    rwa [Real.coe_toNNReal _ hs.le] at h
  by_contra hcon
  push Not at hcon
  have hε : ∀ m : ℕ, 0 < ((1 / 2 : ℝ) ^ m) ^ s := fun m =>
    Real.rpow_pos_of_pos (by positivity) s
  choose x k hcov hsum using fun m : ℕ => hcon _ (hε m)
  have hrad : ∀ m j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k m j) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro m j
    have h1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ k m j) ^ s < ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ^ s :=
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ k m j) ^ s
          ≤ ∑' i, ENNReal.ofReal ((1 / 2 : ℝ) ^ k m i) ^ s :=
            ENNReal.le_tsum (f := fun i => ENNReal.ofReal ((1 / 2 : ℝ) ^ k m i) ^ s) j
        _ < ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ s) := hsum m
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ^ s :=
            (ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le).symm
    exact ((ENNReal.rpow_lt_rpow_iff hs).1 h1).le
  have hdiam : ∀ m j, Metric.ediam (Metric.ball (x m j) ((1 / 2 : ℝ) ^ k m j)) ≤
      2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ k m j) := by
    intro m j
    rw [← Metric.eball_ofReal]
    exact Metric.ediam_eball_le
  have hr : Tendsto (fun m : ℕ => 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := ENNReal.ofReal (1 / 2 : ℝ)) (by rw [ENNReal.ofReal_lt_one]; norm_num)
      refine this.congr fun m => ?_
      rw [ENNReal.ofReal_pow (by norm_num)]
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofNat_ne_top)
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun _ : ℕ => ℕ) s F
    (l := atTop) _ hr (fun m j => Metric.ball (x m j) ((1 / 2 : ℝ) ^ k m j))
    (Eventually.of_forall fun m j => (hdiam m j).trans (mul_le_mul_right (hrad m j) 2))
    (Eventually.of_forall fun m => hcov m)
  have hbound : ∀ m : ℕ, ∑' j, Metric.ediam (Metric.ball (x m j) ((1 / 2 : ℝ) ^ k m j)) ^ s ≤
      2 ^ s * ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ s) := by
    intro m
    calc ∑' j, Metric.ediam (Metric.ball (x m j) ((1 / 2 : ℝ) ^ k m j)) ^ s
        ≤ ∑' j, (2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ k m j)) ^ s :=
          ENNReal.tsum_le_tsum fun j => ENNReal.rpow_le_rpow (hdiam m j) hs.le
      _ = 2 ^ s * ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k m j) ^ s := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le]
          exact ENNReal.tsum_mul_left
      _ ≤ 2 ^ s * ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ s) := by
          gcongr
          exact (hsum m).le
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ s))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ s)) atTop (𝓝 0) := by
      have hlt : ENNReal.ofReal ((1 / 2 : ℝ) ^ s) < 1 := by
        rw [ENNReal.ofReal_lt_one]
        exact Real.rpow_lt_one (by norm_num) (by norm_num) hs
      refine (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).congr fun m => ?_
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) s),
        Real.rpow_pow_comm (by norm_num)]
    simpa using ENNReal.Tendsto.const_mul h0
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top))
  have hzero : μH[s] F = 0 := by
    refine le_antisymm (hle.trans ?_) bot_le
    calc liminf (fun m : ℕ => ∑' j, Metric.ediam (Metric.ball (x m j) ((1 / 2 : ℝ) ^ k m j)) ^ s)
          atTop
        ≤ liminf (fun m : ℕ => (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ s)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound)
      _ = 0 := hlim.liminf_eq
  rw [hzero] at htop
  exact ENNReal.zero_ne_top htop

def H1 : Prop := Kakeya.KakeyaSetConjectureDim 2

def H2 : Prop := Kakeya.KakeyaSetConjectureDim 3

def H3 : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 3 ≤ s → s < n → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

theorem main : H1 → H2 → H3 → OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn F hF s hs1 hsn
  have hs : 0 < s := by linarith
  by_cases hs2 : s < 2
  · refine dyadic_cover_lower_bound F hs (lt_of_lt_of_le ?_ (natCast_le_dimH hn h1 hF))
    rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hs2
  · push Not at hs2
    have hn3 : 3 ≤ n := by
      have : (2 : ℝ) < n := lt_of_le_of_lt hs2 hsn
      exact_mod_cast this
    by_cases hs3 : s < 3
    · refine dyadic_cover_lower_bound F hs (lt_of_lt_of_le ?_ (natCast_le_dimH hn3 h2 hF))
      rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hs3
    · push Not at hs3
      have hn4 : 4 ≤ n := by
        have : (3 : ℝ) < n := lt_of_le_of_lt hs3 hsn
        exact_mod_cast this
      exact h3 hn4 F hF s hs3 hsn

end OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R2
