import OMAStatements.S_wpc_sausage_conjecture

/-!
A long chord supplies a capsule inside the hull. In the remaining diameter
range, a small dilation buys room for rational perturbation of every centre.
The perturbed unit balls fit inside the dilated original balls, so only
homogeneity of volume is needed to pass back to the limit.
-/

open MeasureTheory Metric Set Filter Topology OMA.S_wpc_sausage_conjecture
open scoped ENNReal Pointwise

namespace OMA.R_wpc_sausage_conjecture_R2

/-- The volume of a capsule as a function of the length of its axis. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ x y : EuclideanSpace ℝ (Fin n),
    volume (convexHull ℝ (closedBall x 1 ∪ closedBall y 1)) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) +
        ENNReal.ofReal (dist x y) * volume (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)

/-- Only rational configurations with strict inequalities in a bounded region.
The proposed lower bound contains no reference configuration. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, 3 ≤ k → ∀ q : Fin k → EuclideanSpace ℝ (Fin n),
    (∃ i, q i = 0) → (∀ i j, ∃ r : ℚ, q i j = (r : ℝ)) →
    (Pairwise fun i j => 2 < dist (q i) (q j)) →
    (∀ i j, dist (q i) (q j) < 2 * ((k : ℝ) - 1)) →
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) +
      ENNReal.ofReal (2 * ((k : ℝ) - 1)) * volume (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) ≤ hullVolume q

variable {n k : ℕ}

private theorem chord (c : Fin k → EuclideanSpace ℝ (Fin n)) (i j : Fin k) :
    volume (convexHull ℝ (closedBall (c i) 1 ∪ closedBall (c j) 1)) ≤ hullVolume c :=
  measure_mono (convexHull_mono (union_subset
    (subset_iUnion (fun l => closedBall (c l) 1) i)
    (subset_iUnion (fun l => closedBall (c l) 1) j)))

private theorem line_bound (h : H1) (hn : 5 ≤ n) (hk : 1 ≤ k) :
    hullVolume (sausage n k (by omega)) ≤
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) +
      ENNReal.ofReal (2 * ((k : ℝ) - 1)) * volume (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
  let e : Fin n := ⟨0, by omega⟩
  let L : ℝ := 2 * ((k : ℝ) - 1)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 ≤ L := by unfold L; linarith
  let y : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single e L
  have dy : dist (0 : EuclideanSpace ℝ (Fin n)) y = L := by
    rw [dist_zero_left, show y = EuclideanSpace.single e L from rfl,
      PiLp.norm_single 2 (fun _ : Fin n => ℝ), Real.norm_of_nonneg hL]
  change _ ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) + ENNReal.ofReal L * _
  rw [← dy, ← h n hn 0 y]
  apply measure_mono
  apply convexHull_min _ (convex_convexHull ℝ _)
  apply iUnion_subset
  intro i
  have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  obtain ⟨t, ht, ht', he⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * L = 2 * (i.val : ℝ) := by
    rcases hL.eq_or_lt with hzero | hpos
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      unfold L at hzero
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    · exact ⟨_ / L, div_nonneg (by positivity) hpos.le,
        (div_le_one hpos).mpr (by unfold L; linarith), div_mul_cancel₀ _ hpos.ne'⟩
  have pos : sausage n k (by omega) i = t • y := by
    ext j
    change (EuclideanSpace.single e (2 * (i.val : ℝ))) j = (t • EuclideanSpace.single e L) j
    by_cases hj : j = e <;> simp [hj, he]
  rw [pos]
  intro z hz
  let u := z - t • y
  have hu : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hz
  let A := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ closedBall y 1
  have ha : u ∈ convexHull ℝ A :=
    subset_convexHull ℝ A (Or.inl (by simpa only [mem_closedBall, dist_zero_right] using hu))
  have hb : y + u ∈ convexHull ℝ A :=
    subset_convexHull ℝ A (Or.inr (by simpa only [mem_closedBall, dist_eq_norm,
      add_sub_cancel_left] using hu))
  have hc := convex_convexHull ℝ A ha hb (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  rwa [smul_add, sub_smul, one_smul, show u - t • u + (t • y + t • u) = z by
    unfold u; abel] at hc

private theorem approx (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : EuclideanSpace ℝ (Fin n), dist x q < ε ∧ ∀ i, ∃ r : ℚ, q i = (r : ℝ) := by
  obtain ⟨δ, hδ, hx⟩ := Metric.continuousAt_iff.mp
    ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt (x := x.ofLp)) ε hε
  choose r hr using fun i => Rat.denseRange_cast.exists_dist_lt (x i) hδ
  refine ⟨WithLp.toLp 2 (fun i => (r i : ℝ)), ?_, fun i => ⟨r i, rfl⟩⟩
  rw [dist_comm]
  apply hx
  rw [dist_comm]
  exact (dist_pi_lt_iff hδ).mpr hr

private theorem shift_le (q : Fin k → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    hullVolume (fun i => -v + q i) ≤ hullVolume q := by
  let T := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-v)).toAffineMap
  let U := ⋃ i, closedBall (q i) 1
  have sub : (⋃ i, closedBall (-v + q i) 1) ⊆ T '' U := by
    apply iUnion_subset
    intro i x hx
    refine ⟨v + x, mem_iUnion.mpr ⟨i, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hx ⊢
      rwa [show v + x - q i = x - (-v + q i) by abel]
    · change -v + (v + x) = x
      simp
  refine (measure_mono (convexHull_mono (𝕜 := ℝ) sub) (μ := volume)).trans ?_
  rw [← T.image_convexHull]
  change volume ((fun x => -v + x) '' (convexHull ℝ U)) ≤ _
  rw [image_add_left, measure_preimage_add]
  exact le_rfl

private theorem dilated_bound (c q : Fin k → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 1 < t)
    (hq : ∀ i, dist (t • c i) (q i) < t - 1) :
    hullVolume q ≤ ENNReal.ofReal |t ^ n| * hullVolume c := by
  have ht0 : 0 < t := by linarith
  have sub : (⋃ i, closedBall (q i) 1) ⊆ t • (⋃ i, closedBall (c i) 1) := by
    apply iUnion_subset
    intro i x hx
    refine mem_smul_set.mpr ⟨t⁻¹ • x, mem_iUnion.mpr ⟨i, ?_⟩, smul_inv_smul₀ ht0.ne' x⟩
    rw [mem_closedBall]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht0.ne')
    rw [← dist_smul₀, smul_inv_smul₀ ht0.ne',
      Real.norm_of_nonneg ht0.le, mul_one, dist_comm]
    exact (dist_triangle _ (q i) _).trans (by
      rw [dist_comm (q i) x]
      linarith [hq i, mem_closedBall.mp hx])
  have h := measure_mono (μ := volume) (convexHull_mono (𝕜 := ℝ) sub)
  rw [convexHull_smul, Measure.addHaar_smul, finrank_euclideanSpace_fin] at h
  exact h

private theorem bounded_case (h : H2) (hn : 5 ≤ n) (hk : 3 ≤ k)
    (c : Fin k → EuclideanSpace ℝ (Fin n)) (sep : Pairwise fun i j => 2 ≤ dist (c i) (c j))
    (short : ∀ i j, dist (c i) (c j) < 2 * ((k : ℝ) - 1)) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) +
      ENNReal.ofReal (2 * ((k : ℝ) - 1)) * volume (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) ≤ hullVolume c := by
  have lim : Tendsto (fun t : ℝ => ENNReal.ofReal |t ^ n| * hullVolume c)
      (𝓝[>] 1) (𝓝 (hullVolume c)) := by
    have hc : Continuous (fun t : ℝ => ENNReal.ofReal |t ^ n|) :=
      ENNReal.continuous_ofReal.comp (continuous_id.pow n).abs
    have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal |t ^ n|) (𝓝[>] 1) (𝓝 1) := by
      simpa using (hc.continuousWithinAt (x := (1 : ℝ)) (s := Ioi 1)).tendsto
    simpa using ENNReal.Tendsto.mul_const (b := hullVolume c) h1 (Or.inl one_ne_zero)
  apply ge_of_tendsto lim
  have small : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ i j,
      t * dist (c i) (c j) + 2 * (t - 1) < 2 * ((k : ℝ) - 1) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous (fun t : ℝ => t * dist (c i) (c j) + 2 * (t - 1)) := by fun_prop
    exact (hc.continuousWithinAt (x := (1 : ℝ)) (s := Ioi 1)).tendsto.eventually
      (gt_mem_nhds (by simpa using short i j))
  filter_upwards [self_mem_nhdsWithin, small] with t ht hsmall
  change 1 < t at ht
  choose q hq rat using fun i => approx (t • c i) (sub_pos.mpr ht)
  have d (i j : Fin k) : dist (t • c i) (t • c j) = t * dist (c i) (c j) := by
    rw [dist_smul₀, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
  let a : Fin k := ⟨0, by omega⟩
  refine le_trans ?_ ((shift_le q (q a)).trans (dilated_bound c q ht hq))
  apply h n hn k hk
  · exact ⟨a, neg_add_cancel _⟩
  · intro i j
    obtain ⟨r, hr⟩ := rat a j
    obtain ⟨s, hs⟩ := rat i j
    exact ⟨-r + s, by simp [hr, hs]⟩
  · intro i j hij
    rw [dist_add_left]
    have hlow := mul_le_mul_of_nonneg_left (sep hij) (by linarith : 0 ≤ t)
    linarith [dist_triangle4_right (t • c i) (t • c j) (q i) (q j), d i j, hq i, hq j]
  · intro i j
    rw [dist_add_left]
    linarith [dist_triangle4_left (t • c i) (t • c j) (q i) (q j), d i j, hq i, hq j, hsmall i j]

theorem main : H1 → H2 → type_of% @OMA.S_wpc_sausage_conjecture.main := by
  intro hcap hrat n hn k hk c sep
  refine (line_bound hcap hn hk).trans ?_
  by_cases far : ∃ i j, 2 * ((k : ℝ) - 1) ≤ dist (c i) (c j)
  · obtain ⟨i, j, hij⟩ := far
    refine le_trans ?_ (chord c i j)
    rw [hcap n hn]
    exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hij) _)
  push Not at far
  have hk3 : 3 ≤ k := by
    by_contra! h
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · simpa using far 0 0
    · have h01 := sep (show (0 : Fin 2) ≠ 1 by decide)
      have hf := far 0 1
      norm_num at hf
      linarith
  exact bounded_case hrat hn hk3 c sep far

end OMA.R_wpc_sausage_conjecture_R2
