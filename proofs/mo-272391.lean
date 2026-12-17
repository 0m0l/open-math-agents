import OMAStatements.S_mo_272391

-- Problem: Can a closed rectifiable curve be bad in all directions?
-- Upstream: formal-conjectures statements/mo-272391.lean:0 (declaration OMA.S_mo_272391.main)
-- Credit: @faddat (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Metric Filter Topology

namespace OMA.Aux272391

/-- The points `0` and `1 / (n + 1)`. -/
def Z : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

/-- The two end points of the lower arc. -/
def W : Set ℝ := {1, 2}

theorem Z_closed : IsClosed Z :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed

theorem zero_mem_Z : (0 : ℝ) ∈ Z := mem_insert _ _

theorem tn_mem_Z (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ Z := mem_insert_of_mem _ ⟨n, rfl⟩

theorem one_mem_Z : (1 : ℝ) ∈ Z := by
  have h := tn_mem_Z 0
  simpa using h

theorem Z_countable : Z.Countable := (countable_range _).insert _

theorem Z_nonempty : Z.Nonempty := ⟨0, zero_mem_Z⟩

theorem W_closed : IsClosed W := ((Set.finite_singleton (2 : ℝ)).insert 1).isClosed

theorem W_nonempty : W.Nonempty := ⟨1, mem_insert _ _⟩

theorem one_mem_W : (1 : ℝ) ∈ W := mem_insert _ _

theorem two_mem_W : (2 : ℝ) ∈ W := mem_insert_of_mem _ rfl

theorem infDist_abs (s : Set ℝ) (x y : ℝ) : |infDist x s - infDist y s| ≤ |x - y| := by
  have h := (lipschitz_infDist_pt s).dist_le_mul x y
  simpa [Real.dist_eq] using h

theorem exists_curve : ∃ (r F : ℝ → ℝ),
    (∀ t s, |r t - r s| ≤ |t - s|) ∧ (∀ t s, |F t - F s| ≤ 2 * |t - s|) ∧
    (∀ t, t ≤ 1 → r t = t) ∧ (∀ t, 1 ≤ t → r t = 2 - t) ∧
    (∀ t, t ≤ 1 → F t = infDist t Z) ∧ (∀ t, 1 ≤ t → F t = -infDist t W) := by
  refine ⟨fun t => min t (2 - t), fun t => infDist (min t 1) Z - infDist (max t 1) W,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s
    calc |min t (2 - t) - min s (2 - s)| ≤ max |t - s| |(2 - t) - (2 - s)| :=
          abs_min_sub_min_le_max _ _ _ _
      _ = |t - s| := by
          rw [show (2 - t) - (2 - s) = -(t - s) by ring, abs_neg, max_self]
  · intro t s
    have h1 : |min t 1 - min s 1| ≤ |t - s| := by
      calc |min t 1 - min s 1| ≤ max |t - s| |(1 : ℝ) - 1| := abs_min_sub_min_le_max _ _ _ _
        _ = |t - s| := by rw [sub_self, abs_zero]; exact max_eq_left (abs_nonneg _)
    have h2 : |max t 1 - max s 1| ≤ |t - s| := by
      calc |max t 1 - max s 1| ≤ max |t - s| |(1 : ℝ) - 1| := abs_max_sub_max_le_max _ _ _ _
        _ = |t - s| := by rw [sub_self, abs_zero]; exact max_eq_left (abs_nonneg _)
    have h3 := (infDist_abs Z (min t 1) (min s 1)).trans h1
    have h4 := (infDist_abs W (max t 1) (max s 1)).trans h2
    have h5 : (infDist (min t 1) Z - infDist (max t 1) W)
        - (infDist (min s 1) Z - infDist (max s 1) W)
        = (infDist (min t 1) Z - infDist (min s 1) Z)
          - (infDist (max t 1) W - infDist (max s 1) W) := by ring
    show |(infDist (min t 1) Z - infDist (max t 1) W)
        - (infDist (min s 1) Z - infDist (max s 1) W)| ≤ 2 * |t - s|
    rw [h5]
    calc |(infDist (min t 1) Z - infDist (min s 1) Z)
          - (infDist (max t 1) W - infDist (max s 1) W)|
        ≤ |infDist (min t 1) Z - infDist (min s 1) Z|
          + |infDist (max t 1) W - infDist (max s 1) W| := abs_sub _ _
      _ ≤ |t - s| + |t - s| := add_le_add h3 h4
      _ = 2 * |t - s| := by ring
  · intro t ht
    exact min_eq_left (by linarith)
  · intro t ht
    exact min_eq_right (by linarith)
  · intro t ht
    show infDist (min t 1) Z - infDist (max t 1) W = infDist t Z
    rw [min_eq_left ht, max_eq_right ht, infDist_zero_of_mem one_mem_W, sub_zero]
  · intro t ht
    show infDist (min t 1) Z - infDist (max t 1) W = -infDist t W
    rw [min_eq_right ht, max_eq_left ht, infDist_zero_of_mem one_mem_Z, zero_sub]

theorem W_pos (s : ℝ) (h1 : 1 < s) (h2 : s < 2) : 0 < infDist s W := by
  refine (W_closed.notMem_iff_infDist_pos W_nonempty).1 ?_
  intro h
  rcases h with h | h
  · linarith
  · have h' : s = 2 := h
    linarith

end OMA.Aux272391

open OMA.Aux272391 OMA.S_mo_272391

theorem OMA.solution : type_of% @OMA.S_mo_272391.main := by
  obtain ⟨r, F, hr, hF, hr1, hr2, hF1, hF2⟩ := exists_curve
  let γ : ℝ → ℂ := fun t => (r t : ℂ) + (F t : ℂ) * Complex.I
  have hre : ∀ t, (γ t).re = r t := by
    intro t
    simp [γ]
  have him : ∀ t, (γ t).im = F t := by
    intro t
    simp [γ]
  have hlip : LipschitzWith 3 γ := by
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [Complex.dist_eq, Real.dist_eq]
    calc ‖γ t - γ s‖ ≤ |(γ t - γ s).re| + |(γ t - γ s).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |r t - r s| + |F t - F s| := by
          rw [Complex.sub_re, Complex.sub_im, hre, hre, him, him]
      _ ≤ |t - s| + 2 * |t - s| := add_le_add (hr t s) (hF t s)
      _ = ((3 : NNReal) : ℝ) * |t - s| := by
          push_cast
          ring
  have hF0 : F 0 = 0 := by
    rw [hF1 0 (by norm_num), infDist_zero_of_mem zero_mem_Z]
  have hF2' : F 2 = 0 := by
    rw [hF2 2 (by norm_num), infDist_zero_of_mem two_mem_W, neg_zero]
  have hγ2 : γ 2 = 0 := by
    apply Complex.ext
    · rw [hre, hr2 2 (by norm_num)]
      norm_num
    · rw [him, hF2']
      rfl
  have hrnn : ∀ t, 0 ≤ t → t ≤ 2 → 0 ≤ r t := by
    intro t h0 h2
    rcases le_or_gt t 1 with h | h
    · rw [hr1 t h]
      exact h0
    · rw [hr2 t h.le]
      linarith
  refine ⟨γ, 0, 2, by norm_num, hlip.continuous.continuousOn, ?_, ?_, ?_, (-1 : ℂ), ?_, 1,
    one_ne_zero, ?_⟩
  · rw [hγ2]
    apply Complex.ext
    · rw [hre, hr1 0 (by norm_num)]
      rfl
    · rw [him, hF0]
      rfl
  · intro t ht s hs hts
    have h1 : r t = r s := by rw [← hre, ← hre, hts]
    have h2 : F t = F s := by rw [← him, ← him, hts]
    rcases le_or_gt t 1 with ht1 | ht1 <;> rcases le_or_gt s 1 with hs1 | hs1
    · rw [hr1 t ht1, hr1 s hs1] at h1
      exact h1
    · exfalso
      have h3 : 0 ≤ F t := by
        rw [hF1 t ht1]
        exact infDist_nonneg
      have h4 : F s < 0 := by
        rw [hF2 s hs1.le]
        exact neg_neg_of_pos (W_pos s hs1 hs.2)
      linarith
    · exfalso
      have h3 : 0 ≤ F s := by
        rw [hF1 s hs1]
        exact infDist_nonneg
      have h4 : F t < 0 := by
        rw [hF2 t ht1.le]
        exact neg_neg_of_pos (W_pos t ht1 ht.2)
      linarith
    · rw [hr2 t ht1.le, hr2 s hs1.le] at h1
      linarith
  · have h := hlip.locallyBoundedVariationOn (Icc (0 : ℝ) 2) 0 2
      (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    rw [inter_self] at h
    exact h
  · rintro ⟨t, ht, h⟩
    have h1 := congrArg Complex.re h
    rw [hre] at h1
    have h2 := hrnn t ht.1 ht.2
    have h3 : r t = -1 := by simpa using h1
    linarith
  · refine infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ?_ ?_
    · intro m n h
      have h1 : (1 / ((m : ℝ) + 1) : ℝ) = 1 / ((n : ℝ) + 1) := Complex.ofReal_injective h
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_eq_div_iff hm.ne' hn.ne'] at h1
      have h2 : (n : ℝ) = (m : ℝ) := by linarith
      exact (Nat.cast_injective h2).symm
    · intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have htn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have htn1 : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) := by
        rw [div_le_one hpos]
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hγ : γ (1 / ((n : ℝ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [hre, hr1 _ htn1, Complex.ofReal_re]
        · rw [him, hF1 _ htn1, infDist_zero_of_mem (tn_mem_Z n), Complex.ofReal_im]
      refine ⟨⟨⟨1 / ((n : ℝ) + 1), ⟨htn0.le, by linarith⟩, hγ⟩,
        ⟨1 / ((n : ℝ) + 1) + 1, by linarith, by push_cast; ring⟩⟩, ?_⟩
      rintro ⟨x, y, hxy, -, hseg⟩
      have hsub : segment ℝ x y ⊆ (fun u : ℝ => (u : ℂ)) '' Z := by
        intro w hw
        obtain ⟨⟨t, ht, rfl⟩, ⟨s, hs, hws⟩⟩ := hseg hw
        have him0 : F t = 0 := by
          have h1 := congrArg Complex.im hws
          rw [him] at h1
          simpa using h1
        rcases le_or_gt t 1 with ht1 | ht1
        · have hz : t ∈ Z :=
            (Z_closed.mem_iff_infDist_zero Z_nonempty).2 (by rw [← hF1 t ht1]; exact him0)
          refine ⟨t, hz, ?_⟩
          apply Complex.ext
          · rw [hre, hr1 t ht1, Complex.ofReal_re]
          · rw [him, him0, Complex.ofReal_im]
        · have hw' : t ∈ W :=
            (W_closed.mem_iff_infDist_zero W_nonempty).2 (by
              have h1 := hF2 t ht1.le
              linarith)
          have ht2 : t = 2 := by
            rcases hw' with h | h
            · linarith
            · exact h
          refine ⟨0, zero_mem_Z, ?_⟩
          rw [ht2, hγ2]
          rfl
      have hcount : (segment ℝ x y).Countable := (Z_countable.image _).mono hsub
      rw [segment_eq_image'] at hcount
      have hinj : InjOn (fun θ : ℝ => x + θ • (y - x)) (Icc (0 : ℝ) 1) := by
        intro a _ b _ hab
        have h3 : (a - b) • (y - x) = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.2 (add_left_cancel hab)
        rcases smul_eq_zero.1 h3 with h | h
        · linarith
        · exact absurd (sub_eq_zero.1 h).symm hxy
      have hI : (Icc (0 : ℝ) 1).Countable :=
        countable_of_injective_of_countable_image hinj hcount
      have hcard := Cardinal.le_aleph0_iff_set_countable.2 hI
      rw [Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1)] at hcard
      exact absurd hcard (not_le.2 Cardinal.aleph0_lt_continuum)
