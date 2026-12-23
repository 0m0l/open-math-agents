import OMAStatements.S_mo_362189
import Mathlib

namespace OMA.P362189
open UnitAddTorus Filter Topology Set OMA.S_mo_362189

lemma dense_pt {d : ℕ} (x : UnitAddTorus (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin d → ℚ, dist (samplePoint q) x < δ := by
  choose r hr using fun i => QuotientAddGroup.mk_surjective (x i)
  choose q hq using fun i => exists_rat_btwn (show r i < r i + δ / 2 by linarith)
  refine ⟨q, (dist_pi_lt_iff hδ).2 fun i => ?_⟩
  have h1 : dist (((q i : ℝ)) : AddCircle (1 : ℝ)) ((r i : ℝ) : AddCircle (1 : ℝ)) ≤
      |(q i : ℝ) - r i| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ))).trans
      (le_of_eq (Real.norm_eq_abs _))
  have h2 : samplePoint q i = ((q i : ℝ) : AddCircle (1 : ℝ)) := rfl
  rw [h2, ← hr i]
  refine lt_of_le_of_lt h1 ?_
  rw [abs_of_pos (by linarith [(hq i).1])]
  linarith [(hq i).2]

lemma pou {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : Finset (Fin d → ℚ)) (φ : PartitionOfUnity T (UnitAddTorus (Fin d)) univ),
      φ.IsSubordinate (fun y => Metric.ball (samplePoint (y : Fin d → ℚ)) δ) := by
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun q : Fin d → ℚ => Metric.ball (samplePoint q) δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => by
      obtain ⟨q, hq⟩ := dense_pt x hδ
      exact mem_iUnion.2 ⟨q, by rw [Metric.mem_ball, dist_comm]; exact hq⟩)
  refine ⟨T, PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun y : T => Metric.ball (samplePoint (y : Fin d → ℚ)) δ) (fun _ => Metric.isOpen_ball) ?_⟩
  intro x _
  obtain ⟨q, hqT, hx⟩ := mem_iUnion₂.1 (hT (mem_univ x))
  exact mem_iUnion.2 ⟨⟨q, hqT⟩, hx⟩

lemma coefficient_zero : coefficient (0 : ℚ × ℚ) = 0 := by
  simp [coefficient]

lemma rat_approx (z : ℂ) {η : ℝ} (hη : 0 < η) : ∃ q : ℚ × ℚ, ‖coefficient q - z‖ < η := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re < z.re + η / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im < z.im + η / 2 by linarith)
  refine ⟨(a, b), lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_⟩
  have hre : (coefficient (a, b) - z).re = a - z.re := by simp [coefficient]
  have him : (coefficient (a, b) - z).im = b - z.im := by simp [coefficient]
  rw [hre, him, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linarith

lemma trig_dense {d : ℕ} (g : C(UnitAddTorus (Fin d), ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ a : (Fin d → ℤ) →₀ ℚ × ℚ, dist (trig a) g < η := by
  have hg : g ∈ closure ((Submodule.span ℂ (range (mFourier (d := Fin d)))) :
      Set C(UnitAddTorus (Fin d), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    trivial
  obtain ⟨p, hp, hgp⟩ := Metric.mem_closure_iff.1 hg (η / 2) (by positivity)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hp
  set η' : ℝ := η / 2 / ((c.support.card : ℝ) + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  classical
  let ρ : ℂ → ℚ × ℚ := fun z => if z = 0 then 0 else Classical.choose (rat_approx z hη'0)
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρ : ∀ z, ‖coefficient (ρ z) - z‖ < η' := by
    intro z
    by_cases hz : z = 0
    · subst hz; rw [hρ0, coefficient_zero, sub_zero, norm_zero]; exact hη'0
    · simp only [ρ, hz, if_false]; exact Classical.choose_spec (rat_approx z hη'0)
  refine ⟨Finsupp.mapRange ρ hρ0 c, ?_⟩
  have htrig : trig (Finsupp.mapRange ρ hρ0 c) =
      ∑ j ∈ c.support, coefficient (ρ (c j)) • mFourier j := by
    unfold trig
    rw [Finsupp.sum_mapRange_index (fun j => by ext t; simp [coefficient_zero])]
    rfl
  have hp' : p = ∑ j ∈ c.support, c j • mFourier j := by rw [← hc]; rfl
  have h1 : dist (trig (Finsupp.mapRange ρ hρ0 c)) p ≤ (c.support.card : ℝ) * η' := by
    rw [dist_eq_norm, htrig, hp', ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ c.support, ‖coefficient (ρ (c j)) • mFourier j - c j • mFourier j‖ ≤ η' := by
      intro j _
      rw [show coefficient (ρ (c j)) • mFourier j - c j • mFourier j =
          (coefficient (ρ (c j)) - c j) • mFourier j by ext t; simp [sub_mul]]
      rw [norm_smul, mFourier_norm, mul_one]
      exact (hρ _).le
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : (c.support.card : ℝ) * η' ≤ η / 2 := by
    rw [hη', mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hη]
  calc dist (trig (Finsupp.mapRange ρ hρ0 c)) g
      ≤ dist (trig (Finsupp.mapRange ρ hρ0 c)) p + dist p g := dist_triangle _ _ _
    _ < η / 2 + η / 2 := by rw [dist_comm p g]; linarith
    _ = η := by ring

noncomputable def ofRealCM : C(ℝ, ℂ) := ⟨Complex.ofReal, Complex.continuous_ofReal⟩

end OMA.P362189

open OMA.P362189 UnitAddTorus Filter Topology Set OMA.S_mo_362189 in
theorem OMA.solution : type_of% @OMA.S_mo_362189.main := by
  intro d
  have hdata : ∀ n : ℕ, ∃ (T : Finset (Fin d → ℚ))
      (φ : PartitionOfUnity T (UnitAddTorus (Fin d)) univ),
      φ.IsSubordinate (fun y => Metric.ball (samplePoint (y : Fin d → ℚ)) (1 / ((n : ℝ) + 1))) :=
    fun n => pou (by positivity)
  choose T φ hφ using hdata
  have happ : ∀ n (y : T n), ∃ a : (Fin d → ℤ) →₀ ℚ × ℚ,
      dist (trig a) (ofRealCM.comp (φ n y)) < 1 / (((n : ℝ) + 1) * (((T n).card : ℝ) + 1)) :=
    fun n y => trig_dense _ (by positivity)
  choose w hw using happ
  let B : ℕ → ℕ := fun n => (Finset.univ : Finset (T n)).sup
    (fun y => (w n y).support.sup (fun j => (Finset.univ : Finset (Fin d)).sup (fun i => (j i).natAbs)))
  refine ⟨T, w, fun n => (Finset.range (n + 1)).sup B, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Finset.sup_mono (Finset.range_subset_range.2 (by omega))
  · intro n y j hj i
    calc (j i).natAbs ≤ (Finset.univ : Finset (Fin d)).sup (fun i => (j i).natAbs) :=
          Finset.le_sup (f := fun i => (j i).natAbs) (Finset.mem_univ i)
      _ ≤ (w n y).support.sup (fun j => (Finset.univ : Finset (Fin d)).sup (fun i => (j i).natAbs)) :=
          Finset.le_sup (f := fun j => (Finset.univ : Finset (Fin d)).sup (fun i => (j i).natAbs)) hj
      _ ≤ B n := Finset.le_sup (f := fun y => (w n y).support.sup
            (fun j => (Finset.univ : Finset (Fin d)).sup (fun i => (j i).natAbs))) (Finset.mem_univ y)
      _ ≤ (Finset.range (n + 1)).sup B := Finset.le_sup (f := B) (Finset.self_mem_range_succ n)
  · intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / δ) (4 * (‖f‖ + 1) / ε))
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn1 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hpos]
      have := (le_max_left _ _).trans_lt hN
      rw [div_lt_iff₀ hδ] at this
      nlinarith
    have hn2 : ‖f‖ / ((n : ℝ) + 1) ≤ ε / 4 := by
      rw [div_le_iff₀ hpos]
      have := (le_max_right _ _).trans_lt hN
      rw [div_lt_iff₀ hε] at this
      nlinarith [norm_nonneg f]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    have hsum1 : ∑ y : T n, φ n y x = 1 := by
      have := (φ n).sum_eq_one (mem_univ x)
      rwa [finsum_eq_sum_of_fintype] at this
    have hx : (∑ y : T n, f (samplePoint (y : Fin d → ℚ)) • trig (w n y)) x =
        ∑ y : T n, f (samplePoint (y : Fin d → ℚ)) * trig (w n y) x := by
      simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    have h1 : ∑ y : T n, f x * (φ n y x : ℂ) = f x := by
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum1, Complex.ofReal_one, mul_one]
    have key : (∑ y : T n, f (samplePoint (y : Fin d → ℚ)) * trig (w n y) x) - f x =
        ∑ y : T n, f (samplePoint (y : Fin d → ℚ)) * (trig (w n y) x - (φ n y x : ℂ)) +
        ∑ y : T n, (f (samplePoint (y : Fin d → ℚ)) - f x) * (φ n y x : ℂ) := by
      conv_lhs => rw [← h1]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [dist_eq_norm, hx, key]
    have hA : ‖∑ y : T n, f (samplePoint (y : Fin d → ℚ)) * (trig (w n y) x - (φ n y x : ℂ))‖
        ≤ ε / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ y : T n, ‖f (samplePoint (y : Fin d → ℚ)) * (trig (w n y) x - (φ n y x : ℂ))‖
          ≤ ‖f‖ * (1 / (((n : ℝ) + 1) * (((T n).card : ℝ) + 1))) := by
        intro y
        rw [norm_mul]
        apply mul_le_mul (f.norm_coe_le_norm _) _ (norm_nonneg _) (norm_nonneg _)
        have := (ContinuousMap.dist_apply_le_dist (f := trig (w n y))
          (g := ofRealCM.comp (φ n y)) x).trans (hw n y).le
        rw [dist_eq_norm] at this
        exact this
      refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hc : ((T n).card : ℝ) / ((T n).card + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc ((T n).card : ℝ) * (‖f‖ * (1 / (((n : ℝ) + 1) * (((T n).card : ℝ) + 1))))
          = ‖f‖ / ((n : ℝ) + 1) * (((T n).card : ℝ) / ((T n).card + 1)) := by
            field_simp
        _ ≤ ‖f‖ / ((n : ℝ) + 1) * 1 := by gcongr
        _ ≤ ε / 4 := by rw [mul_one]; exact hn2
    have hB : ‖∑ y : T n, (f (samplePoint (y : Fin d → ℚ)) - f x) * (φ n y x : ℂ)‖ ≤ ε / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ y : T n, ‖(f (samplePoint (y : Fin d → ℚ)) - f x) * (φ n y x : ℂ)‖ ≤
          ε / 4 * φ n y x := by
        intro y
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((φ n).nonneg y x)]
        by_cases h0 : φ n y x = 0
        · rw [h0]; simp
        · apply mul_le_mul_of_nonneg_right _ ((φ n).nonneg y x)
          have hxs : x ∈ tsupport (φ n y) := subset_tsupport _ h0
          have hb := hφ n y hxs
          rw [Metric.mem_ball] at hb
          have := hfδ (hb.trans hn1)
          rw [dist_eq_norm, norm_sub_rev] at this
          exact this.le
      refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
      rw [← Finset.mul_sum, hsum1, mul_one]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hA hB
      _ = ε / 2 := by ring
