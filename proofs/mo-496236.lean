import OMAStatements.S_mo_496236
import Mathlib

namespace OMA.P496236
open Set Filter Topology ENNReal

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def ee : E1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

lemma dist_E1 (x y : E1) : dist x y = |ee x - ee y| := by
  rw [EuclideanSpace.dist_eq]
  simp [ee, Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma edist_E1 (x y : E1) : edist x y = edist (ee x) (ee y) := by
  rw [edist_dist, edist_dist, dist_E1, Real.dist_eq]

noncomputable def hmap (x : E1) : ℝ := (ee x) ^ 3

lemma cube_strictMono : StrictMono (fun r : ℝ => r ^ 3) := Odd.strictMono_pow (by decide)

lemma cube_surj : Function.Surjective (fun r : ℝ => r ^ 3) := by
  apply Continuous.surjective (continuous_pow 3)
  · exact tendsto_pow_atTop (by norm_num)
  · have : Tendsto (fun r : ℝ => -((-r) ^ 3)) atBot atBot := by
      apply tendsto_neg_atTop_atBot.comp
      exact (tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop
    refine this.congr (fun r => ?_)
    ring

noncomputable def cubeIso : ℝ ≃o ℝ := cube_strictMono.orderIsoOfSurjective _ cube_surj

lemma hmap_inducing : Topology.IsInducing hmap := by
  have h1 : Topology.IsInducing (cubeIso.toHomeomorph ∘ ee.toHomeomorph) :=
    cubeIso.toHomeomorph.isInducing.comp ee.toHomeomorph.isInducing
  convert h1 using 1
  funext x
  simp [hmap, cubeIso]

lemma hmap_inj : Function.Injective hmap := cube_strictMono.injective.comp ee.injective

lemma hmap_surj : Function.Surjective hmap := cube_surj.comp ee.surjective

noncomputable def mm : MetricSpace E1 := MetricSpace.induced hmap hmap_inj inferInstance

lemma mm_top : mm.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace E1) := by
  have := hmap_inducing.eq_induced
  rw [this]
  rfl

def Em : Type := E1

noncomputable def hmapE : Em → ℝ := hmap

lemma Em_complete : @CompleteSpace E1 mm.toPseudoMetricSpace.toUniformSpace := by
  letI : MetricSpace Em := mm
  suffices h : CompleteSpace Em from h
  have hu : IsUniformInducing hmapE :=
    (show Isometry hmapE from Isometry.of_dist_eq (fun x y => by rfl)).isUniformInducing
  rw [completeSpace_iff_isComplete_range hu, show Set.range hmapE = univ from hmap_surj.range_eq]
  exact isComplete_univ


lemma ev_congr {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : ℝ → E) (g : ℝ → F) (s : Set ℝ)
    (h : ∀ u v, edist (f u) (f v) = edist (g u) (g v)) :
    eVariationOn f s = eVariationOn g s := by
  unfold eVariationOn
  simp only [h]

lemma ev_mm (γ : ℝ → E1) (s : Set ℝ) :
    @eVariationOn ℝ _ E1 mm.toPseudoMetricSpace.toPseudoEMetricSpace γ s =
      eVariationOn (hmap ∘ γ) s := by
  unfold eVariationOn
  rfl

lemma ev_std (γ : ℝ → E1) (s : Set ℝ) :
    eVariationOn γ s = eVariationOn (ee ∘ γ) s :=
  ev_congr _ _ _ (fun u v => edist_E1 _ _)

lemma dist_mm (x y : E1) : @dist E1 mm.toPseudoMetricSpace.toDist x y = |hmap x - hmap y| := rfl


lemma var_le_of_mono (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : MonotoneOn F (Icc a b) ∨ AntitoneOn F (Icc a b)) :
    eVariationOn F (Icc a b) ≤ ENNReal.ofReal |F b - F a| := by
  have as : a ∈ Icc a b := left_mem_Icc.2 hab
  have bs : b ∈ Icc a b := right_mem_Icc.2 hab
  rcases h with h | h
  · have := h.eVariationOn_eq as bs
    rw [inter_self] at this
    rw [this]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have e1 : eVariationOn F (Icc a b) = eVariationOn (fun x => -F x) (Icc a b) :=
      ev_congr _ _ _ (fun u v => by rw [edist_neg_neg])
    have h' : MonotoneOn (fun x => -F x) (Icc a b) := fun x hx y hy hxy => neg_le_neg (h hx hy hxy)
    have := h'.eVariationOn_eq as bs
    rw [inter_self] at this
    rw [e1, this]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    linarith [le_abs_self (F a - F b)]

lemma var_cont (F : ℝ → ℝ) (a b : ℝ) (hc : ContinuousOn F (Icc a b))
    (hb : eVariationOn F (Icc a b) ≠ ⊤) :
    ContinuousOn (fun s => eVariationOn F (Icc a s)) (Icc a b) := by
  intro x hx
  have hBV : BoundedVariationOn F (Icc a b) := hb
  have hR := hBV.tendsto_eVariationOn_Icc_zero_right x ((hc x hx).mono inter_subset_left)
  have hL := hBV.tendsto_eVariationOn_Icc_zero_left (x := x) ((hc x hx).mono inter_subset_left)
  have hfin : eVariationOn F (Icc a x) ≠ ⊤ :=
    ne_top_of_le_ne_top hb (eVariationOn.mono F (Icc_subset_Icc_right hx.2))
  have hup : Tendsto (fun y => eVariationOn F (Icc a x) + eVariationOn F (Icc a b ∩ Icc x y))
      (𝓝[Icc a b] x) (𝓝 (eVariationOn F (Icc a x))) := by
    simpa using (tendsto_const_nhds (x := eVariationOn F (Icc a x))).add hR
  have hlow : Tendsto (fun y => eVariationOn F (Icc a x) - eVariationOn F (Icc a b ∩ Icc y x))
      (𝓝[Icc a b] x) (𝓝 (eVariationOn F (Icc a x))) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := eVariationOn F (Icc a x))) hL
      (Or.inl hfin)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [tsub_le_iff_right]
    rcases le_total y x with hyx | hxy
    · have := eVariationOn.Icc_add_Icc F (s := univ) hy.1 hyx (mem_univ y)
      simp only [univ_inter] at this
      rw [← this]
      gcongr
      exact eVariationOn.mono F (fun z hz => ⟨⟨hy.1.trans hz.1, hz.2.trans hx.2⟩, hz⟩)
    · exact le_add_right (eVariationOn.mono F (Icc_subset_Icc_right hxy))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rcases le_total y x with hyx | hxy
    · exact le_add_right (eVariationOn.mono F (Icc_subset_Icc_right hyx))
    · have := eVariationOn.Icc_add_Icc F (s := univ) hx.1 hxy (mem_univ x)
      simp only [univ_inter] at this
      show eVariationOn F (Icc a y) ≤ _
      rw [← this]
      gcongr
      exact eVariationOn.mono F (fun z hz => ⟨⟨hx.1.trans hz.1, hz.2.trans hy.2⟩, hz⟩)

lemma hmap_lip (R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (3 * R ^ 2)) hmap {x | |ee x| ≤ R} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [mem_setOf_eq] at hx hy
  rw [Real.dist_eq, dist_E1, hmap, hmap, Real.coe_toNNReal _ (by positivity)]
  set p := ee x
  set q := ee y
  have e : p ^ 3 - q ^ 3 = (p - q) * (p ^ 2 + p * q + q ^ 2) := by ring
  rw [e, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hpq : |p * q| ≤ R * R := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hR
  have hp2 : p ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hq2 : q ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [abs_le]
  constructor <;> nlinarith [abs_le.1 hpq, sq_nonneg p, sq_nonneg q, sq_nonneg (p + q)]

lemma hmap_var_ne_top (γ : ℝ → E1) (a b : ℝ) (hγ : ContinuousOn γ (Icc a b))
    (hv : eVariationOn γ (Icc a b) ≠ ⊤) : eVariationOn (hmap ∘ γ) (Icc a b) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ee.continuous.comp_continuousOn hγ)
  have hl := hmap_lip (max R 0) (le_max_right _ _)
  have := hl.comp_eVariationOn_le (g := γ) (s := Icc a b)
    (fun x hx => le_trans (by simpa using hR x hx) (le_max_left R 0))
  exact ne_top_of_le_ne_top (by finiteness) this


def seg (x y : E1) (s : ℝ) : E1 := x + s • (y - x)

lemma ee_seg (x y : E1) (s : ℝ) : ee (seg x y s) = ee x + s * (ee y - ee x) := by
  simp [seg, map_add, map_smul, map_sub]

lemma seg_zero (x y : E1) : seg x y 0 = x := by simp [seg]
lemma seg_one (x y : E1) : seg x y 1 = y := by simp [seg]

lemma seg_cont (x y : E1) : Continuous (seg x y) := by
  unfold seg; fun_prop

lemma seg_mono (x y : E1) :
    MonotoneOn (ee ∘ seg x y) (Icc 0 1) ∨ AntitoneOn (ee ∘ seg x y) (Icc 0 1) := by
  rcases le_total (ee x) (ee y) with h | h
  · left; intro u _ v _ huv; simp only [Function.comp, ee_seg]; nlinarith
  · right; intro u _ v _ huv; simp only [Function.comp, ee_seg]; nlinarith

lemma seg_mono_h (x y : E1) :
    MonotoneOn (hmap ∘ seg x y) (Icc 0 1) ∨ AntitoneOn (hmap ∘ seg x y) (Icc 0 1) := by
  have hc : Monotone (fun r : ℝ => r ^ 3) := cube_strictMono.monotone
  rcases seg_mono x y with h | h
  · left; exact hc.comp_monotoneOn h
  · right; exact hc.comp_antitoneOn h

lemma seg_var_std (x y : E1) :
    eVariationOn (seg x y) (Icc 0 1) ≤ ENNReal.ofReal (dist x y) := by
  rw [ev_std]
  refine (var_le_of_mono _ zero_le_one (seg_mono x y)).trans (le_of_eq ?_)
  simp only [Function.comp, seg_zero, seg_one]
  rw [dist_E1, abs_sub_comm]

lemma seg_var_mm (x y : E1) :
    eVariationOn (hmap ∘ seg x y) (Icc 0 1) ≤ ENNReal.ofReal |hmap x - hmap y| := by
  refine (var_le_of_mono _ zero_le_one (seg_mono_h x y)).trans (le_of_eq ?_)
  simp only [Function.comp, seg_zero, seg_one]
  rw [abs_sub_comm]

/-! The curve. -/

noncomputable def g (s : ℝ) : ℝ := s * Real.sin s⁻¹

lemma g_abs (s : ℝ) : |g s| ≤ |s| := by
  unfold g; rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma g_cont : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · have h0 : g 0 = 0 := by simp [g]
    unfold ContinuousAt
    rw [h0]
    apply squeeze_zero_norm (fun t => ?_) tendsto_norm_zero
    simpa using g_abs t
  · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hs))

noncomputable def F (s : ℝ) : ℝ := (g s) ^ 3

noncomputable def F' (s : ℝ) : ℝ := 3 * (g s) ^ 2 * (Real.sin s⁻¹ - s⁻¹ * Real.cos s⁻¹)

lemma F_deriv (s : ℝ) : HasDerivAt F (F' s) s := by
  rcases eq_or_ne s 0 with rfl | hs
  · have h0 : F' 0 = 0 := by simp [F', g]
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero]
    have hF0 : F 0 = 0 := by simp [F, g]
    simp only [zero_add, hF0, sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_id (n := 3) (by norm_num))
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simp only [F, norm_pow, Real.norm_eq_abs, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (g_abs t) 3
  · have hg : HasDerivAt g (1 * Real.sin s⁻¹ + s * (Real.cos s⁻¹ * (-(s ^ 2)⁻¹))) s :=
      (hasDerivAt_id s).mul ((Real.hasDerivAt_sin _).comp s (hasDerivAt_inv hs))
    have := hg.pow 3
    refine this.congr_deriv ?_
    simp only [F', Nat.cast_ofNat]
    field_simp
    ring

lemma F'_bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |F' s| ≤ 6 := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simp [F', g]
  · have hg2 : (g s) ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs (g s)]
      have := g_abs s
      rw [abs_of_pos h] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hX : |Real.sin s⁻¹ - s⁻¹ * Real.cos s⁻¹| ≤ 1 + s⁻¹ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.2 h)]
      have := Real.abs_sin_le_one s⁻¹
      have := Real.abs_cos_le_one s⁻¹
      have : s⁻¹ * |Real.cos s⁻¹| ≤ s⁻¹ := mul_le_of_le_one_right (inv_pos.2 h).le this
      linarith
    unfold F'
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_nonneg (sq_nonneg _)]
    calc 3 * g s ^ 2 * |Real.sin s⁻¹ - s⁻¹ * Real.cos s⁻¹|
        ≤ 3 * s ^ 2 * (1 + s⁻¹) := by
          apply mul_le_mul (by linarith) hX (abs_nonneg _) (by positivity)
      _ = 3 * s ^ 2 + 3 * s := by field_simp
      _ ≤ 6 := by nlinarith [hs.2]

lemma F_lip : LipschitzOnWith 6 F (Icc 0 1) := by
  apply (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := F') (fun x _ => (F_deriv x).hasDerivWithinAt)
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  simpa using F'_bound x hx

lemma F_var_ne_top : eVariationOn F (Icc 0 1) ≠ ⊤ := by
  have := F_lip.comp_eVariationOn_le (g := id) (s := Icc (0:ℝ) 1) (mapsTo_id _)
  simp only [Function.comp_id, eVariationOn_id_Icc] at this
  exact ne_top_of_le_ne_top (by finiteness) this

noncomputable def sk (k : ℕ) : ℝ := 1 / (Real.pi / 2 + k * Real.pi)

lemma sk_pos (k : ℕ) : 0 < sk k := by unfold sk; positivity

lemma sk_anti : Antitone sk := by
  intro i j hij
  unfold sk
  apply one_div_le_one_div_of_le (by positivity)
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith [Real.pi_pos]

lemma sk_le_one (k : ℕ) : sk k ≤ 1 := by
  unfold sk
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ k * Real.pi := by positivity
  linarith [Real.pi_gt_three]

lemma sk_ge (k : ℕ) : 1 / (4 * ((k : ℝ) + 1)) ≤ sk k := by
  unfold sk
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) ≤ k := by positivity
  nlinarith [Real.pi_lt_four, Real.pi_pos]

lemma g_sk (k : ℕ) : g (sk k) = sk k * (-1) ^ k := by
  unfold g
  have : (sk k)⁻¹ = Real.pi / 2 + k * Real.pi := by unfold sk; rw [one_div, inv_inv]
  rw [this, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

lemma g_sk_diff (k : ℕ) : sk k ≤ |g (sk k) - g (sk (k + 1))| := by
  rw [g_sk, g_sk, pow_succ]
  have e : sk k * (-1) ^ k - sk (k + 1) * ((-1) ^ k * (-1)) = (-1) ^ k * (sk k + sk (k + 1)) := by
    ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (add_pos (sk_pos k) (sk_pos (k + 1)))]
  linarith [sk_pos (k + 1)]

lemma g_var_top : eVariationOn g (Icc 0 1) = ⊤ := by
  by_contra hne
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, sk k ≤ (eVariationOn g (Icc 0 1)).toReal := by
    intro N
    let u : ℕ → ℝ := fun i => sk (N - i)
    have hu : Monotone u := fun i j hij => sk_anti (Nat.sub_le_sub_left hij N)
    have us : ∀ i, u i ∈ Icc (0:ℝ) 1 := fun i => ⟨(sk_pos _).le, sk_le_one _⟩
    have h1 := eVariationOn.sum_le (f := g) (n := N) hu us
    have h2 : ENNReal.ofReal (∑ k ∈ Finset.range N, sk k) ≤
        ∑ i ∈ Finset.range N, edist (g (u (i + 1))) (g (u i)) := by
      rw [← Finset.sum_range_reflect, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => (sk_pos _).le)]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < N := Finset.mem_range.1 hi
      have e1 : N - (i + 1) = N - 1 - i := by omega
      have e2 : N - i = (N - 1 - i) + 1 := by omega
      simp only [u]
      rw [e1, e2, edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (g_sk_diff _)
    exact (ENNReal.ofReal_le_iff_le_toReal hne).1 (h2.trans h1)
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (4 * (eVariationOn g (Icc 0 1)).toReal)).exists
  have h3 : ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) ≤ 4 * ∑ k ∈ Finset.range N, sk k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have := sk_ge i
    have h4 : 1 / (4 * ((i : ℝ) + 1)) = (1 / ((i:ℝ) + 1)) / 4 := by field_simp
    rw [h4] at this
    linarith
  linarith [hsum N]

end OMA.P496236

open Set OMA.P496236 OMA.S_mo_496236 in
theorem OMA.solution : type_of% @OMA.S_mo_496236.main := by
  refine ⟨1, E1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, mm, clen mm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, inferInstance⟩
  · intro x y
    unfold pathDist
    apply le_antisymm
    · refine le_iInf fun γ => le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_
      unfold clen
      rw [← edist_dist, ← h.2.1, ← h.2.2]
      exact eVariationOn.edist_le γ (left_mem_Icc.2 h.1.1) (right_mem_Icc.2 h.1.1)
    · refine iInf_le_of_le (seg x y) (iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le_of_le
        ⟨⟨zero_le_one, (seg_cont x y).continuousOn,
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (seg_var_std x y)⟩, seg_zero x y,
          seg_one x y⟩ ?_)))
      exact seg_var_std x y
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro γ γ' a b h
      unfold clen
      rw [ev_mm, ev_mm]
      exact eVariationOn.eq_of_eqOn (fun z hz => congrArg hmap (h hz))
    · intro γ a b c _ hc
      unfold clen
      rw [ev_mm, ev_mm, ev_mm]
      have := eVariationOn.Icc_add_Icc (hmap ∘ γ) (s := univ) hc.1 hc.2 (mem_univ c)
      simpa using this.symm
    · intro γ a b hR
      unfold clen
      simp_rw [ev_mm]
      exact var_cont _ a b (hmap_inducing.continuous.comp_continuousOn hR.2.1)
        (hmap_var_ne_top γ a b hR.2.1 hR.2.2)
    · intro γ a b φ a' b' _ hab' hφc hφ
      unfold clen
      rw [ev_mm, ev_mm]
      rcases hφ with ⟨hm, ha, hb⟩ | ⟨hm, ha, hb⟩
      · rw [show hmap ∘ (γ ∘ φ) = (hmap ∘ γ) ∘ φ from rfl,
          eVariationOn.comp_eq_of_monotoneOn _ φ hm.monotoneOn]
        congr 1
        apply Subset.antisymm
        · rintro _ ⟨z, hz, rfl⟩
          exact ⟨ha ▸ hm.monotoneOn (left_mem_Icc.2 hab') hz hz.1,
            hb ▸ hm.monotoneOn hz (right_mem_Icc.2 hab') hz.2⟩
        · rw [← ha, ← hb]; exact intermediate_value_Icc hab' hφc
      · rw [show hmap ∘ (γ ∘ φ) = (hmap ∘ γ) ∘ φ from rfl,
          eVariationOn.comp_eq_of_antitoneOn _ φ hm.antitoneOn]
        congr 1
        apply Subset.antisymm
        · rintro _ ⟨z, hz, rfl⟩
          exact ⟨hb ▸ hm.antitoneOn hz (right_mem_Icc.2 hab') hz.2,
            ha ▸ hm.antitoneOn (left_mem_Icc.2 hab') hz hz.1⟩
        · rw [← ha, ← hb]; exact intermediate_value_Icc' hab' hφc
    · intro x U hU
      rw [hmap_inducing.nhds_eq_comap, Filter.mem_comap] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
      refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.2 hr, fun γ a b hR ha hb => ?_⟩
      unfold clen
      rw [ev_mm]
      have h1 : r ≤ |hmap (γ b) - hmap x| := by
        by_contra hlt
        push Not at hlt
        apply hb
        apply hVU
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        exact hlt
      calc ENNReal.ofReal r ≤ ENNReal.ofReal |hmap (γ a) - hmap (γ b)| :=
            ENNReal.ofReal_le_ofReal (by rw [ha, abs_sub_comm]; exact h1)
        _ = edist ((hmap ∘ γ) a) ((hmap ∘ γ) b) := by rw [edist_dist, Real.dist_eq]; rfl
        _ ≤ _ := eVariationOn.edist_le _ (left_mem_Icc.2 hR.1) (right_mem_Icc.2 hR.1)
  · intro x y
    unfold pathDist
    show ENNReal.ofReal |hmap x - hmap y| = _
    apply le_antisymm
    · refine le_iInf fun γ => le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_
      unfold clen
      rw [ev_mm, ← h.2.1, ← h.2.2]
      calc ENNReal.ofReal |hmap (γ a) - hmap (γ b)|
          = edist ((hmap ∘ γ) a) ((hmap ∘ γ) b) := by rw [edist_dist, Real.dist_eq]; rfl
        _ ≤ _ := eVariationOn.edist_le _ (left_mem_Icc.2 h.1.1) (right_mem_Icc.2 h.1.1)
    · refine iInf_le_of_le (seg x y) (iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le_of_le
        ⟨⟨zero_le_one, (seg_cont x y).continuousOn,
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (seg_var_std x y)⟩, seg_zero x y,
          seg_one x y⟩ ?_)))
      unfold clen
      rw [ev_mm]
      exact seg_var_mm x y
  · exact ⟨mm_top, Em_complete⟩
  · refine ⟨fun s => ee.symm (g s), ⟨zero_le_one,
      (ee.symm.continuous.comp g_cont).continuousOn, ?_⟩, ?_⟩
    · unfold clen
      rw [ev_mm]
      have : hmap ∘ (fun s => ee.symm (g s)) = F := funext fun s => by simp [hmap, F]
      rw [this]
      exact F_var_ne_top
    · rintro ⟨-, -, h⟩
      apply h
      unfold clen
      rw [ev_std]
      have : ee ∘ (fun s => ee.symm (g s)) = g := funext fun s => by simp
      rw [this]
      exact g_var_top
