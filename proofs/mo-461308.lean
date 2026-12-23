import OMAStatements.S_mo_461308
import Mathlib

namespace OMA.W256C

open OMA.S_mo_461308 Filter Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma polar {n : ℕ} (M : Fin n → ℝ) (L : AffineSubspace ℝ (E n)) (x y : E n)
    (hyR : y ∈ rectangle M) (hyL : y ∈ L)
    (hmin : ∀ z ∈ rectangle M, z ∈ L → dist x y ≤ dist x z) (w : E n)
    (hwD : w ∈ L.direction) (hT : ∀ i, y i = M i → w i ≤ 0) (hB : ∀ i, y i = -M i → 0 ≤ w i) :
    inner ℝ (x - y) w ≤ 0 := by
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), y + s • w ∈ rectangle M := by
    have : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), |(y + s • w) i| ≤ M i := by
      intro i
      have hy := abs_le.1 (hyR i)
      have ht : Tendsto (fun s : ℝ => y i + s * w i) (𝓝[>] (0:ℝ)) (𝓝 (y i)) := by
        have hc : Continuous (fun s : ℝ => y i + s * w i) := by fun_prop
        have := hc.tendsto 0
        simp only [zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have e : ∀ s : ℝ, (y + s • w) i = y i + s * w i := fun s => by
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [e, abs_le]
      refine Filter.Eventually.and ?_ ?_
      · rcases hy.1.lt_or_eq with h | h
        · exact (ht.eventually_const_lt h).mono fun s hs => hs.le
        · have := hB i h.symm
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs' : (0:ℝ) < s := hs
          nlinarith
      · rcases hy.2.lt_or_eq with h | h
        · exact (ht.eventually_lt_const h).mono fun s hs => hs.le
        · have := hT i h
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs' : (0:ℝ) < s := hs
          nlinarith
    exact (Filter.eventually_all.2 this)
  by_contra hpos'
  have hpos := not_le.1 hpos'
  set c := inner ℝ (x - y) w
  have hw2 : 0 ≤ ‖w‖ ^ 2 := by positivity
  have hcp : 0 < c / (‖w‖ ^ 2 + 1) := by positivity
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT hcp)).exists
  have hsL : y + s • w ∈ L := by
    have := AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem s hwD) hyL
    rwa [vadd_eq_add, add_comm] at this
  have hd := hmin _ hs1 hsL
  rw [dist_eq_norm, dist_eq_norm, show x - (y + s • w) = (x - y) - s • w by abel] at hd
  have hd2 : ‖x - y‖ ^ 2 ≤ ‖(x - y) - s • w‖ ^ 2 := by
    gcongr
  rw [norm_sub_sq_real (x - y) (s • w), inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs2.1] at hd2
  have h1 : 2 * c ≤ s * ‖w‖ ^ 2 := by nlinarith [hs2.1]
  have h2 : s * (‖w‖ ^ 2 + 1) < c := by
    have := hs2.2; rw [lt_div_iff₀ (by positivity)] at this; exact this
  nlinarith

lemma patt {n : ℕ} (D : Submodule ℝ (E n)) (T B : Finset (Fin n)) :
    ∃ ε > 0, ∀ v : E n, ‖v‖ = 1 → (∀ i ∈ T, v i ≤ 0) → (∀ i ∈ B, 0 ≤ v i) →
      (∀ w ∈ D, (∀ i ∈ T, w i ≤ 0) → (∀ i ∈ B, 0 ≤ w i) → inner ℝ v w ≤ 0) →
      ε ≤ Metric.infDist v (D : Set (E n)) := by
  set W : Set (E n) := {w | w ∈ D ∧ (∀ i ∈ T, w i ≤ 0) ∧ (∀ i ∈ B, 0 ≤ w i)}
  set K : Set (E n) := Metric.sphere 0 1 ∩ (⋂ i ∈ T, {v | v i ≤ 0}) ∩
    (⋂ i ∈ B, {v | 0 ≤ v i}) ∩ (⋂ w ∈ W, {v | inner ℝ v w ≤ 0}) with hKdef
  have hmemK : ∀ v : E n, ‖v‖ = 1 → (∀ i ∈ T, v i ≤ 0) → (∀ i ∈ B, 0 ≤ v i) →
      (∀ w ∈ D, (∀ i ∈ T, w i ≤ 0) → (∀ i ∈ B, 0 ≤ w i) → inner ℝ v w ≤ 0) → v ∈ K := by
    intro v h1 h2 h3 h4
    simp only [hKdef, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_sphere_iff_norm,
      sub_zero]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, fun w hw => h4 w hw.1 hw.2.1 hw.2.2⟩
  have hcoord : ∀ i : Fin n, Continuous (fun v : E n => v i) := fun i => by fun_prop
  have hKc : IsCompact K := by
    apply (isCompact_sphere (0 : E n) 1).of_isClosed_subset
    · refine ((Metric.isClosed_sphere.inter ?_).inter ?_).inter ?_
      · exact isClosed_biInter fun i _ => isClosed_le (hcoord i) continuous_const
      · exact isClosed_biInter fun i _ => isClosed_le continuous_const (hcoord i)
      · exact isClosed_biInter fun w _ => isClosed_le (continuous_id.inner continuous_const)
          continuous_const
    · intro v hv; exact hv.1.1.1
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun v h1 h2 h3 h4 => ?_⟩
    have := hmemK v h1 h2 h3 h4
    rw [he] at this; exact this.elim
  obtain ⟨v0, hv0, hmin⟩ := hKc.exists_isMinOn hne (Metric.continuous_infDist_pt _).continuousOn
  refine ⟨Metric.infDist v0 (D : Set (E n)), ?_, fun v h1 h2 h3 h4 => hmin (hmemK v h1 h2 h3 h4)⟩
  rcases (Metric.infDist_nonneg (x := v0) (s := (D : Set (E n)))).lt_or_eq with h | h
  · exact h
  · exfalso
    have hDne : (D : Set (E n)).Nonempty := ⟨0, D.zero_mem⟩
    have hcl := (Metric.mem_closure_iff_infDist_zero hDne).2 h.symm
    rw [(Submodule.closed_of_finiteDimensional D).closure_eq] at hcl
    simp only [hKdef, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_sphere_iff_norm,
      sub_zero] at hv0
    have := hv0.2 v0 ⟨hcl, hv0.1.1.2, hv0.1.2⟩
    rw [real_inner_self_eq_norm_sq, hv0.1.1.1] at this
    norm_num at this

end OMA.W256C

open OMA.W256C OMA.S_mo_461308 in
theorem OMA.solution : type_of% @OMA.S_mo_461308.main := by
  intro n k _ _ M L _ _
  let pats := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n)))
  have hne : pats.Nonempty := Finset.univ_nonempty
  choose e he hb using fun P : Finset (Fin n) × Finset (Fin n) => patt L.direction P.1 P.2
  refine ⟨pats.inf' hne e, (Finset.lt_inf'_iff hne).2 fun P _ => he P, ?_⟩
  intro x hx hxL y hyR hyL hmin p hp hxp
  have hxy : x - y ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hxL (h ▸ hyL)
  have hnv : 0 < ‖x - y‖ := norm_pos_iff.2 hxy
  set T := Finset.univ.filter fun i => y i = M i
  set B := Finset.univ.filter fun i => y i = -M i
  set u : E n := ‖x - y‖⁻¹ • (x - y)
  have hu1 : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; field_simp
  have hui : ∀ i, u i = ‖x - y‖⁻¹ * (x i - y i) := fun i => by
    simp [u, PiLp.smul_apply, PiLp.sub_apply]
  have hinv : 0 < ‖x - y‖⁻¹ := inv_pos.2 hnv
  have hT : ∀ i ∈ T, u i ≤ 0 := by
    intro i hi
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hui]
    have := (abs_le.1 (hx i)).2
    exact mul_nonpos_of_nonneg_of_nonpos hinv.le (by linarith)
  have hB : ∀ i ∈ B, 0 ≤ u i := by
    intro i hi
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hui]
    have := (abs_le.1 (hx i)).1
    exact mul_nonneg hinv.le (by linarith)
  have hpol : ∀ w ∈ L.direction, (∀ i ∈ T, w i ≤ 0) → (∀ i ∈ B, 0 ≤ w i) →
      inner ℝ u w ≤ 0 := by
    intro w hw h1 h2
    have := polar M L x y hyR hyL hmin w hw
      (fun i hi => h1 i (by simp [T, hi])) (fun i hi => h2 i (by simp [B, hi]))
    simp only [u, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hinv.le this
  have hε := (Finset.inf'_le e (Finset.mem_univ (T, B))).trans (hb (T, B) u hu1 hT hB hpol)
  have hpy : p - y ∈ L.direction := by
    have := AffineSubspace.vsub_mem_direction hp hyL; rwa [vsub_eq_sub] at this
  have hd : Metric.infDist u (L.direction : Set (E n)) ≤ ‖x - y‖⁻¹ * ‖x - p‖ := by
    refine (Metric.infDist_le_dist_of_mem (L.direction.smul_mem ‖x - y‖⁻¹ hpy)).trans
      (le_of_eq ?_)
    rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, norm_norm,
      show x - y - (p - y) = x - p by abel]
  set ε := pats.inf' hne e
  have hkey : ε * ‖y - x‖ ≤ ‖p - x‖ := by
    rw [norm_sub_rev y x, norm_sub_rev p x]
    have := hε.trans hd
    rw [inv_mul_eq_div, le_div_iff₀ hnv] at this
    exact this
  have hpx : p - x ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hxL (h ▸ hp)
  have hnp : 0 < ‖p - x‖ := norm_pos_iff.2 hpx
  have hinner : inner ℝ (y - x) (p - x) = ‖p - x‖ ^ 2 := by
    have h0 : inner ℝ (y - p) (x - p) = 0 := by
      have hyp : y - p ∈ L.direction := by
        have := AffineSubspace.vsub_mem_direction hyL hp; rwa [vsub_eq_sub] at this
      exact Submodule.inner_right_of_mem_orthogonal hyp hxp
    rw [show y - x = (y - p) + (p - x) by abel, inner_add_left,
      show p - x = -(x - p) by abel, inner_neg_right, h0, neg_zero, zero_add, inner_neg_right,
      inner_neg_left, neg_neg, real_inner_self_eq_norm_sq, norm_neg]
  have hny : 0 < ‖y - x‖ := by rw [norm_sub_rev]; exact hnv
  rw [InnerProductGeometry.cos_angle, hinner, abs_of_nonneg (by positivity),
    le_div_iff₀ (by positivity)]
  nlinarith
