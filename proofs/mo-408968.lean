import OMAStatements.S_mo_408968

open OMA.S_mo_408968
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace OMA.P_mo_408968

abbrev E := EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 2000000 in
theorem equal_division (C : Set E) (n : ℕ) (hn : 0 < n)
    (hc : Convex ℝ C) (hk : IsCompact C) (hp : 0 < volume C) :
    ∃ P : Fin n → Set E, IsDivision C n P ∧
      ∀ i, (volume (P i)).toReal = (volume C).toReal / n := by
  classical
  let f : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let μ := Measure.map f (volume.restrict C)
  haveI : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hk.measure_lt_top (μ := volume)⟩
  haveI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  haveI : NullSingletonClass μ := ⟨fun t => by
    rw [Measure.map_apply f.continuous.measurable (measurableSet_singleton _),
      Measure.restrict_apply (f.continuous.measurable (measurableSet_singleton _))]
    apply measure_mono_null inter_subset_left
    let S : Set (Fin 2 → ℝ) := {g | g 0 = t}
    have hS : MeasurableSet S := (measurable_pi_apply (0 : Fin 2) : Measurable (fun g : Fin 2 → ℝ => g 0)) (measurableSet_singleton t)
    have h := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS.nullMeasurableSet
    change volume (f ⁻¹' {t}) = 0
    change volume (f ⁻¹' {t}) = volume S at h
    rw [volume_pi] at h
    exact h.trans (Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 t)⟩
  let F : ℝ → ℝ := fun t => μ.real (Iic t)
  have hm : Monotone F := fun a b hab => measureReal_mono (Iic_subset_Iic.mpr hab)
  obtain ⟨l,hl⟩ := hk.bddBelow_image f.continuous.continuousOn
  obtain ⟨u,hu⟩ := hk.bddAbove_image f.continuous.continuousOn
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (by intro h; simp [h] at hp : C ≠ ∅)
  have hlu : l - 1 ≤ u := by
    have h₁ := hl (mem_image_of_mem f hx)
    have h₂ := hu (mem_image_of_mem f hx)
    linarith
  have mapReal (s : Set ℝ) (hs : MeasurableSet s) :
      μ.real s = (volume (C ∩ f ⁻¹' s)).toReal := by
    simp [μ, measureReal_def, Measure.map_apply f.continuous.measurable hs,
      Measure.restrict_apply (f.continuous.measurable hs), inter_comm]
  have hleft : F (l-1) = 0 := by
    rw [show F (l-1) = μ.real (Iic (l-1)) from rfl, mapReal _ measurableSet_Iic]
    have he : C ∩ f ⁻¹' Iic (l-1) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨hy,hy'⟩
      have := hl (mem_image_of_mem f hy)
      linarith
    simp [he]
  have hright : F u = (volume C).toReal := by
    rw [show F u = μ.real (Iic u) from rfl, mapReal _ measurableSet_Iic,
      inter_eq_left.mpr (show C ⊆ f ⁻¹' Iic u from fun y hy => hu (mem_image_of_mem f hy))]
  have hf : ContinuousOn F (Icc (l-1) u) := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic u) μ :=
      (integrable_const _).integrableOn
    simpa [F, integral_const, measureReal_def] using
      hi.continuousOn_Iic_primitive_Iic.mono (Icc_subset_Iic_self)
  let m := (volume C).toReal / (n : ℝ)
  have hmpos : 0 < m := div_pos (ENNReal.toReal_pos hp.ne' hk.measure_lt_top.ne) (by exact_mod_cast hn)
  have hnm : (n : ℝ) * m = (volume C).toReal := by
    dsimp [m]
    field_simp
  have hex : ∀ k : ℕ, k ≤ n → ∃ t : ℝ, F t = (k : ℝ) * m := by
    intro k hk'
    have ht : (k : ℝ) * m ∈ Icc (F (l-1)) (F u) := by
      rw [hleft, hright, ← hnm]
      exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hmpos.le⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc hlu hf ht
    exact ⟨t,ht⟩
  let a : ℕ → ℝ := fun k => if k = 0 then l-1 else if k = n then u
    else if h : k ≤ n then (hex k h).choose else u
  have ha (k : ℕ) (hk' : k ≤ n) : F (a k) = (k : ℝ) * m := by
    by_cases h0 : k = 0
    · simp [a, h0, hleft]
    by_cases hN : k = n
    · simp [a, h0, hN, hright, hnm, hn.ne']
    · simpa [a, h0, hN, hk'] using (hex k hk').choose_spec
  have has (i j : ℕ) (hij : i < j) (hj : j ≤ n) : a i < a j := by
    by_contra! h
    have hh := hm h
    rw [ha i (hij.le.trans hj), ha j hj] at hh
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right this hmpos)
  let P : Fin n → Set E := fun i => C ∩ f ⁻¹' Ioc (a i.val) (a (i.val+1))
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact hc.inter ((convex_halfSpace_gt f.toLinearMap.isLinear (a i.val)).inter
      (convex_halfSpace_le f.toLinearMap.isLinear (a (i.val+1))))
  · apply Subset.antisymm
    · exact iUnion_subset fun i => inter_subset_left
    intro y hy
    have hmem : f y ∈ Ioc (a 0) (a n) := by
      have h₁ := hl (mem_image_of_mem f hy)
      have h₂ := hu (mem_image_of_mem f hy)
      simp only [a, if_pos rfl, hn.ne', if_false, mem_Ioc]
      exact ⟨by linarith, h₂⟩
    obtain ⟨i,hi,his⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n a hmem)
    exact mem_iUnion.mpr ⟨⟨i,Finset.mem_range.mp hi⟩, hy, his⟩
  · intro i j hij
    have hle (i j : Fin n) (hij : i < j) : P i ∩ P j = ∅ := by
      have h : a (i.val+1) ≤ a j.val := by
        rcases lt_or_eq_of_le (show i.val+1 ≤ j.val from hij) with h | h
        · exact (has _ _ h j.isLt.le).le
        · rw [h]
      ext y
      simp only [P, mem_inter_iff, mem_preimage, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_,_,h1⟩,⟨_,h2,_⟩⟩
      exact (not_lt_of_ge (h1.trans h)) h2
    rcases lt_or_gt_of_ne hij with h | h
    · simp [hle i j h]
    · simp [inter_comm (P i) (P j), hle j i h]
  · intro i
    rw [← mapReal _ measurableSet_Ioc]
    have he : Iic (a (i.val+1)) \ Iic (a i.val) = Ioc (a i.val) (a (i.val+1)) := by
      ext t; simp only [mem_diff, mem_Iic, not_le, mem_Ioc]; exact and_comm
    rw [← he, measureReal_sdiff (Iic_subset_Iic.mpr (has _ _ (by omega) (by omega)).le)
      measurableSet_Iic]
    change F (a (i.val+1)) - F (a i.val) = m
    rw [ha _ (by omega), ha _ i.isLt.le, Nat.cast_add]
    push_cast
    ring

theorem total (C : Set E) (n : ℕ) (hk : IsCompact C) (P : Fin n → Set E)
    (h : IsDivision C n P) : ∑ i, (volume (P i)).toReal = (volume C).toReal := by
  have hsub (i : Fin n) : P i ⊆ C := h.2.1 ▸ subset_iUnion P i
  have hs : volume C = ∑ i, volume (P i) := by
    rw [← h.2.1, measure_iUnion₀ h.2.2 (fun i => (h.1 i).nullMeasurableSet volume), tsum_fintype]
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top_of_subset (hsub i) hk.measure_lt_top.ne), ← hs]

end OMA.P_mo_408968

open OMA.P_mo_408968

theorem OMA.solution : type_of% @OMA.S_mo_408968.main := by
  intro C n hn hc hk hp
  obtain ⟨P,hP,he⟩ := equal_division C n hn hc hk hp
  let m := (volume C).toReal / (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (n : ℝ) * m = (volume C).toReal := by dsimp [m]; field_simp
  have ident (R : Fin n → Set E) (hR : IsDivision C n R) :
      (∑ i, ((volume (R i)).toReal - m)^2) = (∑ i, Q (R i)) - n * m^2 := by
    simp only [Q]
    calc
      _ = ∑ i : Fin n, ((volume (R i)).toReal^2 - 2*m*(volume (R i)).toReal + m^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, total C n hk R hR]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← hnm]
        ring
  have opt : ∀ R : Fin n → Set E, IsDivision C n R →
      (1 / (n : ℝ)) * ∑ i, Q (P i) ≤ (1 / (n : ℝ)) * ∑ i, Q (R i) := by
    intro R hR
    have h := ident R hR
    have hnon : 0 ≤ ∑ i : Fin n, ((volume (R i)).toReal-m)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp' : ∑ i, Q (P i) = n * m^2 := by simp [Q, he, m, nsmul_eq_mul]
    rw [hp']
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨⟨P,hP,opt⟩, ?_⟩
  intro R hR hopt i j
  have h := hopt P hP
  have heq := le_antisymm h (opt R hR)
  have hs : ∑ i, Q (R i) = ∑ i, Q (P i) := mul_left_cancel₀ (by positivity : (1 / (n : ℝ)) ≠ 0) heq
  have hp' : ∑ i, Q (P i) = n * m^2 := by simp [Q, he, m, nsmul_eq_mul]
  have hz : ∑ i : Fin n, ((volume (R i)).toReal-m)^2 = 0 := by rw [ident R hR, hs, hp', sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((volume (R i)).toReal-m))).mp hz
  have hi := hall i (Finset.mem_univ i)
  have hj := hall j (Finset.mem_univ j)
  have hi' : (volume (R i)).toReal = m := by nlinarith
  have hj' : (volume (R j)).toReal = m := by nlinarith
  simp [Q, hi', hj']
