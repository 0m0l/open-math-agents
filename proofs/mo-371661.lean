import OMAStatements.S_mo_371661
import Mathlib

open Filter Topology

theorem G6_exists_max {ι : Type*} (g : ι → ℝ) (hg : Tendsto g cofinite (𝓝 0)) (i0 : ι)
    (h0 : 0 < g i0) : ∃ m, ∀ t, g t ≤ g m := by
  have hfin : {t | g i0 ≤ g t}.Finite := by
    have h1 := hg.eventually (gt_mem_nhds h0)
    rw [Filter.eventually_cofinite] at h1
    exact h1.subset (fun t ht => not_lt.mpr ht)
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ g hfin ⟨i0, by show g i0 ≤ g i0; exact le_refl _⟩
  refine ⟨m, fun t => ?_⟩
  by_cases ht : g i0 ≤ g t
  · exact hmax t ht
  · exact (lt_of_not_ge ht).le.trans hm

open OMA.S_mo_371661 in
theorem OMA.solution : type_of% @OMA.S_mo_371661.main := by
  intro K _ _ n hn a x ⟨i0, hi0⟩ hx hsum
  set u : Index n → K := fun i => a i * ∏ j, x j ^ i j with hu
  have hprod : ∀ t : Index n, (∏ j, x j ^ t j) ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx j)
  have hune : ∀ t, a t ≠ 0 → u t ≠ 0 := fun t ht => mul_ne_zero ht (hprod t)
  have hua : ∀ t, u t ≠ 0 → a t ≠ 0 := fun t ht h => ht (by simp [hu, h])
  have htend : Tendsto (fun t => ‖u t‖) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsum.summable.tendsto_cofinite_zero
  obtain ⟨m, hm⟩ := G6_exists_max (fun t => ‖u t‖) htend i0 (norm_pos_iff.2 (hune i0 hi0))
  have hmpos : 0 < ‖u m‖ := lt_of_lt_of_le (norm_pos_iff.2 (hune i0 hi0)) (hm i0)
  have hk : ∃ k, k ≠ m ∧ ‖u k‖ = ‖u m‖ := by
    by_contra hk
    push_neg at hk
    have hlt : ∀ k, k ≠ m → ‖u k‖ < ‖u m‖ := fun k hkm => lt_of_le_of_ne (hm k) (hk k hkm)
    set v : Index n → K := Function.update u m 0 with hv
    have hvsum : HasSum v (-u m) := by simpa using hsum.update m 0
    have hC : ∃ C : ℝ, 0 ≤ C ∧ C < ‖u m‖ ∧ ∀ t, ‖v t‖ ≤ C := by
      by_cases hz : ∀ t, v t = 0
      · exact ⟨0, le_refl _, hmpos, fun t => by simp [hz t]⟩
      · push_neg at hz
        obtain ⟨t0, ht0⟩ := hz
        have htv : Tendsto (fun t => ‖v t‖) cofinite (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp hvsum.summable.tendsto_cofinite_zero
        obtain ⟨m2, hm2⟩ := G6_exists_max (fun t => ‖v t‖) htv t0 (norm_pos_iff.2 ht0)
        have hm2pos : 0 < ‖v m2‖ := lt_of_lt_of_le (norm_pos_iff.2 ht0) (hm2 t0)
        have hne : m2 ≠ m := by
          rintro rfl
          simp [hv] at hm2pos
        refine ⟨‖v m2‖, norm_nonneg _, ?_, hm2⟩
        rw [hv, Function.update_of_ne hne]
        exact hlt m2 hne
    obtain ⟨C, hC0, hCm, hCv⟩ := hC
    have h1 : ‖∑' t, v t‖ ≤ C := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC0 hCv
    rw [hvsum.tsum_eq, norm_neg] at h1
    linarith
  obtain ⟨k, hkm, hkeq⟩ := hk
  have hlev : ∀ t, a t ≠ 0 → level (height ∘ x) (liftPt a t) = -Real.log ‖u t‖ := by
    intro t ht
    have h1 : ‖u t‖ = ‖a t‖ * ∏ j, ‖x j‖ ^ t j := by
      simp [hu, norm_mul, norm_prod, norm_pow]
    have h2 : (∏ j, ‖x j‖ ^ t j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx j))
    rw [h1, Real.log_mul (norm_ne_zero_iff.2 ht) h2,
      Real.log_prod (fun j _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx j)))]
    simp only [level, liftPt, height, Function.comp, Real.log_pow]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hak : a k ≠ 0 := hua k (norm_pos_iff.1 (hkeq ▸ hmpos))
  have ham : a m ≠ 0 := hua m (norm_pos_iff.1 hmpos)
  refine ⟨m, k, hkm.symm, ham, hak, ?_, ?_⟩
  · rw [hlev m ham, hlev k hak, hkeq]
  · intro t ht
    rw [hlev m ham, hlev t ht]
    have := Real.log_le_log (norm_pos_iff.2 (hune t ht)) (hm t)
    linarith
