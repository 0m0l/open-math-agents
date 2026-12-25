import OMAStatements.S_mo_302660
import Mathlib

open OMA.S_mo_302660

private lemma extract_cycle {g : ℕ} (v l : Fin g → ℝ) (r : ℕ → ℝ) (C : ℝ)
    (hvpos : ∀ j, 0 < v j) (hvanti : StrictAnti v) (hr : ∀ n, |r n| ≤ C) (k : Fin g) :
    Filter.Tendsto (fun n : ℕ =>
      (((∑ j : Fin g, (n : ℝ) ^ (v j) * l j) + r n) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j) / (n : ℝ) ^ (v k))
      Filter.atTop (nhds (l k)) := by
  have hgt_tend : ∀ j : Fin g, k < j →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (v j) * l j / (n : ℝ) ^ (v k)) Filter.atTop (nhds 0) :=
    fun j hkj => by
      have hdiff : 0 < v k - v j := sub_pos.mpr (hvanti hkj)
      have hpow0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (v k - v j))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop)
      have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (v k - v j))⁻¹ * l j) Filter.atTop (nhds 0) := by
        simpa using hpow0.mul_const (l j)
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.rpow_neg hnp.le, neg_sub, Real.rpow_sub hnp, div_eq_mul_inv]
      ring
  have hr_tend : Filter.Tendsto (fun n : ℕ => r n / (n : ℝ) ^ (v k)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => C / (n : ℝ) ^ (v k)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (v k))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (hvpos k)).comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h0.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hinv.neg) hinv ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) ^ (v k) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      have := (abs_le.mp (hr n)).1
      rw [show -(C / (n : ℝ) ^ (v k)) = -C / (n : ℝ) ^ (v k) by ring]
      exact div_le_div_of_nonneg_right this hnp.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) ^ (v k) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      exact div_le_div_of_nonneg_right (abs_le.mp (hr n)).2 hnp.le
  have hsum_gt : Filter.Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin g => k < j), (n : ℝ) ^ (v j) * l j / (n : ℝ) ^ (v k))
      Filter.atTop (nhds 0) := by
    have h := tendsto_finsetSum (Finset.univ.filter (fun j : Fin g => k < j))
      fun j hj => hgt_tend j (Finset.mem_filter.mp hj).2
    simpa using h
  have hlim := (hsum_gt.const_add (l k)).add hr_tend
  rw [add_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) ^ (v k) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hsplit : (∑ j : Fin g, (n : ℝ) ^ (v j) * l j) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j =
      (n : ℝ) ^ (v k) * l k +
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => k < j), (n : ℝ) ^ (v j) * l j := by
    have hpart : (∑ j : Fin g, (n : ℝ) ^ (v j) * l j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin g => j = k), (n : ℝ) ^ (v j) * l j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin g => k < j), (n : ℝ) ^ (v j) * l j) := by
      have hu : Finset.univ =
          (Finset.univ.filter (fun j : Fin g => j < k) ∪ Finset.univ.filter (fun j : Fin g => j = k)) ∪
          Finset.univ.filter (fun j : Fin g => k < j) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j k with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hd1 : Disjoint (Finset.univ.filter (fun j : Fin g => j < k))
          (Finset.univ.filter (fun j : Fin g => j = k)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.ne h2
      have hd2 : Disjoint (Finset.univ.filter (fun j : Fin g => j < k) ∪
          Finset.univ.filter (fun j : Fin g => j = k))
          (Finset.univ.filter (fun j : Fin g => k < j)) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 => by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          rcases hj1 with h | h <;> omega
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have heq_k : (∑ j ∈ Finset.univ.filter (fun j : Fin g => j = k), (n : ℝ) ^ (v j) * l j) =
        (n : ℝ) ^ (v k) * l k := by
      have hf : Finset.univ.filter (fun j : Fin g => j = k) = {k} := by
        ext j; simp
      rw [hf, Finset.sum_singleton]
    rw [hpart, heq_k]; ring
  rw [show (∑ j : Fin g, (n : ℝ) ^ (v j) * l j) + r n -
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j =
      ((∑ j : Fin g, (n : ℝ) ^ (v j) * l j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j) + r n by ring,
    hsplit, add_div, add_div, mul_div_cancel_left₀ _ hnp.ne', Finset.sum_div]

private lemma sympInt_nondeg (g : ℕ) (u : Fin (2 * g) → ℝ)
    (h : ∀ w, sympInt g u w = 0) : u = 0 := by
  ext k; have hk : k.val < 2 * g := k.isLt
  let i : Fin g := ⟨k.val / 2, by omega⟩
  by_cases hev : k.val % 2 = 0
  · let e1 : Fin (2 * g) := ⟨2 * i.val + 1, by omega⟩
    let v1 : Fin (2 * g) → ℝ := Pi.single e1 1
    have hval := h v1; unfold sympInt at hval; simp only [LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hsum : (∑ j : Fin g, (u ⟨2 * j.val, by omega⟩ * v1 ⟨2 * j.val + 1, by omega⟩ -
        u ⟨2 * j.val + 1, by omega⟩ * v1 ⟨2 * j.val, by omega⟩)) = u ⟨2 * i.val, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [v1, e1, Fin.ext_iff]
      · intro j _ hji
        have h2 : (2 * j.val : ℕ) ≠ 2 * i.val + 1 := by omega
        simp [v1, e1, Fin.ext_iff, h2, show j.val ≠ i.val from fun hj => hji (Fin.ext hj)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hval
    rwa [show (⟨2 * i.val, by omega⟩ : Fin (2 * g)) = k by ext; dsimp [i]; omega] at hval
  · let e0 : Fin (2 * g) := ⟨2 * i.val, by omega⟩
    let v0 : Fin (2 * g) → ℝ := Pi.single e0 1
    have hval := h v0; unfold sympInt at hval; simp only [LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hsum : (∑ j : Fin g, (u ⟨2 * j.val, by omega⟩ * v0 ⟨2 * j.val + 1, by omega⟩ -
        u ⟨2 * j.val + 1, by omega⟩ * v0 ⟨2 * j.val, by omega⟩)) = -u ⟨2 * i.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [v0, e0, Fin.ext_iff]
      · intro j _ hji
        have h1 : (2 * j.val + 1 : ℕ) ≠ 2 * i.val := by omega
        have h2 : (2 * j.val : ℕ) ≠ 2 * i.val := by intro h; exact hji (by ext; omega)
        simp [v0, e0, Fin.ext_iff, h1, h2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hval
    rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * g)) = k by ext; dsimp [i]; omega] at hval
    exact neg_eq_zero.mp hval

theorem OMA.solution : type_of% @OMA.S_mo_302660.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Asymptotic extraction of every l_k
    intro g v l r C hvpos hvanti hr
    dsimp only; intro k
    exact extract_cycle v l r C hvpos hvanti hr k
  · -- (2) Uniqueness of flag vectors by strong induction on k.val
    intro g v l l' r r' C hvpos hvanti hrr heq
    have huniq : ∀ (m : ℕ), ∀ (k : Fin g), k.val = m → l k = l' k := by
      intro m
      induction m using Nat.strongRecOn with
      | _ m ih =>
        intro k hk
        have hprev : ∀ j ∈ Finset.univ.filter (fun j : Fin g => j < k), l j = l' j :=
          fun j hj => ih j.val (by rw [← hk]; exact (Finset.mem_filter.mp hj).2) j rfl
        have h1 := extract_cycle v l r C hvpos hvanti (fun n => (hrr n).1) k
        have h2 := extract_cycle v l' r' C hvpos hvanti (fun n => (hrr n).2) k
        have hfn : (fun n : ℕ =>
            (((∑ j : Fin g, (n : ℝ) ^ (v j) * l j) + r n) -
              ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j) / (n : ℝ) ^ (v k)) =
            fun n : ℕ =>
            (((∑ j : Fin g, (n : ℝ) ^ (v j) * l' j) + r' n) -
              ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l' j) / (n : ℝ) ^ (v k) :=
          funext fun n => by
            rw [heq n]
            congr 2; exact Finset.sum_congr rfl fun j hj => by rw [hprev j hj]
        rw [hfn] at h1
        exact tendsto_nhds_unique h1 h2
    funext k; exact huniq k.val k rfl
  · -- (3) Lagrangian span in H₁(Σ_g, ℝ)
    intro g l hli hiso
    dsimp only
    let L : Submodule ℝ (Fin (2 * g) → ℝ) := Submodule.span ℝ (Set.range l)
    have hfr : Module.finrank ℝ L = g := by
      have := finrank_span_eq_card hli
      rwa [Fintype.card_fin] at this
    have hle : L ≤ intOrth g L := by
      intro u hu
      refine LinearMap.ext fun w => ?_
      change sympInt g u w.1 = 0
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rcases w with ⟨w, hw⟩
        change sympInt g (l i) w = 0
        induction hw using Submodule.span_induction with
        | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hiso i j
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul c a _ ha => rw [map_smul, ha, smul_zero]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
    let φ : (Fin (2 * g) → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin (2 * g) → ℝ) := sympInt g
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu; exact sympInt_nondeg g u fun w => congr_arg (fun f => f w) hu
    have hφ_bij : Function.Bijective φ :=
      ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hφ_inj⟩
    let res : Module.Dual ℝ (Fin (2 * g) → ℝ) →ₗ[ℝ] Module.Dual ℝ L := L.subtype.dualMap
    have hres_surj : Function.Surjective res := fun f => by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
      let eqT : (L × C) ≃ₗ[ℝ] (Fin (2 * g) → ℝ) := Submodule.prodEquivOfIsCompl L C hC
      refine ⟨(f.coprod 0).comp eqT.symm.toLinearMap, LinearMap.ext fun u => ?_⟩
      have hs : eqT.symm u.1 = (u, 0) := eqT.symm_apply_eq.mpr (by simp [eqT])
      simp [res, hs]
    let ψ : (Fin (2 * g) → ℝ) →ₗ[ℝ] Module.Dual ℝ L :=
      ((sympInt g).flip.comp L.subtype).flip
    have hψ_surj : Function.Surjective ψ := by
      have : ψ = res.comp φ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      rw [this]; exact hres_surj.comp hφ_bij.2
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at hrn
    have hrn' : Module.finrank ℝ L + Module.finrank ℝ (intOrth g L) = 2 * g := hrn
    exact ⟨hfr, hle, Submodule.eq_of_le_of_finrank_eq hle (by dsimp only [L] at hfr hrn' ⊢; omega)⟩
