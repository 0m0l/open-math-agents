import OMAStatements.S_mo_353484

open OMA.S_mo_353484
open Set Metric

namespace OMA.P_mo_353484

theorem curve : ∃ g : C(ℝ, ℝ × ℝ),
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ g '' Icc 0 1 := by
  obtain ⟨u, hu, hsu⟩ :=
    exists_nat_bool_continuous_surjective_of_compact (unitInterval × unitInterval)
  let k : C(cantorSet, ℝ × ℝ) :=
    ⟨fun x => ((u (cantorSetHomeomorphNatToBool x)).1.val,
      (u (cantorSetHomeomorphNatToBool x)).2.val),
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp
        (hu.comp cantorSetHomeomorphNatToBool.continuous)⟩
  obtain ⟨g, hg⟩ := k.exists_restrict_eq isClosed_cantorSet
  refine ⟨g, ?_⟩
  intro p hp
  obtain ⟨b, hb⟩ := hsu (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  let x := cantorSetHomeomorphNatToBool.symm b
  refine ⟨x.val, cantorSet_subset_unitInterval x.property, ?_⟩
  have he : g x.val = k x := congrArg (fun q : C(cantorSet, ℝ × ℝ) => q x) hg
  rw [he]
  change ((u (cantorSetHomeomorphNatToBool x)).1.val,
    (u (cantorSetHomeomorphNatToBool x)).2.val) = p
  simp [x, hb]

theorem lift_height (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ e : unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Function.Injective e ∧ ∀ y, ((e y).val) 0 = t / 2 := by
  let v (y : unitInterval) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![t / 2, y.val / 2, Real.sqrt (1 - (t / 2)^2 - (y.val / 2)^2)]
  have hv (y : unitInterval) : v y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    have hy := y.property
    have hsq : 0 ≤ 1 - (t / 2)^2 - (y.val / 2)^2 := by
      have h1 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      have h2 := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
      nlinarith [ht.2, hy.2]
    have hh : ‖v y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (t / 2)^2 + (y.val / 2)^2 +
        (Real.sqrt (1 - (t / 2)^2 - (y.val / 2)^2))^2 = 1
      rw [Real.sq_sqrt hsq]
      ring
    apply mem_sphere_zero_iff_norm.mpr
    nlinarith [norm_nonneg (v y)]
  let e (y : unitInterval) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨v y, hv y⟩
  refine ⟨e, ?_, fun y => rfl⟩
  intro a b hab
  have h := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.val 1) hab
  change a.val / 2 = b.val / 2 at h
  exact Subtype.ext (by linarith)

end OMA.P_mo_353484

open OMA.P_mo_353484

theorem OMA.solution : type_of% @OMA.S_mo_353484.main := by
  obtain ⟨g, hg⟩ := curve
  let X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let h : X → ℝ := fun x => max 0 (min 1 (2 * x.val 0))
  have hh : Continuous h := by
    dsimp [h]
    fun_prop
  have hr (x : X) : h x ∈ Icc (0 : ℝ) 1 := by
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ e : unitInterval → X, Function.Injective e ∧ ∀ y, h (e y) = t := by
    obtain ⟨e, hi, heq⟩ := lift_height t ht
    refine ⟨e, hi, fun y => ?_⟩
    change max 0 (min 1 (2 * (e y).val 0)) = t
    rw [heq, show 2 * (t / 2) = t by ring, min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨g ∘ h, g.continuous.comp hh, ?_, ?_⟩
  · have hs : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ range (g ∘ h) := by
      intro p hp
      obtain ⟨t, ht, hgt⟩ := hg hp
      obtain ⟨e, _, het⟩ := he t ht
      refine ⟨e ⟨0, by norm_num⟩, ?_⟩
      simp [Function.comp_def, het, hgt]
    apply Nonempty.mono (interior_mono hs)
    simp only [interior_prod_eq, interior_Icc]
    exact ⟨(1/2, 1/2), by norm_num⟩
  · intro n hn
    have hempty : {p : ℝ × ℝ | ((g ∘ h) ⁻¹' {p}).encard = n} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      change ((g ∘ h) ⁻¹' {p}).encard = n at hp
      have hpos : 0 < ((g ∘ h) ⁻¹' {p}).encard := by exact hp ▸ (by exact_mod_cast hn)
      obtain ⟨x, hx⟩ := encard_pos.mp hpos
      have hx' : g (h x) = p := hx
      obtain ⟨e, hi, het⟩ := he (h x) (hr x)
      letI : Infinite unitInterval := Icc.infinite (by norm_num : (0 : ℝ) < 1)
      have hinf : ((g ∘ h) ⁻¹' {p}).Infinite := by
        apply (infinite_range_of_injective hi).mono
        rintro _ ⟨y, rfl⟩
        change g (h (e y)) = p
        rw [het, hx']
      rw [hinf.encard_eq] at hp
      exact (by simp : (⊤ : ℕ∞) ≠ (n : ℕ∞)) hp
    rw [hempty, interior_empty]
