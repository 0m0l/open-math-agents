import OMAStatements.S_mo_291980
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291980.main := by
  constructor
  · let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := fun p => (p.1, p.2 + |p.1|)
        invFun := fun p => (p.1, p.2 - |p.1|)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨H, ?_⟩
    ext q
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      show p.2 + |p.1| = |p.1|
      rw [hp, zero_add]
    · intro hq
      refine ⟨(q.1, 0), rfl, ?_⟩
      show ((q.1, 0 + |q.1|) : ℝ × ℝ) = q
      rw [zero_add, ← hq]
  · rintro ⟨h, hs, hs', himg⟩
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ h '' {p : ℝ × ℝ | p.2 = 0} := by
      rw [himg]; simp
    obtain ⟨p, hp, hp0⟩ := h0
    simp only [Set.mem_setOf_eq] at hp
    have hmem : ∀ t : ℝ, (h (t, 0)).2 = |(h (t, 0)).1| := by
      intro t
      have : h (t, 0) ∈ h '' {p : ℝ × ℝ | p.2 = 0} := ⟨(t, 0), rfl, rfl⟩
      rw [himg] at this
      exact this
    set t0 := p.1
    have hpt : p = (t0, 0) := Prod.ext rfl hp
    have hD := ((hs.differentiable (by simp)) p).hasFDerivAt
    have hD' := ((hs'.differentiable (by simp)) (h p)).hasFDerivAt
    set D := fderiv ℝ h p
    set D' := fderiv ℝ h.symm (h p)
    have hcomp : HasFDerivAt (h.symm ∘ h) (D'.comp D) p := hD'.comp p hD
    have hid : h.symm ∘ h = id := funext (fun x => h.symm_apply_apply x)
    rw [hid] at hcomp
    have huniq := hcomp.unique (hasFDerivAt_id p)
    have hL : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t0 :=
      (hasDerivAt_id t0).prodMk (hasDerivAt_const t0 0)
    have hD2 : HasFDerivAt h D ((t0, 0) : ℝ × ℝ) := by rw [← hpt]; exact hD
    have hγ := hD2.comp_hasDerivAt t0 hL
    have hγ1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t0 hγ
    have hγ2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t0 hγ
    have hv1 : (h (t0, 0)).1 = 0 := by rw [← hpt, hp0]
    have hv2 : (h (t0, 0)).2 = 0 := by rw [← hpt, hp0]
    have m1 : IsLocalMin (fun t : ℝ => (h (t, 0)).2 - (h (t, 0)).1) t0 := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      simp only [hv1, hv2, sub_zero]
      rw [hmem t]; linarith [le_abs_self (h (t, 0)).1]
    have m2 : IsLocalMin (fun t : ℝ => (h (t, 0)).2 + (h (t, 0)).1) t0 := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      simp only [hv1, hv2, add_zero]
      rw [hmem t]; linarith [neg_abs_le (h (t, 0)).1]
    have z1 := m1.hasDerivAt_eq_zero (hγ2.sub hγ1)
    have z2 := m2.hasDerivAt_eq_zero (hγ2.add hγ1)
    have hz : D ((1, 0) : ℝ × ℝ) = 0 := by
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at z1 z2
      apply Prod.ext
      · simp only [Prod.fst_zero]; linarith
      · simp only [Prod.snd_zero]; linarith
    have : D'.comp D ((1, 0) : ℝ × ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ) ((1, 0) : ℝ × ℝ) := by
      rw [huniq]
    rw [ContinuousLinearMap.comp_apply, hz, map_zero, ContinuousLinearMap.id_apply] at this
    have := congrArg Prod.fst this
    simp at this
