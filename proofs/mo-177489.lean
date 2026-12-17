import OMAStatements.S_mo_177489
import Mathlib

open CategoryTheory OMA.S_mo_177489
open scoped InnerProductSpace ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_177489.main := by
  set H := lp (fun _ : ℕ => ℂ) 2 with hH
  set b : ℕ → H := fun i => lp.single 2 i (1:ℂ) with hb
  have bn : ∀ i, ‖b i‖ = 1 := by
    intro i
    simp only [hb]
    rw [lp.norm_single (by norm_num)]
    simp
  have b0 : ⟪b 0, b 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, bn]
    simp
  have bo : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℂ = 0 := by
    intro i j h
    simp only [hb]
    rw [lp.inner_single_left, lp.single_apply_ne, inner_zero_right]
    exact h
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    fun x y => (innerSL ℂ y).smulRight x, fun x y z => rfl, ?_, ?_, ?_⟩
  · intro T h
    ext1 x
    have := congrArg (fun S : H →L[ℂ] H => S (b 0)) (h x (b 0))
    change T (⟪b 0, b 0⟫_ℂ • x) = 0 at this
    rw [b0, one_smul] at this
    simpa using this
  · intro c h
    have := h (b 0) (b 0)
    rwa [b0, mul_one] at this
  · rintro ⟨F⟩
    have allP : ∀ Y : ModuleCat.{0} (H →L[ℂ] H), Projective Y := by
      intro Y
      have : Projective (F.inverse.obj Y) := by
        have : Module.Projective ℂ (F.inverse.obj Y) := inferInstance
        exact (IsProjective.iff_projective (R := ℂ) (F.inverse.obj Y)).mp this
      have h2 : Projective (F.functor.obj (F.inverse.obj Y)) :=
        (F.map_projective_iff _).mpr this
      exact Projective.of_iso (F.counitIso.app Y) h2
    let I : Submodule (H →L[ℂ] H) (H →L[ℂ] H) :=
      { carrier := {T | ∃ N : ℕ, ∀ n, N ≤ n → T (b n) = 0}
        add_mem' := by
          rintro S T ⟨N, hN⟩ ⟨M, hM⟩
          refine ⟨max N M, fun n hn => ?_⟩
          rw [add_apply, hN n (le_trans (le_max_left _ _) hn),
            hM n (le_trans (le_max_right _ _) hn), add_zero]
        zero_mem' := ⟨0, fun _ _ => rfl⟩
        smul_mem' := by
          rintro S T ⟨N, hN⟩
          refine ⟨N, fun n hn => ?_⟩
          show S (T (b n)) = 0
          rw [hN n hn, map_zero] }
    have proj : Module.Projective (H →L[ℂ] H) ((H →L[ℂ] H) ⧸ I) :=
      (IsProjective.iff_projective (R := H →L[ℂ] H) ((H →L[ℂ] H) ⧸ I)).mpr
        (allP (ModuleCat.of (H →L[ℂ] H) ((H →L[ℂ] H) ⧸ I)))
    obtain ⟨s, hs⟩ := Module.projective_lifting_property I.mkQ LinearMap.id
      (Submodule.mkQ_surjective I)
    set u : H →L[ℂ] H := s (I.mkQ 1) with hu
    have mk1 : I.mkQ u = I.mkQ 1 := by
      have := LinearMap.congr_fun hs (I.mkQ 1)
      exact this
    have eI : 1 - u ∈ I := by
      have : I.mkQ (1 - u) = 0 := by rw [map_sub, mk1, sub_self]
      exact (Submodule.Quotient.mk_eq_zero I).mp this
    have key : ∀ T ∈ I, T * u = 0 := by
      intro T hT
      have h0 : T • I.mkQ (1 : H →L[ℂ] H) = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact (Submodule.Quotient.mk_eq_zero I).mpr hT
      have := congrArg s h0
      rwa [map_smul, map_zero, ← hu] at this
    obtain ⟨N, hN⟩ := eI
    set T : H →L[ℂ] H := (innerSL ℂ (b N)).smulRight (b N) with hT
    have TI : T ∈ I := by
      refine ⟨N+1, fun n hn => ?_⟩
      show ⟪b N, b n⟫_ℂ • b N = 0
      rw [bo N n (by omega), zero_smul]
    have h1 := congrArg (fun S : H →L[ℂ] H => S (b N)) (key T TI)
    change T (u (b N)) = 0 at h1
    have h2 := hN N le_rfl
    rw [sub_apply, sub_eq_zero] at h2
    change b N = u (b N) at h2
    rw [← h2] at h1
    change ⟪b N, b N⟫_ℂ • b N = 0 at h1
    rw [inner_self_eq_norm_sq_to_K, bn] at h1
    have : b N = 0 := by simpa using h1
    have := bn N
    rw [‹b N = 0›, norm_zero] at this
    norm_num at this
