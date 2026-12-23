import OMAStatements.S_mo_117733
import Mathlib

namespace OMA.W288

open OMA.S_mo_117733

theorem sub1 : Subsingleton (Cohomology 1) := by
  refine ⟨fun a b => ?_⟩
  have key : ∀ x : Cohomology 1, x = 0 := by
    intro x
    refine groupCohomology.H1_induction_on x ?_
    intro f
    have hf : f = 0 := by
      ext g
      have h1 := groupCohomology.cocycles₁_map_mul_of_isTrivial f g g
      have hgg : g * g = 1 := by
        show Multiplicative.ofAdd (Multiplicative.toAdd g + Multiplicative.toAdd g) = 1
        rw [← two_nsmul]
        have : (2 : ℕ) • Multiplicative.toAdd g = 0 := by
          ext i; simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
          rw [two_nsmul]; exact ZModModule.add_self _
        rw [this]; rfl
      rw [hgg, groupCohomology.cocycles₁_map_one] at h1
      have h2 : (2 : ℝ) • (f g) = 0 := by rw [two_smul]; exact h1.symm
      rcases smul_eq_zero.mp h2 with h | h
      · norm_num at h
      · exact h
    rw [hf, map_zero]
  rw [key a, key b]

noncomputable def bm (m : ℕ) : Representations :=
  (ZMod.toCircle (N := 2)).toMonoidHom.comp
    (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom m))

theorem bm_apply (m : ℕ) (x : Source) :
    (bm m : Source → Circle) x = ZMod.toCircle (Multiplicative.toAdd x m) := rfl

theorem bm_ne (m : ℕ) : bm m ≠ 1 := by
  intro h
  have := congrArg (fun b : Representations => b (Multiplicative.ofAdd (Finsupp.single m 1))) h
  simp only [bm_apply, MonoidHom.one_apply] at this
  have h0 : ZMod.toCircle (N := 2) 0 = 1 := AddChar.map_zero_eq_one _
  rw [← h0] at this
  have := ZMod.injective_toCircle this
  simp at this

theorem tendsto_bm : Filter.Tendsto bm Filter.atTop (nhds 1) := by
  rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  intro x
  apply tendsto_const_nhds.congr'
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := (Multiplicative.toAdd x).support.bddAbove
  refine ⟨N + 1, fun m hm => ?_⟩
  have hx : Multiplicative.toAdd x m = 0 := by
    by_contra hc
    have := hN (Finsupp.mem_support_iff.mpr hc)
    omega
  simp only [Function.comp_apply, bm_apply, hx, MonoidHom.one_apply]
  exact (AddChar.map_zero_eq_one _).symm

theorem char_ne (m : ℕ) : character (bm m) ≠ character 1 := by
  intro h
  have h' := Quotient.exact h
  obtain ⟨g, hg⟩ := h'
  have : conjugate g (bm m) = bm m := by
    ext x; simp [conjugate, MulAut.conj_apply]
  exact bm_ne m (this.symm.trans hg)

theorem aux : type_of% @OMA.S_mo_117733.main := by
  refine ⟨?_, ?_⟩
  · intro P G _ _ a u x y z
    simp only [curvature]
    group
  · intro W hW h1 U K s hs
    obtain ⟨e⟩ := hs
    have hsub : Subsingleton (Quotient s) := by
      have := sub1
      have : Subsingleton {u : U // K u = 0} := by
        refine ⟨fun a b => ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact Subsingleton.elim _ _
      infer_instance
    have hopen : IsOpen (character ⁻¹' W) := hW.preimage continuous_quotient_mk'
    have hev : ∀ᶠ m in Filter.atTop, bm m ∈ character ⁻¹' W :=
      tendsto_bm (hopen.mem_nhds h1)
    obtain ⟨m, hm⟩ := hev.exists
    have := e.injective (Subsingleton.elim (e ⟨_, hm⟩) (e ⟨_, h1⟩))
    exact char_ne m (congrArg Subtype.val this)

end OMA.W288

theorem OMA.solution : type_of% @OMA.S_mo_117733.main := OMA.W288.aux
