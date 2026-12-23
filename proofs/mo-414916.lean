import OMAStatements.S_mo_414916
import Mathlib
-- ID: mo-414916
-- UTC: 2026-12-22T21:32:10Z
-- Source: a84956e0af23e923b51509b7cd91536d870b4192
-- Model: GPT-6

open OMA.S_mo_414916

theorem OMA.solution : type_of% @OMA.S_mo_414916.main := by
  intro τ hτ
  let P : ℝ × ℝ → ℂ := fun p => p.1 + (p.2 : ℂ) * τ
  let K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hc : IsCompact (P '' K) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold P; fun_prop)
  have rep (z : ℂ) : ∃ w ∈ P '' K,
      (QuotientAddGroup.mk z : Torus τ) = QuotientAddGroup.mk w := by
    let y := z.im / τ.im
    let x := z.re - y * τ.re
    have hz : z = (x : ℂ) + (y : ℂ) * τ := by
      apply Complex.ext
      · simp [x]
      · simp [y, hτ.ne']
    refine ⟨_, ⟨(Int.fract x, Int.fract y),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
       ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩,
      QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
    have h1 : (1 : ℂ) ∈ lattice τ := AddSubgroup.subset_closure (by simp)
    have h2 : τ ∈ lattice τ := AddSubgroup.subset_closure (by simp)
    have he : z - P (Int.fract x, Int.fract y) = ⌊x⌋ • (1 : ℂ) + ⌊y⌋ • τ := by
      rw [hz]
      simp only [P, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast, zsmul_eq_mul]
      ring
    rw [he]
    exact (lattice τ).add_mem ((lattice τ).zsmul_mem h1 _) ((lattice τ).zsmul_mem h2 _)
  have constancy (f : Torus τ → ℂ) (hf : IsHol τ f) :
      ∃ c : ℂ, (fun z : ℂ => f (QuotientAddGroup.mk z)) = Function.const ℂ c := by
    unfold IsHol at hf
    apply hf.exists_eq_const_of_bounded
    apply (hc.image hf.continuous).isBounded.subset
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, he⟩ := rep z
    exact ⟨w, hw, congrArg f he.symm⟩
  constructor
  · refine ⟨fun _ => 0, differentiable_const _, ?_⟩
    intro g hg hg0
    obtain ⟨c, he⟩ := constancy g hg
    refine ⟨fun _ => 0, differentiable_const _, ?_⟩
    funext u
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective u
    have h0 := congrFun he 0
    simp only [QuotientAddGroup.mk_zero, hg0, Function.const_apply] at h0
    simpa [← h0] using congrFun he z
  · rintro ⟨F, hF, _, hd⟩
    obtain ⟨c, he⟩ := constancy F hF
    apply hd
    rw [he]
    exact deriv_const _ _
