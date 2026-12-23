import OMAStatements.S_mo_49317
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.GroupTheory.Subgroup.Centralizer

open OMA.S_mo_49317

-- A negative quadratic twist changes conjugation by the automorphism [-1]
-- under the polarized complex isomorphism from the second elliptic factor.
theorem OMA.solution : type_of% @OMA.S_mo_49317.main := by
  have untwistedMem : untwisted ∈ diagonal.range := ⟨reflection, rfl⟩
  have signNormalizer : sign ∈ diagonalNormalizer := by
    apply Subgroup.centralizer_le_normalizer
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨b, rfl⟩
    apply LinearEquiv.ext
    intro v
    simp [diagonal, sign, LinearEquiv.prodCongr_apply]
  have twistedNotMem : twisted ∉ diagonal.range := by
    rintro ⟨a, ha⟩
    let e : W := (1, 0)
    have h1 := congrArg (fun b : V ≃ₗ[ℂ] V => (b (e, e)).1) ha
    have h2 := congrArg (fun b : V ≃ₗ[ℂ] V => (b (e, e)).2) ha
    have impossible := congrArg Prod.fst (h1.symm.trans h2)
    simp [diagonal, untwisted, twisted, sign, reflection, e, LinearEquiv.prodCongr_apply] at impossible
    norm_num at impossible
  refine ⟨diagonal.range.le_normalizer untwistedMem,
    diagonalNormalizer.mul_mem (diagonal.range.le_normalizer untwistedMem) signNormalizer,
    ?_, ?_, ?_, ?_⟩
  · apply LinearEquiv.ext
    intro v
    simp [untwisted, diagonal, reflection, LinearEquiv.prodCongr_apply]
  · apply LinearEquiv.ext
    intro v
    simp [twisted, untwisted, diagonal, sign, reflection, LinearEquiv.prodCongr_apply]
  · intro v w
    constructor <;>
      simp [polarization, untwisted, twisted, diagonal, reflection, sign,
        LinearEquiv.prodCongr_apply] <;> ring
  · intro a ha eq
    exact twistedNotMem (eq ▸ ((Subgroup.mem_normalizer_iff.mp ha untwisted).mp untwistedMem))
