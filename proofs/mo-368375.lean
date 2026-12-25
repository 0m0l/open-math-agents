import OMAStatements.S_mo_368375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368375.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G Q _ _ N _ ρ
    constructor
    · rintro ⟨ψ, hinj, hcomp⟩
      ext g
      rw [MonoidHom.mem_ker, ← hcomp, MonoidHom.comp_apply,
        show (1 : Q) = ψ 1 by rw [map_one], hinj.eq_iff, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
    · intro hker
      let ψ : (G ⧸ N) →* Q := QuotientGroup.lift N ρ (hker.symm.le)
      refine ⟨ψ, ?_, by ext g; rfl⟩
      rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N q
      rw [← hg] at hq ⊢
      change ρ g = 1 at hq
      exact (QuotientGroup.eq_one_iff g).mpr (hker ▸ hq)
  · intro G Q₁ Q₂ _ _ _ ρ₁ ρ₂ hker
    exact ⟨(QuotientGroup.quotientKerEquivRange ρ₁).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivRange ρ₂))⟩
  · intro m h hh
    have hm : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    constructor
    · rw [Finset.sum_eq_single m]
      · intro i _ hi; simp [hh i hi]
      · intro h'; exact absurd hm h'
    · rw [Finset.sum_eq_single m]
      · simp
      · intro i _ hi; simp [hh i hi]
      · intro h'; exact absurd hm h'
