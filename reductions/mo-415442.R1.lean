import OMAStatements.S_mo_415442

namespace OMA.R_mo_415442_R1

open OMA.S_mo_415442

/-- Two extra strands allow an entire braid group to embed in the derived subgroup. -/
def H1 : Prop :=
  ∀ k n : ℕ, k + 2 ≤ n →
    ∃ f : BraidGroup k →* commutator (BraidGroup n), Function.Injective f

/-- One derived subgroup obstructs integral linearity in all dimensions. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ m : ℕ,
    ¬ ∃ f : commutator (BraidGroup k) →* IntegralGL m, Function.Injective f

theorem main : H1 → H2 → type_of% @OMA.S_mo_415442.main := by
  intro embed
  rintro ⟨k, obstruction⟩
  refine ⟨k + 2, ?_⟩
  rintro n hkn m ⟨ρ, hρ⟩
  obtain ⟨f, hf⟩ := embed k n hkn
  let g := (commutator (BraidGroup n)).subtype.comp f
  have hg : Function.Injective g := Subtype.val_injective.comp hf
  exact obstruction m ⟨(ρ.comp g).comp (commutator (BraidGroup k)).subtype,
    (hρ.comp hg).comp Subtype.val_injective⟩

end OMA.R_mo_415442_R1
