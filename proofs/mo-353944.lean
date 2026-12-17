import OMAStatements.S_mo_353944
import Mathlib

namespace OMA.P353944

open Cardinal Ordinal

def natPt (n : ℕ) : Set.Iio (ω₁ : Ordinal.{0}) :=
  ⟨(n : Ordinal), (Ordinal.nat_lt_omega0 n).trans omega0_lt_omega_one⟩

theorem natPt_inj : Function.Injective natPt := by
  intro a b h
  have := congrArg Subtype.val h
  simpa [natPt] using this

/-- A mod-finite increasing chain of functions `ω₁ → ω₁` has length at most the continuum:
restricting to the first `ω` coordinates is injective. -/
theorem key (o : Ordinal.{0})
    (f : Set.Iio o → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}))
    (hf : ∀ α β : Set.Iio o, α < β → {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) :
    Ordinal.card o ≤ (Cardinal.continuum.{0} : Cardinal.{0}) := by
  let g : Set.Iio o → (ℕ → Set.Iio (ω₁ : Ordinal.{0})) := fun α n => f α (natPt n)
  have hlt : ∀ α β : Set.Iio o, α < β → g α ≠ g β := by
    intro α β hab h
    apply Set.infinite_range_of_injective natPt_inj
    refine (hf α β hab).subset ?_
    rintro _ ⟨n, rfl⟩
    have := congrFun h n
    show f β (natPt n) ≤ f α (natPt n)
    rw [show f β (natPt n) = f α (natPt n) from this.symm]
  have hg : Function.Injective g := by
    intro α β h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hab
    · exact hlt α β hab h
    · exact hlt β α hab h.symm
  have h1 := Cardinal.mk_le_of_injective hg
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_arrow, Cardinal.mk_Iio_ordinal, card_omega,
    Cardinal.mk_nat] at h1
  have h2 : (ℵ_ 1 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) ≤ Cardinal.continuum.{0} := by
    calc (ℵ_ 1 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) ≤ Cardinal.continuum.{0} ^ (ℵ₀ : Cardinal.{0}) :=
          power_le_power_right aleph_one_le_continuum
      _ = Cardinal.continuum.{0} := continuum_power_aleph0
  have h3 : Cardinal.lift.{1} (Ordinal.card o) ≤ Cardinal.lift.{1} Cardinal.continuum.{0} := by
    refine h1.trans ?_
    rw [Cardinal.lift_uzero, ← Cardinal.lift_power]
    exact Cardinal.lift_le.mpr h2
  exact lift_le.mp h3

end OMA.P353944

open Cardinal Ordinal OMA.P353944 in
theorem OMA.solution : type_of% @OMA.S_mo_353944.main := by
  refine ⟨fun κ f hf => ?_, fun f hf => ?_⟩
  · have := key κ.ord f hf
    rwa [card_ord] at this
  · have := key (ω_ 2) f hf
    rw [card_omega] at this
    intro hc
    rw [hc] at this
    exact absurd this (not_le.mpr (aleph_lt_aleph.mpr (by norm_num)))
