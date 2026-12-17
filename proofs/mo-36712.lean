import OMAStatements.S_mo_36712
import Mathlib

open OMA.S_mo_36712 Set

private theorem extendChar {B C : Type} [CommGroup B] [CommGroup C]
    (i : B →* C) (hi : Function.Injective i) (g : B →* Roots) :
    ∃ h : C →* Roots, h.comp i = g := by
  classical
  let _ : DivisibleBy (Additive Roots) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn x
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x.toMul : Roots) : AlgebraicClosure ℚ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      intro he
      simpa [he, zero_pow hn] using hz.trans_ne x.toMul.ne_zero
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    exact Units.ext hz)
  let _ : DivisibleBy (Additive Roots) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Roots)).extension_property_addMonoidHom i.toAdditive hi g.toAdditive
  exact ⟨MonoidHom.toAdditive.symm h, MonoidHom.ext fun b => DFunLike.congr_fun hh (Additive.ofMul b)⟩

theorem OMA.solution : type_of% @OMA.S_mo_36712.main := by
  classical
  intro A _ _ _ _ _ _ c hc _ χ hχ
  constructor
  · rintro ⟨ψ, _, hψ⟩ a ha
    simp [hψ a, ha]
  intro hfixed
  let δ : A →* A := c.toMonoidHom / MonoidHom.id A
  have cont : Continuous δ := hc.div' continuous_id
  let bad := δ '' (χ.ker : Set A)ᶜ
  have hclosed : IsClosed bad := (hχ.isClosed_compl.isCompact.image cont).isClosed
  have none : (1 : A) ∈ badᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx (hfixed x (div_eq_one.mp he))
  obtain ⟨V, hV, hv, hsub⟩ := compact_exists_isClopen_in_isOpen hclosed.isOpen_compl none
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hV hv
  let q := QuotientGroup.mk' U.toSubgroup
  let f := q.comp δ
  have hker : f.ker ≤ χ.ker := by
    intro x hx
    by_contra hn
    have hxU : δ x ∈ U := (QuotientGroup.eq_one_iff _).mp hx
    exact hsub (hU hxU) ⟨x, hn, rfl⟩
  let g := QuotientGroup.lift f.ker χ hker
  obtain ⟨ψ, hψ⟩ := extendChar (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f) g
  refine ⟨ψ.comp q, Subgroup.isOpen_mono (H₁ := U.toSubgroup) ?_ U.isOpen, ?_⟩
  · intro x hx
    change ψ (q x) = 1
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  · intro x
    have h := DFunLike.congr_fun hψ (QuotientGroup.mk x)
    change ψ (q (c x / x)) = χ x at h
    simpa only [map_div, MonoidHom.comp_apply] using h.symm

