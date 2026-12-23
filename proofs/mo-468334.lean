import OMAStatements.S_mo_468334

/-!
# A pseudomonic and pseudoepic functor that is not an equivalence

This formalizes the Cauchy-completion counterexample from MathOverflow 468334.
The Karoubi envelope embedding is fully faithful and pseudoepic but fails
essential surjectivity because the zero idempotent does not split in the source.

Prior submissions: #182153 and #193211 (already merged).
-/

open CategoryTheory CategoryTheory.Idempotents OMA.S_mo_468334

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468334.main) := by
  intro h
  let M := ULift ℕ
  let C := ULift (SingleObj M)
  letI : Category C := uliftCategory _
  let F := toKaroubi C
  have hF : F.IsEquivalence := h C (Karoubi C) F
    (by
      intro X _ φ ψ
      let e := (fullyFaithfulToKaroubi C).whiskeringRight X
      exact ⟨fun _ _ h => e.map_injective h,
        fun β => ⟨e.preimageIso β, Iso.ext (e.map_preimage β.hom).symm⟩⟩)
    (by
      intro X _ φ ψ
      let e := whiskeringLeftObjToKaroubiFullyFaithful (C := C) (D := X)
      exact ⟨fun _ _ h => e.map_injective h,
        fun β => ⟨e.preimageIso β, Iso.ext (e.map_preimage β.hom).symm⟩⟩)
  letI := hF
  let Z : Karoubi C := ⟨⟨SingleObj.star _⟩, (0 : M), by
    change (0 : M) * 0 = 0
    exact zero_mul _⟩
  let e := F.objObjPreimageIso Z
  have hz : ULift.down (α := ℕ) e.hom.f = 0 := by
    have hc := congrArg (fun f : M => f.down) e.hom.comm
    change ((0 : ℕ) * ULift.down e.hom.f) * 1 = ULift.down e.hom.f at hc
    simpa using hc.symm
  have hc := congrArg (fun f : M => f.down)
    (congrArg Karoubi.Hom.f e.hom_inv_id)
  change ULift.down (α := ℕ) e.inv.f * ULift.down e.hom.f = 1 at hc
  rw [hz, mul_zero] at hc
  exact zero_ne_one hc
