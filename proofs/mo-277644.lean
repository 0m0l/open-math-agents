import OMAStatements.S_mo_277644
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277644.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C _ _ _ l q δ h1 h2
    have hrange : δ.range = (nsmulAddMonoidHom l : C →+ C).ker := by
      ext c
      exact (h2 c).symm
    have hker : δ.ker = q.range := by
      ext b
      exact h1 b
    have e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      ((QuotientAddGroup.quotientKerEquivRange δ).trans
        ({ toFun := fun ⟨x, hx⟩ ↦ ⟨x, hrange ▸ hx⟩, invFun := fun ⟨x, hx⟩ ↦ ⟨x, hrange.symm ▸ hx⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } : δ.range ≃+ (nsmulAddMonoidHom l : C →+ C).ker))
    exact ⟨hrange, hker, ⟨e⟩⟩
  · intro g l hl
    haveI : NeZero l := ⟨hl.ne'⟩
    let φ : (Fin (2 * g) → ℤ) →+ (Fin (2 * g) → ZMod l) :=
      { toFun := fun v i ↦ (v i : ZMod l)
        map_zero' := by funext i; simp
        map_add' := fun v w ↦ by funext i; simp }
    have hsurj : Function.Surjective φ := fun u ↦ by
      refine ⟨fun i ↦ ((u i).val : ℤ), ?_⟩
      funext i
      change (((u i).val : ℤ) : ZMod l) = u i
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hker : φ.ker = (nsmulAddMonoidHom l : (Fin (2 * g) → ℤ) →+ _).range := by
      ext v
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
      constructor
      · intro hv
        have hd : ∀ i : Fin (2 * g), (l : ℤ) ∣ v i := fun i ↦
          (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) l).mp (congrFun hv i)
        refine ⟨fun i ↦ (hd i).choose, ?_⟩
        funext i
        change (l : ℤ) * (hd i).choose = v i
        exact (hd i).choose_spec.symm
      · rintro ⟨w, rfl⟩
        funext i
        change ((l • w i : ℤ) : ZMod l) = 0
        rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
    have e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
    refine ⟨⟨e⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp [ZMod.card]
  · intro C _ l hl c hlc hne
    have hdvd : addOrderOf c ∣ l := addOrderOf_dvd_of_nsmul_eq_zero hlc
    rcases hl.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero c) hne
    · exact heq
