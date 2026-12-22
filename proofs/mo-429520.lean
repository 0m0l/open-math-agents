import OMAStatements.S_mo_429520

namespace OMA.X_mo_429520
open OMA.S_mo_429520 NumberField Set

theorem rat_field : fieldS ℤ ℚ ∅ = ⊥ := by
  apply le_antisymm _ bot_le
  apply sSup_le
  intro L hL
  obtain ⟨hfinite,h⟩ := hL
  haveI : FiniteDimensional ℚ L := hfinite
  haveI : NumberField L := {}
  apply le_of_eq
  apply IntermediateField.finrank_eq_one_iff.mp
  by_contra hdim
  obtain ⟨p,hp,hr⟩ := NumberField.exists_not_isUnramifiedIn
    (K := L) (𝒪 := integralClosure ℤ L) hdim
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply hr
  exact @h (inferInstanceAs (Algebra ℤ L)) (fun x => by simp) _ (by simpa using (show (p : ℤ) ≠ 0 from hprime.ne_zero))
    ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime) (by simp)

theorem rat_group : Subsingleton (GroupS ℤ ℚ ∅) := by
  unfold GroupS
  rw [rat_field]
  refine ⟨fun f g => AlgEquiv.ext fun x => ?_⟩
  obtain ⟨r,hr⟩ := (IntermediateField.botEquiv ℚ ℂ).symm.surjective x
  subst x
  exact (f.commutes r).trans (g.commutes r).symm

variable {G M : Type*} [Group G] [Subsingleton G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M]

theorem card_one (ρ : G →* Module.End ℤ M) : Nat.card (HOne ρ) = 1 := by
  haveI : Subsingleton (ZOne ρ) := ⟨fun f g => Subtype.ext <| funext fun x => by
    rw [Subsingleton.elim x 1,f.2.2.1,g.2.2.1]⟩
  haveI : Nonempty (ZOne ρ) := ⟨⟨fun _ => 0,continuous_const,rfl,by simp⟩⟩
  haveI : Nonempty (HOne ρ) := ⟨Quot.mk _ (Classical.choice (inferInstance : Nonempty (ZOne ρ)))⟩
  haveI : Subsingleton (HOne ρ) := ⟨fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y => congrArg (Quot.mk _) (Subsingleton.elim x y)⟩
  exact Nat.card_unique

theorem card_two (ρ : G →* Module.End ℤ M) : Nat.card (HTwo ρ) = 1 := by
  haveI : Subsingleton (ZTwo ρ) := ⟨fun f g => Subtype.ext <| funext fun x => by
    obtain ⟨x,y⟩ := x
    rw [Subsingleton.elim x 1,f.2.2.1 y,g.2.2.1 y]⟩
  haveI : Nonempty (ZTwo ρ) := ⟨⟨fun _ => 0,continuous_const,by simp,by simp,by simp⟩⟩
  haveI : Nonempty (HTwo ρ) := ⟨Quot.mk _ (Classical.choice (inferInstance : Nonempty (ZTwo ρ)))⟩
  haveI : Subsingleton (HTwo ρ) := ⟨fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y => congrArg (Quot.mk _) (Subsingleton.elim x y)⟩
  exact Nat.card_unique

end OMA.X_mo_429520

open OMA.S_mo_429520 OMA.X_mo_429520 NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429520.main) := by
  intro h
  letI := rat_group
  let ρ : GroupS ℤ ℚ ∅ →* Module.End ℤ (ZMod 3) := 1
  let e : InfinitePlace ℚ → (fieldS ℤ ℚ ∅ →+* ℂ) := fun _ => (fieldS ℤ ℚ ∅).val.toRingHom
  have h0 : Nat.card (Inv ρ) = 3 := by
    apply Eq.trans _ (Nat.card_zmod 3)
    apply Nat.card_congr
    apply Equiv.subtypeUnivEquiv
    simp [ρ]
  have hloc (v) : Nat.card (LocalInv ρ (e v)) = 3 := by
    apply Eq.trans _ (Nat.card_zmod 3)
    apply Nat.card_congr
    apply Equiv.subtypeUnivEquiv
    simp [ρ]
  have h1 := card_one ρ
  have h2 := card_two ρ
  have hh := h ℚ ℤ ∅ (by simp) (ZMod 3) ρ (fun _ => continuous_const) e
    (fun _ => Subsingleton.elim _ _) (Nat.finite_of_card_ne_zero (by omega))
    (Nat.finite_of_card_ne_zero (by omega)) (Nat.finite_of_card_ne_zero (by omega))
  simp [h0,h1,h2,hloc,Nat.card_zmod] at hh
