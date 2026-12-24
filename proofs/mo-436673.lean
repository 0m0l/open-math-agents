import OMAStatements.S_mo_436673

namespace OMA.P_mo_436673

open OMA.S_mo_436673 WeierstrassCurve WeierstrassCurve.Affine

/-- Control: the Galois action on `E[m]` is a left action, so `ρ` is a homomorphism for real data. -/
theorem galAct_mul {K Kbar : Type} [Field K] [Field Kbar] [Algebra K Kbar] [DecidableEq Kbar]
    (E : WeierstrassCurve K) (m : ℕ) (σ τ : Kbar ≃ₐ[K] Kbar) :
    galAct E m (σ * τ) = (galAct E m σ).comp (galAct E m τ) := by
  ext P
  obtain ⟨Q, hQ⟩ := P
  cases Q <;> rfl

/-- Control: the identity automorphism acts trivially. -/
theorem galAct_one {K Kbar : Type} [Field K] [Field Kbar] [Algebra K Kbar] [DecidableEq Kbar]
    (E : WeierstrassCurve K) (m : ℕ) : galAct E m (1 : Kbar ≃ₐ[K] Kbar) = AddMonoidHom.id _ := by
  ext P
  obtain ⟨Q, hQ⟩ := P
  cases Q <;> rfl

/-- For a primitive `m`-th root of unity `ζ` and `d ∈ ℤ/m`: `ζ ^ d.val = ζ` iff `d = 1`. -/
theorem pow_val_eq_self_iff {F : Type} [Field F] {ζ : F} {m : ℕ} [NeZero m]
    (hζ : IsPrimitiveRoot ζ m) (d : ZMod m) : ζ ^ d.val = ζ ↔ d = 1 := by
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero (NeZero.ne m), hζ.pow_eq_one⟩
  have key : ∀ a : ℕ, ζ ^ a = ζ ↔ a ≡ 1 [MOD m] := by
    intro a
    have := hfin.pow_eq_pow_iff_modEq (n := a) (m := 1)
    rw [pow_one, ← hζ.eq_orderOf] at this
    exact this
  rw [key, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]

/-- Membership in `SL₂(ℤ/m) ≤ GL₂(ℤ/m)` is `det = 1`. -/
theorem mem_SL2inGL_iff (m : ℕ) (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :
    g ∈ SL2inGL m ↔ Matrix.det (g : Matrix (Fin 2) (Fin 2) (ZMod m)) = 1 := by
  rw [SL2inGL, MonoidHom.mem_range]
  constructor
  · rintro ⟨s, hs⟩
    rw [← hs]
    exact s.prop
  · intro h
    exact ⟨⟨(g : Matrix (Fin 2) (Fin 2) (ZMod m)), h⟩, Units.ext rfl⟩

/-- An automorphism fixing `ζ` fixes `K(ζ)` pointwise: `Gal(K̄/K(ζ))` is the stabiliser of `ζ`. -/
theorem mem_fixingSubgroup_adjoin_iff {K Kbar : Type} [Field K] [Field Kbar] [Algebra K Kbar]
    (ζ : Kbar) (σ : Kbar ≃ₐ[K] Kbar) :
    σ ∈ (IntermediateField.adjoin K {ζ}).fixingSubgroup ↔ σ ζ = ζ := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    exact h ζ (IntermediateField.mem_adjoin_simple_self K ζ)
  · intro h x hx
    have h2 := IntermediateField.adjoin_algHom_ext K (s := {ζ})
      (φ₁ := (σ : Kbar →ₐ[K] Kbar).comp (IntermediateField.adjoin K {ζ}).val)
      (φ₂ := (IntermediateField.adjoin K {ζ}).val)
      (fun y hy => by simpa [Set.mem_singleton_iff.mp hy] using h)
    simpa using congrArg (fun φ => φ ⟨x, hx⟩) h2

end OMA.P_mo_436673

theorem OMA.solution : type_of% @OMA.S_mo_436673.main := by
  intro K _ _ Kbar _ _ _ _ E _ m hm b ρ hρ ζ hζ hw hsurj
  have : NeZero m := ⟨hm.ne'⟩
  have hC : Subgroup.comap ρ (OMA.S_mo_436673.SL2inGL m) =
      (IntermediateField.adjoin K {ζ}).fixingSubgroup := by
    ext σ
    rw [Subgroup.mem_comap, OMA.P_mo_436673.mem_SL2inGL_iff,
      OMA.P_mo_436673.mem_fixingSubgroup_adjoin_iff, hw σ,
      OMA.P_mo_436673.pow_val_eq_self_iff hζ]
  rw [hC]
  exact InfiniteGalois.fixedField_fixingSubgroup _
