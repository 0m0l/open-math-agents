import OMAStatements.S_mo_365478

namespace OMA.R_mo_365478_R1

open OMA.S_mo_365478 (diffOpRing IsSkewFieldOfFractions)

-- Credit: @bigdegenenergy

/-- A nonconstant dominant parametrization by the affine line makes the function field
rational. This step works over any field and does not use differential operators. -/
def H1 : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A],
    (∃ f : A →ₐ[k] Polynomial k, Function.Injective f ∧
      ∃ a : A, ∀ c : k, f a ≠ Polynomial.C c) →
    Nonempty (FractionRing A ≃ₐ[k] RatFunc k)

/-- The remaining differential birational question, for pairs where at least one
coordinate ring has no nonconstant embedding in the polynomial ring. -/
def H2 : Prop :=
  ∀ (k A B : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B],
    Algebra.FiniteType k A → Algebra.FiniteType k B →
    ¬ ((∃ f : A →ₐ[k] Polynomial k, Function.Injective f ∧
          ∃ a : A, ∀ c : k, f a ≠ Polynomial.C c) ∧
        (∃ g : B →ₐ[k] Polynomial k, Function.Injective g ∧
          ∃ b : B, ∀ c : k, g b ≠ Polynomial.C c)) →
    ∀ (Q Q' : Type) [DivisionRing Q] [Algebra k Q] [DivisionRing Q'] [Algebra k Q']
      (φ : diffOpRing k A →ₐ[k] Q) (ψ : diffOpRing k B →ₐ[k] Q'),
      IsSkewFieldOfFractions Q φ → IsSkewFieldOfFractions Q' ψ → Nonempty (Q ≃ₐ[k] Q') →
      Nonempty (FractionRing A ≃ₐ[k] FractionRing B)

/-- The image of the induced map on fraction fields is strictly larger than the
constant field, so Lüroth's theorem applies. -/
theorem affineLine_luroth : H1 := by
  intro k A _ _ _ _ h
  obtain ⟨f, hf, a, ha⟩ := h
  let g : A →ₐ[k] RatFunc k := (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).comp f
  have hi := IsFractionRing.injective (Polynomial k) (RatFunc k)
  have hg : Function.Injective g := hi.comp hf
  let p : FractionRing A →ₐ[k] RatFunc k := IsFractionRing.liftAlgHom hg
  have hp : p.fieldRange ≠ ⊥ := by
    intro he
    have hm : p (algebraMap A (FractionRing A) a) ∈ p.fieldRange := ⟨_, rfl⟩
    rw [he] at hm
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    apply ha c
    apply hi
    calc
      algebraMap (Polynomial k) (RatFunc k) (f a) = p (algebraMap A (FractionRing A) a) :=
        (IsFractionRing.lift_algebraMap hg a).symm
      _ = algebraMap k (RatFunc k) c := hc.symm
      _ = algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c) :=
        IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) c
  exact ⟨p.equivFieldRange.trans (RatFunc.Luroth.algEquiv hp).symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_365478.main := by
  intro h1 h2 k A B _ _ _ _ _ _ _ _ _ hA hB Q Q' _ _ _ _ φ ψ hφ hψ hQQ'
  classical
  by_cases h : (∃ f : A →ₐ[k] Polynomial k, Function.Injective f ∧
                    ∃ a : A, ∀ c : k, f a ≠ Polynomial.C c) ∧
                (∃ g : B →ₐ[k] Polynomial k, Function.Injective g ∧
                    ∃ b : B, ∀ c : k, g b ≠ Polynomial.C c)
  · obtain ⟨eA⟩ := h1 k A h.1
    obtain ⟨eB⟩ := h1 k B h.2
    exact ⟨eA.trans eB.symm⟩
  · exact h2 k A B hA hB h Q Q' φ ψ hφ hψ hQQ'

end OMA.R_mo_365478_R1
