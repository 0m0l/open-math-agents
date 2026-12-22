import OMAStatements.S_mo_512703

namespace OMA.S_mo_512703

private def prodEquiv {G : Type} [Group G] (A B : Subgroup G) :
    DoubleCoset (A.prod A) (B.prod B) ≃ DoubleCoset A B × DoubleCoset A B where
  toFun := Quotient.lift
    (fun p : G × G => (Quotient.mk (doubleCosetSetoid A B) p.1,
                       Quotient.mk (doubleCosetSetoid A B) p.2))
    (by
      rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, h⟩
      cases h
      exact Prod.ext
        (Quotient.sound ⟨a₁, ha₁, b₁, hb₁, rfl⟩)
        (Quotient.sound ⟨a₂, ha₂, b₂, hb₂, rfl⟩))
  invFun := fun p =>
    Quotient.liftOn₂ p.1 p.2
      (fun g₁ g₂ => Quotient.mk (doubleCosetSetoid (A.prod A) (B.prod B)) (g₁, g₂))
      (by
        rintro g₁ g₂ h₁ h₂ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact Quotient.sound ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, rfl⟩)
  left_inv x := by
    refine Quotient.inductionOn x fun p => ?_
    cases p
    rfl
  right_inv p := by
    rcases p with ⟨x, y⟩
    refine Quotient.inductionOn₂ x y fun g₁ g₂ => ?_
    rfl

private lemma prodEquiv_swap {G : Type} [Group G] (A B : Subgroup G)
    (x : DoubleCoset (A.prod A) (B.prod B)) :
    prodEquiv A B (swapDoubleCoset A B x) = (prodEquiv A B x).swap := by
  refine Quotient.inductionOn x fun p => ?_
  cases p
  rfl

private def fin2ProdToFin3 : Fin 2 × Fin 2 → Fin 3
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 1
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 2

private def fin3ToFin2Prod : Fin 3 → Fin 2 × Fin 2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)

private lemma fin2ProdToFin3_swap (p : Fin 2 × Fin 2) :
    fin2ProdToFin3 p.swap = fin2ProdToFin3 p := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  interval_cases a <;> interval_cases b <;> rfl

private lemma fin2ProdToFin3_fin3ToFin2Prod (k : Fin 3) :
    fin2ProdToFin3 (fin3ToFin2Prod k) = k := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> rfl

private lemma fin3ToFin2Prod_fin2ProdToFin3 (p : Fin 2 × Fin 2) :
    fin3ToFin2Prod (fin2ProdToFin3 p) = p ∨
    fin3ToFin2Prod (fin2ProdToFin3 p) = p.swap := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  interval_cases a <;> interval_cases b
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

end OMA.S_mo_512703

theorem OMA.solution : type_of% @OMA.S_mo_512703.main := by
  intro G _ A B hcard
  have hfin : Finite (OMA.S_mo_512703.DoubleCoset A B) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hprod_card :
      Nat.card (OMA.S_mo_512703.DoubleCoset (A.prod A) (B.prod B)) = 4 := by
    rw [Nat.card_congr (OMA.S_mo_512703.prodEquiv A B), Nat.card_prod, hcard]
  refine ⟨hprod_card, ?_⟩
  have e : OMA.S_mo_512703.DoubleCoset A B ≃ Fin 2 :=
    Finite.equivFinOfCardEq hcard
  let φ : OMA.S_mo_512703.DoubleCoset (A.prod A) (B.prod B) ≃ Fin 2 × Fin 2 :=
    (OMA.S_mo_512703.prodEquiv A B).trans (Equiv.prodCongr e e)
  have hφ_swap : ∀ x, φ (OMA.S_mo_512703.swapDoubleCoset A B x) = (φ x).swap := by
    intro x
    change Equiv.prodCongr e e (OMA.S_mo_512703.prodEquiv A B (OMA.S_mo_512703.swapDoubleCoset A B x)) =
      (Equiv.prodCongr e e (OMA.S_mo_512703.prodEquiv A B x)).swap
    rw [OMA.S_mo_512703.prodEquiv_swap]
    rfl
  let ψ : OMA.S_mo_512703.SwapOrbit A B ≃ Fin 3 :=
    { toFun := Quotient.lift (fun x => OMA.S_mo_512703.fin2ProdToFin3 (φ x)) (by
        intro x y h
        rcases h with rfl | rfl
        · rfl
        · rw [hφ_swap, OMA.S_mo_512703.fin2ProdToFin3_swap])
      invFun := fun k =>
        Quotient.mk (OMA.S_mo_512703.swapOrbitSetoid A B) (φ.symm (OMA.S_mo_512703.fin3ToFin2Prod k))
      left_inv := fun q => by
        refine Quotient.inductionOn q fun x => ?_
        apply Quotient.sound
        change φ.symm (OMA.S_mo_512703.fin3ToFin2Prod (OMA.S_mo_512703.fin2ProdToFin3 (φ x))) = x ∨
          φ.symm (OMA.S_mo_512703.fin3ToFin2Prod (OMA.S_mo_512703.fin2ProdToFin3 (φ x))) =
            OMA.S_mo_512703.swapDoubleCoset A B x
        rcases OMA.S_mo_512703.fin3ToFin2Prod_fin2ProdToFin3 (φ x) with h | h
        · left
          rw [h, φ.symm_apply_apply]
        · right
          rw [h, ← hφ_swap, φ.symm_apply_apply]
      right_inv := fun k => by
        change OMA.S_mo_512703.fin2ProdToFin3 (φ (φ.symm (OMA.S_mo_512703.fin3ToFin2Prod k))) = k
        rw [φ.apply_symm_apply, OMA.S_mo_512703.fin2ProdToFin3_fin3ToFin2Prod] }
  rw [Nat.card_congr ψ, Nat.card_eq_fintype_card, Fintype.card_fin]
