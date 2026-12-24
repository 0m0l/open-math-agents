import OMAReductions.R_mo_331481_R1_H2_R1

-- Credit: @bigdegenenergy

open scoped DirectSum

private theorem free_quotient_card (d m : ℕ) :
    Nat.card ((Fin d → ℤ) ⧸ (nsmulAddMonoidHom m).range) = m ^ d := by
  rw [Nat.card_congr (QuotientAddGroup.addEquivPiModRangeNSMulAddMonoidHom
    (fun _ : Fin d => ℤ) m).toEquiv]
  rw [Int.range_nsmulAddMonoidHom]
  rw [Nat.card_congr (Equiv.piCongrRight fun _ : Fin d =>
    (Int.quotientZMultiplesNatEquivZMod m).toEquiv)]
  simp [Nat.card_fun, Nat.card_zmod]

private theorem product_range (B C : Type*) [AddCommGroup B] [AddCommGroup C]
    (m : ℕ) :
    (nsmulAddMonoidHom (α := B × C) m).range =
      ((nsmulAddMonoidHom (α := B) m).range).prod (nsmulAddMonoidHom (α := C) m).range := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩
  · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    exact ⟨(b, c), Prod.ext hb hc⟩

theorem OMA.solution : OMA.R_mo_331481_R1_H2_R1.H2 := by
  classical
  intro A _ _
  obtain ⟨d, ι, hι, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := A)
  let C : ι → Type := fun i => ZMod (p i ^ e i)
  let T := ULift.{1} (⨁ i, C i)
  have hC (i : ι) : Finite (C i) := by
    dsimp [C]
    have : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    infer_instance
  have hT : Finite T :=
    Finite.of_injective (AddEquiv.ulift.trans (DirectSum.addEquivProd C))
      (AddEquiv.ulift.trans (DirectSum.addEquivProd C)).injective
  let f : A ≃+ (Fin d → ℤ) × T :=
    iso.trans (Finsupp.addEquivFunOnFinite.prodCongr AddEquiv.ulift.symm)
  refine ⟨d, T, inferInstance, hT, ?_⟩
  intro m
  change Nat.card (A ⧸ (nsmulAddMonoidHom m).range) =
    m ^ d * Nat.card (T ⧸ (nsmulAddMonoidHom m).range)
  rw [Nat.card_congr (QuotientAddGroup.congr _ _ f (f.map_range_nsmulAddMonoidHom m)).toEquiv]
  rw [product_range, Nat.card_congr (QuotientAddGroup.prodEquiv _ _), Nat.card_prod,
    free_quotient_card]
