import OMAStatements.S_mo_138538

open OMA.S_mo_138538 CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

private theorem swindle {C : Type 1} [Category.{0} C] [Abelian C] [HasProductsOfShape ℕ C]
    {H : Type*} [AddCommGroup H] (f : C → H)
    (hf : ∀ S : ShortComplex C, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃)
    (X : C) : f X = 0 := by
  let P := ∏ᶜ fun _ : ℕ => X
  let e : X ⊞ P ≅ P :=
    { hom := Pi.lift (fun n => Nat.casesOn n biprod.fst
          (fun i => biprod.snd ≫ Pi.π (fun _ : ℕ => X) i))
      inv := biprod.lift (Pi.π _ 0) (Pi.lift fun n => Pi.π _ (n + 1))
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext n; cases n <;> simp }
  have hi {U V : C} (i : U ≅ V) : f U = f V := by
    let T := ShortComplex.mk (0 : (0 : C) ⟶ V) i.inv (by simp)
    have h := hf T (ShortComplex.Splitting.ofIsZeroOfIsIso T (isZero_zero C) (by
      dsimp [T]
      infer_instance)).shortExact
    change f V = f (0 : C) + f U at h
    exact sub_eq_zero.mp (by
      have h' := hf (ShortComplex.mk (0 : (0 : C) ⟶ U) i.hom (by simp))
        (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) (by infer_instance)).shortExact
      change f U = f (0 : C) + f V at h'
      have hz := hf (ShortComplex.mk (0 : (0 : C) ⟶ (0 : C)) (𝟙 (0 : C)) (by simp))
        (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) (by infer_instance)).shortExact
      change f (0 : C) = f (0 : C) + f (0 : C) at hz
      have hzero : f (0 : C) = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
      rw [hzero, zero_add] at h'
      rw [h', sub_self])
  have h := hf _ (ShortComplex.Splitting.ofHasBinaryBiproduct X P).shortExact
  change f (X ⊞ P) = f X + f P at h
  rw [hi e] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

private theorem zero_k0 (C : Type 1) [Category.{0} C] [Abelian C] [HasProductsOfShape ℕ C] :
    Subsingleton (K0 C) := by
  have hz (X : C) : K0Class C X = 0 := swindle (K0Class C) (by
    intro S hS
    let q := QuotientAddGroup.mk' (k0Rel C)
    have h : q (FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ -
        FreeAbelianGroup.of S.X₃) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨S, hS, rfl⟩)
    change q (FreeAbelianGroup.of S.X₂) = q (FreeAbelianGroup.of S.X₁) +
      q (FreeAbelianGroup.of S.X₃)
    rwa [map_sub, map_sub, sub_sub, sub_eq_zero] at h) X
  have hall (x : FreeAbelianGroup C) : (QuotientAddGroup.mk' (k0Rel C)) x = 0 := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of x => exact hz x
    | neg x hx => simp only [map_neg, hx, neg_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  exact ⟨fun x y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (hall a).trans (hall b).symm⟩

private theorem integer_invariant {D : Type*} {s : Set (FreeAbelianGroup D)} (v : D → ℤ)
    (hv : ∀ x ∈ s, FreeAbelianGroup.lift v x = 0) (d : D) (hd : v d = 1) :
    ∃ χ : (FreeAbelianGroup D ⧸ AddSubgroup.closure s) →+ ℤ,
      Function.Surjective χ ∧ ¬ Subsingleton (FreeAbelianGroup D ⧸ AddSubgroup.closure s) := by
  let χ := QuotientAddGroup.lift (AddSubgroup.closure s) (FreeAbelianGroup.lift v)
    ((AddSubgroup.closure_le _).mpr hv)
  let u := QuotientAddGroup.mk' (AddSubgroup.closure s) (FreeAbelianGroup.of d)
  have hu : χ u = 1 := (FreeAbelianGroup.lift_apply_of _ _).trans hd
  exact ⟨χ, fun z => ⟨z • u, by simp [map_zsmul, hu]⟩, fun h =>
    one_ne_zero (hu.symm.trans (by rw [h.elim u 0, map_zero]))⟩

private theorem finite_ab (p : ℕ) (hp : Nat.Prime p) :
    ∃ χ : K0FinAb →+ ℤ, Function.Surjective χ ∧ ¬ Subsingleton K0FinAb := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  unfold K0FinAb k0FinAbRel
  refine integer_invariant (fun G => (Nat.card G.1).factorization p)
    ?_ ⟨AddCommGrpCat.of (ZMod p), inferInstance⟩ ?_
  · rintro _ ⟨A, B, C, f, g, hfg, hs, rfl⟩
    letI := A.2
    letI := B.2
    letI := C.2
    have hc : Nat.card B.1 = Nat.card C.1 * Nat.card A.1 := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.hom.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g.hom hs.ab_surjective_g).toEquiv,
        ← hs.exact.ab_range_eq_ker,
        Nat.card_congr (AddMonoidHom.ofInjective hs.ab_injective_f).toEquiv.symm]
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, hc,
      Nat.factorization_mul (Nat.card_ne_zero.mpr ⟨inferInstance, C.2⟩)
        (Nat.card_ne_zero.mpr ⟨inferInstance, A.2⟩),
      Finsupp.add_apply, Nat.cast_add]
    abel
  · change ((Nat.card (ZMod p)).factorization p : ℤ) = 1
    rw [Nat.card_eq_fintype_card, ZMod.card, hp.factorization_self]
    rfl

private theorem finite_vect (k : Type) [Field k] :
    ∃ χ : K0FinVect k →+ ℤ, Function.Surjective χ ∧ ¬ Subsingleton (K0FinVect k) := by
  unfold K0FinVect k0FinVectRel
  refine integer_invariant (fun V => Module.finrank k V.1) ?_
    ⟨ModuleCat.of k k, inferInstance⟩ ?_
  · rintro _ ⟨A, B, C, f, g, hfg, hs, rfl⟩
    letI := B.2
    have h := g.hom.finrank_range_add_finrank_ker
    have hr := (LinearEquiv.ofTop g.hom.range
      (LinearMap.range_eq_top.mpr hs.moduleCat_surjective_g)).finrank_eq
    rw [hr, ← hs.exact.moduleCat_range_eq_ker,
      LinearMap.finrank_range_of_inj hs.moduleCat_injective_f] at h
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, ← h, Nat.cast_add]
    abel
  · change (Module.finrank k k : ℤ) = 1
    rw [CommSemiring.finrank_self]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_138538.main := by
  refine ⟨?_, zero_k0 _, ?_, ?_, ?_, ?_⟩
  · intro C _ _ _
    exact ⟨zero_k0 C, fun _ _ f h => swindle f h⟩
  · intro k _ R
    refine ⟨∐ fun _ : ℕ => R, fun A => ⟨?_⟩⟩
    exact
      { toFun := fun f n => Sigma.ι (fun _ : ℕ => R) n ≫ f
        invFun := fun f => Sigma.desc f
        left_inv := by intro f; apply Sigma.hom_ext; intro n; simp
        right_inv := by intro f; funext n; simp }
  · intro k _ A _ _
    refine ⟨?_, ?_⟩
    · exact ⟨fun f g h => MvPolynomial.algHom_ext fun n => congrFun h n,
        fun x => ⟨MvPolynomial.aeval x, funext fun n => by simp⟩⟩
    · let e := (AddMonoidAlgebra.lift k A (ℕ →₀ ℤ)).symm.trans
          (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans
            (MonoidHom.toAdditiveRight.trans
              (Finsupp.liftAddHom.toEquiv.symm.trans
                (Equiv.piCongrRight (fun _ : ℕ => (zmultiplesHom (Additive Aˣ)).symm)))))
      exact ⟨e, fun _ _ => rfl⟩
  · exact finite_ab
  · exact finite_vect
