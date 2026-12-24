import OMAStatements.S_mo_248027
import Mathlib

namespace OMA_H_S

theorem inj (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyUnramified A B]
    (R M : Type) [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    [Module k M] [IsScalarTower k R M] :
    Function.Injective
      (fun g : B →ₐ[k] TrivSqZeroExt R M =>
        (g.comp (IsScalarTower.toAlgHom k A B),
         (TrivSqZeroExt.fstHom k R M).comp g)) := by
  intro g1 g2 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  letI : Algebra A (TrivSqZeroExt R M) := (g1.toRingHom.comp (algebraMap A B)).toAlgebra
  let G1 : B →ₐ[A] TrivSqZeroExt R M := { g1.toRingHom with commutes' := fun a => rfl }
  let G2 : B →ₐ[A] TrivSqZeroExt R M :=
    { g2.toRingHom with commutes' := fun a => (AlgHom.congr_fun h1 a).symm }
  let I : Ideal (TrivSqZeroExt R M) := RingHom.ker (TrivSqZeroExt.fstHom k R M).toRingHom
  have hI : IsNilpotent I := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    rw [Ideal.mem_bot]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [ha']
    · simp [TrivSqZeroExt.snd_mul, ha', hb']
  have : G1 = G2 := by
    have hI2 : I ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb
      have ha' : a.fst = 0 := ha
      have hb' : b.fst = 0 := hb
      rw [Ideal.mem_bot]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [ha']
      · simp [TrivSqZeroExt.snd_mul, ha', hb']
    apply Algebra.FormallyUnramified.comp_injective I hI2
    ext b
    apply Ideal.Quotient.eq.mpr
    show (TrivSqZeroExt.fstHom k R M) (g1 b - g2 b) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun h2 b
  ext1 b
  exact AlgHom.congr_fun this b

theorem surj (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallySmooth A B]
    (R M : Type) [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    [Module k M] [IsScalarTower k R M] :
    Function.Surjective
      (fun g : B →ₐ[k] TrivSqZeroExt R M =>
        (⟨(g.comp (IsScalarTower.toAlgHom k A B),
           (TrivSqZeroExt.fstHom k R M).comp g), rfl⟩ :
          {p : (A →ₐ[k] TrivSqZeroExt R M) × (B →ₐ[k] R) //
            (TrivSqZeroExt.fstHom k R M).comp p.1 =
              p.2.comp (IsScalarTower.toAlgHom k A B)})) := by
  rintro ⟨⟨f, h⟩, hfh⟩
  letI : Algebra A (TrivSqZeroExt R M) := f.toRingHom.toAlgebra
  letI : Algebra A R := (h.toRingHom.comp (algebraMap A B)).toAlgebra
  let p : TrivSqZeroExt R M →ₐ[A] R :=
    { (TrivSqZeroExt.fstHom k R M).toRingHom with commutes' := fun a => AlgHom.congr_fun hfh a }
  let hA : B →ₐ[A] R := { h.toRingHom with commutes' := fun a => rfl }
  have hp : Function.Surjective p := fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
  have hI : IsNilpotent (RingHom.ker p) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    rw [Ideal.mem_bot]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [ha']
    · simp [TrivSqZeroExt.snd_mul, ha', hb']
  let e := Ideal.quotientKerAlgEquivOfSurjective hp
  let l := Algebra.FormallySmooth.lift (RingHom.ker p) hI (e.symm.toAlgHom.comp hA)
  have hl : ∀ b, p (l b) = h b := by
    intro b
    have := Algebra.FormallySmooth.mk_lift (RingHom.ker p) hI (e.symm.toAlgHom.comp hA) b
    have := congrArg e this
    exact this.trans (e.apply_symm_apply (hA b))
  let g : B →ₐ[k] TrivSqZeroExt R M :=
    { l.toRingHom with
      commutes' := fun c => by
        show l (algebraMap k B c) = _
        rw [IsScalarTower.algebraMap_apply k A B, l.commutes]
        exact f.commutes c }
  refine ⟨g, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · ext1 a
    exact l.commutes a
  · ext1 b
    exact hl b

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_248027.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A B _ _ _ _ _ _ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro _ R M _ _ _ _ _ _ _ _
      exact OMA_H_S.inj k A B R M
    · intro H
      letI : Module Bᵐᵒᵖ (KaehlerDifferential A B) :=
        Module.compHom _ ((RingHom.id B).fromOpposite mul_comm)
      haveI : IsCentralScalar B (KaehlerDifferential A B) := ⟨fun _ _ => rfl⟩
      let g1 : B →ₐ[k] TrivSqZeroExt B (KaehlerDifferential A B) :=
        TrivSqZeroExt.inlAlgHom k B _
      let g2 : B →ₐ[k] TrivSqZeroExt B (KaehlerDifferential A B) :=
        { toFun := fun b => TrivSqZeroExt.inl b + TrivSqZeroExt.inr (KaehlerDifferential.D A B b)
          map_one' := by
            refine TrivSqZeroExt.ext ?_ ?_ <;> simp
          map_mul' := fun a b => by
            refine TrivSqZeroExt.ext ?_ ?_
            · simp
            · simp [TrivSqZeroExt.snd_mul, Derivation.leibniz]
          map_zero' := by
            refine TrivSqZeroExt.ext ?_ ?_ <;> simp
          map_add' := fun a b => by
            refine TrivSqZeroExt.ext ?_ ?_
            · simp
            · simp
          commutes' := fun c => by
            have : KaehlerDifferential.D A B (algebraMap k B c) = 0 := by
              rw [IsScalarTower.algebraMap_apply k A B, Derivation.map_algebraMap]
            refine TrivSqZeroExt.ext ?_ ?_
            · simp [TrivSqZeroExt.algebraMap_eq_inl']
            · simp [TrivSqZeroExt.algebraMap_eq_inl', this] }
      have : g1 = g2 := by
        apply H B (KaehlerDifferential A B)
        refine Prod.ext ?_ ?_
        · ext1 a
          refine TrivSqZeroExt.ext ?_ ?_
          · simp [g1, g2]
          · simp [g1, g2]
        · ext1 b
          simp [g1, g2]
      have hD : ∀ b, KaehlerDifferential.D A B b = 0 := by
        intro b
        have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun this b)
        simpa [g1, g2] using this.symm
      have : Subsingleton (KaehlerDifferential A B) := by
        refine subsingleton_of_forall_eq 0 fun x => ?_
        have hx : x ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        have : Submodule.span B (Set.range (KaehlerDifferential.D A B)) = ⊥ := by
          rw [Submodule.span_eq_bot]
          rintro _ ⟨b, rfl⟩
          exact hD b
        rw [this] at hx
        simpa using hx
      exact ⟨this⟩
    · intro _ R M _ _ _ _ _ _ _ _
      exact OMA_H_S.surj k A B R M
    · intro _ R M _ _ _ _ _ _ _ _
      refine ⟨?_, OMA_H_S.surj k A B R M⟩
      intro a b hab
      exact OMA_H_S.inj k A B R M (congrArg Subtype.val hab)
  · intro k _ x
    refine ⟨fun e => ?_⟩
    have hs : Subsingleton {h : k →ₐ[k] DualNumber k //
        (TrivSqZeroExt.fstHom k k k).comp h = x.comp (Algebra.ofId k (Polynomial k))} :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have h1 : (TrivSqZeroExt.fstHom k k k).comp ((Algebra.ofId k (DualNumber k)).comp x) = x := by
      apply Polynomial.algHom_ext
      simp [x, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
    have h2 : (TrivSqZeroExt.fstHom k k k).comp (Polynomial.aeval (DualNumber.eps : DualNumber k)) = x := by
      apply Polynomial.algHom_ext
      simp [x]
    have := e.injective (Subsingleton.elim (e ⟨_, h1⟩) (e ⟨_, h2⟩))
    have := congrArg (fun g => TrivSqZeroExt.snd (g.val Polynomial.X)) this
    simp [x] at this
  · have hle : Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3} ≤ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow _ (by norm_num)
    let φ := Ideal.Quotient.factorₐ ℚ hle
    have hφ : Function.Surjective φ := Ideal.Quotient.factor_surjective hle
    have hX : φ (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk _ Polynomial.X := rfl
    have hx2 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) Polynomial.X) ^ 2 = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hx3 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}) Polynomial.X) ^ 3 = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hns : ¬ Function.Surjective
          (fun g : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) →ₐ[ℚ]
                     DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) =>
            (⟨(g.comp φ, (TrivSqZeroExt.fstHom ℚ _ _).comp g), rfl⟩ :
              {p : ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}) →ₐ[ℚ]
                      DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})) ×
                   ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) →ₐ[ℚ]
                      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})) //
                (TrivSqZeroExt.fstHom ℚ _ _).comp p.1 = p.2.comp φ})) := by
      intro hs
      let x : Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2} :=
        Ideal.Quotient.mk _ Polynomial.X
      let t : DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) :=
        TrivSqZeroExt.inl x + TrivSqZeroExt.inr 1
      have hxx : x * x = 0 := (sq x).symm.trans hx2
      have ht2 : t * t = TrivSqZeroExt.inr (x + x) := by
        refine TrivSqZeroExt.ext ?_ ?_
        · simpa [t] using hxx
        · simp [t, TrivSqZeroExt.snd_mul]
      have ht3 : t ^ 3 = 0 := by
        refine (pow_succ t 2).trans ((congrArg (· * t) ((sq t).trans ht2)).trans ?_)
        refine TrivSqZeroExt.ext ?_ ?_
        · simp [t]
        · simp [t, TrivSqZeroExt.snd_mul, add_mul, hxx]
      let f : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}) →ₐ[ℚ]
          DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) :=
        Ideal.Quotient.liftₐ _ (Polynomial.aeval t) (fun a ha => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
          rw [map_mul, map_pow, Polynomial.aeval_X, ht3, zero_mul])
      have hfX : f (Ideal.Quotient.mk _ Polynomial.X) = t := by
        show Polynomial.aeval t Polynomial.X = t
        exact Polynomial.aeval_X t
      have hf : (TrivSqZeroExt.fstHom ℚ _ _).comp f = (AlgHom.id ℚ _).comp φ := by
        apply Ideal.Quotient.algHom_ext
        apply Polynomial.algHom_ext
        show TrivSqZeroExt.fst (f (Ideal.Quotient.mk _ Polynomial.X)) = x
        rw [hfX]
        simp [t]
      obtain ⟨g, hg⟩ := hs ⟨(f, AlgHom.id ℚ _), hf⟩
      have hg1 : g.comp φ = f := congrArg (fun p => p.val.1) hg
      have hgx : g x = t := by
        have := AlgHom.congr_fun hg1 (Ideal.Quotient.mk _ Polynomial.X)
        rw [hfX] at this
        exact this
      have h0 : t * t = 0 := by
        rw [← hgx, ← map_mul, hxx, map_zero]
      rw [ht2] at h0
      have h3 : x + x = 0 := by
        simpa using congrArg TrivSqZeroExt.snd h0
      have h4 : Polynomial.X + Polynomial.X ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_add]
        exact h3
      rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h4
      have := h4 1 (by norm_num)
      simp at this
    refine ⟨φ, hX, fun x => ⟨?_, ?_, hns⟩⟩
    · constructor
      · intro a b hab
        have h := congrArg Subtype.val hab
        apply Subtype.ext
        ext1 y
        obtain ⟨z, rfl⟩ := hφ y
        exact AlgHom.congr_fun h z
      · rintro ⟨h, hh⟩
        have hx0 : x (Ideal.Quotient.mk _ Polynomial.X) = 0 := by
          have : (x (Ideal.Quotient.mk _ Polynomial.X)) ^ 2 = 0 := by
            rw [← map_pow, hx2, map_zero]
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        have hfst : TrivSqZeroExt.fst (h (Ideal.Quotient.mk _ Polynomial.X)) = 0 := by
          have := AlgHom.congr_fun hh (Ideal.Quotient.mk _ Polynomial.X)
          exact this.trans hx0
        have hh2 : (h (Ideal.Quotient.mk _ Polynomial.X)) ^ 2 = 0 := by
          rw [pow_two]
          refine TrivSqZeroExt.ext ?_ ?_
          · simp [hfst]
          · simp [TrivSqZeroExt.snd_mul, hfst]
        let h' := h.comp (Ideal.Quotient.mkₐ ℚ (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}))
        let g : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) →ₐ[ℚ] DualNumber ℚ :=
          Ideal.Quotient.liftₐ _ h' (fun a ha => by
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
            have : h' (Polynomial.X ^ 2) = 0 := by
              rw [map_pow]; exact hh2
            rw [map_mul, this, zero_mul])
        have hg : g.comp φ = h := by
          apply Ideal.Quotient.algHom_ext
          apply Polynomial.algHom_ext
          rfl
        have hg2 : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp g = x := by
          ext1 y
          obtain ⟨z, rfl⟩ := hφ y
          have := AlgHom.congr_fun hh z
          rw [← hg] at this
          exact this
        exact ⟨⟨g, hg2⟩, Subtype.ext hg⟩
    · letI : Algebra (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
                      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) :=
        φ.toRingHom.toAlgebra
      haveI : IsScalarTower ℚ (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
          (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) :=
        IsScalarTower.of_algebraMap_eq fun q => (φ.commutes q).symm
      have hsm : ¬ Algebra.FormallySmooth
          (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
          (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) := by
        intro _
        exact hns (OMA_H_S.surj ℚ _ _ _ _)
      refine ⟨?_, hsm, fun _ => hsm inferInstance⟩
      rw [Algebra.FormallyUnramified.iff_comp_injective]
      intro C _ _ I _ f g _
      ext1 y
      obtain ⟨z, rfl⟩ := hφ y
      exact (f.commutes z).trans (g.commutes z).symm
