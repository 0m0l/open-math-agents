import Mathlib
/-!
Source: https://mathoverflow.net/questions/491169
Credit: @kent234535
-/

namespace OMA.S_mo_491169

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum

def reesPiece {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) : Submodule R (reesAlgebra I) where
  carrier := {p | ∀ m, m ≠ n → (p : Polynomial R).coeff m = 0}
  zero_mem' m _ := by simp
  add_mem' {p q} hp hq m hm := by simp [hp m hm, hq m hm]
  smul_mem' r {p} hp m hm := by simp [hp m hm]

noncomputable def reesDecomposeTerm {R : Type*} [CommRing R] (I : Ideal R)
    (p : reesAlgebra I) (n : ℕ) : ⨁ k, reesPiece I k :=
  DirectSum.of (fun k => reesPiece I k) n
    ⟨⟨Polynomial.monomial n ((p : Polynomial R).coeff n),
      reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff I (p : Polynomial R)).mp p.2 n)⟩,
      fun m hm => by simp [Polynomial.coeff_monomial, hm.symm]⟩

noncomputable instance reesPieceGradedAlgebra {R : Type*} [CommRing R] (I : Ideal R) :
    GradedAlgebra (reesPiece I) where
  one_mem m hm := by
    change (1 : Polynomial R).coeff m = 0
    simp [Polynomial.coeff_one, hm]
  mul_mem {i j} a b ha hb m hm := by
    change ((a : Polynomial R) * (b : Polynomial R)).coeff m = 0
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro kl hkl
    have hsum : kl.1 + kl.2 = m := by simpa using hkl
    by_cases hki : kl.1 = i
    · have hlj : kl.2 ≠ j := fun h => hm (by omega)
      simp [hb kl.2 hlj]
    · simp [ha kl.1 hki]
  decompose' p := (p : Polynomial R).support.sum (reesDecomposeTerm I p)
  left_inv p := by
    ext1
    change ((DirectSum.coeAddMonoidHom (reesPiece I)
      ((p : Polynomial R).support.sum (reesDecomposeTerm I p)) : reesAlgebra I) : Polynomial R) =
      (p : Polynomial R)
    rw [map_sum]
    simp only [reesDecomposeTerm, DirectSum.coeAddMonoidHom_of]
    push_cast
    exact Polynomial.sum_monomial_eq (p : Polynomial R)
  right_inv d := by
    have term_eq_zero : ∀ (p : reesAlgebra I) (n : ℕ),
        n ∉ (p : Polynomial R).support → reesDecomposeTerm I p n = 0 := by
      intro p n hn
      rw [Polynomial.notMem_support_iff] at hn
      unfold reesDecomposeTerm
      convert (DirectSum.of (fun k => reesPiece I k) n).map_zero
      ext1; ext1; simp [hn]
    have term_add : ∀ (p q : reesAlgebra I) (n : ℕ),
        reesDecomposeTerm I (p + q) n =
          reesDecomposeTerm I p n + reesDecomposeTerm I q n := by
      intro p q n
      unfold reesDecomposeTerm
      rw [← map_add]
      congr 1
      ext1; ext1
      simp [Polynomial.coeff_add, map_add]
    have sum_add : ∀ (p q : reesAlgebra I),
        (∑ n ∈ (p + q : reesAlgebra I).1.support, reesDecomposeTerm I (p + q) n) =
        (∑ n ∈ p.1.support, reesDecomposeTerm I p n) +
          (∑ n ∈ q.1.support, reesDecomposeTerm I q n) := by
      intro p q
      let S := p.1.support ∪ q.1.support
      have hpS : p.1.support ⊆ S := Finset.subset_union_left
      have hqS : q.1.support ⊆ S := Finset.subset_union_right
      have hpqS : (p + q : reesAlgebra I).1.support ⊆ S := Polynomial.support_add
      rw [Finset.sum_subset hpqS (fun n _ hn => term_eq_zero (p + q) n hn)]
      rw [Finset.sum_subset hpS (fun n _ hn => term_eq_zero p n hn)]
      rw [Finset.sum_subset hqS (fun n _ hn => term_eq_zero q n hn)]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => term_add p q n
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      have hx : ((x : reesAlgebra I) : Polynomial R) =
          Polynomial.monomial i (((x : reesAlgebra I) : Polynomial R).coeff i) := by
        ext m
        by_cases hm : m = i
        · subst hm; simp
        · simp [x.2 m hm, Polynomial.coeff_monomial, Ne.symm hm]
      by_cases h0 : ((x : reesAlgebra I) : Polynomial R).coeff i = 0
      · have hx0 : x = 0 := by
          ext1; ext1
          rw [hx, h0, map_zero]; rfl
        subst hx0
        simp
      · have hsupp : ((x : reesAlgebra I) : Polynomial R).support = {i} := by
          rw [hx]
          exact Polynomial.support_monomial i h0
        simp only [DirectSum.coeAddMonoidHom_of, hsupp, Finset.sum_singleton]
        unfold reesDecomposeTerm
        congr 1
        ext1; ext1
        exact hx.symm
    | add x y hx hy =>
      simp only [map_add]
      dsimp only at hx hy
      rw [sum_add, hx, hy]

noncomputable def reesZeroRingEquiv {R : Type*} [CommRing R] (I : Ideal R) :
    R ≃+* ↥(reesPiece I 0) where
  toFun r := ⟨⟨Polynomial.C r, by
    rw [mem_reesAlgebra_iff]
    intro i
    cases i with
    | zero => simp
    | succ k => simp [Polynomial.coeff_C_succ]⟩, fun m hm => Polynomial.coeff_C_of_ne_zero hm⟩
  invFun p := (p.1 : Polynomial R).coeff 0
  left_inv r := by simp
  right_inv p := by
    ext1; ext1; ext m
    rcases m with _ | m
    · simp
    · simp [p.2 (m + 1) (Nat.succ_ne_zero m), Polynomial.coeff_C_succ]
  map_mul' a b := by ext1; ext1; simp [map_mul]
  map_add' a b := by ext1; ext1; simp [map_add]

noncomputable def blowupMor {R : Type*} [CommRing R] (I : Ideal R) :
    Proj (reesPiece I) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (reesPiece I) ≫
    Spec.map (CommRingCat.ofHom (reesZeroRingEquiv I).toRingHom)

noncomputable def blowupGlobalRingHom {R : Type*} [CommRing R] (I : Ideal R) :
    R →+* ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (blowupMor I).appTop).hom

noncomputable abbrev blowupBaseChange {R : Type*} [CommRing R] (I J : Ideal R) (n : ℕ) : Scheme :=
  Limits.pullback (blowupMor I) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))

noncomputable def blowupBaseChangeMap {R : Type*} [CommRing R] (I J : Ideal R) (n : ℕ) :
    blowupBaseChange I J n ⟶ blowupBaseChange I J (n + 1) :=
  Limits.pullback.lift
    (Limits.pullback.fst (blowupMor I) _)
    (Limits.pullback.snd (blowupMor I) _ ≫
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)))))
    (by
      rw [Category.assoc, ← Spec.map_comp]
      have hfac : CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))) ≫
          CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))) =
          CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)) := by
        ext x; rfl
      rw [hfac]
      exact Limits.pullback.condition)

noncomputable def tensorQuotMap {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) :
    letI := RingHom.toAlgebra (blowupGlobalRingHom I)
    ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⊗[R] (R ⧸ (J ^ (n + 1))) →+*
      ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⊗[R] (R ⧸ (J ^ n)) :=
  letI := RingHom.toAlgebra (blowupGlobalRingHom I)
  (Algebra.TensorProduct.map (AlgHom.id R _)
    (Ideal.Quotient.liftₐ (J ^ (n + 1)) (Algebra.ofId R (R ⧸ (J ^ n)))
      (fun x hx => by
        simpa [Ideal.Quotient.eq_zero_iff_mem] using Ideal.pow_le_pow_right (Nat.le_succ n) hx))).toRingHom

noncomputable def tensorQuotLimit {R : Type} [CommRing R] (I J : Ideal R) : Type :=
  letI := RingHom.toAlgebra (blowupGlobalRingHom I)
  { f : (n : ℕ) → ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⊗[R] (R ⧸ (J ^ n)) //
    ∀ n, tensorQuotMap I J n (f (n + 1)) = f n }

noncomputable def schemeQuotLimit {R : Type} [CommRing R] (I J : Ideal R) : Type :=
  { g : (n : ℕ) → ↥(Γ(blowupBaseChange I J n, ⊤) : CommRingCat) //
    ∀ n, (blowupBaseChangeMap I J n).appTop (g (n + 1)) = g n }

noncomputable def baseChangeSndRingHom {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) :
    (R ⧸ J ^ n) →+* ↥(Γ(blowupBaseChange I J n, ⊤) : CommRingCat) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J ^ n))).inv ≫
    (Limits.pullback.snd (blowupMor I) _).appTop).hom

noncomputable def baseChangeBaseRingHom {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) :
    R →+* ↥(Γ(blowupBaseChange I J n, ⊤) : CommRingCat) :=
  (baseChangeSndRingHom I J n).comp (Ideal.Quotient.mk (J ^ n))

noncomputable def baseChangeFstAlgHom {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) :
    letI := RingHom.toAlgebra (blowupGlobalRingHom I)
    letI := RingHom.toAlgebra (baseChangeBaseRingHom I J n)
    ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) →ₐ[R] ↥(Γ(blowupBaseChange I J n, ⊤) : CommRingCat) :=
  letI := RingHom.toAlgebra (blowupGlobalRingHom I)
  letI := RingHom.toAlgebra (baseChangeBaseRingHom I J n)
  { toRingHom := (Limits.pullback.fst (blowupMor I)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))).appTop.hom
    commutes' := fun r => by
      change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (blowupMor I).appTop ≫
          (Limits.pullback.fst (blowupMor I) _).appTop).hom r =
        ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J ^ n))).inv ≫
          (Limits.pullback.snd (blowupMor I) _).appTop).hom (Ideal.Quotient.mk (J ^ n) r)
      have hcomp : (blowupMor I).appTop ≫ (Limits.pullback.fst (blowupMor I)
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))).appTop =
          (Limits.pullback.fst (blowupMor I)
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)))) ≫
            blowupMor I).appTop := rfl
      rw [hcomp, Limits.pullback.condition]
      have hcomp2 : (Limits.pullback.snd (blowupMor I)
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)))) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)))).appTop =
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)))).appTop ≫
          (Limits.pullback.snd (blowupMor I) _).appTop := rfl
      rw [hcomp2, ← Category.assoc, (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)))).symm]
      rfl }

noncomputable def baseChangeSndAlgHom {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) :
    letI := RingHom.toAlgebra (baseChangeBaseRingHom I J n)
    (R ⧸ J ^ n) →ₐ[R] ↥(Γ(blowupBaseChange I J n, ⊤) : CommRingCat) :=
  letI := RingHom.toAlgebra (baseChangeBaseRingHom I J n)
  { toRingHom := baseChangeSndRingHom I J n
    commutes' := fun _ => rfl }

noncomputable def baseChangeLevelMap {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) :
    letI := RingHom.toAlgebra (blowupGlobalRingHom I)
    ↥(Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⊗[R] (R ⧸ (J ^ n)) →+*
      ↥(Γ(blowupBaseChange I J n, ⊤) : CommRingCat) :=
  letI := RingHom.toAlgebra (blowupGlobalRingHom I)
  letI := RingHom.toAlgebra (baseChangeBaseRingHom I J n)
  (Algebra.TensorProduct.productMap (baseChangeFstAlgHom I J n) (baseChangeSndAlgHom I J n)).toRingHom

noncomputable def canonicalLimitMap {R : Type} [CommRing R] (I J : Ideal R) :
    tensorQuotLimit I J → schemeQuotLimit I J :=
  fun f =>
    letI := RingHom.toAlgebra (blowupGlobalRingHom I)
    ⟨fun n => baseChangeLevelMap I J n (f.1 n), fun n => by
      have hcomm : ∀ x, (blowupBaseChangeMap I J n).appTop (baseChangeLevelMap I J (n + 1) x) =
          baseChangeLevelMap I J n (tensorQuotMap I J n x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | tmul a b =>
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
          have hfst_mor : blowupBaseChangeMap I J n ≫
              Limits.pullback.fst (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))))) =
              Limits.pullback.fst (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)))) := by
            unfold blowupBaseChangeMap
            exact Limits.pullback.lift_fst _ _ _
          have hfst : ((blowupBaseChangeMap I J n).appTop)
              (((Limits.pullback.fst (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))))).appTop) a) =
              ((Limits.pullback.fst (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))).appTop) a := by
            have hcomp : (Limits.pullback.fst (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))))).appTop ≫
                (blowupBaseChangeMap I J n).appTop =
                (Limits.pullback.fst (blowupMor I)
                  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))).appTop := by
              rw [← Scheme.Hom.comp_appTop, hfst_mor]
            exact congrArg (fun (φ : (Γ(Proj (reesPiece I), ⊤) : CommRingCat) ⟶
                (Γ(blowupBaseChange I J n, ⊤) : CommRingCat)) => φ a) hcomp
          have hsnd_mor : blowupBaseChangeMap I J n ≫
              Limits.pullback.snd (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))))) =
              Limits.pullback.snd (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n)))) ≫
              Spec.map (CommRingCat.ofHom
                (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) :
                  (R ⧸ J ^ (n + 1)) →+* (R ⧸ J ^ n))) := by
            unfold blowupBaseChangeMap
            exact Limits.pullback.lift_snd _ _ _
          have hsnd_app : (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J ^ (n + 1)))).inv ≫
              (Limits.pullback.snd (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))))).appTop ≫
              (blowupBaseChangeMap I J n).appTop =
              CommRingCat.ofHom
                (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) :
                  (R ⧸ J ^ (n + 1)) →+* (R ⧸ J ^ n)) ≫
              (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J ^ n))).inv ≫
              (Limits.pullback.snd (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))).appTop := by
            rw [← Scheme.Hom.comp_appTop, hsnd_mor, Scheme.Hom.comp_appTop]
            have hnat := (Scheme.ΓSpecIso_inv_naturality
              (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) :
                (R ⧸ J ^ (n + 1)) →+* (R ⧸ J ^ n)))).symm
            rw [← Category.assoc, hnat, Category.assoc]
          have hsnd : ((blowupBaseChangeMap I J n).appTop)
              (baseChangeSndRingHom I J (n + 1) (Ideal.Quotient.mk (J ^ (n + 1)) r)) =
              baseChangeSndRingHom I J n (Ideal.Quotient.mk (J ^ n) r) :=
            congrArg (fun φ => φ.hom (Ideal.Quotient.mk (J ^ (n + 1)) r)) hsnd_app
          have hlhs : baseChangeLevelMap I J (n + 1) (a ⊗ₜ[R] Ideal.Quotient.mk (J ^ (n + 1)) r) =
              ((Limits.pullback.fst (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))))).appTop a) *
              baseChangeSndRingHom I J (n + 1) (Ideal.Quotient.mk (J ^ (n + 1)) r) := by
            let _ := RingHom.toAlgebra (baseChangeBaseRingHom I J (n + 1))
            exact Algebra.TensorProduct.productMap_apply_tmul
              (baseChangeFstAlgHom I J (n + 1)) (baseChangeSndAlgHom I J (n + 1))
              a (Ideal.Quotient.mk (J ^ (n + 1)) r)
          have htq : tensorQuotMap I J n (a ⊗ₜ[R] Ideal.Quotient.mk (J ^ (n + 1)) r) =
              a ⊗ₜ[R] Ideal.Quotient.mk (J ^ n) r := by
            unfold tensorQuotMap
            exact Algebra.TensorProduct.map_tmul _ _ a (Ideal.Quotient.mk (J ^ (n + 1)) r)
          have hrhs : baseChangeLevelMap I J n (a ⊗ₜ[R] Ideal.Quotient.mk (J ^ n) r) =
              ((Limits.pullback.fst (blowupMor I)
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))).appTop a) *
              baseChangeSndRingHom I J n (Ideal.Quotient.mk (J ^ n) r) := by
            let _ := RingHom.toAlgebra (baseChangeBaseRingHom I J n)
            exact Algebra.TensorProduct.productMap_apply_tmul
              (baseChangeFstAlgHom I J n) (baseChangeSndAlgHom I J n)
              a (Ideal.Quotient.mk (J ^ n) r)
          calc (blowupBaseChangeMap I J n).appTop
                (baseChangeLevelMap I J (n + 1) (a ⊗ₜ[R] Ideal.Quotient.mk (J ^ (n + 1)) r))
              = (blowupBaseChangeMap I J n).appTop
                  (((Limits.pullback.fst (blowupMor I)
                    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))))).appTop a) *
                  baseChangeSndRingHom I J (n + 1) (Ideal.Quotient.mk (J ^ (n + 1)) r)) :=
                congrArg ((blowupBaseChangeMap I J n).appTop) hlhs
            _ = ((blowupBaseChangeMap I J n).appTop
                  ((Limits.pullback.fst (blowupMor I)
                    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))))).appTop a)) *
                  ((blowupBaseChangeMap I J n).appTop
                    (baseChangeSndRingHom I J (n + 1) (Ideal.Quotient.mk (J ^ (n + 1)) r))) :=
                map_mul _ _ _
            _ = ((Limits.pullback.fst (blowupMor I)
                    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))))).appTop a) *
                  baseChangeSndRingHom I J n (Ideal.Quotient.mk (J ^ n) r) := by
                rw [hfst, hsnd]
            _ = baseChangeLevelMap I J n (a ⊗ₜ[R] Ideal.Quotient.mk (J ^ n) r) := hrhs.symm
            _ = baseChangeLevelMap I J n
                  (tensorQuotMap I J n (a ⊗ₜ[R] Ideal.Quotient.mk (J ^ (n + 1)) r)) :=
                congrArg (baseChangeLevelMap I J n) htq.symm
      exact (hcomm (f.1 (n + 1))).trans (congrArg (baseChangeLevelMap I J n) (f.2 n))⟩

theorem main :
    (∀ (R : Type) [CommRing R] (I : Ideal R), I.FG →
      @Module.Finite R _ _ _ (RingHom.toAlgebra (blowupGlobalRingHom I)).toModule) ∧
    (∀ (R : Type) [CommRing R] (I J : Ideal R), I.FG → J.FG → J ≤ I →
      Function.Bijective (canonicalLimitMap I J)) := by
  sorry

end OMA.S_mo_491169
