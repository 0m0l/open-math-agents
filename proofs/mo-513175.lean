import OMAStatements.S_mo_513175
import Mathlib

namespace OMA.W3003

open Polynomial

section Alg

variable {K : Type*} [Field K]

noncomputable def sig : K[X] →+* K[X] := (Polynomial.aeval (R := K) (-X : K[X])).toRingHom

theorem sig_C (a : K) : sig (C a) = C a := by simp [sig]

theorem sig_X : sig (X : K[X]) = -X := by simp [sig]

theorem sig_sig (f : K[X]) : sig (sig f) = f := by
  have h : (sig (K := K)).comp sig = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a; simp [sig_C]
    · simp [sig_X]
  exact RingHom.congr_fun h f

abbrev LA (K : Type*) [Field K] := Localization.Away (X : K[X])

noncomputable def loc : K[X] →+* LA K := algebraMap K[X] (LA K)

theorem isUnit_locX : IsUnit (loc (X : K[X])) := IsLocalization.Away.algebraMap_isUnit _

noncomputable def sig' : LA K →+* LA K :=
  IsLocalization.Away.lift (X : K[X]) (g := loc.comp sig) (by
    simp only [RingHom.comp_apply, sig_X, map_neg]; exact (isUnit_locX).neg)

theorem sig'_loc (f : K[X]) : sig' (loc f) = loc (sig f) := by
  simp [sig', loc]

noncomputable def phi1 : K[X] →+* K[X] × LA K := RingHom.prod (RingHom.id _) loc

noncomputable def phi2 : K[X] →+* K[X] × LA K := RingHom.prod (RingHom.id _) (loc.comp sig)

noncomputable def tau : K[X] × LA K →+* K[X] × LA K :=
  RingHom.prod (RingHom.fst _ _) (sig'.comp (RingHom.snd _ _))

theorem tau_phi1 : tau.comp (phi1 (K := K)) = phi2 :=
  RingHom.ext fun f => Prod.ext rfl (by simp [tau, phi1, phi2, sig'_loc])

theorem tau_phi2 : tau.comp (phi2 (K := K)) = phi1 :=
  RingHom.ext fun f => Prod.ext rfl (by simp [tau, phi1, phi2, sig'_loc, sig_sig])

theorem fst_phi1 : (RingHom.fst _ _).comp (phi1 (K := K)) = RingHom.id _ := RingHom.ext fun _ => rfl

theorem fst_phi2 : (RingHom.fst _ _).comp (phi2 (K := K)) = RingHom.id _ := RingHom.ext fun _ => rfl

theorem snd_phi1 : (RingHom.snd _ _).comp (phi1 (K := K)) = loc := RingHom.ext fun _ => rfl

theorem snd_phi2 : (RingHom.snd _ _).comp (phi2 (K := K)) = loc.comp sig := RingHom.ext fun _ => rfl

variable {Cr : Type*} [CommRing Cr]

theorem fact_idem (ψ : K[X] × LA K →+* Cr) : ψ (1, 0) * ψ (1, 0) = ψ (1, 0) := by
  rw [← map_mul]; simp

theorem fact_one_sub (ψ : K[X] × LA K →+* Cr) : 1 - ψ (1, 0) = ψ (0, 1) := by
  rw [← map_one ψ, ← map_sub]; congr 1; ext <;> simp

theorem fact1 (ψ : K[X] × LA K →+* Cr) (f : K[X]) :
    ψ (1, 0) * ψ (phi1 f) = ψ (1, 0) * ψ (phi2 f) := by
  rw [← map_mul, ← map_mul]; congr 1; ext <;> simp [phi1, phi2]

theorem fact2 (ψ : K[X] × LA K →+* Cr) (f : K[X]) :
    (1 - ψ (1, 0)) * ψ (phi2 f) = (1 - ψ (1, 0)) * ψ (phi1 (sig f)) := by
  rw [fact_one_sub, ← map_mul, ← map_mul]; congr 1

theorem fact3 (ψ : K[X] × LA K →+* Cr) :
    (1 - ψ (1, 0)) * ψ (phi1 X) * ψ (0, IsLocalization.Away.invSelf (X : K[X])) =
      1 - ψ (1, 0) := by
  rw [fact_one_sub, ← map_mul, ← map_mul]; congr 1; ext <;> simp [phi1, loc]

theorem fact4 (ψ : K[X] × LA K →+* Cr) :
    (1 - ψ (1, 0)) * ψ (0, IsLocalization.Away.invSelf (X : K[X])) =
      ψ (0, IsLocalization.Away.invSelf (X : K[X])) := by
  rw [fact_one_sub, ← map_mul]; congr 1; ext <;> simp

theorem fact_half (h2 : (2 : K) ≠ 0) (ψ : K[X] × LA K →+* Cr) :
    ψ (phi1 (Polynomial.C (2⁻¹ : K))) * 2 = 1 := by
  have e : Polynomial.C (2⁻¹ : K) * 2 = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul, inv_mul_cancel₀ h2,
      Polynomial.C_1]
  have := congrArg (fun z => ψ (phi1 z)) e
  simp only [map_mul, map_one] at this
  rwa [map_ofNat phi1 2, map_ofNat ψ 2] at this

theorem ring_key (e e' x y w' t : Cr) (ie' : e' * e' = e') (r1 : e * x = e * y)
    (r2' : (1 - e') * y = (1 - e') * (-x)) (r3' : (1 - e') * x * w' = 1 - e')
    (ht : t * 2 = 1) : e * (1 - e') = 0 := by
  have h2dx : 2 * (e * (1 - e') * x) = 0 := by
    linear_combination (1 - e') * r1 + e * r2'
  have hdx : e * (1 - e') * x = 0 := by
    calc e * (1 - e') * x = t * 2 * (e * (1 - e') * x) := by rw [ht, one_mul]
      _ = t * (2 * (e * (1 - e') * x)) := by ring
      _ = 0 := by rw [h2dx, mul_zero]
  linear_combination (1 - e') * w' * hdx - e * (1 - e') * r3' - e * ie'

theorem inj_alg (h2 : (2 : K) ≠ 0) (ψ ψ' : K[X] × LA K →+* Cr)
    (h1 : ψ.comp phi1 = ψ'.comp phi1) (h2' : ψ.comp phi2 = ψ'.comp phi2) : ψ = ψ' := by
  have H1 : ∀ f, ψ (phi1 f) = ψ' (phi1 f) := fun f => RingHom.congr_fun h1 f
  have H2 : ∀ f, ψ (phi2 f) = ψ' (phi2 f) := fun f => RingHom.congr_fun h2' f
  have ie := fact_idem ψ
  have ie' := fact_idem ψ'
  have r1 := fact1 ψ X
  have r1' := fact1 ψ' X
  rw [← H1, ← H2] at r1'
  have r2 := fact2 ψ X
  have r2' := fact2 ψ' X
  rw [sig_X, map_neg, map_neg] at r2 r2'
  rw [← H1, ← H2] at r2'
  have r3 := fact3 ψ
  have r3' := fact3 ψ'
  rw [← H1] at r3'
  have ht := fact_half h2 ψ
  have k1 := ring_key (ψ (1, 0)) (ψ' (1, 0)) _ _ _ _ ie' r1 r2' r3' ht
  have k2 := ring_key (ψ' (1, 0)) (ψ (1, 0)) _ _ _ _ ie r1' r2 r3 ht
  have hee : ψ (1, 0) = ψ' (1, 0) := by linear_combination k1 - k2
  have r4 := fact4 ψ
  have r4' := fact4 ψ'
  rw [← hee] at r3' r4'
  have hw : ψ (0, IsLocalization.Away.invSelf (X : K[X])) =
      ψ' (0, IsLocalization.Away.invSelf (X : K[X])) := by
    linear_combination -r4 - ψ (0, IsLocalization.Away.invSelf (X : K[X])) * r3' +
      ψ' (0, IsLocalization.Away.invSelf (X : K[X])) * r3 + r4'
  apply RingHom.ext
  rintro ⟨a, b⟩
  obtain ⟨n, c, hb⟩ := IsLocalization.Away.surj (X : K[X]) b
  have hdec : ((a, b) : K[X] × LA K) = (1, 0) * phi1 a +
      (0, 1) * phi1 c * (0, IsLocalization.Away.invSelf (X : K[X])) ^ n := by
    ext
    · simp [phi1]
    · simp [phi1, loc]
      rw [← hb, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  simp only [hdec, map_add, map_mul, map_pow]
  rw [← fact_one_sub, ← fact_one_sub, hee, H1, H1, hw]

noncomputable def comb {S : Type*} [Ring S] (ε : Cr) (hε : ε * ε = ε) (g h : S →+* Cr) :
    S →+* Cr where
  toFun z := ε * g z + (1 - ε) * h z
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul]
    linear_combination (-(g a * g b - g a * h b - h a * g b + h a * h b)) * hε
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; ring

theorem trans_alg (ψ1 ψ2 : K[X] × LA K →+* Cr) (h : ψ1.comp phi2 = ψ2.comp phi1) :
    ∃ ψ3 : K[X] × LA K →+* Cr, ψ3.comp phi1 = ψ1.comp phi1 ∧ ψ3.comp phi2 = ψ2.comp phi2 := by
  have ie1 := fact_idem ψ1
  have ie2 := fact_idem ψ2
  have H : ∀ f, ψ1 (phi2 f) = ψ2 (phi1 f) := fun f => RingHom.congr_fun h f
  let αf : K[X] × LA K →+* Cr := (ψ1.comp phi1).comp (RingHom.fst _ _)
  refine ⟨comb (ψ1 (1, 0)) ie1 (comb (ψ2 (1, 0)) ie2 αf ψ2) (comb (ψ2 (1, 0)) ie2 ψ1 αf),
    RingHom.ext fun f => ?_, RingHom.ext fun f => ?_⟩
  · have F1 := fact1 ψ1 f
    rw [H] at F1
    show ψ1 (1, 0) * (ψ2 (1, 0) * ψ1 (phi1 f) + (1 - ψ2 (1, 0)) * ψ2 (phi1 f)) +
      (1 - ψ1 (1, 0)) * (ψ2 (1, 0) * ψ1 (phi1 f) + (1 - ψ2 (1, 0)) * ψ1 (phi1 f)) =
        ψ1 (phi1 f)
    linear_combination (-(1 - ψ2 (1, 0))) * F1
  · have F1 := fact1 ψ1 f
    have F2 := fact1 ψ2 f
    have F3 := fact2 ψ1 (sig f)
    rw [sig_sig] at F3
    have F4 := fact2 ψ2 f
    rw [← H] at F4
    show ψ1 (1, 0) * (ψ2 (1, 0) * ψ1 (phi1 f) + (1 - ψ2 (1, 0)) * ψ2 (phi2 f)) +
      (1 - ψ1 (1, 0)) * (ψ2 (1, 0) * ψ1 (phi2 f) + (1 - ψ2 (1, 0)) * ψ1 (phi1 f)) =
        ψ2 (phi2 f)
    rw [← H] at F2
    linear_combination ψ2 (1, 0) * F1 + F2 - (1 - ψ1 (1, 0)) * F4 - (1 - ψ2 (1, 0)) * F3

end Alg

end OMA.W3003
namespace OMA.W3003

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

section Sch

universe u

theorem rep {T : Scheme.{u}} {B : CommRingCat.{u}} (r : T ⟶ Spec B) :
    ∃ x : B ⟶ Γ(T, ⊤), r = T.toSpecΓ ≫ Spec.map x := by
  refine ⟨(Scheme.ΓSpecIso B).inv ≫ r.appTop, ?_⟩
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality r, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem inj {T : Scheme.{u}} {B : CommRingCat.{u}} (x y : B ⟶ Γ(T, ⊤))
    (h : T.toSpecΓ ≫ Spec.map x = T.toSpecΓ ≫ Spec.map y) : x = y := by
  have := congrArg (fun m => m.appTop) h
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality] at this
  exact (cancel_epi _).1 this

theorem imm_of_pb {U R X : Scheme.{u}} (p1 p2 : R ⟶ U) (q : U ⟶ X) (h : IsPullback p1 p2 q q) :
    IsImmersion (prod.lift p1 p2) := by
  let k : U ⨯ U ⟶ pullback (q ≫ terminal.from X) (q ≫ terminal.from X) :=
    pullback.lift prod.fst prod.snd (terminal.hom_ext _ _)
  have hk : prod.lift p1 p2 ≫ k = h.isoPullback.hom ≫ pullback.mapDesc q q (terminal.from X) := by
    apply pullback.hom_ext
    · simp [k, pullback.mapDesc, pullback.map, pullback.lift_fst]
      exact prod.lift_fst _ _
    · simp [k, pullback.mapDesc, pullback.map, pullback.lift_snd]
      exact prod.lift_snd _ _
  have : IsImmersion (prod.lift p1 p2 ≫ k) := by rw [hk]; infer_instance
  exact IsImmersion.of_comp _ k

end Sch

end OMA.W3003
namespace OMA.W3003

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

section Main

universe u

variable {K : Type u} [Field K]

theorem lociso_oi {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] : IsLocalIso f :=
  ⟨fun _ => ⟨⊤, trivial, inferInstance⟩⟩

theorem lociso_of (φ : K[X] →+* K[X] × LA K) (hfst : (RingHom.fst _ _).comp φ = RingHom.id _)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom ((RingHom.snd _ _).comp φ)))] :
    IsLocalIso (Spec.map (CommRingCat.ofHom φ)) := by
  suffices H : IsLocalIso (coprodSpec K[X] (LA K) ≫ Spec.map (CommRingCat.ofHom φ)) by
    have h0 : IsLocalIso (inv (coprodSpec K[X] (LA K))) := lociso_oi _
    have hM : MorphismProperty.IsMultiplicative @IsLocalIso.{u} := inferInstance
    have := hM.toIsStableUnderComposition
    have := MorphismProperty.comp_mem @IsLocalIso _ _ h0 H
    simpa using this
  apply IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{_, 0} _ _)
  rintro (⟨⟩ | ⟨⟩)
  · show IsLocalIso (coprod.inl ≫ coprodSpec K[X] (LA K) ≫ Spec.map (CommRingCat.ofHom φ))
    rw [coprodSpec_inl_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfst,
      CommRingCat.ofHom_id, Spec.map_id]
    exact lociso_oi _
  · show IsLocalIso (coprod.inr ≫ coprodSpec K[X] (LA K) ≫ Spec.map (CommRingCat.ofHom φ))
    rw [coprodSpec_inr_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact lociso_oi _

theorem lociso1 : IsLocalIso (Spec.map (CommRingCat.ofHom (phi1 (K := K)))) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((RingHom.snd _ _).comp (phi1 (K := K))))) := by
    rw [snd_phi1]
    exact IsOpenImmersion.of_isLocalization (S := LA K) (X : K[X])
  exact lociso_of phi1 fst_phi1

theorem sig_iso : IsIso (CommRingCat.ofHom (sig (K := K))) :=
  ⟨⟨CommRingCat.ofHom sig, CommRingCat.hom_ext (RingHom.ext fun f => by simp [sig_sig]),
    CommRingCat.hom_ext (RingHom.ext fun f => by simp [sig_sig])⟩⟩

theorem lociso2 : IsLocalIso (Spec.map (CommRingCat.ofHom (phi2 (K := K)))) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((RingHom.snd _ _).comp (phi2 (K := K))))) := by
    rw [snd_phi2, CommRingCat.ofHom_comp, Spec.map_comp]
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (loc (K := K)))) :=
      IsOpenImmersion.of_isLocalization (S := LA K) (X : K[X])
    have := sig_iso (K := K)
    infer_instance
  exact lociso_of phi2 fst_phi2

theorem equiv_rel (T : Scheme.{u}) :
    Equivalence (OMA.S_mo_513175.Rel (T := T) (Spec.map (CommRingCat.ofHom (phi1 (K := K))))
      (Spec.map (CommRingCat.ofHom phi2))) := by
  constructor
  · intro a
    refine ⟨a ≫ Spec.map (CommRingCat.ofHom (RingHom.fst _ _)), ?_, ?_⟩
    · rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fst_phi1,
        CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    · rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fst_phi2,
        CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  · intro a b hab
    obtain ⟨r, h1, h2⟩ := hab
    refine ⟨r ≫ Spec.map (CommRingCat.ofHom tau), ?_, ?_⟩
    · rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, tau_phi1]
      exact h2
    · rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, tau_phi2]
      exact h1
  · intro a b c hab hbc
    obtain ⟨r1, ha, hb⟩ := hab
    obtain ⟨r2, hb', hc⟩ := hbc
    obtain ⟨x1, rfl⟩ := rep r1
    obtain ⟨x2, rfl⟩ := rep r2
    have key : CommRingCat.ofHom phi2 ≫ x1 = CommRingCat.ofHom phi1 ≫ x2 := by
      apply inj
      rw [Spec.map_comp, Spec.map_comp, ← Category.assoc, ← Category.assoc, hb, hb']
    obtain ⟨ψ3, e1, e2⟩ := trans_alg x1.hom x2.hom (by
      have := congrArg CommRingCat.Hom.hom key
      simpa using this)
    refine ⟨T.toSpecΓ ≫ Spec.map
      (CommRingCat.ofHom ψ3 : CommRingCat.of (K[X] × LA K) ⟶ Γ(T, ⊤)), ?_, ?_⟩
    · rw [← ha, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      simpa using e1
    · rw [← hc, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      simpa using e2

theorem mono_lift (h2 : (2 : K) ≠ 0) :
    Mono (prod.lift (Spec.map (CommRingCat.ofHom (phi1 (K := K))))
      (Spec.map (CommRingCat.ofHom phi2))) := by
  constructor
  intro T g h hgh
  obtain ⟨x, rfl⟩ := rep g
  obtain ⟨y, rfl⟩ := rep h
  have e1 := congrArg (· ≫ prod.fst) hgh
  have e2 := congrArg (· ≫ prod.snd) hgh
  simp only [Category.assoc] at e1 e2
  rw [prod.lift_fst, ← Spec.map_comp, ← Spec.map_comp] at e1
  rw [prod.lift_snd, ← Spec.map_comp, ← Spec.map_comp] at e2
  have k1 := congrArg CommRingCat.Hom.hom (inj _ _ e1)
  have k2 := congrArg CommRingCat.Hom.hom (inj _ _ e2)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at k1 k2
  have hxy : x = y := CommRingCat.hom_ext (inj_alg h2 x.hom y.hom k1 k2)
  rw [hxy]

theorem ev_sig : (Polynomial.evalRingHom (0 : K)).comp sig = Polynomial.evalRingHom 0 := by
  apply Polynomial.ringHom_ext
  · intro a; simp [sig_C]
  · simp [sig_X]

theorem not_imm : ¬ IsImmersion (prod.lift (Spec.map (CommRingCat.ofHom (phi1 (K := K))))
      (Spec.map (CommRingCat.ofHom phi2))) := by
  intro himm
  have hdom : IsDomain (LA K) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  have E1 : Spec.map (CommRingCat.ofHom (RingHom.snd K[X] (LA K))) ≫
      prod.lift (Spec.map (CommRingCat.ofHom (phi1 (K := K)))) (Spec.map (CommRingCat.ofHom phi2)) =
      Spec.map (CommRingCat.ofHom loc) ≫
        prod.lift (𝟙 (Spec (CommRingCat.of K[X]))) (Spec.map (CommRingCat.ofHom sig)) := by
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, Category.comp_id,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, snd_phi1]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, ← Spec.map_comp,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, snd_phi2]
  have E2 : Spec.map (CommRingCat.ofHom (RingHom.fst K[X] (LA K))) ≫
      prod.lift (Spec.map (CommRingCat.ofHom (phi1 (K := K)))) (Spec.map (CommRingCat.ofHom phi2)) =
      prod.lift (𝟙 (Spec (CommRingCat.of K[X]))) (𝟙 _) := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, fst_phi1, CommRingCat.ofHom_id, Spec.map_id]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, fst_phi2, CommRingCat.ofHom_id, Spec.map_id]
  have E3 : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
      prod.lift (𝟙 (Spec (CommRingCat.of K[X]))) (Spec.map (CommRingCat.ofHom sig)) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
        prod.lift (𝟙 (Spec (CommRingCat.of K[X]))) (𝟙 _) := by
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, Category.comp_id,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ev_sig]
  let ξ : Spec (CommRingCat.of (LA K)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (LA K))
  let pt : Spec (CommRingCat.of K) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  have hη := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (RingHom.snd K[X] (LA K))))
    (prod.lift (Spec.map (CommRingCat.ofHom (phi1 (K := K)))) (Spec.map (CommRingCat.ofHom phi2)))
    ξ
  rw [E1, Scheme.Hom.comp_apply] at hη
  have ho := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (RingHom.fst K[X] (LA K))))
    (prod.lift (Spec.map (CommRingCat.ofHom (phi1 (K := K)))) (Spec.map (CommRingCat.ofHom phi2)))
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) pt)
  rw [E2, ← Scheme.Hom.comp_apply, ← E3, Scheme.Hom.comp_apply] at ho
  have hbase : Spec.map (CommRingCat.ofHom (loc (K := K))) ξ ⤳
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) pt := by
    apply (PrimeSpectrum.le_iff_specializes _ _).1
    intro z hz
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hz
    have hz' : loc z = 0 := Ideal.mem_bot.1 hz
    have hinj : Function.Injective (loc (K := K)) := IsLocalization.injective (LA K)
      (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
    have hz0 : z = 0 := hinj (hz'.trans (map_zero _).symm)
    rw [hz0]
    exact Ideal.zero_mem _
  have hsp := hbase.map (Scheme.Hom.continuous
    (prod.lift (𝟙 (Spec (CommRingCat.of K[X]))) (Spec.map (CommRingCat.ofHom sig))))
  rw [hη, ho] at hsp
  have hsp2 := ((Scheme.Hom.isEmbedding _).isInducing.specializes_iff).1 hsp
  have hle := (PrimeSpectrum.le_iff_specializes _ _).2 hsp2
  have hmem : ((1, 0) : K[X] × LA K) ∈
      (Spec.map (CommRingCat.ofHom (RingHom.snd K[X] (LA K))) ξ).asIdeal := by
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    simp
  have h3 : Polynomial.evalRingHom (0 : K) ((1, 0) : K[X] × LA K).1 ∈ (⊥ : Ideal K) :=
    hle hmem
  simp at h3

theorem disproof_gen (h2 : (2 : K) ≠ 0) : ¬ (type_of% @OMA.S_mo_513175.main.{u}) := by
  intro hmain
  obtain ⟨X, q, -, -, hpb⟩ := hmain (Spec (CommRingCat.of K[X]))
    (Spec (CommRingCat.of (K[X] × LA K))) (Spec.map (CommRingCat.ofHom (phi1 (K := K))))
    (Spec.map (CommRingCat.ofHom phi2)) inferInstance inferInstance (mono_lift h2)
    (fun T => equiv_rel T) lociso1 lociso2
  exact not_imm (imm_of_pb _ _ q hpb)

end Main

end OMA.W3003
namespace OMA.W3003

theorem two_ne_zero_ulift.{u} : (2 : ULift.{u} ℚ) ≠ 0 := by
  intro h
  have := congrArg ULift.down h
  norm_num at this

theorem aux513.{u} : ¬ (type_of% @OMA.S_mo_513175.main.{u}) :=
  disproof_gen (K := ULift.{u} ℚ) two_ne_zero_ulift

end OMA.W3003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513175.main) := OMA.W3003.aux513
