import OMAStatements.S_mo_270348
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Limits ZeroObject Pretriangulated
open OMA.S_mo_270348

namespace OMA.X311w3d

section gen
variable {C D : Type*} [Category C] [Category D]

def itr {X : C} (x : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => itr x n ≫ x

theorem map_itr (G : C ⥤ D) {X : C} (x : X ⟶ X) (n : ℕ) : G.map (itr x n) = itr (G.map x) n := by
  induction n with
  | zero => simp [itr]
  | succ n ih => simp [itr, ih]

theorem itr_conj {X Y : C} (e : X ≅ Y) (g : Y ⟶ Y) (n : ℕ) :
    itr (e.hom ≫ g ≫ e.inv) n = e.hom ≫ itr g n ≫ e.inv := by
  induction n with
  | zero => simp [itr]
  | succ n ih => simp [itr, ih]

def SPR (C : Type*) [Category C] : Prop :=
  ∀ (X : C) (x : X ⟶ X), ∃ (n : ℕ) (y : X ⟶ X), itr x (n + 1) ≫ y = itr x n

theorem spr_of_ff (G : C ⥤ D) [G.Full] [G.Faithful] (h : SPR D) : SPR C := by
  intro X x
  obtain ⟨n, y, hy⟩ := h (G.obj X) (G.map x)
  refine ⟨n, G.preimage y, G.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, map_itr, map_itr, hy]

end gen

section fieldside
variable (R : Type) [CommRing R]

def Q1 : ObjectProperty (ModuleHomotopy R) :=
  fun Y => ∀ m : ℤ, IsNoetherian R (freeRankOne R ⟶ Y⟦m⟧)

def Q2 : ObjectProperty (ModuleHomotopy R) :=
  fun X => ∀ Y : ModuleHomotopy R, perfect R Y → ∀ m : ℤ, IsNoetherian R (X ⟶ Y⟦m⟧)

theorem noeth_of_subsingleton (M : Type) [AddCommGroup M] [Module R M] [Subsingleton M] :
    IsNoetherian R M := isNoetherian_of_finite R M

theorem mid_right (T : Triangle (ModuleHomotopy R)) (hT : T ∈ distTriang _) (Z : ModuleHomotopy R)
    (h1 : IsNoetherian R (Z ⟶ T.obj₁)) (h3 : IsNoetherian R (Z ⟶ T.obj₃)) :
    IsNoetherian R (Z ⟶ T.obj₂) := by
  refine isNoetherian_of_range_eq_ker (Linear.rightComp R Z T.mor₁) (Linear.rightComp R Z T.mor₂) ?_
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Linear.rightComp_apply]
  constructor
  · rintro ⟨g, rfl⟩
    rw [Category.assoc, comp_distTriang_mor_zero₁₂ T hT, Limits.comp_zero]
  · intro hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f hf
    exact ⟨g, hg.symm⟩

theorem mid_left (T : Triangle (ModuleHomotopy R)) (hT : T ∈ distTriang _) (Z : ModuleHomotopy R)
    (h1 : IsNoetherian R (T.obj₁ ⟶ Z)) (h3 : IsNoetherian R (T.obj₃ ⟶ Z)) :
    IsNoetherian R (T.obj₂ ⟶ Z) := by
  refine isNoetherian_of_range_eq_ker (Linear.leftComp R Z T.mor₂) (Linear.leftComp R Z T.mor₁) ?_
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Linear.leftComp_apply]
  constructor
  · rintro ⟨g, rfl⟩
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ T hT, Limits.zero_comp]
  · intro hf
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f hf
    exact ⟨g, hg.symm⟩

instance q1_iso : (Q1 R).IsClosedUnderIsomorphisms where
  of_iso e h m := by
    have := h m
    exact isNoetherian_of_linearEquiv
      (Linear.homCongr R (Iso.refl _) ((shiftFunctor _ m).mapIso e))

instance q2_iso : (Q2 R).IsClosedUnderIsomorphisms where
  of_iso e h Y hY m := by
    have := h Y hY m
    exact isNoetherian_of_linearEquiv (Linear.homCongr R e (Iso.refl _))

theorem q1_tri : (Q1 R).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun m => by
    have : Subsingleton (freeRankOne R ⟶ (0 : ModuleHomotopy R)⟦m⟧) :=
      ⟨fun a b => ((shiftFunctor _ m).map_isZero (isZero_zero _)).eq_of_tgt a b⟩
    exact noeth_of_subsingleton R _⟩
  isStableUnderShiftBy a := ⟨fun Y hY m => by
    have := hY (a + m)
    exact isNoetherian_of_linearEquiv
      (Linear.homCongr R (Iso.refl _) ((shiftFunctorAdd' _ a m (a + m) rfl).app Y))⟩
  ext₂' T hT h1 h3 := ObjectProperty.le_isoClosure _ _ (fun m =>
    mid_right R _ (Triangle.shift_distinguished T hT m) (freeRankOne R) (h1 m) (h3 m))

theorem q1_ret {A B : ModuleHomotopy R} (r : Retract A B) (hB : Q1 R B) : Q1 R A := by
  intro m
  have := hB m
  refine isNoetherian_of_surjective (Linear.rightComp R (freeRankOne R) ((shiftFunctor _ m).map r.r)) ?_
  rw [LinearMap.range_eq_top]
  intro f
  refine ⟨f ≫ (shiftFunctor _ m).map r.i, ?_⟩
  rw [Linear.rightComp_apply, Category.assoc, ← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id,
    Category.comp_id]

theorem q2_tri : (Q2 R).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun Y _ m => by
    have : Subsingleton ((0 : ModuleHomotopy R) ⟶ Y⟦m⟧) :=
      ⟨fun a b => (isZero_zero _).eq_of_src a b⟩
    exact noeth_of_subsingleton R _⟩
  isStableUnderShiftBy a := ⟨fun X hX Y hY m => by
    have := hX Y hY (m - a)
    let e : (Y⟦m - a⟧)⟦a⟧ ≅ Y⟦m⟧ := ((shiftFunctorAdd' _ (m - a) a m (by omega)).app Y).symm
    refine isNoetherian_of_surjective
      ((Linear.rightComp R _ e.hom).comp ((shiftFunctor (ModuleHomotopy R) a).mapLinearMap R)) ?_
    rw [LinearMap.range_eq_top]
    intro h
    refine ⟨(shiftFunctor (ModuleHomotopy R) a).preimage (h ≫ e.inv), ?_⟩
    show (shiftFunctor (ModuleHomotopy R) a).map
      ((shiftFunctor (ModuleHomotopy R) a).preimage (h ≫ e.inv)) ≫ e.hom = h
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  ext₂' T hT h1 h3 := ObjectProperty.le_isoClosure _ _ (fun Y hY m =>
    mid_left R T hT _ (h1 Y hY m) (h3 Y hY m))

theorem q2_ret {A B : ModuleHomotopy R} (r : Retract A B) (hB : Q2 R B) : Q2 R A := by
  intro Y hY m
  have := hB Y hY m
  refine isNoetherian_of_surjective (Linear.leftComp R _ r.i) ?_
  rw [LinearMap.range_eq_top]
  intro f
  refine ⟨r.r ≫ f, ?_⟩
  rw [Linear.leftComp_apply, ← Category.assoc, r.retract, Category.id_comp]

theorem perf_q1 (hbase : Q1 R (freeRankOne R)) (Y : ModuleHomotopy R) (hY : perfect R Y) :
    Q1 R Y :=
  hY (Q1 R) inferInstance (q1_tri R) (fun r hB => q1_ret R r hB) hbase

theorem perf_q2 (hbase : Q1 R (freeRankOne R)) (X : ModuleHomotopy R) (hX : perfect R X) :
    Q2 R X :=
  hX (Q2 R) inferInstance (q2_tri R) (fun r hB => q2_ret R r hB)
    (fun Y hY m => perf_q1 R hbase Y hY m)

theorem perf_end (hbase : Q1 R (freeRankOne R)) (X : ModuleHomotopy R) (hX : perfect R X) :
    IsNoetherian R (X ⟶ X) := by
  have := perf_q2 R hbase X hX X hX 0
  exact isNoetherian_of_linearEquiv
    (Linear.homCongr R (Iso.refl _) ((shiftFunctorZero (ModuleHomotopy R) ℤ).app X))

noncomputable abbrev S1 : CochainComplex (ModuleCat.{0} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)

theorem S1_zero (j : ℤ) (hj : j ≠ 0) : IsZero ((S1 R).X j) :=
  HomologicalComplex.isZero_single_obj_X _ 0 _ j hj

theorem noeth_X [IsNoetherianRing R] (j : ℤ) : IsNoetherian R ((S1 R).X j) := by
  by_cases hj : j = 0
  · subst hj
    exact isNoetherian_of_linearEquiv
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).symm.toLinearEquiv
  · have : Subsingleton ((S1 R).X j) := ModuleCat.isZero_iff_subsingleton.mp (S1_zero R j hj)
    exact noeth_of_subsingleton R _

def ev0 (C D : CochainComplex (ModuleCat.{0} R) ℤ) : (C ⟶ D) →ₗ[R] (C.X 0 ⟶ D.X 0) where
  toFun f := f.f 0
  map_add' f g := HomologicalComplex.add_f_apply f g 0
  map_smul' r f := HomologicalComplex.smul_f_apply r f 0

theorem ev0_inj (D : CochainComplex (ModuleCat.{0} R) ℤ) : Function.Injective (ev0 R (S1 R) D) := by
  intro f g h
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst hi; exact h
  · exact (S1_zero R i hi).eq_of_src _ _

theorem noeth_hom0 [IsNoetherianRing R] (N : ModuleCat.{0} R) [IsNoetherian R N] :
    IsNoetherian R ((S1 R).X 0 ⟶ N) := by
  have e1 : ((S1 R).X 0 ⟶ N) ≃ₗ[R] (ModuleCat.of R R ⟶ N) :=
    Linear.homCongr R (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R))
      (Iso.refl N)
  have e2 : (ModuleCat.of R R ⟶ N) ≃ₗ[R] (R →ₗ[R] N) := ModuleCat.homLinearEquiv
  have e3 : (R →ₗ[R] N) ≃ₗ[R] N := LinearMap.ringLmapEquivSelf R R N
  exact isNoetherian_of_linearEquiv (e1.trans (e2.trans e3)).symm

theorem base1 [IsNoetherianRing R] : Q1 R (freeRankOne R) := by
  intro m
  have h1 : IsNoetherian R ((S1 R).X 0 ⟶ ((S1 R)⟦m⟧).X 0) := by
    exact @noeth_hom0 R _ _ (((S1 R)⟦m⟧).X 0) (noeth_X R (0 + m))
  have h2 : IsNoetherian R (S1 R ⟶ (S1 R)⟦m⟧) := isNoetherian_of_injective _ (ev0_inj R _)
  have h3 : IsNoetherian R ((HomotopyCategory.quotient _ _).obj (S1 R) ⟶
      (HomotopyCategory.quotient _ _).obj ((S1 R)⟦m⟧)) := by
    refine isNoetherian_of_surjective
      ((HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).mapLinearMap R) ?_
    rw [LinearMap.range_eq_top]
    intro g
    exact (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).map_surjective g
  have h3' : IsNoetherian R (freeRankOne R ⟶ (shiftFunctor _ m ⋙
      HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).obj (S1 R)) := h3
  exact isNoetherian_of_linearEquiv (Linear.homCongr R (Iso.refl _)
    (((HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).commShiftIso m).app (S1 R)))

theorem perf_spr [IsArtinianRing R] (X : ModuleHomotopy R) (hX : perfect R X) (x : X ⟶ X) :
    ∃ (n : ℕ) (y : X ⟶ X), itr x (n + 1) ≫ y = itr x n := by
  have := perf_end R (base1 R) X hX
  have : IsArtinian R (X ⟶ X) := inferInstance
  let f : ℕ →o (Submodule R (X ⟶ X))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (LinearMap.range (Linear.leftComp R X (itr x n))), by
      refine monotone_nat_of_le_succ (fun n => ?_)
      change LinearMap.range (Linear.leftComp R X (itr x (n + 1))) ≤
        LinearMap.range (Linear.leftComp R X (itr x n))
      rintro _ ⟨g, rfl⟩
      exact ⟨x ≫ g, by simp [itr]⟩⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  have hmem : itr x n ∈ LinearMap.range (Linear.leftComp R X (itr x (n + 1))) := by
    have e := hn (n + 1) (Nat.le_succ n)
    change LinearMap.range (Linear.leftComp R X (itr x n)) =
      LinearMap.range (Linear.leftComp R X (itr x (n + 1))) at e
    rw [← e]
    exact ⟨𝟙 X, by simp⟩
  obtain ⟨y, hy⟩ := hmem
  exact ⟨n, y, hy⟩

theorem perf_SPR [IsArtinianRing R] : SPR (Perf R) := by
  intro X x
  obtain ⟨n, y, hy⟩ := perf_spr R X.obj X.property ((perfect R).ι.map x)
  refine ⟨n, (perfect R).ι.preimage y, (perfect R).ι.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, map_itr, map_itr, hy]

end fieldside

section tside
variable (T : Type) [CommRing T]

noncomputable def mulMap (s : T) : ModuleCat.of T T ⟶ ModuleCat.of T T :=
  ModuleCat.ofHom (LinearMap.mulLeft T s)

noncomputable def chi (s : T) : S1 T ⟶ S1 T :=
  (HomologicalComplex.single (ModuleCat.{0} T) (ComplexShape.up ℤ) 0).map (mulMap T s)

theorem f0_eq_of_quot (f g : S1 T ⟶ S1 T)
    (h : (HomotopyCategory.quotient _ _).map f = (HomotopyCategory.quotient _ _).map g) :
    f.f 0 = g.f 0 := by
  have H := HomotopyCategory.homotopyOfEq f g h
  have hc := H.comm 0
  have h1 : dNext 0 H.hom = 0 := by
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
    rw [(S1_zero T 1 (by norm_num)).eq_of_tgt ((S1 T).d 0 1) 0, Limits.zero_comp]
  have h2 : prevD 0 H.hom = 0 := by
    rw [prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)]
    rw [(S1_zero T (-1) (by norm_num)).eq_of_src ((S1 T).d (-1) 0) 0, Limits.comp_zero]
  rw [hc, h1, h2, zero_add, zero_add]

theorem itr_f0 (χ : S1 T ⟶ S1 T) (n : ℕ) : (itr χ n).f 0 = itr (χ.f 0) n := by
  induction n with
  | zero => simp [itr]
  | succ n ih => simp [itr, ih]

theorem itr_mul (s : T) (n : ℕ) (a : T) : (itr (mulMap T s) n).hom a = s ^ n * a := by
  induction n with
  | zero => simp [itr]
  | succ n ih =>
    simp only [itr, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ih]
    simp [mulMap, pow_succ, mul_assoc, mul_left_comm]

theorem tside (s : T) (n : ℕ) (y : (HomotopyCategory.quotient (ModuleCat.{0} T)
      (ComplexShape.up ℤ)).obj (S1 T) ⟶ (HomotopyCategory.quotient (ModuleCat.{0} T)
      (ComplexShape.up ℤ)).obj (S1 T))
    (hy : itr ((HomotopyCategory.quotient _ _).map (chi T s)) (n + 1) ≫ y =
      itr ((HomotopyCategory.quotient _ _).map (chi T s)) n) :
    ∃ a : T, s ^ (n + 1) * a = s ^ n := by
  obtain ⟨yh, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{0} T) (ComplexShape.up ℤ)).map_surjective y
  rw [← map_itr, ← map_itr, ← Functor.map_comp] at hy
  have h0 := f0_eq_of_quot T _ _ hy
  rw [HomologicalComplex.comp_f, itr_f0, itr_f0, chi, HomologicalComplex.single_map_f_self,
    itr_conj, itr_conj] at h0
  set ι := HomologicalComplex.singleObjXSelf (V := ModuleCat.{0} T) (ComplexShape.up ℤ) 0
    (ModuleCat.of T T)
  let ψ := ι.inv ≫ yh.f 0 ≫ ι.hom
  have h1 : itr (mulMap T s) (n + 1) ≫ ψ = itr (mulMap T s) n := by
    have := congrArg (fun z => ι.inv ≫ z ≫ ι.hom) h0
    simpa [ψ] using this
  have h2 := congrArg (fun z => z.hom (1 : T)) h1
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h2
  rw [itr_mul T s (n + 1), itr_mul T s n, mul_one, mul_one] at h2
  refine ⟨ψ.hom 1, ?_⟩
  rw [← h2, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

end tside

section alg
open Polynomial

theorem noSol {T K : Type} [CommRing T] [Field K] (θ : T →+* K[X]) (s : T) (c : K) (hc : c ≠ 0)
    (hs : θ s = C c * X) (n : ℕ) (a : T) : s ^ (n + 1) * a ≠ s ^ n := by
  intro h
  have h1 := congrArg θ h
  rw [map_mul, map_pow, map_pow, hs] at h1
  have hne : (C c * X : K[X]) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (C_ne_zero.2 hc) X_ne_zero)
  have h3 : (C c * X : K[X]) ^ n * ((C c * X) * θ a) = (C c * X) ^ n * 1 := by
    calc (C c * X : K[X]) ^ n * ((C c * X) * θ a) = (C c * X) ^ (n + 1) * θ a := by ring
      _ = (C c * X) ^ n := h1
      _ = (C c * X) ^ n * 1 := (mul_one _).symm
  have h2 : (C c * X) * θ a = 1 := mul_left_cancel₀ hne h3
  apply Polynomial.not_isUnit_X (R := K)
  exact isUnit_iff_exists_inv.2 ⟨C c * θ a, by rw [← h2]; ring⟩

abbrev kk : Type := RatFunc (ZMod 2)

noncomputable abbrev PP : kk[X] := X ^ 2 - C RatFunc.X

theorem not_sq (b : kk) : b ^ 2 ≠ RatFunc.X := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by rw [← h]; ring)
  have := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at this
  omega

theorem PP_irr : Irreducible PP := X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq

instance PP_fact : Fact (Irreducible PP) := ⟨PP_irr⟩

theorem PP_monic : PP.Monic := monic_X_pow_sub_C _ (by norm_num)

theorem PP_ne : PP ≠ 0 := PP_monic.ne_zero

abbrev KK : Type := AdjoinRoot PP

theorem two_eq_zero : (2 : kk) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (algebraMap (ZMod 2) kk) 2, h2, map_zero]

theorem PP_not_sep : ¬ PP.Separable := by
  intro h
  have hd : derivative PP = 0 := by
    simp [PP]
    rw [one_add_one_eq_two, show (2 : kk[X]) = C (2 : kk) from (map_ofNat C 2).symm,
      two_eq_zero, C_0]
  rw [Polynomial.Separable, hd] at h
  have hu := isCoprime_zero_right.1 h
  have := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_X_pow_sub_C] at this
  norm_num at this

instance KK_fin : Module.Finite kk KK := (AdjoinRoot.powerBasis PP_ne).finite

instance KK_ft : Algebra.FiniteType kk KK := inferInstance

theorem omega_nontriv : Nontrivial (KaehlerDifferential kk KK) := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have hU : Algebra.FormallyUnramified kk KK := ⟨hn⟩
  have hsep : Algebra.IsSeparable kk KK := (Algebra.FormallyUnramified.iff_isSeparable (K := kk) KK).1 hU
  have := Algebra.IsSeparable.isSeparable kk (AdjoinRoot.root PP)
  rw [IsSeparable, AdjoinRoot.minpoly_root PP_ne, PP_monic.leadingCoeff, inv_one, C_1,
    mul_one] at this
  exact PP_not_sep this

end alg

end OMA.X311w3d

open OMA.X311w3d Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270348.main) := by
  intro h
  obtain ⟨f, hf, e, -, -⟩ := h kk KK 0 (by rw [ringKrullDim_eq_zero_of_field]; rfl)
    ⟨⊥, Ideal.isPrime_bot⟩
  have hf0 : f ≠ 0 := fun h0 => hf (by rw [h0]; exact Ideal.zero_mem _)
  have hA1 : IsArtinianRing (Localization.Away f) :=
    IsArtinianRing.localization_artinian (Submonoid.powers f) (Localization.Away f)
  have hA2 : IsArtinianRing (MvPolynomial (Fin 0) (Localization.Away f)) :=
    (MvPolynomial.C_surjective (Fin 0)).isArtinianRing
  have hspr := spr_of_ff e.functor (perf_SPR (MvPolynomial (Fin 0) (Localization.Away f)))
  have := omega_nontriv
  obtain ⟨ω, hω⟩ := exists_ne (0 : KaehlerDifferential kk KK)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero KK hω
  let L : KaehlerDifferential kk KK →ₗ[KK] KK[X] := φ.smulRight X
  let θ0 : TangentRing kk KK →ₐ[KK] KK[X] := SymmetricAlgebra.lift L
  have hunit : IsUnit ((θ0 : TangentRing kk KK →+* KK[X]) (algebraMap KK (TangentRing kk KK) f)) := by
    have : (θ0 : TangentRing kk KK →+* KK[X]) (algebraMap KK (TangentRing kk KK) f) = C f := by
      simp only [AlgHom.coe_toRingHom, AlgHom.commutes, Polynomial.algebraMap_eq]
    rw [this]
    exact Polynomial.isUnit_C.2 (Ne.isUnit hf0)
  let θ : TangentOn kk KK f →+* KK[X] :=
    IsLocalization.Away.lift (algebraMap KK (TangentRing kk KK) f) hunit
  let s : TangentOn kk KK f := algebraMap (TangentRing kk KK) (TangentOn kk KK f)
    (SymmetricAlgebra.ι KK (KaehlerDifferential kk KK) ω)
  have hs : θ s = C (φ ω) * X := by
    simp only [θ, s, IsLocalization.Away.lift_eq, AlgHom.coe_toRingHom, θ0,
      SymmetricAlgebra.lift_ι_apply, L, LinearMap.smulRight_apply, Polynomial.smul_eq_C_mul]
  let X0 : Perf (TangentOn kk KK f) := ⟨freeRankOne (TangentOn kk KK f), fun _ _ _ _ hR => hR⟩
  let x0 : X0 ⟶ X0 := (perfect (TangentOn kk KK f)).ι.preimage
    ((HomotopyCategory.quotient _ _).map (chi (TangentOn kk KK f) s))
  obtain ⟨n, y, hy⟩ := hspr X0 x0
  have hy' := congrArg (perfect (TangentOn kk KK f)).ι.map hy
  have hx0 : (perfect (TangentOn kk KK f)).ι.map x0 =
      (HomotopyCategory.quotient _ _).map (chi (TangentOn kk KK f) s) := Functor.map_preimage _ _
  rw [Functor.map_comp, map_itr, map_itr, hx0] at hy'
  obtain ⟨a, ha⟩ := tside (TangentOn kk KK f) s n _ hy'
  exact noSol θ s (φ ω) hφ hs n a ha
