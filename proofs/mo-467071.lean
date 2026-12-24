import OMAStatements.S_mo_467071
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Radical

/-!
# Refutation of the 3-shod dichotomy for endomorphism algebras of 2-term silting complexes

We answer MathOverflow question 467071 in the negative over every field `K` and determine the
entire set `{0, 1, ..., 7}^2` of homological dimension pairs `(pd_B(X), id_B(X))` realized by
indecomposable finite-dimensional modules `X` over endomorphism algebras `B = End_{K^b(proj-A)}(P)`
of 2-term silting complexes `P` over finite-dimensional `K`-algebras `A` of global dimension at
most `2`.

Gluing two copies of the 8-vertex monomial Kronecker-arm algebra of Buan and Zhou (2018) across a
3-arrow W-bridge yields an 18-vertex, 66-dimensional monomial algebra `A` of exact global
dimension `2` and a 2-term silting complex `P` whose endomorphism algebra `B` is the
35-dimensional radical-square-zero algebra on an oriented `A_18` tree of global dimension `7`,
with a 4-dimensional indecomposable string module `W` satisfying `pd_B(W) = id_B(W) = 7`. Varying
the two arms realizes every pair `(p, q)` with `0 <= p, q <= 7`. We also establish two general
companion theorems over every field `K`: the `(2m + 1)` global dimension upper bound for algebras
whose indecomposable finite-dimensional modules satisfy `id_B(X) <= m` or `pd_B(X) <= m`, and the
positive dichotomy `id_B(S) <= m` or `pd_B(S) <= m` for simple modules `S` over finite-dimensional
radical-square-zero algebras of global dimension at most `2m + 1`.
-/

universe u

section PrivateEngine

open CategoryTheory Limits Abelian
open ModuleCat (ofHom hom_ext of epi_iff_surjective)
open Category (assoc id_comp comp_id)
open Limits (zero_comp comp_zero)
open Preadditive (add_comp comp_add sub_comp comp_sub neg_comp comp_neg sum_comp comp_sum)
open CochainComplex (mappingCone shiftFunctor_obj_d')
open Finset (mem_univ sum_eq_zero sum_eq_single sum_congr add_sum_erase mem_erase card_pair)
open Finset (card_singleton univ)
open Submodule (span_induction subset_span mem_bot eq_top_iff' mem_sup)
open Submodule (finrank_quotient_add_finrank finrank_lt quotEquivOfEq)
open Function (Surjective Bijective LeftInverse RightInverse)
open ConcreteCategory (congr_hom)
open ShortComplex (ShortExact moduleCat_exact_iff)
open Module (finrank_pos finrank)
open Fintype (card_congr card_sum card_fin card_eq_one_iff sum_bool card)
open List (mem_cons_self mem_cons not_mem_nil mem_map map_append append_nil append_assoc)
open List (append_inj' take_append_drop take_length drop_length drop_zero length_take length_drop)
open List (length_append length_map length_nil length_cons cons_ne_nil map_eq_nil_iff isEmpty_cons)
open Ring (jacobson)
open Nat (zero_lt_succ le_of_ble_eq_true)
open Nat (zero_le strong_induction_on)
open Bool (false_eq_true eq_false_iff and_eq_true)
open Fin (ext_iff val_zero val_last)
open Or (inl inr)
open WithBot (coe_le_coe)
open Projective (factorThru_comp factorThru)
open LinearEquiv (ofBijective)

/-! ## Layer 1: General homological algebra over finite-dimensional algebras -/

private structure KVc (K R : Type u) [Field K] [Ring R] [Algebra K R]
    (M : ModuleCat.{u} R) : Type u where
  val : M

private instance {K R : Type u} [Field K] [Ring R] [Algebra K R] {M : ModuleCat.{u} R} :
    AddCommGroup (KVc K R M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc _ _ _ := congrArg KVc.mk (add_assoc _ _ _)
  zero_add _ := congrArg KVc.mk (zero_add _)
  add_zero _ := congrArg KVc.mk (add_zero _)
  add_comm _ _ := congrArg KVc.mk (add_comm _ _)
  neg_add_cancel _ := congrArg KVc.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg KVc.mk (sub_eq_add_neg _ _)
  nsmul_zero x := congrArg KVc.mk (zero_nsmul x.val)
  nsmul_succ m x := congrArg KVc.mk (succ_nsmul x.val m)
  zsmul_zero' x := congrArg KVc.mk (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' m x := congrArg KVc.mk (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := congrArg KVc.mk (SubNegMonoid.zsmul_neg' m x.val)

private lemma kV_ad {K R : Type u} [Field K] [Ring R] [Algebra K R]
    {M : ModuleCat.{u} R} (x y : KVc K R M) : (x + y).val = x.val + y.val := rfl

private lemma kV_zr {K R : Type u} [Field K] [Ring R] [Algebra K R]
    {M : ModuleCat.{u} R} : (0 : KVc K R M).val = 0 := rfl

private instance {K R : Type u} [Field K] [Ring R] [Algebra K R] {M : ModuleCat.{u} R} :
    Module R (KVc K R M) where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg KVc.mk (one_smul R x.val)
  mul_smul r s x := congrArg KVc.mk (mul_smul r s x.val)
  smul_zero r := congrArg KVc.mk (smul_zero r)
  smul_add r x y := congrArg KVc.mk (smul_add r x.val y.val)
  add_smul r s x := congrArg KVc.mk (add_smul r s x.val)
  zero_smul x := congrArg KVc.mk (zero_smul R x.val)

private instance {K R : Type u} [Field K] [Ring R] [Algebra K R] {M : ModuleCat.{u} R} :
    Module K (KVc K R M) where
  smul c x := ⟨algebraMap K R c • x.val⟩
  one_smul x := congrArg KVc.mk ((congrArg (· • x.val) (map_one (algebraMap K R))).trans
    (one_smul R x.val))
  mul_smul a b x := congrArg KVc.mk ((congrArg (· • x.val) (map_mul (algebraMap K R) a b)).trans
    (mul_smul _ _ x.val))
  smul_zero _ := congrArg KVc.mk (smul_zero _)
  smul_add _ x y := congrArg KVc.mk (smul_add _ x.val y.val)
  add_smul a b x := congrArg KVc.mk ((congrArg (· • x.val) (map_add (algebraMap K R) a b)).trans
    (add_smul _ _ x.val))
  zero_smul x := congrArg KVc.mk ((congrArg (· • x.val) (map_zero (algebraMap K R))).trans
    (zero_smul R x.val))

private lemma kV_sR {K R : Type u} [Field K] [Ring R] [Algebra K R]
    {M : ModuleCat.{u} R} (r : R) (x : KVc K R M) : (r • x).val = r • x.val := rfl

private lemma kV_sK {K R : Type u} [Field K] [Ring R] [Algebra K R]
    {M : ModuleCat.{u} R} (c : K) (x : KVc K R M) : (c • x).val = algebraMap K R c • x.val := rfl

private instance {K R : Type u} [Field K] [Ring R] [Algebra K R] {M : ModuleCat.{u} R} :
    IsScalarTower K R (KVc K R M) :=
  IsScalarTower.of_algebraMap_smul fun c x => congrArg KVc.mk
    ((kV_sR _ x).trans (kV_sK c x).symm)

private def kVM {K R : Type u} [Field K] [Ring R] [Algebra K R] {M N : ModuleCat.{u} R}
    (f : M ⟶ N) : KVc K R M →ₗ[K] KVc K R N where
  toFun x := ⟨f.hom x.val⟩
  map_add' x y := congrArg KVc.mk (by rw [kV_ad, map_add])
  map_smul' c x := congrArg KVc.mk (by rw [kV_sK, map_smul]; rfl)

private def kVER {K R : Type u} [Field K] [Ring R] [Algebra K R] (M : ModuleCat.{u} R) :
    KVc K R M ≃ₗ[R] M where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' x y := kV_ad x y
  map_smul' r x := kV_sR r x

private instance {K R : Type u} [Field K] [Ring R] [Algebra K R] [FiniteDimensional K R]
    {M : ModuleCat.{u} R} [Module.Finite R M] : FiniteDimensional K (KVc K R M) := by
  have _ : Module.Finite R (KVc K R M) :=
    Module.Finite.equiv (kVER (K := K) (R := R) M).symm
  exact Module.Finite.trans R (KVc K R M)

private noncomputable def kRk (K R : Type u) [Field K] [Ring R] [Algebra K R]
    (M : ModuleCat.{u} R) : ℕ :=
  finrank K (KVc K R M)

private lemma kR_ps (K R : Type u) [Field K] [Ring R] [Algebra K R]
    [FiniteDimensional K R] (M : ModuleCat.{u} R) [Module.Finite R M] (hz : ¬ IsZero M) :
    0 < kRk K R M := by
  have _ : Nontrivial (KVc K R M) := by
    refine not_subsingleton_iff_nontrivial.mp fun hs => hz ?_
    rw [IsZero.iff_id_eq_zero]
    ext x
    exact congrArg KVc.val (hs.elim ⟨x⟩ ⟨0⟩)
  exact finrank_pos

private lemma iA_mf (K R : Type u) [Field K] [Ring R] [Algebra K R]
    [FiniteDimensional K R] (M : ModuleCat.{u} R) [Module.Finite R M] : IsArtinian R M := by
  have _ : IsArtinian R (KVc K R M) := isArtinian_of_tower K inferInstance
  exact isArtinian_of_linearEquiv (kVER (K := K) (R := R) M)

private lemma iAR_f (K R : Type u) [Field K] [Ring R] [Algebra K R]
    [FiniteDimensional K R] : IsArtinianRing R :=
  isArtinian_of_tower K inferInstance

private lemma fn_sb (K R : Type u) [Field K] [Ring R] [Algebra K R]
    [FiniteDimensional K R] (M : ModuleCat.{u} R) [Module.Finite R M] (U : Submodule R M) :
    Module.Finite R U ∧ kRk K R (of R U) ≤ kRk K R M ∧ (U < ⊤ → kRk K R (of R U) < kRk K R M) := by
  let UK : Submodule K (KVc K R M) :=
    { carrier := { x | x.val ∈ U }
      add_mem' := fun {a b} ha hb => by change (a + b).val ∈ U; rw [kV_ad]; exact U.add_mem ha hb
      zero_mem' := by change (0 : KVc K R M).val ∈ U; rw [kV_zr]; exact U.zero_mem
      smul_mem' := fun c {x} hx => by
        change (c • x).val ∈ U; rw [kV_sK]; exact U.smul_mem _ hx }
  let eK : KVc K R (of R U) ≃ₗ[K] UK :=
    { toFun := fun x => ⟨⟨x.val.1⟩, x.val.2⟩
      invFun := fun x => ⟨⟨x.1.val, x.2⟩⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by rcases x with ⟨⟨v⟩, _⟩; rfl
      map_add' := fun _ _ => Subtype.ext (congrArg KVc.mk rfl)
      map_smul' := fun _ _ => Subtype.ext (congrArg KVc.mk rfl) }
  have _ : Module.Finite K (KVc K R (of R U)) := Module.Finite.equiv eK.symm
  have hFR : Module.Finite R (KVc K R (of R U)) :=
    Module.Finite.of_restrictScalars_finite K R _
  have hFU : Module.Finite R U :=
    Module.Finite.equiv (kVER (K := K) (R := R) (of R U))
  have heq : kRk K R (of R U) = finrank K UK := eK.finrank_eq
  refine ⟨hFU, heq.trans_le (Submodule.finrank_le UK), fun hlt => ?_⟩
  rw [heq]; refine finrank_lt fun htop => lt_top_iff_ne_top.mp hlt ?_
  rw [eq_top_iff]; intro x _
  have : (⟨x⟩ : KVc K R M) ∈ UK := by rw [htop]; trivial
  exact this

private lemma kR_sa (K R : Type u) [Field K] [Ring R] [Algebra K R]
    [FiniteDimensional K R] (M : ModuleCat.{u} R) [Module.Finite R M] (U : Submodule R M) :
    kRk K R (of R U) + kRk K R (of R (M ⧸ U)) = kRk K R M := by
  let UK : Submodule K (KVc K R M) :=
    { carrier := { x | x.val ∈ U }
      add_mem' := fun {a b} ha hb => by change (a + b).val ∈ U; rw [kV_ad]; exact U.add_mem ha hb
      zero_mem' := by change (0 : KVc K R M).val ∈ U; rw [kV_zr]; exact U.zero_mem
      smul_mem' := fun c {x} hx => by
        change (c • x).val ∈ U; rw [kV_sK]; exact U.smul_mem _ hx }
  let eU : KVc K R (of R U) ≃ₗ[K] UK :=
    { toFun := fun x => ⟨⟨x.val.1⟩, x.val.2⟩
      invFun := fun x => ⟨⟨x.1.val, x.2⟩⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by rcases x with ⟨⟨v⟩, _⟩; rfl
      map_add' := fun _ _ => Subtype.ext (congrArg KVc.mk rfl)
      map_smul' := fun _ _ => Subtype.ext (congrArg KVc.mk rfl) }
  let toQ : KVc K R M →ₗ[K] KVc K R (of R (M ⧸ U)) :=
    kVM (ofHom U.mkQ)
  have hker : LinearMap.ker toQ = UK := by
    ext ⟨x⟩
    change (⟨U.mkQ x⟩ : KVc K R (of R (M ⧸ U))) = ⟨0⟩ ↔ x ∈ U
    exact ⟨fun h => (Submodule.Quotient.mk_eq_zero U).mp (congrArg KVc.val h),
      fun h => congrArg KVc.mk ((Submodule.Quotient.mk_eq_zero U).mpr h)⟩
  have hsj : Surjective toQ := fun ⟨q⟩ => by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective q
    exact ⟨⟨x⟩, rfl⟩
  let eQ : (KVc K R M ⧸ UK) ≃ₗ[K] KVc K R (of R (M ⧸ U)) :=
    (quotEquivOfEq UK (LinearMap.ker toQ) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective toQ hsj)
  change finrank K (KVc K R (of R U)) +
    finrank K (KVc K R (of R (M ⧸ U))) = finrank K (KVc K R M)
  rw [eU.finrank_eq, ← eQ.finrank_eq, add_comm]; exact finrank_quotient_add_finrank UK

private lemma mo_fo (K R : Type u) [Field K] [Ring R] [Algebra K R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [FiniteDimensional K M] : Module.Finite R M :=
  Module.Finite.of_restrictScalars_finite K R M

private lemma re_p {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (h : Retract X Y) (hY : Projective Y) : Projective X := by
  have _ : HasProjectiveDimensionLT Y 1 := projective_iff_hasProjectiveDimensionLT_one.mp hY
  exact projective_iff_hasProjectiveDimensionLT_one.mpr (h.hasProjectiveDimensionLT 1)

private lemma re_i {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (h : Retract X Y) (hY : Injective Y) : Injective X := by
  have _ : HasInjectiveDimensionLT Y 1 := injective_iff_hasInjectiveDimensionLT_one.mp hY
  exact injective_iff_hasInjectiveDimensionLT_one.mpr (h.hasInjectiveDimensionLT 1)

private lemma pr_l {R : Type u} [Ring R] {P M N : ModuleCat.{u} R} (hP : Projective P)
    (g : M ⟶ N) (hg : Surjective g.hom) (f : P ⟶ N) : ∃ l : P ⟶ M, l ≫ g = f := by
  have _ : Projective P := hP
  have _ : Epi g := (epi_iff_surjective g).mpr hg
  exact ⟨factorThru f g, factorThru_comp f g⟩

private lemma ex_ss {R : Type u} [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] [IsArtinian R M] [Nontrivial M] : ∃ U : Submodule R M, IsSimpleModule R U := by
  obtain ⟨U, hU, hmin⟩ :=
    IsArtinian.set_has_minimal { N : Submodule R M | N ≠ ⊥ } ⟨⊤, top_ne_bot⟩
  refine ⟨U, isSimpleModule_iff_isAtom.mpr ⟨hU, fun V hVU => ?_⟩⟩
  exact Classical.byContradiction fun hV => hmin V hV hVU

private lemma mc_se {R : Type u} [Ring R] {X Y Z : ModuleCat.{u} R}
    (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0) (hex : ∀ y : Y, g.hom y = 0 → ∃ x : X, f.hom x = y)
    (hinj : Function.Injective f.hom) (hsj : Surjective g.hom) :
    (ShortComplex.mk f g w).ShortExact where
  exact := (moduleCat_exact_iff (ShortComplex.mk f g w)).mpr hex
  mono_f := (ModuleCat.mono_iff_injective f).mpr hinj
  epi_g := (epi_iff_surjective g).mpr hsj

private lemma su_qs {R : Type u} [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] (U : Submodule R M) : (ShortComplex.mk (ofHom U.subtype) (ofHom U.mkQ)
      (by ext x; exact (Submodule.Quotient.mk_eq_zero U).mpr x.2)).ShortExact :=
  mc_se _ _ _
    (fun x hx => ⟨⟨x, (Submodule.Quotient.mk_eq_zero U).mp hx⟩, rfl⟩)
    U.injective_subtype U.mkQ_surjective

private lemma ha_fo (K R : Type u) [Field K] [Ring R] [Algebra K R] [FiniteDimensional K R] {d : ℕ}
    (hS : ∀ S : ModuleCat.{u} R, Simple S → HasProjectiveDimensionLE S d) :
    ∀ (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M],
      kRk K R M = n → HasProjectiveDimensionLE M d := by
  intro n
  induction n using strong_induction_on with
  | h n ih =>
    intro M _ hfn
    by_cases hz : IsZero M
    · have _ : HasProjectiveDimensionLT M 0 := hz.hasProjectiveDimensionLT_zero
      exact hasProjectiveDimensionLT_of_ge (X := M) (n := 0) (d + 1) (zero_le _)
    · have _ : Nontrivial M := by
        refine not_subsingleton_iff_nontrivial.mp fun hs => hz ?_
        rw [IsZero.iff_id_eq_zero]; ext x; exact hs.elim _ _
      have _ : IsArtinian R M := iA_mf K R M
      obtain ⟨U, hU⟩ := ex_ss (R := R) (M := M)
      have _ : Module.Finite R U := (fn_sb K R M U).1
      have hSU : Simple (of R U) := (simple_iff_isSimpleModule' _).mpr hU
      have hpos : 0 < kRk K R (of R U) :=
        kR_ps K R (of R U) (indecomposable_of_simple _).1
      have hsum := (kR_sa K R M U).trans hfn
      have _ : Module.Finite R (M ⧸ U) := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
      have h1 : HasProjectiveDimensionLE (of R U) d := hS _ hSU
      have h2 : HasProjectiveDimensionLE (of R (M ⧸ U)) d :=
        ih _ (by omega) (of R (M ⧸ U)) rfl
      exact (su_qs U).hasProjectiveDimensionLT_X₂ (d + 1) h1 h2

private lemma ha_oc {R : Type u} [Ring R] : ∀ (n : ℕ) (N : ModuleCat.{u} R),
      (∀ I : Ideal R, ∀ e : Ext.{u} (of R (R ⧸ I)) N (n + 1), e = 0) → HasInjectiveDimensionLE N n
  | 0, N, h => by
    have hinjM : Module.Injective R N := Module.Baer.injective fun I g => by
      have hSE := su_qs (I : Submodule R R)
      let g0 : Ext.{u} (of R I) N 0 := Ext.mk₀ (ofHom g)
      have hzr : hSE.extClass.comp g0 (Nat.add_zero 1) = 0 := h I _
      obtain ⟨x2, hx2⟩ := Ext.contravariant_sequence_exact₁ hSE N g0 (Nat.add_zero 1) hzr
      refine ⟨(Ext.homEquiv₀ x2).hom, fun r hr => ?_⟩
      have hcp0 : Ext.mk₀ (ofHom I.subtype ≫ Ext.homEquiv₀ x2) =
          Ext.mk₀ (ofHom g) := by
        rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]; exact hx2
      have hmor := (Ext.mk₀_bijective _ _).1 hcp0
      exact congr_hom hmor ⟨r, hr⟩
    have hinj : Injective N := (Module.injective_iff_injective_object R N).mp hinjM
    exact injective_iff_hasInjectiveDimensionLT_one.mp hinj
  | k + 1, N, h => by
    let f : N ⟶ Injective.under N := Injective.ι N
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hSE : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel f
        mono_f := inferInstance
        epi_g := inferInstance }
    have hQ : HasInjectiveDimensionLE S.X₃ k :=
      ha_oc k S.X₃ fun I e => by
        have hcp0 : e.comp hSE.extClass rfl = 0 := h I _
        obtain ⟨x2, hx2⟩ := Ext.covariant_sequence_exact₃ _ hSE e rfl hcp0
        have _ : HasInjectiveDimensionLT S.X₂ 1 :=
          injective_iff_hasInjectiveDimensionLT_one.mp inferInstance
        have hx2z : x2 = 0 := Ext.eq_zero_of_hasInjectiveDimensionLT x2 1 (by omega)
        rw [← hx2, hx2z, Ext.zero_comp]
    exact (hSE.hasInjectiveDimensionLT_X₃_iff k inferInstance).mp hQ

private lemma ha_os (K R : Type u) [Field K] [Ring R] [Algebra K R] [FiniteDimensional K R] {d : ℕ}
    (hS : ∀ S : ModuleCat.{u} R, Simple S → HasProjectiveDimensionLE S d) :
    ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M d := by
  have hcyc : ∀ I : Ideal R, HasProjectiveDimensionLE (of R (R ⧸ I)) d := fun I => by
    have _ : Module.Finite R (R ⧸ I) :=
      Module.Finite.of_surjective (I : Submodule _ _).mkQ (I : Submodule _ _).mkQ_surjective
    exact ha_fo K R hS _ (of R (R ⧸ I)) rfl
  have hinj : ∀ N : ModuleCat.{u} R, HasInjectiveDimensionLE N d := fun N =>
    ha_oc d N fun I e => by
      have _ : HasProjectiveDimensionLT (of R (R ⧸ I)) (d + 1) := hcyc I
      exact Ext.eq_zero_of_hasProjectiveDimensionLT e (d + 1) le_rfl
  intro M
  refine HasProjectiveDimensionLT.mk fun i hi N e => ?_
  have _ : HasInjectiveDimensionLT N (d + 1) := hinj N
  exact Ext.eq_zero_of_hasInjectiveDimensionLT e (d + 1) hi

private lemma ff_pj (B : Type u) [Ring B] (α : Type u) [Finite α] : Projective (of B (α → B)) := by
  classical
  cases nonempty_fintype α
  have _ : Module.Projective B (α → B) := Module.Projective.of_basis (Pi.basisFun B α)
  exact inferInstance

private lemma ex_fp (K B : Type u) [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] (M : ModuleCat.{u} B) [Module.Finite B M] :
    ∃ (S : ShortComplex (ModuleCat.{u} B)) (_ : S.ShortExact),
      S.X₃ = M ∧ Projective S.X₂ ∧ Module.Finite B S.X₂ ∧ Module.Finite B S.X₁ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := M)
  let F := s → B
  let π : F →ₗ[B] M := Fintype.linearCombination B (fun x : s => (x : M))
  have hsj : Surjective π := fun m => by
    have hm : m ∈ LinearMap.range π := by
      rw [Fintype.range_linearCombination, Subtype.range_coe_subtype]
      change m ∈ Submodule.span B (s : Set M)
      rw [hs]; trivial
    exact hm
  let Ker := LinearMap.ker π
  let S : ShortComplex (ModuleCat.{u} B) :=
    ShortComplex.mk (ofHom Ker.subtype) (ofHom π) (by ext x; exact x.2)
  have hSE : S.ShortExact :=
    mc_se _ _ _ (fun x hx => ⟨⟨x, hx⟩, rfl⟩) Ker.injective_subtype hsj
  have hP : Projective (of B F) := ff_pj B s
  have hFKer : Module.Finite B Ker := (fn_sb K B (of B F) Ker).1
  exact ⟨S, hSE, rfl, hP, inferInstance, hFKer⟩

private lemma ex_sc (K B : Type u) [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] :
    ∀ (r : ℕ) (M : ModuleCat.{u} B) [Module.Finite B M],
      ∃ (Ω : ModuleCat.{u} B) (_ : Module.Finite B Ω),
        ∀ (k rk : ℕ) (hrk : r + k = rk) (N : ModuleCat.{u} B) (e : Ext.{u} M N rk),
          ∃ (δ : Ext.{u} M Ω r) (η : Ext.{u} Ω N k), δ.comp η hrk = e
  | 0, M, hM =>
    ⟨M, hM, fun k rk hrk _ e => by
      have hk : k = rk := by omega
      subst hk
      exact ⟨Ext.mk₀ (𝟙 M), e, Ext.mk₀_id_comp e⟩⟩
  | r + 1, M, _ => by
    obtain ⟨S, hSE, rfl, hP, _, hF1⟩ := ex_fp K B M
    obtain ⟨Ω, hFΩ, hext⟩ := ex_sc K B r S.X₁
    refine ⟨Ω, hFΩ, fun k rk hrk N e => ?_⟩
    have _ : HasProjectiveDimensionLT S.X₂ 1 :=
      projective_iff_hasProjectiveDimensionLT_one.mp hP
    have hgz : (Ext.mk₀ S.g).comp e (Nat.zero_add rk) = 0 :=
      Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (by omega)
    obtain ⟨x1, hx1⟩ := Ext.contravariant_sequence_exact₃ hSE N e hgz
      (by omega : 1 + (r + k) = rk)
    obtain ⟨δ, η, hδη⟩ := hext k (r + k) rfl N x1
    refine ⟨hSE.extClass.comp δ (Nat.add_comm 1 r), η, ?_⟩
    rw [Ext.comp_assoc hSE.extClass δ η (Nat.add_comm 1 r) rfl (by omega), hδη, hx1]

private lemma co_zo (K B : Type u) [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] (m : ℕ)
    (hdich : ∀ X : ModuleCat.{u} B, Module.Finite B X → Indecomposable X →
      HasInjectiveDimensionLE X m ∨ HasProjectiveDimensionLE X m)
    {M N : ModuleCat.{u} B} {k mk' : ℕ} (hk : m + 1 ≤ k) (hmk : (m + 1) + k = mk') :
    ∀ (d : ℕ) (W : ModuleCat.{u} B) [Module.Finite B W], kRk K B W = d →
      ∀ (δ : Ext.{u} M W (m + 1)) (η : Ext.{u} W N k), δ.comp η hmk = 0 := by
  intro d
  induction d using strong_induction_on with
  | h d ih =>
    intro W hFW hfd δ η
    by_cases hz : IsZero W
    · have _ : HasInjectiveDimensionLT W 0 := hz.hasInjectiveDimensionLT_zero
      rw [Ext.eq_zero_of_hasInjectiveDimensionLT δ 0 (zero_le _), Ext.zero_comp]
    · by_cases hind : Indecomposable W
      · rcases hdich W hFW hind with hI | hP
        · rw [Ext.eq_zero_of_hasInjectiveDimensionLT δ (m + 1) le_rfl, Ext.zero_comp]
        · rw [Ext.eq_zero_of_hasProjectiveDimensionLT η (m + 1) hk, Ext.comp_zero]
      · have hex : ∃ (Y Z : ModuleCat.{u} B) (_ : W ≅ Y ⊞ Z), ¬ IsZero Y ∧ ¬ IsZero Z := by
          by_contra hall
          exact hind ⟨hz, fun Y Z e => Classical.byContradiction fun h =>
            hall ⟨Y, Z, e, not_or.mp h⟩⟩
        obtain ⟨Y, Z, e, hY, hZ⟩ := hex
        let p1 : W ⟶ Y := e.hom ≫ biprod.fst
        let i1 : Y ⟶ W := biprod.inl ≫ e.inv
        let p2 : W ⟶ Z := e.hom ≫ biprod.snd
        let i2 : Z ⟶ W := biprod.inr ≫ e.inv
        have h11 : i1 ≫ p1 = 𝟙 Y := by simp [i1, p1]
        have h22 : i2 ≫ p2 = 𝟙 Z := by simp [i2, p2]
        have h12 : i1 ≫ p2 = 0 := by simp [i1, p2]
        have h21 : i2 ≫ p1 = 0 := by simp [i2, p1]
        have hid : p1 ≫ i1 + p2 ≫ i2 = 𝟙 W := by
          have hb : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (Y ⊞ Z) :=
            biprod.total
          calc p1 ≫ i1 + p2 ≫ i2
              = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
                  simp only [p1, i1, p2, i2, add_comp, comp_add, assoc]
            _ = 𝟙 W := by rw [hb, id_comp, e.hom_inv_id]
        have _ : Module.Finite B Y := Module.Finite.of_surjective p1.hom fun y =>
          ⟨i1.hom y, congr_hom h11 y⟩
        have _ : Module.Finite B Z := Module.Finite.of_surjective p2.hom fun z =>
          ⟨i2.hom z, congr_hom h22 z⟩
        let eK : KVc K B W ≃ₗ[K] KVc K B Y × KVc K B Z :=
          { toFun := fun w => (kVM p1 w, kVM p2 w)
            invFun := fun yz => kVM i1 yz.1 + kVM i2 yz.2
            left_inv := fun w => congrArg KVc.mk (by
              have := congr_hom hid w.val
              exact this)
            right_inv := fun ⟨y, z⟩ => Prod.ext
              (congrArg KVc.mk (by
                have a1 := congr_hom h11 y.val
                have a2 := congr_hom h21 z.val
                change p1.hom (i1.hom y.val + i2.hom z.val) = y.val
                rw [map_add]; exact (congr_arg₂ (· + ·) a1 a2).trans (add_zero y.val)))
              (congrArg KVc.mk (by
                have a1 := congr_hom h12 y.val
                have a2 := congr_hom h22 z.val
                change p2.hom (i1.hom y.val + i2.hom z.val) = z.val
                rw [map_add]; exact (congr_arg₂ (· + ·) a1 a2).trans (zero_add z.val)))
            map_add' := fun w1 w2 => Prod.ext (map_add (kVM p1) w1 w2)
              (map_add (kVM p2) w1 w2)
            map_smul' := fun c w => Prod.ext (map_smul (kVM p1) c w)
              (map_smul (kVM p2) c w) }
        have hsum : kRk K B Y + kRk K B Z = d := by
          rw [← hfd]; exact (Module.finrank_prod.symm.trans eK.finrank_eq.symm)
        have hYp : 0 < kRk K B Y := kR_ps K B Y hY
        have hZp : 0 < kRk K B Z := kR_ps K B Z hZ
        have h1 : (δ.comp (Ext.mk₀ p1) (Nat.add_zero _)).comp
            ((Ext.mk₀ i1).comp η (Nat.zero_add _)) hmk = 0 :=
          ih _ (by omega) Y rfl _ _
        have h2 : (δ.comp (Ext.mk₀ p2) (Nat.add_zero _)).comp
            ((Ext.mk₀ i2).comp η (Nat.zero_add _)) hmk = 0 :=
          ih _ (by omega) Z rfl _ _
        have hfac : ∀ {U : ModuleCat.{u} B} (p : W ⟶ U) (i : U ⟶ W),
            (δ.comp (Ext.mk₀ (p ≫ i)) (Nat.add_zero _)).comp η hmk =
            (δ.comp (Ext.mk₀ p) (Nat.add_zero _)).comp
              ((Ext.mk₀ i).comp η (Nat.zero_add _)) hmk := fun p i => by
          rw [← Ext.mk₀_comp_mk₀ p i,
            ← Ext.comp_assoc δ (Ext.mk₀ p) (Ext.mk₀ i) (Nat.add_zero _) (Nat.zero_add 0)
              (Nat.add_zero _),
            Ext.comp_assoc (δ.comp (Ext.mk₀ p) (Nat.add_zero _)) (Ext.mk₀ i) η
              (Nat.add_zero _) (Nat.zero_add k) hmk]
        calc δ.comp η hmk
            = (δ.comp (Ext.mk₀ (𝟙 W)) (Nat.add_zero _)).comp η hmk := by
                rw [Ext.comp_mk₀_id]
          _ = (δ.comp (Ext.mk₀ (p1 ≫ i1) + Ext.mk₀ (p2 ≫ i2)) (Nat.add_zero _)).comp η hmk := by
                rw [← hid, Ext.mk₀_add]
          _ = 0 := by rw [Ext.comp_add, Ext.add_comp, hfac p1 i1, hfac p2 i2, h1, h2, add_zero]

private lemma fi_os {R : Type u} [Ring R] (S : ModuleCat.{u} R) [Simple S] :
    Module.Finite R S := by
  have hS : IsSimpleModule R S := inferInstance
  have _ : Nontrivial S := hS.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  refine ⟨⟨{x}, ?_⟩⟩
  have hne : Submodule.span R ({x} : Set S) ≠ ⊥ := fun h =>
    hx ((mem_bot R).mp (h ▸ subset_span rfl))
  simpa using (eq_bot_or_eq_top (Submodule.span R ({x} : Set S))).resolve_left hne

private lemma ha_oe (K B : Type u) [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] :
    ∀ (r : ℕ) (U : ModuleCat.{u} B) [Module.Finite B U],
      (∀ N : ModuleCat.{u} B, Module.Finite B N → ∀ e : Ext.{u} U N (r + 1), e = 0) →
      HasProjectiveDimensionLE U r
  | 0, U, _, h => by
    obtain ⟨Seq, hSE, rfl, hP, _, hFKer⟩ := ex_fp K B U
    obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ _ hSE (Ext.mk₀ (𝟙 Seq.X₃)) (Nat.zero_add 1)
      (by rw [Ext.mk₀_id_comp]; exact h Seq.X₁ hFKer hSE.extClass)
    have hret : Retract Seq.X₃ Seq.X₂ :=
      { i := Ext.homEquiv₀ s
        r := Seq.g
        retract := (Ext.mk₀_bijective _ _).1 (by
          rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]; exact hs) }
    have _ : HasProjectiveDimensionLT Seq.X₂ 1 :=
      projective_iff_hasProjectiveDimensionLT_one.mp hP
    exact hret.hasProjectiveDimensionLT 1
  | r + 1, U, _, h => by
    obtain ⟨Seq, hSE, rfl, hP, _, hFKer⟩ := ex_fp K B U
    have hKer : HasProjectiveDimensionLE Seq.X₁ r :=
      ha_oe K B r Seq.X₁ fun N hFN e => by
        have hcp0 : hSE.extClass.comp e (by omega : 1 + (r + 1) = r + 2) = 0 := h N hFN _
        obtain ⟨x2, hx2⟩ := Ext.contravariant_sequence_exact₁ hSE N e (by omega) hcp0
        have _ : HasProjectiveDimensionLT Seq.X₂ 1 :=
          projective_iff_hasProjectiveDimensionLT_one.mp hP
        have hx2z : x2 = 0 := Ext.eq_zero_of_hasProjectiveDimensionLT x2 1 (by omega)
        rw [← hx2, hx2z, Ext.comp_zero]
    exact (hSE.hasProjectiveDimensionLT_X₃_iff r hP).mpr hKer

private lemma gl_lo (K B : Type u) [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] (m : ℕ)
    (hdich : ∀ X : ModuleCat.{u} B, Module.Finite B X → Indecomposable X →
      HasInjectiveDimensionLE X m ∨ HasProjectiveDimensionLE X m) :
    ∀ M : ModuleCat.{u} B, HasProjectiveDimensionLE M (2 * m + 1) := by
  refine ha_os K B fun S hS => ?_
  have _ : Simple S := hS
  have _ : Module.Finite B S := fi_os S
  refine ha_oe K B (2 * m + 1) S fun N _ e => ?_
  obtain ⟨Ω, hFΩ, hext⟩ := ex_sc K B (m + 1) S
  obtain ⟨δ, η, hδη⟩ := hext (m + 1) ((2 * m + 1) + 1) (by omega) N e
  rw [← hδη]; exact co_zo K B m hdich le_rfl (by omega) _ Ω rfl δ η

/-! ### Radical-square-zero simple-module dichotomy -/

private lemma ex_se (K B : Type u) [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] {S : ModuleCat.{u} B} {m : ℕ} (hnot : ¬ HasInjectiveDimensionLE S m) :
    ∃ (U : ModuleCat.{u} B), Simple U ∧ ∃ e : Ext.{u} U S (m + 1), e ≠ 0 := by
  by_contra hall
  have hS0 : ∀ U : ModuleCat.{u} B, Simple U → ∀ e : Ext.{u} U S (m + 1), e = 0 :=
    fun U hU e => Classical.byContradiction fun he => hall ⟨U, hU, e, he⟩
  have hfd : ∀ (d : ℕ) (M : ModuleCat.{u} B) [Module.Finite B M],
      kRk K B M = d → ∀ e : Ext.{u} M S (m + 1), e = 0 := by
    intro d
    induction d using strong_induction_on with
    | h d ih =>
      intro M _ hfn e
      by_cases hz : IsZero M
      · have _ : HasProjectiveDimensionLT M 0 := hz.hasProjectiveDimensionLT_zero
        exact Ext.eq_zero_of_hasProjectiveDimensionLT e 0 (zero_le _)
      · have _ : Nontrivial M := by
          refine not_subsingleton_iff_nontrivial.mp fun hs => hz ?_
          rw [IsZero.iff_id_eq_zero]; ext x; exact hs.elim _ _
        have _ : IsArtinian B M := iA_mf K B M
        obtain ⟨U, hU⟩ := ex_ss (R := B) (M := M)
        have _ : Module.Finite B U := (fn_sb K B M U).1
        have hSU : Simple (of B U) := (simple_iff_isSimpleModule' _).mpr hU
        have hpos : 0 < kRk K B (of B U) :=
          kR_ps K B (of B U) (indecomposable_of_simple _).1
        have hsum := (kR_sa K B M U).trans hfn
        have _ : Module.Finite B (M ⧸ U) := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
        have hSE := su_qs U
        have hfe : (Ext.mk₀ (ofHom U.subtype)).comp e (Nat.zero_add _) = 0 :=
          hS0 _ hSU _
        obtain ⟨x3, hx3⟩ := Ext.contravariant_sequence_exact₂ hSE S e hfe
        have hx3z : x3 = 0 := ih _ (by omega) (of B (M ⧸ U)) rfl x3
        rw [← hx3, hx3z, Ext.comp_zero]
  refine hnot (ha_oc m S fun I e => ?_)
  have _ : Module.Finite B (B ⧸ I) :=
    Module.Finite.of_surjective (I : Submodule _ _).mkQ (I : Submodule _ _).mkQ_surjective
  exact hfd _ (of B (B ⧸ I)) rfl e

private def jacSub (B : Type u) [Ring B] (M : Type u) [AddCommGroup M] [Module B M] :
    Submodule B M :=
  Submodule.span B { y : M | ∃ r ∈ jacobson B, ∃ x : M, r • x = y }

private lemma sm_mj {B : Type u} [Ring B] {M : Type u} [AddCommGroup M] [Module B M]
    {r : B} (hr : r ∈ jacobson B) (x : M) : r • x ∈ jacSub B M :=
  subset_span ⟨r, hr, x, rfl⟩

private lemma ja_aj {B : Type u} [Ring B] (hJ2 : jacobson B ^ 2 = ⊥)
    {M : Type u} [AddCommGroup M] [Module B M] {y : M} (hy : y ∈ jacSub B M) :
    ∀ r ∈ jacobson B, r • y = 0 := by
  refine span_induction ?_
    (fun r _ => smul_zero r)
    (fun _ _ _ _ h1 h2 r hr => by rw [smul_add, h1 r hr, h2 r hr, add_zero])
    (fun s _ _ hz r hr => by
      rw [smul_smul]; exact hz (r * s) (Ideal.IsTwoSided.mul_mem_of_left s hr)) hy
  rintro _ ⟨r', hr', x, rfl⟩ r hr
  rw [smul_smul]; have hmem : r * r' ∈ jacobson B ^ 2 := by
    rw [(jacobson B).pow_succ, (jacobson B).pow_one]; exact Ideal.mul_mem_mul hr hr'
  rw [hJ2, Ideal.mem_bot] at hmem; rw [hmem, zero_smul]

private lemma ex_co (K B : Type u) [Field K] [Ring B]
    [Algebra K B] [FiniteDimensional K B] {M : Type u} [AddCommGroup M] [Module B M]
    (hann : ∀ r ∈ jacobson B, ∀ x : M, r • x = 0) (L : Submodule B M) :
    ∃ C : Submodule B M, IsCompl L C := by
  have _ : IsArtinianRing B := iAR_f K B
  let Q := B ⧸ jacobson B
  have _ : IsSemisimpleRing Q :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson B)
  let smulQ : Q → M → M := Quotient.lift (fun b x => b • x) fun b1 b2 h => by
    funext x
    have hdf : b1 - b2 ∈ jacobson B :=
      (Submodule.Quotient.eq (jacobson B)).mp (Quotient.sound h)
    exact sub_eq_zero.mp (by rw [← sub_smul]; exact hann _ hdf x)
  let mQ : Module Q M :=
    { smul := smulQ
      one_smul := one_smul B
      mul_smul := fun q1 q2 x => by
        induction q1 using Quotient.inductionOn with
        | h b1 =>
          induction q2 using Quotient.inductionOn with
          | h b2 => exact mul_smul b1 b2 x
      smul_zero := fun q => by
        induction q using Quotient.inductionOn with
        | h b => exact smul_zero b
      smul_add := fun q x y => by
        induction q using Quotient.inductionOn with
        | h b => exact smul_add b x y
      add_smul := fun q1 q2 x => by
        induction q1 using Quotient.inductionOn with
        | h b1 =>
          induction q2 using Quotient.inductionOn with
          | h b2 => exact add_smul b1 b2 x
      zero_smul := zero_smul B }
  have _ : IsSemisimpleModule Q M := inferInstance
  let LQ : Submodule Q M :=
    { carrier := L
      add_mem' := L.add_mem'
      zero_mem' := L.zero_mem'
      smul_mem' := fun q _ hx => by
        induction q using Quotient.inductionOn with
        | h b => exact L.smul_mem b hx }
  obtain ⟨CQ, hCQ⟩ := exists_isCompl LQ
  let C : Submodule B M :=
    { carrier := CQ
      add_mem' := CQ.add_mem'
      zero_mem' := CQ.zero_mem'
      smul_mem' := fun b _ hx => CQ.smul_mem (Ideal.Quotient.mk (jacobson B) b) hx }
  refine ⟨C, ⟨Submodule.disjoint_def.mpr fun x hxL hxC =>
      Submodule.disjoint_def.mp hCQ.disjoint x hxL hxC,
    codisjoint_iff.mpr (eq_top_iff'.mpr fun x => ?_)⟩⟩
  have htop : x ∈ LQ ⊔ CQ := by rw [codisjoint_iff.mp hCQ.codisjoint]; trivial
  rcases mem_sup.mp htop with ⟨y, hy, z, hz, rfl⟩
  exact mem_sup.mpr ⟨y, hy, z, hz, rfl⟩

private lemma pr_oi {B : Type u} [Ring B] {M : Type u} [AddCommGroup M] [Module B M]
    {L C : Submodule B M} (hLC : IsCompl L C) :
    ∃ p : M →ₗ[B] M, p ∘ₗ p = p ∧ LinearMap.range p = L := by
  let e : (L × C) ≃ₗ[B] M := Submodule.prodEquivOfIsCompl L C hLC
  let p : M →ₗ[B] M := L.subtype.comp ((LinearMap.fst B L C).comp e.symm.toLinearMap)
  have hp : ∀ (l : L) (c : C), p (e (l, c)) = (l : M) := fun l c => by
    change ((e.symm (e (l, c))).1 : M) = (l : M)
    rw [e.symm_apply_apply]
  have he0 : ∀ l : L, e (l, 0) = (l : M) := fun l => by
    change (l : M) + ((0 : C) : M) = (l : M)
    exact add_zero _
  refine ⟨p, ?_, le_antisymm ?_ ?_⟩
  · ext x
    obtain ⟨⟨l, c⟩, rfl⟩ := e.surjective x
    change p (p (e (l, c))) = p (e (l, c))
    calc p (p (e (l, c))) = p (l : M) := congrArg p (hp l c)
      _ = p (e (l, 0)) := congrArg p (he0 l).symm
      _ = (l : M) := hp l 0
      _ = p (e (l, c)) := (hp l c).symm
  · rintro _ ⟨x, rfl⟩
    exact Subtype.prop _
  · intro l hl
    exact ⟨e (⟨l, hl⟩, 0), hp ⟨l, hl⟩ 0⟩

private lemma cu_i {B : Type u} [Ring B] {P : Type u} [AddCommGroup P] [Module B P]
    (e0 : P →ₗ[B] P) (hsq : (e0 ∘ₗ e0 - e0) ∘ₗ (e0 ∘ₗ e0 - e0) = 0) :
    let e : P →ₗ[B] P := (3 : ℤ) • (e0 ∘ₗ e0) - (2 : ℤ) • (e0 ∘ₗ e0 ∘ₗ e0)
    e ∘ₗ e = e ∧ ∀ x : P, e x - e0 x = (e0 ∘ₗ e0 - e0) (x - (2 : ℤ) • e0 x) := by
  intro e
  have hd : ∀ y : P, e0 (e0 (e0 (e0 y))) - (2 : ℤ) • e0 (e0 (e0 y)) + e0 (e0 y) = 0 := fun y => by
    have h0 : ((e0 ∘ₗ e0 - e0) ∘ₗ (e0 ∘ₗ e0 - e0)) y = 0 := by rw [hsq]; rfl
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at h0
    have heq : e0 (e0 (e0 (e0 y))) - (2 : ℤ) • e0 (e0 (e0 y)) + e0 (e0 y) =
        (e0 (e0 (e0 (e0 y))) - e0 (e0 (e0 y)) - (e0 (e0 (e0 y)) - e0 (e0 y))) := by abel
    exact heq.trans h0
  refine ⟨LinearMap.ext fun x => ?_, fun x => ?_⟩
  · have h0 := hd x
    have h1 := hd (e0 x)
    have h2 := hd (e0 (e0 x))
    have hexp : (e ∘ₗ e) x - e x =
        (4 : ℤ) • (e0 (e0 (e0 (e0 (e0 (e0 x))))) - (2 : ℤ) • e0 (e0 (e0 (e0 (e0 x)))) +
          e0 (e0 (e0 (e0 x)))) -
        (4 : ℤ) • (e0 (e0 (e0 (e0 (e0 x)))) - (2 : ℤ) • e0 (e0 (e0 (e0 x))) + e0 (e0 (e0 x))) -
        (3 : ℤ) • (e0 (e0 (e0 (e0 x))) - (2 : ℤ) • e0 (e0 (e0 x)) + e0 (e0 x)) := by
      simp only [e, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
        map_zsmul]
      abel
    refine sub_eq_zero.mp (hexp.trans ?_)
    simp only [h2, h1, h0, smul_zero, sub_zero]
  · simp only [e, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub,
      map_zsmul]
    abel

private lemma ex_mp (K B : Type u) [Field K] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (hJ2 : jacobson B ^ 2 = ⊥)
    (N : ModuleCat.{u} B) [Module.Finite B N] (hann : ∀ r ∈ jacobson B, ∀ x : N, r • x = 0) :
    ∃ (S : ShortComplex (ModuleCat.{u} B)) (_ : S.ShortExact),
      S.X₃ = N ∧ Projective S.X₂ ∧ Module.Finite B S.X₁ ∧
      (∀ r ∈ jacobson B, ∀ x : S.X₁, r • x = 0) := by
  let Pred : ℕ → Prop := fun k =>
    ∃ (P : ModuleCat.{u} B) (_ : Module.Finite B P) (π : P ⟶ N),
      Projective P ∧ Surjective π.hom ∧ kRk K B P = k
  have hex : ∃ k, Pred k := by
    obtain ⟨S, hSE, rfl, hP, hFP, _⟩ := ex_fp K B N
    exact ⟨kRk K B S.X₂, S.X₂, hFP, S.g, hP, (epi_iff_surjective S.g).mp hSE.epi_g, rfl⟩
  classical
  let k := Nat.find hex
  obtain ⟨P, hFP, π, hP, hsj, hfk⟩ := Nat.find_spec hex
  have hmin : ∀ k', Pred k' → k ≤ k' := fun k' hk' => Nat.find_min' hex hk'
  let JP : Submodule B P := jacSub B P
  have hker_le : LinearMap.ker π.hom ≤ JP := by
    by_contra hnot
    let L : Submodule B (P ⧸ JP) := (LinearMap.ker π.hom).map JP.mkQ
    have hLne : L ≠ ⊥ := fun hL => hnot fun x hx => by
      have hm : JP.mkQ x ∈ L := ⟨x, hx, rfl⟩
      rw [hL, mem_bot] at hm; exact (Submodule.Quotient.mk_eq_zero JP).mp hm
    have hannQ : ∀ r ∈ jacobson B, ∀ q : P ⧸ JP, r • q = 0 := fun r hr q => by
      induction q using Quotient.inductionOn with
      | h x => exact (Submodule.Quotient.mk_eq_zero JP).mpr (sm_mj hr x)
    obtain ⟨C, hLC⟩ := ex_co K B hannQ L
    obtain ⟨ebar, hebar2, hebarR⟩ := pr_oi hLC
    obtain ⟨e0m, he0m⟩ := pr_l hP (ofHom JP.mkQ) JP.mkQ_surjective
      (ofHom (ebar.comp JP.mkQ))
    let e0 : P →ₗ[B] P := e0m.hom
    have he0 : ∀ x : P, JP.mkQ (e0 x) = ebar (JP.mkQ x) :=
      fun x => congr_hom he0m x
    let δ : P →ₗ[B] P := e0 ∘ₗ e0 - e0
    have hδJP : ∀ x : P, δ x ∈ JP := fun x =>
      (Submodule.Quotient.mk_eq_zero JP).mp (by
        change JP.mkQ (e0 (e0 x)) - JP.mkQ (e0 x) = 0
        rw [he0 (e0 x), he0 x, ← LinearMap.comp_apply, hebar2, sub_self])
    have hδ2 : δ ∘ₗ δ = 0 := by
      ext x
      refine span_induction (p := fun y _ => δ y = 0) ?_ (map_zero δ)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun s _ _ hz => by rw [map_smul, hz, smul_zero]) (hδJP x)
      rintro _ ⟨r, hr, y, rfl⟩
      rw [map_smul]; exact ja_aj hJ2 (hδJP y) r hr
    obtain ⟨he2, hediff⟩ := cu_i e0 hδ2
    let e : P →ₗ[B] P := (3 : ℤ) • (e0 ∘ₗ e0) - (2 : ℤ) • (e0 ∘ₗ e0 ∘ₗ e0)
    have hmk_e : ∀ x : P, JP.mkQ (e x) = ebar (JP.mkQ x) := fun x => by
      have hd : e x - e0 x ∈ JP := by rw [hediff x]; exact hδJP _
      have hq : JP.mkQ (e x) = JP.mkQ (e0 x) :=
        sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero JP).mpr hd)
      exact hq.trans (he0 x)
    let Q : Submodule B P := LinearMap.ker e
    let retQ : P →ₗ[B] Q :=
      { toFun := fun x => ⟨x - e x, by
          change e (x - e x) = 0
          rw [map_sub, ← LinearMap.comp_apply, he2, sub_self]⟩
        map_add' := fun x y => Subtype.ext (by
          change (x + y) - e (x + y) = (x - e x) + (y - e y)
          rw [map_add]; abel)
        map_smul' := fun b x => Subtype.ext (by
          change b • x - e (b • x) = b • (x - e x)
          rw [map_smul, smul_sub]) }
    have hretQ : Retract (of B Q) P :=
      { i := ofHom Q.subtype
        r := ofHom retQ
        retract := by
          ext ⟨x, hx⟩
          change x - e x = x
          rw [hx, sub_zero] }
    have hPQ : Projective (of B Q) := re_p hretQ hP
    have hJP_ker : JP ≤ LinearMap.ker π.hom := Submodule.span_le.mpr (by
      rintro _ ⟨r, hr, x, rfl⟩
      change π.hom (r • x) = 0
      rw [map_smul]; exact hann r hr (π.hom x))
    have hsurjQ : Surjective (π.hom.comp Q.subtype) := fun n => by
      obtain ⟨x, hx⟩ := hsj n
      have hmem : JP.mkQ (e x) ∈ L := by
        rw [hmk_e x, ← hebarR]; exact ⟨JP.mkQ x, rfl⟩
      obtain ⟨z, hz, hze⟩ := hmem
      have hdf : e x - z ∈ JP := (Submodule.Quotient.mk_eq_zero JP).mp (by
        change JP.mkQ (e x) - JP.mkQ z = 0; rw [← hze, sub_self])
      have hπe : π.hom (e x) = 0 := by
        have h1 : π.hom (e x - z) = 0 := hJP_ker hdf
        have hzx : π.hom z = 0 := hz
        rw [map_sub, hzx, sub_zero] at h1; exact h1
      refine ⟨retQ x, ?_⟩
      change π.hom (x - e x) = n
      rw [map_sub, hπe, sub_zero, hx]
    have hQlt : Q < ⊤ := lt_top_iff_ne_top.mpr fun htop => hLne (eq_bot_iff.mpr fun q hq => by
      obtain ⟨x, hxq⟩ := JP.mkQ_surjective q
      rw [← hxq] at hq ⊢; have heq : ebar (JP.mkQ x) = JP.mkQ x := by
        rw [← hebarR] at hq; obtain ⟨y, hy⟩ := hq
        rw [← hy]; exact LinearMap.congr_fun hebar2 y
      have hxQ : x ∈ Q := by rw [htop]; trivial
      have hex0 : e x = 0 := hxQ
      rw [← heq, ← hmk_e x, hex0, map_zero]; exact Submodule.zero_mem ⊥)
    obtain ⟨hFQ, _, hltfn⟩ := fn_sb K B P Q
    have hlt : kRk K B (of B Q) < k := (hltfn hQlt).trans_eq hfk
    exact Nat.not_le_of_lt hlt (hmin _
      ⟨of B Q, hFQ, ofHom (π.hom.comp Q.subtype), hPQ, hsurjQ, rfl⟩)
  let Ker := LinearMap.ker π.hom
  let S : ShortComplex (ModuleCat.{u} B) :=
    ShortComplex.mk (ofHom Ker.subtype) π (by ext x; exact x.2)
  have hSE : S.ShortExact :=
    mc_se _ _ _ (fun x hx => ⟨⟨x, hx⟩, rfl⟩) Ker.injective_subtype hsj
  have hFKer : Module.Finite B Ker := (fn_sb K B P Ker).1
  have hannKer : ∀ r ∈ jacobson B, ∀ x : Ker, r • x = 0 := fun r hr x =>
    Subtype.ext (ja_aj hJ2 (hker_le x.2) r hr)
  exact ⟨S, hSE, rfl, hP, hFKer, hannKer⟩

private lemma si_ja {B : Type u} [Ring B] (U : ModuleCat.{u} B) [Simple U] :
    ∀ r ∈ jacobson B, ∀ x : U, r • x = 0 := by
  have _ : IsSimpleModule B U := inferInstance
  intro r hr x
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · let fx : B →ₗ[B] U := LinearMap.toSpanSingleton B U x
    let ann : Submodule B B := LinearMap.ker fx
    have hsj : Surjective fx := fun y => by
      have hne : Submodule.span B ({x} : Set U) ≠ ⊥ := fun h =>
        hx ((mem_bot B).mp (h ▸ subset_span rfl))
      have htop := (eq_bot_or_eq_top (Submodule.span B ({x} : Set U))).resolve_left hne
      have hy : y ∈ Submodule.span B ({x} : Set U) := by rw [htop]; trivial
      exact Submodule.mem_span_singleton.mp hy
    let e : (B ⧸ ann) ≃ₗ[B] U := LinearMap.quotKerEquivOfSurjective fx hsj
    have hsimpQ : IsSimpleModule B (B ⧸ ann) := e.symm.isSimpleModule_iff.mp inferInstance
    have hco : IsCoatom ann := isSimpleModule_iff_isCoatom.mp hsimpQ
    have hle : Module.jacobson B B ≤ ann := sInf_le hco
    exact hle hr

private lemma rsq_d (K B : Type u) [Field K] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (hJ2 : jacobson B ^ 2 = ⊥) (m : ℕ)
    (hgl : ∀ M : ModuleCat.{u} B, HasProjectiveDimensionLE M (2 * m + 1))
    (S : ModuleCat.{u} B) [Simple S] :
    HasInjectiveDimensionLE S m ∨ HasProjectiveDimensionLE S m := by
  by_cases hI : HasInjectiveDimensionLE S m
  · exact inl hI
  · refine inr ?_
    obtain ⟨U, hSU, e0, he0⟩ := ex_se K B hI
    have hiter : ∀ (t : ℕ) (V : ModuleCat.{u} B) [Module.Finite B V],
        (∀ r ∈ jacobson B, ∀ x : V, r • x = 0) →
        HasProjectiveDimensionLE V (m + t) →
        (∃ e : Ext.{u} V S t, e ≠ 0) →
        HasProjectiveDimensionLE S m := by
      intro t
      induction t with
      | zero =>
        intro V _ hann hpdV ⟨e, he⟩
        let f : V ⟶ S := Ext.homEquiv₀ e
        have hf : f ≠ 0 := fun h => he (by
          rw [← Ext.mk₀_homEquiv₀_apply e]; change Ext.mk₀ f = 0
          rw [h, Ext.mk₀_zero])
        have hsj : Surjective f.hom := by
          have _ : IsSimpleModule B S := inferInstance
          have hne : LinearMap.range f.hom ≠ ⊥ := fun h => hf (by
            ext v
            exact (mem_bot B).mp (h ▸ ⟨v, rfl⟩))
          have htop := (eq_bot_or_eq_top (LinearMap.range f.hom)).resolve_left hne
          exact LinearMap.range_eq_top.mp htop
        obtain ⟨C, hC⟩ := ex_co K B hann (LinearMap.ker f.hom)
        let fC : C →ₗ[B] S := f.hom.comp C.subtype
        have hbij : Bijective fC := by
          refine ⟨fun c1 c2 h => Subtype.ext ?_, fun s => ?_⟩
          · have hsub : (c1 : V) - (c2 : V) ∈ LinearMap.ker f.hom := by
              change f.hom ((c1 : V) - (c2 : V)) = 0
              rw [map_sub]; exact sub_eq_zero.mpr h
            have h0 := Submodule.disjoint_def.mp hC.disjoint _ hsub (C.sub_mem c1.2 c2.2)
            exact sub_eq_zero.mp h0
          · obtain ⟨v, rfl⟩ := hsj s
            have htop : v ∈ LinearMap.ker f.hom ⊔ C := by
              rw [codisjoint_iff.mp hC.codisjoint]; trivial
            obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp htop
            refine ⟨⟨z, hz⟩, ?_⟩
            have hy0 : f.hom y = 0 := hy
            change f.hom z = f.hom (y + z)
            rw [map_add, hy0, zero_add]
        let eC : C ≃ₗ[B] S := ofBijective fC hbij
        have hret : Retract S V :=
          { i := ofHom (C.subtype.comp eC.symm.toLinearMap)
            r := f
            retract := by ext s; exact eC.apply_symm_apply s }
        have _ : HasProjectiveDimensionLT V (m + 1) := hpdV
        exact hret.hasProjectiveDimensionLT (m + 1)
      | succ t ih =>
        intro V _ hann hpdV ⟨e, he⟩
        obtain ⟨Seq, hSE, rfl, hP, hFOm, hannOm⟩ :=
          ex_mp K B hJ2 V hann
        have hpdOm : HasProjectiveDimensionLE Seq.X₁ (m + t) :=
          (hSE.hasProjectiveDimensionLT_X₃_iff (m + t) hP).mp hpdV
        have _ : HasProjectiveDimensionLT Seq.X₂ 1 :=
          projective_iff_hasProjectiveDimensionLT_one.mp hP
        have hgz : (Ext.mk₀ Seq.g).comp e (Nat.zero_add _) = 0 :=
          Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (by omega)
        obtain ⟨x1, hx1⟩ := Ext.contravariant_sequence_exact₃ hSE S e hgz
          (by omega : 1 + t = t + 1)
        have hx1ne : x1 ≠ 0 := fun h => he (by rw [← hx1, h, Ext.comp_zero])
        exact ih Seq.X₁ hannOm hpdOm ⟨x1, hx1ne⟩
    have _ : Simple U := hSU
    have _ : Module.Finite B U := fi_os U
    have hpdU : HasProjectiveDimensionLE U (m + (m + 1)) := by
      have heq : m + (m + 1) = 2 * m + 1 := by omega
      rw [heq]; exact hgl U
    exact hiter (m + 1) U (si_ja U) hpdU ⟨e0, he0⟩

/-! ## Layer 2: Radical-square-zero tree algebras and W-string modules -/

private inductive QBs {n : ℕ} (adj : Fin n → Fin n → Bool) : Type
  | idem (i : Fin n) : QBs adj
  | arr (i j : Fin n) (h : adj i j = true) : QBs adj

private instance instDecEqQBas {n : ℕ} {adj : Fin n → Fin n → Bool} : DecidableEq (QBs adj)
  | .idem i, .idem j =>
    if h : i = j then isTrue (h ▸ rfl) else isFalse fun hc => h (QBs.idem.inj hc)
  | .idem _, .arr _ _ _ => isFalse fun h => by cases h
  | .arr _ _ _, .idem _ => isFalse fun h => by cases h
  | .arr i1 j1 h1, .arr i2 j2 _ =>
    if h : i1 = i2 ∧ j1 = j2 then
      isTrue (by cases h.1; cases h.2; rfl) else
      isFalse fun hc => by cases hc; exact h ⟨rfl, rfl⟩

private def qB_v {n : ℕ} (adj : Fin n → Fin n → Bool) :
    QBs adj ≃ Fin n ⊕ { p : Fin n × Fin n // adj p.1 p.2 = true } where
  toFun
    | .idem i => Sum.inl i
    | .arr i j h => Sum.inr ⟨(i, j), h⟩
  invFun
    | Sum.inl i => .idem i
    | Sum.inr ⟨(i, j), h⟩ => .arr i j h
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨⟨i, j⟩, h⟩ <;> rfl

private instance instFintypeQBas {n : ℕ} {adj : Fin n → Fin n → Bool} : Fintype (QBs adj) :=
  Fintype.ofEquiv _ (qB_v adj).symm

private structure Rsq (K : Type u) {n : ℕ} (adj : Fin n → Fin n → Bool) : Type u where
  fn : QBs adj → K

private instance {K : Type u} {n : ℕ} {adj : Fin n → Fin n → Bool} :
    CoeFun (Rsq K adj) (fun _ => QBs adj → K) where
  coe a := a.fn

private lemma r_ex {K : Type u} {n : ℕ} {adj : Fin n → Fin n → Bool}
    {a b : Rsq K adj} (h : ∀ x, a x = b x) : a = b := by
  cases a; cases b; exact congrArg Rsq.mk (funext h)

private def rMl {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (a b : Rsq K adj) : Rsq K adj :=
  ⟨fun x => match x with
    | .idem i => a (.idem i) * b (.idem i)
    | .arr i j h => a (.idem j) * b (.arr i j h) + a (.arr i j h) * b (.idem i)⟩

private def rOn {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool} : Rsq K adj :=
  ⟨fun x => match x with
    | .idem _ => 1
    | .arr _ _ _ => 0⟩

private instance instRingRadSqAlg {K : Type u} [Field K] {n : ℕ}
    {adj : Fin n → Fin n → Bool} : Ring (Rsq K adj) where
  add a b := ⟨fun x => a x + b x⟩
  add_assoc _ _ _ := r_ex fun _ => add_assoc _ _ _
  zero := ⟨fun _ => 0⟩
  zero_add _ := r_ex fun _ => zero_add _
  add_zero _ := r_ex fun _ => add_zero _
  nsmul m a := ⟨fun x => m • a x⟩
  nsmul_zero a := r_ex fun x => zero_nsmul (a x)
  nsmul_succ m a := r_ex fun x => succ_nsmul (a x) m
  neg a := ⟨fun x => -a x⟩
  sub a b := ⟨fun x => a x - b x⟩
  sub_eq_add_neg _ _ := r_ex fun _ => sub_eq_add_neg _ _
  zsmul m a := ⟨fun x => m • a x⟩
  zsmul_zero' a := r_ex fun x => SubNegMonoid.zsmul_zero' (a x)
  zsmul_succ' m a := r_ex fun x => SubNegMonoid.zsmul_succ' m (a x)
  zsmul_neg' m a := r_ex fun x => SubNegMonoid.zsmul_neg' m (a x)
  neg_add_cancel _ := r_ex fun _ => neg_add_cancel _
  add_comm _ _ := r_ex fun _ => add_comm _ _
  mul := rMl
  one := rOn
  one_mul a := r_ex fun x => by cases x <;> change (rMl rOn a) _ = _ <;>
    simp [rMl, rOn]
  mul_one a := r_ex fun x => by cases x <;> change (rMl a rOn) _ = _ <;>
    simp [rMl, rOn]
  zero_mul a := r_ex fun x => by cases x <;> change (rMl ⟨fun _ => 0⟩ a) _ = 0 <;>
    simp [rMl]
  mul_zero a := r_ex fun x => by cases x <;> change (rMl a ⟨fun _ => 0⟩) _ = 0 <;>
    simp [rMl]
  mul_assoc a b c := r_ex fun x => by
    cases x <;> change (rMl (rMl a b) c) _ = (rMl a (rMl b c)) _ <;>
      simp [rMl] <;> ring
  left_distrib a b c := r_ex fun x => by
    cases x <;> change (rMl a ⟨fun y => b y + c y⟩) _ = (rMl a b) _ + (rMl a c) _ <;>
      simp [rMl] <;> ring
  right_distrib a b c := r_ex fun x => by
    cases x <;> change (rMl ⟨fun y => a y + b y⟩ c) _ = (rMl a c) _ + (rMl b c) _ <;>
      simp [rMl] <;> ring
  natCast m := ⟨fun x => (m : K) * rOn x⟩
  natCast_zero := r_ex fun x => by change ((0 : ℕ) : K) * rOn x = 0; simp
  natCast_succ m := r_ex fun x => by
    change ((m + 1 : ℕ) : K) * rOn x = (m : K) * rOn x + rOn x
    cases x <;> simp [rOn]
  intCast m := ⟨fun x => (m : K) * rOn x⟩
  intCast_ofNat m := r_ex fun x => by
    change ((m : ℤ) : K) * rOn x = (m : K) * rOn x; simp
  intCast_negSucc m := r_ex fun x => by
    change (Int.negSucc m : K) * rOn x = -(((m + 1 : ℕ) : K) * rOn x)
    cases x <;> simp [rOn]

private instance {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool} :
    Module K (Rsq K adj) where
  smul c a := ⟨fun x => c * a x⟩
  one_smul _ := r_ex fun _ => one_mul _
  mul_smul _ _ _ := r_ex fun _ => mul_assoc _ _ _
  smul_zero _ := r_ex fun _ => mul_zero _
  smul_add _ _ _ := r_ex fun _ => mul_add _ _ _
  add_smul _ _ _ := r_ex fun _ => add_mul _ _ _
  zero_smul _ := r_ex fun _ => zero_mul _

private instance instAlgebraRadSqAlg {K : Type u} [Field K] {n : ℕ}
    {adj : Fin n → Fin n → Bool} : Algebra K (Rsq K adj) :=
  Algebra.ofModule
    (fun c a b => r_ex fun x => by
      cases x
      · change (c * a (.idem _)) * b (.idem _) = c * (a (.idem _) * b (.idem _)); ring
      · change (c * a (.idem _)) * b (.arr _ _ _) + (c * a (.arr _ _ _)) * b (.idem _) =
          c * (a (.idem _) * b (.arr _ _ _) + a (.arr _ _ _) * b (.idem _)); ring)
    (fun c a b => r_ex fun x => by
      cases x
      · change a (.idem _) * (c * b (.idem _)) = c * (a (.idem _) * b (.idem _)); ring
      · change a (.idem _) * (c * b (.arr _ _ _)) + a (.arr _ _ _) * (c * b (.idem _)) =
          c * (a (.idem _) * b (.arr _ _ _) + a (.arr _ _ _) * b (.idem _)); ring)

private def rs_v (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool) :
    Rsq K adj ≃ₗ[K] (QBs adj → K) where
  toFun a := a.fn
  invFun f := ⟨f⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool} :
    FiniteDimensional K (Rsq K adj) :=
  Module.Finite.equiv (rs_v K adj).symm

private def rsqB {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (x : QBs adj) : Rsq K adj :=
  ⟨fun y => if y = x then 1 else 0⟩

private lemma rs_ma {K : Type u} {n : ℕ} {adj : Fin n → Fin n → Bool}
    (f : QBs adj → K) (x : QBs adj) : (⟨f⟩ : Rsq K adj) x = f x := rfl

private lemma rsq_b {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (x y : QBs adj) : rsqB (K := K) x y = if y = x then 1 else 0 := rfl

private lemma r_ad {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (a b : Rsq K adj) (x : QBs adj) : (a + b) x = a x + b x := rfl

private lemma r_sb {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (a b : Rsq K adj) (x : QBs adj) : (a - b) x = a x - b x := rfl

private lemma r_ng {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (a : Rsq K adj) (x : QBs adj) : (-a) x = -a x := rfl

private lemma r_sm {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (c : K) (a : Rsq K adj) (x : QBs adj) : (c • a) x = c * a x := rfl

private lemma r_zr {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (x : QBs adj) : (0 : Rsq K adj) x = 0 := rfl

private lemma r1_id {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (i : Fin n) : (1 : Rsq K adj) (.idem i) = 1 := rfl

private lemma r1_ar {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (i j : Fin n) (h : adj i j = true) : (1 : Rsq K adj) (.arr i j h) = 0 := rfl

private lemma rm_id {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (a b : Rsq K adj) (i : Fin n) : (a * b) (.idem i) = a (.idem i) * b (.idem i) := rfl

private lemma rm_ar {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (a b : Rsq K adj) (i j : Fin n) (h : adj i j = true) :
    (a * b) (.arr i j h) = a (.idem j) * b (.arr i j h) + a (.arr i j h) * b (.idem i) := rfl

private lemma r_su {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {ι : Type*} (s : Finset ι) (f : ι → Rsq K adj) (x : QBs adj) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r_ad, ih]

private lemma ja_se {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (hS : jacobson S ^ 2 = ⊥) : jacobson R ^ 2 = ⊥ := by
  have _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have hmem : ∀ r ∈ jacobson R, e r ∈ jacobson S :=
    fun r hr => Ring.le_comap_jacobson e.toRingHom hr
  rw [eq_bot_iff, (jacobson _).pow_succ, (jacobson _).pow_one, Ideal.mul_le]; intro a ha b hb
  rw [Ideal.mem_bot]; apply e.injective
  rw [map_zero, map_mul]; have hp : e a * e b ∈ jacobson S ^ 2 := by
    rw [(jacobson S).pow_succ, (jacobson S).pow_one]
    exact Ideal.mul_mem_mul (hmem a ha) (hmem b hb)
  rwa [hS, Ideal.mem_bot] at hp

/-! ### Simple, projective, and injective left modules over `Rsq K adj` -/

private structure QSp (K : Type u) {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) : Type u where
  val : K

private instance {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool} {i : Fin n} :
    AddCommGroup (QSp K adj i) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc _ _ _ := congrArg QSp.mk (add_assoc _ _ _)
  zero_add _ := congrArg QSp.mk (zero_add _)
  add_zero _ := congrArg QSp.mk (add_zero _)
  add_comm _ _ := congrArg QSp.mk (add_comm _ _)
  neg_add_cancel _ := congrArg QSp.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg QSp.mk (sub_eq_add_neg _ _)
  nsmul_zero x := congrArg QSp.mk (zero_nsmul x.val)
  nsmul_succ m x := congrArg QSp.mk (succ_nsmul x.val m)
  zsmul_zero' x := congrArg QSp.mk (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' _ _ := congrArg QSp.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg QSp.mk (SubNegMonoid.zsmul_neg' _ _)

private instance {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool} {i : Fin n} :
    Module (Rsq K adj) (QSp K adj i) where
  smul a x := ⟨a (.idem i) * x.val⟩
  one_smul x := congrArg QSp.mk (one_mul x.val)
  mul_smul _ _ _ := congrArg QSp.mk (mul_assoc _ _ _)
  smul_zero _ := congrArg QSp.mk (mul_zero _)
  smul_add _ _ _ := congrArg QSp.mk (mul_add _ _ _)
  add_smul _ _ _ := congrArg QSp.mk (add_mul _ _ _)
  zero_smul _ := congrArg QSp.mk (zero_mul _)

private lemma qS_n (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (i : Fin n) : Nontrivial (QSp K adj i) :=
  ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg QSp.val h)⟩

private lemma qS_sp (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (i : Fin n) : Simple (of (Rsq K adj) (QSp K adj i)) := by
  rw [simple_iff_isSimpleModule', isSimpleModule_iff]; have _ := qS_n K adj i
  refine ⟨fun U => Classical.or_iff_not_imp_left.mpr fun hne => ?_⟩
  rw [eq_top_iff]; intro y _
  obtain ⟨x, hxU, hx0⟩ : ∃ x ∈ U, x ≠ (0 : QSp K adj i) := by
    by_contra hall
    exact hne (eq_bot_iff.mpr fun x hx => Classical.byContradiction fun h0 => hall ⟨x, hx, h0⟩)
  have hxv : x.val ≠ 0 := fun h => hx0 (by cases x; exact congrArg QSp.mk h)
  have heq : ((y.val * x.val⁻¹) • (1 : Rsq K adj)) • x = y := by
    rcases y with ⟨yv⟩
    apply congrArg QSp.mk
    change yv * x.val⁻¹ * 1 * x.val = yv
    field_simp
  exact heq ▸ U.smul_mem _ hxU

private lemma rs_js (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool) :
    jacobson (Rsq K adj) ^ 2 = ⊥ := by
  have hle : ∀ a ∈ jacobson (Rsq K adj), ∀ i : Fin n, a (.idem i) = 0 := fun a ha i => by
    have _ := qS_sp K adj i
    have h0 := congrArg QSp.val
      (si_ja (of (Rsq K adj) (QSp K adj i)) a ha ⟨1⟩)
    change a (.idem i) * 1 = 0 at h0
    rwa [mul_one] at h0
  rw [eq_bot_iff, (jacobson _).pow_succ, (jacobson _).pow_one, Ideal.mul_le]; intro a ha b hb
  rw [Ideal.mem_bot]; refine r_ex fun x => ?_
  cases x with
  | idem i => simp [rm_id, r_zr, hle a ha i]
  | arr i j h => simp [rm_ar, r_zr, hle a ha j, hle b hb i]

private lemma qS_f (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (i : Fin n) : Module.Finite (Rsq K adj) (QSp K adj i) := by
  have _ := qS_sp K adj i
  exact fi_os (of (Rsq K adj) (QSp K adj i))

private lemma qS_ia (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (S : ModuleCat.{u} (Rsq K adj)) [Simple S] :
    ∃ i : Fin n, Nonempty (of (Rsq K adj) (QSp K adj i) ≅ S) := by
  have hS : IsSimpleModule (Rsq K adj) S := inferInstance
  have _ : Nontrivial S := hS.nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hsum : (∑ i : Fin n, rsqB (K := K) (QBs.idem (adj := adj) i)) = 1 :=
    r_ex fun x => by
      rw [r_su]
      cases x with
      | idem j => rw [r1_id]; simp [rsq_b]
      | arr j l h => rw [r1_ar]; simp [rsq_b]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, rsqB (K := K) (adj := adj) (.idem i) • s ≠ 0 := by
    by_contra hall
    apply hs
    rw [← one_smul (Rsq K adj) s, ← hsum, Finset.sum_smul]
    exact sum_eq_zero fun i _ => Classical.not_not.mp fun h => hall ⟨i, h⟩
  let s0 : S := rsqB (K := K) (QBs.idem (adj := adj) i) • s
  have hann : ∀ a : Rsq K adj, (∀ j, a (.idem j) = 0) → a • s0 = 0 := fun a ha => by
    let U : Submodule (Rsq K adj) S :=
      Submodule.span (Rsq K adj)
        { z : S | ∃ b : Rsq K adj, (∀ j, b (.idem j) = 0) ∧ ∃ t : S, b • t = z }
    have hUbot : U = ⊥ := (eq_bot_or_eq_top U).resolve_right fun htop => hi (by
      have hs0U : s0 ∈ U := by rw [htop]; trivial
      have hkill : ∀ z ∈ U, ∀ b : Rsq K adj, (∀ j, b (.idem j) = 0) → b • z = 0 :=
        fun z hz => span_induction
          (by rintro _ ⟨b', hb', t, rfl⟩ b hb
              rw [smul_smul]; have hbb : b * b' = 0 := r_ex fun x => by
                cases x <;> simp [rm_id, rm_ar, r_zr, hb, hb']
              rw [hbb, zero_smul])
          (fun b _ => smul_zero b)
          (fun _ _ _ _ h1 h2 b hb => by rw [smul_add, h1 b hb, h2 b hb, add_zero])
          (fun r _ _ hw b hb => by
            rw [smul_smul]; exact hw (b * r) fun j => by simp [rm_id, hb j]) hz
      have htop' : ∀ t : S, t ∈ U := fun t => by rw [htop]; trivial
      have hU0 : ∀ z ∈ U, z = 0 := fun z hz => span_induction
        (by rintro _ ⟨b, hb, t, rfl⟩; exact hkill t (htop' t) b hb)
        rfl (fun _ _ _ _ h1 h2 => by rw [h1, h2, add_zero])
        (fun r _ _ hw => by rw [hw, smul_zero]) hz
      exact hU0 s0 hs0U)
    have hmem : a • s0 ∈ U := subset_span ⟨a, ha, s0, rfl⟩
    rwa [hUbot, mem_bot] at hmem
  have has0 : ∀ a : Rsq K adj, a • s0 = (a (.idem i) • (1 : Rsq K adj)) • s0 := fun a => by
    let d := (a - a (.idem i) • (1 : Rsq K adj)) * rsqB (.idem i)
    have hd0 : ∀ j, d (.idem j) = 0 := fun j => by
      rw [rm_id, r_sb, r_sm, r1_id, rsq_b]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hd1 : d * rsqB (.idem i) = d := r_ex fun x => by
      cases x with
      | idem j => rw [rm_id, hd0 j, zero_mul]
      | arr j l h =>
        rw [rm_ar, hd0 l, zero_mul, zero_add, rsq_b]
        by_cases hj : j = i
        · subst hj; simp
        · simp [d, rm_ar, rsq_b, hj]
    have h0 : d • s0 = 0 := hann d hd0
    have hds : d • s0 = (a - a (.idem i) • (1 : Rsq K adj)) • s0 := by
      change d • (rsqB (.idem i) • s) = _
      rw [← mul_smul, hd1, mul_smul]
    exact sub_eq_zero.mp (by rw [← sub_smul, ← hds, h0])
  let φ : QSp K adj i →ₗ[Rsq K adj] S :=
    { toFun := fun c => (c.val • (1 : Rsq K adj)) • s0
      map_add' := fun c1 c2 => by
        change ((c1.val + c2.val) • (1 : Rsq K adj)) • s0 = _
        rw [add_smul, add_smul]
      map_smul' := fun a c => by
        change ((a (.idem i) * c.val) • (1 : Rsq K adj)) • s0 =
          a • ((c.val • (1 : Rsq K adj)) • s0)
        have hcm1 : a * (c.val • (1 : Rsq K adj)) = (c.val • (1 : Rsq K adj)) * a := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
        have hsc : ((c.val • (1 : Rsq K adj)) * (a (.idem i) • (1 : Rsq K adj))) =
            (a (.idem i) * c.val) • (1 : Rsq K adj) := by
          rw [Algebra.smul_mul_assoc, one_mul, smul_smul, mul_comm]
        calc ((a (.idem i) * c.val) • (1 : Rsq K adj)) • s0
            = (c.val • (1 : Rsq K adj)) • ((a (.idem i) • (1 : Rsq K adj)) • s0) := by
                rw [← hsc, mul_smul]
          _ = (c.val • (1 : Rsq K adj)) • (a • s0) := by rw [← has0 a]
          _ = a • ((c.val • (1 : Rsq K adj)) • s0) := by
                rw [← mul_smul, ← hcm1, mul_smul] }
  have hφne : ofHom φ ≠ 0 := fun h => by
    have h1 := congr_hom h ⟨1⟩
    change ((1 : K) • (1 : Rsq K adj)) • s0 = 0 at h1
    rw [one_smul, one_smul] at h1; exact hi h1
  have _ : Simple (of (Rsq K adj) (QSp K adj i)) := qS_sp K adj i
  have _ : IsSimpleModule (Rsq K adj) (QSp K adj i) :=
    (simple_iff_isSimpleModule' _).mp (qS_sp K adj i)
  have _ : Mono (ofHom φ) := (ModuleCat.mono_iff_injective _).mpr
    (LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right fun htop =>
      hφne (by ext x; exact (by rw [htop]; trivial : x ∈ LinearMap.ker φ))))
  have _ : Epi (ofHom φ) := (ModuleCat.epi_iff_surjective _).mpr
    (LinearMap.range_eq_top.mp ((eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot =>
      hφne (by ext x; have hx : φ x ∈ LinearMap.range φ := ⟨x, rfl⟩; rwa [hbot, mem_bot] at hx)))
  have _ : IsIso (ofHom φ) := isIso_of_mono_of_epi (ofHom φ)
  exact ⟨i, ⟨asIso (ofHom φ)⟩⟩

private def qPS (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) :
    Submodule (Rsq K adj) (Rsq K adj) where
  carrier := { a | a = a * rsqB (.idem i) }
  add_mem' ha hb := by change _ + _ = (_ + _) * _; rw [add_mul, ← ha, ← hb]
  zero_mem' := by change 0 = 0 * _; rw [zero_mul]
  smul_mem' b a ha := by change b * a = (b * a) * _; rw [mul_assoc, ← ha]

private lemma qP_pj (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (i : Fin n) : Projective (of (Rsq K adj) (qPS K adj i)) := by
  let r : Rsq K adj →ₗ[Rsq K adj] qPS K adj i :=
    { toFun := fun a => ⟨a * rsqB (.idem i), by
        change a * rsqB (.idem i) = a * rsqB (.idem i) * rsqB (.idem i)
        rw [mul_assoc]
        congr 1
        refine r_ex fun x => ?_; cases x <;> simp [rm_id, rm_ar, rsq_b]⟩
      map_add' := fun a b => Subtype.ext (add_mul a b _)
      map_smul' := fun b a => Subtype.ext (mul_assoc b a _) }
  have hret : Retract (of (Rsq K adj) (qPS K adj i))
      (of (Rsq K adj) (Rsq K adj)) :=
    { i := ofHom (qPS K adj i).subtype
      r := ofHom r
      retract := by ext ⟨a, ha⟩; exact ha.symm }
  have hfree : Projective (of (Rsq K adj) (Rsq K adj)) := by
    have _ : Module.Projective (Rsq K adj) (Rsq K adj) :=
      Module.Projective.of_basis (Module.Basis.singleton Unit (Rsq K adj))
    exact inferInstance
  exact re_p hret hfree

private lemma qP_m {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {i : Fin n} (a : Rsq K adj) : a ∈ qPS K adj i ↔ (∀ k, k ≠ i → a (.idem k) = 0) ∧
      (∀ k j (h : adj k j = true), k ≠ i → a (.arr k j h) = 0) := by
  change a = a * rsqB (.idem i) ↔ _
  constructor
  · intro ha
    refine ⟨fun k hk => ?_, fun k j h hk => ?_⟩
    · have := congr_fun (congrArg Rsq.fn ha) (.idem k)
      simpa [rm_id, rsq_b, r_ad, r_sb, r_ng, r_sm, r_zr, r1_id, r1_ar, hk] using this
    · have := congr_fun (congrArg Rsq.fn ha) (.arr k j h)
      simpa [rm_ar, rsq_b, r_ad, r_sb, r_ng, r_sm, r_zr, r1_id, r1_ar, hk] using this
  · rintro ⟨h1, h2⟩
    refine r_ex fun x => ?_
    cases x with
    | idem k =>
      by_cases hk : k = i
      · subst hk; simp [rm_id, rsq_b]
      · simp [rm_id, rsq_b, hk, h1 k hk]
    | arr k j h =>
      by_cases hk : k = i
      · subst hk
        by_cases hj : j = k
        · subst hj; simp [rm_ar, rsq_b]
        · simp [rm_ar, rsq_b]
      · simp [rm_ar, rsq_b, hk, h2 k j h hk]

private lemma qP_s (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ k, adj k k = false) (i : Fin n) :
    ∃ (f : of (Rsq K adj) (∀ j : { j : Fin n // adj i j = true }, QSp K adj j.1)
          ⟶ of (Rsq K adj) (qPS K adj i)) (g : of (Rsq K adj) (qPS K adj i)
          ⟶ of (Rsq K adj) (QSp K adj i)) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact ∧
      (∀ x, (g.hom x).val = x.1 (.idem i)) := by
  let Out := { j : Fin n // adj i j = true }
  let mkArr : (Out → QSp K adj i) → Unit := fun _ => ()
  let _ := mkArr
  let fl : (∀ j : Out, QSp K adj j.1) →ₗ[Rsq K adj] qPS K adj i :=
    { toFun := fun v =>
        ⟨⟨fun x => match x with
          | .idem _ => 0
          | .arr k j h => if hk : k = i then (v ⟨j, hk ▸ h⟩).val else 0⟩,
         (qP_m _).mpr ⟨fun _ _ => rfl, fun k _ _ hk => dif_neg hk⟩⟩
      map_add' := fun v1 v2 => Subtype.ext (r_ex fun x => by
        cases x with
        | idem _ => change (0 : K) = 0 + 0; simp
        | arr k j h =>
          change (if hk : k = i then (v1 ⟨j, hk ▸ h⟩ + v2 ⟨j, hk ▸ h⟩).val else 0) =
            (if hk : k = i then (v1 ⟨j, hk ▸ h⟩).val else 0) +
            (if hk : k = i then (v2 ⟨j, hk ▸ h⟩).val else 0)
          by_cases hk : k = i
          · subst hk; simp; rfl
          · simp [hk])
      map_smul' := fun b v => Subtype.ext (r_ex fun x => by
        cases x with
        | idem _ => change (0 : K) = b (.idem _) * 0; simp
        | arr k j h =>
          change (if hk : k = i then (b • v ⟨j, hk ▸ h⟩).val else 0) =
            b (.idem j) * (if hk : k = i then (v ⟨j, hk ▸ h⟩).val else 0) + b (.arr k j h) * 0
          by_cases hk : k = i
          · subst hk; simp; rfl
          · simp [hk]) }
  let gl : qPS K adj i →ₗ[Rsq K adj] QSp K adj i :=
    { toFun := fun a => ⟨a.1 (.idem i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hw : ofHom fl ≫ ofHom gl = 0 := by ext v; rfl
  refine ⟨ofHom fl, ofHom gl, hw, mc_se _ _ _ ?_ ?_ ?_, fun _ => rfl⟩
  · intro ⟨a, ha⟩ hga
    have hai : a (.idem i) = 0 := congrArg QSp.val hga
    obtain ⟨h1, h2⟩ := (qP_m a).mp ha
    refine ⟨fun j => ⟨a (.arr i j.1 j.2)⟩, Subtype.ext (r_ex fun x => ?_)⟩
    cases x with
    | idem k =>
      by_cases hk : k = i
      · subst hk; exact hai.symm
      · exact (h1 k hk).symm
    | arr k j h =>
      by_cases hk : k = i
      · subst hk; simp [fl]
      · simp [fl, hk, h2 k j h hk]
  · intro v1 v2 hv
    funext ⟨j, hj⟩
    have := congr_fun (congrArg (fun z => z.1.fn) hv) (.arr i j hj)
    exact congrArg QSp.mk (by simpa [fl] using this)
  · intro ⟨c⟩
    have hmem : c • rsqB (K := K) (QBs.idem (adj := adj) i) ∈ qPS K adj i := by
      refine (qP_m _).mpr ⟨fun k hk => by simp [rsq_b, r_sm, hk],
        fun k j h _ => by simp [rsq_b, r_sm]⟩
    have _ := hloop
    exact ⟨⟨c • rsqB (.idem i), hmem⟩, congrArg QSp.mk (by simp [rsq_b, r_sm])⟩

private lemma pd_pi {R : Type u} [Ring R] {ι : Type} [Finite ι]
    (F : ι → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] (m : ℕ)
    (hF : ∀ i, HasProjectiveDimensionLE (of R (F i)) m) :
    HasProjectiveDimensionLE (of R (∀ i, F i)) m := by
  classical
  cases nonempty_fintype ι
  refine HasProjectiveDimensionLT.mk fun k hk N e => ?_
  have hid : (∑ i : ι, ofHom
      ((LinearMap.single R F i).comp (LinearMap.proj i))) =
      𝟙 (of R (∀ i, F i)) := by
    ext v j
    simp [Finset.sum_apply]
  rw [← Ext.mk₀_id_comp e, ← hid, Ext.mk₀_sum, Ext.sum_comp]; refine sum_eq_zero fun i _ => ?_
  let p : of R (∀ i, F i) ⟶ of R (F i) :=
    ofHom (LinearMap.proj i)
  let s : of R (F i) ⟶ of R (∀ i, F i) :=
    ofHom (LinearMap.single R F i)
  change (Ext.mk₀ (p ≫ s)).comp e (Nat.zero_add k) = 0
  rw [← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc (Ext.mk₀ p) (Ext.mk₀ s) e (Nat.zero_add 0) (Nat.zero_add k) (Nat.zero_add k)]
  have _ : HasProjectiveDimensionLT (of R (F i)) (m + 1) := hF i
  have hz : (Ext.mk₀ s).comp e (Nat.zero_add k) = 0 :=
    Ext.eq_zero_of_hasProjectiveDimensionLT _ (m + 1) hk
  rw [hz, Ext.comp_zero]

private lemma id_pi {R : Type u} [Ring R] {ι : Type} [Finite ι]
    (F : ι → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] (m : ℕ)
    (hF : ∀ i, HasInjectiveDimensionLE (of R (F i)) m) :
    HasInjectiveDimensionLE (of R (∀ i, F i)) m := by
  classical
  cases nonempty_fintype ι
  refine HasInjectiveDimensionLT.mk fun k hk M e => ?_
  have hid : (∑ i : ι, ofHom
      ((LinearMap.single R F i).comp (LinearMap.proj i))) =
      𝟙 (of R (∀ i, F i)) := by
    ext v j
    simp [Finset.sum_apply]
  rw [← Ext.comp_mk₀_id e, ← hid, Ext.mk₀_sum, Ext.comp_sum]; refine sum_eq_zero fun i _ => ?_
  let p : of R (∀ i, F i) ⟶ of R (F i) :=
    ofHom (LinearMap.proj i)
  let s : of R (F i) ⟶ of R (∀ i, F i) :=
    ofHom (LinearMap.single R F i)
  change e.comp (Ext.mk₀ (p ≫ s)) (Nat.add_zero k) = 0
  rw [← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc e (Ext.mk₀ p) (Ext.mk₀ s) (Nat.add_zero k) (Nat.zero_add 0) (Nat.add_zero k)]
  have _ : HasInjectiveDimensionLT (of R (F i)) (m + 1) := hF i
  have hz : e.comp (Ext.mk₀ p) (Nat.add_zero k) = 0 :=
    Ext.eq_zero_of_hasInjectiveDimensionLT _ (m + 1) hk
  rw [hz, Ext.zero_comp]

private def pi_r {R : Type u} [Ring R] {ι : Type} [DecidableEq ι]
    (F : ι → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] (i : ι) :
    Retract (of R (F i)) (of R (∀ j, F j)) where
  i := ofHom (LinearMap.single R F i)
  r := ofHom (LinearMap.proj i)
  retract := by ext x; simp

private lemma qS_np (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ k, adj k k = false) {i j0 : Fin n} (hj0 : adj i j0 = true) :
    ¬ Projective (of (Rsq K adj) (QSp K adj i)) := by
  intro hP
  obtain ⟨f, g, w, hSE, hg⟩ := qP_s K adj hloop i
  obtain ⟨σm, hσm⟩ := pr_l hP g ((epi_iff_surjective g).mp hSE.epi_g) (𝟙 _)
  let σ := σm.hom
  have hσ : g.hom.comp σ = LinearMap.id := LinearMap.ext (congr_hom hσm)
  have h1 : (σ ⟨1⟩).1 (.idem i) = 1 := by
    rw [← hg (σ ⟨1⟩)]; exact congrArg QSp.val (LinearMap.congr_fun hσ ⟨1⟩)
  let b : Rsq K adj := rsqB (.arr i j0 hj0)
  have hb0 : b • (⟨1⟩ : QSp K adj i) = 0 := congrArg QSp.mk (by simp [b, rsq_b])
  have hmap : (b • σ ⟨1⟩).1 (.arr i j0 hj0) = 0 := by
    rw [← map_smul, hb0, map_zero]; rfl
  have hval : (b • σ ⟨1⟩).1 (.arr i j0 hj0) = 1 := by
    change (b * (σ ⟨1⟩).1) (.arr i j0 hj0) = 1
    simp [rm_ar, b, rsq_b, h1]
  exact one_ne_zero (hval.symm.trans hmap)

private lemma eq_no {R : Type u} [Ring R] (X : ModuleCat.{u} R) (d : ℕ)
    (hle : HasProjectiveDimensionLE X d)
    (hnot : (d = 0 → ¬ IsZero X) ∧ (∀ k, d = k + 1 → ¬ HasProjectiveDimensionLE X k)) :
    projectiveDimension X = (d : WithBot ℕ∞) := by
  apply le_antisymm
  · exact (projectiveDimension_le_iff X d).mpr hle
  · cases d with
    | zero =>
      exact (projectiveDimension_ge_iff X 0).mpr (fun _ => hnot.1 rfl
        (isZero_of_hasProjectiveDimensionLT_zero (X := X)))
    | succ k =>
      have hk := hnot.2 k rfl
      exact (projectiveDimension_ge_iff X (k + 1)).mpr hk

private lemma eq_n1 {R : Type u} [Ring R] (X : ModuleCat.{u} R) (d : ℕ)
    (hle : HasInjectiveDimensionLE X d)
    (hnot : (d = 0 → ¬ IsZero X) ∧ (∀ k, d = k + 1 → ¬ HasInjectiveDimensionLE X k)) :
    injectiveDimension X = (d : WithBot ℕ∞) := by
  apply le_antisymm
  · exact (injectiveDimension_le_iff X d).mpr hle
  · cases d with
    | zero =>
      exact (injectiveDimension_ge_iff X 0).mpr (fun _ => hnot.1 rfl
        (isZero_of_hasInjectiveDimensionLT_zero (X := X)))
    | succ k =>
      have hk := hnot.2 k rfl
      exact (injectiveDimension_ge_iff X (k + 1)).mpr hk

private lemma qS_pd (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ k, adj k k = false) (outD : Fin n → ℕ) (h0 : ∀ i, outD i = 0 → ∀ j, adj i j = false)
    (hs : ∀ i d, outD i = d + 1 →
      (∀ j, adj i j = true → outD j ≤ d) ∧ (∃ j0, adj i j0 = true ∧ outD j0 = d)) :
    ∀ (d : ℕ) (i : Fin n), outD i = d → HasProjectiveDimensionLE (of (Rsq K adj) (QSp K adj i)) d ∧
      (∀ k, d = k + 1 → ¬ HasProjectiveDimensionLE (of (Rsq K adj) (QSp K adj i)) k) := by
  intro d
  induction d using strong_induction_on with
  | h d ih =>
    intro i hi
    cases d with
    | zero =>
      refine ⟨?_, fun k hk => by omega⟩
      obtain ⟨f, g, w, hSE, _⟩ := qP_s K adj hloop i
      have hfz : IsZero (of (Rsq K adj)
          (∀ j : { j : Fin n // adj i j = true }, QSp K adj j.1)) := by
        rw [IsZero.iff_id_eq_zero]
        rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro v; funext ⟨j, hj⟩
        rw [h0 i hi j] at hj; cases hj
      have _ : Mono g := (ModuleCat.mono_iff_injective g).mpr fun x1 x2 hx => by
        have hsub : g.hom (x1 - x2) = 0 := by rw [map_sub, hx, sub_self]
        obtain ⟨u, hu⟩ := (moduleCat_exact_iff _).mp hSE.exact (x1 - x2) hsub
        have hf0 : f.hom u = 0 := congr_hom (hfz.eq_of_src f 0) u
        rw [hf0] at hu; exact sub_eq_zero.mp hu.symm
      have _ : Epi g := hSE.epi_g
      have _ : IsIso g := isIso_of_mono_of_epi g
      have hP := re_p (asIso g).symm.retract (qP_pj K adj i)
      exact projective_iff_hasProjectiveDimensionLT_one.mp hP
    | succ m =>
      obtain ⟨hle_all, ⟨j0, hj0, hj0d⟩⟩ := hs i m hi
      obtain ⟨f, g, w, hSE, _⟩ := qP_s K adj hloop i
      have hP := qP_pj K adj i
      have hpi : HasProjectiveDimensionLE (of (Rsq K adj)
          (∀ j : { j : Fin n // adj i j = true }, QSp K adj j.1)) m :=
        pd_pi _ m fun j => by
          have hjle := hle_all j.1 j.2
          have _ : HasProjectiveDimensionLT (of (Rsq K adj) (QSp K adj j.1)) (outD j.1 + 1) :=
            (ih (outD j.1) (by omega) j.1 rfl).1
          exact hasProjectiveDimensionLT_of_ge (X := of (Rsq K adj) (QSp K adj j.1)) (n :=
            outD j.1 + 1) (m + 1) (by omega)
      refine ⟨(hSE.hasProjectiveDimensionLT_X₃_iff m hP).mpr hpi, ?_⟩
      intro k hk hbad
      have hkm : k = m := by omega
      subst k
      cases m with
      | zero =>
        exact qS_np K adj hloop hj0
          (projective_iff_hasProjectiveDimensionLT_one.mpr hbad)
      | succ m' =>
        have hpi' : HasProjectiveDimensionLE (of (Rsq K adj)
            (∀ j : { j : Fin n // adj i j = true }, QSp K adj j.1)) m' :=
          (hSE.hasProjectiveDimensionLT_X₃_iff m' hP).mp hbad
        have _ : HasProjectiveDimensionLT (of (Rsq K adj) (∀ j : { j : Fin n // adj i j = true },
          QSp K adj j.1)) (m' + 1) := hpi'
        have hj0' : HasProjectiveDimensionLE
            (of (Rsq K adj) (QSp K adj j0)) m' :=
          (pi_r (fun j : { j : Fin n // adj i j = true } => QSp K adj j.1) ⟨j0,
            hj0⟩).hasProjectiveDimensionLT (m' + 1)
        exact (ih (m' + 1) (by omega) j0 hj0d).2 m' rfl hj0'

/-! ### Coinduced left injective modules `Hom_K(e_j B, K)` -/

private structure QCd (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] : Type u where
  fn : B →ₗ[K] K

private instance {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B] :
    AddCommGroup (QCd K B) where
  add x y := ⟨x.fn + y.fn⟩
  zero := ⟨0⟩
  neg x := ⟨-x.fn⟩
  sub x y := ⟨x.fn - y.fn⟩
  nsmul m x := ⟨m • x.fn⟩
  zsmul m x := ⟨m • x.fn⟩
  add_assoc _ _ _ := congrArg QCd.mk (add_assoc _ _ _)
  zero_add _ := congrArg QCd.mk (zero_add _)
  add_zero _ := congrArg QCd.mk (add_zero _)
  add_comm _ _ := congrArg QCd.mk (add_comm _ _)
  neg_add_cancel _ := congrArg QCd.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg QCd.mk (sub_eq_add_neg _ _)
  nsmul_zero x := congrArg QCd.mk (zero_nsmul x.fn)
  nsmul_succ m x := congrArg QCd.mk (succ_nsmul x.fn m)
  zsmul_zero' x := congrArg QCd.mk (SubNegMonoid.zsmul_zero' x.fn)
  zsmul_succ' _ _ := congrArg QCd.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg QCd.mk (SubNegMonoid.zsmul_neg' _ _)

private def co_l {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (b : B) (φ : B →ₗ[K] K) : B →ₗ[K] K where
  toFun a := φ (a * b)
  map_add' a1 a2 := by rw [add_mul, map_add]
  map_smul' c a := by change φ ((c • a) * b) = c • φ (a * b); rw [Algebra.smul_mul_assoc, map_smul]

private instance {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B] :
    Module B (QCd K B) where
  smul b x := ⟨co_l b x.fn⟩
  one_smul x := congrArg QCd.mk (LinearMap.ext fun a => congrArg x.fn (mul_one a))
  mul_smul b1 b2 x :=
    congrArg QCd.mk (LinearMap.ext fun a => congrArg x.fn (mul_assoc a b1 b2).symm)
  smul_zero b := congrArg QCd.mk (LinearMap.ext fun _ => rfl)
  smul_add _ _ _ := congrArg QCd.mk (LinearMap.ext fun _ => rfl)
  add_smul b1 b2 x := congrArg QCd.mk (LinearMap.ext fun a => by
    change x.fn (a * (b1 + b2)) = x.fn (a * b1) + x.fn (a * b2); rw [mul_add, map_add])
  zero_smul x := congrArg QCd.mk (LinearMap.ext fun a => by
    change x.fn (a * 0) = 0; rw [mul_zero, map_zero])

private lemma qC_i (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] :
    Injective (of B (QCd K B)) := by
  refine (Module.injective_iff_injective_object _ _).mp
    { out := fun X Y _ _ _ _ f hf g => ?_ }
  let mKX : Module K X := Module.compHom X (algebraMap K B)
  let mKY : Module K Y := Module.compHom Y (algebraMap K B)
  let fK : @LinearMap K K _ _ (RingHom.id K) X Y _ _ mKX mKY :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun c x => map_smul f (algebraMap K B c) x }
  obtain ⟨ρ, hρ⟩ := @LinearMap.exists_leftInverse_of_injective K X Y _ _ _ mKX mKY fK
    (LinearMap.ker_eq_bot.mpr hf)
  let g0 : @LinearMap K K _ _ (RingHom.id K) X K _ _ mKX _ :=
    { toFun := fun x => (g x).fn 1
      map_add' := fun x1 x2 => by rw [map_add]; rfl
      map_smul' := fun c x => by
        change (g (algebraMap K B c • x)).fn 1 = c • (g x).fn 1
        rw [map_smul]; change (g x).fn (1 * algebraMap K B c) = _
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  refine ⟨{
    toFun := fun y => ⟨{
      toFun := fun a => g0 (ρ (a • y))
      map_add' := fun a1 a2 => by rw [add_smul, map_add, map_add]
      map_smul' := fun c a => by
        rw [Algebra.smul_def, mul_smul]; change g0 (ρ (c • (a • y))) = c • g0 (ρ (a • y))
        rw [map_smul, map_smul] }⟩
    map_add' := fun y1 y2 => congrArg QCd.mk (LinearMap.ext fun a => by
      change g0 (ρ (a • (y1 + y2))) = g0 (ρ (a • y1)) + g0 (ρ (a • y2))
      rw [smul_add, map_add, map_add])
    map_smul' := fun b y => congrArg QCd.mk (LinearMap.ext fun a => by
      change g0 (ρ (a • (b • y))) = g0 (ρ ((a * b) • y))
      rw [mul_smul]) }, fun x => congrArg QCd.mk (LinearMap.ext fun a => ?_)⟩
  change g0 (ρ (a • f x)) = (g x).fn a
  rw [← map_smul f]; have hrx : ρ (fK (a • x)) = a • x := LinearMap.congr_fun hρ (a • x)
  change g0 (ρ (fK (a • x))) = (g x).fn a
  rw [hrx]; change (g (a • x)).fn 1 = (g x).fn a
  rw [map_smul]; change (g x).fn (1 * a) = (g x).fn a
  rw [one_mul]

private def qI_b (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool) (j : Fin n) :
    Submodule (Rsq K adj) (QCd K (Rsq K adj)) where
  carrier := { φ | ∀ a, φ.fn a = φ.fn (rsqB (.idem j) * a) }
  add_mem' {φ1 φ2} h1 h2 a := by
    change φ1.fn a + φ2.fn a = φ1.fn (rsqB (.idem j) * a) + φ2.fn (rsqB (.idem j) * a)
    rw [h1 a, h2 a]
  zero_mem' _ := rfl
  smul_mem' b {φ} hφ a := by
    change φ.fn (a * b) = φ.fn (rsqB (.idem j) * a * b)
    rw [mul_assoc]; exact hφ (a * b)

private lemma qI_ae {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {j : Fin n} (φ : qI_b K adj j) (a : Rsq K adj) : φ.1.fn a = φ.1.fn (rsqB (.idem j) * a) :=
  φ.2 a

private lemma qI_in (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (j : Fin n) : Injective (of (Rsq K adj) (qI_b K adj j)) := by
  have hej : rsqB (K := K) (QBs.idem (adj := adj) j) * rsqB (.idem j) =
      rsqB (.idem j) :=
    r_ex fun x => by cases x <;> simp [rm_id, rm_ar, rsq_b]
  let mulEj : Rsq K adj →ₗ[K] Rsq K adj :=
    { toFun := fun a => rsqB (.idem j) * a
      map_add' := fun a1 a2 => mul_add _ a1 a2
      map_smul' := fun c a => Algebra.mul_smul_comm c _ a }
  let r : QCd K (Rsq K adj) →ₗ[Rsq K adj] qI_b K adj j :=
    { toFun := fun φ => ⟨⟨φ.fn.comp mulEj⟩, fun a => by
        change φ.fn (rsqB (.idem j) * a) =
          φ.fn (rsqB (.idem j) * (rsqB (.idem j) * a))
        rw [← mul_assoc, hej]⟩
      map_add' := fun _ _ => Subtype.ext (congrArg QCd.mk (LinearMap.ext fun _ => rfl))
      map_smul' := fun b φ => Subtype.ext (congrArg QCd.mk (LinearMap.ext fun a =>
        congrArg φ.fn (mul_assoc _ a b))) }
  have hret : Retract (of (Rsq K adj) (qI_b K adj j))
      (of (Rsq K adj) (QCd K (Rsq K adj))) :=
    { i := ofHom (qI_b K adj j).subtype
      r := ofHom r
      retract := by
        ext φ
        exact congrArg QCd.mk (LinearMap.ext fun a => (qI_ae φ a).symm) }
  exact re_i hret (qC_i K (Rsq K adj))

private def mQI {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool} (j : Fin n)
    (c0 : K) (ci : ∀ i : Fin n, adj i j = true → K) : qI_b K adj j :=
  ⟨⟨{ toFun := fun a => c0 * a (.idem j) +
        ∑ i : Fin n, if h : adj i j = true then ci i h * a (.arr i j h) else 0
      map_add' := fun a1 a2 => by
        rw [r_ad, mul_add, add_add_add_comm, ← Finset.sum_add_distrib]
        congr 1; refine sum_congr rfl fun i _ => ?_
        by_cases h : adj i j = true <;> simp [h, r_ad, mul_add]
      map_smul' := fun c a => by
        simp only [r_sm, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine sum_congr rfl fun i _ => ?_
          by_cases h : adj i j = true; · simp [h]; ring
          · simp [h] }⟩,
   fun a => by
     change c0 * a (.idem j) +
         (∑ i : Fin n, if h : adj i j = true then ci i h * a (.arr i j h) else 0) =
       c0 * ((rsqB (.idem j) * a).fn (.idem j)) +
         ∑ i : Fin n, if h : adj i j = true then
           ci i h * ((rsqB (.idem j) * a).fn (.arr i j h)) else 0
     rw [rm_id, rsq_b, if_pos rfl, one_mul]
     congr 1; refine sum_congr rfl fun i _ => ?_
     by_cases h : adj i j = true
     · simp [h, rm_ar, rsq_b]
     · simp [h]⟩

private lemma qI_af {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {j : Fin n} (φ ψ : qI_b K adj j) (a : Rsq K adj) : (φ + ψ).1.fn a = φ.1.fn a + ψ.1.fn a := rfl

private lemma qI_sf {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {j : Fin n} (b : Rsq K adj) (φ : qI_b K adj j) (a : Rsq K adj) :
    (b • φ).1.fn a = φ.1.fn (a * b) := rfl

private lemma rs_am {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ k, adj k k = false) {i j : Fin n} (hij : adj i j = true) (b : Rsq K adj) :
    rsqB (.arr i j hij) * b = b (.idem i) • rsqB (.arr i j hij) :=
  r_ex fun x => by
    cases x with
    | idem _ => rw [rm_id, r_sm, rsq_b]; simp
    | arr k l hl =>
      rw [rm_ar, r_sm, rsq_b, rsq_b, if_neg (fun hc => by cases hc), zero_mul, zero_add]
      by_cases hkl : k = i ∧ l = j
      · rcases hkl with ⟨rfl, rfl⟩; simp [mul_comm]
      · have hne : QBs.arr k l hl ≠ QBs.arr i j hij :=
          fun hc => by cases hc; exact hkl ⟨rfl, rfl⟩
        have _ := hloop
        simp [hne]

private lemma rs_im {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {i j : Fin n} (hij : adj i j = true) :
    rsqB (K := K) (.idem j) * rsqB (.arr i j hij) = rsqB (.arr i j hij) :=
  r_ex fun x => by
    cases x with
    | idem _ => rw [rm_id, rsq_b, rsq_b]; simp
    | arr k l hl =>
      rw [rm_ar, rsq_b, rsq_b, rsq_b]
      by_cases hkl : k = i ∧ l = j
      · rcases hkl with ⟨rfl, rfl⟩; simp
      · have hne : QBs.arr k l hl ≠ QBs.arr i j hij :=
          fun hc => by cases hc; exact hkl ⟨rfl, rfl⟩
        simp [hne]

private lemma rm_aa {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {i1 j1 i2 j2 : Fin n} (h1 : adj i1 j1 = true) (h2 : adj i2 j2 = true) :
    rsqB (K := K) (.arr i1 j1 h1) * rsqB (.arr i2 j2 h2) = 0 :=
  r_ex fun x => by
    cases x <;> simp [rm_id, rm_ar, rsq_b, r_zr]

private lemma mk_a {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (j : Fin n) (c0 : K) (ci : ∀ i : Fin n, adj i j = true → K) (a : Rsq K adj) :
    (mQI j c0 ci).1.fn a = c0 * a (.idem j) +
      ∑ i : Fin n, if h : adj i j = true then ci i h * a (.arr i j h) else 0 := rfl

private lemma mQI_i {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (j : Fin n) (c0 : K) (ci : ∀ i : Fin n, adj i j = true → K) :
    (mQI j c0 ci).1.fn (rsqB (.idem j)) = c0 := by
  change c0 * rsqB (.idem j) (.idem j) +
    (∑ i : Fin n, if h : adj i j = true then ci i h * rsqB (.idem j) (.arr i j h) else 0) = c0
  simp [rsq_b]

private lemma mQI_a {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    (j : Fin n) (c0 : K) (ci : ∀ i : Fin n, adj i j = true → K) (i : Fin n) (hi : adj i j = true) :
    (mQI j c0 ci).1.fn (rsqB (.arr i j hi)) = ci i hi := by
  change c0 * rsqB (.arr i j hi) (.idem j) +
    (∑ k : Fin n, if h : adj k j = true then
      ci k h * rsqB (.arr i j hi) (.arr k j h) else 0) = ci i hi
  rw [rsq_b, if_neg (by intro hc; cases hc), mul_zero, zero_add, sum_eq_single i]
  · simp [hi, rsq_b]
  · intro k _ hki; by_cases h : adj k j = true <;> simp [h, rsq_b, hki]
  · intro h; exact (h (mem_univ i)).elim

private lemma qI_ei {K : Type u} [Field K] {n : ℕ} {adj : Fin n → Fin n → Bool}
    {j : Fin n} (φ ψ : qI_b K adj j) : φ = ψ ↔ φ.1.fn (rsqB (.idem j)) = ψ.1.fn (rsqB (.idem j)) ∧
      ∀ i (h : adj i j = true), φ.1.fn (rsqB (.arr i j h)) = ψ.1.fn (rsqB (.arr i j h)) := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨h0, h1⟩
    refine Subtype.ext (congrArg QCd.mk (LinearMap.ext fun a => ?_))
    have hexp : rsqB (.idem j) * a = a (.idem j) • rsqB (.idem j) +
        ∑ i : Fin n, if h : adj i j = true then a (.arr i j h) • rsqB (.arr i j h) else 0 :=
          r_ex fun x => by
      rw [r_ad, r_sm, r_su]
      cases x with
      | idem k =>
        rw [rm_id, rsq_b]; have hs0 : (∑ i : Fin n,
            (if h : adj i j = true then a (.arr i j h) • rsqB (K := K) (.arr i j h) else 0)
              (.idem k)) = 0 :=
          sum_eq_zero fun i _ => by by_cases h : adj i j = true <;> simp [h, r_sm, rsq_b, r_zr]
        rw [hs0, add_zero]
        by_cases hk : k = j <;> simp [hk, mul_comm]
      | arr k l hl =>
        rw [rm_ar, rsq_b (.idem j) (.arr k l hl), if_neg (fun hc => by cases hc),
          zero_mul, add_zero, rsq_b]
        by_cases hlj : l = j
        · subst hlj
          rw [if_pos rfl, one_mul, mul_zero, zero_add, sum_eq_single k]
          · simp [hl, r_sm, rsq_b]
          · intro i _ hik
            by_cases h : adj i l = true <;> simp [h, r_sm, rsq_b, r_zr, hik.symm]
          · intro hk; exact (hk (mem_univ k)).elim
        · rw [if_neg (fun hc => hlj (QBs.idem.inj hc)), zero_mul, mul_zero, zero_add]
          refine (sum_eq_zero fun i _ => ?_).symm
          by_cases h : adj i j = true <;> simp [h, r_sm, rsq_b, r_zr, hlj]
    rw [qI_ae φ a, qI_ae ψ a, hexp, map_add, map_add, map_smul, map_smul, h0, map_sum, map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : adj i j = true <;> simp [h, map_smul, h1]

private lemma qI_s (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ k, adj k k = false) (j : Fin n) : ∃ (f : of (Rsq K adj) (QSp K adj j)
          ⟶ of (Rsq K adj) (qI_b K adj j)) (g : of (Rsq K adj) (qI_b K adj j)
          ⟶ of (Rsq K adj) (∀ i : { i : Fin n // adj i j = true }, QSp K adj i.1)) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧ (∀ c, (f.hom c) = mQI j c.val (fun _ _ => 0)) := by
  let In := { i : Fin n // adj i j = true }
  let fl : QSp K adj j →ₗ[Rsq K adj] qI_b K adj j :=
    { toFun := fun c => mQI j c.val (fun _ _ => 0)
      map_add' := fun c1 c2 => (qI_ei _ _).mpr
        ⟨by rw [qI_af, mQI_i, mQI_i, mQI_i]; rfl,
         fun i h => by rw [qI_af, mQI_a, mQI_a, mQI_a, add_zero]⟩
      map_smul' := fun b c => (qI_ei _ _).mpr
        ⟨by change (mQI j (b (.idem j) * c.val) _).1.fn _ =
              (b • mQI j c.val _).1.fn _
            rw [mQI_i, qI_sf, mk_a]; simp [rm_id, rsq_b, mul_comm],
         fun i h => by
            change (mQI j (b (.idem j) * c.val) _).1.fn _ =
              (b • mQI j c.val _).1.fn _
            rw [mQI_a, qI_sf, rs_am hloop h b, map_smul, mQI_a, smul_zero]⟩ }
  let gl : qI_b K adj j →ₗ[Rsq K adj] (∀ i : In, QSp K adj i.1) :=
    { toFun := fun φ i => ⟨φ.1.fn (rsqB (.arr i.1 j i.2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun b φ => funext fun ⟨i, hi⟩ => congrArg QSp.mk (by
        change φ.1.fn (rsqB (.arr i j hi) * b) = b (.idem i) * φ.1.fn (rsqB (.arr i j hi))
        rw [rs_am hloop hi b, map_smul, smul_eq_mul]) }
  have hw : ofHom fl ≫ ofHom gl = 0 := by
    rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro c; funext ⟨i, hi⟩
    exact congrArg QSp.mk (mQI_a j c.val _ i hi)
  refine ⟨ofHom fl, ofHom gl, hw, mc_se _ _ _ ?_ ?_ ?_, fun _ => rfl⟩
  · intro φ hφ
    refine ⟨⟨φ.1.fn (rsqB (.idem j))⟩, (qI_ei _ _).mpr ⟨mQI_i j _ _, fun i hi => ?_⟩⟩
    exact (mQI_a j _ _ i hi).trans (congrArg QSp.val (congr_fun hφ ⟨i, hi⟩)).symm
  · intro c1 c2 hc
    rcases c1 with ⟨v1⟩; rcases c2 with ⟨v2⟩
    apply congrArg QSp.mk
    have h0 := ((qI_ei _ _).mp hc).1
    simpa [fl, mQI_i] using h0
  · intro v
    refine ⟨mQI j 0 (fun i hi => (v ⟨i, hi⟩).val), funext fun ⟨i, hi⟩ => ?_⟩
    exact congrArg QSp.mk (mQI_a j 0 _ i hi)

private lemma qS_ni (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ k, adj k k = false) {i0 j : Fin n} (hi0 : adj i0 j = true) :
    ¬ Injective (of (Rsq K adj) (QSp K adj j)) := by
  intro hI
  obtain ⟨f, _, _, hSE, hf⟩ := qI_s K adj hloop j
  have hmod : Module.Injective (Rsq K adj) (QSp K adj j) :=
    (Module.injective_iff_injective_object _ _).mpr hI
  obtain ⟨ρ, hρ⟩ := hmod.out f.hom ((ModuleCat.mono_iff_injective f).mp hSE.mono_f) LinearMap.id
  let ψ : qI_b K adj j := mQI j 0 (fun i _ => if i = i0 then 1 else 0)
  let b : Rsq K adj := rsqB (.arr i0 j hi0)
  have hbψ : b • ψ = f.hom ⟨1⟩ := by
    rw [hf]; refine (qI_ei _ _).mpr ⟨?_, fun i hi => ?_⟩
    · rw [qI_sf, rs_im hi0, mQI_a, mQI_i, if_pos rfl]
    · rw [qI_sf, rm_aa hi hi0, map_zero, mQI_a]
  have h1 : ρ (b • ψ) = ⟨1⟩ := by rw [hbψ]; exact hρ ⟨1⟩
  have h0 : ρ (b • ψ) = 0 := by
    rw [map_smul]; exact congrArg QSp.mk (by simp [b, rsq_b])
  exact one_ne_zero (congrArg QSp.val (h1.symm.trans h0))

private lemma qS_id (K : Type u) [Field K] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ k, adj k k = false) (inD : Fin n → ℕ) (h0 : ∀ j, inD j = 0 → ∀ i, adj i j = false)
    (hs : ∀ j d, inD j = d + 1 →
      (∀ i, adj i j = true → inD i ≤ d) ∧ (∃ i0, adj i0 j = true ∧ inD i0 = d)) :
    ∀ (d : ℕ) (j : Fin n), inD j = d → HasInjectiveDimensionLE (of (Rsq K adj) (QSp K adj j)) d ∧
      (∀ k, d = k + 1 → ¬ HasInjectiveDimensionLE (of (Rsq K adj) (QSp K adj j)) k) := by
  intro d
  induction d using strong_induction_on with
  | h d ih =>
    intro j hj
    cases d with
    | zero =>
      refine ⟨?_, fun k hk => by omega⟩
      obtain ⟨f, g, w, hSE, _⟩ := qI_s K adj hloop j
      have hgz : IsZero (of (Rsq K adj)
          (∀ i : { i : Fin n // adj i j = true }, QSp K adj i.1)) := by
        rw [IsZero.iff_id_eq_zero]
        rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro v; funext ⟨i, hi⟩
        rw [h0 j hj i] at hi; cases hi
      have _ : Epi f := (epi_iff_surjective f).mpr fun y => by
        have hy : g.hom y = 0 := congr_hom (hgz.eq_of_tgt g 0) y
        exact (moduleCat_exact_iff _).mp hSE.exact y hy
      have _ : Mono f := hSE.mono_f
      have _ : IsIso f := isIso_of_mono_of_epi f
      have hI := re_i (asIso f).retract (qI_in K adj j)
      exact injective_iff_hasInjectiveDimensionLT_one.mp hI
    | succ m =>
      obtain ⟨hle_all, ⟨i0, hi0, hi0d⟩⟩ := hs j m hj
      obtain ⟨f, g, w, hSE, _⟩ := qI_s K adj hloop j
      have hI := qI_in K adj j
      have hpi : HasInjectiveDimensionLE (of (Rsq K adj)
          (∀ i : { i : Fin n // adj i j = true }, QSp K adj i.1)) m :=
        id_pi _ m fun i => by
          have hile := hle_all i.1 i.2
          have _ : HasInjectiveDimensionLT (of (Rsq K adj) (QSp K adj i.1)) (inD i.1 + 1) :=
            (ih (inD i.1) (by omega) i.1 rfl).1
          exact hasInjectiveDimensionLT_of_ge (X := of (Rsq K adj) (QSp K adj i.1)) (n :=
            inD i.1 + 1) (m + 1) (by omega)
      refine ⟨(hSE.hasInjectiveDimensionLT_X₃_iff m hI).mp hpi, ?_⟩
      intro k hk hbad
      have hkm : k = m := by omega
      subst k
      cases m with
      | zero =>
        exact qS_ni K adj hloop hi0
          (injective_iff_hasInjectiveDimensionLT_one.mpr hbad)
      | succ m' =>
        have hpi' : HasInjectiveDimensionLE (of (Rsq K adj)
            (∀ i : { i : Fin n // adj i j = true }, QSp K adj i.1)) m' :=
          (hSE.hasInjectiveDimensionLT_X₃_iff m' hI).mpr hbad
        have hi0' : HasInjectiveDimensionLE
            (of (Rsq K adj) (QSp K adj i0)) m' :=
          by have _ : HasInjectiveDimensionLT (of (Rsq K adj) (∀ i : { i : Fin n // adj i j =
            true }, QSp K adj i.1)) (m' + 1) :=
              hpi'; exact (pi_r (fun i : { i : Fin n // adj i j = true } => QSp K adj i.1) ⟨i0,
                hi0⟩).hasInjectiveDimensionLT (m' + 1)
        exact (ih (m' + 1) (by omega) i0 hi0d).2 m' rfl hi0'

/-! ### The oriented W-tree `wAj p q` and its 4-dimensional string module `WMd` -/

private def wAj (p q : ℕ) (i j : Fin (p + q + 4)) : Bool :=
  (j.1 + 1 == i.1 && Nat.ble i.1 p) ||
  (i.1 == p && j.1 == p + 1) ||
  (i.1 == p + 2 && j.1 == p + 1) ||
  (i.1 == p + 2 && j.1 == p + 3) ||
  (Nat.ble (p + 3) j.1 && j.1 + 1 == i.1)

private lemma wA_if (p q : ℕ) (i j : Fin (p + q + 4)) : wAj p q i j = true ↔
      (j.1 + 1 = i.1 ∧ i.1 ≤ p) ∨ (i.1 = p ∧ j.1 = p + 1) ∨ (i.1 = p + 2 ∧ j.1 = p + 1) ∨
      (i.1 = p + 2 ∧ j.1 = p + 3) ∨ (p + 3 ≤ j.1 ∧ j.1 + 1 = i.1) := by
  simp only [wAj, Bool.or_eq_true, and_eq_true, beq_iff_eq, Nat.ble_eq]
  tauto

private lemma wA_n (p q : ℕ) (i : Fin (p + q + 4)) : wAj p q i i = false := by
  rw [eq_false_iff]; intro h
  rw [wA_if] at h; omega

private lemma wA_nt (p q : ℕ) (i j l : Fin (p + q + 4))
    (h1 : wAj p q i j = true) (h2 : wAj p q j l = true) : i ≠ l ∧ wAj p q i l = false := by
  rw [wA_if] at h1 h2; refine ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩
  rw [eq_false_iff]; intro hc; rw [wA_if] at hc; omega

private def wOD (p q : ℕ) (i : Fin (p + q + 4)) : ℕ :=
  if i.1 ≤ p then i.1
  else if i.1 = p + 1 then 0
  else if i.1 = p + 2 then 1
  else i.1 - (p + 3)

private def wID (p q : ℕ) (j : Fin (p + q + 4)) : ℕ :=
  if j.1 ≤ p then p - j.1
  else if j.1 = p + 1 then 1
  else if j.1 = p + 2 then 0
  else p + q + 3 - j.1

private lemma wS_pd (K : Type u) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (i : Fin (p + q + 4)) : HasProjectiveDimensionLE (of (Rsq K (wAj p q)) (QSp K (wAj p q) i))
      (wOD p q i) ∧ (∀ k, wOD p q i = k + 1 → ¬ HasProjectiveDimensionLE
        (of (Rsq K (wAj p q)) (QSp K (wAj p q) i)) k) := by
  refine qS_pd K (wAj p q) (wA_n p q) (wOD p q) ?_ ?_ (wOD p q i) i rfl
  · intro a ha b
    rw [eq_false_iff]; intro hc; rw [wA_if] at hc; dsimp only [wOD] at ha
    split_ifs at ha <;> omega
  · intro a d ha
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [wA_if] at hb
      dsimp only [wOD] at ha ⊢
      split_ifs at ha ⊢ <;> omega
    · have ha2 := a.2
      dsimp only [wOD] at ha
      by_cases h1 : a.1 ≤ p
      · rw [if_pos h1] at ha
        have _ := a.2; have _ := hp; have _ := hq
        refine ⟨⟨d, by omega⟩, (wA_if p q a ⟨d, by omega⟩).mpr (inl ⟨by dsimp only; omega, h1⟩), ?_⟩
        simp [wOD, (by omega : d ≤ p)]
      · rw [if_neg h1] at ha
        by_cases h2 : a.1 = p + 1
        · rw [if_pos h2] at ha; omega
        · rw [if_neg h2] at ha
          by_cases h3 : a.1 = p + 2
          · rw [if_pos h3] at ha
            have hd0 : d = 0 := by omega
            subst hd0
            have _ := hp
            have _ := hq
            refine ⟨⟨p + 1, by omega⟩, (wA_if p q _ _).mpr (inr (inr (inl ⟨h3, rfl⟩))),
              ?_⟩
            simp [wOD]
          · rw [if_neg h3] at ha
            have _ := hp; have _ := hq; have _ := a.2
            refine ⟨⟨p + 3 + d, by omega⟩,
              (wA_if p q a ⟨p + 3 + d, by omega⟩).mpr (inr (inr (inr (inr ⟨by dsimp only; omega,
                by dsimp only; omega⟩)))), ?_⟩
            have _ := hp; have _ := hq
            dsimp only [wOD]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma wS_id (K : Type u) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (j : Fin (p + q + 4)) : HasInjectiveDimensionLE (of (Rsq K (wAj p q)) (QSp K (wAj p q) j))
      (wID p q j) ∧ (∀ k, wID p q j = k + 1 → ¬ HasInjectiveDimensionLE
        (of (Rsq K (wAj p q)) (QSp K (wAj p q) j)) k) := by
  refine qS_id K (wAj p q) (wA_n p q) (wID p q) ?_ ?_ (wID p q j) j rfl
  · intro b hb a
    rw [eq_false_iff]; intro hc; rw [wA_if] at hc; dsimp only [wID] at hb
    split_ifs at hb <;> omega
  · intro b d hb
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [wA_if] at ha
      dsimp only [wID] at hb ⊢
      split_ifs at hb ⊢ <;> omega
    · have hb2 := b.2
      dsimp only [wID] at hb
      by_cases h1 : b.1 ≤ p
      · rw [if_pos h1] at hb
        have _ := hp
        have _ := hq
        have _ := b.2
        refine ⟨⟨b.1 + 1, by omega⟩, (wA_if p q ⟨b.1 + 1, by omega⟩ b).mpr (inl ⟨rfl,
          by dsimp only; omega⟩), ?_⟩
        simp [wID, (by omega : b.1 + 1 ≤ p)]; omega
      · rw [if_neg h1] at hb
        by_cases h2 : b.1 = p + 1
        · rw [if_pos h2] at hb
          have hd0 : d = 0 := by omega
          subst hd0
          have _ := hp
          have _ := hq; refine ⟨⟨p, by omega⟩, (wA_if p q _ _).mpr (inr (inl ⟨rfl, h2⟩)), ?_⟩
          simp [wID]
        · rw [if_neg h2] at hb
          by_cases h3 : b.1 = p + 2
          · rw [if_pos h3] at hb; omega
          · rw [if_neg h3] at hb
            have _ := hp; have _ := hq; have _ := b.2; refine ⟨⟨b.1 + 1, by omega⟩,
              (wA_if p q ⟨b.1 + 1, by omega⟩ b).mpr (inr (inr (inr (inr ⟨by omega, rfl⟩)))), ?_⟩
            have _ := hp; have _ := hq
            have hb2 := b.2
            dsimp only [wID]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma wA_gl (K : Type u) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∀ M : ModuleCat.{u} (Rsq K (wAj p q)), HasProjectiveDimensionLE M (max p q) := by
  refine ha_os K (Rsq K (wAj p q)) fun S hS => ?_
  have _ : Simple S := hS
  obtain ⟨i, ⟨e⟩⟩ := qS_ia K (wAj p q) S
  have _ : HasProjectiveDimensionLT (of (Rsq K (wAj p q)) (QSp K (wAj p q) i)) (wOD p q i + 1) :=
    (wS_pd K hp hq i).1
  have hle : wOD p q i ≤ max p q := by
    have hi := i.2
    dsimp only [wOD]
    split_ifs <;> omega
  have _ : HasProjectiveDimensionLT
      (of (Rsq K (wAj p q)) (QSp K (wAj p q) i)) (max p q + 1) :=
    hasProjectiveDimensionLT_of_ge (X := of (Rsq K (wAj p q)) (QSp K (wAj p q) i)) (n :=
      wOD p q i + 1) (max p q + 1) (by omega)
  exact hasProjectiveDimensionLT_of_iso e (max p q + 1)

private def wE_o (p q : ℕ) (k : Fin (p + q + 3)) :
    { pr : Fin (p + q + 4) × Fin (p + q + 4) // wAj p q pr.1 pr.2 = true } :=
  if h1 : k.1 < p then
    ⟨(⟨k.1 + 1, by omega⟩, ⟨k.1, by omega⟩), (wA_if p q ⟨k.1 + 1, by omega⟩ ⟨k.1,
      by omega⟩).mpr (inl ⟨rfl, by dsimp only; omega⟩)⟩
  else if h2 : k.1 = p then
    ⟨(⟨p, by omega⟩, ⟨p + 1, by omega⟩), (wA_if p q _ _).mpr (inr (inl ⟨rfl, rfl⟩))⟩
  else if h3 : k.1 = p + 1 then
    ⟨(⟨p + 2, by omega⟩, ⟨p + 1, by omega⟩), (wA_if p q _ _).mpr (inr (inr (inl ⟨rfl, rfl⟩)))⟩
  else if h4 : k.1 = p + 2 then
    ⟨(⟨p + 2, by omega⟩, ⟨p + 3, by omega⟩),
      (wA_if p q _ _).mpr (inr (inr (inr (inl ⟨rfl, rfl⟩))))⟩
  else
    ⟨(⟨k.1 + 1, by have := k.2; omega⟩, ⟨k.1, by have := k.2; omega⟩),
      (wA_if p q ⟨k.1 + 1, by have := k.2; omega⟩ ⟨k.1, by have := k.2; omega⟩).mpr
        (inr (inr (inr (inr ⟨by dsimp only; omega, rfl⟩))))⟩

private lemma wE_b (p q : ℕ) : Bijective (wE_o p q) := by
  refine ⟨fun k1 k2 h => Fin.ext ?_, fun ⟨⟨a, b⟩, hab⟩ => ?_⟩
  · have h1 := congrArg (fun z => z.1.1.1) h
    have h2 := congrArg (fun z => z.1.2.1) h
    dsimp only [wE_o] at h1 h2
    split_ifs at h1 h2 <;> simp only at h1 h2 <;> omega
  · have ha := a.2; have hb := b.2
    rcases (wA_if p q a b).mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨⟨b.1, by omega⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
        (dsimp only [wE_o]; rw [dif_pos (by omega)]; try (dsimp only; omega))
    · refine ⟨⟨p, by omega⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
      · dsimp only [wE_o]; rw [dif_neg (by omega), dif_pos rfl]; exact h1.symm
      · dsimp only [wE_o]; rw [dif_neg (by omega), dif_pos rfl]; exact h2.symm
    · refine ⟨⟨p + 1, by omega⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
      · dsimp only [wE_o]; rw [dif_neg (by omega),
          dif_neg (by change p + 1 ≠ p; omega), dif_pos rfl]; exact h1.symm
      · dsimp only [wE_o]; rw [dif_neg (by omega),
          dif_neg (by change p + 1 ≠ p; omega), dif_pos rfl]; exact h2.symm
    · refine ⟨⟨p + 2, by omega⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
      · dsimp only [wE_o]; rw [dif_neg (by omega),
          dif_neg (by change p + 2 ≠ p; omega), dif_neg (by change p + 2 ≠ p + 1; omega),
          dif_pos rfl]; exact h1.symm
      · dsimp only [wE_o]; rw [dif_neg (by omega),
          dif_neg (by change p + 2 ≠ p; omega), dif_neg (by change p + 2 ≠ p + 1; omega),
          dif_pos rfl]; exact h2.symm
    · refine ⟨⟨b.1, by omega⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
        (dsimp only [wE_o]; rw [dif_neg (by omega),
          dif_neg (by change b.1 ≠ p; omega), dif_neg (by change b.1 ≠ p + 1; omega),
          dif_neg (by change b.1 ≠ p + 2; omega)]; try (dsimp only; omega))

private lemma wA_f (K : Type u) [Field K] (p q : ℕ) :
    finrank K (Rsq K (wAj p q)) = 2 * p + 2 * q + 7 := by
  rw [(rs_v K (wAj p q)).finrank_eq, Module.finrank_pi,
    card_congr (qB_v (wAj p q)), card_sum, card_fin,
    ← Fintype.card_of_bijective (wE_b p q), card_fin]
  omega

private structure WMd (K : Type u) (p q : ℕ) : Type u where
  v0 : K
  v1 : K
  v2 : K
  v3 : K

private lemma wM_e {K : Type u} {p q : ℕ} {x y : WMd K p q}
    (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) (h2 : x.v2 = y.v2) (h3 : x.v3 = y.v3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

private instance {K : Type u} [Field K] {p q : ℕ} : AddCommGroup (WMd K p q) where
  add x y := ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2, x.v3 + y.v3⟩
  zero := ⟨0, 0, 0, 0⟩
  neg x := ⟨-x.v0, -x.v1, -x.v2, -x.v3⟩
  sub x y := ⟨x.v0 - y.v0, x.v1 - y.v1, x.v2 - y.v2, x.v3 - y.v3⟩
  nsmul m x := ⟨m • x.v0, m • x.v1, m • x.v2, m • x.v3⟩
  zsmul m x := ⟨m • x.v0, m • x.v1, m • x.v2, m • x.v3⟩
  add_assoc _ _ _ := wM_e (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _)
  zero_add _ := wM_e (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := wM_e (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := wM_e (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := wM_e (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)
  sub_eq_add_neg _ _ := wM_e (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)
  nsmul_zero x := wM_e (zero_nsmul x.v0) (zero_nsmul x.v1) (zero_nsmul x.v2) (zero_nsmul x.v3)
  nsmul_succ m x := wM_e (succ_nsmul x.v0 m) (succ_nsmul x.v1 m) (succ_nsmul x.v2 m)
    (succ_nsmul x.v3 m)
  zsmul_zero' x := wM_e (SubNegMonoid.zsmul_zero' x.v0) (SubNegMonoid.zsmul_zero' x.v1)
    (SubNegMonoid.zsmul_zero' x.v2) (SubNegMonoid.zsmul_zero' x.v3)
  zsmul_succ' m x := wM_e (SubNegMonoid.zsmul_succ' m x.v0) (SubNegMonoid.zsmul_succ' m x.v1)
    (SubNegMonoid.zsmul_succ' m x.v2) (SubNegMonoid.zsmul_succ' m x.v3)
  zsmul_neg' m x := wM_e (SubNegMonoid.zsmul_neg' m x.v0) (SubNegMonoid.zsmul_neg' m x.v1)
    (SubNegMonoid.zsmul_neg' m x.v2) (SubNegMonoid.zsmul_neg' m x.v3)

private lemma wM_ex {K : Type u} {p q : ℕ} {x y : WMd K p q}
    (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) (h2 : x.v2 = y.v2) (h3 : x.v3 = y.v3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

private lemma wEdge1 (p q : ℕ) : wAj p q ⟨p, by omega⟩ ⟨p + 1, by omega⟩ = true :=
  (wA_if p q _ _).mpr (inr (inl ⟨rfl, rfl⟩))

private lemma wEdge2 (p q : ℕ) : wAj p q ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ = true :=
  (wA_if p q _ _).mpr (inr (inr (inl ⟨rfl, rfl⟩)))

private lemma wEdge3 (p q : ℕ) : wAj p q ⟨p + 2, by omega⟩ ⟨p + 3, by omega⟩ = true :=
  (wA_if p q _ _).mpr (inr (inr (inr (inl ⟨rfl, rfl⟩))))

private instance instModuleWMod {K : Type u} [Field K] {p q : ℕ} :
    Module (Rsq K (wAj p q)) (WMd K p q) where
  smul a x :=
    ⟨a (.idem ⟨p, by omega⟩) * x.v0, a (.idem ⟨p + 2, by omega⟩) * x.v1,
     a (.idem ⟨p + 1, by omega⟩) * x.v2 +
       a (.arr ⟨p, by omega⟩ ⟨p + 1, by omega⟩ (wEdge1 p q)) * x.v0 +
       a (.arr ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ (wEdge2 p q)) * x.v1,
     a (.idem ⟨p + 3, by omega⟩) * x.v3 +
       a (.arr ⟨p + 2, by omega⟩ ⟨p + 3, by omega⟩ (wEdge3 p q)) * x.v1⟩
  one_smul x := wM_ex (one_mul _) (one_mul _) (by change 1 * _ + 0 * _ + 0 * _ = _; ring)
    (by change 1 * _ + 0 * _ = _; ring)
  mul_smul a b x := wM_ex
    (by change (a * b) (.idem _) * _ = a (.idem _) * (b (.idem _) * _); rw [rm_id, mul_assoc])
    (by change (a * b) (.idem _) * _ = a (.idem _) * (b (.idem _) * _); rw [rm_id, mul_assoc])
    (by change (a * b) (.idem _) * _ + (a * b) (.arr _ _ _) * _ + (a * b) (.arr _ _ _) * _ =
          a (.idem _) * (_ + _ + _) + a (.arr _ _ _) * (_ * _) + a (.arr _ _ _) * (_ * _)
        rw [rm_id, rm_ar, rm_ar]; ring)
    (by change (a * b) (.idem _) * _ + (a * b) (.arr _ _ _) * _ =
          a (.idem _) * (_ + _) + a (.arr _ _ _) * (_ * _)
        rw [rm_id, rm_ar]; ring)
  smul_zero _ := wM_ex (mul_zero _) (mul_zero _)
    (by change _ * 0 + _ * 0 + _ * 0 = 0; ring) (by change _ * 0 + _ * 0 = 0; ring)
  smul_add _ x y := wM_ex (mul_add _ _ _) (mul_add _ _ _)
    (by change _ * (x.v2 + y.v2) + _ * (x.v0 + y.v0) + _ * (x.v1 + y.v1) =
          (_ * x.v2 + _ * x.v0 + _ * x.v1) + (_ * y.v2 + _ * y.v0 + _ * y.v1); ring)
    (by change _ * (x.v3 + y.v3) + _ * (x.v1 + y.v1) =
          (_ * x.v3 + _ * x.v1) + (_ * y.v3 + _ * y.v1); ring)
  add_smul a b x := wM_ex (add_mul _ _ _) (add_mul _ _ _)
    (by change (a.fn _ + b.fn _) * x.v2 + (a.fn _ + b.fn _) * x.v0 + (a.fn _ + b.fn _) * x.v1 =
          (a.fn _ * x.v2 + a.fn _ * x.v0 + a.fn _ * x.v1) +
          (b.fn _ * x.v2 + b.fn _ * x.v0 + b.fn _ * x.v1); ring)
    (by change (a.fn _ + b.fn _) * x.v3 + (a.fn _ + b.fn _) * x.v1 =
          (a.fn _ * x.v3 + a.fn _ * x.v1) + (b.fn _ * x.v3 + b.fn _ * x.v1); ring)
  zero_smul x := wM_ex (zero_mul _) (zero_mul _)
    (by change 0 * x.v2 + 0 * x.v0 + 0 * x.v1 = 0; ring)
    (by change 0 * x.v3 + 0 * x.v1 = 0; ring)

private lemma wm_av {K : Type u} [Field K] {p q : ℕ} (x y : WMd K p q) :
    (x + y).v0 = x.v0 + y.v0 := rfl
private lemma wm_a1 {K : Type u} [Field K] {p q : ℕ} (x y : WMd K p q) :
    (x + y).v1 = x.v1 + y.v1 := rfl
private lemma wm_a2 {K : Type u} [Field K] {p q : ℕ} (x y : WMd K p q) :
    (x + y).v2 = x.v2 + y.v2 := rfl
private lemma wm_a3 {K : Type u} [Field K] {p q : ℕ} (x y : WMd K p q) :
    (x + y).v3 = x.v3 + y.v3 := rfl
private lemma wm_zv {K : Type u} [Field K] {p q : ℕ} : (0 : WMd K p q).v0 = 0 := rfl
private lemma wm_z1 {K : Type u} [Field K] {p q : ℕ} : (0 : WMd K p q).v1 = 0 := rfl
private lemma wm_z2 {K : Type u} [Field K] {p q : ℕ} : (0 : WMd K p q).v2 = 0 := rfl
private lemma wm_z3 {K : Type u} [Field K] {p q : ℕ} : (0 : WMd K p q).v3 = 0 := rfl
private lemma wm_sv {K : Type u} [Field K] {p q : ℕ} (a : Rsq K (wAj p q)) (x : WMd K p q) :
    (a • x).v0 = a (.idem ⟨p, by omega⟩) * x.v0 := rfl
private lemma wm_s1 {K : Type u} [Field K] {p q : ℕ} (a : Rsq K (wAj p q)) (x : WMd K p q) :
    (a • x).v1 = a (.idem ⟨p + 2, by omega⟩) * x.v1 := rfl
private lemma wm_s2 {K : Type u} [Field K] {p q : ℕ} (a : Rsq K (wAj p q)) (x : WMd K p q) :
    (a • x).v2 = a (.idem ⟨p + 1, by omega⟩) * x.v2 +
      a (.arr ⟨p, by omega⟩ ⟨p + 1, by omega⟩ (wEdge1 p q)) * x.v0 +
      a (.arr ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ (wEdge2 p q)) * x.v1 := rfl
private lemma wm_s3 {K : Type u} [Field K] {p q : ℕ} (a : Rsq K (wAj p q)) (x : WMd K p q) :
    (a • x).v3 = a (.idem ⟨p + 3, by omega⟩) * x.v3 +
      a (.arr ⟨p + 2, by omega⟩ ⟨p + 3, by omega⟩ (wEdge3 p q)) * x.v1 := rfl

private lemma wM_fn (K : Type u) [Field K] (p q : ℕ) :
    Module.Finite (Rsq K (wAj p q)) (WMd K p q) := by
  classical
  let s : Finset (WMd K p q) := {⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩}
  refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
  have hx : x = (x.v0 • (1 : Rsq K (wAj p q))) • (⟨1, 0, 0, 0⟩ : WMd K p q) +
      (x.v1 • (1 : Rsq K (wAj p q))) • ⟨0, 1, 0, 0⟩ +
      (x.v2 • (1 : Rsq K (wAj p q))) • ⟨0, 0, 1, 0⟩ +
      (x.v3 • (1 : Rsq K (wAj p q))) • ⟨0, 0, 0, 1⟩ :=
    wM_ex
      (by simp [wm_av, wm_sv, r_sm, r1_id])
      (by simp [wm_a1, wm_s1, r_sm, r1_id])
      (by simp only [wm_a2, wm_s2, r_sm, r1_id, r1_ar]; ring)
      (by simp only [wm_a3, wm_s3, r_sm, r1_id, r1_ar]; ring)
  rw [hx]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (subset_span (by simp [s]))

private lemma in_os (K : Type u) [Field K] {B : Type u} [Ring B]
    [Algebra K B] {M : Type u} [AddCommGroup M] [Module B M] [Nontrivial M]
    (hend : ∀ f : M →ₗ[B] M, ∃ c : K, ∀ x : M, f x = algebraMap K B c • x) :
    Indecomposable (of B M) := by
  refine ⟨fun hz => ?_, fun Y Z e => ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (congr_hom (hz.eq_of_src (𝟙 _) 0) x)
  · let p : of B M ⟶ of B M := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
    have hp2 : p ≫ p = p := by simp [p]
    obtain ⟨c, hc⟩ := hend p.hom
    obtain ⟨x0, hx0⟩ := exists_ne (0 : M)
    have hcx : algebraMap K B (c * c - c) • x0 = 0 := by
      rw [map_sub, sub_smul, map_mul, mul_smul, ← hc, ← hc]
      have hpx : p.hom (p.hom x0) = p.hom x0 := congr_hom hp2 x0
      rw [hpx, sub_self]
    have hcc : c * c - c = 0 := Classical.byContradiction fun hne => hx0 (by
      have := congrArg (algebraMap K B (c * c - c)⁻¹ • ·) hcx
      rw [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at this
      exact this)
    rcases mul_eq_zero.mp ((by ring : c * (c - 1) = c * c - c).trans hcc) with rfl | hc1
    · left
      rw [IsZero.iff_id_eq_zero]; have hp0 : p = 0 := by ext x; simp [hc x]
      have : 𝟙 Y = biprod.inl ≫ e.inv ≫ p ≫ e.hom ≫ biprod.fst := by simp [p]
      rw [this, hp0]; simp
    · right
      have hc' : c = 1 := sub_eq_zero.mp hc1
      subst hc'
      have hp1 : p = 𝟙 _ := by ext x; simp [hc x]
      rw [IsZero.iff_id_eq_zero]
      have : 𝟙 Z = biprod.inr ≫ e.inv ≫ (𝟙 _ - p) ≫ e.hom ≫ biprod.snd := by
        simp [p, sub_comp]
      rw [this, hp1, sub_self]; simp

private lemma wM_in (K : Type u) [Field K] (p q : ℕ) :
    Indecomposable (of (Rsq K (wAj p q)) (WMd K p q)) := by
  have _ : Nontrivial (WMd K p q) :=
    ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, fun h => zero_ne_one (congrArg WMd.v0 h)⟩
  refine in_os K fun f => ?_
  let d0 : WMd K p q := ⟨1, 0, 0, 0⟩
  let d1 : WMd K p q := ⟨0, 1, 0, 0⟩
  let d2 : WMd K p q := ⟨0, 0, 1, 0⟩
  let d3 : WMd K p q := ⟨0, 0, 0, 1⟩
  let ep : Rsq K (wAj p q) := rsqB (.idem ⟨p, by omega⟩)
  let eb1 : Rsq K (wAj p q) := rsqB (.idem ⟨p + 1, by omega⟩)
  let eb2 : Rsq K (wAj p q) := rsqB (.idem ⟨p + 2, by omega⟩)
  let er0 : Rsq K (wAj p q) := rsqB (.idem ⟨p + 3, by omega⟩)
  let a1 : Rsq K (wAj p q) := rsqB (.arr ⟨p, by omega⟩ ⟨p + 1, by omega⟩ (wEdge1 p q))
  let a2 : Rsq K (wAj p q) :=
    rsqB (.arr ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ (wEdge2 p q))
  let a3 : Rsq K (wAj p q) :=
    rsqB (.arr ⟨p + 2, by omega⟩ ⟨p + 3, by omega⟩ (wEdge3 p q))
  let c : K := (f d2).v2
  have hf0 : f d0 = ⟨(f d0).v0, 0, 0, 0⟩ := by
    have : f (ep • d0) = ep • f d0 := map_smul f ep d0
    have hfix : ep • d0 = d0 :=
      wM_ex (by simp [wm_sv, ep, d0, rsq_b]) (by simp [wm_s1, ext_iff, ep, d0, rsq_b])
      (by simp [wm_s2, ext_iff, ep, d0, rsq_b]) (by simp [wm_s3, ext_iff, ep, d0, rsq_b])
    rw [hfix] at this; refine this.trans (wM_ex (by simp [wm_sv, ep, rsq_b]) ?_ ?_ ?_)
    · change ep (.idem ⟨p + 2, by omega⟩) * _ = 0
      simp [ext_iff, ep, rsq_b, ext_iff]
    · change ep (.idem ⟨p + 1, by omega⟩) * _ + ep _ * _ + ep _ * _ = 0
      simp [ext_iff, ep, rsq_b, ext_iff]
    · change ep (.idem ⟨p + 3, by omega⟩) * _ + ep _ * _ = 0
      simp [ext_iff, ep, rsq_b, ext_iff]
  have hf1 : f d1 = ⟨0, (f d1).v1, 0, 0⟩ := by
    have : f (eb2 • d1) = eb2 • f d1 := map_smul f eb2 d1
    have hfix : eb2 • d1 = d1 := wM_ex (by simp [wm_sv, ext_iff, eb2, d1, rsq_b])
      (by simp [wm_s1, eb2, d1, rsq_b]) (by simp [wm_s2, ext_iff, eb2, d1, rsq_b]) (by simp [wm_s3,
        ext_iff, eb2, d1, rsq_b])
    rw [hfix] at this; refine this.trans (wM_ex ?_ (by simp [wm_s1, eb2, rsq_b]) ?_ ?_)
    · change eb2 (.idem ⟨p, by omega⟩) * _ = 0; simp [ext_iff, eb2, rsq_b, ext_iff]
    · change eb2 (.idem ⟨p + 1, by omega⟩) * _ + eb2 _ * _ + eb2 _ * _ = 0
      simp [ext_iff, eb2, rsq_b, ext_iff]
    · change eb2 (.idem ⟨p + 3, by omega⟩) * _ + eb2 _ * _ = 0
      simp [ext_iff, eb2, rsq_b, ext_iff]
  have hf2 : f d2 = ⟨0, 0, c, 0⟩ := by
    have : f (eb1 • d2) = eb1 • f d2 := map_smul f eb1 d2
    have hfix : eb1 • d2 = d2 := wM_ex (by simp [wm_sv, ext_iff, eb1, d2, rsq_b])
      (by simp [wm_s1, ext_iff, eb1, d2, rsq_b]) (by simp [wm_s2, eb1, d2, rsq_b]) (by simp [wm_s3,
        ext_iff, eb1, d2, rsq_b])
    rw [hfix] at this; refine this.trans (wM_ex ?_ ?_ (by simp [wm_s2, eb1, rsq_b, c]) ?_)
    · change eb1 (.idem ⟨p, by omega⟩) * _ = 0; simp [ext_iff, eb1, rsq_b, ext_iff]
    · change eb1 (.idem ⟨p + 2, by omega⟩) * _ = 0; simp [ext_iff, eb1, rsq_b, ext_iff]
    · change eb1 (.idem ⟨p + 3, by omega⟩) * _ + eb1 _ * _ = 0
      simp [ext_iff, eb1, rsq_b, ext_iff]
  have hf3 : f d3 = ⟨0, 0, 0, (f d3).v3⟩ := by
    have : f (er0 • d3) = er0 • f d3 := map_smul f er0 d3
    have hfix : er0 • d3 = d3 := wM_ex (by simp [wm_sv, ext_iff, er0, d3, rsq_b])
      (by simp [wm_s1, ext_iff, er0, d3, rsq_b]) (by simp [wm_s2, ext_iff, er0, d3,
        rsq_b]) (by simp [wm_s3, er0, d3, rsq_b])
    rw [hfix] at this; refine this.trans (wM_ex ?_ ?_ ?_ (by simp [wm_s3, er0, rsq_b]))
    · change er0 (.idem ⟨p, by omega⟩) * _ = 0; simp [ext_iff, er0, rsq_b, ext_iff]
    · change er0 (.idem ⟨p + 2, by omega⟩) * _ = 0; simp [ext_iff, er0, rsq_b, ext_iff]
    · change er0 (.idem ⟨p + 1, by omega⟩) * _ + er0 _ * _ + er0 _ * _ = 0
      simp [ext_iff, er0, rsq_b, ext_iff]
  have hc0 : (f d0).v0 = c := by
    have h := congrArg WMd.v2 (map_smul f a1 d0)
    have ha1 : a1 • d0 = d2 := wM_ex (by simp [wm_sv, a1, d0, d2, rsq_b])
      (by simp [wm_s1, a1, d0, d2, rsq_b]) (by simp [wm_s2, ext_iff, a1, d0, d2, rsq_b])
      (by simp [wm_s3, ext_iff, a1, d0, d2, rsq_b])
    rw [ha1, hf2] at h; rw [wm_s2] at h; simpa [a1, d0, rsq_b, ext_iff] using h.symm
  have hc1 : (f d1).v1 = c := by
    have h := congrArg WMd.v2 (map_smul f a2 d1)
    have ha2 : a2 • d1 = d2 := wM_ex (by simp [wm_sv, a2, d1, d2, rsq_b])
      (by simp [wm_s1, a2, d1, d2, rsq_b]) (by simp [wm_s2, ext_iff, a2, d1, d2, rsq_b])
      (by simp [wm_s3, ext_iff, a2, d1, d2, rsq_b])
    rw [ha2, hf2] at h; rw [wm_s2] at h; simpa [a2, d1, rsq_b, ext_iff] using h.symm
  have hc3 : (f d3).v3 = c := by
    have h := congrArg WMd.v3 (map_smul f a3 d1)
    have ha3 : a3 • d1 = d3 := wM_ex (by simp [wm_sv, a3, d1, d3, rsq_b])
      (by simp [wm_s1, a3, d1, d3, rsq_b]) (by simp [wm_s2, ext_iff, a3, d1, d3, rsq_b])
      (by simp [wm_s3, a3, d1, d3, rsq_b])
    rw [ha3, hf3] at h
    rw [wm_s3] at h; have : c = (f d3).v3 := by simpa [a3, d1, rsq_b, hc1] using h.symm
    exact this.symm
  refine ⟨c, fun x => ?_⟩
  have hsK : ∀ (r : K), algebraMap K (Rsq K (wAj p q)) r = r • (1 : Rsq K (wAj p q)) :=
    fun r => Algebra.algebraMap_eq_smul_one r
  let sK : K → Rsq K (wAj p q) := algebraMap K (Rsq K (wAj p q))
  have hx : x = sK x.v0 • d0 + sK x.v1 • d1 + sK x.v2 • d2 + sK x.v3 • d3 :=
    wM_ex
      (by simp only [sK, hsK, d0, d1, d2, d3, wm_av, wm_sv, r_sm, r1_id]; ring)
      (by simp only [sK, hsK, d0, d1, d2, d3, wm_a1, wm_s1, r_sm, r1_id]; ring)
      (by simp only [sK, hsK, d0, d1, d2, d3, wm_a2, wm_s2, r_sm, r1_id, r1_ar]; ring)
      (by simp only [sK, hsK, d0, d1, d2, d3, wm_a3, wm_s3, r_sm, r1_id, r1_ar]; ring)
  have hfx : f x = sK x.v0 • f d0 + sK x.v1 • f d1 + sK x.v2 • f d2 + sK x.v3 • f d3 := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul]
  rw [hfx, hf0, hf1, hf2, hf3, hc0, hc1, hc3]; exact wM_ex
    (by simp only [sK, hsK, wm_av, wm_sv, r_sm, r1_id]; ring)
    (by simp only [sK, hsK, wm_a1, wm_s1, r_sm, r1_id]; ring)
    (by simp only [sK, hsK, wm_a2, wm_s2, r_sm, r1_id, r1_ar]; ring)
    (by simp only [sK, hsK, wm_a3, wm_s3, r_sm, r1_id, r1_ar]; ring)

private lemma wM_pd (K : Type u) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    projectiveDimension (of (Rsq K (wAj p q)) (WMd K p q)) =
      (p : WithBot ℕ∞) := by
  let B := Rsq K (wAj p q)
  let vp : Fin (p + q + 4) := ⟨p, by omega⟩
  let vpm : Fin (p + q + 4) := ⟨p - 1, by omega⟩
  let vb1 : Fin (p + q + 4) := ⟨p + 1, by omega⟩
  let vb2 : Fin (p + q + 4) := ⟨p + 2, by omega⟩
  let vr0 : Fin (p + q + 4) := ⟨p + 3, by omega⟩
  have hE0 : wAj p q vp vpm = true :=
    (wA_if p q vp vpm).mpr (inl ⟨by dsimp only [vp, vpm]; omega, le_rfl⟩)
  have hE1 : wAj p q vp vb1 = true := wEdge1 p q
  have hE2 : wAj p q vb2 vb1 = true := wEdge2 p q
  have hE3 : wAj p q vb2 vr0 = true := wEdge3 p q
  let Ker := QSp K (wAj p q) vpm × QSp K (wAj p q) vb1
  let Cov := qPS K (wAj p q) vp × qPS K (wAj p q) vb2
  have hmem0 : rsqB (K := K) (.arr vp vpm hE0) ∈ qPS K (wAj p q) vp :=
    (qP_m _).mpr ⟨fun _ _ => by simp [rsq_b], fun k _ _ hk => by simp [rsq_b, hk]⟩
  have hmem1 : rsqB (K := K) (.arr vp vb1 hE1) ∈ qPS K (wAj p q) vp :=
    (qP_m _).mpr ⟨fun _ _ => by simp [rsq_b], fun k _ _ hk => by simp [rsq_b, hk]⟩
  have hmem2 : rsqB (K := K) (.arr vb2 vb1 hE2) ∈ qPS K (wAj p q) vb2 :=
    (qP_m _).mpr ⟨fun _ _ => by simp [rsq_b], fun k _ _ hk => by simp [rsq_b, hk]⟩
  have hne01 : QBs.arr vp vpm hE0 ≠ QBs.arr vp vb1 hE1 := fun h => by
    have := congrArg Fin.val (QBs.arr.inj h).2; dsimp [vpm, vb1] at this; omega
  let fl : Ker →ₗ[Rsq K (wAj p q)] Cov :=
    { toFun := fun uw =>
        (⟨uw.1.val • rsqB (.arr vp vpm hE0) + uw.2.val • rsqB (.arr vp vb1 hE1),
          Submodule.add_mem _ (by
            refine (qP_m _).mpr ⟨fun _ _ => by simp [rsq_b, r_sm],
              fun k _ _ hk => by simp [rsq_b, r_sm, hk]⟩)
            (by refine (qP_m _).mpr ⟨fun _ _ => by simp [rsq_b, r_sm],
              fun k _ _ hk => by simp [rsq_b, r_sm, hk]⟩)⟩,
         ⟨(-uw.2.val) • rsqB (.arr vb2 vb1 hE2),
          (qP_m _).mpr ⟨fun _ _ => by simp [rsq_b, r_ng, r_sm],
            fun k _ _ hk => by simp [rsq_b, r_ng, r_sm, hk]⟩⟩)
      map_add' := fun u1 u2 => by
        refine Prod.ext (Subtype.ext (r_ex fun x => ?_)) (Subtype.ext (r_ex fun x => ?_))
        · change ((u1.1.val + u2.1.val) • rsqB (K := K) (.arr vp vpm hE0) +
            (u1.2.val + u2.2.val) • rsqB (K := K) (.arr vp vb1 hE1)).fn x =
            ((u1.1.val • rsqB (K := K) (.arr vp vpm hE0) +
              u1.2.val • rsqB (K := K) (.arr vp vb1 hE1)) +
             (u2.1.val • rsqB (K := K) (.arr vp vpm hE0) +
              u2.2.val • rsqB (K := K) (.arr vp vb1 hE1))).fn x
          simp only [r_ad, r_sm]; ring
        · change (-(u1.2.val + u2.2.val) • rsqB (K := K) (.arr vb2 vb1 hE2)).fn x =
            ((-u1.2.val) • rsqB (K := K) (.arr vb2 vb1 hE2) +
             (-u2.2.val) • rsqB (K := K) (.arr vb2 vb1 hE2)).fn x
          simp only [r_ad, r_sm]; ring
      map_smul' := fun b uw => by
        have _ := hmem0; have _ := hmem1; have _ := hmem2
        have hvpm1 : vpm ≠ vb1 := fun hc => by
          have := congrArg Fin.val hc; dsimp [vpm, vb1] at this; omega
        refine Prod.ext (Subtype.ext (r_ex fun x => ?_)) (Subtype.ext (r_ex fun x => ?_))
        · cases x with
          | idem k =>
            change ((b (.idem vpm) * uw.1.val) • rsqB (K := K) (.arr vp vpm hE0) +
              (b (.idem vb1) * uw.2.val) • rsqB (K := K) (.arr vp vb1 hE1)).fn (.idem k) =
              (b * (uw.1.val • rsqB (K := K) (.arr vp vpm hE0) +
                uw.2.val • rsqB (K := K) (.arr vp vb1 hE1))).fn (.idem k)
            simp only [rm_id, r_ad, r_sm, rsq_b]; simp
          | arr k j h =>
            change ((b (.idem vpm) * uw.1.val) • rsqB (K := K) (.arr vp vpm hE0) +
              (b (.idem vb1) * uw.2.val) • rsqB (K := K) (.arr vp vb1 hE1)).fn (.arr k j h) =
              (b * (uw.1.val • rsqB (K := K) (.arr vp vpm hE0) +
                uw.2.val • rsqB (K := K) (.arr vp vb1 hE1))).fn (.arr k j h)
            simp only [rm_ar, r_ad, r_sm, rsq_b]
            have hni0 : QBs.idem k ≠ QBs.arr vp vpm hE0 := fun hc => by cases hc
            have hni1 : QBs.idem k ≠ QBs.arr vp vb1 hE1 := fun hc => by cases hc
            rw [if_neg hni0, if_neg hni1]
            by_cases c1 : QBs.arr k j h = QBs.arr vp vpm hE0
            · rcases QBs.arr.inj c1 with ⟨rfl, rfl⟩
              rw [if_pos rfl, if_neg hne01]; ring
            · by_cases c2 : QBs.arr k j h = QBs.arr vp vb1 hE1
              · rcases QBs.arr.inj c2 with ⟨rfl, rfl⟩
                rw [if_neg c1, if_pos rfl]; ring
              · rw [if_neg c1, if_neg c2]; ring
        · cases x with
          | idem k =>
            change (-(b (.idem vb1) * uw.2.val) •
                rsqB (K := K) (.arr vb2 vb1 hE2)).fn (.idem k) =
              (b * ((-uw.2.val) • rsqB (K := K) (.arr vb2 vb1 hE2))).fn (.idem k)
            simp only [rm_id, r_sm, rsq_b]; simp
          | arr k j h =>
            change (-(b (.idem vb1) * uw.2.val) •
                rsqB (K := K) (.arr vb2 vb1 hE2)).fn (.arr k j h) =
              (b * ((-uw.2.val) • rsqB (K := K) (.arr vb2 vb1 hE2))).fn (.arr k j h)
            simp only [rm_ar, r_sm, rsq_b]
            have hni2 : QBs.idem k ≠ QBs.arr vb2 vb1 hE2 := fun hc => by cases hc
            rw [if_neg hni2]
            by_cases c1 : QBs.arr k j h = QBs.arr vb2 vb1 hE2
            · rcases QBs.arr.inj c1 with ⟨rfl, rfl⟩; rw [if_pos rfl]; ring
            · rw [if_neg c1]; ring }
  have hne32 : QBs.arr vb2 vb1 hE2 ≠ QBs.arr vb2 vr0 hE3 := fun hc => by
    have := congrArg Fin.val (QBs.arr.inj hc).2; dsimp [vr0, vb1] at this; omega
  let gl : Cov →ₗ[Rsq K (wAj p q)] WMd K p q :=
    { toFun := fun xy =>
        ⟨xy.1.1 (.idem vp), xy.2.1 (.idem vb2),
         xy.1.1 (.arr vp vb1 hE1) + xy.2.1 (.arr vb2 vb1 hE2),
         xy.2.1 (.arr vb2 vr0 hE3)⟩
      map_add' := fun x1 x2 => wM_ex rfl rfl
        (by change (x1.1.1 + x2.1.1) _ + (x1.2.1 + x2.2.1) _ = _
            simp only [r_ad, wm_a2]; ring) rfl
      map_smul' := fun b xy => wM_ex rfl rfl
        (by change (b * xy.1.1).fn (.arr vp vb1 hE1) + (b * xy.2.1).fn (.arr vb2 vb1 hE2) =
              (b • (⟨xy.1.1 (.idem vp), xy.2.1 (.idem vb2),
                xy.1.1 (.arr vp vb1 hE1) + xy.2.1 (.arr vb2 vb1 hE2),
                xy.2.1 (.arr vb2 vr0 hE3)⟩ : WMd K p q)).v2
            rw [wm_s2, rm_ar, rm_ar]; ring)
        (by change (b * xy.2.1).fn (.arr vb2 vr0 hE3) =
              (b • (⟨xy.1.1 (.idem vp), xy.2.1 (.idem vb2),
                xy.1.1 (.arr vp vb1 hE1) + xy.2.1 (.arr vb2 vb1 hE2),
                xy.2.1 (.arr vb2 vr0 hE3)⟩ : WMd K p q)).v3
            rw [wm_s3, rm_ar]) }
  have hw : ofHom fl ≫ ofHom gl = 0 :=
    hom_ext (LinearMap.ext fun uw => by
      have hia : ∀ (v a b : Fin (p + q + 4)) (h : wAj p q a b = true),
          QBs.idem v ≠ QBs.arr a b h := fun _ _ _ _ hc => by cases hc
      let x1 : Rsq K (wAj p q) :=
        uw.1.val • rsqB (.arr vp vpm hE0) + uw.2.val • rsqB (.arr vp vb1 hE1)
      let x2 : Rsq K (wAj p q) := (-uw.2.val) • rsqB (.arr vb2 vb1 hE2)
      change (⟨x1.fn (.idem vp), x2.fn (.idem vb2),
        x1.fn (.arr vp vb1 hE1) + x2.fn (.arr vb2 vb1 hE2),
        x2.fn (.arr vb2 vr0 hE3)⟩ : WMd K p q) = 0
      exact wM_ex
        (by dsimp only [x1]; rw [wm_zv, r_ad, r_sm, r_sm, rsq_b,
              if_neg (hia _ _ _ _), rsq_b, if_neg (hia _ _ _ _)]; ring)
        (by dsimp only [x2]; rw [wm_z1, r_sm, rsq_b, if_neg (hia _ _ _ _), mul_zero])
        (by dsimp only [x1, x2]; rw [wm_z2, r_ad, r_sm, r_sm, r_sm, rsq_b,
              if_neg hne01.symm, rsq_b, if_pos rfl, rsq_b, if_pos rfl]; ring)
        (by dsimp only [x2]; rw [wm_z3, r_sm, rsq_b, if_neg hne32.symm, mul_zero]))
  have hSE : (ShortComplex.mk (ofHom fl) (ofHom gl) hw).ShortExact := by
    refine mc_se _ _ _ ?_ ?_ ?_
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
      obtain ⟨hx1, hx2⟩ := (qP_m x).mp hx
      obtain ⟨hy1, hy2⟩ := (qP_m y).mp hy
      have h0 := congrArg WMd.v0 hxy
      have h1 := congrArg WMd.v1 hxy
      have h2 := congrArg WMd.v2 hxy
      have h3 := congrArg WMd.v3 hxy
      dsimp [gl] at h0 h1 h2 h3
      refine ⟨(⟨x (.arr vp vpm hE0)⟩, ⟨x (.arr vp vb1 hE1)⟩), Prod.ext (Subtype.ext ?_)
        (Subtype.ext ?_)⟩
      · refine r_ex fun z => ?_; cases z with
        | idem k =>
          by_cases hk : k = vp
          · subst hk
            change (x.fn (.arr vp vpm hE0) • rsqB (K := K) (.arr vp vpm hE0) +
              x.fn (.arr vp vb1 hE1) • rsqB (K := K) (.arr vp vb1 hE1)).fn (.idem vp) = _
            have h0' : x.fn (.idem vp) = 0 := h0
            rw [h0', r_ad, r_sm, r_sm, rsq_b, if_neg (fun hc => by cases hc),
              rsq_b, if_neg (fun hc => by cases hc)]; ring
          · simp [fl, rsq_b, r_ad, r_sm, hx1 k hk]
        | arr k j hj =>
          by_cases hk : k = vp
          · subst hk
            have hjc : j = vpm ∨ j = vb1 := by
              have := (wA_if p q vp j).mp hj
              rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
              · left; apply Fin.ext; dsimp [vp, vpm] at *; omega
              · right; apply Fin.ext; dsimp [vp, vb1] at *; omega
              all_goals (dsimp [vp] at *; omega)
            rcases hjc with rfl | rfl
            · simp [fl, rsq_b, r_ad, r_sm, hne01]
            · simp [fl, rsq_b, r_ad, r_sm, hne01.symm]
          · simp [fl, rsq_b, r_ad, r_sm, hk, hx2 k j hj hk]
      · refine r_ex fun z => ?_; cases z with
        | idem k =>
          by_cases hk : k = vb2
          · subst hk
            change ((-x.fn (.arr vp vb1 hE1)) • rsqB (K := K) (.arr vb2 vb1 hE2)).fn
              (.idem vb2) = _
            have h1' : y.fn (.idem vb2) = 0 := h1
            rw [h1', r_sm, rsq_b, if_neg (fun hc => by cases hc), mul_zero]
          · simp [fl, rsq_b, r_ng, r_sm, hy1 k hk]
        | arr k j hj =>
          by_cases hk : k = vb2
          · subst hk
            have hjc : j = vb1 ∨ j = vr0 := by
              have := (wA_if p q vb2 j).mp hj
              rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
              any_goals (dsimp [vb2] at *; omega)
              · left; apply Fin.ext; dsimp [vb1]; omega
              · right; apply Fin.ext; dsimp [vr0]; omega
            rcases hjc with rfl | rfl
            · change ((-x.fn (.arr vp vb1 hE1)) • rsqB (K := K) (.arr vb2 vb1 hE2)).fn
                (.arr vb2 vb1 hj) = _
              rw [r_sm, rsq_b, if_pos rfl, mul_one]; exact (eq_neg_of_add_eq_zero_right h2).symm
            · change ((-x.fn (.arr vp vb1 hE1)) • rsqB (K := K) (.arr vb2 vb1 hE2)).fn
                (.arr vb2 vr0 hj) = _
              rw [r_sm, rsq_b, if_neg hne32.symm, mul_zero]; exact h3.symm
          · simp [fl, rsq_b, r_ng, r_sm, hk, hy2 k j hj hk]
    · intro u1 u2 hu
      have c1 := congr_fun (congrArg (fun z : Cov => z.1.1.fn) hu) (.arr vp vpm hE0)
      have c2 := congr_fun (congrArg (fun z : Cov => z.1.1.fn) hu) (.arr vp vb1 hE1)
      apply Prod.ext <;> apply congrArg QSp.mk
      · simpa [fl, rsq_b, r_ad, r_sb, r_ng, r_sm, r_zr, r1_id, r1_ar, hne01] using c1
      · simpa [fl, rsq_b, r_ad, r_sb, r_ng, r_sm, r_zr, r1_id, r1_ar, hne01.symm] using c2
    · intro w
      let x : Rsq K (wAj p q) := w.v0 • rsqB (.idem vp) + w.v2 • rsqB (.arr vp vb1 hE1)
      let y : Rsq K (wAj p q) :=
        w.v1 • rsqB (.idem vb2) + w.v3 • rsqB (.arr vb2 vr0 hE3)
      have hx : x ∈ qPS K (wAj p q) vp :=
        (qP_m x).mpr
          ⟨fun k hk => by dsimp only [x]; simp [r_ad, r_sm, rsq_b, hk],
           fun k _ _ hk => by
            dsimp only [x]; simp [r_ad, r_sm, rsq_b, hk]⟩
      have hy : y ∈ qPS K (wAj p q) vb2 :=
        (qP_m y).mpr
          ⟨fun k hk => by dsimp only [y]; simp [r_ad, r_sm, rsq_b, hk],
           fun k _ _ hk => by
            dsimp only [y]; simp [r_ad, r_sm, rsq_b, hk]⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), wM_ex
        (by dsimp only [gl, x]; simp [r_ad, r_sm, rsq_b])
        (by dsimp only [gl, y]; simp [r_ad, r_sm, rsq_b])
        (by dsimp only [gl, x, y]; simp [r_ad, r_sm, rsq_b, hne32])
        (by dsimp only [gl, y]; simp [r_ad, r_sm, rsq_b])⟩
  have hPCov : Projective (of B Cov) := by
    have h1 := projective_iff_hasProjectiveDimensionLT_one.mp
      (qP_pj K (wAj p q) vp)
    have h2 := projective_iff_hasProjectiveDimensionLT_one.mp
      (qP_pj K (wAj p q) vb2)
    have hS2 : (ShortComplex.mk
        (ofHom (LinearMap.inl B (qPS K (wAj p q) vp) (qPS K (wAj p q) vb2)))
        (ofHom (LinearMap.snd B (qPS K (wAj p q) vp) (qPS K (wAj p q) vb2)))
        rfl).ShortExact :=
      mc_se _ _ _ (fun ⟨a, b⟩ hb => ⟨a, Prod.ext rfl hb.symm⟩)
        (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩)
    exact projective_iff_hasProjectiveDimensionLT_one.mpr
      (hS2.hasProjectiveDimensionLT_X₂ _ h1 h2)
  have hSpm := wS_pd K hp hq vpm
  have hpmD : wOD p q vpm = p - 1 := by simp [wOD, vpm, (by omega : p - 1 ≤ p)]
  rw [hpmD] at hSpm; have hSb1 : HasProjectiveDimensionLE (of B (QSp K (wAj p q) vb1)) 0 := by
    have h := (wS_pd K hp hq vb1).1
    have hd : wOD p q vb1 = 0 := by simp [wOD, vb1]
    rwa [hd] at h
  have hKerSE : (ShortComplex.mk
      (ofHom (LinearMap.inl B (QSp K (wAj p q) vpm) (QSp K (wAj p q) vb1)))
      (ofHom (LinearMap.snd B (QSp K (wAj p q) vpm) (QSp K (wAj p q) vb1)))
      rfl).ShortExact :=
    mc_se _ _ _ (fun ⟨a, b⟩ hb => ⟨a, Prod.ext rfl hb.symm⟩)
      (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩)
  have _ : HasProjectiveDimensionLT (of B (QSp K (wAj p q) vb1)) 1 := hSb1
  have hKerLE : HasProjectiveDimensionLE (of B Ker) (p - 1) :=
    hKerSE.hasProjectiveDimensionLT_X₂ _ hSpm.1
      (hasProjectiveDimensionLT_of_ge (X := of B (QSp K (wAj p q) vb1)) (n :=
        1) (p - 1 + 1) (by omega))
  have hWLE : HasProjectiveDimensionLE (of B (WMd K p q)) p := by
    have hlt := (hSE.hasProjectiveDimensionLT_X₃_iff (p - 1) hPCov).mpr hKerLE
    have heq : p - 1 + 2 = p + 1 := by omega
    rwa [heq] at hlt
  refine eq_no _ p hWLE ⟨fun h => by omega, fun k hk hbad => ?_⟩
  cases k with
  | zero =>
    obtain ⟨σm, hσm⟩ := pr_l (projective_iff_hasProjectiveDimensionLT_one.mpr hbad)
      (ofHom gl) ((epi_iff_surjective (ofHom gl)).mp hSE.epi_g) (𝟙 _)
    let σ := σm.hom
    have hσ : gl.comp σ = LinearMap.id := LinearMap.ext (congr_hom hσm)
    let d0 : WMd K p q := ⟨1, 0, 0, 0⟩
    have hs1 : (σ d0).1.1 (.idem vp) = 1 :=
      congrArg WMd.v0 (LinearMap.congr_fun hσ d0)
    let a0 : Rsq K (wAj p q) := rsqB (.arr vp vpm hE0)
    have ha0d : a0 • d0 = 0 := wM_ex
      (by rw [wm_sv, wm_zv]; dsimp only [a0, d0]; simp [rsq_b])
      (by rw [wm_s1, wm_z1]; dsimp only [a0, d0]; simp [rsq_b])
      (by rw [wm_s2, wm_z2]; dsimp only [a0, d0]
          rw [rsq_b, if_neg (fun hc => by cases hc), rsq_b, if_neg hne01.symm,
            rsq_b, if_neg fun hc => by
              have := (QBs.arr.inj hc).2; simp [vpm, ext_iff] at this; omega]
          ring)
      (by rw [wm_s3, wm_z3]; dsimp only [a0, d0]
          rw [rsq_b, if_neg (fun hc => by cases hc), rsq_b,
            if_neg (fun hc => by have := (QBs.arr.inj hc).2; simp [vpm, ext_iff] at this; omega)]
          ring)
    have h0 : (a0 • σ d0).1.1 (.arr vp vpm hE0) = 0 := by
      rw [← map_smul, ha0d, map_zero]; rfl
    have h1 : (a0 • σ d0).1.1 (.arr vp vpm hE0) = 1 := by
      change (a0 * (σ d0).1.1) (.arr vp vpm hE0) = 1
      rw [rm_ar]; dsimp only [a0]; simp [rsq_b, hs1]
    exact one_ne_zero (h1.symm.trans h0)
  | succ k' =>
    have hKer' : HasProjectiveDimensionLE (of B Ker) k' :=
      (hSE.hasProjectiveDimensionLT_X₃_iff k' hPCov).mp hbad
    have hret : Retract (of B (QSp K (wAj p q) vpm)) (of B Ker) :=
      { i := ofHom (LinearMap.inl B _ _)
        r := ofHom (LinearMap.fst B _ _)
        retract := rfl }
    have hpm' : HasProjectiveDimensionLE (of B (QSp K (wAj p q) vpm)) k' :=
      hret.hasProjectiveDimensionLT (k' + 1)
    exact hSpm.2 k' (by omega) hpm'

private lemma wM_id (K : Type u) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    injectiveDimension (of (Rsq K (wAj p q)) (WMd K p q)) =
      (q : WithBot ℕ∞) := by
  let B := Rsq K (wAj p q)
  let vp : Fin (p + q + 4) := ⟨p, by omega⟩
  let vb1 : Fin (p + q + 4) := ⟨p + 1, by omega⟩
  let vb2 : Fin (p + q + 4) := ⟨p + 2, by omega⟩
  let vr0 : Fin (p + q + 4) := ⟨p + 3, by omega⟩
  let vr1 : Fin (p + q + 4) := ⟨p + 4, by omega⟩
  have hE1 : wAj p q vp vb1 = true := wEdge1 p q
  have hE2 : wAj p q vb2 vb1 = true := wEdge2 p q
  have hE3 : wAj p q vb2 vr0 = true := wEdge3 p q
  have hE4 : wAj p q vr1 vr0 = true :=
    (wA_if p q vr1 vr0).mpr (inr (inr (inr (inr ⟨by dsimp [vr0]; omega, rfl⟩))))
  have hpb2 : vp ≠ vb2 := fun h => by have := congrArg Fin.val h; dsimp [vp, vb2] at this; omega
  have hne_b2_r1 : vb2 ≠ vr1 := fun h => by
    have := congrArg Fin.val h; dsimp [vb2, vr1] at this; omega
  let Hull := qI_b K (wAj p q) vb1 × qI_b K (wAj p q) vr0
  let Cok := QSp K (wAj p q) vb2 × QSp K (wAj p q) vr1
  have hlp := wA_n p q
  let fl : WMd K p q →ₗ[B] Hull :=
    { toFun := fun w =>
        (mQI vb1 w.v2 (fun i _ => if i = vp then w.v0 else if i = vb2 then w.v1 else 0),
         mQI vr0 w.v3 (fun i _ => if i = vb2 then w.v1 else 0))
      map_add' := fun w1 w2 => Prod.ext
        ((qI_ei _ _).mpr
          ⟨by rw [mQI_i]; change (w1 + w2).v2 = (mQI vb1 w1.v2 _ + mQI vb1 w2.v2 _).1.fn _
              rw [wm_a2, qI_af, mQI_i, mQI_i],
           fun i hi => by
             rw [mQI_a]; change _ = (mQI vb1 w1.v2 _ + mQI vb1 w2.v2 _).1.fn _
             rw [qI_af, mQI_a, mQI_a]
             split_ifs <;> simp [wm_av, wm_a1]⟩)
        ((qI_ei _ _).mpr
          ⟨by rw [mQI_i]; change (w1 + w2).v3 = (mQI vr0 w1.v3 _ + mQI vr0 w2.v3 _).1.fn _
              rw [wm_a3, qI_af, mQI_i, mQI_i],
           fun i hi => by
             rw [mQI_a]; change _ = (mQI vr0 w1.v3 _ + mQI vr0 w2.v3 _).1.fn _
             rw [qI_af, mQI_a, mQI_a]
             split_ifs <;> simp [wm_a1]⟩)
      map_smul' := fun b w => Prod.ext
        ((qI_ei _ _).mpr
          ⟨by change (mQI vb1 (b • w).v2 _).1.fn _ = (b • mQI vb1 w.v2 _).1.fn _
              rw [mQI_i, qI_sf, mk_a, wm_s2, rm_id, rsq_b, if_pos rfl, one_mul]
              have hsum : (∑ i : Fin (p + q + 4), if h : wAj p q i vb1 = true then
                  (if i = vp then w.v0 else if i = vb2 then w.v1 else 0) *
                    ((rsqB (.idem vb1) * b).fn (.arr i vb1 h)) else 0) =
                  w.v0 * b (.arr vp vb1 hE1) + w.v1 * b (.arr vb2 vb1 hE2) := by
                rw [← add_sum_erase _ _ (mem_univ vp),
                  ← add_sum_erase _ _ (mem_erase.mpr ⟨hpb2.symm, mem_univ vb2⟩)]
                have hrs : ∑ i ∈ (univ.erase vp).erase vb2, (if h : wAj p q i vb1 = true then
                      (if i = vp then w.v0 else if i = vb2 then w.v1 else 0) *
                        ((rsqB (.idem vb1) * b).fn (.arr i vb1 h)) else 0) = 0 :=
                  sum_eq_zero fun i hi => by
                    have h1 : i ≠ vb2 := (mem_erase.mp hi).1
                    have h2 : i ≠ vp := (mem_erase.mp (mem_erase.mp hi).2).1
                    by_cases h : wAj p q i vb1 = true <;> simp [h, h1, h2]
                rw [hrs, add_zero]; simp only [hE1, hE2, ↓reduceDIte, ↓reduceIte, hpb2.symm]
                rw [rm_ar, rm_ar, rsq_b, if_pos rfl, rsq_b,
                  if_neg (fun hc => by cases hc), rsq_b, if_neg (fun hc => by cases hc)]
                ring
              rw [hsum]; dsimp only [vp, vb1, vb2]; ring,
           fun i hi => by
              change (mQI vb1 (b • w).v2 _).1.fn _ = (b • mQI vb1 w.v2 _).1.fn _
              rw [mQI_a, qI_sf, rs_am hlp hi b, map_smul, mQI_a, smul_eq_mul]
              by_cases hip : i = vp
              · subst hip; simp only [↓reduceIte]; rfl
              · by_cases hib : i = vb2
                · subst hib; simp only [if_neg hpb2.symm, ↓reduceIte]; rfl
                · simp [hip, hib]⟩)
        ((qI_ei _ _).mpr
          ⟨by change (mQI vr0 (b • w).v3 _).1.fn _ = (b • mQI vr0 w.v3 _).1.fn _
              rw [mQI_i, qI_sf, mk_a, wm_s3, rm_id, rsq_b, if_pos rfl, one_mul, sum_eq_single vb2]
              · simp only [hE3, ↓reduceDIte, ↓reduceIte]
                rw [rm_ar, rsq_b, if_pos rfl, rsq_b, if_neg (fun hc => by cases hc)]
                dsimp only [vb2, vr0]; ring
              · intro i _ hib; by_cases h : wAj p q i vr0 = true <;> simp [h, hib]
              · intro h; exact (h (mem_univ vb2)).elim,
           fun i hi => by
              change (mQI vr0 (b • w).v3 _).1.fn _ = (b • mQI vr0 w.v3 _).1.fn _
              rw [mQI_a, qI_sf, rs_am hlp hi b, map_smul, mQI_a, smul_eq_mul]
              by_cases hib : i = vb2
              · subst hib; simp only [↓reduceIte]; rfl
              · simp [hib]⟩) }
  let gl : Hull →ₗ[B] Cok :=
    { toFun := fun φ =>
        (⟨φ.1.1.fn (rsqB (.arr vb2 vb1 hE2)) - φ.2.1.fn (rsqB (.arr vb2 vr0 hE3))⟩,
         ⟨φ.2.1.fn (rsqB (.arr vr1 vr0 hE4))⟩)
      map_add' := fun φ1 φ2 => Prod.ext
        (congrArg QSp.mk (by
          change (φ1.1 + φ2.1).1.fn _ - (φ1.2 + φ2.2).1.fn _ =
            (φ1.1.1.fn _ - φ1.2.1.fn _) + (φ2.1.1.fn _ - φ2.2.1.fn _)
          rw [qI_af, qI_af]; ring))
        (congrArg QSp.mk (qI_af φ1.2 φ2.2 _))
      map_smul' := fun b φ => Prod.ext
        (congrArg QSp.mk (by
          change (b • φ.1).1.fn _ - (b • φ.2).1.fn _ = b (.idem vb2) * (_ - _)
          rw [qI_sf, qI_sf, rs_am hlp hE2 b, rs_am hlp hE3 b,
            map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring))
        (congrArg QSp.mk (by
          change (b • φ.2).1.fn _ = b (.idem vr1) * _
          rw [qI_sf, rs_am hlp hE4 b, map_smul, smul_eq_mul])) }
  have hw : ofHom fl ≫ ofHom gl = 0 := by
    rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro w
    refine Prod.ext (congrArg QSp.mk ?_) (congrArg QSp.mk ?_)
    · have t1 := mQI_a (K := K) vb1 w.v2
        (fun i _ => if i = vp then w.v0 else if i = vb2 then w.v1 else 0) vb2 hE2
      have t2 := mQI_a (K := K) vr0 w.v3 (fun i _ => if i = vb2 then w.v1 else 0) vb2 hE3
      exact (congr_arg₂ (· - ·) t1 t2).trans
        (by simp only [if_neg hpb2.symm, ↓reduceIte, sub_self])
    · exact (mQI_a (K := K) vr0 w.v3
        (fun i _ => if i = vb2 then w.v1 else 0) vr1 hE4).trans (if_neg hne_b2_r1.symm)
  have hSE : (ShortComplex.mk (ofHom fl) (ofHom gl) hw).ShortExact := by
    refine mc_se _ _ _ ?_ ?_ ?_
    · rintro ⟨φ1, φ2⟩ hφ
      have c1 := congrArg QSp.val (congrArg Prod.fst hφ)
      have c2 := congrArg QSp.val (congrArg Prod.snd hφ)
      dsimp [gl] at c1 c2
      refine ⟨⟨φ1.1.fn (rsqB (.arr vp vb1 hE1)), φ1.1.fn (rsqB (.arr vb2 vb1 hE2)),
        φ1.1.fn (rsqB (.idem vb1)), φ2.1.fn (rsqB (.idem vr0))⟩,
        Prod.ext ((qI_ei _ _).mpr ⟨mQI_i (K := K) vb1 _ _, fun i hi => ?_⟩)
          ((qI_ei _ _).mpr ⟨mQI_i (K := K) vr0 _ _, fun i hi => ?_⟩)⟩
      · have hic : i = vp ∨ i = vb2 := by
          have := (wA_if p q i vb1).mp hi
          rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
          any_goals (dsimp [vb1] at *; omega)
          · left; apply Fin.ext; dsimp [vp]; omega
          · right; apply Fin.ext; dsimp [vb2]; omega
        rcases hic with rfl | rfl
        · exact (mQI_a (K := K) vb1 _ _ vp hi).trans (if_pos rfl)
        · exact (mQI_a (K := K) vb1 _ _ vb2 hi).trans
            ((if_neg hpb2.symm).trans (if_pos rfl))
      · have hic : i = vb2 ∨ i = vr1 := by
          have := (wA_if p q i vr0).mp hi
          rcases this with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
          any_goals (dsimp [vr0] at *; omega)
          · left; apply Fin.ext; dsimp [vb2]; omega
          · right; apply Fin.ext; dsimp only [vr0, vr1] at *; omega
        rcases hic with rfl | rfl
        · exact (mQI_a (K := K) vr0 _ _ vb2 hi).trans
            ((if_pos rfl).trans (sub_eq_zero.mp c1))
        · exact (mQI_a (K := K) vr0 _ _ vr1 hi).trans
            ((if_neg hne_b2_r1.symm).trans c2.symm)
    · intro w1 w2 hw12
      have e1 := (qI_ei _ _).mp (congrArg Prod.fst hw12)
      have e2 := (qI_ei _ _).mp (congrArg Prod.snd hw12)
      exact wM_ex
        (by have t := e1.2 vp hE1
            change (mQI vb1 w1.v2 _).1.fn _ = (mQI vb1 w2.v2 _).1.fn _ at t
            rwa [mQI_a, mQI_a, if_pos rfl, if_pos rfl] at t)
        (by have t := e2.2 vb2 hE3
            change (mQI vr0 w1.v3 _).1.fn _ = (mQI vr0 w2.v3 _).1.fn _ at t
            rwa [mQI_a, mQI_a, if_pos rfl, if_pos rfl] at t)
        (by have t := e1.1
            change (mQI vb1 w1.v2 _).1.fn _ = (mQI vb1 w2.v2 _).1.fn _ at t
            rwa [mQI_i, mQI_i] at t)
        (by have t := e2.1
            change (mQI vr0 w1.v3 _).1.fn _ = (mQI vr0 w2.v3 _).1.fn _ at t
            rwa [mQI_i, mQI_i] at t)
    · intro ⟨u, v⟩
      refine ⟨(mQI vb1 0 (fun i _ => if i = vb2 then u.val else 0),
        mQI vr0 0 (fun i _ => if i = vr1 then v.val else 0)), Prod.ext ?_ ?_⟩
      · apply congrArg QSp.mk
        have t1 := mQI_a (K := K) vb1 0 (fun i _ => if i = vb2 then u.val else 0) vb2 hE2
        have t2 := mQI_a (K := K) vr0 0 (fun i _ => if i = vr1 then v.val else 0) vb2 hE3
        exact (congr_arg₂ (· - ·) t1 t2).trans
          (by rw [if_pos rfl, if_neg hne_b2_r1, sub_zero])
      · apply congrArg QSp.mk
        exact (mQI_a (K := K) vr0 0 (fun i _ => if i = vr1 then v.val else 0) vr1 hE4).trans
          (if_pos rfl)
  have hIHull : Injective (of B Hull) := by
    have h1 := injective_iff_hasInjectiveDimensionLT_one.mp
      (qI_in K (wAj p q) vb1)
    have h2 := injective_iff_hasInjectiveDimensionLT_one.mp
      (qI_in K (wAj p q) vr0)
    have hS2 : (ShortComplex.mk
        (ofHom (LinearMap.inl B (qI_b K (wAj p q) vb1) (qI_b K (wAj p q) vr0)))
        (ofHom (LinearMap.snd B (qI_b K (wAj p q) vb1) (qI_b K (wAj p q) vr0)))
        rfl).ShortExact :=
      mc_se _ _ _ (fun ⟨a, b⟩ hb => ⟨a, Prod.ext rfl hb.symm⟩)
        (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩)
    exact injective_iff_hasInjectiveDimensionLT_one.mpr
      (hS2.hasInjectiveDimensionLT_X₂ _ h1 h2)
  have hSr1 := wS_id K hp hq vr1
  have hr1D : wID p q vr1 = q - 1 := by
    simp [wID, vr1]; omega
  rw [hr1D] at hSr1; have hSb2 : HasInjectiveDimensionLE (of B (QSp K (wAj p q) vb2)) 0 := by
    have h := (wS_id K hp hq vb2).1
    have hd : wID p q vb2 = 0 := by simp [wID, vb2]
    rwa [hd] at h
  have hCokSE : (ShortComplex.mk
      (ofHom (LinearMap.inl B (QSp K (wAj p q) vb2) (QSp K (wAj p q) vr1)))
      (ofHom (LinearMap.snd B (QSp K (wAj p q) vb2) (QSp K (wAj p q) vr1)))
      rfl).ShortExact :=
    mc_se _ _ _ (fun ⟨a, b⟩ hb => ⟨a, Prod.ext rfl hb.symm⟩)
      (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩)
  have _ : HasInjectiveDimensionLT (of B (QSp K (wAj p q) vb2)) 1 := hSb2
  have hCokLE : HasInjectiveDimensionLE (of B Cok) (q - 1) :=
    hCokSE.hasInjectiveDimensionLT_X₂ _
      (hasInjectiveDimensionLT_of_ge (X := of B (QSp K (wAj p q) vb2)) (n :=
        1) (q - 1 + 1) (by omega)) hSr1.1
  have hWLE : HasInjectiveDimensionLE (of B (WMd K p q)) q := by
    have hlt := (hSE.hasInjectiveDimensionLT_X₃_iff (q - 1) hIHull).mp hCokLE
    have heq : q - 1 + 2 = q + 1 := by omega
    rwa [heq] at hlt
  refine eq_n1 _ q hWLE ⟨fun h => by omega, fun k hk hbad => ?_⟩
  cases k with
  | zero =>
    have hIW : Module.Injective B (WMd K p q) :=
      (Module.injective_iff_injective_object _ _).mpr
        (injective_iff_hasInjectiveDimensionLT_one.mpr hbad)
    obtain ⟨ρ, hρ⟩ := hIW.out fl ((ModuleCat.mono_iff_injective (ofHom fl)).mp hSE.mono_f)
      LinearMap.id
    let ψ : Hull := (0, mQI vr0 0 (fun i _ => if i = vr1 then 1 else 0))
    let a4 : Rsq K (wAj p q) := rsqB (.arr vr1 vr0 hE4)
    have ha4 : a4 • ψ = fl ⟨0, 0, 0, 1⟩ := Prod.ext
      ((smul_zero a4).trans ((qI_ei _ _).mpr
        ⟨(mQI_i _ _ _).symm,
         fun i hi => by
          change (0 : K) = (mQI vb1 0 _).1.fn (rsqB (.arr i vb1 hi))
          rw [mQI_a]; split_ifs <;> rfl⟩))
      ((qI_ei _ _).mpr
        ⟨by change (a4 • mQI vr0 0 _).1.fn (rsqB (.idem vr0)) =
              (mQI vr0 1 _).1.fn (rsqB (.idem vr0))
            rw [qI_sf, rs_im hE4, mQI_a, if_pos rfl, mQI_i],
         fun i hi => by
            change (a4 • mQI vr0 0 _).1.fn (rsqB (.arr i vr0 hi)) =
              (mQI vr0 1 _).1.fn (rsqB (.arr i vr0 hi))
            rw [qI_sf, rm_aa hi hE4, map_zero, mQI_a]; split_ifs <;> rfl⟩)
    have h1 : (ρ (a4 • ψ)).v3 = 1 := by
      rw [ha4, hρ]; rfl
    have h0 : (ρ (a4 • ψ)).v3 = 0 := by
      rw [map_smul, wm_s3]; dsimp only [a4]; rw [rsq_b, if_neg (fun hc => by cases hc), rsq_b,
        if_neg (fun hc => hne_b2_r1 (by have := (QBs.arr.inj hc).1; exact this))]
      ring
    exact one_ne_zero (h1.symm.trans h0)
  | succ k' =>
    have hCok' : HasInjectiveDimensionLE (of B Cok) k' :=
      (hSE.hasInjectiveDimensionLT_X₃_iff k' hIHull).mpr hbad
    have hret : Retract (of B (QSp K (wAj p q) vr1)) (of B Cok) :=
      { i := ofHom (LinearMap.inr B _ _)
        r := ofHom (LinearMap.snd B _ _)
        retract := rfl }
    have hr1' : HasInjectiveDimensionLE (of B (QSp K (wAj p q) vr1)) k' :=
      hret.hasInjectiveDimensionLT (k' + 1)
    exact hSr1.2 k' (by omega) hr1'

/-! ### Boundary `(p, 0)`, `(0, q)`, and `(0, 0)` modules on `wAj` -/

private lemma wA_ex (K : Type u) [Field K] (p q : ℕ) : ∃ (p' q' : ℕ) (_ : 1 ≤ p') (_ : 1 ≤ q')
      (X : ModuleCat.{u} (Rsq K (wAj p' q'))), p' ≤ max 2 p ∧ q' ≤ max 1 q ∧
      Module.Finite (Rsq K (wAj p' q')) X ∧ Indecomposable X ∧
      projectiveDimension X = (p : WithBot ℕ∞) ∧ injectiveDimension X = (q : WithBot ℕ∞) := by
  by_cases hp : 1 ≤ p
  · by_cases hq : 1 ≤ q
    · exact ⟨p, q, hp, hq, of _ (WMd K p q), le_max_right _ _, le_max_right _ _,
        wM_fn K p q, wM_in K p q, wM_pd K hp hq, wM_id K hp hq⟩
    · have hq0 : q = 0 := by omega
      subst hq0
      let vp : Fin (p + 1 + 4) := ⟨p, by omega⟩
      have hS := qS_sp K (wAj p 1) vp
      have hnz : ¬ IsZero (of (Rsq K (wAj p 1)) (QSp K (wAj p 1) vp)) :=
        (indecomposable_of_simple _).1
      have hpD := wS_pd K hp le_rfl vp
      have hpv : wOD p 1 vp = p := by simp [wOD, vp]
      rw [hpv] at hpD; have hiD := wS_id K hp le_rfl vp
      have hiv : wID p 1 vp = 0 := by simp [wID, vp]
      rw [hiv] at hiD; exact ⟨p, 1, hp, le_rfl, of _ (QSp K (wAj p 1) vp),
        le_max_right _ _, le_rfl, qS_f K (wAj p 1) vp, indecomposable_of_simple _,
        eq_no _ p hpD.1 ⟨fun _ => hnz, hpD.2⟩,
        eq_n1 _ 0 hiD.1 ⟨fun _ => hnz, hiD.2⟩⟩
  · have hp0 : p = 0 := by omega
    subst hp0
    by_cases hq : 1 ≤ q
    · let vr0 : Fin (1 + q + 4) := ⟨4, by omega⟩
      have hS := qS_sp K (wAj 1 q) vr0
      have hnz : ¬ IsZero (of (Rsq K (wAj 1 q)) (QSp K (wAj 1 q) vr0)) :=
        (indecomposable_of_simple _).1
      have hpD := wS_pd K le_rfl hq vr0
      have hpv : wOD 1 q vr0 = 0 := by simp [wOD, vr0]
      rw [hpv] at hpD; have hiD := wS_id K le_rfl hq vr0
      have hiv : wID 1 q vr0 = q := by simp [wID, vr0]
      rw [hiv] at hiD; exact ⟨1, q, le_rfl, hq, of _ (QSp K (wAj 1 q) vr0),
        by omega, le_max_right _ _, qS_f K (wAj 1 q) vr0, indecomposable_of_simple _,
        eq_no _ 0 hpD.1 ⟨fun _ => hnz, hpD.2⟩,
        eq_n1 _ q hiD.1 ⟨fun _ => hnz, hiD.2⟩⟩
    · have hq0 : q = 0 := by omega
      subst hq0
      let B := Rsq K (wAj 2 1)
      let v0 : Fin (2 + 1 + 4) := ⟨0, by omega⟩
      let v1 : Fin (2 + 1 + 4) := ⟨1, by omega⟩
      have h10 : wAj 2 1 v1 v0 = true := (wA_if 2 1 v1 v0).mpr (inl ⟨rfl, by dsimp [v1]; omega⟩)
      let M := qPS K (wAj 2 1) v1
      have hPM : Projective (of B M) := qP_pj K (wAj 2 1) v1
      have hfin : Module.Finite B M := by
        have _ : FiniteDimensional K M :=
          inferInstanceAs (FiniteDimensional K (M.restrictScalars K))
        exact mo_fo K B M
      have he1 : rsqB (K := K) (.idem v1) ∈ M :=
        (qP_m _).mpr ⟨fun k hk => by simp [rsq_b, hk],
          fun _ _ _ _ => by simp [rsq_b]⟩
      have _ : Nontrivial M :=
        ⟨0, ⟨rsqB (.idem v1), he1⟩, fun h =>
          zero_ne_one (α := K) (by
            have t := congr_fun (congrArg (fun z : M => z.1.fn) h) (.idem v1)
            rw [Submodule.coe_zero, r_zr, rsq_b, if_pos rfl] at t; exact t)⟩
      have huniq_out : ∀ j, wAj 2 1 v1 j = true → j = v0 := fun j hj => by
        have := (wA_if 2 1 v1 j).mp hj
        apply Fin.ext; dsimp [v1, v0] at *; omega
      have huniq_in : ∀ i, wAj 2 1 i v0 = true → i = v1 := fun i hi => by
        have := (wA_if 2 1 i v0).mp hi
        apply Fin.ext; dsimp [v1, v0] at *; omega
      have hind : Indecomposable (of B M) :=
        in_os K fun f => by
          let e1 : M := ⟨rsqB (.idem v1), he1⟩
          refine ⟨(f e1).1 (.idem v1), fun ⟨a, ha⟩ => Subtype.ext ?_⟩
          obtain ⟨ha1, ha2⟩ := (qP_m a).mp ha
          have haeq : ⟨a, ha⟩ = a • e1 := Subtype.ext (r_ex fun x => by
            cases x with
            | idem k =>
              by_cases hk : k = v1
              · subst hk
                change a.fn (.idem v1) = (a * rsqB (K := K) (.idem v1)).fn (.idem v1)
                simp [rm_id, rsq_b]
              · simp [e1, rm_id, rsq_b, hk, ha1 k hk]
            | arr k j hj =>
              by_cases hk : k = v1
              · subst hk
                have := huniq_out j hj; subst this
                have hne01 : v0 ≠ v1 := fun hc => by simp [v0, v1] at hc
                simp [e1, rm_ar, rsq_b]
              · simp [e1, rm_ar, rsq_b, hk, ha2 k j hj hk])
          have hfe1 : (f e1).1 = (f e1).1 (.idem v1) • rsqB (.idem v1) := by
            have hfix : (rsqB (K := K) (.idem v1)) • e1 = e1 := Subtype.ext (r_ex fun x => by
              rw [SetLike.val_smul, smul_eq_mul]; dsimp only [e1]
              cases x with
              | idem k =>
                rw [rm_id, rsq_b]
                by_cases hk : k = v1 <;> simp [hk]
              | arr k j hj =>
                have hni : QBs.arr k j hj ≠ QBs.idem v1 := fun hc => by cases hc
                rw [rm_ar, rsq_b (.idem v1) (.arr k j hj), if_neg hni, mul_zero,
                  zero_add, zero_mul])
            have hm := congrArg Subtype.val (map_smul f (rsqB (.idem v1)) e1)
            rw [hfix] at hm; obtain ⟨hf1, hf2⟩ := (qP_m (f e1).1).mp (f e1).2
            refine r_ex fun x => ?_; cases x with
            | idem k =>
              by_cases hk : k = v1
              · subst hk; simp [rsq_b, r_sm]
              · simp [rsq_b, r_sm, hk, hf1 k hk]
            | arr k j hj =>
              by_cases hk : k = v1
              · subst hk
                cases huniq_out j hj
                have := congr_fun (congrArg Rsq.fn hm) (.arr v1 v0 hj)
                have hne01 : v0 ≠ v1 := fun hc => by simp [v0, v1] at hc
                simpa [rm_ar, rsq_b, r_ad, r_sb, r_ng, r_sm, r_zr, r1_id, r1_ar, hne01] using this
              · simp [rsq_b, r_sm, hf2 k j hj hk]
          conv_lhs => rw [haeq, map_smul]
          change a * (f e1).1 = (algebraMap K B ((f e1).1 (.idem v1)) * a)
          rw [hfe1, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            one_mul]
          rw [r_sm, rsq_b, if_pos rfl, mul_one, ← ha]
      let isoInj : M ≃ₗ[B] qI_b K (wAj 2 1) v0 :=
        { toFun := fun a =>
            mQI v0 (a.1 (.arr v1 v0 h10)) (fun i _ => if i = v1 then a.1 (.idem v1) else 0)
          invFun := fun φ =>
            ⟨φ.1.fn (rsqB (.arr v1 v0 h10)) • rsqB (.idem v1) +
              φ.1.fn (rsqB (.idem v0)) • rsqB (.arr v1 v0 h10),
             (qP_m _).mpr ⟨fun k hk => by simp [rsq_b, r_ad, r_sm, hk],
              fun k _ _ hk => by simp [rsq_b, r_ad, r_sm, hk]⟩⟩
          left_inv := fun ⟨a, ha⟩ => Subtype.ext (by
            obtain ⟨ha1, ha2⟩ := (qP_m a).mp ha
            refine r_ex fun x => ?_; cases x with
            | idem k =>
              by_cases hk : k = v1
              · subst hk; simp [mQI_i, mQI_a, rsq_b, r_ad, r_sm]
              · simp [rsq_b, r_ad, r_sm, hk, ha1 k hk]
            | arr k j hj =>
              by_cases hk : k = v1
              · subst hk; cases huniq_out j hj; simp [mQI_i, mQI_a, rsq_b, r_ad, r_sm]
              · simp [rsq_b, r_ad, r_sm, hk, ha2 k j hj hk])
          right_inv := fun φ => (qI_ei _ _).mpr
            ⟨by simp [mQI_i, rsq_b, r_ad, r_sm], fun i hi => by
              cases huniq_in i hi; simp [mQI_a, rsq_b, r_ad, r_sm]⟩
          map_add' := fun a1 a2 => (qI_ei _ _).mpr
            ⟨by rw [mQI_i, qI_af, mQI_i, mQI_i]; rfl,
             fun i hi => by
               cases huniq_in i hi
               rw [mQI_a, qI_af, mQI_a, mQI_a, if_pos rfl]; rfl⟩
          map_smul' := fun b a => (qI_ei _ _).mpr
            ⟨by change (mQI v0 ((b * a.1) (.arr v1 v0 h10)) _).1.fn _ =
                  (b • mQI v0 _ _).1.fn _
                rw [mQI_i, qI_sf, mk_a, rm_ar, rm_id, rsq_b, if_pos rfl, one_mul, sum_eq_single v1]
                · simp [h10, rm_ar, rsq_b]; ring
                · intro i _ hi1; by_cases h : wAj 2 1 i v0 = true <;> simp [h, hi1]
                · intro h; exact (h (mem_univ v1)).elim,
             fun i hi => by
                cases huniq_in i hi
                change (mQI v0 _ _).1.fn _ = (b • mQI v0 _ _).1.fn _
                rw [mQI_a, if_pos rfl, qI_sf, rs_am (wA_n 2 1) hi b,
                  map_smul, mQI_a, if_pos rfl, smul_eq_mul]; rfl⟩ }
      have hIM : Injective (of B M) :=
        re_i isoInj.toModuleIso.retract (qI_in K (wAj 2 1) v0)
      exact ⟨2, 1, by omega, le_rfl, of B M, le_rfl, le_rfl, hfin, hind,
        eq_no _ 0 (projective_iff_hasProjectiveDimensionLT_one.mp hPM)
          ⟨fun _ => hind.1, fun _ h => by omega⟩,
        eq_n1 _ 0 (injective_iff_hasInjectiveDimensionLT_one.mp hIM)
          ⟨fun _ => hind.1, fun _ h => by omega⟩⟩

/-! ### Transport of finite indecomposable modules and dimensions along a ring isomorphism -/

private lemma tr_re {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (X : ModuleCat.{u} S) [Module.Finite S X] (hind : Indecomposable X) : ∃ Y : ModuleCat.{u} R,
      Module.Finite R Y ∧ Indecomposable Y ∧ projectiveDimension Y = projectiveDimension X ∧
      injectiveDimension Y = injectiveDimension X ∧
      (∀ m, HasProjectiveDimensionLE Y m ↔ HasProjectiveDimensionLE X m) ∧
      (∀ m, HasInjectiveDimensionLE Y m ↔ HasInjectiveDimensionLE X m) := by
  let mR : Module R X := Module.compHom X e.toRingHom
  let Y : ModuleCat.{u} R := @of R _ X _ mR
  have inv1 : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  have inv2 : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let sl : @LinearEquiv R S _ _ e.toRingHom e.symm.toRingHom inv1 inv2 Y X _ _ mR _ :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin : Module.Finite R Y := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := X)
    refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
    have hx : x ∈ Submodule.span S (s : Set X) := by rw [hs]; trivial
    refine span_induction (p := fun z _ => z ∈ @Submodule.span R Y _ _ mR s)
      (fun _ hz => @subset_span R Y _ _ mR s _ hz)
      (@Submodule.zero_mem R Y _ _ mR _)
      (fun _ _ _ _ h1 h2 => @Submodule.add_mem R Y _ _ mR _ _ _ h1 h2)
      (fun a z _ hz => by
        obtain ⟨r, rfl⟩ := e.surjective a
        exact Submodule.smul_mem (@Submodule.span R Y _ _ mR s) r hz) hx
  have hindY : Indecomposable Y := by
    refine ⟨fun hz => hind.1 ?_, fun A B iso => ?_⟩
    · rw [IsZero.iff_id_eq_zero]
      ext x
      exact congr_hom (hz.eq_of_src (𝟙 _) 0) x
    · let mSA : Module S A := Module.compHom A e.symm.toRingHom
      let mSB : Module S B := Module.compHom B e.symm.toRingHom
      let AS : ModuleCat.{u} S := @of S _ A _ mSA
      let BS : ModuleCat.{u} S := @of S _ B _ mSB
      let toAB : X ⟶ AS ⊞ BS :=
        ofHom
          { toFun := fun x => (iso.hom ≫ biprod.fst).hom x
            map_add' := map_add (iso.hom ≫ biprod.fst).hom
            map_smul' := fun s x => by
              have := map_smul (iso.hom ≫ biprod.fst).hom (e.symm s) x
              change (iso.hom ≫ biprod.fst).hom (e (e.symm s) • x) = _ at this
              rwa [e.apply_symm_apply] at this } ≫ biprod.inl +
        ofHom
          { toFun := fun x => (iso.hom ≫ biprod.snd).hom x
            map_add' := map_add (iso.hom ≫ biprod.snd).hom
            map_smul' := fun s x => by
              have := map_smul (iso.hom ≫ biprod.snd).hom (e.symm s) x
              change (iso.hom ≫ biprod.snd).hom (e (e.symm s) • x) = _ at this
              rwa [e.apply_symm_apply] at this } ≫ biprod.inr
      let frAB : AS ⊞ BS ⟶ X :=
        biprod.desc
          (ofHom
            { toFun := fun a => (biprod.inl ≫ iso.inv).hom a
              map_add' := map_add (biprod.inl ≫ iso.inv).hom
              map_smul' := fun s a => by
                have h0 := map_smul (biprod.inl ≫ iso.inv).hom (e.symm s) a
                change (biprod.inl ≫ iso.inv).hom (s • a) = e (e.symm s) • _ at h0
                rwa [e.apply_symm_apply] at h0 })
          (ofHom
            { toFun := fun b => (biprod.inr ≫ iso.inv).hom b
              map_add' := map_add (biprod.inr ≫ iso.inv).hom
              map_smul' := fun s b => by
                have h0 := map_smul (biprod.inr ≫ iso.inv).hom (e.symm s) b
                change (biprod.inr ≫ iso.inv).hom (s • b) = e (e.symm s) • _ at h0
                rwa [e.apply_symm_apply] at h0 })
      have isoS : X ≅ AS ⊞ BS :=
        { hom := toAB
          inv := frAB
          hom_inv_id := by
            ext x
            simp only [toAB, frAB, add_comp, assoc, biprod.inl_desc, biprod.inr_desc]
            change ((iso.hom ≫ biprod.fst) ≫ (biprod.inl ≫ iso.inv) +
              (iso.hom ≫ biprod.snd) ≫ (biprod.inr ≫ iso.inv)).hom x = x
            have hid : (iso.hom ≫ biprod.fst) ≫ (biprod.inl ≫ iso.inv) +
                (iso.hom ≫ biprod.snd) ≫ (biprod.inr ≫ iso.inv) = 𝟙 Y := by
              calc (iso.hom ≫ biprod.fst) ≫ (biprod.inl ≫ iso.inv) +
                    (iso.hom ≫ biprod.snd) ≫ (biprod.inr ≫ iso.inv)
                  = iso.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ iso.inv := by
                      simp only [add_comp, comp_add, assoc]
                _ = 𝟙 Y := by rw [biprod.total, id_comp, iso.hom_inv_id]
            rw [hid]; rfl
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · have h1 : ∀ a : A,
                    (biprod.fst : A ⊞ B ⟶ A).hom (iso.hom.hom (iso.inv.hom
                      ((biprod.inl : A ⟶ A ⊞ B).hom a))) = a := fun a =>
                  congr_hom
                    (by rw [← assoc iso.inv, iso.inv_hom_id, id_comp, biprod.inl_fst] :
                      (biprod.inl : A ⟶ A ⊞ B) ≫ iso.inv ≫ iso.hom ≫ biprod.fst = 𝟙 A) a
                rw [← assoc biprod.inl, biprod.inl_desc, comp_id, biprod.inl_fst, assoc]
                dsimp only [toAB]; rw [add_comp, assoc, assoc, biprod.inl_fst,
                  biprod.inr_fst, comp_id, comp_zero, add_zero]
                exact hom_ext (LinearMap.ext fun a => h1 a)
              · have h1 : ∀ a : A,
                    (biprod.snd : A ⊞ B ⟶ B).hom (iso.hom.hom (iso.inv.hom
                      ((biprod.inl : A ⟶ A ⊞ B).hom a))) = 0 := fun a =>
                  congr_hom
                    (by rw [← assoc iso.inv, iso.inv_hom_id, id_comp, biprod.inl_snd] :
                      (biprod.inl : A ⟶ A ⊞ B) ≫ iso.inv ≫ iso.hom ≫ biprod.snd = 0) a
                rw [← assoc biprod.inl, biprod.inl_desc, comp_id, biprod.inl_snd, assoc]
                dsimp only [toAB]; rw [add_comp, assoc, assoc, biprod.inl_snd,
                  biprod.inr_snd, comp_id, comp_zero, zero_add]
                exact hom_ext (LinearMap.ext fun a => h1 a)
            · apply biprod.hom_ext
              · have h1 : ∀ b : B,
                    (biprod.fst : A ⊞ B ⟶ A).hom (iso.hom.hom (iso.inv.hom
                      ((biprod.inr : B ⟶ A ⊞ B).hom b))) = 0 := fun b =>
                  congr_hom
                    (by rw [← assoc iso.inv, iso.inv_hom_id, id_comp, biprod.inr_fst] :
                      (biprod.inr : B ⟶ A ⊞ B) ≫ iso.inv ≫ iso.hom ≫ biprod.fst = 0) b
                rw [← assoc biprod.inr, biprod.inr_desc, comp_id, biprod.inr_fst, assoc]
                dsimp only [toAB]; rw [add_comp, assoc, assoc, biprod.inl_fst,
                  biprod.inr_fst, comp_id, comp_zero, add_zero]
                exact hom_ext (LinearMap.ext fun b => h1 b)
              · have h1 : ∀ b : B,
                    (biprod.snd : A ⊞ B ⟶ B).hom (iso.hom.hom (iso.inv.hom
                      ((biprod.inr : B ⟶ A ⊞ B).hom b))) = b := fun b =>
                  congr_hom
                    (by rw [← assoc iso.inv, iso.inv_hom_id, id_comp, biprod.inr_snd] :
                      (biprod.inr : B ⟶ A ⊞ B) ≫ iso.inv ≫ iso.hom ≫ biprod.snd = 𝟙 B) b
                rw [← assoc biprod.inr, biprod.inr_desc, comp_id, biprod.inr_snd, assoc]
                dsimp only [toAB]; rw [add_comp, assoc, assoc, biprod.inl_snd,
                  biprod.inr_snd, comp_id, comp_zero, zero_add]
                exact hom_ext (LinearMap.ext fun b => h1 b) }
      rcases hind.2 AS BS isoS with hA | hB
      · left; rw [IsZero.iff_id_eq_zero]; ext a; exact congr_hom (hA.eq_of_src (𝟙 _) 0) a
      · right; rw [IsZero.iff_id_eq_zero]; ext b; exact congr_hom (hB.eq_of_src (𝟙 _) 0) b
  refine ⟨Y, hfin, hindY, ModuleCat.projectiveDimension_eq_of_semiLinearEquiv e sl,
    ModuleCat.injectiveDimension_eq_of_semiLinearEquiv e sl,
    fun m => ⟨fun _ => ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e sl m,
      fun _ => ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e.symm sl.symm m⟩,
    fun m => ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv e sl m⟩

/-! ## Layer 3: Finite acyclic disjoint-monomial quiver algebras of global dimension 2 -/

private def is_B {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => (a == b) && is_B s t

private lemma is_i {α : Type} [DecidableEq α] : ∀ (s t : List α), is_B s t = true ↔ s <+: t
  | [], _ => ⟨fun _ => List.nil_prefix, fun _ => rfl⟩
  | _ :: _, [] => by simp [is_B]
  | a :: s, b :: t => by
    simp only [is_B, and_eq_true, beq_iff_eq, is_i s t, List.cons_prefix_cons]

private def is_B1 {α : Type} [DecidableEq α] (pat : List α) : List α → Bool
  | [] => pat.isEmpty
  | b :: t => is_B pat (b :: t) || is_B1 pat t

private lemma is_i1 {α : Type} [DecidableEq α] (pat : List α) :
    ∀ l : List α, is_B1 pat l = true ↔ pat <:+: l
  | [] => by
    cases pat with
    | nil => exact ⟨fun _ => ⟨[], [], rfl⟩, fun _ => rfl⟩
    | cons _ _ => simp [is_B1]
  | b :: t => by
    simp only [is_B1, Bool.or_eq_true, is_i, is_i1 pat t]; refine ⟨?_, ?_⟩
    · rintro (⟨q, hq⟩ | ⟨p, q, hq⟩)
      · exact ⟨[], q, hq⟩
      · exact ⟨b :: p, q, by simp [hq]⟩
    · rintro ⟨p, q, hq⟩
      cases p with
      | nil => exact inl ⟨q, by simpa using hq⟩
      | cons _ p' =>
        simp only [List.cons_append, List.cons.injEq] at hq; exact inr ⟨p', q, hq.2⟩

private structure MSpc where
  nV : ℕ
  nA : ℕ
  src : Fin nA → Fin nV
  dst : Fin nA → Fin nV
  rk : Fin nV → ℕ
  rk_lt : ∀ a, rk (src a) < rk (dst a)
  bound : ℕ
  rk_le : ∀ v, rk v ≤ bound
  nR : ℕ
  relHead : Fin nR → Fin nA
  relTail : Fin nR → List (Fin nA)
  relTail_ne : ∀ r, relTail r ≠ []
  relDst : Fin nR → Fin nV
  rel_disj : ∀ r1 r2 a, a ∈ relHead r1 :: relTail r1 → a ∈ relHead r2 :: relTail r2 → r1 = r2

private def isCh (S : MSpc) : Fin S.nV → List (Fin S.nA) → Fin S.nV → Prop
  | u, [], v => u = v
  | u, a :: t, v => S.src a = u ∧ isCh S (S.dst a) t v

private def isCB (S : MSpc) : Fin S.nV → List (Fin S.nA) → Fin S.nV → Bool
  | u, [], v => u == v
  | u, a :: t, v => (S.src a == u) && isCB S (S.dst a) t v

private lemma iCB_i (S : MSpc) : ∀ u l v, isCB S u l v = true ↔ isCh S u l v
  | _, [], _ => beq_iff_eq
  | u, a :: t, v => by
    simp only [isCB, isCh, and_eq_true, beq_iff_eq, iCB_i S (S.dst a) t v]

private lemma is_de {S : MSpc} : ∀ {u l v1 v2}, isCh S u l v1 → isCh S u l v2 → v1 = v2
  | _, [], _, _, h1, h2 => h1.symm.trans h2
  | _, _ :: _, _, _, h1, h2 => is_de h1.2 h2.2

private lemma ch_ap {S : MSpc} :
    ∀ {u l1 l2 w}, isCh S u (l1 ++ l2) w ↔ ∃ v, isCh S u l1 v ∧ isCh S v l2 w
  | u, [], _, _ => ⟨fun h => ⟨u, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | _, _ :: t, _, _ => by
    simp only [List.cons_append, isCh, ch_ap (l1 := t)]
    exact ⟨fun ⟨ha, v, h1, h2⟩ => ⟨v, ⟨ha, h1⟩, h2⟩,
      fun ⟨v, ⟨ha, h1⟩, h2⟩ => ⟨ha, v, h1, h2⟩⟩

private lemma ch_rk {S : MSpc} : ∀ {u l v}, isCh S u l v → S.rk u + l.length ≤ S.rk v
  | _, [], _, h => by subst h; simp
  | _, a :: _, _, ⟨ha, ht⟩ => by
    have h1 := S.rk_lt a; have h2 := ch_rk ht
    subst ha; simp only [length_cons]; omega

private lemma is_mr {S : MSpc} :
    ∀ {u l v a}, isCh S u l v → a ∈ l → S.rk u ≤ S.rk (S.src a) ∧ S.rk (S.dst a) ≤ S.rk v
  | _, [], _, _, _, hm => by cases hm
  | _, b :: _, _, _, ⟨hb, ht⟩, hm => by
    subst hb
    rcases mem_cons.mp hm with rfl | hmt
    · exact ⟨le_rfl, (Nat.le_add_right _ _).trans (ch_rk ht)⟩
    · obtain ⟨h1, h2⟩ := is_mr ht hmt
      have hlt := S.rk_lt b
      exact ⟨by omega, h2⟩

private structure MSWF (S : MSpc) : Prop where
  tail_chain : ∀ r : Fin S.nR, isCh S (S.dst (S.relHead r)) (S.relTail r) (S.relDst r)

private def mRl (S : MSpc) (r : Fin S.nR) : List (Fin S.nA) :=
  S.relHead r :: S.relTail r

private def isVB (S : MSpc) (l : List (Fin S.nA)) : Bool :=
  (List.finRange S.nR).all fun r => !is_B1 (mRl S r) l

private def isVl (S : MSpc) (l : List (Fin S.nA)) : Prop :=
  ∀ r : Fin S.nR, ¬ mRl S r <:+: l

private lemma iVB_i (S : MSpc) (l : List (Fin S.nA)) : isVB S l = true ↔ isVl S l := by
  simp only [isVB, List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
    eq_false_iff, ne_eq, is_i1, true_implies, isVl]

private instance instDecIsValid {S : MSpc} (l : List (Fin S.nA)) : Decidable (isVl S l) :=
  decidable_of_iff (isVB S l = true) (iVB_i S l)

private lemma vl_nl (S : MSpc) : isVl S [] :=
  fun _ ⟨p, _, h⟩ => by cases p <;> simp [mRl] at h

private lemma vl_sg (S : MSpc) (a : Fin S.nA) : isVl S [a] := by
  intro r ⟨_, _, h⟩
  have hlen := congrArg List.length h
  simp only [length_append, mRl, length_cons, length_nil] at hlen
  have hne : 0 < (S.relTail r).length := List.length_pos_iff.mpr (S.relTail_ne r)
  omega

private lemma vl_in {S : MSpc} {l1 l2 : List (Fin S.nA)}
    (hi : l1 <:+: l2) (hv : isVl S l2) : isVl S l1 :=
  fun r hr => hv r (hr.trans hi)

private lemma is_t {S : MSpc} {l : List (Fin S.nA)} (hv : isVl S l) (k : ℕ) : isVl S (l.take k) :=
  vl_in ⟨[], l.drop k, take_append_drop k l⟩ hv

private lemma is_d {S : MSpc} {l : List (Fin S.nA)} (hv : isVl S l) (k : ℕ) : isVl S (l.drop k) :=
  vl_in ⟨l.take k, [], by simp [take_append_drop]⟩ hv

private lemma no_ic {S : MSpc} (a : Fin S.nA) {p : List (Fin S.nA)} (hp : isVl S p) :
    ¬ isVl S (a :: p) ↔ ∃ r : Fin S.nR, S.relHead r = a ∧ S.relTail r <+: p := by
  refine ⟨fun hn => ?_, fun ⟨r, hr, ⟨suf, hs⟩⟩ hv => hv r ⟨[], suf, by subst hr hs; rfl⟩⟩
  have hex : ∃ r, mRl S r <:+: a :: p :=
    Classical.byContradiction fun hall => hn fun r hr => hall ⟨r, hr⟩
  obtain ⟨r, pre, suf, h⟩ := hex
  cases pre with
  | nil =>
    simp only [List.nil_append, mRl, List.cons_append, List.cons.injEq] at h
    exact ⟨r, h.1, ⟨suf, h.2⟩⟩
  | cons _ pre' =>
    simp only [List.cons_append, List.cons.injEq] at h; exact (hp r ⟨pre', suf, h.2⟩).elim

private lemma re_i1 {S : MSpc} {r1 r2 : Fin S.nR} (h : S.relHead r1 = S.relHead r2) : r1 = r2 :=
  S.rel_disj r1 r2 (S.relHead r1) (mem_cons_self ..) (h ▸ mem_cons_self ..)

private lemma is_ra {S : MSpc} (hwf : MSWF S) (r : Fin S.nR)
    {q : List (Fin S.nA)} {w : Fin S.nV} (hcq : isCh S (S.relDst r) q w) (hvq : isVl S q) :
    isVl S (S.relTail r ++ q) := by
  intro r' ⟨pre, suf, heq⟩
  have hfull : isCh S (S.dst (S.relHead r)) (S.relTail r ++ q) w :=
    ch_ap.mpr ⟨S.relDst r, hwf.tail_chain r, hcq⟩
  by_cases hlen : (S.relTail r).length ≤ pre.length
  · have hdrop := congrArg (List.drop (S.relTail r).length) heq
    rw [List.drop_append_of_le_length le_rfl, drop_length, List.nil_append,
      append_assoc, List.drop_append_of_le_length hlen, ← append_assoc] at hdrop
    exact hvq r' ⟨pre.drop (S.relTail r).length, suf, hdrop⟩
  · have hlt : pre.length < (S.relTail r).length := by omega
    have hget1 : (pre ++ (mRl S r' ++ suf))[pre.length]'(by simp [mRl]) =
        S.relHead r' := by
      rw [List.getElem_append_right le_rfl]; simp [mRl]
    have hget2 : (S.relTail r ++ q)[pre.length]'(by simp; omega) =
        (S.relTail r)[pre.length]'hlt := List.getElem_append_left hlt
    have heq' : pre ++ (mRl S r' ++ suf) = S.relTail r ++ q := by
      simpa only [append_assoc] using heq
    have hmem : S.relHead r' ∈ S.relTail r := by
      have heq_el : (S.relTail r)[pre.length]'hlt = S.relHead r' := by
        rw [← hget2, ← hget1]; congr 1; exact heq'.symm
      rw [← heq_el]; exact List.getElem_mem hlt
    have hrr : r' = r := S.rel_disj r' r (S.relHead r') (mem_cons_self ..)
      (List.mem_cons_of_mem _ hmem)
    subst hrr
    have hin : S.relHead r' ∈ S.relTail r' ++ q := List.mem_append_left q hmem
    have hrk := (is_mr hfull hin).1
    have hlt2 := S.rk_lt (S.relHead r')
    omega

private structure VPt (S : MSpc) : Type where
  src : Fin S.nV
  dst : Fin S.nV
  arrs : List (Fin S.nA)
  chain : isCh S src arrs dst
  valid : isVl S arrs

private lemma vp_ex {S : MSpc} {p q : VPt S}
    (hs : p.src = q.src) (ha : p.arrs = q.arrs) : p = q := by
  rcases p with ⟨s1, _, a1, c1, _⟩; rcases q with ⟨s2, _, a2, c2, _⟩
  dsimp only at hs ha; subst hs ha; cases is_de c1 c2; rfl

private instance instDecEqVPath {S : MSpc} : DecidableEq (VPt S) := fun p q =>
  if h : p.src = q.src ∧ p.arrs = q.arrs then isTrue (vp_ex h.1 h.2)
  else isFalse fun hc => h ⟨congrArg VPt.src hc, congrArg VPt.arrs hc⟩

private def lLE (nA : ℕ) : ℕ → List (List (Fin nA))
  | 0 => [[]]
  | m + 1 => [] :: (List.finRange nA).flatMap fun a => (lLE nA m).map (a :: ·)

private lemma me_l {nA : ℕ} : ∀ {m : ℕ} {l : List (Fin nA)}, l ∈ lLE nA m ↔ l.length ≤ m
  | 0, [] => by simp [lLE]
  | 0, _ :: _ => by simp [lLE]
  | _ + 1, [] => by simp [lLE]
  | _ + 1, a :: t => by
    simp only [lLE, mem_cons, reduceCtorEq, false_or, List.mem_flatMap,
      List.mem_finRange, mem_map, true_and, length_cons, Nat.add_le_add_iff_right]
    exact ⟨fun ⟨_, _, ht', hbt⟩ => by cases hbt; exact me_l.mp ht',
      fun ht => ⟨a, t, me_l.mpr ht, rfl⟩⟩

private instance instFintypeVPath {S : MSpc} : Fintype (VPt S) := by
  let all : List (VPt S) :=
    (List.finRange S.nV).flatMap fun u =>
      (List.finRange S.nV).flatMap fun v =>
        (lLE S.nA S.bound).filterMap fun l =>
          if h : isCB S u l v = true ∧ isVB S l = true then
            some ⟨u, v, l, (iCB_i S u l v).mp h.1, (iVB_i S l).mp h.2⟩
          else none
  refine ⟨all.toFinset, fun p => List.mem_toFinset.mpr ?_⟩
  simp only [all, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  have hlen : p.arrs.length ≤ S.bound := by
    have := ch_rk p.chain; have := S.rk_le p.dst; omega
  exact ⟨p.src, p.dst, p.arrs, me_l.mpr hlen,
    dif_pos ⟨(iCB_i S _ _ _).mpr p.chain, (iVB_i S _).mpr p.valid⟩⟩

private def vId {S : MSpc} (u : Fin S.nV) : VPt S := ⟨u, u, [], rfl, vl_nl S⟩

private def vAr {S : MSpc} (a : Fin S.nA) : VPt S :=
  ⟨S.src a, S.dst a, [a], ⟨rfl, rfl⟩, vl_sg S a⟩

private def vAp {S : MSpc} (p q : VPt S) (hd : p.dst = q.src)
    (hv : isVl S (p.arrs ++ q.arrs)) : VPt S :=
  ⟨p.src, q.dst, p.arrs ++ q.arrs, ch_ap.mpr ⟨p.dst, p.chain, hd ▸ q.chain⟩, hv⟩

private def cMid {S : MSpc} : Fin S.nV → List (Fin S.nA) → ℕ → Fin S.nV
  | u, [], _ => u
  | u, _ :: _, 0 => u
  | _, a :: t, k + 1 => cMid (S.dst a) t k

private lemma is_td {S : MSpc} : ∀ {u l v}, isCh S u l v → ∀ k : ℕ,
      isCh S u (l.take k) (cMid u l k) ∧ isCh S (cMid u l k) (l.drop k) v
  | _, [], _, h, _ => by simp only [List.take_nil, List.drop_nil, cMid]; exact ⟨rfl, h⟩
  | _, _ :: _, _, hc, 0 => ⟨rfl, hc⟩
  | _, _ :: _, _, ⟨ha, ht⟩, k + 1 =>
    let ⟨h1, h2⟩ := is_td ht k; ⟨⟨ha, h1⟩, h2⟩

private def vTk {S : MSpc} (w : VPt S) (k : ℕ) : VPt S :=
  ⟨w.src, cMid w.src w.arrs k, w.arrs.take k, (is_td w.chain k).1, is_t w.valid k⟩

private def vDp {S : MSpc} (w : VPt S) (k : ℕ) : VPt S :=
  ⟨cMid w.src w.arrs k, w.dst, w.arrs.drop k, (is_td w.chain k).2, is_d w.valid k⟩

private lemma vp_a {S : MSpc} (p q : VPt S) (hd : p.dst = q.src) (hv : isVl S (p.arrs ++ q.arrs)) :
    vTk (vAp p q hd hv) p.arrs.length = p :=
  vp_ex rfl (List.take_left' rfl)

private lemma vp_a1 {S : MSpc} (p q : VPt S) (hd : p.dst = q.src)
    (hv : isVl S (p.arrs ++ q.arrs)) : vDp (vAp p q hd hv) p.arrs.length = q :=
  vp_ex ((congrArg VPt.dst (vp_a p q hd hv)).trans hd) (List.drop_left' rfl)

private structure MAlg (K : Type u) (S : MSpc) : Type u where
  fn : VPt S → K

private lemma m_ex {K : Type u} {S : MSpc} {a b : MAlg K S}
    (h : ∀ p, a.fn p = b.fn p) : a = b := by
  cases a; cases b; exact congrArg MAlg.mk (funext h)

private def mMl {K : Type u} [Field K] {S : MSpc} (a b : MAlg K S) : MAlg K S :=
  ⟨fun w => ∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * b.fn (vTk w k.1)⟩

private def mOn {K : Type u} [Field K] {S : MSpc} : MAlg K S :=
  ⟨fun w => if w.arrs.isEmpty then 1 else 0⟩

private lemma mo_a {K : Type u} [Field K] {S : MSpc} (a b c : MAlg K S) :
    mMl (mMl a b) c = mMl a (mMl b c) := by
  refine m_ex fun w => ?_
  let L := w.arrs.length
  let T := { pr : Fin (L + 1) × Fin (L + 1) // pr.1.1 ≤ pr.2.1 }
  have hL : (mMl (mMl a b) c).fn w =
      ∑ t : T, a.fn (vDp w t.1.2.1) * b.fn (vTk (vDp w t.1.1.1) (t.1.2.1 - t.1.1.1)) *
        c.fn (vTk w t.1.1.1) := by
    dsimp only [mMl]; simp_rw [Finset.sum_mul]
    rw [← (Fintype.sum_sigma (f := fun p : Σ i : Fin (L + 1), Fin ((vDp w i.1).arrs.length + 1) =>
      a.fn (vDp (vDp w p.1.1) p.2.1) * b.fn (vTk (vDp w p.1.1) p.2.1) *
        c.fn (vTk w p.1.1)))]
    refine Finset.sum_bij (fun ⟨i, j⟩ _ =>
      ⟨(i, ⟨i.1 + j.1, by
        have hi : i.1 < w.arrs.length + 1 := i.2
        have hj : j.1 < w.arrs.length - i.1 + 1 := by
          simpa only [vDp, length_drop] using j.2
        change i.1 + j.1 < w.arrs.length + 1; omega⟩),
        Nat.le_add_right _ _⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      have h1 : i1 = i2 := congrArg (fun z : T => z.1.1) h; subst h1
      have h2 : i1.1 + j1.1 = i1.1 + j2.1 := congrArg (fun z : T => z.1.2.1) h
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel h2)))
    · rintro ⟨⟨i, m⟩, him⟩ _
      have := i.2; have := m.2
      have hi' : i.1 < w.arrs.length + 1 := i.2
      have hm' : m.1 < w.arrs.length + 1 := m.2
      have him' : i.1 ≤ m.1 := him
      refine ⟨⟨i, ⟨m.1 - i.1, by
        have hlt : m.1 - i.1 < w.arrs.length - i.1 + 1 := by omega
        simpa only [vDp, length_drop] using hlt⟩⟩,
        mem_univ _, Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only; omega)))⟩
    · rintro ⟨i, j⟩ _; dsimp only
      have htk : vTk w (i.1 + j.1) =
          ⟨w.src, (vTk (vDp w i.1) j.1).dst, w.arrs.take (i.1 + j.1),
            by rw [List.take_add]; exact ch_ap.mpr
                ⟨_, (vTk w i.1).chain, (vTk (vDp w i.1) j.1).chain⟩,
            is_t w.valid _⟩ := vp_ex rfl rfl
      have hd : vDp (vDp w i.1) j.1 = vDp w (i.1 + j.1) :=
        vp_ex (congrArg VPt.dst htk).symm (List.drop_drop ..)
      rw [hd, Nat.add_sub_cancel_left]
  have hR : (mMl a (mMl b c)).fn w =
      ∑ t : T, a.fn (vDp w t.1.2.1) * b.fn (vTk (vDp w t.1.1.1) (t.1.2.1 - t.1.1.1)) *
        c.fn (vTk w t.1.1.1) := by
    dsimp only [mMl]; simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [← (Fintype.sum_sigma (f := fun p : Σ m : Fin (L + 1), Fin ((vTk w m.1).arrs.length + 1) =>
      a.fn (vDp w p.1.1) * b.fn (vDp (vTk w p.1.1) p.2.1) *
        c.fn (vTk (vTk w p.1.1) p.2.1)))]
    refine Finset.sum_bij (fun ⟨m, i⟩ _ =>
      ⟨(⟨i.1, by
        have hml : m.1 ≤ w.arrs.length := Nat.lt_succ_iff.mp m.2
        have hi' : i.1 < m.1 + 1 := by
          simpa only [vTk, length_take, Nat.min_eq_left hml] using i.2
        change i.1 < w.arrs.length + 1; omega⟩, m),
       by have hml : m.1 ≤ w.arrs.length := Nat.lt_succ_iff.mp m.2
          have hi' : i.1 < m.1 + 1 := by
            simpa only [vTk, length_take, Nat.min_eq_left hml] using i.2
          exact Nat.lt_succ_iff.mp hi'⟩)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨m1, i1⟩ _ ⟨m2, i2⟩ _ h
      have h2 : m1 = m2 := congrArg (fun z : T => z.1.2) h; subst h2
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun z : T => z.1.1.1) h)))
    · rintro ⟨⟨i, m⟩, him⟩ _
      have hml : m.1 ≤ w.arrs.length := Nat.lt_succ_iff.mp m.2
      have him' : i.1 < m.1 + 1 := Nat.lt_succ_of_le him
      exact ⟨⟨m, ⟨i.1, by
        simpa only [vTk, length_take, Nat.min_eq_left hml] using him'⟩⟩,
        mem_univ _,
        Subtype.ext (Prod.ext rfl rfl)⟩
    · rintro ⟨m, i⟩ _
      have hml : m.1 ≤ L := by have := m.2; omega
      have hi' : i.1 < min m.1 L + 1 := by simpa only [vTk, length_take] using i.2
      have him : i.1 ≤ m.1 := by rw [Nat.min_eq_left hml] at hi'; omega
      dsimp only
      have ht : vTk (vTk w m.1) i.1 = vTk w i.1 :=
        vp_ex rfl (by dsimp only [vTk]; rw [List.take_take, Nat.min_eq_left him])
      have hmd : vDp (vTk w m.1) i.1 = vTk (vDp w i.1) (m.1 - i.1) :=
        vp_ex (congrArg VPt.dst ht) List.drop_take
      rw [ht, hmd]
  exact hL.trans hR.symm

private instance instRingMonAlg {K : Type u} [Field K] {S : MSpc} : Ring (MAlg K S) where
  add a b := ⟨fun p => a.fn p + b.fn p⟩
  add_assoc _ _ _ := m_ex fun _ => add_assoc _ _ _
  zero := ⟨fun _ => 0⟩
  zero_add _ := m_ex fun _ => zero_add _
  add_zero _ := m_ex fun _ => add_zero _
  nsmul m a := ⟨fun p => m • a.fn p⟩
  nsmul_zero a := m_ex fun p => zero_nsmul (a.fn p)
  nsmul_succ m a := m_ex fun p => succ_nsmul (a.fn p) m
  neg a := ⟨fun p => -a.fn p⟩
  sub a b := ⟨fun p => a.fn p - b.fn p⟩
  sub_eq_add_neg _ _ := m_ex fun _ => sub_eq_add_neg _ _
  zsmul m a := ⟨fun p => m • a.fn p⟩
  zsmul_zero' a := m_ex fun p => SubNegMonoid.zsmul_zero' (a.fn p)
  zsmul_succ' m a := m_ex fun p => SubNegMonoid.zsmul_succ' m (a.fn p)
  zsmul_neg' m a := m_ex fun p => SubNegMonoid.zsmul_neg' m (a.fn p)
  neg_add_cancel _ := m_ex fun _ => neg_add_cancel _
  add_comm _ _ := m_ex fun _ => add_comm _ _
  mul := mMl
  one := mOn
  one_mul a := m_ex fun w => by
    change ∑ k : Fin (w.arrs.length + 1), mOn.fn (vDp w k.1) * a.fn (vTk w k.1) = a.fn w
    rw [sum_eq_single (Fin.last w.arrs.length)]
    · have ht : vTk w w.arrs.length = w := vp_ex rfl take_length
      simp [mOn, vDp, Fin.last, ht]
    · intro k _ hk
      have hne' : k.1 ≠ w.arrs.length := fun hc => hk (Fin.ext (by simp [hc]))
      have hlt : k.1 < w.arrs.length := by have := k.2; omega
      have hne : (w.arrs.drop k.1).isEmpty = false := by
        rw [eq_false_iff, ne_eq, List.isEmpty_iff, List.drop_eq_nil_iff]; omega
      dsimp only [mOn, vDp]; rw [if_neg (by simp [hne]), zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  mul_one a := m_ex fun w => by
    change ∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * mOn.fn (vTk w k.1) = a.fn w
    rw [sum_eq_single 0]
    · simp only [val_zero]
      have hcm : cMid w.src w.arrs 0 = w.src := by cases w.arrs <;> rfl
      have hd : vDp w 0 = w := vp_ex hcm drop_zero
      dsimp only [mOn, vTk]; rw [hd]; simp
    · intro k _ hk
      have hpos : 0 < k.1 := Nat.pos_of_ne_zero fun hc => hk (Fin.ext hc)
      have hlt : 0 < w.arrs.length := by have := k.2; omega
      have hne : (w.arrs.take k.1).isEmpty = false := by
        rw [eq_false_iff, ne_eq, List.isEmpty_iff, List.take_eq_nil_iff, not_or]
        exact ⟨by omega, List.ne_nil_of_length_pos hlt⟩
      dsimp only [mOn, vTk]; rw [if_neg (by simp [hne]), mul_zero]
    · intro h; exact (h (mem_univ _)).elim
  zero_mul a := m_ex fun w => by
    change ∑ k : Fin (w.arrs.length + 1), (0 : K) * a.fn (vTk w k.1) = 0; simp
  mul_zero a := m_ex fun w => by
    change ∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * (0 : K) = 0; simp
  mul_assoc := mo_a
  left_distrib a b c := m_ex fun w => by
    change (∑ k : Fin (w.arrs.length + 1),
        a.fn (vDp w k.1) * (b.fn (vTk w k.1) + c.fn (vTk w k.1))) =
      (∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * b.fn (vTk w k.1)) +
      (∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * c.fn (vTk w k.1))
    simp_rw [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := m_ex fun w => by
    change (∑ k : Fin (w.arrs.length + 1),
        (a.fn (vDp w k.1) + b.fn (vDp w k.1)) * c.fn (vTk w k.1)) =
      (∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * c.fn (vTk w k.1)) +
      (∑ k : Fin (w.arrs.length + 1), b.fn (vDp w k.1) * c.fn (vTk w k.1))
    simp_rw [add_mul, Finset.sum_add_distrib]
  natCast m := ⟨fun w => (m : K) * mOn.fn w⟩
  natCast_zero := m_ex fun w => by change ((0 : ℕ) : K) * mOn.fn w = 0; simp
  natCast_succ m := m_ex fun w => by
    change ((m + 1 : ℕ) : K) * mOn.fn w = (m : K) * mOn.fn w + mOn.fn w; simp [add_mul]
  intCast m := ⟨fun w => (m : K) * mOn.fn w⟩
  intCast_ofNat m := m_ex fun w => by
    change ((m : ℤ) : K) * mOn.fn w = (m : K) * mOn.fn w; simp
  intCast_negSucc m := m_ex fun w => by
    change (Int.negSucc m : K) * mOn.fn w = -(((m + 1 : ℕ) : K) * mOn.fn w)
    rw [Int.cast_negSucc, neg_mul]

private instance {K : Type u} [Field K] {S : MSpc} : Module K (MAlg K S) where
  smul c a := ⟨fun p => c * a.fn p⟩
  one_smul _ := m_ex fun _ => one_mul _
  mul_smul _ _ _ := m_ex fun _ => mul_assoc _ _ _
  smul_zero _ := m_ex fun _ => mul_zero _
  smul_add _ _ _ := m_ex fun _ => mul_add _ _ _
  add_smul _ _ _ := m_ex fun _ => add_mul _ _ _
  zero_smul _ := m_ex fun _ => zero_mul _

private instance instAlgebraMonAlg {K : Type u} [Field K] {S : MSpc} : Algebra K (MAlg K S) :=
  Algebra.ofModule
    (fun c a b => m_ex fun w => by
      change (∑ k : Fin (w.arrs.length + 1), (c * a.fn (vDp w k.1)) * b.fn (vTk w k.1)) =
        c * ∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * b.fn (vTk w k.1)
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _)
    (fun c a b => m_ex fun w => by
      change (∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * (c * b.fn (vTk w k.1))) =
        c * ∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * b.fn (vTk w k.1)
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring)

private def mo_v (K : Type u) [Field K] (S : MSpc) : MAlg K S ≃ₗ[K] (VPt S → K) where
  toFun a := a.fn
  invFun f := ⟨f⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance {K : Type u} [Field K] {S : MSpc} : FiniteDimensional K (MAlg K S) :=
  Module.Finite.equiv (mo_v K S).symm

private def mBs {K : Type u} [Field K] {S : MSpc} (p : VPt S) : MAlg K S :=
  ⟨fun q => if q = p then 1 else 0⟩

private lemma mb_f {K : Type u} [Field K] {S : MSpc} (p q : VPt S) :
    (mBs (K := K) p).fn q = if q = p then 1 else 0 := rfl
private lemma m_ad {K : Type u} [Field K] {S : MSpc} (a b : MAlg K S) (p : VPt S) :
    (a + b).fn p = a.fn p + b.fn p := rfl
private lemma mo_s {K : Type u} [Field K] {S : MSpc} (a b : MAlg K S) (p : VPt S) :
    (a - b).fn p = a.fn p - b.fn p := rfl
private lemma m_sm {K : Type u} [Field K] {S : MSpc} (c : K) (a : MAlg K S)
    (p : VPt S) : (c • a).fn p = c * a.fn p := rfl
private lemma m_zr {K : Type u} [Field K] {S : MSpc} (p : VPt S) : (0 : MAlg K S).fn p = 0 := rfl
private lemma m_on {K : Type u} [Field K] {S : MSpc} (p : VPt S) :
    (1 : MAlg K S).fn p = if p.arrs.isEmpty then 1 else 0 := rfl
private lemma m_ml {K : Type u} [Field K] {S : MSpc} (a b : MAlg K S) (w : VPt S) :
    (a * b).fn w = ∑ k : Fin (w.arrs.length + 1), a.fn (vDp w k.1) * b.fn (vTk w k.1) := rfl

private lemma m_su {K : Type u} [Field K] {S : MSpc} {ι : Type*} (s : Finset ι)
    (f : ι → MAlg K S) (p : VPt S) : (∑ i ∈ s, f i).fn p = ∑ i ∈ s, (f i).fn p := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, m_ad, ih]

private lemma mBmB {K : Type u} [Field K] {S : MSpc} (q p : VPt S) : mBs (K := K) q * mBs p =
      if h : p.dst = q.src ∧ isVl S (p.arrs ++ q.arrs) then
        mBs (vAp p q h.1 h.2)
      else 0 := by
  refine m_ex fun w => ?_
  rw [m_ml]
  by_cases h : p.dst = q.src ∧ isVl S (p.arrs ++ q.arrs)
  · rw [dif_pos h, mb_f]
    by_cases hw : w = vAp p q h.1 h.2
    · subst hw; rw [if_pos rfl]
      let k0 : Fin ((vAp p q h.1 h.2).arrs.length + 1) :=
        ⟨p.arrs.length, by change p.arrs.length < (p.arrs ++ q.arrs).length + 1; simp⟩
      rw [sum_eq_single k0]
      · simp [k0, mb_f, vp_a, vp_a1]
      · intro k _ hk
        have hkne : k.1 ≠ p.arrs.length := Fin.val_ne_of_ne hk
        have hnt : vTk (vAp p q h.1 h.2) k.1 ≠ p := fun hc => by
          have hl := congrArg (fun z => z.arrs.length) hc
          have hk2 := k.2; simp only [vTk, vAp, length_take, length_append] at hl hk2; omega
        simp [mb_f, hnt]
      · intro hc; exact (hc (mem_univ k0)).elim
    · rw [if_neg hw]
      refine sum_eq_zero fun k _ => ?_
      simp only [mb_f]
      by_cases h1 : vDp w k.1 = q
      · by_cases h2 : vTk w k.1 = p
        · exfalso; apply hw
          refine vp_ex (by have := congrArg VPt.src h2; exact this) ?_
          rw [← take_append_drop k.1 w.arrs]
          exact congr_arg₂ List.append (congrArg VPt.arrs h2) (congrArg VPt.arrs h1)
        · simp [h2]
      · simp [h1]
  · rw [dif_neg h, m_zr]
    refine sum_eq_zero fun k _ => ?_
    simp only [mb_f]
    by_cases h1 : vDp w k.1 = q
    · by_cases h2 : vTk w k.1 = p
      · exfalso; apply h
        have hd : p.dst = q.src := (congrArg VPt.dst h2).symm.trans (congrArg VPt.src h1)
        have ha : p.arrs ++ q.arrs = w.arrs :=
          (congr_arg₂ List.append (congrArg VPt.arrs h2).symm
            (congrArg VPt.arrs h1).symm).trans (take_append_drop k.1 w.arrs)
        exact ⟨hd, ha ▸ w.valid⟩
      · simp [h2]
    · simp [h1]

private lemma mm_id {K : Type u} [Field K] {S : MSpc} (a : MAlg K S) (u : Fin S.nV)
    (w : VPt S) : (a * mBs (vId u)).fn w = if w.src = u then a.fn w else 0 := by
  rw [m_ml, sum_eq_single 0]
  · simp only [val_zero]
    have hcm : cMid w.src w.arrs 0 = w.src := by cases w.arrs <;> rfl
    have hd : vDp w 0 = w := vp_ex hcm drop_zero
    have ht0 : (vTk w 0).src = w.src := rfl
    rw [hd, mb_f]
    by_cases hu : w.src = u
    · have hte : vTk w 0 = vId u := vp_ex (ht0.trans hu) rfl
      rw [if_pos hte, if_pos hu, mul_one]
    · rw [if_neg (fun hc => hu (ht0.symm.trans (congrArg VPt.src hc))), if_neg hu, mul_zero]
  · intro k _ hk
    have hpos : 0 < k.1 := Nat.pos_of_ne_zero fun hc => hk (Fin.ext hc)
    have hlt : 0 < w.arrs.length := by have := k.2; omega
    have ht : vTk w k.1 ≠ vId u := fun hc => by
      have hl := congrArg (fun z => z.arrs.length) hc
      simp only [vTk, vId, length_take, length_nil] at hl; omega
    simp [mb_f, ht]
  · intro hc; exact (hc (mem_univ 0)).elim

private lemma mi_ml {K : Type u} [Field K] {S : MSpc} (v : Fin S.nV) (a : MAlg K S)
    (w : VPt S) : (mBs (vId v) * a).fn w = if w.dst = v then a.fn w else 0 := by
  rw [m_ml, sum_eq_single (Fin.last w.arrs.length)]
  · have ht : vTk w w.arrs.length = w := vp_ex rfl take_length
    have hmid : cMid w.src w.arrs w.arrs.length = w.dst := congrArg VPt.dst ht
    simp only [val_last, ht, mb_f]
    by_cases hv : w.dst = v
    · rw [if_pos (vp_ex (hmid.trans hv) drop_length), if_pos hv, one_mul]
    · rw [if_neg (fun hc => hv (congrArg VPt.dst hc)), if_neg hv, zero_mul]
  · intro k _ hk
    have hne' : k.1 ≠ w.arrs.length := fun hc => hk (Fin.ext (by simp [hc]))
    have hlt : k.1 < w.arrs.length := by have := k.2; omega
    have hd : vDp w k.1 ≠ vId v := fun hc => by
      have hl := congrArg (fun z => z.arrs.length) hc
      simp only [vDp, vId, length_drop, length_nil] at hl; omega
    simp [mb_f, hd]
  · intro hc; exact (hc (mem_univ _)).elim

private def mPj (K : Type u) [Field K] (S : MSpc) (u : Fin S.nV) :
    Submodule (MAlg K S) (MAlg K S) where
  carrier := { a | ∀ p : VPt S, p.src ≠ u → a.fn p = 0 }
  add_mem' ha hb p hp := by rw [m_ad, ha p hp, hb p hp, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' b {a} ha w hw := by
    change (b * a).fn w = 0; rw [m_ml]
    exact sum_eq_zero fun k _ => by rw [ha (vTk w k.1) hw, mul_zero]

private lemma mP_mi {K : Type u} [Field K] {S : MSpc} {u : Fin S.nV}
    (a : mPj K S u) : a.1 * mBs (vId u) = a.1 :=
  m_ex fun w => by
    rw [mm_id]; by_cases hw : w.src = u <;> simp [hw, a.2 w]

private lemma mP_pf (K : Type u) [Field K] (S : MSpc) (u : Fin S.nV) :
    Projective (of (MAlg K S) (mPj K S u)) ∧ Module.Finite (MAlg K S) (mPj K S u) := by
  let r : MAlg K S →ₗ[MAlg K S] mPj K S u :=
    { toFun := fun a => ⟨a * mBs (vId u), fun p hp => by rw [mm_id, if_neg hp]⟩
      map_add' := fun a b => Subtype.ext (add_mul a b _)
      map_smul' := fun b a => Subtype.ext (mul_assoc b a _) }
  have hret : Retract (of (MAlg K S) (mPj K S u))
      (of (MAlg K S) (MAlg K S)) :=
    { i := ofHom (mPj K S u).subtype
      r := ofHom r
      retract := by ext a; exact mP_mi a }
  have _ : Module.Projective (MAlg K S) (MAlg K S) :=
    Module.Projective.of_basis (Module.Basis.singleton Unit (MAlg K S))
  exact ⟨re_p hret inferInstance, (fn_sb K (MAlg K S) (of (MAlg K S) (MAlg K S)) _).1⟩

private def mPE (K : Type u) [Field K] {S : MSpc} (u : Fin S.nV) : mPj K S u :=
  ⟨mBs (vId u), fun p hp => by rw [mb_f, if_neg (fun hc => hp (congrArg VPt.src hc))]⟩

private def hPt (K : Type u) [Field K] {S : MSpc} (f : VPt S) : of (MAlg K S) (mPj K S f.dst) ⟶
      of (MAlg K S) (mPj K S f.src) :=
  ofHom
    { toFun := fun a => ⟨a.1 * mBs f, fun w hw => by
        rw [m_ml]; refine sum_eq_zero fun k _ => ?_
        by_cases h : vTk w k.1 = f
        · exact (hw (by have := congrArg VPt.src h; exact this)).elim
        · simp [mb_f, h]⟩
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 _)
      map_smul' := fun b a => Subtype.ext (mul_assoc b a.1 _) }

private def hpo (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV} (f : VPt S)
    (hu : f.src = u) (hv : f.dst = v) : of (MAlg K S) (mPj K S v) ⟶ of (MAlg K S) (mPj K S u) :=
  hu ▸ hv ▸ hPt K f

private lemma hp_id (K : Type u) [Field K] {S : MSpc} (u : Fin S.nV) :
    hPt K (vId u) = 𝟙 (of (MAlg K S) (mPj K S u)) := by
  ext a; exact mP_mi a

private lemma hpo_c (K : Type u) [Field K] {S : MSpc} {u v w : Fin S.nV}
    (f g : VPt S) (hfs : f.src = v) (hfd : f.dst = w) (hgs : g.src = u) (hgd : g.dst = v) :
    hpo K f hfs hfd ≫ hpo K g hgs hgd =
      if hv : isVl S (g.arrs ++ f.arrs) then
        hpo K (vAp g f (hgd.trans hfs.symm) hv) hgs hfd
      else 0 := by
  rcases f with ⟨fs, fd, fa, fc, fv⟩; rcases g with ⟨gs, gd, ga, gc, gv⟩
  dsimp only at hfs hfd hgs hgd; subst hfs hfd hgs hgd
  rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro a; apply Subtype.ext
  change a.1 * mBs ⟨gd, fd, fa, fc, fv⟩ * mBs ⟨gs, gd, ga, gc, gv⟩ = _
  rw [mul_assoc, mBmB]
  by_cases hv : isVl S (ga ++ fa)
  · rw [dif_pos ⟨rfl, hv⟩, dif_pos hv]; rfl
  · rw [dif_neg (fun h => hv h.2), dif_neg hv, mul_zero]; rfl

private lemma ho_c (K : Type u) [Field K] {S : MSpc} (f g : VPt S) (hfg : g.dst = f.src) :
    hPt K f ≫ hpo K g rfl hfg =
      if hv : isVl S (g.arrs ++ f.arrs) then
        hpo K (vAp g f hfg hv) rfl rfl
      else 0 :=
  hpo_c K f g rfl rfl rfl hfg

private lemma hp_ev (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    (f : VPt S) (hu : f.src = u) (hv : f.dst = v) : ((hpo K f hu hv).hom (mPE K v)).1 = mBs f := by
  rcases f with ⟨fs, fd, fa, fc, fv⟩; dsimp only at hu hv; subst hu hv
  change mBs (vId fd) * mBs ⟨fs, fd, fa, fc, fv⟩ = _
  rw [mBmB, dif_pos ⟨rfl, by simpa [vId] using fv⟩]
  exact congrArg mBs (vp_ex rfl (append_nil _))

private lemma mh_ex (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    (φ : of (MAlg K S) (mPj K S v) ⟶ of (MAlg K S) (mPj K S u)) :
    φ = ∑ f : { p : VPt S // p.src = u ∧ p.dst = v },
      (φ.hom (mPE K v)).1.fn f.1 • hpo K f.1 f.2.1 f.2.2 := by
  let x : mPj K S u := φ.hom (mPE K v)
  have hfix : mBs (K := K) (vId v) • mPE K v = mPE K v := Subtype.ext (m_ex fun w => by
    change (mBs (K := K) (vId v) * mBs (vId v)).fn w = (mBs (K := K) (vId v)).fn w
    rw [mi_ml, mb_f]
    by_cases hw : w = vId v
    · subst hw; simp [vId]
    · simp [hw])
  have hxv : mBs (vId v) * x.1 = x.1 :=
    congrArg Subtype.val ((map_smul φ.hom (mBs (vId v)) (mPE K v)).symm.trans
      (congrArg φ.hom hfix))
  have hx_eq : x.1 = ∑ f : { p : VPt S // p.src = u ∧ p.dst = v }, x.1.fn f.1 • mBs f.1 := by
    refine m_ex fun q => ?_
    rw [m_su]
    by_cases hq : q.src = u ∧ q.dst = v
    · rw [sum_eq_single ⟨q, hq⟩]
      · simp [m_sm, mb_f]
      · intro f _ hf
        have hne : q ≠ f.1 := fun hc => hf (Subtype.ext hc.symm)
        simp [m_sm, mb_f, hne]
      · intro hc; exact (hc (mem_univ _)).elim
    · rw [sum_eq_zero fun f _ => by
        have hne : q ≠ f.1 := fun hc => hq (hc ▸ f.2)
        simp [m_sm, mb_f, hne]]
      by_cases h1 : q.src = u
      · have h2 : q.dst ≠ v := fun hc => hq ⟨h1, hc⟩
        have t := congr_fun (congrArg MAlg.fn hxv) q
        rw [mi_ml, if_neg h2] at t; exact t.symm
      · exact x.2 q h1
  rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro a; apply Subtype.ext
  have hae : a = a.1 • mPE K v := Subtype.ext (mP_mi a).symm
  have hlhs : (φ.hom a).1 = a.1 * x.1 :=
    congrArg Subtype.val ((congrArg φ.hom hae).trans (map_smul φ.hom a.1 (mPE K v)))
  have hrhs : ∀ (s : Finset { p : VPt S // p.src = u ∧ p.dst = v }),
      ((∑ f ∈ s, x.1.fn f.1 • hpo K f.1 f.2.1 f.2.2).hom a).1 =
        ∑ f ∈ s, a.1 * (x.1.fn f.1 • mBs f.1) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert f s hf ih =>
      rw [Finset.sum_insert hf, Finset.sum_insert hf]
      have hstep : ((x.1.fn f.1 • hpo K f.1 f.2.1 f.2.2 +
          ∑ f' ∈ s, x.1.fn f'.1 • hpo K f'.1 f'.2.1 f'.2.2).hom a).1 =
        x.1.fn f.1 • ((hpo K f.1 f.2.1 f.2.2).hom a).1 +
          ((∑ f' ∈ s, x.1.fn f'.1 • hpo K f'.1 f'.2.1 f'.2.2).hom a).1 := rfl
      rw [hstep, ih, Algebra.mul_smul_comm]
      refine congr_arg₂ (· + ·) (congrArg (x.1.fn f.1 • ·) ?_) rfl
      rcases f with ⟨⟨fs, fd, fa, fc, fv⟩, h1, h2⟩
      dsimp only at h1 h2 ⊢; subst h1 h2; rfl
  exact ((hlhs.trans (congrArg (a.1 * ·) hx_eq)).trans (Finset.mul_sum ..)).trans
    (hrhs univ).symm

private lemma mh_z0 (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    (hno : ∀ p : VPt S, p.src = u → p.dst = v → False)
    (φ : of (MAlg K S) (mPj K S v) ⟶ of (MAlg K S) (mPj K S u)) : φ = 0 := by
  rw [mh_ex K φ]; exact sum_eq_zero fun f _ => (hno f.1 f.2.1 f.2.2).elim

private lemma mh_u1 (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    (p0 : VPt S) (hu : p0.src = u) (hv : p0.dst = v)
    (huq : ∀ p : VPt S, p.src = u → p.dst = v → p = p0)
    (φ : of (MAlg K S) (mPj K S v) ⟶ of (MAlg K S) (mPj K S u)) :
    ∃ c : K, φ = c • hpo K p0 hu hv := by
  refine ⟨(φ.hom (mPE K v)).1.fn p0, ?_⟩
  refine (mh_ex K φ).trans
    (sum_eq_single (⟨p0, hu, hv⟩ : { p : VPt S // p.src = u ∧ p.dst = v }) ?_ ?_)
  · intro f _ hf; exact (hf (Subtype.ext (huq f.1 f.2.1 f.2.2))).elim
  · intro hc; exact (hc (mem_univ _)).elim

private lemma mh_t2 (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    (p1 p2 : VPt S) (h1u : p1.src = u) (h1v : p1.dst = v)
    (h2u : p2.src = u) (h2v : p2.dst = v) (hne : p1 ≠ p2)
    (htwo : ∀ p : VPt S, p.src = u → p.dst = v → p = p1 ∨ p = p2)
    (φ : of (MAlg K S) (mPj K S v) ⟶ of (MAlg K S) (mPj K S u)) :
    ∃ c1 c2 : K, φ = c1 • hpo K p1 h1u h1v + c2 • hpo K p2 h2u h2v := by
  let f1 : { p : VPt S // p.src = u ∧ p.dst = v } := ⟨p1, h1u, h1v⟩
  let f2 : { p : VPt S // p.src = u ∧ p.dst = v } := ⟨p2, h2u, h2v⟩
  have hf12 : f2 ≠ f1 := fun hc => hne (congrArg Subtype.val hc).symm
  refine ⟨(φ.hom (mPE K v)).1.fn p1, (φ.hom (mPE K v)).1.fn p2, ?_⟩
  refine (mh_ex K φ).trans ?_
  rw [← add_sum_erase _ _ (mem_univ f1), ← add_sum_erase _ _ (mem_erase.mpr ⟨hf12, mem_univ f2⟩)]
  have hrs : ∑ f ∈ (univ.erase f1).erase f2,
      (φ.hom (mPE K v)).1.fn f.1 • hpo K f.1 f.2.1 f.2.2 = 0 :=
    sum_eq_zero fun f hf => by
      have hn2 : f ≠ f2 := (mem_erase.mp hf).1
      have hn1 : f ≠ f1 := (mem_erase.mp (mem_erase.mp hf).2).1
      rcases htwo f.1 f.2.1 f.2.2 with h | h
      · exact (hn1 (Subtype.ext h)).elim
      · exact (hn2 (Subtype.ext h)).elim
  rw [hrs, add_zero]

private lemma hpo_n (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    (p0 : VPt S) (hu : p0.src = u) (hv : p0.dst = v) : hpo K p0 hu hv ≠ 0 := fun h => by
  have h1 : ((hpo K p0 hu hv).hom (mPE K v)).1.fn p0 = 1 := by
    rw [hp_ev, mb_f, if_pos rfl]
  have h0 : ((hpo K p0 hu hv).hom (mPE K v)).1.fn p0 = 0 := by rw [h]; rfl
  exact one_ne_zero (h1.symm.trans h0)

private lemma hpo_s (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    {c : K} (p0 : VPt S) (hu : p0.src = u) (hv : p0.dst = v)
    (h : c • hpo K p0 hu hv = 0) : c = 0 := by
  by_contra hc
  have h1 := congrArg (c⁻¹ • ·) h
  rw [smul_zero, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1; exact hpo_n K p0 hu hv h1

private lemma hpo_l (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    {ι : Type} (s : Finset ι) (c : ι → K) (fp : ι → VPt S)
    (hu : ∀ i, (fp i).src = u) (hv : ∀ i, (fp i).dst = v) (hinj : Function.Injective fp)
    (hzr : (∑ i ∈ s, c i • hpo K (fp i) (hu i) (hv i)) = 0) : ∀ i ∈ s, c i = 0 := by
  have heval : ∀ t : Finset ι, ((∑ i ∈ t, c i • hpo K (fp i) (hu i) (hv i)).hom (mPE K v)).1 =
        ∑ i ∈ t, c i • mBs (fp i) := fun t => by
    classical
    induction t using Finset.induction_on with
    | empty => rfl
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change c i • ((hpo K (fp i) (hu i) (hv i)).hom (mPE K v)).1 + _ = _
      rw [ih, hp_ev]
  intro i hi
  have h0 : (∑ j ∈ s, c j • mBs (K := K) (fp j)).fn (fp i) = 0 := by
    rw [← heval s, hzr]; rfl
  rw [m_su, sum_eq_single i] at h0
  · simpa [m_sm, mb_f] using h0
  · intro j _ hji
    have hne : fp i ≠ fp j := fun hc => hji (hinj hc.symm)
    simp [m_sm, mb_f, hne]
  · intro hc; exact (hc hi).elim

/-! ### Exact global dimension 2 of `MAlg K S` -/

private structure MSp (K : Type u) (S : MSpc) (u : Fin S.nV) : Type u where
  val : K

private instance {K : Type u} [Field K] {S : MSpc} {u : Fin S.nV} : AddCommGroup (MSp K S u) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc _ _ _ := congrArg MSp.mk (add_assoc _ _ _)
  zero_add _ := congrArg MSp.mk (zero_add _)
  add_zero _ := congrArg MSp.mk (add_zero _)
  add_comm _ _ := congrArg MSp.mk (add_comm _ _)
  neg_add_cancel _ := congrArg MSp.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg MSp.mk (sub_eq_add_neg _ _)
  nsmul_zero x := congrArg MSp.mk (zero_nsmul x.val)
  nsmul_succ m x := congrArg MSp.mk (succ_nsmul x.val m)
  zsmul_zero' x := congrArg MSp.mk (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' m x := congrArg MSp.mk (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := congrArg MSp.mk (SubNegMonoid.zsmul_neg' m x.val)

private instance {K : Type u} [Field K] {S : MSpc} {u : Fin S.nV} :
    Module (MAlg K S) (MSp K S u) where
  smul a x := ⟨a.fn (vId u) * x.val⟩
  one_smul x := congrArg MSp.mk (one_mul x.val)
  mul_smul a b x := congrArg MSp.mk (by
    change (a * b).fn (vId u) * x.val = a.fn (vId u) * (b.fn (vId u) * x.val)
    rw [m_ml, sum_eq_single 0]
    · exact mul_assoc _ _ _
    · intro k _ hk
      have hk2 : k.1 < 1 := k.2
      exact (hk (Fin.ext (by change k.1 = 0; omega))).elim
    · intro hc; exact (hc (mem_univ 0)).elim)
  smul_zero _ := congrArg MSp.mk (mul_zero _)
  smul_add _ _ _ := congrArg MSp.mk (mul_add _ _ _)
  add_smul _ _ _ := congrArg MSp.mk (add_mul _ _ _)
  zero_smul _ := congrArg MSp.mk (zero_mul _)

private lemma mo_pi (K : Type u) [Field K] (S : MSpc) (T : ModuleCat.{u} (MAlg K S)) [Simple T] :
    ∀ (a : MAlg K S), (∀ p : VPt S, p.arrs.length = 0 → a.fn p = 0) → ∀ t : T, a • t = 0 := by
  have hST : IsSimpleModule (MAlg K S) T := inferInstance
  let isGe : ℕ → MAlg K S → Prop := fun m b => ∀ p : VPt S, p.arrs.length < m → b.fn p = 0
  have hmul : ∀ {m1 m2 b1 b2}, isGe m1 b1 → isGe m2 b2 → isGe (m1 + m2) (b1 * b2) :=
    fun {m1 m2 _ _} h1 h2 w hw => by
      rw [m_ml]; refine sum_eq_zero fun k _ => ?_
      have := k.2
      by_cases hlt : k.1 < m2
      · rw [h2 (vTk w k.1) (by simp [vTk]; omega), mul_zero]
      · rw [h1 (vDp w k.1) (by simp [vDp]; omega), zero_mul]
  let sp : ℕ → Submodule (MAlg K S) T := fun m =>
    Submodule.span (MAlg K S) { z : T | ∃ b : MAlg K S, isGe m b ∧ ∃ y : T, b • y = z }
  have hU : sp 1 = ⊥ := (eq_bot_or_eq_top (sp 1)).resolve_right fun htop => by
    have hpow : ∀ (m : ℕ) (t : T), t ∈ sp m := by
      intro m; induction m with
      | zero => exact fun t => subset_span ⟨1, fun _ h => by omega, t, one_smul _ t⟩
      | succ m ih =>
        intro t
        have ht1 : t ∈ sp 1 := by rw [htop]; trivial
        refine span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ => Submodule.add_mem _) (fun r _ _ => Submodule.smul_mem _ r) ht1
        rintro _ ⟨b1, hb1, y1, rfl⟩
        exact span_induction
          (p := fun w _ => ∀ b : MAlg K S, isGe 1 b → b • w ∈ sp (m + 1))
          (by rintro _ ⟨b2, hb2, y2, rfl⟩ b hb
              exact subset_span ⟨b * b2,
                by simpa [Nat.add_comm] using hmul hb hb2, y2, mul_smul b b2 y2⟩)
          (fun b _ => by rw [smul_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ g1 g2 b hb => by
            rw [smul_add]; exact Submodule.add_mem _ (g1 b hb) (g2 b hb))
          (fun r _ _ gz b hb => by
            rw [← mul_smul]
            exact gz (b * r) (by simpa using hmul hb (m2 := 0) (fun _ h => by omega)))
          (ih y1) b1 hb1
    have _ : Nontrivial T := hST.nontrivial
    obtain ⟨t0, ht0⟩ := exists_ne (0 : T)
    have hzr : ∀ z ∈ sp (S.bound + 1), z = 0 := fun z hz => span_induction
      (by rintro _ ⟨b, hb, y, rfl⟩
          have hb0 : b = 0 := m_ex fun p => hb p (by
            have := ch_rk p.chain; have := S.rk_le p.dst; omega)
          rw [hb0, zero_smul])
      rfl (fun _ _ _ _ g1 g2 => by rw [g1, g2, add_zero])
      (fun _ _ _ gz => by rw [gz, smul_zero]) hz
    exact ht0 (hzr t0 (hpow (S.bound + 1) t0))
  intro a ha t
  have hm : a • t ∈ sp 1 := subset_span ⟨a, fun p hp => ha p (by omega), t, rfl⟩
  rwa [hU, mem_bot] at hm

private lemma m_asi (K : Type u) [Field K] (S : MSpc) (T : ModuleCat.{u} (MAlg K S)) [Simple T] :
    ∃ u : Fin S.nV, Nonempty (of (MAlg K S) (MSp K S u) ≅ T) := by
  have hST : IsSimpleModule (MAlg K S) T := inferInstance
  have _ : Nontrivial T := hST.nontrivial
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  have h1 : (∑ u : Fin S.nV, mBs (K := K) (vId (S := S) u)) = 1 := m_ex fun w => by
    rw [m_su, m_on]
    cases hw : w.arrs with
    | nil =>
      have heq : w = vId w.src := vp_ex rfl hw
      rw [sum_eq_single w.src]
      · simp [mb_f, ← heq]
      · intro u _ hu
        have hne : w ≠ vId u := fun hc => hu (congrArg VPt.src hc).symm
        simp [mb_f, hne]
      · intro hc; exact (hc (mem_univ _)).elim
    | cons _ _ =>
      simp only [isEmpty_cons, false_eq_true, ↓reduceIte]; refine sum_eq_zero fun u _ => ?_
      have hne : w ≠ vId u := fun hc => by
        have := congrArg VPt.arrs hc; simp [hw, vId] at this
      simp [mb_f, hne]
  obtain ⟨u, hu⟩ : ∃ u : Fin S.nV, mBs (K := K) (vId u) • t ≠ 0 :=
    Classical.byContradiction fun hall => ht (by
      rw [← one_smul (MAlg K S) t, ← h1, Finset.sum_smul]
      exact sum_eq_zero fun u _ => Classical.not_not.mp fun hc => hall ⟨u, hc⟩)
  let t0 : T := mBs (K := K) (vId u) • t
  have hat0 : ∀ a : MAlg K S, a • t0 = (a.fn (vId u) • (1 : MAlg K S)) • t0 := fun a => by
    let d : MAlg K S := (a - a.fn (vId u) • (1 : MAlg K S)) * mBs (vId u)
    have hd : ∀ p : VPt S, p.arrs.length = 0 → d.fn p = 0 := fun p hp => by
      have hpe : p = vId p.src := vp_ex rfl (List.eq_nil_of_length_eq_zero hp)
      rw [hpe, mm_id]
      by_cases hpu : p.src = u
      · subst hpu; simp [vId, mo_s, m_sm, m_on]
      · simp [vId, hpu]
    have h0 : d • t = 0 := mo_pi K S T d hd t
    rw [mul_smul, sub_smul] at h0; exact sub_eq_zero.mp h0
  let φ : MSp K S u →ₗ[MAlg K S] T :=
    { toFun := fun c => (c.val • (1 : MAlg K S)) • t0
      map_add' := fun c1 c2 => by
        change ((c1.val + c2.val) • (1 : MAlg K S)) • t0 = _; rw [add_smul, add_smul]
      map_smul' := fun a c => by
        change ((a.fn (vId u) * c.val) • (1 : MAlg K S)) • t0 =
          a • ((c.val • (1 : MAlg K S)) • t0)
        have hcm1 : a * (c.val • (1 : MAlg K S)) = (c.val • (1 : MAlg K S)) * a := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
        have hsc : (c.val • (1 : MAlg K S)) * (a.fn (vId u) • (1 : MAlg K S)) =
            (a.fn (vId u) * c.val) • (1 : MAlg K S) := by
          rw [Algebra.smul_mul_assoc, one_mul, smul_smul, mul_comm]
        calc ((a.fn (vId u) * c.val) • (1 : MAlg K S)) • t0
            = (c.val • (1 : MAlg K S)) • ((a.fn (vId u) • (1 : MAlg K S)) • t0) := by
                rw [← hsc, mul_smul]
          _ = (c.val • (1 : MAlg K S)) • (a • t0) := by rw [← hat0 a]
          _ = a • ((c.val • (1 : MAlg K S)) • t0) := by rw [← mul_smul, ← hcm1, mul_smul] }
  have hbij : Bijective φ := by
    refine ⟨fun c1 c2 hc => ?_, fun y => ?_⟩
    · by_contra hne
      have hv : c1.val - c2.val ≠ 0 := fun h => hne (by
        cases c1; cases c2; exact congrArg MSp.mk (sub_eq_zero.mp h))
      have h0 : φ (c1 - c2) = 0 := by rw [map_sub, hc, sub_self]
      change ((c1.val - c2.val) • (1 : MAlg K S)) • t0 = 0 at h0
      have h1' := congrArg (((c1.val - c2.val)⁻¹ • (1 : MAlg K S)) • ·) h0
      have hsc : ((c1.val - c2.val)⁻¹ • (1 : MAlg K S)) * ((c1.val - c2.val) • (1 : MAlg K S)) =
          1 := by rw [Algebra.smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hv, one_smul]
      rw [smul_zero, ← mul_smul, hsc, one_smul] at h1'; exact hu h1'
    · have hne : LinearMap.range φ ≠ ⊥ := fun hb => hu (by
        have hm : φ ⟨1⟩ ∈ LinearMap.range φ := ⟨⟨1⟩, rfl⟩
        rw [hb, mem_bot] at hm; change ((1 : K) • (1 : MAlg K S)) • t0 = 0 at hm
        rwa [one_smul, one_smul] at hm)
      exact LinearMap.range_eq_top.mp ((eq_bot_or_eq_top (LinearMap.range φ)).resolve_left hne) y
  exact ⟨u, ⟨(ofBijective φ hbij).toModuleIso⟩⟩

private def mRd (K : Type u) [Field K] (S : MSpc) (u : Fin S.nV) :
    Submodule (MAlg K S) (MAlg K S) where
  carrier := { a | (∀ p : VPt S, p.src ≠ u → a.fn p = 0) ∧ a.fn (vId u) = 0 }
  add_mem' ha hb := ⟨fun p hp => by rw [m_ad, ha.1 p hp, hb.1 p hp, add_zero],
    by rw [m_ad, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, rfl⟩
  smul_mem' b {a} ha := ⟨fun w hw => by
      change (b * a).fn w = 0; rw [m_ml]
      exact sum_eq_zero fun k _ => by rw [ha.1 (vTk w k.1) hw, mul_zero],
    by change (b * a).fn (vId u) = 0; rw [m_ml]
       exact sum_eq_zero fun k _ => by
         have hk0 : k.1 = 0 := by have hk2 : k.1 < 1 := k.2; omega
         have ht : vTk (vId u) k.1 = vId u := vp_ex rfl (by rw [hk0]; rfl)
         rw [ht, ha.2, mul_zero]⟩

private lemma mR_se (K : Type u) [Field K] {S : MSpc} (hwf : MSWF S) (u : Fin S.nV) :
    let A := MAlg K S
    let RIdx := { r : Fin S.nR // S.src (S.relHead r) = u }
    let AIdx := { a : Fin S.nA // S.src a = u }
    ∃ (d2 : of A (∀ r : RIdx, mPj K S (S.relDst r.1)) ⟶
          of A (∀ a : AIdx, mPj K S (S.dst a.1)))
      (d1 : of A (∀ a : AIdx, mPj K S (S.dst a.1)) ⟶
          of A (mRd K S u))
      (w : d2 ≫ d1 = 0),
      (ShortComplex.mk d2 d1 w).ShortExact ∧
      (∀ (r : RIdx) (a : AIdx) (y : ∀ r' : RIdx, mPj K S (S.relDst r'.1)), S.relHead r.1 = a.1 →
        (d2.hom y a).1 = (y r).1 * mBs ⟨S.dst (S.relHead r.1), S.relDst r.1, S.relTail r.1,
          hwf.tail_chain r.1,
          by simpa using is_ra hwf r.1 (q := []) rfl (vl_nl S)⟩) ∧
      (∀ (a : AIdx) (y : ∀ r' : RIdx, mPj K S (S.relDst r'.1)),
        (∀ r : RIdx, S.relHead r.1 ≠ a.1) → (d2.hom y a).1 = 0) := by
  intro A RIdx AIdx
  let tailVP : ∀ r : Fin S.nR, VPt S := fun r =>
    ⟨S.dst (S.relHead r), S.relDst r, S.relTail r, hwf.tail_chain r,
      by simpa using is_ra hwf r (q := []) rfl (vl_nl S)⟩
  let d2l : (∀ r : RIdx, mPj K S (S.relDst r.1)) →ₗ[A] (∀ a : AIdx, mPj K S (S.dst a.1)) :=
    { toFun := fun y a => ∑ r : RIdx,
        if h : S.relHead r.1 = a.1 then
          ⟨(y r).1 * mBs (tailVP r.1), fun w hw =>
            ((hPt K (tailVP r.1)).hom (y r)).2 w (by dsimp [tailVP]; rwa [h])⟩
        else 0
      map_add' := fun y1 y2 => funext fun a => Subtype.ext (by
        simp only [Pi.add_apply, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun r _ => ?_
        by_cases h : S.relHead r.1 = a.1 <;> simp [h, add_mul])
      map_smul' := fun b y => funext fun a => Subtype.ext (by
        change (∑ r : RIdx, (if h : S.relHead r.1 = a.1 then
            (⟨b * (y r).1 * mBs (tailVP r.1), _⟩ : mPj K S (S.dst a.1)) else 0)).1 =
          b * (∑ r : RIdx, if h : S.relHead r.1 = a.1 then
            (⟨(y r).1 * mBs (tailVP r.1), _⟩ : mPj K S (S.dst a.1)) else 0).1
        rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
        refine sum_congr rfl fun r _ => ?_
        by_cases h : S.relHead r.1 = a.1 <;> simp [h, mul_assoc]) }
  let d1l : (∀ a : AIdx, mPj K S (S.dst a.1)) →ₗ[A] mRd K S u :=
    { toFun := fun x =>
        ⟨∑ a : AIdx, (x a).1 * mBs (vAr a.1), ⟨fun w hw => by
            rw [m_su]; exact sum_eq_zero fun a _ =>
              ((hPt K (vAr a.1)).hom (x a)).2 w (by dsimp [vAr]; rwa [a.2]),
          by rw [m_su]; refine sum_eq_zero fun a _ => ?_
             rw [m_ml]; refine sum_eq_zero fun k _ => ?_
             have hne : vTk (vId u) k.1 ≠ vAr a.1 := fun hc => by
               have := congrArg (fun z => z.arrs.length) hc
               have hk := k.2; simp [vTk, vId, vAr] at this hk
             simp [mb_f, hne]⟩⟩
      map_add' := fun x1 x2 => Subtype.ext (by
        change (∑ a : AIdx, ((x1 a).1 + (x2 a).1) * mBs (vAr a.1)) =
          (∑ a : AIdx, (x1 a).1 * mBs (vAr a.1)) + ∑ a : AIdx, (x2 a).1 * mBs (vAr a.1)
        simp only [add_mul, Finset.sum_add_distrib])
      map_smul' := fun b x => Subtype.ext (by
        change (∑ a : AIdx, (b * (x a).1) * mBs (vAr a.1)) =
          b * ∑ a : AIdx, (x a).1 * mBs (vAr a.1)
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _) }
  have h2h : ∀ (r : RIdx) (a : AIdx) (y : ∀ r' : RIdx, mPj K S (S.relDst r'.1)),
      S.relHead r.1 = a.1 → (d2l y a).1 = (y r).1 * mBs (tailVP r.1) := fun r a y hra => by
    change (∑ r' : RIdx, (if h : S.relHead r'.1 = a.1 then
        (⟨(y r').1 * mBs (tailVP r'.1), _⟩ : mPj K S (S.dst a.1)) else 0)).1 = _
    rw [AddSubmonoidClass.coe_finsetSum, sum_eq_single r]
    · simp [hra]
    · intro r' _ hr'
      rw [dif_neg (fun hc => hr' (Subtype.ext (re_i1 (hc.trans hra.symm))))]; rfl
    · intro hc; exact (hc (mem_univ r)).elim
  have h2m : ∀ (a : AIdx) (y : ∀ r' : RIdx, mPj K S (S.relDst r'.1)),
      (∀ r : RIdx, S.relHead r.1 ≠ a.1) → (d2l y a).1 = 0 := fun a y hno => by
    change (∑ r' : RIdx, (if h : S.relHead r'.1 = a.1 then
        (⟨(y r').1 * mBs (tailVP r'.1), _⟩ : mPj K S (S.dst a.1)) else 0)).1 = 0
    rw [AddSubmonoidClass.coe_finsetSum]; exact sum_eq_zero fun r _ => by rw [dif_neg (hno r)]; rfl
  have hcons_coeff : ∀ (a : AIdx) (z : mPj K S (S.dst a.1)) (a' : Fin S.nA)
      (t : List (Fin S.nA)) (w : VPt S) (hwa : w.arrs = a' :: t),
      (z.1 * mBs (vAr a.1)).fn w =
        if h : a' = a.1 then
          z.1.fn ⟨S.dst a.1, w.dst, t, by
            have hc := w.chain; rw [hwa, h] at hc; exact hc.2,
            vl_in ⟨[a'], [], by simp [hwa]⟩ w.valid⟩
        else 0 := fun a z a' t w hwa => by
    rw [m_ml]
    let k1 : Fin (w.arrs.length + 1) := ⟨1, by rw [hwa]; simp⟩
    rw [sum_eq_single k1]
    · dsimp only [k1]
      by_cases h : a' = a.1
      · subst h
        have hws : w.src = S.src a.1 := by have hc := w.chain; rw [hwa] at hc; exact hc.1.symm
        have ht : vTk w 1 = vAr a.1 := vp_ex hws (by dsimp only [vTk, vAr]; simp [hwa])
        have hd : vDp w 1 = ⟨S.dst a.1, w.dst, t,
            by have hc := w.chain; rw [hwa] at hc; exact hc.2,
            vl_in ⟨[a.1], [], by simp [hwa]⟩ w.valid⟩ :=
          vp_ex (congrArg VPt.dst ht) (by dsimp only [vDp]; simp [hwa])
        simp [mb_f, ht, hd]
      · have ht : vTk w 1 ≠ vAr a.1 := fun hc => by
          have := congrArg VPt.arrs hc; simp [vTk, hwa, vAr, h] at this
        simp [mb_f, ht, h]
    · intro k _ hk
      have hne1 : k.1 ≠ 1 := Fin.val_ne_of_ne hk
      have ht : vTk w k.1 ≠ vAr a.1 := fun hc => by
        have hl := congrArg (fun y => y.arrs.length) hc
        have hk2 := k.2
        simp only [vTk, vAr, length_take, List.length_singleton] at hl; omega
      simp [mb_f, ht]
    · intro hc; exact (hc (mem_univ k1)).elim
  have tailDropChain : ∀ (r : Fin S.nR) (p : VPt S),
      p.src = S.dst (S.relHead r) → S.relTail r <+: p.arrs →
      isCh S (S.relDst r) (p.arrs.drop (S.relTail r).length) p.dst :=
    fun r p hps ⟨q, hq⟩ => by
      have hc := p.chain; rw [← hq, hps] at hc; obtain ⟨_, hm1, hm2⟩ := ch_ap.mp hc
      cases is_de (hwf.tail_chain r) hm1
      simpa only [← hq, List.drop_left] using hm2
  have hmul_tail : ∀ (r : Fin S.nR) (z : mPj K S (S.relDst r)) (p : VPt S)
      (hps : p.src = S.dst (S.relHead r)),
      (z.1 * mBs (tailVP r)).fn p =
        if hp : S.relTail r <+: p.arrs then
          z.1.fn ⟨S.relDst r, p.dst, p.arrs.drop (S.relTail r).length,
            tailDropChain r p hps hp, is_d p.valid _⟩
        else 0 := fun r z p hps => by
    rw [m_ml]
    by_cases hp : S.relTail r <+: p.arrs
    · rw [dif_pos hp]; obtain ⟨q, hq⟩ := hp
      let kr : Fin (p.arrs.length + 1) := ⟨(S.relTail r).length, by rw [← hq]; simp⟩
      rw [sum_eq_single kr]
      · have ht : vTk p (S.relTail r).length = tailVP r :=
          vp_ex hps (by dsimp only [vTk, tailVP]; rw [← hq, List.take_left])
        have hd : vDp p (S.relTail r).length =
            ⟨S.relDst r, p.dst, p.arrs.drop (S.relTail r).length,
              tailDropChain r p hps ⟨q, hq⟩, is_d p.valid _⟩ :=
          vp_ex (congrArg VPt.dst ht) rfl
        simp [kr, mb_f, ht, hd]
      · intro k _ hk
        have hkne : k.1 ≠ (S.relTail r).length := Fin.val_ne_of_ne hk
        have ht : vTk p k.1 ≠ tailVP r := fun hc => by
          have hl := congrArg (fun y => y.arrs.length) hc
          have hk2 := k.2
          simp only [vTk, tailVP, length_take] at hl; omega
        simp [mb_f, ht]
      · intro hc; exact (hc (mem_univ kr)).elim
    · rw [dif_neg hp]; refine sum_eq_zero fun k _ => ?_
      have ht : vTk p k.1 ≠ tailVP r := fun hc => hp ⟨p.arrs.drop k.1, by
        have := congrArg VPt.arrs hc; simp only [vTk, tailVP] at this
        rw [← this, take_append_drop]⟩
      simp [mb_f, ht]
  have hw : ofHom d2l ≫ ofHom d1l = 0 := by
    rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro y; apply Subtype.ext
    change ∑ a : AIdx, (d2l y a).1 * mBs (vAr a.1) = 0
    refine sum_eq_zero fun a _ => ?_
    by_cases hex : ∃ r : RIdx, S.relHead r.1 = a.1
    · obtain ⟨r, hra⟩ := hex
      rw [h2h r a y hra, ← hra, mul_assoc, mBmB,
        dif_neg (fun ⟨_, hv⟩ => hv r.1 ⟨[], [], by simp [mRl, vAr, tailVP]⟩), mul_zero]
    · rw [h2m a y (fun r hr => hex ⟨r, hr⟩), zero_mul]
  have hSEm : (ShortComplex.mk (ofHom d2l) (ofHom d1l) hw).ShortExact := by
    refine mc_se _ _ _ ?_ ?_ ?_
    · intro x hx
      have hx0 : ∀ w : VPt S, (d1l x).1.fn w = 0 :=
        fun w => congr_fun (congrArg (fun z : mRd K S u => z.1.fn) hx) w
      let y : ∀ r : RIdx, mPj K S (S.relDst r.1) := fun r =>
        ⟨⟨fun q => if hq : q.src = S.relDst r.1 then
            (x ⟨S.relHead r.1, r.2⟩).1.fn
              ⟨S.dst (S.relHead r.1), q.dst, S.relTail r.1 ++ q.arrs,
                ch_ap.mpr ⟨S.relDst r.1, hwf.tail_chain r.1, hq ▸ q.chain⟩,
                is_ra hwf r.1 (hq ▸ q.chain) q.valid⟩
          else 0⟩, fun _ hq => dif_neg hq⟩
      refine ⟨y, funext fun a => Subtype.ext (m_ex fun p => ?_)⟩
      change (d2l y a).1.fn p = (x a).1.fn p
      by_cases hps : p.src = S.dst a.1
      · by_cases hvp : isVl S (a.1 :: p.arrs)
        · let wp : VPt S := ⟨u, p.dst, a.1 :: p.arrs, ⟨a.2, hps ▸ p.chain⟩, hvp⟩
          have h0 : (∑ a' : AIdx, (x a').1 * mBs (vAr a'.1)).fn wp = 0 := hx0 wp
          rw [m_su, sum_eq_single a] at h0
          · rw [hcons_coeff a (x a) a.1 p.arrs wp rfl, dif_pos rfl] at h0
            have hpeq : (⟨S.dst a.1, p.dst, p.arrs, hps ▸ p.chain, p.valid⟩ : VPt S) = p :=
              vp_ex hps.symm rfl
            rw [hpeq] at h0; rw [h0]
            by_cases hex : ∃ r : RIdx, S.relHead r.1 = a.1
            · obtain ⟨r, hra⟩ := hex
              rw [h2h r a y hra, hmul_tail r.1 (y r) p (by rwa [hra]),
                dif_neg (fun hpre => (no_ic a.1 p.valid).mpr ⟨r.1, hra, hpre⟩ hvp)]
            · rw [h2m a y (fun r hr => hex ⟨r, hr⟩)]; rfl
          · intro a' _ ha'
            rw [hcons_coeff a' (x a') a.1 p.arrs wp rfl,
              dif_neg (fun hc => ha' (Subtype.ext hc.symm))]
          · intro hc; exact (hc (mem_univ a)).elim
        · obtain ⟨r0, hr0a, hpre⟩ := (no_ic a.1 p.valid).mp hvp
          let rI : RIdx := ⟨r0, hr0a.symm ▸ a.2⟩
          rw [h2h rI a y hr0a, hmul_tail r0 (y rI) p (by rwa [hr0a]), dif_pos hpre]
          dsimp only [y, rI]; rw [dif_pos rfl]
          have haeq : (⟨S.relHead r0, hr0a.symm ▸ a.2⟩ : AIdx) = a := Subtype.ext hr0a
          have hss : S.dst (S.relHead r0) = p.src := (congrArg S.dst hr0a).trans hps.symm
          have haa : S.relTail r0 ++ p.arrs.drop (S.relTail r0).length = p.arrs := by
            obtain ⟨q, hq⟩ := hpre; rw [← hq, List.drop_left]
          have hveq : (⟨S.dst (S.relHead r0), p.dst,
              S.relTail r0 ++ p.arrs.drop (S.relTail r0).length,
              ch_ap.mpr ⟨S.relDst r0, hwf.tail_chain r0, tailDropChain r0 p hss.symm hpre⟩,
              is_ra hwf r0
                (tailDropChain r0 p hss.symm hpre)
                (is_d p.valid _)⟩ : VPt S) = p :=
            vp_ex hss haa
          rw [hveq]; exact congrArg (fun t : AIdx => (x t).1.fn p) haeq
      · rw [(d2l y a).2 p hps, (x a).2 p hps]
    · intro y1 y2 hy
      funext r; apply Subtype.ext; refine m_ex fun q => ?_
      by_cases hqs : q.src = S.relDst r.1
      · let pq : VPt S := ⟨S.dst (S.relHead r.1), q.dst, S.relTail r.1 ++ q.arrs,
          ch_ap.mpr ⟨S.relDst r.1, hwf.tail_chain r.1, hqs ▸ q.chain⟩,
          is_ra hwf r.1 (hqs ▸ q.chain) q.valid⟩
        have hval : ∀ y, (d2l y ⟨S.relHead r.1, r.2⟩).1.fn pq = (y r).1.fn q := fun y => by
          rw [h2h r ⟨S.relHead r.1, r.2⟩ y rfl, hmul_tail r.1 (y r) pq rfl, dif_pos ⟨q.arrs, rfl⟩]
          congr 1; exact vp_ex hqs.symm (by simp [pq])
        rw [← hval y1, ← hval y2]
        exact congr_fun (congrArg (fun t => (t ⟨S.relHead r.1, r.2⟩).1.fn) hy) pq
      · rw [(y1 r).2 q hqs, (y2 r).2 q hqs]
    · rintro ⟨z, hzu, hz0⟩
      let x : ∀ a : AIdx, mPj K S (S.dst a.1) := fun a =>
        ⟨⟨fun p => if hp : p.src = S.dst a.1 ∧ isVB S (a.1 :: p.arrs) = true then
            z.fn ⟨u, p.dst, a.1 :: p.arrs, ⟨a.2, hp.1 ▸ p.chain⟩, (iVB_i S _).mp hp.2⟩
          else 0⟩, fun _ hp => dif_neg (fun hc => hp hc.1)⟩
      refine ⟨x, Subtype.ext (m_ex fun w => ?_)⟩
      change (d1l x).1.fn w = z.fn w
      by_cases hws : w.src = u
      · cases hwa : w.arrs with
        | nil =>
          have hwe : w = vId u := vp_ex hws hwa
          subst hwe; rw [hz0]; exact (d1l x).2.2
        | cons a0 t =>
          have ha0 : S.src a0 = u := by have hc := w.chain; rw [hwa] at hc; exact hc.1.trans hws
          change (∑ a' : AIdx, (x a').1 * mBs (vAr a'.1)).fn w = z.fn w
          rw [m_su, sum_eq_single ⟨a0, ha0⟩]
          · rw [hcons_coeff ⟨a0, ha0⟩ (x ⟨a0, ha0⟩) a0 t w hwa, dif_pos rfl]
            dsimp only [x]; rw [dif_pos ⟨rfl, (iVB_i S _).mpr (hwa ▸ w.valid)⟩]
            congr 1; exact vp_ex hws.symm hwa.symm
          · intro a' _ ha'
            rw [hcons_coeff a' (x a') a0 t w hwa, dif_neg (fun hc => ha' (Subtype.ext hc.symm))]
          · intro hc; exact (hc (mem_univ _)).elim
      · rw [hzu w hws]; exact (d1l x).2.1 w hws
  exact Exists.intro (ofHom d2l) (Exists.intro (ofHom d1l)
    (Exists.intro hw ⟨hSEm, h2h, h2m⟩))

private lemma mRp_s (K : Type u) [Field K] (S : MSpc) (u : Fin S.nV) :
    ∃ (f : of (MAlg K S) (mRd K S u) ⟶ of (MAlg K S) (mPj K S u))
      (g : of (MAlg K S) (mPj K S u) ⟶ of (MAlg K S) (MSp K S u)) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  let fl : mRd K S u →ₗ[MAlg K S] mPj K S u :=
    { toFun := fun a => ⟨a.1, a.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let gl : mPj K S u →ₗ[MAlg K S] MSp K S u :=
    { toFun := fun a => ⟨a.1.fn (vId u)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun b a => congrArg MSp.mk (by
        change (b * a.1).fn (vId u) = b.fn (vId u) * a.1.fn (vId u)
        rw [m_ml, sum_eq_single 0]
        · rfl
        · intro k _ hk
          have hk2 : k.1 < 1 := k.2
          exact (hk (Fin.ext (by change k.1 = 0; omega))).elim
        · intro hc; exact (hc (mem_univ 0)).elim) }
  have hw : ofHom fl ≫ ofHom gl = 0 := by
    ext a; exact congrArg MSp.mk a.2.2
  exact ⟨ofHom fl, ofHom gl, hw, mc_se _ _ _
      (fun a ha => ⟨⟨a.1, a.2, congrArg MSp.val ha⟩, rfl⟩)
      (fun _ _ h => Subtype.ext (congrArg Subtype.val h : (_ : MAlg K S) = _))
      (fun ⟨c⟩ => ⟨c • mPE K u, congrArg MSp.mk (by
        change (c • mBs (vId u)).fn (vId u) = c; simp [m_sm, mb_f])⟩)⟩

private lemma mo_gl (K : Type u) [Field K] {S : MSpc} (hwf : MSWF S) :
    ∀ M : ModuleCat.{u} (MAlg K S), HasProjectiveDimensionLE M 2 := by
  refine ha_os K (MAlg K S) fun T hT => ?_
  have _ : Simple T := hT
  obtain ⟨u, ⟨iso⟩⟩ := m_asi K S T
  obtain ⟨_, _, _, hSE1, _, _⟩ := mR_se K hwf u
  obtain ⟨_, _, _, hSE2⟩ := mRp_s K S u
  have hPR : HasProjectiveDimensionLE
      (of (MAlg K S) (∀ r : { r : Fin S.nR // S.src (S.relHead r) = u },
        mPj K S (S.relDst r.1))) 0 :=
    pd_pi _ 0 fun _ =>
      projective_iff_hasProjectiveDimensionLT_one.mp (mP_pf K S _).1
  have hPA : Projective
      (of (MAlg K S) (∀ a : { a : Fin S.nA // S.src a = u },
        mPj K S (S.dst a.1))) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr
      (pd_pi _ 0 fun _ =>
        projective_iff_hasProjectiveDimensionLT_one.mp (mP_pf K S _).1)
  have hRad : HasProjectiveDimensionLE (of (MAlg K S) (mRd K S u)) 1 :=
    (hSE1.hasProjectiveDimensionLT_X₃_iff 0 hPA).mpr hPR
  have _ : HasProjectiveDimensionLT (of (MAlg K S) (MSp K S u)) 3 :=
    (hSE2.hasProjectiveDimensionLT_X₃_iff 1 (mP_pf K S u).1).mpr hRad
  exact hasProjectiveDimensionLT_of_iso iso 3

private lemma mo_ng (K : Type u) [Field K] {S : MSpc} (hwf : MSWF S) (hR : 0 < S.nR) :
    ¬ (∀ M : ModuleCat.{u} (MAlg K S), HasProjectiveDimensionLE M 1) := by
  intro hgl
  let r0 : Fin S.nR := ⟨0, hR⟩
  let u : Fin S.nV := S.src (S.relHead r0)
  obtain ⟨d2, d1, w1, hSE1, h2h, h2m⟩ := mR_se K hwf u
  obtain ⟨_, _, _, hSE2⟩ := mRp_s K S u
  have hPRad : Projective (of (MAlg K S) (mRd K S u)) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr
      ((hSE2.hasProjectiveDimensionLT_X₃_iff 0 (mP_pf K S u).1).mp
        (hgl (of (MAlg K S) (MSp K S u))))
  obtain ⟨σ, hσ⟩ := pr_l hPRad d1 ((epi_iff_surjective d1).mp hSE1.epi_g) (𝟙 _)
  let rI : { r : Fin S.nR // S.src (S.relHead r) = u } := ⟨r0, rfl⟩
  let aI : { a : Fin S.nA // S.src a = u } := ⟨S.relHead r0, rfl⟩
  have hinj : Function.Injective d2.hom := (ModuleCat.mono_iff_injective d2).mp hSE1.mono_f
  let tailVP : VPt S := ⟨S.dst (S.relHead r0), S.relDst r0, S.relTail r0, hwf.tail_chain r0,
    by simpa using is_ra hwf r0 (q := []) rfl (vl_nl S)⟩
  let yA : ∀ a : { a : Fin S.nA // S.src a = u }, mPj K S (S.dst a.1) :=
    fun a => if ha : a = aI then ha ▸ mPE K (S.dst (S.relHead r0)) else 0
  have hker : d1.hom (yA - σ.hom (d1.hom yA)) = 0 := by
    rw [map_sub]; have t : d1.hom (σ.hom (d1.hom yA)) = d1.hom yA := congr_hom hσ (d1.hom yA)
    rw [t, sub_self]
  obtain ⟨z0, hz0⟩ := (moduleCat_exact_iff _).mp hSE1.exact _ hker
  let yR : ∀ r : { r : Fin S.nR // S.src (S.relHead r) = u }, mPj K S (S.relDst r.1) :=
    fun r => if hr : r = rI then hr ▸ mPE K (S.relDst r0) else 0
  have hmul : d2.hom yR = mBs (K := K) tailVP • yA := funext fun a => Subtype.ext (by
    by_cases ha : a = aI
    · subst ha; rw [h2h rI aI yR rfl]
      have hyR : (yR rI).1 = mBs (vId (S.relDst r0)) := by simp [yR, mPE]
      have hyA : (yA aI).1 = mBs (vId (S.dst (S.relHead r0))) := by simp [yA, mPE]
      have htv : (⟨S.dst (S.relHead rI.1), S.relDst rI.1, S.relTail rI.1,
          hwf.tail_chain rI.1, _⟩ : VPt S) = tailVP := vp_ex rfl rfl
      rw [htv]; change (yR rI).1 * mBs tailVP = mBs (K := K) tailVP * (yA aI).1
      have hv1 : isVl S ((vId (S.dst (S.relHead r0))).arrs ++ tailVP.arrs) := tailVP.valid
      have hv2 : isVl S (tailVP.arrs ++ (vId (S.relDst r0)).arrs) := by
        change isVl S (tailVP.arrs ++ []); rw [append_nil]; exact tailVP.valid
      rw [hyR, hyA, mBmB, dif_pos ⟨rfl, hv2⟩, mBmB, dif_pos ⟨rfl, hv1⟩]
      exact congrArg (mBs (K := K))
        (vp_ex rfl (by dsimp only [vAp, vId]; simp))
    · have hya0 : ((mBs (K := K) tailVP • yA) a).1 = 0 := by
        have h0 : yA a = 0 := dif_neg ha
        change (mBs (K := K) tailVP • yA a).1 = 0; rw [h0, smul_zero]; rfl
      rw [hya0]
      by_cases hex : ∃ r : { r : Fin S.nR // S.src (S.relHead r) = u }, S.relHead r.1 = a.1
      · obtain ⟨r, hra⟩ := hex
        have hnr : r ≠ rI := fun hc => ha (Subtype.ext (hc ▸ hra).symm)
        rw [h2h r a yR hra]; have hy0 : (yR r).1 = 0 := by dsimp only [yR]; rw [dif_neg hnr]; rfl
        rw [hy0, zero_mul]
      · exact h2m a yR fun r hr => hex ⟨r, hr⟩)
  have hret_eq : d2.hom (mBs (K := K) tailVP • z0) = d2.hom yR := by
    rw [map_smul, hz0, smul_sub, ← map_smul, ← map_smul, ← hmul]
    have hd21 : d1.hom (d2.hom yR) = 0 := congr_hom w1 yR
    rw [hd21, map_zero, sub_zero]
  have hz_eq : (mBs tailVP * (z0 rI).1).fn (vId (S.relDst r0)) =
      (yR rI).1.fn (vId (S.relDst r0)) :=
    congr_fun (congrArg (fun t => (t rI).1.fn) (hinj hret_eq)) (vId (S.relDst r0))
  have hrhs : (yR rI).1.fn (vId (S.relDst r0)) = 1 := by simp [yR, mPE, mb_f]
  have hlhs : (mBs tailVP * (z0 rI).1).fn (vId (S.relDst r0)) = 0 := by
    rw [m_ml]; refine sum_eq_zero fun k _ => ?_
    have hne : vDp (vId (S.relDst r0)) k.1 ≠ tailVP := fun hc => by
      have hl := congrArg (fun p => p.arrs.length) hc
      have := List.length_pos_iff.mpr (S.relTail_ne r0)
      simp [vDp, vId, tailVP] at hl; omega
    simp [mb_f, hne]
  exact one_ne_zero (hrhs.symm.trans (hz_eq.symm.trans hlhs))

/-! ## Layer 4: Two-term silting complexes, thick generation, and endomorphism algebras -/

private inductive SIt (S : MSpc) : Type
  | pos (v : Fin S.nV) : SIt S
  | neg (v : Fin S.nV) : SIt S
  | arr (a : Fin S.nA) : SIt S

private abbrev itX (K : Type u) [Field K] {S : MSpc} (it : SIt S) (i : ℤ) :
    ModuleCat.{u} (MAlg K S) :=
  let P := of (MAlg K S) PUnit.{u + 1}
  match it with
  | .pos v => Int.casesOn i (fun n => Nat.casesOn n (of (MAlg K S) (mPj K S v))
      fun _ => P) fun _ => P
  | .neg v => Int.casesOn i (fun _ => P) fun n =>
      Nat.casesOn n (of (MAlg K S) (mPj K S v)) fun _ => P
  | .arr a => Int.casesOn i
      (fun n => Nat.casesOn n (of (MAlg K S) (mPj K S (S.src a))) fun _ => P)
      fun n => Nat.casesOn n (of (MAlg K S) (mPj K S (S.dst a))) fun _ => P

private lemma itX_o (K : Type u) [Field K] {S : MSpc} (it : SIt S) {i : ℤ}
    (h1 : i ≠ -1) (h0 : i ≠ 0) : itX K it i = of (MAlg K S) PUnit.{u + 1} := by
  rcases i with (_ | _) | (_ | _)
  · exact (h0 rfl).elim
  · cases it <;> rfl
  · exact (h1 rfl).elim
  · cases it <;> rfl

private def iD0 (K : Type u) [Field K] {S : MSpc} : ∀ it : SIt S, itX K it (-1) ⟶ itX K it 0
  | .pos _ => 0
  | .neg _ => 0
  | .arr a => hPt K (vAr a)

private def iCx (K : Type u) [Field K] {S : MSpc} (it : SIt S) :
    CochainComplex (ModuleCat.{u} (MAlg K S)) ℤ where
  X i := itX K it i
  d i j := if h : i = -1 ∧ j = 0 then h.1 ▸ h.2 ▸ iD0 K it else 0
  shape i j hij := dif_neg fun h => hij (by change i + 1 = j; omega)
  d_comp_d' i j k _ _ := by
    by_cases h1 : i = -1 ∧ j = 0
    · rw [dif_neg (by omega : ¬ (j = -1 ∧ k = 0)), comp_zero]
    · rw [dif_neg h1, zero_comp]

private lemma pu_pf (R : Type u) [Ring R] :
    Projective (of R PUnit.{u + 1}) ∧ Module.Finite R PUnit.{u + 1} ∧
      IsZero (of R PUnit.{u + 1}) := by
  have hz : IsZero (of R PUnit.{u + 1}) := by
    rw [IsZero.iff_id_eq_zero]; ext _
  have _ : HasProjectiveDimensionLT (of R PUnit.{u + 1}) 0 :=
    hz.hasProjectiveDimensionLT_zero
  exact ⟨projective_iff_hasProjectiveDimensionLT_one.mpr
    (hasProjectiveDimensionLT_of_ge (X := of R PUnit.{u + 1}) (n := 0) 1 (by omega)),
    inferInstance, hz⟩

private lemma iCx_p (K : Type u) [Field K] {S : MSpc} (it : SIt S) (i : ℤ) :
    Projective ((iCx K it).X i) ∧ Module.Finite (MAlg K S) ((iCx K it).X i) := by
  have pf_eq : ∀ {M N : ModuleCat.{u} (MAlg K S)}, M = N →
      Projective N ∧ Module.Finite (MAlg K S) N →
      Projective M ∧ Module.Finite (MAlg K S) M := fun h hp => by cases h; exact hp
  by_cases h1 : i = -1
  · subst h1
    cases it
    · exact ⟨(pu_pf (MAlg K S)).1, (pu_pf (MAlg K S)).2.1⟩
    · exact mP_pf K S _
    · exact mP_pf K S _
  · by_cases h0 : i = 0
    · subst h0
      cases it
      · exact mP_pf K S _
      · exact ⟨(pu_pf (MAlg K S)).1, (pu_pf (MAlg K S)).2.1⟩
      · exact mP_pf K S _
    · exact pf_eq (itX_o K it h1 h0)
        ⟨(pu_pf (MAlg K S)).1, (pu_pf (MAlg K S)).2.1⟩

private lemma iCx_z (K : Type u) [Field K] {S : MSpc} (it : SIt S) {i : ℤ}
    (h1 : i ≠ -1) (h0 : i ≠ 0) : IsZero ((iCx K it).X i) := by
  change IsZero (itX K it i); rw [itX_o K it h1 h0]; exact (pu_pf _).2.2

private def sCx (K : Type u) [Field K] {S : MSpc} {n : ℕ} (U : Fin n → SIt S) :
    CochainComplex (ModuleCat.{u} (MAlg K S)) ℤ where
  X i := of (MAlg K S) (∀ k : Fin n, (iCx K (U k)).X i)
  d i j := ofHom
    { toFun := fun v k => ((iCx K (U k)).d i j).hom (v k)
      map_add' := fun v1 v2 => funext fun k => map_add _ (v1 k) (v2 k)
      map_smul' := fun a v => funext fun k => map_smul _ a (v k) }
  shape i j hij := by
    rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro v; funext k
    change ((iCx K (U k)).d i j).hom (v k) = 0
    rw [(iCx K (U k)).shape i j hij]; rfl
  d_comp_d' i j l _ _ := by
    rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro v; funext k
    exact congr_hom ((iCx K (U k)).d_comp_d i j l) (v k)

private def si_l (K : Type u) [Field K] {S : MSpc} {n : ℕ} (U : Fin n → SIt S)
    (k : Fin n) : iCx K (U k) ⟶ sCx K U where
  f i := ofHom (LinearMap.single (MAlg K S) (fun l => (iCx K (U l)).X i) k)
  comm' i j _ := by
    rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro x; funext l
    change ((iCx K (U l)).d i j).hom ((Pi.single k x : ∀ m, (iCx K (U m)).X i) l) =
      (Pi.single k (((iCx K (U k)).d i j).hom x) : ∀ m, (iCx K (U m)).X j) l
    by_cases h : l = k
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

private def si_j (K : Type u) [Field K] {S : MSpc} {n : ℕ} (U : Fin n → SIt S)
    (k : Fin n) : sCx K U ⟶ iCx K (U k) where
  f _ := ofHom (LinearMap.proj k)
  comm' _ _ _ := rfl

private lemma si_p (K : Type u) [Field K] {S : MSpc} {n : ℕ} (U : Fin n → SIt S) (k l : Fin n) :
    si_l K U k ≫ si_j K U l = if h : k = l then h ▸ 𝟙 (iCx K (U k)) else 0 := by
  by_cases h : k = l
  · subst h; rw [dif_pos rfl]; ext i x
    change (Pi.single k x : ∀ m, (iCx K (U m)).X i) k = x; simp
  · rw [dif_neg h]; ext i x
    change (Pi.single (M := fun m => (iCx K (U m)).X i) k x) l = 0
    exact Pi.single_eq_of_ne (M := fun m => (iCx K (U m)).X i) (Ne.symm h) x

private lemma si_si (K : Type u) [Field K] {S : MSpc} {n : ℕ} (U : Fin n → SIt S) :
    (∑ k : Fin n, si_j K U k ≫ si_l K U k) = 𝟙 (sCx K U) := by
  ext i v; funext l
  have hsum : ∀ s : Finset (Fin n), ((∑ k ∈ s, si_j K U k ≫ si_l K U k).f i).hom v l =
        ∑ k ∈ s, (Pi.single k (v k) : ∀ m, (iCx K (U m)).X i) l := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, HomologicalComplex.add_f_apply]
      exact congr_arg₂ (· + ·) rfl ih
  rw [hsum univ, sum_eq_single l]
  · simp
  · intro k _ hk; exact Pi.single_eq_of_ne (M := fun m => (iCx K (U m)).X i) (Ne.symm hk) _
  · intro hc; exact (hc (mem_univ l)).elim

private lemma si_pf (K : Type u) [Field K] {S : MSpc} {n : ℕ} (U : Fin n → SIt S) (i : ℤ) :
    Projective ((sCx K U).X i) ∧ Module.Finite (MAlg K S) ((sCx K U).X i) := by
  have hP : Projective ((sCx K U).X i) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr
      (pd_pi (fun k : Fin n => (iCx K (U k)).X i) 0 fun k =>
        projective_iff_hasProjectiveDimensionLT_one.mp (iCx_p K (U k) i).1)
  have _ : ∀ k : Fin n, Module.Finite (MAlg K S) ((iCx K (U k)).X i) :=
    fun k => (iCx_p K (U k) i).2
  exact ⟨hP, Module.Finite.pi⟩

private lemma si_i (K : Type u) [Field K] {S : MSpc} {n : ℕ}
    (U : Fin n → SIt S) {i : ℤ} (h1 : i ≠ -1) (h0 : i ≠ 0) : IsZero ((sCx K U).X i) := by
  rw [IsZero.iff_id_eq_zero, ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro v; funext k
  exact congr_hom ((iCx_z K (U k) h1 h0).eq_of_src (𝟙 _) 0) (v k)

private noncomputable abbrev qFn (A : Type u) [Ring A] : CochainComplex (ModuleCat.{u} A) ℤ ⥤
      HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ)

private lemma mh_sc (K : Type u) [Field K] {S : MSpc} {u v w : Fin S.nV} (c : K)
    (f : of (MAlg K S) (mPj K S u) ⟶ of (MAlg K S) (mPj K S v))
    (g : of (MAlg K S) (mPj K S v) ⟶ of (MAlg K S) (mPj K S w)) : (c • f) ≫ g = c • (f ≫ g) :=
  hom_ext (LinearMap.ext fun x =>
    (congrArg g.hom (algebraMap_smul (MAlg K S) c (f.hom x)).symm).trans
      ((map_smul g.hom _ _).trans (algebraMap_smul (MAlg K S) c _)))

private lemma mp_cs (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV} (c : K)
    (k : of (MAlg K S) (mPj K S u) ⟶ of (MAlg K S) (mPj K S v)) :
    @HSMul.hSMul K _ _ (@instHSMul K _ (Linear.homModule _ _).toSMul) c k = c • k :=
  hom_ext (LinearMap.ext fun x => algebraMap_smul (MAlg K S) c (k.hom x))

private lemma mh_cs (K : Type u) [Field K] {S : MSpc} {u v w : Fin S.nV}
    (f : of (MAlg K S) (mPj K S u) ⟶ of (MAlg K S) (mPj K S v)) (c : K)
    (g : of (MAlg K S) (mPj K S v) ⟶ of (MAlg K S) (mPj K S w)) : f ≫ (c • g) = c • (f ≫ g) := rfl

private lemma mh_ss (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    {φ g : of (MAlg K S) (mPj K S u) ⟶ of (MAlg K S) (mPj K S v)}
    {c : K} (h : φ = c • g) : φ - c • g = 0 :=
  sub_eq_zero.mpr h

private def nSh1 (S : MSpc) : SIt S → SIt S → Prop
  | .pos _, _ => True
  | _, .neg _ => True
  | .neg u1, .pos u0 => ∀ p : VPt S, p.src = u0 → p.dst = u1 → False
  | .neg u1, .arr aj => ∀ p : VPt S, p.src = S.src aj → p.dst = u1 → [aj] <+: p.arrs
  | .arr ai, .pos u0 => ∀ p : VPt S, p.src = u0 → p.dst = S.dst ai → [ai] <:+ p.arrs
  | .arr ai, .arr aj =>
      ∀ p : VPt S, p.src = S.src aj → p.dst = S.dst ai → [ai] <:+ p.arrs ∨ [aj] <+: p.arrs

private lemma fc_sf (K : Type u) [Field K] {S : MSpc} (ai : Fin S.nA)
    {u0 : Fin S.nV} (p : VPt S) (hu : p.src = u0) (hv : p.dst = S.dst ai)
    (hsuf : [ai] <:+ p.arrs) : ∃ h0 : of (MAlg K S) (mPj K S (S.src ai)) ⟶
        of (MAlg K S) (mPj K S u0), hpo K p hu hv = hPt K (vAr ai) ≫ h0 := by
  rcases p with ⟨ps, pd, pa, pc, pv⟩; dsimp only at hu hv hsuf; subst hu hv
  obtain ⟨pre, hpre⟩ := hsuf; subst hpre
  obtain ⟨mid, hm1, hm2⟩ := ch_ap.mp pc
  have hmid : mid = S.src ai := hm2.1.symm; subst hmid
  let qp : VPt S := ⟨ps, S.src ai, pre, hm1, vl_in ⟨[], [ai], rfl⟩ pv⟩
  refine ⟨hPt K qp, ?_⟩
  have hcp0 := hpo_c K (vAr ai) qp rfl rfl rfl rfl
  have hval : isVl S (qp.arrs ++ (vAr ai).arrs) := pv
  rw [dif_pos hval] at hcp0; exact hcp0.symm

private lemma fc_pf (K : Type u) [Field K] {S : MSpc} (aj : Fin S.nA)
    {u1 : Fin S.nV} (p : VPt S) (hu : p.src = S.src aj) (hv : p.dst = u1)
    (hpre : [aj] <+: p.arrs) : ∃ h1 : of (MAlg K S) (mPj K S u1) ⟶
        of (MAlg K S) (mPj K S (S.dst aj)), hpo K p hu hv = h1 ≫ hPt K (vAr aj) := by
  rcases p with ⟨ps, pd, pa, pc, pv⟩; dsimp only at hu hv hpre; subst hu hv
  obtain ⟨suf, hsuf⟩ := hpre; subst hsuf
  let qp : VPt S :=
    ⟨S.dst aj, pd, suf, pc.2, vl_in ⟨[aj], [], by simp⟩ pv⟩
  refine ⟨hPt K qp, ?_⟩
  have hcp0 := hpo_c K qp (vAr aj) rfl rfl rfl rfl
  have hval : isVl S ((vAr aj).arrs ++ qp.arrs) := pv
  rw [dif_pos hval] at hcp0; exact hcp0.symm

private lemma it_sp (K : Type u) [Field K] {S : MSpc} (it1 it2 : SIt S)
    (hns : nSh1 S it1 it2) {k : ℤ} (hk : 0 < k) (f : (qFn (MAlg K S)).obj (iCx K it1) ⟶
      ((qFn (MAlg K S)).obj (iCx K it2))⟦k⟧) : f = 0 := by
  let Q := qFn (MAlg K S)
  let isoS : (Q.obj (iCx K it2))⟦k⟧ ≅ Q.obj ((iCx K it2)⟦k⟧) :=
    (Q.commShiftIso k).symm.app (iCx K it2)
  suffices h0 : ∀ φ : iCx K it1 ⟶ (iCx K it2)⟦k⟧, Nonempty (Homotopy φ 0) by
    let g : Q.obj (iCx K it1) ⟶ Q.obj ((iCx K it2)⟦k⟧) := f ≫ isoS.hom
    obtain ⟨ht⟩ := h0 g.out
    have hgz : g = 0 := by
      rw [← HomotopyCategory.quotient_map_out g]
      exact (HomotopyCategory.quotient_map_eq_zero_iff g.out).mpr ⟨ht⟩
    simpa [g] using congrArg (· ≫ isoS.inv) hgz
  intro φ
  by_cases hk1 : k = 1
  · subst hk1
    let g : (iCx K it1).X (-1) ⟶ (iCx K it2).X 0 := φ.f (-(1 : ℤ))
    have hex : ∃ (h0 : (iCx K it1).X 0 ⟶ (iCx K it2).X 0)
        (h1 : (iCx K it1).X (-1) ⟶ (iCx K it2).X (-1)),
        g = (iCx K it1).d (-1) 0 ≫ h0 + h1 ≫ (iCx K it2).d (-1) 0 := by
      have hd1 : (iCx K it1).d (-1) 0 = iD0 K it1 := by
        dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
      have hd2 : (iCx K it2).d (-1) 0 = iD0 K it2 := by
        dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
      rw [hd1, hd2]
      classical
      have hzz : ∀ (i1 i2 : SIt S), (0 : itX K i1 (-1) ⟶ itX K i2 0) =
            iD0 K i1 ≫ (0 : itX K i1 0 ⟶ itX K i2 0) +
            (0 : itX K i1 (-1) ⟶ itX K i2 (-1)) ≫ iD0 K i2 :=
        fun _ _ => by rw [comp_zero, zero_comp, add_zero]
      cases it1 with
      | pos v => exact ⟨0, 0, ((pu_pf _).2.2.eq_of_src g 0).trans (hzz (.pos v) it2)⟩
      | neg u1 =>
        cases it2 with
        | pos u0 =>
          exact ⟨0, 0, (mh_z0 K hns g).trans (hzz (.neg u1) (.pos u0))⟩
        | neg u0 =>
          exact ⟨0, 0, ((pu_pf _).2.2.eq_of_tgt g 0).trans (hzz (.neg u1) (.neg u0))⟩
        | arr aj =>
          let da : of _ (mPj K S (S.dst aj)) ⟶
            of _ (mPj K S (S.src aj)) := hpo K (vAr aj) rfl rfl
          let g' : of _ (mPj K S u1) ⟶ of _ (mPj K S (S.src aj)) := g
          have hfac : ∀ f : { p : VPt S // p.src = S.src aj ∧ p.dst = u1 },
              ∃ h1, hpo K f.1 f.2.1 f.2.2 = h1 ≫ da :=
            fun f => fc_pf K aj f.1 f.2.1 f.2.2 (hns f.1 f.2.1 f.2.2)
          choose hf hfeq using hfac
          let s1 : of _ (mPj K S u1) ⟶ of _ (mPj K S (S.dst aj)) :=
            ∑ f, (g'.hom (mPE K u1)).1.fn f.1 • hf f
          have hsum : s1 ≫ da = g' := by
            dsimp only [s1]; rw [sum_comp]; refine Eq.trans ?_ (mh_ex K g').symm
            exact sum_congr rfl fun f _ =>
              (mh_sc K _ (hf f) da).trans (congrArg _ (hfeq f).symm)
          refine ⟨0, s1, ?_⟩
          have hz0 : iD0 K (.neg u1) ≫
            (0 : itX K (.neg u1) 0 ⟶ itX K (.arr aj) 0) = 0 := comp_zero
          exact hsum.symm.trans ((zero_add (s1 ≫ da)).symm.trans (congrArg (· + s1 ≫ da) hz0.symm))
      | arr ai =>
        let di : of _ (mPj K S (S.dst ai)) ⟶
          of _ (mPj K S (S.src ai)) := hpo K (vAr ai) rfl rfl
        cases it2 with
        | pos u0 =>
          let g' : of _ (mPj K S (S.dst ai)) ⟶ of _ (mPj K S u0) := g
          have hfac : ∀ f : { p : VPt S // p.src = u0 ∧ p.dst = S.dst ai },
              ∃ h0, hpo K f.1 f.2.1 f.2.2 = di ≫ h0 :=
            fun f => fc_sf K ai f.1 f.2.1 f.2.2 (hns f.1 f.2.1 f.2.2)
          choose hf hfeq using hfac
          let s0 : of _ (mPj K S (S.src ai)) ⟶ of _ (mPj K S u0) :=
            ∑ f, (g'.hom (mPE K (S.dst ai))).1.fn f.1 • hf f
          have hsum : di ≫ s0 = g' := by
            dsimp only [s0]; rw [comp_sum]; refine Eq.trans ?_ (mh_ex K g').symm
            exact sum_congr rfl fun f _ =>
              (mh_cs K di _ (hf f)).trans (congrArg _ (hfeq f).symm)
          refine ⟨s0, 0, ?_⟩
          have hz0 : (0 : itX K (.arr ai) (-1) ⟶ itX K (.pos u0) (-1)) ≫
            iD0 K (.pos u0) = 0 := zero_comp
          exact hsum.symm.trans ((add_zero (di ≫ s0)).symm.trans (congrArg (di ≫ s0 + ·) hz0.symm))
        | neg u0 =>
          exact ⟨0, 0, ((pu_pf _).2.2.eq_of_tgt g 0).trans (hzz (.arr ai) (.neg u0))⟩
        | arr aj =>
          let dj : of _ (mPj K S (S.dst aj)) ⟶
            of _ (mPj K S (S.src aj)) := hpo K (vAr aj) rfl rfl
          let M1i := of (MAlg K S) (mPj K S (S.dst ai))
          let M0i := of (MAlg K S) (mPj K S (S.src ai))
          let M1j := of (MAlg K S) (mPj K S (S.dst aj))
          let M0j := of (MAlg K S) (mPj K S (S.src aj))
          let g' : M1i ⟶ M0j := g
          have hfac : ∀ f : { p : VPt S // p.src = S.src aj ∧ p.dst = S.dst ai },
              ∃ (h0 : M0i ⟶ M0j) (h1 : M1i ⟶ M1j), (hpo K f.1 f.2.1 f.2.2 : M1i ⟶ M0j) =
                  (di ≫ h0 : M1i ⟶ M0j) + (h1 ≫ dj : M1i ⟶ M0j) := fun f => by
            rcases hns f.1 f.2.1 f.2.2 with hs | hp
            · obtain ⟨h0, hh⟩ := fc_sf K ai f.1 f.2.1 f.2.2 hs
              exact ⟨h0, 0, by rw [zero_comp, add_zero]; exact hh⟩
            · obtain ⟨h1, hh⟩ := fc_pf K aj f.1 f.2.1 f.2.2 hp
              exact ⟨0, h1, by rw [comp_zero, zero_add]; exact hh⟩
          choose hf0 hf1 hfeq using hfac
          let c := fun f : { p : VPt S // p.src = S.src aj ∧ p.dst = S.dst ai } =>
            (g'.hom (mPE K (S.dst ai))).1.fn f.1
          let s0 : M0i ⟶ M0j := ∑ f, c f • hf0 f
          let s1 : M1i ⟶ M1j := ∑ f, c f • hf1 f
          have hsum : (di ≫ s0 : M1i ⟶ M0j) + (s1 ≫ dj : M1i ⟶ M0j) = g' := by
            dsimp only [s0, s1]; rw [comp_sum, sum_comp, ← Finset.sum_add_distrib]
            refine Eq.trans ?_ (mh_ex K g').symm
            exact sum_congr rfl fun f _ =>
              (congr_arg₂ (· + ·) (mh_cs K di (c f) (hf0 f))
                (mh_sc K (c f) (hf1 f) dj)).trans
                ((smul_add (c f) (di ≫ hf0 f) (hf1 f ≫ dj)).symm.trans
                  (congrArg (c f • ·) (hfeq f).symm))
          exact ⟨s0, s1, hsum.symm⟩
    obtain ⟨h0, h1, hg⟩ := hex
    let hm : ∀ i j : ℤ, (iCx K it1).X i ⟶ ((iCx K it2)⟦(1 : ℤ)⟧).X j := fun i j =>
      if ha : i = 0 ∧ j = -1 then ha.1 ▸ ha.2 ▸ h0
      else if hb : i = -1 ∧ j = -2 then hb.1 ▸ hb.2 ▸ (-h1)
      else 0
    refine ⟨{
      hom := hm
      zero := fun i j hij => by
        have : j + 1 ≠ i := hij
        simp only [hm, dif_neg (by omega : ¬ (i = 0 ∧ j = -1)),
          dif_neg (by omega : ¬ (i = -1 ∧ j = -2))]
      comm := fun i => by
        rw [HomologicalComplex.zero_f, add_zero]
        by_cases hi1 : i = -1
        · subst hi1
          rw [dNext_eq _ (by omega : (-1 : ℤ) + 1 = 0), prevD_eq _ (by omega : (-2 : ℤ) + 1 = -1)]
          have hm0 : hm 0 (-1) = h0 := by dsimp only [hm]; exact dif_pos ⟨rfl, rfl⟩
          have hm1 : hm (-1) (-2) = -h1 := by simp [hm]
          have hds : ((iCx K it2)⟦(1 : ℤ)⟧).d (-2) (-1) = -(iCx K it2).d (-1) 0 := by
            simp [shiftFunctor_obj_d']
          have ht2 : hm (-1) (-2) ≫ ((iCx K it2)⟦(1 : ℤ)⟧).d (-2) (-1) =
              h1 ≫ (iCx K it2).d (-1) 0 := by
            rw [hm1, hds]; exact (neg_comp _ _).trans
              ((congrArg Neg.neg (comp_neg _ _)).trans (neg_neg _))
          rw [hm0, ht2]; exact hg
        · by_cases hi0 : i = 0
          · subst hi0
            exact (iCx_z K it2 (by omega : (0 : ℤ) + 1 ≠ -1) (by omega)).eq_of_tgt _ _
          · exact (iCx_z K it1 hi1 hi0).eq_of_src _ _ }⟩
  · have hφ0 : φ = 0 := HomologicalComplex.hom_ext _ _ fun i => by
      by_cases hi1 : i = -1
      · subst hi1
        exact (iCx_z K it2 (by omega : (-1 : ℤ) + k ≠ -1) (by omega)).eq_of_tgt _ _
      · by_cases hi0 : i = 0
        · subst hi0
          exact (iCx_z K it2 (by omega : (0 : ℤ) + k ≠ -1) (by omega)).eq_of_tgt _ _
        · exact (iCx_z K it1 hi1 hi0).eq_of_src _ _
    subst hφ0; exact ⟨Homotopy.refl 0⟩

private lemma si_sp (K : Type u) [Field K] {S : MSpc} {n : ℕ}
    (U : Fin n → SIt S) (hns : ∀ i j, nSh1 S (U i) (U j)) {k : ℤ} (hk : 0 < k)
    (f : (qFn (MAlg K S)).obj (sCx K U) ⟶
      ((qFn (MAlg K S)).obj (sCx K U))⟦k⟧) : f = 0 := by
  let Q := qFn (MAlg K S)
  have hid : (∑ i : Fin n, Q.map (si_j K U i) ≫ Q.map (si_l K U i)) =
      𝟙 (Q.obj (sCx K U)) := by
    simp_rw [← Q.map_comp]; rw [← Q.map_sum, si_si, Q.map_id]
  let Sh := shiftFunctor (HomotopyCategory (ModuleCat.{u} (MAlg K S)) (ComplexShape.up ℤ)) k
  have hidS : (∑ j : Fin n, Sh.map (Q.map (si_j K U j)) ≫ Sh.map (Q.map (si_l K U j))) =
      𝟙 (Sh.obj (Q.obj (sCx K U))) := by
    simp_rw [← Sh.map_comp]; rw [← Sh.map_sum, hid, Sh.map_id]
  calc f = (∑ i, Q.map (si_j K U i) ≫ Q.map (si_l K U i)) ≫ f ≫
          (∑ j, Sh.map (Q.map (si_j K U j)) ≫ Sh.map (Q.map (si_l K U j))) := by
          rw [hid, hidS, id_comp, comp_id]
    _ = ∑ i, ∑ j, Q.map (si_j K U i) ≫
          (Q.map (si_l K U i) ≫ f ≫ Sh.map (Q.map (si_j K U j))) ≫
          Sh.map (Q.map (si_l K U j)) := by
          simp only [sum_comp, comp_sum, assoc]; exact Finset.sum_comm
    _ = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
          have hz : Q.map (si_l K U i) ≫ f ≫ Sh.map (Q.map (si_j K U j)) = 0 :=
            it_sp K (U i) (U j) (hns i j) hk _
          rw [hz, zero_comp, comp_zero]

private lemma th_oi {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsStableUnderRetracts]
    {X Y : HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)} (e : X ≅ Y) (hX : P X) : P Y :=
  P.prop_of_isIso e.hom hX

private lemma th_s {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    {X : CochainComplex (ModuleCat.{u} A) ℤ} (k : ℤ) (hX : P ((qFn A).obj X)) :
    P ((qFn A).obj (X⟦k⟧)) :=
  th_oi P (((qFn A).commShiftIso k).symm.app X) (P.le_shift k _ hX)

private lemma th_ce {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    {X Y : CochainComplex (ModuleCat.{u} A) ℤ} (φ : X ⟶ Y)
    (hY : P ((qFn A).obj Y)) (hC : P ((qFn A).obj (mappingCone φ))) : P ((qFn A).obj X) := by
  rcases P.ext_of_isTriangulatedClosed₁' _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ) hY hC with ⟨_, hZ, ⟨e⟩⟩
  exact th_oi P e.symm hZ

private lemma th_c1 {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    {X Y : CochainComplex (ModuleCat.{u} A) ℤ} (φ : X ⟶ Y)
    (hX : P ((qFn A).obj X)) (hC : P ((qFn A).obj (mappingCone φ))) : P ((qFn A).obj Y) := by
  rcases P.ext_of_isTriangulatedClosed₂' _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ) hX hC with ⟨_, hZ, ⟨e⟩⟩
  exact th_oi P e.symm hZ

private lemma th_c2 {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    {X Y : CochainComplex (ModuleCat.{u} A) ℤ} (φ : X ⟶ Y)
    (hX : P ((qFn A).obj X)) (hY : P ((qFn A).obj Y)) : P ((qFn A).obj (mappingCone φ)) := by
  rcases P.ext_of_isTriangulatedClosed₃' _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ) hX hY with ⟨_, hZ, ⟨e⟩⟩
  exact th_oi P e.symm hZ

private lemma th_b {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    {X Y : HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)} (hX : P X) (hY : P Y) :
    P (X ⊞ Y) := by
  rcases P.ext_of_isTriangulatedClosed₂' _
    (Pretriangulated.binaryBiproductTriangle_distinguished X Y) hX hY with ⟨_, hZ, ⟨e⟩⟩
  exact th_oi P e.symm hZ

private def sgAt {A : Type u} [Ring A] (M : ModuleCat.{u} A) (b : ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ where
  X i := if i = b then M else of A PUnit.{u + 1}
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

private def cIso {A : Type u} [Ring A] {C D : CochainComplex (ModuleCat.{u} A) ℤ}
    (e : ∀ i : ℤ, C.X i ≅ D.X i)
    (hcm1 : ∀ i : ℤ, C.d i (i + 1) ≫ (e (i + 1)).hom = (e i).hom ≫ D.d i (i + 1)) : C ≅ D :=
  HomologicalComplex.Hom.isoOfComponents e fun i j hij => by
    have hj : j = i + 1 := hij.symm; subst hj; exact (hcm1 i).symm

private lemma si_s1 {A : Type u} [Ring A] (M : ModuleCat.{u} A) (b : ℤ) :
    Nonempty ((sgAt M 0)⟦-b⟧ ≅ sgAt M b) := by
  refine ⟨cIso (fun i => ?_) (fun i => ?_)⟩
  · change (if i + -b = 0 then M else of A PUnit.{u + 1}) ≅
      (if i = b then M else of A PUnit.{u + 1})
    by_cases h : i = b
    · subst h; simp only [add_neg_cancel, ↓reduceIte]; exact Iso.refl M
    · have hne : i + -b ≠ 0 := by omega
      simp only [if_neg hne, if_neg h]; exact Iso.refl _
  · have hd : ((sgAt M 0)⟦-b⟧).d i (i + 1) = 0 := by
      rw [shiftFunctor_obj_d']; have h0 : (sgAt M 0).d (i + -b) ((i + 1) + -b) = 0 := rfl
      rw [h0, Units.smul_def]; exact zsmul_zero _
    have hd2 : (sgAt M b).d i (i + 1) = 0 := rfl
    rw [hd, hd2, zero_comp, comp_zero]

private lemma si_pi {A : Type u} [Ring A] (M N : ModuleCat.{u} A) :
    Nonempty ((qFn A).obj (sgAt (of A (M × N)) 0) ≅
      (qFn A).obj (sgAt M 0) ⊞ (qFn A).obj (sgAt N 0)) := by
  let Q := qFn A
  let mkS : ∀ {U V : ModuleCat.{u} A}, (U ⟶ V) → (sgAt U 0 ⟶ sgAt V 0) :=
    fun {U V} g =>
    { f := fun i => if h : i = 0 then
        eqToHom (by dsimp only [sgAt]; rw [if_pos h]) ≫ g ≫
          eqToHom (by dsimp only [sgAt]; rw [if_pos h])
      else 0
      comm' := fun i j _ => by
        have h1 : (sgAt U 0).d i j = 0 := rfl
        have h2 : (sgAt V 0).d i j = 0 := rfl
        rw [h1, h2, comp_zero, zero_comp] }
  let f1 := mkS (ofHom (LinearMap.fst A M N) : of A (M × N) ⟶ M)
  let f2 := mkS (ofHom (LinearMap.snd A M N) : of A (M × N) ⟶ N)
  let i1 := mkS (ofHom (LinearMap.inl A M N) : M ⟶ of A (M × N))
  let i2 := mkS (ofHom (LinearMap.inr A M N) : N ⟶ of A (M × N))
  have sz : ∀ {U : ModuleCat.{u} A} {i : ℤ}, i ≠ 0 → IsZero ((sgAt U 0).X i) := fun h => by
    dsimp only [sgAt]; rw [if_neg h]; exact (pu_pf A).2.2
  have h11 : i1 ≫ f1 = 𝟙 _ := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases h : i = 0
    · subst h; rfl
    · exact (sz h).eq_of_src _ _
  have h22 : i2 ≫ f2 = 𝟙 _ := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases h : i = 0
    · subst h; rfl
    · exact (sz h).eq_of_src _ _
  have h12 : i1 ≫ f2 = 0 := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases h : i = 0
    · subst h; rfl
    · exact (sz h).eq_of_src _ _
  have h21 : i2 ≫ f1 = 0 := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases h : i = 0
    · subst h; rfl
    · exact (sz h).eq_of_src _ _
  have htot : f1 ≫ i1 + f2 ≫ i2 = 𝟙 _ := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases h : i = 0
    · subst h; rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; rintro ⟨m, n⟩
      exact Prod.ext (add_zero m) (zero_add n)
    · exact (sz h).eq_of_src _ _
  exact ⟨{
    hom := biprod.lift (Q.map f1) (Q.map f2)
    inv := biprod.desc (Q.map i1) (Q.map i2)
    hom_inv_id := by
      rw [biprod.lift_desc, ← Q.map_comp, ← Q.map_comp, ← Q.map_add, htot, Q.map_id]
    inv_hom_id := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp only [assoc, biprod.inl_desc_assoc, biprod.lift_fst,
            ← Q.map_comp, h11, Q.map_id, comp_id, biprod.inl_fst]; rfl
        · simp only [assoc, biprod.inl_desc_assoc, biprod.lift_snd,
            ← Q.map_comp, h12, Q.map_zero, id_comp, biprod.inl_snd]
      · apply biprod.hom_ext
        · simp only [assoc, biprod.inr_desc_assoc, biprod.lift_fst,
            ← Q.map_comp, h21, Q.map_zero, id_comp, biprod.inr_fst]
        · simp only [assoc, biprod.inr_desc_assoc, biprod.lift_snd,
            ← Q.map_comp, h22, Q.map_id, comp_id, biprod.inr_snd]; rfl }⟩

private lemma th_sp {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts] : ∀ (m : ℕ) (F : Fin m → ModuleCat.{u} A),
      (∀ k, P ((qFn A).obj (sgAt (F k) 0))) → P ((qFn A).obj (sgAt (of A (∀ k : Fin m, F k)) 0))
  | 0, F, _ => by
    have hz : IsZero ((qFn A).obj (sgAt (of A (∀ k : Fin 0, F k)) 0)) := by
      rw [IsZero.iff_id_eq_zero, ← (qFn A).map_id]
      have hid0 : 𝟙 (sgAt (of A (∀ k : Fin 0, F k)) 0) = 0 :=
        HomologicalComplex.hom_ext _ _ fun i => by
          by_cases h : i = 0
          · subst h; rw [ModuleCat.hom_ext_iff]; apply LinearMap.ext; intro _; funext k
            exact Fin.elim0 k
          · have hz' : IsZero ((sgAt (of A (∀ k : Fin 0, F k)) 0).X i) := by
              dsimp only [sgAt]; rw [if_neg h]; exact (pu_pf A).2.2
            exact hz'.eq_of_src _ _
      rw [hid0, Functor.map_zero]
    exact P.prop_of_isZero hz
  | m + 1, F, hF => by
    have htail := th_sp P m (fun k => F k.succ) (fun k => hF k.succ)
    obtain ⟨eB⟩ := si_pi (F 0) (of A (∀ k : Fin m, F k.succ))
    have hpr := th_oi P eB.symm (th_b P (hF 0) htail)
    let eL : (F 0 × (∀ k : Fin m, F k.succ)) ≃ₗ[A] (∀ k : Fin (m + 1), F k) :=
      { toFun := fun p k => Fin.cases p.1 p.2 k
        invFun := fun v => (v 0, fun k => v k.succ)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => funext fun k => Fin.cases rfl (fun _ => rfl) k
        map_add' := fun _ _ => funext fun k => Fin.cases rfl (fun _ => rfl) k
        map_smul' := fun _ _ => funext fun k => Fin.cases rfl (fun _ => rfl) k }
    let eC : sgAt (of A (F 0 × (∀ k : Fin m, F k.succ))) 0 ≅
        sgAt (of A (∀ k : Fin (m + 1), F k)) 0 :=
      cIso (fun i => by
        dsimp only [sgAt]; by_cases h : i = 0
        · subst h; simp only [↓reduceIte]; exact eL.toModuleIso
        · simp only [if_neg h]; exact Iso.refl _)
        (fun _ => by simp [sgAt])
    exact th_oi P ((qFn A).mapIso eC) hpr

private lemma th_sf {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts] (hA : P ((qFn A).obj (sgAt (of A A) 0)))
    (M : ModuleCat.{u} A) (hPM : Projective M) (hFM : Module.Finite A M) (b : ℤ) :
    P ((qFn A).obj (sgAt M b)) := by
  classical
  have _ : Module.Finite A M := hFM
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let eF := Fintype.equivFin s
  let π : (Fin (card s) → A) →ₗ[A] M :=
    { toFun := fun c => ∑ k, c k • (eF.symm k : M)
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul] }
  have hsj : Surjective π := fun m => by
    have hm : m ∈ Submodule.span A (s : Set M) := by rw [hs]; trivial
    exact span_induction
      (fun x hx => ⟨Pi.single (eF ⟨x, hx⟩) 1, by simp [π, Pi.single_apply]⟩)
      ⟨0, by simp [π]⟩
      (fun _ _ _ _ ⟨c1, h1⟩ ⟨c2, h2⟩ => ⟨c1 + c2, by rw [map_add, h1, h2]⟩)
      (fun a _ _ ⟨c, h⟩ => ⟨a • c, by rw [map_smul, h]⟩) hm
  obtain ⟨σ, hσ⟩ := pr_l hPM (ofHom π) hsj (𝟙 M)
  have hfree := th_sp P (card s) (fun _ => of A A) (fun _ => hA)
  let iC : sgAt M 0 ⟶ sgAt (of A (Fin (card s) → A)) 0 :=
    { f := fun i => if h : i = 0 then
        eqToHom (by dsimp only [sgAt]; rw [if_pos h]) ≫ σ ≫
          eqToHom (by dsimp only [sgAt]; rw [if_pos h]) else 0
      comm' := fun _ _ _ => by simp [sgAt] }
  let rC : sgAt (of A (Fin (card s) → A)) 0 ⟶ sgAt M 0 :=
    { f := fun i => if h : i = 0 then
        eqToHom (by dsimp only [sgAt]; rw [if_pos h]) ≫ ofHom π ≫
          eqToHom (by dsimp only [sgAt]; rw [if_pos h]) else 0
      comm' := fun _ _ _ => by simp [sgAt] }
  have hretC : iC ≫ rC = 𝟙 _ := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases h : i = 0
    · subst h; dsimp only [iC, rC, HomologicalComplex.comp_f, HomologicalComplex.id_f]
      simp only [↓reduceDIte]; exact hσ
    · have hz' : IsZero ((sgAt M 0).X i) := by
        dsimp only [sgAt]; rw [if_neg h]; exact (pu_pf A).2.2
      exact hz'.eq_of_src _ _
  have hM0 : P ((qFn A).obj (sgAt M 0)) :=
    P.prop_of_retract
      { i := (qFn A).map iC, r := (qFn A).map rC
        retract := by rw [← (qFn A).map_comp, hretC, (qFn A).map_id] } hfree
  obtain ⟨eS⟩ := si_s1 M b
  exact th_oi P ((qFn A).mapIso eS) (th_s P (-b) hM0)

private def trBl {A : Type u} [Ring A] (C : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ where
  X i := if i < b then C.X i else of A PUnit.{u + 1}
  d i j :=
    if hi : i < b then
      if hj : j < b then eqToHom (if_pos hi) ≫ C.d i j ≫ eqToHom (if_pos hj).symm
      else 0
    else 0
  shape i j hij := by
    by_cases hi : i < b
    · by_cases hj : j < b
      · rw [dif_pos hi, dif_pos hj, C.shape i j hij, zero_comp, comp_zero]
      · rw [dif_pos hi, dif_neg hj]
    · rw [dif_neg hi]
  d_comp_d' i j k _ _ := by
    by_cases hi : i < b
    · by_cases hj : j < b
      · by_cases hk : k < b
        · simp [dif_pos hi, dif_pos hj, dif_pos hk]
        · simp [dif_pos hi, dif_pos hj, dif_neg hk]
      · simp [dif_pos hi, dif_neg hj]
    · simp [dif_neg hi]

private lemma mc_tb {A : Type u} [Ring A]
    (C : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ) (hgt : ∀ i : ℤ, b < i → IsZero (C.X i)) :
    ∃ φ : (trBl C b)⟦(-1 : ℤ)⟧ ⟶ sgAt (C.X b) b, Nonempty (mappingCone φ ≅ C) := by
  let F := (trBl C b)⟦(-1 : ℤ)⟧
  let G := sgAt (C.X b) b
  let φf : ∀ i : ℤ, F.X i ⟶ G.X i := fun i =>
    if h : i = b then
      eqToHom (by change (if i + -1 < b then C.X (i + -1) else _) = C.X (b - 1)
                  rw [if_pos (by omega), (by omega : i + -1 = b - 1)]) ≫
        C.d (b - 1) b ≫
        eqToHom (by change C.X b = (if i = b then C.X b else _); rw [if_pos h])
    else 0
  let φ' : F ⟶ G :=
    { f := φf
      comm' := fun i j hij => by
        have hj : j = i + 1 := hij.symm; subst hj
        have hGd : G.d i (i + 1) = 0 := rfl
        rw [hGd, comp_zero]
        by_cases h : i + 1 = b
        · have hi1 : i + -1 < b := by omega
          have hi2 : (i + 1) + -1 < b := by omega
          have hFd : F.d i (i + 1) = -(trBl C b).d (i + -1) ((i + 1) + -1) := by
            simp [F, shiftFunctor_obj_d']
          have hneg : F.d i (i + 1) ≫ φf (i + 1) =
              -((trBl C b).d (i + -1) ((i + 1) + -1) ≫ φf (i + 1)) :=
            (congrArg (· ≫ φf (i + 1)) hFd).trans (neg_comp _ _)
          have hzr : (trBl C b).d (i + -1) ((i + 1) + -1) ≫ φf (i + 1) = 0 := by
            have hgen0 : ∀ (p q : ℤ) (hp : p < b) (hq : q < b) (eqb : q = b - 1)
                (e0 : (if p < b then C.X p else of A PUnit.{u + 1}) = C.X p)
                (e1 : (if q < b then C.X q else of A PUnit.{u + 1}) = C.X (b - 1))
                (e2 : C.X b = G.X (i + 1)),
                (eqToHom e0 ≫ C.d p q ≫ eqToHom (if_pos hq).symm) ≫
                  (eqToHom e1 ≫ C.d (b - 1) b ≫ eqToHom e2) = 0 := by
              rintro p _ _ _ rfl _ _ _; simp
            dsimp only [trBl, φf]; rw [dif_pos hi1, dif_pos hi2, dif_pos h]
            exact hgen0 (i + -1) ((i + 1) + -1) hi1 hi2 (by omega) _ _ _
          exact ((hneg.trans (congrArg Neg.neg hzr)).trans neg_zero).symm
        · dsimp only [φf]; rw [dif_neg h, comp_zero] }
  let K := mappingCone φ'
  let toC : ∀ i : ℤ, K.X i ⟶ C.X i := fun i =>
    if hi : i < b then
      (mappingCone.fst φ').1.v i (i + 1) rfl ≫
        eqToHom (by change (if (i + 1) + -1 < b then C.X ((i + 1) + -1) else _) = C.X i
                    rw [if_pos (by omega), (by omega : (i + 1) + -1 = i)])
    else if hb : i = b then
      (mappingCone.snd φ').v i i (add_zero i) ≫
        eqToHom (by change (if i = b then C.X b else _) = C.X i; rw [if_pos hb, hb])
    else 0
  let fromC : ∀ i : ℤ, C.X i ⟶ K.X i := fun i =>
    if hi : i < b then
      eqToHom (by change C.X i = (if (i + 1) + -1 < b then C.X ((i + 1) + -1) else _)
                  rw [if_pos (by omega), (by omega : (i + 1) + -1 = i)]) ≫
        (mappingCone.inl φ').v (i + 1) i (by omega)
    else if hb : i = b then
      eqToHom (by change C.X i = (if i = b then C.X b else _); rw [if_pos hb, hb]) ≫
        (mappingCone.inr φ').f i
    else 0
  have hiso : ∀ i : ℤ, toC i ≫ fromC i = 𝟙 (K.X i) ∧ fromC i ≫ toC i = 𝟙 (C.X i) := fun i => by
    have hidK := mappingCone.id_X φ' i (i + 1) rfl
    by_cases hi : i < b
    · have hGz : IsZero (G.X i) := by
        dsimp only [G, sgAt]; rw [if_neg (by omega)]; exact (pu_pf A).2.2
      have hs0 : (mappingCone.snd φ').v i i (add_zero i) = 0 := hGz.eq_of_tgt _ _
      exact ⟨by dsimp only [toC, fromC]; rw [dif_pos hi, dif_pos hi]
                simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
                simpa [hs0] using hidK,
             by dsimp only [toC, fromC]; rw [dif_pos hi, dif_pos hi]
                simp [assoc, mappingCone.inl_v_fst_v_assoc]⟩
    · by_cases hb : i = b
      · have hFz : IsZero (F.X (i + 1)) := by
          change IsZero (if (i + 1) + -1 < b then _ else _)
          rw [if_neg (by omega)]; exact (pu_pf A).2.2
        have hf0 : (mappingCone.fst φ').1.v i (i + 1) rfl = 0 := hFz.eq_of_tgt _ _
        exact ⟨by dsimp only [toC, fromC]; rw [dif_neg hi, dif_pos hb, dif_neg hi, dif_pos hb]
                  simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
                  simpa [hf0] using hidK,
               by dsimp only [toC, fromC]; rw [dif_neg hi, dif_pos hb, dif_neg hi, dif_pos hb]
                  simp [assoc, mappingCone.inr_f_snd_v_assoc]⟩
      · have hFz : IsZero (F.X (i + 1)) := by
          change IsZero (if (i + 1) + -1 < b then _ else _)
          rw [if_neg (by omega)]; exact (pu_pf A).2.2
        have hGz : IsZero (G.X i) := by
          dsimp only [G, sgAt]; rw [if_neg hb]; exact (pu_pf A).2.2
        have hf0 : (mappingCone.fst φ').1.v i (i + 1) rfl = 0 := hFz.eq_of_tgt _ _
        have hs0 : (mappingCone.snd φ').v i i (add_zero i) = 0 := hGz.eq_of_tgt _ _
        have hKz : IsZero (K.X i) := by
          rw [IsZero.iff_id_eq_zero, ← hidK, hf0, hs0]; simp
        exact ⟨hKz.eq_of_src _ _, (hgt i (by omega)).eq_of_src _ _⟩
  refine ⟨φ', ⟨cIso (fun i => ⟨toC i, fromC i, (hiso i).1, (hiso i).2⟩) fun i => ?_⟩⟩
  have _ : IsIso (fromC i) := ⟨toC i, (hiso i).2, (hiso i).1⟩
  rw [← cancel_epi (fromC i), ← assoc, ← assoc, (hiso i).2, id_comp]
  by_cases hi1 : i + 1 < b
  · have hi : i < b := by omega
    dsimp only [fromC, toC]; rw [dif_pos hi, dif_pos hi1]; simp only [assoc]
    rw [mappingCone.inl_v_d_assoc φ' (i + 1) i (i + 2) (by omega) (by omega)]
    have hφ0 : φ'.f (i + 1) = 0 := dif_neg (by omega)
    have hFd : F.d (i + 1) (i + 2) = -(trBl C b).d ((i + 1) + -1) ((i + 2) + -1) := by
      simp [F, shiftFunctor_obj_d']
    let inlV := (mappingCone.inl φ').v (i + 2) (i + 1) (by omega)
    have hkill : -(F.d (i + 1) (i + 2) ≫ inlV) =
        (trBl C b).d ((i + 1) + -1) ((i + 2) + -1) ≫ inlV :=
      (congrArg Neg.neg ((congrArg (· ≫ inlV) hFd).trans (neg_comp _ _))).trans
        (neg_neg _)
    have htb : (trBl C b).d ((i + 1) + -1) ((i + 2) + -1) =
        eqToHom (if_pos (by omega)) ≫ C.d ((i + 1) + -1) ((i + 2) + -1) ≫
          eqToHom (if_pos (by omega)).symm := by
      dsimp only [trBl]; rw [dif_pos (by omega), dif_pos (by omega)]
    rw [hφ0, zero_comp, zero_sub, neg_comp]; have hkl2 : -(F.d (i + 1) (i + 2) ≫ inlV ≫
          (mappingCone.fst φ').1.v (i + 1) (i + 1 + 1) rfl ≫
          eqToHom (by change (if (i + 1 + 1) + -1 < b then C.X ((i + 1 + 1) + -1) else _) =
                        C.X (i + 1)
                      rw [if_pos (by omega)]; exact congrArg C.X (add_neg_cancel_right (i +
                        1) 1))) =
        (trBl C b).d ((i + 1) + -1) ((i + 2) + -1) ≫
          eqToHom (by change (if (i + 2) + -1 < b then C.X ((i + 2) + -1) else _) = C.X (i + 1)
                      rw [if_pos (by omega)]; exact congrArg C.X (by omega)) := by
      have hi12 : i + 1 + 1 = i + 2 := by omega
      have hfst : ∀ (q : ℤ) (hq : i + 1 + 1 = q) (hX : F.X q = C.X (i + 1)),
          (mappingCone.inl φ').v q (i + 1) (by rw [← hq]; omega) ≫
            (mappingCone.fst φ').1.v (i + 1) (i + 1 + 1) rfl ≫
            eqToHom (hq.symm ▸ hX) = eqToHom hX := by
        intro q hq hX; subst hq
        exact mappingCone.inl_v_fst_v_assoc φ' (i + 1 + 1) (i + 1) (by omega) _
      rw [← assoc (F.d (i + 1) (i + 2)), ← neg_comp, hkill]; exact (assoc _ _ _).trans
        (congrArg ((trBl C b).d ((i + 1) + -1) ((i + 2) + -1) ≫ ·)
          (hfst (i + 2) hi12 _))
    refine (congrArg (_ ≫ ·) hkl2).trans ?_
    have hgen : ∀ (p q : ℤ) (ep : p = i) (eq' : q = i + 1) (hp : p < b) (hq : q < b)
        (e0 : C.X i = (if p < b then C.X p else of A PUnit.{u + 1}))
        (e1 : (if q < b then C.X q else of A PUnit.{u + 1}) = C.X (i + 1)),
        eqToHom e0 ≫
          ((eqToHom (if_pos hp) ≫ C.d p q ≫ eqToHom (if_pos hq).symm) ≫ eqToHom e1) =
          C.d i (i + 1) := by
      rintro _ _ rfl rfl _ _ _ _; simp
    rw [htb]
    exact hgen ((i + 1) + -1) ((i + 2) + -1) (by omega) (by omega) (by omega) (by omega) _ _
  · by_cases hib : i + 1 = b
    · have hi : i < b := by omega
      dsimp only [fromC, toC]; rw [dif_pos hi, dif_neg hi1, dif_pos hib]; simp only [assoc]
      rw [mappingCone.inl_v_d_assoc φ' (i + 1) i (i + 2) (by omega) (by omega)]
      have hFz2 : IsZero (F.X (i + 2)) := by
        change IsZero (if (i + 2) + -1 < b then _ else _)
        rw [if_neg (by omega)]; exact (pu_pf A).2.2
      rw [hFz2.eq_of_tgt (F.d (i + 1) (i + 2)) 0, zero_comp, sub_zero,
        assoc, mappingCone.inr_f_snd_v_assoc]
      dsimp only [φ', φf]; rw [dif_pos hib]; subst hib
      have htr : ∀ (p q : ℤ) (hp : p = i) (hq : q = i + 1),
          eqToHom (congrArg C.X hp.symm) ≫ C.d p q ≫ eqToHom (congrArg C.X hq) =
            C.d i (i + 1) := fun _ _ hp hq => by subst hp hq; simp
      simpa only [assoc, eqToHom_trans_assoc, eqToHom_trans] using
        htr (i + 1 - 1) (i + 1) (by omega) rfl
    · exact (hgt (i + 1) (by omega)).eq_of_tgt _ _

private lemma th_ab {A : Type u} [Ring A]
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    [P.IsTriangulated] [P.IsStableUnderRetracts] (hA : P ((qFn A).obj (sgAt (of A A) 0)))
    (C : CochainComplex (ModuleCat.{u} A) ℤ)
    (hpf : ∀ i : ℤ, Projective (C.X i) ∧ Module.Finite A (C.X i))
    (hbdd : ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (C.X i)) : P ((qFn A).obj C) := by
  suffices hind : ∀ (len : ℕ) (D : CochainComplex (ModuleCat.{u} A) ℤ),
      (∀ i : ℤ, Projective (D.X i) ∧ Module.Finite A (D.X i)) →
      ∀ a b : ℤ, b < a + (len : ℤ) →
      (∀ i : ℤ, (i < a ∨ b < i) → IsZero (D.X i)) → P ((qFn A).obj D) by
    obtain ⟨a, b, hab⟩ := hbdd
    exact hind (Int.toNat (b - a + 1)) C hpf a b (by omega) hab
  intro len; induction len with
  | zero =>
    intro D _ a b hba hD
    have hz : IsZero ((qFn A).obj D) := by
      rw [IsZero.iff_id_eq_zero, ← (qFn A).map_id]
      have hid0 : 𝟙 D = 0 := HomologicalComplex.hom_ext _ _ fun i =>
        (hD i (by omega)).eq_of_src _ _
      rw [hid0, Functor.map_zero]
    exact P.prop_of_isZero hz
  | succ len ih =>
    intro D hDpf a b hba hD
    obtain ⟨φ, ⟨eC⟩⟩ := mc_tb D b (fun i hi => hD i (inr hi))
    have pf_eq : ∀ {M N : ModuleCat.{u} A}, M = N →
        Projective N ∧ Module.Finite A N → Projective M ∧ Module.Finite A M :=
      fun h hp => by cases h; exact hp
    have hTpf : ∀ i : ℤ, Projective ((trBl D b).X i) ∧
        Module.Finite A ((trBl D b).X i) := fun i => by
      by_cases hi : i < b
      · exact pf_eq (if_pos hi) (hDpf i)
      · exact pf_eq (if_neg hi) ⟨(pu_pf A).1, (pu_pf A).2.1⟩
    have hTbdd : ∀ i : ℤ, (i < a ∨ b - 1 < i) → IsZero ((trBl D b).X i) := fun i hi => by
      dsimp only [trBl]; by_cases hlt : i < b
      · rw [if_pos hlt]; exact hD i (inl (by omega))
      · rw [if_neg hlt]; exact (pu_pf A).2.2
    have hT := ih (trBl D b) hTpf a (b - 1) (by omega) hTbdd
    have hG := th_sf P hA (D.X b) (hDpf b).1 (hDpf b).2 b
    exact th_oi P ((qFn A).mapIso eC) (th_c2 P φ (th_s P (-1) hT) hG)

private lemma mP_si (K : Type u) [Field K] (S : MSpc) :
    Nonempty ((of (MAlg K S) (∀ u : Fin S.nV, mPj K S u)) ≅
      of (MAlg K S) (MAlg K S)) := by
  let e : (∀ u : Fin S.nV, mPj K S u) ≃ₗ[MAlg K S] MAlg K S :=
    { toFun := fun v => ∑ u : Fin S.nV, (v u).1
      invFun := fun a u => ⟨a * mBs (vId u), fun p hp => by rw [mm_id, if_neg hp]⟩
      left_inv := fun v => funext fun u => Subtype.ext (m_ex fun p => by
        rw [mm_id, m_su]
        by_cases hp : p.src = u
        · rw [if_pos hp]; refine sum_eq_single u ?_ ?_
          · intro u' _ hu'; exact (v u').2 p (fun hc => hu' (hc.symm.trans hp))
          · intro hc; exact (hc (mem_univ u)).elim
        · rw [if_neg hp]; exact ((v u).2 p hp).symm)
      right_inv := fun a => m_ex fun p => by
        rw [m_su, sum_eq_single p.src]
        · rw [mm_id, if_pos rfl]
        · intro u _ hu; rw [mm_id, if_neg (Ne.symm hu)]
        · intro hc; exact (hc (mem_univ _)).elim
      map_add' := fun v1 v2 => m_ex fun p => by
        rw [m_su, m_ad, m_su, m_su, ← Finset.sum_add_distrib]; exact sum_congr rfl fun u _ => rfl
      map_smul' := fun b v => by
        change (∑ u : Fin S.nV, b * (v u).1) = b * ∑ u, (v u).1; rw [Finset.mul_sum] }
  exact ⟨e.toModuleIso⟩

private lemma ip_sg (K : Type u) [Field K] {S : MSpc} (v : Fin S.nV) :
    Nonempty (iCx K (.pos v) ≅ sgAt (of (MAlg K S) (mPj K S v)) 0) := by
  refine ⟨cIso (fun i => ?_) (fun i => ?_)⟩
  · change itX K (.pos v) i ≅ (if i = 0 then _ else _)
    by_cases h0 : i = 0
    · subst h0; rw [if_pos rfl]; exact Iso.refl _
    · by_cases h1 : i = -1
      · subst h1; rw [if_neg h0]; exact Iso.refl _
      · rw [itX_o K (.pos v) h1 h0, if_neg h0]
  · have hd : (iCx K (.pos v)).d i (i + 1) = 0 := by
      dsimp only [iCx, iD0]; split_ifs with h
      · rcases h with ⟨rfl, _⟩; rfl
      · rfl
    have hd2 : (sgAt (of (MAlg K S) (mPj K S v)) 0).d i (i + 1) = 0 := rfl
    rw [hd, hd2, zero_comp, comp_zero]

private lemma in_sh (K : Type u) [Field K] {S : MSpc} (v : Fin S.nV) :
    Nonempty ((iCx K (.neg v))⟦(-1 : ℤ)⟧ ≅ iCx K (.pos v)) := by
  refine ⟨cIso (fun i => ?_) (fun i => ?_)⟩
  · change itX K (.neg v) (i + -1) ≅ itX K (.pos v) i
    by_cases h0 : i = 0
    · subst h0; exact Iso.refl _
    · by_cases h1 : i = -1
      · subst h1; exact Iso.refl _
      · have hn1 : i + -1 ≠ -1 := by omega
        by_cases h11 : i = 1
        · subst h11; exact Iso.refl _
        · have hn0 : i + -1 ≠ 0 := by omega
          rw [itX_o K (.neg v) hn1 hn0, itX_o K (.pos v) h1 h0]
  · have hd1 : ((iCx K (.neg v))⟦(-1 : ℤ)⟧).d i (i + 1) = 0 := by
      rw [shiftFunctor_obj_d']; have h0 : (iCx K (.neg v)).d (i + -1) ((i + 1) + -1) = 0 := by
        by_cases hi0 : i = 0
        · subst hi0; dsimp only [iCx, iD0]; exact dif_pos ⟨rfl, rfl⟩
        · dsimp only [iCx]; exact dif_neg fun hc => hi0 (by
            have h1 : i + -1 = -1 := hc.1; omega)
      rw [h0, Units.smul_def]; exact zsmul_zero _
    have hd2 : (iCx K (.pos v)).d i (i + 1) = 0 := by
      dsimp only [iCx, iD0]; split_ifs with h
      · rcases h with ⟨rfl, _⟩; rfl
      · rfl
    rw [hd1, hd2, zero_comp, comp_zero]

private lemma ia_cn (K : Type u) [Field K] {S : MSpc} (a : Fin S.nA) :
    ∃ φ : sgAt (of (MAlg K S) (mPj K S (S.dst a))) 0 ⟶
        sgAt (of (MAlg K S) (mPj K S (S.src a))) 0, Nonempty (mappingCone φ ≅ iCx K (.arr a)) := by
  let F := sgAt (of (MAlg K S) (mPj K S (S.dst a))) 0
  let G := sgAt (of (MAlg K S) (mPj K S (S.src a))) 0
  let da : of _ (mPj K S (S.dst a)) ⟶
    of _ (mPj K S (S.src a)) := hPt K (vAr a)
  let φ : F ⟶ G :=
    { f := fun i => if h : i = 0 then
        eqToHom (if_pos h) ≫ da ≫ eqToHom (if_pos h).symm else 0
      comm' := fun i j _ => by
        have h1 : F.d i j = 0 := rfl; have h2 : G.d i j = 0 := rfl
        rw [h1, h2, comp_zero, zero_comp] }
  let M := mappingCone φ
  let toI : ∀ i : ℤ, M.X i ⟶ (iCx K (.arr a)).X i := fun i =>
    if h1 : i = -1 then
      (mappingCone.fst φ).1.v i 0 (by omega) ≫ eqToHom (by subst h1; rfl)
    else if h0 : i = 0 then
      (mappingCone.snd φ).v i i (add_zero i) ≫ eqToHom (by subst h0; rfl)
    else 0
  let fromI : ∀ i : ℤ, (iCx K (.arr a)).X i ⟶ M.X i := fun i =>
    if h1 : i = -1 then
      eqToHom (by subst h1; rfl) ≫ (mappingCone.inl φ).v 0 i (by omega)
    else if h0 : i = 0 then
      eqToHom (by subst h0; rfl) ≫ (mappingCone.inr φ).f i
    else 0
  have hiso : ∀ i : ℤ, toI i ≫ fromI i = 𝟙 (M.X i) ∧ fromI i ≫ toI i = 𝟙 _ := fun i => by
    have hidM := mappingCone.id_X φ i (i + 1) rfl
    by_cases h1 : i = -1
    · subst h1
      have hs0 : (mappingCone.snd φ).v (-1) (-1) (add_zero _) = 0 :=
        (pu_pf _).2.2.eq_of_tgt _ _
      exact ⟨by dsimp [toI, fromI]; simpa [hs0] using hidM,
        by dsimp [toI, fromI]; simp⟩
    · by_cases h0 : i = 0
      · subst h0
        have hf0 : (mappingCone.fst φ).1.v 0 1 rfl = 0 :=
          (pu_pf _).2.2.eq_of_tgt _ _
        exact ⟨by dsimp [toI, fromI]; simpa [hf0] using hidM,
          by dsimp [toI, fromI]; simp⟩
      · have hFz : IsZero (F.X (i + 1)) := by
          dsimp only [F, sgAt]; rw [if_neg (by omega)]; exact (pu_pf _).2.2
        have hGz : IsZero (G.X i) := by
          dsimp only [G, sgAt]; rw [if_neg h0]; exact (pu_pf _).2.2
        have hf0 : (mappingCone.fst φ).1.v i (i + 1) rfl = 0 := hFz.eq_of_tgt _ _
        have hs0 : (mappingCone.snd φ).v i i (add_zero i) = 0 := hGz.eq_of_tgt _ _
        have hMz : IsZero (M.X i) := by
          rw [IsZero.iff_id_eq_zero, ← hidM, hf0, hs0]; simp
        exact ⟨hMz.eq_of_src _ _, (iCx_z K (.arr a) h1 h0).eq_of_src _ _⟩
  refine ⟨φ, ⟨cIso (fun i => ⟨toI i, fromI i, (hiso i).1, (hiso i).2⟩) fun i => ?_⟩⟩
  by_cases h1 : i = -1
  · subst h1
    have _ : IsIso (fromI (-1)) := ⟨toI (-1), (hiso (-1)).2, (hiso (-1)).1⟩
    rw [← cancel_epi (fromI (-1)), ← assoc, ← assoc, (hiso (-1)).2, id_comp]
    have hfI : fromI (-1) = (mappingCone.inl φ).v 0 (-1) (by omega) := by
      dsimp only [fromI]; rw [dif_pos rfl]; exact id_comp _
    have htI : toI 0 = (mappingCone.snd φ).v 0 0 (add_zero 0) := by
      dsimp only [toI]; rw [dif_neg (by omega), dif_pos rfl]; exact comp_id _
    have h0eq : (-1 : ℤ) + 1 = 0 := by omega
    change (fromI (-1) ≫ M.d (-1) (-1 + 1)) ≫ toI (-1 + 1) = (iCx K (.arr a)).d (-1) (-1 + 1)
    rw [h0eq, hfI, htI]; have h1d : (mappingCone.inl φ).v 0 (-1) (by omega) ≫ M.d (-1) 0 =
        φ.f 0 ≫ (mappingCone.inr φ).f 0 := by
      have h := mappingCone.inl_v_d φ 0 (-1) 1 (by omega) (by omega)
      have hFd : F.d 0 1 = 0 := rfl
      rw [hFd, zero_comp, sub_zero] at h; exact h
    exact ((congrArg (· ≫ (mappingCone.snd φ).v 0 0 (add_zero 0)) h1d).trans
      (assoc _ _ _)).trans (by
      rw [mappingCone.inr_f_snd_v]; dsimp only [φ]; rw [dif_pos rfl]; simp [da]; rfl)
  · by_cases h0 : i = 0
    · subst h0; exact (iCx_z K (.arr a) (by omega) (by omega)).eq_of_tgt _ _
    · have _ : IsIso (fromI i) := ⟨toI i, (hiso i).2, (hiso i).1⟩
      rw [← cancel_epi (fromI i)]; exact (iCx_z K (.arr a) h1 h0).eq_of_src _ _

private def th_s1 (S : MSpc) {n : ℕ} (U : Fin n → SIt S) : Prop :=
  ∀ v : Fin S.nV, (∃ k, U k = .pos v) ∨
    (∃ k, U k = .neg v) ∨
    (∃ (a : Fin S.nA) (k1 k2 : Fin n),
      S.src a = v ∧ U k1 = .arr a ∧ (U k2 = .pos (S.dst a) ∨ U k2 = .neg (S.dst a))) ∨
    (∃ (a : Fin S.nA) (k1 k2 : Fin n),
      S.dst a = v ∧ U k1 = .arr a ∧ (U k2 = .pos (S.src a) ∨ U k2 = .neg (S.src a)))

private lemma s_thk (K : Type u) [Field K] {S : MSpc} {n : ℕ}
    (U : Fin n → SIt S) (hgen : th_s1 S U)
    (P : ObjectProperty (HomotopyCategory (ModuleCat.{u} (MAlg K S)) (ComplexShape.up ℤ)))
    (_ : P.IsTriangulated) (_ : P.IsStableUnderRetracts) (hP : P ((qFn (MAlg K S)).obj (sCx K U)))
    (C : CochainComplex (ModuleCat.{u} (MAlg K S)) ℤ)
    (hpf : ∀ i : ℤ, Projective (C.X i) ∧ Module.Finite (MAlg K S) (C.X i))
    (hbdd : ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (C.X i)) :
    P ((qFn (MAlg K S)).obj C) := by
  let Q := qFn (MAlg K S)
  have hUk : ∀ k : Fin n, P (Q.obj (iCx K (U k))) := fun k =>
    P.prop_of_retract
      { i := Q.map (si_l K U k), r := Q.map (si_j K U k)
        retract := by rw [← Q.map_comp, si_p, dif_pos rfl, Q.map_id] } hP
  have hDirect : ∀ w : Fin S.nV, ((∃ k, U k = .pos w) ∨ (∃ k, U k = .neg w)) →
      P (Q.obj (sgAt (of (MAlg K S) (mPj K S w)) 0)) := by
    rintro w (⟨k, hk⟩ | ⟨k, hk⟩)
    · obtain ⟨e⟩ := ip_sg K w
      exact th_oi P (Q.mapIso e) (hk ▸ hUk k)
    · obtain ⟨e1⟩ := in_sh K w; obtain ⟨e2⟩ := ip_sg K w
      exact th_oi P (Q.mapIso e2)
        (th_oi P (Q.mapIso e1) (th_s P (-1) (hk ▸ hUk k)))
  have hAllV : ∀ v : Fin S.nV, P (Q.obj (sgAt (of (MAlg K S) (mPj K S v)) 0)) := fun v => by
    rcases hgen v with h1 | h2 | ⟨a, k1, k2, rfl, hk1, hk2⟩ | ⟨a, k1, k2, rfl, hk1, hk2⟩
    · exact hDirect v (inl h1)
    · exact hDirect v (inr h2)
    · obtain ⟨φ, ⟨eC⟩⟩ := ia_cn K a
      exact th_c1 P φ (hDirect (S.dst a) (hk2.imp (⟨k2, ·⟩) (⟨k2, ·⟩)))
        (th_oi P (Q.mapIso eC.symm) (hk1 ▸ hUk k1))
    · obtain ⟨φ, ⟨eC⟩⟩ := ia_cn K a
      exact th_ce P φ (hDirect (S.src a) (hk2.imp (⟨k2, ·⟩) (⟨k2, ·⟩)))
        (th_oi P (Q.mapIso eC.symm) (hk1 ▸ hUk k1))
  have hPi := th_sp P S.nV (fun v => of (MAlg K S) (mPj K S v)) hAllV
  obtain ⟨eA⟩ := mP_si K S
  let eCA : sgAt (of (MAlg K S) (∀ v, mPj K S v)) 0 ≅
      sgAt (of (MAlg K S) (MAlg K S)) 0 :=
    cIso (fun i => by
      dsimp only [sgAt]; by_cases h : i = 0
      · subst h; simp only [↓reduceIte]; exact eA
      · simp only [if_neg h]; exact Iso.refl _)
      (fun _ => by simp [sgAt])
  exact th_ab P (th_oi P (Q.mapIso eCA) hPi) C hpf hbdd

private def mkIH (K : Type u) [Field K] {S : MSpc} (it1 it2 : SIt S)
    (f1 : itX K it1 (-1) ⟶ itX K it2 (-1)) (f0 : itX K it1 0 ⟶ itX K it2 0)
    (hw : f1 ≫ iD0 K it2 = iD0 K it1 ≫ f0) : iCx K it1 ⟶ iCx K it2 where
  f i := if h1 : i = -1 then
      eqToHom (congrArg (itX K it1) h1) ≫ f1 ≫ eqToHom (congrArg (itX K it2) h1.symm)
    else if h0 : i = 0 then
      eqToHom (congrArg (itX K it1) h0) ≫ f0 ≫ eqToHom (congrArg (itX K it2) h0.symm)
    else 0
  comm' i j hij := by
    have hj : j = i + 1 := hij.symm; subst hj
    by_cases h1 : i = -1
    · subst h1
      have hd1 : (iCx K it1).d (-1) 0 = iD0 K it1 := by
        dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
      have hd2 : (iCx K it2).d (-1) 0 = iD0 K it2 := by
        dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
      simp only [↓reduceDIte]; exact hw
    · have hd1 : (iCx K it1).d i (i + 1) = 0 := by dsimp only [iCx]; exact dif_neg (by omega)
      have hd2 : (iCx K it2).d i (i + 1) = 0 := by dsimp only [iCx]; exact dif_neg (by omega)
      rw [hd1, hd2, comp_zero, zero_comp]

private lemma iH_cm (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S}
    (φ : iCx K it1 ⟶ iCx K it2) : φ.f (-(1 : ℤ)) ≫ iD0 K it2 = iD0 K it1 ≫ φ.f 0 := by
  have hc := φ.comm (-1) 0
  have hd1 : (iCx K it1).d (-1) 0 = iD0 K it1 := by dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
  have hd2 : (iCx K it2).d (-1) 0 = iD0 K it2 := by dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
  rwa [hd1, hd2] at hc

private lemma iH_z0 (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S}
    (φ : iCx K it1 ⟶ iCx K it2) : (qFn (MAlg K S)).map φ = 0 ↔
      ∃ h : (iCx K it1).X 0 ⟶ (iCx K it2).X (-1),
        φ.f (-(1 : ℤ)) = iD0 K it1 ≫ h ∧ φ.f 0 = h ≫ iD0 K it2 := by
  rw [HomotopyCategory.quotient_map_eq_zero_iff]
  have hd1 : (iCx K it1).d (-1) 0 = iD0 K it1 := by dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
  have hd2 : (iCx K it2).d (-1) 0 = iD0 K it2 := by dsimp only [iCx]; exact dif_pos ⟨rfl, rfl⟩
  refine ⟨fun ⟨ht⟩ => ⟨ht.hom 0 (-1), ?_, ?_⟩, fun ⟨h, hf1, hf0⟩ => ?_⟩
  · have c1 := ht.comm (-1)
    rw [HomologicalComplex.zero_f, add_zero, dNext_eq _ (by omega : (-1 : ℤ) + 1 = 0),
      prevD_eq _ (by omega : (-2 : ℤ) + 1 = -1), hd1] at c1
    have hd2' : (iCx K it2).d (-2) (-1) = 0 := by dsimp only [iCx]; exact dif_neg (by omega)
    rwa [hd2', comp_zero, add_zero] at c1
  · have c0 := ht.comm 0
    rw [HomologicalComplex.zero_f, add_zero, dNext_eq _ (by omega : (0 : ℤ) + 1 = 1),
      prevD_eq _ (by omega : (-1 : ℤ) + 1 = 0), hd2] at c0
    have hd1' : (iCx K it1).d 0 1 = 0 := by dsimp only [iCx]; exact dif_neg (by omega)
    rwa [hd1', zero_comp, zero_add] at c0
  · exact ⟨{
      hom := fun i j => if hij : i = 0 ∧ j = -1 then hij.1 ▸ hij.2 ▸ h else 0
      zero := fun i j hij => dif_neg fun hc => hij (by change j + 1 = i; omega)
      comm := fun i => by
        rw [HomologicalComplex.zero_f, add_zero]
        by_cases h1 : i = -1
        · subst h1
          rw [dNext_eq _ (by omega : (-1 : ℤ) + 1 = 0),
            prevD_eq _ (by omega : (-2 : ℤ) + 1 = -1), hd1]
          dsimp only; rw [dif_pos ⟨rfl, rfl⟩]
          have hd2' : (iCx K it2).d (-2) (-1) = 0 := by dsimp only [iCx]; exact dif_neg (by omega)
          rwa [hd2', comp_zero, add_zero]
        · by_cases h0 : i = 0
          · subst h0
            rw [dNext_eq _ (by omega : (0 : ℤ) + 1 = 1),
              prevD_eq _ (by omega : (-1 : ℤ) + 1 = 0), hd2]
            have hp : (0 : ℤ) = 0 ∧ (-1 : ℤ) = -1 := ⟨rfl, rfl⟩
            rw [dif_pos hp]
            have hd1' : (iCx K it1).d 0 1 = 0 := by dsimp only [iCx]; exact dif_neg (by omega)
            rwa [hd1', zero_comp, zero_add]
          · exact (iCx_z K it1 h1 h0).eq_of_src _ _ }⟩

private lemma it_hz (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S}
    (hall : ∀ φ : iCx K it1 ⟶ iCx K it2, ∃ h : (iCx K it1).X 0 ⟶ (iCx K it2).X (-1),
        φ.f (-(1 : ℤ)) = iD0 K it1 ≫ h ∧ φ.f 0 = h ≫ iD0 K it2)
    (f : (qFn (MAlg K S)).obj (iCx K it1) ⟶
      (qFn (MAlg K S)).obj (iCx K it2)) : f = 0 := by
  rw [← HomotopyCategory.quotient_map_out f]; exact (iH_z0 K f.out).mpr (hall f.out)

private lemma ih_1d (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S} (g : iCx K it1 ⟶ iCx K it2)
    (hne : (qFn (MAlg K S)).map g ≠ 0) (hspan : ∀ φ : iCx K it1 ⟶ iCx K it2,
      ∃ c : K, (qFn (MAlg K S)).map (φ - c • g) = 0) : ∀ f : (qFn (MAlg K S)).obj (iCx K it1) ⟶
        (qFn (MAlg K S)).obj (iCx K it2), ∃! c : K, f = c • (qFn (MAlg K S)).map g := by
  let Q := qFn (MAlg K S)
  intro f
  let φ : iCx K it1 ⟶ iCx K it2 := f.out
  obtain ⟨c, hc⟩ := hspan φ
  have hfc : f = c • Q.map g := by
    have h1 : Q.map (φ - c • g) = Q.map φ - c • Q.map g :=
      (Q.map_sub).trans (congrArg (Q.map φ - ·) (Q.map_smul c g))
    have h2 : Q.map φ = f := HomotopyCategory.quotient_map_out f
    rw [← h2]; exact sub_eq_zero.mp (h1.symm.trans hc)
  refine ⟨c, hfc, fun c' hc' => Classical.byContradiction fun hcc => hne ?_⟩
  have h0 : (c' - c) • Q.map g = 0 := by rw [sub_smul, ← hc', ← hfc, sub_self]
  have h1 := congrArg ((c' - c)⁻¹ • ·) h0
  rwa [smul_zero, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcc), one_smul] at h1

private lemma it_e1 (K : Type u) [Field K] {S : MSpc} (it : SIt S) :
    ∀ f : (qFn (MAlg K S)).obj (iCx K it) ⟶
        (qFn (MAlg K S)).obj (iCx K it), ∃! c : K, f = c • 𝟙 _ := by
  have hsl : ∀ (v : Fin S.nV) (p : VPt S), p.src = v → p.dst = v → p = vId v :=
    fun v p hs hd => vp_ex hs (List.eq_nil_of_length_eq_zero
      (by have := ch_rk p.chain; rw [hs, hd] at this; omega))
  have hback : ∀ (a : Fin S.nA) (p : VPt S), p.src = S.dst a → p.dst = S.src a → False :=
    fun a p hs hd => by have := ch_rk p.chain; have := S.rk_lt a; rw [hs, hd] at *; omega
  refine fun f => ?_
  have h1 := ih_1d K (𝟙 (iCx K it)) ?_ ?_ f
  · rwa [CategoryTheory.Functor.map_id] at h1
  · intro hz
    obtain ⟨h, hf1, hf0⟩ := (iH_z0 K (𝟙 (iCx K it))).mp hz
    cases it with
    | pos v =>
      have hz0 : h ≫ iD0 K (.pos v) = 0 := comp_zero
      rw [hz0] at hf0; exact hpo_n K (vId v) rfl rfl ((hp_id K v).trans hf0)
    | neg v =>
      have hz0 : iD0 K (.neg v) ≫ h = 0 := zero_comp
      rw [hz0] at hf1; exact hpo_n K (vId v) rfl rfl ((hp_id K v).trans hf1)
    | arr a =>
      have hh0 : (h : of _ (mPj K S (S.src a)) ⟶
        of _ (mPj K S (S.dst a))) = 0 := mh_z0 K (hback a) h
      have hz0 : iD0 K (.arr a) ≫ h = 0 :=
        (congrArg (hPt K (vAr a) ≫ ·) hh0).trans comp_zero
      rw [hz0] at hf1; exact hpo_n K (vId (S.dst a)) rfl rfl ((hp_id K _).trans hf1)
  · intro φ
    cases it with
    | pos v =>
      let M0 := of (MAlg K S) (mPj K S v)
      let f0 : M0 ⟶ M0 := φ.f 0
      obtain ⟨c, hc⟩ := mh_u1 K (vId v) rfl rfl (hsl v) f0
      have hc' : f0 = c • 𝟙 M0 := hc.trans (congrArg (c • ·) (hp_id K v))
      have he0 : (φ - c • 𝟙 (iCx K (.pos v))).f 0 = 0 :=
        hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
          exact (congrArg (fun k : M0 ⟶ M0 => k.hom x) hc').trans
            (algebraMap_smul (MAlg K S) c _).symm))
      exact ⟨c, (iH_z0 K _).mpr
        ⟨0, (pu_pf _).2.2.eq_of_src _ _, he0.trans zero_comp.symm⟩⟩
    | neg v =>
      let M1 := of (MAlg K S) (mPj K S v)
      let f1 : M1 ⟶ M1 := φ.f (-(1 : ℤ))
      obtain ⟨c, hc⟩ := mh_u1 K (vId v) rfl rfl (hsl v) f1
      have hc' : f1 = c • 𝟙 M1 := hc.trans (congrArg (c • ·) (hp_id K v))
      have he1 : (φ - c • 𝟙 (iCx K (.neg v))).f (-(1 : ℤ)) = 0 :=
        hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
          exact (congrArg (fun k : M1 ⟶ M1 => k.hom x) hc').trans
            (algebraMap_smul (MAlg K S) c _).symm))
      exact ⟨c, (iH_z0 K _).mpr
        ⟨0, he1.trans comp_zero.symm, (pu_pf _).2.2.eq_of_src _ _⟩⟩
    | arr a =>
      let M1 := of (MAlg K S) (mPj K S (S.dst a))
      let M0 := of (MAlg K S) (mPj K S (S.src a))
      let da : M1 ⟶ M0 := hpo K (vAr a) rfl rfl
      let f1 : M1 ⟶ M1 := φ.f (-(1 : ℤ))
      let f0 : M0 ⟶ M0 := φ.f 0
      obtain ⟨c1, hc1⟩ := mh_u1 K (vId (S.dst a)) rfl rfl (hsl _) f1
      obtain ⟨c0, hc0⟩ := mh_u1 K (vId (S.src a)) rfl rfl (hsl _) f0
      have hc1' : f1 = c1 • 𝟙 M1 := hc1.trans (congrArg (c1 • ·) (hp_id K (S.dst a)))
      have hc0' : f0 = c0 • 𝟙 M0 := hc0.trans (congrArg (c0 • ·) (hp_id K (S.src a)))
      have hic : f1 ≫ da = da ≫ f0 := iH_cm K φ
      have hcm : (c1 • 𝟙 M1) ≫ da = da ≫ (c0 • 𝟙 M0) :=
        ((congrArg (· ≫ da) hc1'.symm).trans hic).trans (congrArg (da ≫ ·) hc0')
      have hcm' : c1 • da = c0 • da :=
        ((mh_sc K c1 (𝟙 M1) da).trans (congrArg (c1 • ·) (id_comp da))).symm.trans
          (hcm.trans ((mh_cs K da c0 (𝟙 M0)).trans (congrArg (c0 • ·) (comp_id da))))
      have hce : c1 = c0 := sub_eq_zero.mp (hpo_s K (vAr a) rfl rfl
        ((sub_smul c1 c0 da).trans (sub_eq_zero.mpr hcm')))
      subst hce
      have he1 : (φ - c1 • 𝟙 (iCx K (.arr a))).f (-(1 : ℤ)) = 0 :=
        hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
          exact (congrArg (fun k : M1 ⟶ M1 => k.hom x) hc1').trans
            (algebraMap_smul (MAlg K S) c1 _).symm))
      have he0 : (φ - c1 • 𝟙 (iCx K (.arr a))).f 0 = 0 :=
        hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
          exact (congrArg (fun k : M0 ⟶ M0 => k.hom x) hc0').trans
            (algebraMap_smul (MAlg K S) c1 _).symm))
      exact ⟨c1, (iH_z0 K _).mpr
        ⟨0, he1.trans comp_zero.symm, he0.trans zero_comp.symm⟩⟩

private noncomputable def rsqEE (K : Type u) [Field K] {S : MSpc} {n : ℕ}
    (U : Fin n → SIt S) (adj : Fin n → Fin n → Bool) (hloop : ∀ i, adj i i = false)
    (hno2 : ∀ i j l, adj i j = true → adj j l = true → i ≠ l ∧ adj i l = false)
    (gen : ∀ i j, adj i j = true → (iCx K (U i) ⟶ iCx K (U j))) (hgen : ∀ i j (h : adj i j = true),
      ∀ f : (qFn (MAlg K S)).obj (iCx K (U i)) ⟶
          (qFn (MAlg K S)).obj (iCx K (U j)), ∃! c : K, f = c • (qFn (MAlg K S)).map (gen i j h))
    (hzr : ∀ i j, i ≠ j → adj i j = false → ∀ f : (qFn (MAlg K S)).obj (iCx K (U i)) ⟶
          (qFn (MAlg K S)).obj (iCx K (U j)), f = 0) : Rsq K adj ≃ₐ[K]
      End ((qFn (MAlg K S)).obj (sCx K U)) := by
  let Q := qFn (MAlg K S)
  let P := Q.obj (sCx K U)
  let ι : ∀ k : Fin n, Q.obj (iCx K (U k)) ⟶ P := fun k => Q.map (si_l K U k)
  let π : ∀ k : Fin n, P ⟶ Q.obj (iCx K (U k)) := fun k => Q.map (si_j K U k)
  have hιπ_eq : ∀ k, ι k ≫ π k = 𝟙 _ := fun k => by
    rw [← Q.map_comp, si_p, dif_pos rfl, Q.map_id]
  have hιπ_ne : ∀ {k l}, k ≠ l → ι k ≫ π l = 0 := fun h => by
    rw [← Q.map_comp, si_p, dif_neg h, Q.map_zero]
  have htot : (∑ k : Fin n, π k ≫ ι k) = 𝟙 P := by
    have hs : (∑ k : Fin n, π k ≫ ι k) = ∑ k : Fin n, Q.map (si_j K U k ≫ si_l K U k) :=
      sum_congr rfl fun k _ => (Q.map_comp _ _).symm
    rw [hs, ← Q.map_sum, si_si, Q.map_id]
  let block : Rsq K adj → ∀ i j : Fin n, Q.obj (iCx K (U i)) ⟶ Q.obj (iCx K (U j)) := fun a i j =>
    if hij : i = j then hij ▸ (a (.idem i) • 𝟙 (Q.obj (iCx K (U i))))
    else if h : adj i j = true then a (.arr i j h) • Q.map (gen i j h)
    else 0
  let toE : Rsq K adj → End P := fun a =>
    ∑ i : Fin n, ∑ j : Fin n, π i ≫ block a i j ≫ ι j
  have hmat : ∀ (a : Rsq K adj) (i j : Fin n), ι i ≫ toE a ≫ π j = block a i j := by
    intro a i j
    change ι i ≫ (∑ k : Fin n, ∑ l : Fin n, π k ≫ block a k l ≫ ι l) ≫ π j = block a i j
    simp only [sum_comp, comp_sum]; rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · simp only [assoc]
        rw [← assoc (ι i), hιπ_eq i, id_comp, hιπ_eq j, comp_id]
      · intro l _ hlj; simp only [assoc]
        rw [hιπ_ne hlj, comp_zero, comp_zero, comp_zero]
      · intro hc; exact (hc (mem_univ j)).elim
    · intro k _ hki
      refine sum_eq_zero fun l _ => ?_
      simp only [assoc]; rw [← assoc (ι i), hιπ_ne (Ne.symm hki), zero_comp]
    · intro hc; exact (hc (mem_univ i)).elim
  have hend_ext : ∀ {f1 f2 : End P},
      (∀ i j, ι i ≫ f1 ≫ π j = ι i ≫ f2 ≫ π j) → f1 = f2 := fun {f1 f2} h => by
    calc f1 = (∑ i, π i ≫ ι i) ≫ f1 ≫ (∑ j, π j ≫ ι j) := by
            rw [htot, id_comp, comp_id]
      _ = ∑ i, ∑ j, π i ≫ (ι i ≫ f1 ≫ π j) ≫ ι j := by
            simp only [sum_comp, comp_sum, assoc]; exact Finset.sum_comm
      _ = ∑ i, ∑ j, π i ≫ (ι i ≫ f2 ≫ π j) ≫ ι j := by simp_rw [h]
      _ = (∑ i, π i ≫ ι i) ≫ f2 ≫ (∑ j, π j ≫ ι j) := by
            simp only [sum_comp, comp_sum, assoc]; exact Finset.sum_comm
      _ = f2 := by rw [htot, id_comp, comp_id]
  have hmul : ∀ a b : Rsq K adj, toE (a * b) = toE a * toE b := fun a b =>
    hend_ext fun i l => by
      rw [hmat (a * b) i l, End.mul_def]
      have hrhs : ι i ≫ (toE b ≫ toE a) ≫ π l = ∑ j : Fin n, block b i j ≫ block a j l := by
        calc ι i ≫ (toE b ≫ toE a) ≫ π l
            = ι i ≫ (toE b ≫ (∑ j, π j ≫ ι j) ≫ toE a) ≫ π l := by rw [htot, id_comp]
          _ = ∑ j, (ι i ≫ toE b ≫ π j) ≫ (ι j ≫ toE a ≫ π l) := by
                simp only [comp_sum, sum_comp, assoc]
          _ = ∑ j, block b i j ≫ block a j l := by simp_rw [hmat]
      rw [hrhs]
      by_cases hil : i = l
      · subst hil; rw [sum_eq_single i]
        · simp [block, Linear.comp_smul, smul_smul, rm_id]
        · intro j _ hji; dsimp only [block]; rw [dif_neg (Ne.symm hji), dif_neg hji]
          by_cases h1 : adj i j = true
          · by_cases h2 : adj j i = true
            · exact ((hno2 i j i h1 h2).1 rfl).elim
            · simp [h2]
          · simp [h1]
        · intro hc; exact (hc (mem_univ i)).elim
      · by_cases hadj : adj i l = true
        · rw [← add_sum_erase _ _ (mem_univ i),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hil, mem_univ l⟩)]
          have hrs : ∑ j ∈ (univ.erase i).erase l, block b i j ≫ block a j l = 0 :=
            sum_eq_zero fun j hj => by
              have hjl : j ≠ l := (mem_erase.mp hj).1
              have hji : j ≠ i := (mem_erase.mp (mem_erase.mp hj).2).1
              dsimp only [block]; rw [dif_neg (Ne.symm hji), dif_neg hjl]
              by_cases h1 : adj i j = true
              · by_cases h2 : adj j l = true
                · have hf := (hno2 i j l h1 h2).2; rw [hadj] at hf; cases hf
                · simp [h2]
              · simp [h1]
          rw [hrs, add_zero]; dsimp only [block]
          simp only [↓reduceDIte, dif_neg hil, dif_pos hadj, rm_ar, add_smul,
            Linear.smul_comp, Linear.comp_smul, id_comp, comp_id, smul_smul]
          rw [add_comm]
        · have hf : adj i l = false := eq_false_iff.mpr hadj
          dsimp only [block]; rw [dif_neg hil, dif_neg hadj]
          refine (sum_eq_zero fun j _ => ?_).symm
          by_cases hji : i = j
          · subst hji; simp [hil, hadj]
          · by_cases hjl : j = l
            · subst hjl; simp [hji, hadj]
            · rw [dif_neg hji, dif_neg hjl]
              by_cases h1 : adj i j = true
              · by_cases h2 : adj j l = true
                · rw [dif_pos h1, dif_pos h2, Linear.smul_comp, Linear.comp_smul]
                  rw [hzr i l hil hf (Q.map (gen i j h1) ≫ Q.map (gen j l h2)),
                    smul_zero, smul_zero]
                · simp [h2]
              · simp [h1]
  have hone : toE 1 = 1 := hend_ext fun i j => by
    rw [hmat 1 i j]; change block 1 i j = ι i ≫ 𝟙 P ≫ π j; rw [id_comp]
    by_cases hij : i = j
    · subst hij; simp [block, r1_id, hιπ_eq]
    · dsimp only [block]; rw [dif_neg hij, hιπ_ne hij]
      by_cases h : adj i j = true <;> simp [h, r1_ar]
  have hadd : ∀ a b, toE (a + b) = toE a + toE b := fun a b => hend_ext fun i j => by
    rw [add_comp, comp_add, hmat, hmat, hmat]; dsimp only [block]
    by_cases hij : i = j
    · subst hij; simp [r_ad, add_smul]
    · rw [dif_neg hij, dif_neg hij, dif_neg hij]
      by_cases h : adj i j = true <;> simp [h, r_ad, add_smul]
  have hcm1 : ∀ c : K, toE (algebraMap K (Rsq K adj) c) =
      algebraMap K (End P) c := fun c => hend_ext fun i j => by
    rw [hmat, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change block (c • 1) i j = ι i ≫ (c • 𝟙 P) ≫ π j
    rw [Linear.smul_comp, Linear.comp_smul, id_comp]
    by_cases hij : i = j
    · subst hij; simp [block, r_sm, r1_id, hιπ_eq]
    · dsimp only [block]; rw [dif_neg hij, hιπ_ne hij, smul_zero]
      by_cases h : adj i j = true <;> simp [h, r_sm, r1_ar]
  have hbij : Bijective toE := by
    refine ⟨fun a b hab => r_ex fun x => ?_, fun f => ?_⟩
    · cases x with
      | idem i =>
        have hm := (hmat a i i).symm.trans ((by rw [hab] : ι i ≫ toE a ≫ π i = _).trans
          (hmat b i i))
        dsimp only [block] at hm; simp only [↓reduceDIte] at hm
        exact (it_e1 K (U i) (a (.idem i) • 𝟙 _)).unique rfl hm
      | arr i j h =>
        have hne : i ≠ j := fun hc => by subst hc; rw [hloop i] at h; cases h
        have hm := (hmat a i j).symm.trans ((by rw [hab] : ι i ≫ toE a ≫ π j = _).trans
          (hmat b i j))
        dsimp only [block] at hm; simp only [dif_neg hne, dif_pos h] at hm
        exact (hgen i j h (a (.arr i j h) • Q.map (gen i j h))).unique rfl hm
    · classical
      let a : Rsq K adj := ⟨fun x => match x with
        | .idem i => Classical.choose (it_e1 K (U i) (ι i ≫ f ≫ π i)).exists
        | .arr i j h => Classical.choose (hgen i j h (ι i ≫ f ≫ π j)).exists⟩
      refine ⟨a, hend_ext fun i j => ?_⟩
      rw [hmat a i j]; dsimp only [block, a]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceDIte]
        exact (Classical.choose_spec (it_e1 K (U i) (ι i ≫ f ≫ π i)).exists).symm
      · rw [dif_neg hij]
        by_cases h : adj i j = true
        · rw [dif_pos h]
          exact (Classical.choose_spec (hgen i j h (ι i ≫ f ≫ π j)).exists).symm
        · rw [dif_neg h, hzr i j hij (eq_false_iff.mpr h) (ι i ≫ f ≫ π j)]
  exact AlgEquiv.ofBijective
    { toFun := toE
      map_one' := hone
      map_mul' := hmul
      map_zero' := by have t := hcm1 0; rwa [map_zero, map_zero] at t
      map_add' := hadd
      commutes' := hcm1 } hbij

/-! ## Layer 5: Convex subquiver embeddings, W-bridge gluing, and the Buan-Zhou arms -/

private structure SEmb (T S : MSpc) where
  fV : Fin T.nV → Fin S.nV
  fV_inj : Function.Injective fV
  fA : Fin T.nA → Fin S.nA
  fA_inj : Function.Injective fA
  map_src : ∀ a, S.src (fA a) = fV (T.src a)
  map_dst : ∀ a, S.dst (fA a) = fV (T.dst a)
  valid_iff : ∀ l : List (Fin T.nA), isVl S (l.map fA) ↔ isVl T l
  path_surj : ∀ (p : VPt S) (u v : Fin T.nV), p.src = fV u → p.dst = fV v →
    ∃ q : VPt T, q.src = u ∧ q.dst = v ∧ p.arrs = q.arrs.map fA

private lemma em_i {T S : MSpc} (E : SEmb T S) :
    ∀ {u : Fin T.nV} {l : List (Fin T.nA)} {v : Fin T.nV},
      isCh T u l v → isCh S (E.fV u) (l.map E.fA) (E.fV v)
  | _, [], _, h => congrArg E.fV h
  | _, a :: _, _, ⟨ha, ht⟩ =>
    ⟨(E.map_src a).trans (congrArg E.fV ha), (E.map_dst a).symm ▸ em_i E ht⟩

private def eVP {T S : MSpc} (E : SEmb T S) (q : VPt T) : VPt S :=
  ⟨E.fV q.src, E.fV q.dst, q.arrs.map E.fA, em_i E q.chain, (E.valid_iff q.arrs).mpr q.valid⟩

private lemma eVPi {T S : MSpc} (E : SEmb T S) : Function.Injective (eVP E) :=
  fun _ _ h => vp_ex (E.fV_inj (congrArg VPt.src h))
    ((List.map_injective_iff.mpr E.fA_inj) (congrArg VPt.arrs h))

private lemma eVPs {T S : MSpc} (E : SEmb T S) (p : VPt S) {u v : Fin T.nV}
    (hu : p.src = E.fV u) (hv : p.dst = E.fV v) :
    ∃ q : VPt T, q.src = u ∧ q.dst = v ∧ eVP E q = p := by
  obtain ⟨q, hqs, hqd, hqa⟩ := E.path_surj p u v hu hv
  exact ⟨q, hqs, hqd, vp_ex ((congrArg E.fV hqs).trans hu.symm) hqa.symm⟩

private lemma em_a {T S : MSpc} (E : SEmb T S) (a : Fin T.nA) : eVP E (vAr a) = vAr (E.fA a) :=
  vp_ex (E.map_src a).symm rfl

private def eIt {T S : MSpc} (E : SEmb T S) : SIt T → SIt S
  | .pos v => .pos (E.fV v)
  | .neg v => .neg (E.fV v)
  | .arr a => .arr (E.fA a)

private lemma eI_ns {T S : MSpc} (E : SEmb T S) {it1 it2 : SIt T}
    (h : nSh1 T it1 it2) : nSh1 S (eIt E it1) (eIt E it2) := by
  cases it1 with
  | pos _ => trivial
  | neg u1 =>
    cases it2 with
    | pos u0 =>
      intro p hs hd; obtain ⟨q, h1, h2, _⟩ := E.path_surj p u0 u1 hs hd; exact h q h1 h2
    | neg _ => trivial
    | arr aj =>
      intro p hs hd
      obtain ⟨q, h1, h2, ha⟩ := E.path_surj p (T.src aj) u1 (hs.trans (E.map_src aj)) hd
      obtain ⟨t, ht⟩ := h q h1 h2
      exact ⟨t.map E.fA, by rw [ha, ← ht, map_append]; rfl⟩
  | arr ai =>
    cases it2 with
    | pos u0 =>
      intro p hs hd
      obtain ⟨q, h1, h2, ha⟩ := E.path_surj p u0 (T.dst ai) hs (hd.trans (E.map_dst ai))
      obtain ⟨t, ht⟩ := h q h1 h2
      exact ⟨t.map E.fA, by rw [ha, ← ht, map_append]; rfl⟩
    | neg _ => trivial
    | arr aj =>
      intro p hs hd
      obtain ⟨q, h1, h2, ha⟩ := E.path_surj p (T.src aj) (T.dst ai)
        (hs.trans (E.map_src aj)) (hd.trans (E.map_dst ai))
      rcases h q h1 h2 with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact inl ⟨t.map E.fA, by rw [ha, ← ht, map_append]; rfl⟩
      · exact inr ⟨t.map E.fA, by rw [ha, ← ht, map_append]; rfl⟩

private noncomputable def eHm (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {u v : Fin T.nV} {u' v' : Fin S.nV} (hu : u' = E.fV u) (hv : v' = E.fV v) :
    (of (MAlg K T) (mPj K T v) ⟶ of (MAlg K T) (mPj K T u)) →ₗ[K]
      (of (MAlg K S) (mPj K S v') ⟶ of (MAlg K S) (mPj K S u')) where
  toFun φ := ∑ f : { q : VPt T // q.src = u ∧ q.dst = v },
    (φ.hom (mPE K v)).1.fn f.1 •
      hpo K (eVP E f.1) ((congrArg E.fV f.2.1).trans hu.symm)
        ((congrArg E.fV f.2.2).trans hv.symm)
  map_add' φ ψ := by
    rw [← Finset.sum_add_distrib]; exact sum_congr rfl fun f _ => add_smul _ _ _
  map_smul' c φ := by
    rw [RingHom.id_apply, Finset.smul_sum]; refine sum_congr rfl fun f _ => ?_
    have hsm : ((c • φ).hom (mPE K v)).1.fn f.1 = c * (φ.hom (mPE K v)).1.fn f.1 :=
      m_sm c _ f.1
    rw [hsm, mul_smul]

private lemma eHm_p (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {u v : Fin T.nV} {u' v' : Fin S.nV} (hu : u' = E.fV u) (hv : v' = E.fV v)
    (q : VPt T) (hqu : q.src = u) (hqv : q.dst = v) : eHm K E hu hv (hpo K q hqu hqv) =
      hpo K (eVP E q) ((congrArg E.fV hqu).trans hu.symm) ((congrArg E.fV hqv).trans hv.symm) := by
  dsimp only [eHm, LinearMap.coe_mk, AddHom.coe_mk]; rw [sum_eq_single ⟨q, hqu, hqv⟩]
  · rw [hp_ev, mb_f, if_pos rfl, one_smul]
  · intro f _ hf
    have hne : f.1 ≠ q := fun hc => hf (Subtype.ext hc)
    rw [hp_ev, mb_f, if_neg hne, zero_smul]
  · intro hc; exact (hc (mem_univ _)).elim

private lemma hpo_e (K : Type u) [Field K] {S : MSpc} {u v : Fin S.nV}
    {f g : VPt S} (h : f = g) (hfu : f.src = u) (hfv : f.dst = v)
    (hgu : g.src = u) (hgv : g.dst = v) : hpo K f hfu hfv = hpo K g hgu hgv := by subst h; rfl

private lemma eHm_a (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S) (a : Fin T.nA) :
    eHm K E (E.map_src a) (E.map_dst a) (hpo K (vAr a) rfl rfl) =
      hpo K (vAr (E.fA a)) rfl rfl :=
  (eHm_p K E (E.map_src a) (E.map_dst a) (vAr a) rfl rfl).trans
    (hpo_e K (em_a E a) _ _ rfl rfl)

private lemma eHm_c (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {u v w : Fin T.nV} {u' v' w' : Fin S.nV}
    (hu : u' = E.fV u) (hv : v' = E.fV v) (hw : w' = E.fV w)
    (φ : of (MAlg K T) (mPj K T w) ⟶ of (MAlg K T) (mPj K T v))
    (ψ : of (MAlg K T) (mPj K T v) ⟶ of (MAlg K T) (mPj K T u)) :
    eHm K E hu hw (φ ≫ ψ) = eHm K E hv hw φ ≫ eHm K E hu hv ψ := by
  have hbase : ∀ (f g : VPt T) (hfs : f.src = v) (hfd : f.dst = w)
      (hgs : g.src = u) (hgd : g.dst = v),
      eHm K E hu hw (hpo K f hfs hfd ≫ hpo K g hgs hgd) =
        eHm K E hv hw (hpo K f hfs hfd) ≫
          eHm K E hu hv (hpo K g hgs hgd) := fun f g hfs hfd hgs hgd => by
    rw [eHm_p, eHm_p, hpo_c K f g hfs hfd hgs hgd]
    refine Eq.trans ?_ (hpo_c K (eVP E f) (eVP E g) _ _ _ _).symm
    by_cases hval : isVl T (g.arrs ++ f.arrs)
    · have hvalS : isVl S ((eVP E g).arrs ++ (eVP E f).arrs) := by
        change isVl S (g.arrs.map E.fA ++ f.arrs.map E.fA)
        rw [← map_append]; exact (E.valid_iff _).mpr hval
      rw [dif_pos hval, dif_pos hvalS]
      refine (eHm_p K E hu hw (vAp g f (hgd.trans hfs.symm) hval) hgs hfd).trans ?_
      have hvp : eVP E (vAp g f (hgd.trans hfs.symm) hval) =
          vAp (eVP E g) (eVP E f) (congrArg E.fV (hgd.trans hfs.symm)) hvalS :=
        vp_ex rfl (map_append ..)
      exact hpo_e K hvp _ _ _ _
    · have hvalS : ¬ isVl S ((eVP E g).arrs ++ (eVP E f).arrs) := fun hs => hval (by
        apply (E.valid_iff _).mp; rw [map_append]; exact hs)
      rw [dif_neg hval, dif_neg hvalS, map_zero]
  let cf := fun f : { q : VPt T // q.src = v ∧ q.dst = w } => (φ.hom (mPE K w)).1.fn f.1
  let cg := fun g : { q : VPt T // q.src = u ∧ q.dst = v } => (ψ.hom (mPE K v)).1.fn g.1
  have hφ : φ = ∑ f, cf f • hpo K f.1 f.2.1 f.2.2 := mh_ex K φ
  have hψ : ψ = ∑ g, cg g • hpo K g.1 g.2.1 g.2.2 := mh_ex K ψ
  conv_lhs => rw [hφ, hψ]
  conv_rhs => rw [hφ, hψ]
  rw [sum_comp, map_sum, map_sum, map_sum, sum_comp]; refine sum_congr rfl fun f _ => ?_
  rw [comp_sum, map_sum, map_smul, comp_sum]; refine sum_congr rfl fun g _ => ?_
  have hl : (cf f • hpo K f.1 f.2.1 f.2.2) ≫ (cg g • hpo K g.1 g.2.1 g.2.2) =
      cf f • cg g • (hpo K f.1 f.2.1 f.2.2 ≫ hpo K g.1 g.2.1 g.2.2) :=
    (mh_sc K _ _ _).trans (congrArg _ (mh_cs K _ _ _))
  rw [hl, map_smul, map_smul, map_smul, hbase]; exact ((mh_sc K (cf f) _ _).trans
    (congrArg (cf f • ·) (mh_cs K _ (cg g) _))).symm

private lemma eHm_b (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {u v : Fin T.nV} {u' v' : Fin S.nV} (hu : u' = E.fV u) (hv : v' = E.fV v) :
    Bijective (eHm K E hu hv) := by
  refine ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun φ hφ => ?_), fun ψ => ?_⟩
  · have hli := hpo_l K univ
      (fun f : { q : VPt T // q.src = u ∧ q.dst = v } => (φ.hom (mPE K v)).1.fn f.1)
      (fun f => eVP E f.1)
      (fun f => (congrArg E.fV f.2.1).trans hu.symm)
      (fun f => (congrArg E.fV f.2.2).trans hv.symm)
      (fun _ _ h => Subtype.ext (eVPi E h)) hφ
    rw [mh_ex K φ]; exact sum_eq_zero fun f _ => by rw [hli f (mem_univ f), zero_smul]
  · have hlf : ∀ f : { p : VPt S // p.src = u' ∧ p.dst = v' },
        ∃ q : VPt T, q.src = u ∧ q.dst = v ∧ eVP E q = f.1 :=
      fun f => eVPs E f.1 (f.2.1.trans hu) (f.2.2.trans hv)
    choose fq hqs hqd hqe using hlf
    refine ⟨∑ f : { p : VPt S // p.src = u' ∧ p.dst = v' },
      (ψ.hom (mPE K v')).1.fn f.1 • hpo K (fq f) (hqs f) (hqd f), ?_⟩
    rw [map_sum]; conv_rhs => rw [mh_ex K ψ]
    refine sum_congr rfl fun f _ => ?_
    rw [map_smul, eHm_p]; exact congrArg (fun z : of (MAlg K S) (mPj K S v') ⟶
        of (MAlg K S) (mPj K S u') => (ψ.hom (mPE K v')).1.fn f.1 • z)
      (hpo_e K (hqe f) _ _ f.2.1 f.2.2)

private noncomputable def eD1 (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S) :
    ∀ (it1 it2 : SIt T), (itX K it1 (-1) ⟶ itX K it2 (-1)) →
        (itX K (eIt E it1) (-1) ⟶ itX K (eIt E it2) (-1))
  | .pos _, _ => fun _ => 0
  | .neg _, .pos _ => fun _ => 0
  | .arr _, .pos _ => fun _ => 0
  | .neg _, .neg _ => eHm K E rfl rfl
  | .neg _, .arr a2 => eHm K E (E.map_dst a2) rfl
  | .arr a1, .neg _ => eHm K E rfl (E.map_dst a1)
  | .arr a1, .arr a2 => eHm K E (E.map_dst a2) (E.map_dst a1)

private noncomputable def eD0 (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S) :
    ∀ (it1 it2 : SIt T), (itX K it1 0 ⟶ itX K it2 0) → (itX K (eIt E it1) 0 ⟶ itX K (eIt E it2) 0)
  | .neg _, _ => fun _ => 0
  | .pos _, .neg _ => fun _ => 0
  | .arr _, .neg _ => fun _ => 0
  | .pos _, .pos _ => eHm K E rfl rfl
  | .pos _, .arr a2 => eHm K E (E.map_src a2) rfl
  | .arr a1, .pos _ => eHm K E rfl (E.map_src a1)
  | .arr a1, .arr a2 => eHm K E (E.map_src a2) (E.map_src a1)

private noncomputable def eDH (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S) :
    ∀ (it1 it2 : SIt T), (itX K it1 0 ⟶ itX K it2 (-1)) →
        (itX K (eIt E it1) 0 ⟶ itX K (eIt E it2) (-1))
  | .neg _, _ => fun _ => 0
  | .pos _, .pos _ => fun _ => 0
  | .arr _, .pos _ => fun _ => 0
  | .pos _, .neg _ => eHm K E rfl rfl
  | .pos _, .arr a2 => eHm K E (E.map_dst a2) rfl
  | .arr a1, .neg _ => eHm K E rfl (E.map_src a1)
  | .arr a1, .arr a2 => eHm K E (E.map_dst a2) (E.map_src a1)

private lemma pu_zb {A B : Type u} [Ring A] [Ring B]
    {X1 Y1 : ModuleCat.{u} A} {X2 Y2 : ModuleCat.{u} B}
    (h1 : IsZero X1 ∨ IsZero Y1) (h2 : IsZero X2 ∨ IsZero Y2) :
    Bijective (fun _ : X1 ⟶ Y1 => (0 : X2 ⟶ Y2)) :=
  ⟨fun f1 f2 _ => by
      rcases h1 with h | h
      · exact h.eq_of_src f1 f2
      · exact h.eq_of_tgt f1 f2,
   fun g => ⟨0, by
      rcases h2 with h | h
      · exact h.eq_of_src 0 g
      · exact h.eq_of_tgt 0 g⟩⟩

private lemma eD_bj (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S) (it1 it2 : SIt T) :
    Bijective (eD1 K E it1 it2) ∧ Bijective (eD0 K E it1 it2) ∧ Bijective (eDH K E it1 it2) := by
  have hzT := (pu_pf (MAlg K T)).2.2
  have hzS := (pu_pf (MAlg K S)).2.2
  cases it1 <;> cases it2 <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only [eD1, eD0, eDH, eIt] <;>
    first
    | exact eHm_b K E _ _
    | exact pu_zb (inl hzT) (inl hzS)
    | exact pu_zb (inr hzT) (inr hzS)

private lemma eD_cm (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    (it1 it2 : SIt T) (f1 : itX K it1 (-1) ⟶ itX K it2 (-1)) (f0 : itX K it1 0 ⟶ itX K it2 0) :
    eD1 K E it1 it2 f1 ≫ iD0 K (eIt E it2) =
      iD0 K (eIt E it1) ≫ eD0 K E it1 it2 f0 ↔ f1 ≫ iD0 K it2 = iD0 K it1 ≫ f0 := by
  have hzT := (pu_pf (MAlg K T)).2.2
  have hzS := (pu_pf (MAlg K S)).2.2
  cases it1 with
  | pos _ =>
    exact ⟨fun _ => hzT.eq_of_src _ _, fun _ => hzS.eq_of_src _ _⟩
  | neg u1 =>
    cases it2 with
    | pos _ =>
      dsimp only [eIt, eD1, eD0, iD0]; exact ⟨fun _ => zero_comp.trans zero_comp.symm,
        fun _ => zero_comp.trans zero_comp.symm⟩
    | neg _ => exact ⟨fun _ => hzT.eq_of_tgt _ _, fun _ => hzS.eq_of_tgt _ _⟩
    | arr a2 =>
      have hl : eHm K E (E.map_dst a2) (rfl : E.fV u1 = E.fV u1) f1 ≫
          hpo K (vAr (E.fA a2)) rfl rfl =
          eHm K E (E.map_src a2) rfl (f1 ≫ hpo K (vAr a2) rfl rfl) :=
        ((eHm_c K E (E.map_src a2) (E.map_dst a2) rfl f1
          (hpo K (vAr a2) rfl rfl)).trans
          (congrArg (eHm K E (E.map_dst a2) rfl f1 ≫ ·) (eHm_a K E a2))).symm
      dsimp only [eIt, eD1, eD0, iD0]; simp only [zero_comp]
      exact ⟨fun h => (eHm_b K E (E.map_src a2) rfl).1
          ((hl.symm.trans h).trans (map_zero _).symm),
        fun h => hl.trans ((congrArg _ h).trans (map_zero _))⟩
  | arr a1 =>
    cases it2 with
    | pos u2 =>
      have hr : hpo K (vAr (E.fA a1)) rfl rfl ≫
          eHm K E (rfl : E.fV u2 = E.fV u2) (E.map_src a1) f0 =
          eHm K E rfl (E.map_dst a1) (hpo K (vAr a1) rfl rfl ≫ f0) :=
        ((eHm_c K E rfl (E.map_src a1) (E.map_dst a1)
          (hpo K (vAr a1) rfl rfl) f0).trans
          (congrArg (· ≫ eHm K E rfl (E.map_src a1) f0) (eHm_a K E a1))).symm
      dsimp only [eIt, eD1, eD0, iD0]; simp only [comp_zero]
      exact ⟨fun h => (eHm_b K E rfl (E.map_dst a1)).1
          ((map_zero _).trans (h.trans hr)),
        fun h => (map_zero _).symm.trans ((congrArg _ h).trans hr.symm)⟩
    | neg _ => exact ⟨fun _ => hzT.eq_of_tgt _ _, fun _ => hzS.eq_of_tgt _ _⟩
    | arr a2 =>
      have hl : eHm K E (E.map_dst a2) (E.map_dst a1) f1 ≫
          hpo K (vAr (E.fA a2)) rfl rfl =
          eHm K E (E.map_src a2) (E.map_dst a1) (f1 ≫ hpo K (vAr a2) rfl rfl) :=
        ((eHm_c K E (E.map_src a2) (E.map_dst a2) (E.map_dst a1) f1
          (hpo K (vAr a2) rfl rfl)).trans
          (congrArg (eHm K E (E.map_dst a2) (E.map_dst a1) f1 ≫ ·) (eHm_a K E a2))).symm
      have hr : hpo K (vAr (E.fA a1)) rfl rfl ≫
          eHm K E (E.map_src a2) (E.map_src a1) f0 =
          eHm K E (E.map_src a2) (E.map_dst a1) (hpo K (vAr a1) rfl rfl ≫ f0) :=
        ((eHm_c K E (E.map_src a2) (E.map_src a1) (E.map_dst a1)
          (hpo K (vAr a1) rfl rfl) f0).trans
          (congrArg (· ≫ eHm K E (E.map_src a2) (E.map_src a1) f0) (eHm_a K E a1))).symm
      exact ⟨fun h =>
        (eHm_b K E (E.map_src a2) (E.map_dst a1)).1 (hl.symm.trans (h.trans hr)),
        fun h => hl.trans ((congrArg _ h).trans hr.symm)⟩

private lemma eD_ht (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    (it1 it2 : SIt T) (f1 : itX K it1 (-1) ⟶ itX K it2 (-1))
    (f0 : itX K it1 0 ⟶ itX K it2 0) (h : itX K it1 0 ⟶ itX K it2 (-1)) :
    (eD1 K E it1 it2 f1 = iD0 K (eIt E it1) ≫ eDH K E it1 it2 h ∧
      eD0 K E it1 it2 f0 = eDH K E it1 it2 h ≫ iD0 K (eIt E it2)) ↔
    (f1 = iD0 K it1 ≫ h ∧ f0 = h ≫ iD0 K it2) := by
  have h1 : eD1 K E it1 it2 (iD0 K it1 ≫ h) =
      iD0 K (eIt E it1) ≫ eDH K E it1 it2 h := by
    have hzS := (pu_pf (MAlg K S)).2.2
    match it1, it2 with
    | .pos _, _ => exact hzS.eq_of_src _ _
    | .neg _, .pos _ | .arr _, .pos _ => exact hzS.eq_of_tgt _ _
    | .neg _, .neg _ | .neg _, .arr _ =>
      dsimp only [eD1, eDH, eIt, iD0]; exact (congrArg (eHm K E _ _) zero_comp).trans
        (((eHm K E _ _).map_zero).trans zero_comp.symm)
    | .arr a1, .neg _ =>
      exact (eHm_c K E rfl (E.map_src a1) (E.map_dst a1)
        (hpo K (vAr a1) rfl rfl) h).trans (congrArg (· ≫ _) (eHm_a K E a1))
    | .arr a1, .arr a2 =>
      exact (eHm_c K E (E.map_dst a2) (E.map_src a1) (E.map_dst a1)
        (hpo K (vAr a1) rfl rfl) h).trans (congrArg (· ≫ _) (eHm_a K E a1))
  have h0 : eD0 K E it1 it2 (h ≫ iD0 K it2) =
      eDH K E it1 it2 h ≫ iD0 K (eIt E it2) := by
    have hzS := (pu_pf (MAlg K S)).2.2
    match it1, it2 with
    | _, .neg _ => exact hzS.eq_of_tgt _ _
    | .neg _, .pos _ | .neg _, .arr _ => exact hzS.eq_of_src _ _
    | .pos _, .pos _ | .arr _, .pos _ =>
      dsimp only [eD0, eDH, eIt, iD0]; exact (congrArg (eHm K E _ _) comp_zero).trans
        (((eHm K E _ _).map_zero).trans comp_zero.symm)
    | .pos _, .arr a2 =>
      exact (eHm_c K E (E.map_src a2) (E.map_dst a2) rfl
        h (hpo K (vAr a2) rfl rfl)).trans (congrArg (_ ≫ ·) (eHm_a K E a2))
    | .arr a1, .arr a2 =>
      exact (eHm_c K E (E.map_src a2) (E.map_dst a2) (E.map_src a1)
        h (hpo K (vAr a2) rfl rfl)).trans (congrArg (_ ≫ ·) (eHm_a K E a2))
  rw [← h1, ← h0, (eD_bj K E it1 it2).1.1.eq_iff, (eD_bj K E it1 it2).2.1.1.eq_iff]

private noncomputable def eIH (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (φ : iCx K it1 ⟶ iCx K it2) : iCx K (eIt E it1) ⟶ iCx K (eIt E it2) :=
  mkIH K (eIt E it1) (eIt E it2)
    (eD1 K E it1 it2 (φ.f (-(1 : ℤ)))) (eD0 K E it1 it2 (φ.f 0))
    ((eD_cm K E it1 it2 (φ.f (-(1 : ℤ))) (φ.f 0)).mpr (iH_cm K φ))

private lemma mIH1 (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S}
    (f1 : itX K it1 (-1) ⟶ itX K it2 (-1)) (f0 : itX K it1 0 ⟶ itX K it2 0)
    (hw : f1 ≫ iD0 K it2 = iD0 K it1 ≫ f0) : (mkIH K it1 it2 f1 f0 hw).f (-(1 : ℤ)) = f1 := by
  dsimp only [mkIH]; rw [dif_pos rfl]; exact (id_comp _).trans (comp_id f1)

private lemma mIH0 (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S}
    (f1 : itX K it1 (-1) ⟶ itX K it2 (-1)) (f0 : itX K it1 0 ⟶ itX K it2 0)
    (hw : f1 ≫ iD0 K it2 = iD0 K it1 ≫ f0) : (mkIH K it1 it2 f1 f0 hw).f 0 = f0 := by
  dsimp only [mkIH]; rw [dif_neg (by omega), dif_pos rfl]; exact (id_comp _).trans (comp_id f0)

private lemma eIH_z (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (φ : iCx K it1 ⟶ iCx K it2) : (qFn (MAlg K S)).map (eIH K E φ) = 0 ↔
      (qFn (MAlg K T)).map φ = 0 := by
  rw [iH_z0, iH_z0]; dsimp only [eIH]; rw [mIH1 K, mIH0 K]
  refine ⟨fun ⟨h', hh'⟩ => ?_, fun ⟨h, hh⟩ =>
    ⟨eDH K E it1 it2 h, (eD_ht K E it1 it2 _ _ h).mpr hh⟩⟩
  obtain ⟨h, rfl⟩ := (eD_bj K E it1 it2).2.2.2 h'
  exact ⟨h, (eD_ht K E it1 it2 _ _ h).mp hh'⟩

private lemma em_s (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (ψ : iCx K (eIt E it1) ⟶ iCx K (eIt E it2)) :
    ∃ φ : iCx K it1 ⟶ iCx K it2, eIH K E φ = ψ := by
  obtain ⟨f1, hf1⟩ := (eD_bj K E it1 it2).1.2 (ψ.f (-(1 : ℤ)))
  obtain ⟨f0, hf0⟩ := (eD_bj K E it1 it2).2.1.2 (ψ.f 0)
  have hcm : f1 ≫ iD0 K it2 = iD0 K it1 ≫ f0 :=
    (eD_cm K E it1 it2 f1 f0).mp (by rw [hf1, hf0]; exact iH_cm K ψ)
  refine ⟨mkIH K it1 it2 f1 f0 hcm, HomologicalComplex.hom_ext _ _ fun i => ?_⟩
  by_cases h1 : i = -1
  · subst h1; dsimp only [eIH]; rw [mIH1, mIH1, hf1]
  · by_cases h0 : i = 0
    · subst h0; dsimp only [eIH]; rw [mIH0, mIH0, hf0]
    · exact (iCx_z K (eIt E it1) h1 h0).eq_of_src _ _

private lemma eIH_s (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (φ g : iCx K it1 ⟶ iCx K it2) (c : K) :
    eIH K E (φ - c • g) = eIH K E φ - c • eIH K E g := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases h1 : i = -1
  · subst h1
    change (eIH K E (φ - c • g)).f (-(1 : ℤ)) =
      (eIH K E φ).f (-(1 : ℤ)) - c • (eIH K E g).f (-(1 : ℤ))
    dsimp only [eIH]; rw [mIH1, mIH1, mIH1]
    have hsm : ∀ {u1 u2 : Fin T.nV} {v1 v2 : Fin S.nV} (e1 : v1 = E.fV u1) (e2 : v2 = E.fV u2)
        (a b : of (MAlg K T) (mPj K T u2) ⟶
          of (MAlg K T) (mPj K T u1)),
        eHm K E e1 e2 (a - c • b) = eHm K E e1 e2 a - c • eHm K E e1 e2 b :=
      fun e1 e2 a b => ((eHm K E e1 e2).map_sub a (c • b)).trans
        (congrArg _ ((eHm K E e1 e2).map_smul c b))
    have hsm' : ∀ {u1 u2 : Fin T.nV} {v1 v2 : Fin S.nV} (e1 : v1 = E.fV u1) (e2 : v2 = E.fV u2)
        (a b : of (MAlg K T) (mPj K T u2) ⟶
          of (MAlg K T) (mPj K T u1)),
        eHm K E e1 e2 (a - @HSMul.hSMul K _ _ (@instHSMul K _ (Linear.homModule _ _).toSMul) c b) =
          eHm K E e1 e2 a -
            @HSMul.hSMul K _ _ (@instHSMul K _ (Linear.homModule _ _).toSMul) c
              (eHm K E e1 e2 b) :=
      fun e1 e2 a b => (congrArg (eHm K E e1 e2)
        (congrArg (a - ·) (mp_cs K c b))).trans
        ((hsm e1 e2 a b).trans (congrArg _ (mp_cs K c _).symm))
    match it1, it2 with
    | .pos _, _ | .neg _, .pos _ | .arr _, .pos _ =>
      dsimp only [eD1]; exact (sub_eq_self.mpr (smul_zero c)).symm
    | .neg _, .neg _ | .neg _, .arr _ | .arr _, .neg _ | .arr _, .arr _ =>
      exact hsm' _ _ (φ.f (-(1 : ℤ))) (g.f (-(1 : ℤ)))
  · by_cases h0 : i = 0
    · subst h0
      change (eIH K E (φ - c • g)).f 0 =
        (eIH K E φ).f 0 - c • (eIH K E g).f 0
      dsimp only [eIH]; rw [mIH0, mIH0, mIH0]
      have hsm : ∀ {u1 u2 : Fin T.nV} {v1 v2 : Fin S.nV} (e1 : v1 = E.fV u1) (e2 : v2 = E.fV u2)
          (a b : of (MAlg K T) (mPj K T u2) ⟶
            of (MAlg K T) (mPj K T u1)),
          eHm K E e1 e2 (a - c • b) = eHm K E e1 e2 a - c • eHm K E e1 e2 b :=
        fun e1 e2 a b => ((eHm K E e1 e2).map_sub a (c • b)).trans
          (congrArg _ ((eHm K E e1 e2).map_smul c b))
      have hsm' : ∀ {u1 u2 : Fin T.nV} {v1 v2 : Fin S.nV} (e1 : v1 = E.fV u1) (e2 : v2 = E.fV u2)
          (a b : of (MAlg K T) (mPj K T u2) ⟶
            of (MAlg K T) (mPj K T u1)),
          eHm K E e1 e2 (a - @HSMul.hSMul K _ _ (@instHSMul K _
            (Linear.homModule _ _).toSMul) c b) =
            eHm K E e1 e2 a -
              @HSMul.hSMul K _ _ (@instHSMul K _ (Linear.homModule _ _).toSMul) c
                (eHm K E e1 e2 b) :=
        fun e1 e2 a b => (congrArg (eHm K E e1 e2)
          (congrArg (a - ·) (mp_cs K c b))).trans
          ((hsm e1 e2 a b).trans (congrArg _ (mp_cs K c _).symm))
      match it1, it2 with
      | .neg _, _ | .pos _, .neg _ | .arr _, .neg _ =>
        dsimp only [eD0]; exact (sub_eq_self.mpr (smul_zero c)).symm
      | .pos _, .pos _ | .pos _, .arr _ | .arr _, .pos _ | .arr _, .arr _ =>
        exact hsm' _ _ (φ.f 0) (g.f 0)
    · exact (iCx_z K (eIt E it1) h1 h0).eq_of_src _ _

private lemma eI_1d (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (g : iCx K it1 ⟶ iCx K it2) (hg : ∀ f : (qFn (MAlg K T)).obj (iCx K it1) ⟶
        (qFn (MAlg K T)).obj (iCx K it2), ∃! c : K, f = c • (qFn (MAlg K T)).map g) :
    ∀ f' : (qFn (MAlg K S)).obj (iCx K (eIt E it1)) ⟶
        (qFn (MAlg K S)).obj (iCx K (eIt E it2)),
      ∃! c : K, f' = c • (qFn (MAlg K S)).map (eIH K E g) := by
  let QT := qFn (MAlg K T)
  refine ih_1d K (eIH K E g) (fun hz => ?_) (fun ψ => ?_)
  · have hzT : QT.map g = 0 := (eIH_z K E g).mp hz
    have h01 : (0 : K) = 1 := (hg 0).unique (zero_smul K (QT.map g)).symm
      (by rw [one_smul, hzT])
    exact zero_ne_one h01
  · obtain ⟨φ, rfl⟩ := em_s K E ψ
    obtain ⟨c, hc, _⟩ := hg (QT.map φ)
    refine ⟨c, ?_⟩
    rw [← eIH_s, eIH_z]; have hms : QT.map (φ - c • g) = QT.map φ - c • QT.map g :=
      (QT.map_sub).trans (congrArg _ (QT.map_smul c g))
    rw [hms]; exact sub_eq_zero.mpr hc

private lemma eI_z0 (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (hz : ∀ f : (qFn (MAlg K T)).obj (iCx K it1) ⟶
        (qFn (MAlg K T)).obj (iCx K it2), f = 0) (f' : (qFn (MAlg K S)).obj (iCx K (eIt E it1)) ⟶
        (qFn (MAlg K S)).obj (iCx K (eIt E it2))) : f' = 0 := by
  let ψ : iCx K (eIt E it1) ⟶ iCx K (eIt E it2) := f'.out
  obtain ⟨φ, hφ⟩ := em_s K E ψ
  have h1 : (qFn (MAlg K S)).map ψ = f' := HomotopyCategory.quotient_map_out f'
  rw [← h1, ← hφ]; exact (eIH_z K E φ).mpr (hz _)

private def lAdj (n : ℕ) (i j : Fin n) : Bool := j.1 + 1 == i.1

private structure ACor (m : ℕ) : Type (u + 1) where
  S : MSpc
  wf : MSWF S
  U : Fin (m + 1) → SIt S
  noShift : ∀ i j, nSh1 S (U i) (U j)
  thick : th_s1 S U
  hom1 : ∀ (K : Type u) [Field K] (i j : Fin (m + 1)), lAdj (m + 1) i j = true →
    ∃ g : iCx K (U i) ⟶ iCx K (U j), ∀ f : (qFn (MAlg K S)).obj (iCx K (U i)) ⟶
          (qFn (MAlg K S)).obj (iCx K (U j)),
        ∃! c : K, f = c • (qFn (MAlg K S)).map g
  hom0 : ∀ (K : Type u) [Field K] (i j : Fin (m + 1)), i ≠ j → lAdj (m + 1) i j = false →
    ∀ f : (qFn (MAlg K S)).obj (iCx K (U i)) ⟶
        (qFn (MAlg K S)).obj (iCx K (U j)), f = 0

private structure LArm (p : ℕ) extends ACor.{u} p where
  lsink : Fin S.nV
  last_eq : U ⟨p, Nat.lt_succ_self p⟩ = .pos lsink
  hom_sink : ∀ i : Fin (p + 1), i.1 < p →
    (∀ v, U i = .pos v → ∀ q : VPt S, q.src = lsink → q.dst = v → False) ∧
    (∀ a, U i = .arr a → ∀ q : VPt S, q.src = lsink → q.dst = S.src a →
      isVl S (q.arrs ++ [a]))

private structure RArm (q : ℕ) extends ACor.{u} q where
  rsrc : Fin S.nV
  first_eq : U ⟨0, zero_lt_succ q⟩ = .neg rsrc
  hom_src : ∀ j : Fin (q + 1), 0 < j.1 →
    (∀ v, U j = .neg v → ∀ t : VPt S, t.src = v → t.dst = rsrc → False) ∧
    (∀ a, U j = .arr a → ∀ t : VPt S, t.src = S.dst a → t.dst = rsrc →
      isVl S (a :: t.arrs))

private def gSp {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : MSpc where
  nV := L.S.nV + R.S.nV + 2
  nA := L.S.nA + R.S.nA + 3
  src a :=
    if h1 : a.1 < L.S.nA then
      ⟨(L.S.src ⟨a.1, h1⟩).1, by have := (L.S.src ⟨a.1, h1⟩).2; omega⟩
    else if h2 : a.1 < L.S.nA + R.S.nA then
      ⟨L.S.nV + 2 + (R.S.src ⟨a.1 - L.S.nA, by omega⟩).1,
        by have := (R.S.src ⟨a.1 - L.S.nA, by omega⟩).2; omega⟩
    else if a.1 = L.S.nA + R.S.nA then ⟨L.lsink.1, by have := L.lsink.2; omega⟩
    else if a.1 = L.S.nA + R.S.nA + 1 then ⟨L.S.nV, by omega⟩
    else ⟨L.S.nV + 2 + R.rsrc.1, by have := R.rsrc.2; omega⟩
  dst a :=
    if h1 : a.1 < L.S.nA then
      ⟨(L.S.dst ⟨a.1, h1⟩).1, by have := (L.S.dst ⟨a.1, h1⟩).2; omega⟩
    else if h2 : a.1 < L.S.nA + R.S.nA then
      ⟨L.S.nV + 2 + (R.S.dst ⟨a.1 - L.S.nA, by omega⟩).1,
        by have := (R.S.dst ⟨a.1 - L.S.nA, by omega⟩).2; omega⟩
    else if a.1 = L.S.nA + R.S.nA then ⟨L.S.nV, by omega⟩
    else ⟨L.S.nV + 1, by omega⟩
  rk v :=
    if h1 : v.1 < L.S.nV then L.S.rk ⟨v.1, h1⟩
    else if h2 : v.1 = L.S.nV then L.S.bound + 1
    else if h3 : v.1 = L.S.nV + 1 then max L.S.bound R.S.bound + 2
    else R.S.rk ⟨v.1 - (L.S.nV + 2), by have := v.2; omega⟩
  rk_lt a := by
    let rkF : Fin (L.S.nV + R.S.nV + 2) → ℕ := fun v =>
      if h1 : v.1 < L.S.nV then L.S.rk ⟨v.1, h1⟩
      else if h2 : v.1 = L.S.nV then L.S.bound + 1
      else if h3 : v.1 = L.S.nV + 1 then max L.S.bound R.S.bound + 2
      else R.S.rk ⟨v.1 - (L.S.nV + 2), by have := v.2; omega⟩
    have hrkR : ∀ u : Fin R.S.nV,
        rkF ⟨L.S.nV + 2 + u.1, by have := u.2; omega⟩ = R.S.rk u := fun u => by
      dsimp only [rkF]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      exact congrArg R.S.rk (Fin.ext (Nat.add_sub_cancel_left _ _))
    have hrk1 : rkF ⟨L.S.nV, by omega⟩ = L.S.bound + 1 := by
      dsimp only [rkF]; rw [dif_neg (by omega), dif_pos rfl]
    have hrk2 : rkF ⟨L.S.nV + 1, by omega⟩ = max L.S.bound R.S.bound + 2 := by
      dsimp only [rkF]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
    change rkF _ < rkF _
    have := a.2
    by_cases h1 : a.1 < L.S.nA
    · simp only [dif_pos h1, rkF, (L.S.src ⟨a.1, h1⟩).2, (L.S.dst ⟨a.1, h1⟩).2, ↓reduceDIte]
      exact L.S.rk_lt ⟨a.1, h1⟩
    · by_cases h2 : a.1 < L.S.nA + R.S.nA
      · simp only [dif_neg h1, dif_pos h2]
        rw [hrkR, hrkR]; exact R.S.rk_lt ⟨a.1 - L.S.nA, by omega⟩
      · by_cases h3 : a.1 = L.S.nA + R.S.nA
        · simp only [dif_neg h1, dif_neg h2, if_pos h3]; rw [hrk1]
          dsimp only [rkF]; rw [dif_pos L.lsink.2]; have := L.S.rk_le ⟨L.lsink.1, L.lsink.2⟩; omega
        · by_cases h4 : a.1 = L.S.nA + R.S.nA + 1
          · simp only [dif_neg h1, dif_neg h2, if_neg h3, if_pos h4]; rw [hrk1, hrk2]; omega
          · simp only [dif_neg h1, dif_neg h2, if_neg h3, if_neg h4]; rw [hrkR, hrk2]
            have := R.S.rk_le R.rsrc; omega
  bound := max L.S.bound R.S.bound + 2
  rk_le v := by
    have := v.2
    split_ifs with h1 h2 h3
    · have := L.S.rk_le ⟨v.1, h1⟩; omega
    · omega
    · omega
    · have := R.S.rk_le ⟨v.1 - (L.S.nV + 2), by omega⟩; omega
  nR := 1 + L.S.nR + R.S.nR
  relHead r :=
    if h0 : r.1 = 0 then ⟨L.S.nA + R.S.nA, by omega⟩
    else if hL : r.1 < 1 + L.S.nR then
      ⟨(L.S.relHead ⟨r.1 - 1, by omega⟩).1, by have := (L.S.relHead ⟨r.1 - 1, by omega⟩).2; omega⟩
    else ⟨L.S.nA + (R.S.relHead ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).1, by
      have := (R.S.relHead ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).2; omega⟩
  relTail r :=
    if h0 : r.1 = 0 then [⟨L.S.nA + R.S.nA + 1, by omega⟩]
    else if hL : r.1 < 1 + L.S.nR then
      (L.S.relTail ⟨r.1 - 1, by omega⟩).map fun a => ⟨a.1, by have := a.2; omega⟩
    else (R.S.relTail ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).map fun a =>
      ⟨L.S.nA + a.1, by have := a.2; omega⟩
  relTail_ne r := by
    split_ifs with h0 hL
    · exact cons_ne_nil _ _
    · exact fun hc => L.S.relTail_ne _ (map_eq_nil_iff.mp hc)
    · exact fun hc => R.S.relTail_ne _ (map_eq_nil_iff.mp hc)
  relDst r :=
    if h0 : r.1 = 0 then ⟨L.S.nV + 1, by omega⟩
    else if hL : r.1 < 1 + L.S.nR then
      ⟨(L.S.relDst ⟨r.1 - 1, by omega⟩).1, by have := (L.S.relDst ⟨r.1 - 1, by omega⟩).2; omega⟩
    else ⟨L.S.nV + 2 + (R.S.relDst ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).1, by
      have := (R.S.relDst ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).2; omega⟩
  rel_disj r1 r2 a hm1 hm2 := by
    have hrange : ∀ (r : Fin (1 + L.S.nR + R.S.nR)) (b : Fin (L.S.nA + R.S.nA + 3)),
        b ∈ (if h0 : r.1 = 0 then (⟨L.S.nA + R.S.nA, by omega⟩ : Fin (L.S.nA + R.S.nA + 3))
          else if hL : r.1 < 1 + L.S.nR then
            ⟨(L.S.relHead ⟨r.1 - 1, by omega⟩).1,
              by have := (L.S.relHead ⟨r.1 - 1, by omega⟩).2; omega⟩
          else ⟨L.S.nA + (R.S.relHead ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).1,
            by have := (R.S.relHead ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).2; omega⟩) ::
          (if h0 : r.1 = 0 then [(⟨L.S.nA + R.S.nA + 1, by omega⟩ : Fin (L.S.nA + R.S.nA + 3))]
          else if hL : r.1 < 1 + L.S.nR then
            (L.S.relTail ⟨r.1 - 1, by omega⟩).map fun c => ⟨c.1, by have := c.2; omega⟩
          else (R.S.relTail ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).map fun c =>
            ⟨L.S.nA + c.1, by have := c.2; omega⟩) →
        (r.1 = 0 ∧ L.S.nA + R.S.nA ≤ b.1) ∨
        (∃ hpos : 0 < r.1, ∃ hL : r.1 < 1 + L.S.nR, ∃ hb : b.1 < L.S.nA, (⟨b.1, hb⟩ : Fin L.S.nA) ∈
            L.S.relHead ⟨r.1 - 1, by omega⟩ :: L.S.relTail ⟨r.1 - 1, by omega⟩) ∨
        (∃ hR : 1 + L.S.nR ≤ r.1, ∃ hb : L.S.nA ≤ b.1 ∧ b.1 < L.S.nA + R.S.nA,
          (⟨b.1 - L.S.nA, by omega⟩ : Fin R.S.nA) ∈
            R.S.relHead ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩ ::
              R.S.relTail ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩) := by
      intro r b hm
      by_cases h0 : r.1 = 0
      · simp only [dif_pos h0, mem_cons, not_mem_nil, or_false] at hm
        left; refine ⟨h0, ?_⟩; rcases hm with rfl | rfl <;> (dsimp only; omega)
      · by_cases hL : r.1 < 1 + L.S.nR
        · simp only [dif_neg h0, dif_pos hL, mem_cons, mem_map] at hm
          right; left; refine ⟨by omega, hL, ?_⟩
          rcases hm with rfl | ⟨c, hc, rfl⟩
          · exact ⟨(L.S.relHead _).2, mem_cons_self ..⟩
          · exact ⟨c.2, List.mem_cons_of_mem _ hc⟩
        · simp only [dif_neg h0, dif_neg hL, mem_cons, mem_map] at hm
          right; right; refine ⟨by omega, ?_⟩
          rcases hm with rfl | ⟨c, hc, rfl⟩
          · refine ⟨⟨by dsimp only; omega,
              by have := (R.S.relHead ⟨r.1 - (1 + L.S.nR), by have := r.2; omega⟩).2
                 dsimp only; omega⟩, ?_⟩
            simpa only [Nat.add_sub_cancel_left] using mem_cons_self ..
          · refine ⟨⟨by dsimp only; omega, by have := c.2; dsimp only; omega⟩, ?_⟩
            simpa only [Nat.add_sub_cancel_left] using List.mem_cons_of_mem _ hc
    rcases hrange r1 a hm1 with ⟨h10, h1b⟩ | ⟨h1p, h1L, hb1, hm1'⟩ | ⟨h1R, hb1, hm1'⟩ <;>
      rcases hrange r2 a hm2 with ⟨h20, h2b⟩ | ⟨h2p, h2L, hb2, hm2'⟩ | ⟨h2R, hb2, hm2'⟩ <;>
      try omega
    · have he := congrArg Fin.val (L.S.rel_disj _ _ ⟨a.1, hb1⟩ hm1' hm2')
      dsimp only at he; exact Fin.ext (by omega)
    · have he := congrArg Fin.val (R.S.rel_disj _ _ ⟨a.1 - L.S.nA, by omega⟩ hm1' hm2')
      dsimp only at he; exact Fin.ext (by omega)

private abbrev gVL {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (u : Fin L.S.nV) :
    Fin (gSp L R).nV := ⟨u.1, by have := u.2; change u.1 < L.S.nV + R.S.nV + 2; omega⟩
private abbrev gVR {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (v : Fin R.S.nV) :
    Fin (gSp L R).nV :=
  ⟨L.S.nV + 2 + v.1, by have := v.2; change L.S.nV + 2 + v.1 < L.S.nV + R.S.nV + 2; omega⟩
private abbrev gB1 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : Fin (gSp L R).nV :=
  ⟨L.S.nV, by change L.S.nV < L.S.nV + R.S.nV + 2; omega⟩
private abbrev gB2 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : Fin (gSp L R).nV :=
  ⟨L.S.nV + 1, by change L.S.nV + 1 < L.S.nV + R.S.nV + 2; omega⟩
private abbrev gAL {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (a : Fin L.S.nA) :
    Fin (gSp L R).nA := ⟨a.1, by have := a.2; change a.1 < L.S.nA + R.S.nA + 3; omega⟩
private abbrev gAR {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (a : Fin R.S.nA) :
    Fin (gSp L R).nA :=
  ⟨L.S.nA + a.1, by have := a.2; change L.S.nA + a.1 < L.S.nA + R.S.nA + 3; omega⟩
private abbrev gD1 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : Fin (gSp L R).nA :=
  ⟨L.S.nA + R.S.nA, by change L.S.nA + R.S.nA < L.S.nA + R.S.nA + 3; omega⟩
private abbrev gD2 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : Fin (gSp L R).nA :=
  ⟨L.S.nA + R.S.nA + 1, by change L.S.nA + R.S.nA + 1 < L.S.nA + R.S.nA + 3; omega⟩
private abbrev gD3 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : Fin (gSp L R).nA :=
  ⟨L.S.nA + R.S.nA + 2, by change L.S.nA + R.S.nA + 2 < L.S.nA + R.S.nA + 3; omega⟩

private lemma gALsd {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (a : Fin L.S.nA) :
    (gSp L R).src (gAL L R a) = gVL L R (L.S.src a) ∧
      (gSp L R).dst (gAL L R a) = gVL L R (L.S.dst a) := by
  simp [gSp, gAL, gVL, a.2]

private lemma gARsd {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (a : Fin R.S.nA) :
    (gSp L R).src (gAR L R a) = gVR L R (R.S.src a) ∧
      (gSp L R).dst (gAR L R a) = gVR L R (R.S.dst a) := by
  have h1 : ¬ L.S.nA + a.1 < L.S.nA := by omega
  have h2 : L.S.nA + a.1 < L.S.nA + R.S.nA := by have := a.2; omega
  exact ⟨Fin.ext (by dsimp only [gSp, gAR, gVR]; simp only [dif_neg h1, dif_pos h2,
      Nat.add_sub_cancel_left]),
    Fin.ext (by dsimp only [gSp, gAR, gVR]; simp only [dif_neg h1, dif_pos h2,
      Nat.add_sub_cancel_left])⟩

private lemma gD_sd {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) :
    (gSp L R).src (gD1 L R) = gVL L R L.lsink ∧ (gSp L R).dst (gD1 L R) = gB1 L R ∧
      (gSp L R).src (gD2 L R) = gB1 L R ∧ (gSp L R).dst (gD2 L R) = gB2 L R ∧
      (gSp L R).src (gD3 L R) = gVR L R R.rsrc ∧ (gSp L R).dst (gD3 L R) = gB2 L R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [gSp, gD1, gD2, gD3, gVL, gVR, gB1, gB2]
     rw [dif_neg (by omega), dif_neg (by omega)]; simp)

private lemma gALi {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : Function.Injective (gAL L R) :=
  fun _ _ h => Fin.ext (congrArg (fun z : Fin (gSp L R).nA => z.1) h)

private lemma gV_i {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : Function.Injective (gVL L R) :=
  fun _ _ h => Fin.ext (congrArg (fun z : Fin (gSp L R).nV => z.1) h)

private lemma mR_gc {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (r : Fin (gSp L R).nR) :
    mRl (gSp L R) r = [gD1 L R, gD2 L R] ∨
    (∃ rL : Fin L.S.nR, mRl (gSp L R) r = (mRl L.S rL).map (gAL L R)) ∨
    (∃ rR : Fin R.S.nR, mRl (gSp L R) r = (mRl R.S rR).map (gAR L R)) := by
  have hr : r.1 < 1 + L.S.nR + R.S.nR := r.2
  by_cases h0 : r.1 = 0
  · left; dsimp only [mRl, gSp]; rw [dif_pos h0, dif_pos h0]; rfl
  · by_cases hL : r.1 < 1 + L.S.nR
    · right; left; refine ⟨⟨r.1 - 1, by omega⟩, ?_⟩
      dsimp only [mRl, gSp]; rw [dif_neg h0, dif_pos hL, dif_neg h0, dif_pos hL]; rfl
    · right; right; refine ⟨⟨r.1 - (1 + L.S.nR), by omega⟩, ?_⟩
      dsimp only [mRl, gSp]; rw [dif_neg h0, dif_neg hL, dif_neg h0, dif_neg hL]; rfl

private lemma gSp_w {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : MSWF (gSp L R) := by
  have hcL : ∀ {u l v}, isCh L.S u l v →
      isCh (gSp L R) (gVL L R u) (l.map (gAL L R)) (gVL L R v) := by
    intro u l v h; induction l generalizing u with
    | nil => exact congrArg (gVL L R) h
    | cons a t ih =>
      exact ⟨(gALsd L R a).1.trans (congrArg (gVL L R) h.1), (gALsd L R a).2.symm ▸ ih h.2⟩
  have hcR : ∀ {u l v}, isCh R.S u l v →
      isCh (gSp L R) (gVR L R u) (l.map (gAR L R)) (gVR L R v) := by
    intro u l v h; induction l generalizing u with
    | nil => exact congrArg (gVR L R) h
    | cons a t ih =>
      exact ⟨(gARsd L R a).1.trans (congrArg (gVR L R) h.1), (gARsd L R a).2.symm ▸ ih h.2⟩
  refine ⟨fun r => ?_⟩
  have hr' : r.1 < 1 + L.S.nR + R.S.nR := r.2
  have hD := gD_sd L R
  by_cases h0 : r.1 = 0
  · have hr0 : (gSp L R).relHead r = gD1 L R := dif_pos h0
    have ht0 : (gSp L R).relTail r = [gD2 L R] := dif_pos h0
    have hd0 : (gSp L R).relDst r = gB2 L R := dif_pos h0
    rw [hr0, ht0, hd0, hD.2.1]; exact ⟨hD.2.2.1, hD.2.2.2.1⟩
  · by_cases hL : r.1 < 1 + L.S.nR
    · let rL : Fin L.S.nR := ⟨r.1 - 1, by omega⟩
      have hr : (gSp L R).relHead r = gAL L R (L.S.relHead rL) :=
        (dif_neg h0).trans (dif_pos hL)
      have ht : (gSp L R).relTail r = (L.S.relTail rL).map (gAL L R) :=
        (dif_neg h0).trans (dif_pos hL)
      have hd : (gSp L R).relDst r = gVL L R (L.S.relDst rL) :=
        (dif_neg h0).trans (dif_pos hL)
      rw [hr, ht, hd, (gALsd L R _).2]; exact hcL (L.wf.tail_chain rL)
    · let rR : Fin R.S.nR := ⟨r.1 - (1 + L.S.nR), by omega⟩
      have hr : (gSp L R).relHead r = gAR L R (R.S.relHead rR) :=
        (dif_neg h0).trans (dif_neg hL)
      have ht : (gSp L R).relTail r = (R.S.relTail rR).map (gAR L R) :=
        (dif_neg h0).trans (dif_neg hL)
      have hd : (gSp L R).relDst r = gVR L R (R.S.relDst rR) :=
        (dif_neg h0).trans (dif_neg hL)
      rw [hr, ht, hd, (gARsd L R _).2]; exact hcR (R.wf.tail_chain rR)

private lemma inf_m {α β : Type} {f : α → β} (hf : Function.Injective f)
    (l1 l2 : List α) : l1.map f <:+: l2.map f ↔ l1 <:+: l2 := by
  refine ⟨fun ⟨pre, suf, h⟩ => ?_, fun ⟨pre, suf, h⟩ =>
    ⟨pre.map f, suf.map f, by rw [← h, map_append, map_append]⟩⟩
  refine ⟨l2.take pre.length, l2.drop (pre.length + l1.length), (List.map_injective_iff.mpr hf) ?_⟩
  have hl1 : l1.length = (l1.map f).length := (length_map f).symm
  rw [map_append, map_append, List.map_take, List.map_drop, ← h,
    append_assoc pre, List.take_left, ← append_assoc pre, hl1,
    ← length_append, List.drop_left]

private lemma in_sn {α : Type} {m l : List α} {x : α} (hx : x ∉ m)
    (h : m <:+: l ++ [x]) : m <:+: l := by
  obtain ⟨pre, suf, heq⟩ := h
  cases suf using List.reverseRecOn with
  | nil =>
    rw [append_nil] at heq
    cases m using List.reverseRecOn with
    | nil => exact ⟨[], l, List.nil_append l⟩
    | append_singleton m' y =>
      rw [← append_assoc] at heq; have hxy : y = x := by
        have := List.append_inj_right' heq rfl; exact List.singleton_injective this
      subst hxy; exact (hx (List.mem_append_right m' (List.mem_singleton_self y))).elim
  | append_singleton suf' y =>
    have heq' : (pre ++ m ++ suf') ++ [y] = l ++ [x] := by simp [← heq, append_assoc]
    exact ⟨pre, suf', (append_inj' heq' rfl).1⟩

private lemma gv_L {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    (l : List (Fin L.S.nA)) : isVl (gSp L R) (l.map (gAL L R)) ↔ isVl L.S l := by
  have hinj : Function.Injective (gAL L R) := gALi L R
  refine ⟨fun hv rL hi =>
    hv ⟨1 + rL.1, by have := rL.2; change 1 + rL.1 < 1 + L.S.nR + R.S.nR; omega⟩ ?_,
    fun hv r hi => ?_⟩
  · have hm : mRl (gSp L R)
        ⟨1 + rL.1, by have := rL.2; change 1 + rL.1 < 1 + L.S.nR + R.S.nR; omega⟩ =
        (mRl L.S rL).map (gAL L R) := by
      have h0 : 1 + rL.1 ≠ 0 := by omega
      have hL : 1 + rL.1 < 1 + L.S.nR := by have := rL.2; omega
      dsimp only [mRl, gSp]; rw [dif_neg h0, dif_pos hL, dif_neg h0, dif_pos hL]
      have hr : (⟨1 + rL.1 - 1, by omega⟩ : Fin L.S.nR) = rL := Fin.ext (by dsimp; omega)
      exact congr_arg₂ List.cons (Fin.ext (by dsimp only; rw [hr]))
        (by rw [hr]; rfl)
    rw [hm]; exact (inf_m hinj _ _).mpr hi
  · rcases mR_gc L R r with hm | ⟨rL, hm⟩ | ⟨rR, hm⟩
    · rw [hm] at hi
      have hmem := hi.subset (mem_cons_self ..)
      simp only [mem_map] at hmem; obtain ⟨a, _, ha⟩ := hmem
      have := congrArg Fin.val ha; dsimp [gAL, gD1] at this; have := a.2; omega
    · rw [hm] at hi; exact hv rL ((inf_m hinj _ _).mp hi)
    · rw [hm] at hi
      have hmem := hi.subset (by simp [mRl] : gAR L R (R.S.relHead rR) ∈ _)
      simp only [mem_map] at hmem; obtain ⟨a, _, ha⟩ := hmem
      have := congrArg Fin.val ha; dsimp [gAL, gAR] at this; have := a.2; omega

private lemma gv_R {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    (l : List (Fin R.S.nA)) : isVl (gSp L R) (l.map (gAR L R)) ↔ isVl R.S l := by
  have hinj : Function.Injective (gAR L R) := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun z : Fin (gSp L R).nA => z.1) h))
  refine ⟨fun hv rR hi =>
    hv ⟨1 + L.S.nR + rR.1, by
      have := rR.2; change 1 + L.S.nR + rR.1 < 1 + L.S.nR + R.S.nR; omega⟩ ?_,
    fun hv r hi => ?_⟩
  · have hm : mRl (gSp L R)
        ⟨1 + L.S.nR + rR.1, by
          have := rR.2; change 1 + L.S.nR + rR.1 < 1 + L.S.nR + R.S.nR; omega⟩ =
        (mRl R.S rR).map (gAR L R) := by
      have h0 : 1 + L.S.nR + rR.1 ≠ 0 := by omega
      have hL : ¬ 1 + L.S.nR + rR.1 < 1 + L.S.nR := by omega
      dsimp only [mRl, gSp]; rw [dif_neg h0, dif_neg hL, dif_neg h0, dif_neg hL]
      have hr : (⟨1 + L.S.nR + rR.1 - (1 + L.S.nR), by have := rR.2; omega⟩ : Fin R.S.nR) = rR :=
        Fin.ext (by dsimp; omega)
      exact congr_arg₂ List.cons (Fin.ext (by dsimp only; rw [hr]))
        (by rw [hr]; rfl)
    rw [hm]; exact (inf_m hinj _ _).mpr hi
  · rcases mR_gc L R r with hm | ⟨rL, hm⟩ | ⟨rR, hm⟩
    · rw [hm] at hi
      have hmem := hi.subset (mem_cons_self ..)
      simp only [mem_map] at hmem; obtain ⟨a, _, ha⟩ := hmem
      have := congrArg Fin.val ha; dsimp [gAR, gD1] at this; have := a.2; omega
    · rw [hm] at hi
      have hmem := hi.subset (by simp [mRl] : gAL L R (L.S.relHead rL) ∈ _)
      simp only [mem_map] at hmem; obtain ⟨a, _, ha⟩ := hmem
      have := congrArg Fin.val ha; dsimp [gAL, gAR] at this; have := (L.S.relHead rL).2; omega
    · rw [hm] at hi; exact hv rR ((inf_m hinj _ _).mp hi)

private lemma gv_1 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    {l : List (Fin L.S.nA)} (hv : isVl L.S l) : isVl (gSp L R) (l.map (gAL L R) ++ [gD1 L R]) := by
  intro r hi
  have hvS := (gv_L L R l).mpr hv
  rcases mR_gc L R r with hm | ⟨rL, hm⟩ | ⟨rR, hm⟩
  · rw [hm] at hi
    have hmem := hi.subset (by simp : gD2 L R ∈ [gD1 L R, gD2 L R])
    simp only [List.mem_append, mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨a, _, ha⟩ | ha
    · have := congrArg Fin.val ha; dsimp [gAL, gD2] at this; have := a.2; omega
    · have := congrArg Fin.val ha; dsimp [gD1, gD2] at this; omega
  · have hni : gD1 L R ∉ mRl (gSp L R) r := by
      rw [hm]; simp only [mem_map]; rintro ⟨a, _, ha⟩
      have := congrArg Fin.val ha; dsimp [gAL, gD1] at this; have := a.2; omega
    exact hvS r (in_sn hni hi)
  · have hni : gD1 L R ∉ mRl (gSp L R) r := by
      rw [hm]; simp only [mem_map]; rintro ⟨a, _, ha⟩
      have := congrArg Fin.val ha; dsimp [gAR, gD1] at this; have := a.2; omega
    exact hvS r (in_sn hni hi)

private lemma gv_3 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    {l : List (Fin R.S.nA)} (hv : isVl R.S l) : isVl (gSp L R) (l.map (gAR L R) ++ [gD3 L R]) := by
  intro r hi
  have hvS := (gv_R L R l).mpr hv
  have hni : gD3 L R ∉ mRl (gSp L R) r := by
    rcases mR_gc L R r with hm | ⟨rL, hm⟩ | ⟨rR, hm⟩ <;> rw [hm]
    · simp only [mem_cons, not_mem_nil, or_false]; rintro (ha | ha) <;>
        (have := congrArg Fin.val ha; dsimp [gD1, gD2, gD3] at this; omega)
    · simp only [mem_map]; rintro ⟨a, _, ha⟩
      have := congrArg Fin.val ha; dsimp [gAL, gD3] at this; have := a.2; omega
    · simp only [mem_map]; rintro ⟨a, _, ha⟩
      have := congrArg Fin.val ha; dsimp [gAR, gD3] at this; have := a.2; omega
  exact hvS r (in_sn hni hi)

private lemma gl_ac {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (a : Fin (gSp L R).nA) :
    (∃ aL, a = gAL L R aL) ∨ (∃ aR, a = gAR L R aR) ∨ a = gD1 L R ∨ a = gD2 L R ∨ a = gD3 L R := by
  have ha : a.1 < L.S.nA + R.S.nA + 3 := a.2
  by_cases h1 : a.1 < L.S.nA
  · exact inl ⟨⟨a.1, h1⟩, rfl⟩
  · by_cases h2 : a.1 < L.S.nA + R.S.nA
    · exact inr (inl ⟨⟨a.1 - L.S.nA, by omega⟩, Fin.ext (by dsimp [gAR]; omega)⟩)
    · by_cases h3 : a.1 = L.S.nA + R.S.nA
      · exact inr (inr (inl (Fin.ext h3)))
      · by_cases h4 : a.1 = L.S.nA + R.S.nA + 1
        · exact inr (inr (inr (inl (Fin.ext h4))))
        · exact inr (inr (inr (inr (Fin.ext (by dsimp [gD3]; omega)))))

private lemma g_cls {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) :
    ∀ (l : List (Fin (gSp L R).nA)) (u w : Fin (gSp L R).nV),
      isCh (gSp L R) u l w → isVl (gSp L R) l → (u = gB2 L R → w = gB2 L R ∧ l = []) ∧
      (u = gB1 L R → (w = gB1 L R ∧ l = []) ∨ (w = gB2 L R ∧ l = [gD2 L R])) ∧
      (∀ uL, u = gVL L R uL → (∃ (wL : Fin L.S.nV) (qL : List (Fin L.S.nA)),
          w = gVL L R wL ∧ l = qL.map (gAL L R) ∧ isCh L.S uL qL wL ∧ isVl L.S qL) ∨
        (∃ qL : List (Fin L.S.nA), w = gB1 L R ∧ l = qL.map (gAL L R) ++ [gD1 L R] ∧
            isCh L.S uL qL L.lsink ∧ isVl L.S qL)) ∧ (∀ uR, u = gVR L R uR →
        (∃ (wR : Fin R.S.nV) (tR : List (Fin R.S.nA)),
          w = gVR L R wR ∧ l = tR.map (gAR L R) ∧ isCh R.S uR tR wR ∧ isVl R.S tR) ∨
        (∃ tR : List (Fin R.S.nA), w = gB2 L R ∧ l = tR.map (gAR L R) ++ [gD3 L R] ∧
            isCh R.S uR tR R.rsrc ∧ isVl R.S tR))
  | [], u, w, hc, _ => by
    subst hc
    exact ⟨fun h => ⟨h, rfl⟩, fun h => inl ⟨h, rfl⟩,
      fun uL h => inl ⟨uL, [], h, rfl, rfl, vl_nl L.S⟩,
      fun uR h => inl ⟨uR, [], h, rfl, rfl, vl_nl R.S⟩⟩
  | a :: t, u, w, ⟨ha, ht⟩, hv => by
    have hD := gD_sd L R
    have hvt : isVl (gSp L R) t := fun r ⟨pre, suf, he⟩ =>
      hv r ⟨a :: pre, suf, by simp [he]⟩
    have ih := g_cls L R t ((gSp L R).dst a) w ht hvt
    have hsrc_ne_b2 : (gSp L R).src a ≠ gB2 L R := by
      rcases gl_ac L R a with ⟨aL, rfl⟩ | ⟨aR, rfl⟩ | rfl | rfl | rfl
      · rw [(gALsd L R aL).1]; intro hc
        have h1 : (L.S.src aL).1 = L.S.nV + 1 := congrArg Fin.val hc
        have := (L.S.src aL).2; omega
      · rw [(gARsd L R aR).1]; intro hc
        have h1 : L.S.nV + 2 + (R.S.src aR).1 = L.S.nV + 1 := congrArg Fin.val hc; omega
      · rw [hD.1]; intro hc
        have h1 : L.lsink.1 = L.S.nV + 1 := congrArg Fin.val hc; have := L.lsink.2; omega
      · rw [hD.2.2.1]; intro hc
        have h1 : L.S.nV = L.S.nV + 1 := congrArg Fin.val hc; omega
      · rw [hD.2.2.2.2.1]; intro hc
        have h1 : L.S.nV + 2 + R.rsrc.1 = L.S.nV + 1 := congrArg Fin.val hc; omega
    refine ⟨fun hu => (hsrc_ne_b2 (ha.trans hu)).elim, fun hu => ?_,
      fun uL hu => ?_, fun uR hu => ?_⟩
    · have ha2 : a = gD2 L R := by
        rcases gl_ac L R a with ⟨aL, rfl⟩ | ⟨aR, rfl⟩ | rfl | rfl | rfl
        · exfalso; have h1 : (L.S.src aL).1 = L.S.nV :=
            congrArg Fin.val ((gALsd L R aL).1.symm.trans (ha.trans hu))
          have := (L.S.src aL).2; omega
        · exfalso; have h1 : L.S.nV + 2 + (R.S.src aR).1 = L.S.nV :=
            congrArg Fin.val ((gARsd L R aR).1.symm.trans (ha.trans hu)); omega
        · exfalso; have h1 : L.lsink.1 = L.S.nV :=
            congrArg Fin.val (hD.1.symm.trans (ha.trans hu))
          have := L.lsink.2; omega
        · rfl
        · exfalso; have h1 : L.S.nV + 2 + R.rsrc.1 = L.S.nV :=
            congrArg Fin.val (hD.2.2.2.2.1.symm.trans (ha.trans hu)); omega
      subst ha2; obtain ⟨hw, rfl⟩ := ih.1 hD.2.2.2.1; exact inr ⟨hw, rfl⟩
    · rcases gl_ac L R a with ⟨aL, rfl⟩ | ⟨aR, rfl⟩ | rfl | rfl | rfl
      · have hs : L.S.src aL = uL := gV_i L R ((gALsd L R aL).1.symm.trans (ha.trans hu))
        rcases ih.2.2.1 (L.S.dst aL) (gALsd L R aL).2 with
          ⟨wL, qL, hw, htl, hcq, _⟩ | ⟨qL, hw, htl, hcq, _⟩
        · have hv' : isVl L.S (aL :: qL) :=
            (gv_L L R (aL :: qL)).mp (by rw [List.map_cons, ← htl]; exact hv)
          exact inl ⟨wL, aL :: qL, hw, by simp [htl], ⟨hs, hcq⟩, hv'⟩
        · have hvl : isVl (gSp L R) ((aL :: qL).map (gAL L R)) := fun r ⟨pre, suf, he⟩ =>
            hv r ⟨pre, suf ++ [gD1 L R], by
              rw [htl, ← List.cons_append, ← List.map_cons, ← he]; simp [append_assoc]⟩
          exact inr ⟨aL :: qL, hw, by simp [htl], ⟨hs, hcq⟩, (gv_L L R _).mp hvl⟩
      · exfalso; have h1 : L.S.nV + 2 + (R.S.src aR).1 = uL.1 :=
          congrArg Fin.val ((gARsd L R aR).1.symm.trans (ha.trans hu))
        have := uL.2; omega
      · have hs : L.lsink = uL := gV_i L R (hD.1.symm.trans (ha.trans hu))
        rcases ih.2.1 hD.2.1 with ⟨hw, rfl⟩ | ⟨_, rfl⟩
        · exact inr ⟨[], hw, rfl, hs.symm, vl_nl L.S⟩
        · exact (hv ⟨0, by change 0 < 1 + L.S.nR + R.S.nR; omega⟩ ⟨[], [], rfl⟩).elim
      · exfalso; have h1 : L.S.nV = uL.1 :=
          congrArg Fin.val (hD.2.2.1.symm.trans (ha.trans hu))
        have := uL.2; omega
      · exfalso; have h1 : L.S.nV + 2 + R.rsrc.1 = uL.1 :=
          congrArg Fin.val (hD.2.2.2.2.1.symm.trans (ha.trans hu))
        have := uL.2; omega
    · rcases gl_ac L R a with ⟨aL, rfl⟩ | ⟨aR, rfl⟩ | rfl | rfl | rfl
      · exfalso; have h1 : (L.S.src aL).1 = L.S.nV + 2 + uR.1 :=
          congrArg Fin.val ((gALsd L R aL).1.symm.trans (ha.trans hu))
        have := (L.S.src aL).2; omega
      · have hs : R.S.src aR = uR := Fin.ext (Nat.add_left_cancel
          (congrArg (fun z : Fin (gSp L R).nV => z.1)
            ((gARsd L R aR).1.symm.trans (ha.trans hu))))
        rcases ih.2.2.2 (R.S.dst aR) (gARsd L R aR).2 with
          ⟨wR, tR, hw, htl, hct, _⟩ | ⟨tR, hw, htl, hct, _⟩
        · have hv' : isVl R.S (aR :: tR) :=
            (gv_R L R (aR :: tR)).mp (by rw [List.map_cons, ← htl]; exact hv)
          exact inl ⟨wR, aR :: tR, hw, by simp [htl], ⟨hs, hct⟩, hv'⟩
        · have hvr : isVl (gSp L R) ((aR :: tR).map (gAR L R)) := fun r ⟨pre, suf, he⟩ =>
            hv r ⟨pre, suf ++ [gD3 L R], by
              rw [htl, ← List.cons_append, ← List.map_cons, ← he]; simp [append_assoc]⟩
          exact inr ⟨aR :: tR, hw, by simp [htl], ⟨hs, hct⟩, (gv_R L R _).mp hvr⟩
      · exfalso; have h1 : L.lsink.1 = L.S.nV + 2 + uR.1 :=
          congrArg Fin.val (hD.1.symm.trans (ha.trans hu))
        have := L.lsink.2; omega
      · exfalso; have h1 : L.S.nV = L.S.nV + 2 + uR.1 :=
          congrArg Fin.val (hD.2.2.1.symm.trans (ha.trans hu)); omega
      · have hs : R.rsrc = uR := Fin.ext (Nat.add_left_cancel
          (congrArg (fun z : Fin (gSp L R).nV => z.1)
            (hD.2.2.2.2.1.symm.trans (ha.trans hu))))
        obtain ⟨hw, rfl⟩ := ih.1 hD.2.2.2.2.2
        exact inr ⟨[], hw, rfl, hs.symm, vl_nl R.S⟩

private def gEL {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : SEmb L.S (gSp L R) where
  fV := gVL L R
  fV_inj := gV_i L R
  fA := gAL L R
  fA_inj := gALi L R
  map_src a := (gALsd L R a).1
  map_dst a := (gALsd L R a).2
  valid_iff := gv_L L R
  path_surj vp u v hu hv := by
    rcases (g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid).2.2.1 u hu with
      ⟨wL, qL, hw, hl, hcq, hvq⟩ | ⟨_, hw, _, _, _⟩
    · have hvw : wL = v := gV_i L R (hw.symm.trans hv)
      subst hvw; exact ⟨⟨u, wL, qL, hcq, hvq⟩, rfl, rfl, hl⟩
    · exfalso; have h1 := congrArg Fin.val (hw.symm.trans hv); have := v.2
      change L.S.nV = v.1 at h1; omega

private def gER {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : SEmb R.S (gSp L R) where
  fV := gVR L R
  fV_inj _ _ h :=
    Fin.ext (Nat.add_left_cancel (congrArg (fun z : Fin (gSp L R).nV => z.1) h))
  fA := gAR L R
  fA_inj _ _ h :=
    Fin.ext (Nat.add_left_cancel (congrArg (fun z : Fin (gSp L R).nA => z.1) h))
  map_src a := (gARsd L R a).1
  map_dst a := (gARsd L R a).2
  valid_iff := gv_R L R
  path_surj vp u v hu hv := by
    rcases (g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid).2.2.2 u hu with
      ⟨wR, tR, hw, hl, hct, hvt⟩ | ⟨_, hw, _, _, _⟩
    · have hvw : wR = v := Fin.ext (Nat.add_left_cancel
        (congrArg (fun z : Fin (gSp L R).nV => z.1) (hw.symm.trans hv)))
      subst hvw; exact ⟨⟨u, wR, tR, hct, hvt⟩, rfl, rfl, hl⟩
    · exfalso; have h1 := congrArg Fin.val (hw.symm.trans hv)
      change L.S.nV + 1 = L.S.nV + 2 + v.1 at h1; omega

private def gPD1 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (qL : VPt L.S)
    (hq : qL.dst = L.lsink) : VPt (gSp L R) :=
  vAp (eVP (gEL L R) qL) (vAr (gD1 L R))
    ((congrArg (gVL L R) hq).trans (gD_sd L R).1.symm) (gv_1 L R qL.valid)

private def gPD3 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) (tR : VPt R.S)
    (ht : tR.dst = R.rsrc) : VPt (gSp L R) :=
  vAp (eVP (gER L R) tR) (vAr (gD3 L R))
    ((congrArg (gVR L R) ht).trans (gD_sd L R).2.2.2.2.1.symm) (gv_3 L R tR.valid)

private lemma g_cvp {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : card (VPt (gSp L R)) =
      card (VPt L.S) + card (VPt R.S) +
        card { qL : VPt L.S // qL.dst = L.lsink } +
        card { tR : VPt R.S // tR.dst = R.rsrc } + 3 := by
  let Dom := (VPt L.S ⊕ VPt R.S) ⊕
    ({ qL : VPt L.S // qL.dst = L.lsink } ⊕ ({ tR : VPt R.S // tR.dst = R.rsrc } ⊕ Fin 3))
  let f : Dom → VPt (gSp L R)
    | .inl (.inl qL) => eVP (gEL L R) qL
    | .inl (.inr tR) => eVP (gER L R) tR
    | .inr (.inl qL) => gPD1 L R qL.1 qL.2
    | .inr (.inr (.inl tR)) => gPD3 L R tR.1 tR.2
    | .inr (.inr (.inr k)) =>
        if k.1 = 0 then vId (gB1 L R) else if k.1 = 1 then vId (gB2 L R) else vAr (gD2 L R)
  let htag : Dom → ℕ := fun
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr (.inl _) => 2
    | .inr (.inr (.inl _)) => 3
    | .inr (.inr (.inr _)) => 4
  have htag_eq : ∀ x y : Dom, f x = f y → htag x = htag y := by
    have hsd : ∀ x : Dom, (htag x = 0 → (f x).src.1 < L.S.nV ∧ (f x).dst.1 < L.S.nV) ∧
        (htag x = 1 → L.S.nV + 2 ≤ (f x).src.1 ∧ L.S.nV + 2 ≤ (f x).dst.1) ∧
        (htag x = 2 → (f x).src.1 < L.S.nV ∧ (f x).dst.1 = L.S.nV) ∧
        (htag x = 3 → L.S.nV + 2 ≤ (f x).src.1 ∧ (f x).dst.1 = L.S.nV + 1) ∧
        (htag x = 4 → (f x).src.1 = L.S.nV ∨ (f x).src.1 = L.S.nV + 1) := by
      rintro ((qL | tR) | (qL | (tR | k)))
      · exact ⟨fun _ => ⟨qL.src.2, qL.dst.2⟩, fun h => by dsimp [htag] at h; omega,
          fun h => by dsimp [htag] at h; omega, fun h => by dsimp [htag] at h; omega,
          fun h => by dsimp [htag] at h; omega⟩
      · exact ⟨fun h => by dsimp [htag] at h; omega,
          fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
          fun h => by dsimp [htag] at h; omega, fun h => by dsimp [htag] at h; omega,
          fun h => by dsimp [htag] at h; omega⟩
      · exact ⟨fun h => by dsimp [htag] at h; omega, fun h => by dsimp [htag] at h; omega,
          fun _ => ⟨qL.1.src.2, congrArg Fin.val (gD_sd L R).2.1⟩,
          fun h => by dsimp [htag] at h; omega, fun h => by dsimp [htag] at h; omega⟩
      · exact ⟨fun h => by dsimp [htag] at h; omega, fun h => by dsimp [htag] at h; omega,
          fun h => by dsimp [htag] at h; omega,
          fun _ => ⟨Nat.le_add_right _ _, congrArg Fin.val (gD_sd L R).2.2.2.2.2⟩,
          fun h => by dsimp [htag] at h; omega⟩
      · refine ⟨fun h => by dsimp [htag] at h; omega, fun h => by dsimp [htag] at h; omega,
          fun h => by dsimp [htag] at h; omega, fun h => by dsimp [htag] at h; omega, fun _ => ?_⟩
        dsimp only [f]; split_ifs
        · exact inl rfl
        · exact inr rfl
        · exact inl (congrArg Fin.val (gD_sd L R).2.2.1)
    intro x y hxy
    have hs := congrArg (fun z => z.src.1) hxy
    have hd := congrArg (fun z => z.dst.1) hxy
    have hx := hsd x; have hy := hsd y
    rcases x with ((_ | _) | (_ | (_ | _))) <;> rcases y with ((_ | _) | (_ | (_ | _))) <;>
      dsimp only [htag] at * <;> omega
  have hinj : Function.Injective f := by
    intro x y hxy
    have ht := htag_eq x y hxy
    rcases x with ((q1 | t1) | (q1 | (t1 | k1))) <;>
      rcases y with ((q2 | t2) | (q2 | (t2 | k2))) <;> dsimp only [htag] at ht <;> try omega
    · exact congrArg (Sum.inl ∘ Sum.inl) (eVPi (gEL L R) hxy)
    · exact congrArg (Sum.inl ∘ Sum.inr) (eVPi (gER L R) hxy)
    · have hxy' : gPD1 L R q1.1 q1.2 = gPD1 L R q2.1 q2.2 := hxy
      have hs := congrArg VPt.src hxy'
      have ha := (append_inj' (congrArg VPt.arrs hxy') rfl).1
      have he : eVP (gEL L R) q1.1 = eVP (gEL L R) q2.1 := vp_ex hs ha
      exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (eVPi (gEL L R) he))
    · have hxy' : gPD3 L R t1.1 t1.2 = gPD3 L R t2.1 t2.2 := hxy
      have hs := congrArg VPt.src hxy'
      have ha := (append_inj' (congrArg VPt.arrs hxy') rfl).1
      have he : eVP (gER L R) t1.1 = eVP (gER L R) t2.1 := vp_ex hs ha
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Subtype.ext (eVPi (gER L R) he))
    · refine congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) ?_
      have hk1 := k1.2; have hk2 := k2.2
      have hs := congrArg (fun z => z.src.1) hxy
      have hl := congrArg (fun z => z.arrs.length) hxy
      have hd2s : ((gSp L R).src (gD2 L R)).1 = L.S.nV :=
        congrArg Fin.val (gD_sd L R).2.2.1
      dsimp only [f] at hs hl
      split_ifs at hs hl <;> simp only [vId, vAr, gB1, gB2, length_nil,
        List.length_singleton, hd2s] at hs hl <;> exact Fin.ext (by omega)
  have hsj : Surjective f := fun vp => by
    have hcl := g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid
    have hu : vp.src.1 < L.S.nV + R.S.nV + 2 := vp.src.2
    by_cases h1 : vp.src.1 < L.S.nV
    · rcases hcl.2.2.1 ⟨vp.src.1, h1⟩ rfl with ⟨wL, qL, _, hl, hc, hv⟩ | ⟨qL, _, hl, hc, hv⟩
      · exact ⟨.inl (.inl ⟨⟨vp.src.1, h1⟩, wL, qL, hc, hv⟩), vp_ex rfl hl.symm⟩
      · exact ⟨.inr (.inl ⟨⟨⟨vp.src.1, h1⟩, L.lsink, qL, hc, hv⟩, rfl⟩), vp_ex rfl hl.symm⟩
    · by_cases h2 : vp.src.1 = L.S.nV
      · rcases hcl.2.1 (Fin.ext h2) with ⟨_, hl⟩ | ⟨_, hl⟩
        · exact ⟨.inr (.inr (.inr 0)), vp_ex (Fin.ext h2.symm) hl.symm⟩
        · exact ⟨.inr (.inr (.inr 2)), vp_ex ((gD_sd L R).2.2.1.trans (Fin.ext h2.symm)) hl.symm⟩
      · by_cases h3 : vp.src.1 = L.S.nV + 1
        · obtain ⟨_, hl⟩ := hcl.1 (Fin.ext h3)
          exact ⟨.inr (.inr (.inr 1)), vp_ex (Fin.ext h3.symm) hl.symm⟩
        · let uR : Fin R.S.nV := ⟨vp.src.1 - (L.S.nV + 2), by omega⟩
          have huR : vp.src = gVR L R uR := Fin.ext (by dsimp [gVR, uR]; omega)
          rcases hcl.2.2.2 uR huR with ⟨wR, tR, _, hl, hc, hv⟩ | ⟨tR, _, hl, hc, hv⟩
          · exact ⟨.inl (.inr ⟨uR, wR, tR, hc, hv⟩), vp_ex huR.symm hl.symm⟩
          · exact ⟨.inr (.inr (.inl ⟨⟨uR, R.rsrc, tR, hc, hv⟩, rfl⟩)), vp_ex huR.symm hl.symm⟩
  rw [← Fintype.card_of_bijective ⟨hinj, hsj⟩]; simp only [Dom, card_sum, card_fin]; omega

private def gIt {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    (k : Fin (p + q + 4)) : SIt (gSp L R) :=
  if h1 : k.1 < p + 1 then eIt (gEL L R) (L.U ⟨k.1, h1⟩)
  else if k.1 = p + 1 then .arr (gD1 L R)
  else if k.1 = p + 2 then .neg (gB2 L R)
  else eIt (gER L R) (R.U ⟨k.1 - (p + 3), by omega⟩)

private lemma g_ncr {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) :
    (∀ (u : Fin L.S.nV) (v : Fin R.S.nV) (vp : VPt (gSp L R)),
      (vp.src = gVL L R u ∧ vp.dst = gVR L R v) ∨ (vp.src = gVR L R v ∧ vp.dst = gVL L R u) →
      False) ∧ (∀ (u : Fin L.S.nV) (vp : VPt (gSp L R)),
      (vp.src = gVL L R u ∧ vp.dst = gB2 L R) ∨ (vp.src = gB2 L R ∧ vp.dst = gVL L R u) ∨
      (vp.src = gB1 L R ∧ vp.dst = gVL L R u) → False) ∧ (∀ (v : Fin R.S.nV) (vp : VPt (gSp L R)),
      (vp.src = gVR L R v ∧ vp.dst = gB1 L R) ∨ (vp.src = gB1 L R ∧ vp.dst = gVR L R v) ∨
      (vp.src = gB2 L R ∧ vp.dst = gVR L R v) → False) ∧
    (∀ vp : VPt (gSp L R), vp.src = gB2 L R → vp.dst = gB1 L R → False) := by
  refine ⟨fun u v vp h => ?_, fun u vp h => ?_, fun v vp h => ?_, fun vp hs hd => ?_⟩
  · have hcl := g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid
    rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rcases hcl.2.2.1 u hs with ⟨wL, _, hw, _⟩ | ⟨_, hw, _⟩
      · have h1 := congrArg Fin.val (hw.symm.trans hd); have := wL.2; dsimp only at h1; omega
      · have h1 := congrArg Fin.val (hw.symm.trans hd); dsimp only at h1; omega
    · rcases hcl.2.2.2 v hs with ⟨_, _, hw, _⟩ | ⟨_, hw, _⟩ <;>
        (have h1 := congrArg Fin.val (hw.symm.trans hd); have := u.2; dsimp only at h1; omega)
  · have hcl := g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid
    rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rcases hcl.2.2.1 u hs with ⟨wL, _, hw, _⟩ | ⟨_, hw, _⟩
      · have h1 := congrArg Fin.val (hw.symm.trans hd); have := wL.2; dsimp only at h1; omega
      · have h1 := congrArg Fin.val (hw.symm.trans hd); dsimp only at h1; omega
    · have h1 := congrArg Fin.val ((hcl.1 hs).1.symm.trans hd); have := u.2
      dsimp only at h1; omega
    · rcases hcl.2.1 hs with ⟨hw, _⟩ | ⟨hw, _⟩ <;>
        (have h1 := congrArg Fin.val (hw.symm.trans hd); have := u.2;
         dsimp only at h1; omega)
  · have hcl := g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid
    rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rcases hcl.2.2.2 v hs with ⟨_, _, hw, _⟩ | ⟨_, hw, _⟩ <;>
        (have h1 := congrArg Fin.val (hw.symm.trans hd); dsimp only at h1; omega)
    · rcases hcl.2.1 hs with ⟨hw, _⟩ | ⟨hw, _⟩ <;>
        (have h1 := congrArg Fin.val (hw.symm.trans hd); dsimp only at h1; omega)
    · have h1 := congrArg Fin.val ((hcl.1 hs).1.symm.trans hd); dsimp only at h1; omega
  · have hcl := g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid
    have h1 := congrArg Fin.val ((hcl.1 hs).1.symm.trans hd); dsimp only at h1; omega

private lemma gl_tb {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    (u : Fin L.S.nV) (vp : VPt (gSp L R)) (hs : vp.src = gVL L R u) (hd : vp.dst = gB1 L R) :
    ∃ (qL : VPt L.S) (hq : qL.dst = L.lsink), qL.src = u ∧ vp = gPD1 L R qL hq := by
  rcases (g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid).2.2.1 u hs with
    ⟨wL, _, hw, _⟩ | ⟨qL, _, hl, hc, hv⟩
  · exfalso; have h1 := congrArg Fin.val (hw.symm.trans hd); have := wL.2
    dsimp only at h1; omega
  · exact ⟨⟨u, L.lsink, qL, hc, hv⟩, rfl, rfl, vp_ex hs hl⟩

private lemma g_tb2 {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    (v : Fin R.S.nV) (vp : VPt (gSp L R)) (hs : vp.src = gVR L R v) (hd : vp.dst = gB2 L R) :
    ∃ (tR : VPt R.S) (ht : tR.dst = R.rsrc), tR.src = v ∧ vp = gPD3 L R tR ht := by
  rcases (g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid).2.2.2 v hs with
    ⟨_, _, hw, _⟩ | ⟨tR, _, hl, hc, hv⟩
  · exfalso; have := congrArg Fin.val (hw.symm.trans hd); dsimp only at this; omega
  · exact ⟨⟨v, R.rsrc, tR, hc, hv⟩, rfl, rfl, vp_ex hs hl⟩

private lemma g_nSh {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q)
    (i j : Fin (p + q + 4)) : nSh1 (gSp L R) (gIt L R i) (gIt L R j) := by
  have hnc := g_ncr L R
  have hD := gD_sd L R
  have hnV : ∀ {S : MSpc} {it1 it2 : SIt S},
      (∀ v1, it1 = .neg v1 → ∀ v2, it2 = .pos v2 → ∀ vp : VPt S,
        vp.src = v2 → vp.dst = v1 → False) →
      (∀ v1, it1 = .neg v1 → ∀ a2, it2 = .arr a2 →
        ∀ vp : VPt S, vp.src = S.src a2 → vp.dst = v1 → False) →
      (∀ a1, it1 = .arr a1 → ∀ v2, it2 = .pos v2 →
        ∀ vp : VPt S, vp.src = v2 → vp.dst = S.dst a1 → False) →
      (∀ a1, it1 = .arr a1 → ∀ a2, it2 = .arr a2 →
        ∀ vp : VPt S, vp.src = S.src a2 → vp.dst = S.dst a1 → False) →
      nSh1 S it1 it2 := by
    intro S it1 it2 h1 h2 h3 h4
    cases it1 <;> cases it2 <;> try trivial
    · exact fun vp hs hd => (h1 _ rfl _ rfl vp hs hd).elim
    · exact fun vp hs hd => (h2 _ rfl _ rfl vp hs hd).elim
    · exact fun vp hs hd => (h3 _ rfl _ rfl vp hs hd).elim
    · exact fun vp hs hd => (h4 _ rfl _ rfl vp hs hd).elim
  have hsrcL : ∀ it : SIt L.S, (∀ v, eIt (gEL L R) it = .pos v → ∃ u, v = gVL L R u) ∧
      (∀ v, eIt (gEL L R) it = .neg v → ∃ u, v = gVL L R u) ∧
      (∀ a, eIt (gEL L R) it = .arr a →
        (∃ u, (gSp L R).src a = gVL L R u) ∧ ∃ u, (gSp L R).dst a = gVL L R u) := by
    rintro (u | u | a) <;> refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> cases hx
    · exact ⟨u, rfl⟩
    · exact ⟨u, rfl⟩
    · exact ⟨⟨L.S.src a, (gALsd L R a).1⟩, ⟨L.S.dst a, (gALsd L R a).2⟩⟩
  have hsrcR : ∀ it : SIt R.S, (∀ v, eIt (gER L R) it = .pos v → ∃ u, v = gVR L R u) ∧
      (∀ v, eIt (gER L R) it = .neg v → ∃ u, v = gVR L R u) ∧
      (∀ a, eIt (gER L R) it = .arr a →
        (∃ u, (gSp L R).src a = gVR L R u) ∧ ∃ u, (gSp L R).dst a = gVR L R u) := by
    rintro (u | u | a) <;> refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> cases hx
    · exact ⟨u, rfl⟩
    · exact ⟨u, rfl⟩
    · exact ⟨⟨R.S.src a, (gARsd L R a).1⟩, ⟨R.S.dst a, (gARsd L R a).2⟩⟩
  have hi := i.2; have hj := j.2
  dsimp only [gIt]
  by_cases hi1 : i.1 < p + 1
  · rw [dif_pos hi1]
    by_cases hj1 : j.1 < p + 1
    · rw [dif_pos hj1]; exact eI_ns (gEL L R) (L.noShift _ _)
    · rw [dif_neg hj1]
      by_cases hj2 : j.1 = p + 1
      · rw [if_pos hj2]
        have hns := eI_ns (gEL L R)
          (L.noShift ⟨i.1, hi1⟩ ⟨p, Nat.lt_succ_self p⟩)
        rw [L.last_eq] at hns
        cases hU : L.U ⟨i.1, hi1⟩ with
        | pos _ => trivial
        | neg v =>
          rw [hU] at hns; intro vp hs hd; exact (hns vp (hs.trans hD.1) hd).elim
        | arr a =>
          rw [hU] at hns; intro vp hs hd; exact inl (hns vp (hs.trans hD.1) hd)
      · rw [if_neg hj2]
        by_cases hj3 : j.1 = p + 2
        · rw [if_pos hj3]; cases L.U ⟨i.1, hi1⟩ <;> trivial
        · rw [if_neg hj3]
          have hL := hsrcL (L.U ⟨i.1, hi1⟩)
          have hR := hsrcR (R.U ⟨j.1 - (p + 3), by omega⟩)
          refine hnV (fun _ h1 _ h2 vp hs hd => ?_) (fun _ h1 _ h2 vp hs hd => ?_)
            (fun _ h1 _ h2 vp hs hd => ?_) (fun _ h1 _ h2 vp hs hd => ?_)
          · obtain ⟨u, rfl⟩ := hL.2.1 _ h1; obtain ⟨v, rfl⟩ := hR.1 _ h2
            exact hnc.1 u v vp (inr ⟨hs, hd⟩)
          · obtain ⟨u, rfl⟩ := hL.2.1 _ h1; obtain ⟨v, hv⟩ := (hR.2.2 _ h2).1
            exact hnc.1 u v vp (inr ⟨hs.trans hv, hd⟩)
          · obtain ⟨u, hu⟩ := (hL.2.2 _ h1).2; obtain ⟨v, rfl⟩ := hR.1 _ h2
            exact hnc.1 u v vp (inr ⟨hs, hd.trans hu⟩)
          · obtain ⟨u, hu⟩ := (hL.2.2 _ h1).2; obtain ⟨v, hv⟩ := (hR.2.2 _ h2).1
            exact hnc.1 u v vp (inr ⟨hs.trans hv, hd.trans hu⟩)
  · rw [dif_neg hi1]
    by_cases hi2 : i.1 = p + 1
    · rw [if_pos hi2]
      by_cases hj1 : j.1 < p + 1
      · rw [dif_pos hj1]
        cases L.U ⟨j.1, hj1⟩ with
        | pos u =>
          intro vp hs hd
          obtain ⟨qL, _, _, rfl⟩ := gl_tb L R u vp hs (hd.trans hD.2.1)
          exact ⟨qL.arrs.map (gAL L R), rfl⟩
        | neg _ => trivial
        | arr a =>
          intro vp hs hd
          obtain ⟨qL, _, _, rfl⟩ := gl_tb L R (L.S.src a) vp
            (hs.trans (gALsd L R a).1) (hd.trans hD.2.1)
          exact inl ⟨qL.arrs.map (gAL L R), rfl⟩
      · rw [dif_neg hj1]
        by_cases hj2 : j.1 = p + 1
        · rw [if_pos hj2]; intro vp hs hd
          obtain ⟨qL, _, _, rfl⟩ := gl_tb L R L.lsink vp (hs.trans hD.1) (hd.trans hD.2.1)
          exact inl ⟨qL.arrs.map (gAL L R), rfl⟩
        · rw [if_neg hj2]
          by_cases hj3 : j.1 = p + 2
          · rw [if_pos hj3]; trivial
          · rw [if_neg hj3]
            cases R.U _ with
            | pos v => intro vp hs hd; exact (hnc.2.2.1 v vp (inl ⟨hs, hd.trans hD.2.1⟩)).elim
            | neg _ => trivial
            | arr a =>
              intro vp hs hd
              exact (hnc.2.2.1 (R.S.src a) vp
                (inl ⟨hs.trans (gARsd L R a).1, hd.trans hD.2.1⟩)).elim
    · rw [if_neg hi2]
      by_cases hi3 : i.1 = p + 2
      · rw [if_pos hi3]
        by_cases hj1 : j.1 < p + 1
        · rw [dif_pos hj1]
          cases L.U ⟨j.1, hj1⟩ with
          | pos u => intro vp hs hd; exact (hnc.2.1 u vp (inl ⟨hs, hd⟩)).elim
          | neg _ => trivial
          | arr a =>
            intro vp hs hd
            exact (hnc.2.1 (L.S.src a) vp (inl ⟨hs.trans (gALsd L R a).1, hd⟩)).elim
        · rw [dif_neg hj1]
          by_cases hj2 : j.1 = p + 1
          · rw [if_pos hj2]; intro vp hs hd
            exact (hnc.2.1 L.lsink vp (inl ⟨hs.trans hD.1, hd⟩)).elim
          · rw [if_neg hj2]
            by_cases hj3 : j.1 = p + 2
            · rw [if_pos hj3]; trivial
            · rw [if_neg hj3]
              let jR : Fin (q + 1) := ⟨j.1 - (p + 3), by omega⟩
              have hns := R.noShift ⟨0, zero_lt_succ q⟩ jR
              rw [R.first_eq] at hns
              cases hU : R.U jR with
              | pos v =>
                rw [hU] at hns; intro vp hs hd
                obtain ⟨tR, ht, hts, _⟩ := g_tb2 L R v vp hs hd; exact (hns tR hts ht).elim
              | neg _ => trivial
              | arr a =>
                rw [hU] at hns; intro vp hs hd
                obtain ⟨tR, ht, hts, rfl⟩ := g_tb2 L R (R.S.src a) vp
                  (hs.trans (gARsd L R a).1) hd
                obtain ⟨suf, hsuf⟩ := hns tR hts ht
                refine ⟨suf.map (gAR L R) ++ [gD3 L R], ?_⟩
                change [gAR L R a] ++ (suf.map (gAR L R) ++ [gD3 L R]) =
                  tR.arrs.map (gAR L R) ++ [gD3 L R]
                rw [← hsuf, map_append, append_assoc]; rfl
      · rw [if_neg hi3]
        by_cases hj1 : j.1 < p + 1
        · rw [dif_pos hj1]
          have hR := hsrcR (R.U ⟨i.1 - (p + 3), by have := i.2; omega⟩); have hL :=
            hsrcL (L.U ⟨j.1, hj1⟩)
          refine hnV (fun _ h1 _ h2 vp hs hd => ?_) (fun _ h1 _ h2 vp hs hd => ?_)
            (fun _ h1 _ h2 vp hs hd => ?_) (fun _ h1 _ h2 vp hs hd => ?_)
          · obtain ⟨v, rfl⟩ := hR.2.1 _ h1; obtain ⟨u, rfl⟩ := hL.1 _ h2
            exact hnc.1 u v vp (inl ⟨hs, hd⟩)
          · obtain ⟨v, rfl⟩ := hR.2.1 _ h1; obtain ⟨u, hu⟩ := (hL.2.2 _ h2).1
            exact hnc.1 u v vp (inl ⟨hs.trans hu, hd⟩)
          · obtain ⟨v, hv⟩ := (hR.2.2 _ h1).2; obtain ⟨u, rfl⟩ := hL.1 _ h2
            exact hnc.1 u v vp (inl ⟨hs, hd.trans hv⟩)
          · obtain ⟨v, hv⟩ := (hR.2.2 _ h1).2; obtain ⟨u, hu⟩ := (hL.2.2 _ h2).1
            exact hnc.1 u v vp (inl ⟨hs.trans hu, hd.trans hv⟩)
        · rw [dif_neg hj1]
          by_cases hj2 : j.1 = p + 1
          · rw [if_pos hj2]
            cases R.U _ with
            | pos _ => trivial
            | neg v => intro vp hs hd; exact (hnc.1 L.lsink v vp (inl ⟨hs.trans hD.1, hd⟩)).elim
            | arr a =>
              intro vp hs hd
              exact (hnc.1 L.lsink (R.S.dst a) vp
                (inl ⟨hs.trans hD.1, hd.trans (gARsd L R a).2⟩)).elim
          · rw [if_neg hj2]
            by_cases hj3 : j.1 = p + 2
            · rw [if_pos hj3]; cases R.U ⟨i.1 - (p + 3), by omega⟩ <;> trivial
            · rw [if_neg hj3]; exact eI_ns (gER L R) (R.noShift _ _)

private lemma gl_t {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) : th_s1 (gSp L R) (gIt L R) := by
  have hD := gD_sd L R
  let kL : Fin (p + 1) → Fin (p + q + 4) := fun k => ⟨k.1, by have := k.2; omega⟩
  have hkL : ∀ k, gIt L R (kL k) = eIt (gEL L R) (L.U k) := fun k => by
    dsimp only [gIt, kL]; exact dif_pos k.2
  let kR : Fin (q + 1) → Fin (p + q + 4) := fun k => ⟨p + 3 + k.1, by have := k.2; omega⟩
  have hkR : ∀ k, gIt L R (kR k) = eIt (gER L R) (R.U k) := fun k => by
    have := k.2; dsimp only [gIt, kR]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Nat.add_sub_cancel_left]
  intro v
  have hv : v.1 < L.S.nV + R.S.nV + 2 := v.2
  by_cases h1 : v.1 < L.S.nV
  · let u : Fin L.S.nV := ⟨v.1, h1⟩
    have hvu : gVL L R u = v := rfl
    rcases L.thick u with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨a, k1, k2, hs, h1', h2'⟩ | ⟨a, k1, k2, hd, h1', h2'⟩
    · exact inl ⟨kL k, by rw [hkL, hk]; rfl⟩
    · exact inr (inl ⟨kL k, by rw [hkL, hk]; rfl⟩)
    · refine inr (inr (inl ⟨gAL L R a, kL k1, kL k2,
        (gALsd L R a).1.trans (congrArg (gVL L R) hs), by rw [hkL, h1']; rfl, ?_⟩))
      rw [(gALsd L R a).2, hkL]
      rcases h2' with h | h <;> [left; right] <;> rw [h] <;> rfl
    · refine inr (inr (inr ⟨gAL L R a, kL k1, kL k2,
        (gALsd L R a).2.trans (congrArg (gVL L R) hd), by rw [hkL, h1']; rfl, ?_⟩))
      rw [(gALsd L R a).1, hkL]
      rcases h2' with h | h <;> [left; right] <;> rw [h] <;> rfl
  · by_cases h2 : v.1 = L.S.nV
    · refine inr (inr (inr ⟨gD1 L R, ⟨p + 1, by omega⟩, ⟨p, by omega⟩,
        hD.2.1.trans (Fin.ext h2.symm), ?_, inl ?_⟩))
      · dsimp only [gIt]; rw [dif_neg (by omega), if_pos rfl]
      · rw [hD.1]; dsimp only [gIt]; rw [dif_pos (Nat.lt_succ_self p), L.last_eq]; rfl
    · by_cases h3 : v.1 = L.S.nV + 1
      · refine inr (inl ⟨⟨p + 2, by omega⟩, ?_⟩)
        dsimp only [gIt]; rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
        exact congrArg SIt.neg (Fin.ext h3.symm)
      · let w : Fin R.S.nV := ⟨v.1 - (L.S.nV + 2), by omega⟩
        have hvw : gVR L R w = v := Fin.ext (by dsimp [gVR, w]; omega)
        rcases R.thick w with
          ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨a, k1, k2, hs, h1', h2'⟩ | ⟨a, k1, k2, hd, h1', h2'⟩
        · exact inl ⟨kR k, by rw [hkR, hk]; exact congrArg SIt.pos hvw⟩
        · exact inr (inl ⟨kR k, by rw [hkR, hk]; exact congrArg SIt.neg hvw⟩)
        · refine inr (inr (inl ⟨gAR L R a, kR k1, kR k2,
            (gARsd L R a).1.trans ((congrArg (gVR L R) hs).trans hvw),
            by rw [hkR, h1']; rfl, ?_⟩))
          rw [(gARsd L R a).2, hkR]
          rcases h2' with h | h <;> [left; right] <;> rw [h] <;> rfl
        · refine inr (inr (inr ⟨gAR L R a, kR k1, kR k2,
            (gARsd L R a).2.trans ((congrArg (gVR L R) hd).trans hvw),
            by rw [hkR, h1']; rfl, ?_⟩))
          rw [(gARsd L R a).1, hkR]
          rcases h2' with h | h <;> [left; right] <;> rw [h] <;> rfl

private lemma ih_dg (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S}
    (h : ∀ φ : iCx K it1 ⟶ iCx K it2, ∃ s : (iCx K it1).X 0 ⟶ (iCx K it2).X (-1),
        φ.f (-(1 : ℤ)) = iD0 K it1 ≫ s ∧ φ.f 0 = s ≫ iD0 K it2)
    (f : (qFn (MAlg K S)).obj (iCx K it1) ⟶
      (qFn (MAlg K S)).obj (iCx K it2)) : f = 0 := by
  let φ : iCx K it1 ⟶ iCx K it2 := f.out
  have h1 : (qFn (MAlg K S)).map φ = f := HomotopyCategory.quotient_map_out f
  rw [← h1]; exact (iH_z0 K φ).mpr (h φ)

private lemma ih_np (K : Type u) [Field K] {S : MSpc} {it1 it2 : SIt S}
    (h1 : ∀ φ : iCx K it1 ⟶ iCx K it2, φ.f (-(1 : ℤ)) = 0)
    (h0 : ∀ φ : iCx K it1 ⟶ iCx K it2, φ.f 0 = 0) (f : (qFn (MAlg K S)).obj (iCx K it1) ⟶
      (qFn (MAlg K S)).obj (iCx K it2)) : f = 0 :=
  ih_dg K (fun φ =>
    ⟨0, (h1 φ).trans comp_zero.symm, (h0 φ).trans zero_comp.symm⟩) f

private lemma vp_id {S : MSpc} (v : Fin S.nV) (vp : VPt S)
    (hs : vp.src = v) (hd : vp.dst = v) : vp = vId v :=
  vp_ex hs (List.eq_nil_of_length_eq_zero
    (by have := ch_rk vp.chain; rw [hs, hd] at this; omega))

private lemma g_eeq (K : Type u) [Field K] {p q : ℕ} (L : LArm.{u} p) (R : RArm.{u} q) :
    Nonempty (Rsq K (wAj p q) ≃ₐ[K] End ((qFn (MAlg K (gSp L R))).obj
        (sCx K (gIt L R)))) := by
  let G := gSp L R
  let U := gIt L R
  let Q := qFn (MAlg K G)
  have hD := gD_sd L R
  have hnc := g_ncr L R
  have hzP := (pu_pf (MAlg K G)).2.2
  have odC : ∀ {S : MSpc} {a1 a2 b1 b2 : SIt S}
      (e1 : a1 = b1) (e2 : a2 = b2)
      (h : ∃ g : iCx K b1 ⟶ iCx K b2, ∀ f : (qFn (MAlg K S)).obj (iCx K b1) ⟶
            (qFn (MAlg K S)).obj (iCx K b2),
          ∃! c : K, f = c • (qFn (MAlg K S)).map g),
      ∃ g : iCx K a1 ⟶ iCx K a2, ∀ f : (qFn (MAlg K S)).obj (iCx K a1) ⟶
            (qFn (MAlg K S)).obj (iCx K a2),
          ∃! c : K, f = c • (qFn (MAlg K S)).map g := by
    rintro _ _ _ _ _ rfl rfl h; exact h
  have h1i : ∀ (u : Fin L.S.nV)
      (ψ : of (MAlg K G) (mPj K G (gVL L R L.lsink)) ⟶
        of (MAlg K G) (mPj K G (gVL L R u))),
      hpo K (vAr (gD1 L R)) hD.1 hD.2.1 ≫ ψ = 0 → ψ = 0 := by
    intro u ψ hψ
    rw [mh_ex K ψ] at hψ ⊢
    rw [comp_sum] at hψ
    have hlf : ∀ f : { vp : VPt G // vp.src = gVL L R u ∧ vp.dst = gVL L R L.lsink },
        ∃ qL : VPt L.S, qL.src = u ∧ qL.dst = L.lsink ∧ eVP (gEL L R) qL = f.1 :=
      fun f => eVPs (gEL L R) f.1 f.2.1 f.2.2
    choose fq hqs hqd hqe using hlf
    have hsum : (∑ f : { vp : VPt G // vp.src = gVL L R u ∧ vp.dst = gVL L R L.lsink },
        (ψ.hom (mPE K _)).1.fn f.1 •
          (hpo K (gPD1 L R (fq f) (hqd f))
            (congrArg (gVL L R) (hqs f)) hD.2.1 :
            of (MAlg K G) (mPj K G (gB1 L R)) ⟶
              of (MAlg K G) (mPj K G (gVL L R u)))) = 0 := by
      refine Eq.trans (sum_congr rfl fun f _ => ?_) hψ
      refine Eq.trans ?_ (mh_cs K (hpo K (vAr (gD1 L R)) hD.1 hD.2.1) _ _).symm
      refine congrArg _ ?_
      have hfe : f.1 = eVP (gEL L R) (fq f) := (hqe f).symm
      have hval : isVl G (f.1.arrs ++ (vAr (gD1 L R)).arrs) := by
        rw [hfe]; exact gv_1 L R (fq f).valid
      refine Eq.trans ?_
        ((hpo_c K (vAr (gD1 L R)) f.1 hD.1 hD.2.1 f.2.1 f.2.2).trans (dif_pos hval)).symm
      have hss := congrArg VPt.src hfe
      have haa := congrArg (· ++ [gD1 L R]) (congrArg VPt.arrs hfe)
      have hvp : gPD1 L R (fq f) (hqd f) =
          vAp f.1 (vAr (gD1 L R)) (f.2.2.trans hD.1.symm) hval := vp_ex hss.symm haa.symm
      exact hpo_e K hvp _ _ _ _
    have hli := hpo_l K univ
      (fun f : { vp : VPt G // vp.src = gVL L R u ∧ vp.dst = gVL L R L.lsink } =>
        (ψ.hom (mPE K _)).1.fn f.1)
      (fun f => gPD1 L R (fq f) (hqd f))
      (fun f => congrArg (gVL L R) (hqs f)) (fun _ => hD.2.1)
      (fun f1 f2 hf => Subtype.ext (by
        have hf' : gPD1 L R (fq f1) (hqd f1) = gPD1 L R (fq f2) (hqd f2) := hf
        have hs := congrArg VPt.src hf'
        have ha := (append_inj' (congrArg VPt.arrs hf') rfl).1
        have he : eVP (gEL L R) (fq f1) = eVP (gEL L R) (fq f2) := vp_ex hs ha
        exact (hqe f1).symm.trans (he.trans (hqe f2)))) hsum
    exact sum_eq_zero fun f _ => by rw [hli f (mem_univ f), zero_smul]
  have h1f : ∀ (u : Fin L.S.nV)
      (ξ : of (MAlg K G) (mPj K G (gB1 L R)) ⟶
        of (MAlg K G) (mPj K G (gVL L R u))),
      ∃ s : of (MAlg K G) (mPj K G (gVL L R L.lsink)) ⟶
          of (MAlg K G) (mPj K G (gVL L R u)),
        ξ = hpo K (vAr (gD1 L R)) hD.1 hD.2.1 ≫ s := by
    intro u ξ
    have hfac : ∀ f : { vp : VPt G // vp.src = gVL L R u ∧ vp.dst = gB1 L R },
        ∃ s0 : of (MAlg K G) (mPj K G (G.src (gD1 L R))) ⟶
            of (MAlg K G) (mPj K G (gVL L R u)),
          hpo K f.1 f.2.1 (f.2.2.trans hD.2.1.symm) =
            hPt K (vAr (gD1 L R)) ≫ s0 := fun f => by
      obtain ⟨qL, hq, _, hfe⟩ := gl_tb L R u f.1 f.2.1 f.2.2
      exact fc_sf K (gD1 L R) f.1 f.2.1 (f.2.2.trans hD.2.1.symm)
        ⟨qL.arrs.map (gAL L R), (congrArg VPt.arrs hfe).symm⟩
    choose fs hfs using hfac
    let eS : of (MAlg K G) (mPj K G (gVL L R L.lsink)) ≅
      of (MAlg K G) (mPj K G (G.src (gD1 L R))) :=
      eqToIso (congrArg (fun w => of (MAlg K G) (mPj K G w)) hD.1.symm)
    let eB : of (MAlg K G) (mPj K G (gB1 L R)) ≅
      of (MAlg K G) (mPj K G (G.dst (gD1 L R))) :=
      eqToIso (congrArg (fun w => of (MAlg K G) (mPj K G w)) hD.2.1.symm)
    refine ⟨∑ f, (ξ.hom (mPE K _)).1.fn f.1 • (eS.hom ≫ fs f), ?_⟩
    rw [comp_sum]; conv_lhs => rw [mh_ex K ξ]
    refine sum_congr rfl fun f _ => ?_
    refine Eq.trans ?_ (mh_cs K (hpo K (vAr (gD1 L R)) hD.1 hD.2.1) _ _).symm
    refine congrArg _ ?_
    have hcp0 : hpo K (vAr (gD1 L R)) hD.1 hD.2.1 ≫ eS.hom =
        eB.hom ≫ hPt K (vAr (gD1 L R)) := by
      rcases hD with ⟨h1, h2, _⟩
      exact hom_ext (LinearMap.ext fun x => Subtype.ext (by
        have h1' : ∀ (w1 w2 : Fin G.nV) (e1 : G.src (gD1 L R) = w1) (e2 : G.dst (gD1 L R) = w2)
            (y : mPj K G w2),
            ((hpo K (vAr (gD1 L R)) e1 e2 ≫
              (eqToIso (congrArg (fun w => of (MAlg K G) (mPj K G w)) e1.symm)).hom).hom y).1 =
            (((eqToIso (congrArg (fun w => of (MAlg K G) (mPj K G w)) e2.symm)).hom ≫
              hPt K (vAr (gD1 L R))).hom y).1 := by
          intro w1 w2 e1 e2 y; subst e1 e2; rfl
        exact h1' _ _ h1 h2 x))
    refine Eq.trans ?_ ((assoc (hpo K (vAr (gD1 L R)) hD.1 hD.2.1)
      eS.hom (fs f)).symm.trans ((congrArg (· ≫ fs f) hcp0).trans
        ((assoc eB.hom _ (fs f)).trans (congrArg (eB.hom ≫ ·) (hfs f).symm)))).symm
    have h2' : ∀ (w2 : Fin G.nV) (e2 : w2 = G.dst (gD1 L R)) (vp : VPt G)
        (hs : vp.src = gVL L R u) (hd : vp.dst = w2) (y : mPj K G w2),
        (hpo K vp hs hd).hom y =
          ((eqToIso (congrArg (fun w => of (MAlg K G) (mPj K G w)) e2)).hom ≫
            hpo K vp hs (hd.trans e2)).hom y := by
      intro w2 e2 vp hs hd y; subst e2; rfl
    exact hom_ext (LinearMap.ext fun y => h2' _ hD.2.1.symm f.1 f.2.1 f.2.2 y)
  have h1a : ∀ i j : Fin (p + q + 4), wAj p q i j = true →
      ∃ g : iCx K (U i) ⟶ iCx K (U j), ∀ f : Q.obj (iCx K (U i)) ⟶ Q.obj (iCx K (U j)),
          ∃! c : K, f = c • Q.map g := by
    intro i j hadj
    rcases (wA_if p q i j).mp hadj with
      ⟨hji, hip⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hpj, hji⟩
    · let iL : Fin (p + 1) := ⟨i.1, by omega⟩
      let jL : Fin (p + 1) := ⟨j.1, by omega⟩
      have hUi : U i = eIt (gEL L R) (L.U iL) := dif_pos iL.2
      have hUj : U j = eIt (gEL L R) (L.U jL) := dif_pos jL.2
      obtain ⟨g0, hg0⟩ := L.hom1 K iL jL (beq_iff_eq.mpr hji)
      exact odC hUi hUj ⟨_, eI_1d K (gEL L R) g0 hg0⟩
    · have hUi : U i = .pos (gVL L R L.lsink) := by
        dsimp only [U, gIt]; rw [dif_pos (by omega)]
        have : (⟨i.1, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hi
        rw [this, L.last_eq]; rfl
      have hUj : U j = .arr (gD1 L R) := by
        dsimp only [U, gIt]; rw [dif_neg (by omega), if_pos hj]
      refine odC hUi hUj ?_
      let g0 : itX K (.pos (gVL L R L.lsink)) 0 ⟶ itX K (.arr (gD1 L R)) 0 :=
        hpo K (vId (gVL L R L.lsink)) hD.1.symm rfl
      let g := mkIH K (.pos (gVL L R L.lsink)) (.arr (gD1 L R)) 0 g0
        (hzP.eq_of_src _ _)
      refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
      · obtain ⟨s, _, hf0⟩ := (iH_z0 K g).mp hz
        have hs0 : (s : of _ (mPj K G (gVL L R L.lsink)) ⟶
            of _ (mPj K G (G.dst (gD1 L R)))) = 0 :=
          mh_z0 K
            (fun vp hs' hd' => hnc.2.1 L.lsink vp (inr (inr ⟨hs'.trans hD.2.1, hd'⟩))) s
        have hsd : s ≫ iD0 K (.arr (gD1 L R)) = 0 :=
          (congrArg (· ≫ iD0 K (.arr (gD1 L R))) hs0).trans zero_comp
        rw [hsd] at hf0; have hgf : g.f 0 = g0 := mIH0 K _ _ _
        exact hpo_n K (vId (gVL L R L.lsink)) hD.1.symm rfl (hgf.symm.trans hf0)
      · let f0 : of _ (mPj K G (gVL L R L.lsink)) ⟶
            of _ (mPj K G (G.src (gD1 L R))) := φ.f 0
        obtain ⟨c, hc⟩ := mh_u1 K (vId (gVL L R L.lsink)) hD.1.symm rfl
          (fun vp hs' hd' => vp_id _ vp (hs'.trans hD.1) hd') f0
        refine ⟨c, (iH_z0 K _).mpr ⟨0, hzP.eq_of_src _ _, ?_⟩⟩
        refine Eq.trans ?_
          (zero_comp : (0 : itX K (.pos (gVL L R L.lsink)) 0 ⟶
            itX K (.arr (gD1 L R)) (-1)) ≫ iD0 K (.arr (gD1 L R)) = 0).symm
        have hgf : g.f 0 = g0 := mIH0 K _ _ _
        exact hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
          exact (congrArg (fun k => k.hom x) (hc.trans (congrArg (c • ·) hgf.symm))).trans
            (algebraMap_smul (MAlg K G) c _).symm))
    · have hUi : U i = .neg (gB2 L R) := by
        dsimp only [U, gIt]; rw [dif_neg (by omega), if_neg (by omega), if_pos hi]
      have hUj : U j = .arr (gD1 L R) := by
        dsimp only [U, gIt]; rw [dif_neg (by omega), if_pos hj]
      refine odC hUi hUj ?_
      let g1 : itX K (.neg (gB2 L R)) (-1) ⟶ itX K (.arr (gD1 L R)) (-1) :=
        hpo K (vAr (gD2 L R)) (hD.2.2.1.trans hD.2.1.symm) hD.2.2.2.1
      have hcm : g1 ≫ iD0 K (.arr (gD1 L R)) =
          iD0 K (.neg (gB2 L R)) ≫ (0 : itX K (.neg (gB2 L R)) 0 ⟶ _) := by
        have hr0 : iD0 K (.neg (gB2 L R)) ≫
          (0 : itX K (.neg (gB2 L R)) 0 ⟶ itX K (.arr (gD1 L R)) 0) = 0 := zero_comp
        rw [hr0]; exact (hpo_c K (vAr (gD2 L R)) (vAr (gD1 L R))
          (hD.2.2.1.trans hD.2.1.symm) hD.2.2.2.1 rfl rfl).trans
          (dif_neg fun hv => hv ⟨0, by change 0 < 1 + L.S.nR + R.S.nR; omega⟩ ⟨[], [], rfl⟩)
      let g := mkIH K (.neg (gB2 L R)) (.arr (gD1 L R)) g1 0 hcm
      refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
      · obtain ⟨s, hf1, _⟩ := (iH_z0 K g).mp hz
        have h0 : iD0 K (.neg (gB2 L R)) ≫ s = 0 := zero_comp
        have hgf : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
        rw [h0, hgf] at hf1; exact hpo_n K (vAr (gD2 L R)) _ _ hf1
      · let f1 : of _ (mPj K G (gB2 L R)) ⟶
            of _ (mPj K G (G.dst (gD1 L R))) := φ.f (-(1 : ℤ))
        obtain ⟨c, hc⟩ := mh_u1 K (vAr (gD2 L R))
          (hD.2.2.1.trans hD.2.1.symm) hD.2.2.2.1 (fun vp hs' hd' => by
            rcases (g_cls L R vp.arrs vp.src vp.dst vp.chain vp.valid).2.1
                (hs'.trans hD.2.1) with ⟨hw, _⟩ | ⟨_, hl⟩
            · exfalso; have h1 := congrArg Fin.val (hw.symm.trans hd'); dsimp only at h1; omega
            · exact vp_ex ((hs'.trans hD.2.1).trans hD.2.2.1.symm) hl) f1
        refine ⟨c, (iH_z0 K _).mpr ⟨0, ?_, hzP.eq_of_src _ _⟩⟩
        refine Eq.trans ?_
          (zero_comp : iD0 K (.neg (gB2 L R)) ≫
            (0 : itX K (.neg (gB2 L R)) 0 ⟶ itX K (.arr (gD1 L R)) (-1)) = 0).symm
        have hgf : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
        exact hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
          exact (congrArg (fun k => k.hom x) (hc.trans (congrArg (c • ·) hgf.symm))).trans
            (algebraMap_smul (MAlg K G) c _).symm))
    · have hUi : U i = .neg (gB2 L R) := by
        dsimp only [U, gIt]; rw [dif_neg (by omega), if_neg (by omega), if_pos hi]
      have hUj : U j = .neg (gVR L R R.rsrc) := by
        dsimp only [U, gIt]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have : (⟨j.1 - (p + 3), by have := j.2; omega⟩ : Fin (q + 1)) =
            ⟨0, zero_lt_succ q⟩ := Fin.ext (by dsimp; omega)
        rw [this, R.first_eq]; rfl
      refine odC hUi hUj ?_
      let g1 : itX K (.neg (gB2 L R)) (-1) ⟶ itX K (.neg (gVR L R R.rsrc)) (-1) :=
        hpo K (vAr (gD3 L R)) hD.2.2.2.2.1 hD.2.2.2.2.2
      let g := mkIH K (.neg (gB2 L R)) (.neg (gVR L R R.rsrc)) g1 0
        (hzP.eq_of_tgt _ _)
      refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
      · obtain ⟨s, hf1, _⟩ := (iH_z0 K g).mp hz
        have h0 : iD0 K (.neg (gB2 L R)) ≫ s = 0 := zero_comp
        have hgf : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
        rw [h0, hgf] at hf1; exact hpo_n K (vAr (gD3 L R)) _ _ hf1
      · let f1 : of _ (mPj K G (gB2 L R)) ⟶
            of _ (mPj K G (gVR L R R.rsrc)) := φ.f (-(1 : ℤ))
        obtain ⟨c, hc⟩ := mh_u1 K (vAr (gD3 L R))
          hD.2.2.2.2.1 hD.2.2.2.2.2 (fun vp hs' hd' => by
            obtain ⟨tR, ht, hts, rfl⟩ := g_tb2 L R R.rsrc vp hs' hd'
            have hte := vp_id R.rsrc tR hts ht; subst hte
            exact vp_ex hD.2.2.2.2.1.symm rfl) f1
        refine ⟨c, (iH_z0 K _).mpr ⟨0, ?_, hzP.eq_of_src _ _⟩⟩
        refine Eq.trans ?_
          (zero_comp : iD0 K (.neg (gB2 L R)) ≫
            (0 : itX K (.neg (gB2 L R)) 0 ⟶ itX K (.neg (gVR L R R.rsrc)) (-1)) = 0).symm
        have hgf : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
        exact hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
          exact (congrArg (fun k => k.hom x) (hc.trans (congrArg (c • ·) hgf.symm))).trans
            (algebraMap_smul (MAlg K G) c _).symm))
    · have := i.2; have := j.2
      let iR : Fin (q + 1) := ⟨i.1 - (p + 3), by omega⟩
      let jR : Fin (q + 1) := ⟨j.1 - (p + 3), by omega⟩
      have hUi : U i = eIt (gER L R) (R.U iR) := by
        dsimp only [U, gIt]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hUj : U j = eIt (gER L R) (R.U jR) := by
        dsimp only [U, gIt]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
      obtain ⟨g0, hg0⟩ := R.hom1 K iR jR (beq_iff_eq.mpr (by dsimp [iR, jR]; omega))
      exact odC hUi hUj ⟨_, eI_1d K (gER L R) g0 hg0⟩
  have hgen_ex : ∀ (i j : Fin (p + q + 4)) (h : wAj p q i j = true),
      ∃ g : iCx K (U i) ⟶ iCx K (U j), ∀ f : Q.obj (iCx K (U i)) ⟶ Q.obj (iCx K (U j)),
          ∃! c : K, f = c • Q.map g := fun i j h => h1a i j h
  choose gen hgen using hgen_ex
  refine ⟨rsqEE K U (wAj p q) (wA_n p q) (wA_nt p q)
    gen hgen fun i j hne hwf => ?_⟩
  have hnadj : ¬ wAj p q i j = true := by rw [hwf]; exact Bool.false_ne_true
  have hnw := fun h => hnadj ((wA_if p q i j).mpr h)
  have hnLR : ∀ (itL : SIt L.S) (itR : SIt R.S), (∀ f : Q.obj (iCx K (eIt (gEL L R) itL)) ⟶
        Q.obj (iCx K (eIt (gER L R) itR)), f = 0) ∧
      (∀ f : Q.obj (iCx K (eIt (gER L R) itR)) ⟶
        Q.obj (iCx K (eIt (gEL L R) itL)), f = 0) := by
    intro itL itR
    have hL1 : ∀ {u : Fin L.S.nV} {w : Fin G.nV}, w = gVL L R u →
        ∀ {v : Fin R.S.nV} {z : Fin G.nV}, z = gVR L R v →
        (∀ ψ : of (MAlg K G) (mPj K G w) ⟶
            of (MAlg K G) (mPj K G z), ψ = 0) ∧
        (∀ ψ : of (MAlg K G) (mPj K G z) ⟶
            of (MAlg K G) (mPj K G w), ψ = 0) :=
      fun {_} {_} hw {_} {_} hz =>
        ⟨mh_z0 K fun vp hs hd =>
            hnc.1 _ _ vp (inr ⟨hs.trans hz, hd.trans hw⟩),
         mh_z0 K fun vp hs hd =>
            hnc.1 _ _ vp (inl ⟨hs.trans hw, hd.trans hz⟩)⟩
    refine ⟨ih_np K (fun φ => ?_) (fun φ => ?_), ih_np K (fun φ => ?_) (fun φ => ?_)⟩
    · cases itL <;> cases itR <;>
        first
        | exact hzP.eq_of_src _ _
        | exact hzP.eq_of_tgt _ _
        | exact (hL1 (by first | rfl | exact (gALsd L R _).2)
            (by first | rfl | exact (gARsd L R _).2)).1 (φ.f (-(1 : ℤ)))
    · cases itL <;> cases itR <;>
        first
        | exact hzP.eq_of_src _ _
        | exact hzP.eq_of_tgt _ _
        | exact (hL1 (by first | rfl | exact (gALsd L R _).1)
            (by first | rfl | exact (gARsd L R _).1)).1 (φ.f 0)
    · cases itL <;> cases itR <;>
        first
        | exact hzP.eq_of_src _ _
        | exact hzP.eq_of_tgt _ _
        | exact (hL1 (by first | rfl | exact (gALsd L R _).2)
            (by first | rfl | exact (gARsd L R _).2)).2 (φ.f (-(1 : ℤ)))
    · cases itL <;> cases itR <;>
        first
        | exact hzP.eq_of_src _ _
        | exact hzP.eq_of_tgt _ _
        | exact (hL1 (by first | rfl | exact (gALsd L R _).1)
            (by first | rfl | exact (gARsd L R _).1)).2 (φ.f 0)
  have zrC : ∀ {a1 a2 b1 b2 : SIt G} (e1 : a1 = b1) (e2 : a2 = b2),
      (∀ f : Q.obj (iCx K b1) ⟶ Q.obj (iCx K b2), f = 0) →
      (∀ f : Q.obj (iCx K a1) ⟶ Q.obj (iCx K a2), f = 0) := by
    rintro _ _ _ _ rfl rfl h; exact h
  have hUc : ∀ k : Fin (p + q + 4), (∀ hk : k.1 < p + 1, U k = eIt (gEL L R) (L.U ⟨k.1, hk⟩)) ∧
      (¬ k.1 < p + 1 → k.1 = p + 1 → U k = .arr (gD1 L R)) ∧
      (¬ k.1 < p + 1 → k.1 ≠ p + 1 → k.1 = p + 2 → U k = .neg (gB2 L R)) ∧
      (∀ (h1 : ¬ k.1 < p + 1) (h2 : k.1 ≠ p + 1) (h3 : k.1 ≠ p + 2),
        U k = eIt (gER L R) (R.U ⟨k.1 - (p + 3), by have := k.2; omega⟩)) :=
    fun k =>
      ⟨fun hk => dif_pos hk,
       fun h1 h2 => by dsimp only [U, gIt]; rw [dif_neg h1, if_pos h2],
       fun h1 h2 h3 => by dsimp only [U, gIt]; rw [dif_neg h1, if_neg h2, if_pos h3],
       fun h1 h2 h3 => by dsimp only [U, gIt]; rw [dif_neg h1, if_neg h2, if_neg h3]⟩
  have hzB : ∀ (a1 a2 : SIt G), a1 = U i → a2 = U j →
      (∀ f : Q.obj (iCx K a1) ⟶ Q.obj (iCx K a2), f = 0) := by
    rintro _ _ rfl rfl
    by_cases hi1 : i.1 < p + 1
    · by_cases hj1 : j.1 < p + 1
      · refine zrC ((hUc i).1 hi1) ((hUc j).1 hj1) ?_
        refine eI_z0 K (gEL L R) (L.hom0 K ⟨i.1, hi1⟩ ⟨j.1, hj1⟩
          (fun hc => hne (Fin.ext (congrArg (fun z : Fin (p + 1) => z.1) hc))) ?_)
        exact eq_false_iff.mpr fun hl => hnw (inl ⟨beq_iff_eq.mp hl, by omega⟩)
      · by_cases hj2 : j.1 = p + 1
        · refine zrC ((hUc i).1 hi1) ((hUc j).2.1 hj1 hj2) ?_
          have hip : i.1 < p := by
            have : i.1 ≠ p := fun hc => hnw (inr (inl ⟨hc, hj2⟩)); omega
          have hhs := L.hom_sink ⟨i.1, hi1⟩ hip
          cases hU : L.U ⟨i.1, hi1⟩ with
          | pos v =>
            refine ih_np K (fun _ => hzP.eq_of_src _ _) (fun φ => ?_)
            exact mh_z0 K (fun vp hs hd => by
              obtain ⟨qL, hqs, hqd, _⟩ := eVPs (gEL L R) vp (hs.trans hD.1) hd
              exact (hhs.1 v hU qL hqs hqd).elim) (φ.f 0)
          | neg v =>
            refine ih_np K (fun φ => ?_) (fun _ => hzP.eq_of_src _ _)
            exact mh_z0 K (fun vp hs hd =>
              hnc.2.1 v vp (inr (inr ⟨hs.trans hD.2.1, hd⟩))) (φ.f (-(1 : ℤ)))
          | arr a =>
            refine ih_np K (fun φ =>
              mh_z0 K (fun vp hs hd =>
                hnc.2.1 (L.S.dst a) vp
                  (inr (inr ⟨hs.trans hD.2.1, hd.trans (gALsd L R a).2⟩))) (φ.f (-(1 : ℤ))))
              fun φ => ?_
            have hf10 : φ.f (-(1 : ℤ)) = 0 := mh_z0 K (fun vp hs hd =>
              hnc.2.1 (L.S.dst a) vp
                (inr (inr ⟨hs.trans hD.2.1, hd.trans (gALsd L R a).2⟩))) (φ.f (-(1 : ℤ)))
            let f0 : of (MAlg K G) (mPj K G (G.src (gAL L R a))) ⟶
                of (MAlg K G) (mPj K G (G.src (gD1 L R))) := φ.f 0
            change f0 = 0
            have hcm' : hpo K (vAr (gAL L R a)) rfl rfl ≫ f0 = 0 :=
              (iH_cm K φ).symm.trans
                ((congrArg (· ≫ iD0 K (.arr (gD1 L R))) hf10).trans zero_comp)
            have hcm0 := hcm'; rw [mh_ex K f0] at hcm0 ⊢; have hcm' := (comp_sum univ
              (hpo K (vAr (gAL L R a)) rfl rfl)
              (fun f : { vp : VPt G // vp.src = G.src (gD1 L R) ∧ vp.dst = G.src (gAL L R a) } =>
                (f0.hom (mPE K _)).1.fn f.1 • hpo K f.1 f.2.1 f.2.2)).symm.trans hcm0
            have hlf : ∀ f : { vp : VPt G //
                vp.src = G.src (gD1 L R) ∧ vp.dst = G.src (gAL L R a) },
                ∃ qL : VPt L.S, qL.src = L.lsink ∧ qL.dst = L.S.src a ∧
                  eVP (gEL L R) qL = f.1 := fun f =>
              eVPs (gEL L R) f.1 (f.2.1.trans hD.1)
                (f.2.2.trans (gALsd L R a).1)
            choose fq hqs hqd hqe using hlf
            have hvq : ∀ f : { vp : VPt G //
                vp.src = G.src (gD1 L R) ∧ vp.dst = G.src (gAL L R a) },
                isVl G (f.1.arrs ++ (vAr (gAL L R a)).arrs) := fun f => by
              rw [← hqe f]; change isVl G ((fq f).arrs.map (gAL L R) ++ [gAL L R a])
              have hma : (fq f).arrs.map (gAL L R) ++ [gAL L R a] =
                  ((fq f).arrs ++ [a]).map (gAL L R) := by rw [map_append]; rfl
              rw [hma]; exact (gv_L L R _).mpr (hhs.2 a hU (fq f) (hqs f) (hqd f))
            have hsum : (∑ f : { vp : VPt G //
                  vp.src = G.src (gD1 L R) ∧ vp.dst = G.src (gAL L R a) },
                (f0.hom (mPE K _)).1.fn f.1 •
                  (hpo K (vAp f.1 (vAr (gAL L R a)) f.2.2 (hvq f)) f.2.1 rfl :
                    of (MAlg K G) (mPj K G (G.dst (gAL L R a))) ⟶
                      of (MAlg K G) (mPj K G (G.src (gD1 L R))))) = 0 := by
              refine Eq.trans (sum_congr rfl fun f _ => ?_) hcm'
              refine Eq.trans ?_
                (mh_cs K (hpo K (vAr (gAL L R a)) rfl rfl) _ _).symm
              exact congrArg _ ((hpo_c K (vAr (gAL L R a)) f.1
                rfl rfl f.2.1 f.2.2).trans (dif_pos (hvq f))).symm
            have hli := hpo_l K univ
              (fun f : { vp : VPt G //
                vp.src = G.src (gD1 L R) ∧ vp.dst = G.src (gAL L R a) } =>
                (f0.hom (mPE K _)).1.fn f.1)
              (fun f => vAp f.1 (vAr (gAL L R a)) f.2.2 (hvq f))
              (fun f => f.2.1) (fun _ => rfl)
              (fun f1 f2 hf => Subtype.ext (by
                have hf' : vAp f1.1 (vAr (gAL L R a)) f1.2.2 (hvq f1) =
                    vAp f2.1 (vAr (gAL L R a)) f2.2.2 (hvq f2) := hf
                have hs := congrArg VPt.src hf'
                have ha := (append_inj' (congrArg VPt.arrs hf') rfl).1
                exact vp_ex hs ha)) hsum
            exact sum_eq_zero fun f _ => by rw [hli f (mem_univ f), zero_smul]
        · by_cases hj3 : j.1 = p + 2
          · refine zrC ((hUc i).1 hi1) ((hUc j).2.2.1 hj1 hj2 hj3) ?_
            cases L.U ⟨i.1, hi1⟩ with
            | pos _ =>
              exact ih_np K (fun _ => hzP.eq_of_src _ _)
                (fun _ => hzP.eq_of_tgt _ _)
            | neg v =>
              exact ih_np K (fun φ => mh_z0 K (fun vp hs hd =>
                hnc.2.1 v vp (inr (inl ⟨hs, hd⟩))) (φ.f (-(1 : ℤ)))) (fun _ => hzP.eq_of_tgt _ _)
            | arr a =>
              exact ih_np K (fun φ => mh_z0 K (fun vp hs hd =>
                hnc.2.1 (L.S.dst a) vp
                  (inr (inl ⟨hs, hd.trans (gALsd L R a).2⟩))) (φ.f (-(1 : ℤ))))
                (fun _ => hzP.eq_of_tgt _ _)
          · exact zrC ((hUc i).1 hi1) ((hUc j).2.2.2 hj1 hj2 hj3)
              (hnLR _ _).1
    · by_cases hi2 : i.1 = p + 1
      · by_cases hj1 : j.1 < p + 1
        · refine zrC ((hUc i).2.1 hi1 hi2) ((hUc j).1 hj1) ?_
          have h1i' : ∀ (u : Fin L.S.nV)
              (ψ : of (MAlg K G) (mPj K G (G.src (gD1 L R))) ⟶
                of (MAlg K G) (mPj K G (gVL L R u))),
              hpo K (vAr (gD1 L R)) rfl rfl ≫ ψ = 0 → ψ = 0 := by
            intro u ψ hψ
            have hgen' : ∀ (w1 w2 : Fin G.nV) (e1 : w1 = gVL L R L.lsink) (e2 : w2 = gB1 L R)
                (hd1 : G.src (gD1 L R) = w1) (hd2 : G.dst (gD1 L R) = w2)
                (ψ' : of (MAlg K G) (mPj K G w1) ⟶
                  of (MAlg K G) (mPj K G (gVL L R u))),
                hpo K (vAr (gD1 L R)) hd1 hd2 ≫ ψ' = 0 → ψ' = 0 := by
              intro w1 w2 e1 e2 hd1 hd2 ψ' h'; subst e1 e2; exact h1i u ψ' h'
            exact hgen' _ _ hD.1 hD.2.1 rfl rfl ψ hψ
          have h1f' : ∀ (u : Fin L.S.nV)
              (ξ : of (MAlg K G) (mPj K G (G.dst (gD1 L R))) ⟶
                of (MAlg K G) (mPj K G (gVL L R u))),
              ∃ s : of (MAlg K G) (mPj K G (G.src (gD1 L R))) ⟶
                  of (MAlg K G) (mPj K G (gVL L R u)),
                ξ = hpo K (vAr (gD1 L R)) rfl rfl ≫ s := by
            intro u ξ
            have hgen' : ∀ (w1 w2 : Fin G.nV) (e1 : w1 = gVL L R L.lsink) (e2 : w2 = gB1 L R)
                (hd1 : G.src (gD1 L R) = w1) (hd2 : G.dst (gD1 L R) = w2)
                (ξ' : of (MAlg K G) (mPj K G w2) ⟶
                  of (MAlg K G) (mPj K G (gVL L R u))),
                ∃ s' : of (MAlg K G) (mPj K G w1) ⟶
                    of (MAlg K G) (mPj K G (gVL L R u)),
                  ξ' = hpo K (vAr (gD1 L R)) hd1 hd2 ≫ s' := by
              intro w1 w2 e1 e2 hd1 hd2 ξ'; subst e1 e2; exact h1f u ξ'
            exact hgen' _ _ hD.1 hD.2.1 rfl rfl ξ
          cases L.U ⟨j.1, hj1⟩ with
          | pos u =>
            refine ih_dg K fun φ => ?_
            have hf0 : φ.f 0 = 0 :=
              h1i' u (φ.f 0) ((iH_cm K φ).symm.trans comp_zero)
            exact ⟨0, hzP.eq_of_tgt _ _, hf0.trans zero_comp.symm⟩
          | neg u =>
            refine ih_dg K fun φ => ?_
            obtain ⟨s, hs⟩ := h1f' u (φ.f (-(1 : ℤ)))
            exact ⟨s, hs, hzP.eq_of_tgt _ _⟩
          | arr a =>
            refine ih_dg K fun φ => ?_
            let eaD : of (MAlg K G) (mPj K G (G.dst (gAL L R a))) ≅
                of (MAlg K G) (mPj K G (gVL L R (L.S.dst a))) :=
              eqToIso (congrArg (fun w => of (MAlg K G) (mPj K G w))
                (gALsd L R a).2)
            let eaS : of (MAlg K G) (mPj K G (G.src (gAL L R a))) ≅
                of (MAlg K G) (mPj K G (gVL L R (L.S.src a))) :=
              eqToIso (congrArg (fun w => of (MAlg K G) (mPj K G w))
                (gALsd L R a).1)
            let f1 : of (MAlg K G) (mPj K G (G.dst (gD1 L R))) ⟶
                of (MAlg K G) (mPj K G (G.dst (gAL L R a))) := φ.f (-(1 : ℤ))
            let f0 : of (MAlg K G) (mPj K G (G.src (gD1 L R))) ⟶
                of (MAlg K G) (mPj K G (G.src (gAL L R a))) := φ.f 0
            let dd1 : of (MAlg K G) (mPj K G (G.dst (gD1 L R))) ⟶
                of (MAlg K G) (mPj K G (G.src (gD1 L R))) :=
              hpo K (vAr (gD1 L R)) rfl rfl
            let da : of (MAlg K G) (mPj K G (G.dst (gAL L R a))) ⟶
                of (MAlg K G) (mPj K G (G.src (gAL L R a))) :=
              hpo K (vAr (gAL L R a)) rfl rfl
            obtain ⟨s0, hs0⟩ := h1f' (L.S.dst a) (f1 ≫ eaD.hom)
            let s : of (MAlg K G) (mPj K G (G.src (gD1 L R))) ⟶
                of (MAlg K G) (mPj K G (G.dst (gAL L R a))) := s0 ≫ eaD.inv
            have hf1 : f1 = dd1 ≫ s :=
              ((comp_id f1).symm.trans ((congrArg (f1 ≫ ·) eaD.hom_inv_id.symm).trans
                ((assoc f1 eaD.hom eaD.inv).symm.trans
                  (congrArg (· ≫ eaD.inv) hs0)))).trans (assoc dd1 s0 eaD.inv)
            have hcm : f1 ≫ da = dd1 ≫ f0 := iH_cm K φ
            have hdf : dd1 ≫ ((f0 - s ≫ da) ≫ eaS.hom) = 0 := by
              rw [← assoc, comp_sub, ← hcm, hf1, assoc, sub_self, zero_comp]
            have h0 := h1i' (L.S.src a) ((f0 - s ≫ da) ≫ eaS.hom) hdf
            have h0' := congrArg (· ≫ eaS.inv) h0
            rw [zero_comp, assoc, eaS.hom_inv_id, comp_id] at h0'
            exact ⟨s, hf1, sub_eq_zero.mp h0'⟩
        · have hnj2 : j.1 ≠ p + 1 := fun hc => hne (Fin.ext (hi2.trans hc.symm))
          by_cases hj3 : j.1 = p + 2
          · refine zrC ((hUc i).2.1 hi1 hi2) ((hUc j).2.2.1 hj1 hnj2 hj3) ?_
            refine ih_np K (fun φ => ?_) (fun _ => hzP.eq_of_tgt _ _)
            exact mh_z0 K
              (fun vp hs hd => hnc.2.2.2 vp hs (hd.trans hD.2.1)) (φ.f (-(1 : ℤ)))
          · refine zrC ((hUc i).2.1 hi1 hi2) ((hUc j).2.2.2 hj1 hnj2 hj3) ?_
            cases R.U ⟨j.1 - (p + 3), by have := j.2; omega⟩ with
            | pos v =>
              exact ih_np K (fun _ => hzP.eq_of_tgt _ _) fun φ =>
                mh_z0 K (fun vp hs hd =>
                  hnc.1 L.lsink v vp (inr ⟨hs, hd.trans hD.1⟩)) (φ.f 0)
            | neg v =>
              exact ih_np K (fun φ => mh_z0 K (fun vp hs hd =>
                hnc.2.2.1 v vp (inl ⟨hs, hd.trans hD.2.1⟩)) (φ.f (-(1 : ℤ)))) fun _ =>
                hzP.eq_of_tgt _ _
            | arr a =>
              exact ih_np K
                (fun φ => mh_z0 K (fun vp hs hd =>
                  hnc.2.2.1 (R.S.dst a) vp
                    (inl ⟨hs.trans (gARsd L R a).2, hd.trans hD.2.1⟩)) (φ.f (-(1 : ℤ))))
                fun φ => mh_z0 K (fun vp hs hd =>
                  hnc.1 L.lsink (R.S.src a) vp
                    (inr ⟨hs.trans (gARsd L R a).1, hd.trans hD.1⟩)) (φ.f 0)
      · by_cases hi3 : i.1 = p + 2
        · by_cases hj1 : j.1 < p + 1
          · refine zrC ((hUc i).2.2.1 hi1 hi2 hi3) ((hUc j).1 hj1) ?_
            cases L.U ⟨j.1, hj1⟩ with
            | pos _ =>
              exact ih_np K (fun _ => hzP.eq_of_tgt _ _) fun _ => hzP.eq_of_src _ _
            | neg u =>
              exact ih_np K (fun φ => mh_z0 K
                (fun vp hs hd => hnc.2.1 u vp (inl ⟨hs, hd⟩)) (φ.f (-(1 : ℤ))))
                fun _ => hzP.eq_of_src _ _
            | arr a =>
              exact ih_np K (fun φ => mh_z0 K (fun vp hs hd =>
                hnc.2.1 (L.S.dst a) vp
                  (inl ⟨hs.trans (gALsd L R a).2, hd⟩)) (φ.f (-(1 : ℤ))))
                fun _ => hzP.eq_of_src _ _
          · have hnj2 : j.1 ≠ p + 1 := fun hc => hnw (inr (inr (inl ⟨hi3, hc⟩)))
            have hnj3 : j.1 ≠ p + 2 := fun hc => hne (Fin.ext (hi3.trans hc.symm))
            have hnj4 : j.1 ≠ p + 3 := fun hc => hnw (inr (inr (inr (inl ⟨hi3, hc⟩))))
            let jR : Fin (q + 1) := ⟨j.1 - (p + 3), by have := j.2; omega⟩
            refine zrC ((hUc i).2.2.1 hi1 hi2 hi3)
              ((hUc j).2.2.2 hj1 hnj2 hnj3) ?_
            have hjpos : 0 < jR.1 := by dsimp [jR]; omega
            have hhs := R.hom_src jR hjpos
            cases hU : R.U jR with
            | pos _ =>
              exact ih_np K (fun _ => hzP.eq_of_tgt _ _) fun _ => hzP.eq_of_src _ _
            | neg v =>
              exact ih_np K (fun φ => mh_z0 K (fun vp hs hd => by
                obtain ⟨tR, ht, hts, _⟩ := g_tb2 L R v vp hs hd
                exact hhs.1 v hU tR hts ht) (φ.f (-(1 : ℤ)))) fun _ => hzP.eq_of_src _ _
            | arr a =>
              refine ih_np K (fun φ => ?_) fun _ => hzP.eq_of_src _ _
              have hcm := iH_cm K φ
              have hr0 : iD0 K (.neg (gB2 L R)) ≫ φ.f 0 = 0 := zero_comp
              rw [hr0] at hcm
              let f1 : of (MAlg K G) (mPj K G (gB2 L R)) ⟶
                  of (MAlg K G) (mPj K G (G.dst (gAR L R a))) := φ.f (-(1 : ℤ))
              change f1 = 0
              have hcm0 : f1 ≫ hpo K (vAr (gAR L R a)) rfl rfl = 0 := hcm
              rw [mh_ex K f1] at hcm0 ⊢; have hcm' := (sum_comp univ
                (fun f : { vp : VPt G // vp.src = G.dst (gAR L R a) ∧ vp.dst = gB2 L R } =>
                  (f1.hom (mPE K _)).1.fn f.1 • hpo K f.1 f.2.1 f.2.2)
                (hpo K (vAr (gAR L R a)) rfl rfl)).symm.trans hcm0
              have hlf : ∀ f : { vp : VPt G //
                  vp.src = G.dst (gAR L R a) ∧ vp.dst = gB2 L R },
                  ∃ (tR : VPt R.S) (ht : tR.dst = R.rsrc), tR.src = R.S.dst a ∧
                    f.1 = gPD3 L R tR ht := fun f =>
                g_tb2 L R (R.S.dst a) f.1 (f.2.1.trans (gARsd L R a).2) f.2.2
              choose ft htd hts hte using hlf
              have hvt : ∀ f : { vp : VPt G //
                  vp.src = G.dst (gAR L R a) ∧ vp.dst = gB2 L R },
                  isVl G ((vAr (gAR L R a)).arrs ++ f.1.arrs) := fun f => by
                rw [hte f]; have hma : (vAr (gAR L R a)).arrs ++ (gPD3 L R (ft f) (htd f)).arrs =
                    (a :: (ft f).arrs).map (gAR L R) ++ [gD3 L R] := rfl
                rw [hma]; exact gv_3 L R (hhs.2 a hU (ft f) (hts f) (htd f))
              have hsum : (∑ f : { vp : VPt G //
                    vp.src = G.dst (gAR L R a) ∧ vp.dst = gB2 L R },
                  (f1.hom (mPE K _)).1.fn f.1 •
                    (hpo K (vAp (vAr (gAR L R a)) f.1 f.2.1.symm (hvt f))
                      rfl f.2.2 : of (MAlg K G) (mPj K G (gB2 L R)) ⟶
                        of (MAlg K G) (mPj K G (G.src (gAR L R a))))) = 0 := by
                refine Eq.trans (sum_congr rfl fun f _ => ?_) hcm'
                refine Eq.trans ?_
                  (mh_sc K _ (hpo K f.1 f.2.1 f.2.2)
                    (hpo K (vAr (gAR L R a)) rfl rfl)).symm
                exact congrArg _ ((hpo_c K f.1 (vAr (gAR L R a))
                  f.2.1 f.2.2 rfl rfl).trans (dif_pos (hvt f))).symm
              have hli := hpo_l K univ
                (fun f : { vp : VPt G //
                  vp.src = G.dst (gAR L R a) ∧ vp.dst = gB2 L R } =>
                  (f1.hom (mPE K _)).1.fn f.1)
                (fun f => vAp (vAr (gAR L R a)) f.1 f.2.1.symm (hvt f))
                (fun _ => rfl) (fun f => f.2.2)
                (fun f1 f2 hf => Subtype.ext (vp_ex (f1.2.1.trans f2.2.1.symm)
                  (List.cons.inj (congrArg VPt.arrs hf)).2)) hsum
              exact sum_eq_zero fun f _ => by rw [hli f (mem_univ f), zero_smul]
        · by_cases hj1 : j.1 < p + 1
          · exact zrC ((hUc i).2.2.2 hi1 hi2 hi3) ((hUc j).1 hj1)
              (hnLR _ _).2
          · by_cases hj2 : j.1 = p + 1
            · refine zrC ((hUc i).2.2.2 hi1 hi2 hi3) ((hUc j).2.1 hj1 hj2) ?_
              cases R.U ⟨i.1 - (p + 3), by have := i.2; omega⟩ with
              | pos v =>
                exact ih_np K (fun _ => hzP.eq_of_src _ _) fun φ =>
                  mh_z0 K (fun vp hs hd =>
                    hnc.1 L.lsink v vp (inl ⟨hs.trans hD.1, hd⟩)) (φ.f 0)
              | neg v =>
                exact ih_np K (fun φ => mh_z0 K (fun vp hs hd =>
                  hnc.2.2.1 v vp (inr (inl ⟨hs.trans hD.2.1, hd⟩))) (φ.f (-(1 : ℤ))))
                  fun _ => hzP.eq_of_src _ _
              | arr a =>
                exact ih_np K
                  (fun φ => mh_z0 K (fun vp hs hd =>
                    hnc.2.2.1 (R.S.dst a) vp
                      (inr (inl ⟨hs.trans hD.2.1, hd.trans (gARsd L R a).2⟩)))
                    (φ.f (-(1 : ℤ))))
                  fun φ => mh_z0 K (fun vp hs hd =>
                    hnc.1 L.lsink (R.S.src a) vp
                      (inl ⟨hs.trans hD.1, hd.trans (gARsd L R a).1⟩)) (φ.f 0)
            · by_cases hj3 : j.1 = p + 2
              · refine zrC ((hUc i).2.2.2 hi1 hi2 hi3)
                  ((hUc j).2.2.1 hj1 hj2 hj3) ?_
                cases R.U ⟨i.1 - (p + 3), by have := i.2; omega⟩ with
                | pos _ =>
                  exact ih_np K (fun _ => hzP.eq_of_src _ _)
                    fun _ => hzP.eq_of_tgt _ _
                | neg v =>
                  exact ih_np K (fun φ => mh_z0 K (fun vp hs hd =>
                    hnc.2.2.1 v vp (inr (inr ⟨hs, hd⟩))) (φ.f (-(1 : ℤ))))
                    fun _ => hzP.eq_of_tgt _ _
                | arr a =>
                  exact ih_np K (fun φ => mh_z0 K (fun vp hs hd =>
                    hnc.2.2.1 (R.S.dst a) vp
                      (inr (inr ⟨hs, hd.trans (gARsd L R a).2⟩))) (φ.f (-(1 : ℤ))))
                    fun _ => hzP.eq_of_tgt _ _
              · refine zrC ((hUc i).2.2.2 hi1 hi2 hi3)
                  ((hUc j).2.2.2 hj1 hj2 hj3) ?_
                have := i.2; have := j.2
                refine eI_z0 K (gER L R)
                  (R.hom0 K ⟨i.1 - (p + 3), by omega⟩ ⟨j.1 - (p + 3), by omega⟩
                    (fun hc => by
                      have h1 := congrArg Fin.val hc; dsimp at h1; exact hne (Fin.ext (by omega)))
                    (eq_false_iff.mpr fun hl => by
                      have he := beq_iff_eq.mp hl; dsimp at he
                      exact hnw (inr (inr (inr (inr ⟨by omega, by omega⟩))))))
  exact hzB (U i) (U j) rfl rfl

/-! ### Section 5C: The 8-vertex Buan-Zhou arm, convex slices, linear arms, and assembly -/

private lemma an_sf (K : Type u) [Field K] {S : MSpc} (a : Fin S.nA)
    (v : Fin S.nV) (hsuf : ∀ vp : VPt S, vp.src = v → vp.dst = S.dst a → [a] <:+ vp.arrs)
    (f : (qFn (MAlg K S)).obj (iCx K (.arr a)) ⟶
      (qFn (MAlg K S)).obj (iCx K (.neg v))) : f = 0 :=
  ih_dg K (fun φ => by
    let f1 : of _ (mPj K S (S.dst a)) ⟶ of _ (mPj K S v) := φ.f (-(1 : ℤ))
    let da : of _ (mPj K S (S.dst a)) ⟶
      of _ (mPj K S (S.src a)) := hpo K (vAr a) rfl rfl
    have hfac : ∀ p : { vp : VPt S // vp.src = v ∧ vp.dst = S.dst a },
        ∃ s0, hpo K p.1 p.2.1 p.2.2 = da ≫ s0 :=
      fun p => fc_sf K a p.1 p.2.1 p.2.2 (hsuf p.1 p.2.1 p.2.2)
    choose fs hfs using hfac
    let s : of _ (mPj K S (S.src a)) ⟶ of _ (mPj K S v) :=
      ∑ p, (f1.hom (mPE K (S.dst a))).1.fn p.1 • fs p
    have hsum : da ≫ s = f1 := by
      dsimp only [s]; rw [comp_sum]; conv_rhs => rw [mh_ex K f1]
      exact sum_congr rfl fun p _ =>
        (mh_cs K da _ (fs p)).trans (congrArg _ (hfs p).symm)
    exact ⟨s, hsum.symm, (pu_pf (MAlg K S)).2.2.eq_of_tgt _ _⟩) f

private lemma pa_pf (K : Type u) [Field K] {S : MSpc} (u : Fin S.nV)
    (a : Fin S.nA) (hpre : ∀ vp : VPt S, vp.src = S.src a → vp.dst = u → [a] <+: vp.arrs)
    (f : (qFn (MAlg K S)).obj (iCx K (.pos u)) ⟶
      (qFn (MAlg K S)).obj (iCx K (.arr a))) : f = 0 :=
  ih_dg K (fun φ => by
    let f0 : of _ (mPj K S u) ⟶ of _ (mPj K S (S.src a)) := φ.f 0
    let da : of _ (mPj K S (S.dst a)) ⟶
      of _ (mPj K S (S.src a)) := hpo K (vAr a) rfl rfl
    have hfac : ∀ p : { vp : VPt S // vp.src = S.src a ∧ vp.dst = u },
        ∃ s1, hpo K p.1 p.2.1 p.2.2 = s1 ≫ da :=
      fun p => fc_pf K a p.1 p.2.1 p.2.2 (hpre p.1 p.2.1 p.2.2)
    choose fs hfs using hfac
    let s : of _ (mPj K S u) ⟶ of _ (mPj K S (S.dst a)) :=
      ∑ p, (f0.hom (mPE K u)).1.fn p.1 • fs p
    have hsum : s ≫ da = f0 := by
      dsimp only [s]; rw [sum_comp]; conv_rhs => rw [mh_ex K f0]
      exact sum_congr rfl fun p _ =>
        (mh_sc K _ (fs p) da).trans (congrArg _ (hfs p).symm)
    exact ⟨s, (pu_pf (MAlg K S)).2.2.eq_of_src _ _, hsum.symm⟩) f

private lemma nn_1d (K : Type u) [Field K] {S : MSpc} {v1 v2 : Fin S.nV}
    (p0 : VPt S) (hs : p0.src = v2) (hd : p0.dst = v1)
    (huq : ∀ vp : VPt S, vp.src = v2 → vp.dst = v1 → vp = p0) :
    ∃ g : iCx K (.neg v1) ⟶ iCx K (.neg v2), ∀ f : (qFn (MAlg K S)).obj (iCx K (.neg v1)) ⟶
          (qFn (MAlg K S)).obj (iCx K (.neg v2)), ∃! c : K, f = c • (qFn (MAlg K S)).map g := by
  let g1 : itX K (.neg v1) (-1) ⟶ itX K (.neg v2) (-1) := hpo K p0 hs hd
  let g := mkIH K (.neg v1) (.neg v2) g1 0 ((pu_pf _).2.2.eq_of_tgt _ _)
  refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
  · obtain ⟨s, hf1, _⟩ := (iH_z0 K g).mp hz
    have h0 : iD0 K (.neg v1) ≫ s = 0 := zero_comp
    have hg : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
    rw [h0, hg] at hf1; exact hpo_n K p0 hs hd hf1
  · let f1 : of _ (mPj K S v1) ⟶ of _ (mPj K S v2) := φ.f (-(1 : ℤ))
    obtain ⟨c, hc⟩ := mh_u1 K p0 hs hd huq f1
    refine ⟨c, (iH_z0 K _).mpr ⟨0, ?_, (pu_pf _).2.2.eq_of_src _ _⟩⟩
    refine Eq.trans ?_ (zero_comp :
      iD0 K (.neg v1) ≫ (0 : itX K (.neg v1) 0 ⟶ itX K (.neg v2) (-1)) = 0).symm
    have hg : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
    exact hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
      exact (congrArg (fun k => k.hom x) (hc.trans (congrArg (c • ·) hg.symm))).trans
        (algebraMap_smul (MAlg K S) c _).symm))

private lemma pp_1d (K : Type u) [Field K] {S : MSpc} {u1 u2 : Fin S.nV}
    (p0 : VPt S) (hs : p0.src = u2) (hd : p0.dst = u1)
    (huq : ∀ vp : VPt S, vp.src = u2 → vp.dst = u1 → vp = p0) :
    ∃ g : iCx K (.pos u1) ⟶ iCx K (.pos u2), ∀ f : (qFn (MAlg K S)).obj (iCx K (.pos u1)) ⟶
          (qFn (MAlg K S)).obj (iCx K (.pos u2)), ∃! c : K, f = c • (qFn (MAlg K S)).map g := by
  let g0 : itX K (.pos u1) 0 ⟶ itX K (.pos u2) 0 := hpo K p0 hs hd
  let g := mkIH K (.pos u1) (.pos u2) 0 g0 ((pu_pf _).2.2.eq_of_src _ _)
  refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
  · obtain ⟨s, _, hf0⟩ := (iH_z0 K g).mp hz
    have h0 : s ≫ iD0 K (.pos u2) = 0 := comp_zero
    have hg : g.f 0 = g0 := mIH0 K _ _ _
    rw [h0, hg] at hf0; exact hpo_n K p0 hs hd hf0
  · let f0 : of _ (mPj K S u1) ⟶ of _ (mPj K S u2) := φ.f 0
    obtain ⟨c, hc⟩ := mh_u1 K p0 hs hd huq f0
    refine ⟨c, (iH_z0 K _).mpr ⟨0, (pu_pf _).2.2.eq_of_src _ _, ?_⟩⟩
    refine Eq.trans ?_ (zero_comp :
      (0 : itX K (.pos u1) 0 ⟶ itX K (.pos u2) (-1)) ≫ iD0 K (.pos u2) = 0).symm
    have hg : g.f 0 = g0 := mIH0 K _ _ _
    exact hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
      exact (congrArg (fun k => k.hom x) (hc.trans (congrArg (c • ·) hg.symm))).trans
        (algebraMap_smul (MAlg K S) c _).symm))

private abbrev bz8 : MSpc where
  nV := 8
  nA := 8
  src a := if a.1 ≤ 3 then a else ⟨a.1 - 1, by omega⟩
  dst a := if h : a.1 ≤ 3 then ⟨a.1 + 1, by omega⟩ else a
  rk v := v.1
  rk_lt a := by have := a.2; split_ifs <;> dsimp only <;> omega
  bound := 7
  rk_le v := by have := v.2; omega
  nR := 3
  relHead r := if r.1 = 0 then 0 else if r.1 = 1 then 2 else 6
  relTail r := if r.1 = 0 then [1] else if r.1 = 1 then [3, 5] else [7]
  relTail_ne r := by split_ifs <;> exact cons_ne_nil _ _
  relDst r := if r.1 = 0 then 2 else if r.1 = 1 then 5 else 7
  rel_disj r1 r2 a h1 h2 := by
    have := r1.2; have := r2.2
    split_ifs at h1 <;> split_ifs at h2 <;>
      simp only [mem_cons, not_mem_nil, or_false] at h1 h2
    all_goals exact Fin.ext (by omega)

private lemma bz_w : MSWF bz8 :=
  ⟨fun r => by
    have hr' : r.1 < 3 := r.2
    by_cases h0 : r.1 = 0
    · have hr : r = 0 := Fin.ext h0; subst hr; exact (iCB_i bz8 _ _ _).mp rfl
    · by_cases h1 : r.1 = 1
      · have hr : r = 1 := Fin.ext h1; subst hr; exact (iCB_i bz8 _ _ _).mp rfl
      · have hr : r = 2 := Fin.ext (by change r.1 = 2; omega)
        subst hr; exact (iCB_i bz8 _ _ _).mp rfl⟩

private def bzAlw : Fin 8 → List (List (Fin 8))
  | 0 => [[], [0]]
  | 1 => [[], [1], [1, 2], [1, 2, 3], [1, 2, 4], [1, 2, 4, 5], [1, 2, 4, 5, 6]]
  | 2 => [[], [2], [2, 3], [2, 4], [2, 4, 5], [2, 4, 5, 6]]
  | 3 => [[], [3], [3, 5], [3, 5, 6], [4], [4, 5], [4, 5, 6]]
  | 4 => [[], [5], [5, 6]]
  | 5 => [[], [6]]
  | 6 => [[], [7]]
  | 7 => [[]]

private lemma bz_se (a u : Fin 8) (h : bz8.src a = u) :
    (u = 0 ∧ a = 0) ∨ (u = 1 ∧ a = 1) ∨ (u = 2 ∧ a = 2) ∨
    (u = 3 ∧ (a = 3 ∨ a = 4)) ∨ (u = 4 ∧ a = 5) ∨ (u = 5 ∧ a = 6) ∨ (u = 6 ∧ a = 7) := by
  have ha := a.2; have hv := congrArg Fin.val h
  dsimp only [bz8] at hv; split_ifs at hv
  · by_cases h0 : a.1 = 0
    · exact inl ⟨Fin.ext (by omega), Fin.ext h0⟩
    · by_cases h1 : a.1 = 1
      · exact inr (inl ⟨Fin.ext (by omega), Fin.ext h1⟩)
      · by_cases h2 : a.1 = 2
        · exact inr (inr (inl ⟨Fin.ext (by omega), Fin.ext h2⟩))
        · exact inr (inr (inr (inl ⟨Fin.ext (by omega), inl (Fin.ext (by omega))⟩)))
  · dsimp only at hv
    by_cases h4 : a.1 = 4
    · exact inr (inr (inr (inl ⟨Fin.ext (by omega), inr (Fin.ext h4)⟩)))
    · by_cases h5 : a.1 = 5
      · exact inr (inr (inr (inr (inl ⟨Fin.ext (by omega), Fin.ext h5⟩))))
      · by_cases h6 : a.1 = 6
        · exact inr (inr (inr (inr (inr
            (inl ⟨Fin.ext (by omega), Fin.ext h6⟩)))))
        · exact inr (inr (inr (inr (inr
            (inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)))))

private lemma bz_m1 (vp : VPt bz8) : vp.arrs ∈ bzAlw vp.src := by
  have hrec : ∀ (k : ℕ) (u v : Fin 8) (l : List (Fin 8)), 7 - u.1 ≤ k →
      isCh bz8 u l v → isVl bz8 l → l ∈ bzAlw u := by
    intro k; induction k with
    | zero =>
      intro u v l hk hc _
      have hu : u = 7 := Fin.ext (by have := u.2; omega); subst hu
      cases l with
      | nil => simp [bzAlw]
      | cons a _ => rcases bz_se a 7 hc.1 with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | succ k ih =>
      intro u v l hk hc hv
      cases l with
      | nil =>
        have hu := u.2
        match u with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [bzAlw]
      | cons a t =>
        have hvt : isVl bz8 t := fun r ⟨p, s, he⟩ =>
          hv r ⟨a :: p, s, by simp only [List.cons_append, he]⟩
        rcases bz_se a u hc.1 with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ht := ih 1 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [bzAlw]
          all_goals exact (hv 0 ⟨[], _, rfl⟩).elim
        · have ht := ih 2 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht ⊢
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · have ht := ih 3 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [bzAlw]
          · simp [bzAlw]
          · exact (hv 1 ⟨[], [], rfl⟩).elim
          · exact (hv 1 ⟨[], [6], rfl⟩).elim
          · simp [bzAlw]
          · simp [bzAlw]
          · simp [bzAlw]
        · have ht := ih 4 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht ⊢
          rcases ht with rfl | rfl | rfl <;> simp
        · have ht := ih 4 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht ⊢
          rcases ht with rfl | rfl | rfl <;> simp
        · have ht := ih 5 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht ⊢
          rcases ht with rfl | rfl <;> simp
        · have ht := ih 6 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · simp [bzAlw]
          · exact (hv 2 ⟨[], [], rfl⟩).elim
        · have ht := ih 7 v t (by omega) hc.2 hvt
          simp only [bzAlw, mem_cons, not_mem_nil, or_false] at ht; subst ht; simp [bzAlw]
  exact hrec 7 vp.src vp.dst vp.arrs (by omega) vp.chain vp.valid

private def mBz (u v : Fin 8) (l : List (Fin 8)) (hc : isCB bz8 u l v = true := by rfl)
    (hv : isVB bz8 l = true := by rfl) : VPt bz8 :=
  ⟨u, v, l, (iCB_i bz8 u l v).mp hc, (iVB_i bz8 l).mp hv⟩

private def bzAll : List (VPt bz8) :=
  [mBz 0 0 [], mBz 0 1 [0], mBz 1 1 [], mBz 1 2 [1], mBz 1 3 [1, 2], mBz 1 4 [1, 2, 3],
   mBz 1 4 [1, 2, 4], mBz 1 5 [1, 2, 4, 5], mBz 1 6 [1, 2, 4, 5, 6],
   mBz 2 2 [], mBz 2 3 [2], mBz 2 4 [2, 3], mBz 2 4 [2, 4],
   mBz 2 5 [2, 4, 5], mBz 2 6 [2, 4, 5, 6],
   mBz 3 3 [], mBz 3 4 [3], mBz 3 5 [3, 5], mBz 3 6 [3, 5, 6],
   mBz 3 4 [4], mBz 3 5 [4, 5], mBz 3 6 [4, 5, 6],
   mBz 4 4 [], mBz 4 5 [5], mBz 4 6 [5, 6],
   mBz 5 5 [], mBz 5 6 [6],
   mBz 6 6 [], mBz 6 7 [7],
   mBz 7 7 []]

private lemma bz_ma (vp : VPt bz8) : vp ∈ bzAll := by
  have hm := bz_m1 vp
  rcases vp with ⟨u, v, l, hc, hv⟩
  dsimp only at hm
  have hmem : ∀ (u' : Fin 8), u = u' → l ∈ bzAlw u' →
      (⟨u, v, l, hc, hv⟩ : VPt bz8) ∈ bzAll := by
    intro u' hu hml
    have hln : bzAll.length = 30 := rfl
    match u' with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [bzAlw, mem_cons, not_mem_nil, or_false] at hml
      rcases hml with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (refine List.mem_iff_getElem.mpr ?_
         first
         | exact ⟨0, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨1, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨2, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨3, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨4, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨5, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨6, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨7, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨8, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨9, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨10, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨11, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨12, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨13, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨14, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨15, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨16, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨17, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨18, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨19, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨20, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨21, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨22, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨23, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨24, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨25, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨26, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨27, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨28, by rw [hln]; omega, vp_ex hu.symm rfl⟩
         | exact ⟨29, by rw [hln]; omega, vp_ex hu.symm rfl⟩)
  exact hmem u rfl hm

private lemma bz_cv : card (VPt bz8) = 30 := by
  have hkey : (bzAll.map fun p => p.src.1 * 100 +
      p.arrs.length * 10 + (p.arrs.foldl (fun s a => s + a.1) 0)).Nodup := by
    have hnd : ∀ (l : List ℕ), (l.Pairwise (fun x y => x != y)) → l.Nodup :=
      fun _ hp => hp.imp fun h => by intro he; subst he; simp at h
    let kl : List ℕ := bzAll.map fun p =>
      p.src.1 * 100 + p.arrs.length * 10 + (p.arrs.foldl (fun s a => s + a.1) 0)
    have hpb : ∀ l : List ℕ, (l.tails.all fun t => match t with
          | [] => true
          | x :: xs => xs.all fun y => x != y) = true → l.Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro h
        simp only [List.tails, List.all_cons, and_eq_true, List.all_eq_true, bne_iff_ne] at h
        exact List.nodup_cons.mpr ⟨fun hm => h.1 x hm rfl, ih (List.all_eq_true.mpr h.2)⟩
    exact hpb kl rfl
  have hnd : bzAll.Nodup := List.Nodup.of_map _ hkey
  have heq : (univ : Finset (VPt bz8)) = bzAll.toFinset := by
    ext vp; simp [bz_ma vp]
  rw [card, heq, List.toFinset_card_of_nodup hnd]; rfl

private lemma bz_c7 : card { q : VPt bz8 // q.dst = 7 } = 2 := by
  let p1 : { q : VPt bz8 // q.dst = 7 } := ⟨vId 7, rfl⟩
  let p2 : { q : VPt bz8 // q.dst = 7 } := ⟨mBz 6 7 [7], rfl⟩
  have hne : p1 ≠ p2 := fun h => by
    have := congrArg (fun z => z.1.src.1) h; dsimp [p1, p2, vId, mBz] at this; omega
  have heq : (univ : Finset { q : VPt bz8 // q.dst = 7 }) = {p1, p2} := by
    ext ⟨vp, hd⟩; simp only [mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hm := bz_ma vp
    simp only [bzAll, mem_cons, not_mem_nil, or_false] at hm
    repeat (rcases hm with rfl | hm; (first
      | exact inl (Subtype.ext rfl)
      | exact inr (Subtype.ext rfl)
      | (have := congrArg Fin.val hd; dsimp [mBz] at this; omega)))
  rw [card, heq, card_pair hne]

private lemma bz_c0 : card { t : VPt bz8 // t.dst = 0 } = 1 := by
  let p1 : { t : VPt bz8 // t.dst = 0 } := ⟨vId 0, rfl⟩
  have heq : (univ : Finset { t : VPt bz8 // t.dst = 0 }) = {p1} := by
    ext ⟨vp, hd⟩; simp only [mem_univ, Finset.mem_singleton, true_iff]
    have h1 := ch_rk vp.chain; rw [hd] at h1; change vp.src.1 + vp.arrs.length ≤ 0 at h1
    have hs0 : vp.src = 0 := Fin.ext (Nat.eq_zero_of_add_eq_zero_right (Nat.eq_zero_of_le_zero h1))
    have hl0 : vp.arrs = [] := List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_add_eq_zero_left (Nat.eq_zero_of_le_zero h1))
    exact Subtype.ext (vp_ex hs0 hl0)
  rw [card, heq, card_singleton]

private lemma bz_np (u v : Fin 8) (h : (bzAll.all fun p => !(p.src == u && p.dst == v)) = true)
    (vp : VPt bz8) (hs : vp.src = u) (hd : vp.dst = v) : False := by
  have hall := (List.all_eq_true.mp h) vp (bz_ma vp)
  rw [hs, hd, beq_self_eq_true, beq_self_eq_true] at hall; cases hall

private lemma bz_u1 (p0 : VPt bz8) (h : (bzAll.all fun p =>
      !(p.src == p0.src && p.dst == p0.dst) || (p.src == p0.src && p.arrs == p0.arrs)) = true)
    (vp : VPt bz8) (hs : vp.src = p0.src) (hd : vp.dst = p0.dst) : vp = p0 := by
  have hall := (List.all_eq_true.mp h) vp (bz_ma vp)
  rw [hs, hd, beq_self_eq_true, beq_self_eq_true] at hall
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.true_and, beq_iff_eq] at hall
  exact vp_ex hs hall

private lemma bz_t2 (p1 p2 : VPt bz8) (hsu : p2.src = p1.src) (h : (bzAll.all fun p =>
      !(p.src == p1.src && p.dst == p1.dst) ||
        (p.arrs == p1.arrs) || (p.arrs == p2.arrs)) = true)
    (vp : VPt bz8) (hs : vp.src = p1.src) (hd : vp.dst = p1.dst) : vp = p1 ∨ vp = p2 := by
  have hall := (List.all_eq_true.mp h) vp (bz_ma vp)
  rw [hs, hd] at hall
  simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at hall
  rcases hall with h1 | h2
  · exact inl (vp_ex hs h1)
  · exact inr (vp_ex (hs.trans hsu.symm) h2)

private lemma bz_e (vp : VPt bz8) (hs : vp.src ≠ 3) (hd : vp.dst = 3) : [2] <:+ vp.arrs := by
  have hall : (bzAll.all fun p =>
      !(p.dst == 3) || (p.src == 3) || (p.arrs.reverse.head? == some (2 : Fin 8))) = true := rfl
  have hm := (List.all_eq_true.mp hall) vp (bz_ma vp)
  have hns : (vp.src == 3) = false := beq_false_of_ne hs
  rw [hd, hns] at hm
  simp only [beq_self_eq_true, Bool.not_true, Bool.or_false, Bool.false_or, beq_iff_eq] at hm
  cases hr : vp.arrs.reverse with
  | nil => rw [hr] at hm; cases hm
  | cons x xs =>
    rw [hr] at hm; simp only [List.head?_cons, Option.some.injEq] at hm; subst hm
    exact ⟨xs.reverse, by rw [← List.reverse_reverse vp.arrs, hr, List.reverse_cons]⟩

private lemma bz_e1 (vp : VPt bz8) (hs : vp.src ≠ 5) (hd : vp.dst = 5) : [5] <:+ vp.arrs := by
  have hall : (bzAll.all fun p =>
      !(p.dst == 5) || (p.src == 5) || (p.arrs.reverse.head? == some (5 : Fin 8))) = true := rfl
  have hm := (List.all_eq_true.mp hall) vp (bz_ma vp)
  have hns : (vp.src == 5) = false := beq_false_of_ne hs
  rw [hd, hns] at hm
  simp only [beq_self_eq_true, Bool.not_true, Bool.or_false, Bool.false_or, beq_iff_eq] at hm
  cases hr : vp.arrs.reverse with
  | nil => rw [hr] at hm; cases hm
  | cons x xs =>
    rw [hr] at hm; simp only [List.head?_cons, Option.some.injEq] at hm; subst hm
    exact ⟨xs.reverse, by rw [← List.reverse_reverse vp.arrs, hr, List.reverse_cons]⟩

private lemma bz_s2 (vp : VPt bz8) (hs : vp.src = 2) (hd : vp.dst ≠ 2) : [2] <+: vp.arrs := by
  have hm := bz_m1 vp; rw [hs] at hm; simp only [bzAlw, mem_cons, not_mem_nil, or_false] at hm
  rcases hm with ha | ha | ha | ha | ha | ha
  · have hc : isCh bz8 vp.src vp.arrs vp.dst := vp.chain
    rw [hs, ha] at hc; exact (hd hc.symm).elim
  all_goals exact ⟨_, ha.symm⟩

private lemma bz_s4 (vp : VPt bz8) (hs : vp.src = 4) (hd : vp.dst ≠ 4) : [5] <+: vp.arrs := by
  have hm := bz_m1 vp; rw [hs] at hm; simp only [bzAlw, mem_cons, not_mem_nil, or_false] at hm
  rcases hm with ha | ha | ha
  · have hc : isCh bz8 vp.src vp.arrs vp.dst := vp.chain
    rw [hs, ha] at hc; exact (hd hc.symm).elim
  all_goals exact ⟨_, ha.symm⟩

private def bzU : Fin 8 → SIt bz8
  | 0 => .neg 0
  | 1 => .neg 1
  | 2 => .neg 3
  | 3 => .arr 2
  | 4 => .arr 5
  | 5 => .pos 4
  | 6 => .pos 6
  | 7 => .pos 7

private lemma bz_ns (i j : Fin 8) : nSh1 bz8 (bzU i) (bzU j) := by
  have hgt : ∀ (u v : Fin 8), Nat.ble (v.1 + 1) u.1 = true →
      ∀ vp : VPt bz8, vp.src = u → vp.dst = v → False :=
    fun u v hlt vp hs hd => by
      have hlt' : v.1 + 1 ≤ u.1 := le_of_ble_eq_true hlt
      have h1 : vp.src.1 + vp.arrs.length ≤ vp.dst.1 := ch_rk vp.chain
      rw [hs, hd] at h1; omega
  match i with
  | 5 | 6 | 7 => trivial
  | 0 =>
    match j with
    | 0 | 1 | 2 => trivial
    | 3 | 4 | 5 | 6 | 7 => exact fun vp hs hd => (hgt _ _ rfl vp hs hd).elim
  | 1 =>
    match j with
    | 0 | 1 | 2 => trivial
    | 3 | 4 | 5 | 6 | 7 => exact fun vp hs hd => (hgt _ _ rfl vp hs hd).elim
  | 2 =>
    match j with
    | 0 | 1 | 2 => trivial
    | 3 => exact fun vp hs hd => bz_s2 vp hs (by rw [hd]; intro h; cases h)
    | 4 | 5 | 6 | 7 => exact fun vp hs hd => (hgt _ _ rfl vp hs hd).elim
  | 3 =>
    match j with
    | 0 | 1 | 2 => trivial
    | 3 => exact fun vp hs hd => inl (bz_e vp (by rw [hs]; intro h; cases h) hd)
    | 4 | 5 | 6 | 7 => exact fun vp hs hd => (hgt _ _ rfl vp hs hd).elim
  | 4 =>
    match j with
    | 0 | 1 | 2 => trivial
    | 3 | 4 => exact fun vp hs hd => inl (bz_e1 vp (by rw [hs]; intro h; cases h) hd)
    | 5 => exact fun vp hs hd => bz_e1 vp (by rw [hs]; intro h; cases h) hd
    | 6 | 7 => exact fun vp hs hd => (hgt _ _ rfl vp hs hd).elim

private lemma bz_t : th_s1 bz8 bzU := fun v => by
  match v with
  | 0 => exact inr (inl ⟨0, rfl⟩)
  | 1 => exact inr (inl ⟨1, rfl⟩)
  | 2 => exact inr (inr (inl ⟨2, 3, 2, rfl, rfl, inr rfl⟩))
  | 3 => exact inr (inl ⟨2, rfl⟩)
  | 4 => exact inl ⟨5, rfl⟩
  | 5 => exact inr (inr (inr ⟨5, 4, 5, rfl, rfl, inl rfl⟩))
  | 6 => exact inl ⟨6, rfl⟩
  | 7 => exact inl ⟨7, rfl⟩

private lemma bz_43 (K : Type u) [Field K] : ∃ g : iCx K (bzU 4) ⟶ iCx K (bzU 3),
      ∀ f : (qFn (MAlg K bz8)).obj (iCx K (bzU 4)) ⟶
          (qFn (MAlg K bz8)).obj (iCx K (bzU 3)), ∃! c : K, f = c • (qFn (MAlg K bz8)).map g := by
  let p35 := mBz 3 5 [3, 5]
  let p45 := mBz 3 5 [4, 5]
  let p23 := mBz 2 4 [2, 3]
  let p24 := mBz 2 4 [2, 4]
  let p3 := mBz 3 4 [3]
  let p4 := mBz 3 4 [4]
  let p245 := mBz 2 5 [2, 4, 5]
  let M2 := of (MAlg K bz8) (mPj K bz8 2)
  let M3 := of (MAlg K bz8) (mPj K bz8 3)
  let M4 := of (MAlg K bz8) (mPj K bz8 4)
  let M5 := of (MAlg K bz8) (mPj K bz8 5)
  let d2 : M3 ⟶ M2 := hpo K (vAr 2) rfl rfl
  let d5 : M5 ⟶ M4 := hpo K (vAr 5) rfl rfl
  let k35 : M5 ⟶ M3 := hpo K p35 rfl rfl
  let k45 : M5 ⟶ M3 := hpo K p45 rfl rfl
  let k23 : M4 ⟶ M2 := hpo K p23 rfl rfl
  let k24 : M4 ⟶ M2 := hpo K p24 rfl rfl
  let k3 : M4 ⟶ M3 := hpo K p3 rfl rfl
  let k4 : M4 ⟶ M3 := hpo K p4 rfl rfl
  let k245 : M5 ⟶ M2 := hpo K p245 rfl rfl
  have c352 : k35 ≫ d2 = 0 :=
    (hpo_c K p35 (vAr 2) rfl rfl rfl rfl).trans (dif_neg fun hv => hv 1 ⟨[], [], rfl⟩)
  have c452 : k45 ≫ d2 = k245 :=
    (hpo_c K p45 (vAr 2) rfl rfl rfl rfl).trans (dif_pos ((iVB_i bz8 _).mp rfl))
  have c523 : d5 ≫ k23 = 0 :=
    (hpo_c K (vAr 5) p23 rfl rfl rfl rfl).trans (dif_neg fun hv => hv 1 ⟨[], [], rfl⟩)
  have c524 : d5 ≫ k24 = k245 :=
    (hpo_c K (vAr 5) p24 rfl rfl rfl rfl).trans (dif_pos ((iVB_i bz8 _).mp rfl))
  have c53 : d5 ≫ k3 = k35 :=
    (hpo_c K (vAr 5) p3 rfl rfl rfl rfl).trans (dif_pos ((iVB_i bz8 _).mp rfl))
  have c54 : d5 ≫ k4 = k45 :=
    (hpo_c K (vAr 5) p4 rfl rfl rfl rfl).trans (dif_pos ((iVB_i bz8 _).mp rfl))
  have c32 : k3 ≫ d2 = k23 :=
    (hpo_c K p3 (vAr 2) rfl rfl rfl rfl).trans (dif_pos ((iVB_i bz8 _).mp rfl))
  have c42 : k4 ≫ d2 = k24 :=
    (hpo_c K p4 (vAr 2) rfl rfl rfl rfl).trans (dif_pos ((iVB_i bz8 _).mp rfl))
  have hcm : (k35 : itX K (bzU 4) (-1) ⟶ itX K (bzU 3) (-1)) ≫ iD0 K (bzU 3) =
      iD0 K (bzU 4) ≫ (0 : itX K (bzU 4) 0 ⟶ itX K (bzU 3) 0) :=
    c352.trans (comp_zero :
      iD0 K (bzU 4) ≫ (0 : itX K (bzU 4) 0 ⟶ itX K (bzU 3) 0) = 0).symm
  let g := mkIH K (bzU 4) (bzU 3) k35 0 hcm
  have hg1 : (g.f (-(1 : ℤ)) : M5 ⟶ M3) = k35 := mIH1 K _ _ _
  have hg0 : (g.f 0 : M4 ⟶ M2) = 0 := mIH0 K _ _ _
  refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
  · obtain ⟨s, hf1, hf0⟩ := (iH_z0 K g).mp hz
    let s' : M4 ⟶ M3 := s
    obtain ⟨c1, c2, hs⟩ := mh_t2 K p3 p4 rfl rfl rfl rfl
      (fun h => by have := congrArg VPt.arrs h; simp [p3, p4, mBz] at this)
      (bz_t2 p3 p4 rfl rfl) s'
    have h1' : k35 = c1 • k35 + c2 • k45 :=
      (hg1.symm.trans hf1).trans ((congrArg (d5 ≫ ·) hs).trans
        ((comp_add _ _ _ d5 _ _).trans (congr_arg₂ (· + ·)
          ((mh_cs K d5 c1 k3).trans (congrArg (c1 • ·) c53))
          ((mh_cs K d5 c2 k4).trans (congrArg (c2 • ·) c54)))))
    have hlin : (c1 - 1) • k35 + c2 • k45 = 0 := by
      rw [sub_smul, one_smul, sub_add_eq_add_sub]; exact sub_eq_zero.mpr h1'.symm
    have h35ne : p35 ≠ p45 := fun h => by
      have := congrArg VPt.arrs h; simp [p35, p45, mBz] at this
    have hev : ∀ q : VPt bz8,
        (c1 - 1) * (mBs (K := K) p35).fn q + c2 * (mBs (K := K) p45).fn q = 0 := fun q => by
      have hq := congrArg (fun k : M5 ⟶ M3 => (k.hom (mPE K 5)).1.fn q) hlin
      change ((c1 - 1) • (k35.hom (mPE K 5)).1 + c2 • (k45.hom (mPE K 5)).1).fn q = 0 at hq
      have e35 : (k35.hom (mPE K 5)).1 = mBs p35 := hp_ev K p35 rfl rfl
      have e45 : (k45.hom (mPE K 5)).1 = mBs p45 := hp_ev K p45 rfl rfl
      rw [m_ad, m_sm, m_sm] at hq
      rwa [congrArg (fun z => z.fn q) e35, congrArg (fun z => z.fn q) e45] at hq
    have hc1 : c1 = 1 := sub_eq_zero.mp (by
      have h := hev p35
      rw [mb_f, if_pos rfl, mb_f, if_neg h35ne, mul_one, mul_zero, add_zero] at h; exact h)
    have hc2 : c2 = 0 := by
      have h := hev p45
      rw [mb_f, if_neg h35ne.symm, mb_f, if_pos rfl, mul_one, mul_zero, zero_add] at h; exact h
    have h0' : (0 : M4 ⟶ M2) = s' ≫ d2 := hg0.symm.trans hf0
    have hsd : s' ≫ d2 = k23 := by
      rw [hs, hc1, hc2, zero_smul, add_zero, one_smul]; exact c32
    exact hpo_n K p23 (rfl : p23.src = 2) (rfl : p23.dst = 4) (h0'.trans hsd).symm
  · let f1 : M5 ⟶ M3 := φ.f (-(1 : ℤ))
    let f0 : M4 ⟶ M2 := φ.f 0
    obtain ⟨a1, a2, hf1⟩ := mh_t2 K p35 p45 rfl rfl rfl rfl
      (fun h => by have := congrArg VPt.arrs h; simp [p35, p45, mBz] at this)
      (bz_t2 p35 p45 rfl rfl) f1
    obtain ⟨b1, b2, hf0⟩ := mh_t2 K p23 p24 rfl rfl rfl rfl
      (fun h => by have := congrArg VPt.arrs h; simp [p23, p24, mBz] at this)
      (bz_t2 p23 p24 rfl rfl) f0
    have hcm1 : a2 • k245 = b2 • k245 := by
      have hl : f1 ≫ d2 = a2 • k245 :=
        (congrArg (· ≫ d2) hf1).trans ((add_comp _ _ _ _ _ d2).trans
          ((congr_arg₂ (· + ·)
            ((mh_sc K a1 k35 d2).trans ((congrArg (a1 • ·) c352).trans (smul_zero a1)))
            ((mh_sc K a2 k45 d2).trans (congrArg (a2 • ·) c452))).trans (zero_add _)))
      have hr : d5 ≫ f0 = b2 • k245 :=
        (congrArg (d5 ≫ ·) hf0).trans ((comp_add _ _ _ d5 _ _).trans
          ((congr_arg₂ (· + ·)
            ((mh_cs K d5 b1 k23).trans ((congrArg (b1 • ·) c523).trans (smul_zero b1)))
            ((mh_cs K d5 b2 k24).trans (congrArg (b2 • ·) c524))).trans (zero_add _)))
      exact hl.symm.trans ((iH_cm K φ).trans hr)
    have hab : a2 = b2 := sub_eq_zero.mp
      (hpo_s K p245 (rfl : p245.src = 2) (rfl : p245.dst = 5)
        ((sub_smul a2 b2 k245).trans (sub_eq_zero.mpr hcm1)))
    subst hab
    let s : M4 ⟶ M3 := b1 • k3 + a2 • k4
    refine ⟨a1 - b1, (iH_z0 K _).mpr ⟨s, ?_, ?_⟩⟩
    · have hds : d5 ≫ s = b1 • k35 + a2 • k45 :=
        (comp_add _ _ _ d5 _ _).trans (congr_arg₂ (· + ·)
          ((mh_cs K d5 b1 k3).trans (congrArg (b1 • ·) c53))
          ((mh_cs K d5 a2 k4).trans (congrArg (a2 • ·) c54)))
      have hf1' : f1 = a1 • k35 + a2 • k45 := hf1
      have h1e : f1 - (a1 - b1) • k35 = b1 • k35 + a2 • k45 := by
        rw [hf1', add_comm (a1 • k35), add_sub_assoc, ← sub_smul, sub_sub_cancel, add_comm]
      exact hom_ext (LinearMap.ext fun x =>
        (congrArg (f1.hom x - ·) ((algebraMap_smul (MAlg K bz8) (a1 - b1) _).trans
          (congrArg (fun k : M5 ⟶ M3 => (a1 - b1) • k.hom x) hg1))).trans
          (congrArg (fun k : M5 ⟶ M3 => k.hom x) (h1e.trans hds.symm)))
    · have hsd : s ≫ d2 = b1 • k23 + a2 • k24 :=
        (add_comp _ _ _ _ _ d2).trans (congr_arg₂ (· + ·)
          ((mh_sc K b1 k3 d2).trans (congrArg (b1 • ·) c32))
          ((mh_sc K a2 k4 d2).trans (congrArg (a2 • ·) c42)))
      exact hom_ext (LinearMap.ext fun x =>
        (congrArg (f0.hom x - ·) ((algebraMap_smul (MAlg K bz8) (a1 - b1) _).trans
          ((congrArg (fun k : M4 ⟶ M2 => (a1 - b1) • k.hom x) hg0).trans (smul_zero
            (a1 - b1))))).trans
          ((sub_zero _).trans (congrArg (fun k : M4 ⟶ M2 => k.hom x) (hf0.trans hsd.symm))))

private lemma bz_h1 (K : Type u) [Field K] (i j : Fin 8) (h : lAdj 8 i j = true) :
    ∃ g : iCx K (bzU i) ⟶ iCx K (bzU j), ∀ f : (qFn (MAlg K bz8)).obj (iCx K (bzU i)) ⟶
          (qFn (MAlg K bz8)).obj (iCx K (bzU j)), ∃! c : K, f = c • (qFn (MAlg K bz8)).map g := by
  have he : j.1 + 1 = i.1 := beq_iff_eq.mp h
  have hzP := (pu_pf (MAlg K bz8)).2.2
  match j, i with
  | 0, 1 => exact nn_1d K (mBz 0 1 [0]) rfl rfl (bz_u1 (mBz 0 1 [0]) rfl)
  | 1, 2 =>
    exact nn_1d K (mBz 1 3 [1, 2]) rfl rfl (bz_u1 (mBz 1 3 [1, 2]) rfl)
  | 2, 3 =>
    let g1 : itX K (bzU 3) (-1) ⟶ itX K (bzU 2) (-1) := hpo K (vId 3) rfl rfl
    let g := mkIH K (bzU 3) (bzU 2) g1 0 (hzP.eq_of_tgt _ _)
    refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
    · obtain ⟨s, hf1, _⟩ := (iH_z0 K g).mp hz
      have hs0 : (s : of _ (mPj K bz8 2) ⟶ of _ (mPj K bz8 3)) = 0 :=
        mh_z0 K (bz_np 3 2 rfl) s
      have hds : iD0 K (bzU 3) ≫ s = 0 :=
        (congrArg (iD0 K (bzU 3) ≫ ·) hs0).trans comp_zero
      have hg : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
      rw [hds, hg] at hf1; exact hpo_n K (vId 3) rfl rfl hf1
    · let f1 : of _ (mPj K bz8 3) ⟶ of _ (mPj K bz8 3) := φ.f (-(1 : ℤ))
      obtain ⟨c, hc⟩ := mh_u1 K (vId 3) rfl rfl (vp_id 3) f1
      refine ⟨c, (iH_z0 K _).mpr ⟨0, ?_, hzP.eq_of_tgt _ _⟩⟩
      have hg : g.f (-(1 : ℤ)) = g1 := mIH1 K _ _ _
      refine Eq.trans ?_ (comp_zero :
        iD0 K (bzU 3) ≫ (0 : itX K (bzU 3) 0 ⟶ itX K (bzU 2) (-1)) = 0).symm
      exact hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
        exact (congrArg (fun k => k.hom x) (hc.trans (congrArg (c • ·) hg.symm))).trans
          (algebraMap_smul (MAlg K bz8) c _).symm))
  | 3, 4 => exact bz_43 K
  | 4, 5 =>
    let g0 : itX K (bzU 5) 0 ⟶ itX K (bzU 4) 0 := hpo K (vId 4) rfl rfl
    let g := mkIH K (bzU 5) (bzU 4) 0 g0 (hzP.eq_of_src _ _)
    refine ⟨g, ih_1d K g (fun hz => ?_) (fun φ => ?_)⟩
    · obtain ⟨s, _, hf0⟩ := (iH_z0 K g).mp hz
      have hs0 : (s : of _ (mPj K bz8 4) ⟶ of _ (mPj K bz8 5)) = 0 :=
        mh_z0 K (bz_np 5 4 rfl) s
      have hsd : s ≫ iD0 K (bzU 4) = 0 :=
        (congrArg (· ≫ iD0 K (bzU 4)) hs0).trans zero_comp
      have hg : g.f 0 = g0 := mIH0 K _ _ _
      rw [hsd, hg] at hf0; exact hpo_n K (vId 4) rfl rfl hf0
    · let f0 : of _ (mPj K bz8 4) ⟶ of _ (mPj K bz8 4) := φ.f 0
      obtain ⟨c, hc⟩ := mh_u1 K (vId 4) rfl rfl (vp_id 4) f0
      refine ⟨c, (iH_z0 K _).mpr ⟨0, hzP.eq_of_src _ _, ?_⟩⟩
      have hg : g.f 0 = g0 := mIH0 K _ _ _
      refine Eq.trans ?_ (zero_comp :
        (0 : itX K (bzU 5) 0 ⟶ itX K (bzU 4) (-1)) ≫ iD0 K (bzU 4) = 0).symm
      exact hom_ext (LinearMap.ext fun x => sub_eq_zero.mpr (by
        exact (congrArg (fun k => k.hom x) (hc.trans (congrArg (c • ·) hg.symm))).trans
          (algebraMap_smul (MAlg K bz8) c _).symm))
  | 5, 6 =>
    exact pp_1d K (mBz 4 6 [5, 6]) rfl rfl (bz_u1 (mBz 4 6 [5, 6]) rfl)
  | 6, 7 => exact pp_1d K (mBz 6 7 [7]) rfl rfl (bz_u1 (mBz 6 7 [7]) rfl)
  | 7, i' => have hi' : i'.1 < 8 := i'.2; have he' : 7 + 1 = i'.1 := he; omega

private lemma bz_h0 (K : Type u) [Field K] (i j : Fin 8) (hne : i ≠ j) (h : lAdj 8 i j = false)
    (f : (qFn (MAlg K bz8)).obj (iCx K (bzU i)) ⟶
      (qFn (MAlg K bz8)).obj (iCx K (bzU j))) : f = 0 := by
  have hzP := (pu_pf (MAlg K bz8)).2.2
  have hnj : j.1 + 1 ≠ i.1 := fun hc => by
    have : lAdj 8 i j = true := beq_iff_eq.mpr hc; rw [h] at this; cases this
  by_cases hp : (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 1) ∨ (i = 4 ∧ j = 2) ∨
      (i = 5 ∧ j = 3) ∨ (i = 6 ∧ j = 3) ∨ (i = 6 ∧ j = 4) ∨
      (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5)
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact an_sf K 2 1 (fun vp hs hd => bz_e vp (by rw [hs]; simp) hd) f
    · exact an_sf K 5 1 (fun vp hs hd => bz_e1 vp (by rw [hs]; simp) hd) f
    · exact an_sf K 5 3 (fun vp hs hd => bz_e1 vp (by rw [hs]; simp) hd) f
    · exact pa_pf K 4 2 (fun vp hs hd => bz_s2 vp hs (by rw [hd]; simp)) f
    · exact pa_pf K 6 2 (fun vp hs hd => bz_s2 vp hs (by rw [hd]; simp)) f
    · exact pa_pf K 6 5 (fun vp hs hd => bz_s4 vp hs (by rw [hd]; simp)) f
    · refine ih_np K (fun φ => ?_) (fun _ => hzP.eq_of_src _ _) f
      let f1 : of _ (mPj K bz8 3) ⟶ of _ (mPj K bz8 3) := φ.f (-(1 : ℤ))
      let M2 := of (MAlg K bz8) (mPj K bz8 2)
      let M3 := of (MAlg K bz8) (mPj K bz8 3)
      let d2 : M3 ⟶ M2 := hpo K (vAr 2) rfl rfl
      obtain ⟨c, hc⟩ := mh_u1 K (vId 3) rfl rfl (vp_id 3) f1
      have hc' : (f1 : M3 ⟶ M3) = c • 𝟙 M3 := hc.trans (congrArg (c • ·) (hp_id K 3))
      have hcm : (f1 : M3 ⟶ M3) ≫ d2 = 0 := (iH_cm K φ).trans zero_comp
      have hcd : c • d2 = 0 := ((congrArg (c • ·) (id_comp d2)).symm.trans
        (mh_sc K c (𝟙 M3) d2).symm).trans ((congrArg (· ≫ d2) hc'.symm).trans hcm)
      have hc0 : c = 0 := by
        have h0 := congrArg (fun k : M3 ⟶ M2 => (k.hom (mPE K 3)).1.fn (vAr 2)) hcd
        change c * (d2.hom (mPE K 3)).1.fn (vAr 2) = 0 at h0
        have he : (d2.hom (mPE K 3)).1 = mBs (vAr 2) := hp_ev K (vAr 2) rfl rfl
        rw [congrArg (fun z => z.fn (vAr 2)) he, mb_f, if_pos rfl, mul_one] at h0; exact h0
      have hc0' : (f1 : M3 ⟶ M3) = 0 := by rw [hc', hc0, zero_smul]
      exact hc0'
    · refine ih_np K (fun _ => hzP.eq_of_tgt _ _) (fun φ => ?_) f
      let M4 := of (MAlg K bz8) (mPj K bz8 4)
      let M5 := of (MAlg K bz8) (mPj K bz8 5)
      let f0 : M4 ⟶ M4 := φ.f 0
      let d5 : M5 ⟶ M4 := hpo K (vAr 5) rfl rfl
      obtain ⟨c, hc⟩ := mh_u1 K (vId 4) rfl rfl (vp_id 4) f0
      have hc' : f0 = c • 𝟙 M4 := hc.trans (congrArg (c • ·) (hp_id K 4))
      have hcm : d5 ≫ f0 = 0 := (iH_cm K φ).symm.trans comp_zero
      have hcd : c • d5 = 0 := ((congrArg (c • ·) (comp_id d5)).symm.trans
        (mh_cs K d5 c (𝟙 M4)).symm).trans ((congrArg (d5 ≫ ·) hc'.symm).trans hcm)
      have hc0 : c = 0 := by
        have h0 := congrArg (fun k : M5 ⟶ M4 => (k.hom (mPE K 5)).1.fn (vAr 5)) hcd
        change c * (d5.hom (mPE K 5)).1.fn (vAr 5) = 0 at h0
        have he : (d5.hom (mPE K 5)).1 = mBs (vAr 5) := hp_ev K (vAr 5) rfl rfl
        rw [congrArg (fun z => z.fn (vAr 5)) he, mb_f, if_pos rfl, mul_one] at h0; exact h0
      have hc0' : f0 = 0 := by rw [hc', hc0, zero_smul]
      exact hc0'
  · match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => exact (hne rfl).elim
    | 1, 0 | 2, 1 | 3, 2 | 4, 3 | 5, 4 | 6, 5 | 7, 6 => exact (hnj rfl).elim
    | 3, 1 | 4, 1 | 4, 2 | 5, 3 | 6, 3 | 6, 4 | 2, 3 | 4, 5 => simp at hp
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
    | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
    | 2, 0 | 2, 4 | 2, 5 | 2, 6 | 2, 7
    | 3, 0 | 3, 4 | 3, 5 | 3, 6 | 3, 7
    | 4, 0 | 4, 6 | 4, 7
    | 5, 0 | 5, 1 | 5, 2 | 5, 6 | 5, 7
    | 6, 0 | 6, 1 | 6, 2 | 6, 7
    | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 =>
      exact ih_np K
        (fun φ => by
          first
          | exact hzP.eq_of_src _ _
          | exact hzP.eq_of_tgt _ _
          | exact mh_z0 K (bz_np _ _ rfl) (φ.f (-(1 : ℤ))))
        (fun φ => by
          first
          | exact hzP.eq_of_src _ _
          | exact hzP.eq_of_tgt _ _
          | exact mh_z0 K (bz_np _ _ rfl) (φ.f 0)) f

private def bzC : ACor.{u} 7 where
  S := bz8
  wf := bz_w
  U := bzU
  noShift := bz_ns
  thick := bz_t
  hom1 K _ := bz_h1 K
  hom0 K _ := bz_h0 K

private def bzL : LArm.{u} 7 :=
  { bzC with
    lsink := (7 : Fin 8)
    last_eq := rfl
    hom_sink := fun i hi =>
      ⟨fun v hv q hs hd => by
        have hlt : v.1 < 7 := by
          match i with
          | 0 | 1 | 2 | 3 | 4 => cases hv
          | 5 => cases hv; exact le_of_ble_eq_true rfl
          | 6 => cases hv; exact le_of_ble_eq_true rfl
          | 7 => change 7 < 7 at hi; omega
        have h1 : q.src.1 + q.arrs.length ≤ q.dst.1 := ch_rk q.chain
        rw [hs, hd] at h1; change 7 + q.arrs.length ≤ v.1 at h1; omega,
       fun a _ q hs hd => by
        exfalso; have h1 : q.src.1 + q.arrs.length ≤ q.dst.1 := ch_rk q.chain
        have h2 : (bz8.src a).1 < (bz8.dst a).1 := bz8.rk_lt a
        have h3 : (bz8.dst a).1 < 8 := (bz8.dst a).2
        rw [hs, hd] at h1; change 7 + q.arrs.length ≤ (bz8.src a).1 at h1; omega⟩ }

private def bzR : RArm.{u} 7 :=
  { bzC with
    rsrc := (0 : Fin 8)
    first_eq := rfl
    hom_src := fun j hj =>
      ⟨fun v hv t hs hd => by
        have hvp : 0 < v.1 := by
          match j with
          | 0 => change 0 < 0 at hj; omega
          | 1 => cases hv; exact Nat.zero_lt_one
          | 2 => cases hv; exact zero_lt_succ 2
          | 3 | 4 | 5 | 6 | 7 => cases hv
        have h1 : t.src.1 + t.arrs.length ≤ t.dst.1 := ch_rk t.chain
        rw [hs, hd] at h1; change v.1 + t.arrs.length ≤ 0 at h1; omega,
       fun a _ t hs hd => by
        exfalso; have h1 : t.src.1 + t.arrs.length ≤ t.dst.1 := ch_rk t.chain
        have h2 : (bz8.src a).1 < (bz8.dst a).1 := bz8.rk_lt a
        rw [hs, hd] at h1; change (bz8.dst a).1 + t.arrs.length ≤ 0 at h1; omega⟩ }

private lemma bz_si {lo hi : ℕ} (hhi2 : hi ≤ 7) (k : ℕ) (hk : k < hi + 1 - lo) :
    lo + k < 8 := by omega

private lemma bz_s7 {lo hi r : ℕ} (hhi2 : hi ≤ 7)
    (hr : r < 1 + (if lo = 0 then 1 else 0) + (if hi = 7 then 1 else 0))
    (h0 : ¬ r = 0) (h1 : ¬ (r = 1 ∧ lo = 0)) : hi = 7 := by
  by_cases hl : lo = 0 <;> by_cases hh : hi = 7 <;> simp only [hl, hh, ↓reduceIte] at hr <;> omega

private def bzSl (lo hi : ℕ) (hlo : lo ≤ 2) (hhi1 : 5 ≤ hi) (hhi2 : hi ≤ 7) : MSpc where
  nV := hi + 1 - lo
  nA := hi + 1 - lo
  src a := ⟨(bz8.src ⟨lo + a.1, bz_si hhi2 a.1 a.2⟩).1 - lo, by
    have ha : a.1 < hi + 1 - lo := a.2
    dsimp only [bz8]; split_ifs with h <;> dsimp only at h ⊢ <;> omega⟩
  dst a := ⟨(bz8.dst ⟨lo + a.1, bz_si hhi2 a.1 a.2⟩).1 - lo, by
    have ha : a.1 < hi + 1 - lo := a.2
    dsimp only [bz8]; split_ifs with h <;> dsimp only at h ⊢ <;> omega⟩
  rk v := v.1
  rk_lt a := by
    have ha : a.1 < hi + 1 - lo := a.2
    let b : Fin 8 := ⟨lo + a.1, bz_si hhi2 a.1 ha⟩
    have hlt : (bz8.src b).1 < (bz8.dst b).1 := bz8.rk_lt b
    have hge : lo ≤ (bz8.src b).1 := by
      dsimp only [bz8, b]; split_ifs with h <;> dsimp only at h ⊢ <;> omega
    change (bz8.src b).1 - lo < (bz8.dst b).1 - lo; omega
  bound := hi - lo
  rk_le v := by have hv : v.1 < hi + 1 - lo := v.2; omega
  nR := 1 + (if lo = 0 then 1 else 0) + (if hi = 7 then 1 else 0)
  relHead r :=
    if h0 : r.1 = 0 then ⟨2 - lo, by omega⟩
    else if h1 : r.1 = 1 ∧ lo = 0 then ⟨0, by omega⟩
    else ⟨6 - lo, by have := bz_s7 hhi2 r.2 h0 h1; omega⟩
  relTail r :=
    if h0 : r.1 = 0 then [⟨3 - lo, by omega⟩, ⟨5 - lo, by omega⟩]
    else if h1 : r.1 = 1 ∧ lo = 0 then [⟨1, by omega⟩]
    else [⟨7 - lo, by have := bz_s7 hhi2 r.2 h0 h1; omega⟩]
  relTail_ne r := by
    by_cases h0 : r.1 = 0
    · rw [dif_pos h0]; exact cons_ne_nil _ _
    · rw [dif_neg h0]; by_cases h1 : r.1 = 1 ∧ lo = 0
      · rw [dif_pos h1]; exact cons_ne_nil _ _
      · rw [dif_neg h1]; exact cons_ne_nil _ _
  relDst r :=
    if h0 : r.1 = 0 then ⟨5 - lo, by omega⟩
    else if h1 : r.1 = 1 ∧ lo = 0 then ⟨2, by omega⟩
    else ⟨7 - lo, by have := bz_s7 hhi2 r.2 h0 h1; omega⟩
  rel_disj r1 r2 a hm1 hm2 := by
    have hr1 := r1.2; have hr2 := r2.2
    have hval : ∀ (r : Fin (1 + (if lo = 0 then 1 else 0) + (if hi = 7 then 1 else 0)))
        (b : Fin (hi + 1 - lo)),
        b ∈ (if h0 : r.1 = 0 then (⟨2 - lo, by omega⟩ : Fin (hi + 1 - lo))
          else if h1 : r.1 = 1 ∧ lo = 0 then ⟨0, by omega⟩
          else ⟨6 - lo, by have := bz_s7 hhi2 r.2 h0 h1; omega⟩) ::
          (if h0 : r.1 = 0 then [(⟨3 - lo, by omega⟩ : Fin (hi + 1 - lo)), ⟨5 - lo, by omega⟩]
          else if h1 : r.1 = 1 ∧ lo = 0 then [⟨1, by omega⟩]
          else [⟨7 - lo, by have := bz_s7 hhi2 r.2 h0 h1; omega⟩]) →
        (r.1 = 0 ∧ (lo + b.1 = 2 ∨ lo + b.1 = 3 ∨ lo + b.1 = 5)) ∨
        (r.1 = 1 ∧ lo = 0 ∧ (lo + b.1 = 0 ∨ lo + b.1 = 1)) ∨
        (¬ r.1 = 0 ∧ ¬ (r.1 = 1 ∧ lo = 0) ∧ (lo + b.1 = 6 ∨ lo + b.1 = 7)) := by
      intro r b hm
      by_cases h0 : r.1 = 0
      · simp only [dif_pos h0, mem_cons, not_mem_nil, or_false] at hm
        left; refine ⟨h0, ?_⟩; rcases hm with rfl | rfl | rfl <;> dsimp only <;> omega
      · by_cases h1 : r.1 = 1 ∧ lo = 0
        · simp only [dif_neg h0, dif_pos h1, mem_cons, not_mem_nil, or_false] at hm
          right; left; refine ⟨h1.1, h1.2, ?_⟩; rcases hm with rfl | rfl <;> dsimp only <;> omega
        · have := bz_s7 hhi2 r.2 h0 h1
          simp only [dif_neg h0, dif_neg h1, mem_cons, not_mem_nil, or_false] at hm
          right; right; refine ⟨h0, h1, ?_⟩; rcases hm with rfl | rfl <;> dsimp only <;> omega
    have hsm0 : ∀ r1' r2' : Fin (1 + (if lo = 0 then 1 else 0) + (if hi = 7 then 1 else 0)),
        ¬ r1'.1 = 0 → ¬ (r1'.1 = 1 ∧ lo = 0) → ¬ r2'.1 = 0 → ¬ (r2'.1 = 1 ∧ lo = 0) →
        r1' = r2' := fun r1' r2' a0 a1 b0 b1 => Fin.ext (by
      have c1 := r1'.2; have c2 := r2'.2
      have hh := bz_s7 hhi2 c1 a0 a1
      by_cases hl : lo = 0 <;> simp only [hl, hh, ↓reduceIte] at c1 c2 <;> omega)
    rcases hval r1 a hm1 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨a0, a1, _⟩ <;>
      rcases hval r2 a hm2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨b0, b1, _⟩ <;>
      first | exact Fin.ext (by omega) | exact hsm0 r1 r2 a0 a1 b0 b1

private lemma bzSlw (lo hi : ℕ) (hlo : lo ≤ 2) (hhi1 : 5 ≤ hi) (hhi2 : hi ≤ 7) :
    MSWF (bzSl lo hi hlo hhi1 hhi2) := by
  let T := bzSl lo hi hlo hhi1 hhi2
  have hsd : ∀ (a b : ℕ) (ha : a < hi + 1 - lo) (hb : b < hi + 1 - lo),
      (if lo + a ≤ 3 then lo + a else lo + a - 1) - lo =
        (if lo + b ≤ 3 then lo + b + 1 else lo + b) - lo →
      T.src ⟨a, ha⟩ = T.dst ⟨b, hb⟩ := fun a b ha hb h => Fin.ext (by
    change (bz8.src ⟨lo + a, bz_si hhi2 a ha⟩).1 - lo =
      (bz8.dst ⟨lo + b, bz_si hhi2 b hb⟩).1 - lo
    dsimp only [bz8]
    by_cases ca : lo + a ≤ 3 <;> by_cases cb : lo + b ≤ 3 <;>
      simp only [ca, cb, ↓reduceIte, ↓reduceDIte] at h ⊢ <;> exact h)
  have hdd : ∀ (a c : ℕ) (ha : a < hi + 1 - lo) (hc : c < hi + 1 - lo),
      (bz8.dst ⟨lo + a, bz_si hhi2 a ha⟩).1 - lo = c →
      T.dst ⟨a, ha⟩ = ⟨c, hc⟩ := fun _ _ _ _ h => Fin.ext h
  refine ⟨fun r => ?_⟩
  by_cases h0 : r.1 = 0
  · have hh : T.relHead r = ⟨2 - lo, by change 2 - lo < hi + 1 - lo; omega⟩ := dif_pos h0
    have ht : T.relTail r = [⟨3 - lo, by change 3 - lo < hi + 1 - lo; omega⟩,
        ⟨5 - lo, by change 5 - lo < hi + 1 - lo; omega⟩] := dif_pos h0
    have hd : T.relDst r = ⟨5 - lo, by change 5 - lo < hi + 1 - lo; omega⟩ := dif_pos h0
    rw [hh, ht, hd]
    exact ⟨hsd _ _ _ _ (by split_ifs <;> omega), hsd _ _ _ _ (by split_ifs <;> omega),
      hdd _ _ _ _ (by dsimp only [bz8]; split_ifs with a <;> dsimp only at a ⊢ <;> omega)⟩
  · by_cases h1 : r.1 = 1 ∧ lo = 0
    · have := h1.2
      have hh : T.relHead r = ⟨0, by change 0 < hi + 1 - lo; omega⟩ :=
        (dif_neg h0).trans (dif_pos h1)
      have ht : T.relTail r = [⟨1, by change 1 < hi + 1 - lo; omega⟩] :=
        (dif_neg h0).trans (dif_pos h1)
      have hd : T.relDst r = ⟨2, by change 2 < hi + 1 - lo; omega⟩ :=
        (dif_neg h0).trans (dif_pos h1)
      rw [hh, ht, hd]
      exact ⟨hsd _ _ _ _ (by split_ifs <;> omega),
        hdd _ _ _ _ (by dsimp only [bz8]; split_ifs with a <;> dsimp only at a ⊢ <;> omega)⟩
    · have hhi7 : hi = 7 := bz_s7 hhi2 r.2 h0 h1
      have hh : T.relHead r = ⟨6 - lo, by change 6 - lo < hi + 1 - lo; omega⟩ :=
        (dif_neg h0).trans (dif_neg h1)
      have ht : T.relTail r = [⟨7 - lo, by change 7 - lo < hi + 1 - lo; omega⟩] :=
        (dif_neg h0).trans (dif_neg h1)
      have hd : T.relDst r = ⟨7 - lo, by change 7 - lo < hi + 1 - lo; omega⟩ :=
        (dif_neg h0).trans (dif_neg h1)
      rw [hh, ht, hd]
      exact ⟨hsd _ _ _ _ (by split_ifs <;> omega),
        hdd _ _ _ _ (by dsimp only [bz8]; split_ifs with a <;> dsimp only at a ⊢ <;> omega)⟩

private def bzSE (lo hi : ℕ) (hlo : lo ≤ 2) (hhi1 : 5 ≤ hi) (hhi2 : hi ≤ 7) :
    SEmb (bzSl lo hi hlo hhi1 hhi2) bz8 := by
  let T := bzSl lo hi hlo hhi1 hhi2
  let fX : Fin (hi + 1 - lo) → Fin 8 := fun x => ⟨lo + x.1, bz_si hhi2 x.1 x.2⟩
  have hfX : Function.Injective fX := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hms : ∀ a : Fin T.nA, bz8.src (fX a) = fX (T.src a) := fun a =>
    Fin.ext (by
      have ha : a.1 < hi + 1 - lo := a.2
      change (bz8.src (fX a)).1 = lo + ((bz8.src (fX a)).1 - lo)
      dsimp only [fX, bz8]; split_ifs with h <;> dsimp only at h ⊢ <;> omega)
  have hmd : ∀ a : Fin T.nA, bz8.dst (fX a) = fX (T.dst a) := fun a =>
    Fin.ext (by
      have ha : a.1 < hi + 1 - lo := a.2
      change (bz8.dst (fX a)).1 = lo + ((bz8.dst (fX a)).1 - lo)
      dsimp only [fX, bz8]; split_ifs with h <;> dsimp only at h ⊢ <;> omega)
  have hval : ∀ l : List (Fin T.nA), isVl bz8 (l.map fX) ↔ isVl T l := fun l => by
    refine ⟨fun hv r hi' => ?_, fun hv r hi' => ?_⟩
    · by_cases h0 : r.1 = 0
      · have hm : (mRl T r).map fX = mRl bz8 1 := by
          dsimp only [mRl, T, bzSl]; rw [dif_pos h0, dif_pos h0]
          simp only [List.map_cons, List.map_nil]
          exact congr_arg₂ List.cons (Fin.ext (by change lo + (2 - lo) = 2; omega))
            (congr_arg₂ List.cons (Fin.ext (by change lo + (3 - lo) = 3; omega))
              (congr_arg₂ List.cons (Fin.ext (by change lo + (5 - lo) = 5; omega)) rfl))
        exact hv 1 (hm ▸ (inf_m hfX _ _).mpr hi')
      · by_cases h1 : r.1 = 1 ∧ lo = 0
        · have hm : (mRl T r).map fX = mRl bz8 0 := by
            have := h1.2; dsimp only [mRl, T, bzSl]
            rw [dif_neg h0, dif_pos h1, dif_neg h0, dif_pos h1]
            simp only [List.map_cons, List.map_nil]
            exact congr_arg₂ List.cons (Fin.ext (by change lo + 0 = 0; omega))
              (congr_arg₂ List.cons (Fin.ext (by change lo + 1 = 1; omega)) rfl)
          exact hv 0 (hm ▸ (inf_m hfX _ _).mpr hi')
        · have hhi7 : hi = 7 := bz_s7 hhi2 r.2 h0 h1
          have hm : (mRl T r).map fX = mRl bz8 2 := by
            dsimp only [mRl, T, bzSl]; rw [dif_neg h0, dif_neg h1, dif_neg h0, dif_neg h1]
            simp only [List.map_cons, List.map_nil]
            exact congr_arg₂ List.cons (Fin.ext (by change lo + (6 - lo) = 6; omega))
              (congr_arg₂ List.cons (Fin.ext (by change lo + (7 - lo) = 7; omega)) rfl)
          exact hv 2 (hm ▸ (inf_m hfX _ _).mpr hi')
    · by_cases hr0 : r.1 = 0
      · have hre : r = 0 := Fin.ext hr0; subst hre
        by_cases hlo0 : lo = 0
        · let rT : Fin T.nR := ⟨1, by
            change 1 < 1 + (if lo = 0 then 1 else 0) + (if hi = 7 then 1 else 0)
            rw [if_pos hlo0]; omega⟩
          have hm : (mRl T rT).map fX = mRl bz8 0 := by
            dsimp only [mRl, T, bzSl]; rw [dif_neg Nat.one_ne_zero, dif_pos ⟨rfl, hlo0⟩,
              dif_neg Nat.one_ne_zero, dif_pos ⟨rfl, hlo0⟩]
            simp only [List.map_cons, List.map_nil]
            exact congr_arg₂ List.cons (Fin.ext (by change lo + 0 = 0; omega))
              (congr_arg₂ List.cons (Fin.ext (by change lo + 1 = 1; omega)) rfl)
          exact hv rT ((inf_m hfX _ _).mp (hm.symm ▸ hi'))
        · have h0m : (0 : Fin 8) ∈ l.map fX := hi'.subset (by change (0 : Fin 8) ∈ [0, 1]; simp)
          obtain ⟨a, _, ha⟩ := mem_map.mp h0m
          have h1 : lo + a.1 = 0 := congrArg Fin.val ha; omega
      · by_cases hr1 : r.1 = 1
        · have hre : r = 1 := Fin.ext hr1; subst hre
          let rT : Fin T.nR := ⟨0, by
            change 0 < 1 + (if lo = 0 then 1 else 0) + (if hi = 7 then 1 else 0); omega⟩
          have hm : (mRl T rT).map fX = mRl bz8 1 := by
            dsimp only [mRl, T, bzSl]; rw [dif_pos rfl, dif_pos rfl]
            simp only [List.map_cons, List.map_nil]
            exact congr_arg₂ List.cons (Fin.ext (by change lo + (2 - lo) = 2; omega))
              (congr_arg₂ List.cons (Fin.ext (by change lo + (3 - lo) = 3; omega))
                (congr_arg₂ List.cons (Fin.ext (by change lo + (5 - lo) = 5; omega)) rfl))
          exact hv rT ((inf_m hfX _ _).mp (hm.symm ▸ hi'))
        · have hre : r = 2 := Fin.ext (by have hr' : r.1 < 3 := r.2; change r.1 = 2; omega)
          subst hre
          by_cases hhi7 : hi = 7
          · let rT : Fin T.nR := ⟨1 + (if lo = 0 then 1 else 0), by
              change 1 + (if lo = 0 then 1 else 0) <
                1 + (if lo = 0 then 1 else 0) + (if hi = 7 then 1 else 0)
              rw [if_pos hhi7]; omega⟩
            have hm : (mRl T rT).map fX = mRl bz8 2 := by
              have hn0 : rT.1 ≠ 0 := by dsimp only [rT]; omega
              have hn1 : ¬ (rT.1 = 1 ∧ lo = 0) := fun ⟨h1', h2'⟩ => by
                dsimp only [rT] at h1'; rw [if_pos h2'] at h1'; omega
              dsimp only [mRl, T, bzSl]; rw [dif_neg hn0, dif_neg hn1, dif_neg hn0, dif_neg hn1]
              simp only [List.map_cons, List.map_nil]
              exact congr_arg₂ List.cons (Fin.ext (by change lo + (6 - lo) = 6; omega))
                (congr_arg₂ List.cons (Fin.ext (by change lo + (7 - lo) = 7; omega)) rfl)
            exact hv rT ((inf_m hfX _ _).mp (hm.symm ▸ hi'))
          · have h7m : (7 : Fin 8) ∈ l.map fX :=
              hi'.subset (by change (7 : Fin 8) ∈ [(6 : Fin 8), 7]; simp)
            obtain ⟨a, _, ha⟩ := mem_map.mp h7m
            have h1 : lo + a.1 = 7 := congrArg Fin.val ha
            have h2 : a.1 < hi + 1 - lo := a.2; omega
  refine ⟨fX, hfX, fX, hfX, hms, hmd, hval, fun vp u v hu hv => ?_⟩
  have hmem_rng : ∀ b ∈ vp.arrs, lo ≤ b.1 ∧ b.1 ≤ hi := fun b hb => by
    obtain ⟨h1, h2⟩ := is_mr vp.chain hb
    have h1' : vp.src.1 ≤ (bz8.src b).1 := h1
    have h2' : (bz8.dst b).1 ≤ vp.dst.1 := h2
    rw [hu] at h1'; rw [hv] at h2'; change lo + u.1 ≤ (bz8.src b).1 at h1'
    change (bz8.dst b).1 ≤ lo + v.1 at h2'
    have hv' : v.1 < hi + 1 - lo := v.2; have hb' : b.1 < 8 := b.2
    dsimp only [bz8] at h1' h2'; split_ifs at h1' h2' <;> dsimp only at h1' h2' <;> omega
  have hcl : ∀ (l : List (Fin 8)) (x y : Fin (hi + 1 - lo)),
      (∀ b ∈ l, lo ≤ b.1 ∧ b.1 ≤ hi) → isCh bz8 (fX x) l (fX y) →
      ∃ q : List (Fin (hi + 1 - lo)), l = q.map fX ∧ isCh T x q y := by
    intro l; induction l with
    | nil => intro x y _ hc; exact ⟨[], rfl, hfX hc⟩
    | cons b t ih =>
      intro x y hr ⟨hb, ht⟩
      have hb' := hr b (mem_cons_self ..)
      let a : Fin (hi + 1 - lo) := ⟨b.1 - lo, by omega⟩
      have hba : fX a = b := Fin.ext (by change lo + (b.1 - lo) = b.1; omega)
      rw [← hba] at hb ht
      obtain ⟨q, hq, hcq⟩ := ih (T.dst a) y (fun c hc => hr c (List.mem_cons_of_mem _ hc))
        ((hmd a) ▸ ht)
      exact ⟨a :: q, by rw [List.map_cons, hba, hq], ⟨hfX ((hms a).symm.trans hb), hcq⟩⟩
  obtain ⟨q, hq, hcq⟩ := hcl vp.arrs u v hmem_rng (hu ▸ hv ▸ vp.chain)
  exact ⟨⟨u, v, q, hcq, (hval q).mp (hq ▸ vp.valid)⟩, rfl, rfl, hq⟩

private abbrev bzSU (lo hi m : ℕ) (hlo : lo ≤ 2) (hhi1 : 5 ≤ hi) (hhi2 : hi ≤ 7)
    (_ : hi = lo + m) (i : Fin (m + 1)) : SIt (bzSl lo hi hlo hhi1 hhi2) :=
  let k := lo + i.1
  if hk0 : k = 0 then .neg ⟨0, by change 0 < hi + 1 - lo; omega⟩
  else if hk1 : k = 1 then .neg ⟨1 - lo, by change 1 - lo < hi + 1 - lo; omega⟩
  else if hk2 : k = 2 then .neg ⟨3 - lo, by change 3 - lo < hi + 1 - lo; omega⟩
  else if hk3 : k = 3 then .arr ⟨2 - lo, by change 2 - lo < hi + 1 - lo; omega⟩
  else if hk4 : k = 4 then .arr ⟨5 - lo, by change 5 - lo < hi + 1 - lo; omega⟩
  else if hk5 : k = 5 then .pos ⟨4 - lo, by change 4 - lo < hi + 1 - lo; omega⟩
  else if hk6 : k = 6 then .pos ⟨6 - lo, by change 6 - lo < hi + 1 - lo; omega⟩
  else .pos ⟨7 - lo, by
    change 7 - lo < hi + 1 - lo
    have : 7 ≤ hi := by have := i.2; omega
    omega⟩

private lemma bzSUe (lo hi m : ℕ) (hlo : lo ≤ 2) (hhi1 : 5 ≤ hi) (hhi2 : hi ≤ 7)
    (hm : hi = lo + m) (i : Fin (m + 1)) :
    eIt (bzSE lo hi hlo hhi1 hhi2) (bzSU lo hi m hlo hhi1 hhi2 hm i) =
      bzU ⟨lo + i.1, by have := i.2; omega⟩ := by
  have hi' := i.2
  have hcast : ∀ (v : ℕ) (hv : lo ≤ v) (hv2 : v < hi + 1), eIt (bzSE lo hi hlo hhi1 hhi2)
          (.neg ⟨v - lo, by change v - lo < hi + 1 - lo; omega⟩) =
        .neg ⟨v, by change v < 8; omega⟩ ∧
      eIt (bzSE lo hi hlo hhi1 hhi2)
          (.pos ⟨v - lo, by change v - lo < hi + 1 - lo; omega⟩) =
        .pos ⟨v, by change v < 8; omega⟩ ∧
      eIt (bzSE lo hi hlo hhi1 hhi2)
          (.arr ⟨v - lo, by change v - lo < hi + 1 - lo; omega⟩) =
        .arr ⟨v, by change v < 8; omega⟩ :=
    fun v _ _ =>
      ⟨congrArg SIt.neg (Fin.ext (by change lo + (v - lo) = v; omega)),
       congrArg SIt.pos (Fin.ext (by change lo + (v - lo) = v; omega)),
       congrArg SIt.arr (Fin.ext (by change lo + (v - lo) = v; omega))⟩
  dsimp only [bzSU]
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · have : (⟨lo + i.1, by omega⟩ : Fin 8) = 0 := Fin.ext h0
    rw [this]; exact congrArg SIt.neg (Fin.ext (by change lo + 0 = 0; omega))
  · have : (⟨lo + i.1, by omega⟩ : Fin 8) = 1 := Fin.ext h1
    rw [this]; exact (hcast 1 (by omega) (by omega)).1
  · have : (⟨lo + i.1, by omega⟩ : Fin 8) = 2 := Fin.ext h2
    rw [this]; exact (hcast 3 (by omega) (by omega)).1
  · have : (⟨lo + i.1, by omega⟩ : Fin 8) = 3 := Fin.ext h3
    rw [this]; exact (hcast 2 (by omega) (by omega)).2.2
  · have : (⟨lo + i.1, by omega⟩ : Fin 8) = 4 := Fin.ext h4
    rw [this]; exact (hcast 5 (by omega) (by omega)).2.2
  · have : (⟨lo + i.1, by omega⟩ : Fin 8) = 5 := Fin.ext h5
    rw [this]; exact (hcast 4 (by omega) (by omega)).2.1
  · have : (⟨lo + i.1, by omega⟩ : Fin 8) = 6 := Fin.ext h6
    rw [this]; exact (hcast 6 (by omega) (by omega)).2.1
  · have h7 : lo + i.1 = 7 := by omega
    have : (⟨lo + i.1, by omega⟩ : Fin 8) = 7 := Fin.ext h7
    rw [this]; exact (hcast 7 (by omega) (by omega)).2.1

private lemma em_ni {T S : MSpc} (E : SEmb T S) {it1 it2 : SIt T}
    (h : nSh1 S (eIt E it1) (eIt E it2)) : nSh1 T it1 it2 := by
  have hpre : ∀ {a : Fin T.nA} {l : List (Fin T.nA)}, [E.fA a] <+: l.map E.fA → [a] <+: l := by
    rintro a (_ | ⟨b, t⟩) ⟨s, hs⟩
    · cases hs
    · simp only [List.map_cons, List.singleton_append, List.cons.injEq] at hs
      exact ⟨t, by rw [E.fA_inj hs.1]; rfl⟩
  have hsuf : ∀ {a : Fin T.nA} {l : List (Fin T.nA)}, [E.fA a] <:+ l.map E.fA → [a] <:+ l := by
    intro a l ⟨s, hs⟩
    cases l using List.reverseRecOn with
    | nil => cases s <;> cases hs
    | append_singleton t b =>
      rw [map_append, List.map_singleton] at hs
      have hba := E.fA_inj (List.singleton_injective (List.append_inj_right' hs rfl))
      exact ⟨t, by rw [hba]⟩
  cases it1 with
  | pos _ => trivial
  | neg u1 =>
    cases it2 with
    | pos u0 =>
      exact fun q h1 h2 => h (eVP E q) (congrArg E.fV h1) (congrArg E.fV h2)
    | neg _ => trivial
    | arr aj =>
      exact fun q h1 h2 => hpre (h (eVP E q)
        ((congrArg E.fV h1).trans (E.map_src aj).symm) (congrArg E.fV h2))
  | arr ai =>
    cases it2 with
    | pos u0 =>
      exact fun q h1 h2 => hsuf (h (eVP E q)
        (congrArg E.fV h1) ((congrArg E.fV h2).trans (E.map_dst ai).symm))
    | neg _ => trivial
    | arr aj =>
      intro q h1 h2
      rcases h (eVP E q) ((congrArg E.fV h1).trans (E.map_src aj).symm)
          ((congrArg E.fV h2).trans (E.map_dst ai).symm) with h1' | h2'
      · exact inl (hsuf h1')
      · exact inr (hpre h2')

private lemma em_ho (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (gS : iCx K (eIt E it1) ⟶ iCx K (eIt E it2))
    (hg : ∀ fS : (qFn (MAlg K S)).obj (iCx K (eIt E it1)) ⟶
        (qFn (MAlg K S)).obj (iCx K (eIt E it2)), ∃! c : K, fS = c • (qFn (MAlg K S)).map gS) :
    ∃ gT : iCx K it1 ⟶ iCx K it2, ∀ fT : (qFn (MAlg K T)).obj (iCx K it1) ⟶
          (qFn (MAlg K T)).obj (iCx K it2), ∃! c : K, fT = c • (qFn (MAlg K T)).map gT := by
  let QS := qFn (MAlg K S)
  obtain ⟨gT, rfl⟩ := em_s K E gS
  refine ⟨gT, ih_1d K gT (fun hz => ?_) (fun φ => ?_)⟩
  · have hzS : QS.map (eIH K E gT) = 0 := (eIH_z K E gT).mpr hz
    have h01 : (0 : K) = 1 := (hg 0).unique (zero_smul K _).symm (by rw [one_smul, hzS])
    exact zero_ne_one h01
  · obtain ⟨c, hc, _⟩ := hg (QS.map (eIH K E φ))
    refine ⟨c, (eIH_z K E _).mp ?_⟩
    rw [eIH_s]; have hms : QS.map (eIH K E φ - c • eIH K E gT) =
        QS.map (eIH K E φ) - c • QS.map (eIH K E gT) :=
      (QS.map_sub).trans (congrArg _ (QS.map_smul c _))
    rw [hms]; exact sub_eq_zero.mpr hc

private lemma em_hz (K : Type u) [Field K] {T S : MSpc} (E : SEmb T S)
    {it1 it2 : SIt T} (hz : ∀ fS : (qFn (MAlg K S)).obj (iCx K (eIt E it1)) ⟶
        (qFn (MAlg K S)).obj (iCx K (eIt E it2)), fS = 0) (fT : (qFn (MAlg K T)).obj (iCx K it1) ⟶
        (qFn (MAlg K T)).obj (iCx K it2)) : fT = 0 := by
  let φ : iCx K it1 ⟶ iCx K it2 := fT.out
  have h1 : (qFn (MAlg K T)).map φ = fT := HomotopyCategory.quotient_map_out fT
  rw [← h1]; exact (eIH_z K E φ).mp (hz _)

private def bzSC (lo hi m : ℕ) (hlo : lo ≤ 2) (hhi1 : 5 ≤ hi) (hhi2 : hi ≤ 7)
    (hm : hi = lo + m) : ACor.{u} m where
  S := bzSl lo hi hlo hhi1 hhi2
  wf := bzSlw lo hi hlo hhi1 hhi2
  U := bzSU lo hi m hlo hhi1 hhi2 hm
  noShift i j := by
    apply em_ni (bzSE lo hi hlo hhi1 hhi2)
    rw [bzSUe, bzSUe]; exact bz_ns _ _
  thick v := by
    have hv : v.1 < hi + 1 - lo := v.2
    let U := bzSU lo hi m hlo hhi1 hhi2 hm
    let T := bzSl lo hi hlo hhi1 hhi2
    by_cases h0 : lo + v.1 = 0
    · exact inr (inl ⟨⟨0, by omega⟩, by
        have hl0 : lo + 0 = 0 := by omega
        dsimp only [U, bzSU]; rw [dif_pos hl0]
        exact congrArg _ (Fin.ext (by change 0 = v.1; omega))⟩)
    · by_cases h1 : lo + v.1 = 1
      · exact inr (inl ⟨⟨1 - lo, by omega⟩, by
          dsimp [U, bzSU]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg _ (Fin.ext (by dsimp; omega))⟩)
      · by_cases h2 : lo + v.1 = 2
        · refine inr (inr (inl ⟨⟨2 - lo, by change 2 - lo < hi + 1 - lo; omega⟩,
            ⟨3 - lo, by omega⟩, ⟨2 - lo, by omega⟩,
            Fin.ext (by change (bz8.src ⟨lo + (2 - lo), _⟩).1 - lo = v.1
                        dsimp only [bz8]; split_ifs with g <;> dsimp only at g ⊢ <;> omega),
            ?_, inr ?_⟩))
          · dsimp [U, bzSU]
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          · dsimp [U, bzSU]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            exact congrArg _ (Fin.ext (by
              change 3 - lo = (bz8.dst ⟨lo + (2 - lo), _⟩).1 - lo
              dsimp only [bz8]; split_ifs with g <;> dsimp only at g ⊢ <;> omega))
        · by_cases h3 : lo + v.1 = 3
          · exact inr (inl ⟨⟨2 - lo, by omega⟩, by
              dsimp [U, bzSU]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
              exact congrArg _ (Fin.ext (by dsimp; omega))⟩)
          · by_cases h4 : lo + v.1 = 4
            · exact inl ⟨⟨5 - lo, by omega⟩, by
                dsimp [U, bzSU]
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                  dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                exact congrArg _ (Fin.ext (by dsimp; omega))⟩
            · by_cases h5 : lo + v.1 = 5
              · refine inr (inr (inr ⟨⟨5 - lo, by change 5 - lo < hi + 1 - lo; omega⟩,
                  ⟨4 - lo, by omega⟩, ⟨5 - lo, by omega⟩,
                  Fin.ext (by change (bz8.dst ⟨lo + (5 - lo), _⟩).1 - lo = v.1
                              dsimp only [bz8]; split_ifs with g <;> dsimp only at g ⊢ <;> omega),
                  ?_, inl ?_⟩))
                · dsimp [U, bzSU]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                    dif_neg (by omega), dif_pos (by omega)]
                · dsimp [U, bzSU]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                    dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                  exact congrArg _ (Fin.ext (by
                    change 4 - lo = (bz8.src ⟨lo + (5 - lo), _⟩).1 - lo
                    dsimp only [bz8]; split_ifs with g <;> dsimp only at g ⊢ <;> omega))
              · by_cases h6 : lo + v.1 = 6
                · exact inl ⟨⟨6 - lo, by omega⟩, by
                    dsimp [U, bzSU]
                    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                      dif_pos (by omega)]
                    exact congrArg _ (Fin.ext (by dsimp; omega))⟩
                · exact inl ⟨⟨7 - lo, by omega⟩, by
                    dsimp [U, bzSU]
                    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                      dif_neg (by omega)]
                    exact congrArg _ (Fin.ext (by dsimp; omega))⟩
  hom1 K _ i j hadj := by
    have := i.2; have := j.2
    have he := beq_iff_eq.mp hadj
    have htr : ∀ {a1 a2 b1 b2 : SIt bz8} (e1 : a1 = b1) (e2 : a2 = b2),
        (∃ gS : iCx K b1 ⟶ iCx K b2, ∀ f : (qFn (MAlg K bz8)).obj (iCx K b1) ⟶
              (qFn (MAlg K bz8)).obj (iCx K b2),
            ∃! c : K, f = c • (qFn (MAlg K bz8)).map gS) →
        ∃ gS : iCx K a1 ⟶ iCx K a2, ∀ f : (qFn (MAlg K bz8)).obj (iCx K a1) ⟶
              (qFn (MAlg K bz8)).obj (iCx K a2),
            ∃! c : K, f = c • (qFn (MAlg K bz8)).map gS := by
      rintro _ _ _ _ rfl rfl h; exact h
    obtain ⟨gS, hgS⟩ := htr (bzSUe lo hi m hlo hhi1 hhi2 hm i)
      (bzSUe lo hi m hlo hhi1 hhi2 hm j)
      (bz_h1 K ⟨lo + i.1, by omega⟩ ⟨lo + j.1, by omega⟩ (beq_iff_eq.mpr (by dsimp; omega)))
    exact em_ho K (bzSE lo hi hlo hhi1 hhi2) gS hgS
  hom0 K _ i j hne hna := by
    have := i.2; have := j.2
    have hne' : (⟨lo + i.1, by omega⟩ : Fin 8) ≠ ⟨lo + j.1, by omega⟩ := fun hc =>
      hne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val hc)))
    have hna' : lAdj 8 ⟨lo + i.1, by omega⟩ ⟨lo + j.1, by omega⟩ = false :=
      eq_false_iff.mpr fun hc => by
        have he := beq_iff_eq.mp hc; dsimp at he
        have : lAdj (m + 1) i j = true := beq_iff_eq.mpr (by omega)
        rw [hna] at this; cases this
    have hz := bz_h0 K ⟨lo + i.1, by omega⟩ ⟨lo + j.1, by omega⟩ hne' hna'
    rw [← bzSUe lo hi m hlo hhi1 hhi2 hm i, ← bzSUe lo hi m hlo hhi1 hhi2 hm j] at hz
    exact em_hz K (bzSE lo hi hlo hhi1 hhi2) hz

private lemma mx_sh {m : ℕ} (C : ACor.{u} m) (s : Fin C.S.nV)
    (hmax : ∀ v : Fin C.S.nV, C.S.rk v ≤ C.S.rk s)
    (hinj : ∀ i : Fin (m + 1), i.1 < m → C.U i ≠ .pos s) : ∀ i : Fin (m + 1), i.1 < m →
      (∀ v, C.U i = .pos v → ∀ q : VPt C.S, q.src = s → q.dst = v → False) ∧
      (∀ a, C.U i = .arr a → ∀ q : VPt C.S, q.src = s → q.dst = C.S.src a →
        isVl C.S (q.arrs ++ [a])) :=
  fun i hi =>
    ⟨fun v hv q hqs hqd => by
      have hne : v ≠ s := fun hc => hinj i hi (hc ▸ hv)
      rcases q with ⟨src, dst, _ | ⟨b, t⟩, hch, _⟩
      · exact hne (hqd.symm.trans (hch.symm.trans hqs))
      · dsimp only at hqs hqd
        have h1 := C.S.rk_lt b; have h2 := ch_rk hch.2; have h3 := hmax dst
        rw [hch.1, hqs] at h1; omega,
     fun a _ q hqs hqd => by
      exfalso; have h1 := ch_rk q.chain; have h2 := C.S.rk_lt a; have h3 := hmax (C.S.dst a)
      rw [hqs, hqd] at h1; omega⟩

private lemma mn_sh {m : ℕ} (C : ACor.{u} m) (s : Fin C.S.nV)
    (hmin : ∀ v : Fin C.S.nV, C.S.rk s ≤ C.S.rk v)
    (hinj : ∀ j : Fin (m + 1), 0 < j.1 → C.U j ≠ .neg s) : ∀ j : Fin (m + 1), 0 < j.1 →
      (∀ v, C.U j = .neg v → ∀ t : VPt C.S, t.src = v → t.dst = s → False) ∧
      (∀ a, C.U j = .arr a → ∀ t : VPt C.S, t.src = C.S.dst a → t.dst = s →
        isVl C.S (a :: t.arrs)) :=
  fun j hj =>
    ⟨fun v hv t hts htd => by
      have hne : v ≠ s := fun hc => hinj j hj (hc ▸ hv)
      rcases t with ⟨src, dst, _ | ⟨b, l⟩, hch, _⟩
      · exact hne (hts.symm.trans (hch.trans htd))
      · dsimp only at hts htd
        have h1 := C.S.rk_lt b; have h2 := ch_rk hch.2; have h3 := hmin src
        rw [hch.1] at h1; rw [htd] at h2; omega,
     fun a _ t hts htd => by
      exfalso; have h1 := ch_rk t.chain; have h2 := C.S.rk_lt a; have h3 := hmin (C.S.src a)
      rw [hts, htd] at h1; omega⟩

private def bzSL (lo hi m : ℕ) (hlo : lo ≤ 2) (hhi1 : 6 ≤ hi) (hhi2 : hi ≤ 7)
    (hm : hi = lo + m) : LArm.{u} m :=
  let C := bzSC.{u} lo hi m hlo (by omega) hhi2 hm
  let s : Fin C.S.nV := ⟨m, by change m < hi + 1 - lo; omega⟩
  have hlast : C.U ⟨m, Nat.lt_succ_self m⟩ = .pos s := by
    dsimp only [C, bzSC, bzSU]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega)]
    split_ifs <;> exact congrArg SIt.pos (Fin.ext (by dsimp [s]; omega))
  { C with
    lsink := s
    last_eq := hlast
    hom_sink := mx_sh C s (fun v => by
        have hv : v.1 < hi + 1 - lo := v.2; change v.1 ≤ m; omega)
      fun i hi hc => by
        have hpos : ∀ (v : Fin C.S.nV), (.pos v : SIt C.S) = .pos s → v.1 = m :=
          fun _ h => congrArg (fun it => match it with | .pos x => x.1 | _ => 9) h
        have hnp : ∀ (it : SIt C.S),
            (match it with | .pos _ => true | _ => false) = false → it ≠ .pos s :=
          fun _ hf he => by rw [he] at hf; cases hf
        dsimp only [C, bzSC, bzSU] at hc
        split_ifs at hc <;>
          first | exact hnp _ rfl hc | (have h1 := hpos _ hc; dsimp only at h1; omega) }

private def bzSR (lo hi m : ℕ) (hlo : lo ≤ 1) (hhi1 : 5 ≤ hi) (hhi2 : hi ≤ 7)
    (hm : hi = lo + m) : RArm.{u} m :=
  let C := bzSC.{u} lo hi m (by omega) hhi1 hhi2 hm
  let s : Fin C.S.nV := ⟨0, by change 0 < hi + 1 - lo; omega⟩
  have hfs0 : C.U ⟨0, zero_lt_succ m⟩ = .neg s := by
    dsimp only [C, bzSC, bzSU]
    by_cases h0 : lo = 0
    · rw [dif_pos (by omega)]; rfl
    · rw [dif_neg (by omega), dif_pos (by omega)]
      exact congrArg SIt.neg (Fin.ext (by dsimp [s]; omega))
  { C with
    rsrc := s
    first_eq := hfs0
    hom_src := mn_sh C s (fun _ => zero_le _) fun j hj hc => by
      have := j.2
      dsimp only [C, bzSC, bzSU] at hc
      split_ifs at hc
      · omega
      · have h1 := congrArg (fun it => match it with | .neg x => x.1 | _ => 9) hc
        dsimp [s] at h1; omega
      · have h1 := congrArg (fun it => match it with | .neg x => x.1 | _ => 9) hc
        dsimp [s] at h1; omega }

private def lA3 : LArm.{u} 3 :=
  let C := bzSC.{u} 2 5 3 le_rfl le_rfl (by omega) rfl
  { C with
    lsink := ⟨2, by change 2 < 4; omega⟩
    last_eq := rfl
    hom_sink := fun i hi => by
      refine ⟨fun v hv _ _ _ => ?_, fun a ha q hqs hqd => ?_⟩
      · match i, hi with
        | 0, _ | 1, _ | 2, _ => cases hv
        | ⟨3, _⟩, hi => dsimp at hi; omega
      · match i, hi with
        | 0, _ => cases ha
        | 1, _ =>
          cases ha
          have h1 := ch_rk q.chain; rw [hqs, hqd] at h1; change 2 + _ ≤ 0 at h1; omega
        | 2, _ =>
          have hsrc : C.S.src a = ⟨2, by change 2 < 4; omega⟩ := by cases ha; rfl
          have hqe := vp_id (⟨2, by change 2 < 4; omega⟩ : Fin C.S.nV) q
            hqs (hqd.trans hsrc)
          rw [hqe]; exact vl_sg C.S a
        | ⟨3, _⟩, hi => dsimp at hi; omega }

private def rA3 : RArm.{u} 3 :=
  let C := bzSC.{u} 2 5 3 le_rfl le_rfl (by omega) rfl
  { C with
    rsrc := ⟨1, by change 1 < 4; omega⟩
    first_eq := rfl
    hom_src := fun j hj => by
      refine ⟨fun v hv _ _ _ => ?_, fun a ha t hts htd => ?_⟩
      · match j, hj with
        | ⟨0, _⟩, hj => dsimp at hj; omega
        | 1, _ | 2, _ | 3, _ => cases hv
      · match j, hj with
        | ⟨0, _⟩, hj => dsimp at hj; omega
        | 1, _ =>
          have hdst : C.S.dst a = ⟨1, by change 1 < 4; omega⟩ := by cases ha; rfl
          have hte := vp_id (⟨1, by change 1 < 4; omega⟩ : Fin C.S.nV) t
            (hts.trans hdst) htd
          rw [hte]; exact vl_sg C.S a
        | 2, _ =>
          cases ha
          have h1 := ch_rk t.chain; rw [hts, htd] at h1; change 3 + _ ≤ 1 at h1; omega
        | 3, _ => cases ha }

private abbrev li_c : MSpc where
  nV := 2
  nA := 1
  src _ := 0
  dst _ := 1
  rk v := v.1
  rk_lt _ := Nat.zero_lt_one
  bound := 1
  rk_le v := by have := v.2; omega
  nR := 0
  relHead r := r.elim0
  relTail r := r.elim0
  relTail_ne r := r.elim0
  relDst r := r.elim0
  rel_disj r := r.elim0

private lemma li_u (vp : VPt li_c) (hs : vp.src = 0) (hd : vp.dst = 1) : vp = vAr 0 := by
  rcases vp with ⟨u, v, _ | ⟨a, _ | ⟨b, _⟩⟩, hc, _⟩
  · exfalso; dsimp at hs hd; rw [hs, hd] at hc; cases hc
  · dsimp at hs; exact vp_ex hs (congrArg (· :: []) (Subsingleton.elim a 0))
  · exfalso; have := hc.2.1; cases this

private def lA1 : LArm.{u} 1 where
  S := li_c
  wf := ⟨fun r => r.elim0⟩
  U i := .pos i
  noShift _ _ := trivial
  thick v := inl ⟨v, rfl⟩
  hom1 K _ i j h := by
    have he := beq_iff_eq.mp h
    match j, i with
    | 0, 1 => exact pp_1d K (vAr 0) rfl rfl li_u
    | 1, _ => have := i.2; dsimp at he; omega
  hom0 K _ i j hne hna f := by
    have hnj : j.1 + 1 ≠ i.1 := fun hc => by
      have : lAdj 2 i j = true := beq_iff_eq.mpr hc; rw [hna] at this; cases this
    match i, j with
    | 0, 0 | 1, 1 => exact (hne rfl).elim
    | 1, 0 => exact (hnj rfl).elim
    | 0, 1 =>
      exact ih_np K (fun _ => (pu_pf _).2.2.eq_of_src _ _)
        (fun φ => mh_z0 K (fun vp hs hd => by
          have := ch_rk vp.chain; rw [hs, hd] at this; change 1 + _ ≤ 0 at this; omega)
          (φ.f 0)) f
  lsink := 1
  last_eq := rfl
  hom_sink i hi :=
    ⟨fun v hv q hqs hqd => by
      cases hv; have := ch_rk q.chain; rw [hqs, hqd] at this; change 1 + _ ≤ i.1 at this; omega,
     fun _ ha => by cases ha⟩

private def rA1 : RArm.{u} 1 where
  S := li_c
  wf := ⟨fun r => r.elim0⟩
  U i := .neg i
  noShift _ _ := trivial
  thick v := inr (inl ⟨v, rfl⟩)
  hom1 K _ i j h := by
    have he := beq_iff_eq.mp h
    match j, i with
    | 0, 1 => exact nn_1d K (vAr 0) rfl rfl li_u
    | 1, _ => have := i.2; dsimp at he; omega
  hom0 K _ i j hne hna f := by
    have hnj : j.1 + 1 ≠ i.1 := fun hc => by
      have : lAdj 2 i j = true := beq_iff_eq.mpr hc; rw [hna] at this; cases this
    match i, j with
    | 0, 0 | 1, 1 => exact (hne rfl).elim
    | 1, 0 => exact (hnj rfl).elim
    | 0, 1 =>
      exact ih_np K
        (fun φ => mh_z0 K (fun vp hs hd => by
          have := ch_rk vp.chain; rw [hs, hd] at this; change 1 + _ ≤ 0 at this; omega)
          (φ.f (-(1 : ℤ))))
        (fun _ => (pu_pf _).2.2.eq_of_src _ _) f
  rsrc := 0
  first_eq := rfl
  hom_src j hj :=
    ⟨fun v hv t hts htd => by
      cases hv; have := ch_rk t.chain; rw [hts, htd] at this; change j.1 + _ ≤ 0 at this; omega,
     fun _ ha => by cases ha⟩

private abbrev li_c1 : MSpc where
  nV := 3
  nA := 2
  src a := ⟨a.1, by omega⟩
  dst a := ⟨a.1 + 1, by omega⟩
  rk v := v.1
  rk_lt a := Nat.lt_succ_self a.1
  bound := 2
  rk_le v := by have := v.2; omega
  nR := 1
  relHead _ := 0
  relTail _ := [1]
  relTail_ne _ := cons_ne_nil _ _
  relDst _ := 2
  rel_disj r1 r2 _ _ _ := Subsingleton.elim r1 r2

private lemma li_p : (∀ vp : VPt li_c1, vp.src = 0 → vp.dst = 1 → vp = vAr 0) ∧
    (∀ vp : VPt li_c1, vp.src = 1 → vp.dst = 2 → vp = vAr 1) ∧
    (∀ vp : VPt li_c1, vp.src = 0 → vp.dst = 2 → False) := by
  have hstep : ∀ (a : Fin 2) (u : Fin 3), li_c1.src a = u →
      (u = 0 ∧ a = 0) ∨ (u = 1 ∧ a = 1) := fun a _ h => by
    match a with
    | 0 => exact inl ⟨h.symm, rfl⟩
    | 1 => exact inr ⟨h.symm, rfl⟩
  refine ⟨fun vp hs hd => ?_, fun vp hs hd => ?_, fun vp hs hd => ?_⟩
  · have hl := ch_rk vp.chain; rw [hs, hd] at hl; change 0 + vp.arrs.length ≤ 1 at hl
    rcases vp with ⟨u, v, _ | ⟨a, _ | _⟩, hc, _⟩
    · dsimp at hs hd; rw [hs, hd] at hc; cases hc
    · dsimp at hs; rcases hstep a u hc.1 with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact vp_ex hs rfl
      · rw [hs] at h; cases h
    · simp at hl
  · have hl := ch_rk vp.chain; rw [hs, hd] at hl; change 1 + vp.arrs.length ≤ 2 at hl
    rcases vp with ⟨u, v, _ | ⟨a, _ | _⟩, hc, _⟩
    · dsimp at hs hd; rw [hs, hd] at hc; cases hc
    · dsimp at hs; rcases hstep a u hc.1 with ⟨h, _⟩ | ⟨_, rfl⟩
      · rw [hs] at h; cases h
      · exact vp_ex hs rfl
    · simp only [length_cons] at hl; omega
  · rcases vp with ⟨u, v, _ | ⟨a, _ | ⟨b, t⟩⟩, hc, hv⟩
    · cases hs.symm.trans (hc.trans hd)
    · dsimp at hs hd; rcases hstep a u hc.1 with ⟨_, rfl⟩ | ⟨h, _⟩
      · have : (1 : Fin 3) = v := hc.2; rw [hd] at this; cases this
      · rw [hs] at h; cases h
    · dsimp at hs; rcases hstep a u hc.1 with ⟨_, rfl⟩ | ⟨h, _⟩
      · rcases hstep b 1 hc.2.1 with ⟨h, _⟩ | ⟨_, rfl⟩
        · cases h
        · exact (hv 0 ⟨[], t, rfl⟩).elim
      · rw [hs] at h; cases h

private def lA2 : LArm.{u} 2 where
  S := li_c1
  wf := ⟨fun _ => ⟨rfl, rfl⟩⟩
  U i := .pos i
  noShift _ _ := trivial
  thick v := inl ⟨v, rfl⟩
  hom1 K _ i j h := by
    have he := beq_iff_eq.mp h
    match j, i with
    | 0, 1 => exact pp_1d K (vAr 0) rfl rfl li_p.1
    | 1, 2 => exact pp_1d K (vAr 1) rfl rfl li_p.2.1
    | 2, _ => have := i.2; dsimp at he; omega
  hom0 K _ i j hne hna f := by
    have hnj : j.1 + 1 ≠ i.1 := fun hc => by
      have : lAdj 3 i j = true := beq_iff_eq.mpr hc; rw [hna] at this; cases this
    refine ih_np K (fun _ => (pu_pf _).2.2.eq_of_src _ _)
      (fun φ => mh_z0 K (fun vp hs hd => ?_) (φ.f 0)) f
    by_cases hlt : i.1 < j.1
    · have h1 := ch_rk vp.chain; rw [hs, hd] at h1; dsimp only [li_c1] at h1; omega
    · have hi := i.2; have hj := j.2
      have hne' : i.1 ≠ j.1 := fun hc => hne (Fin.ext hc)
      have hi2 : i = 2 := Fin.ext (by change i.1 = 2; omega)
      have hj0 : j = 0 := Fin.ext (by change j.1 = 0; omega)
      subst hi2 hj0; exact li_p.2.2 vp hs hd
  lsink := 2
  last_eq := rfl
  hom_sink i hi :=
    ⟨fun v hv q hqs hqd => by
      cases hv; have h1 := ch_rk q.chain; rw [hqs, hqd] at h1; dsimp only [li_c1] at h1; omega,
     fun _ ha => by cases ha⟩

private def rA2 : RArm.{u} 2 where
  S := li_c1
  wf := ⟨fun _ => ⟨rfl, rfl⟩⟩
  U i := .neg i
  noShift _ _ := trivial
  thick v := inr (inl ⟨v, rfl⟩)
  hom1 K _ i j h := by
    have he := beq_iff_eq.mp h
    match j, i with
    | 0, 1 => exact nn_1d K (vAr 0) rfl rfl li_p.1
    | 1, 2 => exact nn_1d K (vAr 1) rfl rfl li_p.2.1
    | 2, _ => have := i.2; dsimp at he; omega
  hom0 K _ i j hne hna f := by
    have hnj : j.1 + 1 ≠ i.1 := fun hc => by
      have : lAdj 3 i j = true := beq_iff_eq.mpr hc; rw [hna] at this; cases this
    refine ih_np K
      (fun φ => mh_z0 K (fun vp hs hd => ?_) (φ.f (-(1 : ℤ))))
      (fun _ => (pu_pf _).2.2.eq_of_src _ _) f
    by_cases hlt : i.1 < j.1
    · have h1 := ch_rk vp.chain; rw [hs, hd] at h1; dsimp only [li_c1] at h1; omega
    · have hi := i.2; have hj := j.2
      have hne' : i.1 ≠ j.1 := fun hc => hne (Fin.ext hc)
      have hi2 : i = 2 := Fin.ext (by change i.1 = 2; omega)
      have hj0 : j = 0 := Fin.ext (by change j.1 = 0; omega)
      subst hi2 hj0; exact li_p.2.2 vp hs hd
  rsrc := 0
  first_eq := rfl
  hom_src j hj :=
    ⟨fun v hv t hts htd => by
      cases hv; have := ch_rk t.chain; rw [hts, htd] at this; change j.1 + _ ≤ 0 at this; omega,
     fun _ ha => by cases ha⟩

private noncomputable def ge_m : ∀ (p : ℕ), 1 ≤ p → p ≤ 7 → LArm.{u} p
  | 1, _, _ => lA1
  | 2, _, _ => lA2
  | 3, _, _ => lA3
  | 4, _, _ => bzSL 2 6 4 le_rfl le_rfl (by omega) rfl
  | 5, _, _ => bzSL 2 7 5 le_rfl (by omega) le_rfl rfl
  | 6, _, _ => bzSL 1 7 6 (by omega) (by omega) le_rfl rfl
  | 7, _, _ => bzL
  | 0, h1, _ => (by omega : False).elim
  | _ + 8, _, h7 => (by omega : False).elim

private noncomputable def ge_m1 : ∀ (q : ℕ), 1 ≤ q → q ≤ 7 → RArm.{u} q
  | 1, _, _ => rA1
  | 2, _, _ => rA2
  | 3, _, _ => rA3
  | 4, _, _ => bzSR 1 5 4 le_rfl le_rfl (by omega) rfl
  | 5, _, _ => bzSR 0 5 5 (by omega) le_rfl (by omega) rfl
  | 6, _, _ => bzSR 0 6 6 (by omega) (by omega) (by omega) rfl
  | 7, _, _ => bzR
  | 0, h1, _ => (by omega : False).elim
  | _ + 8, _, h7 => (by omega : False).elim

private lemma gl_re {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) {n : ℕ}
    (hS : ∀ M : ModuleCat.{u} S, HasProjectiveDimensionLE M n)
    (N : ModuleCat.{u} R) : HasProjectiveDimensionLE N n := by
  have _ : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨e.symm_toRingHom_comp_toRingHom, e.toRingHom_comp_symm_toRingHom⟩
  have _ : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨e.toRingHom_comp_symm_toRingHom, e.symm_toRingHom_comp_toRingHom⟩
  let mS : Module S N := Module.compHom N e.symm.toRingHom
  let NS : ModuleCat.{u} S := @of S _ N _ mS
  let sl : N ≃ₛₗ[e.toRingHom] NS :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change r • x = e.symm (e r) • x; rw [e.symm_apply_apply] }
  have _ : HasProjectiveDimensionLE NS n := hS NS
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e.symm sl.symm n

private lemma mo_fe (K : Type u) [Field K] (S : MSpc) : finrank K (MAlg K S) = card (VPt S) :=
  (mo_v K S).finrank_eq.trans (Module.finrank_pi (R := K))

private lemma g_pkg (K : Type u) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L : LArm.{u} p) (R : RArm.{u} q) : let A := MAlg K (gSp L R)
    let P := sCx K (gIt L R)
    let B := End ((qFn A).obj P)
    finrank K A = card (VPt (gSp L R)) ∧
    (∀ M : ModuleCat.{u} A, HasProjectiveDimensionLE M 2) ∧
    ¬ (∀ M : ModuleCat.{u} A, HasProjectiveDimensionLE M 1) ∧
    (∀ i : ℤ, Projective (P.X i) ∧ Module.Finite A (P.X i)) ∧
    (∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i)) ∧
    (∀ i : ℤ, 0 < i → ∀ f : (qFn A).obj P ⟶ ((qFn A).obj P)⟦i⟧, f = 0) ∧
    (∀ S : ObjectProperty (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)),
      S.IsTriangulated → S.IsStableUnderRetracts → S ((qFn A).obj P) →
      ∀ C : CochainComplex (ModuleCat.{u} A) ℤ,
        ((∀ i : ℤ, Projective (C.X i) ∧ Module.Finite A (C.X i)) ∧
          ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (C.X i)) →
        S ((qFn A).obj C)) ∧
    FiniteDimensional K B ∧
    finrank K B = 2 * p + 2 * q + 7 ∧
    (∀ M : ModuleCat.{u} B, HasProjectiveDimensionLE M (max p q)) ∧
    jacobson B ^ 2 = ⊥ ∧
    Nonempty (Rsq K (wAj p q) ≃ₐ[K] B) := by
  intro A P B
  obtain ⟨e⟩ := g_eeq K L R
  have hfdB : FiniteDimensional K B := Module.Finite.equiv e.toLinearEquiv
  have hfrB : finrank K B = 2 * p + 2 * q + 7 :=
    e.toLinearEquiv.finrank_eq.symm.trans (wA_f K p q)
  have hglB : ∀ M : ModuleCat.{u} B, HasProjectiveDimensionLE M (max p q) :=
    gl_re e.symm.toRingEquiv (wA_gl K hp hq)
  have hJ2B : jacobson B ^ 2 = ⊥ :=
    ja_se e.symm.toRingEquiv (rs_js K (wAj p q))
  exact ⟨mo_fe K (gSp L R), mo_gl K (gSp_w L R), mo_ng K (gSp_w L R)
      (by change 0 < 1 + L.S.nR + R.S.nR; omega),
    si_pf K (gIt L R),
    fun _ h1 h0 => si_i K (gIt L R) h1 h0,
    fun _ hi f => si_sp K (gIt L R) (g_nSh L R) hi f,
    fun S hT hR hP C ⟨hpf, hbdd⟩ =>
      s_thk K (gIt L R) (gl_t L R) S hT hR hP C hpf hbdd,
    hfdB, hfrB, hglB, hJ2B, ⟨e⟩⟩

private inductive GF2 : Type
  | z : GF2
  | o : GF2

private def gf2Add : GF2 → GF2 → GF2
  | .z, b => b
  | .o, .z => .o
  | .o, .o => .z

private def gf2Mul : GF2 → GF2 → GF2
  | .o, .o => .o
  | _, _ => .z

private instance instCommRingGF2 : CommRing GF2 where
  zero := .z
  one := .o
  add := gf2Add
  neg a := a
  sub := gf2Add
  mul := gf2Mul
  nsmul := @nsmulRec GF2 ⟨.z⟩ ⟨gf2Add⟩
  zsmul := @zsmulRec GF2 ⟨.z⟩ ⟨gf2Add⟩ ⟨id⟩ (@nsmulRec GF2 ⟨.z⟩ ⟨gf2Add⟩)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

private noncomputable instance instFieldGF2 : Field GF2 :=
  IsField.toField
    ⟨⟨(0 : GF2), 1, fun h => by cases h⟩, mul_comm,
     fun {a} ha => ⟨1, by cases a with | z => exact (ha rfl).elim | o => rfl⟩⟩
end PrivateEngine

/-! ## Layer 6: Main results -/

namespace Mathoverflow467071

/-- A ring `R` has (left) global dimension at most `n` if every `R`-module has projective
dimension at most `n`. -/
def HasGlobalDimensionLE (R : Type u) [Ring R] (n : ℕ) : Prop :=
  ∀ M : ModuleCat.{u} R, CategoryTheory.HasProjectiveDimensionLE M n

/-- A cochain complex of `A`-modules belongs to `K^b(proj A)` if each term is finitely
generated projective and all terms outside a bounded degree interval are zero. -/
def IsBoundedFinProj (A : Type u) [Ring A] (C : CochainComplex (ModuleCat.{u} A) ℤ) : Prop :=
  (∀ i : ℤ, CategoryTheory.Projective (C.X i) ∧ Module.Finite A (C.X i)) ∧
    ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → CategoryTheory.Limits.IsZero (C.X i)

/-- The canonical image of a cochain complex of `A`-modules in the homotopy category
`K(Mod A)`. -/
noncomputable def toHomotopy (A : Type u) [Ring A]
    (C : CochainComplex (ModuleCat.{u} A) ℤ) :
    HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ)).obj C

/-- A cochain complex `P` of `A`-modules is a two-term silting complex in `K^b(proj A)` if each
term is finitely generated projective, `P` vanishes outside cohomological degrees `-1` and `0`,
`Hom_{K(Mod A)}(P, P[i]) = 0` for all `i > 0`, and every thick (triangulated and
retract-closed) subcategory of `K(Mod A)` containing `P` contains `K^b(proj A)`. -/
def IsTwoTermSilting (A : Type u) [Ring A] (P : CochainComplex (ModuleCat.{u} A) ℤ) : Prop :=
  (∀ i : ℤ, CategoryTheory.Projective (P.X i) ∧ Module.Finite A (P.X i)) ∧
    (∀ i : ℤ, i ≠ -1 → i ≠ 0 → CategoryTheory.Limits.IsZero (P.X i)) ∧
    (∀ i : ℤ, 0 < i →
      ∀ f : toHomotopy A P ⟶
        (CategoryTheory.shiftFunctor
          (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)) i).obj (toHomotopy A P),
        f = 0) ∧
    ∀ S : CategoryTheory.ObjectProperty
        (HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ)),
      S.IsTriangulated → S.IsStableUnderRetracts → S (toHomotopy A P) →
      ∀ C : CochainComplex (ModuleCat.{u} A) ℤ, IsBoundedFinProj A C → S (toHomotopy A C)

/-- Over every field `K`, there exist a `66`-dimensional `K`-algebra `A` of exact global
dimension `2`, a two-term silting complex `P` in `K^b(proj A)` whose endomorphism `K`-algebra
`B = End(P)` is `35`-dimensional, radical-square-zero, and of global dimension at most `7`, and
a finitely generated indecomposable `B`-module `X` with `pd_B(X) = 7` and `id_B(X) = 7`,
violating the dichotomy `id_B(X) ≤ m ∨ pd_B(X) ≤ m` for every `m ≤ 6`. -/
theorem exists_sharp_seven_seven (K : Type u) [Field K] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (_ : FiniteDimensional K A)
      (P : CochainComplex (ModuleCat.{u} A) ℤ)
      (X : ModuleCat.{u} (CategoryTheory.End (toHomotopy A P))),
      Module.finrank K A = 66 ∧
      HasGlobalDimensionLE A 2 ∧
      ¬ HasGlobalDimensionLE A 1 ∧
      IsTwoTermSilting A P ∧
      FiniteDimensional K (CategoryTheory.End (toHomotopy A P)) ∧
      Module.finrank K (CategoryTheory.End (toHomotopy A P)) = 35 ∧
      HasGlobalDimensionLE (CategoryTheory.End (toHomotopy A P)) 7 ∧
      Ring.jacobson (CategoryTheory.End (toHomotopy A P)) ^ 2 = ⊥ ∧
      Module.Finite (CategoryTheory.End (toHomotopy A P)) X ∧
      CategoryTheory.Indecomposable X ∧
      CategoryTheory.projectiveDimension X = (7 : ℕ) ∧
      CategoryTheory.injectiveDimension X = (7 : ℕ) ∧
      ∀ m : ℕ, m ≤ 6 →
        ¬ (CategoryTheory.HasInjectiveDimensionLE X m ∨
          CategoryTheory.HasProjectiveDimensionLE X m) := by
  have hpkg := g_pkg K (by omega : 1 ≤ 7) (by omega : 1 ≤ 7)
    bzL.{u} bzR.{u}
  rcases hpkg with ⟨hfrA, hgl2, hngl1, hpf, h2t, hsh, hth, hfdB, hfrB, hglB, hJ2B, ⟨e⟩⟩
  have hcard : Fintype.card (VPt (gSp bzL.{u} bzR.{u})) = 66 := by
    refine (g_cvp bzL.{u} bzR.{u}).trans ?_
    have hc1 : Fintype.card (VPt bzL.{u}.S) = 30 :=
      (Fintype.card_congr (Equiv.refl _)).trans bz_cv
    have hc2 : Fintype.card (VPt bzR.{u}.S) = 30 :=
      (Fintype.card_congr (Equiv.refl _)).trans bz_cv
    have hc3 : Fintype.card { q : VPt bzL.{u}.S // q.dst = bzL.{u}.lsink } = 2 :=
      (Fintype.card_congr (Equiv.refl _)).trans bz_c7
    have hc4 : Fintype.card { t : VPt bzR.{u}.S // t.dst = bzR.{u}.rsrc } = 1 :=
      (Fintype.card_congr (Equiv.refl _)).trans bz_c0
    rw [hc1, hc2, hc3, hc4]
  let X0 : ModuleCat.{u} (Rsq K (wAj 7 7)) :=
    ModuleCat.of (Rsq K (wAj 7 7)) (WMd K 7 7)
  have _ : Module.Finite (Rsq K (wAj 7 7)) X0 := wM_fn K 7 7
  obtain ⟨Y, hfinY, hindY, hpdY, hidY, _, _⟩ :=
    tr_re e.symm.toRingEquiv X0 (wM_in K 7 7)
  rw [wM_pd K (by omega : 1 ≤ 7) (by omega : 1 ≤ 7)] at hpdY
  rw [wM_id K (by omega : 1 ≤ 7) (by omega : 1 ≤ 7)] at hidY
  refine ⟨MAlg K (gSp bzL.{u} bzR.{u}), inferInstance, inferInstance,
    inferInstance, sCx K (gIt bzL.{u} bzR.{u}), Y,
    hfrA.trans hcard, hgl2, hngl1, ⟨hpf, h2t, hsh, hth⟩, hfdB, hfrB, hglB, hJ2B,
    hfinY, hindY, hpdY, hidY, fun m hm h => ?_⟩
  have hnot : ¬ ((7 : ℕ) : WithBot ℕ∞) ≤ (m : ℕ) := fun h7 => by
    have h7' : ((7 : ℕ) : ℕ∞) ≤ (m : ℕ) := WithBot.coe_le_coe.mp h7
    exact absurd (Nat.cast_le.mp h7') (by omega)
  rcases h with hi | hp
  · have hle : CategoryTheory.injectiveDimension Y ≤ (m : ℕ) :=
      (CategoryTheory.injectiveDimension_le_iff Y m).mpr hi
    rw [hidY] at hle; exact hnot hle
  · have hle : CategoryTheory.projectiveDimension Y ≤ (m : ℕ) :=
      (CategoryTheory.projectiveDimension_le_iff Y m).mpr hp
    rw [hpdY] at hle; exact hnot hle

/-- Disproof of MathOverflow 467071 over every field `K`: it is not true that every finitely
generated indecomposable module `X` over the endomorphism algebra `B = End(P)` of a two-term
silting complex `P` in `K^b(proj A)` over a finite-dimensional `K`-algebra `A` with
`gldim(A) ≤ 2` satisfies `id_B(X) ≤ 3` or `pd_B(X) ≤ 3`. -/
theorem not_injective_or_projective_dimension_le_three (K : Type u) [Field K] :
    ¬ (∀ (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A],
      HasGlobalDimensionLE A 2 →
      ∀ P : CochainComplex (ModuleCat.{u} A) ℤ, IsTwoTermSilting A P →
      ∀ X : ModuleCat.{u} (CategoryTheory.End (toHomotopy A P)),
        Module.Finite (CategoryTheory.End (toHomotopy A P)) X →
        CategoryTheory.Indecomposable X →
        CategoryTheory.HasInjectiveDimensionLE X 3 ∨
          CategoryTheory.HasProjectiveDimensionLE X 3) := by
  intro hall
  obtain ⟨A, rA, aA, fdA, P, X, _, hgl2, _, hP, _, _, _, _, hfin, hind, _, _, hno⟩ :=
    exists_sharp_seven_seven K
  exact hno 3 (by omega) (@hall A rA aA fdA hgl2 P hP X hfin hind)

/-- Simultaneous realization of all `64` pairs `(p, q)` in `{0, ..., 7}^2`: for every field `K`
and every pair `p ≤ 7`, `q ≤ 7`, there exist a finite-dimensional `K`-algebra `A` of exact
global dimension `2`, a two-term silting complex `P` in `K^b(proj A)` with finite-dimensional
radical-square-zero endomorphism algebra `B = End(P)` of global dimension at most `7`, and a
finitely generated indecomposable `B`-module `X` with `pd_B(X) = p` and `id_B(X) = q`. -/
theorem exists_exact_homological_dimensions (K : Type u) [Field K] (p q : ℕ)
    (hp : p ≤ 7) (hq : q ≤ 7) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (_ : FiniteDimensional K A)
      (P : CochainComplex (ModuleCat.{u} A) ℤ)
      (X : ModuleCat.{u} (CategoryTheory.End (toHomotopy A P))),
      HasGlobalDimensionLE A 2 ∧
      ¬ HasGlobalDimensionLE A 1 ∧
      IsTwoTermSilting A P ∧
      FiniteDimensional K (CategoryTheory.End (toHomotopy A P)) ∧
      HasGlobalDimensionLE (CategoryTheory.End (toHomotopy A P)) 7 ∧
      Ring.jacobson (CategoryTheory.End (toHomotopy A P)) ^ 2 = ⊥ ∧
      Module.Finite (CategoryTheory.End (toHomotopy A P)) X ∧
      CategoryTheory.Indecomposable X ∧
      CategoryTheory.projectiveDimension X = (p : ℕ) ∧
      CategoryTheory.injectiveDimension X = (q : ℕ) := by
  obtain ⟨p', q', hp1, hq1, X0, hp', hq', hfin0, hind0, hpd0, hid0⟩ :=
    wA_ex K p q
  have hp7 : p' ≤ 7 := by omega
  have hq7 : q' ≤ 7 := by omega
  let L := ge_m.{u} p' hp1 hp7
  let R := ge_m1.{u} q' hq1 hq7
  rcases g_pkg K hp1 hq1 L R with
    ⟨_, hgl2, hngl1, hpf, h2t, hsh, hth, hfdB, _, hglB, hJ2B, ⟨e⟩⟩
  obtain ⟨Y, hfinY, hindY, hpdY, hidY, _, _⟩ :=
    @tr_re _ _ _ _ e.symm.toRingEquiv X0 hfin0 hind0
  have hglB7 : HasGlobalDimensionLE
      (CategoryTheory.End (toHomotopy (MAlg K (gSp L R))
        (sCx K (gIt L R)))) 7 := fun M => by
    have _ : CategoryTheory.HasProjectiveDimensionLT M (max p' q' + 1) := hglB M
    exact CategoryTheory.hasProjectiveDimensionLT_of_ge M (max p' q' + 1) 8 (by omega)
  exact ⟨MAlg K (gSp L R), inferInstance, inferInstance, inferInstance,
    sCx K (gIt L R), Y, hgl2, hngl1, ⟨hpf, h2t, hsh, hth⟩,
    hfdB, hglB7, hJ2B, hfinY, hindY, hpdY.trans hpd0, hidY.trans hid0⟩

/-- Generalized Coelho-Lanzilotta global-dimension bound over an arbitrary field `K`: if every
finitely generated indecomposable module `X` over a finite-dimensional `K`-algebra `B` satisfies
`id_B(X) ≤ m` or `pd_B(X) ≤ m`, then `gldim(B) ≤ 2 * m + 1`. -/
theorem global_dimension_le_of_indecomposable_dichotomy (K B : Type u) [Field K] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (m : ℕ)
    (h : ∀ X : ModuleCat.{u} B, Module.Finite B X → CategoryTheory.Indecomposable X →
      CategoryTheory.HasInjectiveDimensionLE X m ∨
        CategoryTheory.HasProjectiveDimensionLE X m) :
    HasGlobalDimensionLE B (2 * m + 1) :=
  gl_lo K B m h

/-- Simple-module dichotomy for radical-square-zero algebras: if `B` is a finite-dimensional
`K`-algebra with `J(B)^2 = 0` and `gldim(B) ≤ 2 * m + 1`, then every simple `B`-module `S`
satisfies `id_B(S) ≤ m` or `pd_B(S) ≤ m`. -/
theorem radical_square_zero_simple_dichotomy (K B : Type u) [Field K] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (hJ2 : Ring.jacobson B ^ 2 = ⊥) (m : ℕ)
    (hgl : HasGlobalDimensionLE B (2 * m + 1)) (S : ModuleCat.{u} B)
    [CategoryTheory.Simple S] :
    CategoryTheory.HasInjectiveDimensionLE S m ∨
      CategoryTheory.HasProjectiveDimensionLE S m :=
  rsq_d K B hJ2 m hgl S

end Mathoverflow467071

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467071.main) := fun h =>
  Mathoverflow467071.not_injective_or_projective_dimension_le_three GF2 (h GF2)
