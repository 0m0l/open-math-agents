import OMAStatements.S_mo_299516
import Mathlib

-- Problem: vector bundles on an algebraic torus
-- Upstream: formal-conjectures statements/mo-299516.lean:0 (declaration OMA.S_mo_299516.main)
-- Credit: @chenyangsu (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace SwanTorusProof

open Polynomial
open scoped TensorProduct

abbrev TorusRing (k : Type) [Field k] (n : ℕ) : Type :=
  OMA.S_mo_299516.TorusRing k n

/-! ### Section 1: General Module and Ring-Equiv Transport Utilities -/

lemma exists_retraction_of_finite_projective {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (s : ℕ) (ι : M →ₗ[R] (Fin s → R)) (π : (Fin s → R) →ₗ[R] M),
      π.comp ι = LinearMap.id := by
  obtain ⟨s, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property π LinearMap.id hπ
  exact ⟨s, ι, π, hι⟩

lemma smul_right_injective_of_projective {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M]
    {a : R} (ha : IsRegular a) :
    Function.Injective (fun m : M => a • m) := by
  obtain ⟨s, ι, π, hπ⟩ := exists_retraction_of_finite_projective (R := R) (M := M)
  intro x y hxy
  have h1 : ι (a • x) = ι (a • y) := congrArg ι hxy
  have h2 : ι x = ι y := by
    ext i
    have hi := congrFun h1 i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hi
    exact ha.1 hi
  have h3 : π (ι x) = π (ι y) := congrArg π h2
  have hx : π (ι x) = x := LinearMap.congr_fun hπ x
  have hy : π (ι y) = y := LinearMap.congr_fun hπ y
  rw [hx, hy] at h3
  exact h3

lemma free_of_ringEquiv {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] (e : R ≃+* S) :
    letI : Module S M := Module.compHom M e.symm.toRingHom
    Module.Free S M → Module.Free R M := by
  intro hfree
  let _ : Module S M := Module.compHom M e.symm.toRingHom
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := S) (M := M)
  refine Module.Free.of_basis (Module.Basis.mk (v := b) ?_ ?_)
  · rw [linearIndependent_iff']
    intro s f hsum i hi
    have hsum' : ∑ j ∈ s, (e (f j)) • b j = 0 := by
      convert hsum using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change (e.symm (e (f j))) • b j = (f j) • b j
      rw [e.symm_apply_apply]
    have h0 : e (f i) = 0 :=
      linearIndependent_iff'.mp b.linearIndependent s (fun j => e (f j)) hsum' i hi
    exact e.injective (by simpa using h0)
  · intro m _
    have hm : m ∈ Submodule.span S (Set.range b) := b.span_eq ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx => Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy) ?_ hm
    intro a x _ hx
    change (e.symm a) • x ∈ Submodule.span R (Set.range b)
    exact Submodule.smul_mem _ (e.symm a) hx

lemma finite_of_ringEquiv {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (e : R ≃+* S) :
    letI : Module S M := Module.compHom M e.symm.toRingHom
    Module.Finite S M := by
  let _ : Module S M := Module.compHom M e.symm.toRingHom
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨⟨t, ?_⟩⟩
  rw [eq_top_iff]
  intro m _
  have hm : m ∈ Submodule.span R (t : Set M) := ht.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun x hx => Submodule.subset_span hx)
    (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy) ?_ hm
  intro r x _ hx
  have hsmul : r • x = (e r) • x := by
    change r • x = (e.symm (e r)) • x
    rw [e.symm_apply_apply]
  rw [hsmul]
  exact Submodule.smul_mem _ (e r) hx

lemma projective_of_ringEquiv {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] (e : R ≃+* S) :
    letI : Module S M := Module.compHom M e.symm.toRingHom
    Module.Projective S M := by
  let _ : Module S M := Module.compHom M e.symm.toRingHom
  obtain ⟨s, ι, π, hπ⟩ := exists_retraction_of_finite_projective (R := R) (M := M)
  let ιS : M →ₗ[S] (Fin s → S) :=
    { toFun := fun m i => e (ι m i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r m => by
        ext i
        change e (ι (e.symm r • m) i) = r * e (ι m i)
        simp }
  let πS : (Fin s → S) →ₗ[S] M :=
    { toFun := fun f => π (fun i => e.symm (f i))
      map_add' := fun x y => by
        have h : (fun i => e.symm ((x + y) i)) =
            (fun i => e.symm (x i)) + (fun i => e.symm (y i)) := by ext i; simp
        rw [h, map_add]
      map_smul' := fun r x => by
        have h : (fun i => e.symm ((r • x) i)) =
            (e.symm r) • (fun i => e.symm (x i)) := by ext i; simp
        rw [h, map_smul]
        rfl }
  refine Module.Projective.of_split ιS πS ?_
  ext m
  change π (fun i => e.symm (e (ι m i))) = m
  have h : (fun i => e.symm (e (ι m i))) = ι m := by ext i; simp
  rw [h]
  exact LinearMap.congr_fun hπ m

noncomputable def localizedModuleEquiv {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (T : Submonoid R) [Module (Localization T) M'] [IsScalarTower R (Localization T) M']
    (f : M →ₗ[R] M') [IsLocalizedModule T f] :
    LocalizedModule T M ≃ₗ[Localization T] M' :=
  ((isLocalizedModule_iff_isBaseChange T (Localization T)
    (LocalizedModule.mkLinearMap T M)).mp inferInstance).equiv.symm.trans
    ((isLocalizedModule_iff_isBaseChange T (Localization T) f).mp inferInstance).equiv

lemma finitePresentation_of_bijective {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [Module.FinitePresentation R M]
    (f : M → N) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (r : R) x, f (r • x) = r • f x) (hf_bij : Function.Bijective f) :
    Module.FinitePresentation R N := by
  let l : M →ₗ[R] N :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  exact Module.FinitePresentation.of_equiv (LinearEquiv.ofBijective l hf_bij)

lemma free_of_isLocalizedModule {R S M M' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module S M']
    [IsScalarTower R S M'] (T : Submonoid R) [IsLocalization T S]
    (f : M →ₗ[R] M') [IsLocalizedModule T f] [Module.Free R M] :
    Module.Free S M' := by
  have hbc : IsBaseChange S f := (isLocalizedModule_iff_isBaseChange T S f).mp inferInstance
  exact Module.Free.of_equiv hbc.equiv

/-! ### Section 2: Structure of `TorusRing k n` and Doubly-Monic Normalization -/

noncomputable def torusRingZeroEquiv (k : Type) [Field k] : TorusRing k 0 ≃+* k where
  toFun f := f.coeff 0
  invFun c := AddMonoidAlgebra.single 0 c
  left_inv f := by
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp
  right_inv c := by simp
  map_mul' f g := by
    simp only [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [Finset.univ_unique]
    rw [Finset.sum_singleton, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [if_pos (Subsingleton.elim _ _)]
    congr 1 <;> exact congrArg _ (Subsingleton.elim _ _)
  map_add' f g := by simp

/-- Helper: snoc on `Fin n → ℤ`. -/
def snocInt {n : ℕ} (v : Fin n → ℤ) (x : ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) v x

@[simp] lemma snocInt_last {n : ℕ} (v : Fin n → ℤ) (x : ℤ) :
    snocInt v x (Fin.last n) = x := by
  simp [snocInt]

@[simp] lemma snocInt_castSucc {n : ℕ} (v : Fin n → ℤ) (x : ℤ) (i : Fin n) :
    snocInt v x i.castSucc = v i := by
  simp [snocInt]

@[simp] lemma init_snocInt {n : ℕ} (v : Fin n → ℤ) (x : ℤ) :
    Fin.init (snocInt v x) = v := by ext i; simp [Fin.init, snocInt]

lemma snocInt_init_last {n : ℕ} (v : Fin (n + 1) → ℤ) :
    snocInt (Fin.init v) (v (Fin.last n)) = v := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp [Fin.init]

lemma snocInt_add {n : ℕ} (v w : Fin n → ℤ) (x y : ℤ) :
    snocInt (v + w) (x + y) = snocInt v x + snocInt w y := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

lemma snocInt_zero {n : ℕ} : snocInt (0 : Fin n → ℤ) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

noncomputable def torusRingSuccFwd (k : Type) [Field k] (n : ℕ) :
    TorusRing k (n + 1) →+* Localization.Away (Polynomial.X : Polynomial (TorusRing k n)) :=
  let A := TorusRing k n
  let S := Polynomial A
  let SX := Localization.Away (Polynomial.X : S)
  let kToSX : k →+* SX := (algebraMap S SX).comp (Polynomial.C.comp (algebraMap k A))
  let uX : SXˣ := (IsLocalization.Away.algebraMap_isUnit (S := SX) (Polynomial.X : S)).unit
  let toMonHom : Multiplicative (Fin (n + 1) → ℤ) →* SX :=
    { toFun := fun v =>
        algebraMap S SX (Polynomial.C (AddMonoidAlgebra.single (Fin.init v.toAdd) (1 : k))) *
          ((uX ^ (v.toAdd (Fin.last n)) : SXˣ) : SX)
      map_one' := by
        have hinit : Fin.init (0 : Fin (n + 1) → ℤ) = 0 := by ext i; rfl
        have hlast : (0 : Fin (n + 1) → ℤ) (Fin.last n) = 0 := rfl
        change algebraMap S SX
          (Polynomial.C (AddMonoidAlgebra.single (Fin.init (0 : Fin (n + 1) → ℤ)) (1 : k))) *
          ((uX ^ ((0 : Fin (n + 1) → ℤ) (Fin.last n)) : SXˣ) : SX) = 1
        rw [hinit, hlast, zpow_zero, Units.val_one, mul_one]
        change algebraMap S SX (Polynomial.C (1 : A)) = 1
        simp
      map_mul' := fun v w => by
        have hinit : Fin.init (v.toAdd + w.toAdd) = Fin.init v.toAdd + Fin.init w.toAdd := by
          ext i; rfl
        have hlast : (v.toAdd + w.toAdd) (Fin.last n) =
            v.toAdd (Fin.last n) + w.toAdd (Fin.last n) := rfl
        change algebraMap S SX
          (Polynomial.C (AddMonoidAlgebra.single (Fin.init (v.toAdd + w.toAdd)) 1)) *
          ((uX ^ ((v.toAdd + w.toAdd) (Fin.last n)) : SXˣ) : SX) = _
        rw [hinit, hlast, zpow_add, Units.val_mul]
        have hsing : AddMonoidAlgebra.single (Fin.init v.toAdd + Fin.init w.toAdd) (1 : k) =
            AddMonoidAlgebra.single (Fin.init v.toAdd) (1 : k) *
            AddMonoidAlgebra.single (Fin.init w.toAdd) (1 : k) := by
          rw [AddMonoidAlgebra.single_mul_single, one_mul]
        rw [hsing, map_mul, map_mul]
        ring }
  AddMonoidAlgebra.liftNCRingHom kToSX toMonHom (fun x y => Commute.all (kToSX x) (toMonHom y))

lemma torusRingSuccFwd_single (k : Type) [Field k] (n : ℕ)
    (a : Fin (n + 1) → ℤ) (c : k) :
    let uX := (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Polynomial.X : Polynomial (TorusRing k n)))
      (Polynomial.X : Polynomial (TorusRing k n))).unit
    torusRingSuccFwd k n (AddMonoidAlgebra.single a c) =
      algebraMap (Polynomial (TorusRing k n)) _
        (Polynomial.C (AddMonoidAlgebra.single (Fin.init a) c)) *
      ((uX ^ (a (Fin.last n)) : _) : Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) := by
  dsimp only [torusRingSuccFwd]
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  dsimp only [RingHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← mul_assoc]
  congr 1
  rw [← map_mul, ← map_mul]
  congr 2
  change AddMonoidAlgebra.single (0 : Fin n → ℤ) c *
    AddMonoidAlgebra.single (Fin.init a) (1 : k) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

noncomputable def torusRingEmbA (k : Type) [Field k] (n : ℕ) :
    TorusRing k n →+* TorusRing k (n + 1) :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap k (TorusRing k (n + 1)))
    { toFun := fun v => AddMonoidAlgebra.single (snocInt v.toAdd 0) (1 : k)
      map_one' := by
        change AddMonoidAlgebra.single (snocInt (0 : Fin n → ℤ) 0) (1 : k) = 1
        rw [snocInt_zero]; rfl
      map_mul' := fun v w => by
        change AddMonoidAlgebra.single (snocInt (v.toAdd + w.toAdd) 0) (1 : k) = _
        have h0 : snocInt (v.toAdd + w.toAdd) 0 = snocInt v.toAdd 0 + snocInt w.toAdd 0 := by
          rw [← snocInt_add, add_zero]
        rw [h0, AddMonoidAlgebra.single_mul_single, one_mul] }
    (fun _ _ => Commute.all _ _)

lemma torusRingEmbA_single (k : Type) [Field k] (n : ℕ) (v : Fin n → ℤ) (c : k) :
    torusRingEmbA k n (AddMonoidAlgebra.single v c) = AddMonoidAlgebra.single (snocInt v 0) c := by
  dsimp only [torusRingEmbA]
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single (0 : Fin (n + 1) → ℤ) c *
    AddMonoidAlgebra.single (snocInt v 0) (1 : k) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

noncomputable def torusRingSuccBwd (k : Type) [Field k] (n : ℕ) :
    Localization.Away (Polynomial.X : Polynomial (TorusRing k n)) →+* TorusRing k (n + 1) :=
  let tElem : TorusRing k (n + 1) :=
    AddMonoidAlgebra.single (Pi.single (Fin.last n) (1 : ℤ)) (1 : k)
  let tInv : TorusRing k (n + 1) :=
    AddMonoidAlgebra.single (Pi.single (Fin.last n) (-1 : ℤ)) (1 : k)
  have ht_mul_inv : tElem * tInv = 1 := by
    simp only [tElem, tInv, AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : (Pi.single (Fin.last n) (1 : ℤ) : Fin (n + 1) → ℤ) +
        Pi.single (Fin.last n) (-1 : ℤ) = 0 := by
      ext i; by_cases hi : i = Fin.last n <;> simp [hi]
    rw [h0]; rfl
  have htUnit : IsUnit tElem :=
    ⟨⟨tElem, tInv, ht_mul_inv, by rw [mul_comm]; exact ht_mul_inv⟩, rfl⟩
  let polyToTorus : Polynomial (TorusRing k n) →+* TorusRing k (n + 1) :=
    Polynomial.eval₂RingHom (torusRingEmbA k n) tElem
  IsLocalization.Away.lift (x := (Polynomial.X : Polynomial (TorusRing k n)))
    (g := polyToTorus) (by simpa [polyToTorus] using htUnit)

lemma torusRingSuccBwd_algebraMap (k : Type) [Field k] (n : ℕ) (p : Polynomial (TorusRing k n)) :
    torusRingSuccBwd k n (algebraMap (Polynomial (TorusRing k n)) _ p) =
      Polynomial.eval₂RingHom (torusRingEmbA k n)
        (AddMonoidAlgebra.single (Pi.single (Fin.last n) (1 : ℤ)) (1 : k)) p :=
  IsLocalization.lift_eq _ p

lemma torusRingSuccBwd_uX_zpow (k : Type) [Field k] (n : ℕ) (m : ℤ) :
    let uX := (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Polynomial.X : Polynomial (TorusRing k n)))
      (Polynomial.X : Polynomial (TorusRing k n))).unit
    torusRingSuccBwd k n ((uX ^ m : _) : Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) =
      AddMonoidAlgebra.single (Pi.single (Fin.last n) m) (1 : k) := by
  intro uX
  let tElem : TorusRing k (n + 1) :=
    AddMonoidAlgebra.single (Pi.single (Fin.last n) (1 : ℤ)) (1 : k)
  let tInv : TorusRing k (n + 1) :=
    AddMonoidAlgebra.single (Pi.single (Fin.last n) (-1 : ℤ)) (1 : k)
  have ht_mul_inv : tElem * tInv = 1 := by
    simp only [tElem, tInv, AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : (Pi.single (Fin.last n) (1 : ℤ) : Fin (n + 1) → ℤ) +
        Pi.single (Fin.last n) (-1 : ℤ) = 0 := by
      ext i; by_cases hi : i = Fin.last n <;> simp [hi]
    rw [h0]; rfl
  have huX_val : (uX : Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) =
      algebraMap (Polynomial (TorusRing k n)) _ Polynomial.X :=
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Polynomial.X : Polynomial (TorusRing k n)))
      (Polynomial.X : Polynomial (TorusRing k n))).unit_spec
  have hbase : torusRingSuccBwd k n (uX : _) = tElem := by
    rw [huX_val, torusRingSuccBwd_algebraMap]
    exact Polynomial.eval₂_X (torusRingEmbA k n) tElem
  have hbase_inv : torusRingSuccBwd k n ((uX⁻¹ : _) : _) = tInv := by
    have hmul : torusRingSuccBwd k n ((uX⁻¹ : _) : _) * tElem = 1 := by
      rw [← hbase, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    calc torusRingSuccBwd k n ((uX⁻¹ : _) : _)
        = torusRingSuccBwd k n ((uX⁻¹ : _) : _) * (tElem * tInv) := by rw [ht_mul_inv, mul_one]
      _ = (torusRingSuccBwd k n ((uX⁻¹ : _) : _) * tElem) * tInv := by ring
      _ = tInv := by rw [hmul, one_mul]
  induction m using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Units.val_one, map_one]
    have h0 : (Pi.single (Fin.last n) (0 : ℤ) : Fin (n + 1) → ℤ) = 0 := by ext i; simp
    rw [h0]; rfl
  | succ m ih =>
    rw [zpow_add, zpow_one, Units.val_mul, map_mul, ih, hbase]
    simp only [tElem, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext i; by_cases hi : i = Fin.last n <;> simp [hi]
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, map_mul, ih, hbase_inv]
    simp only [tInv, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext i; by_cases hi : i = Fin.last n <;> simp [hi]

lemma torusRingSucc_left_inv (k : Type) [Field k] (n : ℕ) (x : TorusRing k (n + 1)) :
    torusRingSuccBwd k n (torusRingSuccFwd k n x) = x := by
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add a c f _ _ ih =>
    rw [map_add, map_add, ih]
    congr 1
    rw [torusRingSuccFwd_single, map_mul, torusRingSuccBwd_algebraMap]
    change Polynomial.eval₂ (torusRingEmbA k n) _ (Polynomial.C (AddMonoidAlgebra.single (Fin.init a) c)) * _ = _
    rw [Polynomial.eval₂_C, torusRingEmbA_single, torusRingSuccBwd_uX_zpow,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [Fin.init, Fin.castSucc_ne_last]

lemma torusRingSucc_right_inv_C (k : Type) [Field k] (n : ℕ) (a : TorusRing k n) :
    torusRingSuccFwd k n (torusRingSuccBwd k n
      (algebraMap (Polynomial (TorusRing k n))
        (Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) (Polynomial.C a))) =
      algebraMap (Polynomial (TorusRing k n))
        (Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) (Polynomial.C a) := by
  let S := Polynomial (TorusRing k n)
  let SX := Localization.Away (Polynomial.X : S)
  let F : AddMonoidAlgebra k (Fin n → ℤ) →+* SX :=
    (torusRingSuccFwd k n).comp ((torusRingSuccBwd k n).comp ((algebraMap S SX).comp Polynomial.C))
  let G : AddMonoidAlgebra k (Fin n → ℤ) →+* SX := (algebraMap S SX).comp Polynomial.C
  change F a = G a
  induction a using AddMonoidAlgebra.induction with
  | zero => rw [map_zero, map_zero]
  | single_add v c g _ _ ih =>
    have hsingle : F (AddMonoidAlgebra.single v c) = G (AddMonoidAlgebra.single v c) := by
      change torusRingSuccFwd k n
        (torusRingSuccBwd k n (algebraMap S SX (Polynomial.C (AddMonoidAlgebra.single v c)))) =
        algebraMap S SX (Polynomial.C (AddMonoidAlgebra.single v c))
      rw [torusRingSuccBwd_algebraMap]
      have hev : Polynomial.eval₂RingHom (torusRingEmbA k n)
          (AddMonoidAlgebra.single (Pi.single (Fin.last n) (1 : ℤ)) (1 : k))
          (Polynomial.C (AddMonoidAlgebra.single v c)) =
          torusRingEmbA k n (AddMonoidAlgebra.single v c) :=
        Polynomial.eval₂_C _ _
      rw [hev, torusRingEmbA_single, torusRingSuccFwd_single, init_snocInt, snocInt_last,
        zpow_zero, Units.val_one, mul_one]
    rw [F.map_add, G.map_add, hsingle, ih]

lemma torusRingSucc_right_inv (k : Type) [Field k] (n : ℕ)
    (y : Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) :
    torusRingSuccFwd k n (torusRingSuccBwd k n y) = y := by
  let S := Polynomial (TorusRing k n)
  let SX := Localization.Away (Polynomial.X : S)
  have hcomp : (torusRingSuccFwd k n).comp (torusRingSuccBwd k n) = RingHom.id SX := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : S))
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      exact torusRingSucc_right_inv_C k n a
    · change torusRingSuccFwd k n (torusRingSuccBwd k n (algebraMap S SX Polynomial.X)) =
        algebraMap S SX Polynomial.X
      rw [torusRingSuccBwd_algebraMap]
      have hev : Polynomial.eval₂RingHom (torusRingEmbA k n)
          (AddMonoidAlgebra.single (Pi.single (Fin.last n) (1 : ℤ)) (1 : k))
          Polynomial.X = AddMonoidAlgebra.single (Pi.single (Fin.last n) (1 : ℤ)) (1 : k) :=
        Polynomial.eval₂_X _ _
      rw [hev, torusRingSuccFwd_single]
      have hinit : Fin.init (Pi.single (Fin.last n) (1 : ℤ) : Fin (n + 1) → ℤ) = 0 := by
        ext i; simp [Fin.init, Fin.castSucc_ne_last]
      have hlast : (Pi.single (Fin.last n) (1 : ℤ) : Fin (n + 1) → ℤ) (Fin.last n) = 1 := by simp
      rw [hinit, hlast, zpow_one]
      have huX : ((IsLocalization.Away.algebraMap_isUnit (S := SX) (Polynomial.X : S)).unit : SX) =
          algebraMap S SX Polynomial.X :=
        (IsLocalization.Away.algebraMap_isUnit (S := SX) (Polynomial.X : S)).unit_spec
      rw [huX]
      change algebraMap S SX (Polynomial.C (1 : TorusRing k n)) * algebraMap S SX Polynomial.X = _
      simp
  exact RingHom.congr_fun hcomp y

noncomputable def torusRingSuccEquiv (k : Type) [Field k] (n : ℕ) :
    TorusRing k (n + 1) ≃+* Localization.Away (Polynomial.X : Polynomial (TorusRing k n)) where
  toFun := torusRingSuccFwd k n
  invFun := torusRingSuccBwd k n
  left_inv := torusRingSucc_left_inv k n
  right_inv := torusRingSucc_right_inv k n
  map_mul' := (torusRingSuccFwd k n).map_mul
  map_add' := (torusRingSuccFwd k n).map_add

lemma torusRingSuccEquiv_single (k : Type) [Field k] (n : ℕ)
    (a : Fin (n + 1) → ℤ) (c : k) :
    let uX := (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Polynomial.X : Polynomial (TorusRing k n)))
      (Polynomial.X : Polynomial (TorusRing k n))).unit
    torusRingSuccEquiv k n (AddMonoidAlgebra.single a c) =
      algebraMap (Polynomial (TorusRing k n)) _
        (Polynomial.C (AddMonoidAlgebra.single (Fin.init a) c)) *
      ((uX ^ (a (Fin.last n)) : _) : Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) :=
  torusRingSuccFwd_single k n a c

lemma torusRing_isDomain (k : Type) [Field k] : ∀ n : ℕ, IsDomain (TorusRing k n)
  | 0 => (torusRingZeroEquiv k).toMulEquiv.isDomain k
  | n + 1 => by
    have _ : IsDomain (TorusRing k n) := torusRing_isDomain k n
    have _ : IsDomain (Polynomial (TorusRing k n)) := inferInstance
    have hX : (Submonoid.powers (Polynomial.X : Polynomial (TorusRing k n))) ≤
        nonZeroDivisors (Polynomial (TorusRing k n)) := by
      rintro _ ⟨m, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m Polynomial.X_ne_zero)
    have _ : IsDomain (Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ hX
    exact (torusRingSuccEquiv k n).toMulEquiv.isDomain _

lemma torusRing_isNoetherianRing (k : Type) [Field k] :
    ∀ n : ℕ, IsNoetherianRing (TorusRing k n)
  | 0 => isNoetherianRing_of_ringEquiv k (torusRingZeroEquiv k).symm
  | n + 1 => by
    have _ : IsNoetherianRing (TorusRing k n) := torusRing_isNoetherianRing k n
    have _ : IsNoetherianRing (Polynomial (TorusRing k n)) := inferInstance
    have _ : IsNoetherianRing (Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) :=
      IsLocalization.isNoetherianRing
        (Submonoid.powers (Polynomial.X : Polynomial (TorusRing k n))) _ inferInstance
    exact isNoetherianRing_of_ringEquiv _ (torusRingSuccEquiv k n).symm

/-- Base-`B` uniqueness for signed digits bounded by `< B`. -/
lemma base_B_eq_zero {n : ℕ} {B : ℤ} (hB : 0 < B) (δ : Fin (n + 1) → ℤ)
    (hbound : ∀ i, |δ i| < B)
    (hsum : δ (Fin.last n) + ∑ j : Fin n, B ^ (j.1 + 1) * δ j.castSucc = 0) :
    δ = 0 := by
  have hlast_dvd : B ∣ δ (Fin.last n) := by
    have h1 : δ (Fin.last n) = -(∑ j : Fin n, B ^ (j.1 + 1) * δ j.castSucc) := by omega
    rw [h1]
    refine dvd_neg.mpr (Finset.dvd_sum fun j _ => ?_)
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right B _) _
  have hlast : δ (Fin.last n) = 0 := by
    obtain ⟨q, hq⟩ := hlast_dvd
    have hq0 : q = 0 := by
      by_contra hne
      have habs : 1 ≤ |q| := Int.one_le_abs hne
      have hmul : B ≤ |δ (Fin.last n)| := by
        rw [hq, abs_mul, abs_of_pos hB]
        nlinarith
      linarith [hbound (Fin.last n)]
    simp [hq, hq0]
  have hrest : ∀ m : ℕ, (hm : m ≤ n) → ∀ j : Fin n, j.1 < m → δ j.castSucc = 0 := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      by_cases hlt : j.1 < m
      · exact ih (Nat.le_of_succ_le hm) j hlt
      · have heq : j.1 = m := by omega
        let jm : Fin n := ⟨m, hm⟩
        have hzero_before : ∀ i : Fin n, i.1 < m → δ i.castSucc = 0 :=
          ih (Nat.le_of_succ_le hm)
        have hsum' : ∑ i : Fin n, B ^ (i.1 + 1) * δ i.castSucc = 0 := by
          linarith
        have hpart : (Finset.univ : Finset (Fin n)) =
            insert jm (Finset.univ.filter (fun i : Fin n => i.1 < m) ∪
            Finset.univ.filter (fun i : Fin n => m < i.1)) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            true_and, true_iff, jm]
          rcases lt_trichotomy i.1 m with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inr h)
        have hsplit : ∑ i : Fin n, B ^ (i.1 + 1) * δ i.castSucc =
            B ^ (m + 1) * δ jm.castSucc +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < i.1),
              B ^ (i.1 + 1) * δ i.castSucc := by
          conv_lhs => rw [hpart]
          rw [Finset.sum_insert, Finset.sum_union]
          · have hlt0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m),
                B ^ (i.1 + 1) * δ i.castSucc = 0 :=
              Finset.sum_eq_zero fun i hi => by
                rw [hzero_before i (Finset.mem_filter.mp hi).2, mul_zero]
            rw [hlt0, zero_add]
          · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
          · simp [jm]
        have hdvd_high : B ^ (m + 2) ∣ B ^ (m + 1) * δ jm.castSucc := by
          have h1 : B ^ (m + 1) * δ jm.castSucc =
              -(∑ i ∈ Finset.univ.filter (fun i : Fin n => m < i.1),
                B ^ (i.1 + 1) * δ i.castSucc) := by
            linarith
          rw [h1]
          refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
          have him : m + 2 ≤ i.1 + 1 := by
            have := (Finset.mem_filter.mp hi).2; omega
          exact dvd_mul_of_dvd_left (pow_dvd_pow B him) _
        have hdvd_B : B ∣ δ jm.castSucc := by
          obtain ⟨q, hq⟩ := hdvd_high
          refine ⟨q, ?_⟩
          have hpow : B ^ (m + 2) = B ^ (m + 1) * B := pow_succ B (m + 1)
          rw [hpow, mul_assoc] at hq
          exact mul_left_cancel₀ (pow_ne_zero (m + 1) (ne_of_gt hB)) hq
        have hdm : δ jm.castSucc = 0 := by
          obtain ⟨q, hq⟩ := hdvd_B
          have hq0 : q = 0 := by
            by_contra hne
            have habs : 1 ≤ |q| := Int.one_le_abs hne
            have hmul : B ≤ |δ jm.castSucc| := by
              rw [hq, abs_mul, abs_of_pos hB]
              nlinarith
            linarith [hbound jm.castSucc]
          simp [hq, hq0]
        have hj_eq : j = jm := Fin.ext heq
        rw [hj_eq]; exact hdm
  ext i
  refine Fin.lastCases hlast ?_ i
  intro j
  exact hrest n le_rfl j j.2

lemma torusRing_doubly_monic (k : Type) [Field k] (n : ℕ)
    (f : TorusRing k (n + 1)) (hf : f ≠ 0) :
    ∃ (Φ : TorusRing k (n + 1) ≃+* TorusRing k (n + 1))
      (g : Polynomial (TorusRing k n))
      (w : (Localization.Away (Polynomial.X : Polynomial (TorusRing k n)))ˣ),
      g.Monic ∧ IsUnit (g.coeff 0) ∧
      torusRingSuccEquiv k n (Φ f) =
        (w : Localization.Away (Polynomial.X : Polynomial (TorusRing k n))) *
          algebraMap (Polynomial (TorusRing k n)) _ g := by
  let supp := f.coeff.support
  have hne : supp.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hf
    apply AddMonoidAlgebra.coeff_injective
    exact h0
  let M0 : ℕ := 1 + supp.sup (fun v => Finset.univ.sup (fun i => (v i).natAbs))
  let B : ℤ := 2 * (M0 : ℤ) + 1
  have hB_pos : 0 < B := by positivity
  have hbound : ∀ v ∈ supp, ∀ i : Fin (n + 1), |v i| < M0 := by
    intro v hv i
    have h1 : (v i).natAbs ≤ supp.sup (fun v => Finset.univ.sup (fun j => (v j).natAbs)) :=
      le_trans (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun w => Finset.univ.sup (fun j => (w j).natAbs)) hv)
    have h2 : (v i).natAbs < M0 := by omega
    have h3 : |v i| = ((v i).natAbs : ℤ) := Int.abs_eq_natAbs (v i)
    rw [h3]
    exact_mod_cast h2
  let φFun : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ) := fun v =>
    snocInt (Fin.init v) (v (Fin.last n) + ∑ j : Fin n, B ^ (j.1 + 1) * v j.castSucc)
  let φInv : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ) := fun w =>
    snocInt (Fin.init w) (w (Fin.last n) - ∑ j : Fin n, B ^ (j.1 + 1) * w j.castSucc)
  let φ : (Fin (n + 1) → ℤ) ≃+ (Fin (n + 1) → ℤ) :=
    { toFun := φFun
      invFun := φInv
      left_inv := fun v => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [φInv, φFun, snocInt_last]
          have hinit : ∀ j : Fin n, (snocInt (Fin.init v)
              (v (Fin.last n) + ∑ l : Fin n, B ^ (l.1 + 1) * v l.castSucc)) j.castSucc =
              v j.castSucc := fun j => by simp [Fin.init]
          simp_rw [hinit]
          ring
        · intro j; simp [φInv, φFun, Fin.init]
      right_inv := fun w => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [φInv, φFun, snocInt_last]
          have hinit : ∀ j : Fin n, (snocInt (Fin.init w)
              (w (Fin.last n) - ∑ l : Fin n, B ^ (l.1 + 1) * w l.castSucc)) j.castSucc =
              w j.castSucc := fun j => by simp [Fin.init]
          simp_rw [hinit]
          ring
        · intro j; simp [φInv, φFun, Fin.init]
      map_add' := fun v w => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [φFun, Pi.add_apply, snocInt_last, mul_add, Finset.sum_add_distrib]
          ring
        · intro j; simp [φFun, Fin.init] }
  let Φ : TorusRing k (n + 1) ≃+* TorusRing k (n + 1) :=
    (AddMonoidAlgebra.domCongr k k φ).toRingEquiv
  let f1 := Φ f
  have hf1_coeff : ∀ w, f1.coeff w = f.coeff (φ.symm w) := fun w => by
    change (AddMonoidAlgebra.domCongr k k φ f).coeff w = f.coeff (φ.symm w)
    simp [AddMonoidAlgebra.domCongr]
  have hf1_supp : f1.coeff.support = supp.image φ := by
    ext w
    simp only [Finsupp.mem_support_iff, Finset.mem_image, supp]
    constructor
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      rwa [← hf1_coeff]
    · rintro ⟨v, hv, rfl⟩
      rw [hf1_coeff, φ.symm_apply_apply]
      exact hv
  have hf1_ne : f1.coeff.support.Nonempty := by
    rw [hf1_supp]; exact hne.image φ
  have hlast_inj : ∀ a ∈ f1.coeff.support, ∀ b ∈ f1.coeff.support,
      a (Fin.last n) = b (Fin.last n) → a = b := by
    intro a ha b hb hlast
    rw [hf1_supp, Finset.mem_image] at ha hb
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    congr 1
    have hδ : v - w = 0 := by
      apply base_B_eq_zero hB_pos (v - w)
      · intro i
        have hvi := hbound v hv i
        have hwi := hbound w hw i
        have : |v i - w i| ≤ |v i| + |w i| := abs_sub (v i) (w i)
        change |v i - w i| < B
        omega
      · have hlast' : v (Fin.last n) + ∑ j : Fin n, B ^ (j.1 + 1) * v j.castSucc =
            w (Fin.last n) + ∑ j : Fin n, B ^ (j.1 + 1) * w j.castSucc := by
          simpa [φ, φFun] using hlast
        have : (v (Fin.last n) - w (Fin.last n)) +
            ∑ j : Fin n, B ^ (j.1 + 1) * (v j.castSucc - w j.castSucc) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          linarith
        exact this
    exact sub_eq_zero.mp hδ
  let mMin : ℤ := f1.coeff.support.inf' hf1_ne (fun v => v (Fin.last n))
  let mMax : ℤ := f1.coeff.support.sup' hf1_ne (fun v => v (Fin.last n))
  obtain ⟨vMin, hvMin_supp, hvMin_eq'⟩ :=
    Finset.exists_mem_eq_inf' hf1_ne (fun v => v (Fin.last n))
  have hvMin_eq : vMin (Fin.last n) = mMin := hvMin_eq'.symm
  obtain ⟨vMax, hvMax_supp, hvMax_eq'⟩ :=
    Finset.exists_mem_eq_sup' hf1_ne (fun v => v (Fin.last n))
  have hvMax_eq : vMax (Fin.last n) = mMax := hvMax_eq'.symm
  have hmMin_le : ∀ v ∈ f1.coeff.support, mMin ≤ v (Fin.last n) :=
    fun v hv => Finset.inf'_le (fun v => v (Fin.last n)) hv
  have hle_mMax : ∀ v ∈ f1.coeff.support, v (Fin.last n) ≤ mMax :=
    fun v hv => Finset.le_sup' (fun v => v (Fin.last n)) hv
  let A := TorusRing k n
  let S := Polynomial A
  let SX := Localization.Away (Polynomial.X : S)
  let g0 : S := ∑ v ∈ f1.coeff.support,
    Polynomial.C (AddMonoidAlgebra.single (Fin.init v) (f1.coeff v)) *
      Polynomial.X ^ (v (Fin.last n) - mMin).toNat
  let d : ℕ := (mMax - mMin).toNat
  have hg0_coeff : ∀ t : ℕ, g0.coeff t =
      ∑ v ∈ f1.coeff.support.filter (fun v => (v (Fin.last n) - mMin).toNat = t),
        AddMonoidAlgebra.single (Fin.init v) (f1.coeff v) := by
    intro t
    change (∑ v ∈ f1.coeff.support,
      Polynomial.C (AddMonoidAlgebra.single (Fin.init v) (f1.coeff v)) *
        Polynomial.X ^ (v (Fin.last n) - mMin).toNat).coeff t = _
    rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : t = (v (Fin.last n) - mMin).toNat
    · simp [h]
    · simp [h, Ne.symm h]
  have hfilter_eq : ∀ v0 ∈ f1.coeff.support,
      f1.coeff.support.filter
        (fun v => (v (Fin.last n) - mMin).toNat = (v0 (Fin.last n) - mMin).toNat) = {v0} := by
    intro v0 hv0
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hdeg⟩
      have h1 : 0 ≤ v (Fin.last n) - mMin := sub_nonneg.mpr (hmMin_le v hv)
      have h2 : 0 ≤ v0 (Fin.last n) - mMin := sub_nonneg.mpr (hmMin_le v0 hv0)
      have h3 : v (Fin.last n) - mMin = v0 (Fin.last n) - mMin := by
        have hcast : ((v (Fin.last n) - mMin).toNat : ℤ) =
            ((v0 (Fin.last n) - mMin).toNat : ℤ) := congrArg Nat.cast hdeg
        rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hcast
      exact hlast_inj v hv v0 hv0 (by omega)
    · rintro rfl; exact ⟨hv0, rfl⟩
  have hg0_coeff0 : g0.coeff 0 = AddMonoidAlgebra.single (Fin.init vMin) (f1.coeff vMin) := by
    have h0 : (vMin (Fin.last n) - mMin).toNat = 0 := by rw [hvMin_eq, sub_self]; rfl
    rw [hg0_coeff 0, ← h0, hfilter_eq vMin hvMin_supp, Finset.sum_singleton]
  have hg0_coeffd : g0.coeff d = AddMonoidAlgebra.single (Fin.init vMax) (f1.coeff vMax) := by
    have hd : (vMax (Fin.last n) - mMin).toNat = d := by rw [hvMax_eq]
    rw [hg0_coeff d, ← hd, hfilter_eq vMax hvMax_supp, Finset.sum_singleton]
  have hg0_coeff_gt : ∀ t : ℕ, d < t → g0.coeff t = 0 := by
    intro t ht
    rw [hg0_coeff t]
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨hv_supp, htv⟩ := Finset.mem_filter.mp hv
    have hle : v (Fin.last n) ≤ mMax := hle_mMax v hv_supp
    have h1 : (v (Fin.last n) - mMin).toNat ≤ (mMax - mMin).toNat := by omega
    omega
  have hsingle_unit : ∀ (a : Fin n → ℤ) (c : k), c ≠ 0 →
      IsUnit (AddMonoidAlgebra.single a c : A) := by
    intro a c hc
    refine ⟨⟨AddMonoidAlgebra.single a c, AddMonoidAlgebra.single (-a) c⁻¹, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl
    · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, inv_mul_cancel₀ hc]; rfl
  have hcMin_ne : f1.coeff vMin ≠ 0 := Finsupp.mem_support_iff.mp hvMin_supp
  have hcMax_ne : f1.coeff vMax ≠ 0 := Finsupp.mem_support_iff.mp hvMax_supp
  have hunit0 : IsUnit (g0.coeff 0) := by
    rw [hg0_coeff0]; exact hsingle_unit _ _ hcMin_ne
  have hunitd : IsUnit (g0.coeff d) := by
    rw [hg0_coeffd]; exact hsingle_unit _ _ hcMax_ne
  have hg0_natDegree : g0.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hg0_coeff_gt
    · apply Polynomial.le_natDegree_of_ne_zero
      intro h0
      rw [h0] at hunitd
      exact not_isUnit_zero hunitd
  have hg0_lc_unit : IsUnit g0.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hg0_natDegree]; exact hunitd
  obtain ⟨uLead, huLead⟩ := hg0_lc_unit
  let g : S := Polynomial.C ((uLead⁻¹ : Aˣ) : A) * g0
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hlc : g0.coeff d = (uLead : A) := by
      rw [← hg0_natDegree]; exact huLead.symm
    have hdeg : g.natDegree = d := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro t ht
        change (Polynomial.C ((uLead⁻¹ : Aˣ) : A) * g0).coeff t = 0
        rw [Polynomial.coeff_C_mul, hg0_coeff_gt t ht, mul_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        change (Polynomial.C ((uLead⁻¹ : Aˣ) : A) * g0).coeff d ≠ 0
        rw [Polynomial.coeff_C_mul, hlc, Units.inv_mul]
        exact one_ne_zero
    rw [hdeg]
    change (Polynomial.C ((uLead⁻¹ : Aˣ) : A) * g0).coeff d = 1
    rw [Polynomial.coeff_C_mul, hlc, Units.inv_mul]
  have hg_coeff0_unit : IsUnit (g.coeff 0) := by
    change IsUnit ((Polynomial.C ((uLead⁻¹ : Aˣ) : A) * g0).coeff 0)
    rw [Polynomial.coeff_C_mul]
    exact (Units.isUnit uLead⁻¹).mul hunit0
  let uX : SXˣ := (IsLocalization.Away.algebraMap_isUnit (S := SX) (Polynomial.X : S)).unit
  let uCLead : SXˣ := Units.map ((algebraMap S SX).comp Polynomial.C).toMonoidHom uLead
  let w : SXˣ := uX ^ mMin * uCLead
  refine ⟨Φ, g, w, hg_monic, hg_coeff0_unit, ?_⟩
  have hf1_sum : f1 = ∑ v ∈ f1.coeff.support, AddMonoidAlgebra.single v (f1.coeff v) := by
    apply AddMonoidAlgebra.coeff_injective
    ext a
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases ha : a ∈ f1.coeff.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hba.symm]
      · intro h; exact absurd ha h
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp ha
      · intro b hb
        have hba : b ≠ a := fun h => ha (h ▸ hb)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hba.symm]
  change torusRingSuccEquiv k n f1 = (w : SX) * algebraMap S SX g
  have hwg : (w : SX) * algebraMap S SX g = ((uX ^ mMin : SXˣ) : SX) * algebraMap S SX g0 := by
    simp only [w, g, Units.val_mul, map_mul, uCLead, Units.coe_map]
    change ((uX ^ mMin : SXˣ) : SX) * algebraMap S SX (Polynomial.C (uLead : A)) *
        (algebraMap S SX (Polynomial.C ((uLead⁻¹ : Aˣ) : A)) * algebraMap S SX g0) = _
    have hmul : algebraMap S SX (Polynomial.C (uLead : A)) *
        algebraMap S SX (Polynomial.C ((uLead⁻¹ : Aˣ) : A)) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    calc ((uX ^ mMin : SXˣ) : SX) * algebraMap S SX (Polynomial.C (uLead : A)) *
          (algebraMap S SX (Polynomial.C ((uLead⁻¹ : Aˣ) : A)) * algebraMap S SX g0)
        = ((uX ^ mMin : SXˣ) : SX) *
            (algebraMap S SX (Polynomial.C (uLead : A)) *
              algebraMap S SX (Polynomial.C ((uLead⁻¹ : Aˣ) : A))) *
            algebraMap S SX g0 := by ring
      _ = ((uX ^ mMin : SXˣ) : SX) * algebraMap S SX g0 := by rw [hmul, mul_one]
  rw [hwg]
  conv_lhs => rw [hf1_sum]
  rw [map_sum]
  simp only [g0, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [torusRingSuccEquiv_single k n v (f1.coeff v), map_mul, map_pow]
  have hnonneg : 0 ≤ v (Fin.last n) - mMin := sub_nonneg.mpr (hmMin_le v hv)
  have hpow : algebraMap S SX Polynomial.X ^ (v (Fin.last n) - mMin).toNat =
      ((uX ^ (v (Fin.last n) - mMin) : SXˣ) : SX) := by
    have hXeq : algebraMap S SX Polynomial.X = (uX : SX) :=
      (IsLocalization.Away.algebraMap_isUnit (S := SX) (Polynomial.X : S)).unit_spec.symm
    rw [hXeq]
    have h1 : (v (Fin.last n) - mMin) = ((v (Fin.last n) - mMin).toNat : ℤ) :=
      (Int.toNat_of_nonneg hnonneg).symm
    conv_rhs => rw [h1, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hpow]
  have hzpow : ((uX ^ (v (Fin.last n)) : SXˣ) : SX) =
      ((uX ^ mMin : SXˣ) : SX) * ((uX ^ (v (Fin.last n) - mMin) : SXˣ) : SX) := by
    rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
  rw [hzpow]
  ring

/-! ### Section 3: Step 1 -- Generic Trivialization over an Integral Domain -/

lemma generic_trivialization {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (r : ℕ) (f : R) (_ : f ≠ 0) (u : (Fin r → R) →ₗ[R] M) (v : M →ₗ[R] (Fin r → R)),
      v.comp u = f • LinearMap.id ∧ u.comp v = f • LinearMap.id := by
  let K := FractionRing R
  obtain ⟨s, ι, π, hπ⟩ := exists_retraction_of_finite_projective (R := R) (M := M)
  have _ : Module.Finite K (K ⊗[R] M) := inferInstance
  let r := Module.finrank K (K ⊗[R] M)
  let bFin : Module.Basis (Fin r) K (K ⊗[R] M) := Module.finBasis K (K ⊗[R] M)
  have hex_lift : ∀ i : Fin r, ∃ (d : R) (_ : d ≠ 0) (m : M),
      (algebraMap R K d) • bFin i = (1 : K) ⊗ₜ[R] m := by
    intro i
    induction (bFin i) using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | tmul c m =>
      obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) c
      have hden_ne : (den : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
      refine ⟨den, hden_ne, num • m, ?_⟩
      rw [← hden, TensorProduct.smul_tmul', smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul]
      rw [mul_comm (den : R) num, IsLocalization.mk'_mul_cancel_right]
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
    | add x y ihx ihy =>
      obtain ⟨d1, hd1, m1, h1⟩ := ihx
      obtain ⟨d2, hd2, m2, h2⟩ := ihy
      refine ⟨d1 * d2, mul_ne_zero hd1 hd2, d2 • m1 + d1 • m2, ?_⟩
      rw [map_mul, smul_add]
      have hx' : (algebraMap R K d1 * algebraMap R K d2) • x =
          (algebraMap R K d2) • ((1 : K) ⊗ₜ[R] m1) := by
        rw [mul_comm, mul_smul, h1]
      have hy' : (algebraMap R K d1 * algebraMap R K d2) • y =
          (algebraMap R K d1) • ((1 : K) ⊗ₜ[R] m2) := by
        rw [mul_smul, h2]
      rw [hx', hy', TensorProduct.tmul_add]
      congr 1
      · rw [TensorProduct.tmul_smul]; exact algebraMap_smul K d2 ((1 : K) ⊗ₜ[R] m1)
      · rw [TensorProduct.tmul_smul]; exact algebraMap_smul K d1 ((1 : K) ⊗ₜ[R] m2)
  choose d_i hd_i m_i hm_i using hex_lift
  let d0 : R := ∏ i : Fin r, d_i i
  have hd0 : d0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd_i i
  let c_i : Fin r → R := fun i => ∏ j ∈ Finset.univ.erase i, d_i j
  have hdc : ∀ i : Fin r, c_i i * d_i i = d0 := fun i => by
    simp only [c_i, d0]
    rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  let u : (Fin r → R) →ₗ[R] M :=
    { toFun := fun x => ∑ i : Fin r, x i • (c_i i • m_i i)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
          mul_assoc] }
  let uK : (K ⊗[R] (Fin r → R)) →ₗ[K] (K ⊗[R] M) := u.baseChange K
  let stdInvBilin : K →ₗ[R] (Fin r → R) →ₗ[R] (Fin r → K) :=
    { toFun := fun c =>
        { toFun := fun v i => c * algebraMap R K (v i)
          map_add' := fun v w => by ext i; simp [mul_add]
          map_smul' := fun a v => by
            ext i
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
            ring }
      map_add' := fun c1 c2 => by
        apply LinearMap.ext; intro v; ext i; simp [add_mul]
      map_smul' := fun a c => by
        apply LinearMap.ext; intro v; ext i
        change (a • c) * algebraMap R K (v i) = a • (c * algebraMap R K (v i))
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }
  let stdInv : (K ⊗[R] (Fin r → R)) →ₗ[K] (Fin r → K) :=
    { toFun := TensorProduct.lift stdInvBilin
      map_add' := map_add _
      map_smul' := fun c t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a v =>
          ext i
          simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul, stdInvBilin,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, RingHom.id_apply]
          ring
        | add x y ihx ihy =>
          simp only [smul_add, map_add, ihx, ihy] }
  let stdEquiv : (Fin r → K) ≃ₗ[K] (K ⊗[R] (Fin r → R)) :=
    { toFun := fun x => ∑ i : Fin r, x i ⊗ₜ[R] Pi.single i (1 : R)
      invFun := stdInv
      map_add' := fun x y => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
          TensorProduct.smul_tmul']
      left_inv := fun x => by
        ext j
        simp only [stdInv, stdInvBilin, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          TensorProduct.lift.tmul, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ j) h
      right_inv := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul c v =>
          simp only [stdInv, stdInvBilin, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
          have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : R) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.tmul_smul, ← algebraMap_smul K, TensorProduct.smul_tmul', smul_eq_mul,
            mul_comm]
        | add x y ihx ihy =>
          change ∑ i : Fin r, stdInv (x + y) i ⊗ₜ[R] Pi.single i (1 : R) = x + y
          rw [map_add]
          simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) ihx ihy }
  have huK_basis : ∀ i : Fin r, uK (stdEquiv (Pi.single i 1)) = (algebraMap R K d0) • bFin i := by
    intro i
    simp only [stdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, uK, LinearMap.baseChange_tmul]
      have hui : u (Pi.single i 1) = c_i i • m_i i := by
        simp only [u, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hui, ← hdc i, map_mul, mul_smul, hm_i i, TensorProduct.tmul_smul, ← algebraMap_smul K]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hd0K : algebraMap R K d0 ≠ 0 := by
    intro h0
    exact hd0 (FaithfulSMul.algebraMap_injective R K (by simpa using h0))
  let uK_inv : (K ⊗[R] M) →ₗ[K] (K ⊗[R] (Fin r → R)) :=
    (stdEquiv.toLinearMap).comp ((algebraMap R K d0)⁻¹ • bFin.equivFun.toLinearMap)
  have hbFin_self : ∀ i : Fin r, bFin.equivFun (bFin i) = Pi.single i 1 := fun i => by
    ext j
    simp [Pi.single_apply, eq_comm]
  have huK_left : uK_inv.comp uK = LinearMap.id := by
    apply LinearMap.ext
    intro t
    have ht : t = stdEquiv (stdEquiv.symm t) := (stdEquiv.apply_symm_apply t).symm
    rw [ht]
    let x := stdEquiv.symm t
    have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change uK_inv (uK (stdEquiv x)) = stdEquiv x
    rw [hx, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, huK_basis i]
    congr 1
    simp only [uK_inv, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      map_smul, hbFin_self i, smul_smul, mul_inv_cancel₀ hd0K, one_smul]
  have huK_right : uK.comp uK_inv = LinearMap.id := by
    apply bFin.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, uK_inv, LinearMap.smul_apply,
      LinearEquiv.coe_coe, hbFin_self i, map_smul, huK_basis i, smul_smul,
      inv_mul_cancel₀ hd0K, one_smul]
  let gMat : Fin s → Fin r → K := fun j =>
    stdEquiv.symm (uK_inv (π.baseChange K ((1 : K) ⊗ₜ[R] Pi.single j (1 : R))))
  have hex_mat : ∀ (j : Fin s) (i : Fin r), ∃ (num den : R) (_ : den ≠ 0),
      algebraMap R K den * gMat j i = algebraMap R K num := by
    intro j i
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (gMat j i)
    refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
    rw [← hden, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm (den : R) num,
      IsLocalization.mk'_mul_cancel_right]
  choose numM denM hdenM hmat using hex_mat
  let f : R := ∏ p : Fin s × Fin r, denM p.1 p.2
  have hf_ne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hdenM p.1 p.2
  let aM : Fin s → Fin r → R := fun j i =>
    (∏ p ∈ Finset.univ.erase (j, i), denM p.1 p.2) * numM j i
  have haM : ∀ j i, algebraMap R K (aM j i) = algebraMap R K f * gMat j i := by
    intro j i
    simp only [aM, map_mul]
    rw [← hmat j i, ← mul_assoc, ← map_mul]
    congr 2
    simp only [f]
    rw [mul_comm]
    exact Finset.mul_prod_erase Finset.univ (fun p : Fin s × Fin r => denM p.1 p.2)
      (Finset.mem_univ (j, i))
  let v0 : (Fin s → R) →ₗ[R] (Fin r → R) :=
    { toFun := fun x i => ∑ j : Fin s, x j * aM j i
      map_add' := fun x y => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [Finset.mul_sum, mul_assoc] }
  let v : M →ₗ[R] (Fin r → R) := v0.comp ι
  have hvK : v.baseChange K = (algebraMap R K f) • uK_inv := by
    have hv0K : v0.baseChange K = (algebraMap R K f) • (uK_inv.comp (π.baseChange K)) := by
      apply LinearMap.restrictScalars_injective R
      apply TensorProduct.ext'
      intro c x
      change v0.baseChange K (c ⊗ₜ[R] x) =
        ((algebraMap R K f) • (uK_inv.comp (π.baseChange K))) (c ⊗ₜ[R] x)
      have hx : x = ∑ j : Fin s, x j • Pi.single j (1 : R) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      congr 1
      have hct : c ⊗ₜ[R] (Pi.single j (1 : R) : Fin s → R) =
          c • ((1 : K) ⊗ₜ[R] (Pi.single j (1 : R) : Fin s → R)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hct, map_smul, map_smul]
      congr 1
      apply stdEquiv.symm.injective
      ext i
      simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
        map_smul, Pi.smul_apply, smul_eq_mul]
      change (1 : K) * algebraMap R K (v0 (Pi.single j 1) i) = algebraMap R K f * gMat j i
      rw [one_mul]
      have hv0j : v0 (Pi.single j 1) i = aM j i := by
        simp only [v0, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hv0j, haM j i]
    have hcomp : v.baseChange K = (v0.baseChange K).comp (ι.baseChange K) :=
      LinearMap.baseChange_comp ι v0
    rw [hcomp, hv0K, LinearMap.smul_comp, LinearMap.comp_assoc, ← LinearMap.baseChange_comp, hπ,
      LinearMap.baseChange_id, LinearMap.comp_id]
  have hvu : v.comp u = f • LinearMap.id := by
    apply LinearMap.ext
    intro x
    ext i
    apply FaithfulSMul.algebraMap_injective R K
    have h1 : (v.comp u).baseChange K ((1 : K) ⊗ₜ[R] x) =
        ((f • (LinearMap.id : (Fin r → R) →ₗ[R] (Fin r → R))).baseChange K) ((1 : K) ⊗ₜ[R] x) := by
      rw [LinearMap.baseChange_comp, hvK, LinearMap.smul_comp]
      change ((algebraMap R K f) • (uK_inv.comp uK)) ((1 : K) ⊗ₜ[R] x) = _
      rw [huK_left]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.baseChange_tmul,
        TensorProduct.tmul_smul, algebraMap_smul K]
    have h2 := congrFun (congrArg stdEquiv.symm h1) i
    simpa [stdEquiv, stdInv, stdInvBilin, LinearMap.baseChange_tmul, Algebra.smul_def] using h2
  have huv : u.comp v = f • LinearMap.id := by
    apply LinearMap.ext
    intro m
    have h1 : (u.comp v).baseChange K ((1 : K) ⊗ₜ[R] m) =
        (algebraMap R K f) • ((1 : K) ⊗ₜ[R] m) := by
      rw [LinearMap.baseChange_comp, hvK, LinearMap.comp_smul]
      change ((algebraMap R K f) • (uK.comp uK_inv)) ((1 : K) ⊗ₜ[R] m) = _
      rw [huK_right]
      simp
    have h2 : (1 : K) ⊗ₜ[R] ((u.comp v) m) = (1 : K) ⊗ₜ[R] (f • m) := by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K]
      simpa [LinearMap.baseChange_tmul] using h1
    have h3 : (1 : K) ⊗ₜ[R] (ι ((u.comp v) m)) = (1 : K) ⊗ₜ[R] (ι (f • m)) := by
      have := congrArg (ι.baseChange K) h2
      simpa [LinearMap.baseChange_tmul] using this
    have h4 : ι ((u.comp v) m) = ι (f • m) := by
      ext j
      apply FaithfulSMul.algebraMap_injective R K
      let evalS : K →ₗ[R] (Fin s → R) →ₗ[R] (Fin s → K) :=
        { toFun := fun c =>
            { toFun := fun w l => c * algebraMap R K (w l)
              map_add' := fun w1 w2 => by ext l; simp [mul_add]
              map_smul' := fun a w => by
                ext l
                simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
                ring }
          map_add' := fun c1 c2 => by
            apply LinearMap.ext; intro w; ext l; simp [add_mul]
          map_smul' := fun a c => by
            apply LinearMap.ext; intro w; ext l
            change (a • c) * algebraMap R K (w l) = a • (c * algebraMap R K (w l))
            rw [Algebra.smul_def, Algebra.smul_def]
            ring }
      have hj := congrFun (congrArg (TensorProduct.lift evalS) h3) j
      simpa [evalS, Algebra.smul_def] using hj
    have h5 : π (ι ((u.comp v) m)) = π (ι (f • m)) := congrArg π h4
    have hx : π (ι ((u.comp v) m)) = (u.comp v) m := LinearMap.congr_fun hπ _
    have hy : π (ι (f • m)) = f • m := LinearMap.congr_fun hπ _
    rw [hx, hy] at h5
    exact h5
  exact ⟨r, f, hf_ne, u, v, hvu, huv⟩

/-! ### Section 4: Step 3 -- Global Milnor Patching along a Comaximal Pair -/

/-- Helper: Localization.Away s →+* Localization.Away (s * t). -/
noncomputable def awayToAwayMulLeft {S : Type} [CommRing S] (s t : S) :
    Localization.Away s →+* Localization.Away (s * t) :=
  IsLocalization.Away.lift (x := s) (g := algebraMap S (Localization.Away (s * t)))
    (isUnit_of_mul_isUnit_left
      (by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (s * t)))

/-- Helper: Localization.Away t →+* Localization.Away (s * t). -/
noncomputable def awayToAwayMulRight {S : Type} [CommRing S] (s t : S) :
    Localization.Away t →+* Localization.Away (s * t) :=
  IsLocalization.Away.lift (x := t) (g := algebraMap S (Localization.Away (s * t)))
    (isUnit_of_mul_isUnit_right
      (by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (s * t)))

lemma awayToAwayMulLeft_algebraMap {S : Type} [CommRing S] (s t a : S) :
    awayToAwayMulLeft s t (algebraMap S (Localization.Away s) a) =
      algebraMap S (Localization.Away (s * t)) a :=
  IsLocalization.lift_eq _ a

lemma awayToAwayMulRight_algebraMap {S : Type} [CommRing S] (s t a : S) :
    awayToAwayMulRight s t (algebraMap S (Localization.Away t) a) =
      algebraMap S (Localization.Away (s * t)) a :=
  IsLocalization.lift_eq _ a

lemma awayToAwayMulLeft_injective {S : Type} [CommRing S] [IsDomain S]
    {s t : S} (hs : s ≠ 0) (ht : t ≠ 0) :
    Function.Injective (awayToAwayMulLeft s t) := by
  have hst : Submonoid.powers (s * t) ≤ nonZeroDivisors S := by
    rintro _ ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m (mul_ne_zero hs ht))
  have hinj : Function.Injective (algebraMap S (Localization.Away (s * t))) :=
    IsLocalization.injective (Localization.Away (s * t)) hst
  intro x y hxy
  obtain ⟨⟨a, ⟨u, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  obtain ⟨⟨b, ⟨v, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
  let sm : Submonoid.powers s := ⟨s ^ m, m, rfl⟩
  let sn : Submonoid.powers s := ⟨s ^ n, n, rfl⟩
  have hmul : algebraMap S (Localization.Away (s * t)) (a * s ^ n) =
      algebraMap S (Localization.Away (s * t)) (b * s ^ m) := by
    have hx : awayToAwayMulLeft s t (IsLocalization.mk' (Localization.Away s) a sm) *
        algebraMap S (Localization.Away (s * t)) (s ^ m) =
        algebraMap S (Localization.Away (s * t)) a := by
      rw [← awayToAwayMulLeft_algebraMap s t (s ^ m), ← map_mul,
        IsLocalization.mk'_spec (Localization.Away s) a sm,
        awayToAwayMulLeft_algebraMap]
    have hy : awayToAwayMulLeft s t (IsLocalization.mk' (Localization.Away s) b sn) *
        algebraMap S (Localization.Away (s * t)) (s ^ n) =
        algebraMap S (Localization.Away (s * t)) b := by
      rw [← awayToAwayMulLeft_algebraMap s t (s ^ n), ← map_mul,
        IsLocalization.mk'_spec (Localization.Away s) b sn,
        awayToAwayMulLeft_algebraMap]
    calc algebraMap S (Localization.Away (s * t)) (a * s ^ n)
        = algebraMap S (Localization.Away (s * t)) a *
            algebraMap S (Localization.Away (s * t)) (s ^ n) := map_mul _ _ _
      _ = awayToAwayMulLeft s t (IsLocalization.mk' (Localization.Away s) a sm) *
            algebraMap S (Localization.Away (s * t)) (s ^ m) *
            algebraMap S (Localization.Away (s * t)) (s ^ n) := by rw [hx]
      _ = awayToAwayMulLeft s t (IsLocalization.mk' (Localization.Away s) b sn) *
            algebraMap S (Localization.Away (s * t)) (s ^ n) *
            algebraMap S (Localization.Away (s * t)) (s ^ m) := by rw [hxy]; ring
      _ = algebraMap S (Localization.Away (s * t)) b *
            algebraMap S (Localization.Away (s * t)) (s ^ m) := by rw [hy]
      _ = algebraMap S (Localization.Away (s * t)) (b * s ^ m) := (map_mul _ _ _).symm
  have hab : s ^ n * a = s ^ m * b := by
    have := hinj hmul; linear_combination this
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap S (Localization.Away s)) hab

lemma awayToAwayMulRight_injective {S : Type} [CommRing S] [IsDomain S]
    {s t : S} (hs : s ≠ 0) (ht : t ≠ 0) :
    Function.Injective (awayToAwayMulRight s t) := by
  have hst : Submonoid.powers (s * t) ≤ nonZeroDivisors S := by
    rintro _ ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m (mul_ne_zero hs ht))
  have hinj : Function.Injective (algebraMap S (Localization.Away (s * t))) :=
    IsLocalization.injective (Localization.Away (s * t)) hst
  intro x y hxy
  obtain ⟨⟨a, ⟨u, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) x
  obtain ⟨⟨b, ⟨v, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  let tm : Submonoid.powers t := ⟨t ^ m, m, rfl⟩
  let tn : Submonoid.powers t := ⟨t ^ n, n, rfl⟩
  have hmul : algebraMap S (Localization.Away (s * t)) (a * t ^ n) =
      algebraMap S (Localization.Away (s * t)) (b * t ^ m) := by
    have hx : awayToAwayMulRight s t (IsLocalization.mk' (Localization.Away t) a tm) *
        algebraMap S (Localization.Away (s * t)) (t ^ m) =
        algebraMap S (Localization.Away (s * t)) a := by
      rw [← awayToAwayMulRight_algebraMap s t (t ^ m), ← map_mul,
        IsLocalization.mk'_spec (Localization.Away t) a tm,
        awayToAwayMulRight_algebraMap]
    have hy : awayToAwayMulRight s t (IsLocalization.mk' (Localization.Away t) b tn) *
        algebraMap S (Localization.Away (s * t)) (t ^ n) =
        algebraMap S (Localization.Away (s * t)) b := by
      rw [← awayToAwayMulRight_algebraMap s t (t ^ n), ← map_mul,
        IsLocalization.mk'_spec (Localization.Away t) b tn,
        awayToAwayMulRight_algebraMap]
    calc algebraMap S (Localization.Away (s * t)) (a * t ^ n)
        = algebraMap S (Localization.Away (s * t)) a *
            algebraMap S (Localization.Away (s * t)) (t ^ n) := map_mul _ _ _
      _ = awayToAwayMulRight s t (IsLocalization.mk' (Localization.Away t) a tm) *
            algebraMap S (Localization.Away (s * t)) (t ^ m) *
            algebraMap S (Localization.Away (s * t)) (t ^ n) := by rw [hx]
      _ = awayToAwayMulRight s t (IsLocalization.mk' (Localization.Away t) b tn) *
            algebraMap S (Localization.Away (s * t)) (t ^ n) *
            algebraMap S (Localization.Away (s * t)) (t ^ m) := by rw [hxy]; ring
      _ = algebraMap S (Localization.Away (s * t)) b *
            algebraMap S (Localization.Away (s * t)) (t ^ m) := by rw [hy]
      _ = algebraMap S (Localization.Away (s * t)) (b * t ^ m) := (map_mul _ _ _).symm
  have hab : t ^ n * a = t ^ m * b := by
    have := hinj hmul; linear_combination this
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap S (Localization.Away t)) hab

lemma exists_mul_pow_eq_awayToAwayMulRight {S : Type} [CommRing S] (s t : S)
    (z : Localization.Away (s * t)) :
    ∃ (N : ℕ) (y : Localization.Away t),
      algebraMap S (Localization.Away (s * t)) (s ^ N) * z = awayToAwayMulRight s t y := by
  obtain ⟨⟨a, ⟨u, N, rfl⟩⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers (s * t)) z
  let tN : Submonoid.powers t := ⟨t ^ N, N, rfl⟩
  let stN : Submonoid.powers (s * t) := ⟨(s * t) ^ N, N, rfl⟩
  have hz' : IsLocalization.mk' (Localization.Away (s * t)) a stN = z := hz
  refine ⟨N, IsLocalization.mk' (Localization.Away t) a tN, ?_⟩
  have h1 : algebraMap S (Localization.Away (s * t)) ((s * t) ^ N) * z =
      algebraMap S (Localization.Away (s * t)) a := by
    rw [← hz']
    exact IsLocalization.mk'_spec' (Localization.Away (s * t)) a stN
  have h2 : awayToAwayMulRight s t (IsLocalization.mk' (Localization.Away t) a tN) *
      algebraMap S (Localization.Away (s * t)) (t ^ N) =
      algebraMap S (Localization.Away (s * t)) a := by
    rw [← awayToAwayMulRight_algebraMap s t (t ^ N), ← map_mul,
      IsLocalization.mk'_spec (Localization.Away t) a tN,
      awayToAwayMulRight_algebraMap]
  have ht_unit : IsUnit (algebraMap S (Localization.Away (s * t)) (t ^ N)) := by
    rw [map_pow]
    exact (isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t))).pow N
  apply ht_unit.mul_right_cancel
  calc algebraMap S (Localization.Away (s * t)) (s ^ N) * z *
        algebraMap S (Localization.Away (s * t)) (t ^ N)
      = algebraMap S (Localization.Away (s * t)) (s ^ N) *
          algebraMap S (Localization.Away (s * t)) (t ^ N) * z := by ring
    _ = algebraMap S (Localization.Away (s * t)) ((s * t) ^ N) * z := by
          rw [← map_mul, mul_pow]
    _ = algebraMap S (Localization.Away (s * t)) a := h1
    _ = awayToAwayMulRight s t (IsLocalization.mk' (Localization.Away t) a tN) *
          algebraMap S (Localization.Away (s * t)) (t ^ N) := h2.symm

lemma exists_mul_pow_eq_awayToAwayMulLeft {S : Type} [CommRing S] (s t : S)
    (z : Localization.Away (s * t)) :
    ∃ (N : ℕ) (w : Localization.Away s),
      algebraMap S (Localization.Away (s * t)) (t ^ N) * z = awayToAwayMulLeft s t w := by
  obtain ⟨⟨a, ⟨u, N, rfl⟩⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers (s * t)) z
  let sN : Submonoid.powers s := ⟨s ^ N, N, rfl⟩
  let stN : Submonoid.powers (s * t) := ⟨(s * t) ^ N, N, rfl⟩
  have hz' : IsLocalization.mk' (Localization.Away (s * t)) a stN = z := hz
  refine ⟨N, IsLocalization.mk' (Localization.Away s) a sN, ?_⟩
  have h1 : algebraMap S (Localization.Away (s * t)) ((s * t) ^ N) * z =
      algebraMap S (Localization.Away (s * t)) a := by
    rw [← hz']
    exact IsLocalization.mk'_spec' (Localization.Away (s * t)) a stN
  have h2 : awayToAwayMulLeft s t (IsLocalization.mk' (Localization.Away s) a sN) *
      algebraMap S (Localization.Away (s * t)) (s ^ N) =
      algebraMap S (Localization.Away (s * t)) a := by
    rw [← awayToAwayMulLeft_algebraMap s t (s ^ N), ← map_mul,
      IsLocalization.mk'_spec (Localization.Away s) a sN,
      awayToAwayMulLeft_algebraMap]
  have hs_unit : IsUnit (algebraMap S (Localization.Away (s * t)) (s ^ N)) := by
    rw [map_pow]
    exact (isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t))).pow N
  apply hs_unit.mul_right_cancel
  calc algebraMap S (Localization.Away (s * t)) (t ^ N) * z *
        algebraMap S (Localization.Away (s * t)) (s ^ N)
      = algebraMap S (Localization.Away (s * t)) (s ^ N) *
          algebraMap S (Localization.Away (s * t)) (t ^ N) * z := by ring
    _ = algebraMap S (Localization.Away (s * t)) ((s * t) ^ N) * z := by
          rw [← map_mul, mul_pow]
    _ = algebraMap S (Localization.Away (s * t)) a := h1
    _ = awayToAwayMulLeft s t (IsLocalization.mk' (Localization.Away s) a sN) *
          algebraMap S (Localization.Away (s * t)) (s ^ N) := h2.symm

/-- Helper: explicit `S`-linear equivalence `S ⊗[R] (Fin s → R) ≃ₗ[S] (Fin s → S)`. -/
noncomputable def tensorPiEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (s : ℕ) :
    (S ⊗[R] (Fin s → R)) ≃ₗ[S] (Fin s → S) := by
  let bilin : S →ₗ[R] (Fin s → R) →ₗ[R] (Fin s → S) :=
    { toFun := fun c =>
        { toFun := fun v i => c * algebraMap R S (v i)
          map_add' := fun v w => by ext i; simp [mul_add]
          map_smul' := fun a v => by
            ext i
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
            ring }
      map_add' := fun c1 c2 => by
        apply LinearMap.ext; intro v; ext i; simp [add_mul]
      map_smul' := fun a c => by
        apply LinearMap.ext; intro v; ext i
        change (a • c) * algebraMap R S (v i) = a • (c * algebraMap R S (v i))
        rw [Algebra.smul_def, Algebra.smul_def]; ring }
  let fwd : (S ⊗[R] (Fin s → R)) →ₗ[S] (Fin s → S) :=
    { toFun := TensorProduct.lift bilin
      map_add' := map_add _
      map_smul' := fun c t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a v =>
          ext i
          simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul, bilin,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, RingHom.id_apply]
          ring
        | add x y ihx ihy => simp only [smul_add, map_add, ihx, ihy] }
  refine
    { toLinearMap := fwd
      invFun := fun x => ∑ i : Fin s, x i ⊗ₜ[R] Pi.single i (1 : R)
      left_inv := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul c v =>
          simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, bilin]
          have hv : v = ∑ i : Fin s, v i • Pi.single i (1 : R) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.tmul_smul, ← algebraMap_smul S (v i), TensorProduct.smul_tmul',
            smul_eq_mul, mul_comm]
        | add x y ihx ihy =>
          change ∑ i : Fin s, fwd (x + y) i ⊗ₜ[R] Pi.single i (1 : R) = x + y
          rw [map_add]
          simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) ihx ihy
      right_inv := fun x => by
        ext j
        simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, map_sum, TensorProduct.lift.tmul, bilin,
          Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ j) h }

/-- Helper: projective module base change is projective. -/
lemma projective_baseChange {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Module.Projective S (S ⊗[R] M) := by
  obtain ⟨s, ι, π, hπ⟩ := exists_retraction_of_finite_projective (R := R) (M := M)
  let eFin : (S ⊗[R] (Fin s → R)) ≃ₗ[S] (Fin s → S) := tensorPiEquiv s
  let ιS : (S ⊗[R] M) →ₗ[S] (Fin s → S) := eFin.toLinearMap.comp (ι.baseChange S)
  let πS : (Fin s → S) →ₗ[S] (S ⊗[R] M) := (π.baseChange S).comp eFin.symm.toLinearMap
  refine Module.Projective.of_split ιS πS ?_
  calc πS.comp ιS = (π.baseChange S).comp ((eFin.symm.toLinearMap.comp eFin.toLinearMap).comp (ι.baseChange S)) := by
        simp only [ιS, πS, LinearMap.comp_assoc]
    _ = (π.baseChange S).comp (ι.baseChange S) := by simp
    _ = (π.comp ι).baseChange S := (LinearMap.baseChange_comp ι π).symm
    _ = LinearMap.id := by rw [hπ, LinearMap.baseChange_id]

/-- Global Milnor patching for a comaximal pair `(s, t)` in an integral domain `S`. -/
lemma milnor_patching {S P : Type} [CommRing S] [IsDomain S]
    (s t : S) (hst : IsCoprime s t) (hs : s ≠ 0) (ht : t ≠ 0)
    [AddCommGroup P] [Module S P] [Module (Localization.Away s) P]
    [IsScalarTower S (Localization.Away s) P]
    [Module.Finite (Localization.Away s) P] [Module.Projective (Localization.Away s) P]
    (r : ℕ)
    (u : (Fin r → Localization.Away s) →ₗ[Localization.Away s] P)
    (v : P →ₗ[Localization.Away s] (Fin r → Localization.Away s))
    (hvu : v.comp u = (algebraMap S (Localization.Away s) t) • LinearMap.id)
    (huv : u.comp v = (algebraMap S (Localization.Away s) t) • LinearMap.id) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module S Q),
      Module.Finite S Q ∧ Module.Projective S Q ∧
      (∃ (π1 : Q →ₗ[S] P), IsLocalizedModule (Submonoid.powers s) π1) ∧
      (∃ (M : ℕ) (uQ : (Fin r → S) →ₗ[S] Q) (vQ : Q →ₗ[S] (Fin r → S)),
        vQ.comp uQ = (t ^ M) • LinearMap.id ∧ uQ.comp vQ = (t ^ M) • LinearMap.id) := by
  let Ss := Localization.Away s
  let St := Localization.Away t
  let Sst := Localization.Away (s * t)
  let lL : Ss →+* Sst := awayToAwayMulLeft s t
  let lR : St →+* Sst := awayToAwayMulRight s t
  have hlL_inj : Function.Injective lL := awayToAwayMulLeft_injective hs ht
  have hlR_inj : Function.Injective lR := awayToAwayMulRight_injective hs ht
  have ht_unit_Sst : IsUnit (algebraMap S Sst t) :=
    isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t))
  have hs_unit_Sst : IsUnit (algebraMap S Sst s) :=
    isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t))
  let QSub : Submodule S (P × (Fin r → St)) :=
    { carrier := { x | ∀ i : Fin r, lL (v x.1 i) = algebraMap S Sst t * lR (x.2 i) }
      zero_mem' := fun i => by simp
      add_mem' := fun {x y} hx hy i => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add]
        rw [hx i, hy i]
      smul_mem' := fun a {x} hx i => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
        have h1 : v (a • x.1) i = algebraMap S Ss a * v x.1 i := by
          rw [← algebraMap_smul Ss a x.1, map_smul, Pi.smul_apply, smul_eq_mul]
        have h2 : a • x.2 i = algebraMap S St a * x.2 i := Algebra.smul_def a (x.2 i)
        rw [h1, h2, map_mul, map_mul, awayToAwayMulLeft_algebraMap, awayToAwayMulRight_algebraMap,
          hx i]
        ring }
  let Q : Type := QSub
  let π1 : Q →ₗ[S] P := (LinearMap.fst S P (Fin r → St)).comp QSub.subtype
  let π2 : Q →ₗ[S] (Fin r → St) := (LinearMap.snd S P (Fin r → St)).comp QSub.subtype
  -- Prove IsLocalizedModule (Submonoid.powers s) π1
  have hπ1_loc : IsLocalizedModule (Submonoid.powers s) π1 := by
    refine
      { map_units := fun ⟨a, m, hm⟩ => by
          rw [Module.End.isUnit_iff]
          have ha_unit : IsUnit (algebraMap S Ss a) := by
            rw [← hm, map_pow]
            exact (IsLocalization.Away.algebraMap_isUnit s).pow m
          obtain ⟨ua, hua⟩ := ha_unit
          refine ⟨fun x y hxy => ?_, fun y => ⟨((ua⁻¹ : Ssˣ) : Ss) • y, ?_⟩⟩
          · change a • x = a • y at hxy
            have h1 : (ua : Ss) • x = (ua : Ss) • y := by
              rw [hua, algebraMap_smul, algebraMap_smul]; exact hxy
            calc x = ((ua⁻¹ : Ssˣ) : Ss) • ((ua : Ss) • x) := by
                  rw [smul_smul, Units.inv_mul, one_smul]
              _ = ((ua⁻¹ : Ssˣ) : Ss) • ((ua : Ss) • y) := by rw [h1]
              _ = y := by rw [smul_smul, Units.inv_mul, one_smul]
          · change a • (((ua⁻¹ : Ssˣ) : Ss) • y) = y
            rw [← algebraMap_smul Ss a, ← hua, smul_smul, Units.mul_inv, one_smul]
        surj := fun p => by
          have hex : ∀ i : Fin r, ∃ (N : ℕ) (y : St),
              algebraMap S Sst (s ^ N) * (ht_unit_Sst.unit⁻¹ : Sstˣ) * lL (v p i) = lR y := by
            intro i
            obtain ⟨N, y, hy⟩ :=
              exists_mul_pow_eq_awayToAwayMulRight s t ((ht_unit_Sst.unit⁻¹ : Sstˣ) * lL (v p i))
            refine ⟨N, y, ?_⟩
            rw [mul_assoc]; exact hy
          choose Ni yi hyi using hex
          let N : ℕ := Finset.univ.sup Ni
          let y : Fin r → St := fun i => (s ^ (N - Ni i)) • yi i
          have hmem : (s ^ N • p, y) ∈ QSub := by
            intro i
            have hle : Ni i ≤ N := Finset.le_sup (f := Ni) (Finset.mem_univ i)
            have hvp : v (s ^ N • p) i = algebraMap S Ss (s ^ N) * v p i := by
              rw [← algebraMap_smul Ss (s ^ N) p, map_smul, Pi.smul_apply, smul_eq_mul]
            rw [hvp, map_mul, awayToAwayMulLeft_algebraMap]
            have hy_eq : lR (y i) = algebraMap S Sst (s ^ (N - Ni i)) * lR (yi i) := by
              change lR ((s ^ (N - Ni i)) • yi i) = _
              rw [Algebra.smul_def, map_mul, awayToAwayMulRight_algebraMap]
            rw [hy_eq, ← hyi i]
            have hpow : algebraMap S Sst (s ^ (N - Ni i)) * algebraMap S Sst (s ^ Ni i) =
                algebraMap S Sst (s ^ N) := by
              rw [← map_mul, ← pow_add, Nat.sub_add_cancel hle]
            have htinv : algebraMap S Sst t * ((ht_unit_Sst.unit⁻¹ : Sstˣ) : Sst) = 1 := by
              have hspec : (ht_unit_Sst.unit : Sst) = algebraMap S Sst t := ht_unit_Sst.unit_spec
              calc algebraMap S Sst t * ((ht_unit_Sst.unit⁻¹ : Sstˣ) : Sst)
                  = (ht_unit_Sst.unit : Sst) * ((ht_unit_Sst.unit⁻¹ : Sstˣ) : Sst) := by rw [hspec]
                _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            calc algebraMap S Sst (s ^ N) * lL (v p i)
                = (algebraMap S Sst t * ((ht_unit_Sst.unit⁻¹ : Sstˣ) : Sst)) *
                    (algebraMap S Sst (s ^ (N - Ni i)) * algebraMap S Sst (s ^ Ni i)) *
                    lL (v p i) := by rw [htinv, one_mul, hpow]
              _ = algebraMap S Sst t *
                    (algebraMap S Sst (s ^ (N - Ni i)) *
                      (algebraMap S Sst (s ^ Ni i) * ((ht_unit_Sst.unit⁻¹ : Sstˣ) : Sst) *
                        lL (v p i))) := by ring
          exact ⟨(⟨(s ^ N • p, y), hmem⟩, ⟨s ^ N, N, rfl⟩), rfl⟩
        exists_of_eq := fun {q1 q2} hq => by
          refine ⟨1, ?_⟩
          rw [one_smul, one_smul]
          apply Subtype.ext
          apply Prod.ext
          · exact hq
          · ext i
            have h1 := q1.2 i
            have h2 := q2.2 i
            have hp : q1.1.1 = q2.1.1 := hq
            rw [hp] at h1
            have h3 : algebraMap S Sst t * lR (q1.1.2 i) = algebraMap S Sst t * lR (q2.1.2 i) :=
              h1.symm.trans h2
            exact hlR_inj (ht_unit_Sst.mul_left_cancel h3) }
  -- Prove IsLocalizedModule (Submonoid.powers t) π2
  have hπ2_loc : IsLocalizedModule (Submonoid.powers t) π2 := by
    refine
      { map_units := fun ⟨a, m, hm⟩ => by
          rw [Module.End.isUnit_iff]
          have ha_unit : IsUnit (algebraMap S St a) := by
            rw [← hm, map_pow]
            exact (IsLocalization.Away.algebraMap_isUnit t).pow m
          obtain ⟨ua, hua⟩ := ha_unit
          refine ⟨fun x y hxy => ?_, fun y => ⟨fun i => ((ua⁻¹ : Stˣ) : St) * y i, ?_⟩⟩
          · change a • x = a • y at hxy
            ext i
            have hi := congrFun hxy i
            simp only [Pi.smul_apply, Algebra.smul_def, ← hua] at hi
            exact ua.isUnit.mul_left_cancel hi
          · change a • (fun i => ((ua⁻¹ : Stˣ) : St) * y i) = y
            ext i
            simp only [Pi.smul_apply, Algebra.smul_def, ← hua, ← mul_assoc, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, one_mul]
        surj := fun y => by
          have hex : ∀ i : Fin r, ∃ (N : ℕ) (w : Ss),
              algebraMap S Sst (t ^ N) * lR (y i) = lL w := fun i =>
            exists_mul_pow_eq_awayToAwayMulLeft s t (lR (y i))
          choose Ni wi hwi using hex
          let N : ℕ := Finset.univ.sup Ni
          let w : Fin r → Ss := fun i => (t ^ (N - Ni i)) • wi i
          let p : P := u w
          have hmem : (p, (t ^ N) • y) ∈ QSub := by
            intro i
            have hle : Ni i ≤ N := Finset.le_sup (f := Ni) (Finset.mem_univ i)
            have hvp : v p i = algebraMap S Ss t * w i := by
              have := LinearMap.congr_fun hvu w
              simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at this
              have hi := congrFun this i
              simpa [p, Pi.smul_apply, smul_eq_mul] using hi
            rw [hvp, map_mul, awayToAwayMulLeft_algebraMap]
            congr 1
            have hw_eq : lL (w i) = algebraMap S Sst (t ^ (N - Ni i)) * lL (wi i) := by
              change lL ((t ^ (N - Ni i)) • wi i) = _
              rw [Algebra.smul_def, map_mul, awayToAwayMulLeft_algebraMap]
            rw [hw_eq, ← hwi i]
            have hy_eq : lR (((t ^ N) • y) i) = algebraMap S Sst (t ^ N) * lR (y i) := by
              change lR ((t ^ N) • y i) = _
              rw [Algebra.smul_def, map_mul, awayToAwayMulRight_algebraMap]
            rw [hy_eq, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
          exact ⟨(⟨(p, (t ^ N) • y), hmem⟩, ⟨t ^ N, N, rfl⟩), rfl⟩
        exists_of_eq := fun {q1 q2} hq => by
          refine ⟨⟨t, 1, pow_one t⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · have hv_eq : v q1.1.1 = v q2.1.1 := by
              ext i
              apply hlL_inj
              rw [q1.2 i, q2.2 i]
              have hyi : q1.1.2 i = q2.1.2 i := congrFun hq i
              rw [hyi]
            have huv1 := LinearMap.congr_fun huv q1.1.1
            have huv2 := LinearMap.congr_fun huv q2.1.1
            simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
              algebraMap_smul] at huv1 huv2
            change t • q1.1.1 = t • q2.1.1
            rw [← huv1, ← huv2, hv_eq]
          · change t • q1.1.2 = t • q2.1.2
            exact congrArg (t • ·) hq }
  -- Show Ideal.span {s, t} = ⊤
  have hspan : Ideal.span ({s, t} : Set S) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨a, b, hab⟩ := hst
    rw [← hab]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_insert s _)))
      (Ideal.mul_mem_left _ b (Ideal.subset_span (Set.mem_insert_of_mem s rfl)))
  -- Deduce Module.FinitePresentation S Q via of_localizationSpan
  have hQ_fp : Module.FinitePresentation S Q := by
    have hQ_fp_s : Module.FinitePresentation (Localization.Away s) (LocalizedModule.Away s Q) := by
      let e1 : LocalizedModule (Submonoid.powers s) Q ≃ₗ[Localization.Away s] P :=
        localizedModuleEquiv (Submonoid.powers s) π1
      have _ : Module.FinitePresentation (Localization.Away s) P :=
        Module.finitePresentation_of_projective (Localization.Away s) P
      exact finitePresentation_of_bijective (R := Localization.Away s) e1.symm
        (fun x y => e1.symm.map_add x y) (fun r x => e1.symm.map_smul r x) e1.symm.bijective
    have hQ_fp_t : Module.FinitePresentation (Localization.Away t) (LocalizedModule.Away t Q) := by
      let e2 : LocalizedModule (Submonoid.powers t) Q ≃ₗ[Localization.Away t] (Fin r → Localization.Away t) :=
        localizedModuleEquiv (Submonoid.powers t) π2
      exact finitePresentation_of_bijective (R := Localization.Away t) e2.symm
        (fun x y => e2.symm.map_add x y) (fun r x => e2.symm.map_smul r x) e2.symm.bijective
    refine Module.FinitePresentation.of_localizationSpan ({s, t} : Set S) hspan ?_
    rintro ⟨g, hg⟩
    rcases hg with hgs | hgt
    · subst hgs; exact hQ_fp_s
    · have hgt' : g = t := hgt; subst hgt'; exact hQ_fp_t
  have hQ_fin : Module.Finite S Q := inferInstance
  -- Deduce Module.Projective S Q via Module.projective_of_localization_maximal
  have hQ_proj : Module.Projective S Q := by
    apply Module.projective_of_localization_maximal
    intro I hI
    let RI := Localization.AtPrime I
    have hst_not : s ∉ I ∨ t ∉ I := by
      by_contra h
      push Not at h
      obtain ⟨a, b, hab⟩ := hst
      have h1 : (1 : S) ∈ I := by
        rw [← hab]
        exact I.add_mem (I.mul_mem_left a h.1) (I.mul_mem_left b h.2)
      exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr h1)
    have hRI_inj : Function.Injective (algebraMap S RI) :=
      IsLocalization.injective RI I.primeCompl_le_nonZeroDivisors
    rcases hst_not with hsI | htI
    · -- s ∉ I: LocalizedModule I.primeCompl Q ≃ₗ[RI] RI ⊗[Ss] P
      have hs_unit : IsUnit (algebraMap S RI s) :=
        IsLocalization.map_units RI (⟨s, hsI⟩ : I.primeCompl)
      let algSsRI : Algebra Ss RI :=
        RingHom.toAlgebra (IsLocalization.Away.lift (x := s) (g := algebraMap S RI) hs_unit)
      have _ : IsScalarTower S Ss RI :=
        IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq _ a).symm)
      have hSsRI_inj : Function.Injective (algebraMap Ss RI) := by
        intro x y hxy
        obtain ⟨⟨a, ⟨u, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
        obtain ⟨⟨b, ⟨w, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
        let sm : Submonoid.powers s := ⟨s ^ m, m, rfl⟩
        let sn : Submonoid.powers s := ⟨s ^ n, n, rfl⟩
        have hm1 : algebraMap Ss RI (IsLocalization.mk' Ss a sm) *
            algebraMap S RI (s ^ m) = algebraMap S RI a := by
          rw [IsScalarTower.algebraMap_apply S Ss RI, ← map_mul,
            IsLocalization.mk'_spec Ss a sm, ← IsScalarTower.algebraMap_apply]
        have hm2 : algebraMap Ss RI (IsLocalization.mk' Ss b sn) *
            algebraMap S RI (s ^ n) = algebraMap S RI b := by
          rw [IsScalarTower.algebraMap_apply S Ss RI, ← map_mul,
            IsLocalization.mk'_spec Ss b sn, ← IsScalarTower.algebraMap_apply]
        have hab : algebraMap S RI (s ^ n * a) = algebraMap S RI (s ^ m * b) := by
          calc algebraMap S RI (s ^ n * a) = algebraMap S RI a * algebraMap S RI (s ^ n) := by
                rw [map_mul]; ring
            _ = algebraMap Ss RI (IsLocalization.mk' Ss a sm) *
                algebraMap S RI (s ^ m) * algebraMap S RI (s ^ n) := by rw [hm1]
            _ = algebraMap Ss RI (IsLocalization.mk' Ss b sn) *
                algebraMap S RI (s ^ n) * algebraMap S RI (s ^ m) := by rw [hxy]; ring
            _ = algebraMap S RI b * algebraMap S RI (s ^ m) := by rw [hm2]
            _ = algebraMap S RI (s ^ m * b) := by rw [map_mul]; ring
        rw [IsLocalization.mk'_eq_iff_eq]
        exact congrArg (algebraMap S Ss) (hRI_inj hab)
      let f : Q →ₗ[S] (RI ⊗[Ss] P) :=
        { toFun := fun q => (1 : RI) ⊗ₜ[Ss] π1 q
          map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun a q => by
            simp only [RingHom.id_apply, map_smul]
            rw [← algebraMap_smul Ss a (π1 q), TensorProduct.tmul_smul,
              ← algebraMap_smul RI (algebraMap S Ss a), ← IsScalarTower.algebraMap_apply S Ss RI,
              algebraMap_smul] }
      have hf_loc : IsLocalizedModule I.primeCompl f := by
        refine
          { map_units := fun c => by
              rw [Module.End.isUnit_iff]
              obtain ⟨uc, huc⟩ := IsLocalization.map_units RI c
              refine ⟨fun x y hxy => ?_, fun y => ⟨((uc⁻¹ : RIˣ) : RI) • y, ?_⟩⟩
              · change (c : S) • x = (c : S) • y at hxy
                have h1 : (uc : RI) • x = (uc : RI) • y := by
                  rw [huc, algebraMap_smul, algebraMap_smul]; exact hxy
                calc x = ((uc⁻¹ : RIˣ) : RI) • ((uc : RI) • x) := by
                      rw [smul_smul, Units.inv_mul, one_smul]
                  _ = ((uc⁻¹ : RIˣ) : RI) • ((uc : RI) • y) := by rw [h1]
                  _ = y := by rw [smul_smul, Units.inv_mul, one_smul]
              · change (c : S) • (((uc⁻¹ : RIˣ) : RI) • y) = y
                rw [← algebraMap_smul RI (c : S), ← huc, smul_smul, Units.mul_inv, one_smul]
            surj := fun z => by
              have hex_c : ∃ (c : I.primeCompl) (p : P), (c : S) • z = (1 : RI) ⊗ₜ[Ss] p := by
                induction z using TensorProduct.induction_on with
                | zero => exact ⟨1, 0, by simp⟩
                | tmul r0 p0 =>
                  obtain ⟨⟨a, c⟩, hr0⟩ := IsLocalization.mk'_surjective I.primeCompl r0
                  have hr0' : IsLocalization.mk' RI a c = r0 := hr0
                  refine ⟨c, a • p0, ?_⟩
                  rw [← algebraMap_smul RI (c : S), TensorProduct.smul_tmul', smul_eq_mul,
                    ← hr0', mul_comm, IsLocalization.mk'_spec RI a c,
                    ← algebraMap_smul Ss a p0, TensorProduct.tmul_smul,
                    TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
                    ← IsScalarTower.algebraMap_apply S Ss RI]
                | add x y ihx ihy =>
                  obtain ⟨c1, p1, h1⟩ := ihx
                  obtain ⟨c2, p2, h2⟩ := ihy
                  refine ⟨c1 * c2, (c2 : S) • p1 + (c1 : S) • p2, ?_⟩
                  rw [Submonoid.coe_mul, smul_add]
                  have hx' : ((c1 : S) * (c2 : S)) • x = (c2 : S) • ((1 : RI) ⊗ₜ[Ss] p1) := by
                    rw [mul_comm, mul_smul, h1]
                  have hy' : ((c1 : S) * (c2 : S)) • y = (c1 : S) • ((1 : RI) ⊗ₜ[Ss] p2) := by
                    rw [mul_smul, h2]
                  rw [hx', hy', TensorProduct.tmul_add]
                  congr 1
                  · rw [← algebraMap_smul Ss (c2 : S), TensorProduct.tmul_smul,
                      ← algebraMap_smul RI, ← IsScalarTower.algebraMap_apply S Ss RI,
                      algebraMap_smul]
                  · rw [← algebraMap_smul Ss (c1 : S), TensorProduct.tmul_smul,
                      ← algebraMap_smul RI, ← IsScalarTower.algebraMap_apply S Ss RI,
                      algebraMap_smul]
              obtain ⟨c1, p, hp⟩ := hex_c
              obtain ⟨⟨q, ⟨a, m, hm⟩⟩, hq⟩ := hπ1_loc.surj p
              have hq' : a • p = π1 q := hq
              have ha_mem : a ∈ I.primeCompl := by
                rw [← hm]; exact Submonoid.pow_mem I.primeCompl hsI m
              refine ⟨(q, ⟨a, ha_mem⟩ * c1), ?_⟩
              change ((⟨a, ha_mem⟩ * c1 : I.primeCompl) : S) • z = (1 : RI) ⊗ₜ[Ss] π1 q
              rw [Submonoid.coe_mul, mul_smul, hp]
              rw [← algebraMap_smul RI a, IsScalarTower.algebraMap_apply S Ss RI,
                algebraMap_smul, ← TensorProduct.tmul_smul, algebraMap_smul, hq']
            exists_of_eq := fun {q1 q2} hq => by
              obtain ⟨mP, ιP, πP, hπP⟩ := exists_retraction_of_finite_projective (R := Ss) (M := P)
              have hdiff : (1 : RI) ⊗ₜ[Ss] (π1 q1 - π1 q2) = 0 := by
                rw [TensorProduct.tmul_sub, sub_eq_zero]; exact hq
              have hι : (1 : RI) ⊗ₜ[Ss] ιP (π1 q1 - π1 q2) = 0 := by
                have h0 := congrArg (ιP.baseChange RI) hdiff
                rw [LinearMap.baseChange_tmul, map_zero] at h0
                exact h0
              have hι0 : ιP (π1 q1 - π1 q2) = 0 := by
                ext j
                apply hSsRI_inj
                let evBilin : RI →ₗ[Ss] (Fin mP → Ss) →ₗ[Ss] (Fin mP → RI) :=
                  { toFun := fun c =>
                      { toFun := fun w l => c * algebraMap Ss RI (w l)
                        map_add' := fun w1 w2 => by ext l; simp [mul_add]
                        map_smul' := fun a w => by
                          ext l
                          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul,
                            Algebra.smul_def]
                          ring }
                    map_add' := fun c1 c2 => by
                      apply LinearMap.ext; intro w; ext l; simp [add_mul]
                    map_smul' := fun a c => by
                      apply LinearMap.ext; intro w; ext l
                      change (a • c) * algebraMap Ss RI (w l) = a • (c * algebraMap Ss RI (w l))
                      rw [Algebra.smul_def, Algebra.smul_def]
                      ring }
                have hj := congrFun (congrArg (TensorProduct.lift evBilin) hι) j
                simpa [evBilin] using hj
              have hπ1_eq : π1 q1 = π1 q2 := by
                have h0 : π1 q1 - π1 q2 = 0 := by
                  have h1 : πP (ιP (π1 q1 - π1 q2)) = π1 q1 - π1 q2 := LinearMap.congr_fun hπP _
                  rw [← h1, hι0, map_zero]
                exact sub_eq_zero.mp h0
              obtain ⟨⟨a, m, hm⟩, hqa⟩ := hπ1_loc.exists_of_eq hπ1_eq
              have ha_mem : a ∈ I.primeCompl := by
                rw [← hm]; exact Submonoid.pow_mem I.primeCompl hsI m
              exact ⟨⟨a, ha_mem⟩, hqa⟩ }
      let eI : LocalizedModule I.primeCompl Q ≃ₗ[RI] (RI ⊗[Ss] P) :=
        localizedModuleEquiv I.primeCompl f
      have _ : Module.Projective RI (RI ⊗[Ss] P) := projective_baseChange
      exact Module.Projective.of_equiv eI.symm
    · -- t ∉ I: LocalizedModule I.primeCompl Q ≃ₗ[RI] (Fin r → RI)
      have ht_unit : IsUnit (algebraMap S RI t) :=
        IsLocalization.map_units RI (⟨t, htI⟩ : I.primeCompl)
      let stToRI : St →+* RI := IsLocalization.Away.lift (x := t) (g := algebraMap S RI) ht_unit
      have hstToRI_alg : ∀ a : S, stToRI (algebraMap S St a) = algebraMap S RI a := fun a =>
        IsLocalization.lift_eq _ a
      have hstToRI_inj : Function.Injective stToRI := by
        intro x y hxy
        obtain ⟨⟨a, ⟨u, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) x
        obtain ⟨⟨b, ⟨w, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
        let tm : Submonoid.powers t := ⟨t ^ m, m, rfl⟩
        let tn : Submonoid.powers t := ⟨t ^ n, n, rfl⟩
        have hm1 : stToRI (IsLocalization.mk' St a tm) *
            algebraMap S RI (t ^ m) = algebraMap S RI a := by
          rw [← hstToRI_alg (t ^ m), ← map_mul,
            IsLocalization.mk'_spec St a tm, hstToRI_alg]
        have hm2 : stToRI (IsLocalization.mk' St b tn) *
            algebraMap S RI (t ^ n) = algebraMap S RI b := by
          rw [← hstToRI_alg (t ^ n), ← map_mul,
            IsLocalization.mk'_spec St b tn, hstToRI_alg]
        have hab : algebraMap S RI (t ^ n * a) = algebraMap S RI (t ^ m * b) := by
          calc algebraMap S RI (t ^ n * a) = algebraMap S RI a * algebraMap S RI (t ^ n) := by
                rw [map_mul]; ring
            _ = stToRI (IsLocalization.mk' St a tm) *
                algebraMap S RI (t ^ m) * algebraMap S RI (t ^ n) := by rw [hm1]
            _ = stToRI (IsLocalization.mk' St b tn) *
                algebraMap S RI (t ^ n) * algebraMap S RI (t ^ m) := by rw [hxy]; ring
            _ = algebraMap S RI b * algebraMap S RI (t ^ m) := by rw [hm2]
            _ = algebraMap S RI (t ^ m * b) := by rw [map_mul]; ring
        rw [IsLocalization.mk'_eq_iff_eq]
        exact congrArg (algebraMap S St) (hRI_inj hab)
      let f : Q →ₗ[S] (Fin r → RI) :=
        { toFun := fun q i => stToRI (π2 q i)
          map_add' := fun x y => by ext i; simp
          map_smul' := fun a q => by
            ext i
            simp only [RingHom.id_apply, map_smul, Pi.smul_apply, Algebra.smul_def, map_mul,
              hstToRI_alg] }
      have hf_loc : IsLocalizedModule I.primeCompl f := by
        refine
          { map_units := fun c => by
              rw [Module.End.isUnit_iff]
              obtain ⟨uc, huc⟩ := IsLocalization.map_units RI c
              refine ⟨fun x y hxy => ?_, fun y => ⟨fun i => ((uc⁻¹ : RIˣ) : RI) * y i, ?_⟩⟩
              · change (c : S) • x = (c : S) • y at hxy
                ext i
                have hi := congrFun hxy i
                simp only [Pi.smul_apply, Algebra.smul_def, ← huc] at hi
                exact uc.isUnit.mul_left_cancel hi
              · change (c : S) • (fun i => ((uc⁻¹ : RIˣ) : RI) * y i) = y
                ext i
                simp only [Pi.smul_apply, Algebra.smul_def, ← huc, ← mul_assoc, ← Units.val_mul,
                  mul_inv_cancel, Units.val_one, one_mul]
            surj := fun y => by
              have hex : ∀ i : Fin r, ∃ (a : S) (c : I.primeCompl),
                  (c : S) • y i = algebraMap S RI a := fun i => by
                obtain ⟨⟨a, c⟩, hyi⟩ := IsLocalization.mk'_surjective I.primeCompl (y i)
                have hyi' : IsLocalization.mk' RI a c = y i := hyi
                refine ⟨a, c, ?_⟩
                rw [Algebra.smul_def, ← hyi', mul_comm, IsLocalization.mk'_spec RI a c]
              choose ai ci hci using hex
              let c0 : I.primeCompl := ∏ i : Fin r, ci i
              let w : Fin r → St := fun i =>
                algebraMap S St ((∏ j ∈ Finset.univ.erase i, (ci j : S)) * ai i)
              have hc0y : ∀ i : Fin r, (c0 : S) • y i = stToRI (w i) := fun i => by
                simp only [w, hstToRI_alg, map_mul]
                rw [← hci i, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
                congr 2
                simp only [c0, Submonoid.coe_finsetProd]
                rw [mul_comm]
                exact (Finset.mul_prod_erase Finset.univ (fun j : Fin r => (ci j : S))
                  (Finset.mem_univ i)).symm
              obtain ⟨⟨q, ⟨a, m, hm⟩⟩, hq⟩ := hπ2_loc.surj w
              have hq' : a • w = π2 q := hq
              have ha_mem : a ∈ I.primeCompl := by
                rw [← hm]; exact Submonoid.pow_mem I.primeCompl htI m
              refine ⟨(q, ⟨a, ha_mem⟩ * c0), ?_⟩
              ext i
              change ((⟨a, ha_mem⟩ * c0 : I.primeCompl) : S) • y i = stToRI (π2 q i)
              rw [Submonoid.coe_mul, mul_smul, hc0y i]
              have hqi : a • w i = π2 q i := congrFun hq' i
              rw [← hqi, Algebra.smul_def, Algebra.smul_def, map_mul, hstToRI_alg a]
            exists_of_eq := fun {q1 q2} hq => by
              have hπ2_eq : π2 q1 = π2 q2 := by
                ext i; exact hstToRI_inj (congrFun hq i)
              obtain ⟨⟨a, m, hm⟩, hqa⟩ := hπ2_loc.exists_of_eq hπ2_eq
              have ha_mem : a ∈ I.primeCompl := by
                rw [← hm]; exact Submonoid.pow_mem I.primeCompl htI m
              exact ⟨⟨a, ha_mem⟩, hqa⟩ }
      let eI : LocalizedModule I.primeCompl Q ≃ₗ[RI] (Fin r → RI) :=
        localizedModuleEquiv I.primeCompl f
      exact Module.Projective.of_equiv eI.symm
  -- Extract M, uQ, vQ from hπ2_loc
  have hex_uQ : ∀ i : Fin r, ∃ (N : ℕ) (q : Q), π2 q = (t ^ N) • Pi.single i (1 : St) := by
    intro i
    obtain ⟨⟨q, ⟨a, N, hN⟩⟩, hq⟩ := hπ2_loc.surj (Pi.single i (1 : St))
    refine ⟨N, q, ?_⟩
    have hq' : a • Pi.single i (1 : St) = π2 q := hq
    have hN' : t ^ N = a := hN
    rw [hN']; exact hq'.symm
  choose Nu qu hqu using hex_uQ
  let N1 : ℕ := Finset.univ.sup Nu
  let uQ : (Fin r → S) →ₗ[S] Q :=
    { toFun := fun x => ∑ i : Fin r, (x i * t ^ (N1 - Nu i)) • qu i
      map_add' := fun x y => by simp [add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
          mul_assoc] }
  have huQ_π2 : ∀ x : Fin r → S, ∀ i : Fin r,
      π2 (uQ x) i = algebraMap S St (t ^ N1 * x i) := by
    intro x i
    simp only [uQ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, hqu]
    rw [Finset.sum_eq_single i]
    · have hle : Nu i ≤ N1 := Finset.le_sup (f := Nu) (Finset.mem_univ i)
      simp only [Pi.single_eq_same, Algebra.smul_def, mul_one, map_mul]
      rw [mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle, mul_comm]
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨mQ, ιQ, πQ, hπQ⟩ := exists_retraction_of_finite_projective (R := S) (M := Q)
  have hex_vQ : ∀ (j : Fin mQ) (i : Fin r), ∃ (N : ℕ) (a : S),
      algebraMap S St (t ^ N) * π2 (πQ (Pi.single j 1)) i = algebraMap S St a := by
    intro j i
    obtain ⟨⟨a, ⟨u, N, rfl⟩⟩, hspec⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers t) (π2 (πQ (Pi.single j 1)) i)
    let tN : Submonoid.powers t := ⟨t ^ N, N, rfl⟩
    have hspec' : IsLocalization.mk' St a tN = π2 (πQ (Pi.single j 1)) i := hspec
    refine ⟨N, a, ?_⟩
    rw [← hspec']
    exact IsLocalization.mk'_spec' St a tN
  choose Nv av hav using hex_vQ
  let N2 : ℕ := Finset.univ.sup (fun p : Fin mQ × Fin r => Nv p.1 p.2)
  let vQ0 : (Fin mQ → S) →ₗ[S] (Fin r → S) :=
    { toFun := fun x i => ∑ j : Fin mQ, x j * (t ^ (N2 - Nv j i) * av j i)
      map_add' := fun x y => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [Finset.mul_sum, mul_assoc] }
  let vQ : Q →ₗ[S] (Fin r → S) := vQ0.comp ιQ
  have hvQ_π2 : ∀ (q : Q) (i : Fin r),
      algebraMap S St (vQ q i) = algebraMap S St (t ^ N2) * π2 q i := by
    intro q i
    have hq_eq : q = ∑ j : Fin mQ, (ιQ q j) • πQ (Pi.single j 1) := by
      have h1 : ιQ q = ∑ j : Fin mQ, (ιQ q j) • Pi.single j (1 : S) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      have h2 := congrArg πQ h1
      have h3 : πQ (ιQ q) = q := LinearMap.congr_fun hπQ q
      rw [h3, map_sum] at h2
      simpa [map_smul] using h2
    conv_rhs => rw [hq_eq]
    simp only [vQ, LinearMap.comp_apply, vQ0, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : Nv j i ≤ N2 := Finset.le_sup (f := fun p : Fin mQ × Fin r => Nv p.1 p.2)
      (Finset.mem_univ (j, i))
    rw [map_mul, map_mul, ← hav j i, Algebra.smul_def]
    have hpow : algebraMap S St (t ^ (N2 - Nv j i)) * algebraMap S St (t ^ Nv j i) =
        algebraMap S St (t ^ N2) := by
      rw [← map_mul, ← pow_add, Nat.sub_add_cancel hle]
    calc algebraMap S St (ιQ q j) *
          (algebraMap S St (t ^ (N2 - Nv j i)) *
            (algebraMap S St (t ^ Nv j i) * π2 (πQ (Pi.single j 1)) i))
        = algebraMap S St (ιQ q j) *
            ((algebraMap S St (t ^ (N2 - Nv j i)) * algebraMap S St (t ^ Nv j i)) *
              π2 (πQ (Pi.single j 1)) i) := by rw [mul_assoc (algebraMap S St (t ^ (N2 - Nv j i)))]
      _ = algebraMap S St (ιQ q j) * (algebraMap S St (t ^ N2) * π2 (πQ (Pi.single j 1)) i) := by
            rw [hpow]
      _ = algebraMap S St (t ^ N2) * (algebraMap S St (ιQ q j) * π2 (πQ (Pi.single j 1)) i) := by
            rw [mul_left_comm]
  have hSt_inj : Function.Injective (algebraMap S St) := by
    apply IsLocalization.injective (M := Submonoid.powers t) St
    intro x hx
    rcases hx with ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m ht)
  have hvuQ : vQ.comp uQ = (t ^ (N1 + N2)) • LinearMap.id := by
    apply LinearMap.ext; intro x; ext i
    apply hSt_inj
    change algebraMap S St (vQ (uQ x) i) = algebraMap S St (t ^ (N1 + N2) * x i)
    rw [hvQ_π2 (uQ x) i, huQ_π2 x i, map_mul, map_mul, pow_add, map_mul,
      mul_left_comm (algebraMap S St (t ^ N2)), mul_assoc]
  have huvQ : uQ.comp vQ = (t ^ (N1 + N2)) • LinearMap.id := by
    apply LinearMap.ext; intro q
    have hπ2_eq : π2 ((uQ.comp vQ) q) = π2 ((t ^ (N1 + N2)) • q) := by
      ext i
      change π2 (uQ (vQ q)) i = π2 ((t ^ (N1 + N2)) • q) i
      rw [huQ_π2 (vQ q) i, map_mul, hvQ_π2 q i, map_smul, Pi.smul_apply, Algebra.smul_def,
        pow_add, map_mul, mul_assoc]
    obtain ⟨⟨a, ha⟩, hqa⟩ := hπ2_loc.exists_of_eq hπ2_eq
    obtain ⟨m, hm⟩ := ha
    have ha_reg : IsRegular a := by
      have hm' : t ^ m = a := hm
      rw [← hm']
      exact (isRegular_iff_ne_zero.mpr ht).pow m
    exact smul_right_injective_of_projective ha_reg hqa
  exact ⟨Q, inferInstance, inferInstance, hQ_fin, hQ_proj, ⟨π1, hπ1_loc⟩,
    ⟨N1 + N2, uQ, vQ, hvuQ, huvQ⟩⟩

/-! ### Section 5: Step 4 -- Affine Horrocks Theorem -/

/-- Helper: `κ ⊗[B] (Fin s → B[X]) ≃ₗ[κ] (Fin s → κ[X])` for a quotient field `κ = B ⧸ 𝔪`. -/
noncomputable def tensorPolyPiEquiv {B κ : Type} [CommRing B] [CommRing κ] [Algebra B κ]
    (s : ℕ) : (κ ⊗[B] (Fin s → B[X])) ≃ₗ[κ] (Fin s → κ[X]) := by
  let fwdBilin : κ →ₗ[B] (Fin s → B[X]) →ₗ[B] (Fin s → κ[X]) :=
    { toFun := fun c =>
        { toFun := fun f i => Polynomial.C c * (f i).map (algebraMap B κ)
          map_add' := fun f g => by funext i; simp [mul_add]
          map_smul' := fun a f => by
            funext i
            simp only [RingHom.id_apply, Pi.smul_apply]
            have h1 : (a • f i).map (algebraMap B κ) =
                Polynomial.C (algebraMap B κ a) * (f i).map (algebraMap B κ) := by
              rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]
            have h2 : a • (Polynomial.C c * (f i).map (algebraMap B κ)) =
                Polynomial.C (algebraMap B κ a) * (Polynomial.C c * (f i).map (algebraMap B κ)) := by
              rw [← algebraMap_smul κ a, Polynomial.smul_eq_C_mul]
            rw [h1, h2]; ring }
      map_add' := fun c1 c2 => by
        apply LinearMap.ext; intro f; funext i; simp [add_mul]
      map_smul' := fun a c => by
        apply LinearMap.ext; intro f; funext i
        change Polynomial.C (a • c) * (f i).map (algebraMap B κ) =
          a • (Polynomial.C c * (f i).map (algebraMap B κ))
        rw [Algebra.smul_def, map_mul, ← algebraMap_smul κ a, Polynomial.smul_eq_C_mul]
        ring }
  let fwd : (κ ⊗[B] (Fin s → B[X])) →ₗ[κ] (Fin s → κ[X]) :=
    { toFun := TensorProduct.lift fwdBilin
      map_add' := map_add _
      map_smul' := fun c t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a f =>
          funext i
          simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul, fwdBilin,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, RingHom.id_apply,
            Polynomial.smul_eq_C_mul, map_mul]
          ring
        | add x y ihx ihy => simp only [smul_add, map_add, ihx, ihy] }
  have hsum_mon : ∀ (i : Fin s) (k : ℕ) (a : κ),
      ((Polynomial.monomial k a).sum fun (n : ℕ) (c : κ) =>
        c ⊗ₜ[B] (Pi.single i (Polynomial.X ^ n : B[X]) : Fin s → B[X])) =
      a ⊗ₜ[B] (Pi.single i (Polynomial.X ^ k : B[X]) : Fin s → B[X]) := by
    intro i k a
    exact Polynomial.sum_monomial_index a _ (TensorProduct.zero_tmul (R := B) (M := κ) _)
  let bwd : (Fin s → κ[X]) →ₗ[κ] (κ ⊗[B] (Fin s → B[X])) :=
    { toFun := fun g =>
        ∑ i : Fin s, (g i).sum fun k a => a ⊗ₜ[B] (Pi.single i (Polynomial.X ^ k : B[X]) : Fin s → B[X])
      map_add' := fun g1 g2 => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Polynomial.sum_add_index (g1 i) (g2 i) _ (fun _ => by simp)
          (fun _ _ _ => TensorProduct.add_tmul _ _ _)
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.smul_eq_C_mul]
        induction (g i) using Polynomial.induction_on' with
        | add p q ihp ihq =>
          rw [mul_add,
            Polynomial.sum_add_index (Polynomial.C c * p) (Polynomial.C c * q) _
              (fun _ => by simp) (fun _ _ _ => TensorProduct.add_tmul _ _ _),
            Polynomial.sum_add_index p q _
              (fun _ => by simp) (fun _ _ _ => TensorProduct.add_tmul _ _ _),
            smul_add, ihp, ihq]
        | monomial k a =>
          rw [Polynomial.C_mul_monomial, hsum_mon i k (c * a), hsum_mon i k a,
            TensorProduct.smul_tmul', smul_eq_mul] }
  refine
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul c f =>
          simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, fwdBilin, bwd]
          have hf : f = ∑ i : Fin s, Pi.single i (f i) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hf, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          induction (f i) using Polynomial.induction_on' with
          | add p q ihp ihq =>
            rw [Polynomial.map_add, mul_add,
              Polynomial.sum_add_index (Polynomial.C c * p.map (algebraMap B κ))
                (Polynomial.C c * q.map (algebraMap B κ)) _
                (fun _ => by simp) (fun _ _ _ => TensorProduct.add_tmul _ _ _),
              ihp, ihq, Pi.single_add, TensorProduct.tmul_add]
          | monomial k b =>
            rw [Polynomial.map_monomial, Polynomial.C_mul_monomial,
              hsum_mon i k (c * algebraMap B κ b)]
            have hmon : (Polynomial.monomial k b : B[X]) = b • (Polynomial.X ^ k : B[X]) := by
              rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
            rw [hmon, Pi.single_smul, TensorProduct.tmul_smul, ← algebraMap_smul κ b,
              TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
        | add x y ihx ihy =>
          change bwd (fwd (x + y)) = x + y
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) ihx ihy
      right_inv := fun g => by
        funext j
        simp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · induction (g j) using Polynomial.induction_on' with
          | add p q ihp ihq =>
            rw [Polynomial.sum_add_index p q _ (fun _ => by simp)
              (fun _ _ _ => TensorProduct.add_tmul _ _ _),
              map_add, Pi.add_apply, ihp, ihq]
          | monomial k a =>
            rw [hsum_mon j k a, TensorProduct.lift.tmul]
            simp [fwdBilin, Polynomial.C_mul_X_pow_eq_monomial]
        · intro i _ hij
          induction (g i) using Polynomial.induction_on' with
          | add p q ihp ihq =>
            rw [Polynomial.sum_add_index p q _ (fun _ => by simp)
              (fun _ _ _ => TensorProduct.add_tmul _ _ _),
              map_add, Pi.add_apply, ihp, ihq, add_zero]
          | monomial k a =>
            rw [hsum_mon i k a, TensorProduct.lift.tmul]
            simp [fwdBilin, Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ j) h }

/-- Affine Horrocks Theorem over a Noetherian local ring `B`. -/
lemma horrocks_theorem {B Q : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [AddCommGroup Q] [Module B[X] Q] [Module.Finite B[X] Q] [Module.Projective B[X] Q]
    (r : ℕ) (G : B[X]) (hG : G.Monic)
    (u : (Fin r → B[X]) →ₗ[B[X]] Q) (v : Q →ₗ[B[X]] (Fin r → B[X]))
    (hvu : v.comp u = G • LinearMap.id) (huv : u.comp v = G • LinearMap.id) :
    Nonempty (Q ≃ₗ[B[X]] (Fin r → B[X])) := by
  classical
  let F := Fin r → B[X]
  -- Step 4.1: v is injective
  have hv_inj : Function.Injective v := by
    have hG_inj : Function.Injective (fun q : Q => G • q) :=
      smul_right_injective_of_projective hG.isRegular
    intro x y hxy
    apply hG_inj
    change G • x = G • y
    have hx := LinearMap.congr_fun huv x
    have hy := LinearMap.congr_fun huv y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  -- Step 4.2: N = F / range v is finite and free over B
  let N := F ⧸ LinearMap.range v
  let π : F →ₗ[B[X]] N := (LinearMap.range v).mkQ
  have hG_kill : ∀ x : N, G • x = 0 := by
    intro x
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    change π (G • f) = 0
    have h1 : G • f = v (u f) := (LinearMap.congr_fun hvu f).symm
    rw [h1]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨u f, rfl⟩
  let _ : Module B Q := Module.compHom Q Polynomial.C
  have _ : IsScalarTower B B[X] Q :=
    { smul_assoc := fun b p q => by
        change (b • p) • q = (Polynomial.C b) • (p • q)
        rw [Polynomial.smul_eq_C_mul, mul_smul] }
  have hN_finB : Module.Finite B N := by
    let dG := G.natDegree
    let gens : Finset N :=
      Finset.univ.image (fun p : Fin r × Fin dG => π (Pi.single p.1 (Polynomial.X ^ p.2.1)))
    refine ⟨⟨gens, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    have hf : f = ∑ i : Fin r, Pi.single i (f i) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hf, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hdiv := Polynomial.modByMonic_add_div (f i) G
    have hrem_eq : π (Pi.single i (f i)) = π (Pi.single i (f i %ₘ G)) := by
      have h1 : Pi.single i (f i) = Pi.single i (f i %ₘ G) + G • Pi.single i (f i /ₘ G) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
          exact hdiv.symm
        · simp [Pi.single_eq_of_ne hj]
      rw [h1, map_add, map_smul, hG_kill, add_zero]
    rw [hrem_eq]
    have hrem_sum : f i %ₘ G =
        ∑ k : Fin dG, Polynomial.C ((f i %ₘ G).coeff k.1) * Polynomial.X ^ k.1 := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.finsetSum_coeff]
      by_cases hn : n < dG
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro k _ hkn
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hkn (Fin.ext h.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : (f i %ₘ G).coeff n = 0 := by
          by_cases hd0 : dG = 0
          · have hG1 : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG hd0
            simp [hG1]
          · have hlt : (f i %ₘ G).degree < G.degree :=
              Polynomial.degree_modByMonic_lt (f i) hG
            have hdegG : G.degree = dG := Polynomial.degree_eq_natDegree hG.ne_zero
            rw [hdegG] at hlt
            apply Polynomial.coeff_eq_zero_of_degree_lt
            exact lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn))
        rw [hzero]
        exact (Finset.sum_eq_zero fun k _ => by
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]).symm
    rw [hrem_sum]
    have hsing_sum : Pi.single i
        (∑ k : Fin dG, Polynomial.C ((f i %ₘ G).coeff k.1) * Polynomial.X ^ k.1) =
        ∑ k : Fin dG, ((f i %ₘ G).coeff k.1) • (Pi.single i (Polynomial.X ^ k.1) : F) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.smul_eq_C_mul]
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hsing_sum, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩
  have hN_fpB : Module.FinitePresentation B N := Module.finitePresentation_of_finite B N
  -- Prove Module.Free B N using free_of_maximalIdeal_rTensor_injective
  let 𝔪 := IsLocalRing.maximalIdeal B
  let κ := IsLocalRing.ResidueField B
  have hv_lTensor_inj : Function.Injective ((v.restrictScalars B).lTensor κ) := by
    -- Show ((G • id_Q).restrictScalars B).lTensor κ is injective
    obtain ⟨s, ιQ, πQ, hπQ⟩ := exists_retraction_of_finite_projective (R := B[X]) (M := Q)
    let eS := tensorPolyPiEquiv (B := B) (κ := κ) s
    let Gκ : κ[X] := G.map (algebraMap B κ)
    have hGκ_monic : Gκ.Monic := hG.map (algebraMap B κ)
    have hGκ_ne : Gκ ≠ 0 := hGκ_monic.ne_zero
    have heS_G : ∀ t : κ ⊗[B] (Fin s → B[X]),
        eS (((G • (LinearMap.id : (Fin s → B[X]) →ₗ[B[X]] (Fin s → B[X]))).restrictScalars B).lTensor κ t) =
        Gκ • eS t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c f =>
        funext j
        change Polynomial.C c * (G * f j).map (algebraMap B κ) =
          Gκ * (Polynomial.C c * (f j).map (algebraMap B κ))
        rw [Polynomial.map_mul]; ring
      | add x y ihx ihy => rw [map_add, map_add, map_add, smul_add, ihx, ihy]
    intro x y hxy
    have h1 : (((u.comp v).restrictScalars B).lTensor κ) x =
        (((u.comp v).restrictScalars B).lTensor κ) y := by
      have hu := congrArg ((u.restrictScalars B).lTensor κ) hxy
      simpa [LinearMap.lTensor_comp] using hu
    rw [huv] at h1
    have h2 : (((G • (LinearMap.id : (Fin s → B[X]) →ₗ[B[X]] (Fin s → B[X]))).restrictScalars B).lTensor κ)
        (((ιQ.restrictScalars B).lTensor κ) x) =
        (((G • (LinearMap.id : (Fin s → B[X]) →ₗ[B[X]] (Fin s → B[X]))).restrictScalars B).lTensor κ)
        (((ιQ.restrictScalars B).lTensor κ) y) := by
      have hcomm : ((G • (LinearMap.id : (Fin s → B[X]) →ₗ[B[X]] (Fin s → B[X]))).restrictScalars B).comp
          (ιQ.restrictScalars B) =
          (ιQ.restrictScalars B).comp ((G • (LinearMap.id : Q →ₗ[B[X]] Q)).restrictScalars B) := by
        ext q; simp
      have h3 := congrArg ((ιQ.restrictScalars B).lTensor κ) h1
      change (((ιQ.restrictScalars B).lTensor κ).comp
          (((G • (LinearMap.id : Q →ₗ[B[X]] Q)).restrictScalars B).lTensor κ)) x =
        (((ιQ.restrictScalars B).lTensor κ).comp
          (((G • (LinearMap.id : Q →ₗ[B[X]] Q)).restrictScalars B).lTensor κ)) y at h3
      rw [← LinearMap.lTensor_comp, ← hcomm, LinearMap.lTensor_comp] at h3
      exact h3
    have h3 : Gκ • eS (((ιQ.restrictScalars B).lTensor κ) x) =
        Gκ • eS (((ιQ.restrictScalars B).lTensor κ) y) := by
      rw [← heS_G, ← heS_G, h2]
    have h4 : eS (((ιQ.restrictScalars B).lTensor κ) x) =
        eS (((ιQ.restrictScalars B).lTensor κ) y) := by
      funext j
      exact mul_left_cancel₀ hGκ_ne (congrFun h3 j)
    have h5 : ((ιQ.restrictScalars B).lTensor κ) x = ((ιQ.restrictScalars B).lTensor κ) y :=
      eS.injective h4
    have h6 := congrArg ((πQ.restrictScalars B).lTensor κ) h5
    have hcomp : ((πQ.restrictScalars B).lTensor κ).comp ((ιQ.restrictScalars B).lTensor κ) =
        LinearMap.id := by
      rw [← LinearMap.lTensor_comp]
      change ((πQ.comp ιQ).restrictScalars B).lTensor κ = LinearMap.id
      rw [hπQ]; exact LinearMap.lTensor_id _ _
    have hx : ((πQ.restrictScalars B).lTensor κ) (((ιQ.restrictScalars B).lTensor κ) x) = x :=
      LinearMap.congr_fun hcomp x
    have hy : ((πQ.restrictScalars B).lTensor κ) (((ιQ.restrictScalars B).lTensor κ) y) = y :=
      LinearMap.congr_fun hcomp y
    rw [hx, hy] at h6
    exact h6
  have hN_freeB : Module.Free B N := by
    apply Module.free_of_maximalIdeal_rTensor_injective
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    have hex : Function.Exact (v.restrictScalars B) (π.restrictScalars B) := by
      rw [LinearMap.exact_iff]
      ext f
      change (LinearMap.range v).mkQ f = 0 ↔ f ∈ LinearMap.range v
      exact Submodule.Quotient.mk_eq_zero (LinearMap.range v)
    have hsurj : Function.Surjective (π.restrictScalars B) :=
      Submodule.mkQ_surjective (LinearMap.range v)
    have _ : Module.Free B B[X] := Module.Free.of_basis (Polynomial.basisMonomials B)
    have _ : Module.Free B F := inferInstance
    have _ : Module.Flat B F := inferInstance
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
      hex hsurj (LinearMap.exact_subtype_mkQ 𝔪) (Submodule.mkQ_surjective 𝔪)
      ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp hv_lTensor_inj)
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
  have _ : Module.Flat B N := inferInstance
  -- Step 4.3: Hermite staircase over κ[X] and B-basis of N
  let Nκ := κ ⊗[B] N
  let T : Module.End κ Nκ :=
    ((LinearMap.lsmul B[X] N Polynomial.X).restrictScalars B).baseChange κ
  have hT_pow : ∀ (k : ℕ) (x : N),
      (T ^ k) ((1 : κ) ⊗ₜ[B] x) = (1 : κ) ⊗ₜ[B] (((Polynomial.X : B[X]) ^ k) • x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]
      exact LinearMap.baseChange_tmul _ _ _
  have haeval_map : ∀ (p : B[X]) (x : N),
      Polynomial.aeval T (p.map (algebraMap B κ)) ((1 : κ) ⊗ₜ[B] x) = (1 : κ) ⊗ₜ[B] (p • x) := by
    intro p x
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [Polynomial.map_add, map_add, LinearMap.add_apply, ih1, ih2, add_smul,
        TensorProduct.tmul_add]
    | monomial k b =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Module.End.mul_apply, hT_pow,
        Module.algebraMap_end_apply]
      have hmon : (Polynomial.monomial k b : B[X]) = Polynomial.C b * Polynomial.X ^ k :=
        (Polynomial.C_mul_X_pow_eq_monomial).symm
      rw [hmon, mul_smul]
      have hCb : (Polynomial.C b : B[X]) • (((Polynomial.X : B[X]) ^ k) • x) =
          b • (((Polynomial.X : B[X]) ^ k) • x) := algebraMap_smul B[X] b _
      rw [hCb, TensorProduct.tmul_smul (r := b), algebraMap_smul κ b]
  let vj : Fin r → N := fun j => π (Pi.single j 1)
  let vκ : Fin r → Nκ := fun j => (1 : κ) ⊗ₜ[B] vj j
  let πκ : (Fin r → κ[X]) →ₗ[κ] Nκ :=
    { toFun := fun p => ∑ j : Fin r, Polynomial.aeval T (p j) (vκ j)
      map_add' := fun p q => by simp [Finset.sum_add_distrib]
      map_smul' := fun c p => by
        simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, map_smul,
          LinearMap.smul_apply] }
  have hπκ_surj : Function.Surjective πκ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul c x =>
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      refine ⟨fun j => c • (f j).map (algebraMap B κ), ?_⟩
      simp only [πκ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
        ← Finset.smul_sum, vκ]
      simp_rw [haeval_map]
      have hsum : (∑ j : Fin r, (1 : κ) ⊗ₜ[B] (f j • vj j)) = (1 : κ) ⊗ₜ[B] π f := by
        rw [← TensorProduct.tmul_sum]
        congr 1
        have hf : f = ∑ j : Fin r, f j • Pi.single j (1 : B[X]) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hf, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
      rw [hsum, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y ihx ihy =>
      obtain ⟨px, hpx⟩ := ihx
      obtain ⟨py, hpy⟩ := ihy
      exact ⟨px + py, by rw [map_add, hpx, hpy]⟩
  let Ij : Fin r → Ideal κ[X] := fun j =>
    { carrier := { f | ∃ p : Fin r → κ[X], p j = f ∧ (∀ i : Fin r, j < i → p i = 0) ∧ πκ p = 0 }
      zero_mem' := ⟨0, rfl, fun _ _ => rfl, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p, hpj, hp0, hp⟩ ⟨q, hqj, hq0, hq⟩
        exact ⟨p + q, by simp [hpj, hqj], fun i hi => by simp [hp0 i hi, hq0 i hi], by
          rw [map_add, hp, hq, add_zero]⟩
      smul_mem' := by
        rintro c _ ⟨p, hpj, hp0, hp⟩
        exact ⟨fun i => c * p i, by simp [hpj], fun i hi => by simp [hp0 i hi], by
          have hmul : πκ (fun i => c * p i) = Polynomial.aeval T c (πκ p) := by
            simp only [πκ, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Module.End.mul_apply,
              map_sum]
          rw [hmul, hp, map_zero]⟩ }
  have hIj_ne_bot : ∀ j : Fin r, Ij j ≠ ⊥ := by
    intro j
    let Gκ : κ[X] := G.map (algebraMap B κ)
    have hGκ_ne : Gκ ≠ 0 := (hG.map (algebraMap B κ)).ne_zero
    have hmem : Gκ ∈ Ij j := by
      refine ⟨Pi.single j Gκ, by simp, fun i hi => by simp [Pi.single_eq_of_ne (ne_of_gt hi)], ?_⟩
      simp only [πκ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, vκ]
        rw [haeval_map G (vj j), hG_kill, TensorProduct.tmul_zero]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    intro hbot
    rw [hbot, Ideal.mem_bot] at hmem
    exact hGκ_ne hmem
  have hex_gen : ∀ j : Fin r, ∃ p : κ[X], p ≠ 0 ∧ Ij j = Ideal.span {p} := by
    intro j
    let p := Submodule.IsPrincipal.generator (Ij j)
    have hspan : Ij j = Ideal.span {p} := (Submodule.IsPrincipal.span_singleton_generator (Ij j)).symm
    have hp0 : p ≠ 0 := by
      intro h0
      apply hIj_ne_bot j
      rw [hspan, h0, Ideal.span_singleton_eq_bot]
    exact ⟨p, hp0, hspan⟩
  choose pj hpj_ne hpj_span using hex_gen
  let d : Fin r → ℕ := fun j => (pj j).natDegree
  let Idx := Σ j : Fin r, Fin (d j)
  let bElem : Idx → N := fun x => ((Polynomial.X : B[X]) ^ x.2.1) • vj x.1
  -- Show TensorProduct.mk B κ N 1 ∘ bElem is a κ-basis of Nκ
  have hb_bij : Function.Bijective
      (Finsupp.linearCombination κ (TensorProduct.mk B κ N 1 ∘ bElem)) := by
    constructor
    · -- Injective (linear independence)
      rw [injective_iff_map_eq_zero]
      intro c hc
      let p : Fin r → κ[X] := fun j =>
        ∑ k : Fin (d j), Polynomial.C (c ⟨j, k⟩) * Polynomial.X ^ k.1
      have hp_deg : ∀ j : Fin r, p j = 0 ∨ (p j).natDegree < d j := by
        intro j
        by_cases h0 : p j = 0
        · exact Or.inl h0
        · right
          by_contra hge
          have hzero : (p j).coeff (p j).natDegree = 0 := by
            have hge' : d j ≤ (p j).natDegree := Nat.le_of_not_lt hge
            change (∑ k : Fin (d j), Polynomial.C (c ⟨j, k⟩) * Polynomial.X ^ k.1).coeff
              (p j).natDegree = 0
            rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := k.2; omega)]
          exact Polynomial.leadingCoeff_ne_zero.mpr h0 hzero
      have hπκ_p : πκ p = 0 := by
        have hlc : Finsupp.linearCombination κ (TensorProduct.mk B κ N 1 ∘ bElem) c = πκ p := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          rw [Fintype.sum_sigma]
          simp only [Function.comp_apply, TensorProduct.mk_apply, bElem, πκ, LinearMap.coe_mk,
            AddHom.coe_mk, p, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
            hT_pow, Module.algebraMap_end_apply]
        rw [← hlc]; exact hc
      have hp_zero : ∀ j : Fin r, p j = 0 := by
        by_contra hne
        push Not at hne
        let Sne : Finset (Fin r) := Finset.univ.filter (fun j => p j ≠ 0)
        have hSne : Sne.Nonempty := by
          obtain ⟨j, hj⟩ := hne
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        let j0 : Fin r := Sne.max' hSne
        have hj0_ne : p j0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Sne hSne)).2
        have hgt0 : ∀ i : Fin r, j0 < i → p i = 0 := by
          intro i hi
          by_contra hi_ne
          have himem : i ∈ Sne := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩
          have hle : i ≤ j0 := Finset.le_max' Sne i himem
          exact not_lt.mpr hle hi
        have hmem : p j0 ∈ Ij j0 := ⟨p, rfl, hgt0, hπκ_p⟩
        rw [hpj_span j0, Ideal.mem_span_singleton] at hmem
        have hdeg_le : d j0 ≤ (p j0).natDegree := Polynomial.natDegree_le_of_dvd hmem hj0_ne
        rcases hp_deg j0 with h0 | hlt
        · exact hj0_ne h0
        · omega
      ext ⟨j, k⟩
      have hcoeff := congrArg (fun q : κ[X] => q.coeff k.1) (hp_zero j)
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single k] at hcoeff
      · simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
      · intro l _ hlk
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hlk (Fin.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ k) h
    · -- Surjective (spanning)
      let spanB : Submodule κ Nκ :=
        Submodule.span κ (Set.range (TensorProduct.mk B κ N 1 ∘ bElem))
      have hspan_prefix : ∀ (m : ℕ), (hm : m ≤ r) →
          ∀ (p : Fin r → κ[X]), (∀ i : Fin r, m ≤ i.1 → p i = 0) → πκ p ∈ spanB := by
        intro m
        induction m with
        | zero =>
          intro _ p hp0
          have hpz : p = 0 := funext fun i => hp0 i (Nat.zero_le _)
          rw [hpz, map_zero]
          exact Submodule.zero_mem _
        | succ m ih =>
          intro hm p hp0
          let jm : Fin r := ⟨m, hm⟩
          -- Divide p jm by pj jm
          let q0 := p jm / pj jm
          let rem := p jm % pj jm
          have hdiv : pj jm * q0 + rem = p jm := EuclideanDomain.div_add_mod (p jm) (pj jm)
          -- Get relation in Ij jm for pj jm
          have hpj_mem : pj jm ∈ Ij jm := by
            rw [hpj_span jm]; exact Ideal.subset_span rfl
          obtain ⟨rel, hrel_jm, hrel_gt, hrel_zero⟩ := hpj_mem
          -- Decompose p = (p - q0 • rel) + q0 • rel? Wait: p' has coordinate jm equal to rem!
          let pLower : Fin r → κ[X] := fun i =>
            if i.1 < m then p i - q0 * rel i else 0
          have hp_eq : πκ p = πκ pLower + Polynomial.aeval T rem (vκ jm) := by
            have hqrel : πκ (fun i => q0 * rel i) = 0 := by
              have h1 : πκ (fun i => q0 * rel i) = Polynomial.aeval T q0 (πκ rel) := by
                simp only [πκ, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Module.End.mul_apply,
                  map_sum]
              rw [h1, hrel_zero, map_zero]
            have hdiff : πκ p = πκ (fun i => p i - q0 * rel i) := by
              have h1 : (fun i => p i - q0 * rel i) = p - (fun i => q0 * rel i) := rfl
              rw [h1, map_sub, hqrel, sub_zero]
            rw [hdiff]
            simp only [πκ, LinearMap.coe_mk, AddHom.coe_mk]
            have hpart : (Finset.univ : Finset (Fin r)) =
                insert jm (Finset.univ.filter (fun i : Fin r => i.1 < m) ∪
                  Finset.univ.filter (fun i : Fin r => m < i.1)) := by
              ext i
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
                true_and, true_iff, jm]
              rcases lt_trichotomy i.1 m with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inr h)
            conv_lhs => rw [hpart]
            rw [Finset.sum_insert, Finset.sum_union]
            · have hgt : ∑ i ∈ Finset.univ.filter (fun i : Fin r => m < i.1),
                  Polynomial.aeval T (p i - q0 * rel i) (vκ i) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hmi : m < i.1 := (Finset.mem_filter.mp hi).2
                rw [hp0 i (by omega), hrel_gt i hmi, mul_zero, sub_self, map_zero,
                  LinearMap.zero_apply]
              have hjm_val : p jm - q0 * rel jm = rem := by
                rw [hrel_jm, ← hdiv]; ring
              rw [hgt, add_zero, hjm_val, add_comm]
              congr 1
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hlt : i.1 < m
              · simp [pLower, hlt]
              · simp [pLower, hlt]
            · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
            · simp [jm]
          rw [hp_eq]
          refine Submodule.add_mem _ (ih (Nat.le_of_succ_le hm) pLower (fun i hi => by
            simp only [pLower, if_neg (not_lt.mpr hi)])) ?_
          -- Show aeval T rem (vκ jm) ∈ spanB since rem = 0 ∨ rem.natDegree < d jm
          have hrem_sum : rem = ∑ k : Fin (d jm), Polynomial.C (rem.coeff k.1) * Polynomial.X ^ k.1 := by
            apply Polynomial.ext; intro n
            rw [Polynomial.finsetSum_coeff]
            by_cases hn : n < d jm
            · rw [Finset.sum_eq_single ⟨n, hn⟩]
              · simp
              · intro k _ hkn
                rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hkn (Fin.ext h.symm))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hzero : rem.coeff n = 0 := by
                by_cases hr0 : rem = 0
                · simp [hr0]
                · have hlt : rem.degree < (pj jm).degree :=
                    Polynomial.degree_mod_lt (p jm) (hpj_ne jm)
                  rw [Polynomial.degree_eq_natDegree (hpj_ne jm)] at hlt
                  apply Polynomial.coeff_eq_zero_of_degree_lt
                  exact lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn))
              rw [hzero]
              exact (Finset.sum_eq_zero fun k _ => by
                rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := k.2; omega)]).symm
          rw [hrem_sum, map_sum, LinearMap.sum_apply]
          refine Submodule.sum_mem _ fun k _ => ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
            hT_pow, Module.algebraMap_end_apply]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨jm, k⟩, rfl⟩)
      intro z
      obtain ⟨p, rfl⟩ := hπκ_surj z
      have hz : πκ p ∈ spanB := hspan_prefix r le_rfl p (fun i hi => absurd i.2 (not_lt.mpr hi))
      dsimp only [spanB] at hz
      rw [← Finsupp.range_linearCombination] at hz
      exact LinearMap.mem_range.mp hz
  have hb_bij_B : Function.Bijective (Finsupp.linearCombination B bElem) :=
    Module.IsLocalRing.linearCombination_bijective_of_flat bElem hb_bij
  let Φ : (Idx → B) ≃ₗ[B] N :=
    (Finsupp.linearEquivFunOnFinite B B Idx).symm.trans
      (LinearEquiv.ofBijective (Finsupp.linearCombination B bElem) hb_bij_B)
  have hΦ_apply : ∀ c : Idx → B, Φ c = ∑ x : Idx, c x • bElem x := fun c => by
    change Finsupp.linearCombination B bElem ((Finsupp.linearEquivFunOnFinite B B Idx).symm c) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rfl
  -- Step 4.4: Explicit B[X]-basis w : Fin r → F of LinearMap.range v
  let coeffC : Fin r → Idx → B := fun i => Φ.symm (((Polynomial.X : B[X]) ^ d i) • vj i)
  let w : Fin r → F := fun i j =>
    (if i = j then Polynomial.X ^ d i else 0) -
      ∑ k : Fin (d j), Polynomial.C (coeffC i ⟨j, k⟩) * Polynomial.X ^ k.1
  have hw_mem : ∀ i : Fin r, π (w i) = 0 := by
    intro i
    have hw_decomp : w i = Pi.single i (Polynomial.X ^ d i) -
        ∑ x : Idx, (coeffC i x) • (Pi.single x.1 (Polynomial.X ^ x.2.1) : F) := by
      funext j
      change (if i = j then Polynomial.X ^ d i else 0) -
          ∑ k : Fin (d j), Polynomial.C (coeffC i ⟨j, k⟩) * Polynomial.X ^ k.1 =
        (Pi.single i (Polynomial.X ^ d i : B[X]) : Fin r → B[X]) j -
          (∑ x : Σ l : Fin r, Fin (d l),
            (coeffC i x) • (Pi.single x.1 (Polynomial.X ^ x.2.1) : Fin r → B[X])) j
      congr 1
      · by_cases hij : j = i
        · subst hij; simp
        · simp [Ne.symm hij]
      · rw [Finset.sum_apply, Fintype.sum_sigma]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => by
            simp only [Pi.smul_apply, Pi.single_eq_same, Polynomial.smul_eq_C_mul]
        · intro l _ hlj
          exact Finset.sum_eq_zero fun k _ => by
            simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hlj), smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
    rw [hw_decomp, map_sub, map_sum]
    have h1 : π (Pi.single i (Polynomial.X ^ d i)) = ((Polynomial.X : B[X]) ^ d i) • vj i := by
      have : Pi.single i (Polynomial.X ^ d i) = ((Polynomial.X : B[X]) ^ d i) • Pi.single i (1 : B[X]) := by
        ext j; by_cases hj : j = i <;> simp [hj]
      rw [this, map_smul]
    have h2 : (∑ x : Idx, π ((coeffC i x) • (Pi.single x.1 (Polynomial.X ^ x.2.1) : F))) =
        Φ (coeffC i) := by
      rw [hΦ_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [LinearMap.map_smul_of_tower]
      congr 1
      have : (Pi.single x.1 (Polynomial.X ^ x.2.1) : F) =
          ((Polynomial.X : B[X]) ^ x.2.1) • Pi.single x.1 (1 : B[X]) := by
        ext j; by_cases hj : j = x.1 <;> simp [hj]
      rw [this, map_smul]
    rw [h1, h2, Φ.apply_symm_apply, sub_self]
  let D : ℕ := Finset.univ.sup d
  have hd_le_D : ∀ j : Fin r, d j ≤ D := fun j => Finset.le_sup (f := d) (Finset.mem_univ j)
  -- Weighted reduction lemma
  have hreduce : ∀ (W : ℕ) (p : F),
      (∀ j : Fin r, p j = 0 ∨ (p j).natDegree + (D - d j) < W) →
      ∃ (q : Fin r → B[X]) (rem : F),
        (∀ j : Fin r, rem j = 0 ∨ (rem j).natDegree < d j) ∧
        p = (∑ i : Fin r, q i • w i) + rem := by
    intro W
    induction W with
    | zero =>
      intro p hp
      refine ⟨0, p, fun j => ?_, by simp⟩
      rcases hp j with h0 | hlt
      · exact Or.inl h0
      · omega
    | succ W ih =>
      intro p hp
      by_cases hWD : W < D
      · refine ⟨0, p, fun j => ?_, by simp⟩
        rcases hp j with h0 | hlt
        · exact Or.inl h0
        · have := hd_le_D j; right; omega
      · let m : ℕ := W - D
        have hmD : W = D + m := by omega
        let a : Fin r → B := fun i => (p i).coeff (m + d i)
        let qStep : Fin r → B[X] := fun i => Polynomial.C (a i) * Polynomial.X ^ m
        let p' : F := p - ∑ i : Fin r, qStep i • w i
        have hp'_bound : ∀ j : Fin r, p' j = 0 ∨ (p' j).natDegree + (D - d j) < W := by
          intro j
          by_cases hj0 : p' j = 0
          · exact Or.inl hj0
          · right
            have hcoeff0 : ∀ n : ℕ, m + d j ≤ n → (p' j).coeff n = 0 := by
              intro n hn
              change ((p - ∑ i : Fin r, qStep i • w i) j).coeff n = 0
              rw [Pi.sub_apply, Finset.sum_apply, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
              have hsum_eq : (∑ i : Fin r, ((qStep i • w i) j).coeff n) =
                  ∑ i : Fin r, (qStep i * w i j).coeff n := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rfl
              rw [hsum_eq]
              have hsum_eval :
                  (∑ i : Fin r, (qStep i * w i j).coeff n) = (if n = m + d j then a j else 0) := by
                have hterm : ∀ i : Fin r, (qStep i * w i j).coeff n =
                    (if i = j then (if n = m + d j then a j else 0) else 0) := by
                  intro i
                  simp only [w, mul_sub, Polynomial.coeff_sub, Finset.mul_sum,
                    Polynomial.finsetSum_coeff]
                  have hsub0 : ∑ k : Fin (d j),
                      (qStep i * (Polynomial.C (coeffC i ⟨j, k⟩) * Polynomial.X ^ k.1)).coeff n = 0 := by
                    refine Finset.sum_eq_zero fun k _ => ?_
                    have hmul_eq : qStep i * (Polynomial.C (coeffC i ⟨j, k⟩) * Polynomial.X ^ k.1) =
                        Polynomial.C (a i * coeffC i ⟨j, k⟩) * Polynomial.X ^ (m + k.1) := by
                      simp only [qStep, map_mul, pow_add]; ring
                    rw [hmul_eq, Polynomial.coeff_C_mul_X_pow, if_neg (by have := k.2; omega)]
                  rw [hsub0, sub_zero]
                  by_cases hij : i = j
                  · subst hij
                    simp only [↓reduceIte]
                    have hmul_eq : qStep i * Polynomial.X ^ d i =
                        Polynomial.C (a i) * Polynomial.X ^ (m + d i) := by
                      simp only [qStep, pow_add]; ring
                    rw [hmul_eq, Polynomial.coeff_C_mul_X_pow]
                  · simp [hij]
                simp_rw [hterm]
                rw [Finset.sum_ite_eq' Finset.univ j]
                simp
              rw [hsum_eval]
              by_cases hneq : n = m + d j
              · subst hneq; simp [a]
              · simp only [if_neg hneq, sub_zero]
                rcases hp j with hp0 | hplt
                · simp [hp0]
                · apply Polynomial.coeff_eq_zero_of_natDegree_lt
                  have := hd_le_D j; omega
            have hlt : (p' j).natDegree < m + d j := by
              by_contra hge
              have hzero := hcoeff0 (p' j).natDegree (Nat.le_of_not_lt hge)
              exact Polynomial.leadingCoeff_ne_zero.mpr hj0 hzero
            have := hd_le_D j; omega
        obtain ⟨q', rem, hrem, hp'_eq⟩ := ih p' hp'_bound
        refine ⟨qStep + q', rem, hrem, ?_⟩
        calc p = (∑ i : Fin r, qStep i • w i) + p' := (add_sub_cancel _ _).symm
          _ = (∑ i : Fin r, qStep i • w i) + ((∑ i : Fin r, q' i • w i) + rem) := by rw [hp'_eq]
          _ = (∑ i : Fin r, (qStep + q') i • w i) + rem := by
                simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]
  -- Build B[X]-linear equivalence (Fin r → B[X]) ≃ₗ[B[X]] LinearMap.range v
  let wMap : (Fin r → B[X]) →ₗ[B[X]] LinearMap.range v :=
    { toFun := fun q => ⟨∑ i : Fin r, q i • w i, by
        have hker : ∑ i : Fin r, q i • w i ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sum]
          exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hw_mem i, smul_zero]
        rwa [Submodule.ker_mkQ] at hker⟩
      map_add' := fun q1 q2 => by
        apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        apply Subtype.ext; simp [Finset.smul_sum, smul_smul] }
  have hwMap_bij : Function.Bijective wMap := by
    constructor
    · -- Injective
      rw [injective_iff_map_eq_zero]
      intro q hq
      have hq_val : (∑ i : Fin r, q i • w i) = 0 := congrArg Subtype.val hq
      by_contra hq_ne
      have hex_ne : ∃ i : Fin r, q i ≠ 0 := by
        by_contra hall; push Not at hall; exact hq_ne (funext hall)
      let M : ℕ := Finset.univ.sup (fun i => (q i).natDegree)
      have hex_M : ∃ j : Fin r, q j ≠ 0 ∧ (q j).natDegree = M := by
        let Sne : Finset (Fin r) := Finset.univ.filter (fun i => q i ≠ 0)
        have hSne : Sne.Nonempty := by
          obtain ⟨i, hi⟩ := hex_ne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        obtain ⟨j, hjSne, hj_eq⟩ := Finset.exists_mem_eq_sup' hSne (fun i => (q i).natDegree)
        have hj_ne : q j ≠ 0 := (Finset.mem_filter.mp hjSne).2
        refine ⟨j, hj_ne, ?_⟩
        apply le_antisymm
        · exact Finset.le_sup (f := fun i => (q i).natDegree) (Finset.mem_univ j)
        · rw [Finset.sup_le_iff]
          intro i _
          by_cases hi0 : q i = 0
          · simp [hi0]
          · rw [← hj_eq]
            exact Finset.le_sup' (fun i => (q i).natDegree)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)
      obtain ⟨j, hj_ne, hj_deg⟩ := hex_M
      have hcoeff : ∑ i : Fin r, (q i * w i j).coeff (M + d j) = 0 := by
        have h1 := congrArg (fun f : F => (f j).coeff (M + d j)) hq_val
        change ((∑ i : Fin r, q i • w i) j).coeff (M + d j) = (0 : B[X]).coeff (M + d j) at h1
        rw [Finset.sum_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h1
        exact h1
      have hterm : ∀ i : Fin r, (q i * w i j).coeff (M + d j) =
          if i = j then (q j).coeff M else 0 := by
        intro i
        simp only [w, mul_sub, Polynomial.coeff_sub, Finset.mul_sum, Polynomial.finsetSum_coeff]
        have hsub0 : ∑ k : Fin (d j),
            (q i * (Polynomial.C (coeffC i ⟨j, k⟩) * Polynomial.X ^ k.1)).coeff (M + d j) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [← mul_assoc, Polynomial.coeff_mul_X_pow']
          rw [if_pos (by have := k.2; omega)]
          rw [Polynomial.coeff_mul_C]
          have hqi_le : (q i).natDegree ≤ M :=
            Finset.le_sup (f := fun l => (q l).natDegree) (Finset.mem_univ i)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := k.2; omega), zero_mul]
        rw [hsub0, sub_zero]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Polynomial.coeff_mul_X_pow]
        · simp [hij]
      simp_rw [hterm] at hcoeff
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)] at hcoeff
      rw [← hj_deg] at hcoeff
      exact Polynomial.leadingCoeff_ne_zero.mpr hj_ne hcoeff
    · -- Surjective
      rintro ⟨p, hp⟩
      let W : ℕ := (Finset.univ.sup (fun j => (p j).natDegree + (D - d j))) + 1
      have hpW : ∀ j : Fin r, p j = 0 ∨ (p j).natDegree + (D - d j) < W := fun j =>
        Or.inr (Nat.lt_succ_of_le
          (Finset.le_sup (f := fun l => (p l).natDegree + (D - d l)) (Finset.mem_univ j)))
      obtain ⟨q, rem, hrem, hp_eq⟩ := hreduce W p hpW
      have hrem_zero : rem = 0 := by
        have hπ_p : π p = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hp
        have hπ_rem : π rem = 0 := by
          rw [hp_eq, map_add, map_sum] at hπ_p
          have hsum0 : ∑ i : Fin r, π (q i • w i) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [map_smul, hw_mem i, smul_zero]
          rwa [hsum0, zero_add] at hπ_p
        let c : Idx → B := fun x => (rem x.1).coeff x.2.1
        have hrem_decomp : rem = ∑ x : Idx, c x • (Pi.single x.1 (Polynomial.X ^ x.2.1) : F) := by
          funext j
          change rem j =
            (∑ x : Σ l : Fin r, Fin (d l),
              c x • (Pi.single x.1 (Polynomial.X ^ x.2.1) : Fin r → B[X])) j
          rw [Finset.sum_apply, Fintype.sum_sigma]
          rw [Finset.sum_eq_single j]
          · apply Polynomial.ext; intro n
            rw [Polynomial.finsetSum_coeff]
            by_cases hn : n < d j
            · rw [Finset.sum_eq_single ⟨n, hn⟩]
              · simp [c, Polynomial.smul_eq_C_mul]
              · intro k _ hkn
                simp only [Pi.smul_apply, Pi.single_eq_same, Polynomial.smul_eq_C_mul]
                rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hkn (Fin.ext h.symm))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have h0 : (rem j).coeff n = 0 := by
                rcases hrem j with hr0 | hrlt
                · simp [hr0]
                · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [h0]
              exact (Finset.sum_eq_zero fun k _ => by
                simp only [Pi.smul_apply, Pi.single_eq_same, Polynomial.smul_eq_C_mul,
                  Polynomial.coeff_C_mul_X_pow]
                rw [if_neg (by have := k.2; omega)]).symm
          · intro l _ hlj
            exact Finset.sum_eq_zero fun k _ => by
              simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hlj), smul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hΦc : Φ c = 0 := by
          rw [hΦ_apply, ← hπ_rem, hrem_decomp, map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [LinearMap.map_smul_of_tower]
          congr 1
          have : (Pi.single x.1 (Polynomial.X ^ x.2.1) : F) =
              ((Polynomial.X : B[X]) ^ x.2.1) • Pi.single x.1 (1 : B[X]) := by
            ext j; by_cases hj : j = x.1 <;> simp [hj]
          rw [this, map_smul]
        have hc0 : c = 0 := Φ.injective (by rw [hΦc, map_zero])
        rw [hrem_decomp]
        exact Finset.sum_eq_zero fun x _ => by rw [congrFun hc0 x, Pi.zero_apply, zero_smul]
      refine ⟨q, Subtype.ext ?_⟩
      change ∑ i : Fin r, q i • w i = p
      rw [hp_eq, hrem_zero, add_zero]
  let e1 : Q ≃ₗ[B[X]] LinearMap.range v := LinearEquiv.ofInjective v hv_inj
  let e2 : (Fin r → B[X]) ≃ₗ[B[X]] LinearMap.range v := LinearEquiv.ofBijective wMap hwMap_bij
  exact ⟨e1.trans e2.symm⟩

/-! ### Section 6: Step 5 -- Pure-Matrix Quillen Patching Theorem -/

lemma binomial_split {A : Type*} [CommRing A] (s t : A) :
    ∀ (k m n : ℕ), m + n = k → ∃ a b : A, a * s ^ m + b * t ^ n = (s + t) ^ k := by
  intro k
  induction k with
  | zero =>
    intro m n hmn
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    exact ⟨1, 0, by simp⟩
  | succ k ih =>
    intro m n hmn
    cases m with
    | zero =>
      have hn : n = k + 1 := by omega
      subst hn
      exact ⟨(s + t) ^ (k + 1), 0, by simp⟩
    | succ m =>
      cases n with
      | zero =>
        have hm : m + 1 = k + 1 := by omega
        rw [hm]
        exact ⟨0, (s + t) ^ (k + 1), by simp⟩
      | succ n =>
        obtain ⟨a1, b1, h1⟩ := ih m (n + 1) (by omega)
        obtain ⟨a2, b2, h2⟩ := ih (m + 1) n (by omega)
        refine ⟨a1 + a2 * t, b1 * s + b2, ?_⟩
        calc (a1 + a2 * t) * s ^ (m + 1) + (b1 * s + b2) * t ^ (n + 1)
            = s * (a1 * s ^ m + b1 * t ^ (n + 1)) + t * (a2 * s ^ (m + 1) + b2 * t ^ n) := by
              ring
          _ = s * (s + t) ^ k + t * (s + t) ^ k := by rw [h1, h2]
          _ = (s + t) ^ (k + 1) := by ring

lemma geom_sum_sub {K : Type*} [CommRing K] (α : K) :
    ∀ n : ℕ, 1 - α ^ n = (1 - α) * ∑ l ∈ Finset.range n, α ^ l := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    ring

/-- Entrywise ring-hom application on rectangular matrices. -/
def matMap {R S : Type*} [Semiring R] [Semiring S] {a b : ℕ} (f : R →+* S)
    (M : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin b) S :=
  M.map f

@[simp] lemma matMap_apply {R S : Type*} [Semiring R] [Semiring S] {a b : ℕ} (f : R →+* S)
    (M : Matrix (Fin a) (Fin b) R) (i : Fin a) (j : Fin b) :
    matMap f M i j = f (M i j) := rfl

lemma matMap_mul {R S : Type*} [CommRing R] [CommRing S] {a b c : ℕ}
    (f : R →+* S) (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin b) (Fin c) R) :
    matMap f (M * N) = matMap f M * matMap f N := by
  ext i j
  simp only [matMap_apply, Matrix.mul_apply, map_sum, map_mul]

lemma matMap_add {R S : Type*} [CommRing R] [CommRing S] {a b : ℕ}
    (f : R →+* S) (M N : Matrix (Fin a) (Fin b) R) :
    matMap f (M + N) = matMap f M + matMap f N := by
  ext i j; simp [matMap_apply]

lemma matMap_sub {R S : Type*} [CommRing R] [CommRing S] {a b : ℕ}
    (f : R →+* S) (M N : Matrix (Fin a) (Fin b) R) :
    matMap f (M - N) = matMap f M - matMap f N := by
  ext i j; simp [matMap_apply]

lemma matMap_zero {R S : Type*} [CommRing R] [CommRing S] {a b : ℕ}
    (f : R →+* S) : matMap f (0 : Matrix (Fin a) (Fin b) R) = 0 := by
  ext i j; simp [matMap_apply]

lemma matMap_one {R S : Type*} [CommRing R] [CommRing S] {a : ℕ}
    (f : R →+* S) : matMap f (1 : Matrix (Fin a) (Fin a) R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matMap_apply, Matrix.one_apply, h]

lemma matMap_smul {R S : Type*} [CommRing R] [CommRing S] {a b : ℕ}
    (f : R →+* S) (c : R) (M : Matrix (Fin a) (Fin b) R) :
    matMap f (c • M) = (f c) • matMap f M := by
  ext i j; simp [matMap_apply]

lemma matMap_comp {R S T : Type*} [Semiring R] [Semiring S] [Semiring T] {a b : ℕ}
    (g : S →+* T) (f : R →+* S) (M : Matrix (Fin a) (Fin b) R) :
    matMap (g.comp f) M = matMap g (matMap f M) := by
  ext i j; rfl

lemma matMap_injective {R S : Type*} [Semiring R] [Semiring S] {a b : ℕ} {f : R →+* S}
    (hf : Function.Injective f) :
    Function.Injective (matMap (a := a) (b := b) f) := by
  intro M N hMN
  ext i j
  exact hf (congrFun (congrFun hMN i) j)

/-- Ring endomorphism `p(X) ↦ p(α * X)` on `K[X]`. -/
noncomputable def polyScale {K : Type*} [CommRing K] (α : K) : K[X] →+* K[X] :=
  (Polynomial.aeval (Polynomial.C α * Polynomial.X)).toRingHom

lemma polyScale_C {K : Type*} [CommRing K] (α c : K) :
    polyScale α (Polynomial.C c) = Polynomial.C c := by
  simp [polyScale]

lemma polyScale_coeff {K : Type*} [CommRing K] (α : K) (p : K[X]) (n : ℕ) :
    (polyScale α p).coeff n = α ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial k c =>
    change (Polynomial.aeval (Polynomial.C α * Polynomial.X) (Polynomial.monomial k c)).coeff n =
      α ^ n * (Polynomial.monomial k c).coeff n
    rw [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp [mul_comm]
    · simp [hnk, Ne.symm hnk]

/-- Fixed-point submodule `{ v : Fin m → R | E *ᵥ v = v }` of an idempotent matrix `E`. -/
def ImMat {R : Type*} [CommRing R] {m : ℕ} (E : Matrix (Fin m) (Fin m) R) :
    Submodule R (Fin m → R) where
  carrier := { v | E.mulVec v = v }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change E.mulVec (x + y) = x + y
    rw [Matrix.mulVec_add, hx, hy]
  smul_mem' := fun a {x} hx => by
    change E.mulVec (a • x) = a • x
    rw [Matrix.mulVec_smul, hx]

lemma imMat_finite {R : Type*} [CommRing R] {m : ℕ} (E : Matrix (Fin m) (Fin m) R)
    (hE : E * E = E) : Module.Finite R (ImMat E) := by
  let proj : (Fin m → R) →ₗ[R] ImMat E :=
    { toFun := fun v => ⟨E.mulVec v, by
        change E.mulVec (E.mulVec v) = E.mulVec v
        rw [Matrix.mulVec_mulVec, hE]⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add E x y)
      map_smul' := fun a x => Subtype.ext (Matrix.mulVec_smul E a x) }
  have hsurj : Function.Surjective proj := fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩
  exact Module.Finite.of_surjective proj hsurj

lemma imMat_projective {R : Type*} [CommRing R] {m : ℕ} (E : Matrix (Fin m) (Fin m) R)
    (hE : E * E = E) : Module.Projective R (ImMat E) := by
  let incl : ImMat E →ₗ[R] (Fin m → R) := (ImMat E).subtype
  let proj : (Fin m → R) →ₗ[R] ImMat E :=
    { toFun := fun v => ⟨E.mulVec v, by
        change E.mulVec (E.mulVec v) = E.mulVec v
        rw [Matrix.mulVec_mulVec, hE]⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add E x y)
      map_smul' := fun a x => Subtype.ext (Matrix.mulVec_smul E a x) }
  refine Module.Projective.of_split incl proj ?_
  apply LinearMap.ext; rintro ⟨v, hv⟩
  exact Subtype.ext hv

lemma free_imMat_poly {A : Type} [CommRing A] [Nontrivial A] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) A)
    (hP : P * P = P) (hfree : Module.Free A (ImMat P)) :
    Module.Free A[X] (ImMat (matMap Polynomial.C P)) := by
  have _ : Module.Finite A (ImMat P) := imMat_finite P hP
  let b := Module.Free.chooseBasis A (ImMat P)
  have _ : Finite (Module.Free.ChooseBasisIndex A (ImMat P)) := Module.Finite.finite_basis b
  let _ : Fintype (Module.Free.ChooseBasisIndex A (ImMat P)) := Fintype.ofFinite _
  let r' : ℕ := Fintype.card (Module.Free.ChooseBasisIndex A (ImMat P))
  let eIdx : Module.Free.ChooseBasisIndex A (ImMat P) ≃ Fin r' := Fintype.equivFin _
  let e0 : ImMat P ≃ₗ[A] (Fin r' → A) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft A A eIdx.symm)
  let B1 : Matrix (Fin m) (Fin r') A := fun i j => (e0.symm (Pi.single j 1)).1 i
  let C1 : Matrix (Fin r') (Fin m) A := fun i j =>
    e0 ⟨P.mulVec (Pi.single j 1), by
      change P.mulVec (P.mulVec _) = P.mulVec _; rw [Matrix.mulVec_mulVec, hP]⟩ i
  have hB1_mulVec : ∀ x : Fin r' → A, B1.mulVec x = (e0.symm x).1 := by
    intro x
    have hx : x = ∑ j : Fin r', x j • Pi.single j (1 : A) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, B1, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply, map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hC1_mulVec : ∀ v : Fin m → A, C1.mulVec v = e0 ⟨P.mulVec v, by
      change P.mulVec (P.mulVec v) = P.mulVec v; rw [Matrix.mulVec_mulVec, hP]⟩ := by
    intro v
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : A) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hPv : (⟨P.mulVec v, by
        change P.mulVec (P.mulVec v) = P.mulVec v; rw [Matrix.mulVec_mulVec, hP]⟩ : ImMat P) =
        ∑ j : Fin m, v j • ⟨P.mulVec (Pi.single j 1), by
          change P.mulVec (P.mulVec _) = P.mulVec _; rw [Matrix.mulVec_mulVec, hP]⟩ := by
      apply Subtype.ext
      change P.mulVec v = _
      conv_lhs => rw [hv, Matrix.mulVec_sum]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.mulVec_smul]
    rw [hPv, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, C1, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hPB1 : P * B1 = B1 := by
    funext i j
    have h1 : (P * B1) i j = P.mulVec (e0.symm (Pi.single j 1)).1 i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct, B1]
    rw [h1, (e0.symm (Pi.single j 1)).2]
  have hC1B1 : C1 * B1 = 1 := by
    funext i j
    have h1 : (C1 * B1) i j = C1.mulVec (e0.symm (Pi.single j 1)).1 i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct, B1]
    rw [h1, hC1_mulVec]
    have h2 : (⟨P.mulVec (e0.symm (Pi.single j 1)).1, by
        change P.mulVec (P.mulVec _) = P.mulVec _; rw [Matrix.mulVec_mulVec, hP]⟩ : ImMat P) =
        e0.symm (Pi.single j 1) := Subtype.ext (e0.symm (Pi.single j 1)).2
    rw [h2, e0.apply_symm_apply]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hB1C1 : B1 * C1 = P := by
    funext i j
    have h1 : (B1 * C1) i j = B1.mulVec (fun k => C1 k j) i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct]
    have h2 : (fun k => C1 k j) = e0 ⟨P.mulVec (Pi.single j 1), by
        change P.mulVec (P.mulVec _) = P.mulVec _; rw [Matrix.mulVec_mulVec, hP]⟩ := rfl
    rw [h1, hB1_mulVec, h2, e0.symm_apply_apply]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let P_poly := matMap Polynomial.C P
  let B1p := matMap Polynomial.C B1
  let C1p := matMap Polynomial.C C1
  have hP_B1p : P_poly * B1p = B1p := by rw [← matMap_mul, hPB1]
  have hC1p_B1p : C1p * B1p = 1 := by rw [← matMap_mul, hC1B1, matMap_one]
  have hB1p_C1p : B1p * C1p = P_poly := by rw [← matMap_mul, hB1C1]
  let ePoly : (Fin r' → A[X]) ≃ₗ[A[X]] ImMat P_poly :=
    { toFun := fun x => ⟨B1p.mulVec x, by
        change P_poly.mulVec (B1p.mulVec x) = B1p.mulVec x
        rw [Matrix.mulVec_mulVec, hP_B1p]⟩
      invFun := fun v => C1p.mulVec v.1
      left_inv := fun x => by
        change C1p.mulVec (B1p.mulVec x) = x
        rw [Matrix.mulVec_mulVec, hC1p_B1p, Matrix.one_mulVec]
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        change B1p.mulVec (C1p.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hB1p_C1p]
        exact hv
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add B1p x y)
      map_smul' := fun a x => Subtype.ext (Matrix.mulVec_smul B1p a x) }
  exact Module.Free.of_equiv ePoly

/-- Clear denominators of a polynomial matrix over `(Localization.AtPrime 𝔪)[X]` into `A[X]`. -/
lemma exists_clear_denom_atPrime {A : Type} [CommRing A] (𝔪 : Ideal A) [𝔪.IsPrime]
    {m : ℕ} (M : Matrix (Fin m) (Fin m) (Localization.AtPrime 𝔪)[X]) :
    ∃ (c : 𝔪.primeCompl) (M_A : Matrix (Fin m) (Fin m) A[X]),
      matMap (Polynomial.mapRingHom (algebraMap A (Localization.AtPrime 𝔪))) M_A =
        Polynomial.C (algebraMap A (Localization.AtPrime 𝔪) (c : A)) • M := by
  let B := Localization.AtPrime 𝔪
  have hpoly : ∀ (p : B[X]), ∃ (c : 𝔪.primeCompl) (q : A[X]),
      Polynomial.map (algebraMap A B) q = Polynomial.C (algebraMap A B (c : A)) * p := by
    intro p
    have hcoeff : ∀ k : ℕ, ∃ (a : A) (c : 𝔪.primeCompl),
        algebraMap A B (c : A) * p.coeff k = algebraMap A B a := fun k => by
      obtain ⟨⟨a, c⟩, hk⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl (p.coeff k)
      have hk' : IsLocalization.mk' B a c = p.coeff k := hk
      refine ⟨a, c, ?_⟩
      rw [← hk', mul_comm, IsLocalization.mk'_spec B a c]
    choose ak ck hck using hcoeff
    let c : 𝔪.primeCompl := ∏ k ∈ p.support, ck k
    let q : A[X] := ∑ k ∈ p.support,
      Polynomial.monomial k ((∏ l ∈ p.support.erase k, (ck l : A)) * ak k)
    refine ⟨c, q, ?_⟩
    apply Polynomial.ext; intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, map_mul, map_prod]
        rw [← hck n]
        have hprod : algebraMap A B (c : A) =
            (∏ l ∈ p.support.erase n, algebraMap A B (ck l : A)) * algebraMap A B (ck n : A) := by
          simp only [c, Submonoid.coe_finsetProd, map_prod]
          rw [mul_comm]
          exact (Finset.mul_prod_erase p.support (fun l => algebraMap A B (ck l : A)) hn).symm
        rw [hprod, mul_assoc]
      · intro k _ hkn; simp [hkn]
      · intro h; exact absurd hn h
    · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hp0, mul_zero]
      have hsum0 : ∑ k ∈ p.support, (if k = n then
          (∏ l ∈ p.support.erase k, (ck l : A)) * ak k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne : k ≠ n := fun h => hn (h ▸ hk)
          simp [hne]
      rw [hsum0, map_zero]
  have hentry : ∀ p : Fin m × Fin m, ∃ (c : 𝔪.primeCompl) (q : A[X]),
      Polynomial.map (algebraMap A B) q = Polynomial.C (algebraMap A B (c : A)) * M p.1 p.2 :=
    fun p => hpoly (M p.1 p.2)
  choose cij qij hqij using hentry
  let c : 𝔪.primeCompl := ∏ p : Fin m × Fin m, cij p
  let M_A : Matrix (Fin m) (Fin m) A[X] := fun i j =>
    Polynomial.C (∏ p ∈ Finset.univ.erase (i, j), (cij p : A)) * qij (i, j)
  refine ⟨c, M_A, ?_⟩
  funext i j
  change Polynomial.map (algebraMap A B)
      (Polynomial.C (∏ p ∈ Finset.univ.erase (i, j), (cij p : A)) * qij (i, j)) =
    Polynomial.C (algebraMap A B (c : A)) * M i j
  rw [Polynomial.map_mul, Polynomial.map_C, hqij (i, j)]
  have hprod : algebraMap A B (c : A) =
      algebraMap A B (∏ p ∈ Finset.univ.erase (i, j), (cij p : A)) *
        algebraMap A B (cij (i, j) : A) := by
    simp only [c, Submonoid.coe_finsetProd, ← map_mul]
    congr 1
    rw [mul_comm]
    exact (Finset.mul_prod_erase Finset.univ (fun p : Fin m × Fin m => (cij p : A))
      (Finset.mem_univ (i, j))).symm
  rw [hprod, map_mul, mul_assoc]

/-- Lift a matrix over `K[X]` whose every coefficient lies in `range ι` back to `A[X]`. -/
lemma exists_mat_of_coeff_mem_range {A K : Type*} [CommRing A] [CommRing K] {m : ℕ}
    (ι : A →+* K) (N : Matrix (Fin m) (Fin m) K[X])
    (h : ∀ (i j : Fin m) (n : ℕ), ∃ a : A, ι a = (N i j).coeff n) :
    ∃ N_A : Matrix (Fin m) (Fin m) A[X], matMap (Polynomial.mapRingHom ι) N_A = N := by
  choose f hf using h
  let N_A : Matrix (Fin m) (Fin m) A[X] := fun i j =>
    ∑ n ∈ (N i j).support, Polynomial.monomial n (f i j n)
  refine ⟨N_A, ?_⟩
  funext i j
  change Polynomial.map ι (∑ n ∈ (N i j).support, Polynomial.monomial n (f i j n)) = N i j
  apply Polynomial.ext; intro n
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ (N i j).support
  · rw [Finset.sum_eq_single n]
    · simp [hf i j n]
    · intro k _ hkn; simp [Polynomial.coeff_monomial, hkn]
    · intro h; exact absurd hn h
  · have hsum0 : ∑ k ∈ (N i j).support, (Polynomial.monomial k (f i j k)).coeff n = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hne : k ≠ n := fun h => hn (h ▸ hk)
        simp [Polynomial.coeff_monomial, hne]
    rw [hsum0, map_zero, Polynomial.notMem_support_iff.mp hn]

/-- Pure-matrix extendedness predicate for an idempotent polynomial matrix `E` at `s ∈ A`. -/
def IsExtMat {A : Type} [CommRing A] {m : ℕ} (E : Matrix (Fin m) (Fin m) A[X]) (s : A) : Prop :=
  let P_poly := matMap Polynomial.C (matMap (Polynomial.evalRingHom 0) E)
  ∃ (k : ℕ) (U V : Matrix (Fin m) (Fin m) A[X]),
    E * U = U ∧ U * P_poly = U ∧
    P_poly * V = V ∧ V * E = V ∧
    V * U = Polynomial.C (s ^ k) • P_poly ∧
    U * V = Polynomial.C (s ^ k) • E

lemma quillen_clear_scale {A K : Type} [CommRing A] [Field K]
    (ι : A →+* K) (hι_inj : Function.Injective ι) {m : ℕ}
    (P : Matrix (Fin m) (Fin m) A)
    (s t w b : A) (k1 k2 e d : ℕ)
    (ht0 : t ≠ 0) (hw0 : w ≠ 0) (he : k2 ≤ e)
    (N : Matrix (Fin m) (Fin m) K[X]) (N_A : Matrix (Fin m) (Fin m) A[X])
    (hN_clear : Polynomial.C (ι (s ^ k1 * t ^ k2)) • N =
      matMap (Polynomial.mapRingHom ι) N_A)
    (hN_c0 : ∀ i j, (N i j).coeff 0 = ι (P i j))
    (hN_deg : ∀ i j, (N i j).natDegree ≤ d) :
    ∃ S_A : Matrix (Fin m) (Fin m) A[X],
      matMap (Polynomial.mapRingHom ι) S_A =
        Polynomial.C (ι (w ^ (2 * d * e) * s ^ k1)) •
          matMap (polyScale (ι (b * t ^ e) * (ι (w ^ (2 * e)))⁻¹)) N := by
  have htK : ι t ≠ 0 := fun h => ht0 (hι_inj (by rw [h, map_zero]))
  have hwK : ι w ≠ 0 := fun h => hw0 (hι_inj (by rw [h, map_zero]))
  have htk2K : ι (t ^ k2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero k2 htK
  let α : K := ι (b * t ^ e) * (ι (w ^ (2 * e)))⁻¹
  apply exists_mat_of_coeff_mem_range ι
  intro i j n
  simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul, matMap_apply, polyScale_coeff]
  by_cases hn0 : n = 0
  · subst hn0
    rw [pow_zero, one_mul, hN_c0 i j, ← map_mul]
    exact ⟨w ^ (2 * d * e) * s ^ k1 * P i j, rfl⟩
  · by_cases hnd : d < n
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hN_deg i j) hnd),
        mul_zero, mul_zero]
      exact ⟨0, map_zero ι⟩
    · have hle : n ≤ d := Nat.le_of_not_lt hnd
      have hge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hc := congrArg (fun p : K[X] => p.coeff n) (congrFun (congrFun hN_clear i) j)
      change (Polynomial.C (ι (s ^ k1 * t ^ k2)) * N i j).coeff n =
        (Polynomial.map ι (N_A i j)).coeff n at hc
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
      let c : A := (N_A i j).coeff n
      refine ⟨w ^ (2 * (d - n) * e) * b ^ n * t ^ (n * e - k2) * c, ?_⟩
      have hden_ne : ι (w ^ (2 * n * e) * t ^ k2) ≠ 0 := by
        rw [map_mul, map_pow]
        exact mul_ne_zero (pow_ne_zero _ hwK) htk2K
      apply mul_left_cancel₀ hden_ne
      have hpow_w : 2 * n * e + 2 * (d - n) * e = 2 * d * e := by
        have : n + (d - n) = d := Nat.add_sub_of_le hle
        calc 2 * n * e + 2 * (d - n) * e = 2 * (n + (d - n)) * e := by ring
          _ = 2 * d * e := by rw [this]
      have hpow_t : k2 + (n * e - k2) = n * e := by
        have h1 : e ≤ n * e := Nat.le_mul_of_pos_left e hge1
        exact Nat.add_sub_of_le (le_trans he h1)
      have hLHS : ι (w ^ (2 * n * e) * t ^ k2) *
          ι (w ^ (2 * (d - n) * e) * b ^ n * t ^ (n * e - k2) * c) =
          ι (w ^ (2 * d * e) * b ^ n * t ^ (n * e) * c) := by
        rw [← map_mul]; congr 1
        calc w ^ (2 * n * e) * t ^ k2 * (w ^ (2 * (d - n) * e) * b ^ n * t ^ (n * e - k2) * c)
            = (w ^ (2 * n * e) * w ^ (2 * (d - n) * e)) * b ^ n *
                (t ^ k2 * t ^ (n * e - k2)) * c := by ring
          _ = w ^ (2 * d * e) * b ^ n * t ^ (n * e) * c := by
                rw [← pow_add, ← pow_add, hpow_w, hpow_t]
      have hαn : ι (w ^ (2 * n * e)) * α ^ n = ι (b ^ n * t ^ (n * e)) := by
        simp only [α, mul_pow, inv_pow, ← map_pow]
        have h1 : (w ^ (2 * e)) ^ n = w ^ (2 * n * e) := by rw [← pow_mul]; congr 1; ring
        have h2 : (t ^ e) ^ n = t ^ (n * e) := by rw [← pow_mul]; congr 1; ring
        rw [h1, h2]
        have hne : ι (w ^ (2 * n * e)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hwK
        rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
      rw [hLHS]
      calc ι (w ^ (2 * d * e) * b ^ n * t ^ (n * e) * c)
          = ι (w ^ (2 * d * e)) * ι (b ^ n * t ^ (n * e)) * ι c := by
              simp only [map_mul, mul_assoc]
        _ = ι (w ^ (2 * d * e)) * (ι (w ^ (2 * n * e)) * α ^ n) *
              (ι (s ^ k1 * t ^ k2) * (N i j).coeff n) := by rw [← hαn, ← hc]
        _ = ι (w ^ (2 * n * e) * t ^ k2) *
              (ι (w ^ (2 * d * e) * s ^ k1) * (α ^ n * (N i j).coeff n)) := by
              simp only [map_mul]; ring

lemma quillen_diff_decomp {A K : Type} [CommRing A] [Field K]
    (ι : A →+* K) (hι_inj : Function.Injective ι) {m : ℕ}
    (s t w a b : A) (k1 k2 e d : ℕ)
    (hw0 : w ≠ 0) (hab_w : a * s ^ e + b * t ^ e = w ^ (2 * e))
    (N : Matrix (Fin m) (Fin m) K[X]) (N_A : Matrix (Fin m) (Fin m) A[X])
    (hN_clear : Polynomial.C (ι (s ^ k1 * t ^ k2)) • N =
      matMap (Polynomial.mapRingHom ι) N_A)
    (hN_deg : ∀ i j, (N i j).natDegree ≤ d) :
    ∃ (R : Matrix (Fin m) (Fin m) K[X]) (R_A : Matrix (Fin m) (Fin m) A[X]),
      N - matMap (polyScale (ι (b * t ^ e) * (ι (w ^ (2 * e)))⁻¹)) N =
        Polynomial.C (ι (a * s ^ e) * (ι (w ^ (2 * e)))⁻¹) • R ∧
      matMap (Polynomial.mapRingHom ι) R_A =
        Polynomial.C (ι (w ^ (2 * d * e) * s ^ k1 * t ^ k2)) • R := by
  have hwK : ι w ≠ 0 := fun h => hw0 (hι_inj (by rw [h, map_zero]))
  have hw2eK : ι (w ^ (2 * e)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hwK
  let α : K := ι (b * t ^ e) * (ι (w ^ (2 * e)))⁻¹
  let β : K := ι (a * s ^ e) * (ι (w ^ (2 * e)))⁻¹
  have h1subα : 1 - α = β := by
    have hαβ : α + β = 1 := by
      simp only [α, β, ← add_mul, ← map_add]
      rw [add_comm (b * t ^ e), hab_w, mul_inv_cancel₀ hw2eK]
    rw [← hαβ]; ring
  let R : Matrix (Fin m) (Fin m) K[X] := fun i j =>
    ∑ n ∈ Finset.Icc 1 d,
      Polynomial.monomial n ((N i j).coeff n * ∑ l ∈ Finset.range n, α ^ l)
  have hsub : N - matMap (polyScale α) N = Polynomial.C β • R := by
    funext i j
    change N i j - polyScale α (N i j) = Polynomial.C β * R i j
    apply Polynomial.ext; intro n
    simp only [Polynomial.coeff_sub, polyScale_coeff, Polynomial.coeff_C_mul, R,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn0 : n = 0
    · subst hn0
      rw [pow_zero, one_mul, sub_self]
      have hsum0 : ∑ k ∈ Finset.Icc 1 d,
          (if k = 0 then (N i j).coeff k * ∑ l ∈ Finset.range k, α ^ l else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          simp [show k ≠ 0 by omega]
      rw [hsum0, mul_zero]
    · by_cases hnd : d < n
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hN_deg i j) hnd),
          mul_zero, sub_self]
        have hsum0 : ∑ k ∈ Finset.Icc 1 d,
            (if k = n then (N i j).coeff k * ∑ l ∈ Finset.range k, α ^ l else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have : k ≤ d := (Finset.mem_Icc.mp hk).2
            simp [show k ≠ n by omega]
        rw [hsum0, mul_zero]
      · have hmem : n ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single n]
        · simp only [↓reduceIte]
          have hgeom := geom_sum_sub α n
          rw [h1subα] at hgeom
          calc (N i j).coeff n - α ^ n * (N i j).coeff n
              = (1 - α ^ n) * (N i j).coeff n := by ring
            _ = β * ((N i j).coeff n * ∑ l ∈ Finset.range n, α ^ l) := by rw [hgeom]; ring
        · intro k _ hkn; simp [hkn]
        · intro h; exact absurd hmem h
  have hR_clear : ∃ R_A : Matrix (Fin m) (Fin m) A[X],
      matMap (Polynomial.mapRingHom ι) R_A =
        Polynomial.C (ι (w ^ (2 * d * e) * s ^ k1 * t ^ k2)) • R := by
    apply exists_mat_of_coeff_mem_range ι
    intro i j n
    change ∃ a : A, ι a = (Polynomial.C (ι (w ^ (2 * d * e) * s ^ k1 * t ^ k2)) * R i j).coeff n
    simp only [Polynomial.coeff_C_mul, R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n ∈ Finset.Icc 1 d
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte]
        have hc := congrArg (fun p : K[X] => p.coeff n) (congrFun (congrFun hN_clear i) j)
        change (Polynomial.C (ι (s ^ k1 * t ^ k2)) * N i j).coeff n =
          (Polynomial.map ι (N_A i j)).coeff n at hc
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
        let c : A := (N_A i j).coeff n
        have hsum_range : ∃ g : A,
            ι g = ι (w ^ (2 * d * e)) * ∑ l ∈ Finset.range n, α ^ l := by
          refine ⟨∑ l ∈ Finset.range n, w ^ (2 * (d - l) * e) * b ^ l * t ^ (l * e), ?_⟩
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hl_le : l ≤ d := le_trans (Nat.le_of_lt (Finset.mem_range.mp hl))
            (Finset.mem_Icc.mp hmem).2
          have hne : ι (w ^ (2 * l * e)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hwK
          apply mul_left_cancel₀ hne
          have hpow_w : 2 * l * e + 2 * (d - l) * e = 2 * d * e := by
            have : l + (d - l) = d := Nat.add_sub_of_le hl_le
            calc 2 * l * e + 2 * (d - l) * e = 2 * (l + (d - l)) * e := by ring
              _ = 2 * d * e := by rw [this]
          have hαl : ι (w ^ (2 * l * e)) * α ^ l = ι (b ^ l * t ^ (l * e)) := by
            simp only [α, mul_pow, inv_pow, ← map_pow]
            have h1 : (w ^ (2 * e)) ^ l = w ^ (2 * l * e) := by rw [← pow_mul]; congr 1; ring
            have h2 : (t ^ e) ^ l = t ^ (l * e) := by rw [← pow_mul]; congr 1; ring
            rw [h1, h2, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
          calc ι (w ^ (2 * l * e)) * ι (w ^ (2 * (d - l) * e) * b ^ l * t ^ (l * e))
              = ι (w ^ (2 * d * e) * b ^ l * t ^ (l * e)) := by
                rw [← map_mul]; congr 1
                calc w ^ (2 * l * e) * (w ^ (2 * (d - l) * e) * b ^ l * t ^ (l * e))
                    = (w ^ (2 * l * e) * w ^ (2 * (d - l) * e)) * b ^ l * t ^ (l * e) := by ring
                  _ = w ^ (2 * d * e) * b ^ l * t ^ (l * e) := by rw [← pow_add, hpow_w]
            _ = ι (w ^ (2 * d * e)) * ι (b ^ l * t ^ (l * e)) := by simp only [map_mul, mul_assoc]
            _ = ι (w ^ (2 * d * e)) * (ι (w ^ (2 * l * e)) * α ^ l) := by rw [← hαl]
            _ = ι (w ^ (2 * l * e)) * (ι (w ^ (2 * d * e)) * α ^ l) := by ring
        obtain ⟨g, hg⟩ := hsum_range
        refine ⟨c * g, ?_⟩
        rw [map_mul, hg, ← hc]
        simp only [map_mul]; ring
      · intro k _ hkn; simp [hkn]
      · intro h; exact absurd hmem h
    · have hsum0 : ∑ k ∈ Finset.Icc 1 d,
          (if k = n then (N i j).coeff k * ∑ l ∈ Finset.range k, α ^ l else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne : k ≠ n := fun h => hmem (h ▸ hk)
          simp [hne]
      rw [hsum0, mul_zero]
      exact ⟨0, map_zero ι⟩
  obtain ⟨R_A, hR_A⟩ := hR_clear
  exact ⟨R, R_A, hsub, hR_A⟩

/-- Normalize an extendedness witness `(U, V)` at `X = 0` so `U'(0) = V'(0) = s^k • P`. -/
lemma quillen_normalize {A : Type} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) A[X]) {s : A} (hs : IsExtMat E s) :
    let ev0 : A[X] →+* A := Polynomial.evalRingHom 0
    let P : Matrix (Fin m) (Fin m) A := matMap ev0 E
    let P_poly : Matrix (Fin m) (Fin m) A[X] := matMap Polynomial.C P
    ∃ (k : ℕ) (U' V' : Matrix (Fin m) (Fin m) A[X]),
      E * U' = U' ∧ U' * P_poly = U' ∧ P_poly * V' = V' ∧ V' * E = V' ∧
      V' * U' = Polynomial.C (s ^ (2 * k)) • P_poly ∧
      U' * V' = Polynomial.C (s ^ (2 * k)) • E ∧
      matMap ev0 U' = (s ^ k) • P ∧ matMap ev0 V' = (s ^ k) • P := by
  let ev0 : A[X] →+* A := Polynomial.evalRingHom 0
  let P : Matrix (Fin m) (Fin m) A := matMap ev0 E
  let P_poly : Matrix (Fin m) (Fin m) A[X] := matMap Polynomial.C P
  obtain ⟨k, U, V, hEU, hUP, hPV, hVE, hVU, hUV⟩ := hs
  let U0 : Matrix (Fin m) (Fin m) A[X] := matMap Polynomial.C (matMap ev0 U)
  let V0 : Matrix (Fin m) (Fin m) A[X] := matMap Polynomial.C (matMap ev0 V)
  let U' : Matrix (Fin m) (Fin m) A[X] := U * V0
  let V' : Matrix (Fin m) (Fin m) A[X] := U0 * V
  have hPev : matMap ev0 P_poly = P := by funext i j; simp [P_poly, ev0]
  have hU0V0 : U0 * V0 = Polynomial.C (s ^ k) • P_poly := by
    change matMap Polynomial.C (matMap ev0 U) * matMap Polynomial.C (matMap ev0 V) = _
    rw [← matMap_mul, ← matMap_mul, hUV, matMap_smul, matMap_smul]
    simp [ev0, P_poly, P]
  have hV0U0 : V0 * U0 = Polynomial.C (s ^ k) • P_poly := by
    change matMap Polynomial.C (matMap ev0 V) * matMap Polynomial.C (matMap ev0 U) = _
    rw [← matMap_mul, ← matMap_mul, hVU, matMap_smul, matMap_smul, hPev]
    simp [ev0, P_poly]
  have hV0P : V0 * matMap Polynomial.C (matMap (Polynomial.evalRingHom 0) E) = V0 := by
    change matMap Polynomial.C (matMap ev0 V) * matMap Polynomial.C (matMap ev0 E) = _
    rw [← matMap_mul, ← matMap_mul, hVE]
  have hPU0 : matMap Polynomial.C (matMap (Polynomial.evalRingHom 0) E) * U0 = U0 := by
    change matMap Polynomial.C (matMap ev0 E) * matMap Polynomial.C (matMap ev0 U) = _
    rw [← matMap_mul, ← matMap_mul, hEU]
  have hPV0 : P_poly * V0 = V0 := by
    change matMap Polynomial.C P * matMap Polynomial.C (matMap ev0 V) = _
    rw [← hPev, ← matMap_mul, ← matMap_mul, hPV]
  refine ⟨k, U', V', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [U', ← Matrix.mul_assoc, hEU]
  · simp only [U', Matrix.mul_assoc, hV0P]
  · simp only [V', ← Matrix.mul_assoc, hPU0]
  · simp only [V', Matrix.mul_assoc, hVE]
  · calc V' * U' = U0 * (V * U) * V0 := by simp only [U', V', Matrix.mul_assoc]
      _ = U0 * (Polynomial.C (s ^ k) • P_poly) * V0 := by rw [hVU]
      _ = Polynomial.C (s ^ k) • (U0 * (P_poly * V0)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = Polynomial.C (s ^ k) • (U0 * V0) := by rw [hPV0]
      _ = Polynomial.C (s ^ (2 * k)) • P_poly := by
            rw [hU0V0, smul_smul, ← map_mul, two_mul, pow_add]
  · calc U' * V' = U * (V0 * U0) * V := by simp only [U', V', Matrix.mul_assoc]
      _ = U * (Polynomial.C (s ^ k) • P_poly) * V := by rw [hV0U0]
      _ = Polynomial.C (s ^ k) • ((U * P_poly) * V) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = Polynomial.C (s ^ (2 * k)) • E := by
            rw [hUP, hUV, smul_smul, ← map_mul, two_mul, pow_add]
  · have h1 : matMap ev0 V0 = matMap ev0 V := by funext i j; simp [V0, ev0]
    rw [matMap_mul, h1, ← matMap_mul, hUV, matMap_smul]; simp
  · have h1 : matMap ev0 U0 = matMap ev0 U := by funext i j; simp [U0, ev0]
    rw [matMap_mul, h1, ← matMap_mul, hUV, matMap_smul]; simp [ev0]

/-- Final gluing step of Quillen patching given cleared matrices over `s` and `t`. -/
lemma quillen_glue_step {A K : Type} [CommRing A] [Field K]
    (ι : A →+* K) (hι_inj : Function.Injective ι) {m : ℕ}
    (E P_poly : Matrix (Fin m) (Fin m) A[X])
    (s t w a b : A) (k1 k2 e d : ℕ)
    (he_eq : e = 2 * k1 + 2 * k2) (hab_w : a * s ^ e + b * t ^ e = w ^ (2 * e))
    (U_glued V_glued : Matrix (Fin m) (Fin m) K[X])
    (A_s A_t B_s B_t : Matrix (Fin m) (Fin m) A[X])
    (hAs : matMap (Polynomial.mapRingHom ι) A_s =
      Polynomial.C (ι (w ^ (2 * d * e) * s ^ (2 * k1))) • U_glued)
    (hAt : matMap (Polynomial.mapRingHom ι) A_t =
      Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2))) • U_glued)
    (hBs : matMap (Polynomial.mapRingHom ι) B_s =
      Polynomial.C (ι (w ^ (2 * d * e) * s ^ (2 * k1))) • V_glued)
    (hBt : matMap (Polynomial.mapRingHom ι) B_t =
      Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2))) • V_glued)
    (hEUg : matMap (Polynomial.mapRingHom ι) E * U_glued = U_glued)
    (hUgP : U_glued * matMap (Polynomial.mapRingHom ι) P_poly = U_glued)
    (hPVg : matMap (Polynomial.mapRingHom ι) P_poly * V_glued = V_glued)
    (hVgE : V_glued * matMap (Polynomial.mapRingHom ι) E = V_glued)
    (hVgUg : V_glued * U_glued = matMap (Polynomial.mapRingHom ι) P_poly)
    (hUgVg : U_glued * V_glued = matMap (Polynomial.mapRingHom ι) E) :
    ∃ (k : ℕ) (U_w V_w : Matrix (Fin m) (Fin m) A[X]),
      E * U_w = U_w ∧ U_w * P_poly = U_w ∧
      P_poly * V_w = V_w ∧ V_w * E = V_w ∧
      V_w * U_w = Polynomial.C (w ^ k) • P_poly ∧
      U_w * V_w = Polynomial.C (w ^ k) • E := by
  let ιX : A[X] →+* K[X] := Polynomial.mapRingHom ι
  have hιX_inj : Function.Injective ιX := Polynomial.map_injective ι hι_inj
  have hιC : ∀ x : A, ιX (Polynomial.C x) = Polynomial.C (ι x) := fun _ => Polynomial.map_C _
  let K_exp : ℕ := 4 * d * e + 4 * e
  let U_w : Matrix (Fin m) (Fin m) A[X] :=
    Polynomial.C (a * w ^ (2 * d * e + 2 * e) * s ^ (2 * k2)) • A_s +
      Polynomial.C (b * t ^ (2 * k1)) • A_t
  let V_w : Matrix (Fin m) (Fin m) A[X] :=
    Polynomial.C (a * w ^ (2 * d * e + 2 * e) * s ^ (2 * k2)) • B_s +
      Polynomial.C (b * t ^ (2 * k1)) • B_t
  have hcomb : a * w ^ (2 * d * e + 2 * e) * s ^ (2 * k2) * (w ^ (2 * d * e) * s ^ (2 * k1)) +
      b * t ^ (2 * k1) * (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2)) = w ^ K_exp := by
    have hw1 : w ^ (2 * d * e + 2 * e) * w ^ (2 * d * e) = w ^ (4 * d * e + 2 * e) := by
      rw [← pow_add]; congr 1; ring
    have hs1 : s ^ (2 * k2) * s ^ (2 * k1) = s ^ e := by rw [← pow_add]; congr 1; omega
    have ht1 : t ^ (2 * k1) * t ^ (2 * k2) = t ^ e := by rw [← pow_add]; congr 1; omega
    have hw2 : w ^ (4 * d * e + 2 * e) * w ^ (2 * e) = w ^ K_exp := by
      rw [← pow_add]; congr 1; omega
    calc a * w ^ (2 * d * e + 2 * e) * s ^ (2 * k2) * (w ^ (2 * d * e) * s ^ (2 * k1)) +
          b * t ^ (2 * k1) * (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2))
        = w ^ (4 * d * e + 2 * e) * (a * (s ^ (2 * k2) * s ^ (2 * k1)) +
            b * (t ^ (2 * k1) * t ^ (2 * k2))) := by rw [← hw1]; ring
      _ = w ^ (4 * d * e + 2 * e) * (a * s ^ e + b * t ^ e) := by rw [hs1, ht1]
      _ = w ^ (4 * d * e + 2 * e) * w ^ (2 * e) := by rw [hab_w]
      _ = w ^ K_exp := hw2
  have hAs' : matMap ιX A_s = Polynomial.C (ι (w ^ (2 * d * e) * s ^ (2 * k1))) • U_glued := hAs
  have hAt' : matMap ιX A_t = Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2))) • U_glued := hAt
  have hBs' : matMap ιX B_s = Polynomial.C (ι (w ^ (2 * d * e) * s ^ (2 * k1))) • V_glued := hBs
  have hBt' : matMap ιX B_t = Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2))) • V_glued := hBt
  have hUw_K : matMap ιX U_w = Polynomial.C (ι (w ^ K_exp)) • U_glued := by
    simp only [U_w, matMap_add, matMap_smul, hιC, hAs', hAt', smul_smul, ← add_smul]
    congr 1
    simp only [← Polynomial.C_mul, ← map_mul ι, ← Polynomial.C_add, ← map_add ι, hcomb]
  have hVw_K : matMap ιX V_w = Polynomial.C (ι (w ^ K_exp)) • V_glued := by
    simp only [V_w, matMap_add, matMap_smul, hιC, hBs', hBt', smul_smul, ← add_smul]
    congr 1
    simp only [← Polynomial.C_mul, ← map_mul ι, ← Polynomial.C_add, ← map_add ι, hcomb]
  refine ⟨2 * K_exp, U_w, V_w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply matMap_injective hιX_inj
    rw [matMap_mul, hUw_K, Matrix.mul_smul, hEUg]
  · apply matMap_injective hιX_inj
    rw [matMap_mul, hUw_K, Matrix.smul_mul, hUgP]
  · apply matMap_injective hιX_inj
    rw [matMap_mul, hVw_K, Matrix.mul_smul, hPVg]
  · apply matMap_injective hιX_inj
    rw [matMap_mul, hVw_K, Matrix.smul_mul, hVgE]
  · apply matMap_injective hιX_inj
    rw [matMap_mul, hVw_K, hUw_K, Matrix.smul_mul, Matrix.mul_smul, hVgUg, smul_smul, matMap_smul,
      hιC]
    congr 1
    rw [← Polynomial.C_mul, ← map_mul ι, ← pow_add, ← two_mul]
  · apply matMap_injective hιX_inj
    rw [matMap_mul, hUw_K, hVw_K, Matrix.smul_mul, Matrix.mul_smul, hUgVg, smul_smul, matMap_smul,
      hιC]
    congr 1
    rw [← Polynomial.C_mul, ← map_mul ι, ← pow_add, ← two_mul]

/-- Quillen splitting + gluing over an abstract ambient field `K` containing `A`. -/
lemma quillen_add_mem_aux {A K : Type} [CommRing A] [Field K]
    (ι : A →+* K) (hι_inj : Function.Injective ι) {m : ℕ}
    (E : Matrix (Fin m) (Fin m) A[X]) (hE_idem : E * E = E)
    {s t : A} (hs_ext : IsExtMat E s) (ht_ext : IsExtMat E t) :
    IsExtMat E (s + t) := by
  let ev0 : A[X] →+* A := Polynomial.evalRingHom 0
  let P : Matrix (Fin m) (Fin m) A := matMap ev0 E
  have hP_idem : P * P = P := by rw [← matMap_mul, hE_idem]
  let P_poly : Matrix (Fin m) (Fin m) A[X] := matMap Polynomial.C P
  by_cases hs0 : s = 0
  · simpa [hs0] using ht_ext
  by_cases ht0 : t = 0
  · simpa [ht0] using hs_ext
  let w : A := s + t
  by_cases hw0 : w = 0
  · change IsExtMat E w; rw [hw0]
    exact ⟨1, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨k1, U1', V1', hEU1', hU1'P, hPV1', hV1'E, hV1'U1', hU1'V1', hU1'_ev0, hV1'_ev0⟩ :=
    quillen_normalize E hs_ext
  obtain ⟨k2, U2', V2', hEU2', hU2'P, hPV2', hV2'E, hV2'U2', hU2'V2', hU2'_ev0, hV2'_ev0⟩ :=
    quillen_normalize E ht_ext
  let ιX : A[X] →+* K[X] := Polynomial.mapRingHom ι
  have hιC : ∀ x : A, ιX (Polynomial.C x) = Polynomial.C (ι x) := fun _ => Polynomial.map_C _
  have hsK : ι s ≠ 0 := fun h => hs0 (hι_inj (by rw [h, map_zero]))
  have htK : ι t ≠ 0 := fun h => ht0 (hι_inj (by rw [h, map_zero]))
  have hwK : ι w ≠ 0 := fun h => hw0 (hι_inj (by rw [h, map_zero]))
  have hsk1K : ι (s ^ k1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero k1 hsK
  have htk2K : ι (t ^ k2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero k2 htK
  let E_K := matMap ιX E
  let P_K := matMap ιX P_poly
  have hPK_C : P_K = matMap (Polynomial.C.comp ι) P := by
    funext i j; simp [P_K, P_poly, ιX]
  let U1_K := Polynomial.C ((ι (s ^ k1))⁻¹) • matMap ιX U1'
  let V1_K := Polynomial.C ((ι (s ^ k1))⁻¹) • matMap ιX V1'
  let U2_K := Polynomial.C ((ι (t ^ k2))⁻¹) • matMap ιX U2'
  let V2_K := Polynomial.C ((ι (t ^ k2))⁻¹) • matMap ιX V2'
  have hEU1_K : E_K * U1_K = U1_K := by
    simp only [E_K, U1_K, Matrix.mul_smul, ← matMap_mul, hEU1']
  have hU1P_K : U1_K * P_K = U1_K := by
    simp only [P_K, U1_K, Matrix.smul_mul, ← matMap_mul]
    rw [show U1' * P_poly = U1' from hU1'P]
  have hPV1_K : P_K * V1_K = V1_K := by
    simp only [P_K, V1_K, Matrix.mul_smul, ← matMap_mul]
    rw [show P_poly * V1' = V1' from hPV1']
  have hV1E_K : V1_K * E_K = V1_K := by
    simp only [E_K, V1_K, Matrix.smul_mul, ← matMap_mul, hV1'E]
  have hcoef1 : Polynomial.C ((ι (s ^ k1))⁻¹) * (Polynomial.C ((ι (s ^ k1))⁻¹) *
      ιX (Polynomial.C (s ^ (2 * k1)))) = 1 := by
    rw [hιC, ← Polynomial.C_mul, ← Polynomial.C_mul, two_mul, pow_add, map_mul ι,
      inv_mul_cancel_left₀ hsk1K, inv_mul_cancel₀ hsk1K, map_one]
  have hV1U1_K : V1_K * U1_K = P_K := by
    simp only [V1_K, U1_K, Matrix.smul_mul, Matrix.mul_smul, ← matMap_mul, hV1'U1',
      matMap_smul, smul_smul, hcoef1, one_smul]; rfl
  have hU1V1_K : U1_K * V1_K = E_K := by
    simp only [V1_K, U1_K, Matrix.smul_mul, Matrix.mul_smul, ← matMap_mul, hU1'V1',
      matMap_smul, smul_smul, hcoef1, one_smul]; rfl
  have hU2P_K : U2_K * P_K = U2_K := by
    simp only [P_K, U2_K, Matrix.smul_mul, ← matMap_mul]
    rw [show U2' * P_poly = U2' from hU2'P]
  have hPV2_K : P_K * V2_K = V2_K := by
    simp only [P_K, V2_K, Matrix.mul_smul, ← matMap_mul]
    rw [show P_poly * V2' = V2' from hPV2']
  have hV2E_K : V2_K * E_K = V2_K := by
    simp only [E_K, V2_K, Matrix.smul_mul, ← matMap_mul, hV2'E]
  have hcoef2 : Polynomial.C ((ι (t ^ k2))⁻¹) * (Polynomial.C ((ι (t ^ k2))⁻¹) *
      ιX (Polynomial.C (t ^ (2 * k2)))) = 1 := by
    rw [hιC, ← Polynomial.C_mul, ← Polynomial.C_mul, two_mul, pow_add, map_mul ι,
      inv_mul_cancel_left₀ htk2K, inv_mul_cancel₀ htk2K, map_one]
  have hV2U2_K : V2_K * U2_K = P_K := by
    simp only [V2_K, U2_K, Matrix.smul_mul, Matrix.mul_smul, ← matMap_mul, hV2'U2',
      matMap_smul, smul_smul, hcoef2, one_smul]; rfl
  have hU2V2_K : U2_K * V2_K = E_K := by
    simp only [V2_K, U2_K, Matrix.smul_mul, Matrix.mul_smul, ← matMap_mul, hU2'V2',
      matMap_smul, smul_smul, hcoef2, one_smul]; rfl
  let M : Matrix (Fin m) (Fin m) K[X] := V1_K * U2_K
  let M' : Matrix (Fin m) (Fin m) K[X] := V2_K * U1_K
  have hMP : M * P_K = M := by simp only [M, Matrix.mul_assoc, hU2P_K]
  have hPM' : P_K * M' = M' := by simp only [M', ← Matrix.mul_assoc, hPV2_K]
  have hM'P : M' * P_K = M' := by simp only [M', Matrix.mul_assoc, hU1P_K]
  have hMM' : M * M' = P_K := by
    calc M * M' = V1_K * (U2_K * V2_K) * U1_K := by simp only [M, M', Matrix.mul_assoc]
      _ = (V1_K * E_K) * U1_K := by rw [hU2V2_K]
      _ = P_K := by rw [hV1E_K, hV1U1_K]
  have hM'M : M' * M = P_K := by
    calc M' * M = V2_K * (U1_K * V1_K) * U2_K := by simp only [M, M', Matrix.mul_assoc]
      _ = (V2_K * E_K) * U2_K := by rw [hU1V1_K]
      _ = P_K := by rw [hV2E_K, hV2U2_K]
  have hM_clear : Polynomial.C (ι (s ^ k1 * t ^ k2)) • M = matMap ιX (V1' * U2') := by
    simp only [M, V1_K, U2_K, Matrix.smul_mul, Matrix.mul_smul, ← matMap_mul, smul_smul]
    have hcoef : Polynomial.C (ι (s ^ k1 * t ^ k2)) *
        (Polynomial.C ((ι (t ^ k2))⁻¹) * Polynomial.C ((ι (s ^ k1))⁻¹)) = 1 := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, map_mul ι]
      have h1 : ι (s ^ k1) * ι (t ^ k2) * ((ι (t ^ k2))⁻¹ * (ι (s ^ k1))⁻¹) = 1 := by
        calc ι (s ^ k1) * ι (t ^ k2) * ((ι (t ^ k2))⁻¹ * (ι (s ^ k1))⁻¹)
            = ι (s ^ k1) * (ι (t ^ k2) * (ι (t ^ k2))⁻¹) * (ι (s ^ k1))⁻¹ := by ring
          _ = 1 := by rw [mul_inv_cancel₀ htk2K, mul_one, mul_inv_cancel₀ hsk1K]
      rw [h1, map_one]
    rw [hcoef, one_smul]
  have hM'_clear : Polynomial.C (ι (s ^ k1 * t ^ k2)) • M' = matMap ιX (V2' * U1') := by
    simp only [M', V2_K, U1_K, Matrix.smul_mul, Matrix.mul_smul, ← matMap_mul, smul_smul]
    have hcoef : Polynomial.C (ι (s ^ k1 * t ^ k2)) *
        (Polynomial.C ((ι (s ^ k1))⁻¹) * Polynomial.C ((ι (t ^ k2))⁻¹)) = 1 := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, map_mul ι]
      have h1 : ι (s ^ k1) * ι (t ^ k2) * ((ι (s ^ k1))⁻¹ * (ι (t ^ k2))⁻¹) = 1 := by
        calc ι (s ^ k1) * ι (t ^ k2) * ((ι (s ^ k1))⁻¹ * (ι (t ^ k2))⁻¹)
            = (ι (s ^ k1) * (ι (s ^ k1))⁻¹) * (ι (t ^ k2) * (ι (t ^ k2))⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hsk1K, mul_inv_cancel₀ htk2K, mul_one]
      rw [h1, map_one]
    rw [hcoef, one_smul]
  have hM_coeff0 : ∀ i j : Fin m, (M i j).coeff 0 = ι (P i j) := by
    intro i j
    have h1 : ι (s ^ k1 * t ^ k2) * (M i j).coeff 0 = ι (s ^ k1 * t ^ k2) * ι (P i j) := by
      have hc := congrArg (fun p : K[X] => p.coeff 0) (congrFun (congrFun hM_clear i) j)
      change (Polynomial.C (ι (s ^ k1 * t ^ k2)) * M i j).coeff 0 =
        (Polynomial.map ι ((V1' * U2') i j)).coeff 0 at hc
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
      rw [hc, Polynomial.coeff_zero_eq_eval_zero]
      have hmat : matMap ev0 (V1' * U2') = (s ^ k1 * t ^ k2) • P := by
        rw [matMap_mul, hV1'_ev0, hU2'_ev0, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
      have hij := congrFun (congrFun hmat i) j
      simp only [matMap_apply, Matrix.smul_apply, smul_eq_mul] at hij
      exact congrArg ι hij |>.trans (map_mul ι _ _)
    exact mul_left_cancel₀ (by rw [map_mul]; exact mul_ne_zero hsk1K htk2K) h1
  have hM'_coeff0 : ∀ i j : Fin m, (M' i j).coeff 0 = ι (P i j) := by
    intro i j
    have h1 : ι (s ^ k1 * t ^ k2) * (M' i j).coeff 0 = ι (s ^ k1 * t ^ k2) * ι (P i j) := by
      have hc := congrArg (fun p : K[X] => p.coeff 0) (congrFun (congrFun hM'_clear i) j)
      change (Polynomial.C (ι (s ^ k1 * t ^ k2)) * M' i j).coeff 0 =
        (Polynomial.map ι ((V2' * U1') i j)).coeff 0 at hc
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
      rw [hc, Polynomial.coeff_zero_eq_eval_zero]
      have hmat : matMap ev0 (V2' * U1') = (s ^ k1 * t ^ k2) • P := by
        rw [matMap_mul, hV2'_ev0, hU1'_ev0, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul,
          mul_comm]
      have hij := congrFun (congrFun hmat i) j
      simp only [matMap_apply, Matrix.smul_apply, smul_eq_mul] at hij
      exact congrArg ι hij |>.trans (map_mul ι _ _)
    exact mul_left_cancel₀ (by rw [map_mul]; exact mul_ne_zero hsk1K htk2K) h1
  let degF : Fin m × Fin m → ℕ := fun p => max (M p.1 p.2).natDegree (M' p.1 p.2).natDegree
  obtain ⟨d, hM_deg, hM'_deg⟩ :
      ∃ d : ℕ, (∀ i j : Fin m, (M i j).natDegree ≤ d) ∧ (∀ i j : Fin m, (M' i j).natDegree ≤ d) :=
    ⟨Finset.univ.sup degF,
      fun i j => le_trans (le_max_left (M i j).natDegree (M' i j).natDegree)
        (Finset.le_sup (f := degF) (b := (i, j)) (Finset.mem_univ (i, j))),
      fun i j => le_trans (le_max_right (M i j).natDegree (M' i j).natDegree)
        (Finset.le_sup (f := degF) (b := (i, j)) (Finset.mem_univ (i, j)))⟩
  let e : ℕ := 2 * k1 + 2 * k2
  obtain ⟨a, b, hab⟩ := binomial_split s t (2 * e) e e (by omega)
  have hab_w : a * s ^ e + b * t ^ e = w ^ (2 * e) := hab
  have hw2eK : ι (w ^ (2 * e)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hwK
  let α : K := ι (b * t ^ e) * (ι (w ^ (2 * e)))⁻¹
  let β : K := ι (a * s ^ e) * (ι (w ^ (2 * e)))⁻¹
  let M2 : Matrix (Fin m) (Fin m) K[X] := matMap (polyScale α) M
  let M2' : Matrix (Fin m) (Fin m) K[X] := matMap (polyScale α) M'
  have hPK_scale : matMap (polyScale α) P_K = P_K := by
    funext i j; simp [hPK_C, polyScale_C]
  have hM2_M2' : M2 * M2' = P_K := by rw [← matMap_mul, hMM', hPK_scale]
  have hM2'_M2 : M2' * M2 = P_K := by rw [← matMap_mul, hM'M, hPK_scale]
  obtain ⟨M2_A, hM2_A⟩ := quillen_clear_scale ι hι_inj P s t w b k1 k2 e d ht0 hw0 (by omega)
    M (V1' * U2') hM_clear hM_coeff0 hM_deg
  obtain ⟨M2'_A, hM2'_A⟩ := quillen_clear_scale ι hι_inj P s t w b k1 k2 e d ht0 hw0 (by omega)
    M' (V2' * U1') hM'_clear hM'_coeff0 hM'_deg
  obtain ⟨R, R_A, hR_sub, hR_A⟩ := quillen_diff_decomp ι hι_inj s t w a b k1 k2 e d hw0 hab_w
    M (V1' * U2') hM_clear hM_deg
  obtain ⟨R', R'_A, hR'_sub, hR'_A⟩ := quillen_diff_decomp ι hι_inj s t w a b k1 k2 e d hw0 hab_w
    M' (V2' * U1') hM'_clear hM'_deg
  let M1 : Matrix (Fin m) (Fin m) K[X] := M2' * M
  let M1' : Matrix (Fin m) (Fin m) K[X] := M' * M2
  have hM1_eq : M1 = P_K + Polynomial.C β • (M2' * R) := by
    have hM_eq : M = M2 + Polynomial.C β • R := by rw [← hR_sub, add_sub_cancel]
    calc M1 = M2' * (M2 + Polynomial.C β • R) := by rw [← hM_eq]
      _ = M2' * M2 + M2' * (Polynomial.C β • R) := Matrix.mul_add _ _ _
      _ = P_K + Polynomial.C β • (M2' * R) := by rw [hM2'_M2, Matrix.mul_smul]
  have hM1'_eq : M1' = P_K + Polynomial.C β • (R' * M2) := by
    have hM'_eq : M' = M2' + Polynomial.C β • R' := by rw [← hR'_sub, add_sub_cancel]
    calc M1' = (M2' + Polynomial.C β • R') * M2 := by rw [← hM'_eq]
      _ = M2' * M2 + (Polynomial.C β • R') * M2 := Matrix.add_mul _ _ _
      _ = P_K + Polynomial.C β • (R' * M2) := by rw [hM2'_M2, Matrix.smul_mul]
  let M1_A : Matrix (Fin m) (Fin m) A[X] :=
    Polynomial.C (w ^ (4 * d * e + 2 * e) * t ^ k2) • P_poly +
      Polynomial.C (a * s ^ (2 * k2)) • (M2'_A * R_A)
  let M1'_A : Matrix (Fin m) (Fin m) A[X] :=
    Polynomial.C (w ^ (4 * d * e + 2 * e) * t ^ k2) • P_poly +
      Polynomial.C (a * s ^ (2 * k2)) • (R'_A * M2_A)
  have hscale_β : ∀ (X : Matrix (Fin m) (Fin m) K[X]) (X_A : Matrix (Fin m) (Fin m) A[X]),
      matMap ιX X_A = Polynomial.C (ι (w ^ (4 * d * e) * s ^ (2 * k1) * t ^ k2)) • X →
      matMap ιX (Polynomial.C (a * s ^ (2 * k2)) • X_A) =
        Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ k2)) • (Polynomial.C β • X) := by
    intro X X_A hX
    rw [matMap_smul, hιC, hX, smul_smul, smul_smul]
    congr 1
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    simp only [β]
    have h1 : ι (w ^ (4 * d * e + 2 * e) * t ^ k2) *
        (ι (a * s ^ e) * (ι (w ^ (2 * e)))⁻¹) =
        ι (w ^ (4 * d * e)) * ι (t ^ k2) * ι (a * s ^ e) := by
      rw [pow_add, map_mul, map_mul]
      have : ι (w ^ (4 * d * e)) * ι (w ^ (2 * e)) * ι (t ^ k2) *
          (ι (a * s ^ e) * (ι (w ^ (2 * e)))⁻¹) =
          ι (w ^ (4 * d * e)) * ι (t ^ k2) * ι (a * s ^ e) *
            (ι (w ^ (2 * e)) * (ι (w ^ (2 * e)))⁻¹) := by ring
      rw [this, mul_inv_cancel₀ hw2eK, mul_one]
    rw [h1, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have he_eq : s ^ e = s ^ (2 * k1) * s ^ (2 * k2) := by simp only [e, pow_add]
    rw [he_eq]; ring
  have hM1_A : matMap ιX M1_A =
      Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ k2)) • M1 := by
    rw [hM1_eq, smul_add, matMap_add, matMap_smul, hιC]
    refine congrArg (Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ k2)) • P_K + ·) ?_
    apply hscale_β (M2' * R) (M2'_A * R_A)
    rw [matMap_mul, hM2'_A, hR_A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Polynomial.C_mul,
      ← map_mul ι]
    congr 3
    have hpow4 : w ^ (2 * d * e) * w ^ (2 * d * e) = w ^ (4 * d * e) := by
      rw [← pow_add]; congr 1; ring
    have hpow2 : s ^ k1 * s ^ k1 = s ^ (2 * k1) := by rw [← pow_add, two_mul]
    calc w ^ (2 * d * e) * s ^ k1 * (w ^ (2 * d * e) * s ^ k1 * t ^ k2)
        = (w ^ (2 * d * e) * w ^ (2 * d * e)) * (s ^ k1 * s ^ k1) * t ^ k2 := by ring
      _ = w ^ (4 * d * e) * s ^ (2 * k1) * t ^ k2 := by rw [hpow4, hpow2]
  have hM1'_A : matMap ιX M1'_A =
      Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ k2)) • M1' := by
    rw [hM1'_eq, smul_add, matMap_add, matMap_smul, hιC]
    refine congrArg (Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ k2)) • P_K + ·) ?_
    apply hscale_β (R' * M2) (R'_A * M2_A)
    rw [matMap_mul, hR'_A, hM2_A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Polynomial.C_mul,
      ← map_mul ι]
    congr 3
    have hpow4 : w ^ (2 * d * e) * w ^ (2 * d * e) = w ^ (4 * d * e) := by
      rw [← pow_add]; congr 1; ring
    have hpow2 : s ^ k1 * s ^ k1 = s ^ (2 * k1) := by rw [← pow_add, two_mul]
    calc w ^ (2 * d * e) * s ^ k1 * t ^ k2 * (w ^ (2 * d * e) * s ^ k1)
        = (w ^ (2 * d * e) * w ^ (2 * d * e)) * (s ^ k1 * s ^ k1) * t ^ k2 := by ring
      _ = w ^ (4 * d * e) * s ^ (2 * k1) * t ^ k2 := by rw [hpow4, hpow2]
  let U_glued : Matrix (Fin m) (Fin m) K[X] := U1_K * M2
  let V_glued : Matrix (Fin m) (Fin m) K[X] := M2' * V1_K
  have hU_glued_alt : U2_K * M1' = U_glued := by
    calc U2_K * M1' = U2_K * (V2_K * U1_K * M2) := rfl
      _ = (U2_K * V2_K) * U1_K * M2 := by simp only [Matrix.mul_assoc]
      _ = (E_K * U1_K) * M2 := by rw [hU2V2_K]
      _ = U_glued := by rw [hEU1_K]
  have hV_glued_alt : M1 * V2_K = V_glued := by
    calc M1 * V2_K = M2' * (V1_K * U2_K) * V2_K := rfl
      _ = M2' * (V1_K * (U2_K * V2_K)) := by simp only [Matrix.mul_assoc]
      _ = M2' * (V1_K * E_K) := by rw [hU2V2_K]
      _ = V_glued := by rw [hV1E_K]
  have hU_s : matMap ιX (U1' * M2_A) =
      Polynomial.C (ι (w ^ (2 * d * e) * s ^ (2 * k1))) • U_glued := by
    rw [matMap_mul, hM2_A]
    have hU1'_eq : matMap ιX U1' = Polynomial.C (ι (s ^ k1)) • U1_K := by
      simp only [U1_K, smul_smul, ← Polynomial.C_mul, mul_inv_cancel₀ hsk1K, map_one, one_smul]
    rw [hU1'_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Polynomial.C_mul, ← map_mul ι]
    congr 3; rw [two_mul k1, pow_add]; ring
  have hU_t : matMap ιX (U2' * M1'_A) =
      Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2))) • U_glued := by
    rw [matMap_mul, hM1'_A, ← hU_glued_alt]
    have hU2'_eq : matMap ιX U2' = Polynomial.C (ι (t ^ k2)) • U2_K := by
      simp only [U2_K, smul_smul, ← Polynomial.C_mul, mul_inv_cancel₀ htk2K, map_one, one_smul]
    rw [hU2'_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Polynomial.C_mul, ← map_mul ι]
    congr 3; rw [two_mul k2, pow_add]; ring
  have hV_s : matMap ιX (M2'_A * V1') =
      Polynomial.C (ι (w ^ (2 * d * e) * s ^ (2 * k1))) • V_glued := by
    rw [matMap_mul, hM2'_A]
    have hV1'_eq : matMap ιX V1' = Polynomial.C (ι (s ^ k1)) • V1_K := by
      simp only [V1_K, smul_smul, ← Polynomial.C_mul, mul_inv_cancel₀ hsk1K, map_one, one_smul]
    rw [hV1'_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Polynomial.C_mul, ← map_mul ι]
    congr 3; rw [two_mul k1, pow_add]; ring
  have hV_t : matMap ιX (M1_A * V2') =
      Polynomial.C (ι (w ^ (4 * d * e + 2 * e) * t ^ (2 * k2))) • V_glued := by
    rw [matMap_mul, hM1_A, ← hV_glued_alt]
    have hV2'_eq : matMap ιX V2' = Polynomial.C (ι (t ^ k2)) • V2_K := by
      simp only [V2_K, smul_smul, ← Polynomial.C_mul, mul_inv_cancel₀ htk2K, map_one, one_smul]
    rw [hV2'_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Polynomial.C_mul, ← map_mul ι]
    congr 3; rw [two_mul k2, pow_add]; ring
  have hMP2 : M2 * P_K = M2 := by rw [← hPK_scale, ← matMap_mul, hMP]
  have hPM2' : P_K * M2' = M2' := by rw [← hPK_scale, ← matMap_mul, hPM']
  have hEUg : E_K * U_glued = U_glued := by simp only [U_glued, ← Matrix.mul_assoc, hEU1_K]
  have hUgP : U_glued * P_K = U_glued := by simp only [U_glued, Matrix.mul_assoc, hMP2]
  have hPVg : P_K * V_glued = V_glued := by simp only [V_glued, ← Matrix.mul_assoc, hPM2']
  have hVgE : V_glued * E_K = V_glued := by simp only [V_glued, Matrix.mul_assoc, hV1E_K]
  have hVgUg : V_glued * U_glued = P_K := by
    calc V_glued * U_glued = M2' * (V1_K * U1_K) * M2 := by
          simp only [U_glued, V_glued, Matrix.mul_assoc]
      _ = (M2' * P_K) * M2 := by rw [hV1U1_K]
      _ = M2' * M2 := by rw [← hPK_scale, ← matMap_mul, hM'P]
      _ = P_K := hM2'_M2
  have hUgVg : U_glued * V_glued = E_K := by
    calc U_glued * V_glued = U1_K * (M2 * M2') * V1_K := by
          simp only [U_glued, V_glued, Matrix.mul_assoc]
      _ = (U1_K * P_K) * V1_K := by rw [hM2_M2']
      _ = E_K := by rw [hU1P_K, hU1V1_K]
  exact quillen_glue_step ι hι_inj E P_poly s t w a b k1 k2 e d rfl hab_w U_glued V_glued
    (U1' * M2_A) (U2' * M1'_A) (M2'_A * V1') (M1_A * V2')
    hU_s hU_t hV_s hV_t hEUg hUgP hPVg hVgE hVgUg hUgVg

/-- Quillen splitting + gluing: `IsExtMat E s → IsExtMat E t → IsExtMat E (s + t)`. -/
lemma quillen_add_mem {A : Type} [CommRing A] [IsDomain A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) A[X]) (hE_idem : E * E = E)
    {s t : A} (hs_ext : IsExtMat E s) (ht_ext : IsExtMat E t) :
    IsExtMat E (s + t) :=
  quillen_add_mem_aux (K := FractionRing A) (algebraMap A (FractionRing A))
    (IsFractionRing.injective A (FractionRing A)) E hE_idem hs_ext ht_ext

/-- Local extendedness via Affine Horrocks at any maximal ideal `𝔪` of `A`. -/
lemma quillen_local_mem {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] {m r : ℕ}
    (E : Matrix (Fin m) (Fin m) A[X]) (hE_idem : E * E = E)
    (G : A[X]) (hG : G.Monic)
    (Au : Matrix (Fin m) (Fin r) A[X]) (Av : Matrix (Fin r) (Fin m) A[X])
    (hEAu : E * Au = Au) (hAvAu : Av * Au = G • (1 : Matrix (Fin r) (Fin r) A[X]))
    (hAuAv : Au * Av = G • E)
    (𝔪 : Ideal A) (h𝔪_max : 𝔪.IsMaximal) :
    ∃ s : A, s ∉ 𝔪 ∧ IsExtMat E s := by
  have _ : 𝔪.IsPrime := h𝔪_max.isPrime
  let B := Localization.AtPrime 𝔪
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing 𝔪.primeCompl B inferInstance
  let fB : A →+* B := algebraMap A B
  have hfB_inj : Function.Injective fB := by
    apply IsLocalization.injective (M := 𝔪.primeCompl) B
    intro x hx
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => hx ?_
    rw [h0]; exact 𝔪.zero_mem
  let fBX : A[X] →+* B[X] := Polynomial.mapRingHom fB
  have hfBX_inj : Function.Injective fBX := Polynomial.map_injective fB hfB_inj
  let ev0 : A[X] →+* A := Polynomial.evalRingHom 0
  let P : Matrix (Fin m) (Fin m) A := matMap ev0 E
  let P_poly : Matrix (Fin m) (Fin m) A[X] := matMap Polynomial.C P
  let E_B : Matrix (Fin m) (Fin m) B[X] := matMap fBX E
  have hEB_idem : E_B * E_B = E_B := by rw [← matMap_mul, hE_idem]
  let Au_B : Matrix (Fin m) (Fin r) B[X] := matMap fBX Au
  let Av_B : Matrix (Fin r) (Fin m) B[X] := matMap fBX Av
  let G_B : B[X] := fBX G
  have hGB_monic : G_B.Monic := hG.map fB
  have hEB_Au : E_B * Au_B = Au_B := by rw [← matMap_mul, hEAu]
  have hAv_Au : Av_B * Au_B = G_B • (1 : Matrix (Fin r) (Fin r) B[X]) := by
    rw [← matMap_mul, hAvAu, matMap_smul, matMap_one]
  have hAu_Av : Au_B * Av_B = G_B • E_B := by
    rw [← matMap_mul, hAuAv, matMap_smul]
  have _ : Module.Finite B[X] (ImMat E_B) := imMat_finite E_B hEB_idem
  have _ : Module.Projective B[X] (ImMat E_B) := imMat_projective E_B hEB_idem
  let uB : (Fin r → B[X]) →ₗ[B[X]] ImMat E_B :=
    { toFun := fun x => ⟨Au_B.mulVec x, by
        change E_B.mulVec (Au_B.mulVec x) = Au_B.mulVec x
        rw [Matrix.mulVec_mulVec, hEB_Au]⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add Au_B x y)
      map_smul' := fun a x => Subtype.ext (Matrix.mulVec_smul Au_B a x) }
  let vB : ImMat E_B →ₗ[B[X]] (Fin r → B[X]) :=
    { toFun := fun v => Av_B.mulVec v.1
      map_add' := fun x y => Matrix.mulVec_add Av_B x.1 y.1
      map_smul' := fun a x => Matrix.mulVec_smul Av_B a x.1 }
  have hvuB : vB.comp uB = G_B • LinearMap.id := by
    apply LinearMap.ext; intro x
    change Av_B.mulVec (Au_B.mulVec x) = G_B • x
    rw [Matrix.mulVec_mulVec, hAv_Au, Matrix.smul_mulVec, Matrix.one_mulVec]
  have huvB : uB.comp vB = G_B • LinearMap.id := by
    apply LinearMap.ext; rintro ⟨v, hv⟩
    apply Subtype.ext
    change Au_B.mulVec (Av_B.mulVec v) = G_B • v
    rw [Matrix.mulVec_mulVec, hAu_Av, Matrix.smul_mulVec, show E_B.mulVec v = v from hv]
  obtain ⟨eB⟩ := horrocks_theorem (B := B) (Q := ImMat E_B) r G_B hGB_monic uB vB hvuB huvB
  let R1 : Matrix (Fin m) (Fin r) B[X] := fun i j => (eB.symm (Pi.single j 1)).1 i
  let S1 : Matrix (Fin r) (Fin m) B[X] := fun i j =>
    eB ⟨E_B.mulVec (Pi.single j 1), by
      change E_B.mulVec (E_B.mulVec _) = E_B.mulVec _; rw [Matrix.mulVec_mulVec, hEB_idem]⟩ i
  have hR1_mulVec : ∀ x : Fin r → B[X], R1.mulVec x = (eB.symm x).1 := by
    intro x
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : B[X]) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, R1, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply, map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hS1_mulVec : ∀ v : Fin m → B[X], S1.mulVec v = eB ⟨E_B.mulVec v, by
      change E_B.mulVec (E_B.mulVec v) = E_B.mulVec v; rw [Matrix.mulVec_mulVec, hEB_idem]⟩ := by
    intro v
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : B[X]) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hEv : (⟨E_B.mulVec v, by
        change E_B.mulVec (E_B.mulVec v) = E_B.mulVec v
        rw [Matrix.mulVec_mulVec, hEB_idem]⟩ : ImMat E_B) =
        ∑ j : Fin m, v j • ⟨E_B.mulVec (Pi.single j 1), by
          change E_B.mulVec (E_B.mulVec _) = E_B.mulVec _; rw [Matrix.mulVec_mulVec, hEB_idem]⟩ := by
      apply Subtype.ext
      change E_B.mulVec v = _
      conv_lhs => rw [hv, Matrix.mulVec_sum]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.mulVec_smul]
    rw [hEv, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, S1, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hEB_R1 : E_B * R1 = R1 := by
    funext i j
    have h1 : (E_B * R1) i j = E_B.mulVec (eB.symm (Pi.single j 1)).1 i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct, R1]
    rw [h1, (eB.symm (Pi.single j 1)).2]
  have hS1_EB : S1 * E_B = S1 := by
    funext i j
    have h1 : (S1 * E_B) i j = S1.mulVec (E_B.mulVec (Pi.single j 1)) i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, hS1_mulVec]
    have h2 : (⟨E_B.mulVec (E_B.mulVec (Pi.single j 1)), by
        change E_B.mulVec (E_B.mulVec _) = E_B.mulVec _; rw [Matrix.mulVec_mulVec, hEB_idem]⟩ :
        ImMat E_B) =
        ⟨E_B.mulVec (Pi.single j 1), by
          change E_B.mulVec (E_B.mulVec _) = E_B.mulVec _; rw [Matrix.mulVec_mulVec, hEB_idem]⟩ :=
      Subtype.ext (by
        change E_B.mulVec (E_B.mulVec (Pi.single j 1)) = E_B.mulVec (Pi.single j 1)
        rw [Matrix.mulVec_mulVec, hEB_idem])
    exact congrFun (congrArg eB h2) i
  have hS1_R1 : S1 * R1 = 1 := by
    funext i j
    have h1 : (S1 * R1) i j = S1.mulVec (eB.symm (Pi.single j 1)).1 i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct, R1]
    rw [h1, hS1_mulVec]
    have h2 : (⟨E_B.mulVec (eB.symm (Pi.single j 1)).1, by
        change E_B.mulVec (E_B.mulVec _) = E_B.mulVec _; rw [Matrix.mulVec_mulVec, hEB_idem]⟩ :
        ImMat E_B) = eB.symm (Pi.single j 1) := Subtype.ext (eB.symm (Pi.single j 1)).2
    rw [h2, eB.apply_symm_apply]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hR1_S1 : R1 * S1 = E_B := by
    funext i j
    have h1 : (R1 * S1) i j = R1.mulVec (fun k => S1 k j) i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct]
    have h2 : (fun k => S1 k j) = eB ⟨E_B.mulVec (Pi.single j 1), by
        change E_B.mulVec (E_B.mulVec _) = E_B.mulVec _; rw [Matrix.mulVec_mulVec, hEB_idem]⟩ := rfl
    rw [h1, hR1_mulVec, h2, eB.symm_apply_apply]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  -- Construct U_B, V_B from R1, S1 and their X=0 evaluations
  let ev0B : B[X] →+* B := Polynomial.evalRingHom 0
  let R0 : Matrix (Fin m) (Fin r) B := matMap ev0B R1
  let S0 : Matrix (Fin r) (Fin m) B := matMap ev0B S1
  let P_B : Matrix (Fin m) (Fin m) B := matMap ev0B E_B
  have hPB_eq : matMap Polynomial.C P_B = matMap fBX P_poly := by
    funext i j
    change Polynomial.C ((Polynomial.map fB (E i j)).eval 0) =
      Polynomial.map fB (Polynomial.C ((E i j).eval 0))
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map, Polynomial.map_C]
  have hS0_R0 : S0 * R0 = 1 := by rw [← matMap_mul, hS1_R1, matMap_one]
  have hR0_S0 : R0 * S0 = P_B := by rw [← matMap_mul, hR1_S1]
  have hPB_R0 : P_B * R0 = R0 := by rw [← matMap_mul, hEB_R1]
  have hS0_PB : S0 * P_B = S0 := by rw [← matMap_mul, hS1_EB]
  let U_B : Matrix (Fin m) (Fin m) B[X] := R1 * matMap Polynomial.C S0
  let V_B : Matrix (Fin m) (Fin m) B[X] := matMap Polynomial.C R0 * S1
  have hEB_UB : E_B * U_B = U_B := by simp only [U_B, ← Matrix.mul_assoc, hEB_R1]
  have hUB_PB : U_B * matMap fBX P_poly = U_B := by
    rw [← hPB_eq]; simp only [U_B, Matrix.mul_assoc, ← matMap_mul, hS0_PB]
  have hPB_VB : matMap fBX P_poly * V_B = V_B := by
    rw [← hPB_eq]; simp only [V_B, ← Matrix.mul_assoc, ← matMap_mul, hPB_R0]
  have hVB_EB : V_B * E_B = V_B := by simp only [V_B, Matrix.mul_assoc, hS1_EB]
  have hVB_UB : V_B * U_B = matMap fBX P_poly := by
    rw [← hPB_eq]
    calc V_B * U_B = matMap Polynomial.C R0 * (S1 * R1) * matMap Polynomial.C S0 := by
          simp only [U_B, V_B, Matrix.mul_assoc]
      _ = matMap Polynomial.C (R0 * S0) := by rw [hS1_R1, Matrix.mul_one, ← matMap_mul]
      _ = matMap Polynomial.C P_B := by rw [hR0_S0]
  have hUB_VB : U_B * V_B = E_B := by
    calc U_B * V_B = R1 * (matMap Polynomial.C S0 * matMap Polynomial.C R0) * S1 := by
          simp only [U_B, V_B, Matrix.mul_assoc]
      _ = R1 * (1 : Matrix (Fin r) (Fin r) B[X]) * S1 := by
          rw [← matMap_mul, hS0_R0, matMap_one]
      _ = E_B := by rw [Matrix.mul_one, hR1_S1]
  obtain ⟨cU, U_A, hU_A⟩ := exists_clear_denom_atPrime 𝔪 U_B
  obtain ⟨cV, V_A, hV_A⟩ := exists_clear_denom_atPrime 𝔪 V_B
  let s : 𝔪.primeCompl := cU * cV
  let U_s : Matrix (Fin m) (Fin m) A[X] := Polynomial.C (cV : A) • U_A
  let V_s : Matrix (Fin m) (Fin m) A[X] := Polynomial.C (cU : A) • V_A
  have hUs_B : matMap fBX U_s = Polynomial.C (fB (s : A)) • U_B := by
    rw [matMap_smul, hU_A, smul_smul]
    congr 1
    change Polynomial.map fB (Polynomial.C (cV : A)) * Polynomial.C (fB (cU : A)) =
      Polynomial.C (fB ((cU * cV : 𝔪.primeCompl) : A))
    rw [Polynomial.map_C, ← Polynomial.C_mul, Submonoid.coe_mul, map_mul fB, mul_comm]
  have hVs_B : matMap fBX V_s = Polynomial.C (fB (s : A)) • V_B := by
    rw [matMap_smul, hV_A, smul_smul]
    congr 1
    change Polynomial.map fB (Polynomial.C (cU : A)) * Polynomial.C (fB (cV : A)) =
      Polynomial.C (fB ((cU * cV : 𝔪.primeCompl) : A))
    rw [Polynomial.map_C, ← Polynomial.C_mul, Submonoid.coe_mul, map_mul fB]
  refine ⟨(s : A), s.2, 2, U_s, V_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply matMap_injective hfBX_inj
    rw [matMap_mul, hUs_B, Matrix.mul_smul, hEB_UB]
  · apply matMap_injective hfBX_inj
    rw [matMap_mul, hUs_B, Matrix.smul_mul, hUB_PB]
  · apply matMap_injective hfBX_inj
    rw [matMap_mul, hVs_B, Matrix.mul_smul, hPB_VB]
  · apply matMap_injective hfBX_inj
    rw [matMap_mul, hVs_B, Matrix.smul_mul, hVB_EB]
  · apply matMap_injective hfBX_inj
    rw [matMap_mul, hVs_B, hUs_B, Matrix.smul_mul, Matrix.mul_smul, hVB_UB, smul_smul, matMap_smul]
    congr 1
    change Polynomial.C (fB (s : A)) * Polynomial.C (fB (s : A)) =
      Polynomial.map fB (Polynomial.C ((s : A) ^ 2))
    rw [Polynomial.map_C, ← map_mul, ← map_mul, sq]
  · apply matMap_injective hfBX_inj
    rw [matMap_mul, hUs_B, hVs_B, Matrix.smul_mul, Matrix.mul_smul, hUB_VB, smul_smul, matMap_smul]
    congr 1
    change Polynomial.C (fB (s : A)) * Polynomial.C (fB (s : A)) =
      Polynomial.map fB (Polynomial.C ((s : A) ^ 2))
    rw [Polynomial.map_C, ← map_mul, ← map_mul, sq]

/-- Pure-matrix Quillen Patching Theorem for f.g. projective modules over `A[X]` trivialized
at a monic polynomial `G`. -/
lemma quillen_patching {A Q : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [AddCommGroup Q] [Module A[X] Q] [Module.Finite A[X] Q] [Module.Projective A[X] Q]
    (r : ℕ) (G : A[X]) (hG : G.Monic)
    (uQ : (Fin r → A[X]) →ₗ[A[X]] Q) (vQ : Q →ₗ[A[X]] (Fin r → A[X]))
    (hvuQ : vQ.comp uQ = G • LinearMap.id) (huvQ : uQ.comp vQ = G • LinearMap.id) :
    ∃ (m : ℕ) (P : Matrix (Fin m) (Fin m) A),
      P * P = P ∧ Nonempty (Q ≃ₗ[A[X]] ImMat (matMap Polynomial.C P)) := by
  classical
  obtain ⟨m, ιQ, πQ, hπQ⟩ := exists_retraction_of_finite_projective (R := A[X]) (M := Q)
  have hπQ_app : ∀ q : Q, πQ (ιQ q) = q := fun q => LinearMap.congr_fun hπQ q
  let E : Matrix (Fin m) (Fin m) A[X] := fun i j => ιQ (πQ (Pi.single j 1)) i
  have hE_mulVec : ∀ v : Fin m → A[X], E.mulVec v = ιQ (πQ v) := by
    intro v
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : A[X]) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, E, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hE_idem : E * E = E := by
    funext i j
    have h1 : (E * E) i j = E.mulVec (fun k => E k j) i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct]
    have h2 : (fun k => E k j) = ιQ (πQ (Pi.single j 1)) := rfl
    rw [h1, hE_mulVec, h2, hπQ_app]
  let eQ : Q ≃ₗ[A[X]] ImMat E :=
    { toFun := fun q => ⟨ιQ q, by
        change E.mulVec (ιQ q) = ιQ q
        rw [hE_mulVec, hπQ_app q]⟩
      invFun := fun v => πQ v.1
      left_inv := fun q => hπQ_app q
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        change ιQ (πQ v) = v
        rw [← hE_mulVec]; exact hv
      map_add' := fun x y => Subtype.ext (map_add ιQ x y)
      map_smul' := fun a x => Subtype.ext (map_smul ιQ a x) }
  let Au : Matrix (Fin m) (Fin r) A[X] := fun i j => ιQ (uQ (Pi.single j 1)) i
  let Av : Matrix (Fin r) (Fin m) A[X] := fun i j => vQ (πQ (Pi.single j 1)) i
  have hAu_mulVec : ∀ x : Fin r → A[X], Au.mulVec x = ιQ (uQ x) := by
    intro x
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : A[X]) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, Au, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hAv_mulVec : ∀ v : Fin m → A[X], Av.mulVec v = vQ (πQ v) := by
    intro v
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : A[X]) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, Av, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hEAu : E * Au = Au := by
    funext i j
    have h1 : (E * Au) i j = E.mulVec (fun k => Au k j) i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct]
    have h2 : (fun k => Au k j) = ιQ (uQ (Pi.single j 1)) := rfl
    rw [h1, hE_mulVec, h2, hπQ_app]
  have hAvAu : Av * Au = G • (1 : Matrix (Fin r) (Fin r) A[X]) := by
    funext i j
    have h1 : (Av * Au) i j = Av.mulVec (fun k => Au k j) i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct]
    have h2 : (fun k => Au k j) = ιQ (uQ (Pi.single j 1)) := rfl
    rw [h1, hAv_mulVec, h2, hπQ_app]
    have h3 := congrFun (LinearMap.congr_fun hvuQ (Pi.single j 1)) i
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul] at h3
    rw [h3]
    by_cases h : i = j <;> simp [Matrix.smul_apply, h]
  have hAuAv : Au * Av = G • E := by
    funext i j
    have h1 : (Au * Av) i j = Au.mulVec (fun k => Av k j) i := by
      rw [Matrix.mul_apply]; simp only [Matrix.mulVec, dotProduct]
    have h2 : (fun k => Av k j) = vQ (πQ (Pi.single j 1)) := rfl
    rw [h1, hAu_mulVec, h2]
    have h3 := LinearMap.congr_fun huvQ (πQ (Pi.single j 1))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h3
    rw [h3, map_smul, Pi.smul_apply]
    rfl
  let P : Matrix (Fin m) (Fin m) A := matMap (Polynomial.evalRingHom 0) E
  have hP_idem : P * P = P := by rw [← matMap_mul, hE_idem]
  let P_poly : Matrix (Fin m) (Fin m) A[X] := matMap Polynomial.C P
  let J : Ideal A :=
    { carrier := { s | IsExtMat E s }
      zero_mem' := ⟨1, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
      add_mem' := fun ha hb => quillen_add_mem E hE_idem ha hb
      smul_mem' := fun c s ⟨k, U, V, hEU, hUP, hPV, hVE, hVU, hUV⟩ => by
        refine ⟨k, Polynomial.C (c ^ k) • U, V, ?_, ?_, hPV, hVE, ?_, ?_⟩
        · rw [Matrix.mul_smul, hEU]
        · rw [Matrix.smul_mul, hUP]
        · rw [Matrix.mul_smul, hVU, smul_smul, ← map_mul, ← mul_pow, smul_eq_mul]
        · rw [Matrix.smul_mul, hUV, smul_smul, ← map_mul, ← mul_pow, smul_eq_mul] }
  have h1_mem : (1 : A) ∈ J := by
    by_contra h1
    have hJ_ne_top : J ≠ ⊤ := fun htop => h1 (htop ▸ Submodule.mem_top)
    obtain ⟨𝔪, h𝔪_max, hJ_le⟩ := Ideal.exists_le_maximal J hJ_ne_top
    obtain ⟨s, hs_not_mem, hs_ext⟩ :=
      quillen_local_mem E hE_idem G hG Au Av hEAu hAvAu hAuAv 𝔪 h𝔪_max
    exact hs_not_mem (hJ_le hs_ext)
  obtain ⟨k, U, V, hEU, hUP, hPV, hVE, hVU, hUV⟩ := h1_mem
  rw [one_pow, map_one, one_smul] at hVU hUV
  let eExt : ImMat E ≃ₗ[A[X]] ImMat P_poly :=
    { toFun := fun v => ⟨V.mulVec v.1, by
        change P_poly.mulVec (V.mulVec v.1) = V.mulVec v.1
        rw [Matrix.mulVec_mulVec, hPV]⟩
      invFun := fun v => ⟨U.mulVec v.1, by
        change E.mulVec (U.mulVec v.1) = U.mulVec v.1
        rw [Matrix.mulVec_mulVec, hEU]⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        change U.mulVec (V.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hUV]
        exact hv
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        change V.mulVec (U.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hVU]
        exact hv
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add V x.1 y.1)
      map_smul' := fun a x => Subtype.ext (Matrix.mulVec_smul V a x.1) }
  exact ⟨m, P, hP_idem, ⟨eQ.trans eExt⟩⟩

/-! ### Section 7: Step 6 -- Swan's Theorem by Induction on n -/

lemma coprime_X_of_isUnit_coeff_zero {A : Type*} [CommRing A] (g : A[X])
    (hu : IsUnit (g.coeff 0)) : IsCoprime (Polynomial.X : A[X]) g := by
  obtain ⟨u, hu_eq⟩ := hu
  have h0 : (g - Polynomial.C (g.coeff 0)).coeff 0 = 0 := by simp
  obtain ⟨h, hh⟩ := Polynomial.X_dvd_iff.mpr h0
  have hg : g = Polynomial.C (u : A) + Polynomial.X * h := by
    rw [hu_eq, ← hh]; ring
  refine ⟨-Polynomial.C ((u⁻¹ : Aˣ) : A) * h, Polynomial.C ((u⁻¹ : Aˣ) : A), ?_⟩
  rw [hg]
  have hinv : Polynomial.C ((u⁻¹ : Aˣ) : A) * Polynomial.C (u : A) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  calc -Polynomial.C ((u⁻¹ : Aˣ) : A) * h * Polynomial.X +
        Polynomial.C ((u⁻¹ : Aˣ) : A) * (Polynomial.C (u : A) + Polynomial.X * h)
      = Polynomial.C ((u⁻¹ : Aˣ) : A) * Polynomial.C (u : A) := by ring
    _ = 1 := hinv

/-- Swan's 1978 Theorem over any field `k`: every f.g. projective module over
`TorusRing k n = k[x_1^{±1}, ..., x_n^{±1}]` is free. -/
theorem swan_torus_theorem (k : Type) [Field k] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module (TorusRing k n) M],
      Module.Finite (TorusRing k n) M → Module.Projective (TorusRing k n) M →
        Module.Free (TorusRing k n) M := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _
    let e0 : TorusRing k 0 ≃+* k := torusRingZeroEquiv k
    let _ : Module k M := Module.compHom M e0.symm.toRingHom
    have hfree_k : Module.Free k M := Module.Free.of_divisionRing k M
    exact free_of_ringEquiv e0 hfree_k
  | succ n ih =>
    intro M _ _ hfin hproj
    have _ : IsDomain (TorusRing k (n + 1)) := torusRing_isDomain k (n + 1)
    -- Step 1: Generic trivialization over the domain TorusRing k (n + 1)
    obtain ⟨r, f, hf_ne, u, v, hvu, huv⟩ :=
      generic_trivialization (R := TorusRing k (n + 1)) (M := M)
    -- Step 2: GL_{n+1}(ℤ) doubly-monic normalization
    obtain ⟨Φ, g, w, hg_monic, hg_c0, hf_eq⟩ := torusRing_doubly_monic k n f hf_ne
    let A := TorusRing k n
    have _ : IsDomain A := torusRing_isDomain k n
    have _ : IsNoetherianRing A := torusRing_isNoetherianRing k n
    let S := Polynomial A
    let SX := Localization.Away (Polynomial.X : S)
    let e : TorusRing k (n + 1) ≃+* SX := Φ.trans (torusRingSuccEquiv k n)
    -- Transport M along e to an SX-module (with A[X]-scalar tower)
    let _ : Module SX M := Module.compHom M e.symm.toRingHom
    let _ : Module S M := Module.compHom M (e.symm.toRingHom.comp (algebraMap S SX))
    have _ : IsScalarTower S SX M :=
      { smul_assoc := fun a b x => by
          have hsmul : a • b = algebraMap S SX a * b := Algebra.smul_def a b
          rw [hsmul]
          change e.symm (algebraMap S SX a * b) • x = e.symm (algebraMap S SX a) • (e.symm b • x)
          rw [map_mul, mul_smul] }
    have hfin_SX : Module.Finite SX M := finite_of_ringEquiv e
    have hproj_SX : Module.Projective SX M := projective_of_ringEquiv e
    -- Transport u, v along e and absorb the unit w⁻¹ into v'
    let u' : (Fin r → SX) →ₗ[SX] M :=
      { toFun := fun x => u (fun i => e.symm (x i))
        map_add' := fun x y => by
          have h : (fun i => e.symm ((x + y) i)) =
              (fun i => e.symm (x i)) + (fun i => e.symm (y i)) := by ext i; simp
          rw [h, map_add]
        map_smul' := fun a x => by
          have h : (fun i => e.symm ((a • x) i)) =
              (e.symm a) • (fun i => e.symm (x i)) := by ext i; simp
          rw [h, map_smul]; rfl }
    let v' : M →ₗ[SX] (Fin r → SX) :=
      { toFun := fun m i => ((w⁻¹ : SXˣ) : SX) * e (v m i)
        map_add' := fun x y => by ext i; simp [mul_add]
        map_smul' := fun a m => by
          ext i
          change ((w⁻¹ : SXˣ) : SX) * e (v (e.symm a • m) i) =
            a * (((w⁻¹ : SXˣ) : SX) * e (v m i))
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]
          ring }
    have he_f : e f = (w : SX) * algebraMap S SX g := hf_eq
    have hvu' : v'.comp u' = (algebraMap S SX g) • LinearMap.id := by
      apply LinearMap.ext; intro x; ext i
      change ((w⁻¹ : SXˣ) : SX) * e (v (u (fun j => e.symm (x j))) i) =
        algebraMap S SX g * x i
      have h1 := congrFun (LinearMap.congr_fun hvu (fun j => e.symm (x j))) i
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, map_mul, he_f, RingEquiv.apply_symm_apply]
      calc ((w⁻¹ : SXˣ) : SX) * ((w : SX) * algebraMap S SX g * x i)
          = (((w⁻¹ : SXˣ) : SX) * (w : SX)) * (algebraMap S SX g * x i) := by ring
        _ = algebraMap S SX g * x i := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have huv' : u'.comp v' = (algebraMap S SX g) • LinearMap.id := by
      apply LinearMap.ext; intro m
      change u (fun i => e.symm (((w⁻¹ : SXˣ) : SX) * e (v m i))) =
        e.symm (algebraMap S SX g) • m
      have h1 : (fun i => e.symm (((w⁻¹ : SXˣ) : SX) * e (v m i))) =
          (e.symm ((w⁻¹ : SXˣ) : SX)) • (v m) := by
        ext i; simp [map_mul]
      rw [h1, map_smul]
      have h2 := LinearMap.congr_fun huv m
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h2
      rw [h2, smul_smul]
      congr 1
      apply e.injective
      rw [map_mul, RingEquiv.apply_symm_apply, he_f, RingEquiv.apply_symm_apply, ← mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    -- Step 3: Global Milnor patching along comaximal pair (X, g) in A[X]
    have hcop : IsCoprime (Polynomial.X : S) g := coprime_X_of_isUnit_coeff_zero g hg_c0
    have hX_ne : (Polynomial.X : S) ≠ 0 := Polynomial.X_ne_zero
    have hg_ne : g ≠ 0 := hg_monic.ne_zero
    obtain ⟨Q, _, _, hQ_fin, hQ_proj, ⟨π1, hπ1_loc⟩, ⟨Mpow, uQ, vQ, hvuQ, huvQ⟩⟩ :=
      milnor_patching (S := S) (P := M) Polynomial.X g hcop hX_ne hg_ne r u' v' hvu' huv'
    -- Step 5 (using Step 4 Horrocks locally): Quillen patching over A[X]
    obtain ⟨m, P, hP_idem, ⟨eQP⟩⟩ :=
      quillen_patching (A := A) (Q := Q) r (g ^ Mpow) (hg_monic.pow Mpow) uQ vQ hvuQ huvQ
    -- Step 6: Induction hypothesis on A = TorusRing k n
    have hP_free : Module.Free A (ImMat P) :=
      ih (ImMat P) (imMat_finite P hP_idem) (imMat_projective P hP_idem)
    have hPpoly_free : Module.Free S (ImMat (matMap Polynomial.C P)) :=
      free_imMat_poly P hP_idem hP_free
    have hQ_free : Module.Free S Q := Module.Free.of_equiv eQP.symm
    have hM_free_SX : Module.Free SX M :=
      free_of_isLocalizedModule (Submonoid.powers (Polynomial.X : S)) π1
    exact free_of_ringEquiv e hM_free_SX

end SwanTorusProof

theorem OMA.solution : type_of% @OMA.S_mo_299516.main := by
  intro k _ _ n M _ _ hfin hproj
  exact SwanTorusProof.swan_torus_theorem k n M hfin hproj
