import OMAStatements.S_mo_415362
import Mathlib

/-!
# Disproof of MathOverflow 415362

We refute `OMA.S_mo_415362.main` by exhibiting a closed symmetric monoidal Grothendieck abelian
category `PairAb` (`Ab × Ab_tors`, realized as the full subcategory of `ModuleCat.{0} (ℤ × ℤ)`
whose second component is torsion) equipped with the square-zero tensor product
`(A, B) ⊗ (A', B') = (A ⊗_ℤ A', (A ⊗_ℤ B') × (B ⊗_ℤ A'))`, in which the object `(0, ZMod 2)`
concentrated in degree `0` admits no K-flat resolution.

Specifically, tensoring any cochain complex `P` with the acyclic cochain complex
`testE : 0 → (ℤ, 0) → (ℚ, 0) → (ℚ/ℤ, 0) → 0` annihilates the second component in all degrees
`j ≠ 0` (by divisibility of `ℚ` and `ℚ/ℤ`), making the pure-second-component complex `P_snd` a
retract of `P.tensorObj testE`. Hence every K-flat complex `P` has `H^0(P_snd) = 0`, contradicting
any quasi-isomorphism `P ⟶ single 0 (0, ZMod 2)`.
-/

namespace MO415362Proof

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

/-! ### Section 1: The Grothendieck abelian category `PairAb` (`Ab × Ab_tors`) -/

abbrev R2 : Type := ℤ × ℤ

def e1 : R2 := (1, 0)
def e2 : R2 := (0, 1)

lemma e1_add_e2 : e1 + e2 = (1 : R2) := Prod.ext (add_zero 1) (zero_add 1)
lemma e1_mul_e1 : e1 * e1 = e1 := Prod.ext (mul_one 1) (mul_zero 0)
lemma e2_mul_e2 : e2 * e2 = e2 := Prod.ext (mul_zero 0) (mul_one 1)
lemma e1_mul_e2 : e1 * e2 = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
lemma e2_mul_e1 : e2 * e1 = 0 := Prod.ext (zero_mul 1) (mul_zero 1)

@[simp] lemma prod_mk_zero_zero {A B : Type} [Zero A] [Zero B] :
    ((0 : A), (0 : B)) = 0 := rfl

@[simp] lemma addHom_comp_apply {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : B →+ C) (g : A →+ B) (x : A) : (f.comp g) x = f (g x) := rfl

@[simp] lemma addEquiv_toAddMonoidHom_apply {M N : Type} [AddZeroClass M] [AddZeroClass N]
    (e : M ≃+ N) (x : M) : e.toAddMonoidHom x = e x := rfl

@[simp] lemma addEquiv_prodCongr_apply {A B C D : Type}
    [AddZeroClass A] [AddZeroClass B] [AddZeroClass C] [AddZeroClass D]
    (e₁ : A ≃+ C) (e₂ : B ≃+ D) (p : A × B) :
    AddEquiv.prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

@[simp] lemma addEquiv_prodCongr_symm_apply {A B C D : Type}
    [AddZeroClass A] [AddZeroClass B] [AddZeroClass C] [AddZeroClass D]
    (e₁ : A ≃+ C) (e₂ : B ≃+ D) (p : C × D) :
    (AddEquiv.prodCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

@[simp] lemma addEquiv_prodComm_apply {A B : Type} [AddZeroClass A] [AddZeroClass B] (p : A × B) :
    (AddEquiv.prodComm : A × B ≃+ B × A) p = (p.2, p.1) := rfl

lemma r2_zsmul_comm {M : Type} [AddCommGroup M] [Module R2 M] (r : R2) (z : ℤ) (x : M) :
    r • (z • x) = z • (r • x) :=
  map_zsmul (DistribSMul.toAddMonoidHom M r) z x

lemma r2_nsmul_comm {M : Type} [AddCommGroup M] [Module R2 M] (r : R2) (n : ℕ) (x : M) :
    r • (n • x) = n • (r • x) :=
  map_nsmul (DistribSMul.toAddMonoidHom M r) n x

lemma r_smul_e1_smul {M : Type} [AddCommGroup M] [Module R2 M] (r : R2) (x : M) :
    r.1 • (e1 • x) = r • (e1 • x) := by
  rw [← Int.cast_smul_eq_zsmul R2 r.1 (e1 • x), ← mul_smul, ← mul_smul]
  congr 1
  exact Prod.ext (by simp [e1]) (by simp [e1])

lemma r_smul_e2_smul {M : Type} [AddCommGroup M] [Module R2 M] (r : R2) (x : M) :
    r.2 • (e2 • x) = r • (e2 • x) := by
  rw [← Int.cast_smul_eq_zsmul R2 r.2 (e2 • x), ← mul_smul, ← mul_smul]
  congr 1
  exact Prod.ext (by simp [e2]) (by simp [e2])

lemma nsmul_mul_left_zero {M : Type} [AddCommGroup M] {n m : ℕ} {x : M} (hx : n • x = 0) :
    (n * m) • x = 0 := by
  rw [mul_nsmul, hx, smul_zero]

lemma nsmul_mul_right_zero {M : Type} [AddCommGroup M] {n m : ℕ} {y : M} (hy : m • y = 0) :
    (n * m) • y = 0 := by
  rw [mul_comm, mul_nsmul, hy, smul_zero]

/-- The property on `ModuleCat.{0} (ℤ × ℤ)` that the second component `(0, 1) • M` is torsion. -/
def isSndTorsion : ObjectProperty (ModuleCat.{0} R2) :=
  fun M => ∀ x : M, ∃ n : ℕ, 0 < n ∧ n • (e2 • x) = 0

abbrev PairAb : Type 1 := isSndTorsion.FullSubcategory

lemma isSndTorsion_of_iso {M N : ModuleCat.{0} R2} (e : M ≅ N) (hM : isSndTorsion M) :
    isSndTorsion N := by
  intro y
  obtain ⟨n, hn, h0⟩ := hM (e.inv y)
  refine ⟨n, hn, ?_⟩
  have h1 : e.hom (n • (e2 • e.inv y)) = 0 := by rw [h0, map_zero]
  rw [map_nsmul, map_smul] at h1
  have h2 : e.hom (e.inv y) = y := by
    change (e.inv ≫ e.hom) y = y
    simp
  rwa [h2] at h1

instance : isSndTorsion.IsClosedUnderIsomorphisms where
  of_iso e hM := isSndTorsion_of_iso e hM

instance : isSndTorsion.ContainsZero where
  exists_zero := ⟨ModuleCat.of R2 PUnit, ModuleCat.isZero_of_subsingleton _, fun _ =>
    ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩⟩

lemma isSndTorsion_of_mono {M N : ModuleCat.{0} R2} (f : M ⟶ N) [Mono f] (hN : isSndTorsion N) :
    isSndTorsion M := by
  intro x
  obtain ⟨n, hn, h0⟩ := hN (f x)
  refine ⟨n, hn, ?_⟩
  have hinj : Function.Injective f := (ModuleCat.mono_iff_injective f).mp inferInstance
  apply hinj
  rw [map_nsmul, map_smul, map_zero]
  exact h0

lemma isSndTorsion_of_epi {M N : ModuleCat.{0} R2} (f : M ⟶ N) [Epi f] (hM : isSndTorsion M) :
    isSndTorsion N := by
  intro y
  have hsurj : Function.Surjective f := (ModuleCat.epi_iff_surjective f).mp inferInstance
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨n, hn, h0⟩ := hM x
  refine ⟨n, hn, ?_⟩
  rw [← map_smul, ← map_nsmul, h0, map_zero]

instance : isSndTorsion.IsClosedUnderSubobjects where
  prop_of_mono f _ hN := isSndTorsion_of_mono f hN

instance : isSndTorsion.IsClosedUnderQuotients where
  prop_of_epi f _ hM := isSndTorsion_of_epi f hM

/-- The `R2`-submodule of elements whose second component is torsion. -/
def sndTorsionSubmodule (M : ModuleCat.{0} R2) : Submodule R2 M where
  carrier := {x : M | ∃ n : ℕ, 0 < n ∧ n • (e2 • x) = 0}
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add, smul_add, nsmul_mul_left_zero hx, nsmul_mul_right_zero hy, add_zero]
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  smul_mem' := by
    rintro r x ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [smul_comm e2 r x, ← r2_nsmul_comm, hx, smul_zero]

instance instIsClosedUnderColimitsOfShape (J : Type) [Category.{0} J] :
    isSndTorsion.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    let T := sndTorsionSubmodule X
    let q : X ⟶ ModuleCat.of R2 (X ⧸ T) := ModuleCat.ofHom T.mkQ
    have hq : q = 0 := by
      apply p.isColimit.hom_ext
      intro j
      ext x
      change T.mkQ ((p.ι.app j) x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨n, hn, hx⟩ := p.prop_diag_obj j x
      refine ⟨n, hn, ?_⟩
      change n • (e2 • (p.ι.app j) x) = 0
      rw [← map_smul, ← map_nsmul, hx, map_zero]
    intro x
    have hqx : T.mkQ x = 0 := by
      change q x = 0
      rw [hq]
      rfl
    exact (Submodule.Quotient.mk_eq_zero T).mp hqx

instance : isSndTorsion.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let M1 := p.diag.obj ⟨WalkingPair.left⟩
    let M2 := p.diag.obj ⟨WalkingPair.right⟩
    let P : ModuleCat.{0} R2 := ModuleCat.of R2 (M1 × M2)
    let p1 : P ⟶ M1 := ModuleCat.ofHom (LinearMap.fst R2 M1 M2)
    let p2 : P ⟶ M2 := ModuleCat.ofHom (LinearMap.snd R2 M1 M2)
    let c' : Cone p.diag :=
      { pt := P
        π :=
          { app := fun j => match j with
              | ⟨WalkingPair.left⟩ => p1
              | ⟨WalkingPair.right⟩ => p2
            naturality := fun j k f => by
              rcases j with ⟨wj⟩
              rcases k with ⟨wk⟩
              have h : wj = wk := f.down.down
              subst h
              have hf : f = 𝟙 (⟨wj⟩ : Discrete WalkingPair) := Subsingleton.elim _ _
              rw [hf]
              simp } }
    let hc' : IsLimit c' :=
      { lift := fun s =>
          ModuleCat.ofHom
            (LinearMap.prod (s.π.app ⟨WalkingPair.left⟩).hom (s.π.app ⟨WalkingPair.right⟩).hom)
        fac := fun s j => by
          rcases j with ⟨w⟩
          cases w <;> (ext x; rfl)
        uniq := fun s m hm => by
          ext x
          · exact congr_arg (fun t : s.pt ⟶ M1 => t x) (hm ⟨WalkingPair.left⟩)
          · exact congr_arg (fun t : s.pt ⟶ M2 => t x) (hm ⟨WalkingPair.right⟩) }
    refine isSndTorsion_of_iso (hc'.conePointUniqueUpToIso p.isLimit) ?_
    rintro ⟨x, y⟩
    obtain ⟨n, hn, hx⟩ := p.prop_diag_obj ⟨WalkingPair.left⟩ x
    obtain ⟨m, hm, hy⟩ := p.prop_diag_obj ⟨WalkingPair.right⟩ y
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    exact Prod.ext (nsmul_mul_left_zero hx) (nsmul_mul_right_zero hy)

instance : isSndTorsion.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

instance : isSndTorsion.IsClosedUnderLimitsOfShape WalkingParallelPair where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have hinj : Function.Injective (p.π.app WalkingParallelPair.zero) := by
      intro x y hxy
      let d : X := x - y
      have hd0 : (p.π.app WalkingParallelPair.zero) d = 0 := by
        change (p.π.app WalkingParallelPair.zero) (x - y) = 0
        rw [map_sub, hxy, sub_self]
      have hd1 : (p.π.app WalkingParallelPair.one) d = 0 := by
        have hw := congr_arg (fun t : X ⟶ p.diag.obj WalkingParallelPair.one => t d)
          (p.cone.w WalkingParallelPairHom.left)
        change (p.diag.map WalkingParallelPairHom.left) ((p.π.app WalkingParallelPair.zero) d) =
          (p.π.app WalkingParallelPair.one) d at hw
        rw [hd0, map_zero] at hw
        exact hw.symm
      let φ : ModuleCat.of R2 R2 ⟶ X :=
        ModuleCat.ofHom
          { toFun := fun r => r • d
            map_add' := fun r s => add_smul r s d
            map_smul' := fun r s => mul_smul r s d }
      have hφ : φ = 0 := by
        apply p.isLimit.hom_ext
        intro j
        cases j
        · apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro r
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply, map_zero]
          change (p.π.app WalkingParallelPair.zero) (r • d) = 0
          rw [map_smul, hd0, smul_zero]
        · apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro r
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply, map_zero]
          change (p.π.app WalkingParallelPair.one) (r • d) = 0
          rw [map_smul, hd1, smul_zero]
      have h1 : d = 0 := by
        have := congr_arg (fun t : ModuleCat.of R2 R2 ⟶ X => t (1 : R2)) hφ
        simpa [φ] using this
      exact sub_eq_zero.mp h1
    have : Mono (p.π.app WalkingParallelPair.zero) :=
      (ModuleCat.mono_iff_injective _).mpr hinj
    exact isSndTorsion_of_mono (p.π.app WalkingParallelPair.zero)
      (p.prop_diag_obj WalkingParallelPair.zero)

instance : HasColimitsOfSize.{0, 0} PairAb where
  has_colimits_of_shape _ _ := inferInstance

instance : HasFilteredColimitsOfSize.{0, 0} PairAb where
  HasColimitsOfShape _ _ _ := inferInstance

instance : PreservesFiniteLimits isSndTorsion.ι :=
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts isSndTorsion.ι

instance : PreservesFiniteColimits isSndTorsion.ι :=
  ⟨fun _ _ _ => inferInstance⟩

instance : AB5OfSize.{0, 0} PairAb :=
  AB5OfSize.mk fun J _ _ =>
    HasExactColimitsOfShape.domain_of_functor J isSndTorsion.ι

/-- Product `R2`-module wrapper on `A × B` with `(a, b) • ⟨x, y⟩ = ⟨a • x, b • y⟩`. -/
structure ProdMod (A B : Type) where
  fst : A
  snd : B

namespace ProdMod

variable {A B : Type}

lemma ext {p q : ProdMod A B} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; congr

section AddCommGroup
variable [AddCommGroup A] [AddCommGroup B]

instance : AddCommGroup (ProdMod A B) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.fst + q.fst, p.snd + q.snd⟩
  neg p := ⟨-p.fst, -p.snd⟩
  sub p q := ⟨p.fst - q.fst, p.snd - q.snd⟩
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  zsmul z p := ⟨z • p.fst, z • p.snd⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

@[simp] lemma zero_fst : (0 : ProdMod A B).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : ProdMod A B).snd = 0 := rfl
@[simp] lemma add_fst (p q : ProdMod A B) : (p + q).fst = p.fst + q.fst := rfl
@[simp] lemma add_snd (p q : ProdMod A B) : (p + q).snd = p.snd + q.snd := rfl
@[simp] lemma neg_fst (p : ProdMod A B) : (-p).fst = -p.fst := rfl
@[simp] lemma neg_snd (p : ProdMod A B) : (-p).snd = -p.snd := rfl
@[simp] lemma nsmul_fst (n : ℕ) (p : ProdMod A B) : (n • p).fst = n • p.fst := rfl
@[simp] lemma nsmul_snd (n : ℕ) (p : ProdMod A B) : (n • p).snd = n • p.snd := rfl
@[simp] lemma zsmul_fst (z : ℤ) (p : ProdMod A B) : (z • p).fst = z • p.fst := rfl
@[simp] lemma zsmul_snd (z : ℤ) (p : ProdMod A B) : (z • p).snd = z • p.snd := rfl

instance : Module R2 (ProdMod A B) where
  smul r p := ⟨r.1 • p.fst, r.2 • p.snd⟩
  one_smul p := ext (one_smul ℤ p.fst) (one_smul ℤ p.snd)
  mul_smul r s p := ext (mul_smul r.1 s.1 p.fst) (mul_smul r.2 s.2 p.snd)
  smul_zero r := ext (smul_zero r.1) (smul_zero r.2)
  smul_add r p q := ext (smul_add r.1 p.fst q.fst) (smul_add r.2 p.snd q.snd)
  add_smul r s p := ext (add_smul r.1 s.1 p.fst) (add_smul r.2 s.2 p.snd)
  zero_smul p := ext (zero_smul ℤ p.fst) (zero_smul ℤ p.snd)

@[simp] lemma smul_fst (r : R2) (p : ProdMod A B) : (r • p).fst = r.1 • p.fst := rfl
@[simp] lemma smul_snd (r : R2) (p : ProdMod A B) : (r • p).snd = r.2 • p.snd := rfl

end AddCommGroup

def ofTors {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hB : ∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) : PairAb :=
  ⟨ModuleCat.of R2 (ProdMod A B), fun p => by
    obtain ⟨n, hn, hb⟩ := hB p.snd
    refine ⟨n, hn, ?_⟩
    apply ext
    · simp [e2]
    · simpa [e2] using hb⟩

end ProdMod

/-- Separator object `(ℤ, ⨁_{n : ℕ+} ZMod n)` for `PairAb`. -/
abbrev TorsGen : Type := DirectSum ℕ+ (fun n => ZMod (n : ℕ))

lemma torsGen_torsion (g : TorsGen) : ∃ n : ℕ, 0 < n ∧ n • g = 0 := by
  induction g using DirectSum.induction_on with
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | of k x =>
    refine ⟨(k : ℕ), k.pos, ?_⟩
    rw [← map_nsmul]
    have hx : (k : ℕ) • x = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hx, map_zero]
  | add x y hx hy =>
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨m, hm, hmy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add, nsmul_mul_left_zero hnx, nsmul_mul_right_zero hmy, add_zero]

def sepObj : PairAb := ProdMod.ofTors (A := ℤ) (B := TorsGen) torsGen_torsion

instance : HasSeparator PairAb := by
  refine HasSeparator.mk ⟨sepObj, (isSeparator_def sepObj).mpr ?_⟩
  intro X Y f g hfg
  ext x
  have h1 : f.hom (e1 • x) = g.hom (e1 • x) := by
    let φ : (ProdMod ℤ TorsGen) →ₗ[R2] X.obj :=
      { toFun := fun p => p.fst • (e1 • x)
        map_add' := fun p q => add_smul p.fst q.fst (e1 • x)
        map_smul' := fun r p => by
          change (r.1 * p.fst) • (e1 • x) = r • (p.fst • (e1 • x))
          rw [mul_comm, mul_smul, r_smul_e1_smul, r2_zsmul_comm] }
    let u0 : ProdMod ℤ TorsGen := ⟨1, 0⟩
    have := congr_arg (fun m : sepObj ⟶ Y => m.hom u0)
      (hfg (isSndTorsion.homMk (ModuleCat.ofHom φ)))
    change f.hom (φ u0) = g.hom (φ u0) at this
    simpa [φ, u0] using this
  have h2 : f.hom (e2 • x) = g.hom (e2 • x) := by
    obtain ⟨n, hn, hnx⟩ := X.property x
    let k : ℕ+ := ⟨n, hn⟩
    let ψ_k : ZMod (k : ℕ) →+ X.obj :=
      ZMod.lift (k : ℕ) ⟨{ toFun := fun z : ℤ => z • (e2 • x)
                           map_zero' := zero_smul ℤ _
                           map_add' := fun a b => add_smul a b _ }, by
        change (n : ℤ) • (e2 • x) = 0
        exact_mod_cast hnx⟩
    let ψ_ds : TorsGen →+ X.obj := DirectSum.toAddMonoid fun m =>
      if hm : m = k then hm ▸ ψ_k else 0
    let φ : (ProdMod ℤ TorsGen) →ₗ[R2] X.obj :=
      { toFun := fun p => ψ_ds p.snd
        map_add' := fun p q => ψ_ds.map_add p.snd q.snd
        map_smul' := fun r p => by
          change ψ_ds (r.2 • p.snd) = r • ψ_ds p.snd
          have hsmul : ∀ y : TorsGen, ψ_ds (r.2 • y) = r • ψ_ds y := by
            intro y
            induction y using DirectSum.induction_on with
            | zero => simp
            | of m z =>
              by_cases hm : m = k
              · subst hm
                have hz : ∃ a : ℤ, (a : ZMod (k : ℕ)) = z :=
                  ⟨(z.val : ℤ), by simp⟩
                obtain ⟨a, rfl⟩ := hz
                have ha : r.2 • (a : ZMod (k : ℕ)) = ((r.2 * a : ℤ) : ZMod (k : ℕ)) := by
                  simp [zsmul_eq_mul]
                rw [← map_zsmul]
                simp only [ψ_ds, DirectSum.toAddMonoid_of, dite_true, ha]
                change ψ_k ((r.2 * a : ℤ) : ZMod (k : ℕ)) = r • ψ_k (a : ZMod (k : ℕ))
                rw [ZMod.lift_coe, ZMod.lift_coe]
                change (r.2 * a) • (e2 • x) = r • (a • (e2 • x))
                rw [mul_comm, mul_smul, r_smul_e2_smul, r2_zsmul_comm]
              · rw [← map_zsmul]
                simp [ψ_ds, hm]
            | add y₁ y₂ h₁ h₂ =>
              rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
          exact hsmul p.snd }
    let u0 : ProdMod ℤ TorsGen := ⟨0, DirectSum.of _ k 1⟩
    have := congr_arg (fun m : sepObj ⟶ Y => m.hom u0)
      (hfg (isSndTorsion.homMk (ModuleCat.ofHom φ)))
    change f.hom (φ u0) = g.hom (φ u0) at this
    have hval : φ u0 = e2 • x := by
      change ψ_ds (DirectSum.of _ k 1) = e2 • x
      simp only [ψ_ds, DirectSum.toAddMonoid_of, dite_true]
      have h1c : (1 : ZMod (k : ℕ)) = ((1 : ℤ) : ZMod (k : ℕ)) := by simp
      rw [h1c, ZMod.lift_coe]
      exact one_smul ℤ (e2 • x)
    rwa [hval] at this
  have hx : x = e1 • x + e2 • x := by
    rw [← add_smul, e1_add_e2, one_smul]
  rw [hx, map_add, map_add, h1, h2]

instance : IsGrothendieckAbelian.{0} PairAb := IsGrothendieckAbelian.mk

/-! ### Section 2: Component submodules and closed symmetric monoidal structure on `PairAb` -/

/-- The first component `e1 • M` as a `ℤ`-submodule of `M`. -/
def fstSub (M : ModuleCat.{0} R2) : Submodule ℤ M where
  carrier := {x : M | e1 • x = x}
  add_mem' := fun {a b} ha hb => by change e1 • (a + b) = a + b; rw [smul_add, ha, hb]
  zero_mem' := smul_zero e1
  smul_mem' := fun z {x} hx => by change e1 • (z • x) = z • x; rw [r2_zsmul_comm, hx]

/-- The second component `e2 • M` as a `ℤ`-submodule of `M`. -/
def sndSub (M : ModuleCat.{0} R2) : Submodule ℤ M where
  carrier := {x : M | e2 • x = x}
  add_mem' := fun {a b} ha hb => by change e2 • (a + b) = a + b; rw [smul_add, ha, hb]
  zero_mem' := smul_zero e2
  smul_mem' := fun z {x} hx => by change e2 • (z • x) = z • x; rw [r2_zsmul_comm, hx]

lemma e1_smul_snd {M : ModuleCat.{0} R2} (y : sndSub M) : e1 • y.1 = 0 := by
  rw [← y.2, ← mul_smul, e1_mul_e2, zero_smul]

lemma e2_smul_fst {M : ModuleCat.{0} R2} (x : fstSub M) : e2 • x.1 = 0 := by
  rw [← x.2, ← mul_smul, e2_mul_e1, zero_smul]

lemma sndSub_torsion (X : PairAb) (y : sndSub X.obj) : ∃ n : ℕ, 0 < n ∧ n • y = 0 := by
  obtain ⟨n, hn, h⟩ := X.property y.1
  refine ⟨n, hn, Subtype.ext ?_⟩
  change n • y.1 = 0
  rwa [y.2] at h

/-- Canonical projection `M →+ fstSub M` given by `x ↦ e1 • x`. -/
def toFst (M : ModuleCat.{0} R2) : M →+ fstSub M where
  toFun x := ⟨e1 • x, by change e1 • (e1 • x) = e1 • x; rw [← mul_smul, e1_mul_e1]⟩
  map_zero' := Subtype.ext (smul_zero e1)
  map_add' x y := Subtype.ext (smul_add e1 x y)

/-- Canonical projection `M →+ sndSub M` given by `x ↦ e2 • x`. -/
def toSnd (M : ModuleCat.{0} R2) : M →+ sndSub M where
  toFun x := ⟨e2 • x, by change e2 • (e2 • x) = e2 • x; rw [← mul_smul, e2_mul_e2]⟩
  map_zero' := Subtype.ext (smul_zero e2)
  map_add' x y := Subtype.ext (smul_add e2 x y)

/-- Functorial action on `fstSub` as an `AddMonoidHom` (diamond-free over `ℤ`). -/
def fstMap {M N : ModuleCat.{0} R2} (f : M ⟶ N) : fstSub M →+ fstSub N where
  toFun x := ⟨f x.1, by change e1 • f x.1 = f x.1; rw [← map_smul, x.2]⟩
  map_zero' := Subtype.ext (map_zero f.hom)
  map_add' x y := Subtype.ext (f.hom.map_add x.1 y.1)

/-- Functorial action on `sndSub` as an `AddMonoidHom` (diamond-free over `ℤ`). -/
def sndMap {M N : ModuleCat.{0} R2} (f : M ⟶ N) : sndSub M →+ sndSub N where
  toFun x := ⟨f x.1, by change e2 • f x.1 = f x.1; rw [← map_smul, x.2]⟩
  map_zero' := Subtype.ext (map_zero f.hom)
  map_add' x y := Subtype.ext (f.hom.map_add x.1 y.1)

@[simp] lemma fstMap_id (M : ModuleCat.{0} R2) : fstMap (𝟙 M) = AddMonoidHom.id _ := rfl
@[simp] lemma sndMap_id (M : ModuleCat.{0} R2) : sndMap (𝟙 M) = AddMonoidHom.id _ := rfl
@[simp] lemma fstMap_comp {M N P : ModuleCat.{0} R2} (f : M ⟶ N) (g : N ⟶ P) :
    fstMap (f ≫ g) = (fstMap g).comp (fstMap f) := rfl
@[simp] lemma sndMap_comp {M N P : ModuleCat.{0} R2} (f : M ⟶ N) (g : N ⟶ P) :
    sndMap (f ≫ g) = (sndMap g).comp (sndMap f) := rfl
@[simp] lemma fstMap_zero {M N : ModuleCat.{0} R2} : fstMap (0 : M ⟶ N) = 0 := rfl
@[simp] lemma sndMap_zero {M N : ModuleCat.{0} R2} : sndMap (0 : M ⟶ N) = 0 := rfl
@[simp] lemma fstMap_add {M N : ModuleCat.{0} R2} (f g : M ⟶ N) :
    fstMap (f + g) = fstMap f + fstMap g := rfl
@[simp] lemma sndMap_add {M N : ModuleCat.{0} R2} (f g : M ⟶ N) :
    sndMap (f + g) = sndMap f + sndMap g := rfl
@[simp] lemma pairAb_hom_id (X : PairAb) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl
@[simp] lemma pairAb_hom_comp {X Y Z : PairAb} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[simp] lemma pairAb_hom_zero {X Y : PairAb} : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] lemma pairAb_hom_add {X Y : PairAb} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := rfl

lemma pairAb_hom_ext {X Y : PairAb} {f g : X ⟶ Y}
    (h1 : fstMap f.hom = fstMap g.hom) (h2 : sndMap f.hom = sndMap g.hom) : f = g := by
  ext x
  have hx : x = (toFst X.obj x).1 + (toSnd X.obj x).1 := by
    change x = e1 • x + e2 • x
    rw [← add_smul, e1_add_e2, one_smul]
  have hf1 : f.hom (toFst X.obj x).1 = g.hom (toFst X.obj x).1 :=
    congr_arg Subtype.val (DFunLike.congr_fun h1 (toFst X.obj x))
  have hf2 : f.hom (toSnd X.obj x).1 = g.hom (toSnd X.obj x).1 :=
    congr_arg Subtype.val (DFunLike.congr_fun h2 (toSnd X.obj x))
  rw [hx, map_add, map_add, hf1, hf2]

/-- `fstSub (ProdMod A B) ≃+ A`. -/
def fstSubProdEquiv (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    fstSub (ModuleCat.of R2 (ProdMod A B)) ≃+ A where
  toFun x := x.1.fst
  invFun a := ⟨⟨a, 0⟩, ProdMod.ext (one_smul ℤ a) (zero_smul ℤ (0 : B))⟩
  map_add' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    apply ProdMod.ext
    · rfl
    · have h := congr_arg ProdMod.snd x.2
      change (0 : ℤ) • x.1.snd = x.1.snd at h
      simpa using h
  right_inv _ := rfl

/-- `sndSub (ProdMod A B) ≃+ B`. -/
def sndSubProdEquiv (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    sndSub (ModuleCat.of R2 (ProdMod A B)) ≃+ B where
  toFun x := x.1.snd
  invFun b := ⟨⟨0, b⟩, ProdMod.ext (zero_smul ℤ (0 : A)) (one_smul ℤ b)⟩
  map_add' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    apply ProdMod.ext
    · have h := congr_arg ProdMod.fst x.2
      change (0 : ℤ) • x.1.fst = x.1.fst at h
      simpa using h
    · rfl
  right_inv _ := rfl

@[simp] lemma fstSubProdEquiv_toHom_apply {A B : Type} [AddCommGroup A] [AddCommGroup B] (x) :
    (fstSubProdEquiv A B).toAddMonoidHom x = fstSubProdEquiv A B x := rfl
@[simp] lemma fstSubProdEquiv_symm_toHom_apply {A B : Type} [AddCommGroup A] [AddCommGroup B] (a) :
    (fstSubProdEquiv A B).symm.toAddMonoidHom a = (fstSubProdEquiv A B).symm a := rfl
@[simp] lemma sndSubProdEquiv_toHom_apply {A B : Type} [AddCommGroup A] [AddCommGroup B] (x) :
    (sndSubProdEquiv A B).toAddMonoidHom x = sndSubProdEquiv A B x := rfl
@[simp] lemma sndSubProdEquiv_symm_toHom_apply {A B : Type} [AddCommGroup A] [AddCommGroup B] (b) :
    (sndSubProdEquiv A B).symm.toAddMonoidHom b = (sndSubProdEquiv A B).symm b := rfl

/-- Build a `PairAb` morphism from `fstSub X →+ fstSub Y` and `sndSub X →+ sndSub Y`. -/
def mkPairHom {X Y : PairAb} (f : fstSub X.obj →+ fstSub Y.obj)
    (g : sndSub X.obj →+ sndSub Y.obj) : X ⟶ Y :=
  isSndTorsion.homMk <| ModuleCat.ofHom
    { toFun := fun x => (f (toFst X.obj x)).1 + (g (toSnd X.obj x)).1
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun r x => by
        dsimp
        have h1 : toFst X.obj (r • x) = r.1 • toFst X.obj x := by
          apply Subtype.ext
          change e1 • (r • x) = r.1 • (e1 • x)
          rw [smul_comm e1 r x, r_smul_e1_smul]
        have h2 : toSnd X.obj (r • x) = r.2 • toSnd X.obj x := by
          apply Subtype.ext
          change e2 • (r • x) = r.2 • (e2 • x)
          rw [smul_comm e2 r x, r_smul_e2_smul]
        rw [h1, h2, map_zsmul, map_zsmul, smul_add]
        congr 1
        · change r.1 • (f _).1 = r • (f _).1
          conv_lhs => rw [← (f _).2]
          conv_rhs => rw [← (f _).2]
          exact r_smul_e1_smul r _
        · change r.2 • (g _).1 = r • (g _).1
          conv_lhs => rw [← (g _).2]
          conv_rhs => rw [← (g _).2]
          exact r_smul_e2_smul r _ }

@[simp] lemma fstMap_mkPairHom {X Y : PairAb} (f : fstSub X.obj →+ fstSub Y.obj)
    (g : sndSub X.obj →+ sndSub Y.obj) : fstMap (mkPairHom f g).hom = f := by
  ext x
  change ((f (toFst X.obj x.1)).1 + (g (toSnd X.obj x.1)).1) = (f x).1
  have h1 : toFst X.obj x.1 = x := Subtype.ext x.2
  have h2 : toSnd X.obj x.1 = 0 := Subtype.ext (e2_smul_fst x)
  rw [h1, h2, map_zero]
  exact add_zero _

@[simp] lemma sndMap_mkPairHom {X Y : PairAb} (f : fstSub X.obj →+ fstSub Y.obj)
    (g : sndSub X.obj →+ sndSub Y.obj) : sndMap (mkPairHom f g).hom = g := by
  ext y
  change ((f (toFst X.obj y.1)).1 + (g (toSnd X.obj y.1)).1) = (g y).1
  have h1 : toFst X.obj y.1 = 0 := Subtype.ext (e1_smul_snd y)
  have h2 : toSnd X.obj y.1 = y := Subtype.ext y.2
  rw [h1, h2, map_zero]
  exact zero_add _

/-! #### Diamond-free `AddMonoidHom` tensor helpers over `ℤ` -/

def tMap {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (f : A →+ C) (g : B →+ D) : A ⊗[ℤ] B →+ C ⊗[ℤ] D :=
  (TensorProduct.map f.toIntLinearMap g.toIntLinearMap).toAddMonoidHom

@[simp] lemma tMap_tmul {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (f : A →+ C) (g : B →+ D) (a : A) (b : B) :
    tMap f g (a ⊗ₜ b) = f a ⊗ₜ g b := rfl

def tLift {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B →+ C) : A ⊗[ℤ] B →+ C :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ (fun a b => f a b)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp))).toAddMonoidHom

@[simp] lemma tLift_tmul {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B →+ C) (a : A) (b : B) :
    tLift f (a ⊗ₜ b) = f a b := rfl

def tCongr {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (e₁ : A ≃+ C) (e₂ : B ≃+ D) : A ⊗[ℤ] B ≃+ C ⊗[ℤ] D :=
  (TensorProduct.congr (e₁.toIntLinearEquiv) (e₂.toIntLinearEquiv)).toAddEquiv

@[simp] lemma tCongr_tmul {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (e₁ : A ≃+ C) (e₂ : B ≃+ D) (a : A) (b : B) :
    tCongr e₁ e₂ (a ⊗ₜ b) = e₁ a ⊗ₜ e₂ b := rfl

@[simp] lemma tCongr_symm_tmul {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (e₁ : A ≃+ C) (e₂ : B ≃+ D) (c : C) (d : D) :
    (tCongr e₁ e₂).symm (c ⊗ₜ d) = e₁.symm c ⊗ₜ e₂.symm d := rfl

def tAssoc (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
    (A ⊗[ℤ] B) ⊗[ℤ] C ≃+ A ⊗[ℤ] (B ⊗[ℤ] C) :=
  (TensorProduct.assoc ℤ A B C).toAddEquiv

@[simp] lemma tAssoc_tmul {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (a : A) (b : B) (c : C) : tAssoc A B C ((a ⊗ₜ b) ⊗ₜ c) = a ⊗ₜ (b ⊗ₜ c) := rfl

@[simp] lemma tAssoc_symm_tmul {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (a : A) (b : B) (c : C) : (tAssoc A B C).symm (a ⊗ₜ (b ⊗ₜ c)) = (a ⊗ₜ b) ⊗ₜ c := rfl

def tComm (A B : Type) [AddCommGroup A] [AddCommGroup B] : A ⊗[ℤ] B ≃+ B ⊗[ℤ] A :=
  (TensorProduct.comm ℤ A B).toAddEquiv

@[simp] lemma tComm_tmul {A B : Type} [AddCommGroup A] [AddCommGroup B] (a : A) (b : B) :
    tComm A B (a ⊗ₜ b) = b ⊗ₜ a := rfl

@[simp] lemma tComm_symm_tmul {A B : Type} [AddCommGroup A] [AddCommGroup B] (a : A) (b : B) :
    (tComm A B).symm (b ⊗ₜ a) = a ⊗ₜ b := rfl

def tLid (A : Type) [AddCommGroup A] : ℤ ⊗[ℤ] A ≃+ A :=
  (TensorProduct.lid ℤ A).toAddEquiv

@[simp] lemma tLid_tmul {A : Type} [AddCommGroup A] (z : ℤ) (a : A) :
    tLid A (z ⊗ₜ a) = z • a := rfl

def tRid (A : Type) [AddCommGroup A] : A ⊗[ℤ] ℤ ≃+ A :=
  (TensorProduct.rid ℤ A).toAddEquiv

@[simp] lemma tRid_tmul {A : Type} [AddCommGroup A] (a : A) (z : ℤ) :
    tRid A (a ⊗ₜ z) = z • a := rfl

lemma addHom_tensor_ext {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f g : A ⊗[ℤ] B →+ C} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma addHom_prod_ext {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f g : A × B →+ C} (h1 : ∀ a, f (a, 0) = g (a, 0)) (h2 : ∀ b, f (0, b) = g (0, b)) :
    f = g := by
  ext ⟨a, b⟩
  have h : (a, b) = (a, 0) + (0, b) := Prod.ext (add_zero a).symm (zero_add b).symm
  rw [h, map_add, map_add, h1 a, h2 b]

lemma tensor_torsion_right {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hB : ∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) (t : A ⊗[ℤ] B) : ∃ n : ℕ, 0 < n ∧ n • t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | tmul a b =>
    obtain ⟨n, hn, hb⟩ := hB b
    refine ⟨n, hn, ?_⟩
    rw [← natCast_zsmul, ← TensorProduct.tmul_smul, natCast_zsmul, hb, TensorProduct.tmul_zero]
  | add x y hx hy =>
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨m, hm, hmy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add, nsmul_mul_left_zero hnx, nsmul_mul_right_zero hmy, add_zero]

lemma tensor_torsion_left {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0) (t : A ⊗[ℤ] B) : ∃ n : ℕ, 0 < n ∧ n • t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | tmul a b =>
    obtain ⟨n, hn, ha⟩ := hA a
    refine ⟨n, hn, ?_⟩
    rw [← natCast_zsmul, TensorProduct.smul_tmul', natCast_zsmul, ha, TensorProduct.zero_tmul]
  | add x y hx hy =>
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨m, hm, hmy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add, nsmul_mul_left_zero hnx, nsmul_mul_right_zero hmy, add_zero]

/-- The square-zero tensor product `(A, B) ⊗ (A', B') = (A ⊗ A', (A ⊗ B') × (B ⊗ A'))`. -/
def pairTensorObj (X Y : PairAb) : PairAb :=
  ProdMod.ofTors (A := fstSub X.obj ⊗[ℤ] fstSub Y.obj)
    (B := (fstSub X.obj ⊗[ℤ] sndSub Y.obj) × (sndSub X.obj ⊗[ℤ] fstSub Y.obj)) fun p => by
      obtain ⟨n, hn, h1⟩ := tensor_torsion_right (sndSub_torsion Y) p.1
      obtain ⟨m, hm, h2⟩ := tensor_torsion_left (sndSub_torsion X) p.2
      refine ⟨n * m, Nat.mul_pos hn hm, Prod.ext ?_ ?_⟩
      · exact nsmul_mul_left_zero h1
      · exact nsmul_mul_right_zero h2

def pairTensorUnit : PairAb :=
  ProdMod.ofTors (A := ℤ) (B := PUnit) (fun _ => ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩)

abbrev eFstTensor (X Y : PairAb) :
    fstSub (pairTensorObj X Y).obj ≃+ fstSub X.obj ⊗[ℤ] fstSub Y.obj :=
  fstSubProdEquiv _ _

abbrev eSndTensor (X Y : PairAb) :
    sndSub (pairTensorObj X Y).obj ≃+
      (fstSub X.obj ⊗[ℤ] sndSub Y.obj) × (sndSub X.obj ⊗[ℤ] fstSub Y.obj) :=
  sndSubProdEquiv _ _

abbrev eFstUnit : fstSub pairTensorUnit.obj ≃+ ℤ := fstSubProdEquiv _ _
abbrev eSndUnit : sndSub pairTensorUnit.obj ≃+ PUnit := sndSubProdEquiv _ _

def pairWhiskerLeft (X : PairAb) {Y₁ Y₂ : PairAb} (g : Y₁ ⟶ Y₂) :
    pairTensorObj X Y₁ ⟶ pairTensorObj X Y₂ :=
  mkPairHom
    ((eFstTensor X Y₂).symm.toAddMonoidHom.comp
      ((tMap (AddMonoidHom.id _) (fstMap g.hom)).comp (eFstTensor X Y₁).toAddMonoidHom))
    ((eSndTensor X Y₂).symm.toAddMonoidHom.comp
      ((AddMonoidHom.prodMap (tMap (AddMonoidHom.id _) (sndMap g.hom))
        (tMap (AddMonoidHom.id _) (fstMap g.hom))).comp (eSndTensor X Y₁).toAddMonoidHom))

def pairWhiskerRight {X₁ X₂ : PairAb} (f : X₁ ⟶ X₂) (Y : PairAb) :
    pairTensorObj X₁ Y ⟶ pairTensorObj X₂ Y :=
  mkPairHom
    ((eFstTensor X₂ Y).symm.toAddMonoidHom.comp
      ((tMap (fstMap f.hom) (AddMonoidHom.id _)).comp (eFstTensor X₁ Y).toAddMonoidHom))
    ((eSndTensor X₂ Y).symm.toAddMonoidHom.comp
      ((AddMonoidHom.prodMap (tMap (fstMap f.hom) (AddMonoidHom.id _))
        (tMap (sndMap f.hom) (AddMonoidHom.id _))).comp (eSndTensor X₁ Y).toAddMonoidHom))

/-- Forward map for the `snd` component of the associator on `PairAb`. -/
def assocSndTo (A₁ A₂ B₁ B₂ C₁ C₂ : Type)
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] :
    ((A₁ ⊗[ℤ] B₁) ⊗[ℤ] C₂) × (((A₁ ⊗[ℤ] B₂) × (A₂ ⊗[ℤ] B₁)) ⊗[ℤ] C₁) →+
      (A₁ ⊗[ℤ] ((B₁ ⊗[ℤ] C₂) × (B₂ ⊗[ℤ] C₁))) × (A₂ ⊗[ℤ] (B₁ ⊗[ℤ] C₁)) :=
  AddMonoidHom.prod
    ((tMap (AddMonoidHom.id _) (AddMonoidHom.inl _ _)).comp
      ((tAssoc A₁ B₁ C₂).toAddMonoidHom.comp (AddMonoidHom.fst _ _)) +
     (tMap (AddMonoidHom.id _) (AddMonoidHom.inr _ _)).comp
      ((tAssoc A₁ B₂ C₁).toAddMonoidHom.comp
        ((tMap (AddMonoidHom.fst _ _) (AddMonoidHom.id _)).comp (AddMonoidHom.snd _ _))))
    ((tAssoc A₂ B₁ C₁).toAddMonoidHom.comp
      ((tMap (AddMonoidHom.snd _ _) (AddMonoidHom.id _)).comp (AddMonoidHom.snd _ _)))

/-- Inverse map for the `snd` component of the associator on `PairAb`. -/
def assocSndInv (A₁ A₂ B₁ B₂ C₁ C₂ : Type)
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] :
    (A₁ ⊗[ℤ] ((B₁ ⊗[ℤ] C₂) × (B₂ ⊗[ℤ] C₁))) × (A₂ ⊗[ℤ] (B₁ ⊗[ℤ] C₁)) →+
      ((A₁ ⊗[ℤ] B₁) ⊗[ℤ] C₂) × (((A₁ ⊗[ℤ] B₂) × (A₂ ⊗[ℤ] B₁)) ⊗[ℤ] C₁) :=
  AddMonoidHom.prod
    ((tAssoc A₁ B₁ C₂).symm.toAddMonoidHom.comp
      ((tMap (AddMonoidHom.id _) (AddMonoidHom.fst _ _)).comp (AddMonoidHom.fst _ _)))
    ((tMap (AddMonoidHom.inl _ _) (AddMonoidHom.id _)).comp
      ((tAssoc A₁ B₂ C₁).symm.toAddMonoidHom.comp
        ((tMap (AddMonoidHom.id _) (AddMonoidHom.snd _ _)).comp (AddMonoidHom.fst _ _))) +
     (tMap (AddMonoidHom.inr _ _) (AddMonoidHom.id _)).comp
      ((tAssoc A₂ B₁ C₁).symm.toAddMonoidHom.comp (AddMonoidHom.snd _ _)))

@[simp] lemma assocSndTo_inl {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (a : A₁) (b : B₁) (c : C₂) :
    assocSndTo A₁ A₂ B₁ B₂ C₁ C₂ ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c, 0) =
      (a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c, 0), 0) := by
  simp [assocSndTo]

@[simp] lemma assocSndTo_inr1 {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (a : A₁) (b : B₂) (c : C₁) :
    assocSndTo A₁ A₂ B₁ B₂ C₁ C₂ (0, ((a ⊗ₜ[ℤ] b, (0 : A₂ ⊗[ℤ] B₁)) ⊗ₜ[ℤ] c)) =
      (a ⊗ₜ[ℤ] (0, b ⊗ₜ[ℤ] c), 0) := by
  simp [assocSndTo]

@[simp] lemma assocSndTo_inr2 {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (a : A₂) (b : B₁) (c : C₁) :
    assocSndTo A₁ A₂ B₁ B₂ C₁ C₂ (0, (((0 : A₁ ⊗[ℤ] B₂), a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c)) =
      (0, a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c)) := by
  simp [assocSndTo]

@[simp] lemma assocSndInv_inl1 {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (a : A₁) (b : B₁) (c : C₂) :
    assocSndInv A₁ A₂ B₁ B₂ C₁ C₂ (a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c, (0 : B₂ ⊗[ℤ] C₁)), 0) =
      ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c, 0) := by
  simp [assocSndInv]

@[simp] lemma assocSndInv_inl2 {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (a : A₁) (b : B₂) (c : C₁) :
    assocSndInv A₁ A₂ B₁ B₂ C₁ C₂ (a ⊗ₜ[ℤ] ((0 : B₁ ⊗[ℤ] C₂), b ⊗ₜ[ℤ] c), 0) =
      (0, (a ⊗ₜ[ℤ] b, 0) ⊗ₜ[ℤ] c) := by
  simp [assocSndInv]

@[simp] lemma assocSndInv_inr {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (a : A₂) (b : B₁) (c : C₁) :
    assocSndInv A₁ A₂ B₁ B₂ C₁ C₂ (0, a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c)) =
      (0, (0, a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) := by
  simp [assocSndInv]

lemma assocSnd_left_inv (A₁ A₂ B₁ B₂ C₁ C₂ : Type)
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] :
    (assocSndInv A₁ A₂ B₁ B₂ C₁ C₂).comp (assocSndTo A₁ A₂ B₁ B₂ C₁ C₂) = AddMonoidHom.id _ := by
  apply addHom_prod_ext
  · intro ab_c
    change assocSndInv _ _ _ _ _ _ (assocSndTo _ _ _ _ _ _ (ab_c, 0)) = (ab_c, 0)
    induction ab_c using TensorProduct.induction_on with
    | zero => simp
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add u v hu hv =>
        have hp : (u ⊗ₜ[ℤ] c + v ⊗ₜ[ℤ] c,
            (0 : ((A₁ ⊗[ℤ] B₂) × (A₂ ⊗[ℤ] B₁)) ⊗[ℤ] C₁)) =
            (u ⊗ₜ[ℤ] c, 0) + (v ⊗ₜ[ℤ] c, 0) := by ext <;> simp
        rw [TensorProduct.add_tmul, hp, map_add, map_add, hu, hv]
    | add x y hx hy =>
      have hp : (x + y, (0 : ((A₁ ⊗[ℤ] B₂) × (A₂ ⊗[ℤ] B₁)) ⊗[ℤ] C₁)) =
          (x, 0) + (y, 0) := by ext <;> simp
      rw [hp, map_add, map_add, hx, hy]
  · intro ab_c
    change assocSndInv _ _ _ _ _ _ (assocSndTo _ _ _ _ _ _ (0, ab_c)) = (0, ab_c)
    induction ab_c using TensorProduct.induction_on with
    | zero => simp
    | tmul ab c =>
      rcases ab with ⟨ab1, ab2⟩
      have h12 : (ab1, ab2) = (ab1, 0) + (0, ab2) := by ext <;> simp
      rw [h12, TensorProduct.add_tmul]
      have hp : ((0 : (A₁ ⊗[ℤ] B₁) ⊗[ℤ] C₂),
          (ab1, (0 : A₂ ⊗[ℤ] B₁)) ⊗ₜ[ℤ] c + ((0 : A₁ ⊗[ℤ] B₂), ab2) ⊗ₜ[ℤ] c) =
          (0, (ab1, 0) ⊗ₜ[ℤ] c) + (0, (0, ab2) ⊗ₜ[ℤ] c) := by ext <;> simp
      rw [hp, map_add, map_add]
      clear h12 hp
      congr 1
      · induction ab1 using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add u v hu hv =>
          have hp1 : (u + v, (0 : A₂ ⊗[ℤ] B₁)) = (u, 0) + (v, 0) := by ext <;> simp
          have hp2 : ((0 : (A₁ ⊗[ℤ] B₁) ⊗[ℤ] C₂),
              (u, (0 : A₂ ⊗[ℤ] B₁)) ⊗ₜ[ℤ] c + (v, (0 : A₂ ⊗[ℤ] B₁)) ⊗ₜ[ℤ] c) =
              (0, (u, (0 : A₂ ⊗[ℤ] B₁)) ⊗ₜ[ℤ] c) + (0, (v, (0 : A₂ ⊗[ℤ] B₁)) ⊗ₜ[ℤ] c) := by
            ext <;> simp
          rw [hp1, TensorProduct.add_tmul, hp2, map_add, map_add, hu, hv]
      · induction ab2 using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add u v hu hv =>
          have hp1 : ((0 : A₁ ⊗[ℤ] B₂), u + v) = (0, u) + (0, v) := by ext <;> simp
          have hp2 : ((0 : (A₁ ⊗[ℤ] B₁) ⊗[ℤ] C₂),
              ((0 : A₁ ⊗[ℤ] B₂), u) ⊗ₜ[ℤ] c + ((0 : A₁ ⊗[ℤ] B₂), v) ⊗ₜ[ℤ] c) =
              (0, ((0 : A₁ ⊗[ℤ] B₂), u) ⊗ₜ[ℤ] c) + (0, ((0 : A₁ ⊗[ℤ] B₂), v) ⊗ₜ[ℤ] c) := by
            ext <;> simp
          rw [hp1, TensorProduct.add_tmul, hp2, map_add, map_add, hu, hv]
    | add x y hx hy =>
      have hp : ((0 : (A₁ ⊗[ℤ] B₁) ⊗[ℤ] C₂), x + y) =
          (0, x) + (0, y) := by ext <;> simp
      rw [hp, map_add, map_add, hx, hy]

lemma assocSnd_right_inv (A₁ A₂ B₁ B₂ C₁ C₂ : Type)
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] :
    (assocSndTo A₁ A₂ B₁ B₂ C₁ C₂).comp (assocSndInv A₁ A₂ B₁ B₂ C₁ C₂) = AddMonoidHom.id _ := by
  apply addHom_prod_ext
  · intro a_bc
    change assocSndTo _ _ _ _ _ _ (assocSndInv _ _ _ _ _ _ (a_bc, 0)) = (a_bc, 0)
    induction a_bc using TensorProduct.induction_on with
    | zero => simp
    | tmul a bc =>
      rcases bc with ⟨bc1, bc2⟩
      have h12 : (bc1, bc2) = (bc1, 0) + (0, bc2) := by ext <;> simp
      rw [h12, TensorProduct.tmul_add]
      have hp : (a ⊗ₜ[ℤ] (bc1, (0 : B₂ ⊗[ℤ] C₁)) + a ⊗ₜ[ℤ] ((0 : B₁ ⊗[ℤ] C₂), bc2),
          (0 : A₂ ⊗[ℤ] (B₁ ⊗[ℤ] C₁))) =
          (a ⊗ₜ[ℤ] (bc1, 0), 0) + (a ⊗ₜ[ℤ] (0, bc2), 0) := by ext <;> simp
      rw [hp, map_add, map_add]
      clear h12 hp
      congr 1
      · induction bc1 using TensorProduct.induction_on with
        | zero => simp
        | tmul b c => simp
        | add u v hu hv =>
          have hp1 : (u + v, (0 : B₂ ⊗[ℤ] C₁)) = (u, 0) + (v, 0) := by ext <;> simp
          have hp2 : (a ⊗ₜ[ℤ] (u, (0 : B₂ ⊗[ℤ] C₁)) + a ⊗ₜ[ℤ] (v, (0 : B₂ ⊗[ℤ] C₁)),
              (0 : A₂ ⊗[ℤ] (B₁ ⊗[ℤ] C₁))) =
              (a ⊗ₜ[ℤ] (u, (0 : B₂ ⊗[ℤ] C₁)), 0) + (a ⊗ₜ[ℤ] (v, (0 : B₂ ⊗[ℤ] C₁)), 0) := by
            ext <;> simp
          rw [hp1, TensorProduct.tmul_add, hp2, map_add, map_add, hu, hv]
      · induction bc2 using TensorProduct.induction_on with
        | zero => simp
        | tmul b c => simp
        | add u v hu hv =>
          have hp1 : ((0 : B₁ ⊗[ℤ] C₂), u + v) = (0, u) + (0, v) := by ext <;> simp
          have hp2 : (a ⊗ₜ[ℤ] ((0 : B₁ ⊗[ℤ] C₂), u) + a ⊗ₜ[ℤ] ((0 : B₁ ⊗[ℤ] C₂), v),
              (0 : A₂ ⊗[ℤ] (B₁ ⊗[ℤ] C₁))) =
              (a ⊗ₜ[ℤ] ((0 : B₁ ⊗[ℤ] C₂), u), 0) + (a ⊗ₜ[ℤ] ((0 : B₁ ⊗[ℤ] C₂), v), 0) := by
            ext <;> simp
          rw [hp1, TensorProduct.tmul_add, hp2, map_add, map_add, hu, hv]
    | add x y hx hy =>
      have hp : (x + y, (0 : A₂ ⊗[ℤ] (B₁ ⊗[ℤ] C₁))) =
          (x, 0) + (y, 0) := by ext <;> simp
      rw [hp, map_add, map_add, hx, hy]
  · intro a_bc
    change assocSndTo _ _ _ _ _ _ (assocSndInv _ _ _ _ _ _ (0, a_bc)) = (0, a_bc)
    induction a_bc using TensorProduct.induction_on with
    | zero => simp
    | tmul a bc =>
      induction bc using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp
      | add u v hu hv =>
        have hp : ((0 : A₁ ⊗[ℤ] ((B₁ ⊗[ℤ] C₂) × (B₂ ⊗[ℤ] C₁))),
            a ⊗ₜ[ℤ] u + a ⊗ₜ[ℤ] v) =
            (0, a ⊗ₜ[ℤ] u) + (0, a ⊗ₜ[ℤ] v) := by ext <;> simp
        rw [TensorProduct.tmul_add, hp, map_add, map_add, hu, hv]
    | add x y hx hy =>
      have hp : ((0 : A₁ ⊗[ℤ] ((B₁ ⊗[ℤ] C₂) × (B₂ ⊗[ℤ] C₁))), x + y) =
          (0, x) + (0, y) := by ext <;> simp
      rw [hp, map_add, map_add, hx, hy]

/-- Helper: `AddEquiv` for the `snd` component of the associator on `PairAb`. -/
def assocSndEquiv (A₁ A₂ B₁ B₂ C₁ C₂ : Type)
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] :
    ((A₁ ⊗[ℤ] B₁) ⊗[ℤ] C₂) × (((A₁ ⊗[ℤ] B₂) × (A₂ ⊗[ℤ] B₁)) ⊗[ℤ] C₁) ≃+
      (A₁ ⊗[ℤ] ((B₁ ⊗[ℤ] C₂) × (B₂ ⊗[ℤ] C₁))) × (A₂ ⊗[ℤ] (B₁ ⊗[ℤ] C₁)) where
  toFun := assocSndTo A₁ A₂ B₁ B₂ C₁ C₂
  invFun := assocSndInv A₁ A₂ B₁ B₂ C₁ C₂
  map_add' := (assocSndTo A₁ A₂ B₁ B₂ C₁ C₂).map_add
  left_inv x := DFunLike.congr_fun (assocSnd_left_inv A₁ A₂ B₁ B₂ C₁ C₂) x
  right_inv x := DFunLike.congr_fun (assocSnd_right_inv A₁ A₂ B₁ B₂ C₁ C₂) x

@[simp] lemma assocSndEquiv_apply {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (x) :
    assocSndEquiv A₁ A₂ B₁ B₂ C₁ C₂ x = assocSndTo A₁ A₂ B₁ B₂ C₁ C₂ x := rfl

@[simp] lemma assocSndEquiv_symm_apply {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup C₁] [AddCommGroup C₂] (x) :
    (assocSndEquiv A₁ A₂ B₁ B₂ C₁ C₂).symm x = assocSndInv A₁ A₂ B₁ B₂ C₁ C₂ x := rfl

/-- Associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`. -/
def pairAssociator (X Y Z : PairAb) :
    pairTensorObj (pairTensorObj X Y) Z ≅ pairTensorObj X (pairTensorObj Y Z) :=
  let fEquiv : fstSub (pairTensorObj (pairTensorObj X Y) Z).obj ≃+
      fstSub (pairTensorObj X (pairTensorObj Y Z)).obj :=
    (eFstTensor (pairTensorObj X Y) Z).trans <|
      (tCongr (eFstTensor X Y) (AddEquiv.refl _)).trans <|
      (tAssoc _ _ _).trans <|
      (tCongr (AddEquiv.refl _) (eFstTensor Y Z).symm).trans
      (eFstTensor X (pairTensorObj Y Z)).symm
  let gEquiv : sndSub (pairTensorObj (pairTensorObj X Y) Z).obj ≃+
      sndSub (pairTensorObj X (pairTensorObj Y Z)).obj :=
    (eSndTensor (pairTensorObj X Y) Z).trans <|
      (AddEquiv.prodCongr
        (tCongr (eFstTensor X Y) (AddEquiv.refl _))
        (tCongr (eSndTensor X Y) (AddEquiv.refl _))).trans <|
      (assocSndEquiv _ _ _ _ _ _).trans <|
      (AddEquiv.prodCongr
        (tCongr (AddEquiv.refl _) (eSndTensor Y Z).symm)
        (tCongr (AddEquiv.refl _) (eFstTensor Y Z).symm)).trans
      (eSndTensor X (pairTensorObj Y Z)).symm
  { hom := mkPairHom fEquiv.toAddMonoidHom gEquiv.toAddMonoidHom
    inv := mkPairHom fEquiv.symm.toAddMonoidHom gEquiv.symm.toAddMonoidHom
    hom_inv_id := pairAb_hom_ext (by ext; simp) (by ext; simp)
    inv_hom_id := pairAb_hom_ext (by ext; simp) (by ext; simp) }

/-- Left unitor `𝟙 ⊗ X ≅ X`. -/
def pairLeftUnitor (X : PairAb) : pairTensorObj pairTensorUnit X ≅ X :=
  let fEquiv : fstSub (pairTensorObj pairTensorUnit X).obj ≃+ fstSub X.obj :=
    (eFstTensor pairTensorUnit X).trans <|
      (tCongr eFstUnit (AddEquiv.refl _)).trans (tLid _)
  let gEquiv : sndSub (pairTensorObj pairTensorUnit X).obj ≃+ sndSub X.obj :=
    let zeroSnd : (sndSub pairTensorUnit.obj ⊗[ℤ] fstSub X.obj) ≃+ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => 0
        map_add' := fun _ _ => rfl
        left_inv := fun t => by
          induction t using TensorProduct.induction_on with
          | zero => rfl
          | tmul u x =>
            have hu : u = 0 := by apply eSndUnit.injective; exact Subsingleton.elim _ _
            rw [hu, TensorProduct.zero_tmul]
          | add a b ha hb => simp [← ha, ← hb]
        right_inv := fun _ => rfl }
    let dropUnit : (sndSub X.obj × PUnit.{1}) ≃+ sndSub X.obj :=
      { toFun := Prod.fst
        invFun := fun y => (y, PUnit.unit)
        map_add' := fun _ _ => rfl
        left_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ => rfl }
    (eSndTensor pairTensorUnit X).trans <|
      (AddEquiv.prodCongr
        ((tCongr eFstUnit (AddEquiv.refl _)).trans (tLid _))
        zeroSnd).trans dropUnit
  { hom := mkPairHom fEquiv.toAddMonoidHom gEquiv.toAddMonoidHom
    inv := mkPairHom fEquiv.symm.toAddMonoidHom gEquiv.symm.toAddMonoidHom
    hom_inv_id := pairAb_hom_ext (by ext; simp) (by ext; simp)
    inv_hom_id := pairAb_hom_ext (by ext; simp) (by ext; simp) }

/-- Right unitor `X ⊗ 𝟙 ≅ X`. -/
def pairRightUnitor (X : PairAb) : pairTensorObj X pairTensorUnit ≅ X :=
  let fEquiv : fstSub (pairTensorObj X pairTensorUnit).obj ≃+ fstSub X.obj :=
    (eFstTensor X pairTensorUnit).trans <|
      (tCongr (AddEquiv.refl _) eFstUnit).trans (tRid _)
  let gEquiv : sndSub (pairTensorObj X pairTensorUnit).obj ≃+ sndSub X.obj :=
    let zeroFst : (fstSub X.obj ⊗[ℤ] sndSub pairTensorUnit.obj) ≃+ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => 0
        map_add' := fun _ _ => rfl
        left_inv := fun t => by
          induction t using TensorProduct.induction_on with
          | zero => rfl
          | tmul x u =>
            have hu : u = 0 := by apply eSndUnit.injective; exact Subsingleton.elim _ _
            rw [hu, TensorProduct.tmul_zero]
          | add a b ha hb => simp [← ha, ← hb]
        right_inv := fun _ => rfl }
    let dropUnit : (PUnit.{1} × sndSub X.obj) ≃+ sndSub X.obj :=
      { toFun := Prod.snd
        invFun := fun y => (PUnit.unit, y)
        map_add' := fun _ _ => rfl
        left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl }
    (eSndTensor X pairTensorUnit).trans <|
      (AddEquiv.prodCongr
        zeroFst
        ((tCongr (AddEquiv.refl _) eFstUnit).trans (tRid _))).trans dropUnit
  { hom := mkPairHom fEquiv.toAddMonoidHom gEquiv.toAddMonoidHom
    inv := mkPairHom fEquiv.symm.toAddMonoidHom gEquiv.symm.toAddMonoidHom
    hom_inv_id := pairAb_hom_ext (by ext; simp) (by ext; simp)
    inv_hom_id := pairAb_hom_ext (by ext; simp) (by ext; simp) }

/-- Braiding `X ⊗ Y ≅ Y ⊗ X`. -/
def pairBraiding (X Y : PairAb) : pairTensorObj X Y ≅ pairTensorObj Y X :=
  let fEquiv : fstSub (pairTensorObj X Y).obj ≃+ fstSub (pairTensorObj Y X).obj :=
    (eFstTensor X Y).trans <| (tComm _ _).trans (eFstTensor Y X).symm
  let gEquiv : sndSub (pairTensorObj X Y).obj ≃+ sndSub (pairTensorObj Y X).obj :=
    (eSndTensor X Y).trans <|
      (AddEquiv.prodComm).trans <|
      (AddEquiv.prodCongr (tComm _ _) (tComm _ _)).trans
      (eSndTensor Y X).symm
  { hom := mkPairHom fEquiv.toAddMonoidHom gEquiv.toAddMonoidHom
    inv := mkPairHom fEquiv.symm.toAddMonoidHom gEquiv.symm.toAddMonoidHom
    hom_inv_id := pairAb_hom_ext (by ext; simp) (by ext; simp)
    inv_hom_id := pairAb_hom_ext (by ext; simp) (by ext; simp) }

/-! #### Fast pure-tensor evaluation `@[simp]` lemmas -/

@[simp] lemma fstMap_pairWhiskerLeft_tmul (X : PairAb) {Y₁ Y₂ : PairAb} (g : Y₁ ⟶ Y₂)
    (x : fstSub X.obj) (y : fstSub Y₁.obj) :
    fstMap (pairWhiskerLeft X g).hom ((eFstTensor X Y₁).symm (x ⊗ₜ y)) =
      (eFstTensor X Y₂).symm (x ⊗ₜ fstMap g.hom y) := by
  simp [pairWhiskerLeft]

@[simp] lemma sndMap_pairWhiskerLeft_inl (X : PairAb) {Y₁ Y₂ : PairAb} (g : Y₁ ⟶ Y₂)
    (x : fstSub X.obj) (y : sndSub Y₁.obj) :
    sndMap (pairWhiskerLeft X g).hom ((eSndTensor X Y₁).symm (x ⊗ₜ y, 0)) =
      (eSndTensor X Y₂).symm (x ⊗ₜ sndMap g.hom y, 0) := by
  simp [pairWhiskerLeft]

@[simp] lemma sndMap_pairWhiskerLeft_inr (X : PairAb) {Y₁ Y₂ : PairAb} (g : Y₁ ⟶ Y₂)
    (x : sndSub X.obj) (y : fstSub Y₁.obj) :
    sndMap (pairWhiskerLeft X g).hom ((eSndTensor X Y₁).symm (0, x ⊗ₜ y)) =
      (eSndTensor X Y₂).symm (0, x ⊗ₜ fstMap g.hom y) := by
  simp [pairWhiskerLeft]

@[simp] lemma fstMap_pairWhiskerRight_tmul {X₁ X₂ : PairAb} (f : X₁ ⟶ X₂) (Y : PairAb)
    (x : fstSub X₁.obj) (y : fstSub Y.obj) :
    fstMap (pairWhiskerRight f Y).hom ((eFstTensor X₁ Y).symm (x ⊗ₜ y)) =
      (eFstTensor X₂ Y).symm (fstMap f.hom x ⊗ₜ y) := by
  simp [pairWhiskerRight]

@[simp] lemma sndMap_pairWhiskerRight_inl {X₁ X₂ : PairAb} (f : X₁ ⟶ X₂) (Y : PairAb)
    (x : fstSub X₁.obj) (y : sndSub Y.obj) :
    sndMap (pairWhiskerRight f Y).hom ((eSndTensor X₁ Y).symm (x ⊗ₜ y, 0)) =
      (eSndTensor X₂ Y).symm (fstMap f.hom x ⊗ₜ y, 0) := by
  simp [pairWhiskerRight]

@[simp] lemma sndMap_pairWhiskerRight_inr {X₁ X₂ : PairAb} (f : X₁ ⟶ X₂) (Y : PairAb)
    (x : sndSub X₁.obj) (y : fstSub Y.obj) :
    sndMap (pairWhiskerRight f Y).hom ((eSndTensor X₁ Y).symm (0, x ⊗ₜ y)) =
      (eSndTensor X₂ Y).symm (0, sndMap f.hom x ⊗ₜ y) := by
  simp [pairWhiskerRight]

@[simp] lemma fstMap_pairAssociator_hom_tmul (X Y Z : PairAb)
    (x : fstSub X.obj) (y : fstSub Y.obj) (z : fstSub Z.obj) :
    fstMap (pairAssociator X Y Z).hom.hom
      ((eFstTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z)) =
      (eFstTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z)) := by
  simp [pairAssociator]

@[simp] lemma sndMap_pairAssociator_hom_inl (X Y Z : PairAb)
    (x : fstSub X.obj) (y : fstSub Y.obj) (z : sndSub Z.obj) :
    sndMap (pairAssociator X Y Z).hom.hom
      ((eSndTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z, 0)) =
      (eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (y ⊗ₜ z, 0), 0) := by
  simp [pairAssociator]

@[simp] lemma sndMap_pairAssociator_hom_inr1 (X Y Z : PairAb)
    (x : fstSub X.obj) (y : sndSub Y.obj) (z : fstSub Z.obj) :
    sndMap (pairAssociator X Y Z).hom.hom
      ((eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (x ⊗ₜ y, 0) ⊗ₜ z)) =
      (eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (0, y ⊗ₜ z), 0) := by
  simp [pairAssociator]

@[simp] lemma sndMap_pairAssociator_hom_inr2 (X Y Z : PairAb)
    (x : sndSub X.obj) (y : fstSub Y.obj) (z : fstSub Z.obj) :
    sndMap (pairAssociator X Y Z).hom.hom
      ((eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (0, x ⊗ₜ y) ⊗ₜ z)) =
      (eSndTensor X (pairTensorObj Y Z)).symm (0, x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z)) := by
  simp [pairAssociator]

@[simp] lemma fstMap_pairAssociator_inv_tmul (X Y Z : PairAb)
    (x : fstSub X.obj) (y : fstSub Y.obj) (z : fstSub Z.obj) :
    fstMap (pairAssociator X Y Z).inv.hom
      ((eFstTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z))) =
      (eFstTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z) := by
  simp [pairAssociator]

@[simp] lemma sndMap_pairAssociator_inv_inl1 (X Y Z : PairAb)
    (x : fstSub X.obj) (y : fstSub Y.obj) (z : sndSub Z.obj) :
    sndMap (pairAssociator X Y Z).inv.hom
      ((eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (y ⊗ₜ z, 0), 0)) =
      (eSndTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z, 0) := by
  simp [pairAssociator]

@[simp] lemma sndMap_pairAssociator_inv_inl2 (X Y Z : PairAb)
    (x : fstSub X.obj) (y : sndSub Y.obj) (z : fstSub Z.obj) :
    sndMap (pairAssociator X Y Z).inv.hom
      ((eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (0, y ⊗ₜ z), 0)) =
      (eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (x ⊗ₜ y, 0) ⊗ₜ z) := by
  simp [pairAssociator]

@[simp] lemma sndMap_pairAssociator_inv_inr (X Y Z : PairAb)
    (x : sndSub X.obj) (y : fstSub Y.obj) (z : fstSub Z.obj) :
    sndMap (pairAssociator X Y Z).inv.hom
      ((eSndTensor X (pairTensorObj Y Z)).symm (0, x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z))) =
      (eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (0, x ⊗ₜ y) ⊗ₜ z) := by
  simp [pairAssociator]

@[simp] lemma fstMap_pairLeftUnitor_hom_tmul (X : PairAb) (u : fstSub pairTensorUnit.obj)
    (x : fstSub X.obj) :
    fstMap (pairLeftUnitor X).hom.hom ((eFstTensor pairTensorUnit X).symm (u ⊗ₜ x)) =
      eFstUnit u • x := by
  simp [pairLeftUnitor]

@[simp] lemma sndMap_pairLeftUnitor_hom_inl (X : PairAb) (u : fstSub pairTensorUnit.obj)
    (x : sndSub X.obj) :
    sndMap (pairLeftUnitor X).hom.hom ((eSndTensor pairTensorUnit X).symm (u ⊗ₜ x, 0)) =
      eFstUnit u • x := by
  simp [pairLeftUnitor]

@[simp] lemma fstMap_pairRightUnitor_hom_tmul (X : PairAb) (x : fstSub X.obj)
    (u : fstSub pairTensorUnit.obj) :
    fstMap (pairRightUnitor X).hom.hom ((eFstTensor X pairTensorUnit).symm (x ⊗ₜ u)) =
      eFstUnit u • x := by
  simp [pairRightUnitor]

@[simp] lemma sndMap_pairRightUnitor_hom_inr (X : PairAb) (x : sndSub X.obj)
    (u : fstSub pairTensorUnit.obj) :
    sndMap (pairRightUnitor X).hom.hom ((eSndTensor X pairTensorUnit).symm (0, x ⊗ₜ u)) =
      eFstUnit u • x := by
  simp [pairRightUnitor]

@[simp] lemma fstMap_pairBraiding_hom_tmul (X Y : PairAb) (x : fstSub X.obj) (y : fstSub Y.obj) :
    fstMap (pairBraiding X Y).hom.hom ((eFstTensor X Y).symm (x ⊗ₜ y)) =
      (eFstTensor Y X).symm (y ⊗ₜ x) := by
  simp [pairBraiding]

@[simp] lemma sndMap_pairBraiding_hom_inl (X Y : PairAb) (x : fstSub X.obj) (y : sndSub Y.obj) :
    sndMap (pairBraiding X Y).hom.hom ((eSndTensor X Y).symm (x ⊗ₜ y, 0)) =
      (eSndTensor Y X).symm (0, y ⊗ₜ x) := by
  simp [pairBraiding]

@[simp] lemma sndMap_pairBraiding_hom_inr (X Y : PairAb) (x : sndSub X.obj) (y : fstSub Y.obj) :
    sndMap (pairBraiding X Y).hom.hom ((eSndTensor X Y).symm (0, x ⊗ₜ y)) =
      (eSndTensor Y X).symm (y ⊗ₜ x, 0) := by
  simp [pairBraiding]

/-! #### Extensionality lemmas for 2-fold and 3-fold tensors -/

lemma ext_fstTensor {X Y : PairAb} {M : Type} [AddCommGroup M]
    {f g : fstSub (pairTensorObj X Y).obj →+ M}
    (h : ∀ (x : fstSub X.obj) (y : fstSub Y.obj),
      f ((eFstTensor X Y).symm (x ⊗ₜ y)) = g ((eFstTensor X Y).symm (x ⊗ₜ y))) : f = g := by
  have h' : f.comp (eFstTensor X Y).symm.toAddMonoidHom =
      g.comp (eFstTensor X Y).symm.toAddMonoidHom :=
    addHom_tensor_ext h
  ext t
  have := DFunLike.congr_fun h' (eFstTensor X Y t)
  simpa using this

lemma ext_sndTensor {X Y : PairAb} {M : Type} [AddCommGroup M]
    {f g : sndSub (pairTensorObj X Y).obj →+ M}
    (h1 : ∀ (x : fstSub X.obj) (y : sndSub Y.obj),
      f ((eSndTensor X Y).symm (x ⊗ₜ y, 0)) = g ((eSndTensor X Y).symm (x ⊗ₜ y, 0)))
    (h2 : ∀ (x : sndSub X.obj) (y : fstSub Y.obj),
      f ((eSndTensor X Y).symm (0, x ⊗ₜ y)) = g ((eSndTensor X Y).symm (0, x ⊗ₜ y))) : f = g := by
  have h' : f.comp (eSndTensor X Y).symm.toAddMonoidHom =
      g.comp (eSndTensor X Y).symm.toAddMonoidHom := by
    apply addHom_prod_ext
    · intro a
      exact DFunLike.congr_fun
        (addHom_tensor_ext (f := (f.comp (eSndTensor X Y).symm.toAddMonoidHom).comp
          (AddMonoidHom.inl _ _))
          (g := (g.comp (eSndTensor X Y).symm.toAddMonoidHom).comp (AddMonoidHom.inl _ _)) h1) a
    · intro b
      exact DFunLike.congr_fun
        (addHom_tensor_ext (f := (f.comp (eSndTensor X Y).symm.toAddMonoidHom).comp
          (AddMonoidHom.inr _ _))
          (g := (g.comp (eSndTensor X Y).symm.toAddMonoidHom).comp (AddMonoidHom.inr _ _)) h2) b
  ext t
  have := DFunLike.congr_fun h' (eSndTensor X Y t)
  simpa using this

lemma ext_fstTensor3L {X Y Z : PairAb} {M : Type} [AddCommGroup M]
    {f g : fstSub (pairTensorObj (pairTensorObj X Y) Z).obj →+ M}
    (h : ∀ x y z,
      f ((eFstTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z)) =
      g ((eFstTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z))) :
    f = g := by
  apply ext_fstTensor; intro xy z
  have hxy : xy = (eFstTensor X Y).symm (eFstTensor X Y xy) := by simp
  rw [hxy]; generalize eFstTensor X Y xy = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact h x y z
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul] at ha hb ⊢; rw [ha, hb]

lemma ext_fstTensor3R {X Y Z : PairAb} {M : Type} [AddCommGroup M]
    {f g : fstSub (pairTensorObj X (pairTensorObj Y Z)).obj →+ M}
    (h : ∀ x y z,
      f ((eFstTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z))) =
      g ((eFstTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z)))) :
    f = g := by
  apply ext_fstTensor; intro x yz
  have hyz : yz = (eFstTensor Y Z).symm (eFstTensor Y Z yz) := by simp
  rw [hyz]; generalize eFstTensor Y Z yz = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => exact h x y z
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add] at ha hb ⊢; rw [ha, hb]

lemma ext_sndTensor3L {X Y Z : PairAb} {M : Type} [AddCommGroup M]
    {f g : sndSub (pairTensorObj (pairTensorObj X Y) Z).obj →+ M}
    (h1 : ∀ x y z,
      f ((eSndTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z, 0)) =
      g ((eSndTensor (pairTensorObj X Y) Z).symm ((eFstTensor X Y).symm (x ⊗ₜ y) ⊗ₜ z, 0)))
    (h2 : ∀ x y z,
      f ((eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (x ⊗ₜ y, 0) ⊗ₜ z)) =
      g ((eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (x ⊗ₜ y, 0) ⊗ₜ z)))
    (h3 : ∀ x y z,
      f ((eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (0, x ⊗ₜ y) ⊗ₜ z)) =
      g ((eSndTensor (pairTensorObj X Y) Z).symm (0, (eSndTensor X Y).symm (0, x ⊗ₜ y) ⊗ₜ z))) :
    f = g := by
  apply ext_sndTensor
  · intro xy z
    have hxy : xy = (eFstTensor X Y).symm (eFstTensor X Y xy) := by simp
    rw [hxy]; generalize eFstTensor X Y xy = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact h1 x y z
    | add a b ha hb =>
      have : ((eFstTensor X Y).symm (a + b) ⊗ₜ[ℤ] z,
          (0 : sndSub (pairTensorObj X Y).obj ⊗[ℤ] fstSub Z.obj)) =
          ((eFstTensor X Y).symm a ⊗ₜ[ℤ] z, 0) + ((eFstTensor X Y).symm b ⊗ₜ[ℤ] z, 0) := by
        ext <;> simp [TensorProduct.add_tmul]
      rw [this]; simp only [map_add, ha, hb]
  · intro xy z
    have hxy : xy = (eSndTensor X Y).symm (eSndTensor X Y xy) := by simp
    rw [hxy]; rcases eSndTensor X Y xy with ⟨t1, t2⟩
    have hs : ((0 : fstSub (pairTensorObj X Y).obj ⊗[ℤ] sndSub Z.obj),
        (eSndTensor X Y).symm (t1, t2) ⊗ₜ[ℤ] z) =
        (0, (eSndTensor X Y).symm (t1, 0) ⊗ₜ[ℤ] z) +
        (0, (eSndTensor X Y).symm (0, t2) ⊗ₜ[ℤ] z) := by
      have hp : (t1, t2) = (t1, 0) + (0, t2) := by ext <;> simp
      rw [hp, map_add, TensorProduct.add_tmul]; ext <;> simp
    rw [hs]; simp only [map_add]
    clear hs
    congr 1
    · induction t1 using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact h2 x y z
      | add a b ha hb =>
        have : ((0 : fstSub (pairTensorObj X Y).obj ⊗[ℤ] sndSub Z.obj),
            (eSndTensor X Y).symm (a + b, 0) ⊗ₜ[ℤ] z) =
            (0, (eSndTensor X Y).symm (a, 0) ⊗ₜ[ℤ] z) +
            (0, (eSndTensor X Y).symm (b, 0) ⊗ₜ[ℤ] z) := by
          have hp : (a + b, (0 : sndSub X.obj ⊗[ℤ] fstSub Y.obj)) = (a, 0) + (b, 0) := by
            ext <;> simp
          rw [hp, map_add, TensorProduct.add_tmul]; ext <;> simp
        rw [this]; simp only [map_add, ha, hb]
    · induction t2 using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact h3 x y z
      | add a b ha hb =>
        have : ((0 : fstSub (pairTensorObj X Y).obj ⊗[ℤ] sndSub Z.obj),
            (eSndTensor X Y).symm (0, a + b) ⊗ₜ[ℤ] z) =
            (0, (eSndTensor X Y).symm (0, a) ⊗ₜ[ℤ] z) +
            (0, (eSndTensor X Y).symm (0, b) ⊗ₜ[ℤ] z) := by
          have hp : ((0 : fstSub X.obj ⊗[ℤ] sndSub Y.obj), a + b) = (0, a) + (0, b) := by
            ext <;> simp
          rw [hp, map_add, TensorProduct.add_tmul]; ext <;> simp
        rw [this]; simp only [map_add, ha, hb]

lemma ext_sndTensor3R {X Y Z : PairAb} {M : Type} [AddCommGroup M]
    {f g : sndSub (pairTensorObj X (pairTensorObj Y Z)).obj →+ M}
    (h1 : ∀ x y z,
      f ((eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (y ⊗ₜ z, 0), 0)) =
      g ((eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (y ⊗ₜ z, 0), 0)))
    (h2 : ∀ x y z,
      f ((eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (0, y ⊗ₜ z), 0)) =
      g ((eSndTensor X (pairTensorObj Y Z)).symm (x ⊗ₜ (eSndTensor Y Z).symm (0, y ⊗ₜ z), 0)))
    (h3 : ∀ x y z,
      f ((eSndTensor X (pairTensorObj Y Z)).symm (0, x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z))) =
      g ((eSndTensor X (pairTensorObj Y Z)).symm (0, x ⊗ₜ (eFstTensor Y Z).symm (y ⊗ₜ z)))) :
    f = g := by
  apply ext_sndTensor
  · intro x yz
    have hyz : yz = (eSndTensor Y Z).symm (eSndTensor Y Z yz) := by simp
    rw [hyz]; rcases eSndTensor Y Z yz with ⟨t1, t2⟩
    have hs : (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (t1, t2),
        (0 : sndSub X.obj ⊗[ℤ] fstSub (pairTensorObj Y Z).obj)) =
        (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (t1, 0), 0) +
        (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (0, t2), 0) := by
      have hp : (t1, t2) = (t1, 0) + (0, t2) := by ext <;> simp
      rw [hp, map_add, TensorProduct.tmul_add]; ext <;> simp
    rw [hs]; simp only [map_add]
    clear hs
    congr 1
    · induction t1 using TensorProduct.induction_on with
      | zero => simp
      | tmul y z => exact h1 x y z
      | add a b ha hb =>
        have : (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (a + b, 0),
            (0 : sndSub X.obj ⊗[ℤ] fstSub (pairTensorObj Y Z).obj)) =
            (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (a, 0), 0) +
            (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (b, 0), 0) := by
          have hp : (a + b, (0 : sndSub Y.obj ⊗[ℤ] fstSub Z.obj)) = (a, 0) + (b, 0) := by
            ext <;> simp
          rw [hp, map_add, TensorProduct.tmul_add]; ext <;> simp
        rw [this]; simp only [map_add, ha, hb]
    · induction t2 using TensorProduct.induction_on with
      | zero => simp
      | tmul y z => exact h2 x y z
      | add a b ha hb =>
        have : (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (0, a + b),
            (0 : sndSub X.obj ⊗[ℤ] fstSub (pairTensorObj Y Z).obj)) =
            (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (0, a), 0) +
            (x ⊗ₜ[ℤ] (eSndTensor Y Z).symm (0, b), 0) := by
          have hp : ((0 : fstSub Y.obj ⊗[ℤ] sndSub Z.obj), a + b) = (0, a) + (0, b) := by
            ext <;> simp
          rw [hp, map_add, TensorProduct.tmul_add]; ext <;> simp
        rw [this]; simp only [map_add, ha, hb]
  · intro x yz
    have hyz : yz = (eFstTensor Y Z).symm (eFstTensor Y Z yz) := by simp
    rw [hyz]; generalize eFstTensor Y Z yz = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => exact h3 x y z
    | add a b ha hb =>
      have : ((0 : fstSub X.obj ⊗[ℤ] sndSub (pairTensorObj Y Z).obj),
          x ⊗ₜ[ℤ] (eFstTensor Y Z).symm (a + b)) =
          (0, x ⊗ₜ[ℤ] (eFstTensor Y Z).symm a) + (0, x ⊗ₜ[ℤ] (eFstTensor Y Z).symm b) := by
        rw [map_add, TensorProduct.tmul_add]; ext <;> simp
      rw [this]; simp only [map_add, ha, hb]

instance instMonoidalCategoryStructPairAb : MonoidalCategoryStruct PairAb where
  tensorObj := pairTensorObj
  tensorUnit := pairTensorUnit
  whiskerLeft X _ _ g := pairWhiskerLeft X g
  whiskerRight f Y := pairWhiskerRight f Y
  tensorHom f g := pairWhiskerRight f _ ≫ pairWhiskerLeft _ g
  associator := pairAssociator
  leftUnitor := pairLeftUnitor
  rightUnitor := pairRightUnitor

@[simp] lemma tensorObj_eq (X Y : PairAb) : X ⊗ Y = pairTensorObj X Y := rfl
@[simp] lemma tensorUnit_eq : (𝟙_ PairAb) = pairTensorUnit := rfl
@[simp] lemma whiskerLeft_eq (X : PairAb) {Y₁ Y₂ : PairAb} (g : Y₁ ⟶ Y₂) :
    X ◁ g = pairWhiskerLeft X g := rfl
@[simp] lemma whiskerRight_eq {X₁ X₂ : PairAb} (f : X₁ ⟶ X₂) (Y : PairAb) :
    f ▷ Y = pairWhiskerRight f Y := rfl
@[simp] lemma tensorHom_eq {X₁ X₂ Y₁ Y₂ : PairAb} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    f ⊗ₘ g = pairWhiskerRight f Y₁ ≫ pairWhiskerLeft X₂ g := rfl
@[simp] lemma associator_eq (X Y Z : PairAb) : α_ X Y Z = pairAssociator X Y Z := rfl
@[simp] lemma leftUnitor_eq (X : PairAb) : λ_ X = pairLeftUnitor X := rfl
@[simp] lemma rightUnitor_eq (X : PairAb) : ρ_ X = pairRightUnitor X := rfl

lemma ext_fstTensor4L {W X Y Z : PairAb} {M : Type} [AddCommGroup M]
    {f g : fstSub (pairTensorObj (pairTensorObj (pairTensorObj W X) Y) Z).obj →+ M}
    (h : ∀ w x y z,
      f ((eFstTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        ((eFstTensor (pairTensorObj W X) Y).symm ((eFstTensor W X).symm (w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z)) =
      g ((eFstTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        ((eFstTensor (pairTensorObj W X) Y).symm ((eFstTensor W X).symm (w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z))) :
    f = g := by
  apply ext_fstTensor3L; intro wx y z
  have hwx : wx = (eFstTensor W X).symm (eFstTensor W X wx) := by simp
  rw [hwx]; generalize eFstTensor W X wx = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w x => exact h w x y z
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul] at ha hb ⊢; rw [ha, hb]

lemma pair_fst_add_tmul {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (x y : A) (z : B) : ((x + y) ⊗ₜ[ℤ] z, (0 : C)) = (x ⊗ₜ[ℤ] z, 0) + (y ⊗ₜ[ℤ] z, 0) :=
  Prod.ext (TensorProduct.add_tmul x y z) (add_zero 0).symm

lemma pair_snd_add_tmul {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (x y : B) (z : C) : ((0 : A), (x + y) ⊗ₜ[ℤ] z) = (0, x ⊗ₜ[ℤ] z) + (0, y ⊗ₜ[ℤ] z) :=
  Prod.ext (add_zero 0).symm (TensorProduct.add_tmul x y z)

lemma ext_sndTensor4L_branch3 {W X Y Z : PairAb} {M : Type} [AddCommGroup M]
    {f g : sndSub (pairTensorObj (pairTensorObj (pairTensorObj W X) Y) Z).obj →+ M}
    (h3 : ∀ w x y z,
      f ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (w ⊗ₜ x, 0) ⊗ₜ y) ⊗ₜ z)) =
      g ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (w ⊗ₜ x, 0) ⊗ₜ y) ⊗ₜ z)))
    (h4 : ∀ w x y z,
      f ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (0, w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z)) =
      g ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (0, w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z)))
    (wx : sndSub (pairTensorObj W X).obj) (y : fstSub Y.obj) (z : fstSub Z.obj) :
    f ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
      (0, (eSndTensor (pairTensorObj W X) Y).symm (0, wx ⊗ₜ y) ⊗ₜ z)) =
    g ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
      (0, (eSndTensor (pairTensorObj W X) Y).symm (0, wx ⊗ₜ y) ⊗ₜ z)) := by
  have hwx : wx = (eSndTensor W X).symm (eSndTensor W X wx) := by simp
  rw [hwx]; rcases eSndTensor W X wx with ⟨t1, t2⟩
  have hsplit : ∀ p q : (fstSub W.obj ⊗[ℤ] sndSub X.obj) × (sndSub W.obj ⊗[ℤ] fstSub X.obj),
      ((0 : fstSub (pairTensorObj (pairTensorObj W X) Y).obj ⊗[ℤ] sndSub Z.obj),
        (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (p + q) ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z) =
      (0, (eSndTensor (pairTensorObj W X) Y).symm (0, (eSndTensor W X).symm p ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z) +
      (0, (eSndTensor (pairTensorObj W X) Y).symm (0, (eSndTensor W X).symm q ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z) :=
    fun p q => by rw [map_add, pair_snd_add_tmul, map_add, pair_snd_add_tmul]
  have hp : (t1, t2) = (t1, 0) + (0, t2) := Prod.ext (add_zero t1).symm (zero_add t2).symm
  rw [hp, hsplit, map_add, map_add, map_add]
  clear hp
  congr 1
  · induction t1 using TensorProduct.induction_on with
    | zero => simp
    | tmul w x => exact h3 w x y z
    | add a b ha hb =>
      have hab : (a + b, (0 : sndSub W.obj ⊗[ℤ] fstSub X.obj)) = (a, 0) + (b, 0) :=
        Prod.ext rfl (add_zero 0).symm
      rw [hab, hsplit, map_add, map_add, map_add, ha, hb]
  · induction t2 using TensorProduct.induction_on with
    | zero => simp
    | tmul w x => exact h4 w x y z
    | add a b ha hb =>
      have hab : ((0 : fstSub W.obj ⊗[ℤ] sndSub X.obj), a + b) = (0, a) + (0, b) :=
        Prod.ext (add_zero 0).symm rfl
      rw [hab, hsplit, map_add, map_add, map_add, ha, hb]

lemma ext_sndTensor4L {W X Y Z : PairAb} {M : Type} [AddCommGroup M]
    {f g : sndSub (pairTensorObj (pairTensorObj (pairTensorObj W X) Y) Z).obj →+ M}
    (h1 : ∀ w x y z,
      f ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        ((eFstTensor (pairTensorObj W X) Y).symm ((eFstTensor W X).symm (w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z, 0)) =
      g ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        ((eFstTensor (pairTensorObj W X) Y).symm ((eFstTensor W X).symm (w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z, 0)))
    (h2 : ∀ w x y z,
      f ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          ((eFstTensor W X).symm (w ⊗ₜ x) ⊗ₜ y, 0) ⊗ₜ z)) =
      g ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          ((eFstTensor W X).symm (w ⊗ₜ x) ⊗ₜ y, 0) ⊗ₜ z)))
    (h3 : ∀ w x y z,
      f ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (w ⊗ₜ x, 0) ⊗ₜ y) ⊗ₜ z)) =
      g ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (w ⊗ₜ x, 0) ⊗ₜ y) ⊗ₜ z)))
    (h4 : ∀ w x y z,
      f ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (0, w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z)) =
      g ((eSndTensor (pairTensorObj (pairTensorObj W X) Y) Z).symm
        (0, (eSndTensor (pairTensorObj W X) Y).symm
          (0, (eSndTensor W X).symm (0, w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z))) : f = g := by
  apply ext_sndTensor3L
  · intro wx y z
    have hwx : wx = (eFstTensor W X).symm (eFstTensor W X wx) := by simp
    rw [hwx]; generalize eFstTensor W X wx = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w x => exact h1 w x y z
    | add a b ha hb =>
      rw [map_add, TensorProduct.add_tmul, map_add, pair_fst_add_tmul, map_add, map_add, map_add,
        ha, hb]
  · intro wx y z
    have hwx : wx = (eFstTensor W X).symm (eFstTensor W X wx) := by simp
    rw [hwx]; generalize eFstTensor W X wx = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w x => exact h2 w x y z
    | add a b ha hb =>
      rw [map_add, pair_fst_add_tmul, map_add, pair_snd_add_tmul, map_add, map_add, map_add, ha, hb]
  · exact ext_sndTensor4L_branch3 h3 h4

instance instMonoidalCategoryPairAb : MonoidalCategory PairAb where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X₁ X₂ := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  whiskerLeft_id X Y := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  id_whiskerRight X Y := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  associator_naturality f g h := pairAb_hom_ext
    (ext_fstTensor3L fun x y z => by simp)
    (ext_sndTensor3L (fun x y z => by simp) (fun x y z => by simp) (fun x y z => by simp))
  leftUnitor_naturality f := pairAb_hom_ext
    (ext_fstTensor fun u x => by simp)
    (ext_sndTensor (fun u x => by simp)
      (fun u x => by
        have hu : u = 0 := by apply eSndUnit.injective; exact Subsingleton.elim _ _
        simp [hu]))
  rightUnitor_naturality f := pairAb_hom_ext
    (ext_fstTensor fun x u => by simp)
    (ext_sndTensor
      (fun x u => by
        have hu : u = 0 := by apply eSndUnit.injective; exact Subsingleton.elim _ _
        simp [hu])
      (fun x u => by simp))
  pentagon W X Y Z := pairAb_hom_ext
    (ext_fstTensor4L fun w x y z => by simp)
    (ext_sndTensor4L (fun w x y z => by simp) (fun w x y z => by simp)
      (fun w x y z => by simp) (fun w x y z => by simp))
  triangle X Y := pairAb_hom_ext
    (ext_fstTensor3L fun x u y => by simp [TensorProduct.smul_tmul])
    (ext_sndTensor3L
      (fun x u y => by simp [TensorProduct.smul_tmul])
      (fun x u y => by
        have hu : u = 0 := by apply eSndUnit.injective; exact Subsingleton.elim _ _
        simp [hu])
      (fun x u y => by simp [TensorProduct.smul_tmul]))

instance instSymmetricCategoryPairAb : SymmetricCategory PairAb where
  braiding := pairBraiding
  braiding_naturality_left f Y := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  braiding_naturality_right X {_ _} g := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  hexagon_forward X Y Z := pairAb_hom_ext
    (ext_fstTensor3L fun x y z => by simp)
    (ext_sndTensor3L (fun x y z => by simp) (fun x y z => by simp) (fun x y z => by simp))
  hexagon_reverse X Y Z := pairAb_hom_ext
    (ext_fstTensor3R fun x y z => by simp)
    (ext_sndTensor3R (fun x y z => by simp) (fun x y z => by simp) (fun x y z => by simp))
  symmetry X Y := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))

instance instMonoidalPreadditivePairAb : MonoidalPreadditive PairAb where
  whiskerLeft_zero := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  zero_whiskerRight := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp)
    (ext_sndTensor (fun x y => by simp) (fun x y => by simp))
  whiskerLeft_add {X Y Z} f g := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp [TensorProduct.tmul_add])
    (ext_sndTensor
      (fun x y => by
        change sndMap (pairWhiskerLeft X (f + g)).hom ((eSndTensor X Y).symm (x ⊗ₜ y, 0)) =
          sndMap (pairWhiskerLeft X f).hom ((eSndTensor X Y).symm (x ⊗ₜ y, 0)) +
          sndMap (pairWhiskerLeft X g).hom ((eSndTensor X Y).symm (x ⊗ₜ y, 0))
        rw [sndMap_pairWhiskerLeft_inl, sndMap_pairWhiskerLeft_inl, sndMap_pairWhiskerLeft_inl,
          pairAb_hom_add, sndMap_add, AddMonoidHom.add_apply, TensorProduct.tmul_add,
          ← map_add, Prod.mk_add_mk, add_zero])
      (fun x y => by
        change sndMap (pairWhiskerLeft X (f + g)).hom ((eSndTensor X Y).symm (0, x ⊗ₜ y)) =
          sndMap (pairWhiskerLeft X f).hom ((eSndTensor X Y).symm (0, x ⊗ₜ y)) +
          sndMap (pairWhiskerLeft X g).hom ((eSndTensor X Y).symm (0, x ⊗ₜ y))
        rw [sndMap_pairWhiskerLeft_inr, sndMap_pairWhiskerLeft_inr, sndMap_pairWhiskerLeft_inr,
          pairAb_hom_add, fstMap_add, AddMonoidHom.add_apply, TensorProduct.tmul_add,
          ← map_add, Prod.mk_add_mk, zero_add]))
  add_whiskerRight {X Y Z} f g := pairAb_hom_ext
    (ext_fstTensor fun x y => by simp [TensorProduct.add_tmul])
    (ext_sndTensor
      (fun x y => by
        change sndMap (pairWhiskerRight (f + g) X).hom ((eSndTensor Y X).symm (x ⊗ₜ y, 0)) =
          sndMap (pairWhiskerRight f X).hom ((eSndTensor Y X).symm (x ⊗ₜ y, 0)) +
          sndMap (pairWhiskerRight g X).hom ((eSndTensor Y X).symm (x ⊗ₜ y, 0))
        rw [sndMap_pairWhiskerRight_inl, sndMap_pairWhiskerRight_inl, sndMap_pairWhiskerRight_inl,
          pairAb_hom_add, fstMap_add, AddMonoidHom.add_apply, TensorProduct.add_tmul,
          ← map_add, Prod.mk_add_mk, add_zero])
      (fun x y => by
        change sndMap (pairWhiskerRight (f + g) X).hom ((eSndTensor Y X).symm (0, x ⊗ₜ y)) =
          sndMap (pairWhiskerRight f X).hom ((eSndTensor Y X).symm (0, x ⊗ₜ y)) +
          sndMap (pairWhiskerRight g X).hom ((eSndTensor Y X).symm (0, x ⊗ₜ y))
        rw [sndMap_pairWhiskerRight_inr, sndMap_pairWhiskerRight_inr, sndMap_pairWhiskerRight_inr,
          pairAb_hom_add, sndMap_add, AddMonoidHom.add_apply, TensorProduct.add_tmul,
          ← map_add, Prod.mk_add_mk, zero_add]))

/-- Torsion subgroup of any abelian group `M`. -/
def zTorsSub (M : Type) [AddCommGroup M] : AddSubgroup M where
  carrier := {x : M | ∃ n : ℕ, 0 < n ∧ n • x = 0}
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add, nsmul_mul_left_zero hx, nsmul_mul_right_zero hy, add_zero]
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg, hx, neg_zero]⟩

/-- Internal Hom object `[X, Z]` in `PairAb`. -/
abbrev pairIhomObj (X Z : PairAb) : PairAb :=
  ProdMod.ofTors
    (A := (fstSub X.obj →+ fstSub Z.obj) × (sndSub X.obj →+ sndSub Z.obj))
    (B := zTorsSub (fstSub X.obj →+ sndSub Z.obj))
    (fun b => by
      obtain ⟨n, hn, hb⟩ := b.2
      exact ⟨n, hn, Subtype.ext hb⟩)

abbrev eFstIhom (X Z : PairAb) :
    fstSub (pairIhomObj X Z).obj ≃+
      (fstSub X.obj →+ fstSub Z.obj) × (sndSub X.obj →+ sndSub Z.obj) :=
  fstSubProdEquiv _ _

abbrev eSndIhom (X Z : PairAb) :
    sndSub (pairIhomObj X Z).obj ≃+ zTorsSub (fstSub X.obj →+ sndSub Z.obj) :=
  sndSubProdEquiv _ _

def pairIhomMapFst (X : PairAb) {Z₁ Z₂ : PairAb} (h : Z₁ ⟶ Z₂) :
    fstSub (pairIhomObj X Z₁).obj →+ fstSub (pairIhomObj X Z₂).obj :=
  (eFstIhom X Z₂).symm.toAddMonoidHom.comp
    ((AddMonoidHom.prodMap
      { toFun := fun u => (fstMap h.hom).comp u
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp }
      { toFun := fun v => (sndMap h.hom).comp v
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp }).comp
      (eFstIhom X Z₁).toAddMonoidHom)

def pairIhomMapSnd (X : PairAb) {Z₁ Z₂ : PairAb} (h : Z₁ ⟶ Z₂) :
    sndSub (pairIhomObj X Z₁).obj →+ sndSub (pairIhomObj X Z₂).obj :=
  (eSndIhom X Z₂).symm.toAddMonoidHom.comp
    (({ toFun := fun b => ⟨(sndMap h.hom).comp b.1, by
          obtain ⟨n, hn, hb⟩ := b.2
          refine ⟨n, hn, ?_⟩
          apply AddMonoidHom.ext; intro x
          change n • (sndMap h.hom) (b.1 x) = 0
          rw [← map_nsmul]
          have hx : n • b.1 x = 0 := by change (n • b.1) x = 0; rw [hb]; rfl
          rw [hx, map_zero]⟩
        map_zero' := Subtype.ext (by ext; simp)
        map_add' := fun _ _ => Subtype.ext (by ext; simp) } :
      zTorsSub (fstSub X.obj →+ sndSub Z₁.obj) →+
        zTorsSub (fstSub X.obj →+ sndSub Z₂.obj)).comp
      (eSndIhom X Z₁).toAddMonoidHom)

def pairIhomMap (X : PairAb) {Z₁ Z₂ : PairAb} (h : Z₁ ⟶ Z₂) :
    pairIhomObj X Z₁ ⟶ pairIhomObj X Z₂ :=
  mkPairHom (pairIhomMapFst X h) (pairIhomMapSnd X h)

lemma fstMap_pairIhomMap (X : PairAb) {Z₁ Z₂ : PairAb} (h : Z₁ ⟶ Z₂) :
    fstMap (pairIhomMap X h).hom = pairIhomMapFst X h :=
  fstMap_mkPairHom _ _

lemma sndMap_pairIhomMap (X : PairAb) {Z₁ Z₂ : PairAb} (h : Z₁ ⟶ Z₂) :
    sndMap (pairIhomMap X h).hom = pairIhomMapSnd X h :=
  sndMap_mkPairHom _ _

def pairIhom (X : PairAb) : PairAb ⥤ PairAb where
  obj Z := pairIhomObj X Z
  map h := pairIhomMap X h
  map_id Z := pairAb_hom_ext
    (by
      apply AddMonoidHom.ext; intro t
      apply (eFstIhom X Z).injective
      rw [fstMap_pairIhomMap, pairAb_hom_id, fstMap_id]
      apply Prod.ext <;> (apply AddMonoidHom.ext; intro x; rfl))
    (by
      apply AddMonoidHom.ext; intro t
      apply (eSndIhom X Z).injective
      rw [sndMap_pairIhomMap, pairAb_hom_id, sndMap_id]
      apply Subtype.ext
      apply AddMonoidHom.ext; intro x; rfl)
  map_comp f g := pairAb_hom_ext
    (by
      apply AddMonoidHom.ext; intro t
      apply (eFstIhom X _).injective
      rw [pairAb_hom_comp, fstMap_comp, fstMap_pairIhomMap, fstMap_pairIhomMap, fstMap_pairIhomMap]
      apply Prod.ext <;> (apply AddMonoidHom.ext; intro x; rfl))
    (by
      apply AddMonoidHom.ext; intro t
      apply (eSndIhom X _).injective
      rw [pairAb_hom_comp, sndMap_comp, sndMap_pairIhomMap, sndMap_pairIhomMap, sndMap_pairIhomMap]
      apply Subtype.ext
      apply AddMonoidHom.ext; intro x; rfl)

def pairIhomF1 (X Y Z : PairAb) (φ : pairTensorObj X Y ⟶ Z) :
    fstSub Y.obj →+ fstSub X.obj →+ fstSub Z.obj where
  toFun y :=
    { toFun := fun x => fstMap φ.hom ((eFstTensor X Y).symm (x ⊗ₜ y))
      map_zero' := by rw [TensorProduct.zero_tmul, map_zero, map_zero]
      map_add' := fun _ _ => by rw [TensorProduct.add_tmul, map_add, map_add] }
  map_zero' := AddMonoidHom.ext fun x => by
    change fstMap φ.hom ((eFstTensor X Y).symm (x ⊗ₜ 0)) = 0
    rw [TensorProduct.tmul_zero, map_zero, map_zero]
  map_add' y₁ y₂ := AddMonoidHom.ext fun x => by
    change fstMap φ.hom ((eFstTensor X Y).symm (x ⊗ₜ (y₁ + y₂))) =
      fstMap φ.hom ((eFstTensor X Y).symm (x ⊗ₜ y₁)) +
      fstMap φ.hom ((eFstTensor X Y).symm (x ⊗ₜ y₂))
    rw [TensorProduct.tmul_add, map_add, map_add]

def pairIhomF2 (X Y Z : PairAb) (φ : pairTensorObj X Y ⟶ Z) :
    fstSub Y.obj →+ sndSub X.obj →+ sndSub Z.obj where
  toFun y :=
    { toFun := fun x => sndMap φ.hom ((eSndTensor X Y).symm (0, x ⊗ₜ y))
      map_zero' := by rw [TensorProduct.zero_tmul, prod_mk_zero_zero, map_zero, map_zero]
      map_add' := fun _ _ => by rw [pair_snd_add_tmul, map_add, map_add] }
  map_zero' := AddMonoidHom.ext fun x => by
    change sndMap φ.hom ((eSndTensor X Y).symm (0, x ⊗ₜ 0)) = 0
    rw [TensorProduct.tmul_zero, prod_mk_zero_zero, map_zero, map_zero]
  map_add' y₁ y₂ := AddMonoidHom.ext fun x => by
    change sndMap φ.hom ((eSndTensor X Y).symm (0, x ⊗ₜ (y₁ + y₂))) =
      sndMap φ.hom ((eSndTensor X Y).symm (0, x ⊗ₜ y₁)) +
      sndMap φ.hom ((eSndTensor X Y).symm (0, x ⊗ₜ y₂))
    have hp : ((0 : fstSub X.obj ⊗[ℤ] sndSub Y.obj), x ⊗ₜ[ℤ] (y₁ + y₂)) =
        (0, x ⊗ₜ[ℤ] y₁) + (0, x ⊗ₜ[ℤ] y₂) :=
      Prod.ext (add_zero 0).symm (TensorProduct.tmul_add x y₁ y₂)
    rw [hp, map_add, map_add]

def pairIhomG1 (X Y Z : PairAb) (φ : pairTensorObj X Y ⟶ Z) :
    sndSub Y.obj →+ zTorsSub (fstSub X.obj →+ sndSub Z.obj) where
  toFun y :=
    ⟨{ toFun := fun x => sndMap φ.hom ((eSndTensor X Y).symm (x ⊗ₜ y, 0))
       map_zero' := by rw [TensorProduct.zero_tmul, prod_mk_zero_zero, map_zero, map_zero]
       map_add' := fun _ _ => by rw [pair_fst_add_tmul, map_add, map_add] },
     by
       obtain ⟨n, hn, hy⟩ := sndSub_torsion Y y
       refine ⟨n, hn, ?_⟩
       apply AddMonoidHom.ext; intro x
       change n • sndMap φ.hom ((eSndTensor X Y).symm (x ⊗ₜ y, 0)) = 0
       rw [← map_nsmul, ← map_nsmul]
       have h0 : n • (x ⊗ₜ[ℤ] y) = 0 := by
         rw [← natCast_zsmul, ← TensorProduct.tmul_smul, natCast_zsmul, hy,
           TensorProduct.tmul_zero]
       have hp : n • (x ⊗ₜ[ℤ] y, (0 : sndSub X.obj ⊗[ℤ] fstSub Y.obj)) = 0 :=
         Prod.ext h0 (smul_zero n)
       rw [hp, map_zero, map_zero]⟩
  map_zero' := Subtype.ext <| AddMonoidHom.ext fun x => by
    change sndMap φ.hom ((eSndTensor X Y).symm (x ⊗ₜ 0, 0)) = 0
    rw [TensorProduct.tmul_zero, prod_mk_zero_zero, map_zero, map_zero]
  map_add' y₁ y₂ := Subtype.ext <| AddMonoidHom.ext fun x => by
    change sndMap φ.hom ((eSndTensor X Y).symm (x ⊗ₜ (y₁ + y₂), 0)) =
      sndMap φ.hom ((eSndTensor X Y).symm (x ⊗ₜ y₁, 0)) +
      sndMap φ.hom ((eSndTensor X Y).symm (x ⊗ₜ y₂, 0))
    have hp : (x ⊗ₜ[ℤ] (y₁ + y₂), (0 : sndSub X.obj ⊗[ℤ] fstSub Y.obj)) =
        (x ⊗ₜ[ℤ] y₁, 0) + (x ⊗ₜ[ℤ] y₂, 0) :=
      Prod.ext (TensorProduct.tmul_add x y₁ y₂) (add_zero 0).symm
    rw [hp, map_add, map_add]

def pairIhomToFun (X Y Z : PairAb) (φ : pairTensorObj X Y ⟶ Z) : Y ⟶ pairIhomObj X Z :=
  mkPairHom
    ((eFstIhom X Z).symm.toAddMonoidHom.comp
      (AddMonoidHom.prod (pairIhomF1 X Y Z φ) (pairIhomF2 X Y Z φ)))
    ((eSndIhom X Z).symm.toAddMonoidHom.comp (pairIhomG1 X Y Z φ))

lemma fstMap_pairIhomToFun (X Y Z : PairAb) (φ : pairTensorObj X Y ⟶ Z) :
    fstMap (pairIhomToFun X Y Z φ).hom =
      (eFstIhom X Z).symm.toAddMonoidHom.comp
        (AddMonoidHom.prod (pairIhomF1 X Y Z φ) (pairIhomF2 X Y Z φ)) :=
  fstMap_mkPairHom _ _

lemma sndMap_pairIhomToFun (X Y Z : PairAb) (φ : pairTensorObj X Y ⟶ Z) :
    sndMap (pairIhomToFun X Y Z φ).hom =
      (eSndIhom X Z).symm.toAddMonoidHom.comp (pairIhomG1 X Y Z φ) :=
  sndMap_mkPairHom _ _

def pairIhomInvFst (X Y Z : PairAb) (ψ : Y ⟶ pairIhomObj X Z) :
    fstSub (pairTensorObj X Y).obj →+ fstSub Z.obj :=
  let u1 := (eFstIhom X Z).toAddMonoidHom.comp (fstMap ψ.hom)
  (tLift (((AddMonoidHom.fst _ _).comp u1).flip)).comp (eFstTensor X Y).toAddMonoidHom

def pairIhomInvSnd (X Y Z : PairAb) (ψ : Y ⟶ pairIhomObj X Z) :
    sndSub (pairTensorObj X Y).obj →+ sndSub Z.obj :=
  let u1 := (eFstIhom X Z).toAddMonoidHom.comp (fstMap ψ.hom)
  let u2 := (eSndIhom X Z).toAddMonoidHom.comp (sndMap ψ.hom)
  ((tLift (((AddSubgroup.subtype _).comp u2).flip)).coprod
    (tLift (((AddMonoidHom.snd _ _).comp u1).flip))).comp (eSndTensor X Y).toAddMonoidHom

def pairIhomInvFun (X Y Z : PairAb) (ψ : Y ⟶ pairIhomObj X Z) : pairTensorObj X Y ⟶ Z :=
  mkPairHom (pairIhomInvFst X Y Z ψ) (pairIhomInvSnd X Y Z ψ)

lemma fstMap_pairIhomInvFun (X Y Z : PairAb) (ψ : Y ⟶ pairIhomObj X Z) :
    fstMap (pairIhomInvFun X Y Z ψ).hom = pairIhomInvFst X Y Z ψ :=
  fstMap_mkPairHom _ _

lemma sndMap_pairIhomInvFun (X Y Z : PairAb) (ψ : Y ⟶ pairIhomObj X Z) :
    sndMap (pairIhomInvFun X Y Z ψ).hom = pairIhomInvSnd X Y Z ψ :=
  sndMap_mkPairHom _ _

lemma pairIhom_left_inv (X Y Z : PairAb) (φ : pairTensorObj X Y ⟶ Z) :
    pairIhomInvFun X Y Z (pairIhomToFun X Y Z φ) = φ :=
  pairAb_hom_ext
    (ext_fstTensor fun x y => by
      rw [fstMap_pairIhomInvFun]
      change ((eFstIhom X Z) (fstMap (pairIhomToFun X Y Z φ).hom y)).1 x = _
      rw [fstMap_pairIhomToFun]
      rfl)
    (ext_sndTensor
      (fun x y => by
        rw [sndMap_pairIhomInvFun]
        change ((eSndIhom X Z) (sndMap (pairIhomToFun X Y Z φ).hom y)).1 x + 0 = _
        rw [sndMap_pairIhomToFun, add_zero]
        rfl)
      (fun x y => by
        rw [sndMap_pairIhomInvFun]
        change 0 + ((eFstIhom X Z) (fstMap (pairIhomToFun X Y Z φ).hom y)).2 x = _
        rw [fstMap_pairIhomToFun, zero_add]
        rfl))

lemma pairIhom_right_inv (X Y Z : PairAb) (ψ : Y ⟶ pairIhomObj X Z) :
    pairIhomToFun X Y Z (pairIhomInvFun X Y Z ψ) = ψ :=
  pairAb_hom_ext
    (by
      apply AddMonoidHom.ext; intro y
      apply (eFstIhom X Z).injective
      rw [fstMap_pairIhomToFun]
      apply Prod.ext
      · apply AddMonoidHom.ext; intro x
        change fstMap (pairIhomInvFun X Y Z ψ).hom ((eFstTensor X Y).symm (x ⊗ₜ y)) = _
        rw [fstMap_pairIhomInvFun]
        rfl
      · apply AddMonoidHom.ext; intro x
        change sndMap (pairIhomInvFun X Y Z ψ).hom ((eSndTensor X Y).symm (0, x ⊗ₜ y)) = _
        rw [sndMap_pairIhomInvFun]
        change 0 + ((eFstIhom X Z) (fstMap ψ.hom y)).2 x = _
        rw [zero_add])
    (by
      apply AddMonoidHom.ext; intro y
      apply (eSndIhom X Z).injective
      rw [sndMap_pairIhomToFun]
      apply Subtype.ext
      apply AddMonoidHom.ext; intro x
      change sndMap (pairIhomInvFun X Y Z ψ).hom ((eSndTensor X Y).symm (x ⊗ₜ y, 0)) = _
      rw [sndMap_pairIhomInvFun]
      change ((eSndIhom X Z) (sndMap ψ.hom y)).1 x + 0 = _
      rw [add_zero])

lemma pairIhom_nat_left_symm (X : PairAb) {Y' Y Z : PairAb} (f : Y' ⟶ Y)
    (ψ : Y ⟶ pairIhomObj X Z) :
    pairIhomInvFun X Y' Z (f ≫ ψ) = pairWhiskerLeft X f ≫ pairIhomInvFun X Y Z ψ :=
  pairAb_hom_ext
    (ext_fstTensor fun x y => by
      rw [pairAb_hom_comp, fstMap_comp, AddMonoidHom.comp_apply, fstMap_pairIhomInvFun,
        fstMap_pairWhiskerLeft_tmul, fstMap_pairIhomInvFun]
      rfl)
    (ext_sndTensor
      (fun x y => by
        rw [pairAb_hom_comp, sndMap_comp, AddMonoidHom.comp_apply, sndMap_pairIhomInvFun,
          sndMap_pairWhiskerLeft_inl, sndMap_pairIhomInvFun]
        rfl)
      (fun x y => by
        rw [pairAb_hom_comp, sndMap_comp, AddMonoidHom.comp_apply, sndMap_pairIhomInvFun,
          sndMap_pairWhiskerLeft_inr, sndMap_pairIhomInvFun]
        rfl))

lemma pairIhom_nat_right (X : PairAb) {Y Z Z' : PairAb} (φ : pairTensorObj X Y ⟶ Z)
    (g : Z ⟶ Z') :
    pairIhomToFun X Y Z' (φ ≫ g) = pairIhomToFun X Y Z φ ≫ (pairIhom X).map g :=
  pairAb_hom_ext
    (by
      apply AddMonoidHom.ext; intro y
      apply (eFstIhom X Z').injective
      change (eFstIhom X Z') (fstMap (pairIhomToFun X Y Z' (φ ≫ g)).hom y) =
        (eFstIhom X Z') (fstMap (pairIhomToFun X Y Z φ ≫ pairIhomMap X g).hom y)
      rw [pairAb_hom_comp, fstMap_comp, fstMap_pairIhomToFun, fstMap_pairIhomToFun,
        fstMap_pairIhomMap]
      apply Prod.ext <;> (apply AddMonoidHom.ext; intro x; rfl))
    (by
      apply AddMonoidHom.ext; intro y
      apply (eSndIhom X Z').injective
      change (eSndIhom X Z') (sndMap (pairIhomToFun X Y Z' (φ ≫ g)).hom y) =
        (eSndIhom X Z') (sndMap (pairIhomToFun X Y Z φ ≫ pairIhomMap X g).hom y)
      rw [pairAb_hom_comp, sndMap_comp, sndMap_pairIhomToFun, sndMap_pairIhomToFun,
        sndMap_pairIhomMap]
      apply Subtype.ext
      apply AddMonoidHom.ext; intro x; rfl)

instance instMonoidalClosedPairAb : MonoidalClosed PairAb where
  closed X :=
    { rightAdj := pairIhom X
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Y Z =>
            { toFun := pairIhomToFun X Y Z
              invFun := pairIhomInvFun X Y Z
              left_inv := pairIhom_left_inv X Y Z
              right_inv := pairIhom_right_inv X Y Z }
          homEquiv_naturality_left_symm := pairIhom_nat_left_symm X
          homEquiv_naturality_right := pairIhom_nat_right X } }

/-! ### Section 3: The acyclic test complex `E`, `snd` retract, and K-flat contradiction -/

/-- The canonical `ℤ`-linear inclusion `ℤ →ₗ[ℤ] ℚ`. -/
def intToRat : ℤ →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ

/-- The divisible torsion `ℤ`-module `ℚ ⧸ ℤ`. -/
abbrev QDivZ : Type := ℚ ⧸ LinearMap.range intToRat

abbrev objZ : PairAb := pairTensorUnit

abbrev objQ : PairAb :=
  ProdMod.ofTors (A := ℚ) (B := PUnit) (fun _ => ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩)

abbrev objQDivZ : PairAb :=
  ProdMod.ofTors (A := QDivZ) (B := PUnit) (fun _ => ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩)

abbrev objZero : PairAb :=
  ProdMod.ofTors (A := PUnit) (B := PUnit) (fun _ => ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩)

def mapZToQ : objZ ⟶ objQ :=
  mkPairHom
    ((fstSubProdEquiv ℚ PUnit).symm.toAddMonoidHom.comp
      (intToRat.toAddMonoidHom.comp (fstSubProdEquiv ℤ PUnit).toAddMonoidHom))
    0

def mapQToQDivZ : objQ ⟶ objQDivZ :=
  mkPairHom
    ((fstSubProdEquiv QDivZ PUnit).symm.toAddMonoidHom.comp
      ((LinearMap.range intToRat).mkQ.toAddMonoidHom.comp (fstSubProdEquiv ℚ PUnit).toAddMonoidHom))
    0

lemma mapZToQ_fst (y : objZ.obj) : (mapZToQ.hom y).fst = intToRat y.fst := by
  change intToRat ((1 : ℤ) • y.fst) + 0 = intToRat y.fst
  rw [one_smul, add_zero]

lemma mapQToQDivZ_fst (y : objQ.obj) :
    (mapQToQDivZ.hom y).fst = (LinearMap.range intToRat).mkQ y.fst := by
  change (LinearMap.range intToRat).mkQ ((1 : ℤ) • y.fst) + 0 = _
  rw [one_smul, add_zero]

lemma mapZToQ_comp_mapQToQDivZ : mapZToQ ≫ mapQToQDivZ = 0 := by
  apply pairAb_hom_ext
  · apply AddMonoidHom.ext; intro x
    apply (fstSubProdEquiv QDivZ PUnit).injective
    change (mapQToQDivZ.hom (mapZToQ.hom x.1)).fst = 0
    rw [mapQToQDivZ_fst, mapZToQ_fst, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x.1.fst, rfl⟩
  · apply AddMonoidHom.ext; intro y
    apply (sndSubProdEquiv QDivZ PUnit).injective
    exact Subsingleton.elim _ _

/-- The 3-term acyclic cochain complex `0 → (ℤ, 0) → (ℚ, 0) → (ℚ/ℤ, 0) → 0` in degrees `0, 1, 2`. -/
def testE : CochainComplex PairAb ℤ where
  X i :=
    if i = 0 then objZ
    else if i = 1 then objQ
    else if i = 2 then objQDivZ
    else objZero
  d i j :=
    if h : i = 0 ∧ j = 1 then
      eqToHom (by simp [h.1]) ≫ mapZToQ ≫ eqToHom (by simp [h.2])
    else if h' : i = 1 ∧ j = 2 then
      eqToHom (by simp [h'.1]) ≫ mapQToQDivZ ≫ eqToHom (by simp [h'.2])
    else 0
  shape i j h := by
    change ¬ (i + 1 = j) at h
    by_cases h1 : i = 0 ∧ j = 1
    · omega
    · by_cases h2 : i = 1 ∧ j = 2
      · omega
      · simp [h1, h2]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    by_cases hi : i = 0
    · subst hi
      have hj : j = 1 := by omega
      have hk : k = 2 := by omega
      subst hj hk
      simp [mapZToQ_comp_mapQToQDivZ]
    · by_cases hi1 : i = 1
      · subst hi1
        have hj : j = 2 := by omega
        have hk : k = 3 := by omega
        subst hj hk
        simp
      · have h01 : ¬ (i = 0 ∧ j = 1) := fun h => hi h.1
        have h12 : ¬ (i = 1 ∧ j = 2) := fun h => hi1 h.1
        simp [h01, h12]

lemma testE_exactAt (i : ℤ) : testE.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1)
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (i - 1) i by
      change (i - 1) + 1 = i; omega))
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl))]
  rw [← ShortComplex.exact_map_iff_of_faithful (testE.sc' (i - 1) i (i + 1)) isSndTorsion.ι]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ y : (testE.X i).obj, (testE.d i (i + 1)).hom y = 0 →
    ∃ x : (testE.X (i - 1)).obj, (testE.d (i - 1) i).hom x = y
  by_cases h0 : i = 0
  · subst h0
    have hd01 : testE.d 0 (0 + 1) = mapZToQ := by simp [testE]
    have hdneg : testE.d (0 - 1) 0 = 0 := by simp [testE]; rfl
    rw [hd01, hdneg]
    intro y hy
    have hfst : intToRat y.fst = 0 := (mapZToQ_fst y).symm.trans (congr_arg ProdMod.fst hy)
    have hyfst : y.fst = 0 := (Int.cast_eq_zero (α := ℚ)).mp hfst
    refine ⟨0, ?_⟩
    exact (ProdMod.ext hyfst (Subsingleton.elim _ _)).symm
  · by_cases h1 : i = 1
    · subst h1
      have hd12 : testE.d 1 (1 + 1) = mapQToQDivZ := by simp [testE]
      have hd01 : testE.d (1 - 1) 1 = mapZToQ := by simp [testE]
      rw [hd12, hd01]
      intro y hy
      have hfst : (LinearMap.range intToRat).mkQ y.fst = 0 :=
        (mapQToQDivZ_fst y).symm.trans (congr_arg ProdMod.fst hy)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hfst
      obtain ⟨z, hz⟩ := hfst
      refine ⟨⟨z, PUnit.unit⟩, ?_⟩
      apply ProdMod.ext
      · exact (mapZToQ_fst ⟨z, PUnit.unit⟩).trans hz
      · exact Subsingleton.elim _ _
    · by_cases h2 : i = 2
      · subst h2
        have hd12 : testE.d (2 - 1) 2 = mapQToQDivZ := by simp [testE]
        rw [hd12]
        intro y _
        obtain ⟨q, hq⟩ := (LinearMap.range intToRat).mkQ_surjective y.fst
        refine ⟨⟨q, PUnit.unit⟩, ?_⟩
        apply ProdMod.ext
        · exact (mapQToQDivZ_fst ⟨q, PUnit.unit⟩).trans hq
        · exact Subsingleton.elim _ _
      · intro y _
        refine ⟨0, ?_⟩
        rw [map_zero]
        have : Subsingleton (testE.X i).obj := by
          simp only [testE, h0, h1, h2, ite_false]
          exact ⟨fun _ _ => ProdMod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        exact Subsingleton.elim _ _

lemma testE_acyclic : testE.Acyclic :=
  (HomologicalComplex.acyclic_iff _).mpr testE_exactAt

/-- Torsion `ℤ`-module tensored with `ℚ` is zero. -/
lemma torsion_tensor_rat_eq_zero {B : Type} [AddCommGroup B]
    (hB : ∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) (t : B ⊗[ℤ] ℚ) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul b q =>
    obtain ⟨n, hn, hnb⟩ := hB b
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hq : q = (n : ℤ) • (q / (n : ℚ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hnq]
    rw [hq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', natCast_zsmul, hnb,
      TensorProduct.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Torsion `ℤ`-module tensored with `ℚ ⧸ ℤ` is zero. -/
lemma torsion_tensor_qDivZ_eq_zero {B : Type} [AddCommGroup B]
    (hB : ∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) (t : B ⊗[ℤ] QDivZ) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul b qbar =>
    obtain ⟨q, rfl⟩ := (LinearMap.range intToRat).mkQ_surjective qbar
    obtain ⟨n, hn, hnb⟩ := hB b
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hq : q = (n : ℤ) • (q / (n : ℚ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hnq]
    have hqbar : (LinearMap.range intToRat).mkQ q =
        (n : ℤ) • (LinearMap.range intToRat).mkQ (q / (n : ℚ)) := by
      rw [← map_zsmul, ← hq]
    rw [hqbar, TensorProduct.tmul_smul, TensorProduct.smul_tmul', natCast_zsmul, hnb,
      TensorProduct.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

lemma subsingleton_sndSub_testE (j : ℤ) : Subsingleton (sndSub (testE.X j).obj) := by
  by_cases h0 : j = 0
  · subst h0
    exact (sndSubProdEquiv ℤ PUnit).toEquiv.subsingleton
  · by_cases h1 : j = 1
    · subst h1
      exact (sndSubProdEquiv ℚ PUnit).toEquiv.subsingleton
    · by_cases h2 : j = 2
      · subst h2
        exact (sndSubProdEquiv QDivZ PUnit).toEquiv.subsingleton
      · have hX : testE.X j = objZero := by simp [testE, h0, h1, h2]
        rw [hX]
        exact (sndSubProdEquiv PUnit PUnit).toEquiv.subsingleton

lemma sndSub_testE_eq_zero (j : ℤ) (b : sndSub (testE.X j).obj) : b = 0 :=
  (subsingleton_sndSub_testE j).elim b 0

/-- For every `X : PairAb` and every `j ≠ 0`, `sndSub (X ⊗ testE.X j)` is zero! -/
lemma sndSub_tensor_testE_eq_zero (X : PairAb) {j : ℤ} (hj : j ≠ 0)
    (y : sndSub (X ⊗ testE.X j).obj) : y = 0 := by
  apply (eSndTensor X (testE.X j)).injective
  rw [map_zero]
  rcases eSndTensor X (testE.X j) y with ⟨t1, t2⟩
  apply Prod.ext
  · change t1 = 0
    induction t1 using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [sndSub_testE_eq_zero j b, TensorProduct.tmul_zero]
    | add u v hu hv => rw [hu, hv, add_zero]
  · change t2 = 0
    by_cases h1 : j = 1
    · subst h1
      let e := tCongr (AddEquiv.refl (sndSub X.obj)) (fstSubProdEquiv ℚ PUnit)
      have ht2 : t2 = e.symm (e t2) := (e.symm_apply_apply t2).symm
      rw [ht2, torsion_tensor_rat_eq_zero (sndSub_torsion X) (e t2), map_zero]
      rfl
    · by_cases h2 : j = 2
      · subst h2
        let e := tCongr (AddEquiv.refl (sndSub X.obj)) (fstSubProdEquiv QDivZ PUnit)
        have ht2 : t2 = e.symm (e t2) := (e.symm_apply_apply t2).symm
        rw [ht2, torsion_tensor_qDivZ_eq_zero (sndSub_torsion X) (e t2), map_zero]
        rfl
      · have : Subsingleton (fstSub (testE.X j).obj) := by
          have hX : testE.X j = objZero := by simp [testE, hj, h1, h2]
          rw [hX]
          exact (fstSubProdEquiv PUnit PUnit).toEquiv.subsingleton
        induction t2 using TensorProduct.induction_on with
        | zero => rfl
        | tmul a b =>
          have hb : b = 0 := Subsingleton.elim b 0
          rw [hb, TensorProduct.tmul_zero]
        | add u v hu hv => rw [hu, hv, add_zero]

/-- The pure-second-component object `(0, sndSub X)` of `X : PairAb`. -/
abbrev sndObj (X : PairAb) : PairAb :=
  ProdMod.ofTors (A := PUnit) (B := sndSub X.obj) (sndSub_torsion X)

def projSnd (X : PairAb) : X ⟶ sndObj X :=
  mkPairHom 0 (sndSubProdEquiv PUnit (sndSub X.obj)).symm.toAddMonoidHom

def inclSnd (X : PairAb) : sndObj X ⟶ X :=
  mkPairHom 0 (sndSubProdEquiv PUnit (sndSub X.obj)).toAddMonoidHom

@[simp] lemma fstMap_projSnd (X : PairAb) : fstMap (projSnd X).hom = 0 :=
  fstMap_mkPairHom _ _

@[simp] lemma sndMap_projSnd (X : PairAb) :
    sndMap (projSnd X).hom = (sndSubProdEquiv PUnit (sndSub X.obj)).symm.toAddMonoidHom :=
  sndMap_mkPairHom _ _

@[simp] lemma fstMap_inclSnd (X : PairAb) : fstMap (inclSnd X).hom = 0 :=
  fstMap_mkPairHom _ _

@[simp] lemma sndMap_inclSnd (X : PairAb) :
    sndMap (inclSnd X).hom = (sndSubProdEquiv PUnit (sndSub X.obj)).toAddMonoidHom :=
  sndMap_mkPairHom _ _

lemma inclSnd_comp_projSnd (X : PairAb) : inclSnd X ≫ projSnd X = 𝟙 (sndObj X) := by
  apply pairAb_hom_ext
  · apply AddMonoidHom.ext; intro x
    apply (fstSubProdEquiv PUnit _).injective; exact Subsingleton.elim _ _
  · apply AddMonoidHom.ext; intro y
    rw [pairAb_hom_comp, sndMap_comp, sndMap_inclSnd, sndMap_projSnd, pairAb_hom_id, sndMap_id]
    exact (sndSubProdEquiv PUnit (sndSub X.obj)).symm_apply_apply y

/-- The natural idempotent endomorphism `sndEndo X : X ⟶ X` projecting onto `sndSub X`. -/
def sndEndo (X : PairAb) : X ⟶ X := projSnd X ≫ inclSnd X

lemma sndEndo_naturality {X Y : PairAb} (f : X ⟶ Y) :
    sndEndo X ≫ f = f ≫ sndEndo Y := by
  apply pairAb_hom_ext
  · apply AddMonoidHom.ext; intro x; simp [sndEndo]
  · apply AddMonoidHom.ext; intro y
    dsimp only [sndEndo]
    rw [pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, sndMap_comp,
      sndMap_comp, sndMap_comp, sndMap_comp, sndMap_projSnd, sndMap_inclSnd, sndMap_projSnd,
      sndMap_inclSnd]
    rfl

/-- Functor `sndFunctor : PairAb ⥤ PairAb` sending `X ↦ (0, sndSub X)`. -/
def sndFunctor : PairAb ⥤ PairAb where
  obj := sndObj
  map {X Y} f := inclSnd X ≫ f ≫ projSnd Y
  map_id X := by simp [inclSnd_comp_projSnd]
  map_comp {X Y Z} f g := by
    apply pairAb_hom_ext
    · apply AddMonoidHom.ext; intro x
      apply (fstSubProdEquiv PUnit _).injective; exact Subsingleton.elim _ _
    · apply AddMonoidHom.ext; intro y
      rw [pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp,
        pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, sndMap_comp, sndMap_comp, sndMap_comp,
        sndMap_comp, sndMap_comp, sndMap_comp, sndMap_comp, sndMap_comp, sndMap_inclSnd,
        sndMap_projSnd, sndMap_inclSnd, sndMap_projSnd]
      rfl

instance : sndFunctor.PreservesZeroMorphisms where
  map_zero X Y := by change inclSnd X ≫ (0 : X ⟶ Y) ≫ projSnd Y = 0; simp

lemma projSnd_naturality {X Y : PairAb} (f : X ⟶ Y) :
    f ≫ projSnd Y = projSnd X ≫ sndFunctor.map f := by
  apply pairAb_hom_ext
  · apply AddMonoidHom.ext; intro x
    apply (fstSubProdEquiv PUnit _).injective; exact Subsingleton.elim _ _
  · apply AddMonoidHom.ext; intro y
    dsimp only [sndFunctor]
    rw [pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, sndMap_comp,
      sndMap_comp, sndMap_comp, sndMap_comp, sndMap_projSnd, sndMap_inclSnd, sndMap_projSnd]
    rfl

lemma inclSnd_naturality {X Y : PairAb} (f : X ⟶ Y) :
    sndFunctor.map f ≫ inclSnd Y = inclSnd X ≫ f := by
  apply pairAb_hom_ext
  · apply AddMonoidHom.ext; intro x; simp [sndFunctor]
  · apply AddMonoidHom.ext; intro y
    dsimp only [sndFunctor]
    rw [pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, pairAb_hom_comp, sndMap_comp,
      sndMap_comp, sndMap_comp, sndMap_comp, sndMap_inclSnd, sndMap_projSnd, sndMap_inclSnd]
    rfl

/-- Degreewise natural chain maps `projSndChain P : P ⟶ P_snd` and `inclSndChain P : P_snd ⟶ P`. -/
def projSndChain (P : CochainComplex PairAb ℤ) :
    P ⟶ (sndFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P where
  f i := projSnd (P.X i)
  comm' i j _ := (projSnd_naturality (P.d i j)).symm

def inclSndChain (P : CochainComplex PairAb ℤ) :
    (sndFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ P where
  f i := inclSnd (P.X i)
  comm' i j _ := (inclSnd_naturality (P.d i j)).symm

def sndEndoChain (P : CochainComplex PairAb ℤ) : P ⟶ P :=
  projSndChain P ≫ inclSndChain P

lemma sndEndoChain_naturality {P Q : CochainComplex PairAb ℤ} (f : P ⟶ Q) :
    sndEndoChain P ≫ f = f ≫ sndEndoChain Q :=
  HomologicalComplex.hom_ext _ _ fun i => sndEndo_naturality (f.f i)

lemma testE_X_zero : testE.X 0 = 𝟙_ PairAb := by simp [testE]

lemma testE_tensor_zero (X : PairAb) : X ⊗ testE.X 0 = X ⊗ 𝟙_ PairAb :=
  congrArg (fun Z => X ⊗ Z) testE_X_zero

lemma whiskerRight_eqToHom_right {X Y Z₁ Z₂ : PairAb} (f : X ⟶ Y) (h : Z₁ = Z₂) :
    (f ▷ Z₁) ≫ eqToHom (congrArg (fun Z => Y ⊗ Z) h) =
      eqToHom (congrArg (fun Z => X ⊗ Z) h) ≫ (f ▷ Z₂) := by
  subst h; simp

lemma whiskerRight_eqToHom_left {X Y Z₁ Z₂ : PairAb} (f : X ⟶ Y) (h : Z₁ = Z₂) :
    eqToHom (congrArg (fun Z => X ⊗ Z) h).symm ≫ (f ▷ Z₁) =
      (f ▷ Z₂) ≫ eqToHom (congrArg (fun Z => Y ⊗ Z) h).symm := by
  subst h; simp

/-- Degree-`j` component of `toSndChain P`. -/
noncomputable def toSndChainF (P : CochainComplex PairAb ℤ) (j : ℤ) :
    (P.tensorObj testE).X j ⟶ sndObj (P.X j) :=
  HomologicalComplex.mapBifunctorDesc fun i₁ i₂ h =>
    if h2 : i₂ = 0 then
      have h1 : i₁ = j := by change i₁ + i₂ = j at h; omega
      eqToHom (by rw [h1, h2]; exact testE_tensor_zero (P.X j)) ≫
        (ρ_ (P.X j)).hom ≫ projSnd (P.X j)
    else 0

/-- The retraction chain map `toSndChain P : P.tensorObj testE ⟶ P_snd`. -/
noncomputable def toSndChain (P : CochainComplex PairAb ℤ) :
    P.tensorObj testE ⟶ (sndFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P where
  f j := toSndChainF P j
  comm' j j' hjj' := by
    change toSndChainF P j ≫ (inclSnd (P.X j) ≫ P.d j j' ≫ projSnd (P.X j')) =
      (P.tensorObj testE).d j j' ≫ toSndChainF P j'
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ h
    have hsum : i₁ + i₂ = j := h
    have hjj : j + 1 = j' := hjj'
    dsimp only [toSndChainF]
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc,
      HomologicalComplex.mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
    have hd2 : HomologicalComplex.mapBifunctor.d₂ P testE (curriedTensor PairAb)
        (ComplexShape.up ℤ) i₁ i₂ j' ≫ toSndChainF P j' = 0 := by
      have hrel2 : (ComplexShape.up ℤ).Rel i₂ (i₂ + 1) := rfl
      have hsum2 : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) ⟨i₁, i₂ + 1⟩ = j' := by
        change i₁ + (i₂ + 1) = j'; omega
      dsimp only [toSndChainF]
      rw [HomologicalComplex.mapBifunctor.d₂_eq P testE (curriedTensor PairAb)
        (ComplexShape.up ℤ) i₁ hrel2 j' hsum2, Units.smul_def, Preadditive.zsmul_comp,
        Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
      by_cases hb : i₂ + 1 = 0
      · have hi2 : i₂ = -1 := by omega
        subst hi2
        have hEd : testE.d (-1) (-1 + 1) = 0 := by simp [testE]; rfl
        change ((ComplexShape.ε₂ _ _ _ _ : ℤˣ) : ℤ) • (((P.X i₁) ◁ testE.d (-1) (-1 + 1)) ≫ _) = 0
        rw [hEd, MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero]
      · simp [hb]
    change _ = _ + HomologicalComplex.mapBifunctor.d₂ P testE (curriedTensor PairAb)
      (ComplexShape.up ℤ) i₁ i₂ j' ≫ toSndChainF P j'
    rw [hd2, add_zero]
    have hrel1 : (ComplexShape.up ℤ).Rel i₁ (i₁ + 1) := rfl
    have hsum1 : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⟨i₁ + 1, i₂⟩ = j' := by
      change (i₁ + 1) + i₂ = j'; omega
    rw [HomologicalComplex.mapBifunctor.d₁_eq P testE (curriedTensor PairAb)
      (ComplexShape.up ℤ) hrel1 i₂ j' hsum1, Units.smul_def, Preadditive.zsmul_comp,
      Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
    by_cases h2 : i₂ = 0
    · subst h2
      have hi1 : i₁ = j := by omega
      subst i₁
      have hi1' : j' = j + 1 := by omega
      subst j'
      simp only [dite_true]
      have hε1 : ((ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) ⟨j, 0⟩ : ℤˣ) : ℤ) = 1 := rfl
      rw [hε1, one_smul]
      change eqToHom (testE_tensor_zero (P.X j)) ≫ (ρ_ (P.X j)).hom ≫ projSnd (P.X j) ≫
          sndFunctor.map (P.d j (j + 1)) =
        (P.d j (j + 1) ▷ testE.X 0) ≫ eqToHom (testE_tensor_zero (P.X (j + 1))) ≫
          (ρ_ (P.X (j + 1))).hom ≫ projSnd (P.X (j + 1))
      rw [← Category.assoc (P.d j (j + 1) ▷ testE.X 0),
        whiskerRight_eqToHom_right (P.d j (j + 1)) testE_X_zero, Category.assoc,
        MonoidalCategory.rightUnitor_naturality_assoc, projSnd_naturality]
      rfl
    · simp [h2]

/-- The section chain map `fromSndChain P : P_snd ⟶ P.tensorObj testE`. -/
noncomputable def fromSndChain (P : CochainComplex PairAb ℤ) :
    (sndFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ P.tensorObj testE where
  f j := inclSnd (P.X j) ≫ (ρ_ (P.X j)).inv ≫ eqToHom (testE_tensor_zero (P.X j)).symm ≫
    HomologicalComplex.ιTensorObj P testE j 0 j (add_zero j)
  comm' j j' hjj' := by
    have hjj : j + 1 = j' := hjj'
    subst hjj
    change (inclSnd (P.X j) ≫ (ρ_ (P.X j)).inv ≫ eqToHom (testE_tensor_zero (P.X j)).symm ≫
        HomologicalComplex.ιTensorObj P testE j 0 j (add_zero j)) ≫
        (P.tensorObj testE).d j (j + 1) =
      sndFunctor.map (P.d j (j + 1)) ≫ inclSnd (P.X (j + 1)) ≫ (ρ_ (P.X (j + 1))).inv ≫
        eqToHom (testE_tensor_zero (P.X (j + 1))).symm ≫
        HomologicalComplex.ιTensorObj P testE (j + 1) 0 (j + 1) (add_zero (j + 1))
    rw [Category.assoc, Category.assoc, Category.assoc,
      HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add]
    have hd2 : inclSnd (P.X j) ≫ (ρ_ (P.X j)).inv ≫ eqToHom (testE_tensor_zero (P.X j)).symm ≫
        HomologicalComplex.mapBifunctor.d₂ P testE (curriedTensor PairAb)
          (ComplexShape.up ℤ) j 0 (j + 1) = 0 := by
      have hrel2 : (ComplexShape.up ℤ).Rel (0 : ℤ) 1 := rfl
      have hsum2 : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) ⟨j, 1⟩ = j + 1 := rfl
      have hd2_eq : HomologicalComplex.mapBifunctor.d₂ P testE (curriedTensor PairAb)
          (ComplexShape.up ℤ) j 0 (j + 1) =
          (ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨j, 0⟩ •
            (((P.X j) ◁ testE.d 0 1) ≫
              HomologicalComplex.ιTensorObj P testE j 1 (j + 1) hsum2) :=
        HomologicalComplex.mapBifunctor.d₂_eq P testE (curriedTensor PairAb)
          (ComplexShape.up ℤ) j hrel2 (j + 1) hsum2
      rw [hd2_eq, Units.smul_def, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
        Preadditive.comp_zsmul]
      have hmap0 : ((inclSnd (P.X j) ≫ (ρ_ (P.X j)).inv) ≫
          eqToHom (testE_tensor_zero (P.X j)).symm) ≫ ((P.X j) ◁ testE.d 0 1) = 0 := by
        apply pairAb_hom_ext
        · apply AddMonoidHom.ext; intro x
          have hx : x = 0 := (fstSubProdEquiv PUnit _).injective (Subsingleton.elim _ _)
          simp [hx]
        · apply AddMonoidHom.ext; intro y
          exact sndSub_tensor_testE_eq_zero (P.X j) (by norm_num : (1 : ℤ) ≠ 0) _
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hmap0, zero_comp, smul_zero]
    rw [hd2, add_zero]
    have hrel1 : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
    have hsum1 : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⟨j + 1, 0⟩ = j + 1 := add_zero (j + 1)
    rw [HomologicalComplex.mapBifunctor.d₁_eq P testE (curriedTensor PairAb)
      (ComplexShape.up ℤ) hrel1 0 (j + 1) hsum1]
    have hε1 : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⟨j, 0⟩ = 1 := rfl
    rw [hε1, one_smul]
    change inclSnd (P.X j) ≫ (ρ_ (P.X j)).inv ≫ eqToHom (testE_tensor_zero (P.X j)).symm ≫
        ((P.d j (j + 1) ▷ testE.X 0) ≫ HomologicalComplex.ιTensorObj P testE (j + 1) 0 (j + 1) _) =
      sndFunctor.map (P.d j (j + 1)) ≫ inclSnd (P.X (j + 1)) ≫ (ρ_ (P.X (j + 1))).inv ≫
        eqToHom (testE_tensor_zero (P.X (j + 1))).symm ≫
        HomologicalComplex.ιTensorObj P testE (j + 1) 0 (j + 1) _
    rw [← Category.assoc (eqToHom _) (P.d j (j + 1) ▷ testE.X 0),
      whiskerRight_eqToHom_left (P.d j (j + 1)) testE_X_zero, Category.assoc,
      ← Category.assoc (ρ_ (P.X j)).inv, ← MonoidalCategory.rightUnitor_inv_naturality,
      Category.assoc, ← Category.assoc (inclSnd (P.X j)), ← inclSnd_naturality]
    exact Category.assoc (sndFunctor.map (P.d j (j + 1))) (inclSnd (P.X (j + 1))) _

lemma fromSndChain_comp_toSndChain (P : CochainComplex PairAb ℤ) :
    fromSndChain P ≫ toSndChain P = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun j => by
    change (inclSnd (P.X j) ≫ (ρ_ (P.X j)).inv ≫ eqToHom (testE_tensor_zero (P.X j)).symm ≫
        HomologicalComplex.ιTensorObj P testE j 0 j (add_zero j)) ≫
        HomologicalComplex.mapBifunctorDesc (fun i₁ i₂ h =>
          if h2 : i₂ = 0 then
            have h1 : i₁ = j := by change i₁ + i₂ = j at h; omega
            eqToHom (by rw [h1, h2]; exact testE_tensor_zero (P.X j)) ≫
              (ρ_ (P.X j)).hom ≫ projSnd (P.X j)
          else 0) =
      𝟙 (sndObj (P.X j))
    rw [Category.assoc, Category.assoc, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
    simp [inclSnd_comp_projSnd]

/-- The witness object `(0, ZMod 2)` in `PairAb` with no K-flat resolution. -/
abbrev objZ2 : PairAb :=
  ProdMod.ofTors (A := PUnit) (B := ZMod 2) fun b =>
    ⟨2, by norm_num, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

lemma not_isZero_objZ2 : ¬ IsZero objZ2 := by
  intro h
  rw [IsZero.iff_id_eq_zero] at h
  have h1 := congr_arg (fun m : objZ2 ⟶ objZ2 => (m.hom ⟨PUnit.unit, (1 : ZMod 2)⟩).snd) h
  have hne : (1 : ZMod 2) ≠ (0 : ZMod 2) := by decide
  exact hne h1

lemma sndEndo_objZ2 : sndEndo objZ2 = 𝟙 objZ2 := by
  apply pairAb_hom_ext
  · apply AddMonoidHom.ext; intro x
    apply (fstSubProdEquiv PUnit _).injective; exact Subsingleton.elim _ _
  · apply AddMonoidHom.ext; intro y
    dsimp only [sndEndo]
    rw [pairAb_hom_comp, sndMap_comp, sndMap_projSnd, sndMap_inclSnd, pairAb_hom_id, sndMap_id]
    rfl

lemma not_hasKFlatResolutions_pairAb : ¬ OMA.S_mo_415362.HasKFlatResolutions PairAb := by
  intro hRes
  let X : CochainComplex PairAb ℤ :=
    (HomologicalComplex.single PairAb (ComplexShape.up ℤ) 0).obj objZ2
  obtain ⟨P, f, hKFlat, hQuasi⟩ := hRes X
  have hAcyc : (P.tensorObj testE).Acyclic := hKFlat testE testE_acyclic
  have hZeroPE : IsZero ((P.tensorObj testE).homology 0) :=
    ((HomologicalComplex.acyclic_iff _).mp hAcyc 0).isZero_homology
  have hZeroPsnd :
      IsZero (((sndFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology 0) := by
    rw [IsZero.iff_id_eq_zero]
    have hcomp := congr_arg (fun g => HomologicalComplex.homologyMap g 0)
      (fromSndChain_comp_toSndChain P)
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hcomp
    rw [← hcomp, hZeroPE.eq_of_tgt (HomologicalComplex.homologyMap (fromSndChain P) 0) 0,
      zero_comp]
  have hEndoP : HomologicalComplex.homologyMap (sndEndoChain P) 0 = 0 := by
    change HomologicalComplex.homologyMap (projSndChain P ≫ inclSndChain P) 0 = 0
    rw [HomologicalComplex.homologyMap_comp,
      hZeroPsnd.eq_of_tgt (HomologicalComplex.homologyMap (projSndChain P) 0) 0, zero_comp]
  have hnat := congr_arg (fun g => HomologicalComplex.homologyMap g 0) (sndEndoChain_naturality f)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, hEndoP,
    zero_comp] at hnat
  have : QuasiIsoAt f 0 := hQuasi.quasiIsoAt 0
  have : IsIso (HomologicalComplex.homologyMap f 0) :=
    (quasiIsoAt_iff_isIso_homologyMap f 0).mp inferInstance
  have hEndoX : HomologicalComplex.homologyMap (sndEndoChain X) 0 = 0 :=
    (cancel_epi (HomologicalComplex.homologyMap f 0)).mp (by simpa using hnat.symm)
  have hXid : sndEndoChain X = 𝟙 X :=
    HomologicalComplex.hom_ext _ _ fun i => by
      by_cases hi : i = 0
      · subst hi
        exact sndEndo_objZ2
      · apply IsZero.eq_of_src
        exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  rw [hXid, HomologicalComplex.homologyMap_id] at hEndoX
  have hZeroHX : IsZero (X.homology 0) := (IsZero.iff_id_eq_zero _).mpr hEndoX
  have e : X.homology 0 ≅ objZ2 :=
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 objZ2
  exact not_isZero_objZ2 (e.isZero_iff.mp hZeroHX)

end MO415362Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415362.main) := by
  intro h
  exact MO415362Proof.not_hasKFlatResolutions_pairAb (h MO415362Proof.PairAb)
