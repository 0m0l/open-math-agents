import OMAStatements.S_mo_161679
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Disproof of MO 161679: `S_w` is NOT Gorenstein for `G = PGL_5`

For `n = 5`, `w5 = (-6, -2, 2, 6, 10)` is the minimal-length representative of `W ρ W`
(`ℓ(w5) = 10`), and at the codimension-4 `T`-fixed point `y5 = (-2, 2, -1, 6, 5)` (`ℓ(y5) = 6`),
the opposite-cell affine chart `S_{w5} ∩ Ω_{y5}` is isomorphic to the affine cone over the
Segre embedding `ℙ¹ × ℙ² ↪ ℙ⁵`:
`R6 = ℂ[b, e, f, a, c, d] / (bc - ae, bd - af, ed - fc)`.
Modulo the 4-element regular sequence `(b, a - e, c - f, d)`, the local ring `𝒪_{S_{w5}, y5}`
reduces to the 3-dimensional Artinian ring `B4Ring = ℂ[a, c] / (a², ac, c²)`, whose 2-dimensional
socle forces `Ext^j(ℂ, 𝒪_{S_{w5}, y5}) ≠ 0` for all `j ≥ 5`, hence infinite self-injective
dimension.
-/

namespace OMA.Mo161679Disproof

open OMA.S_mo_161679
open scoped BigOperators Classical

open CategoryTheory Abelian Pointwise

/-- The 3-dimensional Artinian ring `ℂ[a, c] / (a², ac, c²)`, represented explicitly on
`ℂ × ℂ × ℂ` as `(λ, μ, ν) ↦ λ + μ a + ν c`. -/
structure B4Ring where
  c0 : ℂ
  ca : ℂ
  cc : ℂ

namespace B4Ring

lemma ext {x y : B4Ring} (h0 : x.c0 = y.c0) (ha : x.ca = y.ca) (hc : x.cc = y.cc) :
    x = y := by cases x; cases y; congr

instance : Zero B4Ring := ⟨⟨0, 0, 0⟩⟩
instance : One B4Ring := ⟨⟨1, 0, 0⟩⟩
instance : Add B4Ring := ⟨fun x y => ⟨x.c0 + y.c0, x.ca + y.ca, x.cc + y.cc⟩⟩
instance : Neg B4Ring := ⟨fun x => ⟨-x.c0, -x.ca, -x.cc⟩⟩
instance : Sub B4Ring := ⟨fun x y => ⟨x.c0 - y.c0, x.ca - y.ca, x.cc - y.cc⟩⟩
instance : Mul B4Ring :=
  ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.ca + x.ca * y.c0, x.c0 * y.cc + x.cc * y.c0⟩⟩
instance : SMul ℂ B4Ring := ⟨fun r x => ⟨r * x.c0, r * x.ca, r * x.cc⟩⟩

@[simp] lemma zero_c0 : (0 : B4Ring).c0 = 0 := rfl
@[simp] lemma zero_ca : (0 : B4Ring).ca = 0 := rfl
@[simp] lemma zero_cc : (0 : B4Ring).cc = 0 := rfl
@[simp] lemma one_c0 : (1 : B4Ring).c0 = 1 := rfl
@[simp] lemma one_ca : (1 : B4Ring).ca = 0 := rfl
@[simp] lemma one_cc : (1 : B4Ring).cc = 0 := rfl
@[simp] lemma add_c0 (x y : B4Ring) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_ca (x y : B4Ring) : (x + y).ca = x.ca + y.ca := rfl
@[simp] lemma add_cc (x y : B4Ring) : (x + y).cc = x.cc + y.cc := rfl
@[simp] lemma neg_c0 (x : B4Ring) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_ca (x : B4Ring) : (-x).ca = -x.ca := rfl
@[simp] lemma neg_cc (x : B4Ring) : (-x).cc = -x.cc := rfl
@[simp] lemma sub_c0 (x y : B4Ring) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_ca (x y : B4Ring) : (x - y).ca = x.ca - y.ca := rfl
@[simp] lemma sub_cc (x y : B4Ring) : (x - y).cc = x.cc - y.cc := rfl
@[simp] lemma mul_c0 (x y : B4Ring) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_ca (x y : B4Ring) : (x * y).ca = x.c0 * y.ca + x.ca * y.c0 := rfl
@[simp] lemma mul_cc (x y : B4Ring) : (x * y).cc = x.c0 * y.cc + x.cc * y.c0 := rfl
@[simp] lemma smul_c0 (r : ℂ) (x : B4Ring) : (r • x).c0 = r * x.c0 := rfl
@[simp] lemma smul_ca (r : ℂ) (x : B4Ring) : (r • x).ca = r * x.ca := rfl
@[simp] lemma smul_cc (r : ℂ) (x : B4Ring) : (r • x).cc = r * x.cc := rfl

instance : CommRing B4Ring where
  add_assoc a b c := by apply B4Ring.ext <;> simp <;> ring
  zero_add a := by apply B4Ring.ext <;> simp
  add_zero a := by apply B4Ring.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply B4Ring.ext <;> simp
  add_comm a b := by apply B4Ring.ext <;> simp <;> ring
  mul_assoc a b c := by apply B4Ring.ext <;> simp <;> ring
  one_mul a := by apply B4Ring.ext <;> simp
  mul_one a := by apply B4Ring.ext <;> simp
  left_distrib a b c := by apply B4Ring.ext <;> simp <;> ring
  right_distrib a b c := by apply B4Ring.ext <;> simp <;> ring
  zero_mul a := by apply B4Ring.ext <;> simp
  mul_zero a := by apply B4Ring.ext <;> simp
  mul_comm a b := by apply B4Ring.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply B4Ring.ext <;> simp <;> ring

def toℂ : B4Ring →+* ℂ where
  toFun x := x.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ofℂ : ℂ →+* B4Ring where
  toFun r := ⟨r, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by apply B4Ring.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply B4Ring.ext <;> simp

instance : Algebra ℂ B4Ring where
  algebraMap := ofℂ
  smul := (· • ·)
  smul_def' r x := by apply B4Ring.ext <;> simp [ofℂ]
  commutes' _ _ := mul_comm _ _

@[simp] lemma algebraMap_c0 (r : ℂ) : (algebraMap ℂ B4Ring r).c0 = r := rfl
@[simp] lemma algebraMap_ca (r : ℂ) : (algebraMap ℂ B4Ring r).ca = 0 := rfl
@[simp] lemma algebraMap_cc (r : ℂ) : (algebraMap ℂ B4Ring r).cc = 0 := rfl

lemma isUnit_of_c0_ne_zero {x : B4Ring} (hx : x.c0 ≠ 0) : IsUnit x := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨x.c0⁻¹, -(x.c0⁻¹ * x.c0⁻¹ * x.ca),
    -(x.c0⁻¹ * x.c0⁻¹ * x.cc)⟩, ?_⟩
  apply B4Ring.ext <;> simp <;> field_simp [hx] <;> ring

end B4Ring

section HomologicalEngine

variable {A : Type} [CommRing A]

/-- Ext in the first variable splits across binary products of `A`-modules. -/
noncomputable def extProdEquiv (X₁ X₂ Y : ModuleCat.{0} A) (n : ℕ) :
    Ext (ModuleCat.of A (X₁ × X₂)) Y n ≃ₗ[A] Ext X₁ Y n × Ext X₂ Y n :=
  let inl : X₁ ⟶ ModuleCat.of A (X₁ × X₂) := ModuleCat.ofHom (LinearMap.inl A X₁ X₂)
  let inr : X₂ ⟶ ModuleCat.of A (X₁ × X₂) := ModuleCat.ofHom (LinearMap.inr A X₁ X₂)
  let fst : ModuleCat.of A (X₁ × X₂) ⟶ X₁ := ModuleCat.ofHom (LinearMap.fst A X₁ X₂)
  let snd : ModuleCat.of A (X₁ × X₂) ⟶ X₂ := ModuleCat.ofHom (LinearMap.snd A X₁ X₂)
  { toFun := fun e => ((Ext.mk₀ inl).comp e (zero_add n), (Ext.mk₀ inr).comp e (zero_add n))
    map_add' := fun e₁ e₂ => by simp
    map_smul' := fun r e => by simp
    invFun := fun p => (Ext.mk₀ fst).comp p.1 (zero_add n) + (Ext.mk₀ snd).comp p.2 (zero_add n)
    left_inv := fun e => by
      have h1 : fst ≫ inl + snd ≫ inr = 𝟙 (ModuleCat.of A (X₁ × X₂)) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨x, y⟩
        ext <;> simp [fst, snd, inl, inr]
      calc
        (Ext.mk₀ fst).comp ((Ext.mk₀ inl).comp e (zero_add n)) (zero_add n) +
          (Ext.mk₀ snd).comp ((Ext.mk₀ inr).comp e (zero_add n)) (zero_add n)
            = (Ext.mk₀ (fst ≫ inl)).comp e (zero_add n) +
              (Ext.mk₀ (snd ≫ inr)).comp e (zero_add n) := by
                rw [← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero,
                  Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
        _ = (Ext.mk₀ (fst ≫ inl + snd ≫ inr)).comp e (zero_add n) := by
              rw [Ext.mk₀_add, Ext.add_comp]
        _ = e := by rw [h1, Ext.mk₀_id_comp]
    right_inv := fun ⟨e₁, e₂⟩ => by
      have h11 : inl ≫ fst = 𝟙 X₁ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
      have h12 : inl ≫ snd = 0 := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
      have h21 : inr ≫ fst = 0 := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
      have h22 : inr ≫ snd = 𝟙 X₂ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
      ext
      · simp only [Ext.comp_add, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
          h11, h12, Ext.mk₀_id_comp, Ext.mk₀_zero, Ext.zero_comp, add_zero]
      · simp only [Ext.comp_add, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
          h21, h22, Ext.mk₀_id_comp, Ext.mk₀_zero, Ext.zero_comp, zero_add] }

/-- Contravariant `Ext` step along `0 → M --x--> M → M/xM → 0` for a regular element `x` on `M`. -/
lemma ext_contra_regular_step (M : ModuleCat.{0} A) (x : A) (hx : IsSMulRegular M x)
    (r : ℕ) (hvan : ∀ j : ℕ, j ≠ r → ∀ e : Ext M (ModuleCat.of A A) j, e = 0)
    (heq : Ext M (ModuleCat.of A A) r ≃ₗ[A] M) :
    (∀ j : ℕ, j ≠ r + 1 →
      ∀ e : Ext (M.smulShortComplex x).X₃ (ModuleCat.of A A) j, e = 0) ∧
    Nonempty (Ext (M.smulShortComplex x).X₃ (ModuleCat.of A A) (r + 1)
      ≃ₗ[A] (M ⧸ (x • (⊤ : Submodule A M)))) := by
  have hS : (M.smulShortComplex x).ShortExact := hx.smulShortComplex_shortExact
  let AA := ModuleCat.of A A
  constructor
  · intro j hj e
    by_cases hjr : j = r
    · subst hjr
      have hpre : (Ext.mk₀ (M.smulShortComplex x).f).comp
          ((Ext.mk₀ (M.smulShortComplex x).g).comp e (zero_add j)) (zero_add j) = 0 := by
        rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, (M.smulShortComplex x).zero,
          Ext.mk₀_zero, Ext.zero_comp]
      have hsmul : x • ((Ext.mk₀ (M.smulShortComplex x).g).comp e (zero_add j)) = 0 := by
        let eg : Ext M AA j := (Ext.mk₀ (M.smulShortComplex x).g).comp e (zero_add j)
        change (Ext.mk₀ (x • 𝟙 M)).comp eg (zero_add j) = 0 at hpre
        rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp] at hpre
        exact hpre
      have hzero_g : (Ext.mk₀ (M.smulShortComplex x).g).comp e (zero_add j) = 0 := by
        let eg : Ext M AA j := (Ext.mk₀ (M.smulShortComplex x).g).comp e (zero_add j)
        change eg = 0
        apply heq.injective
        rw [map_zero]
        have h1 : x • heq eg = 0 := by
          rw [← map_smul, show x • eg = 0 from hsmul, map_zero]
        exact hx (h1.trans (smul_zero x).symm)
      cases j with
      | zero =>
        exact Ext.precomp_mk₀_injective_of_epi AA (M.smulShortComplex x).g (by simpa using hzero_g)
      | succ k =>
        obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hS AA e hzero_g
          (by omega : 1 + k = k + 1)
        have hu0 : u = 0 := hvan k (by omega) u
        rw [← hu, hu0, Ext.comp_zero]
    · have hzero_g : (Ext.mk₀ (M.smulShortComplex x).g).comp e (zero_add j) = 0 := hvan j hjr _
      cases j with
      | zero =>
        exact Ext.precomp_mk₀_injective_of_epi AA (M.smulShortComplex x).g (by simpa using hzero_g)
      | succ k =>
        obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hS AA e hzero_g
          (by omega : 1 + k = k + 1)
        have hu0 : u = 0 := hvan k (by omega) u
        rw [← hu, hu0, Ext.comp_zero]
  · let δ : Ext M AA r →ₗ[A] Ext (M.smulShortComplex x).X₃ AA (r + 1) :=
      Ext.precompOfLinear hS.extClass A AA (by omega : 1 + r = r + 1)
    have hδ_surj : Function.Surjective δ := by
      intro e
      exact Ext.contravariant_sequence_exact₃ hS AA e (hvan (r + 1) (by omega) _) (by omega)
    have hker : LinearMap.ker (δ.comp heq.symm.toLinearMap) = x • (⊤ : Submodule A M) := by
      ext m
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      constructor
      · intro hm
        obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ hS AA (heq.symm m)
          (by omega : 1 + r = r + 1) hm
        let uM : Ext M AA r := u
        refine ⟨heq uM, ?_⟩
        change (Ext.mk₀ (x • 𝟙 M)).comp uM (zero_add r) = heq.symm m at hu
        rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp] at hu
        rw [← map_smul, hu, LinearEquiv.apply_symm_apply]
      · rintro ⟨m', rfl⟩
        let em' : Ext (M.smulShortComplex x).X₂ AA r := heq.symm m'
        have hcomp : δ (heq.symm (x • m')) =
            hS.extClass.comp ((Ext.mk₀ (M.smulShortComplex x).f).comp em' (zero_add r))
              (by omega : 1 + r = r + 1) := by
          change hS.extClass.comp (heq.symm (x • m')) (by omega) =
            hS.extClass.comp ((Ext.mk₀ (x • 𝟙 M)).comp (heq.symm m') (zero_add r)) (by omega)
          rw [map_smul, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
        rw [hcomp, ShortComplex.ShortExact.extClass_comp_assoc]
    have hsurj : Function.Surjective (δ.comp heq.symm.toLinearMap) :=
      hδ_surj.comp heq.symm.surjective
    let eQ := (δ.comp heq.symm.toLinearMap).quotKerEquivOfSurjective hsurj
    exact ⟨eQ.symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩

/-- Covariant `Ext` step along `0 → M --x--> M → M/xM → 0` when `x` annihilates `K`. -/
lemma ext_cov_ann_surj (K M : ModuleCat.{0} A) (x : A) (hx : IsSMulRegular M x)
    (hann : ∀ v : K, x • v = 0) (j : ℕ) :
    Function.Surjective (Ext.postcompOfLinear (hx.smulShortComplex_shortExact).extClass A K
      (rfl : j + 1 = j + 1)) := by
  have hS : (M.smulShortComplex x).ShortExact := hx.smulShortComplex_shortExact
  intro e
  have hzero : e.comp (Ext.mk₀ (M.smulShortComplex x).f) (add_zero (j + 1)) = 0 := by
    have hK : x • 𝟙 K = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; exact hann v
    let eM : Ext K M (j + 1) := e
    change eM.comp (Ext.mk₀ (x • 𝟙 M)) (add_zero (j + 1)) = 0
    rw [Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]
    have h1 : x • eM = (Ext.mk₀ (x • 𝟙 K)).comp eM (zero_add (j + 1)) := by
      rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
    rw [h1, hK, Ext.mk₀_zero, Ext.zero_comp]
  exact Ext.covariant_sequence_exact₁ K hS e hzero rfl

noncomputable def ext_cov_ann_equiv (K M : ModuleCat.{0} A) (x : A) (hx : IsSMulRegular M x)
    (hann : ∀ v : K, x • v = 0) (j : ℕ) (hvan : ∀ e : Ext K M j, e = 0) :
    Ext K (M.smulShortComplex x).X₃ j ≃ₗ[A] Ext K M (j + 1) :=
  let hS : (M.smulShortComplex x).ShortExact := hx.smulShortComplex_shortExact
  let δ : Ext K (M.smulShortComplex x).X₃ j →ₗ[A] Ext K M (j + 1) :=
    Ext.postcompOfLinear hS.extClass A K (rfl : j + 1 = j + 1)
  LinearEquiv.ofBijective δ ⟨by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro e he
    change e.comp hS.extClass (rfl : j + 1 = j + 1) = 0 at he
    obtain ⟨u, hu⟩ := Ext.covariant_sequence_exact₃ K hS e rfl he
    have hu0 : u = 0 := hvan u
    rw [← hu, hu0, Ext.zero_comp],
    ext_cov_ann_surj K M x hx hann j⟩

/-- Master homological non-Gorenstein criterion. -/
theorem not_hasInjectiveDimensionLE_of_regSeq4
    [Algebra ℂ A]
    (x₁ x₂ x₃ x₄ : A)
    (I₁ I₂ I₃ I₄ : Ideal A)
    (hI₁ : I₁ = Ideal.span {x₁})
    (hI₂ : I₂ = I₁ ⊔ Ideal.span {x₂})
    (hI₃ : I₃ = I₂ ⊔ Ideal.span {x₃})
    (hI₄ : I₄ = I₃ ⊔ Ideal.span {x₄})
    (hreg₁ : IsSMulRegular A x₁)
    (hreg₂ : IsSMulRegular (A ⧸ I₁) x₂)
    (hreg₃ : IsSMulRegular (A ⧸ I₂) x₃)
    (hreg₄ : IsSMulRegular (A ⧸ I₃) x₄)
    (eB4 : (A ⧸ I₄) ≃ₐ[ℂ] B4Ring) :
    ∀ d : ℕ, ¬ HasInjectiveDimensionLE (ModuleCat.of A A) d := by
  let M₀ : ModuleCat.{0} A := ModuleCat.of A A
  let M₁ : ModuleCat.{0} A := (M₀.smulShortComplex x₁).X₃
  let M₂ : ModuleCat.{0} A := (M₁.smulShortComplex x₂).X₃
  let M₃ : ModuleCat.{0} A := (M₂.smulShortComplex x₃).X₃
  let M₄ : ModuleCat.{0} A := (M₃.smulShortComplex x₄).X₃
  have quotStep : ∀ (J : Ideal A) (x : A),
      Nonempty (((A ⧸ J) ⧸ (x • (⊤ : Submodule A (A ⧸ J)))) ≃ₗ[A] (A ⧸ (J ⊔ Ideal.span {x}))) := by
    intro J x
    let f : (A ⧸ J) →ₗ[A] (A ⧸ (J ⊔ Ideal.span {x})) :=
      Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {x})
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨Ideal.Quotient.mk J a, rfl⟩
    have hker : LinearMap.ker f = x • (⊤ : Submodule A (A ⧸ J)) := by
      ext q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
        true_and]
      change Ideal.Quotient.mk (J ⊔ Ideal.span {x}) a = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
      constructor
      · rintro ⟨j, hj, y, hy, rfl⟩
        rw [Ideal.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        refine ⟨Ideal.Quotient.mk J c, ?_⟩
        change Ideal.Quotient.mk J x * Ideal.Quotient.mk J c = Ideal.Quotient.mk J (j + x * c)
        rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
      · rintro ⟨q', hq'⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q'
        have hq'' : Ideal.Quotient.mk J x * Ideal.Quotient.mk J c = Ideal.Quotient.mk J a := hq'
        have hsub : Ideal.Quotient.mk J (a - x * c) = 0 := by
          rw [map_sub, map_mul, hq'', sub_self]
        rw [Ideal.Quotient.eq_zero_iff_mem] at hsub
        exact ⟨a - x * c, hsub, x * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, by ring⟩
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)⟩
  have eM₁ : M₁ ≃ₗ[A] (A ⧸ I₁) := by
    have hsmul : x₁ • (⊤ : Submodule A A) = I₁ := by
      rw [hI₁]; ext a
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        Ideal.mem_span_singleton, smul_eq_mul]
      exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
    exact Submodule.quotEquivOfEq _ _ hsmul
  have regM₁ : IsSMulRegular M₁ x₂ := by
    intro u v huv
    apply eM₁.injective
    apply hreg₂
    simpa only [← map_smul] using congrArg eM₁ huv
  obtain ⟨eQ₂⟩ := quotStep I₁ x₂
  have eM₂ : M₂ ≃ₗ[A] (A ⧸ I₂) := by
    let s1 : M₂ ≃ₗ[A] ((A ⧸ I₁) ⧸ (x₂ • (⊤ : Submodule A (A ⧸ I₁)))) :=
      Submodule.Quotient.equiv _ _ eM₁ (by
        ext y; simp [Submodule.mem_smul_pointwise_iff_exists])
    exact s1.trans (eQ₂.trans (Submodule.quotEquivOfEq _ _ hI₂.symm))
  have regM₂ : IsSMulRegular M₂ x₃ := by
    intro u v huv
    apply eM₂.injective
    apply hreg₃
    simpa only [← map_smul] using congrArg eM₂ huv
  obtain ⟨eQ₃⟩ := quotStep I₂ x₃
  have eM₃ : M₃ ≃ₗ[A] (A ⧸ I₃) := by
    let s2 : M₃ ≃ₗ[A] ((A ⧸ I₂) ⧸ (x₃ • (⊤ : Submodule A (A ⧸ I₂)))) :=
      Submodule.Quotient.equiv _ _ eM₂ (by
        ext y; simp [Submodule.mem_smul_pointwise_iff_exists])
    exact s2.trans (eQ₃.trans (Submodule.quotEquivOfEq _ _ hI₃.symm))
  have regM₃ : IsSMulRegular M₃ x₄ := by
    intro u v huv
    apply eM₃.injective
    apply hreg₄
    simpa only [← map_smul] using congrArg eM₃ huv
  obtain ⟨eQ₄⟩ := quotStep I₃ x₄
  have eM₄ : M₄ ≃ₗ[A] (A ⧸ I₄) := by
    let s3 : M₄ ≃ₗ[A] ((A ⧸ I₃) ⧸ (x₄ • (⊤ : Submodule A (A ⧸ I₃)))) :=
      Submodule.Quotient.equiv _ _ eM₃ (by
        ext y; simp [Submodule.mem_smul_pointwise_iff_exists])
    exact s3.trans (eQ₄.trans (Submodule.quotEquivOfEq _ _ hI₄.symm))
  -- Step 1: Compute Ext^j(M₄, A)
  have h0_van : ∀ j : ℕ, j ≠ 0 → ∀ e : Ext M₀ M₀ j, e = 0 := by
    intro j hj e
    cases j with
    | zero => exact (hj rfl).elim
    | succ k => exact Ext.eq_zero_of_projective e
  let e0 : Ext M₀ M₀ 0 ≃ₗ[A] M₀ :=
    (Ext.linearEquiv₀ (R := A)).trans
      { toFun := fun f => f.hom 1
        map_add' := fun f g => rfl
        map_smul' := fun r f => rfl
        invFun := fun a => ModuleCat.ofHom (LinearMap.lsmul A A a)
        left_inv := fun f => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; dsimp
          rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        right_inv := fun a => mul_one a }
  obtain ⟨h1_van, ⟨e1⟩⟩ := ext_contra_regular_step M₀ x₁ hreg₁ 0 h0_van e0
  obtain ⟨h2_van, ⟨e2⟩⟩ := ext_contra_regular_step M₁ x₂ regM₁ 1 h1_van e1
  obtain ⟨h3_van, ⟨e3⟩⟩ := ext_contra_regular_step M₂ x₃ regM₂ 2 h2_van e2
  obtain ⟨h4_van, ⟨e4⟩⟩ := ext_contra_regular_step M₃ x₄ regM₃ 3 h3_van e3
  -- Step 2: Residue field A-module K
  let πB4 : A →+* B4Ring := eB4.toRingHom.comp (Ideal.Quotient.mk I₄)
  let πK : A →+* ℂ := B4Ring.toℂ.comp πB4
  letI modK : Module A ℂ := Module.compHom ℂ πK
  let K : ModuleCat.{0} A := ModuleCat.of A ℂ
  have hI₄_ann : ∀ x ∈ I₄, πB4 x = 0 := by
    intro x hx
    simp [πB4, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have hann₁ : ∀ v : K, x₁ • v = 0 := by
    intro v
    have hx : x₁ ∈ I₄ := by
      rw [hI₄, hI₃, hI₂, hI₁]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span rfl)))
    change πK x₁ * v = 0
    simp [πK, hI₄_ann x₁ hx]
  have hann₂ : ∀ v : K, x₂ • v = 0 := by
    intro v
    have hx : x₂ ∈ I₄ := by
      rw [hI₄, hI₃, hI₂]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    change πK x₂ * v = 0
    simp [πK, hI₄_ann x₂ hx]
  have hann₃ : ∀ v : K, x₃ • v = 0 := by
    intro v
    have hx : x₃ ∈ I₄ := by
      rw [hI₄, hI₃]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl))
    change πK x₃ * v = 0
    simp [πK, hI₄_ann x₃ hx]
  have hann₄ : ∀ v : K, x₄ • v = 0 := by
    intro v
    have hx : x₄ ∈ I₄ := by
      rw [hI₄]
      exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    change πK x₄ * v = 0
    simp [πK, hI₄_ann x₄ hx]
  have hom_zero : ∀ (M : ModuleCat.{0} A) (x : A), IsSMulRegular M x →
      (∀ v : K, x • v = 0) → ∀ e : Ext K M 0, e = 0 := by
    intro M x hreg ha e
    apply (Ext.linearEquiv₀ (R := A)).injective
    rw [map_zero]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    apply hreg
    change x • (Ext.linearEquiv₀ (R := A) e).hom v = x • (0 : M)
    rw [smul_zero, ← map_smul, ha v, map_zero]
  have hK0_0 := hom_zero M₀ x₁ hreg₁ hann₁
  have hK1_0 := hom_zero M₁ x₂ regM₁ hann₂
  have hK2_0 := hom_zero M₂ x₃ regM₂ hann₃
  have hK3_0 := hom_zero M₃ x₄ regM₃ hann₄
  have cov_van : ∀ (M : ModuleCat.{0} A) (x : A) (hx : IsSMulRegular M x)
      (ha : ∀ v : K, x • v = 0) (j : ℕ),
      (∀ e : Ext K (M.smulShortComplex x).X₃ j, e = 0) →
      ∀ e : Ext K M (j + 1), e = 0 := by
    intro M x hx ha j h0 e
    obtain ⟨u, hu⟩ := ext_cov_ann_surj K M x hx ha j e
    rw [← hu, h0 u]
    exact map_zero _
  have hK0_1 := cov_van M₀ x₁ hreg₁ hann₁ 0 hK1_0
  have hK1_1 := cov_van M₁ x₂ regM₁ hann₂ 0 hK2_0
  have hK2_1 := cov_van M₂ x₃ regM₂ hann₃ 0 hK3_0
  have hK0_2 := cov_van M₀ x₁ hreg₁ hann₁ 1 hK1_1
  have hK1_2 := cov_van M₁ x₂ regM₁ hann₂ 1 hK2_1
  have hK0_3 := cov_van M₀ x₁ hreg₁ hann₁ 2 hK1_2
  let eK4 : Ext K M₄ 0 ≃ₗ[A] Ext K M₀ 4 :=
    (ext_cov_ann_equiv K M₃ x₄ regM₃ hann₄ 0 hK3_0).trans
      ((ext_cov_ann_equiv K M₂ x₃ regM₂ hann₃ 1 hK2_1).trans
        ((ext_cov_ann_equiv K M₁ x₂ regM₁ hann₂ 2 hK1_2).trans
          (ext_cov_ann_equiv K M₀ x₁ hreg₁ hann₁ 3 hK0_3)))
  -- Step 4: Short exact sequence 0 → K × K → M₄ → K → 0
  letI modB4 : Module A B4Ring := Module.compHom B4Ring πB4
  let eM4B4 : M₄ ≃ₗ[A] B4Ring :=
    { toFun := fun m => eB4 (eM₄ m)
      invFun := fun b => eM₄.symm (eB4.symm b)
      left_inv := fun m => by simp
      right_inv := fun b => by simp
      map_add' := fun x y => by simp
      map_smul' := fun a m => by
        change eB4 (eM₄ (a • m)) = πB4 a * eB4 (eM₄ m)
        rw [map_smul, Algebra.smul_def, map_mul]
        rfl }
  let ι : (K × K) →ₗ[A] M₄ :=
    { toFun := fun p => eM4B4.symm ⟨0, p.1, p.2⟩
      map_add' := fun p q => by
        rw [← map_add]; congr 1; apply B4Ring.ext <;> simp
      map_smul' := fun a p => by
        rw [← map_smul]; congr 1
        change (⟨0, πK a * p.1, πK a * p.2⟩ : B4Ring) = πB4 a * ⟨0, p.1, p.2⟩
        apply B4Ring.ext <;> simp [πK, B4Ring.toℂ] }
  let ρ : M₄ →ₗ[A] K :=
    { toFun := fun m => (eM4B4 m).c0
      map_add' := fun x y => by simp
      map_smul' := fun a m => by
        change (eM4B4 (a • m)).c0 = πK a * (eM4B4 m).c0
        rw [map_smul]; rfl }
  have hι_inj : Function.Injective ι := by
    intro p q h
    have h' : (⟨0, p.1, p.2⟩ : B4Ring) = ⟨0, q.1, q.2⟩ := eM4B4.symm.injective h
    ext
    · exact congrArg B4Ring.ca h'
    · exact congrArg B4Ring.cc h'
  have hρ_surj : Function.Surjective ρ := by
    intro c
    exact ⟨eM4B4.symm ⟨c, 0, 0⟩, by simp [ρ]⟩
  have hexact : Function.Exact ι ρ := by
    intro m
    simp only [Set.mem_range, LinearMap.mem_ker, ι, ρ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hm
      refine ⟨⟨(eM4B4 m).ca, (eM4B4 m).cc⟩, ?_⟩
      apply eM4B4.injective
      simp only [LinearEquiv.apply_symm_apply]
      apply B4Ring.ext <;> simp [hm]
    · rintro ⟨p, rfl⟩
      simp
  let SK : ShortComplex (ModuleCat.{0} A) :=
    ModuleCat.shortComplexOfCompEqZero ι ρ hexact.linearMap_comp_eq_zero
  have hSK : SK.ShortExact := ModuleCat.shortComplex_shortExact SK hexact hι_inj hρ_surj
  -- Step 5: Compute ℂ-dimensions at degree 4
  letI : Module ℂ (Ext M₄ M₀ 4) := Module.compHom _ (algebraMap ℂ A)
  letI : Module ℂ (Ext K M₀ 4) := Module.compHom _ (algebraMap ℂ A)
  letI : Module ℂ (Ext (ModuleCat.of A (K × K)) M₀ 4) := Module.compHom _ (algebraMap ℂ A)
  letI : Module ℂ (Ext K M₄ 0) := Module.compHom _ (algebraMap ℂ A)
  letI : Module ℂ (K ⟶ M₄) := Module.compHom _ (algebraMap ℂ A)
  letI : Module ℂ M₄ := Module.compHom _ (algebraMap ℂ A)
  have toℂEquiv : ∀ {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module A Q]
      [Module ℂ P] [Module ℂ Q]
      (_ : ∀ (c : ℂ) (p : P), c • p = (algebraMap ℂ A c) • p)
      (_ : ∀ (c : ℂ) (q : Q), c • q = (algebraMap ℂ A c) • q),
      (P ≃ₗ[A] Q) → (P ≃ₗ[ℂ] Q) := fun hP hQ f =>
    { toAddEquiv := f.toAddEquiv
      map_smul' := fun c p => by simp [hP, hQ] }
  have hB4_smul : ∀ (c : ℂ) (b : B4Ring), (algebraMap ℂ A c) • b = c • b := by
    intro c b
    change πB4 (algebraMap ℂ A c) * b = c • b
    have h1 : πB4 (algebraMap ℂ A c) = algebraMap ℂ B4Ring c := by
      change eB4 (Ideal.Quotient.mk I₄ (algebraMap ℂ A c)) = algebraMap ℂ B4Ring c
      have : Ideal.Quotient.mk I₄ (algebraMap ℂ A c) = algebraMap ℂ (A ⧸ I₄) c := rfl
      rw [this, AlgEquiv.commutes]
    rw [h1, Algebra.smul_def]
  have hK_smul : ∀ (c : ℂ) (z : ℂ), (algebraMap ℂ A c) • (z : K) = c * z := by
    intro c z
    change B4Ring.toℂ (πB4 (algebraMap ℂ A c)) * z = c * z
    have h1 : πB4 (algebraMap ℂ A c) = algebraMap ℂ B4Ring c := by
      change eB4 (Ideal.Quotient.mk I₄ (algebraMap ℂ A c)) = algebraMap ℂ B4Ring c
      have : Ideal.Quotient.mk I₄ (algebraMap ℂ A c) = algebraMap ℂ (A ⧸ I₄) c := rfl
      rw [this, AlgEquiv.commutes]
    rw [h1]; rfl
  let eB4_3 : B4Ring ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun b i => match i with | 0 => b.c0 | 1 => b.ca | 2 => b.cc
      invFun := fun v => ⟨v 0, v 1, v 2⟩
      left_inv := fun b => by apply B4Ring.ext <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by ext i; fin_cases i <;> rfl }
  let eExtM4_3 : Ext M₄ M₀ 4 ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    (toℂEquiv (fun _ _ => rfl) (fun c b => (hB4_smul c b).symm) (e4.trans eM4B4)).trans eB4_3
  let eSoc : (K ⟶ M₄) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun f i => match i with | 0 => (eM4B4 (f.hom 1)).ca | 1 => (eM4B4 (f.hom 1)).cc
      invFun := fun v => ModuleCat.ofHom
        { toFun := fun z => eM4B4.symm ⟨0, z * v 0, z * v 1⟩
          map_add' := fun x y => by
            refine (congrArg eM4B4.symm ?_).trans (map_add eM4B4.symm _ _)
            apply B4Ring.ext <;> simp <;> ring
          map_smul' := fun a z => by
            refine (congrArg eM4B4.symm ?_).trans (map_smul eM4B4.symm a _)
            change (⟨0, πK a * z * v 0, πK a * z * v 1⟩ : B4Ring) = πB4 a * ⟨0, z * v 0, z * v 1⟩
            apply B4Ring.ext <;> simp [πK, B4Ring.toℂ] <;> ring }
      left_inv := fun f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
        apply eM4B4.injective
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.apply_symm_apply]
        have hsurjB : Function.Surjective πB4 :=
          eB4.surjective.comp Ideal.Quotient.mk_surjective
        obtain ⟨a_elt, ha_elt⟩ := hsurjB ⟨0, 1, 0⟩
        have hka : πK a_elt = 0 := by simp [πK, ha_elt, B4Ring.toℂ]
        have hf0 : πB4 a_elt * eM4B4 (f.hom 1) = 0 := by
          have h1 : a_elt • (1 : K) = 0 := by
            change πK a_elt * 1 = 0; rw [hka, zero_mul]
          have h2 : eM4B4 (f.hom (a_elt • (1 : K))) = 0 := by rw [h1, map_zero, map_zero]
          rw [map_smul, map_smul] at h2
          exact h2
        have hc0 : (eM4B4 (f.hom 1)).c0 = 0 := by
          have := congrArg B4Ring.ca hf0
          simpa [ha_elt] using this
        have hz : f.hom z = (algebraMap ℂ A z) • f.hom 1 := by
          have h1 : (z : K) = (algebraMap ℂ A z) • (1 : K) := by
            rw [hK_smul, mul_one]
          conv_lhs => rw [h1]
          exact map_smul f.hom (algebraMap ℂ A z) (1 : K)
        have hLHS : eM4B4 (eM4B4.symm ⟨0, z * (eM4B4 (f.hom 1)).ca, z * (eM4B4 (f.hom 1)).cc⟩) =
            ⟨0, z * (eM4B4 (f.hom 1)).ca, z * (eM4B4 (f.hom 1)).cc⟩ :=
          eM4B4.apply_symm_apply _
        change eM4B4 (eM4B4.symm ⟨0, z * (eM4B4 (f.hom 1)).ca, z * (eM4B4 (f.hom 1)).cc⟩) =
          eM4B4 (f.hom z)
        rw [hLHS, hz, map_smul, hB4_smul]
        apply B4Ring.ext <;> simp [hc0]
      right_inv := fun v => by
        ext i; fin_cases i
        · change (eM4B4 (eM4B4.symm ⟨0, 1 * v 0, 1 * v 1⟩)).ca = v 0
          simp
        · change (eM4B4 (eM4B4.symm ⟨0, 1 * v 0, 1 * v 1⟩)).cc = v 1
          simp
      map_add' := fun f g => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c f => by
        ext i
        have h1 : (c • f).hom 1 = (algebraMap ℂ A c) • (f.hom 1) := rfl
        fin_cases i <;> simp [h1, map_smul, hB4_smul] }
  let eExtK4_2 : Ext K M₀ 4 ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    (toℂEquiv (fun _ _ => rfl) (fun _ _ => rfl)
      (eK4.symm.trans (Ext.linearEquiv₀ (R := A)))).trans eSoc
  let e22_4 : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun p i => match i with | 0 => p.1 0 | 1 => p.1 1 | 2 => p.2 0 | 3 => p.2 1
      invFun := fun v => (fun i => match i with | 0 => v 0 | 1 => v 1,
                          fun i => match i with | 0 => v 2 | 1 => v 3)
      left_inv := fun ⟨u, v⟩ => by ext i <;> fin_cases i <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> rfl }
  let eExtKK4_4 : Ext (ModuleCat.of A (K × K)) M₀ 4 ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    ((toℂEquiv (fun _ _ => rfl) (fun _ _ => rfl) (extProdEquiv K K M₀ 4)).trans
      (LinearEquiv.prodCongr eExtK4_2 eExtK4_2)).trans e22_4
  have hExt5_ne : ∃ e : Ext K M₀ 5, e ≠ 0 := by
    by_contra h
    push Not at h
    let φ : Ext M₄ M₀ 4 →ₗ[ℂ] Ext (ModuleCat.of A (K × K)) M₀ 4 :=
      { toFun := fun u => (Ext.mk₀ SK.f).comp u (zero_add 4)
        map_add' := fun u v => Ext.comp_add _ _ _ _
        map_smul' := fun c u => by
          change (Ext.mk₀ SK.f).comp ((algebraMap ℂ A c) • u) (zero_add 4) =
            (algebraMap ℂ A c) • ((Ext.mk₀ SK.f).comp u (zero_add 4))
          exact Ext.comp_smul _ _ _ _ }
    have hφ_surj : Function.Surjective φ := by
      intro v
      exact Ext.contravariant_sequence_exact₁ hSK M₀ v (by omega : 1 + 4 = 5) (h _)
    let ψ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      eExtKK4_4.toLinearMap.comp (φ.comp eExtM4_3.symm.toLinearMap)
    have hψ_surj : Function.Surjective ψ :=
      eExtKK4_4.surjective.comp (hφ_surj.comp eExtM4_3.symm.surjective)
    have hle : Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ (Fin 3 → ℂ) := by
      have h := LinearMap.finrank_range_add_finrank_ker ψ
      omega
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hle
    omega
  -- Step 6: Induction for all j ≥ 5
  have hExt_ge5 : ∀ k : ℕ, ∃ e : Ext K M₀ (5 + k), e ≠ 0 := by
    intro k
    induction k with
    | zero => exact hExt5_ne
    | succ k ih =>
      obtain ⟨e, he⟩ := ih
      let v : Ext (ModuleCat.of A (K × K)) M₀ (5 + k) := (extProdEquiv K K M₀ (5 + k)).symm (e, 0)
      have hv : v ≠ 0 := by
        intro h0
        have := congrArg (fun p => (extProdEquiv K K M₀ (5 + k) p).1) h0
        simp [v] at this
        exact he this
      refine ⟨hSK.extClass.comp v (by omega : 1 + (5 + k) = 5 + (k + 1)), ?_⟩
      intro h0
      obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ hSK M₀ v (by omega) h0
      rw [h4_van (5 + k) (by omega) u, Ext.comp_zero] at hu
      exact hv hu.symm
  -- Step 7: Conclude ¬ HasInjectiveDimensionLE M₀ d
  intro d hd
  have : HasInjectiveDimensionLT M₀ (d + 1) := hd
  obtain ⟨e, he⟩ := hExt_ge5 d
  exact he (e.eq_zero_of_hasInjectiveDimensionLT (d + 1) (by omega))

end HomologicalEngine

section RingTheory

open MvPolynomial

/-! ### Part A: The Segre ring `R6 = ℂ[b, e, f, a, c, d] / (bc - ae, bd - af, ed - fc)` -/

abbrev P6 := MvPolynomial (Fin 6) ℂ
noncomputable def xB : P6 := X 0
noncomputable def xE : P6 := X 1
noncomputable def xF : P6 := X 2
noncomputable def xA : P6 := X 3
noncomputable def xC : P6 := X 4
noncomputable def xD : P6 := X 5

noncomputable def I6 : Ideal P6 :=
  Ideal.span {xB * xC - xA * xE, xB * xD - xA * xF, xE * xD - xF * xC}

noncomputable def J1 : Ideal P6 := I6 ⊔ Ideal.span {xB}
noncomputable def J2 : Ideal P6 := J1 ⊔ Ideal.span {xA - xE}
noncomputable def J3 : Ideal P6 := J2 ⊔ Ideal.span {xC - xF}
noncomputable def J4 : Ideal P6 := J3 ⊔ Ideal.span {xD}

abbrev R6 := P6 ⧸ I6

/-- Helper: reduce a polynomial `p` modulo `J` using a monomial normal-form predicate `NF`. -/
lemma ker_eq_of_nf {R : Type} [CommRing R] [Algebra ℂ R] (φ : P6 →ₐ[ℂ] R) (J : Ideal P6)
    (NF : (Fin 6 →₀ ℕ) → Prop)
    (hJ : J ≤ RingHom.ker φ.toRingHom)
    (hred : ∀ m : Fin 6 →₀ ℕ,
      monomial m (1 : ℂ) ∈ J ∨ ∃ m', NF m' ∧ monomial m (1 : ℂ) - monomial m' 1 ∈ J)
    (hinj : ∀ q : P6, (∀ m ∈ q.support, NF m) → φ q = 0 → q = 0) :
    RingHom.ker φ.toRingHom = J := by
  apply le_antisymm _ hJ
  intro p hp
  have hnf : ∃ q : P6, p - q ∈ J ∧ ∀ m ∈ q.support, NF m := by
    refine p.induction_on' (fun m c => ?_) (fun p₁ p₂ ⟨q₁, hq₁, hn₁⟩ ⟨q₂, hq₂, hn₂⟩ => ?_)
    · rcases hred m with hmem | ⟨m', hnm', hmem⟩
      · refine ⟨0, ?_, by simp⟩
        rw [sub_zero]
        have : monomial m c = C c * monomial m 1 := by simp [C_mul_monomial]
        rw [this]
        exact J.mul_mem_left _ hmem
      · refine ⟨monomial m' c, ?_, ?_⟩
        · have : monomial m c - monomial m' c = C c * (monomial m 1 - monomial m' 1) := by
            simp [mul_sub, C_mul_monomial]
          rw [this]
          exact J.mul_mem_left _ hmem
        · intro k hk
          have : k = m' := by simpa using MvPolynomial.support_monomial_subset hk
          subst this; exact hnm'
    · refine ⟨q₁ + q₂, ?_, ?_⟩
      · have : (p₁ + p₂) - (q₁ + q₂) = (p₁ - q₁) + (p₂ - q₂) := by ring
        rw [this]; exact J.add_mem hq₁ hq₂
      · intro k hk
        rcases Finset.mem_union.mp (MvPolynomial.support_add hk) with h | h
        · exact hn₁ k h
        · exact hn₂ k h
  obtain ⟨q, hsub, hq_nf⟩ := hnf
  have hq_ker : φ q = 0 := by
    have hsub_ker : φ (p - q) = 0 := hJ hsub
    rw [map_sub, show φ p = 0 from hp, zero_sub, neg_eq_zero] at hsub_ker
    exact hsub_ker
  rw [hinj q hq_nf hq_ker, sub_zero] at hsub
  exact hsub

/-- Helper: if `m` contains a factor `X i` and `X i ∈ J`, then `monomial m 1 ∈ J`. -/
lemma monomial_mem_of_var_mem {J : Ideal P6} {m : Fin 6 →₀ ℕ} {i : Fin 6}
    (hi : 0 < m i) (hmem : X i ∈ J) : monomial m (1 : ℂ) ∈ J := by
  let r := m - Finsupp.single i 1
  have hr : r + Finsupp.single i 1 = m := by
    ext k; by_cases hk : k = i
    · subst hk; simp [r]; omega
    · simp [r, hk]
  have hm : monomial m (1 : ℂ) = monomial r 1 * X i := by simp [X, monomial_mul, hr]
  rw [hm]; exact J.mul_mem_left _ hmem

/-- Helper: if `m` contains `X i * X j` (`i ≠ j`) and `X i * X j ∈ J`, then `monomial m 1 ∈ J`. -/
lemma monomial_mem_of_mul_mem {J : Ideal P6} {m : Fin 6 →₀ ℕ} {i j : Fin 6} (hij : i ≠ j)
    (hi : 0 < m i) (hj : 0 < m j) (hmem : X i * X j ∈ J) : monomial m (1 : ℂ) ∈ J := by
  let r := m - Finsupp.single i 1 - Finsupp.single j 1
  have hr : r + Finsupp.single i 1 + Finsupp.single j 1 = m := by
    ext k; by_cases hki : k = i
    · subst hki; simp [r, hij]; omega
    · by_cases hkj : k = j
      · subst hkj; simp [r, hki]; omega
      · simp [r, hki, hkj]
  have hm : monomial m (1 : ℂ) = monomial r 1 * (X i * X j) := by
    simp [X, monomial_mul, ← add_assoc, hr]
  rw [hm]; exact J.mul_mem_left _ hmem

/-- Helper: if `2 ≤ m i` and `X i * X i ∈ J`, then `monomial m 1 ∈ J`. -/
lemma monomial_mem_of_sq_mem {J : Ideal P6} {m : Fin 6 →₀ ℕ} {i : Fin 6}
    (hi : 2 ≤ m i) (hmem : X i * X i ∈ J) : monomial m (1 : ℂ) ∈ J := by
  let r := m - Finsupp.single i 2
  have hr : r + Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext k; by_cases hk : k = i
    · subst hk; simp [r]; omega
    · simp [r, hk]
  have hm : monomial m (1 : ℂ) = monomial r 1 * (X i * X i) := by
    simp [X, monomial_mul, ← add_assoc, hr]
  rw [hm]; exact J.mul_mem_left _ hmem

/-- Helper: replace `X i` by `X j` in a monomial when `X j - X i ∈ J`. -/
lemma monomial_sub_replace_var {J : Ideal P6} {m : Fin 6 →₀ ℕ} {i j : Fin 6}
    (hi : 0 < m i) (hmem : X j - X i ∈ J) :
    monomial m (1 : ℂ) - monomial (m - Finsupp.single i 1 + Finsupp.single j 1) 1 ∈ J := by
  let r := m - Finsupp.single i 1
  have hr1 : r + Finsupp.single i 1 = m := by
    ext k; by_cases hk : k = i
    · subst hk; simp [r]; omega
    · simp [r, hk]
  have hstep : monomial m (1 : ℂ) - monomial (r + Finsupp.single j 1) 1 =
      -(monomial r 1 * (X j - X i)) := by
    simp only [X, mul_sub, monomial_mul, mul_one, hr1]; ring
  rw [show m - Finsupp.single i 1 + Finsupp.single j 1 = r + Finsupp.single j 1 from rfl, hstep]
  exact J.neg_mem (J.mul_mem_left _ hmem)

/-- Helper: replace `X i1 * X i2` (`i1 ≠ i2`) by `X j1 * X j2` when `X j1*X j2 - X i1*X i2 ∈ J`. -/
lemma monomial_sub_replace_pair {J : Ideal P6} {m : Fin 6 →₀ ℕ} {i1 i2 j1 j2 : Fin 6}
    (hi : i1 ≠ i2) (h1 : 0 < m i1) (h2 : 0 < m i2) (hmem : X j1 * X j2 - X i1 * X i2 ∈ J) :
    monomial m (1 : ℂ) -
      monomial (m - Finsupp.single i1 1 - Finsupp.single i2 1 +
        Finsupp.single j1 1 + Finsupp.single j2 1) 1 ∈ J := by
  let r := m - Finsupp.single i1 1 - Finsupp.single i2 1
  have hr1 : r + Finsupp.single i1 1 + Finsupp.single i2 1 = m := by
    ext k; by_cases hk1 : k = i1
    · subst hk1; simp [r, hi]; omega
    · by_cases hk2 : k = i2
      · subst hk2; simp [r, hk1]; omega
      · simp [r, hk1, hk2]
  have hstep : monomial m (1 : ℂ) -
      monomial (r + Finsupp.single j1 1 + Finsupp.single j2 1) 1 =
      -(monomial r 1 * (X j1 * X j2 - X i1 * X i2)) := by
    simp only [X, mul_sub, monomial_mul, mul_one, ← add_assoc, hr1]; ring
  change monomial m (1 : ℂ) - monomial (r + Finsupp.single j1 1 + Finsupp.single j2 1) 1 ∈ J
  rw [hstep]; exact J.neg_mem (J.mul_mem_left _ hmem)

/-! #### Step 0: `ker segreHom = I6`, hence `xB` is regular on `R6` -/

noncomputable def segreHom : P6 →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.aeval fun i : Fin 6 =>
    match i with
    | 0 => X 0 * X 2 | 1 => X 0 * X 3 | 2 => X 0 * X 4
    | 3 => X 1 * X 2 | 4 => X 1 * X 3 | 5 => X 1 * X 4

lemma I6_le_ker_segreHom : I6 ≤ RingHom.ker segreHom.toRingHom := by
  rw [I6, Ideal.span_le]; intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [RingHom.mem_ker, segreHom, xB, xE, xF, xA, xC, xD] <;> ring

noncomputable def segreExp (m : Fin 6 →₀ ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.single 0 (m 0 + m 1 + m 2) + Finsupp.single 1 (m 3 + m 4 + m 5) +
  Finsupp.single 2 (m 0 + m 3) + Finsupp.single 3 (m 1 + m 4) + Finsupp.single 4 (m 2 + m 5)

lemma segreHom_monomial (m : Fin 6 →₀ ℕ) (c : ℂ) :
    segreHom (monomial m c) = monomial (segreExp m) c := by
  rw [monomial_eq, map_mul, segreHom, aeval_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ m.support, segreHom (X i ^ m i)) =
      ∏ i : Fin 6, (segreHom (X i)) ^ m i := by
    rw [← Finset.prod_subset (Finset.subset_univ m.support)]
    · exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
    · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
  change C c * (∏ i ∈ m.support, segreHom (X i ^ m i)) = _
  rw [hprod, Fin.prod_univ_six]
  simp only [segreHom, aeval_X, mul_pow, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one]
  congr 2; apply Finsupp.ext; intro k; fin_cases k <;> simp [segreExp] <;> omega

lemma ker_segreHom_eq_I6 : RingHom.ker segreHom.toRingHom = I6 := by
  apply ker_eq_of_nf segreHom I6
    (fun m => (m 3 = 0 ∨ m 1 = 0) ∧ (m 3 = 0 ∨ m 2 = 0) ∧ (m 2 = 0 ∨ m 4 = 0))
    I6_le_ker_segreHom
  · intro m; right
    generalize hw : 2 * m 3 + m 2 = w
    induction w using Nat.strong_induction_on generalizing m with
    | h w ih =>
      by_cases h1 : 0 < m 3 ∧ 0 < m 1
      · let m1 := m - Finsupp.single 3 1 - Finsupp.single 1 1 +
          Finsupp.single 0 1 + Finsupp.single 4 1
        have hw1 : 2 * m1 3 + m1 2 < w := by
          have h3' : m1 3 = m 3 - 1 := by simp [m1]
          have h2' : m1 2 = m 2 := by simp [m1]
          omega
        obtain ⟨m', hnf, hmem⟩ := ih _ hw1 m1 rfl
        refine ⟨m', hnf, ?_⟩
        have hstep : monomial m (1 : ℂ) - monomial m1 1 ∈ I6 :=
          monomial_sub_replace_pair (by decide) h1.1 h1.2
            (Ideal.subset_span (by simp [xB, xC, xA, xE]))
        rw [show monomial m (1 : ℂ) - monomial m' 1 =
          (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
        exact I6.add_mem hstep hmem
      · by_cases h2 : 0 < m 3 ∧ 0 < m 2
        · let m1 := m - Finsupp.single 3 1 - Finsupp.single 2 1 +
            Finsupp.single 0 1 + Finsupp.single 5 1
          have hw1 : 2 * m1 3 + m1 2 < w := by
            have h3' : m1 3 = m 3 - 1 := by simp [m1]
            have h2' : m1 2 = m 2 - 1 := by simp [m1]
            omega
          obtain ⟨m', hnf, hmem⟩ := ih _ hw1 m1 rfl
          refine ⟨m', hnf, ?_⟩
          have hstep : monomial m (1 : ℂ) - monomial m1 1 ∈ I6 :=
            monomial_sub_replace_pair (by decide) h2.1 h2.2
              (Ideal.subset_span (by simp [xB, xD, xA, xF]))
          rw [show monomial m (1 : ℂ) - monomial m' 1 =
            (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
          exact I6.add_mem hstep hmem
        · by_cases h3 : 0 < m 2 ∧ 0 < m 4
          · let m1 := m - Finsupp.single 2 1 - Finsupp.single 4 1 +
              Finsupp.single 1 1 + Finsupp.single 5 1
            have hw1 : 2 * m1 3 + m1 2 < w := by
              have h3' : m1 3 = m 3 := by simp [m1]
              have h2' : m1 2 = m 2 - 1 := by simp [m1]
              omega
            obtain ⟨m', hnf, hmem⟩ := ih _ hw1 m1 rfl
            refine ⟨m', hnf, ?_⟩
            have hstep : monomial m (1 : ℂ) - monomial m1 1 ∈ I6 :=
              monomial_sub_replace_pair (by decide) h3.1 h3.2
                (Ideal.subset_span (by simp [xE, xD, xF, xC]))
            rw [show monomial m (1 : ℂ) - monomial m' 1 =
              (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
            exact I6.add_mem hstep hmem
          · exact ⟨m, ⟨by omega, by omega, by omega⟩, by simp⟩
  · intro q hnf hq
    ext m
    by_cases hm : m ∈ q.support
    · have hc : coeff (segreExp m) (segreHom q) = 0 := by rw [hq, coeff_zero]
      rw [q.as_sum, map_sum, coeff_sum] at hc
      rw [Finset.sum_eq_single m] at hc
      · simpa [segreHom_monomial, coeff_monomial] using hc
      · intro k hk hkm
        rw [segreHom_monomial, coeff_monomial, if_neg]
        intro heq; apply hkm
        obtain ⟨a1, b1, c1⟩ := hnf k hk; obtain ⟨a2, b2, c2⟩ := hnf m hm
        have e0 : k 0 + k 1 + k 2 = m 0 + m 1 + m 2 := by simpa [segreExp] using congrArg (· 0) heq
        have e1 : k 3 + k 4 + k 5 = m 3 + m 4 + m 5 := by simpa [segreExp] using congrArg (· 1) heq
        have e2 : k 0 + k 3 = m 0 + m 3 := by simpa [segreExp] using congrArg (· 2) heq
        have e3 : k 1 + k 4 = m 1 + m 4 := by simpa [segreExp] using congrArg (· 3) heq
        have e4 : k 2 + k 5 = m 2 + m 5 := by simpa [segreExp] using congrArg (· 4) heq
        ext i; fin_cases i <;> dsimp <;> omega
      · intro h; exact (h hm).elim
    · exact (MvPolynomial.notMem_support_iff.mp hm).trans (coeff_zero m).symm

/-! #### Step 1: `ker psi1 = J1`, hence `a - e` is regular on `P6 ⧸ J1` -/

noncomputable def pi0 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval fun i : Fin 4 =>
    match i with | 0 => 0 | 1 => 1 | 2 => X 1 | 3 => X 2

structure B1Big where
  p : MvPolynomial (Fin 4) ℂ
  q : MvPolynomial (Fin 3) ℂ

namespace B1Big
lemma ext {x y : B1Big} (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  cases x; cases y; congr
noncomputable instance : Zero B1Big := ⟨⟨0, 0⟩⟩
noncomputable instance : One B1Big := ⟨⟨1, 0⟩⟩
noncomputable instance : Add B1Big := ⟨fun x y => ⟨x.p + y.p, x.q + y.q⟩⟩
noncomputable instance : Neg B1Big := ⟨fun x => ⟨-x.p, -x.q⟩⟩
noncomputable instance : Sub B1Big := ⟨fun x y => ⟨x.p - y.p, x.q - y.q⟩⟩
noncomputable instance : Mul B1Big :=
  ⟨fun x y => ⟨x.p * y.p, pi0 x.p * y.q + pi0 y.p * x.q + (X 0) * x.q * y.q⟩⟩
@[simp] lemma zero_p : (0 : B1Big).p = 0 := rfl
@[simp] lemma zero_q : (0 : B1Big).q = 0 := rfl
@[simp] lemma one_p : (1 : B1Big).p = 1 := rfl
@[simp] lemma one_q : (1 : B1Big).q = 0 := rfl
@[simp] lemma add_p (x y : B1Big) : (x + y).p = x.p + y.p := rfl
@[simp] lemma add_q (x y : B1Big) : (x + y).q = x.q + y.q := rfl
@[simp] lemma neg_p (x : B1Big) : (-x).p = -x.p := rfl
@[simp] lemma neg_q (x : B1Big) : (-x).q = -x.q := rfl
@[simp] lemma sub_p (x y : B1Big) : (x - y).p = x.p - y.p := rfl
@[simp] lemma sub_q (x y : B1Big) : (x - y).q = x.q - y.q := rfl
@[simp] lemma mul_p (x y : B1Big) : (x * y).p = x.p * y.p := rfl
@[simp] lemma mul_q (x y : B1Big) :
    (x * y).q = pi0 x.p * y.q + pi0 y.p * x.q + (X 0) * x.q * y.q := rfl
noncomputable instance : CommRing B1Big where
  add_assoc a b c := by apply B1Big.ext <;> simp <;> ring
  zero_add a := by apply B1Big.ext <;> simp
  add_zero a := by apply B1Big.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply B1Big.ext <;> simp
  add_comm a b := by apply B1Big.ext <;> simp <;> ring
  mul_assoc a b c := by apply B1Big.ext <;> simp [map_mul] <;> ring
  one_mul a := by apply B1Big.ext <;> simp
  mul_one a := by apply B1Big.ext <;> simp
  left_distrib a b c := by apply B1Big.ext <;> simp [map_add] <;> ring
  right_distrib a b c := by apply B1Big.ext <;> simp [map_add] <;> ring
  zero_mul a := by apply B1Big.ext <;> simp
  mul_zero a := by apply B1Big.ext <;> simp
  mul_comm a b := by apply B1Big.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply B1Big.ext <;> simp <;> ring
noncomputable def ofℂ : ℂ →+* B1Big where
  toFun c := ⟨C c, 0⟩
  map_one' := by apply B1Big.ext <;> simp
  map_mul' _ _ := by apply B1Big.ext <;> simp
  map_zero' := by apply B1Big.ext <;> simp
  map_add' _ _ := by apply B1Big.ext <;> simp
noncomputable instance : Algebra ℂ B1Big := RingHom.toAlgebra ofℂ
@[simp] lemma algebraMap_p (c : ℂ) : (algebraMap ℂ B1Big c).p = C c := rfl
@[simp] lemma algebraMap_q (c : ℂ) : (algebraMap ℂ B1Big c).q = 0 := rfl
end B1Big

noncomputable def psi1 : P6 →ₐ[ℂ] B1Big :=
  MvPolynomial.aeval fun i : Fin 6 =>
    match i with
    | 0 => 0 | 1 => ⟨X 0 * X 2, 0⟩ | 2 => ⟨X 0 * X 3, 0⟩
    | 3 => ⟨0, 1⟩ | 4 => ⟨X 1 * X 2, 0⟩ | 5 => ⟨X 1 * X 3, 0⟩

lemma J1_le_ker_psi1 : J1 ≤ RingHom.ker psi1.toRingHom := by
  rw [J1, sup_le_iff]; constructor
  · rw [I6, Ideal.span_le]; intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;>
      · simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sub, map_mul, psi1, xB, xE, xF, xA, xC, xD, aeval_X]
        apply B1Big.ext <;> simp [pi0] <;> ring
  · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
    simp [RingHom.mem_ker, psi1, xB]

noncomputable def b1ExpP (m : Fin 6 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (m 1 + m 2) + Finsupp.single 1 (m 4 + m 5) +
  Finsupp.single 2 (m 1 + m 4) + Finsupp.single 3 (m 2 + m 5)

noncomputable def b1ExpQ (m : Fin 6 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 3 - 1) + Finsupp.single 1 (m 4) + Finsupp.single 2 (m 5)

lemma b1Big_pow_p (x : MvPolynomial (Fin 4) ℂ) (k : ℕ) :
    (⟨x, 0⟩ : B1Big) ^ k = ⟨x ^ k, 0⟩ := by
  induction k with
  | zero => apply B1Big.ext <;> simp
  | succ k ih => rw [pow_succ, ih]; apply B1Big.ext <;> simp [pow_succ]

lemma b1Big_pow_a (k : ℕ) : (⟨0, 1⟩ : B1Big) ^ (k + 1) = ⟨0, (X 0) ^ k⟩ := by
  induction k with
  | zero => apply B1Big.ext <;> simp
  | succ k ih => rw [pow_succ, ih]; apply B1Big.ext <;> simp [pow_succ, mul_comm]

lemma psi1_monomial_nf {m : Fin 6 →₀ ℕ} (c : ℂ) (h0 : m 0 = 0)
    (h3 : m 3 = 0 ∨ (m 1 = 0 ∧ m 2 = 0)) :
    psi1 (monomial m c) =
      if m 3 = 0 then ⟨monomial (b1ExpP m) c, 0⟩ else ⟨0, monomial (b1ExpQ m) c⟩ := by
  rw [monomial_eq, map_mul, psi1, aeval_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ m.support, psi1 (X i ^ m i)) = ∏ i : Fin 6, (psi1 (X i)) ^ m i := by
    rw [← Finset.prod_subset (Finset.subset_univ m.support)]
    · exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
    · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
  change algebraMap ℂ B1Big c * (∏ i ∈ m.support, psi1 (X i ^ m i)) = _
  rw [hprod, Fin.prod_univ_six]
  simp only [psi1, aeval_X, h0, pow_zero, one_mul, b1Big_pow_p]
  rcases h3 with hm3 | ⟨hm1, hm2⟩
  · rw [if_pos hm3, hm3, pow_zero, mul_one]
    apply B1Big.ext
    · simp only [B1Big.mul_p, B1Big.algebraMap_p, mul_pow, X_pow_eq_monomial,
        monomial_mul, C_mul_monomial, mul_one]
      congr 2; apply Finsupp.ext; intro k; fin_cases k <;>
        simp [b1ExpP] <;> omega
    · simp
  · by_cases hm3 : m 3 = 0
    · rw [if_pos hm3, hm1, hm2, hm3]
      apply B1Big.ext
      · simp only [pow_zero, one_mul, mul_one, B1Big.mul_p, B1Big.algebraMap_p, mul_pow,
          X_pow_eq_monomial, monomial_mul, C_mul_monomial]
        congr 2; apply Finsupp.ext; intro k; fin_cases k <;>
          simp [b1ExpP, hm1, hm2] <;> omega
      · simp
    · rw [if_neg hm3, hm1, hm2]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm3
      rw [hk, b1Big_pow_a]
      apply B1Big.ext
      · simp
      · simp only [pow_zero, one_mul, B1Big.mul_p, B1Big.mul_q, B1Big.algebraMap_p,
          B1Big.algebraMap_q, map_mul, map_pow, map_one, MvPolynomial.algebraMap_eq, pi0, aeval_X,
          aeval_C, mul_zero, zero_mul, add_zero, zero_add, mul_one, X_pow_eq_monomial,
          monomial_mul, C_mul_monomial]
        congr 2; apply Finsupp.ext; intro j; fin_cases j <;>
          simp [b1ExpQ, hk] <;> omega

lemma ker_psi1_eq_J1 : RingHom.ker psi1.toRingHom = J1 := by
  have hae : xA * xE ∈ J1 := by
    have h1 : xB * xC - xA * xE ∈ J1 := Ideal.mem_sup_left (Ideal.subset_span (by simp [I6]))
    have h2 : xB * xC ∈ J1 := J1.mul_mem_right _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [show xA * xE = xB * xC - (xB * xC - xA * xE) by ring]; exact J1.sub_mem h2 h1
  have haf : xA * xF ∈ J1 := by
    have h1 : xB * xD - xA * xF ∈ J1 := Ideal.mem_sup_left (Ideal.subset_span (by simp [I6]))
    have h2 : xB * xD ∈ J1 := J1.mul_mem_right _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [show xA * xF = xB * xD - (xB * xD - xA * xF) by ring]; exact J1.sub_mem h2 h1
  apply ker_eq_of_nf psi1 J1
    (fun m => m 0 = 0 ∧ (m 3 = 0 ∨ (m 1 = 0 ∧ m 2 = 0)) ∧ (m 2 = 0 ∨ m 4 = 0))
    J1_le_ker_psi1
  · intro m
    by_cases h0 : 0 < m 0
    · exact Or.inl (monomial_mem_of_var_mem h0 (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    · by_cases h3 : 0 < m 3
      · by_cases h1 : 0 < m 1
        · exact Or.inl (monomial_mem_of_mul_mem (by decide) h3 h1 hae)
        · by_cases h2 : 0 < m 2
          · exact Or.inl (monomial_mem_of_mul_mem (by decide) h3 h2 haf)
          · exact Or.inr ⟨m, ⟨by omega, Or.inr ⟨by omega, by omega⟩, Or.inl (by omega)⟩, by simp⟩
      · right
        have hm0 : m 0 = 0 := by omega
        have hm3 : m 3 = 0 := by omega
        clear h0 h3
        generalize hw : m 2 = w
        induction w using Nat.strong_induction_on generalizing m with
        | h w ih =>
          by_cases h24 : 0 < m 2 ∧ 0 < m 4
          · let m1 := m - Finsupp.single 2 1 - Finsupp.single 4 1 +
              Finsupp.single 1 1 + Finsupp.single 5 1
            have hm1_0 : m1 0 = 0 := by simp [m1, hm0]
            have hm1_3 : m1 3 = 0 := by simp [m1, hm3]
            have hm1_2 : m1 2 < w := by simp [m1]; omega
            obtain ⟨m', hnf, hmem⟩ := ih _ hm1_2 m1 hm1_0 hm1_3 rfl
            refine ⟨m', hnf, ?_⟩
            have hstep : monomial m (1 : ℂ) - monomial m1 1 ∈ J1 :=
              monomial_sub_replace_pair (by decide) h24.1 h24.2
                (Ideal.mem_sup_left (Ideal.subset_span (by simp [I6, xE, xD, xF, xC])))
            rw [show monomial m (1 : ℂ) - monomial m' 1 =
              (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
            exact J1.add_mem hstep hmem
          · exact ⟨m, ⟨hm0, Or.inl hm3, by omega⟩, by simp⟩
  · intro q hnf hq
    ext m
    by_cases hm : m ∈ q.support
    · obtain ⟨hm0, hm3, hm24⟩ := hnf m hm
      by_cases h3 : m 3 = 0
      · have hc : coeff (b1ExpP m) (psi1 q).p = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsum_p : (∑ k ∈ q.support, psi1 (monomial k (coeff k q))).p =
            ∑ k ∈ q.support, (psi1 (monomial k (coeff k q))).p := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B1Big.add_p, ih]
        rw [hsum_p, coeff_sum, Finset.sum_eq_single m] at hc
        · rw [psi1_monomial_nf _ hm0 hm3, if_pos h3] at hc
          simpa [coeff_monomial] using hc
        · intro k hk hkm
          obtain ⟨hk0, hk3, hk24⟩ := hnf k hk
          rw [psi1_monomial_nf _ hk0 hk3]
          by_cases hk3z : k 3 = 0
          · rw [if_pos hk3z]; dsimp; rw [coeff_monomial, if_neg]
            intro heq; apply hkm
            have e0 : k 1 + k 2 = m 1 + m 2 := by simpa [b1ExpP] using congrArg (· 0) heq
            have e1 : k 4 + k 5 = m 4 + m 5 := by simpa [b1ExpP] using congrArg (· 1) heq
            have e2 : k 1 + k 4 = m 1 + m 4 := by simpa [b1ExpP] using congrArg (· 2) heq
            have e3 : k 2 + k 5 = m 2 + m 5 := by simpa [b1ExpP] using congrArg (· 3) heq
            ext i; fin_cases i <;> dsimp <;> omega
          · rw [if_neg hk3z]; simp
        · intro h; exact (h hm).elim
      · have hc : coeff (b1ExpQ m) (psi1 q).q = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsum_q : (∑ k ∈ q.support, psi1 (monomial k (coeff k q))).q =
            ∑ k ∈ q.support, (psi1 (monomial k (coeff k q))).q := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B1Big.add_q, ih]
        rw [hsum_q, coeff_sum, Finset.sum_eq_single m] at hc
        · rw [psi1_monomial_nf _ hm0 hm3, if_neg h3] at hc
          simpa [coeff_monomial] using hc
        · intro k hk hkm
          obtain ⟨hk0, hk3, hk24⟩ := hnf k hk
          rw [psi1_monomial_nf _ hk0 hk3]
          by_cases hk3z : k 3 = 0
          · rw [if_pos hk3z]; simp
          · rw [if_neg hk3z]; dsimp; rw [coeff_monomial, if_neg]
            intro heq; apply hkm
            have hk12 : k 1 = 0 ∧ k 2 = 0 := hk3.resolve_left hk3z
            have hm12 : m 1 = 0 ∧ m 2 = 0 := hm3.resolve_left h3
            have e0 : k 3 - 1 = m 3 - 1 := by simpa [b1ExpQ] using congrArg (· 0) heq
            have e1 : k 4 = m 4 := by simpa [b1ExpQ] using congrArg (· 1) heq
            have e2 : k 5 = m 5 := by simpa [b1ExpQ] using congrArg (· 2) heq
            ext i; fin_cases i <;> dsimp <;> omega
        · intro h; exact (h hm).elim
    · exact (MvPolynomial.notMem_support_iff.mp hm).trans (coeff_zero m).symm

lemma reg_xA_sub_xE_on_B1Big : IsSMulRegular B1Big (psi1 (xA - xE)) := by
  have hval : psi1 (xA - xE) = ⟨-(X 0 * X 2), 1⟩ := by
    simp only [map_sub, psi1, xA, xE, aeval_X]; apply B1Big.ext <;> simp
  rw [hval]
  intro x y hxy
  have hdiff : (⟨-(X 0 * X 2), 1⟩ : B1Big) * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact hxy
  have hp : -(X 0 * X 2 : MvPolynomial (Fin 4) ℂ) * (x - y).p = 0 := congrArg B1Big.p hdiff
  have hne : -(X 0 * X 2 : MvPolynomial (Fin 4) ℂ) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have hp0 : (x - y).p = 0 := (mul_eq_zero.mp hp).resolve_left hne
  have hq : (X 0 : MvPolynomial (Fin 3) ℂ) * (x - y).q = 0 := by
    have := congrArg B1Big.q hdiff
    simp only [B1Big.mul_q, B1Big.zero_q, hp0, map_zero, zero_mul, mul_one, add_zero,
      map_neg, map_mul, pi0, aeval_X] at this
    simpa [mul_one] using this
  have hq0 : (x - y).q = 0 := (mul_eq_zero.mp hq).resolve_left (X_ne_zero _)
  have h0 : x - y = 0 := B1Big.ext hp0 hq0
  exact sub_eq_zero.mp h0

/-! #### Step 2: `ker psi2 = J2`, hence `c - f` is regular on `P6 ⧸ J2` -/

abbrev Dc := Polynomial (Polynomial ℂ)

structure B2Big where
  u : Dc
  v : Dc
  w : Dc

namespace B2Big
lemma ext {x y : B2Big} (hu : x.u = y.u) (hv : x.v = y.v) (hw : x.w = y.w) : x = y := by
  cases x; cases y; congr
noncomputable instance : Zero B2Big := ⟨⟨0, 0, 0⟩⟩
noncomputable instance : One B2Big := ⟨⟨1, 0, 0⟩⟩
noncomputable instance : Add B2Big := ⟨fun x y => ⟨x.u + y.u, x.v + y.v, x.w + y.w⟩⟩
noncomputable instance : Neg B2Big := ⟨fun x => ⟨-x.u, -x.v, -x.w⟩⟩
noncomputable instance : Sub B2Big := ⟨fun x y => ⟨x.u - y.u, x.v - y.v, x.w - y.w⟩⟩
noncomputable instance : Mul B2Big :=
  ⟨fun x y =>
    ⟨x.u * y.u,
     Polynomial.C (x.u.coeff 0) * y.v + Polynomial.C (y.u.coeff 0) * x.v + Polynomial.X * x.v * y.v,
     x.u * y.w + y.u * x.w + Polynomial.C Polynomial.X *
       (x.u.divX * Polynomial.C (y.v.coeff 0) + y.u.divX * Polynomial.C (x.v.coeff 0))⟩⟩
@[simp] lemma zero_u : (0 : B2Big).u = 0 := rfl
@[simp] lemma zero_v : (0 : B2Big).v = 0 := rfl
@[simp] lemma zero_w : (0 : B2Big).w = 0 := rfl
@[simp] lemma one_u : (1 : B2Big).u = 1 := rfl
@[simp] lemma one_v : (1 : B2Big).v = 0 := rfl
@[simp] lemma one_w : (1 : B2Big).w = 0 := rfl
@[simp] lemma add_u (x y : B2Big) : (x + y).u = x.u + y.u := rfl
@[simp] lemma add_v (x y : B2Big) : (x + y).v = x.v + y.v := rfl
@[simp] lemma add_w (x y : B2Big) : (x + y).w = x.w + y.w := rfl
@[simp] lemma neg_u (x : B2Big) : (-x).u = -x.u := rfl
@[simp] lemma neg_v (x : B2Big) : (-x).v = -x.v := rfl
@[simp] lemma neg_w (x : B2Big) : (-x).w = -x.w := rfl
@[simp] lemma sub_u (x y : B2Big) : (x - y).u = x.u - y.u := rfl
@[simp] lemma sub_v (x y : B2Big) : (x - y).v = x.v - y.v := rfl
@[simp] lemma sub_w (x y : B2Big) : (x - y).w = x.w - y.w := rfl
@[simp] lemma mul_u (x y : B2Big) : (x * y).u = x.u * y.u := rfl
@[simp] lemma mul_v (x y : B2Big) : (x * y).v =
    Polynomial.C (x.u.coeff 0) * y.v + Polynomial.C (y.u.coeff 0) * x.v +
    Polynomial.X * x.v * y.v := rfl
@[simp] lemma mul_w (x y : B2Big) : (x * y).w =
    x.u * y.w + y.u * x.w + Polynomial.C Polynomial.X *
      (x.u.divX * Polynomial.C (y.v.coeff 0) + y.u.divX * Polynomial.C (x.v.coeff 0)) := rfl

lemma divX_X_dc : (Polynomial.X : Dc).divX = 1 := by
  ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_X, Polynomial.coeff_one]

lemma divX_mul (p q : Dc) :
    (p * q).divX = p.divX * q + Polynomial.C (p.coeff 0) * q.divX := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := Polynomial ℂ))
  have h1 := Polynomial.X_mul_divX_add (p * q)
  have h2 := Polynomial.X_mul_divX_add p
  have h3 := Polynomial.X_mul_divX_add q
  rw [Polynomial.mul_coeff_zero, map_mul] at h1
  linear_combination h1 - q * h2 - Polynomial.C (p.coeff 0) * h3

lemma divX_mul_comm (p q : Dc) :
    p.divX * q + Polynomial.C (p.coeff 0) * q.divX =
    q.divX * p + Polynomial.C (q.coeff 0) * p.divX := by
  rw [← divX_mul, mul_comm, divX_mul]

noncomputable instance : CommRing B2Big where
  add_assoc a b c := by apply B2Big.ext <;> simp <;> ring
  zero_add a := by apply B2Big.ext <;> simp
  add_zero a := by apply B2Big.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply B2Big.ext <;> simp
  add_comm a b := by apply B2Big.ext <;> simp <;> ring
  mul_assoc a b c := by
    apply B2Big.ext
    · simp; ring
    · simp only [mul_v, mul_u, Polynomial.mul_coeff_zero, map_mul]; ring
    · simp only [mul_w, mul_u, mul_v, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_zero, Polynomial.mul_coeff_zero, zero_mul, mul_zero, add_zero,
        map_add, map_mul, map_zero, divX_mul]
      have h1 := divX_mul_comm a.u b.u
      have h2 := divX_mul_comm c.u a.u
      linear_combination
        Polynomial.C Polynomial.X * Polynomial.C (c.v.coeff 0) * h1 -
        Polynomial.C Polynomial.X * Polynomial.C (b.v.coeff 0) * h2
  one_mul a := by
    apply B2Big.ext
    · simp
    · simp
    · simp [Polynomial.divX_one]
  mul_one a := by
    apply B2Big.ext
    · simp
    · simp
    · simp [Polynomial.divX_one]
  left_distrib a b c := by
    apply B2Big.ext
    · simp; ring
    · simp [map_add]; ring
    · simp [map_add, Polynomial.divX_add]; ring
  right_distrib a b c := by
    apply B2Big.ext
    · simp; ring
    · simp [map_add]; ring
    · simp [map_add, Polynomial.divX_add]; ring
  zero_mul a := by apply B2Big.ext <;> simp
  mul_zero a := by apply B2Big.ext <;> simp
  mul_comm a b := by apply B2Big.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply B2Big.ext <;> simp <;> ring

noncomputable def ofℂ : ℂ →+* B2Big where
  toFun r := ⟨Polynomial.C (Polynomial.C r), 0, 0⟩
  map_one' := by apply B2Big.ext <;> simp
  map_mul' _ _ := by apply B2Big.ext <;> simp
  map_zero' := by apply B2Big.ext <;> simp
  map_add' _ _ := by apply B2Big.ext <;> simp

noncomputable instance : Algebra ℂ B2Big := RingHom.toAlgebra ofℂ
@[simp] lemma algebraMap_u (r : ℂ) : (algebraMap ℂ B2Big r).u = Polynomial.C (Polynomial.C r) := rfl
@[simp] lemma algebraMap_v (r : ℂ) : (algebraMap ℂ B2Big r).v = 0 := rfl
@[simp] lemma algebraMap_w (r : ℂ) : (algebraMap ℂ B2Big r).w = 0 := rfl
end B2Big

noncomputable def psi2 : P6 →ₐ[ℂ] B2Big :=
  MvPolynomial.aeval fun i : Fin 6 =>
    match i with
    | 0 => 0
    | 1 => ⟨0, 0, 1⟩
    | 2 => ⟨0, 1, 0⟩
    | 3 => ⟨0, 0, 1⟩
    | 4 => ⟨Polynomial.X, 0, 0⟩
    | 5 => ⟨Polynomial.C Polynomial.X, 0, 0⟩

lemma J2_le_ker_psi2 : J2 ≤ RingHom.ker psi2.toRingHom := by
  rw [J2, sup_le_iff]; constructor
  · rw [J1, sup_le_iff]; constructor
    · rw [I6, Ideal.span_le]; intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;>
        · simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_sub, map_mul, psi2, xB, xE, xF, xA, xC, xD, aeval_X]
          apply B2Big.ext <;> simp [B2Big.divX_X_dc, Polynomial.divX_C]
    · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
      simp [RingHom.mem_ker, psi2, xB]
  · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
    simp [RingHom.mem_ker, psi2, xA, xE]

lemma b2Big_pow_u (p : Dc) (k : ℕ) : (⟨p, 0, 0⟩ : B2Big) ^ k = ⟨p ^ k, 0, 0⟩ := by
  induction k with
  | zero => apply B2Big.ext <;> simp
  | succ k ih => rw [pow_succ, ih]; apply B2Big.ext <;> simp [pow_succ]

lemma b2Big_pow_f (k : ℕ) : (⟨0, 1, 0⟩ : B2Big) ^ (k + 1) = ⟨0, Polynomial.X ^ k, 0⟩ := by
  induction k with
  | zero => apply B2Big.ext <;> simp
  | succ k ih => rw [pow_succ, ih]; apply B2Big.ext <;> simp [pow_succ, mul_comm]

lemma ker_psi2_eq_J2 : RingHom.ker psi2.toRingHom = J2 := by
  have hb : xB ∈ J2 := Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hae_sub : xA - xE ∈ J2 := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hae_mul : xA * xE ∈ J2 := by
    have h1 : xB * xC - xA * xE ∈ J2 :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    have h2 : xB * xC ∈ J2 := J2.mul_mem_right _ hb
    rw [show xA * xE = xB * xC - (xB * xC - xA * xE) by ring]; exact J2.sub_mem h2 h1
  have ha2 : xA * xA ∈ J2 := by
    rw [show xA * xA = xA * (xA - xE) + xA * xE by ring]
    exact J2.add_mem (J2.mul_mem_left _ hae_sub) hae_mul
  have haf : xA * xF ∈ J2 := by
    have h1 : xB * xD - xA * xF ∈ J2 :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    have h2 : xB * xD ∈ J2 := J2.mul_mem_right _ hb
    rw [show xA * xF = xB * xD - (xB * xD - xA * xF) by ring]; exact J2.sub_mem h2 h1
  have had_fc : xA * xD - xF * xC ∈ J2 := by
    have h1 : xE * xD - xF * xC ∈ J2 :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    rw [show xA * xD - xF * xC = (xA - xE) * xD + (xE * xD - xF * xC) by ring]
    exact J2.add_mem (J2.mul_mem_right _ hae_sub) h1
  let NF2 : (Fin 6 →₀ ℕ) → Prop := fun m =>
    m 0 = 0 ∧ m 1 = 0 ∧
    ((m 2 = 0 ∧ m 3 = 0) ∨ (0 < m 2 ∧ m 3 = 0 ∧ m 4 = 0) ∨ (m 2 = 0 ∧ m 3 = 1))
  apply ker_eq_of_nf psi2 J2 NF2 J2_le_ker_psi2
  · intro m
    by_cases h0 : 0 < m 0
    · exact Or.inl (monomial_mem_of_var_mem h0 hb)
    · have hm0 : m 0 = 0 := by omega
      clear h0
      generalize hw : m 1 + m 2 = w
      induction w using Nat.strong_induction_on generalizing m with
      | h w ih =>
        by_cases h1 : 0 < m 1
        · let m1 := m - Finsupp.single 1 1 + Finsupp.single 3 1
          have hm1_0 : m1 0 = 0 := by simp [m1, hm0]
          have hw1 : m1 1 + m1 2 < w := by simp [m1]; omega
          have hstep : monomial m (1 : ℂ) - monomial m1 1 ∈ J2 :=
            monomial_sub_replace_var h1 hae_sub
          rcases ih _ hw1 m1 hm1_0 rfl with hmem | ⟨m', hnf, hmem⟩
          · left
            rw [show monomial m (1 : ℂ) = (monomial m 1 - monomial m1 1) + monomial m1 1 by ring]
            exact J2.add_mem hstep hmem
          · right; refine ⟨m', hnf, ?_⟩
            rw [show monomial m (1 : ℂ) - monomial m' 1 =
              (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
            exact J2.add_mem hstep hmem
        · have hm1 : m 1 = 0 := by omega
          by_cases h3ge2 : 2 ≤ m 3
          · exact Or.inl (monomial_mem_of_sq_mem h3ge2 ha2)
          · by_cases h32 : 0 < m 3 ∧ 0 < m 2
            · exact Or.inl (monomial_mem_of_mul_mem (by decide) h32.1 h32.2 haf)
            · by_cases h24 : 0 < m 2 ∧ 0 < m 4
              · let m1 := m - Finsupp.single 2 1 - Finsupp.single 4 1 +
                  Finsupp.single 3 1 + Finsupp.single 5 1
                have hm1_0 : m1 0 = 0 := by simp [m1, hm0]
                have hw1 : m1 1 + m1 2 < w := by simp [m1, hm1]; omega
                have hstep : monomial m (1 : ℂ) - monomial m1 1 ∈ J2 :=
                  monomial_sub_replace_pair (by decide) h24.1 h24.2 had_fc
                rcases ih _ hw1 m1 hm1_0 rfl with hmem | ⟨m', hnf, hmem⟩
                · left
                  rw [show monomial m (1 : ℂ) =
                    (monomial m 1 - monomial m1 1) + monomial m1 1 by ring]
                  exact J2.add_mem hstep hmem
                · right; refine ⟨m', hnf, ?_⟩
                  rw [show monomial m (1 : ℂ) - monomial m' 1 =
                    (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
                  exact J2.add_mem hstep hmem
              · right; refine ⟨m, ⟨hm0, hm1, ?_⟩, by simp⟩
                omega
  · have hpsi2_mon : ∀ (m : Fin 6 →₀ ℕ) (c : ℂ), NF2 m →
        psi2 (monomial m c) =
          if m 2 = 0 ∧ m 3 = 0 then
            ⟨Polynomial.C (Polynomial.C c * Polynomial.X ^ m 5) * Polynomial.X ^ m 4, 0, 0⟩
          else if 0 < m 2 then
            ⟨0, Polynomial.C (Polynomial.C c * Polynomial.X ^ m 5) * Polynomial.X ^ (m 2 - 1), 0⟩
          else
            ⟨0, 0, Polynomial.C (Polynomial.C c * Polynomial.X ^ m 5) * Polynomial.X ^ m 4⟩ := by
      intro m c ⟨hm0, hm1, hbr⟩
      rw [monomial_eq, map_mul, psi2, aeval_C, Finsupp.prod, map_prod]
      have hprod : (∏ i ∈ m.support, psi2 (X i ^ m i)) = ∏ i : Fin 6, (psi2 (X i)) ^ m i := by
        rw [← Finset.prod_subset (Finset.subset_univ m.support)]
        · exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
        · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
      change algebraMap ℂ B2Big c * (∏ i ∈ m.support, psi2 (X i ^ m i)) = _
      rw [hprod, Fin.prod_univ_six]
      simp only [psi2, aeval_X, hm0, hm1, pow_zero, one_mul, b2Big_pow_u]
      rcases hbr with ⟨hm2, hm3⟩ | ⟨hm2, hm3, hm4⟩ | ⟨hm2, hm3⟩
      · rw [if_pos ⟨hm2, hm3⟩, hm2, hm3]
        apply B2Big.ext
        · simp only [pow_zero, one_mul, mul_one, B2Big.mul_u, B2Big.algebraMap_u,
            map_mul, map_pow]; ring
        · simp
        · simp
      · rw [if_neg (by omega), if_pos hm2, hm3, hm4]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m 2 ≠ 0)
        rw [hj, b2Big_pow_f]
        apply B2Big.ext
        · simp
        · simp only [pow_zero, mul_one, B2Big.mul_v, B2Big.mul_u, B2Big.algebraMap_u,
            B2Big.algebraMap_v, map_mul, map_pow, Polynomial.coeff_C_zero, Polynomial.coeff_zero,
            map_zero, zero_mul, mul_zero, add_zero, zero_add]
          rw [← map_pow, Polynomial.coeff_C_zero, Polynomial.coeff_one_zero, map_one, one_mul,
            Nat.succ_sub_one, mul_assoc]
        · simp only [pow_zero, mul_one, B2Big.mul_w, B2Big.mul_u, B2Big.mul_v,
            B2Big.algebraMap_u, B2Big.algebraMap_v, B2Big.algebraMap_w, ← map_pow,
            Polynomial.divX_C, Polynomial.divX_one, Polynomial.divX_zero, Polynomial.coeff_zero,
            map_zero, zero_mul, mul_zero, add_zero]
      · rw [if_neg (by omega), if_neg (by omega), hm2, hm3]
        apply B2Big.ext
        · simp
        · simp
        · simp only [pow_zero, pow_one, one_mul, mul_one, B2Big.mul_w, B2Big.mul_u, B2Big.mul_v,
            B2Big.algebraMap_u, B2Big.algebraMap_v, B2Big.algebraMap_w, map_mul, map_pow,
            Polynomial.coeff_zero, map_zero, zero_mul, mul_zero, add_zero, zero_add]; ring
    have hcoeff_dc : ∀ (r : ℂ) (k l k' l' : ℕ),
        ((Polynomial.C (Polynomial.C r * Polynomial.X ^ l) *
          Polynomial.X ^ k : Dc).coeff k').coeff l' =
          if k = k' ∧ l = l' then r else 0 := by
      intro r k l k' l'
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hl : l = l'
        · subst hl; simp
        · rw [if_neg (Ne.symm hl), if_neg (by tauto), mul_zero]
      · rw [if_neg (Ne.symm hk), if_neg (by tauto), Polynomial.coeff_zero]
    intro q hnf hq
    ext m
    by_cases hm : m ∈ q.support
    · obtain ⟨hm0, hm1, hbr⟩ := hnf m hm
      rcases hbr with ⟨hm2, hm3⟩ | ⟨hm2, hm3, hm4⟩ | ⟨hm2, hm3⟩
      · have hc : (((psi2 q).u).coeff (m 4)).coeff (m 5) = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsu : (∑ k ∈ q.support, psi2 (monomial k (coeff k q))).u =
            ∑ k ∈ q.support, (psi2 (monomial k (coeff k q))).u := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B2Big.add_u, ih]
        rw [hsu, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
          Finset.sum_eq_single m] at hc
        · rw [hpsi2_mon m _ (hnf m hm), if_pos ⟨hm2, hm3⟩] at hc
          dsimp at hc; rw [hcoeff_dc, if_pos ⟨rfl, rfl⟩] at hc; simpa using hc
        · intro k hk hkm
          rw [hpsi2_mon k _ (hnf k hk)]
          obtain ⟨hk0, hk1, hkb⟩ := hnf k hk
          rcases hkb with ⟨hk2, hk3⟩ | ⟨hk2, hk3, hk4⟩ | ⟨hk2, hk3⟩
          · rw [if_pos ⟨hk2, hk3⟩]; dsimp; rw [hcoeff_dc, if_neg]
            rintro ⟨h4, h5⟩; apply hkm; ext i; fin_cases i <;> dsimp <;> omega
          · rw [if_neg (by omega), if_pos hk2]; simp
          · rw [if_neg (by omega), if_neg (by omega)]; simp
        · intro h; exact (h hm).elim
      · have hc : (((psi2 q).v).coeff (m 2 - 1)).coeff (m 5) = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsv : (∑ k ∈ q.support, psi2 (monomial k (coeff k q))).v =
            ∑ k ∈ q.support, (psi2 (monomial k (coeff k q))).v := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B2Big.add_v, ih]
        rw [hsv, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
          Finset.sum_eq_single m] at hc
        · rw [hpsi2_mon m _ (hnf m hm), if_neg (by omega), if_pos hm2] at hc
          dsimp at hc; rw [hcoeff_dc, if_pos ⟨rfl, rfl⟩] at hc; simpa using hc
        · intro k hk hkm
          rw [hpsi2_mon k _ (hnf k hk)]
          obtain ⟨hk0, hk1, hkb⟩ := hnf k hk
          rcases hkb with ⟨hk2, hk3⟩ | ⟨hk2, hk3, hk4⟩ | ⟨hk2, hk3⟩
          · rw [if_pos ⟨hk2, hk3⟩]; simp
          · rw [if_neg (by omega), if_pos hk2]; dsimp; rw [hcoeff_dc, if_neg]
            rintro ⟨h2, h5⟩; apply hkm; ext i; fin_cases i <;> dsimp <;> omega
          · rw [if_neg (by omega), if_neg (by omega)]; simp
        · intro h; exact (h hm).elim
      · have hc : (((psi2 q).w).coeff (m 4)).coeff (m 5) = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsw : (∑ k ∈ q.support, psi2 (monomial k (coeff k q))).w =
            ∑ k ∈ q.support, (psi2 (monomial k (coeff k q))).w := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B2Big.add_w, ih]
        rw [hsw, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
          Finset.sum_eq_single m] at hc
        · rw [hpsi2_mon m _ (hnf m hm), if_neg (by omega), if_neg (by omega)] at hc
          dsimp at hc; rw [hcoeff_dc, if_pos ⟨rfl, rfl⟩] at hc; simpa using hc
        · intro k hk hkm
          rw [hpsi2_mon k _ (hnf k hk)]
          obtain ⟨hk0, hk1, hkb⟩ := hnf k hk
          rcases hkb with ⟨hk2, hk3⟩ | ⟨hk2, hk3, hk4⟩ | ⟨hk2, hk3⟩
          · rw [if_pos ⟨hk2, hk3⟩]; simp
          · rw [if_neg (by omega), if_pos hk2]; simp
          · rw [if_neg (by omega), if_neg (by omega)]; dsimp; rw [hcoeff_dc, if_neg]
            rintro ⟨h4, h5⟩; apply hkm; ext i; fin_cases i <;> dsimp <;> omega
        · intro h; exact (h hm).elim
    · exact (MvPolynomial.notMem_support_iff.mp hm).trans (coeff_zero m).symm

lemma reg_xC_sub_xF_on_B2Big : IsSMulRegular B2Big (psi2 (xC - xF)) := by
  have hval : psi2 (xC - xF) = ⟨Polynomial.X, -1, 0⟩ := by
    simp only [map_sub, psi2, xC, xF, aeval_X]; apply B2Big.ext <;> simp
  rw [hval]
  intro x y hxy
  have hdiff : (⟨Polynomial.X, -1, 0⟩ : B2Big) * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact hxy
  have hu : Polynomial.X * (x - y).u = 0 := congrArg B2Big.u hdiff
  have hu0 : (x - y).u = 0 := (mul_eq_zero.mp hu).resolve_left Polynomial.X_ne_zero
  have hv : -(Polynomial.X * (x - y).v) = 0 := by
    have := congrArg B2Big.v hdiff
    simp only [B2Big.mul_v, B2Big.zero_v, hu0, Polynomial.coeff_zero, map_zero, zero_mul,
      Polynomial.coeff_X_zero, add_zero, zero_add] at this
    simpa [mul_neg, neg_mul] using this
  have hv0 : (x - y).v = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hv)).resolve_left Polynomial.X_ne_zero
  have hw : Polynomial.X * (x - y).w = 0 := by
    have := congrArg B2Big.w hdiff
    simp only [B2Big.mul_w, B2Big.zero_w, hu0, hv0, Polynomial.coeff_zero, Polynomial.divX_zero,
      map_zero, mul_zero, zero_mul, add_zero] at this
    exact this
  have hw0 : (x - y).w = 0 := (mul_eq_zero.mp hw).resolve_left Polynomial.X_ne_zero
  have h0 : x - y = 0 := B2Big.ext hu0 hv0 hw0
  exact sub_eq_zero.mp h0

/-! #### Step 3: `ker psi3 = J3`, hence `d` is regular on `P6 ⧸ J3` -/

structure B3Big where
  p : Polynomial ℂ
  q : Polynomial ℂ
  r : Polynomial ℂ

namespace B3Big
lemma ext {x y : B3Big} (hp : x.p = y.p) (hq : x.q = y.q) (hr : x.r = y.r) : x = y := by
  cases x; cases y; congr
noncomputable instance : Zero B3Big := ⟨⟨0, 0, 0⟩⟩
noncomputable instance : One B3Big := ⟨⟨1, 0, 0⟩⟩
noncomputable instance : Add B3Big := ⟨fun x y => ⟨x.p + y.p, x.q + y.q, x.r + y.r⟩⟩
noncomputable instance : Neg B3Big := ⟨fun x => ⟨-x.p, -x.q, -x.r⟩⟩
noncomputable instance : Sub B3Big := ⟨fun x y => ⟨x.p - y.p, x.q - y.q, x.r - y.r⟩⟩
noncomputable instance : Mul B3Big :=
  ⟨fun x y => ⟨x.p * y.p, x.p * y.q + y.p * x.q, x.p * y.r + y.p * x.r + Polynomial.X * x.q * y.q⟩⟩
@[simp] lemma zero_p : (0 : B3Big).p = 0 := rfl
@[simp] lemma zero_q : (0 : B3Big).q = 0 := rfl
@[simp] lemma zero_r : (0 : B3Big).r = 0 := rfl
@[simp] lemma one_p : (1 : B3Big).p = 1 := rfl
@[simp] lemma one_q : (1 : B3Big).q = 0 := rfl
@[simp] lemma one_r : (1 : B3Big).r = 0 := rfl
@[simp] lemma add_p (x y : B3Big) : (x + y).p = x.p + y.p := rfl
@[simp] lemma add_q (x y : B3Big) : (x + y).q = x.q + y.q := rfl
@[simp] lemma add_r (x y : B3Big) : (x + y).r = x.r + y.r := rfl
@[simp] lemma neg_p (x : B3Big) : (-x).p = -x.p := rfl
@[simp] lemma neg_q (x : B3Big) : (-x).q = -x.q := rfl
@[simp] lemma neg_r (x : B3Big) : (-x).r = -x.r := rfl
@[simp] lemma sub_p (x y : B3Big) : (x - y).p = x.p - y.p := rfl
@[simp] lemma sub_q (x y : B3Big) : (x - y).q = x.q - y.q := rfl
@[simp] lemma sub_r (x y : B3Big) : (x - y).r = x.r - y.r := rfl
@[simp] lemma mul_p (x y : B3Big) : (x * y).p = x.p * y.p := rfl
@[simp] lemma mul_q (x y : B3Big) : (x * y).q = x.p * y.q + y.p * x.q := rfl
@[simp] lemma mul_r (x y : B3Big) :
    (x * y).r = x.p * y.r + y.p * x.r + Polynomial.X * x.q * y.q := rfl
noncomputable instance : CommRing B3Big where
  add_assoc a b c := by apply B3Big.ext <;> simp <;> ring
  zero_add a := by apply B3Big.ext <;> simp
  add_zero a := by apply B3Big.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply B3Big.ext <;> simp
  add_comm a b := by apply B3Big.ext <;> simp <;> ring
  mul_assoc a b c := by apply B3Big.ext <;> simp <;> ring
  one_mul a := by apply B3Big.ext <;> simp
  mul_one a := by apply B3Big.ext <;> simp
  left_distrib a b c := by apply B3Big.ext <;> simp <;> ring
  right_distrib a b c := by apply B3Big.ext <;> simp <;> ring
  zero_mul a := by apply B3Big.ext <;> simp
  mul_zero a := by apply B3Big.ext <;> simp
  mul_comm a b := by apply B3Big.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply B3Big.ext <;> simp <;> ring
noncomputable def ofℂ : ℂ →+* B3Big where
  toFun c := ⟨Polynomial.C c, 0, 0⟩
  map_one' := by apply B3Big.ext <;> simp
  map_mul' _ _ := by apply B3Big.ext <;> simp
  map_zero' := by apply B3Big.ext <;> simp
  map_add' _ _ := by apply B3Big.ext <;> simp
noncomputable instance : Algebra ℂ B3Big := RingHom.toAlgebra ofℂ
@[simp] lemma algebraMap_p (c : ℂ) : (algebraMap ℂ B3Big c).p = Polynomial.C c := rfl
@[simp] lemma algebraMap_q (c : ℂ) : (algebraMap ℂ B3Big c).q = 0 := rfl
@[simp] lemma algebraMap_r (c : ℂ) : (algebraMap ℂ B3Big c).r = 0 := rfl
end B3Big

noncomputable def psi3 : P6 →ₐ[ℂ] B3Big :=
  MvPolynomial.aeval fun i : Fin 6 =>
    match i with
    | 0 => 0 | 1 => ⟨0, 0, 1⟩ | 2 => ⟨0, 1, 0⟩
    | 3 => ⟨0, 0, 1⟩ | 4 => ⟨0, 1, 0⟩ | 5 => ⟨Polynomial.X, 0, 0⟩

lemma J3_le_ker_psi3 : J3 ≤ RingHom.ker psi3.toRingHom := by
  rw [J3, sup_le_iff]; constructor
  · rw [J2, sup_le_iff]; constructor
    · rw [J1, sup_le_iff]; constructor
      · rw [I6, Ideal.span_le]; intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;>
          · simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              map_sub, map_mul, psi3, xB, xE, xF, xA, xC, xD, aeval_X]
            apply B3Big.ext <;> simp
      · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
        simp [RingHom.mem_ker, psi3, xB]
    · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
      simp [RingHom.mem_ker, psi3, xA, xE]
  · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
    simp [RingHom.mem_ker, psi3, xC, xF]

lemma b3Big_pow_d (k : ℕ) : (⟨Polynomial.X, 0, 0⟩ : B3Big) ^ k = ⟨Polynomial.X ^ k, 0, 0⟩ := by
  induction k with
  | zero => apply B3Big.ext <;> simp
  | succ k ih => rw [pow_succ, ih]; apply B3Big.ext <;> simp [pow_succ]

lemma ker_psi3_eq_J3 : RingHom.ker psi3.toRingHom = J3 := by
  have hb : xB ∈ J3 :=
    Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  have hae_sub : xA - xE ∈ J3 := Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hcf_sub : xC - xF ∈ J3 := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hae_mul : xA * xE ∈ J3 := by
    have h1 : xB * xC - xA * xE ∈ J3 :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp))))
    rw [show xA * xE = xB * xC - (xB * xC - xA * xE) by ring]
    exact J3.sub_mem (J3.mul_mem_right _ hb) h1
  have ha2 : xA * xA ∈ J3 := by
    rw [show xA * xA = xA * (xA - xE) + xA * xE by ring]
    exact J3.add_mem (J3.mul_mem_left _ hae_sub) hae_mul
  have haf : xA * xF ∈ J3 := by
    have h1 : xB * xD - xA * xF ∈ J3 :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp))))
    rw [show xA * xF = xB * xD - (xB * xD - xA * xF) by ring]
    exact J3.sub_mem (J3.mul_mem_right _ hb) h1
  have hac : xA * xC ∈ J3 := by
    rw [show xA * xC = xA * (xC - xF) + xA * xF by ring]
    exact J3.add_mem (J3.mul_mem_left _ hcf_sub) haf
  have had_c2 : xA * xD - xC * xC ∈ J3 := by
    have h1 : xE * xD - xF * xC ∈ J3 :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp))))
    rw [show xA * xD - xC * xC = (xA - xE) * xD + (xE * xD - xF * xC) - (xC - xF) * xC by ring]
    exact J3.sub_mem (J3.add_mem (J3.mul_mem_right _ hae_sub) h1) (J3.mul_mem_right _ hcf_sub)
  let NF3 : (Fin 6 →₀ ℕ) → Prop := fun m =>
    m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧
    ((m 3 = 0 ∧ m 4 = 0) ∨ (m 3 = 0 ∧ m 4 = 1) ∨ (m 3 = 1 ∧ m 4 = 0))
  apply ker_eq_of_nf psi3 J3 NF3 J3_le_ker_psi3
  · intro m
    by_cases h0 : 0 < m 0
    · exact Or.inl (monomial_mem_of_var_mem h0 hb)
    · have hm0 : m 0 = 0 := by omega
      clear h0
      generalize hw : 2 * m 1 + 2 * m 2 + m 4 = w
      induction w using Nat.strong_induction_on generalizing m with
      | h w ih =>
        by_cases h1 : 0 < m 1
        · let m1 := m - Finsupp.single 1 1 + Finsupp.single 3 1
          have hw1 : 2 * m1 1 + 2 * m1 2 + m1 4 < w := by simp [m1]; omega
          have hstep := monomial_sub_replace_var h1 hae_sub
          rcases ih _ hw1 m1 (by simp [m1, hm0]) rfl with hmem | ⟨m', hnf, hmem⟩
          · left
            rw [show monomial m (1 : ℂ) = (monomial m 1 - monomial m1 1) + monomial m1 1 by ring]
            exact J3.add_mem hstep hmem
          · right; refine ⟨m', hnf, ?_⟩
            rw [show monomial m (1 : ℂ) - monomial m' 1 =
              (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
            exact J3.add_mem hstep hmem
        · by_cases h2 : 0 < m 2
          · let m1 := m - Finsupp.single 2 1 + Finsupp.single 4 1
            have hw1 : 2 * m1 1 + 2 * m1 2 + m1 4 < w := by simp [m1]; omega
            have hstep := monomial_sub_replace_var h2 hcf_sub
            rcases ih _ hw1 m1 (by simp [m1, hm0]) rfl with hmem | ⟨m', hnf, hmem⟩
            · left
              rw [show monomial m (1 : ℂ) =
                (monomial m 1 - monomial m1 1) + monomial m1 1 by ring]
              exact J3.add_mem hstep hmem
            · right; refine ⟨m', hnf, ?_⟩
              rw [show monomial m (1 : ℂ) - monomial m' 1 =
                (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
              exact J3.add_mem hstep hmem
          · have hm1 : m 1 = 0 := by omega
            have hm2 : m 2 = 0 := by omega
            by_cases h3ge2 : 2 ≤ m 3
            · exact Or.inl (monomial_mem_of_sq_mem h3ge2 ha2)
            · by_cases h34 : 0 < m 3 ∧ 0 < m 4
              · exact Or.inl (monomial_mem_of_mul_mem (by decide) h34.1 h34.2 hac)
              · by_cases h4ge2 : 2 ≤ m 4
                · let r := m - Finsupp.single 4 2
                  let m1 := r + Finsupp.single 3 1 + Finsupp.single 5 1
                  have hw1 : 2 * m1 1 + 2 * m1 2 + m1 4 < w := by simp [m1, r, hm1, hm2]; omega
                  have hr : r + Finsupp.single 4 1 + Finsupp.single 4 1 = m := by
                    ext k; fin_cases k <;> simp [r] <;> omega
                  have hstep : monomial m (1 : ℂ) - monomial m1 1 ∈ J3 := by
                    have : monomial m (1 : ℂ) - monomial m1 1 =
                        -(monomial r 1 * (xA * xD - xC * xC)) := by
                      simp only [m1, xA, xD, xC, X, mul_sub, monomial_mul, mul_one, ← add_assoc, hr]
                      ring
                    rw [this]; exact J3.neg_mem (J3.mul_mem_left _ had_c2)
                  rcases ih _ hw1 m1 (by simp [m1, r, hm0]) rfl with hmem | ⟨m', hnf, hmem⟩
                  · left
                    rw [show monomial m (1 : ℂ) =
                      (monomial m 1 - monomial m1 1) + monomial m1 1 by ring]
                    exact J3.add_mem hstep hmem
                  · right; refine ⟨m', hnf, ?_⟩
                    rw [show monomial m (1 : ℂ) - monomial m' 1 =
                      (monomial m 1 - monomial m1 1) + (monomial m1 1 - monomial m' 1) by ring]
                    exact J3.add_mem hstep hmem
                · right; refine ⟨m, ⟨hm0, hm1, hm2, ?_⟩, by simp⟩; omega
  · have hpsi3_mon : ∀ (m : Fin 6 →₀ ℕ) (c : ℂ), NF3 m →
        psi3 (monomial m c) =
          if m 3 = 0 ∧ m 4 = 0 then ⟨Polynomial.C c * Polynomial.X ^ m 5, 0, 0⟩
          else if m 4 = 1 then ⟨0, Polynomial.C c * Polynomial.X ^ m 5, 0⟩
          else ⟨0, 0, Polynomial.C c * Polynomial.X ^ m 5⟩ := by
      intro m c ⟨hm0, hm1, hm2, hbr⟩
      rw [monomial_eq, map_mul, psi3, aeval_C, Finsupp.prod, map_prod]
      have hprod : (∏ i ∈ m.support, psi3 (X i ^ m i)) = ∏ i : Fin 6, (psi3 (X i)) ^ m i := by
        rw [← Finset.prod_subset (Finset.subset_univ m.support)]
        · exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
        · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
      change algebraMap ℂ B3Big c * (∏ i ∈ m.support, psi3 (X i ^ m i)) = _
      rw [hprod, Fin.prod_univ_six]
      simp only [psi3, aeval_X, hm0, hm1, hm2, pow_zero, one_mul, b3Big_pow_d]
      rcases hbr with ⟨hm3, hm4⟩ | ⟨hm3, hm4⟩ | ⟨hm3, hm4⟩
      · rw [if_pos ⟨hm3, hm4⟩, hm3, hm4]; apply B3Big.ext <;> simp
      · rw [if_neg (by omega), if_pos hm4, hm3, hm4]
        apply B3Big.ext <;> simp [mul_comm, mul_left_comm]
      · rw [if_neg (by omega), if_neg (by omega), hm3, hm4]
        apply B3Big.ext <;> simp [mul_comm, mul_left_comm]
    intro q hnf hq
    ext m
    by_cases hm : m ∈ q.support
    · obtain ⟨hm0, hm1, hm2, hbr⟩ := hnf m hm
      rcases hbr with ⟨hm3, hm4⟩ | ⟨hm3, hm4⟩ | ⟨hm3, hm4⟩
      · have hc : (psi3 q).p.coeff (m 5) = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsp : (∑ k ∈ q.support, psi3 (monomial k (coeff k q))).p =
            ∑ k ∈ q.support, (psi3 (monomial k (coeff k q))).p := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B3Big.add_p, ih]
        rw [hsp, Polynomial.finsetSum_coeff, Finset.sum_eq_single m] at hc
        · rw [hpsi3_mon m _ (hnf m hm), if_pos ⟨hm3, hm4⟩] at hc; simpa using hc
        · intro k hk hkm
          rw [hpsi3_mon k _ (hnf k hk)]
          obtain ⟨hk0, hk1, hk2, hkb⟩ := hnf k hk
          rcases hkb with ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩
          · rw [if_pos ⟨hk3, hk4⟩]; dsimp; rw [Polynomial.coeff_C_mul_X_pow, if_neg]
            intro h5; apply hkm; ext i; fin_cases i <;> dsimp <;> omega
          · rw [if_neg (by omega), if_pos hk4]; simp
          · rw [if_neg (by omega), if_neg (by omega)]; simp
        · intro h; exact (h hm).elim
      · have hc : (psi3 q).q.coeff (m 5) = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsq : (∑ k ∈ q.support, psi3 (monomial k (coeff k q))).q =
            ∑ k ∈ q.support, (psi3 (monomial k (coeff k q))).q := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B3Big.add_q, ih]
        rw [hsq, Polynomial.finsetSum_coeff, Finset.sum_eq_single m] at hc
        · rw [hpsi3_mon m _ (hnf m hm), if_neg (by omega), if_pos hm4] at hc; simpa using hc
        · intro k hk hkm
          rw [hpsi3_mon k _ (hnf k hk)]
          obtain ⟨hk0, hk1, hk2, hkb⟩ := hnf k hk
          rcases hkb with ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩
          · rw [if_pos ⟨hk3, hk4⟩]; simp
          · rw [if_neg (by omega), if_pos hk4]; dsimp; rw [Polynomial.coeff_C_mul_X_pow, if_neg]
            intro h5; apply hkm; ext i; fin_cases i <;> dsimp <;> omega
          · rw [if_neg (by omega), if_neg (by omega)]; simp
        · intro h; exact (h hm).elim
      · have hc : (psi3 q).r.coeff (m 5) = 0 := by rw [hq]; simp
        rw [q.as_sum, map_sum] at hc
        have hsr : (∑ k ∈ q.support, psi3 (monomial k (coeff k q))).r =
            ∑ k ∈ q.support, (psi3 (monomial k (coeff k q))).r := by
          clear hc; induction q.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B3Big.add_r, ih]
        rw [hsr, Polynomial.finsetSum_coeff, Finset.sum_eq_single m] at hc
        · rw [hpsi3_mon m _ (hnf m hm), if_neg (by omega), if_neg (by omega)] at hc; simpa using hc
        · intro k hk hkm
          rw [hpsi3_mon k _ (hnf k hk)]
          obtain ⟨hk0, hk1, hk2, hkb⟩ := hnf k hk
          rcases hkb with ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩ | ⟨hk3, hk4⟩
          · rw [if_pos ⟨hk3, hk4⟩]; simp
          · rw [if_neg (by omega), if_pos hk4]; simp
          · rw [if_neg (by omega), if_neg (by omega)]; dsimp
            rw [Polynomial.coeff_C_mul_X_pow, if_neg]
            intro h5; apply hkm; ext i; fin_cases i <;> dsimp <;> omega
        · intro h; exact (h hm).elim
    · exact (MvPolynomial.notMem_support_iff.mp hm).trans (coeff_zero m).symm

lemma reg_xD_on_B3Big : IsSMulRegular B3Big (psi3 xD) := by
  have hval : psi3 xD = ⟨Polynomial.X, 0, 0⟩ := by simp [psi3, xD]
  rw [hval]
  intro x y hxy
  have hdiff : (⟨Polynomial.X, 0, 0⟩ : B3Big) * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact hxy
  have hp : (x - y).p = 0 :=
    (mul_eq_zero.mp (congrArg B3Big.p hdiff)).resolve_left Polynomial.X_ne_zero
  have hq : (x - y).q = 0 := by
    have := congrArg B3Big.q hdiff
    simp only [B3Big.mul_q, B3Big.zero_q, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
  have hr : (x - y).r = 0 := by
    have := congrArg B3Big.r hdiff
    simp only [B3Big.mul_r, B3Big.zero_r, mul_zero, zero_mul, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
  exact sub_eq_zero.mp (B3Big.ext hp hq hr)

/-! #### Step 4: `psi4 : P6 →ₐ[ℂ] B4Ring` is surjective with kernel `J4` -/

noncomputable def psi4 : P6 →ₐ[ℂ] B4Ring :=
  MvPolynomial.aeval fun i : Fin 6 =>
    match i with
    | 0 => 0 | 1 => ⟨0, 1, 0⟩ | 2 => ⟨0, 0, 1⟩
    | 3 => ⟨0, 1, 0⟩ | 4 => ⟨0, 0, 1⟩ | 5 => 0

lemma psi4_surjective : Function.Surjective psi4 := by
  intro b
  refine ⟨C b.c0 + C b.ca * xA + C b.cc * xC, ?_⟩
  simp only [map_add, map_mul, psi4, aeval_C, xA, xC, aeval_X]
  apply B4Ring.ext <;> simp [Algebra.algebraMap_eq_smul_one, B4Ring.ofℂ]

lemma ker_psi4_eq_J4 : RingHom.ker psi4.toRingHom = J4 := by
  have hJ4 : J4 ≤ RingHom.ker psi4.toRingHom := by
    rw [J4, sup_le_iff]; constructor
    · rw [J3, sup_le_iff]; constructor
      · rw [J2, sup_le_iff]; constructor
        · rw [J1, sup_le_iff]; constructor
          · rw [I6, Ideal.span_le]; intro p hp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with rfl | rfl | rfl <;>
              · simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                  map_sub, map_mul, psi4, xB, xE, xF, xA, xC, xD, aeval_X]
                apply B4Ring.ext <;> simp
          · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
            simp [RingHom.mem_ker, psi4, xB]
        · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
          simp [RingHom.mem_ker, psi4, xA, xE]
      · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
        simp [RingHom.mem_ker, psi4, xC, xF]
    · rw [Ideal.span_le]; intro p hp; rw [Set.mem_singleton_iff.mp hp]
      simp [RingHom.mem_ker, psi4, xD]
  apply le_antisymm _ hJ4
  intro p hp
  have hd : xD ∈ J4 := Ideal.mem_sup_right (Ideal.subset_span rfl)
  let b := psi3 p
  have hpsi4_eq_psi3 : ∀ q : P6,
      psi4 q = ⟨(psi3 q).p.coeff 0, (psi3 q).r.coeff 0, (psi3 q).q.coeff 0⟩ := by
    intro q
    let ev0 : B3Big →ₐ[ℂ] B4Ring :=
      { toFun := fun x => ⟨x.p.coeff 0, x.r.coeff 0, x.q.coeff 0⟩
        map_one' := by apply B4Ring.ext <;> simp
        map_mul' := fun x y => by apply B4Ring.ext <;> simp <;> ring
        map_zero' := by apply B4Ring.ext <;> simp
        map_add' := fun x y => by apply B4Ring.ext <;> simp
        commutes' := fun c => by apply B4Ring.ext <;> simp }
    change psi4 q = ev0.comp psi3 q
    have hcomp : psi4 = ev0.comp psi3 := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> apply B4Ring.ext <;> simp [psi4, psi3, ev0]
    rw [hcomp]
  have hb0 : b.p.coeff 0 = 0 ∧ b.q.coeff 0 = 0 ∧ b.r.coeff 0 = 0 := by
    have h4 : psi4 p = 0 := hp
    rw [hpsi4_eq_psi3 p] at h4
    exact ⟨congrArg B4Ring.c0 h4, congrArg B4Ring.cc h4, congrArg B4Ring.ca h4⟩
  have hpsi3_aeval : ∀ f : Polynomial ℂ, psi3 (Polynomial.aeval xD f) = ⟨f, 0, 0⟩ := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]; apply B3Big.ext <;> simp
    | monomial k r =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes]
      have hxD : psi3 xD = ⟨Polynomial.X, 0, 0⟩ := by simp [psi3, xD]
      rw [hxD, b3Big_pow_d]
      apply B3Big.ext <;> simp [Polynomial.C_mul_X_pow_eq_monomial]
  let qD : P6 :=
    Polynomial.aeval xD b.p.divX + Polynomial.aeval xD b.q.divX * xC +
    Polynomial.aeval xD b.r.divX * xA
  have hpsi3_d : psi3 (xD * qD) = b := by
    simp only [qD, map_mul, map_add, hpsi3_aeval]
    have hxD : psi3 xD = ⟨Polynomial.X, 0, 0⟩ := by simp [psi3, xD]
    have hxC : psi3 xC = ⟨0, 1, 0⟩ := by simp [psi3, xC]
    have hxA : psi3 xA = ⟨0, 0, 1⟩ := by simp [psi3, xA]
    rw [hxD, hxC, hxA]
    apply B3Big.ext
    · simpa [hb0.1] using Polynomial.X_mul_divX_add b.p
    · simpa [hb0.2.1] using Polynomial.X_mul_divX_add b.q
    · simpa [hb0.2.2] using Polynomial.X_mul_divX_add b.r
  have hsub_J3 : p - xD * qD ∈ J3 := by
    rw [← ker_psi3_eq_J3, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, hpsi3_d, sub_self]
  rw [show p = (p - xD * qD) + xD * qD by ring]
  exact J4.add_mem (Ideal.mem_sup_left hsub_J3) (J4.mul_mem_right _ hd)

/-! #### Step 5: Localization `A6` of `R6` at origin has regular sequence `(b, a-e, c-f, d)` and
quotient `≃ₐ[ℂ] B4Ring`! -/

noncomputable def eval0R6 : R6 →+* ℂ :=
  Ideal.Quotient.lift I6 (MvPolynomial.eval (0 : Fin 6 → ℂ)) (fun p hp => by
    have : MvPolynomial.eval (0 : Fin 6 → ℂ) p = (psi4 p).c0 := by
      let ev0 : B4Ring →+* ℂ :=
        { toFun := B4Ring.c0, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      have h : MvPolynomial.eval (0 : Fin 6 → ℂ) = ev0.comp psi4.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ev0, B4Ring.ofℂ]
        · intro i; fin_cases i <;> simp [ev0, psi4]
      rw [h]; rfl
    rw [this]
    have h4 : p ∈ J4 :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left hp)))
    rw [← ker_psi4_eq_J4] at h4
    have h4' : psi4 p = 0 := h4
    rw [h4']; rfl)

noncomputable def S6 : Submonoid R6 :=
  (nonZeroDivisors ℂ).comap eval0R6.toMonoidHom


/-- Transfer regularity of `x : P6` on `P6 ⧸ J` (`I6 ≤ J`) to any localization `A` of `R6`. -/
lemma reg_on_loc_quot (A : Type) [CommRing A] [Algebra R6 A] [IsLocalization S6 A]
    (J : Ideal P6) (hIJ : I6 ≤ J) (x : P6)
    (hreg : IsSMulRegular (P6 ⧸ J) (Ideal.Quotient.mk J x)) :
    let qI : P6 →+* A := (algebraMap R6 A).comp (Ideal.Quotient.mk I6)
    IsSMulRegular (A ⧸ Ideal.map qI J) (Ideal.Quotient.mk (Ideal.map qI J) (qI x)) := by
  intro qI u v huv
  have hdiff : Ideal.Quotient.mk (Ideal.map qI J) (qI x) * (u - v) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact huv
  suffices h0 : u - v = 0 by exact sub_eq_zero.mp h0
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (u - v)
  rw [← hz] at hdiff ⊢
  obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective S6 z
  dsimp only at hzs; subst hzs
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hdiff
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hmap : Ideal.map qI J = Ideal.map (algebraMap R6 A) (Ideal.map (Ideal.Quotient.mk I6) J) :=
    (Ideal.map_map (Ideal.Quotient.mk I6) (algebraMap R6 A)).symm
  rw [hmap] at hdiff ⊢
  rw [IsLocalization.mem_map_algebraMap_iff S6 A] at hdiff ⊢
  obtain ⟨⟨y, t⟩, hyt⟩ := hdiff
  -- hyt : qI x * mk' A (mk I6 p) s * algebraMap R6 A t = algebraMap R6 A y
  have hmul_mk : qI x * IsLocalization.mk' A (Ideal.Quotient.mk I6 p) s =
      IsLocalization.mk' A (Ideal.Quotient.mk I6 (x * p)) s := by
    change algebraMap R6 A (Ideal.Quotient.mk I6 x) * _ = _
    rw [← IsLocalization.mk'_one (M := S6) A (Ideal.Quotient.mk I6 x),
      ← IsLocalization.mk'_mul, one_mul, map_mul]
  rw [hmul_mk] at hyt
  have hyt2 : IsLocalization.mk' A ((t : R6) * Ideal.Quotient.mk I6 (x * p)) s =
      IsLocalization.mk' A y.1 (1 : S6) := by
    rw [IsLocalization.mk'_one, ← hyt, mul_comm (IsLocalization.mk' A _ s),
      ← IsLocalization.mk'_one (M := S6) A (t : R6), ← IsLocalization.mk'_mul, one_mul]
  rw [IsLocalization.eq] at hyt2
  obtain ⟨c, hc⟩ := hyt2
  obtain ⟨t_p, ht_p⟩ := Ideal.Quotient.mk_surjective (t : R6)
  obtain ⟨c_p, hc_p⟩ := Ideal.Quotient.mk_surjective (c : R6)
  obtain ⟨s_p, hs_p⟩ := Ideal.Quotient.mk_surjective (s : R6)
  have hy_mem : ∃ y_p ∈ J, Ideal.Quotient.mk I6 y_p = y.1 := by
    have hy' : y.1 ∈ Ideal.map (Ideal.Quotient.mk I6) J := y.2
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy'
    exact hy'
  obtain ⟨y_p, hy_p, hy_eq⟩ := hy_mem
  have hR6_eq : Ideal.Quotient.mk I6 (c_p * t_p * x * p) =
      Ideal.Quotient.mk I6 (c_p * s_p * y_p) := by
    have hc' : (c : R6) * ((t : R6) * Ideal.Quotient.mk I6 (x * p)) =
        (c : R6) * ((s : R6) * y.1) := by
      simpa only [OneMemClass.coe_one, one_mul] using hc
    rw [← hc_p, ← ht_p, ← hs_p, ← hy_eq] at hc'
    simpa only [map_mul, mul_assoc] using hc'
  have hdiff_I6 : c_p * t_p * x * p - c_p * s_p * y_p ∈ I6 :=
    Ideal.Quotient.eq.mp hR6_eq
  have hJ_mem : c_p * t_p * x * p ∈ J := by
    have h1 : c_p * t_p * x * p - c_p * s_p * y_p ∈ J := hIJ hdiff_I6
    have h2 : c_p * s_p * y_p ∈ J := J.mul_mem_left _ hy_p
    rw [show c_p * t_p * x * p = (c_p * t_p * x * p - c_p * s_p * y_p) + c_p * s_p * y_p by ring]
    exact J.add_mem h1 h2
  have hx_mul : Ideal.Quotient.mk J x * Ideal.Quotient.mk J (c_p * t_p * p) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hJ_mem
  have hctp_J : c_p * t_p * p ∈ J := by
    have : Ideal.Quotient.mk J (c_p * t_p * p) = 0 := hreg (hx_mul.trans (mul_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  refine ⟨⟨⟨Ideal.Quotient.mk I6 (c_p * t_p * p), Ideal.mem_map_of_mem _ hctp_J⟩, c * t * s⟩, ?_⟩
  rw [show algebraMap R6 A (c * t * s : S6) =
    algebraMap R6 A (s : R6) * algebraMap R6 A ((c : R6) * (t : R6)) by
      simp only [Submonoid.coe_mul, map_mul]; ring,
    ← mul_assoc, IsLocalization.mk'_spec, ← map_mul]
  congr 1
  rw [← hc_p, ← ht_p, ← map_mul, ← map_mul]
  congr 1; ring

/-- Final theorem of Checkpoint 2: any localization `A` of `R6` at `S6` has the 4-element regular
sequence `(xB, xA-xE, xC-xF, xD)` with quotient `≃ₐ[ℂ] B4Ring`! -/
noncomputable def qI6 (A : Type) [CommRing A] [Algebra ℂ A] [Algebra R6 A] [IsScalarTower ℂ R6 A] :
    P6 →ₐ[ℂ] A :=
  (IsScalarTower.toAlgHom ℂ R6 A).comp (Ideal.Quotient.mkₐ ℂ I6)

lemma loc_regSeq4_and_B4 (A : Type) [CommRing A] [Algebra ℂ A] [Algebra R6 A] [IsScalarTower ℂ R6 A]
    [IsLocalization S6 A] :
    let x₁ := qI6 A xB
    let x₂ := qI6 A (xA - xE)
    let x₃ := qI6 A (xC - xF)
    let x₄ := qI6 A xD
    let I₁ : Ideal A := Ideal.span {x₁}
    let I₂ : Ideal A := I₁ ⊔ Ideal.span {x₂}
    let I₃ : Ideal A := I₂ ⊔ Ideal.span {x₃}
    let I₄ : Ideal A := I₃ ⊔ Ideal.span {x₄}
    IsSMulRegular A x₁ ∧
    IsSMulRegular (A ⧸ I₁) x₂ ∧
    IsSMulRegular (A ⧸ I₂) x₃ ∧
    IsSMulRegular (A ⧸ I₃) x₄ ∧
    Nonempty ((A ⧸ I₄) ≃ₐ[ℂ] B4Ring) := by
  intro x₁ x₂ x₃ x₄ I₁ I₂ I₃ I₄
  have hmap_I6 : Ideal.map (qI6 A).toRingHom I6 = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro p hp
    simp [qI6, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  have hI₁ : I₁ = Ideal.map (qI6 A).toRingHom J1 := by
    rw [J1, Ideal.map_sup, hmap_I6, bot_sup_eq, Ideal.map_span, Set.image_singleton]; rfl
  have hI₂ : I₂ = Ideal.map (qI6 A).toRingHom J2 := by
    rw [J2, Ideal.map_sup, ← hI₁, Ideal.map_span, Set.image_singleton]; rfl
  have hI₃ : I₃ = Ideal.map (qI6 A).toRingHom J3 := by
    rw [J3, Ideal.map_sup, ← hI₂, Ideal.map_span, Set.image_singleton]; rfl
  have hI₄ : I₄ = Ideal.map (qI6 A).toRingHom J4 := by
    rw [J4, Ideal.map_sup, ← hI₃, Ideal.map_span, Set.image_singleton]; rfl
  have reg_via_ker : ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      (φ : P6 →ₐ[ℂ] R) (J : Ideal P6) (x : P6),
      RingHom.ker φ.toRingHom = J → IsSMulRegular R (φ x) →
      IsSMulRegular (P6 ⧸ J) (Ideal.Quotient.mk J x) := by
    intro R _ _ φ J x hker hreg
    let liftφ : (P6 ⧸ J) →+* R := Ideal.Quotient.lift J φ.toRingHom (fun p hp => by
      rw [← hker, RingHom.mem_ker] at hp; exact hp)
    have hinj : Function.Injective liftφ := by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← hker, RingHom.mem_ker]; exact hq)
    intro u v huv
    apply hinj; apply hreg
    change liftφ (Ideal.Quotient.mk J x) * liftφ u = liftφ (Ideal.Quotient.mk J x) * liftφ v
    have huv' : Ideal.Quotient.mk J x * u = Ideal.Quotient.mk J x * v := huv
    rw [← map_mul, ← map_mul, huv']
  have hr0 : IsSMulRegular (P6 ⧸ I6) (Ideal.Quotient.mk I6 xB) :=
    reg_via_ker segreHom I6 xB ker_segreHom_eq_I6 (by
      intro u v huv
      have hne : segreHom xB ≠ 0 := by
        simp only [segreHom, xB, aeval_X]
        exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
      exact mul_left_cancel₀ hne huv)
  have hr1 : IsSMulRegular (P6 ⧸ J1) (Ideal.Quotient.mk J1 (xA - xE)) :=
    reg_via_ker psi1 J1 (xA - xE) ker_psi1_eq_J1 reg_xA_sub_xE_on_B1Big
  have hr2 : IsSMulRegular (P6 ⧸ J2) (Ideal.Quotient.mk J2 (xC - xF)) :=
    reg_via_ker psi2 J2 (xC - xF) ker_psi2_eq_J2 reg_xC_sub_xF_on_B2Big
  have hr3 : IsSMulRegular (P6 ⧸ J3) (Ideal.Quotient.mk J3 xD) :=
    reg_via_ker psi3 J3 xD ker_psi3_eq_J3 reg_xD_on_B3Big
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 := reg_on_loc_quot A I6 le_rfl xB hr0
    dsimp only at h0
    have hqI_eq : (algebraMap R6 A).comp (Ideal.Quotient.mk I6) = (qI6 A).toRingHom := rfl
    rw [hqI_eq, hmap_I6] at h0
    intro u v huv
    let e := RingEquiv.quotientBot A
    apply e.symm.injective
    apply h0
    change Ideal.Quotient.mk ⊥ x₁ * Ideal.Quotient.mk ⊥ u =
      Ideal.Quotient.mk ⊥ x₁ * Ideal.Quotient.mk ⊥ v
    have huv' : x₁ * u = x₁ * v := huv
    rw [← map_mul, ← map_mul, huv']
  · rw [hI₁]; exact reg_on_loc_quot A J1 le_sup_left (xA - xE) hr1
  · rw [hI₂]; exact reg_on_loc_quot A J2 (le_trans le_sup_left le_sup_left) (xC - xF) hr2
  · rw [hI₃]
    exact reg_on_loc_quot A J3 (le_trans (le_trans le_sup_left le_sup_left) le_sup_left) xD hr3
  · let ψR6 : R6 →ₐ[ℂ] B4Ring :=
      Ideal.Quotient.liftₐ I6 psi4 (fun p hp => by
        have : p ∈ J4 :=
          Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left hp)))
        rw [← ker_psi4_eq_J4] at this; exact this)
    have hS6_unit : ∀ s : S6, IsUnit (ψR6.toRingHom s.1) := by
      intro ⟨s, hs⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
      apply B4Ring.isUnit_of_c0_ne_zero
      have hev : eval0R6 (Ideal.Quotient.mk I6 p) ≠ 0 := by
        have hs' : eval0R6 (Ideal.Quotient.mk I6 p) ∈ nonZeroDivisors ℂ := hs
        exact mem_nonZeroDivisors_iff_ne_zero.mp hs'
      have hc0 : (psi4 p).c0 = eval0R6 (Ideal.Quotient.mk I6 p) := by
        let ev0 : B4Ring →+* ℂ :=
          { toFun := B4Ring.c0, map_one' := rfl, map_mul' := fun _ _ => rfl,
            map_zero' := rfl, map_add' := fun _ _ => rfl }
        have h : MvPolynomial.eval (0 : Fin 6 → ℂ) = ev0.comp psi4.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [ev0]
          · intro i; fin_cases i <;> simp [ev0, psi4]
        change (psi4 p).c0 = MvPolynomial.eval (0 : Fin 6 → ℂ) p
        rw [h]; rfl
      rw [show (ψR6.toRingHom (Ideal.Quotient.mk I6 p)).c0 = (psi4 p).c0 from rfl, hc0]
      exact hev
    let ψA_rh : A →+* B4Ring := IsLocalization.lift (M := S6) (S := A) hS6_unit
    let ψA : A →ₐ[ℂ] B4Ring :=
      { toRingHom := ψA_rh
        commutes' := fun c => by
          change ψA_rh (algebraMap ℂ A c) = algebraMap ℂ B4Ring c
          rw [IsScalarTower.algebraMap_apply ℂ R6 A, IsLocalization.lift_eq]
          exact ψR6.commutes c }
    have hψA_qI6 : ∀ p : P6, ψA (qI6 A p) = psi4 p := by
      intro p
      change ψA_rh (algebraMap R6 A (Ideal.Quotient.mk I6 p)) = psi4 p
      rw [IsLocalization.lift_eq]; rfl
    have hker_ψA : RingHom.ker ψA.toRingHom = I₄ := by
      rw [hI₄]
      apply le_antisymm
      · intro z hz
        obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective S6 z
        dsimp only at hzs; subst hzs
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
        have hmul : ψA (IsLocalization.mk' A (Ideal.Quotient.mk I6 p) s) = 0 := hz
        have hp0 : psi4 p = 0 := by
          have hs_eq : IsLocalization.mk' A (Ideal.Quotient.mk I6 p) s * algebraMap R6 A s.1 =
              qI6 A p := IsLocalization.mk'_spec A (Ideal.Quotient.mk I6 p) s
          have := congrArg ψA hs_eq
          rw [map_mul, hmul, zero_mul, hψA_qI6] at this
          exact this.symm
        have hpJ4 : p ∈ J4 := by rw [← ker_psi4_eq_J4]; exact hp0
        have hqp : qI6 A p ∈ Ideal.map (qI6 A).toRingHom J4 := Ideal.mem_map_of_mem _ hpJ4
        have hloc : IsLocalization.mk' A (Ideal.Quotient.mk I6 p) s =
            IsLocalization.mk' A 1 s * qI6 A p := by
          have hq : qI6 A p = algebraMap R6 A (Ideal.Quotient.mk I6 p) := rfl
          rw [hq, ← IsLocalization.mk'_one (M := S6) A (Ideal.Quotient.mk I6 p),
            ← IsLocalization.mk'_mul, one_mul, mul_one]
        rw [hloc]
        exact (Ideal.map (qI6 A).toRingHom J4).mul_mem_left _ hqp
      · rw [Ideal.map_le_iff_le_comap]
        intro p hp
        change ψA (qI6 A p) = 0
        rw [hψA_qI6]
        rw [← ker_psi4_eq_J4] at hp
        exact hp
    have hsurj_ψA : Function.Surjective ψA := by
      intro b
      obtain ⟨p, rfl⟩ := psi4_surjective b
      exact ⟨qI6 A p, hψA_qI6 p⟩
    let liftQ : (A ⧸ I₄) →ₐ[ℂ] B4Ring :=
      Ideal.Quotient.liftₐ I₄ ψA (fun z hz => by rw [← hker_ψA] at hz; exact hz)
    have hbij : Function.Bijective liftQ := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_ψA ▸ hq)
      · intro b
        obtain ⟨z, rfl⟩ := hsurj_ψA b
        exact ⟨Ideal.Quotient.mk I₄ z, rfl⟩
    exact ⟨AlgEquiv.ofBijective liftQ hbij⟩

end RingTheory

/-! ### Section 1: Concrete `w5`, `y5`, and `IsMinimalInWRhoW 5 w5` -/

def w5 (i : ℤ) : ℤ := 5 * (i / 5) + 4 * (i % 5) - 6

def w0_5 (i : ℤ) : ℤ := 5 * (i / 5) + (4 - i % 5)

def y5 (i : ℤ) : ℤ :=
  5 * (i / 5) +
    if i % 5 = 0 then -2
    else if i % 5 = 1 then 2
    else if i % 5 = 2 then -1
    else if i % 5 = 3 then 6
    else 5

def y5_inv (r : ℤ) : ℤ :=
  5 * (r / 5) +
    if r % 5 = 0 then -1
    else if r % 5 = 1 then -2
    else if r % 5 = 2 then 1
    else if r % 5 = 3 then 5
    else 7

lemma y5_left_inv (i : ℤ) : y5_inv (y5 i) = i := by
  unfold y5 y5_inv
  split_ifs <;> omega

lemma y5_right_inv (r : ℤ) : y5 (y5_inv r) = r := by
  unfold y5 y5_inv
  split_ifs <;> omega

lemma y5_isAffinePerm : IsAffinePerm 5 y5 := by
  refine ⟨⟨Function.LeftInverse.injective y5_left_inv,
           Function.RightInverse.surjective y5_right_inv⟩, ?_⟩
  intro i
  simp only [Nat.cast_ofNat]
  unfold y5
  have hd : (i + 5) / 5 = i / 5 + 1 := by omega
  have hm : (i + 5) % 5 = i % 5 := by omega
  rw [hd, hm]; ring

lemma sum_y5_eq_sum_w5 : (∑ j : Fin 5, y5 (j : ℤ)) = ∑ j : Fin 5, w5 (j : ℤ) := by
  decide

lemma w0_5_isFiniteWeyl : IsFiniteWeyl 5 w0_5 := by
  have hinv : ∀ i : ℤ, w0_5 (w0_5 i) = i := by
    intro i; unfold w0_5; omega
  refine ⟨⟨⟨Function.LeftInverse.injective hinv, Function.RightInverse.surjective hinv⟩,
    fun i => by simp only [Nat.cast_ofNat]; unfold w0_5; omega⟩,
    fun i h0 h5 => by simp only [Nat.cast_ofNat] at h5 ⊢; unfold w0_5; omega⟩

lemma id_isFiniteWeyl : IsFiniteWeyl 5 id :=
  ⟨⟨Function.bijective_id, fun _ => rfl⟩, fun _ h0 h5 => ⟨h0, h5⟩⟩

lemma w5_inDoubleCoset : InDoubleCosetWRhoW 5 w5 := by
  refine ⟨id, w0_5, -2, id_isFiniteWeyl, w0_5_isFiniteWeyl, ?_⟩
  intro i
  simp only [Nat.cast_ofNat]
  unfold w5 w0_5 rhoTranslation
  dsimp only [id]
  omega

lemma isAffinePerm_add_mul {n : ℕ} {π : ℤ → ℤ} (hπ : IsAffinePerm n π) (i q : ℤ) :
    π (i + q * (n : ℤ)) = π i + q * (n : ℤ) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : i + ((k : ℤ) + 1) * (n : ℤ) = (i + (k : ℤ) * (n : ℤ)) + (n : ℤ) := by ring
    rw [h1, hπ.2, ih]; ring
  | pred k ih =>
    have h1 : i + (-(k : ℤ) - 1) * (n : ℤ) + (n : ℤ) = i + (-(k : ℤ)) * (n : ℤ) := by ring
    have h2 := hπ.2 (i + (-(k : ℤ) - 1) * (n : ℤ))
    rw [h1, ih] at h2
    linarith

lemma w5_affineLength : affineLength 5 w5 = 10 := by
  let S : Finset (ℤ × ℤ) :=
    {(2, 5), (3, 5), (3, 6), (3, 10), (4, 5), (4, 6), (4, 7), (4, 10), (4, 11), (4, 15)}
  have hEq : {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.1 < (5 : ℕ) ∧ p.1 < p.2 ∧ w5 p.2 < w5 p.1} =
      (S : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Nat.cast_ofNat]
    unfold w5
    omega
  rw [affineLength, hEq, Set.ncard_coe_finset]
  decide

lemma w5_isMinimal : IsMinimalInWRhoW 5 w5 := by
  refine ⟨w5_inDoubleCoset, ?_⟩
  intro u ⟨σ₁, σ₂, m, hσ₁, hσ₂, hu⟩
  rw [w5_affineLength]
  have hper1 : ∀ a q : ℤ, σ₁ (a + q * 5) = σ₁ a + q * 5 := fun a q => by
    simpa only [Nat.cast_ofNat] using isAffinePerm_add_mul hσ₁.1 a q
  have hper2 : ∀ a q : ℤ, σ₂ (a + q * 5) = σ₂ a + q * 5 := fun a q => by
    simpa only [Nat.cast_ofNat] using isAffinePerm_add_mul hσ₂.1 a q
  have hτ : ∀ k : ℤ, 0 ≤ k → k < 5 → ∃ i : ℤ, 0 ≤ i ∧ i < 5 ∧ σ₂ i = k := by
    intro k hk0 hk5
    obtain ⟨x, hx⟩ := hσ₂.1.1.2 k
    let i := x % 5
    have hi0 : 0 ≤ i := Int.emod_nonneg x (by omega)
    have hi5 : i < 5 := Int.emod_lt_of_pos x (by omega)
    have hσi : 0 ≤ σ₂ i ∧ σ₂ i < 5 := by
      simpa only [Nat.cast_ofNat] using hσ₂.2 i hi0 hi5
    have hx_eq : x = i + (x / 5) * 5 := by omega
    have hper : σ₂ x = σ₂ i + (x / 5) * 5 := by
      conv_lhs => rw [hx_eq]
      exact hper2 i (x / 5)
    refine ⟨i, hi0, hi5, by omega⟩
  choose τ hτ0 hτ5 hστ using hτ
  let InvSet := {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.1 < (5 : ℕ) ∧ p.1 < p.2 ∧ u p.2 < u p.1}
  have hfin : InvSet.Finite := by
    refine Set.Finite.subset ((Set.finite_Ico (0 : ℤ) 5).prod (Set.finite_Ico (0 : ℤ) 30)) ?_
    rintro ⟨a, b⟩ ⟨ha0, ha5, hab, hub⟩
    dsimp only at ha0 ha5 hab hub
    simp only [Nat.cast_ofNat] at ha5
    refine ⟨⟨ha0, ha5⟩, ⟨by omega, ?_⟩⟩
    have ha_s2 : 0 ≤ σ₂ a ∧ σ₂ a < 5 := by simpa only [Nat.cast_ofNat] using hσ₂.2 a ha0 ha5
    have ha_s1 : 0 ≤ σ₁ (σ₂ a) ∧ σ₁ (σ₂ a) < 5 := by
      simpa only [Nat.cast_ofNat] using hσ₁.2 (σ₂ a) ha_s2.1 ha_s2.2
    have hb_s2 : 0 ≤ σ₂ (b % 5) ∧ σ₂ (b % 5) < 5 := by
      simpa only [Nat.cast_ofNat] using
        hσ₂.2 (b % 5) (Int.emod_nonneg b (by omega)) (Int.emod_lt_of_pos b (by omega))
    have hb_s1 : 0 ≤ σ₁ (σ₂ (b % 5)) ∧ σ₁ (σ₂ (b % 5)) < 5 := by
      simpa only [Nat.cast_ofNat] using hσ₁.2 (σ₂ (b % 5)) hb_s2.1 hb_s2.2
    have hua : u a = σ₁ (σ₂ a) + (4 - σ₂ a) * 5 + m * 5 := by
      rw [hu a]; unfold rhoTranslation; simp only [Nat.cast_ofNat]
      have hmod : σ₂ a % 5 = σ₂ a := Int.emod_eq_of_lt ha_s2.1 ha_s2.2
      rw [hmod, show (5 : ℤ) - 1 - σ₂ a = 4 - σ₂ a by ring, hper1]
    have hub_eq : u b = σ₁ (σ₂ (b % 5)) + (4 - σ₂ (b % 5) + b / 5) * 5 + m * 5 := by
      rw [hu b]; simp only [Nat.cast_ofNat]
      have hb_split : b = b % 5 + (b / 5) * 5 := by omega
      have h1 : σ₂ b = σ₂ (b % 5) + (b / 5) * 5 := by
        conv_lhs => rw [hb_split]
        exact hper2 (b % 5) (b / 5)
      rw [h1]; unfold rhoTranslation; simp only [Nat.cast_ofNat]
      have hmod : (σ₂ (b % 5) + b / 5 * 5) % 5 = σ₂ (b % 5) := by
        have := Int.emod_eq_of_lt hb_s2.1 hb_s2.2; omega
      rw [hmod]
      have h2 : σ₂ (b % 5) + b / 5 * 5 + (5 - 1 - σ₂ (b % 5)) * 5 =
          σ₂ (b % 5) + (4 - σ₂ (b % 5) + b / 5) * 5 := by ring
      rw [h2, hper1]
    omega
  let triples : Finset (Fin 5 × Fin 5 × ℤ) :=
    {(0, 2, 1), (1, 3, 1), (2, 4, 1),
     (0, 3, 1), (0, 3, 2), (1, 4, 1), (1, 4, 2),
     (0, 4, 1), (0, 4, 2), (0, 4, 3)}
  let f : Fin 5 × Fin 5 × ℤ → ℤ × ℤ := fun x =>
    (τ (x.1 : ℤ) (Int.natCast_nonneg _) (by omega),
     τ (x.2.1 : ℤ) (Int.natCast_nonneg _) (by omega) + 5 * x.2.2)
  have hf_mem : ∀ x ∈ triples, f x ∈ InvSet := by
    intro ⟨k1, k2, t⟩ hx
    have hlt : (k1 : ℤ) < (k2 : ℤ) ∧ 1 ≤ t ∧ t < (k2 : ℤ) - (k1 : ℤ) := by
      simp only [triples, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    let i1 := τ (k1 : ℤ) (Int.natCast_nonneg _) (by omega)
    let i2 := τ (k2 : ℤ) (Int.natCast_nonneg _) (by omega)
    have hi10 : 0 ≤ i1 := hτ0 _ _ _
    have hi15 : i1 < 5 := hτ5 _ _ _
    have hi20 : 0 ≤ i2 := hτ0 _ _ _
    have hi25 : i2 < 5 := hτ5 _ _ _
    have hs1 : σ₂ i1 = (k1 : ℤ) := hστ _ _ _
    have hs2 : σ₂ i2 = (k2 : ℤ) := hστ _ _ _
    have hk1_s1 : 0 ≤ σ₁ (k1 : ℤ) ∧ σ₁ (k1 : ℤ) < 5 := by
      simpa only [Nat.cast_ofNat] using hσ₁.2 (k1 : ℤ) (Int.natCast_nonneg _) (by omega)
    have hk2_s1 : 0 ≤ σ₁ (k2 : ℤ) ∧ σ₁ (k2 : ℤ) < 5 := by
      simpa only [Nat.cast_ofNat] using hσ₁.2 (k2 : ℤ) (Int.natCast_nonneg _) (by omega)
    show 0 ≤ i1 ∧ i1 < (5 : ℕ) ∧ i1 < i2 + 5 * t ∧ u (i2 + 5 * t) < u i1
    refine ⟨hi10, by simpa only [Nat.cast_ofNat] using hi15, by omega, ?_⟩
    have hu1 : u i1 = σ₁ (k1 : ℤ) + (4 - (k1 : ℤ)) * 5 + m * 5 := by
      rw [hu i1, hs1]; unfold rhoTranslation; simp only [Nat.cast_ofNat]
      have hmod : (k1 : ℤ) % 5 = (k1 : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      rw [hmod, show (5 : ℤ) - 1 - (k1 : ℤ) = 4 - (k1 : ℤ) by ring, hper1]
    have hu2 : u (i2 + 5 * t) = σ₁ (k2 : ℤ) + (4 - (k2 : ℤ) + t) * 5 + m * 5 := by
      rw [hu (i2 + 5 * t)]; simp only [Nat.cast_ofNat]
      have hper_t : σ₂ (i2 + 5 * t) = (k2 : ℤ) + t * 5 := by
        rw [show i2 + 5 * t = i2 + t * 5 by ring, hper2, hs2]
      rw [hper_t]; unfold rhoTranslation; simp only [Nat.cast_ofNat]
      have hmod : ((k2 : ℤ) + t * 5) % 5 = (k2 : ℤ) := by
        have := Int.emod_eq_of_lt (Int.natCast_nonneg (k2 : ℕ)) (by omega : (k2 : ℤ) < 5); omega
      rw [hmod]
      have h2 : (k2 : ℤ) + t * 5 + (5 - 1 - (k2 : ℤ)) * 5 =
          (k2 : ℤ) + (4 - (k2 : ℤ) + t) * 5 := by ring
      rw [h2, hper1]
    omega
  have hf_inj : Set.InjOn f (triples : Set (Fin 5 × Fin 5 × ℤ)) := by
    intro ⟨a1, a2, t1⟩ _ ⟨b1, b2, t2⟩ _ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp [f] at h1 h2
    have ha1_eq : (a1 : ℤ) = (b1 : ℤ) := by
      have := congrArg σ₂ h1; rw [hστ, hστ] at this; exact this
    have ha20 := hτ0 (a2 : ℤ) (Int.natCast_nonneg _) (by omega)
    have ha25 := hτ5 (a2 : ℤ) (Int.natCast_nonneg _) (by omega)
    have hb20 := hτ0 (b2 : ℤ) (Int.natCast_nonneg _) (by omega)
    have hb25 := hτ5 (b2 : ℤ) (Int.natCast_nonneg _) (by omega)
    have ht_eq : t1 = t2 := by omega
    have hi2_eq : τ (a2 : ℤ) (Int.natCast_nonneg _) (by omega) =
        τ (b2 : ℤ) (Int.natCast_nonneg _) (by omega) := by omega
    have ha2_eq : (a2 : ℤ) = (b2 : ℤ) := by
      have := congrArg σ₂ hi2_eq; rw [hστ, hστ] at this; exact this
    have hfa1 : a1 = b1 := Fin.ext (by omega)
    have hfa2 : a2 = b2 := Fin.ext (by omega)
    simp [hfa1, hfa2, ht_eq]
  have hsub : ((triples.image f : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ InvSet := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact hf_mem x hx
  have hcard_le : (triples.image f).card ≤ affineLength 5 u := by
    rw [affineLength, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  have hcard_eq : (triples.image f).card = 10 := by
    rw [Finset.card_image_of_injOn hf_inj]
    decide
  omega

/-! ### Section 2: Explicit 15 coordinates & `echelonMatrix 5 w5 y5 z` -/

lemma lowerBound_w5 (j : Fin 5) :
    lowerBound 5 w5 j = match j with | 0 => -6 | 1 => -2 | 2 => -1 | 3 => -1 | 4 => -1 := by
  fin_cases j <;> decide

def mkCoord (r : ℤ) (j : Fin 5)
    (h1 : lowerBound 5 w5 j ≤ r) (h2 : r < y5 (j : ℤ))
    (b : ℤ) (hb1 : b < (j : ℤ)) (hb2 : y5 b = r) : ChartCoord 5 w5 y5 :=
  ⟨(r, j), ⟨h1, h2⟩, ⟨b, hb1, hb2⟩⟩

def cc0 : ChartCoord 5 w5 y5 := mkCoord (-6) 0 (by decide) (by decide) (-3) (by decide) (by decide)
def cc1 : ChartCoord 5 w5 y5 := mkCoord (-5) 0 (by decide) (by decide) (-6) (by decide) (by decide)
def cc2 : ChartCoord 5 w5 y5 := mkCoord (-4) 0 (by decide) (by decide) (-7) (by decide) (by decide)
def cc3 : ChartCoord 5 w5 y5 := mkCoord (-3) 0 (by decide) (by decide) (-4) (by decide) (by decide)
def cc4 : ChartCoord 5 w5 y5 := mkCoord (-2) 1 (by decide) (by decide) 0 (by decide) (by decide)
def cc5 : ChartCoord 5 w5 y5 := mkCoord 0 1 (by decide) (by decide) (-1) (by decide) (by decide)
def cc6 : ChartCoord 5 w5 y5 := mkCoord 1 1 (by decide) (by decide) (-2) (by decide) (by decide)
def cc7 : ChartCoord 5 w5 y5 := mkCoord (-1) 3 (by decide) (by decide) 2 (by decide) (by decide)
def cc8 : ChartCoord 5 w5 y5 := mkCoord 0 3 (by decide) (by decide) (-1) (by decide) (by decide)
def cc9 : ChartCoord 5 w5 y5 := mkCoord 1 3 (by decide) (by decide) (-2) (by decide) (by decide)
def cc10 : ChartCoord 5 w5 y5 := mkCoord 2 3 (by decide) (by decide) 1 (by decide) (by decide)
def cc11 : ChartCoord 5 w5 y5 := mkCoord (-1) 4 (by decide) (by decide) 2 (by decide) (by decide)
def cc12 : ChartCoord 5 w5 y5 := mkCoord 0 4 (by decide) (by decide) (-1) (by decide) (by decide)
def cc13 : ChartCoord 5 w5 y5 := mkCoord 1 4 (by decide) (by decide) (-2) (by decide) (by decide)
def cc14 : ChartCoord 5 w5 y5 := mkCoord 2 4 (by decide) (by decide) 1 (by decide) (by decide)

/-- Fast `rfl`-computable index of any `ChartCoord 5 w5 y5`! -/
def coordIdx (p : ChartCoord 5 w5 y5) : Fin 15 :=
  match p.1 with
  | (-6, 0) => 0 | (-5, 0) => 1 | (-4, 0) => 2 | (-3, 0) => 3
  | (-2, 1) => 4 | (0, 1) => 5 | (1, 1) => 6
  | (-1, 3) => 7 | (0, 3) => 8 | (1, 3) => 9 | (2, 3) => 10
  | (-1, 4) => 11 | (0, 4) => 12 | (1, 4) => 13 | (2, 4) => 14
  | _ => 0

lemma chartCoord_cases (p : ChartCoord 5 w5 y5) :
    p = cc0 ∨ p = cc1 ∨ p = cc2 ∨ p = cc3 ∨ p = cc4 ∨ p = cc5 ∨ p = cc6 ∨ p = cc7 ∨
    p = cc8 ∨ p = cc9 ∨ p = cc10 ∨ p = cc11 ∨ p = cc12 ∨ p = cc13 ∨ p = cc14 := by
  rcases p with ⟨⟨r, j⟩, ⟨hlb, hlt⟩, ⟨b, hblt, hby⟩⟩
  dsimp only at hlb hlt hblt hby
  have hb_eq : b = y5_inv r := by rw [← hby, y5_left_inv]
  subst hb_eq
  fin_cases j
  · have h1 : -6 ≤ r := by simpa [lowerBound_w5] using hlb
    have h2 : r < -2 := by simpa [y5] using hlt
    have hr : r = -6 ∨ r = -5 ∨ r = -4 ∨ r = -3 := by omega
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Or.inl (Subtype.ext rfl))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl))))
  · have h1 : -2 ≤ r := by simpa [lowerBound_w5] using hlb
    have h2 : r < 2 := by simpa [y5] using hlt
    have hr : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))))
    · exfalso; revert hblt; decide
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))))))
  · have h1 : -1 ≤ r := by simpa [lowerBound_w5] using hlb
    have h2 : r < -1 := by simpa [y5] using hlt
    omega
  · have h1 : -1 ≤ r := by simpa [lowerBound_w5] using hlb
    have h2 : r < 6 := by simpa [y5] using hlt
    have hr : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl))))))))
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl (Subtype.ext rfl)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl (Subtype.ext rfl)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl (Subtype.ext rfl)
    · exfalso; revert hblt; decide
    · exfalso; revert hblt; decide
    · exfalso; revert hblt; decide
  · have h1 : -1 ≤ r := by simpa [lowerBound_w5] using hlb
    have h2 : r < 5 := by simpa [y5] using hlt
    have hr : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl (Subtype.ext rfl)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (Subtype.ext rfl)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (Subtype.ext rfl)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (Subtype.ext rfl)
    · exfalso; revert hblt; decide
    · exfalso; revert hblt; decide

lemma echelonMatrix_apply (z : ChartCoord 5 w5 y5 → ℂ) (i j : Fin 5) :
    echelonMatrix 5 w5 y5 z i j =
      match i, j with
      | 0, 0 => HahnSeries.single (-1) (z cc1)
      | 0, 1 => HahnSeries.single 0 (z cc5)
      | 0, 2 => 0
      | 0, 3 => HahnSeries.single 0 (z cc8)
      | 0, 4 => HahnSeries.single 1 1 + HahnSeries.single 0 (z cc12)
      | 1, 0 => HahnSeries.single (-1) (z cc2)
      | 1, 1 => HahnSeries.single 0 (z cc6)
      | 1, 2 => 0
      | 1, 3 => HahnSeries.single 1 1 + HahnSeries.single 0 (z cc9)
      | 1, 4 => HahnSeries.single 0 (z cc13)
      | 2, 0 => HahnSeries.single (-1) (z cc3)
      | 2, 1 => HahnSeries.single 0 1
      | 2, 2 => 0
      | 2, 3 => HahnSeries.single 0 (z cc10)
      | 2, 4 => HahnSeries.single 0 (z cc14)
      | 3, 0 => HahnSeries.single (-1) 1
      | 3, 1 => HahnSeries.single (-1) (z cc4)
      | 3, 2 => 0
      | 3, 3 => 0
      | 3, 4 => 0
      | 4, 0 => HahnSeries.single (-2) (z cc0)
      | 4, 1 => 0
      | 4, 2 => HahnSeries.single (-1) 1
      | 4, 3 => HahnSeries.single (-1) (z cc7)
      | 4, 4 => HahnSeries.single (-1) (z cc11) := by
  have hy_ex : ∀ (r : ℤ) (j : Fin 5), (∃ b : ℤ, b < (j : ℤ) ∧ y5 b = r) ↔ y5_inv r < (j : ℤ) := by
    intro r j; constructor
    · rintro ⟨b, hb, rfl⟩; rwa [y5_left_inv]
    · intro h; exact ⟨y5_inv r, h, y5_right_inv r⟩
  have hIco : ∀ j : Fin 5, Finset.Ico (lowerBound 5 w5 j) (y5 (j : ℤ)) =
      match j with
      | 0 => {-6, -5, -4, -3}
      | 1 => {-2, -1, 0, 1}
      | 2 => ∅
      | 3 => {-1, 0, 1, 2, 3, 4, 5}
      | 4 => {-1, 0, 1, 2, 3, 4} := fun j => by fin_cases j <;> decide
  unfold echelonMatrix permMatrix
  rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, hIco j]
  simp_rw [hy_ex]
  fin_cases j <;> fin_cases i <;>
    (simp only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty, Finset.mem_insert,
      Finset.mem_singleton, not_false_eq_true, Nat.cast_ofNat, lowerBound_w5, y5, y5_inv];
     norm_num;
     try rfl)

lemma permMatrix_w5_apply (i j : Fin 5) :
    permMatrix 5 w5 i j =
      match i.1, j.1 with
      | 4, 0 => HahnSeries.single (-2) 1
      | 3, 1 => HahnSeries.single (-1) 1
      | 2, 2 => HahnSeries.single 0 1
      | 1, 3 => HahnSeries.single 1 1
      | 0, 4 => HahnSeries.single 2 1
      | _, _ => 0 := by
  unfold permMatrix w5
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Nat.cast_ofNat] <;> norm_num

/-! ### Section 3: Explicit Iwahori factorization on `(ℂˣ)^5` -/

noncomputable def paramPt (s1 s2 t1 t2 t3 : ℂ) (p : ChartCoord 5 w5 y5) : ℂ :=
  match coordIdx p with
  | 0 => s2 * t2
  | 3 => s2 * t3
  | 4 => -(s1 * t1)
  | 5 => s2 * t1
  | 11 => s1 * t2
  | 14 => s1 * t3
  | _ => 0

noncomputable def uLMat (s1 s2 t1 t2 t3 : ℂ) (α : LaurentSeries ℂ) :
    Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ) := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 0 => HahnSeries.single 0 (-(1 / (s1 * s2 * t1 * t2)))
  | 0, 2 => HahnSeries.single 1 (-(1 / (s1 * t2)))
  | 0, 3 => HahnSeries.single 1 (s2 * t1)
  | 1, 1 => HahnSeries.single 0 1
  | 2, 2 => α
  | 2, 3 => HahnSeries.single 1 1
  | 2, 4 => HahnSeries.single 1 (s2 * t3)
  | 3, 3 => HahnSeries.single 0 (-(s1 * t1))
  | 3, 4 => HahnSeries.single 1 1
  | 4, 4 => HahnSeries.single 0 (s2 * t2)
  | _, _ => 0

noncomputable def uRMat (s1 s2 t1 t2 : ℂ) (β : LaurentSeries ℂ) :
    Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ) := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 0 => HahnSeries.single 0 1
  | 0, 2 => HahnSeries.single 1 (1 / (s2 * t2))
  | 0, 4 => HahnSeries.single 1 (s1 / s2)
  | 1, 1 => HahnSeries.single 0 1
  | 1, 2 => HahnSeries.single 1 (1 / (s1 * s2 * t1 * t2))
  | 1, 4 => HahnSeries.single 1 (1 / (s2 * t1))
  | 2, 2 => HahnSeries.single 0 1
  | 2, 4 => HahnSeries.single 1 (-(1 / (s2 * t1))) * β
  | 3, 3 => HahnSeries.single 0 1
  | 4, 4 => β
  | _, _ => 0

noncomputable def LwMat (s1 s2 t1 t2 t3 : ℂ) (α : LaurentSeries ℂ) :
    Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ) := Matrix.of fun i k =>
  match i.1, k.1 with
  | 0, 1 => HahnSeries.single 0 (s2 * t1)
  | 0, 2 => HahnSeries.single 1 (-(1 / (s1 * t2)))
  | 0, 4 => HahnSeries.single 2 (-(1 / (s1 * s2 * t1 * t2)))
  | 1, 3 => HahnSeries.single 1 1
  | 2, 0 => HahnSeries.single (-1) (s2 * t3)
  | 2, 1 => HahnSeries.single 0 1
  | 2, 2 => α
  | 3, 0 => HahnSeries.single (-1) 1
  | 3, 1 => HahnSeries.single (-1) (-(s1 * t1))
  | 4, 0 => HahnSeries.single (-2) (s2 * t2)
  | _, _ => 0

lemma uLMat_mul_permMatrix (s1 s2 t1 t2 t3 : ℂ) (α : LaurentSeries ℂ) :
    uLMat s1 s2 t1 t2 t3 α * permMatrix 5 w5 = LwMat s1 s2 t1 t2 t3 α := by
  have ha1 : (1 : ℤ) + -1 = 0 := rfl
  have ha2 : (1 : ℤ) + 0 = 1 := rfl
  have ha3 : (0 : ℤ) + 2 = 2 := rfl
  have ha4 : (0 : ℤ) + 1 = 1 := rfl
  have ha5 : (1 : ℤ) + -2 = -1 := rfl
  have ha6 : (0 : ℤ) + -1 = -1 := rfl
  have ha7 : (0 : ℤ) + -2 = -2 := rfl
  have hf3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hf4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  apply Matrix.ext; intro i k
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases k <;>
    (simp only [uLMat, LwMat, Matrix.of_apply, permMatrix_w5_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, hf3, hf4];
     simp only [mul_zero, zero_mul, add_zero, zero_add, HahnSeries.single_mul_single, mul_one,
       ha1, ha2, ha3, ha4, ha5, ha6, ha7];
     try (change α * 1 = α; exact mul_one α))

lemma LwMat_mul_uRMat (s1 s2 t1 t2 t3 : ℂ)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0)
    (α β : LaurentSeries ℂ)
    (hα_eq : α = HahnSeries.single 0 (-(t3 / t2)) +
      HahnSeries.single 1 (-(1 / (s1 * s2 * t1 * t2))))
    (hαβ : α * β = 1) :
    echelonMatrix 5 w5 y5 (paramPt s1 s2 t1 t2 t3) =
      LwMat s1 s2 t1 t2 t3 α * uRMat s1 s2 t1 t2 β := by
  have hsingle_add : ∀ (d : ℤ) (a b : ℂ),
      HahnSeries.single d a + HahnSeries.single d b = HahnSeries.single d (a + b) := fun d a b => by
    ext k; simp
  have hsingle_zero_val : ∀ (d : ℤ), (HahnSeries.single d (0 : ℂ) : LaurentSeries ℂ) = 0 :=
    fun d => by ext k; simp
  have ha2 : (1 : ℤ) + 0 = 1 := rfl
  have ha4 : (0 : ℤ) + 1 = 1 := rfl
  have ha8 : (0 : ℤ) + 0 = 0 := rfl
  have ha9 : (1 : ℤ) + 1 = 2 := rfl
  have ha10 : (-1 : ℤ) + 0 = -1 := rfl
  have ha11 : (-1 : ℤ) + 1 = 0 := rfl
  have ha12 : (-2 : ℤ) + 0 = -2 := rfl
  have ha13 : (-2 : ℤ) + 1 = -1 := rfl
  have hf3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hf4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hp0 : paramPt s1 s2 t1 t2 t3 cc0 = s2 * t2 := rfl
  have hp1 : paramPt s1 s2 t1 t2 t3 cc1 = 0 := rfl
  have hp2 : paramPt s1 s2 t1 t2 t3 cc2 = 0 := rfl
  have hp3 : paramPt s1 s2 t1 t2 t3 cc3 = s2 * t3 := rfl
  have hp4 : paramPt s1 s2 t1 t2 t3 cc4 = -(s1 * t1) := rfl
  have hp5 : paramPt s1 s2 t1 t2 t3 cc5 = s2 * t1 := rfl
  have hp6 : paramPt s1 s2 t1 t2 t3 cc6 = 0 := rfl
  have hp7 : paramPt s1 s2 t1 t2 t3 cc7 = 0 := rfl
  have hp8 : paramPt s1 s2 t1 t2 t3 cc8 = 0 := rfl
  have hp9 : paramPt s1 s2 t1 t2 t3 cc9 = 0 := rfl
  have hp10 : paramPt s1 s2 t1 t2 t3 cc10 = 0 := rfl
  have hp11 : paramPt s1 s2 t1 t2 t3 cc11 = s1 * t2 := rfl
  have hp12 : paramPt s1 s2 t1 t2 t3 cc12 = 0 := rfl
  have hp13 : paramPt s1 s2 t1 t2 t3 cc13 = 0 := rfl
  have hp14 : paramPt s1 s2 t1 t2 t3 cc14 = s1 * t3 := rfl
  apply Matrix.ext; intro i j
  rw [echelonMatrix_apply, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    (simp only [LwMat, uRMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hf3, hf4,
      hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14];
     simp only [mul_zero, zero_mul, add_zero, zero_add, HahnSeries.single_mul_single, mul_one,
      one_mul, ha8, ha4, ha2, ha9, ha10, ha11, ha12, ha13, hsingle_zero_val])
  · rw [hsingle_add, show s2 * t1 * (1 / (s1 * s2 * t1 * t2)) + -(1 / (s1 * t2)) = 0 by
      field_simp; ring, hsingle_zero_val]
  · have h0 : HahnSeries.single 1 (-(1 / (s1 * t2))) *
        (HahnSeries.single 1 (-(1 / (s2 * t1))) * β) +
        HahnSeries.single 2 (-(1 / (s1 * s2 * t1 * t2))) * β = 0 := by
      rw [← mul_assoc, HahnSeries.single_mul_single, show (1 : ℤ) + 1 = 2 by decide, ← add_mul,
        hsingle_add, show -(1 / (s1 * t2)) * -(1 / (s2 * t1)) + -(1 / (s1 * s2 * t1 * t2)) = 0 by
          field_simp; ring, hsingle_zero_val, zero_mul]
    rw [add_assoc, h0, add_zero, show s2 * t1 * (1 / (s2 * t1)) = 1 by field_simp]
  · change 0 = _ + α * 1
    rw [mul_one, hα_eq]
    ext k; simp only [HahnSeries.coeff_zero, HahnSeries.coeff_add, HahnSeries.coeff_single]
    split_ifs <;> (field_simp; ring)
  · have hcomm : α * (HahnSeries.single 1 (-(1 / (s2 * t1))) * β) =
        HahnSeries.single 1 (-(1 / (s2 * t1))) := by
      calc α * (HahnSeries.single 1 (-(1 / (s2 * t1))) * β)
          = HahnSeries.single 1 (-(1 / (s2 * t1))) * (α * β) := by ring
        _ = HahnSeries.single 1 (-(1 / (s2 * t1))) := by rw [hαβ, mul_one]
    rw [hcomm, add_assoc, hsingle_add, show 1 / (s2 * t1) + -(1 / (s2 * t1)) = 0 by ring,
      hsingle_zero_val, add_zero, show s2 * t3 * (s1 / s2) = s1 * t3 by field_simp]
  · rw [hsingle_add, show 1 / (s2 * t2) + -(s1 * t1) * (1 / (s1 * s2 * t1 * t2)) = 0 by
      field_simp; ring, hsingle_zero_val]
  · rw [hsingle_add, show s1 / s2 + -(s1 * t1) * (1 / (s2 * t1)) = 0 by
      field_simp; ring, hsingle_zero_val]
  · congr 1; field_simp
  · congr 1; field_simp

lemma paramPt_inOrbit (s1 s2 t1 t2 t3 : ℂ)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0) :
    InPGLIwahoriOrbit 5 w5 (echelonMatrix 5 w5 y5 (paramPt s1 s2 t1 t2 t3)) := by
  let αPS : PowerSeries ℂ :=
    PowerSeries.C (-(t3 / t2)) + PowerSeries.C (-(1 / (s1 * s2 * t1 * t2))) * PowerSeries.X
  have hα_const : PowerSeries.constantCoeff αPS = -(t3 / t2) := by simp [αPS]
  have hα_unit : IsUnit αPS := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hα_const]
    exact IsUnit.mk0 _ (neg_ne_zero.mpr (div_ne_zero ht3 ht2))
  let βPS : PowerSeries ℂ := ↑(hα_unit.unit⁻¹)
  let α : LaurentSeries ℂ := HahnSeries.ofPowerSeries ℤ ℂ αPS
  let β : LaurentSeries ℂ := HahnSeries.ofPowerSeries ℤ ℂ βPS
  have hα_eq : α = HahnSeries.single 0 (-(t3 / t2)) +
      HahnSeries.single 1 (-(1 / (s1 * s2 * t1 * t2))) := by
    simp only [α, αPS, map_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hαβ : α * β = 1 := by
    change HahnSeries.ofPowerSeries ℤ ℂ αPS * HahnSeries.ofPowerSeries ℤ ℂ βPS = 1
    rw [← map_mul, show αPS * βPS = 1 from hα_unit.unit.mul_inv, map_one]
  have hβ_neg : ∀ d : ℤ, d < 0 → β.coeff d = 0 := fun d hd => by
    change ((βPS : PowerSeries ℂ) : LaurentSeries ℂ).coeff d = 0
    rw [PowerSeries.coeff_coe, if_pos hd]
  have hβ_zero : β.coeff 0 ≠ 0 := by
    change ((βPS : PowerSeries ℂ) : LaurentSeries ℂ).coeff 0 ≠ 0
    rw [PowerSeries.coeff_coe, if_neg (lt_irrefl 0), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff]
    have hu : IsUnit (PowerSeries.constantCoeff βPS) :=
      PowerSeries.isUnit_iff_constantCoeff.mp (Units.isUnit hα_unit.unit⁻¹)
    exact hu.ne_zero
  have huL : InIwahori (uLMat s1 s2 t1 t2 t3 α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j d hd
      have hd0 : d ≠ 0 := by omega
      have hd1 : d ≠ 1 := by omega
      fin_cases i <;> fin_cases j <;>
        simp only [uLMat, Matrix.of_apply, hα_eq, HahnSeries.coeff_add, HahnSeries.coeff_zero,
          HahnSeries.coeff_single, if_neg hd0, if_neg hd1, add_zero]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals simp only [uLMat, Matrix.of_apply, HahnSeries.coeff_zero, HahnSeries.coeff_single,
        show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
    · intro i
      fin_cases i
      · simp only [uLMat, Matrix.of_apply, HahnSeries.coeff_single_same]
        exact neg_ne_zero.mpr (div_ne_zero one_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) ht1) ht2))
      · simp only [uLMat, Matrix.of_apply, HahnSeries.coeff_single_same]; exact one_ne_zero
      · simp only [uLMat, Matrix.of_apply, hα_eq, HahnSeries.coeff_add,
          HahnSeries.coeff_single_same,
          HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by decide), add_zero]
        exact neg_ne_zero.mpr (div_ne_zero ht3 ht2)
      · simp only [uLMat, Matrix.of_apply, HahnSeries.coeff_single_same]
        exact neg_ne_zero.mpr (mul_ne_zero hs1 ht1)
      · simp only [uLMat, Matrix.of_apply, HahnSeries.coeff_single_same]
        exact mul_ne_zero hs2 ht2
  have huR : InIwahori (uRMat s1 s2 t1 t2 β) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j d hd
      have hd0 : d ≠ 0 := by omega
      have hd1 : d ≠ 1 := by omega
      fin_cases i <;> fin_cases j <;>
        simp only [uRMat, Matrix.of_apply, HahnSeries.coeff_zero, HahnSeries.coeff_single,
          HahnSeries.coeff_single_mul, if_neg hd0, if_neg hd1, hβ_neg d hd,
          hβ_neg (d - 1) (by omega), mul_zero]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals simp only [uRMat, Matrix.of_apply, HahnSeries.coeff_zero, HahnSeries.coeff_single,
        HahnSeries.coeff_single_mul, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte,
        show (0 : ℤ) - 1 = -1 by decide, hβ_neg (-1) (by decide), mul_zero]
    · intro i
      fin_cases i
      · simp only [uRMat, Matrix.of_apply, HahnSeries.coeff_single_same]; exact one_ne_zero
      · simp only [uRMat, Matrix.of_apply, HahnSeries.coeff_single_same]; exact one_ne_zero
      · simp only [uRMat, Matrix.of_apply, HahnSeries.coeff_single_same]; exact one_ne_zero
      · simp only [uRMat, Matrix.of_apply, HahnSeries.coeff_single_same]; exact one_ne_zero
      · simp only [uRMat, Matrix.of_apply]; exact hβ_zero
  refine ⟨1, uLMat s1 s2 t1 t2 t3 α, uRMat s1 s2 t1 t2 β, one_ne_zero, huL, huR, ?_⟩
  rw [one_smul, uLMat_mul_permMatrix]
  exact LwMat_mul_uRMat s1 s2 t1 t2 t3 hs1 hs2 ht1 ht2 α β hα_eq hαβ

/-! ### Section 4: Valuation lemma (`c.order = 0`) -/

lemma laurent_coeff_mul_eq_sum (x y : LaurentSeries ℂ) (a N M : ℤ)
    (hx : ∀ d < N, x.coeff d = 0) (hy : ∀ d < M, y.coeff d = 0) :
    (x * y).coeff a = ∑ e ∈ Finset.Icc M (a - N), x.coeff (a - e) * y.coeff e := by
  rw [HahnSeries.coeff_mul]
  let S : Finset (ℤ × ℤ) := (Finset.Icc M (a - N)).image (fun e => (a - e, e))
  have hsub : Finset.antidiagonal x.isPWO_support y.isPWO_support a ⊆ S := by
    intro ⟨d1, d2⟩ h
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at h
    have hd1 : N ≤ d1 := by by_contra hlt; exact h.1 (hx d1 (by omega))
    have hd2 : M ≤ d2 := by by_contra hlt; exact h.2.1 (hy d2 (by omega))
    simp only [S, Finset.mem_image, Finset.mem_Icc]
    exact ⟨d2, ⟨hd2, by omega⟩, by ext <;> dsimp <;> omega⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro e1 _ e2 _ h
    exact congrArg Prod.snd h
  · intro ⟨d1, d2⟩ hS hnot
    simp only [S, Finset.mem_image, Finset.mem_Icc] at hS
    obtain ⟨e, _, he⟩ := hS
    have hsum : d1 + d2 = a := by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp at h1 h2; omega
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, not_and] at hnot
    by_cases h1 : x.coeff d1 = 0
    · simp [h1]
    · by_cases h2 : y.coeff d2 = 0
      · simp [h2]
      · exact absurd hsum (hnot h1 h2)

lemma laurent_coeff_mul_eq_zero_of_lt (x y : LaurentSeries ℂ) (a N M : ℤ)
    (hx : ∀ d < N, x.coeff d = 0) (hy : ∀ d < M, y.coeff d = 0) (ha : a < N + M) :
    (x * y).coeff a = 0 := by
  rw [laurent_coeff_mul_eq_sum x y a N M hx hy]
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

lemma laurent_coeff_mul_at_bound (x y : LaurentSeries ℂ) (N M : ℤ)
    (hx : ∀ d < N, x.coeff d = 0) (hy : ∀ d < M, y.coeff d = 0) :
    (x * y).coeff (N + M) = x.coeff N * y.coeff M := by
  rw [laurent_coeff_mul_eq_sum x y (N + M) N M hx hy]
  rw [show N + M - N = M by ring, Finset.Icc_self, Finset.sum_singleton,
    show N + M - M = N by ring]

lemma laurent_coeff_mul_eq_zero_of_gt (x y : LaurentSeries ℂ) (a N M : ℤ)
    (hx : ∀ d > N, x.coeff d = 0) (hy : ∀ d > M, y.coeff d = 0) (ha : a > N + M) :
    (x * y).coeff a = 0 := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨d1, d2⟩ h
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at h
  by_cases h1 : d1 > N
  · exact absurd (hx d1 h1) h.1
  · exact absurd (hy d2 (by omega)) h.2.1

lemma laurent_coeff_mul_at_upper (x y : LaurentSeries ℂ) (N M : ℤ)
    (hx : ∀ d > N, x.coeff d = 0) (hy : ∀ d > M, y.coeff d = 0) :
    (x * y).coeff (N + M) = x.coeff N * y.coeff M := by
  rw [HahnSeries.coeff_mul]
  by_cases h0 : x.coeff N = 0 ∨ y.coeff M = 0
  · rcases h0 with h0 | h0
    · rw [h0, zero_mul]
      apply Finset.sum_eq_zero; intro ⟨d1, d2⟩ h
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at h
      by_cases h1 : d1 > N
      · exact absurd (hx d1 h1) h.1
      · by_cases h2 : d2 > M
        · exact absurd (hy d2 h2) h.2.1
        · have : d1 = N := by omega
          subst this; exact absurd h0 h.1
    · rw [h0, mul_zero]
      apply Finset.sum_eq_zero; intro ⟨d1, d2⟩ h
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at h
      by_cases h1 : d1 > N
      · exact absurd (hx d1 h1) h.1
      · by_cases h2 : d2 > M
        · exact absurd (hy d2 h2) h.2.1
        · have : d2 = M := by omega
          subst this; exact absurd h0 h.2.1
  · push Not at h0
    have hmem : (N, M) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (N + M) := by
      simp [Finset.mem_antidiagonal, HahnSeries.mem_support, h0.1, h0.2]
    rw [Finset.sum_eq_single (N, M)]
    · intro ⟨d1, d2⟩ h hne
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq] at h
      by_cases h1 : d1 > N
      · exact absurd (hx d1 h1) h.1
      · by_cases h2 : d2 > M
        · exact absurd (hy d2 h2) h.2.1
        · exact absurd (Prod.ext (by omega) (by omega)) hne
    · intro h; exact absurd hmem h

lemma det_echelon_props (z : ChartCoord 5 w5 y5 → ℂ) :
    (∀ d < (-3 : ℤ), ((echelonMatrix 5 w5 y5 z).det).coeff d = 0) ∧
    ((echelonMatrix 5 w5 y5 z).det).coeff 0 = 1 := by
  let M := echelonMatrix 5 w5 y5 z
  have hcol2 : ∀ r : Fin 5, r ≠ 4 → M r 2 = 0 := by
    intro r hr; fin_cases r
    · exact echelonMatrix_apply z 0 2
    · exact echelonMatrix_apply z 1 2
    · exact echelonMatrix_apply z 2 2
    · exact echelonMatrix_apply z 3 2
    · exact absurd rfl hr
  have hlow0 : ∀ r : Fin 5, r ≠ 4 → ∀ d < (-1 : ℤ), (M r 0).coeff d = 0 := by
    intro r hr d hd
    have h1 : d ≠ -1 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · exact absurd rfl hr
  have hlow1 : ∀ r : Fin 5, r ≠ 4 → ∀ d < (-1 : ℤ), (M r 1).coeff d = 0 := by
    intro r hr d hd
    have h1 : d ≠ -1 := by omega
    have h0 : d ≠ 0 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · exact absurd rfl hr
  have hlow2 : ∀ d < (-1 : ℤ), (M 4 2).coeff d = 0 := fun d hd => by
    simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne (show d ≠ -1 by omega)]
  have hlow3 : ∀ r : Fin 5, r ≠ 4 → ∀ d < (0 : ℤ), (M r 3).coeff d = 0 := by
    intro r hr d hd
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne h1,
        HahnSeries.coeff_single_of_ne h0, add_zero]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_zero]
    · exact absurd rfl hr
  have hlow4 : ∀ r : Fin 5, r ≠ 4 → ∀ d < (0 : ℤ), (M r 4).coeff d = 0 := by
    intro r hr d hd
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne h1,
        HahnSeries.coeff_single_of_ne h0, add_zero]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_zero]
    · exact absurd rfl hr
  have hhi0 : ∀ r : Fin 5, r ≠ 4 → ∀ d > (-1 : ℤ), (M r 0).coeff d = 0 := by
    intro r hr d hd
    have h1 : d ≠ -1 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · exact absurd rfl hr
  have hhi1 : ∀ r : Fin 5, r ≠ 4 → ∀ d > (0 : ℤ), (M r 1).coeff d = 0 := by
    intro r hr d hd
    have h1 : d ≠ -1 := by omega
    have h0 : d ≠ 0 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h1]
    · exact absurd rfl hr
  have hhi2 : ∀ d > (-1 : ℤ), (M 4 2).coeff d = 0 := fun d hd => by
    simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne (show d ≠ -1 by omega)]
  have hhi3 : ∀ r : Fin 5, r ≠ 4 → ∀ d > (1 : ℤ), (M r 3).coeff d = 0 := by
    intro r hr d hd
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne h1,
        HahnSeries.coeff_single_of_ne h0, add_zero]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_zero]
    · exact absurd rfl hr
  have hhi4 : ∀ r : Fin 5, r ≠ 4 → ∀ d > (1 : ℤ), (M r 4).coeff d = 0 := by
    intro r hr d hd
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    fin_cases r
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne h1,
        HahnSeries.coeff_single_of_ne h0, add_zero]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_single_of_ne h0]
    · simp only [M, echelonMatrix_apply, HahnSeries.coeff_zero]
    · exact absurd rfl hr
  have hprod_low : ∀ (a0 a1 a2 a3 a4 : LaurentSeries ℂ) (n0 n1 n2 n3 n4 : ℤ),
      (∀ d < n0, a0.coeff d = 0) → (∀ d < n1, a1.coeff d = 0) → (∀ d < n2, a2.coeff d = 0) →
      (∀ d < n3, a3.coeff d = 0) → (∀ d < n4, a4.coeff d = 0) →
      ∀ d < n0 + n1 + n2 + n3 + n4, (a0 * a1 * a2 * a3 * a4).coeff d = 0 := by
    intro a0 a1 a2 a3 a4 n0 n1 n2 n3 n4 h0 h1 h2 h3 h4 d hd
    have h01 : ∀ e < n0 + n1, (a0 * a1).coeff e = 0 :=
      fun e he => laurent_coeff_mul_eq_zero_of_lt a0 a1 e n0 n1 h0 h1 he
    have h012 : ∀ e < n0 + n1 + n2, (a0 * a1 * a2).coeff e = 0 :=
      fun e he => laurent_coeff_mul_eq_zero_of_lt _ a2 e (n0 + n1) n2 h01 h2 he
    have h0123 : ∀ e < n0 + n1 + n2 + n3, (a0 * a1 * a2 * a3).coeff e = 0 :=
      fun e he => laurent_coeff_mul_eq_zero_of_lt _ a3 e (n0 + n1 + n2) n3 h012 h3 he
    exact laurent_coeff_mul_eq_zero_of_lt _ a4 d (n0 + n1 + n2 + n3) n4 h0123 h4 hd
  have hprod_hi : ∀ (a0 a1 a2 a3 a4 : LaurentSeries ℂ) (n0 n1 n2 n3 n4 : ℤ),
      (∀ d > n0, a0.coeff d = 0) → (∀ d > n1, a1.coeff d = 0) → (∀ d > n2, a2.coeff d = 0) →
      (∀ d > n3, a3.coeff d = 0) → (∀ d > n4, a4.coeff d = 0) →
      (a0 * a1 * a2 * a3 * a4).coeff (n0 + n1 + n2 + n3 + n4) =
        a0.coeff n0 * a1.coeff n1 * a2.coeff n2 * a3.coeff n3 * a4.coeff n4 := by
    intro a0 a1 a2 a3 a4 n0 n1 n2 n3 n4 h0 h1 h2 h3 h4
    have h01 : ∀ e > n0 + n1, (a0 * a1).coeff e = 0 :=
      fun e he => laurent_coeff_mul_eq_zero_of_gt a0 a1 e n0 n1 h0 h1 he
    have h012 : ∀ e > n0 + n1 + n2, (a0 * a1 * a2).coeff e = 0 :=
      fun e he => laurent_coeff_mul_eq_zero_of_gt _ a2 e (n0 + n1) n2 h01 h2 he
    have h0123 : ∀ e > n0 + n1 + n2 + n3, (a0 * a1 * a2 * a3).coeff e = 0 :=
      fun e he => laurent_coeff_mul_eq_zero_of_gt _ a3 e (n0 + n1 + n2) n3 h012 h3 he
    rw [laurent_coeff_mul_at_upper _ a4 (n0 + n1 + n2 + n3) n4 h0123 h4,
      laurent_coeff_mul_at_upper _ a3 (n0 + n1 + n2) n3 h012 h3,
      laurent_coeff_mul_at_upper _ a2 (n0 + n1) n2 h01 h2,
      laurent_coeff_mul_at_upper a0 a1 n0 n1 h0 h1]
  have hdet_coeff : ∀ d : ℤ, (M.det).coeff d =
      ∑ σ : Equiv.Perm (Fin 5),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ j : Fin 5, M (σ j) j).coeff d := by
    intro d
    rw [Matrix.det_apply, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  constructor
  · intro d hd
    rw [hdet_coeff]
    apply Finset.sum_eq_zero
    intro σ _
    by_cases h2 : σ 2 = 4
    · have h0ne : σ 0 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h1ne : σ 1 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h3ne : σ 3 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h4ne : σ 4 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have hprod : (∏ j : Fin 5, M (σ j) j) =
          M (σ 0) 0 * M (σ 1) 1 * M (σ 2) 2 * M (σ 3) 3 * M (σ 4) 4 := by
        rw [Fin.prod_univ_five]
      rw [hprod, h2]
      have hz := hprod_low (M (σ 0) 0) (M (σ 1) 1) (M 4 2) (M (σ 3) 3) (M (σ 4) 4)
        (-1) (-1) (-1) 0 0 (hlow0 _ h0ne) (hlow1 _ h1ne) hlow2 (hlow3 _ h3ne) (hlow4 _ h4ne)
        d (by omega)
      rw [hz, mul_zero]
    · have hprod0 : (∏ j : Fin 5, M (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 5)) (hcol2 (σ 2) h2)
      simp [hprod0]
  · rw [hdet_coeff]
    let σ₀ : Equiv.Perm (Fin 5) :=
      Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2 * Equiv.swap 2 4
    have hsign : Equiv.Perm.sign σ₀ = 1 := by
      simp only [σ₀, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 4)]
      decide
    have hσ₀_0 : σ₀ 0 = 3 := by decide
    have hσ₀_1 : σ₀ 1 = 2 := by decide
    have hσ₀_2 : σ₀ 2 = 4 := by decide
    have hσ₀_3 : σ₀ 3 = 1 := by decide
    have hσ₀_4 : σ₀ 4 = 0 := by decide
    rw [Finset.sum_eq_single σ₀]
    · have hprod : (∏ j : Fin 5, M (σ₀ j) j) =
          M 3 0 * M 2 1 * M 4 2 * M 1 3 * M 0 4 := by
        rw [Fin.prod_univ_five, hσ₀_0, hσ₀_1, hσ₀_2, hσ₀_3, hσ₀_4]
      rw [hsign, Units.val_one, Int.cast_one, one_mul, hprod]
      have hc := hprod_hi (M 3 0) (M 2 1) (M 4 2) (M 1 3) (M 0 4)
        (-1) 0 (-1) 1 1 (hhi0 3 (by decide)) (hhi1 2 (by decide)) hhi2
        (hhi3 1 (by decide)) (hhi4 0 (by decide))
      rw [show (-1 : ℤ) + 0 + (-1) + 1 + 1 = 0 by decide] at hc
      rw [hc]
      simp only [M, echelonMatrix_apply, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single_of_ne (show (1 : ℤ) ≠ 0 by decide), add_zero, mul_one]
    · intro σ _ hσne
      by_cases h2 : σ 2 = 4
      · have h0ne : σ 0 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
        have h1ne : σ 1 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
        have h3ne : σ 3 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
        have h4ne : σ 4 ≠ 4 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
        have hprod : (∏ j : Fin 5, M (σ j) j) =
            M (σ 0) 0 * M (σ 1) 1 * M (σ 2) 2 * M (σ 3) 3 * M (σ 4) 4 := by
          rw [Fin.prod_univ_five]
        rw [hprod, h2]
        have hc := hprod_hi (M (σ 0) 0) (M (σ 1) 1) (M 4 2) (M (σ 3) 3) (M (σ 4) 4)
          (-1) 0 (-1) 1 1 (hhi0 _ h0ne) (hhi1 _ h1ne) hhi2 (hhi3 _ h3ne) (hhi4 _ h4ne)
        rw [show (-1 : ℤ) + 0 + (-1) + 1 + 1 = 0 by decide] at hc
        rw [hc]
        by_cases h3 : σ 3 = 1
        · by_cases h4 : σ 4 = 0
          · by_cases h1 : σ 1 = 2
            · have h0 : σ 0 = 3 := by
                generalize hr0 : σ 0 = r0 at h0ne ⊢
                fin_cases r0 <;> dsimp only at hr0 h0ne ⊢
                · exact absurd (σ.injective (hr0.trans h4.symm)) (by decide)
                · exact absurd (σ.injective (hr0.trans h3.symm)) (by decide)
                · exact absurd (σ.injective (hr0.trans h1.symm)) (by decide)
                · rfl
                · exact absurd rfl h0ne
              exfalso; apply hσne; ext j
              fin_cases j
              · exact congrArg Fin.val (h0.trans hσ₀_0.symm)
              · exact congrArg Fin.val (h1.trans hσ₀_1.symm)
              · exact congrArg Fin.val (h2.trans hσ₀_2.symm)
              · exact congrArg Fin.val (h3.trans hσ₀_3.symm)
              · exact congrArg Fin.val (h4.trans hσ₀_4.symm)
            · have h1eq : σ 1 = 3 := by
                generalize hr1 : σ 1 = r1 at h1 h1ne ⊢
                fin_cases r1 <;> dsimp only at hr1 h1 h1ne ⊢
                · exact absurd (σ.injective (hr1.trans h4.symm)) (by decide)
                · exact absurd (σ.injective (hr1.trans h3.symm)) (by decide)
                · exact absurd rfl h1
                · rfl
                · exact absurd rfl h1ne
              rw [h1eq]
              simp only [M, echelonMatrix_apply,
                HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ -1 by decide),
                mul_zero, zero_mul]
          · have h4z : (M (σ 4) 4).coeff 1 = 0 := by
              generalize hr4 : σ 4 = r4 at h4 h4ne
              fin_cases r4 <;> dsimp only at h4 h4ne ⊢
              · exact absurd rfl h4
              · simp only [M, echelonMatrix_apply,
                  HahnSeries.coeff_single_of_ne (show (1 : ℤ) ≠ 0 by decide)]
              · simp only [M, echelonMatrix_apply,
                  HahnSeries.coeff_single_of_ne (show (1 : ℤ) ≠ 0 by decide)]
              · simp only [M, echelonMatrix_apply, HahnSeries.coeff_zero]
              · exact absurd rfl h4ne
            rw [h4z, mul_zero, mul_zero]
        · have h3z : (M (σ 3) 3).coeff 1 = 0 := by
            generalize hr3 : σ 3 = r3 at h3 h3ne
            fin_cases r3 <;> dsimp only at h3 h3ne ⊢
            · simp only [M, echelonMatrix_apply,
                HahnSeries.coeff_single_of_ne (show (1 : ℤ) ≠ 0 by decide)]
            · exact absurd rfl h3
            · simp only [M, echelonMatrix_apply,
                HahnSeries.coeff_single_of_ne (show (1 : ℤ) ≠ 0 by decide)]
            · simp only [M, echelonMatrix_apply, HahnSeries.coeff_zero]
            · exact absurd rfl h3ne
          rw [h3z, mul_zero, zero_mul, mul_zero]
      · have hprod0 : (∏ j : Fin 5, M (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 5)) (hcol2 (σ 2) h2)
        rw [hprod0, HahnSeries.coeff_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ₀) h

lemma det_iwahori_props {u : Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ)} (hu : InIwahori u) :
    (∀ d < (0 : ℤ), u.det.coeff d = 0) ∧ u.det.coeff 0 ≠ 0 := by
  have hdet_coeff : ∀ d : ℤ, u.det.coeff d =
      ∑ σ : Equiv.Perm (Fin 5),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ j : Fin 5, u (σ j) j).coeff d := by
    intro d
    rw [Matrix.det_apply, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hprod_neg : ∀ (f : Fin 5 → LaurentSeries ℂ),
      (∀ i, ∀ d < (0 : ℤ), (f i).coeff d = 0) →
      (∀ d < (0 : ℤ), (∏ i : Fin 5, f i).coeff d = 0) ∧
      (∏ i : Fin 5, f i).coeff 0 = ∏ i : Fin 5, (f i).coeff 0 := by
    intro f hf
    have h01 : ∀ d < (0 : ℤ), (f 0 * f 1).coeff d = 0 :=
      fun d hd => laurent_coeff_mul_eq_zero_of_lt _ _ d 0 0 (hf 0) (hf 1) hd
    have h012 : ∀ d < (0 : ℤ), (f 0 * f 1 * f 2).coeff d = 0 :=
      fun d hd => laurent_coeff_mul_eq_zero_of_lt _ _ d 0 0 h01 (hf 2) hd
    have h0123 : ∀ d < (0 : ℤ), (f 0 * f 1 * f 2 * f 3).coeff d = 0 :=
      fun d hd => laurent_coeff_mul_eq_zero_of_lt _ _ d 0 0 h012 (hf 3) hd
    have hprod_eq : (∏ i : Fin 5, f i) = f 0 * f 1 * f 2 * f 3 * f 4 := by
      rw [Fin.prod_univ_five]
    constructor
    · intro d hd; rw [hprod_eq]
      exact laurent_coeff_mul_eq_zero_of_lt _ _ d 0 0 h0123 (hf 4) hd
    · rw [hprod_eq, Fin.prod_univ_five]
      have h4 := laurent_coeff_mul_at_bound (f 0 * f 1 * f 2 * f 3) (f 4) 0 0 h0123 (hf 4)
      have h3 := laurent_coeff_mul_at_bound (f 0 * f 1 * f 2) (f 3) 0 0 h012 (hf 3)
      have h2 := laurent_coeff_mul_at_bound (f 0 * f 1) (f 2) 0 0 h01 (hf 2)
      have h1 := laurent_coeff_mul_at_bound (f 0) (f 1) 0 0 (hf 0) (hf 1)
      simp only [add_zero] at h1 h2 h3 h4
      rw [h4, h3, h2, h1]
  constructor
  · intro d hd
    rw [hdet_coeff]
    apply Finset.sum_eq_zero
    intro σ _
    rw [(hprod_neg (fun j => u (σ j) j) (fun j => hu.1 (σ j) j)).1 d hd, mul_zero]
  · rw [hdet_coeff]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 5))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      rw [(hprod_neg (fun j => u j j) (fun j => hu.1 j j)).2]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hu.2.2 j
    · intro σ _ hσne
      rw [(hprod_neg (fun j => u (σ j) j) (fun j => hu.1 (σ j) j)).2]
      have hex : ∃ j : Fin 5, σ j < j := by
        by_contra hall
        push Not at hall
        have hsum_eq : ∑ j : Fin 5, (σ j : ℕ) = ∑ j : Fin 5, (j : ℕ) :=
          Equiv.sum_comp σ (fun j : Fin 5 => (j : ℕ))
        have heq_all : ∀ j : Fin 5, σ j = j := by
          intro j
          have hle : ∀ i ∈ (Finset.univ : Finset (Fin 5)), (i : ℕ) ≤ (σ i : ℕ) :=
            fun i _ => hall i
          have h := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm j (Finset.mem_univ j)
          exact Fin.ext h.symm
        exact hσne (Equiv.ext heq_all)
      obtain ⟨j, hj⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hu.2.1 (σ j) j hj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ 1) h

lemma det_permMatrix_w5 : (permMatrix 5 w5).det = 1 := by
  let σ₀ : Equiv.Perm (Fin 5) := Equiv.swap 0 4 * Equiv.swap 1 3
  have hsign : Equiv.Perm.sign σ₀ = 1 := by
    simp only [σ₀, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 3)]
    decide
  rw [Matrix.det_apply, Finset.sum_eq_single σ₀]
  · rw [hsign, one_smul, Fin.prod_univ_five]
    have h0 : σ₀ 0 = 4 := by decide
    have h1 : σ₀ 1 = 3 := by decide
    have h2 : σ₀ 2 = 2 := by decide
    have h3 : σ₀ 3 = 1 := by decide
    have h4 : σ₀ 4 = 0 := by decide
    rw [h0, h1, h2, h3, h4]
    simp only [permMatrix_w5_apply, HahnSeries.single_mul_single]
    norm_num
  · intro σ _ hσne
    have hex : ∃ j : Fin 5, σ j ≠ σ₀ j := by
      by_contra hall; push Not at hall; exact hσne (Equiv.ext hall)
    obtain ⟨j, hj⟩ := hex
    have h0 : permMatrix 5 w5 (σ j) j = 0 := by
      generalize hr : σ j = r at hj
      fin_cases j <;> fin_cases r <;> try (exact absurd rfl hj)
      all_goals exact permMatrix_w5_apply _ _
    have hp : (∏ i : Fin 5, permMatrix 5 w5 (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [hp, smul_zero]
  · intro h; exact absurd (Finset.mem_univ σ₀) h

lemma inPGLIwahoriOrbit_echelon_iff_unscaled (z : ChartCoord 5 w5 y5 → ℂ)
    (h : InPGLIwahoriOrbit 5 w5 (echelonMatrix 5 w5 y5 z)) :
    ∃ (uL uR : Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ)),
      InIwahori uL ∧ InIwahori uR ∧ echelonMatrix 5 w5 y5 z = uL * permMatrix 5 w5 * uR := by
  obtain ⟨c, uL, uR, hc, huL, huR, hEq⟩ := h
  have hdet_eq : (echelonMatrix 5 w5 y5 z).det = c ^ 5 * (uL.det * uR.det) := by
    rw [hEq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      det_permMatrix_w5, mul_one]
  have hdet_uL := det_iwahori_props huL
  have hdet_uR := det_iwahori_props huR
  have huL_ne : uL.det ≠ 0 := fun h0 => hdet_uL.2 (by simp [h0])
  have huR_ne : uR.det ≠ 0 := fun h0 => hdet_uR.2 (by simp [h0])
  have huL_ge0 : 0 ≤ uL.det.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr huL_ne) (hdet_uL.1 _ (by omega))
  have huR_ge0 : 0 ≤ uR.det.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr huR_ne) (hdet_uR.1 _ (by omega))
  have huL_ord : uL.det.order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hdet_uL.2) huL_ge0
  have huR_ord : uR.det.order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hdet_uR.2) huR_ge0
  have hdet_ech := det_echelon_props z
  have hech_ne : (echelonMatrix 5 w5 y5 z).det ≠ 0 := fun h0 => by
    have := hdet_ech.2; simp [h0] at this
  have hech_le0 : (echelonMatrix 5 w5 y5 z).det.order ≤ 0 :=
    HahnSeries.order_le_of_coeff_ne_zero (by rw [hdet_ech.2]; exact one_ne_zero)
  have hech_ge3 : -3 ≤ (echelonMatrix 5 w5 y5 z).det.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hech_ne) (hdet_ech.1 _ (by omega))
  have hord_mul : ∀ x y : LaurentSeries ℂ, x ≠ 0 → y ≠ 0 → (x * y).order = x.order + y.order := by
    intro x y hx hy
    exact HahnSeries.order_mul_of_ne_zero (mul_ne_zero
      (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hy))
  have hc5_ord : (c ^ 5).order = 5 * c.order := by
    have h2 : (c * c).order = c.order + c.order := hord_mul c c hc hc
    have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
    have h3 : (c * c * c).order = c.order + c.order + c.order := by
      rw [hord_mul (c * c) c hc2 hc, h2]
    have hc3 : c * c * c ≠ 0 := mul_ne_zero hc2 hc
    have h4 : (c * c * c * c).order = c.order + c.order + c.order + c.order := by
      rw [hord_mul (c * c * c) c hc3 hc, h3]
    have hc4 : c * c * c * c ≠ 0 := mul_ne_zero hc3 hc
    have h5 : (c * c * c * c * c).order = c.order + c.order + c.order + c.order + c.order := by
      rw [hord_mul (c * c * c * c) c hc4 hc, h4]
    rw [show c ^ 5 = c * c * c * c * c by ring, h5]; ring
  have hdet_ord : (echelonMatrix 5 w5 y5 z).det.order = 5 * c.order := by
    rw [hdet_eq, hord_mul (c ^ 5) (uL.det * uR.det) (pow_ne_zero 5 hc) (mul_ne_zero huL_ne huR_ne),
      hord_mul uL.det uR.det huL_ne huR_ne, huL_ord, huR_ord, hc5_ord]; ring
  have hc_ord0 : c.order = 0 := by omega
  have hc_neg : ∀ d < (0 : ℤ), c.coeff d = 0 := fun d hd =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hc_zero : c.coeff 0 ≠ 0 := by
    rw [← hc_ord0]; exact HahnSeries.coeff_order_eq_zero.not.mpr hc
  refine ⟨c • uL, uR, ?_, huR, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j d hd
      exact laurent_coeff_mul_eq_zero_of_lt c (uL i j) d 0 0 hc_neg (huL.1 i j) hd
    · intro i j hij
      change (c * uL i j).coeff 0 = 0
      have h0 := laurent_coeff_mul_at_bound c (uL i j) 0 0 hc_neg (huL.1 i j)
      simp only [add_zero] at h0
      rw [h0, huL.2.1 i j hij, mul_zero]
    · intro i
      change (c * uL i i).coeff 0 ≠ 0
      have h0 := laurent_coeff_mul_at_bound c (uL i i) 0 0 hc_neg (huL.1 i i)
      simp only [add_zero] at h0
      rw [h0]
      exact mul_ne_zero hc_zero (huL.2.2 i)
  · rw [hEq]
    apply Matrix.ext; intro i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring

/-! ### Section 5: Infinite matrix rank-bound minor lemma → all 12 generators vanish -/

def mod5Fin (r : ℤ) : Fin 5 :=
  ⟨(r % 5).toNat, by
    have h0 : 0 ≤ r % 5 := Int.emod_nonneg r (by decide)
    have h5 : r % 5 < 5 := Int.emod_lt_of_pos r (by decide)
    omega⟩

lemma mod5Fin_val_int (r : ℤ) : ((mod5Fin r : ℕ) : ℤ) = r % 5 := by
  simp only [mod5Fin]
  exact Int.toNat_of_nonneg (Int.emod_nonneg r (by decide))

noncomputable def infEntry (M : Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ)) (r c : ℤ) : ℂ :=
  (M (mod5Fin r) (mod5Fin c)).coeff (r / 5 - c / 5)

lemma infEntry_iwahori_eq_zero {u : Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ)} (hu : InIwahori u)
    {r c : ℤ} (hrc : r < c) : infEntry u r c = 0 := by
  unfold infEntry
  by_cases hdiv : r / 5 < c / 5
  · exact hu.1 _ _ _ (by omega)
  · have hdeq : r / 5 = c / 5 := by omega
    rw [hdeq, sub_self]
    apply hu.2.1
    have hr := mod5Fin_val_int r
    have hc := mod5Fin_val_int c
    change (mod5Fin r : ℕ) < (mod5Fin c : ℕ)
    omega

lemma infEntry_factorization {uL uR : Matrix (Fin 5) (Fin 5) (LaurentSeries ℂ)}
    (huL : InIwahori uL) (huR : InIwahori uR) (S : Finset ℤ)
    (r c : ℤ) (hS : ∀ b : ℤ, c ≤ b → w5 b ≤ r → b ∈ S) :
    infEntry (uL * permMatrix 5 w5 * uR) r c =
      ∑ b ∈ S, infEntry uL r (w5 b) * infEntry uR b c := by
  have hLw : ∀ (i k : Fin 5),
      (uL * permMatrix 5 w5) i k =
        uL i (mod5Fin (w5 (k : ℤ))) * HahnSeries.single (w5 (k : ℤ) / 5) 1 := by
    intro i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (mod5Fin (w5 (k : ℤ)))]
    · unfold permMatrix
      rw [Matrix.of_apply, if_pos]
      · simp only [Nat.cast_ofNat]
      · simp only [Nat.cast_ofNat]; exact mod5Fin_val_int (w5 (k : ℤ))
    · intro m _ hne
      unfold permMatrix
      rw [Matrix.of_apply, if_neg, mul_zero]
      intro heq; apply hne
      simp only [Nat.cast_ofNat] at heq
      have hm := mod5Fin_val_int (w5 (k : ℤ))
      apply Fin.ext; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLw_coeff : ∀ (i k : Fin 5) (d : ℤ),
      ((uL * permMatrix 5 w5) i k).coeff d =
        (uL i (mod5Fin (w5 (k : ℤ)))).coeff (d - w5 (k : ℤ) / 5) := by
    intro i k d
    rw [hLw, HahnSeries.coeff_mul_single, mul_one]
  change ((uL * permMatrix 5 w5 * uR) (mod5Fin r) (mod5Fin c)).coeff (r / 5 - c / 5) = _
  rw [Matrix.mul_apply, HahnSeries.coeff_sum]
  let Q := Finset.Icc (c / 5) (r / 5 + 3)
  have hterm : ∀ k : Fin 5,
      ((uL * permMatrix 5 w5) (mod5Fin r) k * uR k (mod5Fin c)).coeff (r / 5 - c / 5) =
        ∑ q ∈ Q, infEntry uL r (w5 (5 * q + (k : ℤ))) * infEntry uR (5 * q + (k : ℤ)) c := by
    intro k
    have hlowL : ∀ d < w5 (k : ℤ) / 5, ((uL * permMatrix 5 w5) (mod5Fin r) k).coeff d = 0 := by
      intro d hd; rw [hLw_coeff]; exact huL.1 _ _ _ (by omega)
    rw [laurent_coeff_mul_eq_sum _ _ (r / 5 - c / 5) (w5 (k : ℤ) / 5) 0 hlowL (huR.1 k _)]
    have hwk_ge : -2 ≤ w5 (k : ℤ) / 5 := by fin_cases k <;> decide
    have hshift : ∑ e ∈ Finset.Icc 0 (r / 5 - c / 5 - w5 (k : ℤ) / 5),
        ((uL * permMatrix 5 w5) (mod5Fin r) k).coeff (r / 5 - c / 5 - e) *
          (uR k (mod5Fin c)).coeff e =
        ∑ q ∈ Finset.Icc (c / 5) (r / 5 - w5 (k : ℤ) / 5),
          infEntry uL r (w5 (5 * q + (k : ℤ))) * infEntry uR (5 * q + (k : ℤ)) c := by
      refine Finset.sum_nbij (fun e => e + c / 5) (fun e he => ?_) (fun e1 _ e2 _ h => ?_)
        (fun q hq => ?_) (fun e _ => ?_)
      · simp only [Finset.mem_Icc] at he ⊢; omega
      · dsimp only at h; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hq
        exact ⟨q - c / 5, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega,
          by dsimp only; omega⟩
      · have hmod_b : mod5Fin (5 * (e + c / 5) + (k : ℤ)) = k := by
          apply Fin.ext
          have hv := mod5Fin_val_int (5 * (e + c / 5) + (k : ℤ))
          omega
        have hdiv_b : (5 * (e + c / 5) + (k : ℤ)) / 5 = e + c / 5 := by omega
        have hw_shift : w5 (5 * (e + c / 5) + (k : ℤ)) = w5 (k : ℤ) + 5 * (e + c / 5) := by
          unfold w5; omega
        have hmod_w : mod5Fin (w5 (5 * (e + c / 5) + (k : ℤ))) = mod5Fin (w5 (k : ℤ)) := by
          rw [hw_shift]
          apply Fin.ext
          have h1 := mod5Fin_val_int (w5 (k : ℤ) + 5 * (e + c / 5))
          have h2 := mod5Fin_val_int (w5 (k : ℤ))
          have hmod : (w5 (k : ℤ) + 5 * (e + c / 5)) % 5 = w5 (k : ℤ) % 5 := by omega
          rw [hmod] at h1
          exact Int.ofNat.inj (h1.trans h2.symm)
        have hdiv_w : w5 (5 * (e + c / 5) + (k : ℤ)) / 5 = w5 (k : ℤ) / 5 + (e + c / 5) := by
          rw [hw_shift]; omega
        rw [hLw_coeff]; unfold infEntry
        rw [hmod_b, hdiv_b, hmod_w, hdiv_w]
        congr 2 <;> omega
    rw [hshift]
    refine Finset.sum_subset (fun q hq => by simp only [Q, Finset.mem_Icc] at hq ⊢; omega) ?_
    intro q hq hnot
    simp only [Q, Finset.mem_Icc] at hq hnot
    have hgt : r / 5 - w5 (k : ℤ) / 5 < q := by omega
    have hw_gt : r < w5 (5 * q + (k : ℤ)) := by
      have : w5 (5 * q + (k : ℤ)) = w5 (k : ℤ) + 5 * q := by unfold w5; omega
      omega
    rw [infEntry_iwahori_eq_zero huL hw_gt, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  let B : Finset ℤ := (Q ×ˢ (Finset.univ : Finset (Fin 5))).image (fun p => 5 * p.1 + (p.2 : ℤ))
  have hB_eq : (∑ q ∈ Q, ∑ k : Fin 5,
      infEntry uL r (w5 (5 * q + (k : ℤ))) * infEntry uR (5 * q + (k : ℤ)) c) =
      ∑ b ∈ B, infEntry uL r (w5 b) * infEntry uR b c := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_image fun ⟨q1, k1⟩ _ ⟨q2, k2⟩ _ h => ?_
    dsimp at h
    have hq : q1 = q2 := by omega
    have hk : k1 = k2 := Fin.ext (by omega)
    simp [hq, hk]
  rw [hB_eq]
  have hzero_outside : ∀ b : ℤ, ¬(c ≤ b ∧ w5 b ≤ r) →
      infEntry uL r (w5 b) * infEntry uR b c = 0 := by
    intro b hb
    by_cases hcb : c ≤ b
    · have : r < w5 b := by omega
      rw [infEntry_iwahori_eq_zero huL this, zero_mul]
    · rw [infEntry_iwahori_eq_zero huR (by omega), mul_zero]
  have hB_covers : ∀ b : ℤ, c ≤ b → w5 b ≤ r → b ∈ B := by
    intro b hcb hwr
    simp only [B, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Q,
      Finset.mem_Icc]
    refine ⟨(b / 5, mod5Fin b), ⟨Int.ediv_le_ediv (by decide) hcb, ?_⟩, ?_⟩
    · unfold w5 at hwr; omega
    · dsimp only; have := mod5Fin_val_int b; omega
  have h1 : (∑ b ∈ B, infEntry uL r (w5 b) * infEntry uR b c) =
      ∑ b ∈ B ∩ S, infEntry uL r (w5 b) * infEntry uR b c := by
    symm; refine Finset.sum_subset Finset.inter_subset_left fun b hb hnot => ?_
    apply hzero_outside; rintro ⟨hcb, hwr⟩
    exact hnot (Finset.mem_inter.mpr ⟨hb, hS b hcb hwr⟩)
  have h2 : (∑ b ∈ S, infEntry uL r (w5 b) * infEntry uR b c) =
      ∑ b ∈ B ∩ S, infEntry uL r (w5 b) * infEntry uR b c := by
    symm; refine Finset.sum_subset Finset.inter_subset_right fun b hb hnot => ?_
    apply hzero_outside; rintro ⟨hcb, hwr⟩
    exact hnot (Finset.mem_inter.mpr ⟨hB_covers b hcb hwr, hb⟩)
  rw [h1, ← h2]

lemma det_eq_zero_of_factor_lt {k m : ℕ} (hmk : m < k)
    (A : Matrix (Fin k) (Fin m) ℂ) (B : Matrix (Fin m) (Fin k) ℂ) :
    (A * B).det = 0 := by
  by_contra hne
  have hunit : IsUnit (A * B) :=
    (Matrix.isUnit_iff_isUnit_det (A * B)).mpr (isUnit_iff_ne_zero.mpr hne)
  have hinj : Function.Injective (Matrix.mulVecLin (A * B)) :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hinjB : Function.Injective (Matrix.mulVecLin B) := by
    intro x y hxy
    apply hinj
    simp only [Matrix.mulVecLin_apply] at hxy ⊢
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  have hle : Module.finrank ℂ (Fin k → ℂ) ≤ Module.finrank ℂ (Fin m → ℂ) := by
    have hr := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin B)
    have hker : LinearMap.ker (Matrix.mulVecLin B) = ⊥ := LinearMap.ker_eq_bot.mpr hinjB
    rw [hker, finrank_bot, add_zero] at hr
    rw [← hr]
    exact Submodule.finrank_le _
  simp only [Module.finrank_fin_fun] at hle
  omega

lemma minor_eq_zero_of_inOrbit {z : ChartCoord 5 w5 y5 → ℂ}
    (hz : InPGLIwahoriOrbit 5 w5 (echelonMatrix 5 w5 y5 z))
    {k m : ℕ} (hmk : m < k) (rows cols : Fin k → ℤ) (S : Fin m → ℤ)
    (hS : ∀ (i j : Fin k) (b : ℤ), cols j ≤ b → w5 b ≤ rows i → ∃ s : Fin m, S s = b) :
    (Matrix.of fun i j : Fin k =>
      infEntry (echelonMatrix 5 w5 y5 z) (rows i) (cols j)).det = 0 := by
  obtain ⟨uL, uR, huL, huR, hEq⟩ := inPGLIwahoriOrbit_echelon_iff_unscaled z hz
  let Sfin : Finset ℤ := Finset.univ.image S
  have hcard : Sfin.card < k := lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) hmk
  let e : Fin Sfin.card ≃ Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
  let A : Matrix (Fin k) (Fin Sfin.card) ℂ :=
    Matrix.of fun i s => infEntry uL (rows i) (w5 (e s).1)
  let B : Matrix (Fin Sfin.card) (Fin k) ℂ :=
    Matrix.of fun s j => infEntry uR (e s).1 (cols j)
  have hmat : (Matrix.of fun i j : Fin k => infEntry (echelonMatrix 5 w5 y5 z) (rows i) (cols j)) =
      A * B := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, hEq]
    rw [infEntry_factorization huL huR Sfin (rows i) (cols j) (fun b hcb hwr => by
      obtain ⟨s, hs⟩ := hS i j b hcb hwr
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)]
    rw [← Finset.sum_coe_sort Sfin (fun b => infEntry uL (rows i) (w5 b) * infEntry uR b (cols j))]
    exact (Equiv.sum_comp e
      (fun b : Sfin => infEntry uL (rows i) (w5 b.1) * infEntry uR b.1 (cols j))).symm
  rw [hmat]
  exact det_eq_zero_of_factor_lt hcard A B

lemma det4_expand (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 by rfl, pow_zero, pow_one,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, show (-1 : ℂ) ^ 3 = -1 by norm_num,
    show (0 : Fin 4).succAbove 0 = 1 by decide,
    show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide,
    show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide,
    show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide,
    show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide,
    show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide,
    show (0 : Fin 3).succ = (1 : Fin 4) by decide,
    show (1 : Fin 3).succ = (2 : Fin 4) by decide,
    show (2 : Fin 3).succ = (3 : Fin 4) by decide]
  ring

lemma orbit_vanishes_on_12_gens (z : ChartCoord 5 w5 y5 → ℂ)
    (hz : InPGLIwahoriOrbit 5 w5 (echelonMatrix 5 w5 y5 z)) :
    z cc1 = 0 ∧ z cc2 = 0 ∧ z cc6 = 0 ∧ z cc7 = 0 ∧ z cc8 = 0 ∧ z cc9 = 0 ∧
    z cc10 = 0 ∧ z cc12 = 0 ∧ z cc13 = 0 ∧
    (-(z cc4)) * z cc0 - z cc5 * z cc11 = 0 ∧
    (-(z cc4)) * z cc3 - z cc5 * z cc14 = 0 ∧
    z cc11 * z cc3 - z cc14 * z cc0 = 0 := by
  have h2x2_S5 : ∀ (r0 r1 c0 c1 : ℤ), r0 ≤ 1 → r1 ≤ 1 → 2 ≤ c0 → 2 ≤ c1 →
      infEntry (echelonMatrix 5 w5 y5 z) r0 c0 * infEntry (echelonMatrix 5 w5 y5 z) r1 c1 -
      infEntry (echelonMatrix 5 w5 y5 z) r0 c1 * infEntry (echelonMatrix 5 w5 y5 z) r1 c0 = 0 := by
    intro r0 r1 c0 c1 hr0 hr1 hc0 hc1
    have h := minor_eq_zero_of_inOrbit hz (k := 2) (m := 1) (by omega)
      ![r0, r1] ![c0, c1] ![5] (fun i j b hcb hwr => by
        refine ⟨0, ?_⟩
        have hr : ![r0, r1] i ≤ 1 := by fin_cases i <;> assumption
        have hc : 2 ≤ ![c0, c1] j := by fin_cases j <;> assumption
        dsimp; unfold w5 at hwr; omega)
    rw [Matrix.det_fin_two] at h
    simpa using h
  have h2x2_r2c4 : ∀ (r0 r1 c0 c1 : ℤ), r0 ≤ 2 → r1 ≤ 2 → 4 ≤ c0 → 4 ≤ c1 →
      infEntry (echelonMatrix 5 w5 y5 z) r0 c0 * infEntry (echelonMatrix 5 w5 y5 z) r1 c1 -
      infEntry (echelonMatrix 5 w5 y5 z) r0 c1 * infEntry (echelonMatrix 5 w5 y5 z) r1 c0 = 0 := by
    intro r0 r1 c0 c1 hr0 hr1 hc0 hc1
    have h := minor_eq_zero_of_inOrbit hz (k := 2) (m := 1) (by omega)
      ![r0, r1] ![c0, c1] ![5] (fun i j b hcb hwr => by
        refine ⟨0, ?_⟩
        have hr : ![r0, r1] i ≤ 2 := by fin_cases i <;> assumption
        have hc : 4 ≤ ![c0, c1] j := by fin_cases j <;> assumption
        dsimp; unfold w5 at hwr; omega)
    rw [Matrix.det_fin_two] at h
    simpa using h
  have h4x4_r5c3 : ∀ (rows cols : Fin 4 → ℤ),
      (∀ i, rows i ≤ 5) → (∀ j, 3 ≤ cols j) →
      (Matrix.of fun i j : Fin 4 =>
        infEntry (echelonMatrix 5 w5 y5 z) (rows i) (cols j)).det = 0 := by
    intro rows cols hr hc
    exact minor_eq_zero_of_inOrbit hz (k := 4) (m := 3) (by omega) rows cols ![5, 6, 10]
      (fun i j b hcb hwr => by
        have hri := hr i; have hcj := hc j
        unfold w5 at hwr
        have hb : b = 5 ∨ b = 6 ∨ b = 10 := by omega
        rcases hb with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩)
  have h4x4_r6c4 : ∀ (rows cols : Fin 4 → ℤ),
      (∀ i, rows i ≤ 6) → (∀ j, 4 ≤ cols j) →
      (Matrix.of fun i j : Fin 4 =>
        infEntry (echelonMatrix 5 w5 y5 z) (rows i) (cols j)).det = 0 := by
    intro rows cols hr hc
    exact minor_eq_zero_of_inOrbit hz (k := 4) (m := 3) (by omega) rows cols ![5, 6, 10]
      (fun i j b hcb hwr => by
        have hri := hr i; have hcj := hc j
        unfold w5 at hwr
        have hb : b = 5 ∨ b = 6 ∨ b = 10 := by omega
        rcases hb with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩)
  have hz8 : z cc8 = 0 := by
    have h := h2x2_S5 (-1) 0 2 3 (by omega) (by omega) (by omega) (by omega)
    simpa [infEntry, mod5Fin, echelonMatrix_apply, HahnSeries.coeff_single] using h
  have hz12 : z cc12 = 0 := by
    have h := h2x2_S5 (-1) 0 2 4 (by omega) (by omega) (by omega) (by omega)
    simpa [infEntry, mod5Fin, echelonMatrix_apply, HahnSeries.coeff_single] using h
  have hz1 : z cc1 = 0 := by
    have h := h2x2_S5 (-1) 0 2 5 (by omega) (by omega) (by omega) (by omega)
    simpa [infEntry, mod5Fin, echelonMatrix_apply, HahnSeries.coeff_single] using h
  have hz9 : z cc9 = 0 := by
    have h := h2x2_S5 (-1) 1 2 3 (by omega) (by omega) (by omega) (by omega)
    simpa [infEntry, mod5Fin, echelonMatrix_apply, HahnSeries.coeff_single] using h
  have hz13 : z cc13 = 0 := by
    have h := h2x2_S5 (-1) 1 2 4 (by omega) (by omega) (by omega) (by omega)
    simpa [infEntry, mod5Fin, echelonMatrix_apply, HahnSeries.coeff_single] using h
  have hz2 : z cc2 = 0 := by
    have h := h2x2_S5 (-1) 1 2 5 (by omega) (by omega) (by omega) (by omega)
    simpa [infEntry, mod5Fin, echelonMatrix_apply, HahnSeries.coeff_single] using h
  have hq3 : z cc11 * z cc3 - z cc14 * z cc0 = 0 := by
    have h := h2x2_r2c4 (-1) 2 4 5 (by omega) (by omega) (by omega) (by omega)
    simp [infEntry, mod5Fin, echelonMatrix_apply, HahnSeries.coeff_single] at h
    linear_combination h
  have hz7 : z cc7 = 0 := by
    have h := h4x4_r5c3 ![-1, 3, 4, 5] ![3, 4, 5, 7] (by intro i; fin_cases i <;> decide)
      (by intro j; fin_cases j <;> decide)
    rw [det4_expand] at h
    simp [infEntry, mod5Fin, echelonMatrix_apply, hz1, hz8, hz12] at h
    linear_combination h
  have hz10 : z cc10 = 0 := by
    have h := h4x4_r5c3 ![2, 3, 4, 5] ![3, 4, 5, 7] (by intro i; fin_cases i <;> decide)
      (by intro j; fin_cases j <;> decide)
    rw [det4_expand] at h
    simp [infEntry, mod5Fin, echelonMatrix_apply, hz1, hz8, hz12] at h
    linear_combination h
  have hq1 : (-(z cc4)) * z cc0 - z cc5 * z cc11 = 0 := by
    have h := h4x4_r5c3 ![-1, 3, 4, 5] ![4, 5, 6, 7] (by intro i; fin_cases i <;> decide)
      (by intro j; fin_cases j <;> decide)
    rw [det4_expand] at h
    simp [infEntry, mod5Fin, echelonMatrix_apply, hz1, hz12] at h
    linear_combination h
  have hq2 : (-(z cc4)) * z cc3 - z cc5 * z cc14 = 0 := by
    have h := h4x4_r5c3 ![2, 3, 4, 5] ![4, 5, 6, 7] (by intro i; fin_cases i <;> decide)
      (by intro j; fin_cases j <;> decide)
    rw [det4_expand] at h
    simp [infEntry, mod5Fin, echelonMatrix_apply, hz1, hz12] at h
    linear_combination h
  have hz6 : z cc6 = 0 := by
    have h := h4x4_r6c4 ![3, 4, 5, 6] ![4, 5, 6, 7] (by intro i; fin_cases i <;> decide)
      (by intro j; fin_cases j <;> decide)
    rw [det4_expand] at h
    simp [infEntry, mod5Fin, echelonMatrix_apply, hz1, hz2, hz12, hz13] at h
    exact h
  exact ⟨hz1, hz2, hz6, hz7, hz8, hz9, hz10, hz12, hz13, hq1, hq2, hq3⟩

/-! ### Section 6: Polynomial vanishing on `(ℂˣ)^5` and chart ring isomorphism -/

lemma mvPoly_eq_zero_of_eval_ne_zero : ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℂ),
    (∀ x : Fin k → ℂ, (∀ i, x i ≠ 0) → MvPolynomial.eval x p = 0) → p = 0
  | 0, p, hp => by
    have h0 := hp Fin.elim0 (fun i => i.elim0)
    have hpC : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb; exact absurd (Finsupp.ext fun i => i.elim0) hb
      · intro h; simp [MvPolynomial.notMem_support_iff.mp h]
    rw [hpC, h0, map_zero]
  | k + 1, p, hp => by
    apply (MvPolynomial.finSuccEquiv ℂ k).injective
    rw [map_zero]
    let P := MvPolynomial.finSuccEquiv ℂ k p
    apply Polynomial.ext
    intro d
    rw [Polynomial.coeff_zero]
    apply mvPoly_eq_zero_of_eval_ne_zero (P.coeff d)
    intro y hy
    let Q : Polynomial ℂ := P.map (MvPolynomial.eval y)
    have hQ_eval : ∀ z : ℂ, Polynomial.eval z Q = MvPolynomial.eval (Fin.cons z y) p := by
      intro z
      have hhom : ((Polynomial.evalRingHom z).comp
          (Polynomial.mapRingHom (MvPolynomial.eval y))).comp
          (MvPolynomial.finSuccEquiv ℂ k).toRingHom = MvPolynomial.eval (Fin.cons z y) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [MvPolynomial.finSuccEquiv_apply]
        · intro i; refine Fin.cases ?_ ?_ i <;>
            simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
      exact RingHom.congr_fun hhom p
    have hQ_zero : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : Set.Infinite {z : ℂ | z ≠ 0} :=
        Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ))
          (fun a b h => by exact_mod_cast (Nat.succ.inj (Nat.cast_injective h)))
          (fun n => by rw [Set.mem_ofPred_eq]; exact_mod_cast Nat.succ_ne_zero n)
      refine hinf.mono fun z hz => ?_
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ_eval]
      apply hp
      intro i; refine Fin.cases hz hy i
    have hc : Q.coeff d = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
    simpa [Q, Polynomial.coeff_map] using hc



noncomputable def proj6 : MvPolynomial (ChartCoord 5 w5 y5) ℂ →ₐ[ℂ] P6 :=
  MvPolynomial.aeval fun p =>
    match coordIdx p with
    | 0 => MvPolynomial.X 4
    | 3 => MvPolynomial.X 5
    | 4 => -MvPolynomial.X 0
    | 5 => MvPolynomial.X 3
    | 11 => MvPolynomial.X 1
    | 14 => MvPolynomial.X 2
    | _ => 0

noncomputable def incl15 : P6 →ₐ[ℂ] MvPolynomial (ChartCoord 5 w5 y5) ℂ :=
  MvPolynomial.aeval fun i : Fin 6 =>
    match i with
    | 0 => -MvPolynomial.X cc4
    | 1 => MvPolynomial.X cc11
    | 2 => MvPolynomial.X cc14
    | 3 => MvPolynomial.X cc5
    | 4 => MvPolynomial.X cc0
    | 5 => MvPolynomial.X cc3

lemma proj6_X (p : ChartCoord 5 w5 y5) :
    proj6 (MvPolynomial.X p) =
      match coordIdx p with
      | 0 => MvPolynomial.X 4
      | 3 => MvPolynomial.X 5
      | 4 => -MvPolynomial.X 0
      | 5 => MvPolynomial.X 3
      | 11 => MvPolynomial.X 1
      | 14 => MvPolynomial.X 2
      | _ => 0 := MvPolynomial.aeval_X _ p

lemma incl15_X (i : Fin 6) :
    incl15 (MvPolynomial.X i) =
      match i with
      | 0 => -MvPolynomial.X cc4
      | 1 => MvPolynomial.X cc11
      | 2 => MvPolynomial.X cc14
      | 3 => MvPolynomial.X cc5
      | 4 => MvPolynomial.X cc0
      | 5 => MvPolynomial.X cc3 := MvPolynomial.aeval_X _ i

lemma segreHom_X (i : Fin 6) :
    segreHom (MvPolynomial.X i) =
      match i with
      | 0 => MvPolynomial.X 0 * MvPolynomial.X 2
      | 1 => MvPolynomial.X 0 * MvPolynomial.X 3
      | 2 => MvPolynomial.X 0 * MvPolynomial.X 4
      | 3 => MvPolynomial.X 1 * MvPolynomial.X 2
      | 4 => MvPolynomial.X 1 * MvPolynomial.X 3
      | 5 => MvPolynomial.X 1 * MvPolynomial.X 4 := MvPolynomial.aeval_X _ i

lemma proj6_comp_incl15 : proj6.comp incl15 = AlgHom.id ℂ P6 := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply, incl15_X]
  fin_cases i
  · dsimp only; rw [map_neg, proj6_X]; change -(-MvPolynomial.X 0) = MvPolynomial.X 0; rw [neg_neg]
  · dsimp only; rw [proj6_X]; rfl
  · dsimp only; rw [proj6_X]; rfl
  · dsimp only; rw [proj6_X]; rfl
  · dsimp only; rw [proj6_X]; rfl
  · dsimp only; rw [proj6_X]; rfl

lemma schubertChartIdeal_eq_comap (hker : RingHom.ker segreHom.toRingHom = I6) :
    schubertChartIdeal 5 w5 y5 = Ideal.comap proj6.toRingHom I6 := by
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_comap, ← hker, RingHom.mem_ker]
    apply mvPoly_eq_zero_of_eval_ne_zero
    intro x hx
    have horb := paramPt_inOrbit (x 0) (x 1) (x 2) (x 3) (x 4) (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)
    have hf0 : MvPolynomial.eval (paramPt (x 0) (x 1) (x 2) (x 3) (x 4)) f = 0 :=
      Ideal.mem_iInf.mp hf ⟨paramPt (x 0) (x 1) (x 2) (x 3) (x 4), horb⟩
    have hev : (MvPolynomial.eval x).comp (segreHom.toRingHom.comp proj6.toRingHom) =
        MvPolynomial.eval (paramPt (x 0) (x 1) (x 2) (x 3) (x 4)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          proj6, segreHom, MvPolynomial.aeval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq]
      · intro p
        change MvPolynomial.eval x (segreHom (proj6 (MvPolynomial.X p))) =
          MvPolynomial.eval (paramPt (x 0) (x 1) (x 2) (x 3) (x 4)) (MvPolynomial.X p)
        rw [proj6_X, MvPolynomial.eval_X]
        rcases chartCoord_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · change MvPolynomial.eval x (segreHom (MvPolynomial.X 4)) = x 1 * x 3
          rw [segreHom_X, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom (MvPolynomial.X 5)) = x 1 * x 4
          rw [segreHom_X, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        · change MvPolynomial.eval x (segreHom (-MvPolynomial.X 0)) = -(x 0 * x 2)
          rw [map_neg, segreHom_X, map_neg, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        · change MvPolynomial.eval x (segreHom (MvPolynomial.X 3)) = x 1 * x 2
          rw [segreHom_X, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom (MvPolynomial.X 1)) = x 0 * x 3
          rw [segreHom_X, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom 0) = 0; rw [map_zero, map_zero]
        · change MvPolynomial.eval x (segreHom (MvPolynomial.X 2)) = x 0 * x 4
          rw [segreHom_X, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    have hcomp := RingHom.congr_fun hev f
    simpa [hf0] using hcomp
  · intro f hf
    rw [Ideal.mem_comap] at hf
    rw [schubertChartIdeal, Ideal.mem_iInf]
    rintro ⟨z, hz⟩
    rw [RingHom.mem_ker]
    have h12 := orbit_vanishes_on_12_gens z hz
    have hfactor : ∀ g : MvPolynomial (ChartCoord 5 w5 y5) ℂ,
        MvPolynomial.eval z g = MvPolynomial.eval z (incl15 (proj6 g)) := by
      intro g
      have hhom : (MvPolynomial.eval z).comp (incl15.toRingHom.comp proj6.toRingHom) =
          MvPolynomial.eval z := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            incl15, proj6, MvPolynomial.aeval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq]
        · intro p
          change MvPolynomial.eval z (incl15 (proj6 (MvPolynomial.X p))) =
            MvPolynomial.eval z (MvPolynomial.X p)
          rw [proj6_X, MvPolynomial.eval_X]
          rcases chartCoord_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · change MvPolynomial.eval z (incl15 (MvPolynomial.X 4)) = z cc0
            rw [incl15_X, MvPolynomial.eval_X]
          · change MvPolynomial.eval z (incl15 0) = z cc1; rw [map_zero, map_zero, h12.1]
          · change MvPolynomial.eval z (incl15 0) = z cc2; rw [map_zero, map_zero, h12.2.1]
          · change MvPolynomial.eval z (incl15 (MvPolynomial.X 5)) = z cc3
            rw [incl15_X, MvPolynomial.eval_X]
          · change MvPolynomial.eval z (incl15 (-MvPolynomial.X 0)) = z cc4
            rw [map_neg, incl15_X, neg_neg, MvPolynomial.eval_X]
          · change MvPolynomial.eval z (incl15 (MvPolynomial.X 3)) = z cc5
            rw [incl15_X, MvPolynomial.eval_X]
          · change MvPolynomial.eval z (incl15 0) = z cc6; rw [map_zero, map_zero, h12.2.2.1]
          · change MvPolynomial.eval z (incl15 0) = z cc7; rw [map_zero, map_zero, h12.2.2.2.1]
          · change MvPolynomial.eval z (incl15 0) = z cc8; rw [map_zero, map_zero, h12.2.2.2.2.1]
          · change MvPolynomial.eval z (incl15 0) = z cc9; rw [map_zero, map_zero, h12.2.2.2.2.2.1]
          · change MvPolynomial.eval z (incl15 0) = z cc10
            rw [map_zero, map_zero, h12.2.2.2.2.2.2.1]
          · change MvPolynomial.eval z (incl15 (MvPolynomial.X 1)) = z cc11
            rw [incl15_X, MvPolynomial.eval_X]
          · change MvPolynomial.eval z (incl15 0) = z cc12
            rw [map_zero, map_zero, h12.2.2.2.2.2.2.2.1]
          · change MvPolynomial.eval z (incl15 0) = z cc13
            rw [map_zero, map_zero, h12.2.2.2.2.2.2.2.2.1]
          · change MvPolynomial.eval z (incl15 (MvPolynomial.X 2)) = z cc14
            rw [incl15_X, MvPolynomial.eval_X]
      exact (RingHom.congr_fun hhom g).symm
    rw [hfactor f]
    have hI6_ker : I6 ≤ RingHom.ker ((MvPolynomial.eval z).comp incl15.toRingHom) := by
      rw [I6, Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hq with rfl | rfl | rfl
      · change MvPolynomial.eval z (incl15 (MvPolynomial.X 0 * MvPolynomial.X 4 -
          MvPolynomial.X 3 * MvPolynomial.X 1)) = 0
        simp only [map_sub, map_mul, incl15_X, map_neg, MvPolynomial.eval_X]
        exact h12.2.2.2.2.2.2.2.2.2.1
      · change MvPolynomial.eval z (incl15 (MvPolynomial.X 0 * MvPolynomial.X 5 -
          MvPolynomial.X 3 * MvPolynomial.X 2)) = 0
        simp only [map_sub, map_mul, incl15_X, map_neg, MvPolynomial.eval_X]
        exact h12.2.2.2.2.2.2.2.2.2.2.1
      · change MvPolynomial.eval z (incl15 (MvPolynomial.X 1 * MvPolynomial.X 5 -
          MvPolynomial.X 2 * MvPolynomial.X 4)) = 0
        simp only [map_sub, map_mul, incl15_X, MvPolynomial.eval_X]
        exact h12.2.2.2.2.2.2.2.2.2.2.2
    exact hI6_ker hf

lemma chartIdeal_le_eval0 (hker : RingHom.ker segreHom.toRingHom = I6) :
    schubertChartIdeal 5 w5 y5 ≤
      RingHom.ker (MvPolynomial.eval (0 : ChartCoord 5 w5 y5 → ℂ)) := by
  rw [schubertChartIdeal_eq_comap hker]
  intro f hf
  rw [Ideal.mem_comap] at hf
  have hhom : (MvPolynomial.eval (0 : Fin 6 → ℂ)).comp proj6.toRingHom =
      MvPolynomial.eval (0 : ChartCoord 5 w5 y5 → ℂ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        proj6, MvPolynomial.aeval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq]
    · intro p
      change MvPolynomial.eval (0 : Fin 6 → ℂ) (proj6 (MvPolynomial.X p)) =
        MvPolynomial.eval (0 : ChartCoord 5 w5 y5 → ℂ) (MvPolynomial.X p)
      rw [proj6_X, MvPolynomial.eval_X]
      rcases chartCoord_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 4) = 0
        rw [MvPolynomial.eval_X]; rfl
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 5) = 0
        rw [MvPolynomial.eval_X]; rfl
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) (-MvPolynomial.X 0) = 0
        rw [map_neg, MvPolynomial.eval_X, Pi.zero_apply, neg_zero]
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 3) = 0
        rw [MvPolynomial.eval_X]; rfl
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 1) = 0
        rw [MvPolynomial.eval_X]; rfl
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
      · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 2) = 0
        rw [MvPolynomial.eval_X]; rfl
  rw [RingHom.mem_ker, ← RingHom.congr_fun hhom f, RingHom.comp_apply]
  have hI60 : I6 ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 6 → ℂ)) := by
    rw [I6, Ideal.span_le]; intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> simp [RingHom.mem_ker, xB, xE, xF, xA, xC, xD]
  exact hI60 hf

/-- Explicit `ℂ`-algebra isomorphism `SchubertChartRing 5 w5 y5 ≃ₐ[ℂ] R6`. -/
noncomputable def chartRingEquivR6 (hker : RingHom.ker segreHom.toRingHom = I6) :
    SchubertChartRing 5 w5 y5 ≃ₐ[ℂ] R6 := by
  have hI := schubertChartIdeal_eq_comap hker
  let fwd : SchubertChartRing 5 w5 y5 →ₐ[ℂ] R6 :=
    Ideal.Quotient.liftₐ (schubertChartIdeal 5 w5 y5)
      ((Ideal.Quotient.mkₐ ℂ I6).comp proj6) (fun f hf => by
        rw [hI, Ideal.mem_comap] at hf
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  let bwd : R6 →ₐ[ℂ] SchubertChartRing 5 w5 y5 :=
    Ideal.Quotient.liftₐ I6
      ((Ideal.Quotient.mkₐ ℂ (schubertChartIdeal 5 w5 y5)).comp incl15) (fun q hq => by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [hI, Ideal.mem_comap]
        have := AlgHom.congr_fun proj6_comp_incl15 q
        simpa [AlgHom.comp_apply] using (this.symm ▸ hq))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I6 (proj6 (incl15 q)) = Ideal.Quotient.mk I6 q
    have := AlgHom.congr_fun proj6_comp_incl15 q
    simpa [AlgHom.comp_apply] using congrArg (Ideal.Quotient.mk I6) this
  · apply AlgHom.ext; intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (schubertChartIdeal 5 w5 y5) (incl15 (proj6 f)) =
      Ideal.Quotient.mk (schubertChartIdeal 5 w5 y5) f
    apply Ideal.Quotient.eq.mpr
    rw [hI, Ideal.mem_comap, map_sub]
    change proj6 (incl15 (proj6 f)) - proj6 f ∈ I6
    have := AlgHom.congr_fun proj6_comp_incl15 (proj6 f)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
    rw [this, sub_self]
    exact I6.zero_mem


/-! ### Final Bridge: `SchubertLocalRing hy5` is NOT Gorenstein -/

lemma hy5 :
    schubertChartIdeal 5 w5 y5 ≤
      RingHom.ker (MvPolynomial.eval (0 : ChartCoord 5 w5 y5 → ℂ)) :=
  chartIdeal_le_eval0 ker_segreHom_eq_I6

lemma eval0_proj6_eq :
    (MvPolynomial.eval (0 : Fin 6 → ℂ)).comp proj6.toRingHom =
      MvPolynomial.eval (0 : ChartCoord 5 w5 y5 → ℂ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      proj6, MvPolynomial.aeval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq]
  · intro p
    change MvPolynomial.eval (0 : Fin 6 → ℂ) (proj6 (MvPolynomial.X p)) =
      MvPolynomial.eval (0 : ChartCoord 5 w5 y5 → ℂ) (MvPolynomial.X p)
    rw [proj6_X, MvPolynomial.eval_X]
    rcases chartCoord_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 4) = 0
      rw [MvPolynomial.eval_X]; rfl
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 5) = 0
      rw [MvPolynomial.eval_X]; rfl
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) (-MvPolynomial.X 0) = 0
      rw [map_neg, MvPolynomial.eval_X, Pi.zero_apply, neg_zero]
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 3) = 0
      rw [MvPolynomial.eval_X]; rfl
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 1) = 0
      rw [MvPolynomial.eval_X]; rfl
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) 0 = 0; exact map_zero _
    · change MvPolynomial.eval (0 : Fin 6 → ℂ) (MvPolynomial.X 2) = 0
      rw [MvPolynomial.eval_X]; rfl

lemma not_isGorenstein_of_isLocalization
    (A : Type) [CommRing A] [Algebra ℂ A] [Algebra R6 A] [IsScalarTower ℂ R6 A]
    [IsLocalization S6 A] : ¬ IsGorensteinLocalRing A := by
  obtain ⟨hr1, hr2, hr3, hr4, ⟨eB4⟩⟩ := loc_regSeq4_and_B4 A
  rintro ⟨d, hd⟩
  exact not_hasInjectiveDimensionLE_of_regSeq4
    (qI6 A xB) (qI6 A (xA - xE)) (qI6 A (xC - xF)) (qI6 A xD)
    _ _ _ _ rfl rfl rfl rfl hr1 hr2 hr3 hr4 eB4 d hd

lemma not_isGorenstein_y5 : ¬ IsGorensteinLocalRing (SchubertLocalRing hy5) := by
  let A := SchubertLocalRing hy5
  let S_chart : Submonoid (SchubertChartRing 5 w5 y5) :=
    (nonZeroDivisors ℂ).comap (evalOrigin hy5).toMonoidHom
  let e : SchubertChartRing 5 w5 y5 ≃ₐ[ℂ] R6 := chartRingEquivR6 ker_segreHom_eq_I6
  have heval : ∀ x : SchubertChartRing 5 w5 y5, eval0R6 (e x) = evalOrigin hy5 x := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change MvPolynomial.eval (0 : Fin 6 → ℂ) (proj6 f) =
      MvPolynomial.eval (0 : ChartCoord 5 w5 y5 → ℂ) f
    exact RingHom.congr_fun eval0_proj6_eq f
  let algR6A : Algebra R6 A :=
    ((algebraMap (SchubertChartRing 5 w5 y5) A).comp e.symm.toRingHom).toAlgebra
  have towerA : IsScalarTower ℂ R6 A :=
    ⟨fun c r a => by
      have hsmul : ∀ (x : SchubertChartRing 5 w5 y5),
          algebraMap (SchubertChartRing 5 w5 y5) A (c • x) =
            c • algebraMap (SchubertChartRing 5 w5 y5) A x := fun x =>
        map_smul (IsScalarTower.toAlgHom ℂ (SchubertChartRing 5 w5 y5) A) c x
      change algebraMap (SchubertChartRing 5 w5 y5) A (e.symm (c • r)) * a =
        c • (algebraMap (SchubertChartRing 5 w5 y5) A (e.symm r) * a)
      rw [map_smul, hsmul, smul_mul_assoc]⟩
  have isLocA : IsLocalization S6 A := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨s, hs⟩
      change IsUnit (algebraMap (SchubertChartRing 5 w5 y5) A (e.symm s))
      have hs' : e.symm s ∈ S_chart := by
        show evalOrigin hy5 (e.symm s) ∈ nonZeroDivisors ℂ
        rw [← heval (e.symm s), e.apply_symm_apply]
        exact hs
      exact IsLocalization.map_units A ⟨e.symm s, hs'⟩
    · intro z
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S_chart z
      refine ⟨⟨e r, ⟨e s.1, ?_⟩⟩, ?_⟩
      · show eval0R6 (e s.1) ∈ nonZeroDivisors ℂ
        rw [heval]; exact s.2
      · change z * algebraMap (SchubertChartRing 5 w5 y5) A (e.symm (e s.1)) =
          algebraMap (SchubertChartRing 5 w5 y5) A (e.symm (e r))
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact hrs
    · intro x y hxy
      change algebraMap (SchubertChartRing 5 w5 y5) A (e.symm x) =
        algebraMap (SchubertChartRing 5 w5 y5) A (e.symm y) at hxy
      obtain ⟨⟨c, hc⟩, hceq⟩ := IsLocalization.exists_of_eq (M := S_chart) hxy
      refine ⟨⟨e c, ?_⟩, ?_⟩
      · show eval0R6 (e c) ∈ nonZeroDivisors ℂ
        rw [heval]; exact hc
      · apply e.symm.injective
        rw [map_mul, map_mul, e.symm_apply_apply]
        exact hceq
  exact @not_isGorenstein_of_isLocalization A _ _ algR6A towerA isLocA

end OMA.Mo161679Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161679.main) := by
  intro hmain
  exact OMA.Mo161679Disproof.not_isGorenstein_y5
    (hmain 5 (by decide)
      OMA.Mo161679Disproof.w5 OMA.Mo161679Disproof.w5_isMinimal
      OMA.Mo161679Disproof.y5 OMA.Mo161679Disproof.y5_isAffinePerm
      OMA.Mo161679Disproof.sum_y5_eq_sum_w5 OMA.Mo161679Disproof.hy5)
