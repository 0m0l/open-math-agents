import OMAStatements.S_mo_357763
import Mathlib

open OMA.S_mo_357763

namespace OMA.P_mo_357763

open Classical

/-! ### Section 1: Characters, Weyl Action, Laurent Evaluation, and Centralizer Root Datum -/

lemma evalChar_zero {k : Type} [Field k] {r : ℕ} (t : Torus k r) :
    evalChar t 0 = 1 := by
  simp [evalChar]

lemma evalChar_add {k : Type} [Field k] {r : ℕ} (t : Torus k r) (α β : Fin r → ℤ) :
    evalChar t (α + β) = evalChar t α * evalChar t β := by
  simp only [evalChar, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

lemma evalChar_neg {k : Type} [Field k] {r : ℕ} (t : Torus k r) (α : Fin r → ℤ) :
    evalChar t (-α) = (evalChar t α)⁻¹ := by
  simp only [evalChar, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

lemma evalChar_sub {k : Type} [Field k] {r : ℕ} (t : Torus k r) (α β : Fin r → ℤ) :
    evalChar t (α - β) = evalChar t α * (evalChar t β)⁻¹ := by
  rw [sub_eq_add_neg, evalChar_add, evalChar_neg]

lemma evalChar_zsmul {k : Type} [Field k] {r : ℕ} (t : Torus k r) (c : ℤ) (α : Fin r → ℤ) :
    evalChar t (c • α) = (evalChar t α) ^ c := by
  simp only [evalChar, Pi.smul_apply, smul_eq_mul, mul_comm c, zpow_mul, Finset.prod_zpow]

lemma evalChar_nsmul {k : Type} [Field k] {r : ℕ} (t : Torus k r) (n : ℕ) (α : Fin r → ℤ) :
    evalChar t (n • α) = (evalChar t α) ^ n := by
  simpa using evalChar_zsmul t (n : ℤ) α

lemma evalChar_single {k : Type} [Field k] {r : ℕ} (t : Torus k r) (i : Fin r) :
    evalChar t (Pi.single i (1 : ℤ)) = t i := by
  simp [evalChar, Pi.single_apply]

lemma evalChar_sum {k : Type} [Field k] {r : ℕ} {ι : Type*} (s : Finset ι)
    (t : Torus k r) (f : ι → Fin r → ℤ) :
    evalChar t (∑ i ∈ s, f i) = ∏ i ∈ s, evalChar t (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [evalChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, evalChar_add, ih]

lemma evalChar_mul_torus {k : Type} [Field k] {r : ℕ} (t₁ t₂ : Torus k r) (α : Fin r → ℤ) :
    evalChar (t₁ * t₂) α = evalChar t₁ α * evalChar t₂ α := by
  simp only [evalChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

lemma evalChar_one_torus {k : Type} [Field k] {r : ℕ} (α : Fin r → ℤ) :
    evalChar (1 : Torus k r) α = 1 := by
  simp [evalChar]

lemma evalChar_inv_torus {k : Type} [Field k] {r : ℕ} (t : Torus k r) (α : Fin r → ℤ) :
    evalChar t⁻¹ α = (evalChar t α)⁻¹ := by
  simp only [evalChar, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]

lemma vec_eq_sum_single {r : ℕ} (α : Fin r → ℤ) :
    α = ∑ i : Fin r, α i • Pi.single i (1 : ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma evalChar_weylAct {k : Type} [Field k] {r : ℕ}
    (w : Matrix.GeneralLinearGroup (Fin r) ℤ) (t : Torus k r) (α : Fin r → ℤ) :
    evalChar (weylAct w t) α = evalChar t ((w⁻¹).1.mulVec α) := by
  calc evalChar (weylAct w t) α
      = ∏ i : Fin r, (evalChar t ((w⁻¹).1.mulVec (Pi.single i (1 : ℤ)))) ^ (α i) := rfl
    _ = ∏ i : Fin r, evalChar t (α i • (w⁻¹).1.mulVec (Pi.single i (1 : ℤ))) := by
        refine Finset.prod_congr rfl fun i _ => (evalChar_zsmul t (α i) _).symm
    _ = evalChar t (∑ i : Fin r, α i • (w⁻¹).1.mulVec (Pi.single i (1 : ℤ))) :=
        (evalChar_sum Finset.univ t _).symm
    _ = evalChar t ((w⁻¹).1.mulVec (∑ i : Fin r, α i • Pi.single i (1 : ℤ))) := by
        congr 1
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => (Matrix.mulVec_smul _ _ _).symm
    _ = evalChar t ((w⁻¹).1.mulVec α) := by rw [← vec_eq_sum_single α]

lemma weylAct_one {k : Type} [Field k] {r : ℕ} (t : Torus k r) :
    weylAct (1 : Matrix.GeneralLinearGroup (Fin r) ℤ) t = t := by
  funext i
  change evalChar t ((1 : Matrix (Fin r) (Fin r) ℤ).mulVec (Pi.single i (1 : ℤ))) = t i
  rw [Matrix.one_mulVec, evalChar_single]

lemma weylAct_mul {k : Type} [Field k] {r : ℕ}
    (w₁ w₂ : Matrix.GeneralLinearGroup (Fin r) ℤ) (t : Torus k r) :
    weylAct (w₁ * w₂) t = weylAct w₁ (weylAct w₂ t) := by
  funext i
  simp only [weylAct, evalChar_weylAct, mul_inv_rev]
  have h : ((w₂⁻¹ * w₁⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℤ).1).mulVec (Pi.single i (1 : ℤ)) =
      (w₂⁻¹).1.mulVec ((w₁⁻¹).1.mulVec (Pi.single i (1 : ℤ))) :=
    (Matrix.mulVec_mulVec (Pi.single i (1 : ℤ)) (w₂⁻¹).1 (w₁⁻¹).1).symm
  rw [h]

lemma weylAct_eq_self_iff {k : Type} [Field k] {r : ℕ}
    (w : Matrix.GeneralLinearGroup (Fin r) ℤ) (t : Torus k r) :
    weylAct w t = t ↔ ∀ α : Fin r → ℤ, evalChar t (w.1.mulVec α - α) = 1 := by
  constructor
  · intro hw α
    have hinv : weylAct w⁻¹ t = t := by
      calc weylAct w⁻¹ t = weylAct w⁻¹ (weylAct w t) := by rw [hw]
        _ = weylAct (w⁻¹ * w) t := (weylAct_mul w⁻¹ w t).symm
        _ = weylAct 1 t := by rw [inv_mul_cancel]
        _ = t := weylAct_one t
    have h1 : evalChar t (w.1.mulVec α) = evalChar t α := by
      have := evalChar_weylAct w⁻¹ t α
      simpa [hinv] using this.symm
    rw [evalChar_sub, h1, mul_inv_cancel]
  · intro hall
    funext i
    have h := hall ((w⁻¹).1.mulVec (Pi.single i (1 : ℤ)))
    have hmul : w.1.mulVec ((w⁻¹).1.mulVec (Pi.single i (1 : ℤ))) = Pi.single i (1 : ℤ) := by
      rw [Matrix.mulVec_mulVec]
      have : w.1 * (w⁻¹).1 = 1 := by
        change (w * w⁻¹).1 = 1
        rw [mul_inv_cancel]; rfl
      rw [this, Matrix.one_mulVec]
    rw [hmul, evalChar_sub, evalChar_single] at h
    exact (mul_inv_eq_one.mp h).symm

/-- `evalTorus t` as a `k`-algebra homomorphism `k[X] →ₐ[k] k`. -/
noncomputable def evalTorusAlgHom {k : Type} [Field k] {r : ℕ} (t : Torus k r) :
    AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Fin r → ℤ)
    { toFun := fun α => (evalChar t (Multiplicative.toAdd α) : k)
      map_one' := by simp [evalChar_zero]
      map_mul' := fun α β => by
        change (evalChar t (Multiplicative.toAdd α + Multiplicative.toAdd β) : k) = _
        rw [evalChar_add, Units.val_mul] }

lemma evalTorus_eq_algHom {k : Type} [Field k] {r : ℕ} (t : Torus k r)
    (f : AddMonoidAlgebra k (Fin r → ℤ)) :
    evalTorus t f = evalTorusAlgHom t f := by
  simp only [evalTorus, evalTorusAlgHom, AddMonoidAlgebra.lift_apply]
  rfl

lemma evalTorus_zero {k : Type} [Field k] {r : ℕ} (t : Torus k r) :
    evalTorus t 0 = 0 := by
  rw [evalTorus_eq_algHom, map_zero]

lemma evalTorus_one {k : Type} [Field k] {r : ℕ} (t : Torus k r) :
    evalTorus t 1 = 1 := by
  rw [evalTorus_eq_algHom, map_one]

lemma evalTorus_add {k : Type} [Field k] {r : ℕ} (t : Torus k r)
    (f g : AddMonoidAlgebra k (Fin r → ℤ)) :
    evalTorus t (f + g) = evalTorus t f + evalTorus t g := by
  rw [evalTorus_eq_algHom, evalTorus_eq_algHom, evalTorus_eq_algHom, map_add]

lemma evalTorus_mul {k : Type} [Field k] {r : ℕ} (t : Torus k r)
    (f g : AddMonoidAlgebra k (Fin r → ℤ)) :
    evalTorus t (f * g) = evalTorus t f * evalTorus t g := by
  rw [evalTorus_eq_algHom, evalTorus_eq_algHom, evalTorus_eq_algHom, map_mul]

lemma evalTorus_single {k : Type} [Field k] {r : ℕ} (t : Torus k r) (α : Fin r → ℤ) (c : k) :
    evalTorus t (AddMonoidAlgebra.single α c) = c * (evalChar t α : k) := by
  rw [evalTorus_eq_algHom, evalTorusAlgHom, AddMonoidAlgebra.lift_single]
  simp

/-- Shift of a Laurent polynomial by a torus element `z`. -/
noncomputable def shiftLaurent {k : Type} [Field k] {r : ℕ} (z : Torus k r) :
    AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] AddMonoidAlgebra k (Fin r → ℤ) :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k (Fin r → ℤ)) (Fin r → ℤ)
    { toFun := fun α =>
        AddMonoidAlgebra.single (Multiplicative.toAdd α) (evalChar z (Multiplicative.toAdd α) : k)
      map_one' := by
        change AddMonoidAlgebra.single (0 : Fin r → ℤ) (evalChar z 0 : k) = 1
        rw [evalChar_zero, Units.val_one]
        rfl
      map_mul' := fun α β => by
        change AddMonoidAlgebra.single (Multiplicative.toAdd α + Multiplicative.toAdd β)
            (evalChar z (Multiplicative.toAdd α + Multiplicative.toAdd β) : k) =
          AddMonoidAlgebra.single (Multiplicative.toAdd α)
            (evalChar z (Multiplicative.toAdd α) : k) *
          AddMonoidAlgebra.single (Multiplicative.toAdd β)
            (evalChar z (Multiplicative.toAdd β) : k)
        rw [AddMonoidAlgebra.single_mul_single, evalChar_add, Units.val_mul] }

lemma evalTorus_shiftLaurent {k : Type} [Field k] {r : ℕ} (z t : Torus k r)
    (f : AddMonoidAlgebra k (Fin r → ℤ)) :
    evalTorus t (shiftLaurent z f) = evalTorus (z * t) f := by
  rw [evalTorus_eq_algHom, evalTorus_eq_algHom]
  have h : (evalTorusAlgHom t).comp (shiftLaurent z) = evalTorusAlgHom (z * t) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro α
      simp only [AlgHom.comp_apply, shiftLaurent, AddMonoidAlgebra.lift_single, one_smul]
      change evalTorus t (AddMonoidAlgebra.single α (evalChar z α : k)) =
        evalTorus (z * t) (AddMonoidAlgebra.single α 1)
      rw [evalTorus_single, evalTorus_single, one_mul, evalChar_mul_torus, Units.val_mul]
    · apply AlgHom.ext; intro c
      change (((evalTorusAlgHom t).comp (shiftLaurent z)).comp AddMonoidAlgebra.singleZeroAlgHom)
          (algebraMap k k c) =
        ((evalTorusAlgHom (z * t)).comp AddMonoidAlgebra.singleZeroAlgHom) (algebraMap k k c)
      rw [AlgHom.commutes, AlgHom.commutes]
  exact congr_arg (fun φ => φ f) h

lemma reflMap_invol {r : ℕ} {α αv : Fin r → ℤ} (h2 : dotInt α αv = 2) (x : Fin r → ℤ) :
    reflMap α αv (reflMap α αv x) = x := by
  ext i
  simp only [reflMap, dotInt]
  have hsum : ∑ j : Fin r, (x j - (∑ m, x m * αv m) * α j) * αv j =
      -(∑ j : Fin r, x j * αv j) := by
    have h1 : ∀ j : Fin r, (x j - (∑ m, x m * αv m) * α j) * αv j =
        x j * αv j - (∑ m, x m * αv m) * (α j * αv j) := fun j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2' : ∑ j : Fin r, α j * αv j = 2 := h2
    rw [h2']
    ring
  rw [hsum]
  ring

lemma evalChar_reflMap {k : Type} [Field k] {r : ℕ} (t : Torus k r) (α αv β : Fin r → ℤ)
    (hα : evalChar t α = 1) (hβ : evalChar t β = 1) :
    evalChar t (reflMap α αv β) = 1 := by
  have h : reflMap α αv β = β - (dotInt β αv) • α := by
    ext i; simp [reflMap, Pi.sub_apply]
  rw [h, evalChar_sub, evalChar_zsmul, hα, hβ, one_zpow, inv_one, mul_one]

lemma exists_centralizerRootDatum {k : Type} [Field k] {r : ℕ}
    (R : RootDatum r) (t₀ : Torus k r) :
    ∃ R₀ : RootDatum r, IsCentralizerRootDatum R R₀ t₀ := by
  let Φ₀ : Finset (Fin r → ℤ) := R.roots.filter (fun α => evalChar t₀ α = 1)
  let Φ₀v : Finset (Fin r → ℤ) := Φ₀.image R.corootOf
  refine ⟨{
    roots := Φ₀
    coroots := Φ₀v
    corootOf := R.corootOf
    corootOf_bij := by
      have hinj : Set.InjOn R.corootOf (Φ₀ : Set (Fin r → ℤ)) :=
        R.corootOf_bij.injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      simpa [Φ₀v, Finset.coe_image] using hinj.bijOn_image
    pairing_two := fun α hα => R.pairing_two α (Finset.mem_filter.mp hα).1
    refl_roots := fun α hα β hβ => by
      rw [Finset.mem_filter] at hα hβ ⊢
      exact ⟨R.refl_roots α hα.1 β hβ.1, evalChar_reflMap t₀ α (R.corootOf α) β hα.2 hβ.2⟩
    refl_coroots := fun α hα γ hγ => by
      rcases Finset.mem_image.mp hγ with ⟨β, hβ, rfl⟩
      rw [Finset.mem_filter] at hα hβ
      have hmem : reflMap α (R.corootOf α) β ∈ Φ₀ := by
        rw [Finset.mem_filter]
        exact ⟨R.refl_roots α hα.1 β hβ.1, evalChar_reflMap t₀ α (R.corootOf α) β hα.2 hβ.2⟩
      rw [← R.corootOf_refl α hα.1 β hβ.1]
      exact Finset.mem_image_of_mem R.corootOf hmem
    corootOf_refl := fun α hα β hβ =>
      R.corootOf_refl α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1
  }, ?_⟩
  exact ⟨fun α => Finset.mem_filter, fun _ _ => rfl⟩

/-! ### Section 2: Finiteness of the Weyl Group of Any Root Datum -/

def toRat {r : ℕ} : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

lemma toRat_injective {r : ℕ} : Function.Injective (toRat (r := r)) := by
  intro x y h
  ext i
  exact Int.cast_injective (congr_fun h i)

def dotRat {r : ℕ} (x y : Fin r → ℚ) : ℚ :=
  ∑ i : Fin r, x i * y i

lemma dotRat_toRat {r : ℕ} (x y : Fin r → ℤ) :
    dotRat (toRat x) (toRat y) = (dotInt x y : ℚ) := by
  simp [dotRat, dotInt, toRat]

/-- Explicit matrix in `GL_r(ℤ)` representing the root reflection `s_α`. -/
def reflGL {r : ℕ} (α αv : Fin r → ℤ) (h2 : dotInt α αv = 2) :
    Matrix.GeneralLinearGroup (Fin r) ℤ :=
  let M : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i j => (if i = j then 1 else 0) - αv j * α i
  have hmulVec : ∀ x : Fin r → ℤ, M.mulVec x = reflMap α αv x := by
    intro x; ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, reflMap, dotInt]
    have h : ∀ j : Fin r, ((if i = j then (1 : ℤ) else 0) - αv j * α i) * x j =
        (if i = j then x j else 0) - (x j * αv j) * α i := fun j => by
      split_ifs <;> ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp [← Finset.sum_mul]
  have hsq : M * M = 1 := by
    ext i j
    have h := congr_fun (Matrix.mulVec_mulVec (Pi.single j (1 : ℤ)) M M) i
    rw [hmulVec, hmulVec, reflMap_invol h2] at h
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm
  ⟨M, M, hsq, hsq⟩

lemma reflGL_mulVec {r : ℕ} (α αv : Fin r → ℤ) (h2 : dotInt α αv = 2) (x : Fin r → ℤ) :
    (reflGL α αv h2).1.mulVec x = reflMap α αv x := by
  ext i
  simp only [reflGL, Matrix.mulVec, dotProduct, Matrix.of_apply, reflMap, dotInt]
  have h : ∀ j : Fin r, ((if i = j then (1 : ℤ) else 0) - αv j * α i) * x j =
      (if i = j then x j else 0) - (x j * αv j) * α i := fun j => by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp [← Finset.sum_mul]

lemma reflGL_mem_weylGroup {r : ℕ} (R : RootDatum r) (α : Fin r → ℤ) (hα : α ∈ R.roots) :
    reflGL α (R.corootOf α) (R.pairing_two α hα) ∈ R.weylGroup :=
  Subgroup.subset_closure ⟨α, hα, reflGL_mulVec α (R.corootOf α) (R.pairing_two α hα)⟩

lemma weylGroup_preserves_roots {r : ℕ} (R : RootDatum r)
    (w : Matrix.GeneralLinearGroup (Fin r) ℤ) (hw : w ∈ R.weylGroup) :
    ∀ β ∈ R.roots, w.1.mulVec β ∈ R.roots := by
  refine (Subgroup.closure_induction
    (p := fun w _ => (∀ β ∈ R.roots, w.1.mulVec β ∈ R.roots) ∧
      (∀ β ∈ R.roots, (w⁻¹).1.mulVec β ∈ R.roots))
    ?_ ?_ ?_ ?_ hw).1
  · rintro w ⟨α, hα, hwf⟩
    have hinv : (w⁻¹).1 = w.1 := by
      have hsq : w.1 * w.1 = 1 := by
        ext i j
        have h := congr_fun (Matrix.mulVec_mulVec (Pi.single j (1 : ℤ)) w.1 w.1) i
        rw [hwf, hwf, reflMap_invol (R.pairing_two α hα)] at h
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm
      exact congr_arg Units.val (inv_eq_of_mul_eq_one_right (Units.ext hsq))
    refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
    · rw [hwf β]; exact R.refl_roots α hα β hβ
    · rw [hinv, hwf β]; exact R.refl_roots α hα β hβ
  · exact ⟨fun β hβ => by simpa using hβ, fun β hβ => by simpa using hβ⟩
  · intro x y _ _ hx hy
    refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
    · change (x.1 * y.1).mulVec β ∈ R.roots
      rw [← Matrix.mulVec_mulVec]
      exact hx.1 _ (hy.1 β hβ)
    · rw [mul_inv_rev]
      change ((y⁻¹).1 * (x⁻¹).1).mulVec β ∈ R.roots
      rw [← Matrix.mulVec_mulVec]
      exact hy.2 _ (hx.2 β hβ)
  · intro x _ hx
    exact ⟨hx.2, by simpa using hx.1⟩

/-- The dual root datum `(X^∨, Φ^∨, X, Φ)` obtained by swapping roots and coroots. -/
noncomputable def dualRootDatum {r : ℕ} (R : RootDatum r) : RootDatum r :=
  let invF := Function.invFunOn R.corootOf (R.roots : Set (Fin r → ℤ))
  have hleft : ∀ α ∈ R.roots, invF (R.corootOf α) = α := fun α hα =>
    R.corootOf_bij.injOn (Function.invFunOn_mem ⟨α, hα, rfl⟩) hα
      (Function.invFunOn_eq ⟨α, hα, rfl⟩)
  have hright : ∀ γ ∈ R.coroots, R.corootOf (invF γ) = γ := fun γ hγ =>
    Function.invFunOn_eq (R.corootOf_bij.surjOn hγ)
  have hmaps : ∀ γ ∈ R.coroots, invF γ ∈ R.roots := fun γ hγ =>
    Function.invFunOn_mem (R.corootOf_bij.surjOn hγ)
  { roots := R.coroots
    coroots := R.roots
    corootOf := invF
    corootOf_bij :=
      ⟨hmaps,
       fun γ₁ hγ₁ γ₂ hγ₂ heq => by rw [← hright γ₁ hγ₁, ← hright γ₂ hγ₂, heq],
       fun α hα => ⟨R.corootOf α, R.corootOf_bij.mapsTo hα, hleft α hα⟩⟩
    pairing_two := fun γ hγ => by
      rcases R.corootOf_bij.surjOn hγ with ⟨α, hα, rfl⟩
      rw [hleft α hα]
      have : dotInt (R.corootOf α) α = dotInt α (R.corootOf α) := by
        simp only [dotInt]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, R.pairing_two α hα]
    refl_roots := fun γ hγ δ hδ => by
      rcases R.corootOf_bij.surjOn hγ with ⟨α, hα, rfl⟩
      rw [hleft α hα]
      exact R.refl_coroots α hα δ hδ
    refl_coroots := fun γ hγ β hβ => by
      rcases R.corootOf_bij.surjOn hγ with ⟨α, hα, rfl⟩
      rw [hleft α hα]
      exact R.refl_roots α hα β hβ
    corootOf_refl := fun γ hγ δ hδ => by
      rcases R.corootOf_bij.surjOn hγ with ⟨α, hα, rfl⟩
      rcases R.corootOf_bij.surjOn hδ with ⟨β, hβ, rfl⟩
      rw [hleft α hα, hleft β hβ, ← R.corootOf_refl α hα β hβ]
      exact hleft _ (R.refl_roots α hα β hβ) }

def corootPerpSubmodule {r : ℕ} (R : RootDatum r) : Submodule ℚ (Fin r → ℚ) where
  carrier := {v | ∀ α ∈ R.roots, dotRat v (toRat (R.corootOf α)) = 0}
  add_mem' := fun {u v} hu hv α hα => by
    have hu' : ∑ i : Fin r, u i * toRat (R.corootOf α) i = 0 := hu α hα
    have hv' : ∑ i : Fin r, v i * toRat (R.corootOf α) i = 0 := hv α hα
    simp only [dotRat, Pi.add_apply, add_mul, Finset.sum_add_distrib, hu', hv', add_zero]
  zero_mem' := fun α _ => by simp [dotRat]
  smul_mem' := fun c u hu α hα => by
    have hu' : ∑ i : Fin r, u i * toRat (R.corootOf α) i = 0 := hu α hα
    simp only [dotRat, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu', mul_zero]

def actRat {r : ℕ} (w : Matrix.GeneralLinearGroup (Fin r) ℤ) :
    (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  Matrix.mulVecLin (w.1.map (Int.castRingHom ℚ))

lemma actRat_toRat {r : ℕ} (w : Matrix.GeneralLinearGroup (Fin r) ℤ) (x : Fin r → ℤ) :
    actRat w (toRat x) = toRat (w.1.mulVec x) := by
  ext i
  simp [actRat, toRat, Matrix.mulVec, dotProduct]

lemma actRat_one {r : ℕ} (v : Fin r → ℚ) :
    actRat (1 : Matrix.GeneralLinearGroup (Fin r) ℤ) v = v := by
  simp [actRat]

lemma actRat_mul {r : ℕ} (w₁ w₂ : Matrix.GeneralLinearGroup (Fin r) ℤ) (v : Fin r → ℚ) :
    actRat (w₁ * w₂) v = actRat w₁ (actRat w₂ v) := by
  simp only [actRat, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  congr 1
  change (w₁.1 * w₂.1).map (Int.castRingHom ℚ) = _
  rw [Matrix.map_mul]

lemma actRat_fix_corootPerp {r : ℕ} (R : RootDatum r)
    (w : Matrix.GeneralLinearGroup (Fin r) ℤ) (hw : w ∈ R.weylGroup) :
    ∀ v ∈ corootPerpSubmodule R, actRat w v = v := by
  refine Subgroup.closure_induction
    (p := fun w _ => ∀ v ∈ corootPerpSubmodule R, actRat w v = v) ?_ ?_ ?_ ?_ hw
  · rintro w ⟨α, hα, hwf⟩ v hv
    have hentry : ∀ i j : Fin r, w.1 i j = (if i = j then 1 else 0) - R.corootOf α j * α i := by
      intro i j
      have h := congr_fun (hwf (Pi.single j (1 : ℤ))) i
      simpa [Matrix.mulVec_single, reflMap, dotInt, Pi.single_apply, mul_comm] using h
    ext i
    simp only [actRat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom]
    have hterm : ∀ j : Fin r, ((w.1 i j : ℚ) * v j) =
        (if i = j then v j else 0) - (v j * (R.corootOf α j : ℚ)) * (α i : ℚ) := by
      intro j
      rw [hentry i j]
      push_cast
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    have hvα : ∑ j : Fin r, v j * (R.corootOf α j : ℚ) = 0 := hv α hα
    rw [hvα, zero_mul, sub_zero]
  · intro v _; exact actRat_one v
  · intro x y _ _ hx hy v hv
    rw [actRat_mul, hy v hv, hx v hv]
  · intro x _ hx v hv
    calc actRat x⁻¹ v = actRat x⁻¹ (actRat x v) := by rw [hx v hv]
      _ = actRat (x⁻¹ * x) v := (actRat_mul x⁻¹ x v).symm
      _ = actRat 1 v := by rw [inv_mul_cancel]
      _ = v := actRat_one v

lemma rootSpan_inf_corootPerp_eq_bot {r : ℕ} (R : RootDatum r) :
    Submodule.span ℚ (toRat '' (R.roots : Set (Fin r → ℤ))) ⊓ corootPerpSubmodule R = ⊥ := by
  let Q : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (toRat '' (R.roots : Set (Fin r → ℤ)))
  let V₀ : Submodule ℚ (Fin r → ℚ) := corootPerpSubmodule R
  change Q ⊓ V₀ = ⊥
  -- Every w ∈ R.weylGroup restricts to a linear endomorphism of Q
  have hpresQ : ∀ w : R.weylGroup, ∀ v ∈ Q, actRat w.1 v ∈ Q := by
    intro w v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨β, hβ, rfl⟩
      rw [actRat_toRat]
      exact Submodule.subset_span ⟨w.1.1.mulVec β, weylGroup_preserves_roots R w.1 w.2 β hβ, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Q.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact Q.smul_mem c hx
  let resQ (w : R.weylGroup) : Q →ₗ[ℚ] Q := (actRat w.1).restrict (hpresQ w)
  have hresQ_mul : ∀ w₁ w₂ : R.weylGroup, resQ (w₁ * w₂) = (resQ w₁).comp (resQ w₂) := by
    intro w₁ w₂; ext ⟨v, hv⟩ i
    exact congr_fun (actRat_mul w₁.1 w₂.1 v) i
  have hresQ_one : resQ 1 = LinearMap.id := by
    ext ⟨v, hv⟩ i
    exact congr_fun (actRat_one v) i
  -- Range of resQ is finite because it factors through R.roots → R.roots
  let imSet : Set (Q →ₗ[ℚ] Q) := Set.range resQ
  have him_fin : imSet.Finite := by
    let φ : R.weylGroup → (R.roots → R.roots) := fun w β =>
      ⟨w.1.1.mulVec β.1, weylGroup_preserves_roots R w.1 w.2 β.1 β.2⟩
    have hfactor : ∀ w₁ w₂ : R.weylGroup, φ w₁ = φ w₂ → resQ w₁ = resQ w₂ := by
      intro w₁ w₂ hφ
      apply LinearMap.ext
      rintro ⟨v, hv⟩
      apply Subtype.ext
      change actRat w₁.1 v = actRat w₂.1 v
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨β, hβ, rfl⟩
        rw [actRat_toRat, actRat_toRat]
        exact congr_arg toRat (congr_arg Subtype.val (congr_fun hφ ⟨β, hβ⟩))
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, map_smul, hx]
    have hsub : imSet ⊆ Set.range (fun f : Set.range φ => resQ (Classical.choose f.2)) := by
      rintro _ ⟨w, rfl⟩
      refine ⟨⟨φ w, w, rfl⟩, ?_⟩
      exact hfactor _ w (Classical.choose_spec (⟨w, rfl⟩ : ∃ u, φ u = φ w))
    exact (Set.finite_range _).subset hsub
  let S : Finset (Q →ₗ[ℚ] Q) := him_fin.toFinset
  have hS_mem : ∀ g : Q →ₗ[ℚ] Q, g ∈ S ↔ ∃ w : R.weylGroup, resQ w = g := by
    intro g; simp [S, imSet]
  have hS_ne : S.Nonempty := ⟨LinearMap.id, (hS_mem _).mpr ⟨1, hresQ_one⟩⟩
  -- Pick a linear projection π₀ : Q →ₗ[ℚ] Q onto Q ⊓ V₀ (viewed inside Q)
  let I_sub : Submodule ℚ Q := V₀.comap Q.subtype
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl I_sub
  let π₀ : Q →ₗ[ℚ] Q := I_sub.subtype.comp (Submodule.projectionOnto I_sub U hU)
  have hπ₀_fix : ∀ x : Q, x.1 ∈ V₀ → π₀ x = x := by
    intro x hx
    change (Submodule.projectionOnto I_sub U hU x : Q) = x
    have hxI : x ∈ I_sub := hx
    exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left hU ⟨x, hxI⟩)
  -- Average π(v) = |S|⁻¹ • ∑ g ∈ S, π₀ (g v)
  let π : Q →ₗ[ℚ] Q := (S.card : ℚ)⁻¹ • ∑ g ∈ S, π₀.comp g
  have hπ_fix : ∀ x : Q, x.1 ∈ V₀ → π x = x := by
    intro x hx
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hsum : ∑ g ∈ S, π₀ (g x) = S.card • x := by
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun g hg => ?_
      rcases (hS_mem g).mp hg with ⟨w, rfl⟩
      have hgx : resQ w x = x := Subtype.ext (actRat_fix_corootPerp R w.1 w.2 x.1 hx)
      rw [hgx, hπ₀_fix x hx]
    rw [hsum, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne')]
  have hπ_inv : ∀ w : R.weylGroup, ∀ v : Q, π (resQ w v) = π v := by
    intro w v
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    congr 1
    refine Finset.sum_bij (fun g _ => g.comp (resQ w)) ?_ ?_ ?_ ?_
    · intro g hg
      rcases (hS_mem g).mp hg with ⟨u, rfl⟩
      exact (hS_mem _).mpr ⟨u * w, hresQ_mul u w⟩
    · intro g₁ hg₁ g₂ hg₂ heq
      rcases (hS_mem g₁).mp hg₁ with ⟨u₁, rfl⟩
      rcases (hS_mem g₂).mp hg₂ with ⟨u₂, rfl⟩
      have hcomp := congr_arg (fun f => f.comp (resQ w⁻¹)) heq
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← hresQ_mul, mul_inv_cancel, hresQ_one,
        LinearMap.comp_id, LinearMap.comp_id] at hcomp
      exact hcomp
    · intro g hg
      rcases (hS_mem g).mp hg with ⟨u, rfl⟩
      refine ⟨resQ (u * w⁻¹), (hS_mem _).mpr ⟨u * w⁻¹, rfl⟩, ?_⟩
      rw [← hresQ_mul, inv_mul_cancel_right]
    · intro _ _; rfl
  -- Show π vanishes on every root toRat α (α ∈ R.roots)
  have hπ_root : ∀ α : Fin r → ℤ, (hα : α ∈ R.roots) →
      π ⟨toRat α, Submodule.subset_span ⟨α, hα, rfl⟩⟩ = 0 := by
    intro α hα
    let sα : R.weylGroup :=
      ⟨reflGL α (R.corootOf α) (R.pairing_two α hα), reflGL_mem_weylGroup R α hα⟩
    have hneg : resQ sα ⟨toRat α, Submodule.subset_span ⟨α, hα, rfl⟩⟩ =
        -⟨toRat α, Submodule.subset_span ⟨α, hα, rfl⟩⟩ := by
      apply Subtype.ext
      change actRat sα.1 (toRat α) = -toRat α
      rw [actRat_toRat, reflGL_mulVec]
      ext i
      simp only [toRat, LinearMap.coe_mk, AddHom.coe_mk, reflMap, R.pairing_two α hα,
        Pi.neg_apply]
      push_cast; ring
    have h1 := hπ_inv sα ⟨toRat α, Submodule.subset_span ⟨α, hα, rfl⟩⟩
    rw [hneg, map_neg] at h1
    have h2 : (2 : ℚ) • π ⟨toRat α, Submodule.subset_span ⟨α, hα, rfl⟩⟩ = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h1.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Therefore π = 0 on all of Q, so Q ⊓ V₀ = ⊥
  rw [eq_bot_iff]
  intro v ⟨hvQ, hvV₀⟩
  have hπ0 : ∀ u : Q, π u = 0 := by
    rintro ⟨u, hu⟩
    have hmem : u ∈ (LinearMap.ker (π.comp (LinearMap.id))).map Q.subtype := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨α, hα, rfl⟩
        exact ⟨⟨toRat α, Submodule.subset_span ⟨α, hα, rfl⟩⟩, hπ_root α hα, rfl⟩
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; exact Submodule.smul_mem _ c hx
    rcases hmem with ⟨⟨u', hu'⟩, hker, rfl⟩
    exact hker
  have h := hπ_fix ⟨v, hvQ⟩ hvV₀
  rw [hπ0 ⟨v, hvQ⟩] at h
  exact (Submodule.mem_bot ℚ).mpr (congr_arg Subtype.val h.symm)

lemma finrank_corootPerp_add_corootSpan {r : ℕ} (R : RootDatum r) :
    Module.finrank ℚ (corootPerpSubmodule R) +
      Module.finrank ℚ (Submodule.span ℚ (toRat '' (R.coroots : Set (Fin r → ℤ)))) = r := by
  let Qv : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (toRat '' (R.coroots : Set (Fin r → ℤ)))
  let Φ : (Fin r → ℚ) →ₗ[ℚ] Module.Dual ℚ Qv :=
    { toFun := fun v =>
        { toFun := fun u => dotRat v u.1
          map_add' := fun u₁ u₂ => by
            simp [dotRat, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp [dotRat, mul_left_comm, ← Finset.mul_sum] }
      map_add' := fun v₁ v₂ => by
        ext u; simp [dotRat, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext u; simp [dotRat, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ = corootPerpSubmodule R := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro h α hα
      have hmem : toRat (R.corootOf α) ∈ Qv :=
        Submodule.subset_span ⟨R.corootOf α, R.corootOf_bij.mapsTo hα, rfl⟩
      exact h ⟨toRat (R.corootOf α), hmem⟩
    · rintro hv ⟨u, hu⟩
      change dotRat v u = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨γ, hγ, rfl⟩
        rcases R.corootOf_bij.surjOn hγ with ⟨α, hα, rfl⟩
        exact hv α hα
      · simp [dotRat]
      · intro x y _ _ hx hy
        simp only [dotRat] at hx hy ⊢
        simp [mul_add, Finset.sum_add_distrib, hx, hy]
      · intro c x _ hx
        simp only [dotRat] at hx ⊢
        simp [mul_left_comm, ← Finset.mul_sum, hx]
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl Qv
    let ψ_ext : (Fin r → ℚ) →ₗ[ℚ] ℚ := ψ.comp (Submodule.projectionOnto Qv U hU)
    refine ⟨fun i => ψ_ext (Pi.single i 1), ?_⟩
    ext ⟨u, hu⟩
    change ∑ i : Fin r, ψ_ext (Pi.single i 1) * u i = ψ ⟨u, hu⟩
    have hu_eq : u = ∑ i : Fin r, u i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hcalc : ψ_ext u = ∑ i : Fin r, ψ_ext (Pi.single i 1) * u i := by
      conv_lhs => rw [hu_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hcalc]
    change ψ (Submodule.projectionOnto Qv U hU u) = ψ ⟨u, hu⟩
    rw [Submodule.projectionOnto_apply_left hU ⟨u, hu⟩]
  have hrg : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrg, finrank_top, hker, Module.finrank_fin_fun, Subspace.dual_finrank_eq] at h1
  change Module.finrank ℚ (corootPerpSubmodule R) + Module.finrank ℚ Qv = r
  omega

lemma rootSpan_sup_corootPerp_eq_top {r : ℕ} (R : RootDatum r) :
    Submodule.span ℚ (toRat '' (R.roots : Set (Fin r → ℤ))) ⊔ corootPerpSubmodule R = ⊤ := by
  let Q : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (toRat '' (R.roots : Set (Fin r → ℤ)))
  let Qv : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (toRat '' (R.coroots : Set (Fin r → ℤ)))
  let V₀ : Submodule ℚ (Fin r → ℚ) := corootPerpSubmodule R
  have hle1 : Module.finrank ℚ Q ≤ Module.finrank ℚ Qv := by
    have hinf := rootSpan_inf_corootPerp_eq_bot R
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q V₀
    rw [hinf, finrank_bot, add_zero] at hsum
    have htop : Module.finrank ℚ ↥(Q ⊔ V₀) ≤ r := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q ⊔ V₀)
    have hperp := finrank_corootPerp_add_corootSpan R
    change Module.finrank ℚ V₀ + Module.finrank ℚ Qv = r at hperp
    omega
  have hle2 : Module.finrank ℚ Qv ≤ Module.finrank ℚ Q := by
    have hinf := rootSpan_inf_corootPerp_eq_bot (dualRootDatum R)
    change Qv ⊓ corootPerpSubmodule (dualRootDatum R) = ⊥ at hinf
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Qv (corootPerpSubmodule (dualRootDatum R))
    rw [hinf, finrank_bot, add_zero] at hsum
    have htop : Module.finrank ℚ ↥(Qv ⊔ corootPerpSubmodule (dualRootDatum R)) ≤ r := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (Qv ⊔ corootPerpSubmodule (dualRootDatum R))
    have hperp := finrank_corootPerp_add_corootSpan (dualRootDatum R)
    change Module.finrank ℚ (corootPerpSubmodule (dualRootDatum R)) +
        Module.finrank ℚ Q = r at hperp
    omega
  have hQ_eq : Module.finrank ℚ Q = Module.finrank ℚ Qv := le_antisymm hle1 hle2
  have hinf := rootSpan_inf_corootPerp_eq_bot R
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q V₀
  rw [hinf, finrank_bot, add_zero] at hsum
  have hperp := finrank_corootPerp_add_corootSpan R
  change Module.finrank ℚ V₀ + Module.finrank ℚ Qv = r at hperp
  have hdim : Module.finrank ℚ ↥(Q ⊔ V₀) = Module.finrank ℚ (Fin r → ℚ) := by
    rw [Module.finrank_fin_fun]; omega
  exact Submodule.eq_top_of_finrank_eq hdim

lemma finite_weylGroup {r : ℕ} (R : RootDatum r) : Finite R.weylGroup := by
  let φ : R.weylGroup → (R.roots → R.roots) := fun w β =>
    ⟨w.1.1.mulVec β.1, weylGroup_preserves_roots R w.1 w.2 β.1 β.2⟩
  have hinj : Function.Injective φ := by
    intro w₁ w₂ hφ
    apply Subtype.ext
    apply Units.ext
    ext i j
    have heq : ∀ v : Fin r → ℚ, actRat w₁.1 v = actRat w₂.1 v := by
      intro v
      have hv : v ∈ Submodule.span ℚ (toRat '' (R.roots : Set (Fin r → ℤ))) ⊔
          corootPerpSubmodule R := by
        rw [rootSpan_sup_corootPerp_eq_top R]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨q, hq, u, hu, rfl⟩
      rw [map_add, map_add, actRat_fix_corootPerp R w₁.1 w₁.2 u hu,
        actRat_fix_corootPerp R w₂.1 w₂.2 u hu]
      congr 1
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨β, hβ, rfl⟩
        rw [actRat_toRat, actRat_toRat]
        exact congr_arg toRat (congr_arg Subtype.val (congr_fun hφ ⟨β, hβ⟩))
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, map_smul, hx]
    have h := congr_fun (heq (toRat (Pi.single j 1))) i
    rw [actRat_toRat, actRat_toRat] at h
    simpa [toRat, Matrix.mulVec_single] using h
  exact Finite.of_injective φ hinj

/-! ### Section 3: Minkowski's Mod-3 Theorem for Finite Subgroups of `GL_s(ℤ)` -/

def reduceMod3 (s : ℕ) :
    Matrix.GeneralLinearGroup (Fin s) ℤ →* Matrix.GeneralLinearGroup (Fin s) (ZMod 3) :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))

lemma ker_reduceMod3_torsion_free (s : ℕ) (A : Matrix.GeneralLinearGroup (Fin s) ℤ)
    (n : ℕ) (hn : 0 < n) (hAn : A ^ n = 1) (hmod : reduceMod3 s A = 1) : A = 1 := by
  by_contra hAne
  have hfin : IsOfFinOrder A := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hAn⟩
  have hm_pos : 0 < orderOf A := orderOf_pos_iff.mpr hfin
  have hm_ne1 : orderOf A ≠ 1 := by
    intro h1; exact hAne (orderOf_eq_one_iff.mp h1)
  let p : ℕ := (orderOf A).minFac
  have hp : p.Prime := Nat.minFac_prime hm_ne1
  have hpm : p ∣ orderOf A := Nat.minFac_dvd (orderOf A)
  let B : Matrix.GeneralLinearGroup (Fin s) ℤ := A ^ (orderOf A / p)
  have hBp : B ^ p = 1 := by
    dsimp [B]; rw [← pow_mul, Nat.div_mul_cancel hpm, pow_orderOf_eq_one]
  have hBne : B ≠ 1 := by
    intro hB1
    have hle : orderOf A ≤ orderOf A / p :=
      Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm_pos hpm) hp.pos) (orderOf_dvd_of_pow_eq_one hB1)
    have hlt : orderOf A / p < orderOf A := Nat.div_lt_self hm_pos hp.one_lt
    omega
  have hBmod : reduceMod3 s B = 1 := by
    dsimp [B]; rw [map_pow, hmod, one_pow]
  let D : Matrix (Fin s) (Fin s) ℤ := B.1 - 1
  have hDne : D ≠ 0 := by
    intro h0; exact hBne (Units.ext (sub_eq_zero.mp h0))
  have hD3 : ∀ i j : Fin s, (3 : ℤ) ∣ D i j := by
    intro i j
    change ((3 : ℕ) : ℤ) ∣ D i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congr_arg (fun U : Matrix.GeneralLinearGroup (Fin s) (ZMod 3) => U.1 i j) hBmod
    change ((B.1 i j : ℤ) : ZMod 3) = (1 : Matrix (Fin s) (Fin s) (ZMod 3)) i j at h
    simp only [D, Matrix.sub_apply, Matrix.one_apply, Int.cast_sub, h]
    split_ifs <;> simp
  -- Pick maximal k ≥ 1 such that 3^k divides every entry of D
  have hex_ne : ∃ i₁ j₁ : Fin s, D i₁ j₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hDne (by ext i j; exact hall i j)
  rcases hex_ne with ⟨i₁, j₁, hDij⟩
  let S_k : Finset ℕ :=
    (Finset.range ((D i₁ j₁).natAbs + 2)).filter (fun k => ∀ i j : Fin s, (3 : ℤ) ^ k ∣ D i j)
  have h1S : 1 ∈ S_k := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, fun i j => by simpa using hD3 i j⟩
    have := Int.natAbs_pos.mpr hDij; omega
  let k : ℕ := S_k.max' ⟨1, h1S⟩
  have hk_mem : k ∈ S_k := Finset.max'_mem S_k ⟨1, h1S⟩
  have hk_ge1 : 1 ≤ k := Finset.le_max' S_k 1 h1S
  have hk_dvd : ∀ i j : Fin s, (3 : ℤ) ^ k ∣ D i j := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ¬ ∀ i j : Fin s, (3 : ℤ) ^ (k + 1) ∣ D i j := by
    intro hall
    have hlt_pow : (D i₁ j₁).natAbs < 3 ^ ((D i₁ j₁).natAbs + 1) := by
      have h1 : ∀ m : ℕ, m < 3 ^ (m + 1) := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih =>
          calc m + 1 < 3 ^ (m + 1) + 1 := by omega
            _ ≤ 3 ^ (m + 2) := by
              have : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
              rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ]; omega
      exact h1 _
    have hk1_lt : k + 1 < (D i₁ j₁).natAbs + 2 := by
      by_contra hge; push Not at hge
      have hdvd := hall i₁ j₁
      have hnat : 3 ^ (k + 1) ∣ (D i₁ j₁).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa [Int.natAbs_pow] using this
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hDij) hnat
      have hpow_le : 3 ^ ((D i₁ j₁).natAbs + 1) ≤ 3 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hk1_mem : k + 1 ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hall⟩
    have := Finset.le_max' S_k (k + 1) hk1_mem
    omega
  push Not at hk_max
  rcases hk_max with ⟨i₀, j₀, hnot_dvd⟩
  let E : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => D i j / (3 : ℤ) ^ k
  have hDE : D = (3 : ℤ) ^ k • E := by
    ext i j
    simp only [E, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hk_dvd i j)).symm
  have hE_not3 : ¬ ((3 : ℤ) ∣ E i₀ j₀) := by
    intro h3
    apply hnot_dvd
    have hEq := congr_fun (congr_fun hDE i₀) j₀
    simp only [Matrix.smul_apply, smul_eq_mul] at hEq
    rw [hEq, pow_succ]
    exact mul_dvd_mul_left ((3 : ℤ) ^ k) h3
  have hB1 : B.1 = 1 + (3 : ℤ) ^ k • E := by
    rw [← hDE, add_comm]; exact (sub_add_cancel B.1 1).symm
  have hBp_mat : (1 + (3 : ℤ) ^ k • E) ^ p = 1 := by
    rw [← hB1]
    change (B ^ p).1 = 1
    rw [hBp]; rfl
  -- Split into p ≠ 3 and p = 3
  by_cases hp3 : p = 3
  · rw [hp3] at hBp_mat
    have hexp : (1 + (3 : ℤ) ^ k • E) ^ 3 =
        1 + (3 : ℤ) ^ (k + 1) • E + (3 : ℤ) ^ (2 * k + 1) • (E * E) +
          (3 : ℤ) ^ (3 * k) • (E * E * E) := by
      have hsq : (1 + (3 : ℤ) ^ k • E) * (1 + (3 : ℤ) ^ k • E) =
          1 + (2 * (3 : ℤ) ^ k) • E + ((3 : ℤ) ^ k * (3 : ℤ) ^ k) • (E * E) := by
        simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, two_mul, add_smul]
        abel
      rw [pow_succ, pow_two, hsq]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ]; ring
      have h2 : (3 : ℤ) ^ (2 * k + 1) = 3 * ((3 : ℤ) ^ k * (3 : ℤ) ^ k) := by
        rw [pow_succ, two_mul, pow_add]; ring
      have h3 : (3 : ℤ) ^ (3 * k) = (3 : ℤ) ^ k * ((3 : ℤ) ^ k * (3 : ℤ) ^ k) := by
        rw [show 3 * k = k + (k + k) by omega, pow_add, pow_add]
      rw [h1, h2, h3]
      ring
    rw [hexp] at hBp_mat
    have hzero : (3 : ℤ) ^ (k + 1) • E + (3 : ℤ) ^ (2 * k + 1) • (E * E) +
        (3 : ℤ) ^ (3 * k) • (E * E * E) = 0 := by
      have h := congr_arg (fun M => M - 1) hBp_mat
      rw [sub_self] at h
      convert h using 1
      abel
    have hent := congr_fun (congr_fun hzero i₀) j₀
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hent
    have hd1 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (2 * k + 1) * (E * E) i₀ j₀ :=
      dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    have hd2 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (3 * k) * (E * E * E) i₀ j₀ :=
      dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    have hd3 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (k + 1) * E i₀ j₀ := by
      have heq : (3 : ℤ) ^ (k + 1) * E i₀ j₀ =
          -((3 : ℤ) ^ (2 * k + 1) * (E * E) i₀ j₀ + (3 : ℤ) ^ (3 * k) * (E * E * E) i₀ j₀) := by
        linarith
      rw [heq]; exact dvd_neg.mpr (dvd_add hd1 hd2)
    rw [pow_succ] at hd3
    have h3pos : (3 : ℤ) ^ (k + 1) ≠ 0 := by positivity
    have h3E : (3 : ℤ) ∣ E i₀ j₀ := (mul_dvd_mul_iff_left h3pos).mp hd3
    exact hE_not3 h3E
  · have hbinom : (1 + (3 : ℤ) ^ k • E) ^ p =
        ∑ j ∈ Finset.range (p + 1),
          (((3 : ℤ) ^ k • E) ^ j * (1 : Matrix (Fin s) (Fin s) ℤ) ^ (p - j)) *
            (p.choose j : Matrix (Fin s) (Fin s) ℤ) := by
      rw [add_comm]
      exact (Commute.one_right ((3 : ℤ) ^ k • E)).add_pow p
    rw [hbinom, Finset.sum_range_succ'] at hBp_mat
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one] at hBp_mat
    have hzero : ∑ j ∈ Finset.range p,
        (((3 : ℤ) ^ k • E) ^ (j + 1) * (p.choose (j + 1) : Matrix (Fin s) (Fin s) ℤ)) = 0 := by
      have h := congr_arg (fun M => M - 1) hBp_mat
      simp only [add_sub_cancel_right, sub_self, one_pow, mul_one] at h
      exact h
    have hsplit : ∑ j ∈ Finset.range p,
        (((3 : ℤ) ^ k • E) ^ (j + 1) * (p.choose (j + 1) : Matrix (Fin s) (Fin s) ℤ)) =
        (p : ℤ) • ((3 : ℤ) ^ k • E) +
          ∑ j ∈ Finset.Ico 1 p,
            (((3 : ℤ) ^ k • E) ^ (j + 1) * (p.choose (j + 1) : Matrix (Fin s) (Fin s) ℤ)) := by
      have hp1 : 0 < p := hp.pos
      have hrg : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.sum_insert (by simp)]
      congr 1
      simp only [zero_add, pow_one, Nat.choose_one_right]
      ext i j
      have hdiag : (p : Matrix (Fin s) (Fin s) ℤ) = Matrix.diagonal (fun _ => (p : ℤ)) := by
        ext a b; simp [Matrix.diagonal, Matrix.natCast_apply]
      rw [hdiag, Matrix.mul_diagonal]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsplit] at hzero
    have hent := congr_fun (congr_fun hzero i₀) j₀
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply,
      smul_eq_mul] at hent
    have hd_tail : (3 : ℤ) ^ (k + 1) ∣ ∑ j ∈ Finset.Ico 1 p,
        (((3 : ℤ) ^ k • E) ^ (j + 1) * (p.choose (j + 1) : Matrix (Fin s) (Fin s) ℤ)) i₀ j₀ := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hpow : ((3 : ℤ) ^ k • E) ^ (j + 1) = (3 : ℤ) ^ (k * (j + 1)) • E ^ (j + 1) := by
        rw [smul_pow, ← pow_mul]
      rw [hpow, Matrix.smul_mul]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by nlinarith)) _
    have hd_lead : (3 : ℤ) ^ (k + 1) ∣ (p : ℤ) * ((3 : ℤ) ^ k * E i₀ j₀) := by
      have heq : (p : ℤ) * ((3 : ℤ) ^ k * E i₀ j₀) =
          -(∑ j ∈ Finset.Ico 1 p,
            (((3 : ℤ) ^ k • E) ^ (j + 1) *
              (p.choose (j + 1) : Matrix (Fin s) (Fin s) ℤ)) i₀ j₀) := by
        linarith
      rw [heq]; exact dvd_neg.mpr hd_tail
    have hrearr : (p : ℤ) * ((3 : ℤ) ^ k * E i₀ j₀) = (3 : ℤ) ^ k * ((p : ℤ) * E i₀ j₀) := by ring
    rw [hrearr, pow_succ] at hd_lead
    have h3kpos : (3 : ℤ) ^ k ≠ 0 := by positivity
    have h3pE : (3 : ℤ) ∣ (p : ℤ) * E i₀ j₀ := (mul_dvd_mul_iff_left h3kpos).mp hd_lead
    have hcop : IsCoprime (3 : ℤ) (p : ℤ) := by
      have h3p : Nat.Coprime 3 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm)
      exact Nat.isCoprime_iff_coprime.mpr h3p
    exact hE_not3 (hcop.dvd_of_dvd_mul_left h3pE)

lemma card_finite_subgroup_GL_le_gl3 (s : ℕ)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin s) ℤ)) [Finite Γ] :
    Nat.card Γ ≤ Nat.card (Matrix.GeneralLinearGroup (Fin s) (ZMod 3)) := by
  have hinj : Function.Injective (fun g : Γ => reduceMod3 s g.1) := by
    intro g₁ g₂ h
    dsimp only at h
    apply Subtype.ext
    have hmod : reduceMod3 s (g₁.1 * g₂.1⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_cancel]
    have hfin : IsOfFinOrder (g₁ * g₂⁻¹ : Γ) := isOfFinOrder_of_finite _
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow' : (g₁.1 * g₂.1⁻¹) ^ n = 1 := by
      exact congr_arg Subtype.val hpow
    have h1 := ker_reduceMod3_torsion_free s (g₁.1 * g₂.1⁻¹) n hn hpow' hmod
    exact mul_inv_eq_one.mp h1
  exact Nat.card_le_card_of_injective _ hinj

/-! ### Section 4: Saturation, Averaging Torsion Bound, and Exact Sequence Bound -/

def satSubmodule {r : ℕ} (L : Submodule ℤ (Fin r → ℤ)) : Submodule ℤ (Fin r → ℤ) where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x ∈ L}
  add_mem' := by
    rintro x y ⟨n, hn, hnx⟩ ⟨m, hm, hmy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have h1 : ((n * m : ℕ) : ℤ) • (x + y) = (m : ℤ) • ((n : ℤ) • x) + (n : ℤ) • ((m : ℤ) • y) := by
      push_cast; rw [smul_add, smul_smul, smul_smul, mul_comm (m : ℤ) (n : ℤ)]
    rw [h1]
    exact L.add_mem (L.smul_mem _ hnx) (L.smul_mem _ hmy)
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  smul_mem' := by
    rintro c x ⟨n, hn, hnx⟩
    refine ⟨n, hn, ?_⟩
    rw [smul_comm]
    exact L.smul_mem c hnx

lemma le_satSubmodule {r : ℕ} (L : Submodule ℤ (Fin r → ℤ)) : L ≤ satSubmodule L :=
  fun x hx => ⟨1, Nat.one_pos, by simpa using hx⟩

lemma quot_satSubmodule_torsionFree {r : ℕ} (L : Submodule ℤ (Fin r → ℤ)) :
    Module.IsTorsionFree ℤ ((Fin r → ℤ) ⧸ satSubmodule L) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a q haq
  rcases eq_or_ne a 0 with rfl | ha
  · left; rfl
  · right
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at haq
      rcases haq with ⟨n, hn, hnx⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨n * a.natAbs, Nat.mul_pos hn (Int.natAbs_pos.mpr ha), ?_⟩
      rcases le_total 0 a with ha0 | ha0
      · have heq : ((n * a.natAbs : ℕ) : ℤ) • x = (n : ℤ) • (a • x) := by
          push_cast; rw [abs_of_nonneg ha0, smul_smul]
        rw [heq]; exact hnx
      · have heq : ((n * a.natAbs : ℕ) : ℤ) • x = -((n : ℤ) • (a • x)) := by
          push_cast; rw [abs_of_nonpos ha0, mul_neg, neg_smul, smul_smul]
        rw [heq]; exact L.neg_mem hnx

lemma free_quot_satSubmodule {r : ℕ} (L : Submodule ℤ (Fin r → ℤ)) :
    Module.Free ℤ ((Fin r → ℤ) ⧸ satSubmodule L) := by
  have := quot_satSubmodule_torsionFree L
  exact Module.free_of_finite_type_torsion_free'

/-- `Fin d ≃ BasisIndex` isomorphism for any finitely generated free `ℤ`-module `M`. -/
noncomputable def freeEquivFin {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    M ≃ₗ[ℤ] (Fin (Module.finrank ℤ M) → ℤ) :=
  let b := Module.Free.chooseBasis ℤ M
  let eIdx : Module.Free.ChooseBasisIndex ℤ M ≃ Fin (Module.finrank ℤ M) :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ M).symm)
  (b.reindex eIdx).equivFun

lemma finrank_sat_eq_finrank_span_rat {r : ℕ} (Φ : Finset (Fin r → ℤ)) :
    Module.finrank ℤ (satSubmodule (Submodule.span ℤ (Φ : Set (Fin r → ℤ)))) =
      Module.finrank ℚ (Submodule.span ℚ (toRat '' (Φ : Set (Fin r → ℤ)))) := by
  let L : Submodule ℤ (Fin r → ℤ) := Submodule.span ℤ (Φ : Set (Fin r → ℤ))
  let S : Submodule ℤ (Fin r → ℤ) := satSubmodule L
  let U : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (toRat '' (Φ : Set (Fin r → ℤ)))
  let d : ℕ := Module.finrank ℤ S
  let eS : S ≃ₗ[ℤ] (Fin d → ℤ) := freeEquivFin
  let bS : Module.Basis (Fin d) ℤ S := Module.Basis.ofEquivFun eS
  have hS_toRat_mem : ∀ x ∈ S, toRat x ∈ U := by
    rintro x ⟨n, hn, hnx⟩
    have hL : ∀ y ∈ L, toRat y ∈ U := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro z hz; exact Submodule.subset_span ⟨z, hz, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact U.add_mem ha hb
      · intro c a _ ha
        have : toRat (c • a) = (c : ℚ) • toRat a := by ext i; simp [toRat]
        rw [this]; exact U.smul_mem _ ha
    have hmem := hL _ hnx
    have hsm : toRat ((n : ℤ) • x) = (n : ℚ) • toRat x := by ext i; simp [toRat]
    rw [hsm] at hmem
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hinv : toRat x = (n : ℚ)⁻¹ • ((n : ℚ) • toRat x) := by rw [inv_smul_smul₀ hn0]
    rw [hinv]
    exact U.smul_mem _ hmem
  let v : Fin d → U := fun j => ⟨toRat (bS j).1, hS_toRat_mem (bS j).1 (bS j).2⟩
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Clear denominators of c : Fin d → ℚ
    let D : ℕ := ∏ j : Fin d, (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
    let cInt : Fin d → ℤ := fun j => (c j).num * ((D / (c j).den : ℕ) : ℤ)
    have hc_eq : ∀ j : Fin d, (cInt j : ℚ) = (D : ℚ) * c j := by
      intro j
      have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hden0 : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).pos.ne'
      simp only [cInt, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden0]
      conv_rhs => rw [← Rat.num_div_den (c j)]
      field_simp [hden0]
    have hsumZ : ∑ j : Fin d, cInt j • bS j = 0 := by
      apply Subtype.ext
      apply toRat_injective
      rw [Submodule.coe_zero, map_zero]
      have hval : toRat (∑ j : Fin d, cInt j • (bS j).1) =
          (D : ℚ) • (∑ j : Fin d, c j • v j).1 := by
        rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ext i
        simp only [v, toRat, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          SetLike.val_smul, ← mul_assoc, ← hc_eq j]
        exact Int.cast_mul _ _
      have hcoe : (∑ j : Fin d, cInt j • bS j : S).1 = ∑ j : Fin d, cInt j • (bS j).1 := by
        simp
      rw [hcoe, hval, hc, Submodule.coe_zero, smul_zero]
    have hcInt0 := Fintype.linearIndependent_iff.mp bS.linearIndependent cInt hsumZ
    intro j
    have h0 : (D : ℚ) * c j = 0 := by rw [← hc_eq j, hcInt0 j, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, hu⟩ _
    have hmem : u ∈ (Submodule.span ℚ (Set.range v)).map U.subtype := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨α, hα, rfl⟩
        have hαS : α ∈ S := le_satSubmodule L (Submodule.subset_span hα)
        have hrepr := bS.sum_repr ⟨α, hαS⟩
        refine ⟨∑ j : Fin d, ((bS.repr ⟨α, hαS⟩ j : ℤ) : ℚ) • v j, ?_, ?_⟩
        · exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · rw [map_sum]
          simp_rw [map_smul]
          change (∑ j : Fin d, ((bS.repr ⟨α, hαS⟩ j : ℤ) : ℚ) • toRat (bS j).1) = toRat α
          have h1 : α = ∑ j : Fin d, (bS.repr ⟨α, hαS⟩ j) • (bS j).1 := by
            simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
              (congr_arg Subtype.val hrepr).symm
          conv_rhs => rw [h1, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ext i; simp [toRat]
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; exact Submodule.smul_mem _ c hx
    rcases hmem with ⟨⟨u', hu'⟩, hsp, rfl⟩
    exact hsp
  let bU : Module.Basis (Fin d) ℚ U := Module.Basis.mk hli (by rw [hspan])
  exact ((Module.finrank_eq_card_basis bU).trans (Fintype.card_fin d)).symm

lemma finrank_quot_sat_eq_torusRank {r : ℕ} (R₀ : RootDatum r) :
    Module.finrank ℤ ((Fin r → ℤ) ⧸ satSubmodule (Submodule.span ℤ (R₀.roots : Set (Fin r → ℤ)))) =
      R₀.torusRank := by
  let L : Submodule ℤ (Fin r → ℤ) := Submodule.span ℤ (R₀.roots : Set (Fin r → ℤ))
  let S : Submodule ℤ (Fin r → ℤ) := satSubmodule L
  have : Module.Free ℤ ((Fin r → ℤ) ⧸ S) := free_quot_satSubmodule L
  -- Split the short exact sequence 0 → S → ℤ^r → ℤ^r ⧸ S → 0 using a basis of ℤ^r ⧸ S!
  let bQ := Module.Free.chooseBasis ℤ ((Fin r → ℤ) ⧸ S)
  let liftFn : Module.Free.ChooseBasisIndex ℤ ((Fin r → ℤ) ⧸ S) → (Fin r → ℤ) :=
    fun i => Quotient.out (bQ i)
  let sec : ((Fin r → ℤ) ⧸ S) →ₗ[ℤ] (Fin r → ℤ) := bQ.constr ℤ liftFn
  have hsec : S.mkQ.comp sec = LinearMap.id := by
    apply bQ.ext
    intro i
    simp [sec, liftFn]
  let equivProd : (Fin r → ℤ) ≃ₗ[ℤ] S × ((Fin r → ℤ) ⧸ S) :=
    { toFun := fun x => (⟨x - sec (S.mkQ x), by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
        have := congr_arg (fun f => f (S.mkQ x)) hsec
        dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        rw [this, sub_self]⟩, S.mkQ x)
      map_add' := fun x y => by
        apply Prod.ext
        · apply Subtype.ext
          change (x + y) - sec (S.mkQ (x + y)) = (x - sec (S.mkQ x)) + (y - sec (S.mkQ y))
          rw [map_add, map_add]; abel
        · change S.mkQ (x + y) = S.mkQ x + S.mkQ y
          exact map_add _ _ _
      map_smul' := fun c x => by
        apply Prod.ext
        · apply Subtype.ext
          change c • x - sec (S.mkQ (c • x)) = c • (x - sec (S.mkQ x))
          rw [map_smul, map_smul, smul_sub]
        · change S.mkQ (c • x) = c • S.mkQ x
          exact map_smul _ _ _
      invFun := fun p => p.1.1 + sec p.2
      left_inv := fun x => by simp
      right_inv := fun ⟨⟨x, hx⟩, q⟩ => by
        have hq : S.mkQ (x + sec q) = q := by
          rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, zero_add]
          exact congr_arg (fun f => f q) hsec
        apply Prod.ext
        · apply Subtype.ext; simp [hq]
        · exact hq }
  have hadd : Module.finrank ℤ S + Module.finrank ℤ ((Fin r → ℤ) ⧸ S) = r := by
    have h1 := LinearEquiv.finrank_eq equivProd
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
    exact h1.symm
  have hS := finrank_sat_eq_finrank_span_rat R₀.roots
  change Module.finrank ℤ S =
      Module.finrank ℚ (Submodule.span ℚ (toRat '' (R₀.roots : Set (Fin r → ℤ)))) at hS
  change Module.finrank ℤ ((Fin r → ℤ) ⧸ S) =
      r - Module.finrank ℚ (Submodule.span ℚ (toRat '' (R₀.roots : Set (Fin r → ℤ))))
  omega

/-- Averaging torsion bound: for a finite subgroup `Γ ≤ GL_s(ℤ)` and
`M = span {w x - x | w ∈ Γ, x ∈ ℤ^s}`, `|Tors(ℤ^s / M)| ≤ |Γ|^s`. -/
lemma averaging_torsion_bound {s : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin s) ℤ)) [Finite Γ] :
    let M : Submodule ℤ (Fin s → ℤ) :=
      Submodule.span ℤ {y : Fin s → ℤ | ∃ w ∈ Γ, ∃ x : Fin s → ℤ, y = w.1.mulVec x - x}
    Nat.card {q : (Fin s → ℤ) ⧸ M | ∃ n : ℕ, 0 < n ∧ n • q = 0} ≤ (Nat.card Γ) ^ s := by
  intro M
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hm_eq : Nat.card Γ = Fintype.card Γ := Nat.card_eq_fintype_card
  let m : ℕ := Fintype.card Γ
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨1⟩
  -- Every y ∈ satSubmodule M satisfies m • y ∈ M!
  let avg : (Fin s → ℤ) →ₗ[ℤ] (Fin s → ℤ) :=
    { toFun := fun z => ∑ w : Γ, w.1.1.mulVec z
      map_add' := fun x y => by simp [Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => Matrix.mulVec_smul w.1.1 c x }
  have havg_M : ∀ y ∈ M, avg y = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u, hu, x, rfl⟩
      simp only [avg, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sub, Finset.sum_sub_distrib]
      have hshift : ∑ w : Γ, w.1.1.mulVec (u.1.mulVec x) = ∑ w : Γ, w.1.1.mulVec x := by
        refine Finset.sum_bij (fun w _ => w * ⟨u, hu⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_right_cancel h)
          (fun w _ => ⟨w * ⟨u, hu⟩⁻¹, Finset.mem_univ _, by
            rw [mul_assoc, inv_mul_cancel, mul_one]⟩)
          (fun w _ => ?_)
        change w.1.1.mulVec (u.1.mulVec x) = (w.1.1 * u.1).mulVec x
        exact Matrix.mulVec_mulVec x w.1.1 u.1
      rw [hshift, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  have hm_kills : ∀ y ∈ satSubmodule M, (m : ℤ) • y ∈ M := by
    rintro y ⟨n, hn, hny⟩
    have h0 : (n : ℤ) • avg y = 0 := by rw [← map_smul, havg_M _ hny]
    have havg0 : avg y = 0 := by
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
    have heq : (m : ℤ) • y = -(∑ w : Γ, (w.1.1.mulVec y - y)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℤ, neg_sub]
      have : ∑ w : Γ, w.1.1.mulVec y = 0 := havg0
      rw [this, sub_zero]
    rw [heq]
    exact M.neg_mem (Submodule.sum_mem _ fun w _ => Submodule.subset_span ⟨w.1, w.2, y, rfl⟩)
  -- Express torsion of ℤ^s ⧸ M as quotient of satSubmodule M by M ⊓ satSubmodule M
  let S : Submodule ℤ (Fin s → ℤ) := satSubmodule M
  let t : ℕ := Module.finrank ℤ S
  have ht_le : t ≤ s := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le S
  let eS : S ≃ₗ[ℤ] (Fin t → ℤ) := freeEquivFin
  -- Build surjection (Fin t → ZMod m) → {q : (Fin s → ℤ) ⧸ M | ∃ n > 0, n • q = 0}
  have : NeZero m := ⟨hm_pos.ne'⟩
  let toTors : (Fin t → ZMod m) → {q : (Fin s → ℤ) ⧸ M | ∃ n : ℕ, 0 < n ∧ n • q = 0} :=
    fun v =>
      let y : S := eS.symm (fun i => (v i).val)
      ⟨Submodule.Quotient.mk y.1, m, hm_pos, by
        rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hm_kills y.1 y.2⟩
  have hsurj : Function.Surjective toTors := by
    rintro ⟨q, n, hn, hnq⟩
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      have hxS : x ∈ S := by
        refine ⟨n, hn, ?_⟩
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natCast_zsmul]
        exact hnq
      let c : Fin t → ℤ := eS ⟨x, hxS⟩
      refine ⟨fun i => (c i : ZMod m), ?_⟩
      apply Subtype.ext
      change Submodule.Quotient.mk (eS.symm (fun i => ((c i : ZMod m).val : ℤ))).1 =
        Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      have hdiff : ∀ i : Fin t, (m : ℤ) ∣ (((c i : ZMod m).val : ℤ) - c i) := by
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [Int.cast_sub]
      let qvec : Fin t → ℤ := fun i => (((c i : ZMod m).val : ℤ) - c i) / (m : ℤ)
      have hveq : (fun i => ((c i : ZMod m).val : ℤ)) - c = (m : ℤ) • qvec := by
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, qvec]
        exact (Int.mul_ediv_cancel' (hdiff i)).symm
      have hsub : (eS.symm (fun i => ((c i : ZMod m).val : ℤ))).1 - x =
          (m : ℤ) • (eS.symm qvec).1 := by
        have h1 : eS.symm (fun i => ((c i : ZMod m).val : ℤ)) - ⟨x, hxS⟩ =
            (m : ℤ) • eS.symm qvec := by
          have : (⟨x, hxS⟩ : S) = eS.symm c := (eS.symm_apply_apply _).symm
          rw [this, ← map_sub, hveq, map_smul]
        exact congr_arg Subtype.val h1
      rw [hsub]
      exact hm_kills (eS.symm qvec).1 (eS.symm qvec).2
  calc Nat.card {q : (Fin s → ℤ) ⧸ M | ∃ n : ℕ, 0 < n ∧ n • q = 0}
      ≤ Nat.card (Fin t → ZMod m) := Nat.card_le_card_of_surjective toTors hsurj
    _ = m ^ t := by simp [Nat.card_eq_fintype_card, ZMod.card]
    _ ≤ m ^ s := Nat.pow_le_pow_right hm_pos ht_le
    _ = (Nat.card Γ) ^ s := by rw [hm_eq]

lemma finite_torsion_quot {r : ℕ} (L : AddSubgroup (Fin r → ℤ)) :
    Finite {q : (Fin r → ℤ) ⧸ L | ∃ n : ℕ, 0 < n ∧ n • q = 0} := by
  let L_sub : Submodule ℤ (Fin r → ℤ) := L.toIntSubmodule
  let bS := Module.Free.chooseBasis ℤ (satSubmodule L_sub)
  let hSat (i : Module.Free.ChooseBasisIndex ℤ (satSubmodule L_sub)) :
      ∃ n : ℕ, 0 < n ∧ (n : ℤ) • (bS i).1 ∈ L_sub := (bS i).2
  let N : ℕ := ∏ i, Classical.choose (hSat i)
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (Classical.choose_spec (hSat i)).1
  have hN_kills : ∀ y ∈ satSubmodule L_sub, (N : ℤ) • y ∈ L_sub := by
    intro y hy
    have hrepr := bS.sum_repr ⟨y, hy⟩
    have hy_eq : y = ∑ i, bS.repr ⟨y, hy⟩ i • (bS i).1 := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        (congr_arg Subtype.val hrepr).symm
    rw [hy_eq, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases Finset.dvd_prod_of_mem (fun j => Classical.choose (hSat j)) (Finset.mem_univ i)
      with ⟨c, hc⟩
    have h1 : (N : ℤ) • (bS.repr ⟨y, hy⟩ i • (bS i).1) =
        (bS.repr ⟨y, hy⟩ i * (c : ℤ)) • (((Classical.choose (hSat i) : ℕ) : ℤ) • (bS i).1) := by
      dsimp only [N]
      rw [hc, Nat.cast_mul, smul_smul, smul_smul]; ring_nf
    rw [h1]
    exact L_sub.smul_mem _ (Classical.choose_spec (hSat i)).2
  have : NeZero N := ⟨hN_pos.ne'⟩
  let dS := Module.finrank ℤ (satSubmodule L_sub)
  let eS : satSubmodule L_sub ≃ₗ[ℤ] (Fin dS → ℤ) := freeEquivFin
  let toT : (Fin dS → ZMod N) →
      {q : (Fin r → ℤ) ⧸ L | ∃ n : ℕ, 0 < n ∧ n • q = 0} := fun v =>
    let y := eS.symm (fun i => (v i).val)
    ⟨QuotientAddGroup.mk y.1, N, hN_pos, by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      have : (N : ℤ) • y.1 ∈ L_sub := hN_kills y.1 y.2
      rwa [natCast_zsmul] at this⟩
  refine Finite.of_surjective toT ?_
  rintro ⟨q, n, hn, hnq⟩
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    have hxS : x ∈ satSubmodule L_sub := by
      refine ⟨n, hn, ?_⟩
      change (n : ℤ) • x ∈ L
      rw [natCast_zsmul, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hnq
    let c : Fin dS → ℤ := eS ⟨x, hxS⟩
    refine ⟨fun i => (c i : ZMod N), ?_⟩
    apply Subtype.ext
    change QuotientAddGroup.mk (eS.symm (fun i => ((c i : ZMod N).val : ℤ))).1 =
      (QuotientAddGroup.mk x : (Fin r → ℤ) ⧸ L)
    rw [QuotientAddGroup.eq]
    have hdiff : ∀ i : Fin dS, (N : ℤ) ∣ (((c i : ZMod N).val : ℤ) - c i) := by
      intro i; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [Int.cast_sub]
    let qv : Fin dS → ℤ := fun i => (((c i : ZMod N).val : ℤ) - c i) / (N : ℤ)
    have hveq : (fun i => ((c i : ZMod N).val : ℤ)) - c = (N : ℤ) • qv := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, qv]
      exact (Int.mul_ediv_cancel' (hdiff i)).symm
    have hsub : -(eS.symm (fun i => ((c i : ZMod N).val : ℤ))).1 + x =
        -((N : ℤ) • (eS.symm qv).1) := by
      have h1 : eS.symm (fun i => ((c i : ZMod N).val : ℤ)) - ⟨x, hxS⟩ =
          (N : ℤ) • eS.symm qv := by
        have : (⟨x, hxS⟩ : satSubmodule L_sub) = eS.symm c := (eS.symm_apply_apply _).symm
        rw [this, ← map_sub, hveq, map_smul]
      have h2 := congr_arg Subtype.val h1
      change (eS.symm (fun i => ((c i : ZMod N).val : ℤ))).1 - x =
        (N : ℤ) • (eS.symm qv).1 at h2
      rw [← h2]; abel
    rw [hsub]
    exact L.neg_mem (hN_kills _ (eS.symm qv).2)

/-- Exact-sequence torsion bound for `L = ℤΦ₀ + ∑_{w ∈ Γ} (w - 1) X`:
bounds `|Tors(X / L)|` by BOTH `R₀.torsionOrder * |GL_s(ℤ/3ℤ)|^s` AND `R₀.torsionOrder * |Γ|^s`. -/
lemma lattice_torsion_bounds {r : ℕ} (R₀ : RootDatum r)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin r) ℤ)) [Finite Γ]
    (hΓ_roots : ∀ w ∈ Γ, ∀ α ∈ R₀.roots, w.1.mulVec α ∈ R₀.roots) :
    let L : AddSubgroup (Fin r → ℤ) :=
      R₀.rootLattice ⊔
        AddSubgroup.closure {y : Fin r → ℤ | ∃ w ∈ Γ, ∃ x : Fin r → ℤ, y = w.1.mulVec x - x}
    Nat.card {q : (Fin r → ℤ) ⧸ L | ∃ n : ℕ, 0 < n ∧ n • q = 0} ≤
        boundFromCentralizerRootDatum R₀ ∧
      Nat.card {q : (Fin r → ℤ) ⧸ L | ∃ n : ℕ, 0 < n ∧ n • q = 0} ≤
        R₀.torsionOrder * (Nat.card Γ) ^ R₀.torusRank := by
  intro L
  let L₀ : Submodule ℤ (Fin r → ℤ) := Submodule.span ℤ (R₀.roots : Set (Fin r → ℤ))
  have hL₀_eq : (L₀ : Set (Fin r → ℤ)) = (R₀.rootLattice : Set (Fin r → ℤ)) := by
    ext x
    constructor
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro α hα; exact AddSubgroup.subset_closure hα
      · exact R₀.rootLattice.zero_mem
      · intro a b _ _ ha hb; exact R₀.rootLattice.add_mem ha hb
      · intro c a _ ha; exact R₀.rootLattice.zsmul_mem ha c
    · intro hx
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · intro α hα; exact Submodule.subset_span hα
      · exact L₀.zero_mem
      · intro a b _ _ ha hb; exact L₀.add_mem ha hb
      · intro a _ ha; exact L₀.neg_mem ha
  let S₀ : Submodule ℤ (Fin r → ℤ) := satSubmodule L₀
  have : Module.Free ℤ ((Fin r → ℤ) ⧸ S₀) := free_quot_satSubmodule L₀
  let s : ℕ := R₀.torusRank
  have hs_eq : Module.finrank ℤ ((Fin r → ℤ) ⧸ S₀) = s := finrank_quot_sat_eq_torusRank R₀
  let eQ : ((Fin r → ℤ) ⧸ S₀) ≃ₗ[ℤ] (Fin s → ℤ) :=
    freeEquivFin.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hs_eq.symm))
  have hΓ_L₀ : ∀ w ∈ Γ, ∀ x ∈ L₀, w.1.mulVec x ∈ L₀ := by
    intro w hw x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro α hα; exact Submodule.subset_span (hΓ_roots w hw α hα)
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add]; exact L₀.add_mem ha hb
    · intro c a _ ha; rw [Matrix.mulVec_smul]; exact L₀.smul_mem c ha
  have hΓ_S₀ : ∀ w ∈ Γ, ∀ x ∈ S₀, w.1.mulVec x ∈ S₀ := by
    rintro w hw x ⟨n, hn, hnx⟩
    refine ⟨n, hn, ?_⟩
    rw [← Matrix.mulVec_smul]
    exact hΓ_L₀ w hw _ hnx
  let actS (w : Γ) : (Fin s → ℤ) →ₗ[ℤ] (Fin s → ℤ) :=
    eQ.toLinearMap.comp
      ((S₀.mapQ S₀ (Matrix.mulVecLin w.1.1) (fun x hx => hΓ_S₀ w.1 w.2 x hx)).comp
        eQ.symm.toLinearMap)
  have hactS_mk : ∀ (w : Γ) (x : Fin r → ℤ),
      actS w (eQ (S₀.mkQ x)) = eQ (S₀.mkQ (w.1.1.mulVec x)) := by
    intro w x
    dsimp only [actS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [eQ.symm_apply_apply]
    rfl
  have hactS_one : actS 1 = LinearMap.id := by
    apply LinearMap.ext; intro v
    obtain ⟨x, hx⟩ := S₀.mkQ_surjective (eQ.symm v)
    have hv : v = eQ (S₀.mkQ x) := by rw [hx, eQ.apply_symm_apply]
    rw [hv, hactS_mk]
    simp
  have hactS_mul : ∀ w₁ w₂ : Γ, actS (w₁ * w₂) = (actS w₁).comp (actS w₂) := by
    intro w₁ w₂; apply LinearMap.ext; intro v
    obtain ⟨x, hx⟩ := S₀.mkQ_surjective (eQ.symm v)
    have hv : v = eQ (S₀.mkQ x) := by rw [hx, eQ.apply_symm_apply]
    rw [hv]
    change actS (w₁ * w₂) (eQ (S₀.mkQ x)) = actS w₁ (actS w₂ (eQ (S₀.mkQ x)))
    rw [hactS_mk, hactS_mk, hactS_mk]
    congr 2
    exact (Matrix.mulVec_mulVec x w₁.1.1 w₂.1.1).symm
  let φ : Γ →* Matrix.GeneralLinearGroup (Fin s) ℤ :=
    { toFun := fun w =>
        ⟨LinearMap.toMatrix' (actS w), LinearMap.toMatrix' (actS w⁻¹),
          by rw [← LinearMap.toMatrix'_comp, ← hactS_mul, mul_inv_cancel, hactS_one,
               LinearMap.toMatrix'_id],
          by rw [← LinearMap.toMatrix'_comp, ← hactS_mul, inv_mul_cancel, hactS_one,
               LinearMap.toMatrix'_id]⟩
      map_one' := Units.ext (by simp [hactS_one])
      map_mul' := fun w₁ w₂ => Units.ext (by simp [hactS_mul, LinearMap.toMatrix'_comp]) }
  have hφ_mulVec : ∀ (w : Γ) (v : Fin s → ℤ), (φ w).1.mulVec v = actS w v := by
    intro w v; exact LinearMap.toMatrix'_mulVec (actS w) v
  let Γbar : Subgroup (Matrix.GeneralLinearGroup (Fin s) ℤ) := φ.range
  have : Finite Γbar := Set.finite_range φ
  have hΓbar_le_Γ : Nat.card Γbar ≤ Nat.card Γ :=
    Nat.card_le_card_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hΓbar_le_gl3 : Nat.card Γbar ≤ Nat.card (Matrix.GeneralLinearGroup (Fin s) (ZMod 3)) :=
    card_finite_subgroup_GL_le_gl3 s Γbar
  let Mbar : Submodule ℤ (Fin s → ℤ) :=
    Submodule.span ℤ {y : Fin s → ℤ | ∃ u ∈ Γbar, ∃ v : Fin s → ℤ, y = u.1.mulVec v - v}
  let rawMap : (Fin r → ℤ) →+ (Fin s → ℤ) ⧸ Mbar :=
    (Mbar.mkQ.comp (eQ.toLinearMap.comp S₀.mkQ)).toAddMonoidHom
  have hL_ker : L ≤ rawMap.ker := by
    rw [sup_le_iff]
    constructor
    · change AddSubgroup.closure (R₀.roots : Set (Fin r → ℤ)) ≤ rawMap.ker
      rw [AddSubgroup.closure_le]
      intro α hα
      change Mbar.mkQ (eQ (S₀.mkQ α)) = 0
      have hαS : α ∈ S₀ := le_satSubmodule L₀ (Submodule.subset_span hα)
      rw [show S₀.mkQ α = 0 from (Submodule.Quotient.mk_eq_zero S₀).mpr hαS, map_zero, map_zero]
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨w, hw, x, rfl⟩
      change Mbar.mkQ (eQ (S₀.mkQ (w.1.mulVec x - x))) = 0
      rw [map_sub, map_sub, ← hactS_mk ⟨w, hw⟩ x, ← hφ_mulVec ⟨w, hw⟩ (eQ (S₀.mkQ x)),
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨φ ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, eQ (S₀.mkQ x), rfl⟩
  let qMap : ((Fin r → ℤ) ⧸ L) →+ ((Fin s → ℤ) ⧸ Mbar) :=
    QuotientAddGroup.lift L rawMap hL_ker
  let TorsL : AddSubgroup ((Fin r → ℤ) ⧸ L) :=
    { carrier := {q | ∃ n : ℕ, 0 < n ∧ n • q = 0}
      add_mem' := by
        rintro a b ⟨n, hn, hna⟩ ⟨m, hm, hmb⟩
        refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
        rw [nsmul_add, mul_nsmul, hna, nsmul_zero, zero_add, mul_comm n m, mul_nsmul, hmb,
          nsmul_zero]
      zero_mem' := ⟨1, Nat.one_pos, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, hna⟩
        refine ⟨n, hn, ?_⟩
        have h : n • (-a + a) = n • (0 : (Fin r → ℤ) ⧸ L) := by rw [neg_add_cancel]
        rw [nsmul_add, hna, add_zero, nsmul_zero] at h
        exact h }
  let TorsM : AddSubgroup ((Fin s → ℤ) ⧸ Mbar) :=
    { carrier := {q | ∃ n : ℕ, 0 < n ∧ n • q = 0}
      add_mem' := by
        rintro a b ⟨n, hn, hna⟩ ⟨m, hm, hmb⟩
        refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
        rw [nsmul_add, mul_nsmul, hna, nsmul_zero, zero_add, mul_comm n m, mul_nsmul, hmb,
          nsmul_zero]
      zero_mem' := ⟨1, Nat.one_pos, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, hna⟩
        refine ⟨n, hn, ?_⟩
        have h : n • (-a + a) = n • (0 : (Fin s → ℤ) ⧸ Mbar) := by rw [neg_add_cancel]
        rw [nsmul_add, hna, add_zero, nsmul_zero] at h
        exact h }
  let qTors : TorsL →+ TorsM :=
    (qMap.comp TorsL.subtype).codRestrict TorsM fun ⟨q, n, hn, hnq⟩ =>
      ⟨n, hn, by
        change n • qMap q = 0
        rw [← map_nsmul, hnq, map_zero]⟩
  let Tors₀ := {q : (Fin r → ℤ) ⧸ R₀.rootLattice | ∃ n : ℕ, 0 < n ∧ n • q = 0}
  have hTors₀_fin : Finite Tors₀ := finite_torsion_quot R₀.rootLattice
  have hTorsL_fin : Finite TorsL := finite_torsion_quot L
  have hTorsM_fin : Finite TorsM := finite_torsion_quot Mbar.toAddSubgroup
  have hker_le : Nat.card qTors.ker ≤ R₀.torsionOrder := by
    let proj₀ : ((Fin r → ℤ) ⧸ R₀.rootLattice) →+ ((Fin r → ℤ) ⧸ L) :=
      QuotientAddGroup.map R₀.rootLattice L (AddMonoidHom.id _) (by
        intro x hx; exact AddSubgroup.mem_sup_left hx)
    have hproj_mem : ∀ z : Tors₀, proj₀ z.1 ∈ qMap.ker := by
      rintro ⟨z, n, hn, hnz⟩
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        change Mbar.mkQ (eQ (S₀.mkQ x)) = 0
        have hxS : x ∈ S₀ := by
          refine ⟨n, hn, ?_⟩
          have : (n • x) ∈ R₀.rootLattice := by
            rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hnz
          have hmem : (n : ℤ) • x ∈ (R₀.rootLattice : Set (Fin r → ℤ)) := by
            rwa [natCast_zsmul]
          rwa [← hL₀_eq] at hmem
        rw [show S₀.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S₀).mpr hxS, map_zero, map_zero]
    let toKer : Tors₀ → qMap.ker := fun z => ⟨proj₀ z.1, hproj_mem z⟩
    have hsurj_ker : Function.Surjective toKer := by
      rintro ⟨q, hq⟩
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        have hxM : eQ (S₀.mkQ x) ∈ Mbar :=
          (Submodule.Quotient.mk_eq_zero Mbar).mp hq
        have hlift : ∀ v ∈ Mbar, ∃ m ∈ L, eQ (S₀.mkQ m) = v := by
          intro v hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨u, ⟨w, rfl⟩, z, rfl⟩
            obtain ⟨y, hy⟩ := S₀.mkQ_surjective (eQ.symm z)
            have hz : z = eQ (S₀.mkQ y) := by rw [hy, eQ.apply_symm_apply]
            refine ⟨w.1.1.mulVec y - y,
              AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨w.1, w.2, y, rfl⟩), ?_⟩
            rw [map_sub, map_sub, ← hactS_mk w y, ← hφ_mulVec w (eQ (S₀.mkQ y)), ← hz]
          · exact ⟨0, L.zero_mem, by simp⟩
          · rintro a b _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
            exact ⟨m₁ + m₂, L.add_mem hm₁ hm₂, by simp⟩
          · rintro c a _ ⟨m₁, hm₁, rfl⟩
            exact ⟨c • m₁, L.zsmul_mem hm₁ c, by rw [map_zsmul, map_zsmul]⟩
        obtain ⟨m, hmL, hmEq⟩ := hlift _ hxM
        have hxmS : x - m ∈ S₀ := by
          rw [← Submodule.Quotient.mk_eq_zero S₀, ← Submodule.mkQ_apply]
          apply eQ.injective
          rw [map_zero, map_sub, map_sub, hmEq, sub_self]
        rcases hxmS with ⟨n, hn, hnxm⟩
        have hnxm' : n • (x - m) ∈ R₀.rootLattice := by
          have : (n : ℤ) • (x - m) ∈ (R₀.rootLattice : Set (Fin r → ℤ)) := by
            rwa [← hL₀_eq]
          rwa [natCast_zsmul] at this
        refine ⟨⟨QuotientAddGroup.mk (x - m), n, hn, ?_⟩, ?_⟩
        · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact hnxm'
        · apply Subtype.ext
          change QuotientAddGroup.mk (x - m) = (QuotientAddGroup.mk x : (Fin r → ℤ) ⧸ L)
          rw [QuotientAddGroup.eq]
          simpa [neg_sub] using L.neg_mem hmL
    have hinj_ker : Function.Injective (fun z : qTors.ker => (⟨z.1.1, by
        have := z.2
        change (qTors z.1 : TorsM) = 0 at this
        exact congr_arg Subtype.val this⟩ : qMap.ker)) := by
      intro z₁ z₂ h
      apply Subtype.ext; apply Subtype.ext
      exact congr_arg (fun y : qMap.ker => y.1) h
    have hker_fin : Finite qMap.ker := Finite.of_surjective toKer hsurj_ker
    calc Nat.card qTors.ker
        ≤ Nat.card qMap.ker := Nat.card_le_card_of_injective _ hinj_ker
      _ ≤ Nat.card Tors₀ := Nat.card_le_card_of_surjective toKer hsurj_ker
      _ = R₀.torsionOrder := rfl
  have hTorsM_le : Nat.card TorsM ≤ (Nat.card Γbar) ^ s := averaging_torsion_bound Γbar
  have hTorsL_card : Nat.card TorsL ≤ R₀.torsionOrder * (Nat.card Γbar) ^ s := by
    have hmul : Nat.card TorsL = Nat.card qTors.ker * Nat.card (TorsL ⧸ qTors.ker) := by
      rw [mul_comm]
      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup qTors.ker
    have hquot : Nat.card (TorsL ⧸ qTors.ker) = Nat.card qTors.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange qTors).toEquiv
    have hrg_le : Nat.card qTors.range ≤ Nat.card TorsM :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [hmul, hquot]
    exact Nat.mul_le_mul hker_le (hrg_le.trans hTorsM_le)
  exact ⟨hTorsL_card.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hΓbar_le_gl3 s)),
    hTorsL_card.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hΓbar_le_Γ s))⟩

/-! ### Section 5: Exact Zariski Topology and Component Group of `V(L) ⊆ Torus k r` -/

lemma isAlgClosed_infinite (k : Type) [Field k] [IsAlgClosed k] : Infinite k := by
  refine Infinite.of_not_fintype fun hfin => ?_
  let p : Polynomial k := 1 + ∏ a : k, (Polynomial.X - Polynomial.C a)
  have hmon : (∏ a : k, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  have hdeg_prod : (∏ a : k, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
    simp
  have hcard_pos : 0 < Fintype.card k := Fintype.card_pos_iff.mpr ⟨0⟩
  have hdeg_p : p.degree ≠ 0 := by
    have h1 : (1 : Polynomial k).degree < (∏ a : k, (Polynomial.X - Polynomial.C a)).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_prod]
      exact_mod_cast hcard_pos
    rw [show p = (∏ a : k, (Polynomial.X - Polynomial.C a)) + 1 from add_comm _ _,
      Polynomial.degree_add_eq_left_of_degree_lt h1,
      Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_prod]
    exact_mod_cast hcard_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_p
  have heval : p.eval r = 1 := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r), add_zero]
  rw [Polynomial.IsRoot.def, heval] at hr
  exact one_ne_zero hr

lemma zariski_isTopologicalBasis (k : Type) [Field k] (r : ℕ) :
    @TopologicalSpace.IsTopologicalBasis (Torus k r) (zariskiTopology k r)
      {U : Set (Torus k r) |
        ∃ f : AddMonoidAlgebra k (Fin r → ℤ), U = {t | evalTorus t f ≠ 0}} := by
  let _ : TopologicalSpace (Torus k r) := zariskiTopology k r
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨f, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩
  · intro t U ht hU
    -- Induction on GenerateOpen for zariskiTopology
    induction hU with
    | basic V hV => exact ⟨V, hV, ht, subset_rfl⟩
    | univ =>
      refine ⟨Set.univ, ⟨1, ?_⟩, trivial, subset_rfl⟩
      ext s; simp [evalTorus_one]
    | inter V₁ V₂ _ _ ih₁ ih₂ =>
      obtain ⟨B₁, ⟨f₁, rfl⟩, ht₁, hB₁⟩ := ih₁ ht.1
      obtain ⟨B₂, ⟨f₂, rfl⟩, ht₂, hB₂⟩ := ih₂ ht.2
      refine ⟨{s | evalTorus s (f₁ * f₂) ≠ 0}, ⟨f₁ * f₂, rfl⟩, ?_, ?_⟩
      · change evalTorus t (f₁ * f₂) ≠ 0
        rw [evalTorus_mul]
        exact mul_ne_zero ht₁ ht₂
      · intro s hs
        change evalTorus s (f₁ * f₂) ≠ 0 at hs
        rw [evalTorus_mul] at hs
        exact ⟨hB₁ (left_ne_zero_of_mul hs), hB₂ (right_ne_zero_of_mul hs)⟩
    | sUnion S _ ih =>
      rcases ht with ⟨V, hVS, htV⟩
      obtain ⟨B, hB, htB, hBV⟩ := ih V hVS htV
      exact ⟨B, hB, htB, hBV.trans (Set.subset_sUnion_of_mem hVS)⟩

lemma isClosed_zariski_iff {k : Type} [Field k] {r : ℕ} (F : Set (Torus k r)) :
    @IsClosed (Torus k r) (zariskiTopology k r) F ↔
      ∃ S : Set (AddMonoidAlgebra k (Fin r → ℤ)), F = {t | ∀ f ∈ S, evalTorus t f = 0} := by
  let _ : TopologicalSpace (Torus k r) := zariskiTopology k r
  have hbas := zariski_isTopologicalBasis k r
  constructor
  · intro hF
    let S : Set (AddMonoidAlgebra k (Fin r → ℤ)) := {f | ∀ t ∈ F, evalTorus t f = 0}
    refine ⟨S, Set.Subset.antisymm (fun t ht f hf => hf t ht) ?_⟩
    intro t ht
    by_contra htF
    have hopen : IsOpen Fᶜ := hF.isOpen_compl
    obtain ⟨B, ⟨f, rfl⟩, htf, hBF⟩ := hbas.isOpen_iff.mp hopen t htF
    have hfS : f ∈ S := fun s hs => by
      by_contra hsf
      exact hBF hsf hs
    exact htf (ht f hfS)
  · rintro ⟨S, rfl⟩
    rw [← isOpen_compl_iff]
    have hcompl : ({t : Torus k r | ∀ f ∈ S, evalTorus t f = 0})ᶜ =
        ⋃ f ∈ S, {t : Torus k r | evalTorus t f ≠ 0} := by
      ext t; simp
    rw [hcompl]
    exact isOpen_biUnion fun f _ =>
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩

lemma continuous_mul_left_zariski {k : Type} [Field k] {r : ℕ} (z : Torus k r) :
    @Continuous (Torus k r) (Torus k r) (zariskiTopology k r) (zariskiTopology k r)
      (fun t => z * t) := by
  let _ : TopologicalSpace (Torus k r) := zariskiTopology k r
  rw [continuous_generateFrom_iff]
  rintro U ⟨f, rfl⟩
  have hpre : (fun t : Torus k r => z * t) ⁻¹' {t | evalTorus t f ≠ 0} =
      {t | evalTorus t (shiftLaurent z f) ≠ 0} := by
    ext t; simp [evalTorus_shiftLaurent]
  rw [hpre]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨shiftLaurent z f, rfl⟩

lemma mvPoly_eq_zero_of_eval_units {k : Type} [Field k] [Infinite k] :
    ∀ (d : ℕ) (p : MvPolynomial (Fin d) k),
      (∀ u : Fin d → kˣ, MvPolynomial.eval (fun i => (u i : k)) p = 0) → p = 0
  | 0, p, hp => by
    have h0 := hp (fun i => i.elim0)
    have heq : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
      ext s
      rw [Subsingleton.elim s 0, MvPolynomial.coeff_C]
      simp
    rw [heq, MvPolynomial.eval_C] at h0
    rw [heq, h0, map_zero]
  | d + 1, p, hp => by
    let q : Polynomial (MvPolynomial (Fin d) k) := MvPolynomial.finSuccEquiv k d p
    have hq_zero : q = 0 := by
      apply Polynomial.ext
      intro m
      rw [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_units d (q.coeff m)
      intro u
      let rPoly : Polynomial k := q.map (MvPolynomial.eval (fun i => (u i : k)))
      have hr_zero : rPoly = 0 := by
        by_contra hr_ne
        have hfin : (rPoly.roots.toFinset : Set k).Finite := Finset.finite_toSet _
        have hunits_inf : ({x : k | x ≠ 0} : Set k).Infinite := by
          convert Set.infinite_univ.sdiff (Set.finite_singleton (0 : k)) using 1
          ext x; simp
        obtain ⟨a, ha0, ha_not_root⟩ :=
          (hunits_inf.sdiff hfin).nonempty
        have ha_unit : IsUnit a := isUnit_iff_ne_zero.mpr ha0
        let u' : Fin (d + 1) → kˣ := Fin.cons ha_unit.unit u
        have hev : rPoly.eval a = 0 := by
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun i => (u i : k)) (y := a) p
          have h2 : Fin.cons a (fun i => (u i : k)) = fun i => (u' i : k) := by
            ext i; refine Fin.cases rfl (fun j => rfl) i
          rw [h2] at h1
          have h3 : rPoly.eval a = Polynomial.eval a (Polynomial.map
              (MvPolynomial.eval (fun i => (u i : k))) (MvPolynomial.finSuccEquiv k d p)) := rfl
          rw [h3, ← h1]
          exact hp u'
        exact ha_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr hev))
      have hcm := congr_arg (fun f : Polynomial k => f.coeff m) hr_zero
      simpa [rPoly, Polynomial.coeff_map] using hcm
    exact (MvPolynomial.finSuccEquiv k d).injective (by simpa [q] using hq_zero)

lemma exists_laurent_shift_mvPoly {k : Type} [Field k] {d : ℕ}
    (f : AddMonoidAlgebra k (Fin d → ℤ)) :
    ∃ (m : Fin d → ℤ) (p : MvPolynomial (Fin d) k),
      ∀ u : Torus k d, MvPolynomial.eval (fun i => (u i : k)) p =
        (evalChar u m : k) * evalTorus u f := by
  let m : Fin d → ℤ := fun i =>
    ((f.coeff.support.image (fun α => (-α i).toNat)).sup id : ℕ)
  have hm_ge : ∀ α ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ α i + m i := by
    intro α hα i
    have hle : (-α i).toNat ≤ (f.coeff.support.image (fun β => (-β i).toNat)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hα)
    have hleZ : ((-α i).toNat : ℤ) ≤ m i := Int.ofNat_le.mpr hle
    have h1 : -α i ≤ ((-α i).toNat : ℤ) := Int.self_le_toNat (-α i)
    linarith
  let p : MvPolynomial (Fin d) k :=
    f.coeff.sum fun α c =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (α i + m i).toNat)) c
  refine ⟨m, p, fun u => ?_⟩
  simp only [p, evalTorus, Finsupp.sum, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hprod : (Finsupp.equivFunOnFinite.symm (fun i => (α i + m i).toNat)).prod
      (fun i e => (u i : k) ^ e) = (evalChar u m : k) * (evalChar u α : k) := by
    simp only [Finsupp.prod, evalChar, ← Units.coeHom_apply, map_prod, ← Finset.prod_mul_distrib]
    have hsub : (Finsupp.equivFunOnFinite.symm (fun i => (α i + m i).toNat)).support ⊆
        Finset.univ := Finset.subset_univ _
    rw [Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Units.coeHom_apply]
      change ((u i : k) ^ (α i + m i).toNat) = ((u i ^ m i : kˣ) : k) * ((u i ^ α i : kˣ) : k)
      conv_rhs =>
        rw [← Units.val_mul, ← zpow_add, add_comm (m i) (α i),
          ← Int.toNat_of_nonneg (hm_ge α hα i), zpow_natCast, Units.val_pow_eq_pow_val]
    · intro i _ hi
      simp only [Finsupp.mem_support_iff, not_not] at hi
      change (u i : k) ^ ((Finsupp.equivFunOnFinite.symm (fun j => (α j + m j).toNat)) i) = 1
      rw [hi, pow_zero]
  rw [hprod]
  ring

lemma laurent_mul_eq_zero_of_eval {k : Type} [Field k] [Infinite k] {d : ℕ}
    (f g : AddMonoidAlgebra k (Fin d → ℤ))
    (h : ∀ u : Torus k d, evalTorus u f = 0 ∨ evalTorus u g = 0) :
    (∀ u : Torus k d, evalTorus u f = 0) ∨ (∀ u : Torus k d, evalTorus u g = 0) := by
  obtain ⟨m₁, p₁, hp₁⟩ := exists_laurent_shift_mvPoly f
  obtain ⟨m₂, p₂, hp₂⟩ := exists_laurent_shift_mvPoly g
  have hprod : p₁ * p₂ = 0 := by
    apply mvPoly_eq_zero_of_eval_units d (p₁ * p₂)
    intro u
    rw [map_mul, hp₁ u, hp₂ u]
    rcases h u with hf | hg
    · rw [hf, mul_zero, zero_mul]
    · rw [hg, mul_zero, mul_zero]
  rcases mul_eq_zero.mp hprod with hp10 | hp20
  · left; intro u
    have h1 := hp₁ u
    rw [hp10, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Units.ne_zero _)
  · right; intro u
    have h2 := hp₂ u
    rw [hp20, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (Units.ne_zero _)

lemma zariski_connected_torus (k : Type) [Field k] [IsAlgClosed k] (d : ℕ) :
    @ConnectedSpace (Torus k d) (zariskiTopology k d) := by
  have : Infinite k := isAlgClosed_infinite k
  let _ : TopologicalSpace (Torus k d) := zariskiTopology k d
  have hirr : IrreducibleSpace (Torus k d) := by
    refine { isPreirreducible_univ := ?_, toNonempty := ⟨1⟩ }
    intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hcov : U₁ᶜ ∪ U₂ᶜ = Set.univ := by
      ext t
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      have : t ∈ Set.univ ∩ (U₁ ∩ U₂) := ⟨trivial, hnot.1, hnot.2⟩
      rw [hdisj] at this
      exact this
    obtain ⟨S₁, hS₁⟩ := (isClosed_zariski_iff U₁ᶜ).mp hU₁.isClosed_compl
    obtain ⟨S₂, hS₂⟩ := (isClosed_zariski_iff U₂ᶜ).mp hU₂.isClosed_compl
    obtain ⟨t₁, _, ht₁⟩ := hne₁
    obtain ⟨t₂, _, ht₂⟩ := hne₂
    have ht₁' : t₁ ∉ U₁ᶜ := fun h => h ht₁
    have ht₂' : t₂ ∉ U₂ᶜ := fun h => h ht₂
    rw [hS₁] at ht₁'; rw [hS₂] at ht₂'
    simp only [Set.mem_ofPred_eq, not_forall] at ht₁' ht₂'
    rcases ht₁' with ⟨f₁, hf₁S, hf₁t⟩
    rcases ht₂' with ⟨f₂, hf₂S, hf₂t⟩
    have hor : ∀ u : Torus k d, evalTorus u f₁ = 0 ∨ evalTorus u f₂ = 0 := by
      intro u
      have hu : u ∈ U₁ᶜ ∪ U₂ᶜ := by rw [hcov]; trivial
      rcases hu with hu₁ | hu₂
      · left; rw [hS₁] at hu₁; exact hu₁ f₁ hf₁S
      · right; rw [hS₂] at hu₂; exact hu₂ f₂ hf₂S
    rcases laurent_mul_eq_zero_of_eval f₁ f₂ hor with h1 | h2
    · exact hf₁t (h1 t₁)
    · exact hf₂t (h2 t₂)
  exact inferInstance

/-- The diagonalizable closed subgroup `V(L) = {t ∈ T(k) | ∀ α ∈ L, α(t) = 1}`. -/
def torusSubgroup (k : Type) [Field k] {r : ℕ} (L : AddSubgroup (Fin r → ℤ)) :
    Subgroup (Torus k r) where
  carrier := {t | ∀ α ∈ L, evalChar t α = 1}
  mul_mem' := fun ht₁ ht₂ α hα => by rw [evalChar_mul_torus, ht₁ α hα, ht₂ α hα, mul_one]
  one_mem' := fun α _ => evalChar_one_torus α
  inv_mem' := fun ht α hα => by rw [evalChar_inv_torus, ht α hα, inv_one]

lemma isClosed_torusSubgroup (k : Type) [Field k] {r : ℕ} (L : AddSubgroup (Fin r → ℤ)) :
    @IsClosed (Torus k r) (zariskiTopology k r) (torusSubgroup k L : Set (Torus k r)) := by
  rw [isClosed_zariski_iff]
  refine ⟨{f | ∃ α ∈ L, f = AddMonoidAlgebra.single α (1 : k) - 1}, ?_⟩
  ext t
  simp only [SetLike.mem_coe, torusSubgroup, Subgroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · rintro ht _ ⟨α, hα, rfl⟩
    rw [sub_eq_add_neg, evalTorus_add, evalTorus_single, one_mul, ht α hα, Units.val_one]
    have hneg : evalTorus t (-1 : AddMonoidAlgebra k (Fin r → ℤ)) = -1 := by
      rw [evalTorus_eq_algHom, map_neg, map_one]
    rw [hneg, add_neg_cancel]
  · intro ht α hα
    have h := ht (AddMonoidAlgebra.single α (1 : k) - 1) ⟨α, hα, rfl⟩
    rw [sub_eq_add_neg, evalTorus_add, evalTorus_single, one_mul] at h
    have hneg : evalTorus t (-1 : AddMonoidAlgebra k (Fin r → ℤ)) = -1 := by
      rw [evalTorus_eq_algHom, map_neg, map_one]
    rw [hneg] at h
    exact Units.ext (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h))

/-- Pullback of a Laurent polynomial along an additive homomorphism `π : ℤ^r →+ ℤ^d`. -/
noncomputable def mapLaurent {k : Type} [Field k] {r d : ℕ} (π : (Fin r → ℤ) →+ (Fin d → ℤ)) :
    AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] AddMonoidAlgebra k (Fin d → ℤ) :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k (Fin d → ℤ)) (Fin r → ℤ)
    { toFun := fun α => AddMonoidAlgebra.single (π (Multiplicative.toAdd α)) (1 : k)
      map_one' := by
        change AddMonoidAlgebra.single (π 0) (1 : k) = 1
        rw [map_zero]; rfl
      map_mul' := fun α β => by
        change AddMonoidAlgebra.single (π (Multiplicative.toAdd α + Multiplicative.toAdd β)) 1 =
          AddMonoidAlgebra.single (π (Multiplicative.toAdd α)) (1 : k) *
          AddMonoidAlgebra.single (π (Multiplicative.toAdd β)) (1 : k)
        rw [map_add, AddMonoidAlgebra.single_mul_single, one_mul] }

lemma torusSubgroup_sat_isConnected (k : Type) [Field k] [IsAlgClosed k] {r : ℕ}
    (L : AddSubgroup (Fin r → ℤ)) :
    @IsConnected (Torus k r) (zariskiTopology k r)
      (torusSubgroup k (satSubmodule L.toIntSubmodule).toAddSubgroup : Set (Torus k r)) := by
  let S : Submodule ℤ (Fin r → ℤ) := satSubmodule L.toIntSubmodule
  have : Module.Free ℤ ((Fin r → ℤ) ⧸ S) := free_quot_satSubmodule L.toIntSubmodule
  let d : ℕ := Module.finrank ℤ ((Fin r → ℤ) ⧸ S)
  let e : ((Fin r → ℤ) ⧸ S) ≃ₗ[ℤ] (Fin d → ℤ) := freeEquivFin
  let π : (Fin r → ℤ) →+ (Fin d → ℤ) := (e.toLinearMap.comp S.mkQ).toAddMonoidHom
  let ψ : Torus k d → Torus k r := fun u i => evalChar u (π (Pi.single i (1 : ℤ)))
  have hψ_eval : ∀ (u : Torus k d) (α : Fin r → ℤ), evalChar (ψ u) α = evalChar u (π α) := by
    intro u α
    calc evalChar (ψ u) α
        = ∏ i : Fin r, (evalChar u (π (Pi.single i (1 : ℤ)))) ^ (α i) := rfl
      _ = ∏ i : Fin r, evalChar u (α i • π (Pi.single i (1 : ℤ))) :=
          Finset.prod_congr rfl fun i _ => (evalChar_zsmul u (α i) _).symm
      _ = evalChar u (∑ i : Fin r, α i • π (Pi.single i (1 : ℤ))) :=
          (evalChar_sum Finset.univ u _).symm
      _ = evalChar u (π (∑ i : Fin r, α i • Pi.single i (1 : ℤ))) := by
          congr 1
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => (map_zsmul π (α i) _).symm
      _ = evalChar u (π α) := by rw [← vec_eq_sum_single α]
  have hψ_range : Set.range ψ = (torusSubgroup k S.toAddSubgroup : Set (Torus k r)) := by
    ext t
    constructor
    · rintro ⟨u, rfl⟩ α hα
      rw [hψ_eval]
      have hπ0 : π α = 0 := by
        change e (S.mkQ α) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hα, map_zero]
      rw [hπ0, evalChar_zero]
    · intro ht
      let xLift : Fin d → (Fin r → ℤ) := fun j => Quotient.out (e.symm (Pi.single j (1 : ℤ)))
      have hxLift : ∀ j : Fin d, π (xLift j) = Pi.single j (1 : ℤ) := fun j => by
        change e (S.mkQ (Quotient.out (e.symm (Pi.single j (1 : ℤ))))) = Pi.single j (1 : ℤ)
        rw [show S.mkQ (Quotient.out (e.symm (Pi.single j (1 : ℤ)))) = e.symm (Pi.single j 1)
          from Quotient.out_eq _, e.apply_symm_apply]
      let u : Torus k d := fun j => evalChar t (xLift j)
      refine ⟨u, ?_⟩
      funext i
      have hdiff : Pi.single i (1 : ℤ) -
          ∑ j : Fin d, (π (Pi.single i (1 : ℤ)) j) • xLift j ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero S]
        apply e.injective
        rw [map_zero]
        change π (Pi.single i (1 : ℤ) - ∑ j : Fin d, (π (Pi.single i (1 : ℤ)) j) • xLift j) = 0
        rw [map_sub, map_sum]
        have hsum : ∑ j : Fin d, π ((π (Pi.single i (1 : ℤ)) j) • xLift j) =
            π (Pi.single i (1 : ℤ)) := by
          conv_rhs => rw [vec_eq_sum_single (π (Pi.single i (1 : ℤ)))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, hxLift j]
        rw [hsum, sub_self]
      have h1 : evalChar t (Pi.single i (1 : ℤ) -
          ∑ j : Fin d, (π (Pi.single i (1 : ℤ)) j) • xLift j) = 1 := ht _ hdiff
      rw [evalChar_sub, evalChar_single, evalChar_sum] at h1
      have h2 : t i = ∏ j : Fin d, evalChar t ((π (Pi.single i (1 : ℤ)) j) • xLift j) :=
        mul_inv_eq_one.mp h1
      rw [h2]
      change ∏ j : Fin d, (u j) ^ (π (Pi.single i (1 : ℤ)) j) = _
      refine Finset.prod_congr rfl fun j _ => (evalChar_zsmul t _ _).symm
  have hψ_cont :
      @Continuous (Torus k d) (Torus k r) (zariskiTopology k d) (zariskiTopology k r) ψ := by
    let _ : TopologicalSpace (Torus k d) := zariskiTopology k d
    let _ : TopologicalSpace (Torus k r) := zariskiTopology k r
    rw [continuous_generateFrom_iff]
    rintro U ⟨f, rfl⟩
    have hcomp : ∀ u : Torus k d, evalTorus (ψ u) f = evalTorus u (mapLaurent π f) := by
      intro u
      rw [evalTorus_eq_algHom, evalTorus_eq_algHom]
      have h : (evalTorusAlgHom u).comp (mapLaurent π) = evalTorusAlgHom (ψ u) := by
        apply AddMonoidAlgebra.algHom_ext
        · intro α
          simp only [AlgHom.comp_apply, mapLaurent, AddMonoidAlgebra.lift_single, one_smul]
          change evalTorus u (AddMonoidAlgebra.single (π α) 1) =
            evalTorus (ψ u) (AddMonoidAlgebra.single α 1)
          rw [evalTorus_single, evalTorus_single, one_mul, one_mul, hψ_eval]
        · apply AlgHom.ext; intro c
          change (((evalTorusAlgHom u).comp (mapLaurent π)).comp AddMonoidAlgebra.singleZeroAlgHom)
              (algebraMap k k c) =
            ((evalTorusAlgHom (ψ u)).comp AddMonoidAlgebra.singleZeroAlgHom) (algebraMap k k c)
          rw [AlgHom.commutes, AlgHom.commutes]
      exact (congr_arg (fun φ => φ f) h).symm
    have hpre : ψ ⁻¹' {t | evalTorus t f ≠ 0} = {u | evalTorus u (mapLaurent π f) ≠ 0} := by
      ext u; simp [hcomp]
    rw [hpre]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨mapLaurent π f, rfl⟩
  let _ : TopologicalSpace (Torus k d) := zariskiTopology k d
  let _ : TopologicalSpace (Torus k r) := zariskiTopology k r
  have : ConnectedSpace (Torus k d) := zariski_connected_torus k d
  rw [← hψ_range]
  exact isConnected_range hψ_cont

/-- For any finite abelian group `B` and field `k`, `|Hom(B, kˣ)| ≤ |B|`. -/
lemma card_addHom_units_le.{u} (k : Type) [Field k] :
    ∀ (n : ℕ) (B : Type u) [AddCommGroup B] [Finite B],
      Nat.card B = n → Nat.card (B →+ Additive kˣ) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ hcard
    by_cases h1 : n ≤ 1
    · have hsub : Subsingleton B := by
        let _ : Fintype B := Fintype.ofFinite B
        rw [Nat.card_eq_fintype_card] at hcard
        exact Fintype.card_le_one_iff_subsingleton.mp (hcard.le.trans h1)
      have hsubHom : Subsingleton (B →+ Additive kˣ) :=
        ⟨fun f g => DFunLike.ext _ _ fun b => by rw [Subsingleton.elim b 0, map_zero, map_zero]⟩
      have hpos : 0 < n := by
        rw [← hcard]; exact Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩
      have hle : Nat.card (B →+ Additive kˣ) ≤ 1 := by
        let _ : Fintype (B →+ Additive kˣ) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr hsubHom
      omega
    · have hnot_sub : ¬ Subsingleton B := fun hsub => by
        let _ : Fintype B := Fintype.ofFinite B
        rw [Nat.card_eq_fintype_card] at hcard
        exact h1 (hcard ▸ Fintype.card_le_one_iff_subsingleton.mpr hsub)
      have hex_ne : ∃ b : B, b ≠ 0 := by
        by_contra hall; push Not at hall
        exact hnot_sub ⟨fun x y => by rw [hall x, hall y]⟩
      rcases hex_ne with ⟨b, hb⟩
      let H : AddSubgroup B := AddSubgroup.zmultiples b
      have hH_card : Nat.card H = addOrderOf b := Nat.card_zmultiples b
      have hord_pos : 0 < addOrderOf b :=
        addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite b)
      have hord_gt1 : 1 < addOrderOf b := by
        have hne1 : addOrderOf b ≠ 1 := fun h => by
          apply hb; rw [← one_nsmul b, ← h, addOrderOf_nsmul_eq_zero]
        omega
      let Q := B ⧸ H
      have hmul : Nat.card B = Nat.card Q * Nat.card H :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      have hQ_lt : Nat.card Q < n := by
        rw [← hcard, hmul, hH_card]
        have hQ_pos : 0 < Nat.card Q := Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩
        nlinarith
      have hQ_bound : Nat.card (Q →+ Additive kˣ) ≤ Nat.card Q :=
        ih (Nat.card Q) hQ_lt Q rfl
      -- Bound |Hom(H, kˣ)| ≤ addOrderOf b using roots of X^(addOrderOf b) - 1 in k!
      let p : Polynomial k := Polynomial.X ^ (addOrderOf b) - 1
      have hp_ne : p ≠ 0 := by
        intro hp0
        have hc := congr_arg (fun f : Polynomial k => f.coeff (addOrderOf b)) hp0
        simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
          Polynomial.coeff_one, if_neg hord_pos.ne', sub_zero, Polynomial.coeff_zero] at hc
        exact one_ne_zero hc
      let ev : (H →+ Additive kˣ) → {x : k // x ∈ p.roots.toFinset} := fun φ =>
        ⟨((Additive.toMul (φ ⟨b, AddSubgroup.mem_zmultiples b⟩) : kˣ) : k), by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
          simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one]
          have hpow : (Additive.toMul (φ ⟨b, AddSubgroup.mem_zmultiples b⟩) : kˣ) ^
              (addOrderOf b) = 1 := by
            have h1 : (addOrderOf b) • (⟨b, AddSubgroup.mem_zmultiples b⟩ : H) = 0 := by
              apply Subtype.ext; exact addOrderOf_nsmul_eq_zero b
            have h2 := congr_arg φ h1
            rw [map_nsmul, map_zero] at h2
            exact h2
          rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one, sub_self]⟩
      have hev_inj : Function.Injective ev := by
        intro φ₁ φ₂ h
        have hb_eq :
            φ₁ ⟨b, AddSubgroup.mem_zmultiples b⟩ = φ₂ ⟨b, AddSubgroup.mem_zmultiples b⟩ := by
          have hv : ((Additive.toMul (φ₁ ⟨b, AddSubgroup.mem_zmultiples b⟩) : kˣ) : k) =
              ((Additive.toMul (φ₂ ⟨b, AddSubgroup.mem_zmultiples b⟩) : kˣ) : k) :=
            congr_arg Subtype.val h
          exact Additive.toMul.injective (Units.ext hv)
        refine DFunLike.ext _ _ fun ⟨x, hx⟩ => ?_
        rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨m, rfl⟩
        have hx_eq : (⟨m • b, hx⟩ : H) = m • ⟨b, AddSubgroup.mem_zmultiples b⟩ := by
          apply Subtype.ext; rfl
        rw [hx_eq, map_zsmul, map_zsmul, hb_eq]
      have hfin_Hhom : Finite (H →+ Additive kˣ) := Finite.of_injective ev hev_inj
      have hH_hom_bound : Nat.card (H →+ Additive kˣ) ≤ addOrderOf b := by
        calc Nat.card (H →+ Additive kˣ)
            ≤ Nat.card {x : k // x ∈ p.roots.toFinset} := Nat.card_le_card_of_injective ev hev_inj
          _ = p.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
          _ ≤ p.natDegree := Polynomial.card_roots' p
          _ ≤ addOrderOf b := by
              dsimp [p]
              calc (Polynomial.X ^ addOrderOf b - (1 : Polynomial k)).natDegree
                  ≤ max (Polynomial.X ^ addOrderOf b : Polynomial k).natDegree
                      (1 : Polynomial k).natDegree := Polynomial.natDegree_sub_le _ _
                _ = addOrderOf b := by simp
      -- Restriction homomorphism res : Hom(B, kˣ) →+ Hom(H, kˣ) has ker ≃ Hom(Q, kˣ)
      let res : (B →+ Additive kˣ) →+ (H →+ Additive kˣ) :=
        { toFun := fun φ => φ.comp H.subtype
          map_zero' := DFunLike.ext _ _ fun _ => rfl
          map_add' := fun _ _ => DFunLike.ext _ _ fun _ => rfl }
      have hker_equiv : res.ker ≃ (Q →+ Additive kˣ) :=
        { toFun := fun φ => QuotientAddGroup.lift H φ.1 (fun x hx => by
            have := congr_arg (fun f : H →+ Additive kˣ => f ⟨x, hx⟩) φ.2
            exact this)
          invFun := fun ψ => ⟨ψ.comp (QuotientAddGroup.mk' H),
            DFunLike.ext _ _ fun ⟨x, hx⟩ => by
              change ψ (QuotientAddGroup.mk x) = 0
              rw [(QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]⟩
          left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (DFunLike.ext _ _ fun _ => rfl)
          right_inv := fun ψ => DFunLike.ext _ _ fun q => by
            induction q using QuotientAddGroup.induction_on with
            | H x => rfl }
      have hfin_ker : Finite res.ker := by
        have hfinQ : Finite (Q →+ Additive kˣ) := by
          let _ : Fintype Q := Fintype.ofFinite Q
          let mQ := Fintype.card Q
          have hmQ_pos : 0 < mQ := Fintype.card_pos_iff.mpr ⟨0⟩
          let pQ : Polynomial k := Polynomial.X ^ mQ - 1
          have hpQ_ne : pQ ≠ 0 := by
            intro hp0
            have hc := congr_arg (fun f : Polynomial k => f.coeff mQ) hp0
            simp only [pQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
              Polynomial.coeff_one, if_neg hmQ_pos.ne', sub_zero, Polynomial.coeff_zero] at hc
            exact one_ne_zero hc
          let evQ : (Q →+ Additive kˣ) → (Q → {x : k // x ∈ pQ.roots.toFinset}) :=
            fun ψ q => ⟨((Additive.toMul (ψ q) : kˣ) : k), by
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hpQ_ne, Polynomial.IsRoot.def]
              simp only [pQ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_one]
              have h1 : mQ • q = 0 := by
                rcases addOrderOf_dvd_card (x := q) with ⟨c, hc⟩
                change Fintype.card Q • q = 0
                rw [hc, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
              have h2 := congr_arg ψ h1
              rw [map_nsmul, map_zero] at h2
              rw [← Units.val_pow_eq_pow_val, show (Additive.toMul (ψ q) : kˣ) ^ mQ = 1
                from h2, Units.val_one, sub_self]⟩
          exact Finite.of_injective evQ fun ψ₁ ψ₂ h => DFunLike.ext _ _ fun q =>
            Additive.toMul.injective (Units.ext (congr_arg Subtype.val (congr_fun h q)))
        exact Finite.of_equiv _ hker_equiv.symm
      have hfin_Bhom : Finite (B →+ Additive kˣ) := by
        have hfin_quot : Finite ((B →+ Additive kˣ) ⧸ res.ker) :=
          Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange res).toEquiv.symm
        let eSplit : (B →+ Additive kˣ) ≃ ((B →+ Additive kˣ) ⧸ res.ker) × res.ker :=
          { toFun := fun φ => (QuotientAddGroup.mk φ,
              ⟨φ - Quotient.out (QuotientAddGroup.mk φ : (B →+ Additive kˣ) ⧸ res.ker), by
                rw [← QuotientAddGroup.eq_zero_iff]
                have hout : (QuotientAddGroup.mk
                    (Quotient.out (QuotientAddGroup.mk φ : (B →+ Additive kˣ) ⧸ res.ker)) :
                    (B →+ Additive kˣ) ⧸ res.ker) = QuotientAddGroup.mk φ := Quotient.out_eq _
                change (QuotientAddGroup.mk φ : (B →+ Additive kˣ) ⧸ res.ker) -
                  QuotientAddGroup.mk
                    (Quotient.out (QuotientAddGroup.mk φ : (B →+ Additive kˣ) ⧸ res.ker)) = 0
                rw [hout, sub_self]⟩)
            invFun := fun p => p.2.1 + Quotient.out p.1
            left_inv := fun φ => DFunLike.ext _ _ fun b => by
              change φ b - (Quotient.out (QuotientAddGroup.mk φ : (B →+ Additive kˣ) ⧸ res.ker)) b +
                (Quotient.out (QuotientAddGroup.mk φ : (B →+ Additive kˣ) ⧸ res.ker)) b = φ b
              exact sub_add_cancel _ _
            right_inv := fun ⟨q, ⟨x, hx⟩⟩ => by
              have hmk : (QuotientAddGroup.mk (x + Quotient.out q) :
                  (B →+ Additive kˣ) ⧸ res.ker) = q := by
                have hout : (QuotientAddGroup.mk (Quotient.out q) :
                    (B →+ Additive kˣ) ⧸ res.ker) = q := Quotient.out_eq q
                change (QuotientAddGroup.mk x : (B →+ Additive kˣ) ⧸ res.ker) +
                  QuotientAddGroup.mk (Quotient.out q) = q
                rw [(QuotientAddGroup.eq_zero_iff x).mpr hx, zero_add, hout]
              apply Prod.ext
              · exact hmk
              · apply Subtype.ext
                refine DFunLike.ext _ _ fun b => ?_
                change x b + (Quotient.out q) b -
                  (Quotient.out (QuotientAddGroup.mk (x + Quotient.out q) :
                    (B →+ Additive kˣ) ⧸ res.ker)) b = x b
                rw [hmk]
                exact add_sub_cancel_right _ _ }
        exact Finite.of_equiv _ eSplit.symm
      have hcard_Bhom : Nat.card (B →+ Additive kˣ) =
          Nat.card ((B →+ Additive kˣ) ⧸ res.ker) * Nat.card res.ker :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup res.ker
      have hquot_le : Nat.card ((B →+ Additive kˣ) ⧸ res.ker) ≤ addOrderOf b := by
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange res).toEquiv]
        exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hH_hom_bound
      have hker_le : Nat.card res.ker ≤ Nat.card Q := by
        rw [Nat.card_congr hker_equiv]; exact hQ_bound
      calc Nat.card (B →+ Additive kˣ)
          = Nat.card ((B →+ Additive kˣ) ⧸ res.ker) * Nat.card res.ker := hcard_Bhom
        _ ≤ addOrderOf b * Nat.card Q := Nat.mul_le_mul hquot_le hker_le
        _ = Nat.card Q * Nat.card H := by rw [mul_comm, hH_card]
        _ = n := hmul.symm.trans hcard

/-- Exact component group characterization of `V(L) ⊆ Torus k r` in the Zariski topology:
`V(sat L)` is the Zariski identity component `V(L)°`, `ConnectedComponents V(L) ≃ V(L) ⧸ V(sat L)`,
and `|ConnectedComponents V(L)| ≤ |Tors(ℤ^r ⧸ L)|`. -/
lemma torusSubgroup_component_group (k : Type) [Field k] [IsAlgClosed k] {r : ℕ}
    (L : AddSubgroup (Fin r → ℤ)) :
    let V := torusSubgroup k L
    let S := (satSubmodule L.toIntSubmodule).toAddSubgroup
    let V0 : Subgroup V := (torusSubgroup k S).subgroupOf V
    let topV : TopologicalSpace V := TopologicalSpace.induced Subtype.val (zariskiTopology k r)
    V0.carrier = @connectedComponent V topV 1 ∧
      Nonempty (@ConnectedComponents V topV ≃ V ⧸ V0) ∧
      Nat.card (@ConnectedComponents V topV) ≤
        Nat.card {q : (Fin r → ℤ) ⧸ L | ∃ n : ℕ, 0 < n ∧ n • q = 0} := by
  intro V S V0 topV
  let _ : TopologicalSpace (Torus k r) := zariskiTopology k r
  let _ : TopologicalSpace V := topV
  -- Step 1: V ⧸ V0 injects into Hom(Tors(ℤ^r ⧸ L), Additive kˣ), hence has card ≤ |Tors|.
  let TorsL : AddSubgroup ((Fin r → ℤ) ⧸ L) :=
    { carrier := {q | ∃ n : ℕ, 0 < n ∧ n • q = 0}
      add_mem' := by
        rintro a b ⟨n, hn, hna⟩ ⟨m, hm, hmb⟩
        refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
        rw [nsmul_add, mul_nsmul, hna, nsmul_zero, zero_add, mul_comm n m, mul_nsmul, hmb,
          nsmul_zero]
      zero_mem' := ⟨1, Nat.one_pos, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, hna⟩
        refine ⟨n, hn, ?_⟩
        have h : n • (-a + a) = n • (0 : (Fin r → ℤ) ⧸ L) := by rw [neg_add_cancel]
        rw [nsmul_add, hna, add_zero, nsmul_zero] at h
        exact h }
  have : Finite TorsL := finite_torsion_quot L
  -- Map V →* (TorsL →+ Additive kˣ)
  let toHom (t : V) : TorsL →+ Additive kˣ :=
    (QuotientAddGroup.lift L
      { toFun := fun α => Additive.ofMul (evalChar t.1 α)
        map_zero' := by simp [evalChar_zero]
        map_add' := fun α β => by
          change Additive.ofMul (evalChar t.1 (α + β)) =
            Additive.ofMul (evalChar t.1 α * evalChar t.1 β)
          rw [evalChar_add] }
      (fun α hα => by
        change Additive.ofMul (evalChar t.1 α) = Additive.ofMul 1
        rw [t.2 α hα])).comp TorsL.subtype
  have htoHom_ker : ∀ t : V, toHom t = 0 ↔ t ∈ V0 := by
    intro t
    constructor
    · intro h0 α hα
      rcases hα with ⟨n, hn, hna⟩
      have hmem : (QuotientAddGroup.mk α : (Fin r → ℤ) ⧸ L) ∈ TorsL := by
        refine ⟨n, hn, ?_⟩
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        have : (n : ℤ) • α ∈ L := hna
        rwa [natCast_zsmul] at this
      have h := congr_arg (fun f : TorsL →+ Additive kˣ => f ⟨QuotientAddGroup.mk α, hmem⟩) h0
      exact Additive.ofMul.injective h
    · intro ht
      refine DFunLike.ext _ _ fun ⟨q, n, hn, hnq⟩ => ?_
      induction q using QuotientAddGroup.induction_on with
      | H α =>
        have hαS : α ∈ S := by
          refine ⟨n, hn, ?_⟩
          change (n : ℤ) • α ∈ L
          rw [natCast_zsmul, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hnq
        change Additive.ofMul (evalChar t.1 α) = Additive.ofMul 1
        rw [show evalChar t.1 α = 1 from ht α hαS]
  have htoHom_mul : ∀ t₁ t₂ : V, toHom (t₁ * t₂) = toHom t₁ + toHom t₂ := by
    intro t₁ t₂
    refine DFunLike.ext _ _ fun ⟨q, hq⟩ => ?_
    induction q using QuotientAddGroup.induction_on with
    | H α =>
      change Additive.ofMul (evalChar (t₁.1 * t₂.1) α) =
        Additive.ofMul (evalChar t₁.1 α * evalChar t₂.1 α)
      rw [evalChar_mul_torus]
  -- Induced injection V ⧸ V0 ↪ (TorsL →+ Additive kˣ)
  let qInj : (V ⧸ V0) → Multiplicative (TorsL →+ Additive kˣ) :=
    QuotientGroup.lift V0
      { toFun := fun t => Multiplicative.ofAdd (toHom t)
        map_one' := by
          change Multiplicative.ofAdd (toHom 1) = Multiplicative.ofAdd 0
          rw [(htoHom_ker 1).mpr V0.one_mem]
        map_mul' := fun t₁ t₂ => by
          change Multiplicative.ofAdd (toHom (t₁ * t₂)) =
            Multiplicative.ofAdd (toHom t₁ + toHom t₂)
          rw [htoHom_mul] }
      (fun t ht => by
        change Multiplicative.ofAdd (toHom t) = Multiplicative.ofAdd 0
        rw [(htoHom_ker t).mpr ht])
  have hqInj_inj : Function.Injective (fun q : V ⧸ V0 => Multiplicative.toAdd (qInj q)) := by
    intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on with
    | H t₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H t₂ =>
        rw [QuotientGroup.eq]
        rw [← htoHom_ker]
        have h1 : toHom t₁ = toHom t₂ := h
        have h2 : toHom (t₁⁻¹ * t₂) + toHom t₁ = toHom t₂ := by
          rw [← htoHom_mul, mul_comm (t₁⁻¹ * t₂), mul_inv_cancel_left]
        rw [h1] at h2
        exact add_right_cancel (h2.trans (zero_add (toHom t₂)).symm)
  have hHom_fin : Finite (TorsL →+ Additive kˣ) := by
    let _ : Fintype TorsL := Fintype.ofFinite TorsL
    let mT := Fintype.card TorsL
    have hmT_pos : 0 < mT := Fintype.card_pos_iff.mpr ⟨0⟩
    let pT : Polynomial k := Polynomial.X ^ mT - 1
    have hpT_ne : pT ≠ 0 := by
      intro hp0
      have hc := congr_arg (fun f : Polynomial k => f.coeff mT) hp0
      simp only [pT, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_one, if_neg hmT_pos.ne', sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    let evT : (TorsL →+ Additive kˣ) → (TorsL → {x : k // x ∈ pT.roots.toFinset}) :=
      fun ψ q => ⟨((Additive.toMul (ψ q) : kˣ) : k), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpT_ne, Polynomial.IsRoot.def]
        simp only [pT, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        have h1 : mT • q = 0 := by
          rcases addOrderOf_dvd_card (x := q) with ⟨c, hc⟩
          change Fintype.card TorsL • q = 0
          rw [hc, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
        have h2 := congr_arg ψ h1
        rw [map_nsmul, map_zero] at h2
        rw [← Units.val_pow_eq_pow_val, show (Additive.toMul (ψ q) : kˣ) ^ mT = 1
          from h2, Units.val_one, sub_self]⟩
    exact Finite.of_injective evT fun ψ₁ ψ₂ h => DFunLike.ext _ _ fun q =>
      Additive.toMul.injective (Units.ext (congr_arg Subtype.val (congr_fun h q)))
  have : Finite (V ⧸ V0) := Finite.of_injective _ hqInj_inj
  have hquot_le : Nat.card (V ⧸ V0) ≤ Nat.card TorsL :=
    (Nat.card_le_card_of_injective _ hqInj_inj).trans
      (card_addHom_units_le k (Nat.card TorsL) TorsL rfl)
  -- Step 2: V0 is connected in V (Subtype.val '' V0 = torusSubgroup k S is connected).
  have hV0_conn : IsConnected (V0 : Set V) := by
    have hconnT := torusSubgroup_sat_isConnected k L
    refine ⟨⟨1, V0.one_mem⟩, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro A B hA hB hsub hdisj
    rw [isClosed_induced_iff] at hA hB
    rcases hA with ⟨A', hA', rfl⟩
    rcases hB with ⟨B', hB', rfl⟩
    have hsub' : (torusSubgroup k S : Set (Torus k r)) ⊆ A' ∪ B' := by
      intro t ht
      have htL : t ∈ V := fun α hα => ht α (le_satSubmodule L.toIntSubmodule hα)
      exact hsub (show (⟨t, htL⟩ : V) ∈ (V0 : Set V) from ht)
    have hdisj' : (torusSubgroup k S : Set (Torus k r)) ∩ (A' ∩ B') = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht, htA, htB⟩
      have htL : t ∈ V := fun α hα => ht α (le_satSubmodule L.toIntSubmodule hα)
      have hmem : (⟨t, htL⟩ : V) ∈ (V0 : Set V) ∩ (Subtype.val ⁻¹' A' ∩ Subtype.val ⁻¹' B') :=
        ⟨ht, htA, htB⟩
      rw [hdisj] at hmem
      exact hmem
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconnT.isPreconnected)
        A' B' hA' hB' hsub' hdisj' with h1 | h2
    · left; intro ⟨t, htL⟩ ht; exact h1 ht
    · right; intro ⟨t, htL⟩ ht; exact h2 ht
  -- Step 3: Left multiplication on V is a homeomorphism, and every coset z • V0 is closed in V!
  have hmul_cont : ∀ z : V, Continuous (fun t : V => z * t) := fun z =>
    continuous_induced_rng.mpr ((continuous_mul_left_zariski z.1).comp continuous_induced_dom)
  have hV0_closed : IsClosed (V0 : Set V) := by
    have hcl := isClosed_torusSubgroup k S
    have hpre : (Subtype.val : V → Torus k r) ⁻¹' (torusSubgroup k S : Set (Torus k r)) =
        (V0 : Set V) := rfl
    rw [← hpre]
    exact hcl.preimage continuous_induced_dom
  have hcoset_closed : ∀ z : V, IsClosed ((fun t : V => z * t) '' (V0 : Set V)) := by
    intro z
    have hpre : (fun t : V => z⁻¹ * t) ⁻¹' (V0 : Set V) = (fun t : V => z * t) '' (V0 : Set V) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro h; exact ⟨z⁻¹ * t, h, mul_inv_cancel_left z t⟩
      · rintro ⟨s, hs, rfl⟩; simpa using hs
    rw [← hpre]
    exact hV0_closed.preimage (hmul_cont z⁻¹)
  have hV0_open : IsOpen (V0 : Set V) := by
    rw [← isClosed_compl_iff]
    let _ : Fintype (V ⧸ V0) := Fintype.ofFinite (V ⧸ V0)
    let Sfin : Finset (V ⧸ V0) := Finset.univ.filter (fun q : V ⧸ V0 => q ≠ 1)
    have hcompl : (V0 : Set V)ᶜ =
        ⋃ q ∈ (Sfin : Set (V ⧸ V0)), (fun t : V => Quotient.out q * t) '' (V0 : Set V) := by
      ext t
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_image,
        Sfin, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        have hqne : (QuotientGroup.mk t : V ⧸ V0) ≠ 1 := by
          intro h1; exact ht ((QuotientGroup.eq_one_iff t).mp h1)
        refine ⟨QuotientGroup.mk t, hqne, (Quotient.out (QuotientGroup.mk t : V ⧸ V0))⁻¹ * t, ?_,
          mul_inv_cancel_left _ _⟩
        have hmk : QuotientGroup.mk (Quotient.out (QuotientGroup.mk t : V ⧸ V0)) =
            (QuotientGroup.mk t : V ⧸ V0) := Quotient.out_eq _
        exact QuotientGroup.eq.mp hmk
      · rintro ⟨q, hqne, s, hs, rfl⟩ hmem
        apply hqne
        have hmk : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
        rw [← hmk, QuotientGroup.eq_one_iff]
        have h1 : Quotient.out q = (Quotient.out q * s) * s⁻¹ := by simp
        rw [h1]
        exact V0.mul_mem hmem (V0.inv_mem hs)
    rw [hcompl]
    exact (Finset.finite_toSet Sfin).isClosed_biUnion fun q _ => hcoset_closed (Quotient.out q)
  -- Step 4: connectedComponent 1 = V0 and connectedComponent z = z • V0!
  have hcc1 : V0.carrier = connectedComponent (1 : V) := by
    apply Set.Subset.antisymm
    · exact hV0_conn.isPreconnected.subset_connectedComponent V0.one_mem
    · exact IsClopen.connectedComponent_subset ⟨hV0_closed, hV0_open⟩ V0.one_mem
  have hcc_eq : ∀ z₁ z₂ : V, connectedComponent z₁ = connectedComponent z₂ ↔
      (QuotientGroup.mk z₁ : V ⧸ V0) = QuotientGroup.mk z₂ := by
    intro z₁ z₂
    have hccz : ∀ z : V, connectedComponent z = (fun t : V => z * t) '' (V0 : Set V) := by
      intro z
      have hconn_z : IsPreconnected ((fun t : V => z * t) '' (V0 : Set V)) :=
        hV0_conn.isPreconnected.image _ (hmul_cont z).continuousOn
      have hopen_z : IsOpen ((fun t : V => z * t) '' (V0 : Set V)) := by
        have hpre : (fun t : V => z⁻¹ * t) ⁻¹' (V0 : Set V) =
            (fun t : V => z * t) '' (V0 : Set V) := by
          ext t
          simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun h => ⟨z⁻¹ * t, h, mul_inv_cancel_left z t⟩,
            fun ⟨s, hs, hEq⟩ => by rw [← hEq]; simpa using hs⟩
        rw [← hpre]
        exact hV0_open.preimage (hmul_cont z⁻¹)
      have hmem_z : z ∈ (fun t : V => z * t) '' (V0 : Set V) := ⟨1, V0.one_mem, mul_one z⟩
      exact Set.Subset.antisymm
        (IsClopen.connectedComponent_subset ⟨hcoset_closed z, hopen_z⟩ hmem_z)
        (hconn_z.subset_connectedComponent hmem_z)
    rw [hccz z₁, hccz z₂]
    constructor
    · intro heq
      have hz₂ : z₂ ∈ (fun t : V => z₁ * t) '' (V0 : Set V) := by
        rw [heq]; exact ⟨1, V0.one_mem, mul_one z₂⟩
      rcases hz₂ with ⟨s, hs, hzs⟩
      rw [QuotientGroup.eq]
      have : z₁⁻¹ * z₂ = s := by rw [← hzs, inv_mul_cancel_left]
      rw [this]; exact hs
    · intro hq
      have hmem : z₁⁻¹ * z₂ ∈ V0 := QuotientGroup.eq.mp hq
      ext t
      simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(z₁⁻¹ * z₂)⁻¹ * s, V0.mul_mem (V0.inv_mem hmem) hs, by group⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(z₁⁻¹ * z₂) * s, V0.mul_mem hmem hs, by group⟩
  -- Equivalence ConnectedComponents V ≃ V ⧸ V0
  let eqCC : ConnectedComponents V ≃ V ⧸ V0 :=
    { toFun := Quotient.lift (fun z : V => (QuotientGroup.mk z : V ⧸ V0))
        (fun z₁ z₂ h => (hcc_eq z₁ z₂).mp h)
      invFun := fun q => Quotient.liftOn' q (fun z : V => ConnectedComponents.mk z)
        (fun z₁ z₂ h =>
          Quotient.sound ((hcc_eq z₁ z₂).mpr (QuotientGroup.eq.mpr
            (QuotientGroup.leftRel_apply.mp h))))
      left_inv := fun c => Quotient.inductionOn c fun _ => rfl
      right_inv := fun q => by
        induction q using QuotientGroup.induction_on with
        | H z => rfl }
  refine ⟨hcc1, ⟨eqCC⟩, ?_⟩
  rw [Nat.card_congr eqCC]
  exact hquot_le

/-! ### Section 6: Identification `centerInTorus hH t₀ = V(L)` and Bounds for `C_H(g)` -/

lemma centerInTorus_equiv_center {k : Type} [Field k] {r : ℕ} {H : Type} [Group H]
    (hH : ConnectedReductiveGroup k r H) (t₀ : Torus k r) :
    Nonempty (centerInTorus hH t₀ ≃* Subgroup.center (centralizerSubgroup hH t₀)) := by
  let G := centralizerSubgroup hH t₀
  have hT_le_G : ∀ t : Torus k r, hH.ιT t ∈ G := fun t => by
    change hH.ιT t ∈ Subgroup.centralizer {hH.ιT t₀}
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    rw [← map_mul, ← map_mul, mul_comm]
  let toZ : centerInTorus hH t₀ →* Subgroup.center G :=
    { toFun := fun t =>
        ⟨⟨hH.ιT t.1, hT_le_G t.1⟩, by
          rcases t.2 with ⟨z, hz, hzeq⟩
          have : z = ⟨hH.ιT t.1, hT_le_G t.1⟩ := Subtype.ext hzeq
          rwa [← this]⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one hH.ιT
      map_mul' := fun t₁ t₂ => by apply Subtype.ext; apply Subtype.ext; exact map_mul hH.ιT _ _ }
  have hbij : Function.Bijective toZ := by
    constructor
    · intro t₁ t₂ h
      apply Subtype.ext
      exact hH.ιT_injective (congr_arg (fun z : Subgroup.center G => z.1.1) h)
    · rintro ⟨⟨x, hxG⟩, hxZ⟩
      have hcommT : ∀ t : Torus k r, x * hH.ιT t = hH.ιT t * x := by
        intro t
        have h := Subgroup.mem_center_iff.mp hxZ ⟨hH.ιT t, hT_le_G t⟩
        exact (congr_arg Subtype.val h).symm
      obtain ⟨t, ht⟩ := hH.centralizer_torus x hcommT
      refine ⟨⟨t, ⟨⟨x, hxG⟩, hxZ, ht.symm⟩⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; exact ht
  exact ⟨MulEquiv.ofBijective toZ hbij⟩

def weylStabilizer {k : Type} [Field k] {r : ℕ} (R : RootDatum r) (t₀ : Torus k r) :
    Subgroup (Matrix.GeneralLinearGroup (Fin r) ℤ) where
  carrier := {w | w ∈ R.weylGroup ∧ weylAct w t₀ = t₀}
  mul_mem' := fun ⟨hw₁, ha₁⟩ ⟨hw₂, ha₂⟩ =>
    ⟨R.weylGroup.mul_mem hw₁ hw₂, by rw [weylAct_mul, ha₂, ha₁]⟩
  one_mem' := ⟨R.weylGroup.one_mem, weylAct_one t₀⟩
  inv_mem' := fun ⟨hw, ha⟩ =>
    ⟨R.weylGroup.inv_mem hw, by
      calc weylAct _ t₀ = weylAct _ (weylAct _ t₀) := by rw [ha]
        _ = weylAct (_ * _) t₀ := (weylAct_mul _ _ t₀).symm
        _ = weylAct 1 t₀ := by rw [inv_mul_cancel]
        _ = t₀ := weylAct_one t₀⟩

lemma centerInTorus_eq_torusSubgroup {k : Type} [Field k] {r : ℕ} {H : Type} [Group H]
    (hH : ConnectedReductiveGroup k r H) (t₀ : Torus k r)
    (R₀ : RootDatum r) (hR₀ : IsCentralizerRootDatum hH.rootDatum R₀ t₀) :
    let Wg := weylStabilizer hH.rootDatum t₀
    let L : AddSubgroup (Fin r → ℤ) :=
      R₀.rootLattice ⊔
        AddSubgroup.closure {y : Fin r → ℤ | ∃ w ∈ Wg, ∃ x : Fin r → ℤ, y = w.1.mulVec x - x}
    centerInTorus hH t₀ = torusSubgroup k L := by
  intro Wg L
  let G := centralizerSubgroup hH t₀
  have hT_le_G : ∀ t : Torus k r, hH.ιT t ∈ G := fun t => by
    change hH.ιT t ∈ Subgroup.centralizer {hH.ιT t₀}
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    rw [← map_mul, ← map_mul, mul_comm]
  ext t
  constructor
  · -- t ∈ centerInTorus hH t₀ → ∀ α ∈ L, evalChar t α = 1
    intro ht
    have hcommG : ∀ h ∈ G, h * hH.ιT t = hH.ιT t * h := by
      intro h hh
      rcases ht with ⟨z, hz, hzeq⟩
      have h1 := Subgroup.mem_center_iff.mp hz ⟨h, hh⟩
      have h2 := congr_arg Subtype.val h1
      change h * z.1 = z.1 * h at h2
      change z.1 = hH.ιT t at hzeq
      rw [hzeq] at h2
      exact h2
    -- Show L ≤ {α | evalChar t α = 1}
    let K : AddSubgroup (Fin r → ℤ) :=
      { carrier := {α | evalChar t α = 1}
        add_mem' := fun {a b} h₁ h₂ => by
          change evalChar t (a + b) = 1; rw [evalChar_add, h₁, h₂, mul_one]
        zero_mem' := evalChar_zero t
        neg_mem' := fun {a} h₁ => by
          change evalChar t (-a) = 1; rw [evalChar_neg, h₁, inv_one] }
    change ∀ α ∈ L, α ∈ K
    suffices hle : L ≤ K from fun α hα => hle hα
    rw [sup_le_iff]
    constructor
    · rw [RootDatum.rootLattice, AddSubgroup.closure_le]
      intro α hα
      have ⟨hαR, hαt₀⟩ := (hR₀.1 α).mp hα
      have huG : hH.rootSubgroup α (Multiplicative.ofAdd (1 : k)) ∈ G := by
        change hH.rootSubgroup α (Multiplicative.ofAdd (1 : k)) ∈ Subgroup.centralizer {hH.ιT t₀}
        rw [Subgroup.mem_centralizer_iff]
        rintro _ rfl
        have hconj := hH.torus_conj_rootSubgroup α hαR t₀ 1
        rw [hαt₀, Units.val_one, one_mul] at hconj
        exact mul_inv_eq_iff_eq_mul.mp hconj
      have hcomm := hcommG _ huG
      have hconj := hH.torus_conj_rootSubgroup α hαR t 1
      rw [← hcomm, mul_inv_cancel_right] at hconj
      have hinj := hH.rootSubgroup_injective α hαR hconj
      have heq : (1 : k) = (evalChar t α : k) * 1 :=
        Multiplicative.ofAdd.injective hinj
      exact Units.ext (by simpa using heq.symm)
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨w, ⟨hwW, hw_fix⟩, x, rfl⟩
      have hnG : hH.weylRep ⟨w, hwW⟩ ∈ G := by
        change hH.weylRep ⟨w, hwW⟩ ∈ Subgroup.centralizer {hH.ιT t₀}
        rw [Subgroup.mem_centralizer_iff]
        rintro _ rfl
        have hconj := hH.weylRep_conj_torus ⟨w, hwW⟩ t₀
        rw [hw_fix] at hconj
        exact eq_mul_inv_iff_mul_eq.mp hconj.symm
      have hcomm := hcommG _ hnG
      have hconj := hH.weylRep_conj_torus ⟨w, hwW⟩ t
      rw [hcomm, mul_inv_cancel_right] at hconj
      have hact : weylAct w t = t := (hH.ιT_injective hconj).symm
      exact (weylAct_eq_self_iff w t).mp hact x
  · -- t ∈ torusSubgroup k L → t ∈ centerInTorus hH t₀
    intro ht
    refine ⟨⟨hH.ιT t, hT_le_G t⟩, ?_, rfl⟩
    change ⟨hH.ιT t, hT_le_G t⟩ ∈ Subgroup.center G
    rw [Subgroup.mem_center_iff]
    rintro ⟨h, hh⟩
    apply Subtype.ext
    change h * hH.ιT t = hH.ιT t * h
    have hh_cl : h ∈ Subgroup.closure
        (Set.range hH.ιT ∪
          {u | ∃ α ∈ hH.rootDatum.roots, evalChar t₀ α = 1 ∧
            ∃ c : k, u = hH.rootSubgroup α (Multiplicative.ofAdd c)} ∪
          {u | ∃ w : hH.rootDatum.weylGroup, weylAct w.1 t₀ = t₀ ∧ u = hH.weylRep w}) := by
      rw [← hH.centralizer_eq_closure t₀]
      exact hh
    refine Subgroup.closure_induction
      (p := fun h _ => h * hH.ιT t = hH.ιT t * h) ?_ ?_ ?_ ?_ hh_cl
    · rintro u ((⟨s, rfl⟩ | ⟨α, hαR, hαt₀, c, rfl⟩) | ⟨w, hw_fix, rfl⟩)
      · rw [← map_mul, ← map_mul, mul_comm]
      · have hαL : α ∈ L :=
          AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ((hR₀.1 α).mpr ⟨hαR, hαt₀⟩))
        have hconj := hH.torus_conj_rootSubgroup α hαR t c
        rw [ht α hαL, Units.val_one, one_mul] at hconj
        exact eq_mul_inv_iff_mul_eq.mp hconj.symm
      · have hw_fix_t : weylAct w.1 t = t := by
          rw [weylAct_eq_self_iff]
          intro x
          exact ht _ (AddSubgroup.mem_sup_right
            (AddSubgroup.subset_closure ⟨w.1, ⟨w.2, hw_fix⟩, x, rfl⟩))
        have hconj := hH.weylRep_conj_torus w t
        rw [hw_fix_t] at hconj
        exact mul_inv_eq_iff_eq_mul.mp hconj
    · simp
    · intro x y _ _ hx hy
      calc (x * y) * hH.ιT t = x * (y * hH.ιT t) := mul_assoc _ _ _
        _ = x * (hH.ιT t * y) := by rw [hy]
        _ = (x * hH.ιT t) * y := (mul_assoc _ _ _).symm
        _ = (hH.ιT t * x) * y := by rw [hx]
        _ = hH.ιT t * (x * y) := mul_assoc _ _ _
    · intro x _ hx
      have h1 : x⁻¹ * (x * hH.ιT t) * x⁻¹ = x⁻¹ * (hH.ιT t * x) * x⁻¹ := by rw [hx]
      simpa [mul_assoc] using h1.symm

lemma part1_bounds (k : Type) [Field k] [IsAlgClosed k] (r : ℕ) (H : Type) [Group H]
    (hH : ConnectedReductiveGroup k r H) (t₀ : Torus k r) :
    Nonempty (centerInTorus hH t₀ ≃* Subgroup.center (centralizerSubgroup hH t₀)) ∧
      (∃ Z0 : Subgroup (centerInTorus hH t₀),
        Z0.carrier =
          @connectedComponent (centerInTorus hH t₀) (centerZariskiTopology hH t₀) 1 ∧
        Nonempty (@ConnectedComponents (centerInTorus hH t₀) (centerZariskiTopology hH t₀) ≃
          (centerInTorus hH t₀) ⧸ Z0)) ∧
      (∃ R₀ : RootDatum r, IsCentralizerRootDatum hH.rootDatum R₀ t₀) ∧
      (∀ R₀ : RootDatum r, IsCentralizerRootDatum hH.rootDatum R₀ t₀ →
        centerComponentCount hH t₀ ≤ boundFromCentralizerRootDatum R₀ ∧
        centerComponentCount hH t₀ ≤
          R₀.torsionOrder * (Nat.card hH.rootDatum.weylGroup) ^ R₀.torusRank) := by
  have hEx := exists_centralizerRootDatum hH.rootDatum t₀
  refine ⟨centerInTorus_equiv_center hH t₀, ?_, hEx, ?_⟩
  · obtain ⟨R₀, hR₀⟩ := hEx
    let Wg := weylStabilizer hH.rootDatum t₀
    let L : AddSubgroup (Fin r → ℤ) :=
      R₀.rootLattice ⊔
        AddSubgroup.closure {y : Fin r → ℤ | ∃ w ∈ Wg, ∃ x : Fin r → ℤ, y = w.1.mulVec x - x}
    have hEq := centerInTorus_eq_torusSubgroup hH t₀ R₀ hR₀
    obtain ⟨hcc, hEquiv, _⟩ := torusSubgroup_component_group k L
    have hgoal : ∀ V : Subgroup (Torus k r), V = torusSubgroup k L →
        ∃ Z0 : Subgroup V,
          Z0.carrier = @connectedComponent V
            (TopologicalSpace.induced Subtype.val (zariskiTopology k r)) 1 ∧
          Nonempty (@ConnectedComponents V
            (TopologicalSpace.induced Subtype.val (zariskiTopology k r)) ≃ V ⧸ Z0) := by
      rintro V rfl
      exact ⟨_, hcc, hEquiv⟩
    exact hgoal (centerInTorus hH t₀) hEq
  · intro R₀ hR₀
    let Wg := weylStabilizer hH.rootDatum t₀
    let L : AddSubgroup (Fin r → ℤ) :=
      R₀.rootLattice ⊔
        AddSubgroup.closure {y : Fin r → ℤ | ∃ w ∈ Wg, ∃ x : Fin r → ℤ, y = w.1.mulVec x - x}
    have hW_fin : Finite hH.rootDatum.weylGroup := finite_weylGroup hH.rootDatum
    have hWg_le_W : Wg ≤ hH.rootDatum.weylGroup := fun _ hw => hw.1
    have hWg_fin : Finite Wg :=
      Finite.of_injective (fun w : Wg => (⟨w.1, hWg_le_W w.2⟩ : hH.rootDatum.weylGroup))
        (fun _ _ h => Subtype.ext (congr_arg (fun u : hH.rootDatum.weylGroup => u.1) h))
    have hWg_card_le : Nat.card Wg ≤ Nat.card hH.rootDatum.weylGroup :=
      Nat.card_le_card_of_injective
        (fun w : Wg => (⟨w.1, hWg_le_W w.2⟩ : hH.rootDatum.weylGroup))
        (fun _ _ h => Subtype.ext (congr_arg (fun u : hH.rootDatum.weylGroup => u.1) h))
    have hWg_roots : ∀ w ∈ Wg, ∀ α ∈ R₀.roots, w.1.mulVec α ∈ R₀.roots := by
      intro w ⟨hwW, hw_fix⟩ α hα
      have ⟨hαR, hαt₀⟩ := (hR₀.1 α).mp hα
      rw [hR₀.1]
      refine ⟨weylGroup_preserves_roots hH.rootDatum w hwW α hαR, ?_⟩
      have hinv : weylAct w⁻¹ t₀ = t₀ := (weylStabilizer hH.rootDatum t₀).inv_mem ⟨hwW, hw_fix⟩ |>.2
      have h1 := evalChar_weylAct w⁻¹ t₀ α
      simpa [hinv, hαt₀] using h1.symm
    obtain ⟨hb1, hb2⟩ := lattice_torsion_bounds R₀ Wg hWg_roots
    have hEq := centerInTorus_eq_torusSubgroup hH t₀ R₀ hR₀
    obtain ⟨_, _, hcc_le⟩ := torusSubgroup_component_group k L
    have hcount_le : centerComponentCount hH t₀ ≤
        Nat.card {q : (Fin r → ℤ) ⧸ L | ∃ n : ℕ, 0 < n ∧ n • q = 0} := by
      have hgoal : ∀ V : Subgroup (Torus k r), V = torusSubgroup k L →
          Nat.card (@ConnectedComponents V
            (TopologicalSpace.induced Subtype.val (zariskiTopology k r))) ≤
            Nat.card {q : (Fin r → ℤ) ⧸ L | ∃ n : ℕ, 0 < n ∧ n • q = 0} := by
        rintro V rfl
        exact hcc_le
      exact hgoal (centerInTorus hH t₀) hEq
    exact ⟨hcount_le.trans hb1,
      (hcount_le.trans hb2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWg_card_le _))⟩

lemma part2_uniform_ambient_bound (r : ℕ) (R : RootDatum r) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (H : Type) [Group H]
      (hH : ConnectedReductiveGroup k r H),
      hH.rootDatum = R → ∀ t₀ : Torus k r, centerComponentCount hH t₀ ≤ B := by
  let torsOf : Finset (Fin r → ℤ) → ℕ := fun Ψ =>
    Nat.card {q : (Fin r → ℤ) ⧸ AddSubgroup.closure (Ψ : Set (Fin r → ℤ)) |
      ∃ n : ℕ, 0 < n ∧ n • q = 0}
  let maxTors : ℕ := R.roots.powerset.sup torsOf
  let Wcard : ℕ := Nat.card R.weylGroup
  refine ⟨maxTors * Wcard ^ r, ?_⟩
  intro k _ _ H _ hH hR t₀
  obtain ⟨_, _, ⟨R₀, hR₀⟩, hb⟩ := part1_bounds k r H hH t₀
  have h2 := (hb R₀ hR₀).2
  rw [hR] at h2 hR₀
  have hsub : R₀.roots ⊆ R.roots := fun α hα => ((hR₀.1 α).mp hα).1
  have htors_le : R₀.torsionOrder ≤ maxTors :=
    Finset.le_sup (f := torsOf) (Finset.mem_powerset.mpr hsub)
  have hW_fin : Finite R.weylGroup := finite_weylGroup R
  have hW_pos : 1 ≤ Wcard := Nat.card_pos_iff.mpr ⟨⟨1⟩, hW_fin⟩
  have hrank_le : R₀.torusRank ≤ r := Nat.sub_le _ _
  exact h2.trans (Nat.mul_le_mul htors_le (Nat.pow_le_pow_right hW_pos hrank_le))

/-! ### Section 7: Concrete Witness `PGL₂(ℂ)` Proving Non-Vacuity and `|Z/Z°| = 2 > 1` -/

abbrev PGL2C : Type :=
  Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)

def pgl2RootDatum : RootDatum 1 where
  roots := {fun _ => 1, fun _ => -1}
  coroots := {fun _ => 2, fun _ => -2}
  corootOf := fun α => fun i => 2 * α i
  corootOf_bij := by
    refine ⟨?_, ?_, ?_⟩
    · rintro α hα
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
      rcases hα with rfl | rfl
      · left; ext i; norm_num
      · right; ext i; norm_num
    · intro α _ β _ h
      ext i
      have hi := congr_fun h i
      dsimp only at hi; omega
    · rintro γ hγ
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl
      · exact ⟨fun _ => 1, by simp, by ext i; norm_num⟩
      · exact ⟨fun _ => -1, by simp, by ext i; norm_num⟩
  pairing_two := fun α hα => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl <;> simp [dotInt]
  refl_roots := fun α hα β hβ => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα hβ ⊢
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · right; ext i; simp [reflMap, dotInt]
    · left; ext i; simp [reflMap, dotInt]
    · right; ext i; simp [reflMap, dotInt]
    · left; ext i; simp [reflMap, dotInt]
  refl_coroots := fun α hα γ hγ => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα hγ ⊢
    rcases hα with rfl | rfl <;> rcases hγ with rfl | rfl
    · right; ext i; simp [reflMap, dotInt]
    · left; ext i; simp [reflMap, dotInt]
    · right; ext i; simp [reflMap, dotInt]
    · left; ext i; simp [reflMap, dotInt]
  corootOf_refl := fun α hα β hβ => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> (ext i; simp [reflMap, dotInt])

lemma mem_center_GL2 (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) ↔
      ∃ c : ℂˣ, A.1 = Matrix.diagonal (fun _ => (c : ℂ)) := by
  constructor
  · intro hA
    -- Commute with E_12 = [1, 1; 0, 1] and E_21 = [1, 0; 1, 1]
    let u12 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      ⟨!![(1 : ℂ), 1; 0, 1], !![(1 : ℂ), -1; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let u21 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      ⟨!![(1 : ℂ), 0; 1, 1], !![(1 : ℂ), 0; -1, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have hc1 := congr_arg Units.val (Subgroup.mem_center_iff.mp hA u12)
    have hc2 := congr_arg Units.val (Subgroup.mem_center_iff.mp hA u21)
    have h00 := congr_fun (congr_fun hc1 0) 0
    have h01 := congr_fun (congr_fun hc1 0) 1
    have h2_00 := congr_fun (congr_fun hc2 0) 0
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, u12, u21, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, zero_mul, mul_zero,
      add_zero] at h00 h01 h2_00
    have hA10 : A.1 1 0 = 0 := by linear_combination h00
    have hA01 : A.1 0 1 = 0 := by linear_combination -h2_00
    have hAdiag : A.1 0 0 = A.1 1 1 := by linear_combination -h01
    have hne : A.1 0 0 ≠ 0 := by
      intro h0
      have hdet : A.1.det = 0 := by
        rw [Matrix.det_fin_two, h0, hA01, zero_mul, zero_mul, sub_self]
      have hu : IsUnit A.1.det := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit
      rw [hdet] at hu
      exact not_isUnit_zero hu
    refine ⟨Units.mk0 (A.1 0 0) hne, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hA01, hA10, hAdiag]
  · rintro ⟨c, hc⟩
    rw [Subgroup.mem_center_iff]
    intro B
    apply Units.ext
    change B.1 * A.1 = A.1 * B.1
    rw [hc]
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

def gl2Diag (t : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![(t : ℂ), 0; 0, 1], !![(t⁻¹ : ℂˣ), 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def gl2Upper (c : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![(1 : ℂ), c; 0, 1], !![(1 : ℂ), -c; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def gl2Lower (c : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![(1 : ℂ), 0; c, 1], !![(1 : ℂ), 0; -c, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def gl2Swap : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![(0 : ℂ), 1; 1, 0], !![(0 : ℂ), 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

lemma gl1_eq_one_or_neg_one (w : Matrix.GeneralLinearGroup (Fin 1) ℤ) :
    w = 1 ∨ w = ⟨!![(-1 : ℤ)], !![(-1 : ℤ)], by ext i j; fin_cases i; fin_cases j; simp,
      by ext i j; fin_cases i; fin_cases j; simp⟩ := by
  have h1 : w.1 0 0 * (w⁻¹).1 0 0 = 1 := by
    have h := congr_arg (fun U : Matrix.GeneralLinearGroup (Fin 1) ℤ => U.1 0 0) (mul_inv_cancel w)
    simpa only [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq] using h
  have hunit : IsUnit (w.1 0 0) := isUnit_iff_exists_inv.mpr ⟨(w⁻¹).1 0 0, h1⟩
  rcases Int.isUnit_iff.mp hunit with hpos | hneg
  · left; apply Units.ext; ext i j; fin_cases i; fin_cases j; simpa using hpos
  · right; apply Units.ext; ext i j; fin_cases i; fin_cases j; simpa using hneg

def pgl2_ιT : Torus ℂ 1 →* PGL2C where
  toFun := fun t => QuotientGroup.mk (gl2Diag (t 0))
  map_one' := by
    have h : gl2Diag (1 : ℂˣ) = 1 := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Diag]
    change QuotientGroup.mk (gl2Diag 1) = 1
    rw [h]; rfl
  map_mul' := fun t₁ t₂ => by
    change QuotientGroup.mk (gl2Diag (t₁ 0 * t₂ 0)) =
      QuotientGroup.mk (gl2Diag (t₁ 0)) * QuotientGroup.mk (gl2Diag (t₂ 0))
    rw [← QuotientGroup.mk_mul]
    congr 1
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Diag]

def pgl2_rootSubgroup (α : Fin 1 → ℤ) : Multiplicative ℂ →* PGL2C :=
  if α 0 = 1 then
    { toFun := fun c => QuotientGroup.mk (gl2Upper (Multiplicative.toAdd c))
      map_one' := by
        have h : gl2Upper 0 = 1 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Upper]
        change QuotientGroup.mk (gl2Upper 0) = 1; rw [h]; rfl
      map_mul' := fun c₁ c₂ => by
        change QuotientGroup.mk (gl2Upper (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂)) =
          QuotientGroup.mk (gl2Upper _) * QuotientGroup.mk (gl2Upper _)
        rw [← QuotientGroup.mk_mul]; congr 1
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Upper]; ring }
  else
    { toFun := fun c => QuotientGroup.mk (gl2Lower (Multiplicative.toAdd c))
      map_one' := by
        have h : gl2Lower 0 = 1 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Lower]
        change QuotientGroup.mk (gl2Lower 0) = 1; rw [h]; rfl
      map_mul' := fun c₁ c₂ => by
        change QuotientGroup.mk (gl2Lower (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂)) =
          QuotientGroup.mk (gl2Lower _) * QuotientGroup.mk (gl2Lower _)
        rw [← QuotientGroup.mk_mul]; congr 1
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Lower] }

noncomputable def pgl2ConnectedReductive : ConnectedReductiveGroup ℂ 1 PGL2C where
  rootDatum := pgl2RootDatum
  ιT := pgl2_ιT
  ιT_injective := by
    intro t₁ t₂ h
    have hm : (gl2Diag (t₁ 0))⁻¹ * gl2Diag (t₂ 0) ∈
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := QuotientGroup.eq.mp h
    rcases (mem_center_GL2 _).mp hm with ⟨c, hc⟩
    have hinv1 : ((gl2Diag (t₁ 0))⁻¹).1 = !![(((t₁ 0)⁻¹ : ℂˣ) : ℂ), 0; 0, 1] := rfl
    have h11 := congr_fun (congr_fun hc 1) 1
    have h00 := congr_fun (congr_fun hc 0) 0
    rw [Units.val_mul, hinv1] at h11 h00
    simp only [gl2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
      mul_zero, add_zero, zero_add, mul_one] at h11 h00
    have hc1 : (c : ℂ) = 1 := h11.symm
    rw [hc1] at h00
    funext i; fin_cases i
    change t₁ 0 = t₂ 0
    have hinv : (t₁ 0)⁻¹ * t₂ 0 = 1 := Units.ext (by simpa [Units.val_mul] using h00)
    exact inv_mul_eq_one.mp hinv
  centralizer_torus := by
    intro h hcomm
    induction h using QuotientGroup.induction_on with
    | H A =>
      have h2 := hcomm (fun _ => Units.mk0 (2 : ℂ) (by norm_num))
      have hmem : (gl2Diag (Units.mk0 (2 : ℂ) (by norm_num)) * A)⁻¹ *
          (A * gl2Diag (Units.mk0 (2 : ℂ) (by norm_num))) ∈
          Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
        QuotientGroup.eq.mp h2.symm
      rcases (mem_center_GL2 _).mp hmem with ⟨c, hc⟩
      have hmul : A.1 * (gl2Diag (Units.mk0 (2 : ℂ) (by norm_num))).1 =
          (gl2Diag (Units.mk0 (2 : ℂ) (by norm_num))).1 * A.1 *
            Matrix.diagonal (fun _ => (c : ℂ)) := by
        have h1 : A * gl2Diag (Units.mk0 (2 : ℂ) (by norm_num)) =
            (gl2Diag (Units.mk0 (2 : ℂ) (by norm_num)) * A) *
              ((gl2Diag (Units.mk0 (2 : ℂ) (by norm_num)) * A)⁻¹ *
                (A * gl2Diag (Units.mk0 (2 : ℂ) (by norm_num)))) := by group
        have h2 := congr_arg (fun U : Matrix.GeneralLinearGroup (Fin 2) ℂ => U.1) h1
        rw [Units.val_mul, Units.val_mul, Units.val_mul, hc] at h2
        exact h2
      have h00 := congr_fun (congr_fun hmul 0) 0
      have h01 := congr_fun (congr_fun hmul 0) 1
      have h10 := congr_fun (congr_fun hmul 1) 0
      have h11 := congr_fun (congr_fun hmul 1) 1
      have h01ne : (0 : Fin 2) ≠ 1 := by decide
      have h10ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [gl2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, h01ne, h10ne,
        Units.val_mk0, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
        ↓reduceIte] at h00 h01 h10 h11
      have hdet_ne : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 ≠ 0 := by
        have hu : IsUnit A.1.det := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit
        rw [Matrix.det_fin_two] at hu
        exact hu.ne_zero
      have hc1 : (c : ℂ) = 1 := by
        by_cases ha : A.1 0 0 = 0
        · by_cases hd : A.1 1 1 = 0
          · have hb : A.1 0 1 ≠ 0 := by intro hb; apply hdet_ne; simp [ha, hb]
            have h10_ne : A.1 1 0 ≠ 0 := by intro h10'; apply hdet_ne; simp [ha, h10']
            have hc_half : (c : ℂ) = 1 / 2 := by
              have : 2 * (c : ℂ) * A.1 0 1 = 1 * A.1 0 1 := by linear_combination -h01
              have := mul_right_cancel₀ hb this
              linear_combination this / 2
            have hc_two : (c : ℂ) = 2 := by
              have : (c : ℂ) * A.1 1 0 = 2 * A.1 1 0 := by linear_combination -h10
              exact mul_right_cancel₀ h10_ne this
            norm_num [hc_half] at hc_two
          · have : (c : ℂ) * A.1 1 1 = 1 * A.1 1 1 := by linear_combination -h11
            exact mul_right_cancel₀ hd this
        · have : 2 * (c : ℂ) * A.1 0 0 = 2 * A.1 0 0 := by linear_combination -h00
          have := mul_right_cancel₀ ha this
          linear_combination this / 2
      rw [hc1] at h01 h10
      have hA01 : A.1 0 1 = 0 := by linear_combination -h01
      have hA10 : A.1 1 0 = 0 := by linear_combination h10
      have hA00_ne : A.1 0 0 ≠ 0 := by intro h0; apply hdet_ne; simp [h0, hA01]
      have hA11_ne : A.1 1 1 ≠ 0 := by intro h0; apply hdet_ne; simp [h0, hA01]
      let t : Torus ℂ 1 := fun _ => Units.mk0 (A.1 0 0 / A.1 1 1) (div_ne_zero hA00_ne hA11_ne)
      refine ⟨t, ?_⟩
      change QuotientGroup.mk (gl2Diag (t 0)) = QuotientGroup.mk A
      rw [QuotientGroup.eq, mem_center_GL2]
      refine ⟨Units.mk0 (A.1 1 1) hA11_ne, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [gl2Diag, t, Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, mul_comm];
         try field_simp [hA00_ne, hA11_ne])
  rootSubgroup := pgl2_rootSubgroup
  rootSubgroup_injective := fun α hα c₁ c₂ h => by
    simp only [pgl2RootDatum, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · simp only [pgl2_rootSubgroup, ↓reduceIte] at h
      rcases (mem_center_GL2 _).mp (QuotientGroup.eq.mp h) with ⟨d, hd⟩
      have hinv1 : ((gl2Upper (Multiplicative.toAdd c₁))⁻¹).1 =
          !![(1 : ℂ), -(Multiplicative.toAdd c₁); 0, 1] := rfl
      have h01 := congr_fun (congr_fun hd 0) 1
      have h01ne : (0 : Fin 2) ≠ 1 := by decide
      rw [Units.val_mul, hinv1] at h01
      simp only [gl2Upper, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, h01ne, ↓reduceIte,
        one_mul, mul_one] at h01
      exact Multiplicative.toAdd.injective (by linear_combination -h01)
    · simp only [pgl2_rootSubgroup, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte] at h
      rcases (mem_center_GL2 _).mp (QuotientGroup.eq.mp h) with ⟨d, hd⟩
      have hinv1 : ((gl2Lower (Multiplicative.toAdd c₁))⁻¹).1 =
          !![(1 : ℂ), 0; -(Multiplicative.toAdd c₁), 1] := rfl
      have h10 := congr_fun (congr_fun hd 1) 0
      have h10ne : (1 : Fin 2) ≠ 0 := by decide
      rw [Units.val_mul, hinv1] at h10
      simp only [gl2Lower, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, h10ne, ↓reduceIte,
        one_mul, mul_one] at h10
      exact Multiplicative.toAdd.injective (by linear_combination -h10)
  torus_conj_rootSubgroup := fun α hα t c => by
    simp only [pgl2RootDatum, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · simp only [pgl2_rootSubgroup, ↓reduceIte, evalChar, Fin.prod_univ_one, zpow_one]
      change QuotientGroup.mk (gl2Diag (t 0)) * QuotientGroup.mk (gl2Upper c) *
          (QuotientGroup.mk (gl2Diag (t 0)))⁻¹ = QuotientGroup.mk (gl2Upper ((t 0 : ℂ) * c))
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Diag, gl2Upper]
    · simp only [pgl2_rootSubgroup, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, evalChar,
        Fin.prod_univ_one, zpow_neg_one]
      change QuotientGroup.mk (gl2Diag (t 0)) * QuotientGroup.mk (gl2Lower c) *
          (QuotientGroup.mk (gl2Diag (t 0)))⁻¹ = QuotientGroup.mk (gl2Lower (((t 0)⁻¹ : ℂˣ) * c))
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Diag, gl2Lower] <;> ring
  weylRep := fun w => if w.1 = 1 then 1 else QuotientGroup.mk gl2Swap
  weylRep_conj_torus := fun w t => by
    rcases gl1_eq_one_or_neg_one w.1 with hw | hw
    · simp only [hw, ↓reduceIte, one_mul, inv_one, mul_one, weylAct_one]
    · have hne : w.1 ≠ 1 := by
        intro h1
        have := congr_arg (fun U : Matrix.GeneralLinearGroup (Fin 1) ℤ => U.1 0 0)
          (hw.symm.trans h1)
        norm_num at this
      simp only [hne, ↓reduceIte]
      have hact : weylAct w.1 t = fun _ => (t 0)⁻¹ := by
        ext i; fin_cases i
        simp [weylAct, hw, evalChar, Matrix.mulVec, dotProduct]
      rw [hact]
      change QuotientGroup.mk gl2Swap * QuotientGroup.mk (gl2Diag (t 0)) *
          (QuotientGroup.mk gl2Swap)⁻¹ = QuotientGroup.mk (gl2Diag (t 0)⁻¹)
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        QuotientGroup.eq, mem_center_GL2]
      refine ⟨(t 0)⁻¹, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gl2Swap, gl2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  centralizer_eq_closure := fun t₀ => by
    let S : Set PGL2C := Set.range pgl2_ιT ∪
      {h | ∃ α ∈ pgl2RootDatum.roots, evalChar t₀ α = 1 ∧
        ∃ c : ℂ, h = pgl2_rootSubgroup α (Multiplicative.ofAdd c)} ∪
      {h | ∃ w : pgl2RootDatum.weylGroup, weylAct w.1 t₀ = t₀ ∧
        h = (if w.1 = 1 then 1 else QuotientGroup.mk gl2Swap)}
    have hSwap_W : ∃ w : pgl2RootDatum.weylGroup, w.1 ≠ 1 ∧
        ∀ t : Torus ℂ 1, weylAct w.1 t = fun _ => (t 0)⁻¹ := by
      let w0 : Matrix.GeneralLinearGroup (Fin 1) ℤ :=
        reflGL (fun _ => 1) (fun _ => 2) (by simp [dotInt])
      have hw0 : w0 ∈ pgl2RootDatum.weylGroup :=
        reflGL_mem_weylGroup pgl2RootDatum (fun _ => 1) (by simp [pgl2RootDatum])
      refine ⟨⟨w0, hw0⟩, ?_, ?_⟩
      · intro h1
        have := congr_arg (fun U : Matrix.GeneralLinearGroup (Fin 1) ℤ => U.1 0 0) h1
        simp [w0, reflGL] at this
      · intro t; ext i; fin_cases i
        simp [weylAct, w0, reflGL, evalChar, Matrix.mulVec, dotProduct]
    have hmk_eq_of_mul_diag : ∀ (X Y : Matrix.GeneralLinearGroup (Fin 2) ℂ) (d : ℂˣ),
        X.1 = Y.1 * Matrix.diagonal (fun _ => (d : ℂ)) →
        (QuotientGroup.mk X : PGL2C) = QuotientGroup.mk Y := by
      intro X Y d hXY
      symm; rw [QuotientGroup.eq, mem_center_GL2]
      refine ⟨d, ?_⟩
      have h1 : (Y⁻¹ * X).1 = Y⁻¹.1 * (Y.1 * Matrix.diagonal (fun _ => (d : ℂ))) := by
        rw [Units.val_mul, hXY]
      rw [h1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    apply le_antisymm
    · -- C_H(t₀) ≤ closure S
      intro h hh
      induction h using QuotientGroup.induction_on with
      | H A =>
        change (QuotientGroup.mk A : PGL2C) ∈ Subgroup.closure S
        by_cases ht1 : t₀ 0 = 1
        · -- t₀ = 1: Gaussian elimination in PGL₂(ℂ) places A in ⟨T, U_1, U_{-1}, n_{-1}⟩.
          have hT_mem : ∀ u : ℂˣ, (QuotientGroup.mk (gl2Diag u) : PGL2C) ∈ Subgroup.closure S :=
            fun u => Subgroup.subset_closure (Or.inl (Or.inl ⟨fun _ => u, rfl⟩))
          have hU_mem : ∀ c : ℂ, (QuotientGroup.mk (gl2Upper c) : PGL2C) ∈ Subgroup.closure S :=
            fun c => Subgroup.subset_closure (Or.inl (Or.inr ⟨fun _ => 1, by simp [pgl2RootDatum],
              by simp [evalChar, ht1], c, by simp [pgl2_rootSubgroup]⟩))
          have hSw_mem : (QuotientGroup.mk gl2Swap : PGL2C) ∈ Subgroup.closure S := by
            rcases hSwap_W with ⟨w, hwne, hwact⟩
            refine Subgroup.subset_closure (Or.inr ⟨w, ?_, by simp [hwne]⟩)
            ext i; fin_cases i; simp [hwact t₀, ht1]
          -- Helper: any upper triangular matrix [a, b; 0, d] in GL₂(ℂ) lies in ⟨T, U_1⟩!
          have hupper : ∀ B : Matrix.GeneralLinearGroup (Fin 2) ℂ, B.1 1 0 = 0 →
              (QuotientGroup.mk B : PGL2C) ∈ Subgroup.closure S := by
            intro B hB10
            have hdet_ne : B.1 0 0 * B.1 1 1 ≠ 0 := by
              have hu : IsUnit B.1.det := (Matrix.isUnit_iff_isUnit_det B.1).mp B.isUnit
              rw [Matrix.det_fin_two, hB10, mul_zero, sub_zero] at hu
              exact hu.ne_zero
            have h00 : B.1 0 0 ≠ 0 := left_ne_zero_of_mul hdet_ne
            have h11 : B.1 1 1 ≠ 0 := right_ne_zero_of_mul hdet_ne
            let u : ℂˣ := Units.mk0 (B.1 0 0 / B.1 1 1) (div_ne_zero h00 h11)
            have heq : (QuotientGroup.mk B : PGL2C) =
                QuotientGroup.mk (gl2Diag u) * QuotientGroup.mk (gl2Upper (B.1 0 1 / B.1 0 0)) := by
              rw [← QuotientGroup.mk_mul]
              refine hmk_eq_of_mul_diag B (gl2Diag u * gl2Upper (B.1 0 1 / B.1 0 0))
                (Units.mk0 (B.1 1 1) h11) ?_
              ext i j; fin_cases i <;> fin_cases j <;>
                (simp [gl2Diag, gl2Upper, u, Matrix.mul_apply, hB10,
                  Matrix.diagonal]; try field_simp [h00, h11])
            rw [heq]
            exact Subgroup.mul_mem _ (hT_mem u) (hU_mem _)
          by_cases h10 : A.1 1 0 = 0
          · exact hupper A h10
          · -- Multiply on left by gl2Swap * gl2Upper(-A.1 0 0 / A.1 1 0) to kill (1, 0) entry!
            let B : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
              gl2Swap * (gl2Upper (-A.1 0 0 / A.1 1 0) * A)
            have hB10 : B.1 1 0 = 0 := by
              simp only [B, Units.val_mul, gl2Swap, gl2Upper, Matrix.mul_apply, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                zero_mul, one_mul, zero_add, add_zero]
              field_simp [h10]; ring
            have hA_eq : (QuotientGroup.mk A : PGL2C) =
                (QuotientGroup.mk (gl2Upper (-A.1 0 0 / A.1 1 0)))⁻¹ *
                  ((QuotientGroup.mk gl2Swap)⁻¹ * QuotientGroup.mk B) := by
              change (QuotientGroup.mk A : PGL2C) =
                (QuotientGroup.mk (gl2Upper (-A.1 0 0 / A.1 1 0)))⁻¹ *
                  ((QuotientGroup.mk gl2Swap)⁻¹ *
                    (QuotientGroup.mk gl2Swap *
                      (QuotientGroup.mk (gl2Upper (-A.1 0 0 / A.1 1 0)) * QuotientGroup.mk A)))
              group
            rw [hA_eq]
            exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hU_mem _))
              (Subgroup.mul_mem _ (Subgroup.inv_mem _ hSw_mem) (hupper B hB10))
        · -- t₀ 0 ≠ 1: compute centralizer directly!
          have hcomm_t₀ : (QuotientGroup.mk A : PGL2C) * QuotientGroup.mk (gl2Diag (t₀ 0)) =
              QuotientGroup.mk (gl2Diag (t₀ 0)) * QuotientGroup.mk A := by
            have := Subgroup.mem_centralizer_iff.mp hh _ rfl
            exact this.symm
          have hmem : (gl2Diag (t₀ 0) * A)⁻¹ * (A * gl2Diag (t₀ 0)) ∈
              Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
            QuotientGroup.eq.mp hcomm_t₀.symm
          rcases (mem_center_GL2 _).mp hmem with ⟨c, hc⟩
          have hmul : A.1 * (gl2Diag (t₀ 0)).1 =
              (gl2Diag (t₀ 0)).1 * A.1 * Matrix.diagonal (fun _ => (c : ℂ)) := by
            have h1 : A * gl2Diag (t₀ 0) =
                (gl2Diag (t₀ 0) * A) * ((gl2Diag (t₀ 0) * A)⁻¹ * (A * gl2Diag (t₀ 0))) := by group
            have h2 := congr_arg (fun U : Matrix.GeneralLinearGroup (Fin 2) ℂ => U.1) h1
            rw [Units.val_mul, Units.val_mul, Units.val_mul, hc] at h2
            exact h2
          have h00 := congr_fun (congr_fun hmul 0) 0
          have h01 := congr_fun (congr_fun hmul 0) 1
          have h10 := congr_fun (congr_fun hmul 1) 0
          have h11 := congr_fun (congr_fun hmul 1) 1
          have h01ne : (0 : Fin 2) ≠ 1 := by decide
          have h10ne : (1 : Fin 2) ≠ 0 := by decide
          simp only [gl2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, h01ne, h10ne,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte] at h00 h01 h10 h11
          have hdet_ne : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 ≠ 0 := by
            have hu : IsUnit A.1.det := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit
            rw [Matrix.det_fin_two] at hu; exact hu.ne_zero
          have ht1_c : (t₀ 0 : ℂ) ≠ 1 := fun h => ht1 (Units.ext h)
          by_cases hc1 : (c : ℂ) = 1
          · rw [hc1] at h01 h10
            have hA01 : A.1 0 1 = 0 := by
              have : ((t₀ 0 : ℂ) - 1) * A.1 0 1 = 0 := by linear_combination -h01
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht1_c)
            have hA10 : A.1 1 0 = 0 := by
              have : ((t₀ 0 : ℂ) - 1) * A.1 1 0 = 0 := by linear_combination h10
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht1_c)
            have hA00_ne : A.1 0 0 ≠ 0 := by intro h0; apply hdet_ne; simp [h0, hA01]
            have hA11_ne : A.1 1 1 ≠ 0 := by intro h0; apply hdet_ne; simp [h0, hA01]
            let u : ℂˣ := Units.mk0 (A.1 0 0 / A.1 1 1) (div_ne_zero hA00_ne hA11_ne)
            have heq : (QuotientGroup.mk A : PGL2C) = QuotientGroup.mk (gl2Diag u) := by
              refine hmk_eq_of_mul_diag A (gl2Diag u) (Units.mk0 (A.1 1 1) hA11_ne) ?_
              ext i j; fin_cases i <;> fin_cases j <;>
                (simp [gl2Diag, u, Matrix.mul_apply, hA01, hA10,
                  Matrix.diagonal]; try field_simp [hA00_ne, hA11_ne])
            rw [heq]
            exact Subgroup.subset_closure (Or.inl (Or.inl ⟨fun _ => u, rfl⟩))
          · -- c ≠ 1 forces A 0 0 = 0 and A 1 1 = 0, hence t₀ 0 = -1 and A ∈ gl2Swap * T!
            have hA00 : A.1 0 0 = 0 := by
              have : (t₀ 0 : ℂ) * ((c : ℂ) - 1) * A.1 0 0 = 0 := by linear_combination -h00
              exact (mul_eq_zero.mp this).resolve_left
                (mul_ne_zero (Units.ne_zero _) (sub_ne_zero.mpr hc1))
            have hA11 : A.1 1 1 = 0 := by
              have : ((c : ℂ) - 1) * A.1 1 1 = 0 := by linear_combination -h11
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc1)
            have hA01_ne : A.1 0 1 ≠ 0 := by intro h0; apply hdet_ne; simp [hA00, h0]
            have hA10_ne : A.1 1 0 ≠ 0 := by intro h0; apply hdet_ne; simp [hA00, h0]
            have hc_eq : (c : ℂ) = (t₀ 0 : ℂ) := by
              have : ((c : ℂ) - (t₀ 0 : ℂ)) * A.1 1 0 = 0 := by linear_combination -h10
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hA10_ne)
            have hsq : (t₀ 0 : ℂ) * (t₀ 0 : ℂ) = 1 := by
              have : ((t₀ 0 : ℂ) * (c : ℂ) - 1) * A.1 0 1 = 0 := by linear_combination -h01
              rw [hc_eq] at this
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hA01_ne)
            have ht0_neg1 : t₀ 0 = -1 := by
              have : ((t₀ 0 : ℂ) - 1) * ((t₀ 0 : ℂ) + 1) = 0 := by linear_combination hsq
              have h1 := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht1_c)
              exact Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination h1)
            have hSw_mem : (QuotientGroup.mk gl2Swap : PGL2C) ∈ Subgroup.closure S := by
              rcases hSwap_W with ⟨w, hwne, hwact⟩
              refine Subgroup.subset_closure (Or.inr ⟨w, ?_, by simp [hwne]⟩)
              ext i; fin_cases i; simp [hwact t₀, ht0_neg1]
            let u : ℂˣ := Units.mk0 (A.1 1 0 / A.1 0 1) (div_ne_zero hA10_ne hA01_ne)
            have heq : (QuotientGroup.mk A : PGL2C) =
                QuotientGroup.mk gl2Swap * QuotientGroup.mk (gl2Diag u) := by
              rw [← QuotientGroup.mk_mul]
              refine hmk_eq_of_mul_diag A (gl2Swap * gl2Diag u) (Units.mk0 (A.1 0 1) hA01_ne) ?_
              ext i j; fin_cases i <;> fin_cases j <;>
                (simp [gl2Swap, gl2Diag, u, Matrix.mul_apply, hA00, hA11,
                  Matrix.diagonal]; try field_simp [hA01_ne, hA10_ne])
            rw [heq]
            exact Subgroup.mul_mem _ hSw_mem
              (Subgroup.subset_closure (Or.inl (Or.inl ⟨fun _ => u, rfl⟩)))
    · -- closure S ≤ C_H(t₀)
      rw [Subgroup.closure_le]
      rintro u ((⟨t, rfl⟩ | ⟨α, hαR, hαt₀, c, rfl⟩) | ⟨w, hw_fix, rfl⟩)
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro _ rfl
        change QuotientGroup.mk (gl2Diag (t₀ 0)) * QuotientGroup.mk (gl2Diag (t 0)) =
          QuotientGroup.mk (gl2Diag (t 0)) * QuotientGroup.mk (gl2Diag (t₀ 0))
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]; congr 1
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Diag]; ring
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro _ rfl
        simp only [pgl2RootDatum, Finset.mem_insert, Finset.mem_singleton] at hαR
        rcases hαR with rfl | rfl
        · simp only [evalChar, Fin.prod_univ_one, zpow_one] at hαt₀
          simp only [pgl2_rootSubgroup, ↓reduceIte]
          change QuotientGroup.mk (gl2Diag (t₀ 0)) * QuotientGroup.mk (gl2Upper c) =
            QuotientGroup.mk (gl2Upper c) * QuotientGroup.mk (gl2Diag (t₀ 0))
          rw [hαt₀, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]; congr 1
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Diag, gl2Upper]
        · simp only [evalChar, Fin.prod_univ_one, zpow_neg_one, inv_eq_one] at hαt₀
          simp only [pgl2_rootSubgroup, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
          change QuotientGroup.mk (gl2Diag (t₀ 0)) * QuotientGroup.mk (gl2Lower c) =
            QuotientGroup.mk (gl2Lower c) * QuotientGroup.mk (gl2Diag (t₀ 0))
          rw [hαt₀, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]; congr 1
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Diag, gl2Lower]
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro _ rfl
        split_ifs with hw1
        · simp
        · rcases gl1_eq_one_or_neg_one w.1 with h1 | hneg
          · exact absurd h1 hw1
          · have ht0_inv : (t₀ 0)⁻¹ = t₀ 0 := by
              have h := congr_fun hw_fix 0
              simpa [weylAct, hneg, evalChar, Matrix.mulVec, dotProduct] using h
            change QuotientGroup.mk (gl2Diag (t₀ 0)) * QuotientGroup.mk gl2Swap =
              QuotientGroup.mk gl2Swap * QuotientGroup.mk (gl2Diag (t₀ 0))
            rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
            have hsq : (t₀ 0 : ℂ) * (t₀ 0 : ℂ) = 1 := by
              have h1 : t₀ 0 * t₀ 0 = 1 := by
                calc t₀ 0 * t₀ 0 = (t₀ 0)⁻¹ * t₀ 0 := by rw [ht0_inv]
                  _ = 1 := inv_mul_cancel _
              exact congr_arg Units.val h1
            refine hmk_eq_of_mul_diag (gl2Diag (t₀ 0) * gl2Swap)
              (gl2Swap * gl2Diag (t₀ 0)) (t₀ 0) ?_
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [gl2Swap, gl2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, hsq]

lemma part3_pgl2_witness :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (r : ℕ) (H : Type) (_ : Group H)
      (hH : ConnectedReductiveGroup k r H) (t₀ : Torus k r) (R₀ : RootDatum r),
      IsCentralizerRootDatum hH.rootDatum R₀ t₀ ∧
      R₀.torsionOrder = 1 ∧
      centerComponentCount hH t₀ = 2 := by
  let t₀ : Torus ℂ 1 := fun _ => (-1 : ℂˣ)
  obtain ⟨R₀, hR₀⟩ := exists_centralizerRootDatum pgl2RootDatum t₀
  have hR₀_empty : R₀.roots = ∅ := by
    ext α
    simp only [Finset.notMem_empty, iff_false]
    intro hα
    have ⟨hαR, hαt⟩ := (hR₀.1 α).mp hα
    simp only [pgl2RootDatum, Finset.mem_insert, Finset.mem_singleton] at hαR
    rcases hαR with rfl | rfl
    · simp [evalChar, t₀] at hαt
    · simp [evalChar, t₀] at hαt
  have htors1 : R₀.torsionOrder = 1 := by
    have hlat : R₀.rootLattice = ⊥ := by
      simp [RootDatum.rootLattice, hR₀_empty]
    have hsub : {q : (Fin 1 → ℤ) ⧸ R₀.rootLattice | ∃ n : ℕ, 0 < n ∧ n • q = 0} = {0} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hn, hnq⟩
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hlat,
            AddSubgroup.mem_bot] at hnq
          have hx0 : x = 0 := by
            ext i
            have hi := congr_fun hnq i
            simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
            exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
          rw [hx0]; rfl
      · rintro rfl; exact ⟨1, Nat.one_pos, by simp⟩
    change Nat.card {q : (Fin 1 → ℤ) ⧸ R₀.rootLattice | ∃ n : ℕ, 0 < n ∧ n • q = 0} = 1
    rw [hsub, Nat.card_unique]
  -- Compute L = 2ℤ on Fin 1 → ℤ, so V(L) = {1, -1} and V(sat L) = {1}, giving card 2.
  let Wg := weylStabilizer pgl2RootDatum t₀
  let L : AddSubgroup (Fin 1 → ℤ) :=
    R₀.rootLattice ⊔
      AddSubgroup.closure {y : Fin 1 → ℤ | ∃ w ∈ Wg, ∃ x : Fin 1 → ℤ, y = w.1.mulVec x - x}
  have hEq := centerInTorus_eq_torusSubgroup pgl2ConnectedReductive t₀ R₀ hR₀
  have hneg1_Wg : reflGL (fun _ => 1) (fun _ => 2) (by simp [dotInt]) ∈ Wg := by
    refine ⟨reflGL_mem_weylGroup pgl2RootDatum (fun _ => 1) (by simp [pgl2RootDatum]), ?_⟩
    funext i; fin_cases i
    simp [weylAct, reflGL, evalChar, Matrix.mulVec, dotProduct, t₀]
  have hL_char : ∀ x : Fin 1 → ℤ, x ∈ L ↔ Even (x 0) := by
    intro x
    constructor
    · intro hx
      have hsub : L ≤ {z : Fin 1 → ℤ | Even (z 0)} := by
        -- Prove directly via AddSubgroup
        let Ev : AddSubgroup (Fin 1 → ℤ) :=
          { carrier := {z | Even (z 0)}
            add_mem' := fun h₁ h₂ => Even.add h₁ h₂
            zero_mem' := ⟨0, rfl⟩
            neg_mem' := fun h₁ => Even.neg h₁ }
        change L ≤ Ev
        rw [sup_le_iff]
        refine ⟨by simp [RootDatum.rootLattice, hR₀_empty], ?_⟩
        rw [AddSubgroup.closure_le]
        rintro _ ⟨w, _, y, rfl⟩
        rcases gl1_eq_one_or_neg_one w with rfl | hneg
        · simp [Ev]
        · refine ⟨-y 0, ?_⟩
          simp [hneg, dotProduct]; ring
      exact hsub hx
    · rintro ⟨m, hm⟩
      have h1 : x = (reflGL (fun _ => 1) (fun _ => 2) (by simp [dotInt])).1.mulVec (fun _ => -m) -
          (fun _ => -m) := by
        ext i; fin_cases i
        change x 0 = _
        simp [reflGL, Matrix.mulVec, dotProduct]
        linarith
      rw [h1]
      exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨_, hneg1_Wg, fun _ => -m, rfl⟩)
  have hsatL : satSubmodule L.toIntSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨2, by norm_num, ?_⟩
    change (2 : ℤ) • x ∈ L
    rw [hL_char]
    exact ⟨x 0, by simp [two_mul]⟩
  have hVL : ∀ t : Torus ℂ 1, t ∈ torusSubgroup ℂ L ↔ t = 1 ∨ t = fun _ => (-1 : ℂˣ) := by
    intro t
    constructor
    · intro ht
      have h2 := ht (fun _ => 2) ((hL_char _).mpr ⟨1, by norm_num⟩)
      simp only [evalChar, Fin.prod_univ_one, zpow_ofNat] at h2
      have hsq : (t 0 : ℂ) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
      have hfac : ((t 0 : ℂ) - 1) * ((t 0 : ℂ) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h1
      · left; funext i; fin_cases i; change t 0 = 1; exact Units.ext (sub_eq_zero.mp h1)
      · right; funext i; fin_cases i; change t 0 = -1
        exact Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination h1)
    · rintro (rfl | rfl) x hx
      · exact evalChar_one_torus x
      · rcases (hL_char x).mp hx with ⟨m, hm⟩
        simp only [evalChar, Fin.prod_univ_one, hm, ← two_mul, zpow_mul]
        have : ((-1 : ℂˣ) ^ (2 : ℤ)) = 1 := by apply Units.ext; norm_num
        rw [this, one_zpow]
  have hVsat : torusSubgroup ℂ (satSubmodule L.toIntSubmodule).toAddSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    ext i; fin_cases i
    have h1 := ht (Pi.single 0 (1 : ℤ)) (by rw [hsatL]; trivial)
    simpa [evalChar_single] using h1
  obtain ⟨_, ⟨eqCC⟩, _⟩ := torusSubgroup_component_group ℂ L
  have hcard2 : centerComponentCount pgl2ConnectedReductive t₀ = 2 := by
    have hgoal : ∀ V : Subgroup (Torus ℂ 1), V = torusSubgroup ℂ L →
        Nat.card (@ConnectedComponents V
          (TopologicalSpace.induced Subtype.val (zariskiTopology ℂ 1))) = 2 := by
      rintro V rfl
      rw [Nat.card_congr eqCC]
      have hV0_bot : (torusSubgroup ℂ (satSubmodule L.toIntSubmodule).toAddSubgroup).subgroupOf
          (torusSubgroup ℂ L) = ⊥ := by
        rw [hVsat, Subgroup.bot_subgroupOf]
      rw [hV0_bot, Nat.card_congr (QuotientGroup.quotientBot.toEquiv)]
      -- torusSubgroup ℂ L has exact cardinality 2: {1, fun _ => -1}!
      have hne : (1 : Torus ℂ 1) ≠ fun _ => (-1 : ℂˣ) := by
        intro h
        have h0 := congr_arg Units.val (congr_fun h 0)
        norm_num at h0
      let e2 : torusSubgroup ℂ L ≃ Bool :=
        { toFun := fun t => decide (t.1 = 1)
          invFun := fun b => if b then ⟨1, (hVL 1).mpr (Or.inl rfl)⟩
            else ⟨fun _ => -1, (hVL _).mpr (Or.inr rfl)⟩
          left_inv := fun ⟨t, ht⟩ => by
            rcases (hVL t).mp ht with rfl | rfl
            · simp
            · simp [hne.symm]
          right_inv := fun b => by
            cases b
            · simp [hne.symm]
            · simp }
      rw [Nat.card_congr e2]
      simp
    exact hgoal (centerInTorus pgl2ConnectedReductive t₀) hEq
  exact ⟨ℂ, inferInstance, inferInstance, 1, PGL2C, inferInstance,
    pgl2ConnectedReductive, t₀, R₀, hR₀, htors1, hcard2⟩

theorem full_solution :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (r : ℕ) (H : Type) [Group H]
        (hH : ConnectedReductiveGroup k r H) (t₀ : Torus k r),
      Nonempty (centerInTorus hH t₀ ≃* Subgroup.center (centralizerSubgroup hH t₀)) ∧
      (∃ Z0 : Subgroup (centerInTorus hH t₀),
        Z0.carrier =
          @connectedComponent (centerInTorus hH t₀) (centerZariskiTopology hH t₀) 1 ∧
        Nonempty (@ConnectedComponents (centerInTorus hH t₀) (centerZariskiTopology hH t₀) ≃
          (centerInTorus hH t₀) ⧸ Z0)) ∧
      (∃ R₀ : RootDatum r, IsCentralizerRootDatum hH.rootDatum R₀ t₀) ∧
      (∀ R₀ : RootDatum r, IsCentralizerRootDatum hH.rootDatum R₀ t₀ →
        centerComponentCount hH t₀ ≤ boundFromCentralizerRootDatum R₀ ∧
        centerComponentCount hH t₀ ≤
          R₀.torsionOrder * (Nat.card hH.rootDatum.weylGroup) ^ R₀.torusRank)) ∧
    (∀ (r : ℕ) (R : RootDatum r), ∃ B : ℕ,
      ∀ (k : Type) [Field k] [IsAlgClosed k] (H : Type) [Group H]
        (hH : ConnectedReductiveGroup k r H),
        hH.rootDatum = R → ∀ t₀ : Torus k r, centerComponentCount hH t₀ ≤ B) ∧
    (∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (r : ℕ) (H : Type) (_ : Group H)
        (hH : ConnectedReductiveGroup k r H) (t₀ : Torus k r) (R₀ : RootDatum r),
      IsCentralizerRootDatum hH.rootDatum R₀ t₀ ∧
      R₀.torsionOrder = 1 ∧
      centerComponentCount hH t₀ = 2) :=
  ⟨part1_bounds, part2_uniform_ambient_bound, part3_pgl2_witness⟩

end OMA.P_mo_357763

theorem OMA.solution : type_of% @OMA.S_mo_357763.main :=
  OMA.P_mo_357763.full_solution
