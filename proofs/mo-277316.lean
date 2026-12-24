import OMAStatements.S_mo_277316

/-!
# Disproof of the proposed module equivalence for `D(A, B, η)` (MathOverflow 277316)

We disprove the equivalence conjectured in the edit to MathOverflow 277316 in every universe `u`.
Let `k` be the field `ℚ` lifted to `Type u`, let `A` be Sweedler's four-dimensional Hopf algebra
over `k` with basis `{1, g, x, gx}` (`g² = 1`, `x² = 0`, `gx = -xg`, `Δ(g) = g ⊗ g`,
`Δ(x) = x ⊗ 1 + g ⊗ x`), let `B = (A*)ᵐᵒᵖ` be its dual-opposite Hopf algebra with dual basis
`{f₀, f₁, f₂, f₃}`, and let `η : A ⊗[k] B →ₗ[k] k` be the canonical evaluation skew-Hopf pairing,
so that `D(A, B, η)` is Drinfeld's 16-dimensional quantum double `D(A)`.

Define a purely categorical notion of simple object (preserved by every equivalence of categories,
without assuming `k`-linearity or compatibility with forgetful functors): `X` is non-zero and every
monomorphism `Y ⟶ X` either has `Y` zero or is an isomorphism.

1. In `QuantumDoubleMod η`, we exhibit three pairwise non-isomorphic simple objects: two
   one-dimensional modules `S₁`, `S₂` (distinguished by the central-on-simples action of `f₀`) and
   one two-dimensional simple module `S₃` (distinguished from `S₁` and `S₂` by vector-space
   dimension).
2. In `CompatibleMod η`, combining the compatibility identities for `(x, f₂)` and `(gx, f₃)` forces
   `g · (m · f₀) = m · f₀` for every `m`, and combining `(x, f₃)` with `(gx, f₂)` forces
   `g · (m · f₁) = -(m · f₁)` (collapsing the representing algebra from dimension 16 to dimension
   8). Together with the remaining nilpotent identities `(x · m) · f₃ = x · (m · f₂)` and
   `(x · m) · f₂ = x · (m · f₃)`, every non-zero object of `CompatibleMod η` admits a non-zero
   monomorphism from one of two one-dimensional objects `T₊`, `T₋`, so every simple object is
   isomorphic to `T₊` or `T₋`.

By the pigeonhole principle (three pairwise non-isomorphic simple objects cannot map into at most
two isomorphism classes), `QuantumDoubleMod η` and `CompatibleMod η` are not equivalent.
-/

namespace Mo277316Disproof

open CategoryTheory CategoryTheory.Limits Coalgebra HopfAlgebra TensorProduct
open OMA.S_mo_277316

universe u

/-! ## Section 1: Purely categorical simple-object count invariant -/

private def IsCatSimple {C : Type*} [Category C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ (Y : C) (f : Y ⟶ X), Mono f → IsZero Y ∨ IsIso f

private lemma equiv_map_isZero {C D : Type*} [Category C] [Category D]
    (E : C ≌ D) {X : C} (hX : IsZero X) : IsZero (E.functor.obj X) :=
  ⟨fun Y => ⟨⟨(E.toAdjunction.homEquiv X Y).symm (hX.to_ (E.inverse.obj Y))⟩, fun _ =>
      (E.toAdjunction.homEquiv X Y).injective (hX.eq_of_src _ _)⟩,
    fun Y => ⟨⟨(E.symm.toAdjunction.homEquiv Y X) (hX.from_ (E.inverse.obj Y))⟩, fun _ =>
      (E.symm.toAdjunction.homEquiv Y X).symm.injective (hX.eq_of_tgt _ _)⟩⟩

private lemma isCatSimple_map {C D : Type*} [Category C] [Category D]
    (E : C ≌ D) {X : C} (hX : IsCatSimple X) : IsCatSimple (E.functor.obj X) := by
  refine ⟨fun hz => hX.1 (IsZero.of_iso (equiv_map_isZero E.symm hz) (E.unitIso.app X)), ?_⟩
  intro Y f hf
  have : Mono f := hf
  let g : E.inverse.obj Y ⟶ X := E.inverse.map f ≫ (E.unitIso.app X).inv
  have hg : Mono g := mono_comp _ _
  rcases hX.2 (E.inverse.obj Y) g hg with hY | hIso
  · exact Or.inl (IsZero.of_iso (equiv_map_isZero E hY) (E.counitIso.app Y).symm)
  · have : IsIso g := hIso
    have hmap : E.inverse.map f = g ≫ (E.unitIso.app X).hom := by simp [g]
    have : IsIso (E.inverse.map f) := by rw [hmap]; infer_instance
    have hf_eq : f = (E.counitIso.app Y).inv ≫ E.functor.map (E.inverse.map f) ≫
        (E.counitIso.app (E.functor.obj X)).hom := by simp
    refine Or.inr ?_
    rw [hf_eq]
    infer_instance

private lemma no_equiv_three_two {C D : Type*} [Category C] [Category D]
    (E : C ≌ D) (S₁ S₂ S₃ : C)
    (h₁ : IsCatSimple S₁) (h₂ : IsCatSimple S₂) (h₃ : IsCatSimple S₃)
    (h12 : IsEmpty (S₁ ≅ S₂)) (h13 : IsEmpty (S₁ ≅ S₃)) (h23 : IsEmpty (S₂ ≅ S₃))
    (T₁ T₂ : D)
    (hT : ∀ M : D, IsCatSimple M → Nonempty (M ≅ T₁) ∨ Nonempty (M ≅ T₂)) : False := by
  have pull : ∀ {X Y : C}, (E.functor.obj X ≅ E.functor.obj Y) → (X ≅ Y) :=
    fun e => E.unitIso.app _ ≪≫ E.inverse.mapIso e ≪≫ (E.unitIso.app _).symm
  rcases hT _ (isCatSimple_map E h₁) with h1 | h1 <;>
    rcases hT _ (isCatSimple_map E h₂) with h2 | h2
  · exact h12.false (pull (h1.some ≪≫ h2.some.symm))
  · rcases hT _ (isCatSimple_map E h₃) with h3 | h3
    · exact h13.false (pull (h1.some ≪≫ h3.some.symm))
    · exact h23.false (pull (h2.some ≪≫ h3.some.symm))
  · rcases hT _ (isCatSimple_map E h₃) with h3 | h3
    · exact h23.false (pull (h2.some ≪≫ h3.some.symm))
    · exact h13.false (pull (h1.some ≪≫ h3.some.symm))
  · exact h12.false (pull (h1.some ≪≫ h2.some.symm))

/-! ## Section 2: Universe-lifted field `ℚ` -/

private structure QField : Type u where
  val : ℚ

private lemma QField.ext {a b : QField.{u}} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private lemma QField.val_injective : Function.Injective (QField.val : QField.{u} → ℚ) :=
  fun _ _ => QField.ext

private instance : Zero QField.{u} := ⟨⟨0⟩⟩
private instance : One QField.{u} := ⟨⟨1⟩⟩
private instance : Add QField.{u} := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance : Neg QField.{u} := ⟨fun a => ⟨-a.val⟩⟩
private instance : Sub QField.{u} := ⟨fun a b => ⟨a.val - b.val⟩⟩
private instance : Mul QField.{u} := ⟨fun a b => ⟨a.val * b.val⟩⟩
private instance : Inv QField.{u} := ⟨fun a => ⟨a.val⁻¹⟩⟩
private instance : Div QField.{u} := ⟨fun a b => ⟨a.val / b.val⟩⟩
private instance : SMul ℕ QField.{u} := ⟨fun n a => ⟨n • a.val⟩⟩
private instance : SMul ℤ QField.{u} := ⟨fun n a => ⟨n • a.val⟩⟩
private instance : SMul ℚ≥0 QField.{u} := ⟨fun q a => ⟨q • a.val⟩⟩
private instance : SMul ℚ QField.{u} := ⟨fun q a => ⟨q • a.val⟩⟩
private instance : Pow QField.{u} ℕ := ⟨fun a n => ⟨a.val ^ n⟩⟩
private instance : Pow QField.{u} ℤ := ⟨fun a n => ⟨a.val ^ n⟩⟩
private instance : NatCast QField.{u} := ⟨fun n => ⟨n⟩⟩
private instance : IntCast QField.{u} := ⟨fun n => ⟨n⟩⟩
private instance : NNRatCast QField.{u} := ⟨fun q => ⟨q⟩⟩
private instance : RatCast QField.{u} := ⟨fun q => ⟨q⟩⟩

private noncomputable instance : Field QField.{u} :=
  QField.val_injective.field QField.val
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private lemma two_ne_zero_Q : (2 : QField.{u}) ≠ 0 := by
  intro h
  have hv : (2 : ℚ) = 0 := congrArg QField.val h
  norm_num at hv

/-! ## Section 3: Sweedler's 4-dimensional Hopf algebra `H4` and dual-opposite `B4` -/

private structure H4 : Type u where
  c : Fin 4 → QField.{u}

private lemma H4.ext {a b : H4.{u}} (h : ∀ i, a.c i = b.c i) : a = b := by
  cases a; cases b; exact congrArg H4.mk (funext h)

private instance : Zero H4.{u} := ⟨⟨0⟩⟩
private instance : Add H4.{u} := ⟨fun a b => ⟨a.c + b.c⟩⟩
private instance : Neg H4.{u} := ⟨fun a => ⟨-a.c⟩⟩
private instance : Sub H4.{u} := ⟨fun a b => ⟨a.c - b.c⟩⟩
private noncomputable instance : SMul ℕ H4.{u} := ⟨fun n a => ⟨n • a.c⟩⟩
private noncomputable instance : SMul ℤ H4.{u} := ⟨fun n a => ⟨n • a.c⟩⟩
private instance : SMul QField.{u} H4.{u} := ⟨fun r a => ⟨r • a.c⟩⟩

private def h4One : H4.{u} := ⟨fun j => if j = 0 then 1 else 0⟩
private instance : One H4.{u} := ⟨h4One⟩

private def h4Mul (a b : H4.{u}) : H4.{u} :=
  ⟨![a.c 0 * b.c 0 + a.c 1 * b.c 1,
     a.c 0 * b.c 1 + a.c 1 * b.c 0,
     a.c 0 * b.c 2 + a.c 2 * b.c 0 + a.c 1 * b.c 3 - a.c 3 * b.c 1,
     a.c 0 * b.c 3 + a.c 3 * b.c 0 + a.c 1 * b.c 2 - a.c 2 * b.c 1]⟩

private instance : Mul H4.{u} := ⟨h4Mul⟩

private def h4NatCast (n : ℕ) : H4.{u} := ⟨fun j => if j = 0 then (n : QField.{u}) else 0⟩
private def h4IntCast (n : ℤ) : H4.{u} := ⟨fun j => if j = 0 then (n : QField.{u}) else 0⟩
private instance : NatCast H4.{u} := ⟨h4NatCast⟩
private instance : IntCast H4.{u} := ⟨h4IntCast⟩

private noncomputable instance : AddCommGroup H4.{u} where
  add_assoc _ _ _ := H4.ext fun _ => add_assoc _ _ _
  zero_add _ := H4.ext fun _ => zero_add _
  add_zero _ := H4.ext fun _ => add_zero _
  add_comm _ _ := H4.ext fun _ => add_comm _ _
  neg_add_cancel _ := H4.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := H4.ext fun _ => sub_eq_add_neg _ _
  nsmul n a := n • a
  nsmul_zero _ := H4.ext fun _ => zero_nsmul _
  nsmul_succ n _ := H4.ext fun _ => succ_nsmul _ n
  zsmul n a := n • a
  zsmul_zero' _ := H4.ext fun _ => zero_zsmul _
  zsmul_succ' n _ := H4.ext fun _ => SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := H4.ext fun _ => SubNegMonoid.zsmul_neg' n _

@[simp] private lemma H4.zero_c (i : Fin 4) : (0 : H4.{u}).c i = 0 := rfl
@[simp] private lemma H4.add_c (a b : H4.{u}) (i : Fin 4) : (a + b).c i = a.c i + b.c i := rfl
@[simp] private lemma H4.neg_c (a : H4.{u}) (i : Fin 4) : (-a).c i = -a.c i := rfl
@[simp] private lemma H4.sub_c (a b : H4.{u}) (i : Fin 4) : (a - b).c i = a.c i - b.c i := rfl
@[simp] private lemma H4.smul_c (r : QField.{u}) (a : H4.{u}) (i : Fin 4) :
    (r • a).c i = r * a.c i := rfl
private lemma H4.one_c (i : Fin 4) : (1 : H4.{u}).c i = if i = 0 then 1 else 0 := rfl
private lemma H4.mul_def (a b : H4.{u}) : a * b = h4Mul a b := rfl

private noncomputable instance : Ring H4.{u} where
  __ := (inferInstance : AddCommGroup H4.{u})
  left_distrib a b d := H4.ext fun i => by
    fin_cases i <;> simp [H4.mul_def, h4Mul] <;> ring
  right_distrib a b d := H4.ext fun i => by
    fin_cases i <;> simp [H4.mul_def, h4Mul] <;> ring
  zero_mul a := H4.ext fun i => by
    fin_cases i <;> simp [H4.mul_def, h4Mul]
  mul_zero a := H4.ext fun i => by
    fin_cases i <;> simp [H4.mul_def, h4Mul]
  mul_assoc a b d := H4.ext fun i => by
    fin_cases i <;> simp [H4.mul_def, h4Mul] <;> ring
  one_mul a := H4.ext fun i => by
    fin_cases i <;> simp [H4.mul_def, h4Mul, H4.one_c]
  mul_one a := H4.ext fun i => by
    fin_cases i <;> simp [H4.mul_def, h4Mul, H4.one_c]
  natCast := h4NatCast
  natCast_zero := H4.ext fun i => by fin_cases i <;> simp [h4NatCast]
  natCast_succ n := H4.ext fun i => by fin_cases i <;> simp [h4NatCast, H4.one_c]
  intCast := h4IntCast
  intCast_ofNat n := H4.ext fun i => by fin_cases i <;> rfl
  intCast_negSucc n := H4.ext fun i => by
    change (h4IntCast _).c i = -(h4NatCast _).c i
    fin_cases i <;> simp [h4IntCast, h4NatCast, Int.negSucc_eq]

private noncomputable instance : Module QField.{u} H4.{u} where
  one_smul _ := H4.ext fun _ => one_mul _
  mul_smul _ _ _ := H4.ext fun _ => mul_assoc _ _ _
  smul_zero _ := H4.ext fun _ => mul_zero _
  smul_add _ _ _ := H4.ext fun _ => mul_add _ _ _
  add_smul _ _ _ := H4.ext fun _ => add_mul _ _ _
  zero_smul _ := H4.ext fun _ => zero_mul _

private noncomputable instance : Algebra QField.{u} H4.{u} :=
  Algebra.ofModule
    (fun r a b => H4.ext fun i => by
      fin_cases i <;> simp [H4.mul_def, h4Mul] <;> ring)
    (fun r a b => H4.ext fun i => by
      fin_cases i <;> simp [H4.mul_def, h4Mul] <;> ring)

private def eA (i : Fin 4) : H4.{u} :=
  ⟨fun j => if j = i then 1 else 0⟩

private lemma h4_decomp (a : H4.{u}) :
    a = a.c 0 • eA 0 + a.c 1 • eA 1 + a.c 2 • eA 2 + a.c 3 • eA 3 :=
  H4.ext fun i => by fin_cases i <;> simp [eA]

private def h4Coord (i : Fin 4) : H4.{u} →ₗ[QField.{u}] QField.{u} where
  toFun a := a.c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma h4Coord_eA (i j : Fin 4) :
    h4Coord.{u} i (eA j) = if i = j then 1 else 0 := by
  simp [h4Coord, eA, eq_comm]

private noncomputable def h4Comul : H4.{u} →ₗ[QField.{u}] H4.{u} ⊗[QField.{u}] H4.{u} :=
  (h4Coord 0).smulRight (eA 0 ⊗ₜ eA 0) +
  (h4Coord 1).smulRight (eA 1 ⊗ₜ eA 1) +
  (h4Coord 2).smulRight (eA 2 ⊗ₜ eA 0 + eA 1 ⊗ₜ eA 2) +
  (h4Coord 3).smulRight (eA 3 ⊗ₜ eA 1 + eA 0 ⊗ₜ eA 3)

private noncomputable def h4Counit : H4.{u} →ₗ[QField.{u}] QField.{u} :=
  h4Coord 0 + h4Coord 1

@[simp] private lemma h4Counit_eA (i : Fin 4) :
    h4Counit.{u} (eA i) = if i = 0 ∨ i = 1 then 1 else 0 := by
  fin_cases i <;> simp [h4Counit, h4Coord_eA]

private lemma h4Comul_e0 : h4Comul (eA.{u} 0) = eA 0 ⊗ₜ eA 0 := by
  simp [h4Comul, h4Coord_eA]
private lemma h4Comul_e1 : h4Comul (eA.{u} 1) = eA 1 ⊗ₜ eA 1 := by
  simp [h4Comul, h4Coord_eA]
private lemma h4Comul_e2 : h4Comul (eA.{u} 2) = eA 2 ⊗ₜ eA 0 + eA 1 ⊗ₜ eA 2 := by
  simp [h4Comul, h4Coord_eA]
private lemma h4Comul_e3 : h4Comul (eA.{u} 3) = eA 3 ⊗ₜ eA 1 + eA 0 ⊗ₜ eA 3 := by
  simp [h4Comul, h4Coord_eA]

private lemma h4_linear_eq {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (f g : H4.{u} →ₗ[QField.{u}] V) (h : ∀ i : Fin 4, f (eA i) = g (eA i)) : f = g := by
  ext a
  rw [h4_decomp a]
  simp [h 0, h 1, h 2, h 3]

private lemma eA_zero_eq_one : eA.{u} 0 = 1 := rfl

private def eAMulTable : Fin 4 → Fin 4 → H4.{u}
  | 0, k => eA k
  | 1, 0 => eA 1
  | 1, 1 => eA 0
  | 1, 2 => eA 3
  | 1, 3 => eA 2
  | 2, 0 => eA 2
  | 2, 1 => -eA 3
  | 2, 2 => 0
  | 2, 3 => 0
  | 3, 0 => eA 3
  | 3, 1 => -eA 2
  | 3, 2 => 0
  | 3, 3 => 0

private lemma eA_mul (i j : Fin 4) : eA.{u} i * eA.{u} j = eAMulTable i j := by
  fin_cases i <;> fin_cases j <;> apply H4.ext <;> intro k <;> fin_cases k <;>
    simp [H4.mul_def, h4Mul, eAMulTable, eA]

private noncomputable instance : Coalgebra QField.{u} H4.{u} where
  comul := h4Comul
  counit := h4Counit
  coassoc := h4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3, tmul_add, add_tmul, add_assoc]
  rTensor_counit_comp_comul := h4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3]
  lTensor_counit_comp_comul := h4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3]

private noncomputable instance : Bialgebra QField.{u} H4.{u} where
  counit_one := h4Counit_eA 0
  mul_compr₂_counit := h4_linear_eq _ _ fun i => h4_linear_eq _ _ fun j => by
    fin_cases i <;> fin_cases j <;>
      simp [Coalgebra.counit, eA_mul, eAMulTable]
  comul_one := h4Comul_e0
  mul_compr₂_comul := h4_linear_eq _ _ fun i => h4_linear_eq _ _ fun j => by
    change h4Comul (eA i * eA j) = h4Comul (eA i) * h4Comul (eA j)
    fin_cases i <;> fin_cases j <;>
      simp [eA_mul, eAMulTable, h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3,
        add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, neg_tmul, tmul_neg] <;>
      try abel_nf

private noncomputable def h4Antipode : H4.{u} →ₗ[QField.{u}] H4.{u} :=
  (h4Coord 0).smulRight (eA 0) +
  (h4Coord 1).smulRight (eA 1) +
  (h4Coord 2).smulRight (-eA 3) +
  (h4Coord 3).smulRight (eA 2)

private lemma h4Antipode_eA (i : Fin 4) : h4Antipode (eA.{u} i) =
    match i with
    | 0 => eA 0
    | 1 => eA 1
    | 2 => -eA 3
    | 3 => eA 2 := by
  fin_cases i <;> simp [h4Antipode, h4Coord_eA]

private noncomputable instance : HopfAlgebra QField.{u} H4.{u} where
  antipode := h4Antipode
  mul_antipode_rTensor_comul := h4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [Coalgebra.comul, Coalgebra.counit, h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3,
        h4Antipode_eA, eA_mul, eAMulTable, Algebra.linearMap_apply,
        Algebra.algebraMap_eq_smul_one, ← eA_zero_eq_one]
  mul_antipode_lTensor_comul := h4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [Coalgebra.comul, Coalgebra.counit, h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3,
        h4Antipode_eA, eA_mul, eAMulTable, Algebra.linearMap_apply,
        Algebra.algebraMap_eq_smul_one, ← eA_zero_eq_one]

/-! ### The dual-opposite Hopf algebra `B4 = (H4*)ᵐᵒᵖ` -/

private structure B4 : Type u where
  c : Fin 4 → QField.{u}

private lemma B4.ext {a b : B4.{u}} (h : ∀ i, a.c i = b.c i) : a = b := by
  cases a; cases b; exact congrArg B4.mk (funext h)

private instance : Zero B4.{u} := ⟨⟨0⟩⟩
private instance : Add B4.{u} := ⟨fun a b => ⟨a.c + b.c⟩⟩
private instance : Neg B4.{u} := ⟨fun a => ⟨-a.c⟩⟩
private instance : Sub B4.{u} := ⟨fun a b => ⟨a.c - b.c⟩⟩
private noncomputable instance : SMul ℕ B4.{u} := ⟨fun n a => ⟨n • a.c⟩⟩
private noncomputable instance : SMul ℤ B4.{u} := ⟨fun n a => ⟨n • a.c⟩⟩
private instance : SMul QField.{u} B4.{u} := ⟨fun r a => ⟨r • a.c⟩⟩

private def b4One : B4.{u} := ⟨fun j => if j = 0 ∨ j = 1 then 1 else 0⟩
private instance : One B4.{u} := ⟨b4One⟩

private def b4Mul (v w : B4.{u}) : B4.{u} :=
  ⟨![v.c 0 * w.c 0,
     v.c 1 * w.c 1,
     v.c 0 * w.c 2 + v.c 2 * w.c 1,
     v.c 1 * w.c 3 + v.c 3 * w.c 0]⟩

private instance : Mul B4.{u} := ⟨b4Mul⟩
private def b4NatCast (n : ℕ) : B4.{u} :=
  ⟨fun j => if j = 0 ∨ j = 1 then (n : QField.{u}) else 0⟩
private def b4IntCast (n : ℤ) : B4.{u} :=
  ⟨fun j => if j = 0 ∨ j = 1 then (n : QField.{u}) else 0⟩
private instance : NatCast B4.{u} := ⟨b4NatCast⟩
private instance : IntCast B4.{u} := ⟨b4IntCast⟩

private noncomputable instance : AddCommGroup B4.{u} where
  add_assoc _ _ _ := B4.ext fun _ => add_assoc _ _ _
  zero_add _ := B4.ext fun _ => zero_add _
  add_zero _ := B4.ext fun _ => add_zero _
  add_comm _ _ := B4.ext fun _ => add_comm _ _
  neg_add_cancel _ := B4.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := B4.ext fun _ => sub_eq_add_neg _ _
  nsmul n a := n • a
  nsmul_zero _ := B4.ext fun _ => zero_nsmul _
  nsmul_succ n _ := B4.ext fun _ => succ_nsmul _ n
  zsmul n a := n • a
  zsmul_zero' _ := B4.ext fun _ => zero_zsmul _
  zsmul_succ' n _ := B4.ext fun _ => SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := B4.ext fun _ => SubNegMonoid.zsmul_neg' n _

@[simp] private lemma B4.zero_c (i : Fin 4) : (0 : B4.{u}).c i = 0 := rfl
@[simp] private lemma B4.add_c (a b : B4.{u}) (i : Fin 4) : (a + b).c i = a.c i + b.c i := rfl
@[simp] private lemma B4.neg_c (a : B4.{u}) (i : Fin 4) : (-a).c i = -a.c i := rfl
@[simp] private lemma B4.sub_c (a b : B4.{u}) (i : Fin 4) : (a - b).c i = a.c i - b.c i := rfl
@[simp] private lemma B4.smul_c (r : QField.{u}) (a : B4.{u}) (i : Fin 4) :
    (r • a).c i = r * a.c i := rfl
private lemma B4.one_c (i : Fin 4) : (1 : B4.{u}).c i = if i = 0 ∨ i = 1 then 1 else 0 := rfl
private lemma B4.mul_def (a b : B4.{u}) : a * b = b4Mul a b := rfl

private noncomputable instance : Ring B4.{u} where
  __ := (inferInstance : AddCommGroup B4.{u})
  left_distrib a b d := B4.ext fun i => by
    fin_cases i <;> simp [B4.mul_def, b4Mul] <;> ring
  right_distrib a b d := B4.ext fun i => by
    fin_cases i <;> simp [B4.mul_def, b4Mul] <;> ring
  zero_mul a := B4.ext fun i => by
    fin_cases i <;> simp [B4.mul_def, b4Mul]
  mul_zero a := B4.ext fun i => by
    fin_cases i <;> simp [B4.mul_def, b4Mul]
  mul_assoc a b d := B4.ext fun i => by
    fin_cases i <;> simp [B4.mul_def, b4Mul] <;> ring
  one_mul a := B4.ext fun i => by
    fin_cases i <;> simp [B4.mul_def, b4Mul, B4.one_c]
  mul_one a := B4.ext fun i => by
    fin_cases i <;> simp [B4.mul_def, b4Mul, B4.one_c]
  natCast := b4NatCast
  natCast_zero := B4.ext fun i => by fin_cases i <;> simp [b4NatCast]
  natCast_succ n := B4.ext fun i => by fin_cases i <;> simp [b4NatCast, B4.one_c]
  intCast := b4IntCast
  intCast_ofNat n := B4.ext fun i => by fin_cases i <;> rfl
  intCast_negSucc n := B4.ext fun i => by
    change (b4IntCast _).c i = -(b4NatCast _).c i
    fin_cases i <;> simp [b4IntCast, b4NatCast, Int.negSucc_eq]

private noncomputable instance : Module QField.{u} B4.{u} where
  one_smul _ := B4.ext fun _ => one_mul _
  mul_smul _ _ _ := B4.ext fun _ => mul_assoc _ _ _
  smul_zero _ := B4.ext fun _ => mul_zero _
  smul_add _ _ _ := B4.ext fun _ => mul_add _ _ _
  add_smul _ _ _ := B4.ext fun _ => add_mul _ _ _
  zero_smul _ := B4.ext fun _ => zero_mul _

private noncomputable instance : Algebra QField.{u} B4.{u} :=
  Algebra.ofModule
    (fun r a b => B4.ext fun i => by
      fin_cases i <;> simp [B4.mul_def, b4Mul] <;> ring)
    (fun r a b => B4.ext fun i => by
      fin_cases i <;> simp [B4.mul_def, b4Mul] <;> ring)

private def fB (i : Fin 4) : B4.{u} :=
  ⟨fun j => if j = i then 1 else 0⟩

private lemma b4_decomp (b : B4.{u}) :
    b = b.c 0 • fB 0 + b.c 1 • fB 1 + b.c 2 • fB 2 + b.c 3 • fB 3 :=
  B4.ext fun i => by fin_cases i <;> simp [fB]

private lemma b4_one_eq : (1 : B4.{u}) = fB 0 + fB 1 :=
  B4.ext fun i => by fin_cases i <;> simp [B4.one_c, fB]

private def b4Coord (i : Fin 4) : B4.{u} →ₗ[QField.{u}] QField.{u} where
  toFun b := b.c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma b4Coord_fB (i j : Fin 4) :
    b4Coord.{u} i (fB j) = if i = j then 1 else 0 := by
  simp [b4Coord, fB, eq_comm]

private lemma b4_linear_eq {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (f g : B4.{u} →ₗ[QField.{u}] V) (h : ∀ i : Fin 4, f (fB i) = g (fB i)) : f = g := by
  ext b
  rw [b4_decomp b]
  simp [h 0, h 1, h 2, h 3]

private def fBMulTable : Fin 4 → Fin 4 → B4.{u}
  | 0, 0 => fB 0
  | 1, 1 => fB 1
  | 0, 2 => fB 2
  | 2, 1 => fB 2
  | 1, 3 => fB 3
  | 3, 0 => fB 3
  | _, _ => 0

private lemma fB_mul (i j : Fin 4) : fB.{u} i * fB.{u} j = fBMulTable i j := by
  fin_cases i <;> fin_cases j <;> apply B4.ext <;> intro k <;> fin_cases k <;>
    simp [B4.mul_def, b4Mul, fBMulTable, fB]

private noncomputable def b4Comul : B4.{u} →ₗ[QField.{u}] B4.{u} ⊗[QField.{u}] B4.{u} :=
  (b4Coord 0).smulRight (fB 0 ⊗ₜ fB 0 + fB 1 ⊗ₜ fB 1) +
  (b4Coord 1).smulRight (fB 0 ⊗ₜ fB 1 + fB 1 ⊗ₜ fB 0) +
  (b4Coord 2).smulRight (fB 0 ⊗ₜ fB 2 + fB 2 ⊗ₜ fB 0 + fB 1 ⊗ₜ fB 3 - fB 3 ⊗ₜ fB 1) +
  (b4Coord 3).smulRight (fB 0 ⊗ₜ fB 3 + fB 3 ⊗ₜ fB 0 + fB 1 ⊗ₜ fB 2 - fB 2 ⊗ₜ fB 1)

private noncomputable def b4Counit : B4.{u} →ₗ[QField.{u}] QField.{u} :=
  b4Coord 0

private lemma b4Counit_fB (i : Fin 4) :
    b4Counit.{u} (fB i) = if i = 0 then 1 else 0 := by
  simp [b4Counit, b4Coord_fB, eq_comm]

private lemma b4Comul_f0 : b4Comul (fB.{u} 0) = fB 0 ⊗ₜ fB 0 + fB 1 ⊗ₜ fB 1 := by
  simp [b4Comul, b4Coord_fB]
private lemma b4Comul_f1 : b4Comul (fB.{u} 1) = fB 0 ⊗ₜ fB 1 + fB 1 ⊗ₜ fB 0 := by
  simp [b4Comul, b4Coord_fB]
private lemma b4Comul_f2 :
    b4Comul (fB.{u} 2) = fB 0 ⊗ₜ fB 2 + fB 2 ⊗ₜ fB 0 + fB 1 ⊗ₜ fB 3 - fB 3 ⊗ₜ fB 1 := by
  simp [b4Comul, b4Coord_fB]
private lemma b4Comul_f3 :
    b4Comul (fB.{u} 3) = fB 0 ⊗ₜ fB 3 + fB 3 ⊗ₜ fB 0 + fB 1 ⊗ₜ fB 2 - fB 2 ⊗ₜ fB 1 := by
  simp [b4Comul, b4Coord_fB]

private noncomputable instance : Coalgebra QField.{u} B4.{u} where
  comul := b4Comul
  counit := b4Counit
  coassoc := b4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3,
        tmul_add, add_tmul, tmul_sub, sub_tmul] <;>
      try abel_nf
  rTensor_counit_comp_comul := b4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3, b4Counit_fB]
  lTensor_counit_comp_comul := b4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3, b4Counit_fB]

private noncomputable instance : Bialgebra QField.{u} B4.{u} where
  counit_one := by
    rw [b4_one_eq]
    simp [Coalgebra.counit, b4Counit_fB]
  mul_compr₂_counit := b4_linear_eq _ _ fun i => b4_linear_eq _ _ fun j => by
    fin_cases i <;> fin_cases j <;>
      simp [Coalgebra.counit, fB_mul, fBMulTable, b4Counit_fB]
  comul_one := by
    rw [b4_one_eq, map_add, Algebra.TensorProduct.one_def, b4_one_eq]
    change b4Comul (fB 0) + b4Comul (fB 1) = (fB 0 + fB 1) ⊗ₜ (fB 0 + fB 1)
    simp [b4Comul_f0, b4Comul_f1, tmul_add, add_tmul]
    abel
  mul_compr₂_comul := b4_linear_eq _ _ fun i => b4_linear_eq _ _ fun j => by
    change b4Comul (fB i * fB j) = b4Comul (fB i) * b4Comul (fB j)
    fin_cases i <;> fin_cases j <;>
      simp [fB_mul, fBMulTable, b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3,
        add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul] <;>
      try abel_nf

private noncomputable def b4Antipode : B4.{u} →ₗ[QField.{u}] B4.{u} :=
  (b4Coord 0).smulRight (fB 0) +
  (b4Coord 1).smulRight (fB 1) +
  (b4Coord 2).smulRight (-fB 3) +
  (b4Coord 3).smulRight (fB 2)

private lemma b4Antipode_fB (i : Fin 4) : b4Antipode (fB.{u} i) =
    match i with
    | 0 => fB 0
    | 1 => fB 1
    | 2 => -fB 3
    | 3 => fB 2 := by
  fin_cases i <;> simp [b4Antipode, b4Coord_fB]

private noncomputable instance : HopfAlgebra QField.{u} B4.{u} where
  antipode := b4Antipode
  mul_antipode_rTensor_comul := b4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [Coalgebra.comul, Coalgebra.counit, b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3,
        b4Antipode_fB, b4Counit_fB, fB_mul, fBMulTable, Algebra.linearMap_apply,
        Algebra.algebraMap_eq_smul_one, b4_one_eq]
  mul_antipode_lTensor_comul := b4_linear_eq _ _ fun i => by
    fin_cases i <;>
      simp [Coalgebra.comul, Coalgebra.counit, b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3,
        b4Antipode_fB, b4Counit_fB, fB_mul, fBMulTable, Algebra.linearMap_apply,
        Algebra.algebraMap_eq_smul_one, b4_one_eq]

/-! ### The evaluation skew-Hopf pairing `η : H4 ⊗ B4 → k` -/

private noncomputable def etaBil : H4.{u} →ₗ[QField.{u}] B4.{u} →ₗ[QField.{u}] QField.{u} :=
  ∑ i : Fin 4, (h4Coord i).smulRight (b4Coord i)

private noncomputable def eta : H4.{u} ⊗[QField.{u}] B4.{u} →ₗ[QField.{u}] QField.{u} :=
  TensorProduct.lift etaBil

@[simp] private lemma eta_basis (i j : Fin 4) :
    eta.{u} (eA i ⊗ₜ fB j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [eta, etaBil, Fin.sum_univ_four, h4Coord_eA, b4Coord_fB]

private lemma eta_isSkew : IsSkewHopfPairing eta.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [h4_decomp a, b4_one_eq]
    simp [Coalgebra.counit, h4Counit, add_tmul, smul_tmul, tmul_add, h4Coord_eA]
  · intro b
    rw [b4_decomp b, ← eA_zero_eq_one]
    simp [Coalgebra.counit, b4Counit_fB, tmul_add, tmul_smul]
  · intro a₁ a₂ b
    have hlin : ∀ i j k : Fin 4,
        eta.{u} ((eA i * eA j) ⊗ₜ fB k) =
          LinearMap.mul' QField.{u} QField.{u}
            (TensorProduct.map (TensorProduct.curry eta (eA i))
              (TensorProduct.curry eta (eA j)) (comul (fB k))) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Coalgebra.comul, eA_mul, eAMulTable,
          b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3, neg_tmul]
    rw [h4_decomp a₁, h4_decomp a₂, b4_decomp b]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_tmul, tmul_add,
      smul_tmul, tmul_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      TensorProduct.map_add_left, TensorProduct.map_add_right,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, hlin, smul_eq_mul]
  · intro a b₁ b₂
    have hlin : ∀ i j k : Fin 4,
        eta.{u} (eA i ⊗ₜ (fB j * fB k)) =
          LinearMap.mul' QField.{u} QField.{u}
            (TensorProduct.map ((TensorProduct.curry eta).flip (fB j))
              ((TensorProduct.curry eta).flip (fB k))
              ((TensorProduct.comm QField.{u} H4.{u} H4.{u}) (comul (eA i)))) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Coalgebra.comul, fB_mul, fBMulTable,
          h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3]
    rw [h4_decomp a, b4_decomp b₁, b4_decomp b₂]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_tmul, tmul_add,
      smul_tmul, tmul_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      TensorProduct.map_add_left, TensorProduct.map_add_right,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, hlin, smul_eq_mul]
    try ring

/-! ## Section 4: Three pairwise non-isomorphic simple objects in `QuantumDoubleMod η` -/

private instance qdAddCommGroup (M : QuantumDoubleMod eta.{u}) : AddCommGroup M.carrier :=
  M.addCommGroup

private instance qdModule (M : QuantumDoubleMod eta.{u}) : Module QField.{u} M.carrier :=
  M.module

private lemma qdHom_ext {M N : QuantumDoubleMod eta.{u}} {f g : M ⟶ N}
    (h : ∀ m : M.carrier, f.toLinearMap m = g.toLinearMap m) : f = g := by
  have hL : f.toLinearMap = g.toLinearMap := LinearMap.ext h
  exact
    match f, g, hL with
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

private lemma qd_zero (Z : QuantumDoubleMod eta.{u}) (hZ : ∀ z : Z.carrier, z = 0) :
    IsZero Z := by
  refine ⟨fun Y => ⟨⟨{ toLinearMap := 0
                       map_act := fun _ _ => (map_zero _).symm }⟩,
      fun f => qdHom_ext fun z => by rw [hZ z, map_zero, map_zero]⟩,
    fun Y => ⟨⟨{ toLinearMap := 0
                 map_act := fun _ _ => (hZ _).symm }⟩,
      fun f => qdHom_ext fun _ => hZ _⟩⟩

private lemma qd_not_zero (X : QuantumDoubleMod eta.{u})
    (hX : ∃ x : X.carrier, x ≠ 0) : ¬ IsZero X := by
  rcases hX with ⟨x, hx⟩
  intro hz
  have hEq : (𝟙 X : X ⟶ X) =
      { toLinearMap := 0, map_act := fun _ _ => (map_zero _).symm } := hz.eq_of_src _ _
  exact hx (congrArg (fun f : X ⟶ X => f.toLinearMap x) hEq)

private lemma qd_mono_injective {Y X : QuantumDoubleMod eta.{u}} (f : Y ⟶ X) (hf : Mono f) :
    Function.Injective f.toLinearMap := by
  have : Mono f := hf
  let Ksub : Submodule QField.{u} Y.carrier := LinearMap.ker f.toLinearMap
  have hK : ∀ (z : B4.{u} ⊗[QField.{u}] H4.{u}) (y : Ksub), Y.act z y.1 ∈ Ksub := by
    intro z y
    change f.toLinearMap (Y.act z y.1) = 0
    rw [f.map_act, y.2, map_zero]
  let Kobj : QuantumDoubleMod eta.{u} :=
    { carrier := Ksub
      act :=
        { toFun := fun z =>
            { toFun := fun y => ⟨Y.act z y.1, hK z y⟩
              map_add' := fun a b => Subtype.ext (map_add (Y.act z) a.1 b.1)
              map_smul' := fun r a => Subtype.ext (map_smul (Y.act z) r a.1) }
          map_add' := fun z₁ z₂ => LinearMap.ext fun y => Subtype.ext (by simp)
          map_smul' := fun r z => LinearMap.ext fun y => Subtype.ext (by simp) }
      one_act := fun y => Subtype.ext (Y.one_act y.1)
      mul_act := fun z₁ z₂ y => Subtype.ext (Y.mul_act z₁ z₂ y.1) }
  let inc : Kobj ⟶ Y := { toLinearMap := Ksub.subtype, map_act := fun _ _ => rfl }
  let zhom : Kobj ⟶ Y := { toLinearMap := 0, map_act := fun _ _ => (map_zero _).symm }
  have hcomp : inc ≫ f = zhom ≫ f := qdHom_ext fun y => by
    change f.toLinearMap y.1 = f.toLinearMap 0
    rw [y.2, map_zero]
  have hinc : inc = zhom := (cancel_mono f).mp hcomp
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  exact congrArg (fun g : Kobj ⟶ Y => g.toLinearMap ⟨y, hy⟩) hinc

private lemma qd_isIso_of_bijective {Y X : QuantumDoubleMod eta.{u}} (f : Y ⟶ X)
    (hbij : Function.Bijective f.toLinearMap) : IsIso f := by
  let e : Y.carrier ≃ₗ[QField.{u}] X.carrier := LinearEquiv.ofBijective f.toLinearMap hbij
  have he : ∀ y : Y.carrier, f.toLinearMap y = e y := fun _ => rfl
  let inv : X ⟶ Y :=
    { toLinearMap := e.symm.toLinearMap
      map_act := fun z x => e.injective (by
        change e (e.symm (X.act z x)) = e (Y.act z (e.symm x))
        rw [e.apply_symm_apply, ← he, f.map_act, he, e.apply_symm_apply]) }
  exact ⟨⟨inv, qdHom_ext fun y => e.symm_apply_apply y,
    qdHom_ext fun x => e.apply_symm_apply x⟩⟩

private lemma qd_simple_one_dim (S : QuantumDoubleMod eta.{u})
    (e : S.carrier ≃ₗ[QField.{u}] QField.{u}) : IsCatSimple S := by
  refine ⟨qd_not_zero S ⟨e.symm 1, fun h =>
    (one_ne_zero : (1 : QField.{u}) ≠ 0) (by simpa using congrArg e h)⟩, ?_⟩
  intro Y f hf
  have hinj := qd_mono_injective f hf
  by_cases hzero : ∀ y : Y.carrier, y = 0
  · exact Or.inl (qd_zero Y hzero)
  · push Not at hzero
    rcases hzero with ⟨y₀, hy₀⟩
    refine Or.inr (qd_isIso_of_bijective f ⟨hinj, fun s => ?_⟩)
    have hfy : e (f.toLinearMap y₀) ≠ 0 := fun h =>
      hy₀ (hinj (by rw [map_zero]; exact e.injective (by simpa using h)))
    refine ⟨(e s * (e (f.toLinearMap y₀))⁻¹) • y₀, e.injective ?_⟩
    rw [map_smul, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfy, mul_one]

private noncomputable def doubleCrossTable : Fin 4 → Fin 4 → B4.{u} ⊗[QField.{u}] H4.{u}
  | 0, k => fB k ⊗ₜ eA 0
  | 1, 0 => fB 0 ⊗ₜ eA 1
  | 1, 1 => fB 1 ⊗ₜ eA 1
  | 1, 2 => -(fB 2 ⊗ₜ eA 1)
  | 1, 3 => -(fB 3 ⊗ₜ eA 1)
  | 2, 0 => fB 1 ⊗ₜ eA 2
  | 2, 1 => fB 0 ⊗ₜ eA 2
  | 2, 2 => fB 1 ⊗ₜ eA 0 + fB 1 ⊗ₜ eA 1 + fB 3 ⊗ₜ eA 2
  | 2, 3 => -(fB 0 ⊗ₜ eA 0) + fB 0 ⊗ₜ eA 1 + fB 2 ⊗ₜ eA 2
  | 3, 0 => fB 1 ⊗ₜ eA 3
  | 3, 1 => fB 0 ⊗ₜ eA 3
  | 3, 2 => fB 1 ⊗ₜ eA 0 + fB 1 ⊗ₜ eA 1 - fB 3 ⊗ₜ eA 3
  | 3, 3 => fB 0 ⊗ₜ eA 0 - fB 0 ⊗ₜ eA 1 - fB 2 ⊗ₜ eA 3

private lemma doubleCross_basis (i j : Fin 4) :
    doubleCross eta.{u} (eA i ⊗ₜ fB j) = doubleCrossTable i j := by
  fin_cases i <;> fin_cases j <;>
    simp [doubleCross, doubleCrossTable, Coalgebra.comul, HopfAlgebra.antipode,
      h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3,
      b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3,
      h4Antipode_eA, tmul_add, add_tmul, tmul_sub, neg_tmul] <;>
    try abel_nf

private lemma doubleMul_tmul (b₁ : B4.{u}) (a₁ : H4.{u}) (b₂ : B4.{u}) (a₂ : H4.{u}) :
    doubleMul eta.{u} (b₁ ⊗ₜ a₁) (b₂ ⊗ₜ a₂) =
      TensorProduct.map (LinearMap.mulLeft QField.{u} b₁)
        (LinearMap.mulRight QField.{u} a₂) (doubleCross eta.{u} (a₁ ⊗ₜ b₂)) := by
  simp only [doubleMul, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply]
  generalize doubleCross eta.{u} (a₁ ⊗ₜ b₂) = w
  induction w using TensorProduct.induction_on with
  | zero => simp [zero_tmul, tmul_zero]
  | tmul b' a' => simp
  | add w₁ w₂ h₁ h₂ => simp [add_tmul, tmul_add, h₁, h₂]

private noncomputable def h4Rep {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (E : Fin 4 → V →ₗ[QField.{u}] V) : H4.{u} →ₗ[QField.{u}] V →ₗ[QField.{u}] V :=
  ∑ q : Fin 4, (h4Coord q).smulRight (E q)

private noncomputable def b4Rep {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (F : Fin 4 → V →ₗ[QField.{u}] V) : B4.{u} →ₗ[QField.{u}] V →ₗ[QField.{u}] V :=
  ∑ p : Fin 4, (b4Coord p).smulRight (F p)

private lemma h4Rep_eA {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (E : Fin 4 → V →ₗ[QField.{u}] V) (i : Fin 4) : h4Rep E (eA i) = E i := by
  fin_cases i <;> simp [h4Rep, Fin.sum_univ_four, h4Coord_eA]

private lemma b4Rep_fB {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (F : Fin 4 → V →ₗ[QField.{u}] V) (i : Fin 4) : b4Rep F (fB i) = F i := by
  fin_cases i <;> simp [b4Rep, Fin.sum_univ_four, b4Coord_fB]

private noncomputable def qdActOf {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (E : Fin 4 → V →ₗ[QField.{u}] V) (F : Fin 4 → V →ₗ[QField.{u}] V) :
    B4.{u} ⊗[QField.{u}] H4.{u} →ₗ[QField.{u}] V →ₗ[QField.{u}] V :=
  TensorProduct.lift
    (((LinearMap.llcomp QField.{u} H4.{u} (V →ₗ[QField.{u}] V)
      (V →ₗ[QField.{u}] V)).flip (h4Rep E)).comp
      ((LinearMap.llcomp QField.{u} V V V).comp (b4Rep F)))

private lemma qdActOf_tmul {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (E : Fin 4 → V →ₗ[QField.{u}] V) (F : Fin 4 → V →ₗ[QField.{u}] V)
    (b : B4.{u}) (a : H4.{u}) :
    qdActOf E F (b ⊗ₜ a) = b4Rep F b ∘ₗ h4Rep E a := rfl

/-- Construct a `QuantumDoubleMod η` from basis operators `E` (for `H4`) and `F` (for `B4`). -/
private noncomputable def mkQDMod (V : Type u) [AddCommGroup V] [Module QField.{u} V]
    (E : Fin 4 → V →ₗ[QField.{u}] V) (F : Fin 4 → V →ₗ[QField.{u}] V)
    (hE0 : E 0 = LinearMap.id)
    (hF01 : F 0 + F 1 = LinearMap.id)
    (hEmul : ∀ i j : Fin 4, h4Rep E (eA i * eA j) = E i ∘ₗ E j)
    (hFmul : ∀ i j : Fin 4, b4Rep F (fB i * fB j) = F i ∘ₗ F j)
    (hCross : ∀ i j : Fin 4, qdActOf E F (doubleCrossTable i j) = E i ∘ₗ F j) :
    QuantumDoubleMod eta.{u} where
  carrier := V
  act := qdActOf E F
  one_act m := by
    rw [b4_one_eq, ← eA_zero_eq_one, qdActOf_tmul, map_add, b4Rep_fB, b4Rep_fB, h4Rep_eA,
      hF01, hE0]
    rfl
  mul_act x y m := by
    have hEmul' : ∀ a₁ a₂ : H4.{u}, h4Rep E (a₁ * a₂) = h4Rep E a₁ ∘ₗ h4Rep E a₂ := by
      intro a₁ a₂
      have h1 : ∀ i j : Fin 4, h4Rep E (eA i * eA j) = h4Rep E (eA i) ∘ₗ h4Rep E (eA j) :=
        fun i j => by rw [h4Rep_eA, h4Rep_eA]; exact hEmul i j
      rw [h4_decomp a₁, h4_decomp a₂]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
        LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul, h1]
    have hFmul' : ∀ b₁ b₂ : B4.{u}, b4Rep F (b₁ * b₂) = b4Rep F b₁ ∘ₗ b4Rep F b₂ := by
      intro b₁ b₂
      have h1 : ∀ i j : Fin 4, b4Rep F (fB i * fB j) = b4Rep F (fB i) ∘ₗ b4Rep F (fB j) :=
        fun i j => by rw [b4Rep_fB, b4Rep_fB]; exact hFmul i j
      rw [b4_decomp b₁, b4_decomp b₂]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
        LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul, h1]
    have hCross' : ∀ a b, qdActOf E F (doubleCross eta.{u} (a ⊗ₜ b)) =
        h4Rep E a ∘ₗ b4Rep F b := by
      intro a b
      have h1 : ∀ i j : Fin 4, qdActOf E F (doubleCross eta.{u} (eA i ⊗ₜ fB j)) =
          h4Rep E (eA i) ∘ₗ b4Rep F (fB j) := fun i j => by
        rw [doubleCross_basis, h4Rep_eA, b4Rep_fB]; exact hCross i j
      rw [h4_decomp a, b4_decomp b]
      simp only [add_tmul, tmul_add, smul_tmul, tmul_smul, map_add, map_smul,
        LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul, h1]
    have hstep : ∀ (b₁ : B4.{u}) (a₂ : H4.{u}) (w : B4.{u} ⊗[QField.{u}] H4.{u}),
        qdActOf E F (TensorProduct.map (LinearMap.mulLeft QField.{u} b₁)
          (LinearMap.mulRight QField.{u} a₂) w) =
          b4Rep F b₁ ∘ₗ qdActOf E F w ∘ₗ h4Rep E a₂ := by
      intro b₁ a₂ w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b' a' =>
        simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          qdActOf_tmul, hFmul', hEmul']
        rfl
      | add v₁ v₂ h₁ h₂ =>
        simp [map_add, h₁, h₂, LinearMap.comp_add, LinearMap.add_comp]
    suffices hEq : ∀ z₁ z₂ : B4.{u} ⊗[QField.{u}] H4.{u},
        qdActOf E F (doubleMul eta.{u} z₁ z₂) = qdActOf E F z₁ ∘ₗ qdActOf E F z₂ from
      congrArg (fun g : V →ₗ[QField.{u}] V => g m) (hEq x y)
    intro z₁ z₂
    induction z₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ a₁ =>
      induction z₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul b₂ a₂ =>
        rw [doubleMul_tmul, hstep, hCross', qdActOf_tmul, qdActOf_tmul]
        rfl
      | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂, LinearMap.comp_add]
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂, LinearMap.add_comp]

/-- First 1-dim simple `D(H4)`-module `S₁`: `g = 1`, `x = 0`, `f₀ = 1`, `f₁ = f₂ = f₃ = 0`. -/
private noncomputable def modS₁ : QuantumDoubleMod eta.{u} :=
  mkQDMod QField.{u}
    ![LinearMap.id, LinearMap.id, 0, 0]
    ![LinearMap.id, 0, 0, 0]
    rfl (add_zero _)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro v <;>
        simp [eA_mul, eAMulTable, h4Rep_eA])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro v <;>
        simp [fB_mul, fBMulTable, b4Rep_fB])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro v <;>
        simp [doubleCrossTable, qdActOf_tmul, b4Rep_fB, h4Rep_eA])

/-- Second 1-dim simple `D(H4)`-module `S₂`: `g = -1`, `x = 0`, `f₁ = 1`, `f₀ = f₂ = f₃ = 0`. -/
private noncomputable def modS₂ : QuantumDoubleMod eta.{u} :=
  mkQDMod QField.{u}
    ![LinearMap.id, -LinearMap.id, 0, 0]
    ![0, LinearMap.id, 0, 0]
    rfl (zero_add _)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro v <;>
        simp [eA_mul, eAMulTable, h4Rep_eA])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro v <;>
        simp [fB_mul, fBMulTable, b4Rep_fB])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro v <;>
        simp [doubleCrossTable, qdActOf_tmul, b4Rep_fB, h4Rep_eA])

private def lin2 (a b c d : QField.{u}) :
    (QField.{u} × QField.{u}) →ₗ[QField.{u}] (QField.{u} × QField.{u}) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

/-- 2-dimensional simple `D(H4)`-module `S₃`: `g = diag(-1, 1)`, `x(v₁, v₂) = (0, v₁)`,
`f₀(v₁, v₂) = (v₁, 0)`, `f₁(v₁, v₂) = (0, v₂)`, `f₂(v₁, v₂) = (2 v₂, 0)`, `f₃ = 0`. -/
private noncomputable def modS₃ : QuantumDoubleMod eta.{u} :=
  mkQDMod (QField.{u} × QField.{u})
    ![LinearMap.id, lin2 (-1) 0 0 1, lin2 0 0 1 0, lin2 0 0 1 0]
    ![lin2 1 0 0 0, lin2 0 0 0 1, lin2 0 2 0 0, 0]
    rfl
    (LinearMap.ext fun p => Prod.ext (by simp [lin2]) (by simp [lin2]))
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro p <;>
        apply Prod.ext <;> simp [eA_mul, eAMulTable, h4Rep_eA, lin2])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro p <;>
        apply Prod.ext <;> simp [fB_mul, fBMulTable, b4Rep_fB, lin2])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> apply LinearMap.ext <;> intro p <;>
        apply Prod.ext <;>
        simp [doubleCrossTable, qdActOf_tmul, b4Rep_fB, h4Rep_eA, lin2] <;> try ring)

private lemma modS₁_simple : IsCatSimple modS₁.{u} :=
  qd_simple_one_dim modS₁ (LinearEquiv.refl QField.{u} QField.{u})

private lemma modS₂_simple : IsCatSimple modS₂.{u} :=
  qd_simple_one_dim modS₂ (LinearEquiv.refl QField.{u} QField.{u})

private lemma modS₃_act_f0 (p : QField.{u} × QField.{u}) :
    modS₃.{u}.act (fB 0 ⊗ₜ eA 0) p = (p.1, 0) := by
  change (qdActOf _ _ (fB 0 ⊗ₜ eA 0)) p = (p.1, 0)
  apply Prod.ext <;> simp [qdActOf_tmul, b4Rep_fB, h4Rep_eA, lin2]

private lemma modS₃_act_x (p : QField.{u} × QField.{u}) :
    modS₃.{u}.act (1 ⊗ₜ eA 2) p = (0, p.1) := by
  rw [b4_one_eq]
  change (qdActOf _ _ ((fB 0 + fB 1) ⊗ₜ eA 2)) p = (0, p.1)
  apply Prod.ext <;> simp [add_tmul, qdActOf_tmul, b4Rep_fB, h4Rep_eA, lin2]

private lemma modS₃_act_f2 (p : QField.{u} × QField.{u}) :
    modS₃.{u}.act (fB 2 ⊗ₜ eA 0) p = (2 * p.2, 0) := by
  change (qdActOf _ _ (fB 2 ⊗ₜ eA 0)) p = (2 * p.2, 0)
  apply Prod.ext <;> simp [qdActOf_tmul, b4Rep_fB, h4Rep_eA, lin2]

private lemma modS₃_simple : IsCatSimple modS₃.{u} := by
  refine ⟨qd_not_zero modS₃ ⟨((1 : QField.{u}), (0 : QField.{u})), fun h =>
    (one_ne_zero : (1 : QField.{u}) ≠ 0) (congrArg Prod.fst h)⟩, ?_⟩
  intro Y f hf
  have hinj := qd_mono_injective f hf
  by_cases hzero : ∀ y : Y.carrier, y = 0
  · exact Or.inl (qd_zero Y hzero)
  · push Not at hzero
    rcases hzero with ⟨y₀, hy₀⟩
    refine Or.inr (qd_isIso_of_bijective f ⟨hinj, ?_⟩)
    let p₀ : QField.{u} × QField.{u} := f.toLinearMap y₀
    have hp₀ : p₀ ≠ 0 := fun h => hy₀ (hinj (by rw [map_zero]; exact h))
    let R : Submodule QField.{u} (QField.{u} × QField.{u}) := LinearMap.range f.toLinearMap
    have hclosed : ∀ (z : B4.{u} ⊗[QField.{u}] H4.{u}) {q : QField.{u} × QField.{u}},
        q ∈ R → modS₃.act z q ∈ R := by
      rintro z _ ⟨y, rfl⟩
      exact ⟨Y.act z y, f.map_act z y⟩
    have hp₀_mem : p₀ ∈ R := ⟨y₀, rfl⟩
    have he1 : ((1 : QField.{u}), (0 : QField.{u})) ∈ R := by
      by_cases h1 : p₀.1 ≠ 0
      · have hmem : (p₀.1)⁻¹ • modS₃.act (fB 0 ⊗ₜ eA 0) p₀ ∈ R :=
          R.smul_mem (p₀.1)⁻¹ (hclosed (fB 0 ⊗ₜ eA 0) hp₀_mem)
        have hEq : (p₀.1)⁻¹ • modS₃.act (fB 0 ⊗ₜ eA 0) p₀ = (1, 0) := by
          rw [modS₃_act_f0]; exact Prod.ext (inv_mul_cancel₀ h1) (mul_zero _)
        rwa [hEq] at hmem
      · push Not at h1
        have h2 : p₀.2 ≠ 0 := fun h2 => hp₀ (Prod.ext h1 h2)
        have h2p : (2 : QField.{u}) * p₀.2 ≠ 0 := mul_ne_zero two_ne_zero_Q h2
        have hmem : (2 * p₀.2)⁻¹ • modS₃.act (fB 2 ⊗ₜ eA 0) p₀ ∈ R :=
          R.smul_mem (2 * p₀.2)⁻¹ (hclosed (fB 2 ⊗ₜ eA 0) hp₀_mem)
        have hEq : (2 * p₀.2)⁻¹ • modS₃.act (fB 2 ⊗ₜ eA 0) p₀ = (1, 0) := by
          rw [modS₃_act_f2]; exact Prod.ext (inv_mul_cancel₀ h2p) (mul_zero _)
        rwa [hEq] at hmem
    have he2 : ((0 : QField.{u}), (1 : QField.{u})) ∈ R := by
      have hmem := hclosed (1 ⊗ₜ eA 2) he1
      rwa [modS₃_act_x] at hmem
    intro q
    have hq : q = q.1 • ((1 : QField.{u}), (0 : QField.{u})) +
        q.2 • ((0 : QField.{u}), (1 : QField.{u})) :=
      Prod.ext (by simp) (by simp)
    change q ∈ R
    rw [hq]
    exact R.add_mem (R.smul_mem q.1 he1) (R.smul_mem q.2 he2)

private noncomputable def qdIsoToLinearEquiv {X Y : QuantumDoubleMod eta.{u}} (e : X ≅ Y) :
    X.carrier ≃ₗ[QField.{u}] Y.carrier :=
  { toLinearMap := e.hom.toLinearMap
    invFun := e.inv.toLinearMap
    left_inv := fun x => congrArg (fun f : X ⟶ X => f.toLinearMap x) e.hom_inv_id
    right_inv := fun y => congrArg (fun f : Y ⟶ Y => f.toLinearMap y) e.inv_hom_id }

private lemma no_linearEquiv_one_two :
    IsEmpty (QField.{u} ≃ₗ[QField.{u}] (QField.{u} × QField.{u})) := by
  refine ⟨fun e => ?_⟩
  let a : QField.{u} := e.symm (1, 0)
  let b : QField.{u} := e.symm (0, 1)
  have ha : a ≠ 0 := fun h => by
    have h10 : ((1 : QField.{u}), (0 : QField.{u})) = 0 := by
      rw [← e.apply_symm_apply (1, 0)]
      change e a = 0
      rw [h, map_zero]
    exact (one_ne_zero : (1 : QField.{u}) ≠ 0) (congrArg Prod.fst h10)
  have hrel : b • a - a • b = 0 := by
    change b * a - a * b = 0
    ring
  have he : e (b • a - a • b) = (b, -a) := by
    rw [map_sub, map_smul, map_smul]
    change b • e (e.symm (1, 0)) - a • e (e.symm (0, 1)) = (b, -a)
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext (by simp) (by simp)
  have h0 : (b, -a) = 0 := by rw [← he, hrel, map_zero]
  exact ha (neg_eq_zero.mp (congrArg Prod.snd h0))

private lemma modS₁_not_iso_S₂ : IsEmpty (modS₁.{u} ≅ modS₂.{u}) := by
  refine ⟨fun e => ?_⟩
  let le := qdIsoToLinearEquiv e
  let one₁ : modS₁.{u}.carrier := (1 : QField.{u})
  have h1 : modS₁.{u}.act (fB 0 ⊗ₜ eA 0) one₁ = one₁ := by
    change (qdActOf _ _ (fB 0 ⊗ₜ eA 0)) (1 : QField.{u}) = (1 : QField.{u})
    simp [qdActOf_tmul, b4Rep_fB, h4Rep_eA]
  have h2 : ∀ v : modS₂.{u}.carrier, modS₂.{u}.act (fB 0 ⊗ₜ eA 0) v = 0 := fun v => by
    let v' : QField.{u} := v
    change (qdActOf ![LinearMap.id, -LinearMap.id, 0, 0] ![0, LinearMap.id, 0, 0]
      (fB 0 ⊗ₜ eA 0)) v' = (0 : QField.{u})
    simp [qdActOf_tmul, b4Rep_fB]
  have hmap := e.hom.map_act (fB 0 ⊗ₜ eA 0) one₁
  rw [h1, h2] at hmap
  have hle : le one₁ = 0 := hmap
  have h10 : one₁ = 0 := le.injective (hle.trans (map_zero le).symm)
  exact (one_ne_zero : (1 : QField.{u}) ≠ 0) h10

private lemma modS₁_not_iso_S₃ : IsEmpty (modS₁.{u} ≅ modS₃.{u}) :=
  ⟨fun e => no_linearEquiv_one_two.false (qdIsoToLinearEquiv e)⟩

private lemma modS₂_not_iso_S₃ : IsEmpty (modS₂.{u} ≅ modS₃.{u}) :=
  ⟨fun e => no_linearEquiv_one_two.false (qdIsoToLinearEquiv e)⟩

/-! ## Section 5: Every simple object of `CompatibleMod η` is `T₊` or `T₋` -/

private instance cmAddCommGroup (M : CompatibleMod eta.{u}) : AddCommGroup M.carrier :=
  M.addCommGroup

private instance cmModule (M : CompatibleMod eta.{u}) : Module QField.{u} M.carrier :=
  M.module

private lemma cmHom_ext {M N : CompatibleMod eta.{u}} {f g : M ⟶ N}
    (h : ∀ m : M.carrier, f.toLinearMap m = g.toLinearMap m) : f = g := by
  have hL : f.toLinearMap = g.toLinearMap := LinearMap.ext h
  exact
    match f, g, hL with
    | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

private lemma cm_not_zero (X : CompatibleMod eta.{u})
    (hX : ∃ x : X.carrier, x ≠ 0) : ¬ IsZero X := by
  rcases hX with ⟨x, hx⟩
  intro hz
  have hEq : (𝟙 X : X ⟶ X) =
      { toLinearMap := 0
        map_lmul := fun _ _ => (map_zero _).symm
        map_rmul := fun _ _ => (map_zero _).symm } := hz.eq_of_src _ _
  exact hx (congrArg (fun f : X ⟶ X => f.toLinearMap x) hEq)

private lemma cm_exists_ne_zero (X : CompatibleMod eta.{u}) (hX : ¬ IsZero X) :
    ∃ x : X.carrier, x ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hX ⟨fun Y =>
      ⟨⟨{ toLinearMap := 0
          map_lmul := fun _ _ => (map_zero _).symm
          map_rmul := fun _ _ => (map_zero _).symm }⟩,
        fun f => cmHom_ext fun x => by rw [hall x, map_zero, map_zero]⟩,
    fun Y =>
      ⟨⟨{ toLinearMap := 0
          map_lmul := fun _ _ => (hall _).symm
          map_rmul := fun _ _ => (hall _).symm }⟩,
        fun f => cmHom_ext fun _ => hall _⟩⟩

private lemma cm_mono_of_injective {Y X : CompatibleMod eta.{u}} (f : Y ⟶ X)
    (hinj : Function.Injective f.toLinearMap) : Mono f :=
  ⟨fun {_} _ _ h => cmHom_ext fun z =>
    hinj (congrArg (fun k : _ ⟶ X => k.toLinearMap z) h)⟩

private lemma compat_basis {V : Type u} [AddCommGroup V] [Module QField.{u} V]
    (lmul : H4.{u} →ₗ[QField.{u}] V →ₗ[QField.{u}] V)
    (rmul : B4.{u} →ₗ[QField.{u}] V →ₗ[QField.{u}] V)
    (h : ∀ (i j : Fin 4) (m : V),
      compatLHS eta.{u} lmul rmul (eA i) (fB j) m =
        compatRHS eta.{u} lmul rmul (eA i) (fB j) m)
    (a : H4.{u}) (b : B4.{u}) (m : V) :
    compatLHS eta.{u} lmul rmul a b m = compatRHS eta.{u} lmul rmul a b m := by
  rw [h4_decomp a, b4_decomp b]
  simp only [compatLHS, compatRHS, map_add, map_smul, add_tmul, tmul_add, smul_tmul, tmul_smul]
  simp only [compatLHS, compatRHS] at h
  simp only [h]

/-- 1-dimensional compatible module `T₊`: `g = 1`, `x = 0`, `f₀ = 1`, `f₁ = f₂ = f₃ = 0`. -/
private noncomputable def modTP : CompatibleMod eta.{u} where
  carrier := QField.{u}
  lmul := (h4Coord 0 + h4Coord 1).smulRight LinearMap.id
  rmul := (b4Coord 0).smulRight LinearMap.id
  one_lmul m := by rw [← eA_zero_eq_one]; simp [h4Coord_eA]
  mul_lmul a₁ a₂ m := by
    change ((h4Mul a₁ a₂).c 0 + (h4Mul a₁ a₂).c 1) * m = _
    simp [h4Mul, h4Coord]; ring
  rmul_one m := by rw [b4_one_eq]; simp [b4Coord_fB]
  rmul_mul b₁ b₂ m := by
    change (b4Mul b₁ b₂).c 0 * m = _
    simp [b4Mul, b4Coord]; ring
  compatible := compat_basis _ _ fun i j m => by
    fin_cases i <;> fin_cases j <;>
      simp [compatLHS, compatRHS, Coalgebra.comul,
        h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3,
        b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3,
        h4Coord_eA, b4Coord_fB, tmul_add, add_tmul, tmul_sub]

/-- 1-dimensional compatible module `T₋`: `g = -1`, `x = 0`, `f₁ = 1`, `f₀ = f₂ = f₃ = 0`. -/
private noncomputable def modTM : CompatibleMod eta.{u} where
  carrier := QField.{u}
  lmul := (h4Coord 0 - h4Coord 1).smulRight LinearMap.id
  rmul := (b4Coord 1).smulRight LinearMap.id
  one_lmul m := by rw [← eA_zero_eq_one]; simp [h4Coord_eA]
  mul_lmul a₁ a₂ m := by
    change ((h4Mul a₁ a₂).c 0 - (h4Mul a₁ a₂).c 1) * m = _
    simp [h4Mul, h4Coord]; ring
  rmul_one m := by rw [b4_one_eq]; simp [b4Coord_fB]
  rmul_mul b₁ b₂ m := by
    change (b4Mul b₁ b₂).c 1 * m = _
    simp [b4Mul, b4Coord]; ring
  compatible := compat_basis _ _ fun i j m => by
    fin_cases i <;> fin_cases j <;>
      simp [compatLHS, compatRHS, Coalgebra.comul,
        h4Comul_e0, h4Comul_e1, h4Comul_e2, h4Comul_e3,
        b4Comul_f0, b4Comul_f1, b4Comul_f2, b4Comul_f3,
        h4Coord_eA, b4Coord_fB, tmul_add, add_tmul, tmul_sub]

private def IsTPlusVec (M : CompatibleMod eta.{u}) (w : M.carrier) : Prop :=
  w ≠ 0 ∧ M.lmul (eA 1) w = w ∧ M.lmul (eA 2) w = 0 ∧
    M.rmul (fB 0) w = w ∧ M.rmul (fB 1) w = 0 ∧ M.rmul (fB 2) w = 0 ∧ M.rmul (fB 3) w = 0

private def IsTMinusVec (M : CompatibleMod eta.{u}) (w : M.carrier) : Prop :=
  w ≠ 0 ∧ M.lmul (eA 1) w = -w ∧ M.lmul (eA 2) w = 0 ∧
    M.rmul (fB 0) w = 0 ∧ M.rmul (fB 1) w = w ∧ M.rmul (fB 2) w = 0 ∧ M.rmul (fB 3) w = 0

private noncomputable def homFromTPlus (M : CompatibleMod eta.{u}) (w : M.carrier)
    (hw : IsTPlusVec M w) : modTP.{u} ⟶ M :=
  { toLinearMap := (LinearMap.id : QField.{u} →ₗ[QField.{u}] QField.{u}).smulRight w
    map_lmul := fun a r => by
      rcases hw with ⟨_, hg, hx, _, _, _, _⟩
      have h0 : M.lmul (eA 0) w = w := by rw [eA_zero_eq_one]; exact M.one_lmul w
      have hgx : M.lmul (eA 3) w = 0 := by
        have : eA.{u} 3 = eA 1 * eA 2 := by rw [eA_mul]; rfl
        rw [this, M.mul_lmul, hx, map_zero]
      let r' : QField.{u} := r
      change ((h4Coord 0 a + h4Coord 1 a) * r') • w = M.lmul a (r' • w)
      conv_rhs => rw [h4_decomp a]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        h0, hg, hx, hgx, smul_zero, add_zero]
      rw [add_mul, add_smul, mul_comm (h4Coord 0 a), mul_comm (h4Coord 1 a), mul_smul, mul_smul]
      exact (smul_add r' (a.c 0 • w) (a.c 1 • w)).symm
    map_rmul := fun b r => by
      rcases hw with ⟨_, _, _, hf0, hf1, hf2, hf3⟩
      let r' : QField.{u} := r
      change (b4Coord 0 b * r') • w = M.rmul b (r' • w)
      conv_rhs => rw [b4_decomp b]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hf0, hf1, hf2, hf3, smul_zero, add_zero]
      simp [b4Coord, smul_smul, mul_comm] }

private noncomputable def homFromTMinus (M : CompatibleMod eta.{u}) (w : M.carrier)
    (hw : IsTMinusVec M w) : modTM.{u} ⟶ M :=
  { toLinearMap := (LinearMap.id : QField.{u} →ₗ[QField.{u}] QField.{u}).smulRight w
    map_lmul := fun a r => by
      rcases hw with ⟨_, hg, hx, _, _, _, _⟩
      have h0 : M.lmul (eA 0) w = w := by rw [eA_zero_eq_one]; exact M.one_lmul w
      have hgx : M.lmul (eA 3) w = 0 := by
        have : eA.{u} 3 = eA 1 * eA 2 := by rw [eA_mul]; rfl
        rw [this, M.mul_lmul, hx, map_zero]
      let r' : QField.{u} := r
      change ((h4Coord 0 a - h4Coord 1 a) * r') • w = M.lmul a (r' • w)
      conv_rhs => rw [h4_decomp a]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        h0, hg, hx, hgx, smul_neg, smul_zero, add_zero]
      rw [sub_mul, sub_smul, mul_comm (h4Coord 0 a), mul_comm (h4Coord 1 a), mul_smul, mul_smul,
        smul_add, smul_neg, sub_eq_add_neg]
      rfl
    map_rmul := fun b r => by
      rcases hw with ⟨_, _, _, hf0, hf1, hf2, hf3⟩
      let r' : QField.{u} := r
      change (b4Coord 1 b * r') • w = M.rmul b (r' • w)
      conv_rhs => rw [b4_decomp b]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hf0, hf1, hf2, hf3, smul_zero, zero_add, add_zero]
      simp [b4Coord, smul_smul, mul_comm] }

/-- Core collapse theorem: every non-zero object of `CompatibleMod η` contains either a `T₊`-vector
or a `T₋`-vector. -/
private lemma cm_exists_eigenvec (M : CompatibleMod eta.{u}) (hM : ¬ IsZero M) :
    (∃ w : M.carrier, IsTPlusVec M w) ∨ (∃ w : M.carrier, IsTMinusVec M w) := by
  have hL0 : ∀ m, M.lmul (eA 0) m = m := fun m => by rw [eA_zero_eq_one]; exact M.one_lmul m
  have hLgg : ∀ m, M.lmul (eA 1) (M.lmul (eA 1) m) = m := fun m => by
    rw [← M.mul_lmul, eA_mul 1 1]; exact hL0 m
  have hLxx : ∀ m, M.lmul (eA 2) (M.lmul (eA 2) m) = 0 := fun m => by
    rw [← M.mul_lmul, eA_mul 2 2]; exact LinearMap.congr_fun (map_zero M.lmul) m
  have hLgx : ∀ m, M.lmul (eA 3) m = M.lmul (eA 1) (M.lmul (eA 2) m) := fun m => by
    rw [← M.mul_lmul, eA_mul 1 2]; rfl
  have hRmul : ∀ (i j : Fin 4) (m : M.carrier),
      M.rmul (fB j) (M.rmul (fB i) m) = M.rmul (fB i * fB j) m :=
    fun i j m => (M.rmul_mul (fB i) (fB j) m).symm
  have hR00 : ∀ m, M.rmul (fB 0) (M.rmul (fB 0) m) = M.rmul (fB 0) m := fun m => by
    rw [hRmul, fB_mul 0 0]; rfl
  have hR11 : ∀ m, M.rmul (fB 1) (M.rmul (fB 1) m) = M.rmul (fB 1) m := fun m => by
    rw [hRmul, fB_mul 1 1]; rfl
  have hR01 : ∀ m, M.rmul (fB 1) (M.rmul (fB 0) m) = 0 := fun m => by
    rw [hRmul, fB_mul 0 1]; exact LinearMap.congr_fun (map_zero M.rmul) m
  have hR10 : ∀ m, M.rmul (fB 0) (M.rmul (fB 1) m) = 0 := fun m => by
    rw [hRmul, fB_mul 1 0]; exact LinearMap.congr_fun (map_zero M.rmul) m
  have hR21 : ∀ m, M.rmul (fB 1) (M.rmul (fB 2) m) = M.rmul (fB 2) m := fun m => by
    rw [hRmul, fB_mul 2 1]; rfl
  have hR30 : ∀ m, M.rmul (fB 0) (M.rmul (fB 3) m) = M.rmul (fB 3) m := fun m => by
    rw [hRmul, fB_mul 3 0]; rfl
  have hR12 : ∀ m, M.rmul (fB 2) (M.rmul (fB 1) m) = 0 := fun m => by
    rw [hRmul, fB_mul 1 2]; exact LinearMap.congr_fun (map_zero M.rmul) m
  have hR03 : ∀ m, M.rmul (fB 3) (M.rmul (fB 0) m) = 0 := fun m => by
    rw [hRmul, fB_mul 0 3]; exact LinearMap.congr_fun (map_zero M.rmul) m
  have hR23 : ∀ m, M.rmul (fB 3) (M.rmul (fB 2) m) = 0 := fun m => by
    rw [hRmul, fB_mul 2 3]; exact LinearMap.congr_fun (map_zero M.rmul) m
  have hR32 : ∀ m, M.rmul (fB 2) (M.rmul (fB 3) m) = 0 := fun m => by
    rw [hRmul, fB_mul 3 2]; exact LinearMap.congr_fun (map_zero M.rmul) m
  -- Extract the specific Bärenz compatibility relations:
  have hc_g_f0 : ∀ m, M.rmul (fB 0) (M.lmul (eA 1) m) = M.lmul (eA 1) (M.rmul (fB 0) m) := by
    intro m
    have h := M.compatible (eA 1) (fB 1) m
    simpa [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e1, b4Comul_f1,
      tmul_add, add_tmul] using h
  have hc_g_f1 : ∀ m, M.rmul (fB 1) (M.lmul (eA 1) m) = M.lmul (eA 1) (M.rmul (fB 1) m) := by
    intro m
    have h := M.compatible (eA 1) (fB 0) m
    simpa [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e1, b4Comul_f0,
      tmul_add, add_tmul] using h
  have hc_g_f2 : ∀ m, M.rmul (fB 2) (M.lmul (eA 1) m) = -M.lmul (eA 1) (M.rmul (fB 2) m) := by
    intro m
    have h := M.compatible (eA 1) (fB 3) m
    simpa [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e1, b4Comul_f3,
      tmul_add, add_tmul, tmul_sub] using h
  have hc_g_f3 : ∀ m, M.rmul (fB 3) (M.lmul (eA 1) m) = -M.lmul (eA 1) (M.rmul (fB 3) m) := by
    intro m
    have h := M.compatible (eA 1) (fB 2) m
    simpa [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e1, b4Comul_f2,
      tmul_add, add_tmul, tmul_sub] using h
  have hc_x_f0 : ∀ m, M.rmul (fB 1) (M.lmul (eA 2) m) = M.lmul (eA 2) (M.rmul (fB 0) m) := by
    intro m
    have h := M.compatible (eA 2) (fB 0) m
    simpa [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e2, b4Comul_f0,
      tmul_add, add_tmul] using h
  have hc_x_f1 : ∀ m, M.rmul (fB 0) (M.lmul (eA 2) m) = M.lmul (eA 2) (M.rmul (fB 1) m) := by
    intro m
    have h := M.compatible (eA 2) (fB 1) m
    simpa [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e2, b4Comul_f1,
      tmul_add, add_tmul] using h
  have hc_x_f2 : ∀ m,
      M.rmul (fB 3) (M.lmul (eA 2) m) + M.rmul (fB 0) m =
        M.lmul (eA 1) (M.rmul (fB 0) m) + M.lmul (eA 2) (M.rmul (fB 2) m) := by
    intro m
    have h := M.compatible (eA 2) (fB 2) m
    simp [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e2, b4Comul_f2, hL0,
      tmul_add, add_tmul, tmul_sub] at h
    calc
      M.rmul (fB 3) (M.lmul (eA 2) m) + M.rmul (fB 0) m = _ := by abel
      _ = _ := h
      _ = M.lmul (eA 1) (M.rmul (fB 0) m) + M.lmul (eA 2) (M.rmul (fB 2) m) := by abel
  have hc_x_f3 : ∀ m,
      M.rmul (fB 2) (M.lmul (eA 2) m) - M.rmul (fB 1) m =
        M.lmul (eA 1) (M.rmul (fB 1) m) + M.lmul (eA 2) (M.rmul (fB 3) m) := by
    intro m
    have h := M.compatible (eA 2) (fB 3) m
    simp [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e2, b4Comul_f3, hL0,
      tmul_add, add_tmul, tmul_sub] at h
    calc
      M.rmul (fB 2) (M.lmul (eA 2) m) - M.rmul (fB 1) m = _ := by abel
      _ = _ := h
      _ = M.lmul (eA 1) (M.rmul (fB 1) m) + M.lmul (eA 2) (M.rmul (fB 3) m) := by abel
  have hc_gx_f3 : ∀ m,
      M.rmul (fB 3) (M.lmul (eA 3) m) + M.rmul (fB 0) (M.lmul (eA 1) m) =
        M.rmul (fB 0) m - M.lmul (eA 3) (M.rmul (fB 2) m) := by
    intro m
    have h := M.compatible (eA 3) (fB 3) m
    simp [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e3, b4Comul_f3, hL0,
      tmul_add, add_tmul, tmul_sub] at h
    calc
      M.rmul (fB 3) (M.lmul (eA 3) m) + M.rmul (fB 0) (M.lmul (eA 1) m) = _ := by abel
      _ = _ := h
      _ = M.rmul (fB 0) m - M.lmul (eA 3) (M.rmul (fB 2) m) := by abel
  have hc_gx_f2 : ∀ m,
      M.rmul (fB 2) (M.lmul (eA 3) m) - M.rmul (fB 1) (M.lmul (eA 1) m) =
        M.rmul (fB 1) m - M.lmul (eA 3) (M.rmul (fB 3) m) := by
    intro m
    have h := M.compatible (eA 3) (fB 2) m
    simp [compatLHS, compatRHS, Coalgebra.comul, h4Comul_e3, b4Comul_f2, hL0,
      tmul_add, add_tmul, tmul_sub] at h
    calc
      M.rmul (fB 2) (M.lmul (eA 3) m) - M.rmul (fB 1) (M.lmul (eA 1) m) = _ := by abel
      _ = _ := h
      _ = M.rmul (fB 1) m - M.lmul (eA 3) (M.rmul (fB 3) m) := by abel
  -- Collapse identity 1: g(m · f₀) = m · f₀.
  have hg_on_0 : ∀ m, M.lmul (eA 1) (M.rmul (fB 0) m) = M.rmul (fB 0) m := by
    intro m
    have h1 := congrArg (M.lmul (eA 1)) (hc_x_f2 m)
    have h1' : -M.rmul (fB 3) (M.lmul (eA 3) m) + M.lmul (eA 1) (M.rmul (fB 0) m) =
        M.rmul (fB 0) m + M.lmul (eA 3) (M.rmul (fB 2) m) := by
      rw [map_add, map_add, hLgg, ← hLgx, ← neg_neg (M.lmul (eA 1) (M.rmul (fB 3) _)),
        ← hc_g_f3, ← hLgx] at h1
      simpa using h1
    have h2 := hc_gx_f3 m
    rw [hc_g_f0] at h2
    have hsum : (2 : QField.{u}) • M.lmul (eA 1) (M.rmul (fB 0) m) =
        (2 : QField.{u}) • M.rmul (fB 0) m := by
      rw [two_smul, two_smul]
      have hadd := congrArg₂ (· + ·) h1' h2
      have hL : (-M.rmul (fB 3) (M.lmul (eA 3) m) + M.lmul (eA 1) (M.rmul (fB 0) m)) +
          (M.rmul (fB 3) (M.lmul (eA 3) m) + M.lmul (eA 1) (M.rmul (fB 0) m)) =
          M.lmul (eA 1) (M.rmul (fB 0) m) + M.lmul (eA 1) (M.rmul (fB 0) m) := by abel
      have hR : (M.rmul (fB 0) m + M.lmul (eA 3) (M.rmul (fB 2) m)) +
          (M.rmul (fB 0) m - M.lmul (eA 3) (M.rmul (fB 2) m)) =
          M.rmul (fB 0) m + M.rmul (fB 0) m := by abel
      rwa [hL, hR] at hadd
    exact (smul_right_injective M.carrier two_ne_zero_Q) hsum
  -- Collapse identity 2: g(m · f₁) = -(m · f₁).
  have hg_on_1 : ∀ m, M.lmul (eA 1) (M.rmul (fB 1) m) = -M.rmul (fB 1) m := by
    intro m
    have h1 := congrArg (M.lmul (eA 1)) (hc_x_f3 m)
    have h1' : -M.rmul (fB 2) (M.lmul (eA 3) m) - M.lmul (eA 1) (M.rmul (fB 1) m) =
        M.rmul (fB 1) m + M.lmul (eA 3) (M.rmul (fB 3) m) := by
      rw [map_sub, map_add, hLgg, ← hLgx, ← neg_neg (M.lmul (eA 1) (M.rmul (fB 2) _)),
        ← hc_g_f2, ← hLgx] at h1
      simpa using h1
    have h2 := hc_gx_f2 m
    rw [hc_g_f1] at h2
    have hsum : (2 : QField.{u}) • M.lmul (eA 1) (M.rmul (fB 1) m) =
        (2 : QField.{u}) • (-M.rmul (fB 1) m) := by
      rw [two_smul, two_smul]
      have hadd := congrArg₂ (· + ·) h1' h2
      have hL : (-M.rmul (fB 2) (M.lmul (eA 3) m) - M.lmul (eA 1) (M.rmul (fB 1) m)) +
          (M.rmul (fB 2) (M.lmul (eA 3) m) - M.lmul (eA 1) (M.rmul (fB 1) m)) =
          -(M.lmul (eA 1) (M.rmul (fB 1) m) + M.lmul (eA 1) (M.rmul (fB 1) m)) := by abel
      have hR : (M.rmul (fB 1) m + M.lmul (eA 3) (M.rmul (fB 3) m)) +
          (M.rmul (fB 1) m - M.lmul (eA 3) (M.rmul (fB 3) m)) =
          M.rmul (fB 1) m + M.rmul (fB 1) m := by abel
      rw [hL, hR] at hadd
      have hneg := congrArg Neg.neg hadd
      simpa [neg_add] using hneg
    exact (smul_right_injective M.carrier two_ne_zero_Q) hsum
  -- Commutation of x and f₂/f₃ resulting from the collapse:
  have hcomm_0 : ∀ m, M.rmul (fB 3) (M.lmul (eA 2) m) = M.lmul (eA 2) (M.rmul (fB 2) m) := by
    intro m
    have h := hc_x_f2 m
    rw [hg_on_0] at h
    exact add_left_cancel ((add_comm _ _).trans h)
  have hcomm_1 : ∀ m, M.rmul (fB 2) (M.lmul (eA 2) m) = M.lmul (eA 2) (M.rmul (fB 3) m) := by
    intro m
    have h := hc_x_f3 m
    rw [hg_on_1] at h
    have h' : M.rmul (fB 2) (M.lmul (eA 2) m) + (-M.rmul (fB 1) m) =
        M.lmul (eA 2) (M.rmul (fB 3) m) + (-M.rmul (fB 1) m) := by
      simpa [sub_eq_add_neg, add_comm] using h
    exact add_right_cancel h'
  -- Helper builders for T₊- and T₋-vectors from an f₀-fixed or f₁-fixed vector killed by x, f₂, f₃:
  have mkPlus : ∀ v, v ≠ 0 → M.rmul (fB 0) v = v →
      M.lmul (eA 2) v = 0 → M.rmul (fB 2) v = 0 → IsTPlusVec M v := by
    intro v hv hv0 hx hf2
    refine ⟨hv, ?_, hx, hv0, ?_, hf2, ?_⟩
    · rw [← hv0]; exact hg_on_0 v
    · rw [← hv0]; exact hR01 v
    · rw [← hv0]; exact hR03 v
  have mkMinus : ∀ v, v ≠ 0 → M.rmul (fB 1) v = v →
      M.lmul (eA 2) v = 0 → M.rmul (fB 3) v = 0 → IsTMinusVec M v := by
    intro v hv hv1 hx hf3
    refine ⟨hv, ?_, hx, ?_, hv1, ?_, hf3⟩
    · rw [← hv1]; exact hg_on_1 v
    · rw [← hv1]; exact hR10 v
    · rw [← hv1]; exact hR12 v
  -- Pick a non-zero element and split along 1 = f₀ + f₁:
  rcases cm_exists_ne_zero M hM with ⟨m, hm⟩
  have hsplit : m = M.rmul (fB 0) m + M.rmul (fB 1) m := by
    conv_lhs => rw [← M.rmul_one m, b4_one_eq]
    simp
  by_cases hm0 : M.rmul (fB 0) m ≠ 0
  · let u := M.rmul (fB 0) m
    have hu0 : M.rmul (fB 0) u = u := hR00 m
    by_cases hfx : M.rmul (fB 3) (M.lmul (eA 2) u) ≠ 0
    · refine Or.inl ⟨M.rmul (fB 3) (M.lmul (eA 2) u), mkPlus _ hfx (hR30 _) ?_ (hR32 _)⟩
      rw [← hcomm_1, hLxx, map_zero]
    · push Not at hfx
      have hxf : M.lmul (eA 2) (M.rmul (fB 2) u) = 0 := by rw [← hcomm_0]; exact hfx
      by_cases hxu : M.lmul (eA 2) u ≠ 0
      · refine Or.inr ⟨M.lmul (eA 2) u, mkMinus _ hxu ?_ (hLxx u) hfx⟩
        rw [hc_x_f0, hu0]
      · push Not at hxu
        by_cases hf2u : M.rmul (fB 2) u ≠ 0
        · exact Or.inr ⟨M.rmul (fB 2) u, mkMinus _ hf2u (hR21 u) hxf (hR23 u)⟩
        · push Not at hf2u
          exact Or.inl ⟨u, mkPlus u hm0 hu0 hxu hf2u⟩
  · push Not at hm0
    have hm1 : M.rmul (fB 1) m ≠ 0 := fun h1 => hm (by rw [hsplit, hm0, h1, add_zero])
    let u := M.rmul (fB 1) m
    have hu1 : M.rmul (fB 1) u = u := hR11 m
    by_cases hfx : M.rmul (fB 2) (M.lmul (eA 2) u) ≠ 0
    · refine Or.inr ⟨M.rmul (fB 2) (M.lmul (eA 2) u), mkMinus _ hfx (hR21 _) ?_ (hR23 _)⟩
      rw [← hcomm_0, hLxx, map_zero]
    · push Not at hfx
      have hxf : M.lmul (eA 2) (M.rmul (fB 3) u) = 0 := by rw [← hcomm_1]; exact hfx
      by_cases hxu : M.lmul (eA 2) u ≠ 0
      · refine Or.inl ⟨M.lmul (eA 2) u, mkPlus _ hxu ?_ (hLxx u) hfx⟩
        rw [hc_x_f1, hu1]
      · push Not at hxu
        by_cases hf3u : M.rmul (fB 3) u ≠ 0
        · exact Or.inl ⟨M.rmul (fB 3) u, mkPlus _ hf3u (hR30 u) hxf (hR32 u)⟩
        · push Not at hf3u
          exact Or.inr ⟨u, mkMinus u hm1 hu1 hxu hf3u⟩

private lemma cm_simple_classification (M : CompatibleMod eta.{u}) (hM : IsCatSimple M) :
    Nonempty (M ≅ modTP.{u}) ∨ Nonempty (M ≅ modTM.{u}) := by
  rcases cm_exists_eigenvec M hM.1 with ⟨w, hw⟩ | ⟨w, hw⟩
  · let f : modTP.{u} ⟶ M := homFromTPlus M w hw
    have hinj : Function.Injective f.toLinearMap := fun r s hrs =>
      smul_left_injective QField.{u} hw.1 hrs
    have hnz : ¬ IsZero modTP.{u} :=
      cm_not_zero modTP ⟨(1 : QField.{u}), (one_ne_zero : (1 : QField.{u}) ≠ 0)⟩
    rcases hM.2 modTP f (cm_mono_of_injective f hinj) with hz | hIso
    · exact False.elim (hnz hz)
    · have : IsIso f := hIso
      exact Or.inl ⟨(asIso f).symm⟩
  · let f : modTM.{u} ⟶ M := homFromTMinus M w hw
    have hinj : Function.Injective f.toLinearMap := fun r s hrs =>
      smul_left_injective QField.{u} hw.1 hrs
    have hnz : ¬ IsZero modTM.{u} :=
      cm_not_zero modTM ⟨(1 : QField.{u}), (one_ne_zero : (1 : QField.{u}) ≠ 0)⟩
    rcases hM.2 modTM f (cm_mono_of_injective f hinj) with hz | hIso
    · exact False.elim (hnz hz)
    · have : IsIso f := hIso
      exact Or.inr ⟨(asIso f).symm⟩

theorem refute_main : ¬ (type_of% @OMA.S_mo_277316.main.{u}) := by
  intro hmain
  rcases hmain QField.{u} H4.{u} B4.{u} eta.{u} eta_isSkew with ⟨E⟩
  exact no_equiv_three_two E modS₁ modS₂ modS₃
    modS₁_simple modS₂_simple modS₃_simple
    modS₁_not_iso_S₂ modS₁_not_iso_S₃ modS₂_not_iso_S₃
    modTP modTM cm_simple_classification

end Mo277316Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277316.main) :=
  Mo277316Disproof.refute_main
