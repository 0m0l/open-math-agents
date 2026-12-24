import OMAStatements.S_mo_314570

namespace MO314570

universe u v

variable {k : Type u} {V W : Type v} [Field k]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Every linear arrow, with no bound on dimension, is equivalent to the
arrow that kills its kernel and identifies its image summand. -/
theorem arrow_split (f : V →ₗ[k] W) :
    ∃ D : Submodule k W,
      ∃ source : (LinearMap.ker f × LinearMap.range f) ≃ₗ[k] V,
        ∃ target : (LinearMap.range f × D) ≃ₗ[k] W,
          ∀ x : LinearMap.ker f × LinearMap.range f, f (source x) = target (x.2, 0) := by
  obtain ⟨C, hC⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨D, hD⟩ := (LinearMap.range f).exists_isCompl
  let src := Submodule.prodEquivOfIsCompl _ _ hC
  let dst := Submodule.prodEquivOfIsCompl _ _ hD
  let g : C →ₗ[k] LinearMap.range f := f.rangeRestrict.comp C.subtype
  have hg (x : C) : (g x : W) = f x := rfl
  have hgi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    apply Subtype.ext
    have hfx : f x = 0 := by
      rw [← hg, hx]
      rfl
    exact (Submodule.disjoint_def.mp hC.disjoint) x hfx x.property
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨v, hv⟩ := y.property
    let x := src.symm v
    have hv' : (x.1 : V) + x.2 = v := src.apply_symm_apply v
    refine ⟨x.2, Subtype.ext ?_⟩
    rw [hg, ← hv, ← hv', map_add, LinearMap.mem_ker.mp x.1.property, zero_add]
  let e := LinearEquiv.ofBijective g ⟨hgi, hgs⟩
  let source := ((LinearEquiv.refl k (LinearMap.ker f)).prodCongr e.symm).trans src
  refine ⟨D, source, dst, ?_⟩
  intro x
  change f ((x.1 : V) + (e.symm x.2 : C)) = (x.2 : W) + 0
  rw [map_add, LinearMap.mem_ker.mp x.1.property, zero_add, add_zero, ← hg]
  exact congrArg Subtype.val (e.apply_symm_apply x.2)

/-- A concrete model for the path algebra of a single arrow. -/
abbrev OneArrow (k : Type*) [Field k] :=
  Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

instance (k : Type*) [Field k] : Module.Finite k (OneArrow k) :=
  FiniteDimensional.of_injective (Subalgebra.val (OneArrow k)).toLinearMap Subtype.val_injective

theorem oneArrow_lower_left_zero (k : Type*) [Field k] (x : OneArrow k) :
    (x : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  have h : Matrix.BlockTriangular (x : Matrix (Fin 2) (Fin 2) k) (id : Fin 2 → Fin 2) :=
    Matrix.mem_blockTriangularSubalgebra.mp x.property
  exact h (show (0 : Fin 2) < 1 by decide)

/-- The upper triangular matrix action on the target and source of an arrow. -/
def arrowAction (f : V →ₗ[k] W) (a : OneArrow k) : Module.End k (W × V) where
  toFun p :=
    let m : Matrix (Fin 2) (Fin 2) k := a
    (m 0 0 • p.1 + m 0 1 • f p.2, m 1 1 • p.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
    abel
  map_smul' r p := by
    ext <;> simp [smul_add, smul_smul, mul_comm r]

/-- The arrow action respects matrix multiplication and addition. -/
def arrowActionHom (f : V →ₗ[k] W) : OneArrow k →+* Module.End k (W × V) where
  toFun := arrowAction f
  map_zero' := by
    ext p <;> simp [arrowAction]
  map_one' := by
    ext p <;> simp [arrowAction]
  map_add' a b := by
    ext p <;> simp [arrowAction, add_smul]
  map_mul' a b := by
    have hz := oneArrow_lower_left_zero k b
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change ((a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k)) 0 0 • p.1 +
          ((a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k)) 0 1 • f p.2 = _
      simp [Module.End.mul_apply, arrowAction, Matrix.mul_apply, Fin.sum_univ_two, hz, add_smul, smul_add, smul_smul]
      abel
    · change ((a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k)) 1 1 • p.2 = _
      simp [Module.End.mul_apply, arrowAction, Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero, smul_smul]

/-- The module of an arrow, with the target as the first factor. -/
def arrowModule (f : V →ₗ[k] W) : ModuleCat (OneArrow k) :=
  letI : Module (OneArrow k) (W × V) := Module.compHom _ (arrowActionHom f)
  ModuleCat.of (OneArrow k) (W × V)

theorem arrowAction_intertwine {V' W' : Type v}
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] W) (f' : V' →ₗ[k] W')
    (s : V →ₗ[k] V') (t : W →ₗ[k] W') (h : ∀ x, t (f x) = f' (s x))
    (a : OneArrow k) (x : W × V) :
    (t.prodMap s) (arrowAction f a x) = arrowAction f' a ((t.prodMap s) x) := by
  apply Prod.ext <;> simp [arrowAction, h]

open CategoryTheory in
/-- A commuting square induces a module homomorphism. -/
def arrowModuleHom {V' W' : Type v}
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] W) (f' : V' →ₗ[k] W')
    (s : V →ₗ[k] V') (t : W →ₗ[k] W') (h : ∀ x, t (f x) = f' (s x)) :
    arrowModule f ⟶ arrowModule f' := by
  letI : Module (OneArrow k) (W × V) := Module.compHom _ (arrowActionHom f)
  letI : Module (OneArrow k) (W' × V') := Module.compHom _ (arrowActionHom f')
  exact ModuleCat.ofHom
    (show (W × V) →ₗ[OneArrow k] (W' × V') from
      { (t.prodMap s).toAddMonoidHom with
        map_smul' := fun a x => arrowAction_intertwine f f' s t h a x })

open CategoryTheory in
/-- An isomorphism of linear arrows induces an isomorphism of their modules. -/
def arrowModuleCongr {V' W' : Type v}
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] W) (f' : V' →ₗ[k] W')
    (s : V ≃ₗ[k] V') (t : W ≃ₗ[k] W') (h : ∀ x, t (f x) = f' (s x)) :
    arrowModule f ≅ arrowModule f' := by
  letI : Module (OneArrow k) (W × V) := Module.compHom _ (arrowActionHom f)
  letI : Module (OneArrow k) (W' × V') := Module.compHom _ (arrowActionHom f')
  let e := t.prodCongr s
  exact (show (W × V) ≃ₗ[OneArrow k] (W' × V') from
    { e.toAddEquiv with
      map_smul' := fun a x => arrowAction_intertwine f f' s.toLinearMap t.toLinearMap h a x }).toModuleIso

open CategoryTheory in
/-- The arrow-module normal form consists of the kernel, image, and a
complement to the image, with the identity between the image factors. -/
theorem arrowModule_split (f : V →ₗ[k] W) :
    ∃ D : Submodule k W, Nonempty
      (arrowModule ((LinearMap.inl k (LinearMap.range f) D).comp
        (LinearMap.snd k (LinearMap.ker f) (LinearMap.range f))) ≅ arrowModule f) := by
  obtain ⟨D, source, target, h⟩ := arrow_split f
  refine ⟨D, ⟨arrowModuleCongr _ f source target ?_⟩⟩
  intro x
  exact (h x).symm

/-- The nonzero matrix units permitted by the triangular condition. -/
def oneArrowUnit (k : Type*) [Field k] (i j : Fin 2) (h : i ≤ j) : OneArrow k :=
  ⟨Matrix.single i j 1, by
    intro a b hab
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge h) hab⟩

theorem oneArrow_unit_decomposition (k : Type*) [Field k] (x : OneArrow k) :
    x =
      (x : Matrix (Fin 2) (Fin 2) k) 0 0 • oneArrowUnit k 0 0 (by decide) +
      (x : Matrix (Fin 2) (Fin 2) k) 0 1 • oneArrowUnit k 0 1 (by decide) +
      (x : Matrix (Fin 2) (Fin 2) k) 1 1 • oneArrowUnit k 1 1 (by decide) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oneArrowUnit, oneArrow_lower_left_zero]

theorem oneArrow_unit_mul (k : Type*) [Field k] (i j l : Fin 2)
    (hij : i ≤ j) (hjl : j ≤ l) :
    oneArrowUnit k i j hij * oneArrowUnit k j l hjl = oneArrowUnit k i l (hij.trans hjl) := by
  apply Subtype.ext
  change Matrix.single i j (1 : k) * Matrix.single j l 1 = Matrix.single i l 1
  simp [Matrix.single_mul_single_same]

theorem oneArrow_unit_mul_of_ne (k : Type*) [Field k] (i j l m : Fin 2)
    (hij : i ≤ j) (hlm : l ≤ m) (hjl : j ≠ l) :
    oneArrowUnit k i j hij * oneArrowUnit k l m hlm = 0 := by
  apply Subtype.ext
  change Matrix.single i j (1 : k) * Matrix.single l m 1 = 0
  exact Matrix.single_mul_single_of_ne (1 : k) i j l hjl 1

theorem oneArrow_diag_sum (k : Type*) [Field k] :
    oneArrowUnit k 0 0 (by decide) + oneArrowUnit k 1 1 (by decide) = 1 := by
  symm
  simpa using oneArrow_unit_decomposition k 1

section Recover

variable (M : ModuleCat.{v} (OneArrow k))

local instance moduleScalars : Module k M := Module.compHom M (algebraMap k (OneArrow k))

/-- Multiplication by a triangular matrix is linear over the central scalars. -/
def oneArrowActLinear (a : OneArrow k) : M →ₗ[k] M where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' c x := by
    change a • (algebraMap k (OneArrow k) c • x) = algebraMap k (OneArrow k) c • (a • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- The subspace selected by a diagonal matrix unit. -/
def oneArrowPart (i : Fin 2) : Submodule k M :=
  LinearMap.range (oneArrowActLinear M (oneArrowUnit k i i le_rfl))

theorem oneArrowPart_diag (i : Fin 2) (x : oneArrowPart M i) :
    oneArrowUnit k i i le_rfl • (x : M) = (x : M) := by
  obtain ⟨y, hy⟩ := x.property
  change oneArrowUnit k i i le_rfl • y = (x : M) at hy
  rw [← hy, ← mul_smul, oneArrow_unit_mul]

theorem oneArrowPart_cross {i j : Fin 2} (h : i ≠ j) (x : oneArrowPart M j) :
    oneArrowUnit k i i le_rfl • (x : M) = 0 := by
  obtain ⟨y, hy⟩ := x.property
  change oneArrowUnit k j j le_rfl • y = (x : M) at hy
  rw [← hy, ← mul_smul, oneArrow_unit_mul_of_ne _ _ _ _ _ _ _ h, zero_smul]

/-- The off-diagonal matrix unit sends the source subspace into the target. -/
def recoverArrow : oneArrowPart M 1 →ₗ[k] oneArrowPart M 0 :=
  ((oneArrowActLinear M (oneArrowUnit k 0 1 (by decide))).comp
    (oneArrowPart M 1).subtype).codRestrict (oneArrowPart M 0) fun x => by
      refine ⟨oneArrowUnit k 0 1 (by decide) • (x : M), ?_⟩
      change oneArrowUnit k 0 0 le_rfl • (oneArrowUnit k 0 1 (by decide) • (x : M)) =
        oneArrowUnit k 0 1 (by decide) • (x : M)
      rw [← mul_smul, oneArrow_unit_mul]

/-- The complementary diagonal idempotents split the underlying vector space. -/
def oneArrowSplit : (oneArrowPart M 0 × oneArrowPart M 1) ≃ₗ[k] M where
  toFun p := (p.1 : M) + p.2
  invFun x := (⟨_, x, rfl⟩, ⟨_, x, rfl⟩)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change oneArrowUnit k 0 0 le_rfl • ((p.1 : M) + p.2) = (p.1 : M)
      rw [smul_add, oneArrowPart_diag, oneArrowPart_cross M (by decide : (0 : Fin 2) ≠ 1), add_zero]
    · change oneArrowUnit k 1 1 le_rfl • ((p.1 : M) + p.2) = (p.2 : M)
      rw [smul_add, oneArrowPart_diag, oneArrowPart_cross M (by decide : (1 : Fin 2) ≠ 0), zero_add]
  right_inv x := by
    change oneArrowUnit k 0 0 le_rfl • x + oneArrowUnit k 1 1 le_rfl • x = x
    rw [← add_smul, oneArrow_diag_sum, one_smul]
  map_add' p q := by
    change ((p.1 : M) + q.1) + ((p.2 : M) + q.2) =
      ((p.1 : M) + p.2) + ((q.1 : M) + q.2)
    abel
  map_smul' c p := by
    change c • (p.1 : M) + c • (p.2 : M) = c • ((p.1 : M) + p.2)
    rw [smul_add]

private theorem oneArrow_offdiag_target (x : oneArrowPart M 0) :
    oneArrowUnit k 0 1 (by decide) • (x : M) = 0 := by
  obtain ⟨y, hy⟩ := x.property
  change oneArrowUnit k 0 0 le_rfl • y = (x : M) at hy
  rw [← hy, ← mul_smul, oneArrow_unit_mul_of_ne _ _ _ _ _ _ _ (by decide), zero_smul]

private theorem oneArrowSplit_action (a : OneArrow k) (p : oneArrowPart M 0 × oneArrowPart M 1) :
    oneArrowSplit M (arrowAction (recoverArrow M) a p) = a • oneArrowSplit M p := by
  let m : Matrix (Fin 2) (Fin 2) k := a
  change (m 0 0 • (p.1 : M) + m 0 1 • (oneArrowUnit k 0 1 (by decide) • (p.2 : M))) +
    m 1 1 • (p.2 : M) = a • ((p.1 : M) + p.2)
  have scalarAction (c : k) (b : OneArrow k) (x : M) : (c • b) • x = c • (b • x) := by
    change (c • b) • x = algebraMap k (OneArrow k) c • (b • x)
    rw [Algebra.smul_def, mul_smul]
  conv_rhs => rw [oneArrow_unit_decomposition k a]
  rw [add_smul, add_smul, scalarAction, scalarAction, scalarAction]
  simp only [smul_add, oneArrowPart_diag, oneArrowPart_cross M (by decide : (0 : Fin 2) ≠ 1),
    oneArrowPart_cross M (by decide : (1 : Fin 2) ≠ 0), oneArrow_offdiag_target, add_zero, zero_add]
  rfl

open CategoryTheory in
/-- Every triangular-algebra module is the module of its recovered arrow. -/
def recoverArrowIso : arrowModule (recoverArrow M) ≅ M := by
  let P := oneArrowPart M 0 × oneArrowPart M 1
  letI : Module (OneArrow k) P := Module.compHom _ (arrowActionHom (recoverArrow M))
  exact (show P ≃ₗ[OneArrow k] M from
    { (oneArrowSplit M).toAddEquiv with
      map_smul' := fun a p => oneArrowSplit_action M a p }).toModuleIso

open CategoryTheory in
/-- The arrow-module normal form holds for every module over the algebra. -/
theorem oneArrowModule_split :
    ∃ D : Submodule k (oneArrowPart M 0), Nonempty
      (arrowModule ((LinearMap.inl k (LinearMap.range (recoverArrow M)) D).comp
        (LinearMap.snd k (LinearMap.ker (recoverArrow M)) (LinearMap.range (recoverArrow M)))) ≅ M) := by
  obtain ⟨D, ⟨e⟩⟩ := arrowModule_split (recoverArrow M)
  exact ⟨D, ⟨e ≪≫ recoverArrowIso M⟩⟩

end Recover

open CategoryTheory in
/-- In basis coordinates, a module over the one-arrow algebra has three
independent finitely supported coordinates: kernel, image, and cokernel. -/
theorem oneArrowModule_finsupp_split (M : ModuleCat.{max u v} (OneArrow k)) :
    ∃ (I J L : Type (max u v)), Nonempty
      (arrowModule ((LinearMap.inl k (J →₀ k) (L →₀ k)).comp
        (LinearMap.snd k (I →₀ k) (J →₀ k))) ≅ M) := by
  obtain ⟨D, ⟨h⟩⟩ := oneArrowModule_split M
  let U := LinearMap.ker (recoverArrow M)
  let W := LinearMap.range (recoverArrow M)
  let bU := Module.Basis.ofVectorSpace k U
  let bW := Module.Basis.ofVectorSpace k W
  let bD := Module.Basis.ofVectorSpace k D
  refine ⟨_, _, _, ⟨(arrowModuleCongr _ _
    (bU.repr.symm.prodCongr bW.repr.symm)
    (bW.repr.symm.prodCongr bD.repr.symm) ?_) ≪≫ h⟩⟩
  intro x
  change (bW.repr.symm x.2, bD.repr.symm 0) = (bW.repr.symm x.2, 0)
  rw [map_zero]

section Coproduct

open CategoryTheory CategoryTheory.Limits

variable {ι : Type v} {S T : ι → Type v}
  [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)]
  [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]

/-- Forming an arrow module commutes with arbitrary direct sums of arrows. -/
noncomputable def arrowModule_coproduct (f : ∀ i, S i →ₗ[k] T i) :
    arrowModule (DFinsupp.mapRange.linearMap f) ≅ ∐ (fun i => arrowModule (f i)) := by
  classical
  let R := OneArrow k
  let M (i : ι) := arrowModule (f i)
  let N := arrowModule (DFinsupp.mapRange.linearMap f)
  let join (w : Π₀ i, T i) (x : Π₀ i, S i) : Π₀ i, M i :=
    DFinsupp.zipWith (fun _ a b => (a, b)) (fun _ => rfl) w x
  let fst (x : Π₀ i, M i) : Π₀ i, T i :=
    DFinsupp.mapRange (fun _ x => x.1) (fun _ => rfl) x
  let snd (x : Π₀ i, M i) : Π₀ i, S i :=
    DFinsupp.mapRange (fun _ x => x.2) (fun _ => rfl) x
  have hj (w x i) : join w x i = (w i, x i) := rfl
  have hfst (x i) : fst x i = (x i).1 := rfl
  have hsnd (x i) : snd x i = (x i).2 := rfl
  let e : N ≃ₗ[R] (Π₀ i, M i) :=
    { toFun := fun x => join x.1 x.2
      invFun := fun x => (fst x, snd x)
      left_inv := by
        intro x
        apply Prod.ext <;> apply DFinsupp.ext <;> intro i
        · exact congrArg Prod.fst (hj x.1 x.2 i)
        · exact congrArg Prod.snd (hj x.1 x.2 i)
      right_inv := by
        intro x
        apply DFinsupp.ext
        intro i
        exact (hj _ _ _).trans (Prod.ext (hfst x i) (hsnd x i))
      map_add' := by
        intro x y
        apply DFinsupp.ext
        intro i
        exact (hj _ _ _).trans (rfl.trans (congrArg₂ (· + ·) (hj x.1 x.2 i) (hj y.1 y.2 i)).symm)
      map_smul' := by
        intro a x
        apply DFinsupp.ext
        intro i
        rw [DFinsupp.smul_apply, hj, hj]
        rfl }
  exact e.toModuleIso ≪≫ (ModuleCat.coprodIsoDirectSum M).symm

/-- The arrow on finitely supported coordinates is the coproduct of
copies of the original arrow module. -/
noncomputable def arrowModule_finsupp_coproduct (f : V →ₗ[k] W) :
    arrowModule (Finsupp.mapRange.linearMap f : (ι →₀ V) →ₗ[k] (ι →₀ W)) ≅
      ∐ (fun _ : ι => arrowModule f) := by
  classical
  refine arrowModuleCongr _ _
    (finsuppLEquivDirectSum k V ι) (finsuppLEquivDirectSum k W ι) ?_ ≪≫
      arrowModule_coproduct (fun _ : ι => f)
  intro x
  apply DFinsupp.ext
  intro i
  simp [finsuppLEquivDirectSum_apply]
  rfl

/-- The arrow in normal form is the finite product of its kernel,
identity, and cokernel arrows. -/
noncomputable def arrowModule_normalFormProduct
    {U L H : Type v}
    [AddCommGroup U] [Module k U] [AddCommGroup L] [Module k L]
    [AddCommGroup H] [Module k H] :
    arrowModule ((LinearMap.inl k L H).comp (LinearMap.snd k U L)) ≅
      ModuleCat.of (OneArrow k)
        (arrowModule (0 : U →ₗ[k] PUnit.{v+1}) ×
          arrowModule (LinearMap.id : L →ₗ[k] L) ×
          arrowModule (0 : PUnit.{v+1} →ₗ[k] H)) := by
  let R := OneArrow k
  let f := (LinearMap.inl k L H).comp (LinearMap.snd k U L)
  let A := arrowModule (0 : U →ₗ[k] PUnit.{v+1})
  let B := arrowModule (LinearMap.id : L →ₗ[k] L)
  let D := arrowModule (0 : PUnit.{v+1} →ₗ[k] H)
  let e : arrowModule f ≃ₗ[R] A × B × D :=
    { toFun := fun x => ((PUnit.unit, x.2.1), (x.1.1, x.2.2), (x.1.2, PUnit.unit))
      invFun := fun x => ((x.2.1.1, x.2.2.1), (x.1.2, x.2.1.2))
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨⟩, _⟩, ⟨_, _⟩, ⟨_, ⟨⟩⟩⟩
        rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a x
        change ((PUnit.unit, ((a : Matrix (Fin 2) (Fin 2) k) 1 1) • x.2.1),
          (((a : Matrix (Fin 2) (Fin 2) k) 0 0) • x.1.1 +
            ((a : Matrix (Fin 2) (Fin 2) k) 0 1) • x.2.2,
            ((a : Matrix (Fin 2) (Fin 2) k) 1 1) • x.2.2),
          (((a : Matrix (Fin 2) (Fin 2) k) 0 0) • x.1.2 +
            ((a : Matrix (Fin 2) (Fin 2) k) 0 1) • (0 : H), PUnit.unit)) = _
        rfl }
  exact e.toModuleIso

end Coproduct

theorem arrowAction_scalar (f : V →ₗ[k] W) (c : k) (p : W × V) :
    arrowAction f (algebraMap k (OneArrow k) c) p = c • p := by
  apply Prod.ext <;> simp [arrowAction, Algebra.algebraMap_eq_smul_one]

theorem arrowAction_unit_target (f : V →ₗ[k] W) (p : W × V) :
    arrowAction f (oneArrowUnit k 0 0 le_rfl) p = (p.1, 0) := by
  apply Prod.ext <;> simp [arrowAction, oneArrowUnit]

theorem arrowAction_unit_source (f : V →ₗ[k] W) (p : W × V) :
    arrowAction f (oneArrowUnit k 1 1 le_rfl) p = (0, p.2) := by
  apply Prod.ext <;> simp [arrowAction, oneArrowUnit]

theorem arrowAction_unit_arrow (f : V →ₗ[k] W) (p : W × V) :
    arrowAction f (oneArrowUnit k 0 1 (by decide)) p = (f p.2, 0) := by
  apply Prod.ext <;> simp [arrowAction, oneArrowUnit]

section Morphisms

open CategoryTheory

variable {V' W' : Type v} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
variable {f : V →ₗ[k] W} {f' : V' →ₗ[k] W'}

theorem arrowModule_map_action (g : arrowModule f ⟶ arrowModule f') (a : OneArrow k) (p : W × V) :
    g (arrowAction f a p) = arrowAction f' a (g p) :=
  g.hom.map_smul a p

def arrowModule_underlyingLinear (g : arrowModule f ⟶ arrowModule f') : (W × V) →ₗ[k] (W' × V') where
  toFun := g
  map_add' := g.hom.map_add
  map_smul' c p := by
    let G : W × V → W' × V' := g
    change G (c • p) = c • G p
    have H : G (arrowAction f (algebraMap k (OneArrow k) c) p) =
        arrowAction f' (algebraMap k (OneArrow k) c) (G p) :=
      arrowModule_map_action g (algebraMap k (OneArrow k) c) p
    simpa only [arrowAction_scalar] using H

/-- Every homomorphism of arrow modules is determined by a commuting square. -/
theorem arrowModuleHom_exists (g : arrowModule f ⟶ arrowModule f') :
    ∃ (s : V →ₗ[k] V') (t : W →ₗ[k] W') (h : ∀ x, t (f x) = f' (s x)),
      g = arrowModuleHom f f' s t h := by
  let G := arrowModule_underlyingLinear g
  let s := (LinearMap.snd k W' V').comp (G.comp (LinearMap.inr k W V))
  let t := (LinearMap.fst k W' V').comp (G.comp (LinearMap.inl k W V))
  have hact (a : OneArrow k) (p : W × V) :
      G (arrowAction f a p) = arrowAction f' a (G p) :=
    arrowModule_map_action g a p
  have hs (x : V) : G (0, x) = (0, s x) := by
    change G (0, x) = (0, (G (0, x)).2)
    simpa only [arrowAction_unit_source] using hact (oneArrowUnit k 1 1 le_rfl) (0, x)
  have ht (x : W) : G (x, 0) = (t x, 0) := by
    change G (x, 0) = ((G (x, 0)).1, 0)
    simpa only [arrowAction_unit_target] using hact (oneArrowUnit k 0 0 le_rfl) (x, 0)
  have h (x : V) : t (f x) = f' (s x) := by
    have H := hact (oneArrowUnit k 0 1 (by decide)) (0, x)
    simp only [arrowAction_unit_arrow, ht, hs] at H
    exact congrArg Prod.fst H
  refine ⟨s, t, h, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change G p = (t p.1, s p.2)
  calc
    G p = G ((p.1, 0) + (0, p.2)) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    _ = G (p.1, 0) + G (0, p.2) := G.map_add _ _
    _ = _ := by simp only [ht, hs, Prod.mk_add_mk, add_zero, zero_add]

theorem arrowModuleHom_eq_zero_iff (s : V →ₗ[k] V') (t : W →ₗ[k] W')
    (h : ∀ x, t (f x) = f' (s x)) :
    arrowModuleHom f f' s t h = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro he
    constructor
    · apply LinearMap.ext
      intro x
      exact congrArg (fun g : arrowModule f ⟶ arrowModule f' => (g (0, x) : W' × V').2) he
    · apply LinearMap.ext
      intro x
      exact congrArg (fun g : arrowModule f ⟶ arrowModule f' => (g (x, 0) : W' × V').1) he
  · rintro ⟨rfl, rfl⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

end Morphisms

open CategoryTheory in
/-- An injective arrow gives a projective module. The correction to the
target lift is obtained by splitting the injective arrow over the field. -/
theorem arrowModule_projective_of_injective (f : V →ₗ[k] W) (hf : Function.Injective f) :
    Projective (arrowModule f) := by
  constructor
  intro E X g e he
  let iE := recoverArrowIso E
  let iX := recoverArrowIso X
  let e' := iE.hom ≫ e ≫ iX.inv
  let g' := g ≫ iX.inv
  have he' : Epi e' := by dsimp [e']; infer_instance
  obtain ⟨s, t, hst, heq⟩ := arrowModuleHom_exists e'
  obtain ⟨u, w, huw, hgq⟩ := arrowModuleHom_exists g'
  have hsurj := (ModuleCat.epi_iff_surjective e').mp he'
  rw [heq] at hsurj
  have hS : Function.Surjective s := by
    intro x
    obtain ⟨p, hp⟩ := hsurj (0, x)
    exact ⟨p.2, congrArg Prod.snd hp⟩
  have hT : Function.Surjective t := by
    intro x
    obtain ⟨p, hp⟩ := hsurj (x, 0)
    exact ⟨p.1, congrArg Prod.fst hp⟩
  obtain ⟨u₀, hu₀⟩ := hS.surjective_linearMapComp_left u
  obtain ⟨w₀, hw₀⟩ := hT.surjective_linearMapComp_left w
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have heS (x : V) : s (u₀ x) = u x := LinearMap.congr_fun hu₀ x
  have heT (x : W) : t (w₀ x) = w x := LinearMap.congr_fun hw₀ x
  have hlf (x : V) : l (f x) = x := LinearMap.congr_fun hl x
  let w' := w₀ + (((recoverArrow E).comp u₀ - w₀.comp f).comp l)
  have hsquare (x : V) : w' (f x) = recoverArrow E (u₀ x) := by
    change w₀ (f x) + (recoverArrow E (u₀ (l (f x))) - w₀ (f (l (f x)))) = _
    rw [hlf]
    abel
  have htarget (x : W) : t (w' x) = w x := by
    change t (w₀ x + (recoverArrow E (u₀ (l x)) - w₀ (f (l x)))) = _
    rw [map_add, map_sub, heT, hst, heS, heT, ← huw, sub_self, add_zero]
  let g₀ := arrowModuleHom f (recoverArrow E) u₀ w' hsquare
  have hcomp : g₀ ≫ e' = g' := by
    rw [heq, hgq]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change (t (w' p.1), s (u₀ p.2)) = (w p.1, u p.2)
    rw [htarget, heS]
  refine ⟨g₀ ≫ iE.hom, (cancel_mono iX.inv).mp ?_⟩
  simpa only [e', g', Category.assoc] using hcomp

section Resolution

open CategoryTheory

/-- An arrow with zero source. -/
abbrev zeroSource (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] :=
  arrowModule (0 : PUnit.{v+1} →ₗ[k] V)

def arrowResolutionIn (f : V →ₗ[k] W) :
    zeroSource k V ⟶ arrowModule (LinearMap.inl k V W) :=
  arrowModuleHom _ _ 0 ((LinearMap.id : V →ₗ[k] V).prod (-f)) (by simp)

def arrowResolutionOut (f : V →ₗ[k] W) :
    arrowModule (LinearMap.inl k V W) ⟶ arrowModule f :=
  arrowModuleHom _ _ LinearMap.id (f.coprod LinearMap.id) (by simp)

def arrowResolution (f : V →ₗ[k] W) : ShortComplex (ModuleCat (OneArrow k)) :=
  ShortComplex.mk (arrowResolutionIn f) (arrowResolutionOut f) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f x.1 + -f x.1, (0 : V)) = (0, 0)
    simp)

theorem arrowResolution_shortExact (f : V →ₗ[k] W) : (arrowResolution f).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (arrowResolution f)).mpr
    intro p
    change (f p.1.1 + p.1.2, p.2) = (0, 0) ↔
      ∃ z : V × PUnit.{v+1}, ((z.1, -f z.1), (0 : V)) = p
    constructor
    · intro he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change f p.1.1 + p.1.2 = 0 at h₁
      change p.2 = 0 at h₂
      refine ⟨(p.1.1, PUnit.unit), Prod.ext (Prod.ext rfl ?_) h₂.symm⟩
      exact (eq_neg_of_add_eq_zero_right h₁).symm
    · rintro ⟨z, rfl⟩
      simp
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y he
    change ((x.1, -f x.1), (0 : V)) = ((y.1, -f y.1), (0 : V)) at he
    exact Prod.ext (congrArg (fun z : (V × W) × V => z.1.1) he) (Subsingleton.elim _ _)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    refine ⟨((0, x.1), x.2), ?_⟩
    change (f 0 + x.1, x.2) = x
    rw [map_zero, zero_add]
    rfl

theorem arrowResolution_projective (f : V →ₗ[k] W) :
    Projective (arrowResolution f).X₁ ∧ Projective (arrowResolution f).X₂ := by
  constructor
  · exact arrowModule_projective_of_injective (0 : PUnit.{v+1} →ₗ[k] V)
      (fun _ _ _ => Subsingleton.elim _ _)
  · exact arrowModule_projective_of_injective (LinearMap.inl k V W) LinearMap.inl_injective

/-- All modules over the one-arrow algebra have projective dimension at most one. -/
theorem oneArrowModule_projective_resolution (M : ModuleCat.{v} (OneArrow k)) :
    ∃ (P₀ P₁ : ModuleCat.{v} (OneArrow k)) (i : P₁ ⟶ P₀) (p : P₀ ⟶ M) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact := by
  let S := arrowResolution (recoverArrow M)
  let e : S.X₃ ≅ M := recoverArrowIso M
  have hz : S.f ≫ (S.g ≫ e.hom) = 0 := by
    rw [← Category.assoc, S.zero]
    simp
  let T := ShortComplex.mk S.f (S.g ≫ e.hom) hz
  have hIso : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    (by change 𝟙 _ ≫ S.f = S.f ≫ 𝟙 _; simp)
    (by change 𝟙 _ ≫ (S.g ≫ e.hom) = S.g ≫ e.hom; simp)
  have hp := arrowResolution_projective (recoverArrow M)
  exact ⟨S.X₂, S.X₁, S.f, S.g ≫ e.hom, hz, hp.2, hp.1,
    ShortComplex.shortExact_of_iso hIso (arrowResolution_shortExact (recoverArrow M))⟩

end Resolution

section StandardModules

open CategoryTheory

variable (k : Type u) [Field k]

abbrev arrowTargetSimple : ModuleCat.{u} (OneArrow k) := zeroSource k k

abbrev arrowIdentity : ModuleCat.{u} (OneArrow k) :=
  arrowModule (LinearMap.id : k →ₗ[k] k)

abbrev arrowSourceSimple : ModuleCat.{u} (OneArrow k) :=
  arrowModule (0 : k →ₗ[k] PUnit.{u+1})

open CategoryTheory.Limits in
/-- Each of the three coordinates of a module is a coproduct of copies
of the corresponding standard module. -/
theorem oneArrowModule_standardCoproductFactors (M : ModuleCat.{u} (OneArrow k)) :
    ∃ (I J L : Type u), Nonempty (M ≅ ModuleCat.of (OneArrow k)
      ((↑(∐ (fun _ : I => arrowSourceSimple k) : ModuleCat (OneArrow k))) ×
        (↑(∐ (fun _ : J => arrowIdentity k) : ModuleCat (OneArrow k))) ×
        (↑(∐ (fun _ : L => arrowTargetSimple k) : ModuleCat (OneArrow k))))) := by
  classical
  obtain ⟨I, J, L, ⟨h⟩⟩ := oneArrowModule_finsupp_split M
  let eZero (X : Type u) : PUnit.{u+1} ≃ₗ[k] (X →₀ PUnit.{u+1}) :=
    LinearEquiv.ofBijective 0 ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, by ext⟩⟩
  let eI : arrowModule (0 : (I →₀ k) →ₗ[k] PUnit.{u+1}) ≅
      ∐ (fun _ : I => arrowSourceSimple k) :=
    arrowModuleCongr _ _ (LinearEquiv.refl _ _) (eZero I)
      (by intro x; ext) ≪≫
      arrowModule_finsupp_coproduct (ι := I) (0 : k →ₗ[k] PUnit.{u+1})
  let eJ : arrowModule (LinearMap.id : (J →₀ k) →ₗ[k] (J →₀ k)) ≅
      ∐ (fun _ : J => arrowIdentity k) := by
    simpa only [Finsupp.mapRange.linearMap_id] using
      arrowModule_finsupp_coproduct (ι := J) (LinearMap.id : k →ₗ[k] k)
  let eL : arrowModule (0 : PUnit.{u+1} →ₗ[k] (L →₀ k)) ≅
      ∐ (fun _ : L => arrowTargetSimple k) :=
    arrowModuleCongr _ _ (eZero L) (LinearEquiv.refl _ _)
      (by intro x; ext i; rfl) ≪≫
      arrowModule_finsupp_coproduct (ι := L) (0 : PUnit.{u+1} →ₗ[k] k)
  exact ⟨I, J, L, ⟨h.symm ≪≫ arrowModule_normalFormProduct ≪≫
    (eI.toLinearEquiv.prodCongr (eJ.toLinearEquiv.prodCongr eL.toLinearEquiv)).toModuleIso⟩⟩

open CategoryTheory.Limits in
/-- The concrete product of two modules is their binary coproduct. -/
noncomputable def moduleProductIsoCoprod {R : Type u} [Ring R]
    (X Y : ModuleCat.{v} R) : ModuleCat.of R (X × Y) ≅ X ⨿ Y := by
  let l := ModuleCat.ofHom (LinearMap.inl R X Y)
  let r := ModuleCat.ofHom (LinearMap.inr R X Y)
  refine (colimit.isoColimitCocone ⟨BinaryCofan.mk l r, BinaryCofan.isColimitMk
    (fun s => ModuleCat.ofHom (s.inl.hom.coprod s.inr.hom)) ?_ ?_ ?_⟩).symm
  · intro s
    apply ModuleCat.hom_ext
    exact LinearMap.coprod_inl _ _
  · intro s
    apply ModuleCat.hom_ext
    exact LinearMap.coprod_inr _ _
  · intro s m hl hr
    apply ModuleCat.hom_ext
    apply LinearMap.prod_ext
    · exact (congrArg ModuleCat.Hom.hom hl).trans (LinearMap.coprod_inl _ _).symm
    · exact (congrArg ModuleCat.Hom.hom hr).trans (LinearMap.coprod_inr _ _).symm

/-- Put two families on the two summands of their index type. -/
abbrev sumFamily {I J A : Type*} (X : I → A) (Y : J → A) : I ⊕ J → A :=
  @Sum.rec I J (fun _ => A) X Y

open CategoryTheory.Limits in
/-- A coproduct indexed by a sum is the binary coproduct of the two
coproducts indexed by its summands. -/
noncomputable def coproductSumIso {C : Type u} [Category.{v} C]
    {I J : Type*} (X : I → C) (Y : J → C) [HasCoproduct X] [HasCoproduct Y]
    [HasCoproduct (sumFamily X Y)] [HasBinaryCoproduct (∐ X) (∐ Y)] :
    (∐ X) ⨿ (∐ Y) ≅ ∐ (sumFamily X Y) where
  hom := coprod.desc
    (Sigma.desc (fun i => Sigma.ι (sumFamily X Y) (Sum.inl i)))
    (Sigma.desc (fun j => Sigma.ι (sumFamily X Y) (Sum.inr j)))
  inv := Sigma.desc fun i => match i with
    | .inl j => Sigma.ι X j ≫ coprod.inl
    | .inr j => Sigma.ι Y j ≫ coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext
    · apply Sigma.hom_ext
      intro i
      simp only [Category.comp_id, coprod.inl_desc_assoc]
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
    · apply Sigma.hom_ext
      intro j
      simp only [Category.comp_id, coprod.inr_desc_assoc]
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
  inv_hom_id := by
    apply Sigma.hom_ext
    rintro (i | j)
    · simp only [Category.comp_id, Sigma.ι_desc_assoc]
      rw [Category.assoc, coprod.inl_desc, Sigma.ι_desc]
    · simp only [Category.comp_id, Sigma.ι_desc_assoc]
      rw [Category.assoc, coprod.inr_desc, Sigma.ι_desc]

open CategoryTheory.Limits in
/-- Every module over the one-arrow algebra is a single coproduct of
copies of the three standard modules, with no bound on multiplicities. -/
theorem oneArrowModule_standardCoproduct (M : ModuleCat.{u} (OneArrow k)) :
    ∃ (I J L : Type u), Nonempty (M ≅ ∐ (sumFamily
      (fun _ : I => arrowSourceSimple k) (sumFamily
        (fun _ : J => arrowIdentity k) (fun _ : L => arrowTargetSimple k)))) := by
  obtain ⟨I, J, L, ⟨h⟩⟩ := oneArrowModule_standardCoproductFactors k M
  let X : I → ModuleCat (OneArrow k) := fun _ => arrowSourceSimple k
  let Y : J → ModuleCat (OneArrow k) := fun _ => arrowIdentity k
  let Z : L → ModuleCat (OneArrow k) := fun _ => arrowTargetSimple k
  let b := moduleProductIsoCoprod (∐ Y) (∐ Z)
  refine ⟨I, J, L, ⟨h ≪≫ moduleProductIsoCoprod (∐ X) (ModuleCat.of (OneArrow k)
      (↑(∐ Y : ModuleCat (OneArrow k)) × ↑(∐ Z : ModuleCat (OneArrow k)))) ≪≫
    coprod.mapIso (Iso.refl _) (b ≪≫ coproductSumIso Y Z) ≪≫
    coproductSumIso X (sumFamily Y Z)⟩⟩

open CategoryTheory.Limits in
/-- A nonzero coproduct in an abelian category has a summand which
splits off as a binary biproduct. -/
theorem coproduct_hasSummand {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type*} (S : I → C) [HasCoproduct S] (h : ¬IsZero (∐ S)) :
    ∃ i T, Nonempty ((∐ S) ≅ S i ⊞ T) := by
  classical
  have hI : Nonempty I := by
    by_contra! hI
    apply h
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    exact fun i => (hI.false i).elim
  obtain ⟨i⟩ := hI
  let s := Sigma.ι S i
  let p : (∐ S) ⟶ S i := Sigma.desc fun j => if e : j = i then eqToHom (congrArg S e) else 0
  have hs : s ≫ p = 𝟙 (S i) := by
    simp [s, p]
  let K := ShortComplex.kernelSequence p
  have hK : K.Exact := ShortComplex.kernelSequence_exact p
  let E := ShortComplex.Splitting.ofExactOfSection K hK s hs (by dsimp [K]; infer_instance)
  exact ⟨i, kernel p, ⟨E.isoBinaryBiproduct ≪≫ biprod.braiding _ _⟩⟩

open CategoryTheory.Limits in
/-- Every nonzero module has one of the three standard modules as a
direct summand. -/
theorem oneArrowModule_hasStandardSummand (M : ModuleCat.{u} (OneArrow k))
    (hM : ¬IsZero M) :
    ∃ T : ModuleCat.{u} (OneArrow k),
      Nonempty (M ≅ arrowSourceSimple k ⊞ T) ∨
      Nonempty (M ≅ arrowIdentity k ⊞ T) ∨
      Nonempty (M ≅ arrowTargetSimple k ⊞ T) := by
  obtain ⟨I, J, L, ⟨e⟩⟩ := oneArrowModule_standardCoproduct k M
  obtain ⟨i, T, ⟨f⟩⟩ := coproduct_hasSummand _
    (fun h => hM (h.of_iso e))
  refine ⟨T, ?_⟩
  rcases i with i | (j | l)
  · exact Or.inl ⟨e ≪≫ f⟩
  · exact Or.inr (Or.inl ⟨e ≪≫ f⟩)
  · exact Or.inr (Or.inr ⟨e ≪≫ f⟩)

def targetToIdentity : arrowTargetSimple k ⟶ arrowIdentity k :=
  arrowModuleHom _ _ 0 LinearMap.id (by simp)

def identityToSource : arrowIdentity k ⟶ arrowSourceSimple k :=
  arrowModuleHom _ _ LinearMap.id 0 (by simp)

theorem targetToIdentity_ne_zero : targetToIdentity k ≠ 0 := by
  intro h
  have he := ((arrowModuleHom_eq_zero_iff _ _ _).mp h).2
  exact one_ne_zero (LinearMap.congr_fun he (1 : k))

theorem identityToSource_ne_zero : identityToSource k ≠ 0 := by
  intro h
  have he := ((arrowModuleHom_eq_zero_iff _ _ _).mp h).1
  exact one_ne_zero (LinearMap.congr_fun he (1 : k))

open CategoryTheory.Limits in
/-- The standard arrow modules in the order of the nonzero Hom arrows. -/
def standardArrowModule (i : Fin 3) : ModuleCat.{u} (OneArrow k) :=
  ![arrowTargetSimple k, arrowIdentity k, arrowSourceSimple k] i

open CategoryTheory.Limits in
theorem standardArrowModule_not_isZero (i : Fin 3) : ¬IsZero (standardArrowModule k i) := by
  intro h
  fin_cases i
  · exact targetToIdentity_ne_zero k (h.eq_of_src _ _)
  · exact targetToIdentity_ne_zero k (h.eq_of_tgt _ _)
  · exact identityToSource_ne_zero k (h.eq_of_tgt _ _)

open CategoryTheory.Limits in
theorem standardArrowModule_exists_summand (M : ModuleCat.{u} (OneArrow k))
    (hM : ¬IsZero M) : ∃ i T, Nonempty (M ≅ standardArrowModule k i ⊞ T) := by
  obtain ⟨T, h | h | h⟩ := oneArrowModule_hasStandardSummand k M hM
  · exact ⟨2, T, h⟩
  · exact ⟨1, T, h⟩
  · exact ⟨0, T, h⟩

open scoped ModuleCat.Algebra in
/-- Each standard arrow module has only scalar endomorphisms. -/
theorem standardArrowModule_end_scalar (i : Fin 3) (g : End (standardArrowModule k i)) :
    ∃ a : k, g = algebraMap k (End (standardArrowModule k i)) a := by
  have he (f : k →ₗ[k] k) (x : k) : f x = f 1 * x := by
    simpa [smul_eq_mul, mul_comm] using f.map_smul x (1 : k)
  fin_cases i
  · obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
    refine ⟨t 1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change k × PUnit.{u+1} at x
    change (t x.1, s x.2) = arrowAction _ (algebraMap k (OneArrow k) (t 1)) x
    rw [arrowAction_scalar]
    exact Prod.ext (he t x.1) (Subsingleton.elim _ _)
  · obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
    refine ⟨t 1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change k × k at x
    change (t x.1, s x.2) = arrowAction _ (algebraMap k (OneArrow k) (t 1)) x
    rw [arrowAction_scalar]
    exact Prod.ext (he t x.1) ((h x.2).symm.trans (he t x.2))
  · obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
    refine ⟨s 1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change PUnit.{u+1} × k at x
    change (t x.1, s x.2) = arrowAction _ (algebraMap k (OneArrow k) (s 1)) x
    rw [arrowAction_scalar]
    exact Prod.ext (Subsingleton.elim _ _) (he s x.2)

open scoped ModuleCat.Algebra in
/-- The endomorphism ring of each standard module is the coefficient field. -/
noncomputable def standardArrowModule_endRingEquiv (i : Fin 3) :
    k ≃+* End (standardArrowModule k i) := by
  letI : Nontrivial (End (standardArrowModule k i)) :=
    ⟨⟨1, 0, fun h => standardArrowModule_not_isZero k i
      ((Limits.IsZero.iff_id_eq_zero _).mpr h)⟩⟩
  exact RingEquiv.ofBijective (algebraMap k _) ⟨(algebraMap k _).injective,
    fun g => let ⟨a, ha⟩ := standardArrowModule_end_scalar k i g; ⟨a, ha.symm⟩⟩

theorem targetToSource_eq_zero (g : arrowTargetSimple k ⟶ arrowSourceSimple k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  exact (arrowModuleHom_eq_zero_iff s t h).mpr ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem sourceToTarget_eq_zero (g : arrowSourceSimple k ⟶ arrowTargetSimple k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  exact (arrowModuleHom_eq_zero_iff s t h).mpr ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem identityToTarget_eq_zero (g : arrowIdentity k ⟶ arrowTargetSimple k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  refine (arrowModuleHom_eq_zero_iff s t h).mpr ⟨Subsingleton.elim _ _, ?_⟩
  apply LinearMap.ext
  exact h

theorem sourceToIdentity_eq_zero (g : arrowSourceSimple k ⟶ arrowIdentity k) : g = 0 := by
  obtain ⟨s, t, h, rfl⟩ := arrowModuleHom_exists g
  refine (arrowModuleHom_eq_zero_iff s t h).mpr ⟨?_, Subsingleton.elim _ _⟩
  apply LinearMap.ext
  intro x
  have ht : t = 0 := Subsingleton.elim _ _
  simpa [ht] using (h x).symm

def arrowSimpleSequence : ShortComplex (ModuleCat (OneArrow k)) :=
  ShortComplex.mk (targetToIdentity k) (identityToSource k) (targetToSource_eq_zero k _)

theorem arrowSimpleSequence_shortExact : (arrowSimpleSequence k).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (arrowSimpleSequence k)).mpr
    intro x
    change (0, x.2) = (0, 0) ↔ ∃ z : k × PUnit.{u+1}, (z.1, 0) = x
    constructor
    · intro he
      exact ⟨(x.1, PUnit.unit), Prod.ext rfl (congrArg Prod.snd he).symm⟩
    · rintro ⟨z, rfl⟩
      rfl
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y he
    change (x.1, (0 : k)) = (y.1, 0) at he
    have hxy : (x.1 : k) = y.1 := congrArg (fun z : k × k => z.1) he
    exact Prod.ext hxy (Subsingleton.elim _ _)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    refine ⟨(0, x.2), ?_⟩
    change ((0 : PUnit.{u+1}), x.2) = x
    exact Prod.ext (Subsingleton.elim _ _) rfl

theorem arrowTargetSimple_projective : Projective (arrowTargetSimple k) :=
  arrowModule_projective_of_injective _ (fun _ _ _ => Subsingleton.elim _ _)

theorem arrowIdentity_projective : Projective (arrowIdentity k) :=
  arrowModule_projective_of_injective _ Function.injective_id

theorem targetToIdentity_factor (g : arrowTargetSimple k ⟶ arrowIdentity k) :
    ∃ h : arrowIdentity k ⟶ arrowIdentity k, targetToIdentity k ≫ h = g := by
  obtain ⟨s, t, hs, rfl⟩ := arrowModuleHom_exists g
  have hzero : s = 0 := Subsingleton.elim _ _
  subst s
  refine ⟨arrowModuleHom _ _ t t (by simp), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (t x.1, t 0) = (t x.1, 0)
  rw [map_zero]

open Abelian in
theorem arrowSimple_extClass_ne_zero :
    (arrowSimpleSequence_shortExact k).extClass ≠ 0 := by
  intro hz
  let S := arrowSimpleSequence k
  let hs := arrowSimpleSequence_shortExact k
  have he : hs.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) = 0 := by
    change (arrowSimpleSequence_shortExact k).extClass.comp _ _ = 0
    rw [hz, Ext.zero_comp]
  obtain ⟨e, heq⟩ := Ext.contravariant_sequence_exact₁ hs S.X₁
    (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) he
  let g := Ext.addEquiv₀ e
  have hg : g = 0 := identityToTarget_eq_zero k g
  have hE : e = 0 := by
    apply Ext.addEquiv₀.injective
    rw [map_zero]
    exact hg
  rw [hE, Ext.comp_zero] at heq
  have hid : 𝟙 S.X₁ = 0 := Ext.mk₀_bijective _ _ |>.1 (by simpa using heq.symm)
  apply targetToIdentity_ne_zero k
  change S.f = 0
  rw [← Category.id_comp S.f, hid]
  simp

open Abelian in
theorem arrowSource_ext_one_from_target
    (Y : ModuleCat.{u} (OneArrow k)) (x : Ext (arrowSourceSimple k) Y 1) :
    ∃ g : arrowTargetSimple k ⟶ Y,
      (arrowSimpleSequence_shortExact k).extClass.comp (Ext.mk₀ g) (add_zero 1) = x := by
  let S := arrowSimpleSequence k
  let hs : S.ShortExact := arrowSimpleSequence_shortExact k
  change ∃ g : S.X₁ ⟶ Y, hs.extClass.comp (Ext.mk₀ g) (add_zero 1) = x
  have : Projective S.X₂ := arrowIdentity_projective k
  have he : (Ext.mk₀ S.g).comp (show Ext S.X₃ Y 1 from x) (zero_add 1) = 0 :=
    Ext.eq_zero_of_projective _
  obtain ⟨e, heq⟩ := Ext.contravariant_sequence_exact₃ (S := S) hs Y
    (show Ext S.X₃ Y 1 from x) he (n₀ := 0) (add_zero 1)
  refine ⟨Ext.addEquiv₀ e, ?_⟩
  rw [Ext.mk₀_addEquiv₀_apply]
  exact heq

open Abelian in
theorem arrowSource_ext_one_self_zero (x : Ext (arrowSourceSimple k) (arrowSourceSimple k) 1) :
    x = 0 := by
  obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
  erw [targetToSource_eq_zero k g, Ext.mk₀_zero, Ext.comp_zero] at hg
  exact hg.symm

open Abelian in
theorem arrowSource_ext_one_identity_zero (x : Ext (arrowSourceSimple k) (arrowIdentity k) 1) :
    x = 0 := by
  obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
  obtain ⟨h, rfl⟩ := targetToIdentity_factor k g
  have he := (arrowSimpleSequence_shortExact k).extClass_comp
  change (arrowSimpleSequence_shortExact k).extClass.comp (Ext.mk₀ (targetToIdentity k)) _ = 0 at he
  erw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, he, Ext.zero_comp] at hg
  exact hg.symm

open Abelian in
/-- The extension from the source simple to the target simple is
parametrized by endomorphisms of the target simple. -/
noncomputable def arrowSource_target_ext_one_equiv :
    (arrowTargetSimple k ⟶ arrowTargetSimple k) ≃+
      Ext (arrowSourceSimple k) (arrowTargetSimple k) 1 := by
  let S := arrowSimpleSequence k
  let hs : S.ShortExact := arrowSimpleSequence_shortExact k
  let F : (S.X₁ ⟶ S.X₁) →+ Ext S.X₃ S.X₁ 1 :=
    (hs.extClass.precomp S.X₁ (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have hF (g : S.X₁ ⟶ S.X₁) : F g = hs.extClass.comp (Ext.mk₀ g) (add_zero 1) := rfl
  change (S.X₁ ⟶ S.X₁) ≃+ Ext S.X₃ S.X₁ 1
  apply AddEquiv.ofBijective F
  constructor
  · intro g g' he
    have hz : F (g - g') = 0 := by rw [map_sub, he, sub_self]
    rw [hF] at hz
    obtain ⟨e, heq⟩ := Ext.contravariant_sequence_exact₁ hs S.X₁
      (Ext.mk₀ (g - g')) (add_zero 1) hz
    have hzero : (Ext.addEquiv₀ e : S.X₂ ⟶ S.X₁) = 0 :=
      identityToTarget_eq_zero k (Ext.addEquiv₀ e)
    have hE : e = 0 := by
      apply Ext.addEquiv₀.injective
      rw [map_zero]
      exact hzero
    rw [hE, Ext.comp_zero] at heq
    apply sub_eq_zero.mp
    apply (Ext.mk₀_bijective S.X₁ S.X₁).1
    rw [Ext.mk₀_zero]
    exact heq.symm
  · intro x
    obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
    exact ⟨g, (hF g).trans hg⟩

open scoped ModuleCat.Algebra in
/-- Each of the two successor Hom spaces in degree zero is generated
by the canonical nonzero arrow. -/
theorem targetToIdentity_is_scalar (g : arrowTargetSimple k ⟶ arrowIdentity k) :
    ∃ a : k, g = a • targetToIdentity k := by
  obtain ⟨h, rfl⟩ := targetToIdentity_factor k g
  obtain ⟨a, ha⟩ := standardArrowModule_end_scalar k 1 h
  refine ⟨a, ?_⟩
  change h = a • 𝟙 (arrowIdentity k) at ha
  rw [ha, Linear.comp_smul, Category.comp_id]

open scoped ModuleCat.Algebra in
theorem identityToSource_is_scalar (g : arrowIdentity k ⟶ arrowSourceSimple k) :
    ∃ a : k, g = a • identityToSource k := by
  obtain ⟨s, t, hs, rfl⟩ := arrowModuleHom_exists g
  refine ⟨s 1, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change k × k at x
  change (t x.1, s x.2) = arrowAction (0 : k →ₗ[k] PUnit.{u+1})
    (algebraMap k (OneArrow k) (s 1)) (0, x.2)
  rw [arrowAction_scalar]
  exact Prod.ext (Subsingleton.elim _ _) (by
    simpa [smul_eq_mul, mul_comm] using s.map_smul x.2 (1 : k))

open scoped ModuleCat.Algebra in
open Abelian in
theorem arrowSource_target_ext_one_is_scalar
    (x : Ext (arrowSourceSimple k) (arrowTargetSimple k) 1) :
    ∃ a : k, x = a • (arrowSimpleSequence_shortExact k).extClass := by
  obtain ⟨g, hg⟩ := arrowSource_ext_one_from_target k _ x
  obtain ⟨a, ha⟩ := standardArrowModule_end_scalar k 0 g
  change g = a • 𝟙 (arrowTargetSimple k) at ha
  refine ⟨a, hg.symm.trans ?_⟩
  rw [ha]
  let e : Ext (arrowSourceSimple k) (arrowTargetSimple k) 1 :=
    (arrowSimpleSequence_shortExact k).extClass
  exact (Ext.smul_eq_comp_mk₀ e a).symm

open Abelian in
theorem oneArrowExt_ge_two_eq_zero (M Y : ModuleCat.{u} (OneArrow k)) (n : ℕ)
    (x : Ext M Y (n + 2)) : x = 0 := by
  obtain ⟨P₀, P₁, i, p, hz, h₀, h₁, hs⟩ := oneArrowModule_projective_resolution M
  let S := ShortComplex.mk i p hz
  have hS : S.ShortExact := hs
  have : Projective S.X₂ := h₀
  have : Projective S.X₁ := h₁
  have he : (Ext.mk₀ S.g).comp x (zero_add (n + 2)) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS Y x he (n₀ := n + 1) (by omega)
  rw [Ext.eq_zero_of_projective y, Ext.comp_zero] at hy
  exact hy.symm

end StandardModules

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Lift the two terms of a projective presentation of one cohomology
object to cycles and to the preceding term of the cochain complex. -/
theorem liftCohomologyPresentation (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} [Projective P₀] [Projective P₁]
    (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0) :
    ∃ (a : P₀ ⟶ K.cycles n) (b : P₁ ⟶ K.X (n - 1)),
      a ≫ K.homologyπ n = p ∧ b ≫ K.toCycles (n - 1) n = i ≫ a := by
  let a := Projective.factorThru p (K.homologyπ n)
  have ha : a ≫ K.homologyπ n = p := Projective.factorThru_comp _ _
  let S := ShortComplex.mk (K.toCycles (n - 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n - 1) n)
  have hp : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have he : S.Exact :=
    S.exact_of_g_is_cokernel (K.homologyIsCokernel (n - 1) n hp)
  let d := kernel.lift S.g S.f S.zero
  have : Epi d := S.exact_iff_epi_kernel_lift.mp he
  have hi : (i ≫ a) ≫ S.g = 0 := by
    change (i ≫ a) ≫ K.homologyπ n = 0
    rw [Category.assoc, ha, h]
  let b := Projective.factorThru (kernel.lift S.g (i ≫ a) hi) d
  refine ⟨a, b, ha, ?_⟩
  change b ≫ S.f = i ≫ a
  calc
    b ≫ S.f = (b ≫ d) ≫ kernel.ι S.g := by
      rw [Category.assoc, show d ≫ kernel.ι S.g = S.f from kernel.lift_ι _ _ _]
    _ = i ≫ a := by
      rw [show b ≫ d = kernel.lift S.g (i ≫ a) hi from Projective.factorThru_comp _ _]
      exact kernel.lift_ι _ _ _

/-- The projective presentation of one cohomology object maps to the
original cochain complex. -/
theorem doublePresentationToComplex (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} [Projective P₀] [Projective P₁]
    (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0)
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) :
    ∃ F : HomologicalComplex.double i hn ⟶ K,
      ∃ a : P₀ ⟶ K.cycles n,
        a ≫ K.homologyπ n = p ∧
        ∀ hne : n - 1 ≠ n,
          F.f n = (HomologicalComplex.doubleXIso₁ i hn hne).hom ≫ a ≫ K.iCycles n := by
  obtain ⟨a, b, ha, hb⟩ := liftCohomologyPresentation K n i p h
  have hne : n - 1 ≠ n := by omega
  have comm : b ≫ K.d (n - 1) n = i ≫ a ≫ K.iCycles n := by
    rw [← K.toCycles_i (n - 1) n, ← Category.assoc, hb, Category.assoc]
  let F := HomologicalComplex.mkHomFromDouble hn hne b (a ≫ K.iCycles n) comm
    (fun j _ => by rw [Category.assoc, K.iCycles_d, comp_zero])
  exact ⟨F, a, ha, fun _ => HomologicalComplex.mkHomFromDouble_f₁ _ _ _ _ _ _⟩

/-- The comparison from a two-term presentation induces the given
cokernel isomorphism in its final degree. -/
theorem doublePresentation_homologyMap_isIso (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p h)) (hn : (ComplexShape.up ℤ).Rel (n - 1) n)
    (hne : n - 1 ≠ n) (F : HomologicalComplex.double i hn ⟶ K)
    (a : P₀ ⟶ K.cycles n) (ha : a ≫ K.homologyπ n = p)
    (hF : F.f n = (HomologicalComplex.doubleXIso₁ i hn hne).hom ≫ a ≫ K.iCycles n) :
    IsIso (HomologicalComplex.homologyMap F n) := by
  let D := HomologicalComplex.double i hn
  let e₀ : D.X (n - 1) ≅ P₁ := HomologicalComplex.doubleXIso₀ i hn
  let e₁ : D.X n ≅ P₀ := HomologicalComplex.doubleXIso₁ i hn hne
  have hn' : (ComplexShape.up ℤ).next n = n + 1 := by simp
  have hz : D.d n (n + 1) = 0 :=
    HomologicalComplex.double_d_eq_zero₀ i hn n (n + 1) hne.symm
  let c := D.iCyclesIso n (n + 1) hn' hz
  let e : P₀ ≅ D.cycles n := e₁.symm ≪≫ c.symm
  have hi : e.hom ≫ D.iCycles n = e₁.inv := by
    change (e₁.inv ≫ c.inv) ≫ D.iCycles n = e₁.inv
    rw [Category.assoc, ← D.iCyclesIso_hom n (n + 1) hn' hz, c.inv_hom_id, Category.comp_id]
  have hd : e₀.inv ≫ D.toCycles (n - 1) n = i ≫ e.hom := by
    apply (cancel_mono (D.iCycles n)).mp
    rw [Category.assoc, D.toCycles_i, Category.assoc, hi]
    change e₀.inv ≫ (HomologicalComplex.double i hn).d (n - 1) n = _
    rw [HomologicalComplex.double_d i hn hne]
    change e₀.inv ≫ e₀.hom ≫ i ≫ e₁.inv = i ≫ e₁.inv
    simp
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have hcol := CokernelCofork.isColimitOfIsColimitOfIff
    (D.homologyIsCokernel (n - 1) n hprev) i e (fun {W} (m : D.cycles n ⟶ W) => by
      have hh : e₀.inv ≫ (D.toCycles (n - 1) n ≫ m) = i ≫ e.hom ≫ m := by
        rw [← Category.assoc, hd, Category.assoc]
      constructor
      · intro hzero
        rw [← hh, hzero, comp_zero]
      · intro hzero
        apply (cancel_epi e₀.inv).mp
        rw [hh, hzero, comp_zero])
  have hc : e.hom ≫ HomologicalComplex.cyclesMap F n = a := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, hi, hF]
    change e₁.inv ≫ e₁.hom ≫ a ≫ K.iCycles n = a ≫ K.iCycles n
    simp
  have hcomp : (e.hom ≫ D.homologyπ n) ≫ HomologicalComplex.homologyMap F n = p := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, hc, ha]
  let J := hcol.coconePointUniqueUpToIso hp
  have hJ : (e.hom ≫ D.homologyπ n) ≫ J.hom = p :=
    hcol.comp_coconePointUniqueUpToIso_hom hp WalkingParallelPair.one
  have hEq : HomologicalComplex.homologyMap F n = J.hom :=
    (cancel_epi (e.hom ≫ D.homologyπ n)).mp (hcomp.trans hJ.symm)
  rw [hEq]
  infer_instance

/-- A two-term presentation with monic differential is exact in every
degree except possibly the degree of its cokernel. -/
theorem doublePresentation_exactAt_off (n : ℤ) {P₀ P₁ : C} (i : P₁ ⟶ P₀) [Mono i]
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) (m : ℤ) (hm : m ≠ n) :
    (HomologicalComplex.double i hn).ExactAt m := by
  let D := HomologicalComplex.double i hn
  by_cases h : m = n - 1
  · subst m
    have hne : n - 1 ≠ n := by omega
    let S := D.sc' (n - 1 - 1) (n - 1) n
    apply (D.exactAt_iff' (n - 1 - 1) (n - 1) n (by simp) (by simp)).mpr
    have hf : S.f = 0 := HomologicalComplex.double_d_eq_zero₀ i hn _ _ (by omega)
    apply (S.exact_iff_mono hf).mpr
    change Mono ((HomologicalComplex.double i hn).d (n - 1) n)
    rw [HomologicalComplex.double_d i hn hne]
    infer_instance
  · exact HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_double_X i hn m h hm)

/-- The projective presentation projects to the stalk of its cokernel
by a quasi-isomorphism. -/
theorem doublePresentation_toStalk (n : ℤ) {P₀ P₁ A : C}
    (i : P₁ ⟶ P₀) [Mono i] (p : P₀ ⟶ A) (h : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p h))
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) :
    ∃ G : HomologicalComplex.double i hn ⟶
        (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A,
      QuasiIso G := by
  let c := ComplexShape.up ℤ
  let D := HomologicalComplex.double i hn
  let U := (HomologicalComplex.single C c n).obj A
  have hne : n - 1 ≠ n := by omega
  let e₁ : D.X n ≅ P₀ := HomologicalComplex.doubleXIso₁ i hn hne
  let eC := HomologicalComplex.singleObjCyclesSelfIso c n A
  let eH := HomologicalComplex.singleObjHomologySelfIso c n A
  let φ : D.X n ⟶ A := e₁.hom ≫ p
  have hφ (j : ℤ) (hj : c.Rel j n) : D.d j n ≫ φ = 0 := by
    have hj' : j = n - 1 := by
      change j + 1 = n at hj
      omega
    subst j
    change (HomologicalComplex.double i hn).d (n - 1) n ≫ φ = 0
    rw [HomologicalComplex.double_d i hn hne]
    simpa [φ, e₁] using h
  let G := HomologicalComplex.mkHomToSingle φ hφ
  refine ⟨G, (quasiIso_iff G).mpr ?_⟩
  intro m
  by_cases hm : m = n
  · subst m
    apply (quasiIsoAt_iff_isIso_homologyMap G n).mpr
    have hcomp : i ≫ p ≫ eH.inv = 0 := by rw [← Category.assoc, h, Limits.zero_comp]
    have hcol : IsColimit (CokernelCofork.ofπ (p ≫ eH.inv) hcomp) :=
      IsCokernel.cokernelIso i _ hp eH.symm rfl
    have ha : (p ≫ eC.inv) ≫ U.homologyπ n = p ≫ eH.inv := by
      rw [Category.assoc, ← HomologicalComplex.singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv]
      change p ≫ eC.inv ≫ eC.hom ≫ eH.inv = _
      simp
    apply doublePresentation_homologyMap_isIso U n i (p ≫ eH.inv) hcomp hcol hn hne G
      (p ≫ eC.inv) ha
    change G.f n = e₁.hom ≫ (p ≫ eC.inv) ≫ U.iCycles n
    rw [HomologicalComplex.mkHomToSingle_f]
    simp only [φ, Category.assoc]
    change e₁.hom ≫ p ≫ (HomologicalComplex.singleObjXSelf c n A).inv =
      e₁.hom ≫ p ≫ (HomologicalComplex.singleObjCyclesSelfIso c n A).inv ≫
        ((HomologicalComplex.single C c n).obj A).iCycles n
    rw [HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
  · exact (quasiIsoAt_iff_exactAt G m
      (doublePresentation_exactAt_off n i hn m hm)).mpr
      (HomologicalComplex.exactAt_single_obj c n A m hm)

/-- The projective presentations supply a comparison for every degree
of an unbounded complex, with no bound on its nonzero cohomology. -/
theorem degreewiseCohomologyComparison (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    ∃ (D : ℤ → CochainComplex C ℤ)
      (G : ∀ n : ℤ, D n ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))
      (F : ∀ n : ℤ, D n ⟶ K),
      (∀ n, QuasiIso (G n)) ∧ (∀ n, QuasiIsoAt (F n) n) ∧
        ∀ n m, m ≠ n → (D n).ExactAt m := by
  classical
  have H (n : ℤ) : ∃ (D : CochainComplex C ℤ)
      (G : D ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))
      (F : D ⟶ K),
      QuasiIso G ∧ QuasiIsoAt F n ∧ ∀ m, m ≠ n → D.ExactAt m := by
    obtain ⟨P₀, P₁, i, p, h, hP₀, hP₁, hs⟩ := hres (K.homology n)
    have : Projective P₀ := hP₀
    have : Projective P₁ := hP₁
    have : Mono i := hs.mono_f
    have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    have hne : n - 1 ≠ n := by omega
    have hp : IsColimit (CokernelCofork.ofπ p h) := hs.gIsCokernel
    obtain ⟨G, hG⟩ := doublePresentation_toStalk n i p h hp hn
    obtain ⟨F, a, ha, hF⟩ := doublePresentationToComplex K n i p h hn
    exact ⟨_, G, F, hG, (quasiIsoAt_iff_isIso_homologyMap F n).mpr
      (doublePresentation_homologyMap_isIso K n i p h hp hn hne F a ha (hF hne)),
        fun m hm => doublePresentation_exactAt_off n i hn m hm⟩
  choose D G F hG hF hExact using H
  exact ⟨D, G, F, hG, hF, hExact⟩

section Families

variable {I : Type*}

/-- Regard a family of cochain complexes as a complex of discrete diagrams. -/
noncomputable def diagramComplex (D : I → CochainComplex C ℤ) :
    CochainComplex (Discrete I ⥤ C) ℤ where
  X n := Discrete.functor (fun j => (D j).X n)
  d n m := Discrete.natTrans (fun j => (D j.as).d n m)
  shape n m h := by ext j; exact (D j.as).shape n m h
  d_comp_d' n m l _ _ := by ext j; exact (D j.as).d_comp_d n m l

/-- Package a degreewise family of chain maps as a map of diagram complexes. -/
noncomputable def diagramComplexMap {D E : I → CochainComplex C ℤ}
    (F : ∀ j, D j ⟶ E j) : diagramComplex D ⟶ diagramComplex E where
  f n := Discrete.natTrans (fun j => (F j.as).f n)
  comm' n m h := by ext j; exact (F j.as).comm' n m h

theorem diagramComplexMap_quasiIso {D E : I → CochainComplex C ℤ}
    (F : ∀ j, D j ⟶ E j) (hF : ∀ j, QuasiIso (F j)) :
    QuasiIso (diagramComplexMap F) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro j
  exact hF j.as

/-- Exact coproducts preserve a family of quasi-isomorphisms. -/
theorem coproductComplexMap_quasiIso [HasColimitsOfShape (Discrete I) C]
    [PreservesFiniteLimits (colim : (Discrete I ⥤ C) ⥤ C)]
    {D E : I → CochainComplex C ℤ} (F : ∀ j, D j ⟶ E j)
    (hF : ∀ j, QuasiIso (F j)) :
    QuasiIso ((colim.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (diagramComplexMap F)) := by
  let := diagramComplexMap_quasiIso F hF
  infer_instance

/-- At a degree where the complementary summands are exact, the
endomorphism retaining just one summand acts invertibly on homology. -/
theorem coproductComplexMap_quasiIsoAt_retaining [DecidableEq I]
    [HasColimitsOfShape (Discrete I) C]
    [PreservesFiniteLimits (colim : (Discrete I ⥤ C) ⥤ C)]
    (D : I → CochainComplex C ℤ) (i : I) (n : ℤ)
    (hD : ∀ j, j ≠ i → (D j).ExactAt n) :
    QuasiIsoAt ((colim.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (diagramComplexMap (D := D) (E := D)
        (fun j => if j = i then 𝟙 (D j) else 0))) n := by
  let F : ∀ j, D j ⟶ D j := fun j => if j = i then 𝟙 (D j) else 0
  have : QuasiIsoAt (diagramComplexMap F) n := by
    apply (HomologicalComplex.quasiIsoAt_iff_evaluation _ n).mpr
    intro j
    change QuasiIsoAt (F j.as) n
    by_cases hj : j.as = i
    · simpa [F, hj] using (inferInstance : QuasiIsoAt (𝟙 (D j.as)) n)
    · exact (quasiIsoAt_iff_exactAt (F j.as) n (hD j.as hj)).mpr (hD j.as hj)
  exact HomologicalComplex.quasiIsoAt_map_of_preservesHomology _ _ n

variable [HasColimitsOfShape (Discrete I) C]

/-- The coproduct of the terms of a family, with the induced differential. -/
noncomputable def coproductComplex (D : I → CochainComplex C ℤ) :
    CochainComplex C ℤ :=
  (colim.mapHomologicalComplex (ComplexShape.up ℤ)).obj (diagramComplex D)

/-- The inclusion of one summand into the coproduct complex. -/
noncomputable def coproductComplexι (D : I → CochainComplex C ℤ) (i : I) :
    D i ⟶ coproductComplex D where
  f n := colimit.ι ((diagramComplex D).X n) (Discrete.mk i)
  comm' n m _ := by
    change colimit.ι ((diagramComplex D).X n) (Discrete.mk i) ≫
        colim.map ((diagramComplex D).d n m) =
      (D i).d n m ≫ colimit.ι ((diagramComplex D).X m) (Discrete.mk i)
    rw [colimit.ι_map]
    rfl

/-- Descend a family of chain maps out of the coproduct complex. -/
noncomputable def coproductComplexDesc (D : I → CochainComplex C ℤ)
    {K : CochainComplex C ℤ} (F : ∀ i, D i ⟶ K) :
    coproductComplex D ⟶ K where
  f n := colimit.desc ((diagramComplex D).X n) (Cofan.mk (K.X n) (fun i => (F i).f n))
  comm' n m h := by
    apply colimit.hom_ext
    intro j
    let s (l : ℤ) : Cocone ((diagramComplex D).X l) :=
      Cofan.mk (K.X l) (fun i => (F i).f l)
    change colimit.ι ((diagramComplex D).X n) j ≫ colimit.desc _ (s n) ≫ K.d n m =
      colimit.ι ((diagramComplex D).X n) j ≫ colim.map ((diagramComplex D).d n m) ≫
        colimit.desc _ (s m)
    rw [colimit.ι_desc_assoc, colimit.ι_map_assoc, colimit.ι_desc]
    exact (F j.as).comm' n m h

@[simp]
theorem coproductComplexι_desc (D : I → CochainComplex C ℤ)
    {K : CochainComplex C ℤ} (F : ∀ i, D i ⟶ K) (i : I) :
    coproductComplexι D i ≫ coproductComplexDesc D F = F i := by
  ext n
  exact colimit.ι_desc _ (Discrete.mk i)

/-- If all other summands are exact at a degree, inclusion of the
distinguished summand gives an isomorphism there on homology. -/
theorem coproductComplexι_quasiIsoAt [PreservesFiniteLimits (colim : (Discrete I ⥤ C) ⥤ C)]
    (D : I → CochainComplex C ℤ) (i : I) (n : ℤ)
    (hD : ∀ j, j ≠ i → (D j).ExactAt n) :
    QuasiIsoAt (coproductComplexι D i) n := by
  classical
  let ι := coproductComplexι D i
  let P (j : I) : D j ⟶ D i := if h : j = i then eqToHom (congrArg D h) else 0
  let π := coproductComplexDesc D P
  have hιπ : ι ≫ π = 𝟙 (D i) := by
    rw [coproductComplexι_desc]
    simp [P]
  let F (j : I) : D j ⟶ D j := if j = i then 𝟙 (D j) else 0
  let e : coproductComplex D ⟶ coproductComplex D :=
    (colim.mapHomologicalComplex (ComplexShape.up ℤ)).map (diagramComplexMap F)
  have he : π ≫ ι = e := by
    ext m
    apply colimit.hom_ext
    intro j
    let s : Cocone ((diagramComplex D).X m) := Cofan.mk ((D i).X m) (fun k => (P k).f m)
    change colimit.ι ((diagramComplex D).X m) j ≫ colimit.desc _ s ≫ ι.f m =
      colimit.ι ((diagramComplex D).X m) j ≫ colim.map ((diagramComplexMap F).f m)
    rw [colimit.ι_desc_assoc, colimit.ι_map]
    change (P j.as).f m ≫ ι.f m =
      (F j.as).f m ≫ colimit.ι ((diagramComplex D).X m) j
    obtain ⟨j⟩ := j
    by_cases hj : j = i
    · subst j
      simp [P, F, ι, coproductComplexι]; rfl
    · simp [P, F, hj];
        exact (Limits.zero_comp (f := (coproductComplexι D j).f m)).symm
  have hq : QuasiIsoAt e n := coproductComplexMap_quasiIsoAt_retaining D i n hD
  have hiso := (quasiIsoAt_iff_isIso_homologyMap e n).mp hq
  have hmono : Mono (HomologicalComplex.homologyMap ι n) := by
    apply mono_of_mono_fac (h := 𝟙 ((D i).homology n))
    rw [← HomologicalComplex.homologyMap_comp, hιπ]
    simp
  have hepi : Epi (HomologicalComplex.homologyMap ι n) := by
    apply epi_of_epi_fac (f := HomologicalComplex.homologyMap π n)
      (h := HomologicalComplex.homologyMap e n)
    rw [← HomologicalComplex.homologyMap_comp, he]
  exact (quasiIsoAt_iff_isIso_homologyMap ι n).mpr (isIso_of_mono_of_epi _)

end Families

/-- An unbounded cochain complex has a quasi-isomorphism zigzag to the
coproduct of its cohomology stalks when objects have length-one projective
resolutions and coproducts are exact. -/
theorem cohomologyStalkZigzag [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    ∃ (L : CochainComplex C ℤ) (F : L ⟶ K)
      (G : L ⟶ coproductComplex
        (fun n => (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))),
      QuasiIso F ∧ QuasiIso G := by
  obtain ⟨D, G, F, hG, hF, hExact⟩ := degreewiseCohomologyComparison K hres
  refine ⟨coproductComplex D, coproductComplexDesc D F, _, ?_,
    coproductComplexMap_quasiIso G hG⟩
  apply (quasiIso_iff _).mpr
  intro n
  have := coproductComplexι_quasiIsoAt D n n (fun j hj => hExact j n (Ne.symm hj))
  apply (quasiIsoAt_iff_comp_left (coproductComplexι D n) _ n).mp
  simpa only [coproductComplexι_desc] using hF n

/-- Put a graded family of objects in a cochain complex with zero differential. -/
def zeroDifferentialComplex (A : ℤ → C) : CochainComplex C ℤ where
  X := A
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The terms of a zero-differential complex are its cohomology. -/
noncomputable def zeroDifferentialHomologyIso (A : ℤ → C) (n : ℤ) :
    (zeroDifferentialComplex A).homology n ≅ A n := by
  let K := zeroDifferentialComplex A
  have h₁ : IsIso (K.iCycles n) := K.isIso_iCycles n _ rfl rfl
  have h₂ : IsIso (K.homologyπ n) := K.isIso_homologyπ ((ComplexShape.up ℤ).prev n) n rfl rfl
  let e : K.homology n ≅ K.X n := (asIso (K.homologyπ n)).symm ≪≫ asIso (K.iCycles n)
  exact e

/-- An isomorphism in each degree gives an isomorphism of graded complexes. -/
noncomputable def zeroDifferentialCongr {A B : ℤ → C} (e : ∀ n, A n ≅ B n) :
    zeroDifferentialComplex A ≅ zeroDifferentialComplex B :=
  HomologicalComplex.Hom.isoOfComponents e (fun n m _ => by
    change (e n).hom ≫ (0 : B n ⟶ B m) = (0 : A n ⟶ A m) ≫ (e m).hom
    rw [Limits.comp_zero, Limits.zero_comp])

/-- Binary biproducts of graded complexes are taken degreewise. -/
noncomputable def zeroDifferentialBiprodIso (A B : ℤ → C) :
    zeroDifferentialComplex (fun n => A n ⊞ B n) ≅
      zeroDifferentialComplex A ⊞ zeroDifferentialComplex B := by
  let T := zeroDifferentialComplex (fun n => A n ⊞ B n)
  let a := zeroDifferentialComplex A
  let b := zeroDifferentialComplex B
  let p : T ⟶ a := { f := fun _ => biprod.fst, comm' := by intros; simp [T, a, zeroDifferentialComplex] }
  let q : T ⟶ b := { f := fun _ => biprod.snd, comm' := by intros; simp [T, b, zeroDifferentialComplex] }
  let i : a ⟶ T := { f := fun _ => biprod.inl, comm' := by intros; simp [T, a, zeroDifferentialComplex] }
  let j : b ⟶ T := { f := fun _ => biprod.inr, comm' := by intros; simp [T, b, zeroDifferentialComplex] }
  have hip : i ≫ p = 𝟙 a := by ext n; exact biprod.inl_fst
  have hiq : i ≫ q = 0 := by ext n; exact biprod.inl_snd
  have hjp : j ≫ p = 0 := by ext n; exact biprod.inr_fst
  have hjq : j ≫ q = 𝟙 b := by ext n; exact biprod.inr_snd
  refine ⟨biprod.lift p q, biprod.desc i j, ?_, ?_⟩
  · rw [biprod.lift_desc]
    ext n
    exact biprod.total
  · apply biprod.hom_ext <;> apply biprod.hom_ext'
    · simp [hip, a]
    · simp [hjp]
    · simp [hiq]
    · simp [hjq, b]

/-- A direct summand in a single degree splits off as a stalk. -/
noncomputable def zeroDifferentialSplitStalk (A : ℤ → C) (n : ℤ) {S T : C}
    (e : A n ≅ S ⊞ T) :
    zeroDifferentialComplex A ≅
      (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj S ⊞
        zeroDifferentialComplex (fun m => if m = n then T else A m) := by
  let c := ComplexShape.up ℤ
  let L := (HomologicalComplex.single C c n).obj S
  let B (m : ℤ) := if m = n then T else A m
  have E (m : ℤ) : A m ≅ L.X m ⊞ B m := by
    by_cases hm : m = n
    · subst m
      have hB : T = B n := (if_pos rfl).symm
      exact e ≪≫ biprod.mapIso (HomologicalComplex.singleObjXSelf c n S).symm (eqToIso hB)
    · have hB : A m = B m := (if_neg hm).symm
      exact eqToIso hB ≪≫ isoZeroBiprod (HomologicalComplex.isZero_single_obj_X c n S m hm)
  let eL : zeroDifferentialComplex (fun m => L.X m) ≅ L :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j _
      change 𝟙 (L.X i) ≫ L.d i j = (0 : L.X i ⟶ L.X j) ≫ 𝟙 (L.X j)
      rw [Category.id_comp, Category.comp_id, HomologicalComplex.single_obj_d])
  exact zeroDifferentialCongr E ≪≫ zeroDifferentialBiprodIso _ B ≪≫ biprod.mapIso eL (Iso.refl _)

/-- At each degree only one stalk contributes to the coproduct. -/
noncomputable def coproductStalkIso [HasColimitsOfShape (Discrete ℤ) C]
    (A : ℤ → C) :
    coproductComplex (fun n => (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (A n))
      ≅ zeroDifferentialComplex A := by
  classical
  let c := ComplexShape.up ℤ
  let D (j : ℤ) := (HomologicalComplex.single C c j).obj (A j)
  let e (n : ℤ) : ((diagramComplex D).X n).obj (Discrete.mk n) ≅ A n :=
    HomologicalComplex.singleObjXSelf c n (A n)
  let s (n : ℤ) (j : ℤ) : ((diagramComplex D).X n).obj (Discrete.mk j) ⟶ A n :=
    if h : n = j then (HomologicalComplex.singleObjXIsoOfEq c j (A j) n h).hom ≫
      eqToHom (congrArg A h.symm) else 0
  have hs (n : ℤ) : s n n = (e n).hom := by
    simp only [s, dif_pos rfl, eqToHom_refl]
    exact Category.comp_id _
  let T (n : ℤ) : Cocone ((diagramComplex D).X n) := Cofan.mk (A n) (s n)
  let E (n : ℤ) : colimit ((diagramComplex D).X n) ≅ A n :=
    { hom := colimit.desc _ (T n)
      inv := (e n).inv ≫ colimit.ι ((diagramComplex D).X n) (Discrete.mk n)
      hom_inv_id := by
        apply colimit.hom_ext
        intro j
        rw [colimit.ι_desc_assoc]
        change s n j.as ≫ (e n).inv ≫ colimit.ι ((diagramComplex D).X n) (Discrete.mk n) =
          colimit.ι ((diagramComplex D).X n) j ≫ 𝟙 _
        obtain ⟨j⟩ := j
        by_cases h : n = j
        · subst j
          rw [hs n, Iso.hom_inv_id_assoc, Category.comp_id]
        · exact (HomologicalComplex.isZero_single_obj_X c j (A j) n h).eq_of_src _ _
      inv_hom_id := by
        rw [Category.assoc]
        change (e n).inv ≫ colimit.ι ((diagramComplex D).X n) (Discrete.mk n) ≫
          colimit.desc _ (T n) = 𝟙 _
        rw [colimit.ι_desc]
        change (e n).inv ≫ s n n = 𝟙 _
        rw [hs n, Iso.inv_hom_id] }
  let E' (n : ℤ) : (coproductComplex D).X n ≅ A n := E n
  refine HomologicalComplex.Hom.isoOfComponents E' fun n m _ => ?_
  have hd : (coproductComplex D).d n m = 0 := by
    change colim.map ((diagramComplex D).d n m) = _
    have hz : (diagramComplex D).d n m = 0 := by
      ext j
      exact HomologicalComplex.single_obj_d c j.as (A j.as) n m
    rw [hz, Functor.map_zero]
    rfl
  change (E' n).hom ≫ 0 = (coproductComplex D).d n m ≫ (E' m).hom
  rw [hd, Limits.comp_zero, Limits.zero_comp]

/-- Localizing the two legs of the zigzag gives a splitting in the
unbounded derived category. -/
noncomputable def derivedCohomologyStalkIso [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj (coproductComplex
      (fun n => (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))) := by
  let L := (cohomologyStalkZigzag K hres).choose
  let F : L ⟶ K := (cohomologyStalkZigzag K hres).choose_spec.choose
  let G := (cohomologyStalkZigzag K hres).choose_spec.choose_spec.choose
  have h := (cohomologyStalkZigzag K hres).choose_spec.choose_spec.choose_spec
  have : IsIso (DerivedCategory.Q.map F) := (DerivedCategory.isIso_Q_map_iff_quasiIso C F).mpr h.1
  have : IsIso (DerivedCategory.Q.map G) := (DerivedCategory.isIso_Q_map_iff_quasiIso C G).mpr h.2
  exact (asIso (DerivedCategory.Q.map F)).symm ≪≫ asIso (DerivedCategory.Q.map G)

/-- The underlying graded cohomology objects determine the isomorphism
class of a complex under the projective resolution and exact coproduct
hypotheses. -/
noncomputable def derivedCohomologyIso [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj (zeroDifferentialComplex (fun n => K.homology n)) :=
  derivedCohomologyStalkIso K hres ≪≫ DerivedCategory.Q.mapIso (coproductStalkIso (fun n => K.homology n))

/-- Split off a standard stalk from a nonzero object in the derived category. -/
theorem derived_exists_stalk_summand [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact)
    {I : Type*} (S : I → C)
    (hdecomp : ∀ A : C, ¬IsZero A → ∃ i T, Nonempty (A ≅ S i ⊞ T))
    (X : DerivedCategory C) (hX : ¬IsZero X) :
    ∃ (n : ℤ) (i : I) (M : DerivedCategory C), Nonempty (X ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i)) ⊞ M) := by
  classical
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let K := Q.objPreimage X
  let A (n : ℤ) := K.homology n
  let e : X ≅ Q.obj (zeroDifferentialComplex A) :=
    (Q.objObjPreimageIso X).symm ≪≫ derivedCohomologyIso K hres
  have hn : ∃ n, ¬IsZero (A n) := by
    by_contra! h
    have hz : IsZero (zeroDifferentialComplex A) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      ext n
      exact (IsZero.iff_id_eq_zero _).mp (h n)
    exact hX ((Q.map_isZero hz).of_iso e)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨i, T, ⟨t⟩⟩ := hdecomp _ hn
  let L := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i)
  let M := zeroDifferentialComplex (fun m => if m = n then T else A m)
  let b := Q.mapBinaryBicone (BinaryBiproduct.bicone L M)
  have hb : (Q.map (biprod.fst : L ⊞ M ⟶ L) ≫ Q.map biprod.inl) +
      (Q.map (biprod.snd : L ⊞ M ⟶ M) ≫ Q.map biprod.inr) = 𝟙 (Q.obj (L ⊞ M)) := by
    rw [← Q.map_comp, ← Q.map_comp, ← Q.map_add, biprod.total, Q.map_id]
  let e' : X ≅ Q.obj L ⊞ Q.obj M :=
    e ≪≫ Q.mapIso (zeroDifferentialSplitStalk A n t) ≪≫
      biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b hb)
  exact ⟨n, i, Q.obj M, ⟨e'⟩⟩

/-- If every nonzero module has a nonzero standard summand, each
indecomposable of the derived category is a stalk of a standard object. -/
theorem derivedIndecomposable_isStalk [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact)
    {I : Type*} (S : I → C) (hS : ∀ i, ¬IsZero (S i))
    (hdecomp : ∀ A : C, ¬IsZero A → ∃ i T, Nonempty (A ≅ S i ⊞ T))
    (X : DerivedCategory C) (hX : Indecomposable X) :
    ∃ (n : ℤ) (i : I), Nonempty (X ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i))) := by
  obtain ⟨n, i, M, ⟨e'⟩⟩ := derived_exists_stalk_summand hres S hdecomp X hX.1
  let L := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i)
  have hL : ¬IsZero (DerivedCategory.Q.obj L) := by
    intro hz
    let H := DerivedCategory.homologyFunctor C n
    have eH : H.obj (DerivedCategory.Q.obj L) ≅ S i :=
      (DerivedCategory.homologyFunctorFactors C n).app L ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n (S i)
    exact hS i ((H.map_isZero hz).of_iso eH.symm)
  rcases hX.2 _ _ e' with h | h
  · exact (hL h).elim
  · exact ⟨n, i, ⟨e' ≪≫ (isoBiprodZero h).symm⟩⟩

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u

/-- Each indecomposable in the unbounded derived category of the
one-arrow algebra is a stalk of one of the three standard modules. -/
theorem oneArrowDerivedIndecomposable_isStalk (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (X : DerivedCategory (ModuleCat.{u} (OneArrow k))) (hX : Indecomposable X) :
    ∃ (n : ℤ) (i : Fin 3), Nonempty (X ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{u} (OneArrow k)) (ComplexShape.up ℤ) n).obj
        (standardArrowModule k i))) :=
  derivedIndecomposable_isStalk oneArrowModule_projective_resolution
    (standardArrowModule k) (standardArrowModule_not_isZero k)
    (standardArrowModule_exists_summand k) X hX

/-- A field endomorphism ring forces an object to be indecomposable. -/
theorem indecomposable_of_fieldEnd {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {k : Type*} [Field k] {X : C} (r : k ≃+* End X) :
    Indecomposable X := by
  refine ⟨?_, ?_⟩
  · intro h
    apply one_ne_zero (α := k)
    apply r.injective
    rw [map_one, map_zero]
    exact (IsZero.iff_id_eq_zero _).mp h
  · intro A B e
    let p : End X := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
    have hp : p * p = p := by
      change p ≫ p = p
      simp [p]
    have hq : r.symm p * r.symm p = r.symm p := by rw [← map_mul, hp]
    rcases eq_zero_or_one_of_sq_eq_self (by simpa only [pow_two] using hq) with h | h
    · have hp₀ : p = 0 := by
        simpa using congrArg r h
      left
      apply (IsZero.iff_id_eq_zero _).mpr
      have h := congrArg (fun t : End X => biprod.inl ≫ e.inv ≫ t ≫ e.hom ≫ biprod.fst) hp₀
      simpa [p] using h
    · have hp₁ : p = 1 := by
        simpa using congrArg r h
      right
      apply (IsZero.iff_id_eq_zero _).mpr
      have h := congrArg (fun t : End X => biprod.inr ≫ e.inv ≫ t ≫ e.hom ≫ biprod.snd) hp₁
      simpa [p, End.one_def] using h.symm

/-- The stalk embedding preserves the scalar endomorphism ring. -/
noncomputable def standardArrowStalk_endRingEquiv (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (n : ℤ) (i : Fin 3) :
    k ≃+* End ((DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
      (standardArrowModule k i)) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n
  let e := (Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd (standardArrowModule k i)
  let r : End (standardArrowModule k i) ≃+* End (F.obj (standardArrowModule k i)) :=
    { e with map_add' := fun x y => F.map_add (f := x) (g := y) }
  exact (standardArrowModule_endRingEquiv k i).trans r

theorem standardArrowStalk_indecomposable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (n : ℤ) (i : Fin 3) :
    Indecomposable ((DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
      (standardArrowModule k i)) :=
  indecomposable_of_fieldEnd (standardArrowStalk_endRingEquiv k n i)

/-- The three standard modules represent distinct isomorphism classes. -/
theorem standardArrowModule_eq_of_iso (k : Type u) [Field k] (i j : Fin 3)
    (e : standardArrowModule k i ≅ standardArrowModule k j) : i = j := by
  have hn (a b : Fin 3) (f : standardArrowModule k a ≅ standardArrowModule k b)
      (hf : f.hom = 0) : False := by
    apply standardArrowModule_not_isZero k a
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← f.hom_inv_id, hf, zero_comp]
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hn _ _ e.symm (identityToTarget_eq_zero k e.inv)).elim
  · exact (hn _ _ e (targetToSource_eq_zero k e.hom)).elim
  · exact (hn _ _ e (identityToTarget_eq_zero k e.hom)).elim
  · rfl
  · exact (hn _ _ e.symm (sourceToIdentity_eq_zero k e.inv)).elim
  · exact (hn _ _ e (sourceToTarget_eq_zero k e.hom)).elim
  · exact (hn _ _ e (sourceToIdentity_eq_zero k e.hom)).elim
  · rfl

/-- Two standard stalks are isomorphic only if both labels agree. -/
theorem standardArrowStalk_eq_of_iso (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (n m : ℤ) (i j : Fin 3)
    (e : (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
        (standardArrowModule k i) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) m).obj
        (standardArrowModule k j)) :
    n = m ∧ i = j := by
  let C := ModuleCat.{u} (OneArrow k)
  let c := ComplexShape.up ℤ
  let A := (HomologicalComplex.single C c n).obj (standardArrowModule k i)
  let B := (HomologicalComplex.single C c m).obj (standardArrowModule k j)
  let H := DerivedCategory.homologyFunctor C n
  let d : A.homology n ≅ B.homology n :=
    ((DerivedCategory.homologyFunctorFactors C n).app A).symm ≪≫ H.mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors C n).app B
  let a := HomologicalComplex.singleObjHomologySelfIso c n (standardArrowModule k i)
  have h : n = m := by
    by_contra hn
    have hz : IsZero (B.homology n) :=
      (HomologicalComplex.exactAt_single_obj c m (standardArrowModule k j) n hn).isZero_homology
    exact standardArrowModule_not_isZero k i (hz.of_iso (a.symm ≪≫ d))
  subst m
  exact ⟨rfl, standardArrowModule_eq_of_iso k i j
    (a.symm ≪≫ d ≪≫ HomologicalComplex.singleObjHomologySelfIso c n (standardArrowModule k j))⟩

/-- Indecomposables are parametrized by their stalk degree and one of
the three standard module labels. -/
theorem oneArrowDerived_indecomposable_iff (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (X : DerivedCategory (ModuleCat.{u} (OneArrow k))) :
    Indecomposable X ↔ ∃! a : ℤ × Fin 3, Nonempty
      (X ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) a.1).obj
        (standardArrowModule k a.2)) := by
  constructor
  · intro h
    obtain ⟨n, i, ⟨e⟩⟩ := oneArrowDerivedIndecomposable_isStalk k X h
    refine ⟨(n, i), ⟨e⟩, ?_⟩
    rintro ⟨m, j⟩ ⟨f⟩
    obtain ⟨hm, hj⟩ := standardArrowStalk_eq_of_iso k m n j i (f.symm ≪≫ e)
    exact Prod.ext hm hj
  · rintro ⟨⟨n, i⟩, ⟨e⟩, _⟩
    have h := standardArrowStalk_indecomposable k n i
    exact ⟨fun hz => h.1 (hz.of_iso e.symm), fun A B d => h.2 A B (e.symm ≪≫ d)⟩

section StalkMorphisms

open Abelian

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- Positive Ext degree is the source stalk degree minus the target
stalk degree in cohomological indexing. -/
noncomputable def stalkHomAddEquivExt [HasExt C] (X Y : C) (n m : ℤ)
    (d : ℕ) (hd : (d : ℤ) = n - m) :
    ((DerivedCategory.singleFunctor C n).obj X ⟶ (DerivedCategory.singleFunctor C m).obj Y)
      ≃+ Ext X Y d := by
  let F := shiftFunctor (DerivedCategory C) n
  let s := DerivedCategory.singleFunctors C
  let eX := (s.shiftIso n 0 n (by omega)).app X
  let eY := (s.shiftIso n (m - n) m (by omega)).app Y ≪≫
      ((s.shiftIso (d : ℤ) (m - n) 0 (by omega)).app Y).symm
  let eF : ((s.functor n).obj X ⟶ (s.functor m).obj Y) ≃+
      (F.obj ((s.functor n).obj X) ⟶ F.obj ((s.functor m).obj Y)) :=
    { toEquiv := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
      map_add' := fun x y => F.map_add (f := x) (g := y) }
  let eXY : (F.obj ((s.functor n).obj X) ⟶ F.obj ((s.functor m).obj Y)) ≃+
      ShiftedHom ((s.functor 0).obj X) ((s.functor 0).obj Y) (d : ℤ) :=
    { toEquiv := eX.homCongr eY
      map_add' := fun x y => by simp [Iso.homCongr, Preadditive.comp_add, Preadditive.add_comp] }
  exact eF.trans (eXY.trans Ext.homAddEquiv.symm)

/-- The stalk comparison also respects linear structure. -/
noncomputable def stalkHomLinearEquivExt (R : Type*) [Ring R] [Linear R C]
    [HasExt C] (X Y : C) (n m : ℤ) (d : ℕ) (hd : (d : ℤ) = n - m) :
    ((DerivedCategory.singleFunctor C n).obj X ⟶ (DerivedCategory.singleFunctor C m).obj Y)
      ≃ₗ[R] Ext X Y d where
  toAddEquiv := stalkHomAddEquivExt X Y n m d hd
  map_smul' a f := by
    let F := shiftFunctor (DerivedCategory C) n
    let s := DerivedCategory.singleFunctors C
    let eX := (s.shiftIso n 0 n (by omega)).app X
    let eY := (s.shiftIso n (m - n) m (by omega)).app Y ≪≫
      ((s.shiftIso (d : ℤ) (m - n) 0 (by omega)).app Y).symm
    let E := (Ext.homLinearEquiv (R := R) (X := X) (Y := Y) (n := d)).symm
    change E (eX.inv ≫ F.map (a • f) ≫ eY.hom) = a • E (eX.inv ≫ F.map f ≫ eY.hom)
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, map_smul]

/-- There are no negative Ext-degree maps between stalks. -/
theorem stalkHom_eq_zero_of_lt (X Y : C) {n m : ℤ} (h : n < m)
    (f : (DerivedCategory.singleFunctor C n).obj X ⟶ (DerivedCategory.singleFunctor C m).obj Y) :
    f = 0 :=
  (DerivedCategory.TStructure.t (C := C)).zero_of_isLE_of_isGE f n m h
    inferInstance inferInstance

end StalkMorphisms

section OneArrowGraph

open Abelian

variable (k : Type u) [Field k]

private theorem exists_ne_zero_iff_of_addEquiv {A B : Type*} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) : (∃ x : A, x ≠ 0) ↔ ∃ y : B, y ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, fun h => hx (e.injective (h.trans e.map_zero.symm))⟩
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, fun h => hy (e.symm.injective (h.trans e.symm.map_zero.symm))⟩

theorem standardArrowHom_nonzero_iff (i j : Fin 3) :
    (∃ f : standardArrowModule k i ⟶ standardArrowModule k j, f ≠ 0) ↔
      i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 := by
  by_cases h : i = j
  · subst j
    have hn : (𝟙 (standardArrowModule k i)) ≠ 0 := fun h =>
      standardArrowModule_not_isZero k i ((IsZero.iff_id_eq_zero _).mpr h)
    simp [show ∃ f : standardArrowModule k i ⟶ _, f ≠ 0 from ⟨_, hn⟩]
  · fin_cases i <;> fin_cases j <;> simp at h
    all_goals
      conv_rhs => simp
      simp only [iff_true, iff_false]
    · exact ⟨_, targetToIdentity_ne_zero k⟩
    · rintro ⟨f, hf⟩
      exact hf (targetToSource_eq_zero k f)
    · rintro ⟨f, hf⟩
      exact hf (identityToTarget_eq_zero k f)
    · exact ⟨_, identityToSource_ne_zero k⟩
    · rintro ⟨f, hf⟩
      exact hf (sourceToTarget_eq_zero k f)
    · rintro ⟨f, hf⟩
      exact hf (sourceToIdentity_eq_zero k f)

theorem standardArrowExt_one_nonzero_iff (i j : Fin 3) :
    (∃ f : Ext (standardArrowModule k i) (standardArrowModule k j) 1, f ≠ 0) ↔
      i = 2 ∧ j = 0 := by
  fin_cases i
  · let := arrowTargetSimple_projective k
    fin_cases j <;> (conv_rhs => simp) <;> rw [iff_false] <;> rintro ⟨f, hf⟩ <;>
      exact hf (Ext.eq_zero_of_projective (P := arrowTargetSimple k) f)
  · let := arrowIdentity_projective k
    fin_cases j <;> (conv_rhs => simp) <;> rw [iff_false] <;> rintro ⟨f, hf⟩ <;>
      exact hf (Ext.eq_zero_of_projective (P := arrowIdentity k) f)
  · fin_cases j <;> (conv_rhs => simp) <;> simp only [iff_true, iff_false]
    · exact ⟨_, arrowSimple_extClass_ne_zero k⟩
    · rintro ⟨f, hf⟩
      exact hf (arrowSource_ext_one_identity_zero k f)
    · rintro ⟨f, hf⟩
      exact hf (arrowSource_ext_one_self_zero k f)

/-- The order on the directed line, expressed in cohomological degrees. -/
noncomputable def standardArrowLineIndex : ℤ × Fin 3 ≃ ℤ :=
  Equiv.ofBijective (fun a : ℤ × Fin 3 => -3 * a.1 + (a.2.val : ℤ)) (by
    constructor
    · rintro ⟨n, i⟩ ⟨m, j⟩ h
      change -3 * n + (i.val : ℤ) = -3 * m + (j.val : ℤ) at h
      have hnm : n = m := by omega
      have hij : i.val = j.val := by omega
      exact Prod.ext hnm (Fin.ext hij)
    · intro r
      let i : Fin 3 := ⟨(r % 3).toNat, by omega⟩
      refine ⟨(-(r / 3), i), ?_⟩
      change -3 * -(r / 3) + ((r % 3).toNat : ℤ) = r
      omega)

/-- The nonzero morphisms between the standard stalks give an oriented
integer line, with the three labels in each cohomological degree consecutive. -/
theorem standardArrowStalk_nonzeroHom_iff [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (n m : ℤ) (i j : Fin 3) :
    (∃ f : (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
        (standardArrowModule k i) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) m).obj
        (standardArrowModule k j), f ≠ 0) ↔
      -3 * m + (j.val : ℤ) = -3 * n + (i.val : ℤ) ∨
      -3 * m + (j.val : ℤ) = -3 * n + (i.val : ℤ) + 1 := by
  let X := standardArrowModule k i
  let Y := standardArrowModule k j
  rcases lt_trichotomy n m with h | h | h
  · have hz : ¬∃ f : (DerivedCategory.singleFunctor _ n).obj X ⟶
          (DerivedCategory.singleFunctor _ m).obj Y, f ≠ 0 := by
      rintro ⟨f, hf⟩
      exact hf (stalkHom_eq_zero_of_lt X Y h f)
    change (∃ f : (DerivedCategory.singleFunctor _ n).obj X ⟶
      (DerivedCategory.singleFunctor _ m).obj Y, f ≠ 0) ↔ _
    simp only [iff_false_intro hz, false_iff]
    omega
  · subst m
    rw [exists_ne_zero_iff_of_addEquiv (stalkHomAddEquivExt X Y n n 0 (by omega)),
        exists_ne_zero_iff_of_addEquiv Ext.addEquiv₀]
    rw [standardArrowHom_nonzero_iff]
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · by_cases h₁ : n - m = 1
    · rw [exists_ne_zero_iff_of_addEquiv (stalkHomAddEquivExt X Y n m 1 (by omega))]
      rw [standardArrowExt_one_nonzero_iff]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · have h₂ : (((n - m - 2).toNat + 2 : ℕ) : ℤ) = n - m := by omega
      rw [exists_ne_zero_iff_of_addEquiv
        (stalkHomAddEquivExt X Y n m ((n - m - 2).toNat + 2) h₂)]
      have hz : ¬∃ f : Ext X Y ((n - m - 2).toNat + 2), f ≠ 0 := by
        rintro ⟨f, hf⟩
        exact hf (oneArrowExt_ge_two_eq_zero k X Y _ f)
      simp only [iff_false_intro hz, false_iff]
      omega

private theorem cyclic_of_linearEquiv {R : Type*} [Ring R] {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (g : B) (hg : ∀ f : B, ∃ c : R, f = c • g) :
    ∃ g : A, ∀ f : A, ∃ c : R, f = c • g := by
  refine ⟨e.symm g, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg (e f)
  exact ⟨c, e.injective (by rw [hc, map_smul, e.apply_symm_apply])⟩

open scoped ModuleCat.Algebra in
/-- Each successor Hom space in the one-block line is generated by
one element over the coefficient field. -/
theorem standardArrowStalk_successor_cyclic [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    (n m : ℤ) (i j : Fin 3)
    (h : -3 * m + (j.val : ℤ) = -3 * n + (i.val : ℤ) + 1) :
    ∃ (g : (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) n).obj
        (standardArrowModule k i) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) m).obj
        (standardArrowModule k j)), ∀ f, ∃ a : k, f = a • g := by
  let X := standardArrowModule k i
  let Y := standardArrowModule k j
  change ∃ (g : (DerivedCategory.singleFunctor _ n).obj X ⟶
      (DerivedCategory.singleFunctor _ m).obj Y), ∀ f, ∃ a : k, f = a • g
  by_cases hn : m = n
  · have hi : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
    let e := (stalkHomLinearEquivExt k X Y n m 0 (by omega)).trans (Ext.linearEquiv₀ (R := k))
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cyclic_of_linearEquiv e (targetToIdentity k) (targetToIdentity_is_scalar k)
    · exact cyclic_of_linearEquiv e (identityToSource k) (identityToSource_is_scalar k)
  · have hi : i = 2 ∧ j = 0 := by
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
    have hm : n - m = 1 := by omega
    let e := stalkHomLinearEquivExt k X Y n m 1 (by omega)
    rcases hi with ⟨rfl, rfl⟩
    exact cyclic_of_linearEquiv e _ (arrowSource_target_ext_one_is_scalar k)

end OneArrowGraph

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u v

instance productCategoryPreadditive (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f g h := by
    apply Prod.ext
    · exact Preadditive.add_comp _ _ _ f.1 g.1 h.1
    · exact Preadditive.add_comp _ _ _ f.2 g.2 h.2
  comp_add _ _ _ f g h := by
    apply Prod.ext
    · exact Preadditive.comp_add _ _ _ f.1 g.1 h.1
    · exact Preadditive.comp_add _ _ _ f.2 g.2 h.2

instance productCategoryFstAdditive (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] : (CategoryTheory.Prod.fst C D).Additive where
  map_add := by intros; rfl

instance productCategorySndAdditive (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] : (CategoryTheory.Prod.snd C D).Additive where
  map_add := by intros; rfl

variable {R : Type u} [Ring R]

/-- Combine two modules by letting the two coordinates of the product
ring act on their respective factors. -/
def combineModules (X Y : ModuleCat.{v} R) : ModuleCat.{v} (R × R) :=
  letI : Module (R × R) X := Module.compHom X (RingHom.fst R R)
  letI : Module (R × R) Y := Module.compHom Y (RingHom.snd R R)
  ModuleCat.of (R × R) (X × Y)

@[simp]
theorem combineModules_smul (X Y : ModuleCat.{v} R) (a : R × R) (x : combineModules X Y) :
    a • x = (a.1 • x.1, a.2 • x.2) := rfl

/-- Coordinatewise assembly of module homomorphisms. -/
def combineModuleHom {X Y X' Y' : ModuleCat.{v} R} (f : X ⟶ X') (g : Y ⟶ Y') :
    combineModules X Y ⟶ combineModules X' Y' :=
  ConcreteCategory.ofHom (C := ModuleCat (R × R))
    (X := combineModules X Y) (Y := combineModules X' Y')
    { toFun := fun x => (f x.1, g x.2)
      map_add' := fun x y => Prod.ext (f.hom.map_add x.1 y.1) (g.hom.map_add x.2 y.2)
      map_smul' := fun a x => Prod.ext (f.hom.map_smul a.1 x.1) (g.hom.map_smul a.2 x.2) }

/-- Assemble a pair of modules into a module over the product algebra. -/
def combineModulesFunctor (R : Type u) [Ring R] :
    ModuleCat.{v} R × ModuleCat.{v} R ⥤ ModuleCat.{v} (R × R) where
  obj X := combineModules X.1 X.2
  map f := combineModuleHom f.1 f.2
  map_id X := by apply ModuleCat.hom_ext; ext x; rfl
  map_comp f g := by apply ModuleCat.hom_ext; ext x; rfl

instance combineModulesFunctor_additive (R : Type u) [Ring R] :
    (combineModulesFunctor.{u,v} R).Additive where
  map_add := by intros; apply ModuleCat.hom_ext; ext x; rfl

/-- Product-ring linear maps between the assembled modules have no
cross terms, since they commute with the central idempotents. -/
def combineModulesFullyFaithful (R : Type u) [Ring R] :
    (combineModulesFunctor.{u,v} R).FullyFaithful where
  preimage {X Y} f :=
    (ModuleCat.ofHom
      { toFun := fun x => (f (x, 0)).1
        map_add' := by
          intro x y
          have h := f.hom.map_add ((x, 0) : combineModules X.1 X.2) (y, 0)
          change f (x + y, 0 + 0) = f (x, 0) + f (y, 0) at h
          rw [zero_add] at h
          exact congrArg Prod.fst h
        map_smul' := by
          intro a x
          have h := f.hom.map_smul (a, a) ((x, 0) : combineModules X.1 X.2)
          change f (a • x, a • (0 : X.2)) = (a • (f (x, 0)).1, a • (f (x, 0)).2) at h
          rw [smul_zero] at h
          exact congrArg Prod.fst h },
      ModuleCat.ofHom
      { toFun := fun x => (f (0, x)).2
        map_add' := by
          intro x y
          have h := f.hom.map_add ((0, x) : combineModules X.1 X.2) (0, y)
          change f (0 + 0, x + y) = f (0, x) + f (0, y) at h
          rw [zero_add] at h
          exact congrArg Prod.snd h
        map_smul' := by
          intro a x
          have h := f.hom.map_smul (a, a) ((0, x) : combineModules X.1 X.2)
          change f (a • (0 : X.1), a • x) = (a • (f (0, x)).1, a • (f (0, x)).2) at h
          rw [smul_zero] at h
          exact congrArg Prod.snd h })
  map_preimage {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change ((f (x, 0)).1, (f (0, y)).2) = f (x, y)
    have h₁ := f.hom.map_smul (1, 0) ((x, 0) : combineModules X.1 X.2)
    change f ((1 : R) • x, (0 : R) • (0 : X.2)) =
      ((1 : R) • (f (x, 0)).1, (0 : R) • (f (x, 0)).2) at h₁
    simp only [one_smul, zero_smul] at h₁
    have h₂ := f.hom.map_smul (0, 1) ((0, y) : combineModules X.1 X.2)
    change f ((0 : R) • (0 : X.1), (1 : R) • y) =
      ((0 : R) • (f (0, y)).1, (1 : R) • (f (0, y)).2) at h₂
    simp only [one_smul, zero_smul] at h₂
    have h := f.hom.map_add ((x, 0) : combineModules X.1 X.2) (0, y)
    change f (x + 0, 0 + y) = f (x, 0) + f (0, y) at h
    rw [add_zero, zero_add] at h
    have hz₁ : (f (x, 0)).2 = 0 := congrArg Prod.snd h₁
    have hz₂ : (f (0, y)).1 = 0 := congrArg Prod.fst h₂
    apply Prod.ext
    · exact (add_zero _).symm.trans
        ((congrArg (fun z : Y.1 => (f (x, 0)).1 + z) hz₂.symm).trans
          (congrArg Prod.fst h).symm)
    · exact (zero_add _).symm.trans
        ((congrArg (fun z : Y.2 => z + (f (0, y)).2) hz₁.symm).trans
          (congrArg Prod.snd h).symm)
  preimage_map f := by
    apply Prod.ext <;> apply ModuleCat.hom_ext <;> ext x <;> rfl

/-- Restrict a module over the product ring along the diagonal. -/
abbrev diagonalModule (M : ModuleCat.{v} (R × R)) : ModuleCat.{v} R :=
  letI : Module R M := Module.compHom M ((RingHom.id R).prod (RingHom.id R))
  ModuleCat.of R M

/-- Multiplication by a central element is linear over the diagonal ring. -/
def centralAction (M : ModuleCat.{v} (R × R)) (e : R × R)
    (he : ∀ a : R, e * (a, a) = (a, a) * e) :
    diagonalModule M →ₗ[R] diagonalModule M where
  toFun x := e • (x : M)
  map_add' x y := smul_add e (x : M) (y : M)
  map_smul' a x := by
    change e • ((a, a) • (x : M)) = (a, a) • (e • (x : M))
    rw [← mul_smul, he, mul_smul]

abbrev leftPart (M : ModuleCat.{v} (R × R)) : Submodule R (diagonalModule M) :=
  LinearMap.range (centralAction M (1, 0) (fun a => by ext <;> simp))

abbrev rightPart (M : ModuleCat.{v} (R × R)) : Submodule R (diagonalModule M) :=
  LinearMap.range (centralAction M (0, 1) (fun a => by ext <;> simp))

theorem leftPart_fixed (M : ModuleCat.{v} (R × R)) (x : leftPart M) :
    ((1, 0) : R × R) • (x.val : M) = x.val := by
  obtain ⟨y, hy⟩ := x.property
  change ((1, 0) : R × R) • (y : M) = x.val at hy
  rw [← hy, ← mul_smul]
  congr 1
  ext <;> simp

theorem rightPart_fixed (M : ModuleCat.{v} (R × R)) (x : rightPart M) :
    ((0, 1) : R × R) • (x.val : M) = x.val := by
  obtain ⟨y, hy⟩ := x.property
  change ((0, 1) : R × R) • (y : M) = x.val at hy
  rw [← hy, ← mul_smul]
  congr 1
  ext <;> simp

/-- The images of the central idempotents give back the original module
under the coordinatewise action. -/
noncomputable def centralPartsIso (M : ModuleCat.{v} (R × R)) :
    combineModules (ModuleCat.of R (leftPart M)) (ModuleCat.of R (rightPart M)) ≅ M := by
  let L := ModuleCat.of R (leftPart M)
  let N := ModuleCat.of R (rightPart M)
  let e₁ : R × R := (1, 0)
  let e₂ : R × R := (0, 1)
  have h₁ (x : L) : e₁ • (x.val : M) = x.val := leftPart_fixed M x
  have h₂ (x : N) : e₂ • (x.val : M) = x.val := rightPart_fixed M x
  have h₁₂ (x : N) : e₁ • (x.val : M) = 0 := by
    calc
      e₁ • (x.val : M) = e₁ • (e₂ • (x.val : M)) := by rw [h₂]
      _ = 0 := by rw [← mul_smul, show e₁ * e₂ = 0 by ext <;> simp [e₁, e₂], zero_smul]
  have h₂₁ (x : L) : e₂ • (x.val : M) = 0 := by
    calc
      e₂ • (x.val : M) = e₂ • (e₁ • (x.val : M)) := by rw [h₁]
      _ = 0 := by rw [← mul_smul, show e₂ * e₁ = 0 by ext <;> simp [e₁, e₂], zero_smul]
  let e : combineModules L N ≃ₗ[R × R] M :=
    { toFun := fun x => (x.1.val : M) + x.2.val
      invFun := fun x => (⟨e₁ • x, ⟨x, rfl⟩⟩, ⟨e₂ • x, ⟨x, rfl⟩⟩)
      left_inv := by
        intro x
        apply Prod.ext <;> apply Subtype.ext
        · change e₁ • ((x.1.val : M) + x.2.val) = x.1.val
          rw [smul_add, h₁, h₁₂, add_zero]
        · change e₂ • ((x.1.val : M) + x.2.val) = x.2.val
          rw [smul_add, h₂₁, h₂, zero_add]
      right_inv := by
        intro x
        change e₁ • x + e₂ • x = x
        rw [← add_smul, show e₁ + e₂ = 1 by ext <;> simp [e₁, e₂], one_smul]
      map_add' := by
        intro x y
        change ((x.1.val : M) + y.1.val) + (x.2.val + y.2.val) =
          (x.1.val + x.2.val) + (y.1.val + y.2.val)
        ac_rfl
      map_smul' := by
        intro a x
        change (a.1, a.1) • (x.1.val : M) + (a.2, a.2) • (x.2.val : M) =
          a • ((x.1.val : M) + x.2.val)
        rw [smul_add]
        congr 1
        · calc
            (a.1, a.1) • (x.1.val : M) = (a.1, a.1) • (e₁ • (x.1.val : M)) := by rw [h₁]
            _ = a • (e₁ • (x.1.val : M)) := by
              rw [← mul_smul, ← mul_smul]
              congr 1
              ext <;> simp [e₁]
            _ = a • (x.1.val : M) := by rw [h₁]
        · calc
            (a.2, a.2) • (x.2.val : M) = (a.2, a.2) • (e₂ • (x.2.val : M)) := by rw [h₂]
            _ = a • (e₂ • (x.2.val : M)) := by
              rw [← mul_smul, ← mul_smul]
              congr 1
              ext <;> simp [e₂]
            _ = a • (x.2.val : M) := by rw [h₂] }
  exact e.toModuleIso

instance combineModulesFunctor_essSurj (R : Type u) [Ring R] :
    (combineModulesFunctor.{u,v} R).EssSurj where
  mem_essImage M := ⟨(ModuleCat.of R (leftPart M), ModuleCat.of R (rightPart M)), ⟨centralPartsIso M⟩⟩

/-- Modules over the product algebra are pairs of modules over one block. -/
noncomputable def productModuleEquivalence (R : Type u) [Ring R] :
    ModuleCat.{v} R × ModuleCat.{v} R ≌ ModuleCat.{v} (R × R) := by
  let F := combineModulesFunctor.{u,v} R
  let h := combineModulesFullyFaithful.{u,v} R
  letI : F.IsEquivalence := { faithful := h.faithful, full := h.full }
  exact F.asEquivalence

section ProductComplexes

variable (C D : Type u) [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

/-- Pair the terms and differentials of two cochain complexes. -/
def pairCochainComplex : CochainComplex C ℤ × CochainComplex D ℤ ⥤
    CochainComplex (C × D) ℤ where
  obj K :=
    { X := fun n => (K.1.X n, K.2.X n)
      d := fun n m => (K.1.d n m, K.2.d n m)
      shape := fun n m h => Prod.ext (K.1.shape n m h) (K.2.shape n m h)
      d_comp_d' := fun n m l _ _ => Prod.ext (K.1.d_comp_d n m l) (K.2.d_comp_d n m l) }
  map f :=
    { f := fun n => (f.1.f n, f.2.f n)
      comm' := fun n m h => Prod.ext (f.1.comm' n m h) (f.2.comm' n m h) }
  map_id _ := by ext n <;> rfl
  map_comp _ _ := by ext n <;> rfl

/-- A complex in a product category is a pair of complexes. -/
def cochainComplexProductEquivalence :
    CochainComplex C ℤ × CochainComplex D ℤ ≌ CochainComplex (C × D) ℤ where
  functor := pairCochainComplex C D
  inverse := ((CategoryTheory.Prod.fst C D).mapHomologicalComplex (.up ℤ)).prod'
    ((CategoryTheory.Prod.snd C D).mapHomologicalComplex (.up ℤ))
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by change (pairCochainComplex C D).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _; simp

end ProductComplexes

/-- At the level of cochain complexes, the product-ring equivalence
acts degreewise on the pair of component complexes. -/
noncomputable def productModuleComplexEquivalence (R : Type u) [Ring R] :
    CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ ≌
      CochainComplex (ModuleCat.{v} (R × R)) ℤ := by
  let e := productModuleEquivalence.{u,v} R
  letI : e.functor.Additive := combineModulesFunctor_additive R
  exact (cochainComplexProductEquivalence _ _).trans (e.mapHomologicalComplex (.up ℤ))

section ProductProjections

open scoped ZeroObject

variable (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [HasZeroObject D]

/-- Insert the zero object in the second coordinate. -/
noncomputable def insertLeft : C ⥤ C × D :=
  (𝟭 C).prod' ((Functor.const C).obj (0 : D))

noncomputable def insertLeftAdjFst : insertLeft C D ⊣ CategoryTheory.Prod.fst C D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := Prod.fst
          invFun := fun f => (f, 0)
          left_inv := fun f => Prod.ext rfl ((isZero_zero D).eq_of_src _ _)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply Prod.ext
        · rfl
        · change (0 : (0 : D) ⟶ Y.2) = _
          exact (isZero_zero D).eq_of_src _ _
      homEquiv_naturality_right := by intros; rfl }

noncomputable def fstAdjInsertLeft : CategoryTheory.Prod.fst C D ⊣ insertLeft C D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => (f, 0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun f => Prod.ext rfl ((isZero_zero D).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        apply Prod.ext
        · rfl
        · change (0 : X.2 ⟶ (0 : D)) = _
          exact (isZero_zero D).eq_of_tgt _ _ }

instance productFstPreservesFiniteLimits : PreservesFiniteLimits (CategoryTheory.Prod.fst C D) := by
  let := (insertLeftAdjFst C D).rightAdjoint_preservesLimits
  infer_instance

instance productFstPreservesFiniteColimits : PreservesFiniteColimits (CategoryTheory.Prod.fst C D) := by
  let := (fstAdjInsertLeft C D).leftAdjoint_preservesColimits
  infer_instance

end ProductProjections

section SecondProjection

variable (C D : Type u) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [HasZeroObject C]

instance productSndPreservesFiniteLimits : PreservesFiniteLimits (CategoryTheory.Prod.snd C D) := by
  change PreservesFiniteLimits ((CategoryTheory.Prod.braiding C D).functor ⋙ CategoryTheory.Prod.fst D C)
  infer_instance

instance productSndPreservesFiniteColimits : PreservesFiniteColimits (CategoryTheory.Prod.snd C D) := by
  change PreservesFiniteColimits ((CategoryTheory.Prod.braiding C D).functor ⋙ CategoryTheory.Prod.fst D C)
  infer_instance

end SecondProjection

section ProductQuasiIso

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] [CategoryWithHomology (C × D)]

private theorem shortComplex_quasiIso_map_iff_isIso
    {E F : Type u} [Category.{v} E] [Category.{v} F] [Preadditive E] [Preadditive F]
    [CategoryWithHomology E] [CategoryWithHomology F]
    (G : E ⥤ F) [G.Additive] [G.PreservesHomology]
    {S T : ShortComplex E} (g : S ⟶ T) :
    ShortComplex.QuasiIso (G.mapShortComplex.map g) ↔ IsIso (G.map (ShortComplex.homologyMap g)) :=
  (ShortComplex.quasiIso_iff _).trans (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso G) g)

/-- Quasi-isomorphisms in a product category are detected by the two projections. -/
theorem productQuasiIso_iff {K L : CochainComplex (C × D) ℤ} (f : K ⟶ L) :
    QuasiIso f ↔
      QuasiIso (((CategoryTheory.Prod.fst C D).mapHomologicalComplex (.up ℤ)).map f) ∧
      QuasiIso (((CategoryTheory.Prod.snd C D).mapHomologicalComplex (.up ℤ)).map f) := by
  let G := CategoryTheory.Prod.fst C D
  let H := CategoryTheory.Prod.snd C D
  rw [quasiIso_iff, quasiIso_iff, quasiIso_iff, ← forall_and]
  apply forall_congr'
  intro n
  simp only [quasiIsoAt_iff]
  let g := (HomologicalComplex.shortComplexFunctor (C × D) (ComplexShape.up ℤ) n).map f
  change ShortComplex.QuasiIso g ↔
    ShortComplex.QuasiIso (G.mapShortComplex.map g) ∧ ShortComplex.QuasiIso (H.mapShortComplex.map g)
  rw [ShortComplex.quasiIso_iff, shortComplex_quasiIso_map_iff_isIso G,
    shortComplex_quasiIso_map_iff_isIso H]
  exact isIso_prod_iff C D

end ProductQuasiIso

/-- The abelian structure on pairs of modules agrees with the
coordinatewise preadditive structure. -/
noncomputable instance productModuleAbelian (R : Type u) [Ring R] :
    Abelian (ModuleCat.{v} R × ModuleCat.{v} R) := by
  let e := productModuleEquivalence.{u,v} R
  letI : HasFiniteProducts (ModuleCat.{v} R × ModuleCat.{v} R) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI : e.functor.Additive := combineModulesFunctor_additive R
  exact CategoryTheory.abelianOfEquivalence e.functor

/-- The degreewise equivalence of complexes matches the two quasi-isomorphism predicates. -/
theorem productModuleComplexQuasiIso_iff (R : Type u) [Ring R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⟶ L) :
    QuasiIso ((productModuleComplexEquivalence R).functor.map f) ↔
      QuasiIso f.1 ∧ QuasiIso f.2 := by
  let G := (productModuleEquivalence.{u,v} R).functor
  let : G.Additive := combineModulesFunctor_additive R
  let g := (pairCochainComplex (ModuleCat.{v} R) (ModuleCat.{v} R)).map f
  change QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map g) ↔ _
  rw [HomologicalComplex.quasiIso_map_iff_of_preservesHomology, productQuasiIso_iff]
  rfl

/-- The unbounded derived category of the product ring is the
product of the two unbounded derived categories. -/
noncomputable def productModuleDerivedEquivalence (R : Type u) [Ring R]
    [HasDerivedCategory (ModuleCat.{v} R)]
    [HasDerivedCategory (ModuleCat.{v} (R × R))] :
    DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ≌
      DerivedCategory (ModuleCat.{v} (R × R)) := by
  let c := ComplexShape.up ℤ
  let W := HomologicalComplex.quasiIso (ModuleCat.{v} R) c
  let V := HomologicalComplex.quasiIso (ModuleCat.{v} (R × R)) c
  let E := productModuleComplexEquivalence.{u,v} R
  have hW : V.inverseImage E.functor = W.prod W := by
    funext X Y f
    apply propext
    change HomologicalComplex.quasiIso _ c (E.functor.map f) ↔
      HomologicalComplex.quasiIso _ c f.1 ∧ HomologicalComplex.quasiIso _ c f.2
    simpa only [HomologicalComplex.mem_quasiIso_iff] using productModuleComplexQuasiIso_iff R f
  let Φ : LocalizerMorphism (W.prod W) V :=
    { functor := E.functor
      map := fun X Y f hf => by
        change V.inverseImage E.functor f
        rw [hW]
        exact hf }
  letI : Φ.IsLocalizedEquivalence :=
    LocalizerMorphism.IsLocalizedEquivalence.of_equivalence Φ (by
      change V ≤ (W.prod W).map E.functor
      rw [← hW, MorphismProperty.map_inverseImage_eq_of_isEquivalence])
  let Q : CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory (ModuleCat.{v} R) :=
    DerivedCategory.Q
  let P : CochainComplex (ModuleCat.{v} (R × R)) ℤ ⥤
      DerivedCategory (ModuleCat.{v} (R × R)) := DerivedCategory.Q
  letI : (Q.prod Q).IsLocalization (W.prod W) := inferInstance
  letI : P.IsLocalization V := inferInstance
  exact (Φ.localizedFunctor (Q.prod Q) P).asEquivalence

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v w

section ProductIndecomposables

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D]

/-- Pair two isomorphisms in the product category. -/
def pairIso {X Y : C} {S T : D} (e : X ≅ Y) (f : S ≅ T) :
    ((X, S) : C × D) ≅ (Y, T) where
  hom := (e.hom, f.hom)
  inv := (e.inv, f.inv)
  hom_inv_id := Prod.ext e.hom_inv_id f.hom_inv_id
  inv_hom_id := Prod.ext e.inv_hom_id f.inv_hom_id

theorem productIsZero_iff (X : C × D) : IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

instance [HasZeroObject C] [HasZeroObject D] : HasZeroObject (C × D) where
  zero := ⟨(0, 0), (productIsZero_iff _).mpr ⟨isZero_zero C, isZero_zero D⟩⟩

/-- The coordinatewise binary bicone. -/
noncomputable def productBinaryBicone
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] (X Y : C × D) : BinaryBicone X Y where
  pt := (X.1 ⊞ Y.1, X.2 ⊞ Y.2)
  fst := (biprod.fst, biprod.fst)
  snd := (biprod.snd, biprod.snd)
  inl := (biprod.inl, biprod.inl)
  inr := (biprod.inr, biprod.inr)
  inl_fst := Prod.ext biprod.inl_fst biprod.inl_fst
  inl_snd := Prod.ext biprod.inl_snd biprod.inl_snd
  inr_fst := Prod.ext biprod.inr_fst biprod.inr_fst
  inr_snd := Prod.ext biprod.inr_snd biprod.inr_snd

private theorem productBinaryBicone_total [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (X Y : C × D) :
    (productBinaryBicone X Y).fst ≫ (productBinaryBicone X Y).inl +
      (productBinaryBicone X Y).snd ≫ (productBinaryBicone X Y).inr =
        𝟙 (productBinaryBicone X Y).pt :=
  Prod.ext biprod.total biprod.total

instance productCategoryHasBinaryBiproducts
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] : HasBinaryBiproducts (C × D) where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (productBinaryBicone X Y) (productBinaryBicone_total X Y)

/-- Biproducts are computed in each coordinate of a product category. -/
noncomputable def productBiprodIso [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (X Y : C × D) : ((X.1 ⊞ Y.1, X.2 ⊞ Y.2) : C × D) ≅ X ⊞ Y :=
  biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal _ (productBinaryBicone_total X Y))

variable [HasZeroObject C] [HasZeroObject D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]

/-- An indecomposable in a product category is supported in one factor. -/
theorem productIndecomposable_iff (X : C) (Y : D) :
    Indecomposable ((X, Y) : C × D) ↔
      (Indecomposable X ∧ IsZero Y) ∨ (IsZero X ∧ Indecomposable Y) := by
  constructor
  · intro h
    let e : ((X, Y) : C × D) ≅ ((X, 0) : C × D) ⊞ (0, Y) :=
      pairIso (isoBiprodZero (isZero_zero C)) (isoZeroBiprod (isZero_zero D)) ≪≫
        productBiprodIso (X, 0) (0, Y)
    rcases h.2 _ _ e with hX | hY
    · have hX := ((productIsZero_iff _).mp hX).1
      refine Or.inr ⟨hX, fun hY => h.1 ((productIsZero_iff _).mpr ⟨hX, hY⟩), ?_⟩
      intro A B eAB
      let e' : ((X, Y) : C × D) ≅ ((X, A) : C × D) ⊞ (0, B) :=
        pairIso (isoBiprodZero (isZero_zero C)) eAB ≪≫ productBiprodIso (X, A) (0, B)
      exact (h.2 _ _ e').imp (fun hz => ((productIsZero_iff _).mp hz).2)
        (fun hz => ((productIsZero_iff _).mp hz).2)
    · have hY := ((productIsZero_iff _).mp hY).2
      refine Or.inl ⟨⟨fun hX => h.1 ((productIsZero_iff _).mpr ⟨hX, hY⟩), ?_⟩, hY⟩
      intro A B eAB
      let e' : ((X, Y) : C × D) ≅ ((A, Y) : C × D) ⊞ (B, 0) :=
        pairIso eAB (isoBiprodZero (isZero_zero D)) ≪≫ productBiprodIso (A, Y) (B, 0)
      exact (h.2 _ _ e').imp (fun hz => ((productIsZero_iff _).mp hz).1)
        (fun hz => ((productIsZero_iff _).mp hz).1)
  · rintro (⟨hX, hY⟩ | ⟨hX, hY⟩)
    · refine ⟨fun h => hX.1 ((productIsZero_iff _).mp h).1, ?_⟩
      intro A B e
      have h₁ : X ≅ A.1 ⊞ B.1 := (CategoryTheory.Prod.fst C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have h₂ : Y ≅ A.2 ⊞ B.2 := (CategoryTheory.Prod.snd C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have hAB := (biprod_isZero_iff _ _).mp (hY.of_iso h₂.symm)
      exact (hX.2 _ _ h₁).imp
        (fun h => (productIsZero_iff _).mpr ⟨h, hAB.1⟩)
        (fun h => (productIsZero_iff _).mpr ⟨h, hAB.2⟩)
    · refine ⟨fun h => hY.1 ((productIsZero_iff _).mp h).2, ?_⟩
      intro A B e
      have h₁ : X ≅ A.1 ⊞ B.1 := (CategoryTheory.Prod.fst C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have h₂ : Y ≅ A.2 ⊞ B.2 := (CategoryTheory.Prod.snd C D).mapIso (e ≪≫ (productBiprodIso A B).symm)
      have hAB := (biprod_isZero_iff _ _).mp (hX.of_iso h₁.symm)
      exact (hY.2 _ _ h₂).imp
        (fun h => (productIsZero_iff _).mpr ⟨hAB.1, h⟩)
        (fun h => (productIsZero_iff _).mpr ⟨hAB.2, h⟩)

end ProductIndecomposables

section TwoLines

variable (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]

/-- The stalk at a given position on the directed integer line. -/
noncomputable def arrowLineObject (z : ℤ) : DerivedCategory (ModuleCat.{u} (OneArrow k)) :=
  let a := standardArrowLineIndex.symm z
  (DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) a.1).obj (standardArrowModule k a.2)

theorem arrowLineObject_nonzeroHom_iff (z w : ℤ) :
    (∃ f : arrowLineObject k z ⟶ arrowLineObject k w, f ≠ 0) ↔ w = z ∨ w = z + 1 := by
  let a := standardArrowLineIndex.symm z
  let b := standardArrowLineIndex.symm w
  have ha : -3 * a.1 + (a.2.val : ℤ) = z := standardArrowLineIndex.apply_symm_apply z
  have hb : -3 * b.1 + (b.2.val : ℤ) = w := standardArrowLineIndex.apply_symm_apply w
  have h := standardArrowStalk_nonzeroHom_iff k a.1 b.1 a.2 b.2
  rw [ha, hb] at h
  exact h

abbrev ArrowDerived (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] :=
  DerivedCategory (ModuleCat.{u} (OneArrow k))


/-- The standard representatives of the two product-category components. -/
noncomputable def twoLineObject (b : Bool) (z : ℤ) : (ArrowDerived k) × (ArrowDerived k) :=
  if b then (0, arrowLineObject k z) else (arrowLineObject k z, 0)

private theorem pairedHom_nonzero_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] {X Y : C × D} :
    (∃ f : X ⟶ Y, f ≠ 0) ↔
      (∃ f : X.1 ⟶ Y.1, f ≠ 0) ∨ ∃ f : X.2 ⟶ Y.2, f ≠ 0 := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    by_cases h : f.1 = 0
    · exact Or.inr ⟨f.2, fun h₂ => hf (Prod.ext h h₂)⟩
    · exact Or.inl ⟨f.1, h⟩
  · rintro (⟨f, hf⟩ | ⟨f, hf⟩)
    · exact ⟨(f, 0), fun h => hf (congrArg Prod.fst h)⟩
    · exact ⟨(0, f), fun h => hf (congrArg Prod.snd h)⟩

private theorem no_nonzero_from_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] (X : C) : ¬∃ f : (0 : C) ⟶ X, f ≠ 0 := by
  rintro ⟨f, hf⟩
  exact hf ((isZero_zero C).eq_of_src _ _)

private theorem no_nonzero_to_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] (X : C) : ¬∃ f : X ⟶ (0 : C), f ≠ 0 := by
  rintro ⟨f, hf⟩
  exact hf ((isZero_zero C).eq_of_tgt _ _)

/-- The nonzero-morphism graph has two disjoint directed lines. -/
theorem twoLineObject_nonzeroHom_iff (b b' : Bool) (z w : ℤ) :
    (∃ f : twoLineObject k b z ⟶ twoLineObject k b' w, f ≠ 0) ↔
      b = b' ∧ (w = z ∨ w = z + 1) := by
  rw [pairedHom_nonzero_iff]
  cases b <;> cases b'
  · change ((∃ f : arrowLineObject k z ⟶ arrowLineObject k w, f ≠ 0) ∨
      ∃ f : (0 : (ArrowDerived k)) ⟶ 0, f ≠ 0) ↔ _
    simp only [arrowLineObject_nonzeroHom_iff, iff_false_intro (no_nonzero_from_zero (0 : (ArrowDerived k))),
      or_false, true_and]
  · change ((∃ f : arrowLineObject k z ⟶ (0 : (ArrowDerived k)), f ≠ 0) ∨
      ∃ f : (0 : (ArrowDerived k)) ⟶ arrowLineObject k w, f ≠ 0) ↔ _
    simp only [iff_false_intro (no_nonzero_to_zero (arrowLineObject k z)),
      iff_false_intro (no_nonzero_from_zero (arrowLineObject k w)), Bool.false_eq_true, false_or, false_and]
  · change ((∃ f : (0 : (ArrowDerived k)) ⟶ arrowLineObject k w, f ≠ 0) ∨
      ∃ f : arrowLineObject k z ⟶ (0 : (ArrowDerived k)), f ≠ 0) ↔ _
    simp only [iff_false_intro (no_nonzero_to_zero (arrowLineObject k z)),
      iff_false_intro (no_nonzero_from_zero (arrowLineObject k w)), Bool.true_eq_false, false_or, false_and]
  · change ((∃ f : (0 : (ArrowDerived k)) ⟶ 0, f ≠ 0) ∨
      ∃ f : arrowLineObject k z ⟶ arrowLineObject k w, f ≠ 0) ↔ _
    simp only [arrowLineObject_nonzeroHom_iff, iff_false_intro (no_nonzero_from_zero (0 : (ArrowDerived k))),
      false_or, true_and]

/-- Every indecomposable of the product has one of the two standard positions. -/
theorem productArrowIndecomposable_isTwoLineObject (X : (ArrowDerived k) × (ArrowDerived k)) (h : Indecomposable X) :
    ∃ b z, Nonempty (X ≅ twoLineObject k b z) := by
  obtain ⟨X, Y⟩ := X
  rcases (productIndecomposable_iff X Y).mp h with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · obtain ⟨n, i, ⟨e⟩⟩ := oneArrowDerivedIndecomposable_isStalk k X hX
    let z := standardArrowLineIndex (n, i)
    have hzi : standardArrowLineIndex.symm z = (n, i) := standardArrowLineIndex.symm_apply_apply _
    refine ⟨false, z, ⟨pairIso ?_ (hY.isoZero)⟩⟩
    simpa only [arrowLineObject, hzi, DerivedCategory.Q_obj_single_obj] using e
  · obtain ⟨n, i, ⟨e⟩⟩ := oneArrowDerivedIndecomposable_isStalk k Y hY
    let z := standardArrowLineIndex (n, i)
    have hzi : standardArrowLineIndex.symm z = (n, i) := standardArrowLineIndex.symm_apply_apply _
    refine ⟨true, z, ⟨pairIso (hX.isoZero) ?_⟩⟩
    simpa only [arrowLineObject, hzi, DerivedCategory.Q_obj_single_obj] using e

theorem twoLineObject_indecomposable (b : Bool) (z : ℤ) :
    Indecomposable (twoLineObject k b z) := by
  have h : Indecomposable (arrowLineObject k z) :=
    standardArrowStalk_indecomposable k (standardArrowLineIndex.symm z).1 (standardArrowLineIndex.symm z).2
  cases b
  · exact (productIndecomposable_iff _ _).mpr (Or.inl ⟨h, isZero_zero _⟩)
  · exact (productIndecomposable_iff _ _).mpr (Or.inr ⟨isZero_zero _, h⟩)

/-- Distinct positions on the two lines give distinct isomorphism classes. -/
theorem twoLineObject_eq_of_iso (b b' : Bool) (z w : ℤ)
    (e : twoLineObject k b z ≅ twoLineObject k b' w) : b = b' ∧ z = w := by
  have hn {X Y : (ArrowDerived k) × (ArrowDerived k)} (f : X ≅ Y) (hX : ¬IsZero X) : f.hom ≠ 0 := by
    intro hz
    apply hX
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← f.hom_inv_id, hz, zero_comp]
  have h := (twoLineObject_nonzeroHom_iff k b b' z w).mp
    ⟨e.hom, hn e (twoLineObject_indecomposable k b z).1⟩
  have h' := (twoLineObject_nonzeroHom_iff k b' b w z).mp
    ⟨e.inv, hn e.symm (twoLineObject_indecomposable k b' w).1⟩
  exact ⟨h.1, by omega⟩

open scoped ModuleCat.Algebra in
/-- Each successor map on a single line generates the Hom space by
precomposition with source endomorphisms. -/
theorem arrowLineObject_successor_factor (z : ℤ)
    (f : arrowLineObject k z ⟶ arrowLineObject k (z + 1)) (hf : f ≠ 0)
    (g : arrowLineObject k z ⟶ arrowLineObject k (z + 1)) :
    ∃ e : arrowLineObject k z ⟶ arrowLineObject k z, e ≫ f = g := by
  let a := standardArrowLineIndex.symm z
  let b := standardArrowLineIndex.symm (z + 1)
  have ha : -3 * a.1 + (a.2.val : ℤ) = z := standardArrowLineIndex.apply_symm_apply z
  have hb : -3 * b.1 + (b.2.val : ℤ) = z + 1 := standardArrowLineIndex.apply_symm_apply (z + 1)
  have hc : ∃ t : arrowLineObject k z ⟶ arrowLineObject k (z + 1), ∀ h, ∃ d : k, h = d • t :=
    standardArrowStalk_successor_cyclic k a.1 b.1 a.2 b.2 (by rw [ha, hb])
  obtain ⟨t, ht⟩ := hc
  obtain ⟨x, hx⟩ := ht f
  obtain ⟨y, hy⟩ := ht g
  have hx₀ : x ≠ 0 := by
    intro he
    exact hf (hx.trans (by rw [he, zero_smul]))
  refine ⟨(y / x) • 𝟙 _, ?_⟩
  rw [Linear.smul_comp, Category.id_comp, hx, smul_smul, div_mul_cancel₀ _ hx₀, ← hy]

/-- A nonzero endomorphism of a standard line object is an isomorphism. -/
theorem arrowLineObject_isIso_end (z : ℤ)
    (f : arrowLineObject k z ⟶ arrowLineObject k z) (hf : f ≠ 0) : IsIso f := by
  let a := standardArrowLineIndex.symm z
  let r := standardArrowStalk_endRingEquiv k a.1 a.2
  have hn : r.symm f ≠ 0 := fun h => hf (r.symm.injective (h.trans r.symm.map_zero.symm))
  exact (CategoryTheory.isUnit_iff_isIso f).mp
    (r.apply_symm_apply f ▸ (isUnit_iff_ne_zero.mpr hn).map r.toMonoidHom)

/-- Passing to the two-block product preserves the successor factorization. -/
theorem twoLineObject_successor_factor (b : Bool) (z : ℤ)
    (f : twoLineObject k b z ⟶ twoLineObject k b (z + 1)) (hf : f ≠ 0)
    (g : twoLineObject k b z ⟶ twoLineObject k b (z + 1)) :
    ∃ e : twoLineObject k b z ⟶ twoLineObject k b z, e ≫ f = g := by
  cases b
  · have hf₁ : f.1 ≠ 0 := fun h =>
      hf (Prod.ext h ((isZero_zero (ArrowDerived k)).eq_of_src _ _))
    obtain ⟨e, he⟩ := arrowLineObject_successor_factor k z f.1 hf₁ g.1
    exact ⟨(e, 0), Prod.ext he ((isZero_zero (ArrowDerived k)).eq_of_src _ _)⟩
  · have hf₂ : f.2 ≠ 0 := fun h =>
      hf (Prod.ext ((isZero_zero (ArrowDerived k)).eq_of_src _ _) h)
    obtain ⟨e, he⟩ := arrowLineObject_successor_factor k z f.2 hf₂ g.2
    exact ⟨(0, e), Prod.ext ((isZero_zero (ArrowDerived k)).eq_of_src _ _) he⟩

end TwoLines

section Transport

variable {C D : Type u} [Category.{v} C] [Category.{w} D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]

/-- Ordinary equivalences preserve indecomposability, since they preserve
zero morphisms and binary products. -/
theorem equivalence_preservesIndecomposable (e : C ≌ D) (X : C)
    (hX : Indecomposable X) : Indecomposable (e.functor.obj X) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact hX.1 ((e.inverse.map_isZero h).of_iso (e.unitIso.app X))
  · intro A B t
    let := preservesBinaryBiproducts_of_preservesBinaryProducts e.inverse
    let t' := e.unitIso.app X ≪≫ e.inverse.mapIso t ≪≫ e.inverse.mapBiprod A B
    rcases hX.2 _ _ t' with h | h
    · exact Or.inl ((e.functor.map_isZero h).of_iso (e.counitIso.app A).symm)
    · exact Or.inr ((e.functor.map_isZero h).of_iso (e.counitIso.app B).symm)

end Transport

section ProductRingGraph

variable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]

/-- Standard representatives in the derived category of the witness algebra. -/
noncomputable def witnessLineObject (b : Bool) (z : ℤ) :=
  (productModuleDerivedEquivalence (OneArrow k)).functor.obj (twoLineObject k b z)

theorem witnessLineObject_nonzeroHom_iff (b b' : Bool) (z w : ℤ) :
    (∃ f : witnessLineObject k b z ⟶ witnessLineObject k b' w, f ≠ 0) ↔
      b = b' ∧ (w = z ∨ w = z + 1) := by
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  rw [← twoLineObject_nonzeroHom_iff k b b' z w]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨F.preimage f, fun h => hf ?_⟩
    have hm : F.map (F.preimage f) = 0 := h ▸ F.map_zero _ _
    exact (F.map_preimage f).symm.trans hm
  · rintro ⟨f, hf⟩
    exact ⟨F.map f, fun h => hf (F.zero_of_map_zero f h)⟩

theorem witnessLineObject_indecomposable (b : Bool) (z : ℤ) :
    Indecomposable (witnessLineObject k b z) :=
  equivalence_preservesIndecomposable (productModuleDerivedEquivalence (OneArrow k))
    _ (twoLineObject_indecomposable k b z)

theorem witnessIndecomposable_isLineObject (X : DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k)))
    (hX : Indecomposable X) : ∃ b z, Nonempty (X ≅ witnessLineObject k b z) := by
  let e := productModuleDerivedEquivalence (OneArrow k)
  obtain ⟨b, z, ⟨t⟩⟩ := productArrowIndecomposable_isTwoLineObject k (e.inverse.obj X)
    (equivalence_preservesIndecomposable e.symm X hX)
  exact ⟨b, z, ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso t⟩⟩

/-- The witness has exactly the indecomposables indexed by the two lines. -/
theorem witnessIndecomposable_iff (X : DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Indecomposable X ↔ ∃! a : Bool × ℤ, Nonempty (X ≅ witnessLineObject k a.1 a.2) := by
  constructor
  · intro h
    obtain ⟨b, z, ⟨e⟩⟩ := witnessIndecomposable_isLineObject k X h
    refine ⟨(b, z), ⟨e⟩, ?_⟩
    rintro ⟨b', z'⟩ ⟨f⟩
    let F := (productModuleDerivedEquivalence (OneArrow k)).functor
    have t : twoLineObject k b' z' ≅ twoLineObject k b z := F.preimageIso (f.symm ≪≫ e)
    have h := twoLineObject_eq_of_iso k b' b z' z t
    exact Prod.ext h.1 h.2
  · rintro ⟨⟨b, z⟩, ⟨e⟩, _⟩
    have h := witnessLineObject_indecomposable k b z
    exact ⟨fun hz => h.1 (hz.of_iso e.symm), fun A B t => h.2 A B (e.symm ≪≫ t)⟩

theorem witnessLineObject_isIso_end (b : Bool) (z : ℤ)
    (f : witnessLineObject k b z ⟶ witnessLineObject k b z) (hf : f ≠ 0) : IsIso f := by
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  let g := F.preimage f
  have hg : g ≠ 0 := fun h => hf (by
    have hm : F.map g = 0 := h ▸ F.map_zero _ _
    exact (F.map_preimage f).symm.trans hm)
  have hi : IsIso g := by
    apply (isIso_prod_iff _ _).mpr
    cases b
    · refine ⟨arrowLineObject_isIso_end k z g.1 (fun h => hg
        (Prod.ext h ((isZero_zero (ArrowDerived k)).eq_of_src _ _))), ?_⟩
      have hz : g.2 = 𝟙 (0 : ArrowDerived k) := (isZero_zero (ArrowDerived k)).eq_of_src _ _
      rw [hz]
      infer_instance
    · refine ⟨?_, arrowLineObject_isIso_end k z g.2 (fun h => hg
        (Prod.ext ((isZero_zero (ArrowDerived k)).eq_of_src _ _) h))⟩
      have hz : g.1 = 𝟙 (0 : ArrowDerived k) := (isZero_zero (ArrowDerived k)).eq_of_src _ _
      rw [hz]
      infer_instance
  have hm : IsIso (F.map g) := inferInstance
  rw [show F.map g = f from F.map_preimage f] at hm
  exact hm

/-- The nonzero successor morphisms in the witness have the same
factorization property under the product equivalence. -/
theorem witnessLineObject_successor_factor (b : Bool) (z : ℤ)
    (f : witnessLineObject k b z ⟶ witnessLineObject k b (z + 1)) (hf : f ≠ 0)
    (g : witnessLineObject k b z ⟶ witnessLineObject k b (z + 1)) :
    ∃ e : witnessLineObject k b z ⟶ witnessLineObject k b z, e ≫ f = g := by
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  change F.obj (twoLineObject k b z) ⟶ F.obj (twoLineObject k b (z + 1)) at f g
  have hf' : F.preimage f ≠ 0 := fun h => hf
    ((F.map_preimage f).symm.trans (h ▸ F.map_zero _ _))
  obtain ⟨e, he⟩ := twoLineObject_successor_factor k b z (F.preimage f) hf' (F.preimage g)
  refine ⟨F.map e, ?_⟩
  have h := F.congr_map he
  rw [F.map_comp, F.map_preimage, F.map_preimage] at h
  exact h

end ProductRingGraph

end MO314570

namespace MO314570

/-- The nonzero Hom relation on one line of indecomposable objects. -/
def LineHom (a b : ℤ) : Prop := b = a ∨ b = a + 1

/-- The nonzero Hom relation on two disjoint directed lines. -/
def TwoLineHom (a b : Bool × ℤ) : Prop := a.1 = b.1 ∧ LineHom a.2 b.2

/-- An injective map preserving the two-line graph acts by a permutation
of the blocks and translates each block by a constant. -/
theorem twoLineHom_preserving_translation (F : Bool × ℤ → Bool × ℤ)
    (hF : Function.Injective F)
    (hmap : ∀ a b, TwoLineHom a b → TwoLineHom (F a) (F b)) :
    ∃ (π : Equiv.Perm Bool) (t : Bool → ℤ), ∀ b z, F (b, z) = (π b, z + t b) := by
  have step (b : Bool) (z : ℤ) : F (b, z + 1) = ((F (b, z)).1, (F (b, z)).2 + 1) := by
    obtain ⟨hb, hp | hp⟩ := hmap (b, z) (b, z + 1) ⟨rfl, Or.inr rfl⟩
    · have h := hF (Prod.ext hb.symm hp)
      have := congrArg Prod.snd h
      dsimp at this
      omega
    · exact Prod.ext hb.symm hp
  let π (b : Bool) := (F (b, 0)).1
  let t (b : Bool) := (F (b, 0)).2
  have h (b : Bool) (z : ℤ) : F (b, z) = (π b, z + t b) := by
    induction z using Int.induction_on with
    | zero => exact Prod.ext rfl (zero_add _).symm
    | succ z hz =>
      rw [step, hz]
      exact Prod.ext rfl (by dsimp; omega)
    | pred z hz =>
      have hs := step b (-(z : ℤ) - 1)
      have he : -(z : ℤ) - 1 + 1 = -(z : ℤ) := by omega
      rw [he, hz] at hs
      exact Prod.ext (congrArg Prod.fst hs).symm (by
        have hn := congrArg Prod.snd hs
        dsimp at hn
        omega)
  have hi : Function.Injective π := by
    intro b c hc
    have H := hF (show F (b, 0) = F (c, t b - t c) from by
      rw [h, h]
      exact Prod.ext hc (by dsimp; omega))
    exact congrArg Prod.fst H
  exact ⟨Equiv.ofBijective π ⟨hi, Finite.surjective_of_injective hi⟩, t, h⟩

/-- A basic projective generator occupies two consecutive positions on a line
whose shift translates by three positions. -/
theorem generator_support_pair (S : Set ℤ)
    (hvan : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, n ≠ 0 → ¬ LineHom a (b + 3 * n))
    (hgen : ∀ y : ℤ, ∃ a ∈ S, ∃ n : ℤ, LineHom (a + 3 * n) y) :
    ∃ a : ℤ, S = {a, a + 1} := by
  have close (a : ℤ) (ha : a ∈ S) (b : ℤ) (hb : b ∈ S) :
      b = a - 1 ∨ b = a ∨ b = a + 1 := by
    let n := (a - b) / 3
    have hr : (a - b) % 3 = 0 ∨ (a - b) % 3 = 1 ∨ (a - b) % 3 = 2 := by omega
    rcases hr with h | h | h
    · have he : b + 3 * n = a := by dsimp [n]; omega
      have hn : n = 0 := by
        by_contra hn
        exact hvan a ha b hb n hn (Or.inl he)
      omega
    · have he : a + 3 * (-n) = b + 1 := by dsimp [n]; omega
      have hn : -n = 0 := by
        by_contra hn
        exact hvan b hb a ha (-n) hn (Or.inr he)
      omega
    · have he : b + 3 * (n + 1) = a + 1 := by dsimp [n]; omega
      have hn : n + 1 = 0 := by
        by_contra hn
        exact hvan a ha b hb (n + 1) hn (Or.inr he)
      omega
  obtain ⟨a, ha, _, _⟩ := hgen 0
  obtain ⟨b, hb, n, hn⟩ := hgen (a + 2)
  have hne : b ≠ a := by
    intro he
    subst b
    unfold LineHom at hn
    omega
  have pair (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) (hxy : y = x + 1) :
      S = {x, x + 1} := by
    ext z
    constructor
    · intro hz
      have h₁ := close x hx z hz
      have h₂ := close y hy z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hx
      · simpa only [hxy] using hy
  rcases close a ha b hb with he | he | he
  · exact ⟨b, pair b a hb ha (by omega)⟩
  · exact (hne he).elim
  · exact ⟨a, pair a b ha hb he⟩

/-- The projective generator rules out unit translation on every
line it detects. -/
theorem generator_forces_three (S : Set ℤ) (d : ℤ)
    (hd : d = 1 ∨ d = 3)
    (hvan : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, n ≠ 0 → ¬ LineHom a (b + d * n))
    (hgen : ∀ y : ℤ, ∃ a ∈ S, ∃ n : ℤ, LineHom (a + d * n) y) :
    d = 3 ∧ ∃ a : ℤ, S = {a, a + 1} := by
  rcases hd with rfl | rfl
  · obtain ⟨a, ha, _, _⟩ := hgen 0
    exact (hvan a ha a ha 1 one_ne_zero (Or.inr (by simp))).elim
  · exact ⟨rfl, generator_support_pair S hvan hgen⟩

/-- The two Hom sources of a cone summand must be the two sources supplied
by exactness for an arrow and its shifted arrow. -/
theorem shift_positions_of_cone_support {ι : Type*} (c d : ι) (i j : ℤ)
    (target : ι × ℤ)
    (hprev : (d, j - 1) = (c, i + 1) ∨ (d, j - 1) = (target.1, target.2 - 1))
    (hself : (d, j) = (c, i + 1) ∨ (d, j) = (target.1, target.2 - 1)) :
    target.1 = c ∧ (target.2 = i + 1 ∨ target.2 = i + 3) := by
  rcases hprev with hp | hp <;> rcases hself with hs | hs
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    omega
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    exact ⟨(congrArg Prod.fst hs).symm.trans (congrArg Prod.fst hp), Or.inr (by omega)⟩
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    exact ⟨(congrArg Prod.fst hp).symm.trans (congrArg Prod.fst hs), Or.inl (by omega)⟩
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    omega

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u v w

private theorem nonzeroHom_congr {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {A B A' B' : C} (s : A ≅ A') (t : B ≅ B') :
    (∃ f : A ⟶ B, f ≠ 0) ↔ ∃ f : A' ⟶ B', f ≠ 0 := by
  have h {X Y X' Y' : C} (e : X ≅ X') (d : Y ≅ Y')
      (f : X ⟶ Y) (hf : f ≠ 0) : e.inv ≫ f ≫ d.hom ≠ 0 := by
    intro hz
    apply hf
    apply (cancel_mono d.hom).mp
    rw [zero_comp]
    apply (cancel_epi e.inv).mp
    rw [comp_zero]
    exact hz
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, h s t f hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, h s.symm t.symm f hf⟩

section TransportExactness

variable {C : Type u} {D : Type w} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- Apply a fully faithful functor to a morphism and identify its two endpoints. -/
noncomputable def transportHom (F : C ⥤ D) [F.Full] [F.Faithful]
    {A B : C} {X Y : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) : (A ⟶ B) ≃ (X ⟶ Y) :=
  (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (a.homCongr b)

@[simp]
theorem transportHom_zero (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    {A B : C} {X Y : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) :
    transportHom F a b (0 : A ⟶ B) = 0 := by
  change a.inv ≫ F.map (0 : A ⟶ B) ≫ b.hom = 0
  rw [F.map_zero, Limits.zero_comp, Limits.comp_zero]

omit [HasZeroMorphisms C] [HasZeroMorphisms D] in
@[simp]
theorem transportHom_id (F : C ⥤ D) [F.Full] [F.Faithful]
    {A : C} {X : D} (a : F.obj A ≅ X) : transportHom F a a (𝟙 A) = 𝟙 X := by
  change a.inv ≫ F.map (𝟙 A) ≫ a.hom = 𝟙 X
  rw [F.map_id, Category.id_comp, Iso.inv_hom_id]

omit [HasZeroMorphisms C] [HasZeroMorphisms D] in
theorem transportHom_comp (F : C ⥤ D) [F.Full] [F.Faithful]
    {A B L : C} {X Y Z : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) (c : F.obj L ≅ Z)
    (f : A ⟶ B) (g : B ⟶ L) :
    transportHom F a c (f ≫ g) = transportHom F a b f ≫ transportHom F b c g := by
  change a.homCongr c (F.map (f ≫ g)) = a.homCongr b (F.map f) ≫ b.homCongr c (F.map g)
  rw [F.map_comp, Iso.homCongr_comp a b c]

/-- Exactness on maps into a composable pair survives an ordinary
equivalence and arbitrary identifications of its endpoints. -/
theorem transportHom_exact (F : C ⥤ D) [F.IsEquivalence]
    {A B L : C} {X Y Z : D} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) (c : F.obj L ≅ Z)
    (f : A ⟶ B) (g : B ⟶ L)
    (hex : ∀ ⦃W : C⦄ (t : W ⟶ B), t ≫ g = 0 → ∃ s : W ⟶ A, s ≫ f = t)
    {V : D} (t : V ⟶ Y) (ht : t ≫ transportHom F b c g = 0) :
    ∃ s : V ⟶ X, s ≫ transportHom F a b f = t := by
  let v := F.objObjPreimageIso V
  let t' := (transportHom F v b).symm t
  have he : transportHom F v b t' = t := (transportHom F v b).apply_symm_apply t
  have hz : t' ≫ g = 0 := by
    apply (transportHom F v c).injective
    rw [transportHom_comp F v b c, he, ht, transportHom_zero]
  obtain ⟨s, hs⟩ := hex t' hz
  exact ⟨transportHom F v a s, by rw [← transportHom_comp F v a b, hs, he]⟩

end TransportExactness

section Witness

variable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]


/-- Every ordinary autoequivalence of the witness permutes the two blocks
and acts on each block by a translation of the line. -/
theorem witnessAutoequivalence_translates (E : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) :
    ∃ (π : Equiv.Perm Bool) (t : Bool → ℤ), ∀ b z,
      Nonempty (E.functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k (π b) (z + t b)) := by
  classical
  have h (a : Bool × ℤ) := (witnessIndecomposable_iff k
    (E.functor.obj (witnessLineObject k a.1 a.2))).mp
      (equivalence_preservesIndecomposable E _ (witnessLineObject_indecomposable k a.1 a.2))
  choose F hF using fun a => (h a).exists
  have hi : Function.Injective F := by
    intro a b hab
    obtain ⟨ea⟩ := hF a
    obtain ⟨eb⟩ := hF b
    rw [← hab] at eb
    let e := E.functor.preimageIso (ea ≪≫ eb.symm)
    have h' := (witnessIndecomposable_iff k (witnessLineObject k a.1 a.2)).mp
      (witnessLineObject_indecomposable k a.1 a.2)
    exact h'.unique (show Nonempty (witnessLineObject k a.1 a.2 ≅ witnessLineObject k a.1 a.2)
      from ⟨Iso.refl _⟩) ⟨e⟩
  have hmap (a b : Bool × ℤ) (hab : TwoLineHom a b) : TwoLineHom (F a) (F b) := by
    obtain ⟨f, hf⟩ := (witnessLineObject_nonzeroHom_iff k a.1 b.1 a.2 b.2).mpr hab
    obtain ⟨ea⟩ := hF a
    obtain ⟨eb⟩ := hF b
    apply (witnessLineObject_nonzeroHom_iff k (F a).1 (F b).1 (F a).2 (F b).2).mp
    exact (nonzeroHom_congr ea eb).mp ⟨E.functor.map f, fun hz => hf (E.functor.zero_of_map_zero f hz)⟩
  obtain ⟨π, t, ht⟩ := twoLineHom_preserving_translation F hi hmap
  exact ⟨π, t, fun b z => by simpa only [ht b z] using hF (b, z)⟩

/-- Transport a shift through an ordinary category equivalence. -/
noncomputable def transportedShiftBy {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (n : ℤ) : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))) :=
  E.symm.trans ((shiftEquiv C n).trans E)

/-- The transported unit shift. -/
noncomputable abbrev transportedShift {C : Type w} [Category C] [HasShift C ℤ] (E : C ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))) :=
  transportedShiftBy k E 1

private noncomputable def transportedShiftByZeroIso {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (X : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) : (transportedShiftBy k E 0).functor.obj X ≅ X :=
  E.functor.mapIso ((shiftFunctorZero C ℤ).app (E.inverse.obj X)) ≪≫ E.counitIso.app X

private noncomputable def transportedShiftByAddIso {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (n m : ℤ) (X : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) :
    (transportedShiftBy k E (n + m)).functor.obj X ≅
      (transportedShiftBy k E m).functor.obj ((transportedShiftBy k E n).functor.obj X) :=
  E.functor.mapIso ((shiftFunctorAdd C n m).app (E.inverse.obj X) ≪≫
    (shiftFunctor C m).mapIso (E.unitIso.app ((shiftFunctor C n).obj (E.inverse.obj X))))

/-- When the unit shift translates a block by `d`, the integer shift
`n` translates the same block by `n*d`. -/
theorem transportedShiftBy_translation {C : Type w} [Category C] [HasShift C ℤ]
    (E : C ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (b : Bool) (d : ℤ)
    (h : ∀ z, Nonempty ((transportedShift k E).functor.obj (witnessLineObject k b z) ≅
      witnessLineObject k b (z + d))) (z n : ℤ) :
    Nonempty ((transportedShiftBy k E n).functor.obj (witnessLineObject k b z) ≅
      witnessLineObject k b (z + n * d)) := by
  let X := witnessLineObject k b z
  let F := (transportedShift k E).functor
  induction n using Int.induction_on with
  | zero =>
    simpa only [zero_mul, add_zero] using
      (show Nonempty ((transportedShiftBy k E 0).functor.obj X ≅ X) from ⟨transportedShiftByZeroIso k E X⟩)
  | succ j ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := h (z + (j : ℤ) * d)
    have hj : z + ((j : ℤ) + 1) * d = z + (j : ℤ) * d + d := by rw [add_mul, one_mul, add_assoc]
    rw [hj]
    exact ⟨transportedShiftByAddIso k E j 1 X ≪≫ F.mapIso e ≪≫ e'⟩
  | pred j ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := h (z + (-(j : ℤ) - 1) * d)
    have hj : z + (-(j : ℤ) - 1) * d + d = z + -(j : ℤ) * d := by
      rw [sub_mul, one_mul]
      abel
    rw [hj] at e'
    let e₀ := transportedShiftByAddIso k E (-(j : ℤ) - 1) 1 X
    have e₁ : (transportedShiftBy k E (-(j : ℤ))).functor.obj X ≅
        F.obj ((transportedShiftBy k E (-(j : ℤ) - 1)).functor.obj X) := by
      simpa only [sub_add_cancel] using e₀
    exact ⟨F.preimageIso (e₁.symm ≪≫ e ≪≫ e'.symm)⟩

theorem transportedShift_translates {C : Type w} [Category C] [HasShift C ℤ] (E : C ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) :
    ∃ (π : Equiv.Perm Bool) (t : Bool → ℤ), ∀ b z,
      Nonempty ((transportedShift k E).functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k (π b) (z + t b)) :=
  witnessAutoequivalence_translates k (transportedShift k E)

omit [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))] in
/-- Every nonzero object in either block has a retract on its directed line. -/
theorem oneBlock_exists_line_retract (X : ArrowDerived k) (hX : ¬IsZero X) :
    ∃ z, Nonempty (Retract (arrowLineObject k z) X) := by
  obtain ⟨n, i, T, ⟨e⟩⟩ := derived_exists_stalk_summand oneArrowModule_projective_resolution
    (standardArrowModule k) (standardArrowModule_exists_summand k) X hX
  let z := standardArrowLineIndex (n, i)
  have hz : standardArrowLineIndex.symm z = (n, i) := standardArrowLineIndex.symm_apply_apply _
  have e' : X ≅ arrowLineObject k z ⊞ T := by
    simpa only [arrowLineObject, hz, DerivedCategory.Q_obj_single_obj] using e
  exact ⟨z, ⟨{ i := biprod.inl ≫ e'.inv, r := e'.hom ≫ biprod.fst, retract := by simp }⟩⟩

/-- Every nonzero witness object contains a standard line object as a retract. -/
theorem witness_exists_line_retract (X : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (hX : ¬IsZero X) :
    ∃ b z, Nonempty (Retract (witnessLineObject k b z) X) := by
  classical
  let E := productModuleDerivedEquivalence (OneArrow k)
  let A := (E.inverse.obj X).1
  let B := (E.inverse.obj X).2
  have hn : ¬IsZero A ∨ ¬IsZero B := by
    by_contra! h
    have hz : IsZero (E.inverse.obj X) := (productIsZero_iff _).mpr h
    exact hX ((E.functor.map_isZero hz).of_iso (E.counitIso.app X).symm)
  have liftRetract (b : Bool) (z : ℤ)
      (r : Retract (twoLineObject k b z) (E.inverse.obj X)) :
      Retract (witnessLineObject k b z) X :=
    { i := E.functor.map r.i ≫ (E.counitIso.app X).hom
      r := (E.counitIso.app X).inv ≫ E.functor.map r.r
      retract := by
        change (E.functor.map r.i ≫ (E.counitIso.app X).hom) ≫
          ((E.counitIso.app X).inv ≫ E.functor.map r.r) =
            𝟙 (E.functor.obj (twoLineObject k b z))
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← E.functor.map_comp, r.retract, E.functor.map_id] }
  rcases hn with h | h
  · obtain ⟨z, ⟨r⟩⟩ := oneBlock_exists_line_retract k A h
    refine ⟨false, z, ⟨liftRetract false z { i := (r.i, 0), r := (r.r, 0), retract := ?_ }⟩⟩
    apply Prod.ext
    · exact r.retract
    · exact (isZero_zero (ArrowDerived k)).eq_of_src _ _
  · obtain ⟨z, ⟨r⟩⟩ := oneBlock_exists_line_retract k B h
    refine ⟨true, z, ⟨liftRetract true z { i := (0, r.i), r := (0, r.r), retract := ?_ }⟩⟩
    apply Prod.ext
    · exact (isZero_zero (ArrowDerived k)).eq_of_src _ _
    · exact r.retract

/-- Once triangle exactness confines the Hom support to two positions,
a standard retract forces the two positions to be consecutive on one line. -/
theorem witness_shift_positions_of_cone_support (X : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (hX : ¬IsZero X)
    (b : Bool) (n : ℤ) (a : Bool × ℤ)
    (hs : ∀ c j, (∃ f : witnessLineObject k c j ⟶ X, f ≠ 0) →
      (c, j) = (b, n + 1) ∨ (c, j) = (a.1, a.2 - 1)) :
    a.1 = b ∧ (a.2 = n + 1 ∨ a.2 = n + 3) := by
  obtain ⟨c, j, ⟨r⟩⟩ := witness_exists_line_retract k X hX
  have H (s : ℤ) (h : LineHom s j) : ∃ f : witnessLineObject k c s ⟶ X, f ≠ 0 := by
    obtain ⟨f, hf⟩ := (witnessLineObject_nonzeroHom_iff k c c s j).mpr ⟨rfl, h⟩
    refine ⟨f ≫ r.i, fun hz => hf ?_⟩
    have h' := congrArg (fun g => g ≫ r.r) hz
    simpa [Category.assoc, r.retract] using h'
  exact shift_positions_of_cone_support b c n j a
    (hs c (j - 1) (H (j - 1) (Or.inr (by omega))))
    (hs c j (H j (Or.inl rfl)))

/-- The Hom exact sequence confines the cone to two possible standard
sources. The successor factorization deals with the cokernel term,
and invertibility of nonzero endomorphisms deals with the kernel term. -/
theorem witness_cone_support_of_exact (b : Bool) (n : ℤ) (a : Bool × ℤ) (Z : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))))
    (f : witnessLineObject k b n ⟶ witnessLineObject k b (n + 1))
    (g : witnessLineObject k b (n + 1) ⟶ Z)
    (h : Z ⟶ witnessLineObject k a.1 a.2)
    (s : witnessLineObject k a.1 a.2 ⟶ witnessLineObject k a.1 (a.2 + 1))
    (hf : f ≠ 0) (hs : s ≠ 0) (hfg : f ≫ g = 0) (hhs : h ≫ s = 0)
    (hex : ∀ c j (x : witnessLineObject k c j ⟶ Z), x ≫ h = 0 →
      ∃ y : witnessLineObject k c j ⟶ witnessLineObject k b (n + 1), y ≫ g = x)
    (c : Bool) (j : ℤ) (x : witnessLineObject k c j ⟶ Z) (hx : x ≠ 0) :
    (c, j) = (b, n + 1) ∨ (c, j) = (a.1, a.2 - 1) := by
  classical
  by_cases hxh : x ≫ h = 0
  · obtain ⟨y, hy⟩ := hex c j x hxh
    have hy₀ : y ≠ 0 := by
      intro hz
      exact hx (hy.symm.trans (by rw [hz, zero_comp]))
    obtain ⟨hc, hj | hj⟩ := (witnessLineObject_nonzeroHom_iff k c b j (n + 1)).mp ⟨y, hy₀⟩
    · exact Or.inl (Prod.ext hc hj.symm)
    · have hnj : j = n := by omega
      subst c
      subst j
      obtain ⟨e, he⟩ := witnessLineObject_successor_factor k b n f hf y
      exact (hx (by rw [← hy, ← he, Category.assoc, hfg, Limits.comp_zero])).elim
  · obtain ⟨hc, hj | hj⟩ := (witnessLineObject_nonzeroHom_iff k c a.1 j a.2).mp ⟨x ≫ h, hxh⟩
    · subst c
      subst j
      have := witnessLineObject_isIso_end k a.1 a.2 (x ≫ h) hxh
      have hz : (x ≫ h) ≫ s = 0 := by rw [Category.assoc, hhs, Limits.comp_zero]
      exact (hs ((cancel_epi (x ≫ h)).mp (hz.trans (Limits.comp_zero (f := x ≫ h)).symm))).elim
    · exact Or.inr (Prod.ext hc (by omega))

/-- The outgoing map of a successor cone is nonzero. Exactness at
the successor would otherwise make its identity factor backwards. -/
theorem witness_cone_nonzero_of_exact_at_second (b : Bool) (n : ℤ) (Z : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))))
    (f : witnessLineObject k b n ⟶ witnessLineObject k b (n + 1))
    (g : witnessLineObject k b (n + 1) ⟶ Z)
    (hex : g = 0 → ∃ t : witnessLineObject k b (n + 1) ⟶ witnessLineObject k b n,
      t ≫ f = 𝟙 _) : ¬IsZero Z := by
  intro hZ
  obtain ⟨t, ht⟩ := hex (hZ.eq_of_tgt _ _)
  have ht₀ : t = 0 := by
    by_contra ht₀
    have hc := (witnessLineObject_nonzeroHom_iff k b b (n + 1) n).mp ⟨t, ht₀⟩
    rcases hc.2 with he | he <;> omega
  apply (witnessLineObject_indecomposable k b (n + 1)).1
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← ht, ht₀, zero_comp]

set_option maxHeartbeats 800000 in
open Pretriangulated in
/-- The transported triangulation forces the shift to keep each block
and translate it by one or three positions. -/
theorem transportedShift_one_or_three {C : Type w} [Category C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (E : C ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) :
    ∃ t : Bool → ℤ, (∀ b, t b = 1 ∨ t b = 3) ∧ ∀ b z,
      Nonempty ((transportedShift k E).functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k b (z + t b)) := by
  obtain ⟨π, t, ht⟩ := transportedShift_translates k E
  let F := E.functor
  have H (b : Bool) : π b = b ∧ (t b = 1 ∨ t b = 3) := by
    let X := witnessLineObject k b 0
    let Y := witnessLineObject k b 1
    let a : Bool × ℤ := (π b, t b)
    let eX := E.counitIso.app X
    let eY := E.counitIso.app Y
    obtain ⟨eU⟩ := ht b 0
    obtain ⟨eV⟩ := ht b 1
    change F.obj ((E.inverse.obj X)⟦(1 : ℤ)⟧) ≅
      witnessLineObject k (π b) (0 + t b) at eU
    change F.obj ((E.inverse.obj Y)⟦(1 : ℤ)⟧) ≅
      witnessLineObject k (π b) (1 + t b) at eV
    have eU' : F.obj ((E.inverse.obj X)⟦(1 : ℤ)⟧) ≅ witnessLineObject k a.1 a.2 := by
      simpa only [zero_add, a, Prod.fst, Prod.snd] using eU
    have eV' : F.obj ((E.inverse.obj Y)⟦(1 : ℤ)⟧) ≅ witnessLineObject k a.1 (a.2 + 1) := by
      simpa only [Int.add_comm, a, Prod.fst, Prod.snd] using eV
    obtain ⟨f, hf⟩ := (witnessLineObject_nonzeroHom_iff k b b 0 1).mpr ⟨rfl, Or.inr rfl⟩
    let f₀ : E.inverse.obj X ⟶ E.inverse.obj Y := (transportHom F eX eY).symm f
    have hf₀ : transportHom F eX eY f₀ = f := (transportHom F eX eY).apply_symm_apply f
    have hn₀ : f₀ ≠ 0 := by
      intro hz
      exact hf (hf₀.symm.trans (hz ▸ transportHom_zero F eX eY))
    obtain ⟨Z, g₀, h₀, hT⟩ := distinguished_cocone_triangle f₀
    let T := Triangle.mk f₀ g₀ h₀
    have hTd : T ∈ distTriang C := hT
    let eZ := Iso.refl (F.obj Z)
    let g := transportHom F eY eZ g₀
    let h := transportHom F eZ eU' h₀
    let s := transportHom F eU' eV' (f₀⟦(1 : ℤ)⟧')
    have hs : s ≠ 0 := by
      intro hz
      apply hn₀
      apply (shiftFunctor C (1 : ℤ)).zero_of_map_zero _
      apply (transportHom F eU' eV').injective
      exact hz.trans (transportHom_zero F eU' eV').symm
    have hfg : f ≫ g = 0 := by
      change f ≫ transportHom F eY eZ g₀ = 0
      rw [← hf₀, ← transportHom_comp F eX eY eZ,
        show f₀ ≫ g₀ = 0 from comp_distTriang_mor_zero₁₂ T hTd, transportHom_zero]
    have hhs : h ≫ s = 0 := by
      change transportHom F eZ eU' h₀ ≫ transportHom F eU' eV' (f₀⟦(1 : ℤ)⟧') = 0
      rw [← transportHom_comp F eZ eU' eV',
        show h₀ ≫ f₀⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ T hTd, transportHom_zero]
    have hex₂ (hg : g = 0) : ∃ v : Y ⟶ X, v ≫ f = 𝟙 Y := by
      have hh : 𝟙 Y ≫ transportHom F eY eZ g₀ = 0 := by rw [Category.id_comp]; exact hg
      obtain ⟨v, hv⟩ := transportHom_exact F eX eY eZ f₀ g₀
        (fun {W} x hx => let ⟨y, hy⟩ := T.coyoneda_exact₂ hTd x hx; ⟨y, hy.symm⟩) (𝟙 Y) hh
      exact ⟨v, hf₀ ▸ hv⟩
    have hex₃ (c j) (x : witnessLineObject k c j ⟶ F.obj Z) (hx : x ≫ h = 0) :
        ∃ y : witnessLineObject k c j ⟶ Y, y ≫ g = x :=
      transportHom_exact F eY eZ eU' g₀ h₀
        (fun {W} x hx => let ⟨y, hy⟩ := T.coyoneda_exact₃ hTd x hx; ⟨y, hy.symm⟩) x hx
    have hz := witness_cone_nonzero_of_exact_at_second k b 0 (F.obj Z) f g hex₂
    have hb := witness_shift_positions_of_cone_support k (F.obj Z) hz b 0 a
      (fun c j ⟨x, hx⟩ => witness_cone_support_of_exact k b 0 a (F.obj Z)
        f g h s hf hs hfg hhs hex₃ c j x hx)
    simpa only [zero_add] using hb
  exact ⟨t, fun b => (H b).2, fun b z => by simpa only [(H b).1] using ht b z⟩

end Witness

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits Abelian
open scoped ZeroObject

universe u

variable (R : Type u) [Ring R]
variable [HasDerivedCategory (ModuleCat.{u} R)]


noncomputable abbrev regularStalk (n : ℤ) : (DerivedCategory (ModuleCat R)) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)

/-- Positive Ext from the regular module vanishes by projectivity,
and negative Ext between stalks vanishes by orthogonality. -/
theorem regularStalk_hom_eq_zero {n m : ℤ} (h : n ≠ m)
    (f : regularStalk R n ⟶ regularStalk R m) : f = 0 := by
  let P := ModuleCat.of R R
  rcases lt_or_gt_of_ne h with h | h
  · exact stalkHom_eq_zero_of_lt P P h f
  · let e := stalkHomAddEquivExt P P n m ((n - m - 1).toNat + 1) (by omega)
    apply e.injective
    rw [map_zero]
    exact Ext.eq_zero_of_projective (e f)

/-- The shift by `j` places the regular module in cohomological degree `-j`. -/
noncomputable def regularStalkShiftIso (j : ℤ) :
    (regularStalk R 0)⟦j⟧ ≅ regularStalk R (-j) :=
  ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso j (-j) 0 (by omega)).app
    (ModuleCat.of R R)

theorem regularStalk_shift_hom_eq_zero (j : ℤ) (hj : j ≠ 0)
    (f : regularStalk R 0 ⟶ (regularStalk R 0)⟦j⟧) : f = 0 := by
  let e := regularStalkShiftIso R j
  apply (cancel_mono e.hom).mp
  rw [Limits.zero_comp]
  exact regularStalk_hom_eq_zero R (by omega) (f ≫ e.hom)

/-- A nonzero cohomology class gives a map from the regular stalk in
that degree. Lift the regular module's map to the cycles first. -/
theorem regularStalk_detects_cohomology (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (hK : ¬IsZero (K.homology n)) :
    ∃ f : regularStalk R n ⟶ DerivedCategory.Q.obj K, f ≠ 0 := by
  let C := ModuleCat.{u} R
  let P := ModuleCat.of R R
  let c := ComplexShape.up ℤ
  let L := (HomologicalComplex.single C c n).obj P
  have hn : ∃ x : K.homology n, x ≠ 0 := by
    by_contra! h
    apply hK
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact h
  obtain ⟨x, hx⟩ := hn
  let f : P ⟶ K.homology n := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  have hf : f ≠ 0 := by
    intro hz
    apply hx
    have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) (1 : R)
    change LinearMap.toSpanSingleton R (K.homology n) x 1 = (0 : R →ₗ[R] K.homology n) 1 at hh
    simpa using hh
  let a : P ⟶ K.cycles n := Projective.factorThru f (K.homologyπ n)
  have ha : a ≫ K.homologyπ n = f := Projective.factorThru_comp _ _
  let g : L ⟶ K := HomologicalComplex.mkHomFromSingle (a ≫ K.iCycles n)
    (fun m _ => by rw [Category.assoc, K.iCycles_d, Limits.comp_zero])
  let eC : L.cycles n ≅ P := HomologicalComplex.singleObjCyclesSelfIso c n P
  let eH : L.homology n ≅ P := HomologicalComplex.singleObjHomologySelfIso c n P
  let eX : L.X n ≅ P := HomologicalComplex.singleObjXSelf c n P
  have hiC : eC.inv ≫ L.iCycles n = eX.inv :=
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles c n P
  have hg : g.f n = eX.hom ≫ a ≫ K.iCycles n :=
    HomologicalComplex.mkHomFromSingle_f _ _
  have hc : eC.inv ≫ HomologicalComplex.cyclesMap g n = a := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, hg, ← Category.assoc, hiC,
      Iso.inv_hom_id_assoc]
  have hπ : eC.inv ≫ L.homologyπ n = eH.inv :=
    HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ c n P
  have hnatπ : L.homologyπ n ≫ HomologicalComplex.homologyMap g n =
      HomologicalComplex.cyclesMap g n ≫ K.homologyπ n :=
    HomologicalComplex.homologyπ_naturality g n
  have hh : eH.inv ≫ HomologicalComplex.homologyMap g n = f := by
    rw [← hπ, Category.assoc, hnatπ, ← Category.assoc, hc, ha]
  refine ⟨DerivedCategory.Q.map g, fun hz => hf ?_⟩
  let H := DerivedCategory.homologyFunctor C n
  let eL : H.obj (DerivedCategory.Q.obj L) ≅ L.homology n :=
    (DerivedCategory.homologyFunctorFactors C n).app L
  let eK : H.obj (DerivedCategory.Q.obj K) ≅ K.homology n :=
    (DerivedCategory.homologyFunctorFactors C n).app K
  have hnat : H.map (DerivedCategory.Q.map g) ≫ eK.hom =
      eL.hom ≫ HomologicalComplex.homologyMap g n :=
    DerivedCategory.homologyFunctorFactors_hom_naturality g n
  have hzero : HomologicalComplex.homologyMap g n = 0 := by
    apply (cancel_epi eL.hom).mp
    have hm : H.map (DerivedCategory.Q.map g) = 0 :=
      (congrArg (fun t : DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj K => H.map t) hz).trans
        (H.map_zero _ _)
    rw [Limits.comp_zero, ← hnat, hm, Limits.zero_comp]
  rw [← hh, hzero, Limits.comp_zero]

/-- The descended homology functors jointly detect zero objects. -/
theorem moduleDerived_isZero_of_homology (X : (DerivedCategory (ModuleCat R)))
    (hX : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj X)) :
    IsZero X := by
  let C := ModuleCat.{u} R
  let Q : CochainComplex C ℤ ⥤ (DerivedCategory (ModuleCat R)) := DerivedCategory.Q
  let K := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  let Z : CochainComplex C ℤ := 0
  have hz : IsZero Z := isZero_zero _
  have hq : QuasiIso (0 : Z ⟶ K) := by
    apply (quasiIso_iff _).mpr
    intro n
    let H := DerivedCategory.homologyFunctor C n
    let eK : H.obj (Q.obj K) ≅ K.homology n := (DerivedCategory.homologyFunctorFactors C n).app K
    have hk : IsZero (K.homology n) := (hX n).of_iso (eK.symm ≪≫ H.mapIso e)
    have hZ : Z.ExactAt n := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      ((HomologicalComplex.homologyFunctor C (.up ℤ) n).map_isZero hz)
    exact (quasiIsoAt_iff_exactAt _ _ hZ).mpr
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hk)
  have hi : IsIso (Q.map (0 : Z ⟶ K)) := (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mpr hq
  exact (Q.map_isZero hz).of_iso (e.symm ≪≫ (asIso (Q.map (0 : Z ⟶ K))).symm)

/-- An indecomposable module stays indecomposable as a stalk. A
decomposition of the stalk splits its only nonzero cohomology. -/
theorem moduleStalk_indecomposable (M : ModuleCat.{u} R) (hM : Indecomposable M) (n : ℤ) :
    Indecomposable ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj M) := by
  let C := ModuleCat.{u} R
  let c := ComplexShape.up ℤ
  let L := (HomologicalComplex.single C c n).obj M
  let Q : CochainComplex C ℤ ⥤ (DerivedCategory (ModuleCat R)) := DerivedCategory.Q
  let H (j : ℤ) := DerivedCategory.homologyFunctor C j
  let eL (j : ℤ) : (H j).obj (Q.obj L) ≅ L.homology j :=
    (DerivedCategory.homologyFunctorFactors C j).app L
  let eM := eL n ≪≫ HomologicalComplex.singleObjHomologySelfIso c n M
  change Indecomposable (Q.obj L)
  refine ⟨fun hz => hM.1 (((H n).map_isZero hz).of_iso eM.symm), ?_⟩
  intro A B e
  let h (j : ℤ) : (H j).obj (Q.obj L) ≅ (H j).obj A ⊞ (H j).obj B := by
    letI : (H j).Additive := inferInstanceAs (DerivedCategory.homologyFunctor C j).Additive
    letI := preservesBinaryBiproducts_of_preservesBiproducts (H j)
    exact (H j).mapIso e ≪≫ (H j).mapBiprod A B
  have hOff (j : ℤ) (hj : j ≠ n) : IsZero ((H j).obj A) ∧ IsZero ((H j).obj B) := by
    have hz : IsZero (L.homology j) :=
      (HomologicalComplex.exactAt_single_obj c n M j hj).isZero_homology
    exact (biprod_isZero_iff _ _).mp (hz.of_iso ((h j).symm ≪≫ eL j))
  rcases hM.2 _ _ (eM.symm ≪≫ h n) with hA | hB
  · apply Or.inl
    apply moduleDerived_isZero_of_homology R
    intro j
    by_cases hj : j = n
    · subst j; exact hA
    · exact (hOff j hj).1
  · apply Or.inr
    apply moduleDerived_isZero_of_homology R
    intro j
    by_cases hj : j = n
    · subst j; exact hB
    · exact (hOff j hj).2

/-- Every nonzero object in the unbounded derived category receives a
nonzero map from some regular stalk. -/
theorem regularStalk_detects (X : (DerivedCategory (ModuleCat R))) (hX : ¬IsZero X) :
    ∃ (n : ℤ) (f : regularStalk R n ⟶ X), f ≠ 0 := by
  let C := ModuleCat.{u} R
  let Q : CochainComplex C ℤ ⥤ (DerivedCategory (ModuleCat R)) := DerivedCategory.Q
  let K := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  have hn : ∃ n, ¬IsZero (K.homology n) := by
    by_contra! h
    apply hX
    apply moduleDerived_isZero_of_homology R
    intro n
    let H := DerivedCategory.homologyFunctor C n
    exact (h n).of_iso ((H.mapIso e).symm ≪≫ (DerivedCategory.homologyFunctorFactors C n).app K)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨f, hf⟩ := regularStalk_detects_cohomology R K n hn
  exact ⟨n, f ≫ e.hom, fun hz => hf ((cancel_mono e.hom).mp
    (hz.trans (Limits.zero_comp (f := e.hom)).symm))⟩

section TransportedGenerator

variable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]


/-- The regular module, viewed in the witness through an ordinary equivalence. -/
noncomputable def regularImage (E : (DerivedCategory (ModuleCat R)) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))) :=
  E.functor.obj (regularStalk R 0)

noncomputable def regularImageShiftIso (E : (DerivedCategory (ModuleCat R)) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (n : ℤ) :
    E.functor.obj ((regularStalk R 0)⟦n⟧) ≅
      (transportedShiftBy k E n).functor.obj (regularImage R k E) :=
  E.functor.mapIso ((shiftFunctor (DerivedCategory (ModuleCat R)) n).mapIso (E.unitIso.app (regularStalk R 0)))

/-- The image of the regular module is orthogonal to its nonzero transported shifts. -/
theorem regularImage_shift_hom_eq_zero (E : (DerivedCategory (ModuleCat R)) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (n : ℤ) (hn : n ≠ 0)
    (f : regularImage R k E ⟶ (transportedShiftBy k E n).functor.obj (regularImage R k E)) :
    f = 0 := by
  let F := E.functor
  let e := regularImageShiftIso R k E n
  let g : F.obj (regularStalk R 0) ⟶ F.obj ((regularStalk R 0)⟦n⟧) := f ≫ e.inv
  have hg : g = 0 := by
    have hh := regularStalk_shift_hom_eq_zero R n hn (F.preimage g)
    exact (F.map_preimage g).symm.trans (hh ▸ F.map_zero _ _)
  apply (cancel_mono e.inv).mp
  rw [Limits.zero_comp]
  exact hg

/-- Some transported shift of the regular image maps nontrivially to
each nonzero object in the witness. -/
theorem regularImage_shift_detects (E : (DerivedCategory (ModuleCat R)) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (X : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) (hX : ¬IsZero X) :
    ∃ (n : ℤ) (f : (transportedShiftBy k E n).functor.obj (regularImage R k E) ⟶ X), f ≠ 0 := by
  have h : ¬IsZero (E.inverse.obj X) := fun hz =>
    hX ((E.functor.map_isZero hz).of_iso (E.counitIso.app X).symm)
  obtain ⟨j, f, hf⟩ := regularStalk_detects R (E.inverse.obj X) h
  let e := regularImageShiftIso R k E (-j)
  have e' : (regularStalk R 0)⟦(-j : ℤ)⟧ ≅ regularStalk R j := by
    simpa only [neg_neg] using regularStalkShiftIso R (-j)
  let d := e.symm ≪≫ E.functor.mapIso e'
  refine ⟨-j, d.hom ≫ E.functor.map f ≫ (E.counitIso.app X).hom, fun h₀ => hf ?_⟩
  apply E.functor.zero_of_map_zero _
  apply (cancel_mono (E.counitIso.app X).hom).mp
  rw [Limits.zero_comp]
  apply (cancel_epi d.hom).mp
  rw [Limits.comp_zero]
  exact h₀

/-- The nonzero morphisms from some summand detect every nonzero
morphism out of a finite biproduct, even after an ordinary equivalence. -/
theorem exists_nonzero_from_shifted_summand {I : Type} [Fintype I] (L : I → (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))))
    {T X : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))} (e : T ≅ ⨁ L) (S : (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))))
    (f : S.functor.obj T ⟶ X) (hf : f ≠ 0) :
    ∃ i, S.functor.map (biproduct.ι L i ≫ e.inv) ≫ f ≠ 0 := by
  classical
  by_contra! h
  let F := S.functor
  let eX := S.counitIso.app X
  let g : T ⟶ S.inverse.obj X := F.preimage (f ≫ eX.inv)
  have hg : F.map g = f ≫ eX.inv := F.map_preimage _
  have hz : e.inv ≫ g = 0 := by
    apply biproduct.hom_ext'
    intro i
    rw [Limits.comp_zero, ← Category.assoc]
    apply F.zero_of_map_zero _
    rw [F.map_comp, hg, ← Category.assoc, h i, zero_comp]
  have hg₀ : g = 0 := by
    apply (cancel_epi e.inv).mp
    rw [Limits.comp_zero]
    exact hz
  apply hf
  apply (cancel_mono eX.inv).mp
  rw [Limits.zero_comp, ← hg, hg₀, F.map_zero]

/-- A finite standard-stalk decomposition of the regular image has
exactly two consecutive positions on each line. -/
theorem regularImage_support_of_decomposition
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    {I : Type} [Fintype I] (p : I → Bool × ℤ)
    (E : (DerivedCategory (ModuleCat R)) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k))))
    (e : regularImage R k E ≅ ⨁ (fun i => witnessLineObject k (p i).1 (p i).2)) :
    (∀ b z n, Nonempty ((transportedShiftBy k E n).functor.obj (witnessLineObject k b z) ≅
      witnessLineObject k b (z + 3 * n))) ∧
    ∃ a : Bool → ℤ, ∀ b, {z : ℤ | ∃ i, p i = (b, z)} = {a b, a b + 1} := by
  classical
  let T := regularImage R k E
  let L (i : I) := witnessLineObject k (p i).1 (p i).2
  obtain ⟨d, hd, ht⟩ := transportedShift_one_or_three k E
  have H (b : Bool) (z n : ℤ) : Nonempty
      ((transportedShiftBy k E n).functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k b (z + d b * n)) := by
    simpa only [mul_comm] using transportedShiftBy_translation k E b (d b) (ht b) z n
  have hPair (b : Bool) : d b = 3 ∧ ∃ a : ℤ, {z : ℤ | ∃ i, p i = (b, z)} = {a, a + 1} := by
    refine generator_forces_three {z : ℤ | ∃ i, p i = (b, z)} (d b) (hd b) ?_ ?_
    · rintro a ⟨i, hi⟩ c ⟨j, hj⟩ n hn hac
      let S := transportedShiftBy k E n
      let F := S.functor
      obtain ⟨g, hg⟩ := (witnessLineObject_nonzeroHom_iff k b b a (c + d b * n)).mpr ⟨rfl, hac⟩
      obtain ⟨s⟩ := H b c n
      have ei : L i ≅ witnessLineObject k b a := eqToIso (congrArg (fun x : Bool × ℤ =>
        witnessLineObject k x.1 x.2) hi)
      have ej : L j ≅ witnessLineObject k b c := eqToIso (congrArg (fun x : Bool × ℤ =>
        witnessLineObject k x.1 x.2) hj)
      let s' := F.mapIso ej ≪≫ s
      let g' : L i ⟶ F.obj (L j) := ei.hom ≫ g ≫ s'.inv
      have hg' : g' ≠ 0 := by
        intro hz
        apply hg
        apply (cancel_mono s'.inv).mp
        rw [Limits.zero_comp]
        apply (cancel_epi ei.hom).mp
        rw [Limits.comp_zero]
        exact hz
      let l : T ⟶ L i := e.hom ≫ biproduct.π L i
      let r : L j ⟶ T := biproduct.ι L j ≫ e.inv
      have hl : Epi l := inferInstanceAs (Epi (e.hom ≫ biproduct.π L i))
      have hr : Mono r := inferInstanceAs (Mono (biproduct.ι L j ≫ e.inv))
      have hr' : Mono (F.map r) := inferInstance
      have hz := regularImage_shift_hom_eq_zero R k E n hn (l ≫ g' ≫ F.map r)
      apply hg'
      apply (cancel_mono (F.map r)).mp
      rw [Limits.zero_comp]
      apply (cancel_epi l).mp
      rw [Limits.comp_zero]
      exact hz
    · intro y
      obtain ⟨n, f, hf⟩ := regularImage_shift_detects R k E _ (witnessLineObject_indecomposable k b y).1
      let S := transportedShiftBy k E n
      obtain ⟨i, hi⟩ := exists_nonzero_from_shifted_summand k L e S f hf
      obtain ⟨s⟩ := H (p i).1 (p i).2 n
      have hg : s.inv ≫ S.functor.map (biproduct.ι L i ≫ e.inv) ≫ f ≠ 0 := by
        intro hz
        apply hi
        apply (cancel_epi s.inv).mp
        rw [Limits.comp_zero]
        exact hz
      have hp := (witnessLineObject_nonzeroHom_iff k (p i).1 b ((p i).2 + d (p i).1 * n) y).mp ⟨_, hg⟩
      exact ⟨(p i).2, ⟨i, Prod.ext hp.1 rfl⟩, n, by simpa only [LineHom, hp.1] using hp.2⟩
  refine ⟨fun b z n => by simpa only [(hPair b).1] using H b z n, ?_⟩
  choose a ha using fun b => (hPair b).2
  exact ⟨a, ha⟩

/-- A basic-module decomposition yields a finite decomposition of the
regular image with distinct standard line labels. -/
theorem regularImage_decomposition_of_basic
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S) (E : (DerivedCategory (ModuleCat R)) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) :
    ∃ p : I → Bool × ℤ, Function.Injective p ∧
      Nonempty (regularImage R k E ≅ ⨁ (fun i => witnessLineObject k (p i).1 (p i).2)) := by
  classical
  let G := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0 ⋙ E.functor
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  have : E.functor.Additive := Functor.additive_of_preservesBinaryBiproducts E.functor
  have : G.Additive := inferInstanceAs
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0 ⋙ E.functor).Additive
  have h (i : I) := witnessIndecomposable_isLineObject k (G.obj (S i))
    (equivalence_preservesIndecomposable E _ (moduleStalk_indecomposable R (S i) (hS i) 0))
  choose b z h using h
  let p (i : I) := (b i, z i)
  let W (a : Bool × ℤ) := witnessLineObject k a.1 a.2
  let t (i : I) : G.obj (S i) ≅ W (p i) := (h i).some
  refine ⟨p, ?_, ⟨G.mapIso (e ≪≫ (biproduct.isoCoproduct S).symm) ≪≫
    G.mapBiproduct S ≪≫ biproduct.mapIso t⟩⟩
  intro i j hij
  by_contra hn
  let e' := G.preimageIso (t i ≪≫ eqToIso (congrArg W hij) ≪≫ (t j).symm)
  exact (hDistinct i j hn).false e'

/-- The regular image has exactly two adjacent summands in each block. -/
theorem regularImage_four_summands
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S) (E : (DerivedCategory (ModuleCat R)) ≌ (DerivedCategory (ModuleCat (OneArrow k × OneArrow k)))) :
    ∃ a : Bool → ℤ, Nonempty (regularImage R k E ≅ ⨁
      (fun q : Bool × Bool => witnessLineObject k q.1
        (if q.2 then a q.1 + 1 else a q.1))) := by
  classical
  obtain ⟨p, hp, ⟨t⟩⟩ := regularImage_decomposition_of_basic R k S hS hDistinct e E
  obtain ⟨_, a, ha⟩ := regularImage_support_of_decomposition R k p E t
  let pos (q : Bool × Bool) : ℤ := if q.2 then a q.1 + 1 else a q.1
  have hit (q : Bool × Bool) : ∃ i, p i = (q.1, pos q) := by
    change pos q ∈ {z : ℤ | ∃ i, p i = (q.1, z)}
    rw [ha]
    cases h : q.2 <;> simp [pos, h]
  choose f hf using hit
  have hfBij : Function.Bijective f := by
    constructor
    · intro q r h
      have labels := (hf q).symm.trans ((congrArg p h).trans (hf r))
      have h₁ : q.1 = r.1 := congrArg (fun x : Bool × ℤ => x.1) labels
      have h₂ : pos q = pos r := congrArg Prod.snd labels
      apply Prod.ext h₁
      cases hq : q.2 <;> cases hr : r.2 <;> simp_all [pos]
    · intro i
      have h : (p i).2 ∈ {z : ℤ | ∃ j, p j = ((p i).1, z)} := ⟨i, Prod.eta _⟩
      rw [ha] at h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact ⟨((p i).1, false), hp ((hf _).trans (Prod.ext rfl h.symm))⟩
      · exact ⟨((p i).1, true), hp ((hf _).trans (Prod.ext rfl h.symm))⟩
  let W (b : Bool × ℤ) := witnessLineObject k b.1 b.2
  let r := Equiv.ofBijective f hfBij
  exact ⟨a, ⟨t ≪≫ (biproduct.whiskerEquiv r
    (fun q => eqToIso (congrArg W (hf q)))).symm⟩⟩

end TransportedGenerator

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u v

section Components

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable {J : Type} [Fintype J] (X : J → C)

/-- With source as row index, categorical composition contracts the
target of one component with the source of the next. -/
theorem end_components_comp (f g : End (⨁ X)) (i j : J) :
    biproduct.components (f ≫ g) i j =
      ∑ l : J, biproduct.components f i l ≫ biproduct.components g l j := by
  classical
  calc
    _ = biproduct.ι X i ≫ f ≫ (𝟙 (⨁ X)) ≫ g ≫ biproduct.π X j := by
      simp [biproduct.components]
    _ = _ := by
      rw [← biproduct.total (f := X)]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, biproduct.components, Category.assoc]

end Components

/-- A fully faithful additive functor induces a ring isomorphism on
each endomorphism ring. -/
noncomputable def endRingEquivOfFullyFaithful
    {C D : Type u} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful) (X : C) :
    End X ≃+* End (F.obj X) :=
  { hF.mulEquivEnd X with map_add' := fun x y => F.map_add (f := x) (g := y) }

/-- Endomorphisms of the left regular module are right multiplications. -/
noncomputable def regularModuleEndRingEquiv (R : Type u) [Ring R] :
    Rᵐᵒᵖ ≃+* End (ModuleCat.of R R) := by
  let f : Rᵐᵒᵖ →+* Module.End R R :=
    { toFun := fun x => LinearMap.mulRight R x.unop
      map_one' := by apply LinearMap.ext; intro y; exact mul_one y
      map_zero' := by apply LinearMap.ext; intro y; exact mul_zero y
      map_add' := fun x y => by apply LinearMap.ext; intro z; exact mul_add z x.unop y.unop
      map_mul' := fun x y => by apply LinearMap.ext; intro z; exact mul_assoc z y.unop x.unop |>.symm }
  refine (RingEquiv.ofBijective f ⟨?_, ?_⟩).trans (ModuleCat.endRingEquiv (ModuleCat.of R R)).symm
  · intro x y h
    apply MulOpposite.unop_injective
    simpa [f] using congrArg (fun g : Module.End R R => g 1) h
  · intro g
    refine ⟨MulOpposite.op (g 1), ?_⟩
    apply LinearMap.ext
    intro x
    exact (g.map_smul x (1 : R)).symm.trans (by rw [smul_eq_mul, mul_one])

/-- An ordinary derived equivalence preserves the ring of endomorphisms
of the image of the regular stalk. -/
noncomputable def regularImageEndRingEquiv (R k : Type u) [Ring R] [Field k]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Rᵐᵒᵖ ≃+* End (regularImage R k E) := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  have : E.functor.Additive := Functor.additive_of_preservesBinaryBiproducts E.functor
  exact (regularModuleEndRingEquiv R).trans
    ((endRingEquivOfFullyFaithful S (.ofFullyFaithful S) _).trans
      (endRingEquivOfFullyFaithful E.functor (.ofFullyFaithful E.functor) _))

section SingleBlock

variable (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]

/-- Every diagonal component on the line is multiplication by a scalar. -/
theorem arrowLineObject_end_scalar (z : ℤ) (f : End (arrowLineObject k z)) :
    ∃ a : k, f = a • 𝟙 (arrowLineObject k z) := by
  let t := standardArrowLineIndex.symm z
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} (OneArrow k)) t.1
  have : S.Linear k := by
    dsimp [S]
    infer_instance
  change End (S.obj (standardArrowModule k t.2)) at f
  obtain ⟨a, ha⟩ := standardArrowModule_end_scalar k t.2 (S.preimage f)
  refine ⟨a, ?_⟩
  have h := congrArg (fun g : End (standardArrowModule k t.2) => S.map g) ha
  simp only [Functor.map_preimage, Algebra.algebraMap_eq_smul_one, End.one_def] at h
  change f = a • 𝟙 (S.obj (standardArrowModule k t.2))
  rw [h, S.map_smul a, S.map_id]

/-- Any nonzero successor component is a basis for its Hom space. -/
theorem arrowLineObject_successor_scalar (z : ℤ)
    {f : arrowLineObject k z ⟶ arrowLineObject k (z + 1)} (hf : f ≠ 0)
    (g : arrowLineObject k z ⟶ arrowLineObject k (z + 1)) :
    ∃ a : k, g = a • f := by
  obtain ⟨e, he⟩ := arrowLineObject_successor_factor k z f hf g
  obtain ⟨a, rfl⟩ := arrowLineObject_end_scalar k z e
  exact ⟨a, by simpa only [Linear.smul_comp, Category.id_comp] using he.symm⟩

end SingleBlock

section TriangularRing

variable {k : Type u} [Field k]
variable {C : Type v} [Category C] [Preadditive C] [Linear k C]
variable (X : Fin 2 → C) (f : X 1 ⟶ X 0)

private def triangularComponent (x : OneArrow k) (i j : Fin 2) : X i ⟶ X j := by
  refine Fin.cases ?_ (fun l => ?_) i
  · exact Fin.cases (x.val 0 0 • 𝟙 (X 0)) (fun _ => 0) j
  · rw [Fin.eq_zero l]
    refine Fin.cases (x.val 0 1 • f) (fun m => ?_) j
    rw [Fin.eq_zero m]
    exact x.val 1 1 • 𝟙 (X 1)

@[simp] private theorem triangularComponent_zero_zero (x : OneArrow k) :
    triangularComponent X f x 0 0 = x.val 0 0 • 𝟙 (X 0) := rfl

@[simp] private theorem triangularComponent_zero_one (x : OneArrow k) :
    triangularComponent X f x 0 1 = 0 := rfl

@[simp] private theorem triangularComponent_one_zero (x : OneArrow k) :
    triangularComponent X f x 1 0 = x.val 0 1 • f := rfl

@[simp] private theorem triangularComponent_one_one (x : OneArrow k) :
    triangularComponent X f x 1 1 = x.val 1 1 • 𝟙 (X 1) := rfl

private theorem triangularComponent_mul (x y : OneArrow k) (i j : Fin 2) :
    triangularComponent X f (x * y) i j =
      ∑ l : Fin 2, triangularComponent X f y i l ≫ triangularComponent X f x l j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero,
      Linear.smul_comp, Linear.comp_smul, smul_smul, add_smul, mul_comm, add_comm]

variable [HasFiniteBiproducts C]

private theorem components_ext (g h : End (⨁ X))
    (e : ∀ i j, biproduct.components g i j = biproduct.components h i j) : g = h :=
  biproduct.matrixEquiv.injective (funext fun i => funext (e i))

private noncomputable def triangularEndHom : OneArrow k →+* End (⨁ X) where
  toFun x := biproduct.matrix (triangularComponent X f x)
  map_one' := by
    classical
    apply components_ext X
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [biproduct.components, End.one_def]
  map_zero' := by
    apply components_ext X
    intro i j
    fin_cases i <;> fin_cases j <;> simp [biproduct.components]
  map_add' x y := by
    apply components_ext X
    intro i j
    have h : biproduct.components
        (biproduct.matrix (triangularComponent X f x) +
          biproduct.matrix (triangularComponent X f y)) i j =
        triangularComponent X f x i j + triangularComponent X f y i j := by
      simp [biproduct.components, Preadditive.comp_add, Preadditive.add_comp]
    rw [biproduct.matrix_components, h]
    fin_cases i <;> fin_cases j <;> simp [add_smul]
  map_mul' x y := by
    apply components_ext X
    intro i j
    rw [End.mul_def, end_components_comp, biproduct.matrix_components]
    simpa only [biproduct.matrix_components] using triangularComponent_mul X f x y i j

/-- A pair with scalar endomorphisms and a single directed Hom between
the members has the upper triangular matrix ring as its endomorphism ring. -/
noncomputable def triangularEndRingEquiv
    (hId : ∀ i, 𝟙 (X i) ≠ 0)
    (hDiag : ∀ i (g : End (X i)), ∃ a : k, g = a • 𝟙 (X i))
    (hf : f ≠ 0)
    (hForward : ∀ g : X 1 ⟶ X 0, ∃ a : k, g = a • f)
    (hBackward : ∀ g : X 0 ⟶ X 1, g = 0) :
    OneArrow k ≃+* End (⨁ X) := by
  classical
  refine RingEquiv.ofBijective (triangularEndHom X f) ⟨?_, ?_⟩
  · intro x y h
    have hc (i j : Fin 2) : triangularComponent X f x i j =
        triangularComponent X f y i j := by
      have h' := congrArg (fun g : End (⨁ X) => biproduct.components g i j) h
      change biproduct.components (biproduct.matrix (triangularComponent X f x)) i j =
        biproduct.components (biproduct.matrix (triangularComponent X f y)) i j at h'
      simpa only [biproduct.matrix_components] using h'
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact smul_left_injective k (hId 0) (hc 0 0)
    · exact smul_left_injective k hf (hc 1 0)
    · exact (oneArrow_lower_left_zero k x).trans (oneArrow_lower_left_zero k y).symm
    · exact smul_left_injective k (hId 1) (hc 1 1)
  · intro g
    obtain ⟨a, ha⟩ := hDiag 0 (biproduct.components g 0 0)
    obtain ⟨b, hb⟩ := hForward (biproduct.components g 1 0)
    obtain ⟨d, hd⟩ := hDiag 1 (biproduct.components g 1 1)
    let M : Matrix (Fin 2) (Fin 2) k := !![a, b; 0, d]
    have hM : M ∈ OneArrow k := Matrix.mem_blockTriangularSubalgebra.mpr (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [M])
    refine ⟨⟨M, hM⟩, components_ext X _ _ ?_⟩
    intro i j
    change biproduct.components (biproduct.matrix (triangularComponent X f ⟨M, hM⟩)) i j = _
    rw [biproduct.matrix_components]
    fin_cases i <;> fin_cases j <;> simp [M, ha, hb, hd, hBackward]

end TriangularRing

/-- The two adjacent positions on any one of the standard lines give
the same upper triangular endomorphism ring. -/
noncomputable def arrowLinePairEndRingEquiv (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))] (z : ℤ) :
    OneArrow k ≃+* End (⨁ (![arrowLineObject k (z + 1), arrowLineObject k z] :
      Fin 2 → DerivedCategory (ModuleCat.{u} (OneArrow k)))) := by
  let X : Fin 2 → DerivedCategory (ModuleCat.{u} (OneArrow k)) :=
    ![arrowLineObject k (z + 1), arrowLineObject k z]
  let e := (arrowLineObject_nonzeroHom_iff k z (z + 1)).mpr (Or.inr rfl)
  let f := e.choose
  have hf := e.choose_spec
  have ident (w : ℤ) : 𝟙 (arrowLineObject k w) ≠ 0 := by
    obtain ⟨g, hg⟩ := (arrowLineObject_nonzeroHom_iff k w w).mpr (Or.inl rfl)
    intro h
    exact hg (by rw [← Category.id_comp g, h, zero_comp])
  refine triangularEndRingEquiv X f ?_ ?_ hf
    (arrowLineObject_successor_scalar k z hf) ?_
  · intro i
    fin_cases i
    · exact ident (z + 1)
    · exact ident z
  · intro i g
    fin_cases i
    · exact arrowLineObject_end_scalar k (z + 1) g
    · exact arrowLineObject_end_scalar k z g
  · intro g
    by_contra hg
    have h := (arrowLineObject_nonzeroHom_iff k (z + 1) z).mp ⟨g, hg⟩
    omega

section TwoBlocks

open scoped ZeroObject

variable (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]


private noncomputable abbrev adjacentPair (z : ℤ) : Fin 2 → (DerivedCategory (ModuleCat (OneArrow k))) :=
  ![arrowLineObject k (z + 1), arrowLineObject k z]

private noncomputable abbrev fourLines (a : Bool → ℤ) (q : Bool × Bool) : (DerivedCategory (ModuleCat (OneArrow k))) × (DerivedCategory (ModuleCat (OneArrow k))) :=
  twoLineObject k q.1 (if q.2 then a q.1 + 1 else a q.1)

private noncomputable def fourLinesBicone (a : Bool → ℤ) : Bicone (fourLines k a) where
  pt := (⨁ adjacentPair k (a false), ⨁ adjacentPair k (a true))
  ι q := by
    rcases q with ⟨b, t⟩
    cases b <;> cases t
    · exact (biproduct.ι (adjacentPair k (a false)) 1, 0)
    · exact (biproduct.ι (adjacentPair k (a false)) 0, 0)
    · exact (0, biproduct.ι (adjacentPair k (a true)) 1)
    · exact (0, biproduct.ι (adjacentPair k (a true)) 0)
  π q := by
    rcases q with ⟨b, t⟩
    cases b <;> cases t
    · exact (biproduct.π _ 1, 0)
    · exact (biproduct.π _ 0, 0)
    · exact (0, biproduct.π _ 1)
    · exact (0, biproduct.π _ 0)
  ι_π i j := by
    rcases i with ⟨b, t⟩
    rcases j with ⟨b', t'⟩
    have hid (Y : (DerivedCategory (ModuleCat (OneArrow k)))) : (0 : (0 : (DerivedCategory (ModuleCat (OneArrow k)))) ⟶ Y) ≫ 0 = 𝟙 (0 : (DerivedCategory (ModuleCat (OneArrow k)))) :=
      (isZero_zero (DerivedCategory (ModuleCat (OneArrow k)))).eq_of_src _ _
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := h01.symm
    cases b <;> cases t <;> cases b' <;> cases t' <;>
      simp [fourLines, twoLineObject] <;>
      apply Prod.ext <;>
      dsimp <;>
      first
      | exact biproduct.ι_π_self _ _
      | exact biproduct.ι_π_ne _ h01
      | exact biproduct.ι_π_ne _ h10
      | exact zero_comp
      | exact comp_zero
      | exact hid _

private theorem adjacentPair_total (z : ℤ) :
    biproduct.π (adjacentPair k z) 0 ≫ biproduct.ι (adjacentPair k z) 0 +
      biproduct.π (adjacentPair k z) 1 ≫ biproduct.ι (adjacentPair k z) 1 =
        𝟙 (⨁ adjacentPair k z) := by
  simpa only [Fin.sum_univ_two] using biproduct.total (f := adjacentPair k z)

private theorem pairAdd_fst {X Y : (DerivedCategory (ModuleCat (OneArrow k))) × (DerivedCategory (ModuleCat (OneArrow k)))} (f g : X ⟶ Y) :
    (f + g).1 = f.1 + g.1 := rfl

private theorem pairAdd_snd {X Y : (DerivedCategory (ModuleCat (OneArrow k))) × (DerivedCategory (ModuleCat (OneArrow k)))} (f g : X ⟶ Y) :
    (f + g).2 = f.2 + g.2 := rfl

set_option maxHeartbeats 600000 in
/-- In the product category the four summands split into two adjacent
pairs, one in each factor. -/
private noncomputable def fourLinesIsBilimit (a : Bool → ℤ) :
    (fourLinesBicone k a).IsBilimit := by
  let b := fourLinesBicone k a
  have ht : ∑ q : Bool × Bool, b.π q ≫ b.ι q = 𝟙 b.pt := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    apply Prod.ext
    · rw [pairAdd_fst k, pairAdd_fst k, pairAdd_fst k]
      simp [b, fourLinesBicone]
      let A := adjacentPair k (a false)
      change (0 : (⨁ A) ⟶ (⨁ A)) + 0 +
        (biproduct.π A 0 ≫ biproduct.ι A 0 + biproduct.π A 1 ≫ biproduct.ι A 1) = 𝟙 (⨁ A)
      rw [zero_add, zero_add]
      exact adjacentPair_total k (a false)
    · rw [pairAdd_snd k, pairAdd_snd k, pairAdd_snd k]
      simp [b, fourLinesBicone]
      let A := adjacentPair k (a true)
      change (biproduct.π A 0 ≫ biproduct.ι A 0 + biproduct.π A 1 ≫ biproduct.ι A 1) +
        ((0 : (⨁ A) ⟶ (⨁ A)) + 0) = 𝟙 (⨁ A)
      rw [zero_add, add_zero]
      exact adjacentPair_total k (a true)
  exact isBilimitOfTotal b ht

end TwoBlocks

/-- Conjugation by an object isomorphism preserves ring operations. -/
noncomputable def endRingEquivOfIso {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : C} (i : X ≅ Y) : End X ≃+* End Y where
  toFun f := i.inv ≫ f ≫ i.hom
  invFun g := i.hom ≫ g ≫ i.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by
    change i.inv ≫ (f + g) ≫ i.hom = (i.inv ≫ f ≫ i.hom) + (i.inv ≫ g ≫ i.hom)
    rw [Preadditive.add_comp, Preadditive.comp_add]
  map_mul' f g := by simp [End.mul_def, Category.assoc]

/-- The two-block witness recovers the ring underlying the regular
module, with the opposite multiplication of left-module endomorphisms. -/
theorem basicRing_op_eq_two_triangular (R k : Type u) [Ring R] [Field k]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S)
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Nonempty (Rᵐᵒᵖ ≃+* (OneArrow k × OneArrow k)) := by
  obtain ⟨a, ⟨h⟩⟩ := regularImage_four_summands R k S hS hDistinct e E
  let F := (productModuleDerivedEquivalence (OneArrow k)).functor
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  let X := (⨁ adjacentPair k (a false), ⨁ adjacentPair k (a true))
  let t : regularImage R k E ≅ F.obj X :=
    h ≪≫ (biproduct.uniqueUpToIso _ (isBilimitOfPreserves F (fourLinesIsBilimit k a))).symm
  let p : End X ≃+* End X.1 × End X.2 :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(regularImageEndRingEquiv R k E).trans ((endRingEquivOfIso t).trans
    ((endRingEquivOfFullyFaithful F (.ofFullyFaithful F) X).symm.trans (p.trans
      (RingEquiv.prodCongr (arrowLinePairEndRingEquiv k (a false)).symm
        (arrowLinePairEndRingEquiv k (a true)).symm))))⟩

private def reflectTriangle (k : Type u) [Field k] (x : OneArrow k) : OneArrow k := by
  let M : Matrix (Fin 2) (Fin 2) k := !![x.val 1 1, x.val 0 1; 0, x.val 0 0]
  refine ⟨M, Matrix.mem_blockTriangularSubalgebra.mpr ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [M]

private theorem reflectTriangle_involutive (k : Type u) [Field k] (x : OneArrow k) :
    reflectTriangle k (reflectTriangle k x) = x := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact (oneArrow_lower_left_zero k x).symm
  · rfl

/-- Transposing across the antidiagonal identifies the opposite of the
upper triangular ring with the original upper triangular ring. -/
def oneArrowOpRingEquiv (k : Type u) [Field k] : (OneArrow k)ᵐᵒᵖ ≃+* OneArrow k where
  toFun x := reflectTriangle k x.unop
  invFun x := MulOpposite.op (reflectTriangle k x)
  left_inv x := MulOpposite.unop_injective (reflectTriangle_involutive k x.unop)
  right_inv := reflectTriangle_involutive k
  map_add' x y := by
    change reflectTriangle k (x.unop + y.unop) = reflectTriangle k x.unop + reflectTriangle k y.unop
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (add_zero (0 : k)).symm
    · rfl
  map_mul' x y := by
    change reflectTriangle k (y.unop * x.unop) = reflectTriangle k x.unop * reflectTriangle k y.unop
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflectTriangle, Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero,
        mul_comm, add_comm]

/-- The product of two triangular rings is itself isomorphic to its opposite. -/
def twoArrowOpRingEquiv (k : Type u) [Field k] :
    (OneArrow k × OneArrow k)ᵐᵒᵖ ≃+* (OneArrow k × OneArrow k) := by
  let e : (OneArrow k × OneArrow k)ᵐᵒᵖ ≃+* ((OneArrow k)ᵐᵒᵖ × (OneArrow k)ᵐᵒᵖ) :=
    { toFun := fun x => (MulOpposite.op x.unop.1, MulOpposite.op x.unop.2)
      invFun := fun x => MulOpposite.op (x.1.unop, x.2.unop)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact e.trans (RingEquiv.prodCongr (oneArrowOpRingEquiv k) (oneArrowOpRingEquiv k))

/-- The ordinary derived equivalence and basic-module hypothesis
determine the underlying ring of the witness. -/
theorem basicRing_eq_two_triangular (R k : Type u) [Ring R] [Field k]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S)
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Nonempty (R ≃+* (OneArrow k × OneArrow k)) := by
  obtain ⟨r⟩ := basicRing_op_eq_two_triangular R k S hS hDistinct e E
  exact ⟨(RingEquiv.opOp R).trans ((RingEquiv.op r).trans (twoArrowOpRingEquiv k))⟩

end MO314570

namespace MO314570

universe u

variable (k : Type u) [Field k]

/-- Commutation with the first diagonal unit and the arrow forces a
triangular matrix to be scalar. -/
theorem oneArrow_eq_scalar_of_commutes (x : OneArrow k)
    (h : ∀ y : OneArrow k, x * y = y * x) :
    x = algebraMap k (OneArrow k) (x.val 0 0) := by
  have hadd := congrArg (fun y : OneArrow k => y.val 0 1) (h (oneArrowUnit k 0 0 (by decide)))
  have hdiag := congrArg (fun y : OneArrow k => y.val 0 1) (h (oneArrowUnit k 0 1 (by decide)))
  simp [oneArrowUnit, Matrix.mul_apply, Fin.sum_univ_two] at hadd hdiag
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.algebraMap_eq_smul_one, ← hadd, hdiag, oneArrow_lower_left_zero]

/-- A field automorphism acts coefficientwise on the triangular ring. -/
def oneArrowCoefficients (f : k ≃+* k) : OneArrow k ≃+* OneArrow k where
  toFun x := ⟨x.val.map f, Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
    change f (x.val i j) = 0
    rw [Matrix.mem_blockTriangularSubalgebra.mp x.property h, map_zero]⟩
  invFun x := ⟨x.val.map f.symm, Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
    change f.symm (x.val i j) = 0
    rw [Matrix.mem_blockTriangularSubalgebra.mp x.property h, map_zero]⟩
  left_inv x := by
    apply Subtype.ext
    ext i j
    exact f.symm_apply_apply (x.val i j)
  right_inv x := by
    apply Subtype.ext
    ext i j
    exact f.apply_symm_apply (x.val i j)
  map_add' x y := by
    apply Subtype.ext
    ext i j
    exact map_add f (x.val i j) (y.val i j)
  map_mul' x y := by
    apply Subtype.ext
    ext i j
    change f ((x.val * y.val) i j) = (x.val.map f * y.val.map f) i j
    simp [Matrix.mul_apply, Matrix.map_apply]

theorem oneArrowCoefficients_scalar (f : k ≃+* k) (a : k) :
    oneArrowCoefficients k f (algebraMap k (OneArrow k) a) =
      algebraMap k (OneArrow k) (f a) := by
  apply Subtype.ext
  ext i j
  simp [oneArrowCoefficients, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  split <;> simp_all

/-- The first diagonal entry is a ring homomorphism on upper triangular
matrices. -/
def oneArrowFirstDiagonal : OneArrow k →+* k where
  toFun x := x.val 0 0
  map_one' := by simp
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    change (x.val * y.val) 0 0 = x.val 0 0 * y.val 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero]

/-- Every field embedding of an algebraic closure of a prime field into
itself is onto. -/
theorem primeClosureEnd_bijective (p : ℕ) [Algebra (ZMod p) k]
    [Algebra.IsIntegral (ZMod p) k] [IsAlgClosed k] (f : k →+* k) :
    Function.Bijective f := by
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  apply RingHom.IsIntegral.tower_top (algebraMap (ZMod p) k)
  rw [RingHom.ext_zmod (f.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)]
  exact Algebra.IsIntegral.isIntegral

/-- A ring isomorphism to the product can be corrected independently
on each block to respect the coefficient field. -/
noncomputable def twoArrowAlgEquivOfRingEquiv (p : ℕ) [Algebra (ZMod p) k]
    [Algebra.IsIntegral (ZMod p) k] [IsAlgClosed k]
    (R : Type u) [Ring R] [Algebra k R]
    (r : R ≃+* (OneArrow k × OneArrow k)) :
    R ≃ₐ[k] (OneArrow k × OneArrow k) := by
  let A := OneArrow k
  let scalar : k →+* A × A := r.toRingHom.comp (algebraMap k R)
  let f₁ := (oneArrowFirstDiagonal k).comp ((RingHom.fst A A).comp scalar)
  let f₂ := (oneArrowFirstDiagonal k).comp ((RingHom.snd A A).comp scalar)
  have comm (a : k) (y : A × A) : scalar a * y = y * scalar a := by
    obtain ⟨x, rfl⟩ := r.surjective y
    change r (algebraMap k R a) * r x = r x * r (algebraMap k R a)
    rw [← map_mul, ← map_mul, Algebra.commutes]
  have h₁ (a : k) : (scalar a).1 = algebraMap k A (f₁ a) :=
    oneArrow_eq_scalar_of_commutes k _ fun y => congrArg Prod.fst (comm a (y, 0))
  have h₂ (a : k) : (scalar a).2 = algebraMap k A (f₂ a) :=
    oneArrow_eq_scalar_of_commutes k _ fun y => congrArg Prod.snd (comm a (0, y))
  let e₁ := RingEquiv.ofBijective f₁ (primeClosureEnd_bijective k p f₁)
  let e₂ := RingEquiv.ofBijective f₂ (primeClosureEnd_bijective k p f₂)
  let e := RingEquiv.prodCongr (oneArrowCoefficients k e₁.symm) (oneArrowCoefficients k e₂.symm)
  refine { r.trans e with commutes' := fun a => ?_ }
  apply Prod.ext
  · change oneArrowCoefficients k e₁.symm (scalar a).1 = algebraMap k A a
    rw [h₁, oneArrowCoefficients_scalar]
    exact congrArg (algebraMap k A) (e₁.symm_apply_apply a)
  · change oneArrowCoefficients k e₂.symm (scalar a).2 = algebraMap k A a
    rw [h₂, oneArrowCoefficients_scalar]
    exact congrArg (algebraMap k A) (e₂.symm_apply_apply a)

open CategoryTheory CategoryTheory.Limits in
/-- Over an algebraically closed field integral over its prime field,
the derived equivalence determines the basic algebra itself. -/
theorem basicAlgebra_eq_two_triangular (p : ℕ) [Algebra (ZMod p) k]
    [Algebra.IsIntegral (ZMod p) k] [IsAlgClosed k]
    (R : Type u) [Ring R] [Algebra k R]
    [HasDerivedCategory (ModuleCat.{u} R)]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S)
    (E : DerivedCategory (ModuleCat.{u} R) ≌
      DerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))) :
    Nonempty (R ≃ₐ[k] (OneArrow k × OneArrow k)) := by
  obtain ⟨r⟩ := basicRing_eq_two_triangular R k S hS hDistinct e E
  exact ⟨twoArrowAlgEquivOfRingEquiv k p R r⟩

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra ZeroObject

universe u

/-- The prime field lifted to the universe of the witness. -/
abbrev WitnessPrime := ULift.{u} (ZMod 2)

/-- The coefficient field of the two-block witness. -/
abbrev WitnessField := AlgebraicClosure WitnessPrime.{u}

instance : Algebra.IsIntegral (ZMod 2) WitnessField.{u} := by
  have : Module.Finite (ZMod 2) WitnessPrime.{u} :=
    Module.Finite.of_surjective (Algebra.linearMap (ZMod 2) WitnessPrime.{u})
      fun x => ⟨x.down, rfl⟩
  have := Algebra.IsIntegral.of_finite (ZMod 2) WitnessPrime.{u}
  exact Algebra.IsIntegral.trans (A := WitnessPrime.{u}) (B := WitnessField.{u})

abbrev WitnessAlgebra := OneArrow WitnessField.{u} × OneArrow WitnessField.{u}

variable (k : Type u) [Field k]

/-- Restricting scalars on the module of an arrow recovers the original
coefficient vector space of its two coordinates. -/
def arrowModuleCoefficientEquiv {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) :
    (arrowModule f : Type u) ≃ₗ[k] W × V :=
  { Equiv.refl (W × V) with
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => arrowAction_scalar f a x }

theorem arrowTargetSimple_isSimple : Simple (arrowTargetSimple k) := by
  apply simple_of_finrank_eq_one (k := k)
  rw [(arrowModuleCoefficientEquiv k (0 : PUnit.{u+1} →ₗ[k] k)).finrank_eq,
    Module.finrank_prod, Module.finrank_self, Module.finrank_eq_zero_of_subsingleton, add_zero]

theorem arrowSourceSimple_isSimple : Simple (arrowSourceSimple k) := by
  apply simple_of_finrank_eq_one (k := k)
  rw [(arrowModuleCoefficientEquiv k (0 : k →ₗ[k] PUnit.{u+1})).finrank_eq,
    Module.finrank_prod, Module.finrank_eq_zero_of_subsingleton, Module.finrank_self, zero_add]

theorem arrowIdentity_not_simple : ¬Simple (arrowIdentity k) := by
  intro h
  have : Mono (targetToIdentity k) := (arrowSimpleSequence_shortExact k).mono_f
  have hIso : IsIso (targetToIdentity k) :=
    isIso_of_mono_of_nonzero (targetToIdentity_ne_zero k)
  exact identityToSource_ne_zero k ((cancel_epi (targetToIdentity k)).mp (by
    simp [targetToSource_eq_zero]))

/-- The arrow algebra has precisely the two vertex simples. -/
theorem oneArrow_simple_classification (M : ModuleCat.{u} (OneArrow k)) [Simple M] :
    Nonempty (M ≅ arrowTargetSimple k) ∨ Nonempty (M ≅ arrowSourceSimple k) := by
  obtain ⟨i, T, ⟨e⟩⟩ := standardArrowModule_exists_summand k M (Simple.not_isZero M)
  let f : standardArrowModule k i ⟶ M := biprod.inl ≫ e.inv
  have hf : f ≠ 0 := by
    intro hz
    apply standardArrowModule_not_isZero k i
    apply (IsZero.iff_id_eq_zero _).mpr
    have := congrArg (fun g : standardArrowModule k i ⟶ M => g ≫ e.hom ≫ biprod.fst) hz
    simpa [f] using this
  have : IsIso f := isIso_of_mono_of_nonzero hf
  let t := (asIso f).symm
  fin_cases i
  · exact Or.inl ⟨t⟩
  · exact (arrowIdentity_not_simple k ((Simple.iff_of_iso t).mp inferInstance)).elim
  · exact Or.inr ⟨t⟩

section SimplePairs

variable {C D : Type u} [Category C] [Category D] [Preadditive C] [Preadditive D]

private theorem pair_mono_iff {X Y : C × D} (f : X ⟶ Y) :
    Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  constructor
  · intro hm
    constructor
    · constructor
      intro Z g h e
      have t := (cancel_mono f).mp (show
        ((g, 0) : (Z, X.2) ⟶ X) ≫ f = ((h, 0) : (Z, X.2) ⟶ X) ≫ f from Prod.ext e rfl)
      exact congrArg Prod.fst t
    · constructor
      intro Z g h e
      have t := (cancel_mono f).mp (show
        ((0, g) : (X.1, Z) ⟶ X) ≫ f = ((0, h) : (X.1, Z) ⟶ X) ≫ f from Prod.ext rfl e)
      exact congrArg Prod.snd t
  · rintro ⟨h₁, h₂⟩
    constructor
    intro Z g h e
    exact Prod.ext ((cancel_mono f.1).mp (congrArg Prod.fst e))
      ((cancel_mono f.2).mp (congrArg Prod.snd e))

private theorem zero_target_of_mono {X Y : C} (h : IsZero Y) (f : X ⟶ Y) [Mono f] :
    IsZero X := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono f).mp
  rw [Category.id_comp, zero_comp]
  exact h.eq_of_tgt _ _

private theorem simple_pair_zero_right (X : C) [Simple X] (Y : D) (hY : IsZero Y) :
    Simple ((X, Y) : C × D) := by
  constructor
  rintro ⟨U, V⟩ f hm
  obtain ⟨h₁, h₂⟩ := (pair_mono_iff f).mp hm
  have hV := zero_target_of_mono hY f.2
  have h₂' : IsIso f.2 := hV.isIso hY _
  rw [isIso_prod_iff, and_iff_left h₂', Simple.mono_isIso_iff_nonzero]
  constructor
  · exact fun h e => h (congrArg Prod.fst e)
  · exact fun h e => h (Prod.ext e (hY.eq_of_tgt _ _))

private theorem simple_pair_zero_left (X : C) (hX : IsZero X) (Y : D) [Simple Y] :
    Simple ((X, Y) : C × D) := by
  constructor
  rintro ⟨U, V⟩ f hm
  obtain ⟨h₁, h₂⟩ := (pair_mono_iff f).mp hm
  have hU := zero_target_of_mono hX f.1
  have h₁' : IsIso f.1 := hU.isIso hX _
  rw [isIso_prod_iff, and_iff_right h₁', Simple.mono_isIso_iff_nonzero]
  constructor
  · exact fun h e => h (congrArg Prod.snd e)
  · exact fun h e => h (Prod.ext (hX.eq_of_tgt _ _) e)

variable [HasZeroObject C] [HasZeroObject D]

private theorem simple_pair_cases (X : C) (Y : D) [Simple ((X, Y) : C × D)] :
    (Simple X ∧ IsZero Y) ∨ (IsZero X ∧ Simple Y) := by
  let l : ((X, (0 : D)) : C × D) ⟶ (X, Y) := (𝟙 X, 0)
  let r : (((0 : C), Y) : C × D) ⟶ (X, Y) := (0, 𝟙 Y)
  have hMono0 {E : Type u} [Category E] [HasZeroMorphisms E] {A B : E}
      (h : IsZero A) (f : A ⟶ B) : Mono f := ⟨fun _ _ _ => h.eq_of_tgt _ _⟩
  have : Mono l := (pair_mono_iff l).mpr ⟨inferInstanceAs (Mono (𝟙 X)), hMono0 (isZero_zero D) _⟩
  have : Mono r := (pair_mono_iff r).mpr ⟨hMono0 (isZero_zero C) _, inferInstanceAs (Mono (𝟙 Y))⟩
  by_cases hx : IsZero X
  · have hy : ¬IsZero Y := fun hz =>
      Simple.not_isZero ((X, Y) : C × D) ((productIsZero_iff _).mpr ⟨hx, hz⟩)
    have hs : IsIso r := isIso_of_mono_of_nonzero (fun e =>
      hy ((IsZero.iff_id_eq_zero _).mpr (congrArg Prod.snd e)))
    have : Simple (((0 : C), Y) : C × D) := Simple.of_iso (asIso r)
    refine Or.inr ⟨hx, ⟨fun {Z} g hm => ?_⟩⟩
    let f : (((0 : C), Z) : C × D) ⟶ (0, Y) := (𝟙 (0 : C), g)
    have : Mono f := (pair_mono_iff f).mpr ⟨inferInstanceAs (Mono (𝟙 (0 : C))), hm⟩
    have h := Simple.mono_isIso_iff_nonzero f
    rw [isIso_prod_iff, and_iff_right (inferInstanceAs (IsIso (𝟙 (0 : C))))] at h
    exact h.trans ⟨fun hn e => hn (Prod.ext ((isZero_zero C).eq_of_src _ _) e),
      fun hn e => hn (congrArg Prod.snd e)⟩
  · have hs : IsIso l := isIso_of_mono_of_nonzero (fun e =>
      hx ((IsZero.iff_id_eq_zero _).mpr (congrArg Prod.fst e)))
    have hy : IsZero Y := (isZero_zero D).of_iso
      ((CategoryTheory.Prod.snd C D).mapIso (asIso l)).symm
    have : Simple ((X, (0 : D)) : C × D) := Simple.of_iso (asIso l)
    refine Or.inl ⟨⟨fun {Z} g hm => ?_⟩, hy⟩
    let f : ((Z, (0 : D)) : C × D) ⟶ (X, 0) := (g, 𝟙 (0 : D))
    have : Mono f := (pair_mono_iff f).mpr ⟨hm, inferInstanceAs (Mono (𝟙 (0 : D)))⟩
    have h := Simple.mono_isIso_iff_nonzero f
    rw [isIso_prod_iff, and_iff_left (inferInstanceAs (IsIso (𝟙 (0 : D))))] at h
    exact h.trans ⟨fun hn e => hn (Prod.ext e ((isZero_zero D).eq_of_src _ _)),
      fun hn e => hn (congrArg Prod.fst e)⟩

end SimplePairs

private abbrev ArrowModules (k : Type u) [Field k] := ModuleCat.{u} (OneArrow k)


/-- The two vertex simples of one triangular block. -/
abbrev arrowVertex (s : Bool) : (ArrowModules k) :=
  if s then arrowSourceSimple k else arrowTargetSimple k

theorem arrowVertex_simple (s : Bool) : Simple (arrowVertex k s) := by
  cases s
  · exact arrowTargetSimple_isSimple k
  · exact arrowSourceSimple_isSimple k

theorem arrowVertex_eq_of_iso {s t : Bool} (e : arrowVertex k s ≅ arrowVertex k t) : s = t := by
  cases s <;> cases t
  · rfl
  · change arrowTargetSimple k ≅ arrowSourceSimple k at e
    have h : 𝟙 (arrowTargetSimple k) = 0 := by
      rw [← e.hom_inv_id, targetToSource_eq_zero k e.hom, zero_comp]
    exact (standardArrowModule_not_isZero k 0 ((IsZero.iff_id_eq_zero _).mpr h)).elim
  · change arrowSourceSimple k ≅ arrowTargetSimple k at e
    have h : 𝟙 (arrowSourceSimple k) = 0 := by
      rw [← e.hom_inv_id, sourceToTarget_eq_zero k e.hom, zero_comp]
    exact (standardArrowModule_not_isZero k 2 ((IsZero.iff_id_eq_zero _).mpr h)).elim
  · rfl

private noncomputable abbrev supportedPair (X : (ArrowModules k)) (b : Bool) : (ArrowModules k) × (ArrowModules k) :=
  if b then (0, X) else (X, 0)

private theorem supportedPair_iso {X Y : (ArrowModules k)} {b c : Bool} (h : ¬IsZero X)
    (i : supportedPair k X b ≅ supportedPair k Y c) :
    b = c ∧ Nonempty (X ≅ Y) := by
  let l := (CategoryTheory.Prod.fst (ArrowModules k) (ArrowModules k)).mapIso i
  let m := (CategoryTheory.Prod.snd (ArrowModules k) (ArrowModules k)).mapIso i
  cases b <;> cases c
  · exact ⟨rfl, ⟨l⟩⟩
  · exact (h ((isZero_zero (ArrowModules k)).of_iso l)).elim
  · exact (h ((isZero_zero (ArrowModules k)).of_iso m)).elim
  · exact ⟨rfl, ⟨m⟩⟩

noncomputable abbrev pairVertex (q : Bool × Bool) : (ArrowModules k) × (ArrowModules k) :=
  supportedPair k (arrowVertex k q.2) q.1

/-- The four vertex modules of the two-block witness. -/
noncomputable def witnessVertex (q : Bool × Bool) : ModuleCat.{u} (OneArrow k × OneArrow k) :=
  (productModuleEquivalence (OneArrow k)).functor.obj (pairVertex k q)

theorem witnessVertex_simple (q : Bool × Bool) : Simple (witnessVertex k q) := by
  obtain ⟨b, s⟩ := q
  have : Simple (arrowVertex k s) := arrowVertex_simple k s
  apply (simple_obj_iff (productModuleEquivalence (OneArrow k)).functor _).mpr
  cases b
  · exact simple_pair_zero_right _ _ (isZero_zero (ArrowModules k))
  · exact simple_pair_zero_left _ (isZero_zero (ArrowModules k)) _

theorem witnessVertex_eq_of_iso {q r : Bool × Bool}
    (e : witnessVertex k q ≅ witnessVertex k r) : q = r := by
  let F := (productModuleEquivalence (OneArrow k)).functor
  let i : pairVertex k q ≅ pairVertex k r := F.preimageIso e
  have h (s : Bool) : ¬IsZero (arrowVertex k s) := by
    have := arrowVertex_simple k s
    exact Simple.not_isZero _
  obtain ⟨hb, ⟨t⟩⟩ := supportedPair_iso k (h q.2) i
  exact Prod.ext hb (arrowVertex_eq_of_iso k t)

/-- Every simple module of the product is one of its four vertex modules. -/
theorem witnessVertex_exhaustive (M : ModuleCat.{u} (OneArrow k × OneArrow k)) [Simple M] :
    ∃ q, Nonempty (M ≅ witnessVertex k q) := by
  let e := productModuleEquivalence.{u,u} (OneArrow k)
  let X := e.inverse.obj M
  have : Simple ((X.1, X.2) : (ArrowModules k) × (ArrowModules k)) := simple_obj e.inverse M
  have classify (Y : (ArrowModules k)) [Simple Y] : ∃ s, Nonempty (Y ≅ arrowVertex k s) := by
    rcases oneArrow_simple_classification k Y with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  rcases simple_pair_cases X.1 X.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨s, ⟨t⟩⟩ := classify X.1
    exact ⟨(false, s), ⟨(e.counitIso.app M).symm ≪≫
      e.functor.mapIso (pairIso t (h₂.isoZero))⟩⟩
  · obtain ⟨s, ⟨t⟩⟩ := classify X.2
    exact ⟨(true, s), ⟨(e.counitIso.app M).symm ≪≫
      e.functor.mapIso (pairIso (h₁.isoZero) t)⟩⟩

/-- The two columns of the regular module are the target simple and
the identity arrow. -/
noncomputable def oneArrowRegularColumns :
    ModuleCat.of (OneArrow k) (OneArrow k) ≅ arrowTargetSimple k ⊞ arrowIdentity k := by
  let R := OneArrow k
  let T := arrowTargetSimple k
  let I := arrowIdentity k
  let cols (x : R) : T × I :=
    ((x.val 0 0, PUnit.unit), (x.val 0 1, x.val 1 1))
  let mat (y : T × I) : R := by
    let M : Matrix (Fin 2) (Fin 2) k := !![y.1.1, y.2.1; 0, y.2.2]
    refine ⟨M, Matrix.mem_blockTriangularSubalgebra.mpr ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [M]
  let e : R ≃ₗ[R] T × I :=
    { toFun := cols
      invFun := mat
      left_inv := fun x => by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · exact (oneArrow_lower_left_zero k x).symm
        · rfl
      right_inv := fun y => by
        apply Prod.ext
        · exact Prod.ext rfl (Subsingleton.elim _ _)
        · rfl
      map_add' := fun x y => by
        apply Prod.ext
        · exact Prod.ext rfl (Subsingleton.elim _ _)
        · rfl
      map_smul' := fun x y => by
        apply Prod.ext
        · apply Prod.ext
          · change (x.val * y.val) 0 0 = (arrowAction _ x (cols y).1).1
            simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero, arrowAction, cols]
          · exact Subsingleton.elim _ _
        · apply Prod.ext
          · change (x.val * y.val) 0 1 = (arrowAction _ x (cols y).2).1
            simp [Matrix.mul_apply, Fin.sum_univ_two, arrowAction, cols]
          · change (x.val * y.val) 1 1 = (arrowAction _ x (cols y).2).2
            simp [Matrix.mul_apply, Fin.sum_univ_two, oneArrow_lower_left_zero, arrowAction, cols] }
  exact e.toModuleIso ≪≫ (ModuleCat.biprodIsoProd T I).symm

private noncomputable def boolBiprodIso {C : Type u} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] (X : Bool → C) : X false ⊞ X true ≅ ⨁ X := by
  let e : Bool ≃ WalkingPair :=
    { toFun := fun b => if b then .right else .left
      invFun := fun j => WalkingPair.casesOn j false true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun j => by cases j <;> rfl }
  let B := BinaryBiproduct.bicone (X false) (X true)
  let h := B.toBiconeIsBilimit.symm (BinaryBiproduct.isBilimit (X false) (X true))
  have t (b : Bool) : pairFunction (X false) (X true) (e b) ≅ X b := by
    cases b <;> exact Iso.refl _
  exact biproduct.uniqueUpToIso _ h ≪≫ (biproduct.whiskerEquiv e t).symm

private abbrev projectiveIndex (s : Bool) : Fin 3 := if s then 1 else 0

private abbrev arrowColumn (s : Bool) : (ArrowModules k) := standardArrowModule k (projectiveIndex s)

private theorem arrowColumn_not_zero (s : Bool) : ¬IsZero (arrowColumn k s) :=
  standardArrowModule_not_isZero k (projectiveIndex s)

private noncomputable abbrev columnPair (q : Bool × Bool) : (ArrowModules k) × (ArrowModules k) :=
  supportedPair k (arrowColumn k q.1) q.2

/-- The four columns of the regular module of the product. -/
noncomputable def witnessColumn (q : Bool × Bool) : ModuleCat.{u} (OneArrow k × OneArrow k) :=
  (productModuleEquivalence (OneArrow k)).functor.obj (columnPair k q)

theorem witnessColumn_indec (q : Bool × Bool) : Indecomposable (witnessColumn k q) := by
  obtain ⟨s, b⟩ := q
  let F := productModuleEquivalence.{u,u} (OneArrow k)
  apply equivalence_preservesIndecomposable F
  have h : Indecomposable (arrowColumn k s) :=
    indecomposable_of_fieldEnd (standardArrowModule_endRingEquiv k (projectiveIndex s))
  cases b
  · exact (productIndecomposable_iff _ _).mpr (Or.inl ⟨h, isZero_zero (ArrowModules k)⟩)
  · exact (productIndecomposable_iff _ _).mpr (Or.inr ⟨isZero_zero (ArrowModules k), h⟩)

theorem witnessColumn_eq_of_iso {q r : Bool × Bool}
    (e : witnessColumn k q ≅ witnessColumn k r) : q = r := by
  let F := (productModuleEquivalence (OneArrow k)).functor
  let i : columnPair k q ≅ columnPair k r := F.preimageIso e
  obtain ⟨hb, ⟨t⟩⟩ := supportedPair_iso k (arrowColumn_not_zero k q.1) i
  have h := standardArrowModule_eq_of_iso k (projectiveIndex q.1) (projectiveIndex r.1) t
  have hi : Function.Injective projectiveIndex := by
    intro a b hab
    cases a <;> cases b <;> simp_all [projectiveIndex]
  exact Prod.ext (hi h) hb

noncomputable def witnessRegularColumns :
    ModuleCat.of (OneArrow k × OneArrow k) (OneArrow k × OneArrow k) ≅ ∐ witnessColumn k := by
  let R := OneArrow k
  let M := ModuleCat.of R R
  let F := (productModuleEquivalence.{u,u} R).functor
  have : F.Additive := combineModulesFunctor_additive R
  have : HasFiniteProducts ((ArrowModules k) × (ArrowModules k)) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F⟩
  have : HasFiniteBiproducts ((ArrowModules k) × (ArrowModules k)) := HasFiniteBiproducts.of_hasFiniteProducts
  let B (s b : Bool) : (ArrowModules k) × (ArrowModules k) := columnPair k (s, b)
  let e (s : Bool) : ((arrowColumn k s, arrowColumn k s) : (ArrowModules k) × (ArrowModules k)) ≅ ⨁ B s :=
    pairIso (isoBiprodZero (isZero_zero (ArrowModules k))) (isoZeroBiprod (isZero_zero (ArrowModules k))) ≪≫
      productBiprodIso (B s false) (B s true) ≪≫ boolBiprodIso (B s)
  let A (s : Bool) : (ArrowModules k) × (ArrowModules k) := (arrowColumn k s, arrowColumn k s)
  let f : ((M, M) : (ArrowModules k) × (ArrowModules k)) ≅ ⨁ columnPair k :=
    pairIso (oneArrowRegularColumns k) (oneArrowRegularColumns k) ≪≫
      productBiprodIso (A false) (A true) ≪≫ boolBiprodIso A ≪≫
      biproduct.mapIso e ≪≫ biproductBiproductIso (fun _ : Bool => Bool) B ≪≫
      biproduct.whiskerEquiv
        (f := fun p : Σ _ : Bool, Bool => B p.1 p.2) (g := columnPair k)
        (Equiv.sigmaEquivProd Bool Bool) (fun _ => Iso.refl _)
  let h : ModuleCat.of (R × R) (R × R) ≅ F.obj (M, M) :=
    (show (R × R) ≃ₗ[R × R] (F.obj (M, M)) from
      { Equiv.refl (R × R) with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).toModuleIso
  exact h ≪≫ F.mapIso f ≪≫ F.mapBiproduct (columnPair k) ≪≫ biproduct.isoCoproduct _

end MO314570

namespace MO314570

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject ModuleCat.Algebra

universe u v

section Coordinate

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- Include one coordinate of a product, with zero in the other coordinate. -/
noncomputable def coordinateInclusion (b : Bool) : C ⥤ C × C :=
  if b then
    { obj := fun X => (0, X)
      map := fun f => (0, f)
      map_id := fun _ => Prod.ext ((isZero_zero C).eq_of_src _ _) rfl
      map_comp := fun _ _ => Prod.ext zero_comp.symm rfl }
  else
    { obj := fun X => (X, 0)
      map := fun f => (f, 0)
      map_id := fun _ => Prod.ext rfl ((isZero_zero C).eq_of_src _ _)
      map_comp := fun _ _ => Prod.ext rfl zero_comp.symm }

noncomputable def coordinateProjection (b : Bool) : C × C ⥤ C :=
  if b then CategoryTheory.Prod.snd C C else CategoryTheory.Prod.fst C C

instance coordinateInclusion_additive (b : Bool) : (coordinateInclusion C b).Additive where
  map_add := by
    intro X Y f g
    cases b
    · apply Prod.ext
      · rfl
      · change (0 : (0 : C) ⟶ 0) = 0 + 0
        rw [zero_add]
    · apply Prod.ext
      · change (0 : (0 : C) ⟶ 0) = 0 + 0
        rw [zero_add]
      · rfl

/-- Inclusion is left adjoint to projection because the other coordinate
has a unique morphism out of zero. -/
noncomputable def coordinateInclusion_left (b : Bool) :
    coordinateInclusion C b ⊣ coordinateProjection C b := by
  cases b
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := Prod.fst
            invFun := fun f => (f, 0)
            left_inv := fun f => Prod.ext rfl ((isZero_zero C).eq_of_src _ _)
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := ?_
        homEquiv_naturality_right := fun _ _ => rfl }
    intro X Y Z f g
    exact Prod.ext rfl (zero_comp).symm
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := Prod.snd
            invFun := fun f => (0, f)
            left_inv := fun f => Prod.ext ((isZero_zero C).eq_of_src _ _) rfl
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := ?_
        homEquiv_naturality_right := fun _ _ => rfl }
    intro X Y Z f g
    exact Prod.ext (zero_comp).symm rfl

/-- Projection is left adjoint to inclusion because the other coordinate
has a unique morphism into zero. -/
noncomputable def coordinateInclusion_right (b : Bool) :
    coordinateProjection C b ⊣ coordinateInclusion C b := by
  cases b
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := fun f => (f, 0)
            invFun := Prod.fst
            left_inv := fun _ => rfl
            right_inv := fun f => Prod.ext rfl ((isZero_zero C).eq_of_tgt _ _) }
        homEquiv_naturality_left_symm := fun _ _ => rfl
        homEquiv_naturality_right := ?_ }
    intro X Y Z f g
    exact Prod.ext rfl (zero_comp).symm
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := fun f => (0, f)
            invFun := Prod.snd
            left_inv := fun _ => rfl
            right_inv := fun f => Prod.ext ((isZero_zero C).eq_of_tgt _ _) rfl }
        homEquiv_naturality_left_symm := fun _ _ => rfl
        homEquiv_naturality_right := ?_ }
    intro X Y Z f g
    exact Prod.ext (zero_comp).symm rfl

end Coordinate

variable (k : Type u) [Field k]

noncomputable abbrev witnessBlock (b : Bool) : ModuleCat.{u} (OneArrow k) ⥤
    ModuleCat.{u} (OneArrow k × OneArrow k) :=
  coordinateInclusion (ModuleCat (OneArrow k)) b ⋙ (productModuleEquivalence (OneArrow k)).functor

theorem witnessBlock_projective (b : Bool) (X : ModuleCat.{u} (OneArrow k)) (h : Projective X) :
    Projective ((witnessBlock k b).obj X) := by
  have : (coordinateProjection (ModuleCat (OneArrow k)) b).IsLeftAdjoint := (coordinateInclusion_right (ModuleCat (OneArrow k)) b).isLeftAdjoint
  have hP := (coordinateInclusion_left (ModuleCat (OneArrow k)) b).map_projective X h
  exact ((productModuleEquivalence.{u,u} (OneArrow k)).map_projective_iff _).mpr hP

theorem witnessVertex_projective_target (b : Bool) : Projective (witnessVertex k (b, false)) := by
  cases b
  · exact witnessBlock_projective k false _ (arrowTargetSimple_projective k)
  · exact witnessBlock_projective k true _ (arrowTargetSimple_projective k)

/-- No edge of the Ext-quiver can leave a target vertex. -/
theorem witnessTargetExt_zero (b : Bool) (Y : ModuleCat.{u} (OneArrow k × OneArrow k)) :
    IsZero (((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj
      (.op (witnessVertex k (b, false)))).obj Y) := by
  have := witnessVertex_projective_target k b
  exact isZero_Ext_succ_of_projective (R := k) _ _ 0

theorem witnessBlock_shortExact (b : Bool) (S : ShortComplex (ModuleCat.{u} (OneArrow k)))
    (h : S.ShortExact) : (S.map (witnessBlock k b)).ShortExact := by
  have : (coordinateInclusion (ModuleCat (OneArrow k)) b).IsLeftAdjoint := (coordinateInclusion_left (ModuleCat (OneArrow k)) b).isLeftAdjoint
  have : (coordinateInclusion (ModuleCat (OneArrow k)) b).IsRightAdjoint := (coordinateInclusion_right (ModuleCat (OneArrow k)) b).isRightAdjoint
  exact h.map_of_exact _

theorem witnessTargetToSource_zero (b c : Bool)
    (f : witnessVertex k (b, false) ⟶ witnessVertex k (c, true)) : f = 0 := by
  let F := (productModuleEquivalence.{u,u} (OneArrow k)).functor
  have h : F.preimage f = 0 := by
    cases b <;> cases c
    · exact Prod.ext (targetToSource_eq_zero k _) ((isZero_zero (ModuleCat (OneArrow k))).eq_of_src _ _)
    · exact Prod.ext ((isZero_zero (ModuleCat (OneArrow k))).eq_of_tgt _ _) ((isZero_zero (ModuleCat (OneArrow k))).eq_of_src _ _)
    · exact Prod.ext ((isZero_zero (ModuleCat (OneArrow k))).eq_of_src _ _) ((isZero_zero (ModuleCat (OneArrow k))).eq_of_tgt _ _)
    · exact Prod.ext ((isZero_zero (ModuleCat (OneArrow k))).eq_of_src _ _) (targetToSource_eq_zero k _)
  have hf : F.map (F.preimage (X := pairVertex k (b, false))
      (Y := pairVertex k (c, true)) f) = f := F.map_preimage _
  apply hf.symm.trans
  rw [h, Functor.map_zero]
  rfl

section TwoTermResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C)

private noncomputable def presentationTerms : ℕ → C
  | 0 => S.X₂
  | 1 => S.X₁
  | _ + 2 => 0

private noncomputable def presentationDifferential :
    ∀ n : ℕ, presentationTerms S (n + 1) ⟶ presentationTerms S n
  | 0 => S.f
  | _ + 1 => 0

private noncomputable abbrev presentationComplex : ChainComplex C ℕ :=
  ChainComplex.of (presentationTerms S) (presentationDifferential S)
    (fun n => by cases n <;> exact zero_comp)

private theorem presentationComplex_exactAt_succ (hs : S.ShortExact) (n : ℕ) :
    (presentationComplex S).ExactAt (n + 1) := by
  cases n with
  | zero =>
    let D := presentationComplex S
    apply (D.exactAt_iff' 2 1 0 (by simp) (by simp)).mpr
    have hf : (D.sc' 2 1 0).f = 0 :=
      ChainComplex.of_d (presentationTerms S) (presentationDifferential S) 1
    apply ((D.sc' 2 1 0).exact_iff_mono hf).mpr
    have hg : (D.sc' 2 1 0).g = S.f :=
      ChainComplex.of_d (presentationTerms S) (presentationDifferential S) 0
    rw [hg]
    exact hs.mono_f
  | succ n => exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)

/-- A short exact sequence whose first two terms are projective gives
a projective resolution supported in degrees zero and one. -/
noncomputable def twoTermProjectiveResolution (hs : S.ShortExact)
    (h₁ : Projective S.X₁) (h₂ : Projective S.X₂) : ProjectiveResolution S.X₃ := by
  let D := presentationComplex S
  have hg : D.d 1 0 ≫ S.g = 0 := by
    have hf : D.d 1 0 = S.f := ChainComplex.of_d _ _ 0
    exact congrArg (fun f : S.X₁ ⟶ S.X₂ => f ≫ S.g) hf |>.trans S.zero
  let G := (D.toSingle₀Equiv S.X₃).symm ⟨S.g, hg⟩
  refine { complex := D, projective := ?_, π := G, quasiIso := ?_ }
  · intro n
    cases n with
    | zero => exact h₂
    | succ n =>
      cases n with
      | zero => exact h₁
      | succ _ => exact (isZero_zero C).projective
  · apply (quasiIso_iff G).mpr
    intro n
    cases n with
    | succ n =>
      exact (quasiIsoAt_iff_exactAt G (n + 1)
        (presentationComplex_exactAt_succ S hs n)).mpr
          (ChainComplex.exactAt_succ_single_obj _ _)
    | zero =>
      let U := (ChainComplex.single₀ C).obj S.X₃
      let t := (HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map G
      rw [quasiIsoAt_iff' G 1 0 0 (by simp) (by simp)]
      change ShortComplex.QuasiIso t
      have hD : (D.sc' 1 0 0).g = 0 := D.shape 0 0 (by simp)
      have hUf : (U.sc' 1 0 0).f = 0 := HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 S.X₃ _ _
      have hUg : (U.sc' 1 0 0).g = 0 := HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 S.X₃ _ _
      apply (ShortComplex.quasiIso_iff_isIso_descOpcycles t hD hUf hUg).mpr
      have hπ : t.τ₂ = S.g := by
        change G.f 0 = S.g
        exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := D) (X := S.X₃) S.g hg
      let q := (D.sc' 1 0 0).descOpcycles t.τ₂ (by rw [← t.comm₁₂, hUf, comp_zero])
      have hcol : IsColimit (CokernelCofork.ofπ t.τ₂
          (show (D.sc' 1 0 0).f ≫ t.τ₂ = 0 by rw [← t.comm₁₂, hUf, comp_zero])) := by
        have hf : (D.sc' 1 0 0).f = S.f :=
          ChainComplex.of_d (presentationTerms S) (presentationDifferential S) 0
        have transport (d : S.X₁ ⟶ S.X₂) (p : S.X₂ ⟶ S.X₃)
            (hd : d = S.f) (hp : p = S.g) (w : d ≫ p = 0) :
            IsColimit (CokernelCofork.ofπ p w) := by
          subst d p
          exact hs.gIsCokernel
        exact transport _ _ hf hπ _
      let hc := (D.sc' 1 0 0).opcyclesIsCokernel
      let e := hc.coconePointUniqueUpToIso hcol
      have he : q = e.hom := by
        apply (cancel_epi (D.sc' 1 0 0).pOpcycles).mp
        rw [ShortComplex.p_descOpcycles]
        exact (hc.comp_coconePointUniqueUpToIso_hom hcol WalkingParallelPair.one).symm
      change IsIso q
      rw [he]
      infer_instance

end TwoTermResolution


/-- In degree one the resolution contributes only maps from a target
vertex. All such maps to a source vertex vanish. -/
theorem witnessSourceExtSource_zero (b c : Bool) :
    IsZero (((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj
      (.op (witnessVertex k (b, true)))).obj (witnessVertex k (c, true))) := by
  let T := (arrowSimpleSequence k).map (witnessBlock k b)
  let Y := witnessVertex k (c, true)
  have h₁ : T.X₁ = witnessVertex k (b, false) := by cases b <;> rfl
  have h₃ : T.X₃ = witnessVertex k (b, true) := by cases b <;> rfl
  let P := twoTermProjectiveResolution T (witnessBlock_shortExact k b _ (arrowSimpleSequence_shortExact k))
    (witnessBlock_projective k b _ (arrowTargetSimple_projective k))
    (witnessBlock_projective k b _ (arrowIdentity_projective k))
  rw [← h₃]
  apply IsZero.of_iso _ (P.isoExt 1 Y)
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  rw [HomologicalComplex.exactAt_iff]
  apply ShortComplex.exact_of_isZero_X₂
  change IsZero (ModuleCat.of k (T.X₁ ⟶ Y))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  rw [h₁]
  exact witnessTargetToSource_zero k b c

private noncomputable abbrev witnessExt (X Y : ModuleCat.{u} (OneArrow k × OneArrow k)) :=
  (((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj (.op X)).obj Y)

private noncomputable def witnessExtIso {X X' Y Y' : ModuleCat.{u} (OneArrow k × OneArrow k)}
    (e : X ≅ X') (f : Y ≅ Y') : witnessExt k X Y ≅ witnessExt k X' Y' :=
  ((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).mapIso e.symm.op).app Y ≪≫
    ((Ext k (ModuleCat.{u} (OneArrow k × OneArrow k)) 1).obj (.op X')).mapIso f

/-- Every nonzero Ext¹ edge goes from a source to a target, so two
consecutive edges are impossible. -/
theorem witnessExt_no_two (X Y Z : ModuleCat.{u} (OneArrow k × OneArrow k))
    [Simple X] [Simple Y] (hXY : ¬IsZero (witnessExt k X Y))
    (hYZ : ¬IsZero (witnessExt k Y Z)) : False := by
  obtain ⟨⟨b, s⟩, ⟨e⟩⟩ := witnessVertex_exhaustive k X
  obtain ⟨⟨c, t⟩, ⟨f⟩⟩ := witnessVertex_exhaustive k Y
  cases t
  · exact hYZ ((witnessTargetExt_zero k c Z).of_iso (witnessExtIso k f (Iso.refl Z)))
  · cases s
    · exact hXY ((witnessTargetExt_zero k b _).of_iso (witnessExtIso k e f))
    · exact hXY ((witnessSourceExtSource_zero k b c).of_iso (witnessExtIso k e f))

end MO314570

open CategoryTheory CategoryTheory.Limits MO314570 OMA.S_mo_314570

theorem OMA.solution : type_of% @OMA.S_mo_314570.main := by
  let k := WitnessField
  let A := WitnessAlgebra
  classical
  refine ⟨k, A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let e : Fin 4 ≃ Bool × Bool :=
    (Fintype.equivFinOfCardEq (α := Bool × Bool) (by decide : Fintype.card (Bool × Bool) = 4)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · let S (i : Fin 4) := witnessColumn k (e i)
    refine ⟨4, S, ?_, ?_, ?_⟩
    · intro i
      exact ⟨(witnessColumn_indec k (e i)).1, fun Y Z ⟨t⟩ => (witnessColumn_indec k (e i)).2 Y Z t⟩
    · intro i j h
      exact ⟨fun t => h (e.injective (witnessColumn_eq_of_iso k t))⟩
    · exact ⟨witnessRegularColumns k ≪≫ (biproduct.isoCoproduct _).symm ≪≫
        biproduct.whiskerEquiv (f := witnessColumn k) (g := S) e.symm
          (fun q => eqToIso (congrArg (witnessColumn k) (e.apply_symm_apply q))) ≪≫
        biproduct.isoCoproduct S⟩
  · intro n hn S hs h
    let i : Fin n := ⟨0, hn⟩
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
    let l : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩
    have : Simple (S i) := hs i
    have : Simple (S j) := hs j
    exact witnessExt_no_two k (S i) (S j) (S l) (h i) (h j)
  · let S (i : Fin 4) := witnessVertex k (e i)
    refine ⟨4, S, by decide, fun i => witnessVertex_simple k (e i), ?_, ?_⟩
    · intro i j h
      exact ⟨fun t => h (e.injective (witnessVertex_eq_of_iso k t))⟩
    · intro M h
      obtain ⟨q, ⟨t⟩⟩ := witnessVertex_exhaustive k M
      exact ⟨e.symm q, ⟨t ≪≫ eqToIso (congrArg (witnessVertex k) (e.apply_symm_apply q).symm)⟩⟩
  · intro B _ _ _ hB hE
    obtain ⟨n, S, hS, hDistinct, ⟨s⟩⟩ := hB
    letI := HasDerivedCategory.standard (ModuleCat.{_} A)
    letI := HasDerivedCategory.standard (ModuleCat.{_} B)
    letI := HasDerivedCategory.standard (ModuleCat.{_} (OneArrow k))
    obtain ⟨E⟩ := hE
    have hIndec (i : Fin n) : Indecomposable (S i) :=
      ⟨(hS i).1, fun Y Z t => (hS i).2 Y Z ⟨t⟩⟩
    obtain ⟨r⟩ := basicAlgebra_eq_two_triangular k 2 B S hIndec hDistinct s E.symm
    exact ⟨r.symm⟩
