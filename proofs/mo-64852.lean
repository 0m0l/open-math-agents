import OMAStatements.S_mo_64852

/-!
# Proof of T-Equivariant trivialization of a principal G-bundle (mo-64852)

For every field `k`, we take the finite algebraic group scheme `G = μ₂ = Spec k[ℤ/2ℤ]`,
the one-dimensional torus `X = T = Spec k[x, x⁻¹]` with its left translation `T`-action,
and the squaring fppf `μ₂`-torsor `P = Spec k[y, y⁻¹] → X` (`x ↦ y²`). Any `T`-equivariant
fppf morphism `f : U → T` is surjective, so choosing `u₀ ∈ U` over `1 ∈ T` with residue field
`Ω = κ(u₀)` gives a `T`-orbit map `γ : T_Ω → U` satisfying `γ ≫ f = pr₁`. If `P ×_T U → U`
were trivial, pulling back a section along `γ` would yield a ring map `k[y, y⁻¹] → Ω[x, x⁻¹]`
sending `y² ↦ x`, contradicting degree parity in `Ω[x]`.
-/

namespace OMA_mo_64852_Proof

noncomputable section

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_64852

/-! ### Part 1: Global-sections helpers for morphisms into affine schemes -/

private def toRingHom {Z : Scheme} {R : CommRingCat} (f : Z ⟶ Spec R) :
    R ⟶ Scheme.Γ.obj (Opposite.op Z) :=
  ((ΓSpec.adjunction.homEquiv Z (Opposite.op R)).symm f).unop

private lemma toRingHom_injective {Z : Scheme} {R : CommRingCat} {f g : Z ⟶ Spec R}
    (h : toRingHom f = toRingHom g) : f = g := by
  apply (ΓSpec.adjunction.homEquiv Z (Opposite.op R)).symm.injective
  exact Quiver.Hom.unop_inj h

private lemma toRingHom_comp_specMap {Z : Scheme} {R S : CommRingCat}
    (f : Z ⟶ Spec S) (φ : R ⟶ S) :
    toRingHom (f ≫ Spec.map φ) = φ ≫ toRingHom f := by
  unfold toRingHom
  have h := ΓSpec.adjunction.homEquiv_naturality_right_symm f (Opposite.op φ)
  exact congrArg Quiver.Hom.unop h

private lemma toRingHom_pullback_lift_tmul {Z : Scheme}
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (a : Z ⟶ Spec (CommRingCat.of S)) (b : Z ⟶ Spec (CommRingCat.of T))
    (hab : a ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (s : S) (t : T) :
    (toRingHom (pullback.lift a b hab ≫ (pullbackSpecIso R S T).hom)).hom (s ⊗ₜ[R] t) =
      (toRingHom a).hom s * (toRingHom b).hom t := by
  set p := pullback.lift a b hab ≫ (pullbackSpecIso R S T).hom
  have hfst : p ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : S →+* TensorProduct R S T)) = a := by
    dsimp only [p]
    rw [Category.assoc, pullbackSpecIso_hom_fst, pullback.lift_fst]
  have hsnd : p ≫ Spec.map (CommRingCat.ofHom
      (↑(Algebra.TensorProduct.includeRight : T →ₐ[R] TensorProduct R S T) :
        T →+* TensorProduct R S T)) = b := by
    dsimp only [p]
    rw [Category.assoc, pullbackSpecIso_hom_snd, pullback.lift_snd]
  have h1 : (toRingHom p).hom (s ⊗ₜ[R] (1 : T)) = (toRingHom a).hom s := by
    have h := congrArg (fun φ => φ.hom s) (toRingHom_comp_specMap p
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* TensorProduct R S T)))
    rw [hfst] at h
    exact h.symm
  have h2 : (toRingHom p).hom ((1 : S) ⊗ₜ[R] t) = (toRingHom b).hom t := by
    have h := congrArg (fun φ => φ.hom t) (toRingHom_comp_specMap p
      (CommRingCat.ofHom
        (↑(Algebra.TensorProduct.includeRight : T →ₐ[R] TensorProduct R S T) :
          T →+* TensorProduct R S T)))
    rw [hsnd] at h
    exact h.symm
  have hmul : s ⊗ₜ[R] t = (s ⊗ₜ[R] (1 : T)) * ((1 : S) ⊗ₜ[R] t) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hmul, map_mul, h1, h2]

private lemma laurent_ringHom_ext {k : Type} [Field k] {A : Type} [CommRing A]
    {f g : LaurentPolynomial k →+* A}
    (hc : ∀ a : k, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (ht : ∀ n : ℤ, f (LaurentPolynomial.T n) = g (LaurentPolynomial.T n)) :
    f = g := by
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, hc a, ht n]

private lemma addMonoidAlgebra_zmod2_ringHom_ext {k : Type} [Field k] {A : Type} [CommRing A]
    {f g : AddMonoidAlgebra k (ZMod 2) →+* A}
    (hc : ∀ a : k, f (AddMonoidAlgebra.single 0 a) = g (AddMonoidAlgebra.single 0 a))
    (hu : ∀ x : ZMod 2, f (AddMonoidAlgebra.single x 1) = g (AddMonoidAlgebra.single x 1)) :
    f = g := by
  refine RingHom.ext fun p => ?_
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single x a =>
    have hmul : AddMonoidAlgebra.single x a =
        AddMonoidAlgebra.single (0 : ZMod 2) a * AddMonoidAlgebra.single x (1 : k) := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hmul, map_mul, map_mul, hc a, hu x]

private lemma lift_T {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]
    (f : Multiplicative ℤ →* A) (n : ℤ) :
    AddMonoidAlgebra.lift k A ℤ f (LaurentPolynomial.T n) = f (Multiplicative.ofAdd n) := by
  change AddMonoidAlgebra.lift k A ℤ f (AddMonoidAlgebra.single n (1 : k)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]

/-! ### Part 2: Torus multiplication and left translation action on `T` -/

private lemma torus1Mul_hom (k : Type) [Field k] :
    torus1Mul k ≫ torus1Hom k = pullback.fst (torus1Hom k) (torus1Hom k) ≫ torus1Hom k := by
  unfold torus1Mul
  rw [Category.assoc, ← Spec.map_comp, ← pullbackSpecIso_hom_fst, Category.assoc, ← Spec.map_comp]
  apply congrArg ((pullbackSpecIso k (LaurentPolynomial k) (LaurentPolynomial k)).hom ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a => ?_
  change (torus1MulAlgHom k) (algebraMap k (LaurentPolynomial k) a) =
    Algebra.TensorProduct.includeLeftRingHom (algebraMap k (LaurentPolynomial k) a)
  rw [AlgHom.commutes]
  rfl

private lemma torus1One_hom (k : Type) [Field k] :
    torus1One k ≫ torus1Hom k = 𝟙 (SpecK k) := by
  unfold torus1One
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a => ?_
  exact (torus1OneAlgHom k).commutes a

private lemma toRingHom_torus1Mul {k : Type} [Field k] {Z : Scheme}
    (a b : Z ⟶ Torus1 k) (hab : a ≫ torus1Hom k = b ≫ torus1Hom k) (n : ℤ) :
    (toRingHom (pullback.lift a b hab ≫ torus1Mul k)).hom (LaurentPolynomial.T n) =
      (toRingHom a).hom (LaurentPolynomial.T n) * (toRingHom b).hom (LaurentPolynomial.T n) := by
  unfold torus1Mul
  rw [← Category.assoc, toRingHom_comp_specMap]
  change (toRingHom (pullback.lift a b hab ≫
    (pullbackSpecIso k (LaurentPolynomial k) (LaurentPolynomial k)).hom)).hom
      ((torus1MulAlgHom k) (LaurentPolynomial.T n)) = _
  have hT : (torus1MulAlgHom k) (LaurentPolynomial.T n) =
      (LaurentPolynomial.T n) ⊗ₜ[k] (LaurentPolynomial.T n) := by
    unfold torus1MulAlgHom
    rw [lift_T]
    rfl
  rw [hT]
  exact toRingHom_pullback_lift_tmul a b hab (LaurentPolynomial.T n) (LaurentPolynomial.T n)

private lemma toRingHom_torus1Mul_C {k : Type} [Field k] {Z : Scheme}
    (a b : Z ⟶ Torus1 k) (hab : a ≫ torus1Hom k = b ≫ torus1Hom k) (c : k) :
    (toRingHom (pullback.lift a b hab ≫ torus1Mul k)).hom (LaurentPolynomial.C c) =
      (toRingHom a).hom (LaurentPolynomial.C c) := by
  have h1 : (pullback.lift a b hab ≫ torus1Mul k) ≫ torus1Hom k = a ≫ torus1Hom k := by
    rw [Category.assoc, torus1Mul_hom, ← Category.assoc, pullback.lift_fst]
  have h := congrArg (fun φ => φ.hom c)
    (toRingHom_comp_specMap (pullback.lift a b hab ≫ torus1Mul k)
      (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
  have h2 := congrArg (fun φ => φ.hom c)
    (toRingHom_comp_specMap a (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
  rw [h1] at h
  exact h.symm.trans h2

private lemma toRingHom_torus1One_T {k : Type} [Field k] {Z : Scheme}
    (p : Z ⟶ SpecK k) (n : ℤ) :
    (toRingHom (p ≫ torus1One k)).hom (LaurentPolynomial.T n) = 1 := by
  unfold torus1One
  rw [toRingHom_comp_specMap]
  change (toRingHom p).hom ((torus1OneAlgHom k) (LaurentPolynomial.T n)) = 1
  have h1 : (torus1OneAlgHom k) (LaurentPolynomial.T n) = 1 := by
    unfold torus1OneAlgHom
    rw [lift_T]
    rfl
  rw [h1, map_one]

private lemma toRingHom_torus1One_C {k : Type} [Field k] {Z : Scheme}
    (p : Z ⟶ SpecK k) (c : k) :
    (toRingHom (p ≫ torus1One k)).hom (LaurentPolynomial.C c) = (toRingHom p).hom c := by
  unfold torus1One
  rw [toRingHom_comp_specMap]
  change (toRingHom p).hom ((torus1OneAlgHom k) (algebraMap k (LaurentPolynomial k) c)) = _
  rw [(torus1OneAlgHom k).commutes]
  rfl

private lemma toRingHom_C_eq_hom {k : Type} [Field k] {Z : Scheme}
    (a : Z ⟶ Torus1 k) (c : k) :
    (toRingHom a).hom (LaurentPolynomial.C c) = (toRingHom (a ≫ torus1Hom k)).hom c := by
  rw [toRingHom_comp_specMap]
  rfl

private def torus1LeftAction (k : Type) [Field k] :
    Torus1Action k (Torus1 k) (torus1Hom k) where
  act := torus1Mul k
  act_hom := by
    rw [torus1Mul_hom, pullback.condition]
  one_act Z x h := by
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply laurent_ringHom_ext
    · intro c
      rw [toRingHom_torus1Mul_C, ← Category.assoc, toRingHom_torus1One_C, toRingHom_C_eq_hom]
    · intro n
      rw [toRingHom_torus1Mul, ← Category.assoc, toRingHom_torus1One_T, one_mul]
  mul_act Z t1 t2 x ht hx h1 h2 := by
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply laurent_ringHom_ext
    · intro c
      rw [toRingHom_torus1Mul_C, toRingHom_torus1Mul_C, toRingHom_torus1Mul_C]
    · intro n
      rw [toRingHom_torus1Mul, toRingHom_torus1Mul, toRingHom_torus1Mul, toRingHom_torus1Mul,
        mul_assoc]

private lemma torus1Mul_right_one (k : Type) [Field k] {Z : Scheme}
    (t : Z ⟶ Torus1 k) (h : t ≫ torus1Hom k = (t ≫ torus1Hom k ≫ torus1One k) ≫ torus1Hom k) :
    pullback.lift t (t ≫ torus1Hom k ≫ torus1One k) h ≫ torus1Mul k = t := by
  apply toRingHom_injective
  apply CommRingCat.hom_ext
  apply laurent_ringHom_ext
  · intro c
    rw [toRingHom_torus1Mul_C]
  · intro n
    rw [toRingHom_torus1Mul, ← Category.assoc, toRingHom_torus1One_T, mul_one]

/-! ### Part 3: The finite algebraic group scheme `μ₂ = Spec k[ℤ/2ℤ]` -/

private abbrev Mu2Ring (k : Type) [Field k] : Type :=
  AddMonoidAlgebra k (ZMod 2)

private abbrev Mu2 (k : Type) [Field k] : Scheme :=
  Spec (CommRingCat.of (Mu2Ring k))

private abbrev mu2Hom (k : Type) [Field k] : Mu2 k ⟶ SpecK k :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Mu2Ring k)))

private def mu2MulMonHom (k : Type) [Field k] :
    Multiplicative (ZMod 2) →* TensorProduct k (Mu2Ring k) (Mu2Ring k) where
  toFun a :=
    (AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : k)) ⊗ₜ[k]
      (AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : k))
  map_one' := by
    simp [AddMonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
  map_mul' a b := by
    simp [AddMonoidAlgebra.single_mul_single, Algebra.TensorProduct.tmul_mul_tmul]

private def mu2MulAlgHom (k : Type) [Field k] :
    Mu2Ring k →ₐ[k] TensorProduct k (Mu2Ring k) (Mu2Ring k) :=
  AddMonoidAlgebra.lift k (TensorProduct k (Mu2Ring k) (Mu2Ring k)) (ZMod 2) (mu2MulMonHom k)

private def mu2Mul (k : Type) [Field k] :
    pullback (mu2Hom k) (mu2Hom k) ⟶ Mu2 k :=
  (pullbackSpecIso k (Mu2Ring k) (Mu2Ring k)).hom ≫
    Spec.map (CommRingCat.ofHom (mu2MulAlgHom k).toRingHom)

private def mu2OneAlgHom (k : Type) [Field k] : Mu2Ring k →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (ZMod 2) (1 : Multiplicative (ZMod 2) →* k)

private def mu2One (k : Type) [Field k] : SpecK k ⟶ Mu2 k :=
  Spec.map (CommRingCat.ofHom (mu2OneAlgHom k).toRingHom)

private lemma mu2Mul_hom (k : Type) [Field k] :
    mu2Mul k ≫ mu2Hom k = pullback.fst (mu2Hom k) (mu2Hom k) ≫ mu2Hom k := by
  unfold mu2Mul
  rw [Category.assoc, ← Spec.map_comp, ← pullbackSpecIso_hom_fst, Category.assoc, ← Spec.map_comp]
  apply congrArg ((pullbackSpecIso k (Mu2Ring k) (Mu2Ring k)).hom ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a => ?_
  change (mu2MulAlgHom k) (algebraMap k (Mu2Ring k) a) =
    Algebra.TensorProduct.includeLeftRingHom (algebraMap k (Mu2Ring k) a)
  rw [AlgHom.commutes]
  rfl

private lemma mu2One_hom (k : Type) [Field k] :
    mu2One k ≫ mu2Hom k = 𝟙 (SpecK k) := by
  unfold mu2One
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a => ?_
  exact (mu2OneAlgHom k).commutes a

private lemma toRingHom_mu2Mul {k : Type} [Field k] {Z : Scheme}
    (a b : Z ⟶ Mu2 k) (hab : a ≫ mu2Hom k = b ≫ mu2Hom k) (x : ZMod 2) :
    (toRingHom (pullback.lift a b hab ≫ mu2Mul k)).hom (AddMonoidAlgebra.single x 1) =
      (toRingHom a).hom (AddMonoidAlgebra.single x 1) *
        (toRingHom b).hom (AddMonoidAlgebra.single x 1) := by
  unfold mu2Mul
  rw [← Category.assoc, toRingHom_comp_specMap]
  change (toRingHom (pullback.lift a b hab ≫
    (pullbackSpecIso k (Mu2Ring k) (Mu2Ring k)).hom)).hom
      ((mu2MulAlgHom k) (AddMonoidAlgebra.single x 1)) = _
  have hS : (mu2MulAlgHom k) (AddMonoidAlgebra.single x 1) =
      (AddMonoidAlgebra.single x (1 : k)) ⊗ₜ[k] (AddMonoidAlgebra.single x (1 : k)) := by
    simp [mu2MulAlgHom, AddMonoidAlgebra.lift_single, mu2MulMonHom]
  rw [hS]
  exact toRingHom_pullback_lift_tmul a b hab _ _

private lemma toRingHom_mu2Mul_C {k : Type} [Field k] {Z : Scheme}
    (a b : Z ⟶ Mu2 k) (hab : a ≫ mu2Hom k = b ≫ mu2Hom k) (c : k) :
    (toRingHom (pullback.lift a b hab ≫ mu2Mul k)).hom (AddMonoidAlgebra.single 0 c) =
      (toRingHom a).hom (AddMonoidAlgebra.single 0 c) := by
  have h1 : (pullback.lift a b hab ≫ mu2Mul k) ≫ mu2Hom k = a ≫ mu2Hom k := by
    rw [Category.assoc, mu2Mul_hom, ← Category.assoc, pullback.lift_fst]
  have h := congrArg (fun φ => φ.hom c)
    (toRingHom_comp_specMap (pullback.lift a b hab ≫ mu2Mul k)
      (CommRingCat.ofHom (algebraMap k (Mu2Ring k))))
  have h2 := congrArg (fun φ => φ.hom c)
    (toRingHom_comp_specMap a (CommRingCat.ofHom (algebraMap k (Mu2Ring k))))
  rw [h1] at h
  have h3 := h.symm.trans h2
  have hsingle : algebraMap k (Mu2Ring k) c = AddMonoidAlgebra.single 0 c := by
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  change (toRingHom (pullback.lift a b hab ≫ mu2Mul k)).hom (algebraMap k (Mu2Ring k) c) =
    (toRingHom a).hom (algebraMap k (Mu2Ring k) c) at h3
  rw [hsingle] at h3
  exact h3

private lemma toRingHom_mu2One_single {k : Type} [Field k] {Z : Scheme}
    (p : Z ⟶ SpecK k) (x : ZMod 2) :
    (toRingHom (p ≫ mu2One k)).hom (AddMonoidAlgebra.single x 1) = 1 := by
  unfold mu2One
  rw [toRingHom_comp_specMap]
  change (toRingHom p).hom ((mu2OneAlgHom k) (AddMonoidAlgebra.single x 1)) = 1
  have h1 : (mu2OneAlgHom k) (AddMonoidAlgebra.single x 1) = 1 := by
    simp [mu2OneAlgHom, AddMonoidAlgebra.lift_single]
  rw [h1, map_one]

private lemma toRingHom_mu2One_C {k : Type} [Field k] {Z : Scheme}
    (p : Z ⟶ SpecK k) (c : k) :
    (toRingHom (p ≫ mu2One k)).hom (AddMonoidAlgebra.single 0 c) = (toRingHom p).hom c := by
  unfold mu2One
  rw [toRingHom_comp_specMap]
  have hsingle : algebraMap k (Mu2Ring k) c = AddMonoidAlgebra.single 0 c := by
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  rw [← hsingle]
  change (toRingHom p).hom ((mu2OneAlgHom k) (algebraMap k (Mu2Ring k) c)) = _
  rw [(mu2OneAlgHom k).commutes]
  rfl

private lemma toRingHom_mu2_C_eq_hom {k : Type} [Field k] {Z : Scheme}
    (a : Z ⟶ Mu2 k) (c : k) :
    (toRingHom a).hom (AddMonoidAlgebra.single 0 c) = (toRingHom (a ≫ mu2Hom k)).hom c := by
  rw [toRingHom_comp_specMap]
  have hsingle : algebraMap k (Mu2Ring k) c = AddMonoidAlgebra.single 0 c := by
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  rw [← hsingle]
  rfl

private lemma single_zmod2_mul_self (k : Type) [Field k] (x : ZMod 2) :
    AddMonoidAlgebra.single x (1 : k) * AddMonoidAlgebra.single x (1 : k) = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  have hx : x + x = 0 := by fin_cases x <;> decide
  rw [hx]

private def mu2GroupScheme (k : Type) [Field k] : AlgGroupScheme k where
  obj := Mu2 k
  hom := mu2Hom k
  locallyOfFiniteType := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change RingHom.FiniteType (algebraMap k (Mu2Ring k))
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  quasiCompact := by
    have := isAffineHom_of_isAffine (mu2Hom k)
    infer_instance
  mul := mu2Mul k
  mul_hom := mu2Mul_hom k
  one := mu2One k
  one_hom := mu2One_hom k
  inv := 𝟙 (Mu2 k)
  inv_hom := Category.id_comp _
  mul_assoc Z a b c hab hbc h1 h2 := by
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply addMonoidAlgebra_zmod2_ringHom_ext
    · intro d
      rw [toRingHom_mu2Mul_C, toRingHom_mu2Mul_C, toRingHom_mu2Mul_C]
    · intro x
      rw [toRingHom_mu2Mul, toRingHom_mu2Mul, toRingHom_mu2Mul, toRingHom_mu2Mul, mul_assoc]
  one_mul Z a h := by
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply addMonoidAlgebra_zmod2_ringHom_ext
    · intro d
      rw [toRingHom_mu2Mul_C, ← Category.assoc, toRingHom_mu2One_C, toRingHom_mu2_C_eq_hom]
    · intro x
      rw [toRingHom_mu2Mul, ← Category.assoc, toRingHom_mu2One_single, one_mul]
  mul_one Z a h := by
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply addMonoidAlgebra_zmod2_ringHom_ext
    · intro d
      rw [toRingHom_mu2Mul_C]
    · intro x
      rw [toRingHom_mu2Mul, ← Category.assoc, toRingHom_mu2One_single, mul_one]
  inv_mul Z a h := by
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply addMonoidAlgebra_zmod2_ringHom_ext
    · intro d
      rw [toRingHom_mu2Mul_C, Category.comp_id, ← Category.assoc, toRingHom_mu2One_C,
        toRingHom_mu2_C_eq_hom]
    · intro x
      rw [toRingHom_mu2Mul, Category.comp_id, ← map_mul, single_zmod2_mul_self, map_one,
        ← Category.assoc, toRingHom_mu2One_single]
  mul_inv Z a h := by
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply addMonoidAlgebra_zmod2_ringHom_ext
    · intro d
      rw [toRingHom_mu2Mul_C, ← Category.assoc, toRingHom_mu2One_C, toRingHom_mu2_C_eq_hom]
    · intro x
      rw [toRingHom_mu2Mul, Category.comp_id, ← map_mul, single_zmod2_mul_self, map_one,
        ← Category.assoc, toRingHom_mu2One_single]

/-! ### Part 4: The squaring principal `μ₂`-bundle `P → X = T` (`x ↦ y²`) -/

private def sqMonHom (k : Type) [Field k] :
    Multiplicative ℤ →* LaurentPolynomial k where
  toFun n := LaurentPolynomial.T (2 * Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, mul_add, LaurentPolynomial.T_add]

private def sqAlgHom (k : Type) [Field k] :
    LaurentPolynomial k →ₐ[k] LaurentPolynomial k :=
  AddMonoidAlgebra.lift k (LaurentPolynomial k) ℤ (sqMonHom k)

private lemma sqAlgHom_T (k : Type) [Field k] (n : ℤ) :
    sqAlgHom k (LaurentPolynomial.T n) = LaurentPolynomial.T (2 * n) := by
  unfold sqAlgHom
  rw [lift_T]
  rfl

private lemma laurent_coeff_add {R : Type} [Semiring R] (p q : LaurentPolynomial R) (m : ℤ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  rfl

private lemma sqAlgHom_C (k : Type) [Field k] (a : k) :
    sqAlgHom k (LaurentPolynomial.C a) = LaurentPolynomial.C a :=
  (sqAlgHom k).commutes a

private lemma laurent_coeff_C_mul_T {k : Type} [Field k] (a : k) (n m : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff m = if n = m then a else 0 := by
  have h : LaurentPolynomial.C a * LaurentPolynomial.T n = AddMonoidAlgebra.single n a := by
    change AddMonoidAlgebra.single (0 : ℤ) a * AddMonoidAlgebra.single n (1 : k) =
      AddMonoidAlgebra.single n a
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [h]
  change (Finsupp.single n a : ℤ →₀ k) m = _
  exact Finsupp.single_apply

private lemma sqAlgHom_coeff_even (k : Type) [Field k] (p : LaurentPolynomial k) (m : ℤ) :
    (sqAlgHom k p).coeff (2 * m) = p.coeff m := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (sqAlgHom k), laurent_coeff_add, laurent_coeff_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul (sqAlgHom k), sqAlgHom_C, sqAlgHom_T, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
    by_cases h : n = m
    · subst h; simp
    · have h2 : 2 * n ≠ 2 * m := by omega
      simp [h, h2]

private lemma sqAlgHom_coeff_odd (k : Type) [Field k] (p : LaurentPolynomial k) (m : ℤ) :
    (sqAlgHom k p).coeff (2 * m + 1) = 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (sqAlgHom k), laurent_coeff_add, hp, hq, add_zero]
  | C_mul_T n a =>
    rw [map_mul (sqAlgHom k), sqAlgHom_C, sqAlgHom_T, laurent_coeff_C_mul_T]
    split_ifs with h
    · omega
    · rfl

private lemma laurent_coeff_mul_T {k : Type} [Field k] (p : LaurentPolynomial k) (m : ℤ) :
    (p * LaurentPolynomial.T 1).coeff m = p.coeff (m - 1) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, laurent_coeff_add, laurent_coeff_add, hp, hq]
  | C_mul_T n a =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
    by_cases h : n + 1 = m
    · have h' : n = m - 1 := by omega
      simp [h']
    · have h' : n ≠ m - 1 := by omega
      simp [h, h']

private lemma sqAlgHom_linear_coeff_even (k : Type) [Field k]
    (a b : LaurentPolynomial k) (m : ℤ) :
    (sqAlgHom k a + sqAlgHom k b * LaurentPolynomial.T 1).coeff (2 * m) = a.coeff m := by
  rw [laurent_coeff_add, sqAlgHom_coeff_even, laurent_coeff_mul_T]
  have heq : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  rw [heq, sqAlgHom_coeff_odd, add_zero]

private lemma sqAlgHom_linear_coeff_odd (k : Type) [Field k]
    (a b : LaurentPolynomial k) (m : ℤ) :
    (sqAlgHom k a + sqAlgHom k b * LaurentPolynomial.T 1).coeff (2 * m + 1) = b.coeff m := by
  rw [laurent_coeff_add, sqAlgHom_coeff_odd, zero_add, laurent_coeff_mul_T]
  have heq : 2 * m + 1 - 1 = 2 * m := by omega
  rw [heq, sqAlgHom_coeff_even]

private lemma sqAlgHom_decomp (k : Type) [Field k] (p : LaurentPolynomial k) :
    ∃ a b : LaurentPolynomial k, p = sqAlgHom k a + sqAlgHom k b * LaurentPolynomial.T 1 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨a1, b1, rfl⟩
    rcases hq with ⟨a2, b2, rfl⟩
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    simp only [map_add]
    ring
  | C_mul_T n c =>
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨LaurentPolynomial.C c * LaurentPolynomial.T m, 0, ?_⟩
      rw [map_mul (sqAlgHom k), sqAlgHom_C, sqAlgHom_T, map_zero, zero_mul, add_zero]
      have hm : m + m = 2 * m := by omega
      rw [hm]
    · refine ⟨0, LaurentPolynomial.C c * LaurentPolynomial.T m, ?_⟩
      rw [map_zero, zero_add, map_mul (sqAlgHom k), sqAlgHom_C, sqAlgHom_T, mul_assoc,
        ← LaurentPolynomial.T_add]

/-- Diamond-free copy of `LaurentPolynomial k` carrying the squaring `LaurentPolynomial k`-algebra
structure (`x ↦ y²`). -/
private def SqRing (k : Type) [Field k] : Type :=
  LaurentPolynomial k

private instance instCommRingSqRing (k : Type) [Field k] : CommRing (SqRing k) :=
  inferInstanceAs (CommRing (LaurentPolynomial k))

private instance instAlgebraKSqRing (k : Type) [Field k] : Algebra k (SqRing k) :=
  inferInstanceAs (Algebra k (LaurentPolynomial k))

private instance instAlgebraLaurentSqRing (k : Type) [Field k] :
    Algebra (LaurentPolynomial k) (SqRing k) :=
  (sqAlgHom k).toRingHom.toAlgebra

private def sqToL (k : Type) [Field k] : SqRing k ≃ₐ[k] LaurentPolynomial k :=
  AlgEquiv.refl

private def sqT (k : Type) [Field k] (n : ℤ) : SqRing k :=
  (sqToL k).symm (LaurentPolynomial.T n)

private def sqC (k : Type) [Field k] (c : k) : SqRing k :=
  (sqToL k).symm (LaurentPolynomial.C c)

private lemma sqT_add (k : Type) [Field k] (a b : ℤ) :
    sqT k (a + b) = sqT k a * sqT k b := by
  change LaurentPolynomial.T (a + b) = LaurentPolynomial.T a * LaurentPolynomial.T b
  exact LaurentPolynomial.T_add a b

private lemma sqT_zero (k : Type) [Field k] : sqT k 0 = 1 :=
  LaurentPolynomial.T_zero

private lemma algebraMap_sqRing_eq (k : Type) [Field k] (p : LaurentPolynomial k) :
    sqToL k (algebraMap (LaurentPolynomial k) (SqRing k) p) = sqAlgHom k p :=
  rfl

private abbrev mu2Proj (k : Type) [Field k] :
    Spec (CommRingCat.of (SqRing k)) ⟶ Torus1 k :=
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial k) (SqRing k)))

private abbrev mu2PHom (k : Type) [Field k] :
    Spec (CommRingCat.of (SqRing k)) ⟶ SpecK k :=
  Spec.map (CommRingCat.ofHom (algebraMap k (SqRing k)))

private lemma mu2Proj_hom (k : Type) [Field k] :
    mu2Proj k ≫ torus1Hom k = mu2PHom k := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a => ?_
  exact (sqAlgHom k).commutes a

private lemma mu2Proj_flat (k : Type) [Field k] : Flat (mu2Proj k) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  change RingHom.Flat (algebraMap (LaurentPolynomial k) (SqRing k))
  rw [RingHom.flat_algebraMap_iff]
  let e : (Fin 2 → LaurentPolynomial k) ≃ₗ[LaurentPolynomial k] SqRing k :=
    LinearEquiv.ofBijective
      { toFun := fun v =>
          algebraMap (LaurentPolynomial k) (SqRing k) (v 0) +
            algebraMap (LaurentPolynomial k) (SqRing k) (v 1) * sqT k 1
        map_add' := fun u v => by
          simp only [Pi.add_apply, map_add]
          ring
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Algebra.smul_def]
          ring }
      ⟨by
        intro u v huv
        have huv' : sqAlgHom k (u 0) + sqAlgHom k (u 1) * LaurentPolynomial.T 1 =
            sqAlgHom k (v 0) + sqAlgHom k (v 1) * LaurentPolynomial.T 1 :=
          congrArg (sqToL k) huv
        funext i
        fin_cases i
        · apply LaurentPolynomial.ext
          intro m
          have h := congrArg (fun f : LaurentPolynomial k => f.coeff (2 * m)) huv'
          rw [sqAlgHom_linear_coeff_even, sqAlgHom_linear_coeff_even] at h
          exact h
        · apply LaurentPolynomial.ext
          intro m
          have h := congrArg (fun f : LaurentPolynomial k => f.coeff (2 * m + 1)) huv'
          rw [sqAlgHom_linear_coeff_odd, sqAlgHom_linear_coeff_odd] at h
          exact h,
       by
        intro p
        rcases sqAlgHom_decomp k (sqToL k p) with ⟨a, b, hab⟩
        refine ⟨![a, b], ?_⟩
        apply (sqToL k).injective
        exact hab.symm⟩
  have : Module.Free (LaurentPolynomial k) (SqRing k) := Module.Free.of_equiv e
  infer_instance

private lemma mu2Proj_surjective (k : Type) [Field k] : Surjective (mu2Proj k) := by
  rw [surjective_iff]
  change Function.Surjective (PrimeSpectrum.comap (algebraMap (LaurentPolynomial k) (SqRing k)))
  have hinj : Function.Injective (algebraMap (LaurentPolynomial k) (SqRing k)) := by
    intro a b hab
    have hab' := congrArg (sqToL k) hab
    apply LaurentPolynomial.ext
    intro m
    have h := congrArg (fun f : LaurentPolynomial k => f.coeff (2 * m)) hab'
    simpa [algebraMap_sqRing_eq, sqAlgHom_coeff_even] using h
  have hint : Algebra.IsIntegral (LaurentPolynomial k) (SqRing k) := by
    constructor
    intro p
    rcases sqAlgHom_decomp k (sqToL k p) with ⟨a, b, hab⟩
    have hp : p = algebraMap (LaurentPolynomial k) (SqRing k) a +
        algebraMap (LaurentPolynomial k) (SqRing k) b * sqT k 1 := by
      apply (sqToL k).injective
      exact hab
    rw [hp]
    refine IsIntegral.add isIntegral_algebraMap (IsIntegral.mul isIntegral_algebraMap ?_)
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (LaurentPolynomial.T 1),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    apply (sqToL k).injective
    simp only [map_sub, map_pow, map_zero, algebraMap_sqRing_eq]
    change LaurentPolynomial.T 1 ^ 2 - sqAlgHom k (LaurentPolynomial.T 1) = 0
    rw [sqAlgHom_T, sq, ← LaurentPolynomial.T_add]
    norm_num
  intro q
  obtain ⟨P, _, hP_prime, hP_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal (⊥ : Ideal (SqRing k))
      (by
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_bot] at hx
        have h0 : algebraMap (LaurentPolynomial k) (SqRing k) x =
            algebraMap (LaurentPolynomial k) (SqRing k) 0 := by
          rw [map_zero]; exact hx
        exact hinj h0 ▸ Ideal.zero_mem _)
  exact ⟨⟨P, hP_prime⟩, PrimeSpectrum.ext hP_over⟩

private lemma mu2Proj_lfp (k : Type) [Field k] :
    LocallyOfFinitePresentation (mu2Proj k) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  change RingHom.FinitePresentation (algebraMap (LaurentPolynomial k) (SqRing k))
  rw [RingHom.finitePresentation_algebraMap]
  let g : Polynomial (LaurentPolynomial k) :=
    Polynomial.X ^ 2 - Polynomial.C (LaurentPolynomial.T 1)
  have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  let φ : Polynomial (LaurentPolynomial k) →ₐ[LaurentPolynomial k] SqRing k :=
    Polynomial.aeval (sqT k 1)
  have hg_eval : φ g = 0 := by
    simp only [φ, g, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    apply (sqToL k).injective
    simp only [map_sub, map_pow, map_zero, algebraMap_sqRing_eq]
    change LaurentPolynomial.T 1 ^ 2 - sqAlgHom k (LaurentPolynomial.T 1) = 0
    rw [sqAlgHom_T, sq, ← LaurentPolynomial.T_add]
    norm_num
  have hker : RingHom.ker φ.toRingHom = Ideal.span {g} := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hdiv := Polynomial.modByMonic_add_div f g
      set r := f %ₘ g
      have hr_deg : r.natDegree < 2 := by
        have hlt := Polynomial.degree_modByMonic_lt f hg_monic
        have hgd : g.degree = (2 : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero]
          have : g.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
          simp [this]
        rw [hgd] at hlt
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [Polynomial.degree_eq_natDegree hr0] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
        refine Polynomial.ext fun i => ?_
        match i with
        | 0 => simp
        | 1 => simp
        | i + 2 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X, zero_add]
          simp
      have hr_eval : φ r = 0 := by
        have h := congrArg φ hdiv
        rw [map_add, map_mul, hg_eval, zero_mul, add_zero] at h
        exact h.trans hf
      have hab : sqAlgHom k (r.coeff 0) + sqAlgHom k (r.coeff 1) * LaurentPolynomial.T 1 = 0 := by
        rw [hr_eq] at hr_eval
        have h : sqToL k (φ (Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X)) =
            0 := congrArg (sqToL k) hr_eval
        simp only [φ, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h
        exact h
      have ha0 : r.coeff 0 = 0 := by
        apply LaurentPolynomial.ext
        intro m
        have h := congrArg (fun p : LaurentPolynomial k => p.coeff (2 * m)) hab
        rw [sqAlgHom_linear_coeff_even] at h
        exact h
      have hb0 : r.coeff 1 = 0 := by
        apply LaurentPolynomial.ext
        intro m
        have h := congrArg (fun p : LaurentPolynomial k => p.coeff (2 * m + 1)) hab
        rw [sqAlgHom_linear_coeff_odd] at h
        exact h
      have hr0 : r = 0 := by rw [hr_eq, ha0, hb0]; simp
      rw [hr0, zero_add] at hdiv
      rw [← hdiv, Ideal.mem_span_singleton]
      exact dvd_mul_right g _
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hg_eval
  have hsurj : Function.Surjective φ := by
    intro p
    rcases sqAlgHom_decomp k (sqToL k p) with ⟨a, b, hab⟩
    refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X, ?_⟩
    apply (sqToL k).injective
    simp only [φ, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hab.symm
  let e : (Polynomial (LaurentPolynomial k) ⧸ Ideal.span {g}) ≃ₐ[LaurentPolynomial k]
      SqRing k :=
    (Ideal.quotientEquivAlgOfEq (LaurentPolynomial k) hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have : Algebra.FinitePresentation (LaurentPolynomial k)
      (Polynomial (LaurentPolynomial k) ⧸ Ideal.span {g}) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton g)
  let e' : @AlgEquiv (LaurentPolynomial k)
      (Polynomial (LaurentPolynomial k) ⧸ Ideal.span {g}) (SqRing k)
      CommRing.toCommSemiring CommRing.toCommSemiring.toSemiring
      CommRing.toCommSemiring.toSemiring
      (Ideal.Quotient.algebra (LaurentPolynomial k)) (instAlgebraLaurentSqRing k) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := e.map_mul'
      map_add' := e.map_add'
      commutes' := e.commutes' }
  exact @Algebra.FinitePresentation.equiv (LaurentPolynomial k)
    (Polynomial (LaurentPolynomial k) ⧸ Ideal.span {g}) (SqRing k)
    _ _ _ _ _ _ e'

private lemma mu2Proj_fppf (k : Type) [Field k] : IsFppf (mu2Proj k) := by
  have := isAffineHom_of_isAffine (mu2Proj k)
  exact ⟨mu2Proj_flat k, mu2Proj_surjective k, mu2Proj_lfp k, inferInstance, inferInstance⟩

/-! ### Part 5: Right `μ₂`-action on `P = Spec (SqRing k)` and shear isomorphism -/

private def mu2RActMonHom (k : Type) [Field k] :
    Multiplicative ℤ →* TensorProduct k (SqRing k) (Mu2Ring k) where
  toFun n :=
    sqT k (Multiplicative.toAdd n) ⊗ₜ[k]
      (AddMonoidAlgebra.single ((Multiplicative.toAdd n : ℤ) : ZMod 2) (1 : k))
  map_one' := by
    change sqT k 0 ⊗ₜ[k] (AddMonoidAlgebra.single (0 : ZMod 2) (1 : k)) = 1
    rw [sqT_zero, ← AddMonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
  map_mul' a b := by
    rw [toAdd_mul]
    change sqT k (Multiplicative.toAdd a + Multiplicative.toAdd b) ⊗ₜ[k]
      (AddMonoidAlgebra.single ((Multiplicative.toAdd a + Multiplicative.toAdd b : ℤ) : ZMod 2)
        (1 : k)) = _
    rw [sqT_add, Int.cast_add, Algebra.TensorProduct.tmul_mul_tmul,
      AddMonoidAlgebra.single_mul_single, mul_one]

private def mu2RActAlgHom (k : Type) [Field k] :
    SqRing k →ₐ[k] TensorProduct k (SqRing k) (Mu2Ring k) :=
  (AddMonoidAlgebra.lift k (TensorProduct k (SqRing k) (Mu2Ring k)) ℤ (mu2RActMonHom k)).comp
    (sqToL k).toAlgHom

private lemma mu2RActAlgHom_T (k : Type) [Field k] (n : ℤ) :
    mu2RActAlgHom k (sqT k n) =
      sqT k n ⊗ₜ[k] (AddMonoidAlgebra.single (n : ZMod 2) (1 : k)) := by
  unfold mu2RActAlgHom
  change AddMonoidAlgebra.lift k _ ℤ (mu2RActMonHom k) (LaurentPolynomial.T n) = _
  rw [lift_T]
  rfl

private def mu2RAct (k : Type) [Field k] :
    pullback (mu2PHom k) (mu2Hom k) ⟶ Spec (CommRingCat.of (SqRing k)) :=
  (pullbackSpecIso k (SqRing k) (Mu2Ring k)).hom ≫
    Spec.map (CommRingCat.ofHom (mu2RActAlgHom k).toRingHom)

private lemma toRingHom_mu2RAct {k : Type} [Field k] {Z : Scheme}
    (p : Z ⟶ Spec (CommRingCat.of (SqRing k))) (g : Z ⟶ Mu2 k)
    (hp : p ≫ mu2PHom k = g ≫ mu2Hom k) (n : ℤ) :
    (toRingHom (pullback.lift p g hp ≫ mu2RAct k)).hom (sqT k n) =
      (toRingHom p).hom (sqT k n) *
        (toRingHom g).hom (AddMonoidAlgebra.single (n : ZMod 2) 1) := by
  unfold mu2RAct
  rw [← Category.assoc, toRingHom_comp_specMap]
  change (toRingHom (pullback.lift p g hp ≫
    (pullbackSpecIso k (SqRing k) (Mu2Ring k)).hom)).hom ((mu2RActAlgHom k) (sqT k n)) = _
  rw [mu2RActAlgHom_T]
  exact toRingHom_pullback_lift_tmul p g hp _ _

private lemma mu2RActAlgHom_algebraMap (k : Type) [Field k] (r : LaurentPolynomial k) :
    mu2RActAlgHom k (algebraMap (LaurentPolynomial k) (SqRing k) r) =
      algebraMap (LaurentPolynomial k) (SqRing k) r ⊗ₜ[k] (1 : Mu2Ring k) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, TensorProduct.add_tmul]
  | C_mul_T n a =>
    have hsq : algebraMap (LaurentPolynomial k) (SqRing k)
        (LaurentPolynomial.C a * LaurentPolynomial.T n) =
        algebraMap k (SqRing k) a * sqT k (2 * n) := by
      apply (sqToL k).injective
      rw [algebraMap_sqRing_eq, map_mul (sqAlgHom k), sqAlgHom_C, sqAlgHom_T]
      rfl
    rw [hsq, map_mul, (mu2RActAlgHom k).commutes, mu2RActAlgHom_T]
    have hz : ((2 * n : ℤ) : ZMod 2) = 0 := by
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    rw [hz, ← AddMonoidAlgebra.one_def, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
      Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.algebraMap_eq_smul_one, mul_one]

private lemma mu2RAct_proj (k : Type) [Field k] :
    mu2RAct k ≫ mu2Proj k = pullback.fst (mu2PHom k) (mu2Hom k) ≫ mu2Proj k := by
  unfold mu2RAct
  rw [Category.assoc, ← Spec.map_comp, ← pullbackSpecIso_hom_fst, Category.assoc, ← Spec.map_comp]
  apply congrArg ((pullbackSpecIso k (SqRing k) (Mu2Ring k)).hom ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun r => ?_
  exact mu2RActAlgHom_algebraMap k r

private lemma mu2RAct_hom (k : Type) [Field k] :
    mu2RAct k ≫ mu2PHom k = pullback.fst (mu2PHom k) (mu2Hom k) ≫ mu2PHom k := by
  calc
    mu2RAct k ≫ mu2PHom k = mu2RAct k ≫ (mu2Proj k ≫ torus1Hom k) := by
      rw [mu2Proj_hom k]
    _ = (mu2RAct k ≫ mu2Proj k) ≫ torus1Hom k := by
      rw [Category.assoc]
    _ = (pullback.fst (mu2PHom k) (mu2Hom k) ≫ mu2Proj k) ≫ torus1Hom k := by
      rw [mu2RAct_proj]
    _ = pullback.fst (mu2PHom k) (mu2Hom k) ≫ mu2PHom k := by
      rw [Category.assoc, mu2Proj_hom k]

private lemma toRingHom_mu2RAct_C {k : Type} [Field k] {Z : Scheme}
    (p : Z ⟶ Spec (CommRingCat.of (SqRing k))) (g : Z ⟶ Mu2 k)
    (hp : p ≫ mu2PHom k = g ≫ mu2Hom k) (c : k) :
    (toRingHom (pullback.lift p g hp ≫ mu2RAct k)).hom (sqC k c) =
      (toRingHom p).hom (sqC k c) := by
  have h1 : (pullback.lift p g hp ≫ mu2RAct k) ≫ mu2PHom k = p ≫ mu2PHom k := by
    rw [Category.assoc, mu2RAct_hom, ← Category.assoc, pullback.lift_fst]
  have h := congrArg (fun φ => φ.hom c)
    (toRingHom_comp_specMap (pullback.lift p g hp ≫ mu2RAct k)
      (CommRingCat.ofHom (algebraMap k (SqRing k))))
  have h2 := congrArg (fun φ => φ.hom c)
    (toRingHom_comp_specMap p (CommRingCat.ofHom (algebraMap k (SqRing k))))
  rw [h1] at h
  exact h.symm.trans h2

private lemma sqRing_ringHom_ext {k : Type} [Field k] {A : Type} [CommRing A]
    {f g : SqRing k →+* A}
    (hc : ∀ a : k, f (sqC k a) = g (sqC k a))
    (ht : ∀ n : ℤ, f (sqT k n) = g (sqT k n)) :
    f = g := by
  refine RingHom.ext fun p => ?_
  have h : f.comp (sqToL k).symm.toRingHom = g.comp (sqToL k).symm.toRingHom :=
    laurent_ringHom_ext hc ht
  exact congrArg (fun φ => φ (sqToL k p)) h

/-! ### Shear isomorphism: `P ×_k μ₂ ≅ P ×_X P` -/

private lemma tmul_slide {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) (y : S) :
    algebraMap R S r ⊗ₜ[R] y = (1 : S) ⊗ₜ[R] (algebraMap R S r * y) := by
  rw [← mul_one (algebraMap R S r), ← Algebra.smul_def, TensorProduct.smul_tmul,
    Algebra.smul_def, Algebra.smul_def, mul_one]

private def tensorLiftRingHom {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    TensorProduct R A B →+* C :=
  (Algebra.TensorProduct.lift f g (fun _ _ => mul_comm _ _)).toRingHom

private lemma tensorLiftRingHom_tmul {R A B C : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (a : A) (b : B) :
    tensorLiftRingHom f g (a ⊗ₜ[R] b) = f a * g b :=
  Algebra.TensorProduct.lift_tmul f g (fun _ _ => mul_comm _ _) a b

private def shearFwd (k : Type) [Field k] :
    TensorProduct (LaurentPolynomial k) (SqRing k) (SqRing k) →+*
      TensorProduct k (SqRing k) (Mu2Ring k) :=
  tensorLiftRingHom
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom
      commutes' := fun _ => rfl }
    { toRingHom := (mu2RActAlgHom k).toRingHom
      commutes' := mu2RActAlgHom_algebraMap k }

private lemma shearFwd_tmul (k : Type) [Field k] (p q : SqRing k) :
    shearFwd k (p ⊗ₜ[LaurentPolynomial k] q) =
      (p ⊗ₜ[k] (1 : Mu2Ring k)) * mu2RActAlgHom k q := by
  unfold shearFwd
  exact tensorLiftRingHom_tmul _ _ p q

private def shearBwdRMon (k : Type) [Field k] :
    Multiplicative (ZMod 2) →* TensorProduct (LaurentPolynomial k) (SqRing k) (SqRing k) where
  toFun a :=
    if Multiplicative.toAdd a = 0 then (1 : SqRing k) ⊗ₜ[LaurentPolynomial k] (1 : SqRing k)
    else sqT k (-1) ⊗ₜ[LaurentPolynomial k] sqT k 1
  map_one' := by
    simp [Algebra.TensorProduct.one_def]
  map_mul' a b := by
    rw [toAdd_mul]
    generalize Multiplicative.toAdd a = ha
    generalize Multiplicative.toAdd b = hb
    fin_cases ha <;> fin_cases hb
    · change (if (0 : ZMod 2) + 0 = 0 then _ else _) =
        (if (0 : ZMod 2) = 0 then _ else _) * (if (0 : ZMod 2) = 0 then _ else _)
      rw [if_pos (by decide), if_pos rfl, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    · change (if (0 : ZMod 2) + 1 = 0 then _ else _) =
        (if (0 : ZMod 2) = 0 then _ else _) * (if (1 : ZMod 2) = 0 then _ else _)
      rw [if_neg (by decide), if_pos rfl, if_neg (by decide), Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul]
    · change (if (1 : ZMod 2) + 0 = 0 then _ else _) =
        (if (1 : ZMod 2) = 0 then _ else _) * (if (0 : ZMod 2) = 0 then _ else _)
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one]
    · change (if (1 : ZMod 2) + 1 = 0 then _ else _) =
        (if (1 : ZMod 2) = 0 then _ else _) * (if (1 : ZMod 2) = 0 then _ else _)
      rw [if_pos (by decide), if_neg (by decide), Algebra.TensorProduct.tmul_mul_tmul]
      have h1 : sqT k (-1) * sqT k (-1) =
          algebraMap (LaurentPolynomial k) (SqRing k) (LaurentPolynomial.T (-1)) := by
        apply (sqToL k).injective
        rw [algebraMap_sqRing_eq, sqAlgHom_T]
        change LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
          LaurentPolynomial.T (2 * -1)
        rw [← LaurentPolynomial.T_add]
        norm_num
      have h2 : sqT k 1 * sqT k 1 =
          algebraMap (LaurentPolynomial k) (SqRing k) (LaurentPolynomial.T 1) := by
        apply (sqToL k).injective
        rw [algebraMap_sqRing_eq, sqAlgHom_T]
        change LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
          LaurentPolynomial.T (2 * 1)
        rw [← LaurentPolynomial.T_add]
        norm_num
      rw [h1, h2, tmul_slide, ← map_mul, ← LaurentPolynomial.T_add]
      norm_num

private def shearBwd (k : Type) [Field k] :
    TensorProduct k (SqRing k) (Mu2Ring k) →+*
      TensorProduct (LaurentPolynomial k) (SqRing k) (SqRing k) :=
  tensorLiftRingHom
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom
      commutes' := fun _ => rfl }
    (AddMonoidAlgebra.lift k (TensorProduct (LaurentPolynomial k) (SqRing k) (SqRing k))
      (ZMod 2) (shearBwdRMon k))

private lemma shearBwd_tmul_single (k : Type) [Field k] (p : SqRing k) (x : ZMod 2) (c : k) :
    shearBwd k (p ⊗ₜ[k] AddMonoidAlgebra.single x c) =
      (p ⊗ₜ[LaurentPolynomial k] (1 : SqRing k)) *
        ((sqC k c ⊗ₜ[LaurentPolynomial k] (1 : SqRing k)) *
          (if x = 0 then (1 : SqRing k) ⊗ₜ[LaurentPolynomial k] (1 : SqRing k)
           else sqT k (-1) ⊗ₜ[LaurentPolynomial k] sqT k 1)) := by
  unfold shearBwd
  rw [tensorLiftRingHom_tmul]
  change (p ⊗ₜ[LaurentPolynomial k] (1 : SqRing k)) *
      (AddMonoidAlgebra.lift k _ (ZMod 2) (shearBwdRMon k) (AddMonoidAlgebra.single x c)) = _
  rw [AddMonoidAlgebra.lift_single]
  congr 1
  rw [Algebra.smul_def]
  rfl

private lemma shearBwd_comp_shearFwd (k : Type) [Field k] :
    (shearBwd k).comp (shearFwd k) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [RingHom.comp_apply, map_add, RingHom.id_apply] at hx hy ⊢
    rw [hx, hy]
  | tmul p q =>
    change shearBwd k (shearFwd k (p ⊗ₜ[LaurentPolynomial k] q)) = p ⊗ₜ[LaurentPolynomial k] q
    rw [shearFwd_tmul, map_mul]
    have hbp : shearBwd k (p ⊗ₜ[k] (1 : Mu2Ring k)) = p ⊗ₜ[LaurentPolynomial k] (1 : SqRing k) := by
      rw [AddMonoidAlgebra.one_def, shearBwd_tmul_single]
      simp [sqC, sqToL, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hbp]
    suffices hbq : shearBwd k (mu2RActAlgHom k q) = (1 : SqRing k) ⊗ₜ[LaurentPolynomial k] q by
      rw [hbq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hq_eq : q = (sqToL k).symm (sqToL k q) := rfl
    rw [hq_eq]
    generalize sqToL k q = ql
    induction ql using LaurentPolynomial.induction_on' with
    | add u v hu hv =>
      change shearBwd k (mu2RActAlgHom k ((sqToL k).symm u + (sqToL k).symm v)) =
        (1 : SqRing k) ⊗ₜ[LaurentPolynomial k] ((sqToL k).symm u + (sqToL k).symm v)
      rw [map_add, map_add, hu, hv, TensorProduct.tmul_add]
    | C_mul_T n c =>
      change shearBwd k (mu2RActAlgHom k (sqC k c * sqT k n)) =
        (1 : SqRing k) ⊗ₜ[LaurentPolynomial k] (sqC k c * sqT k n)
      have hsqC : sqC k c = algebraMap k (SqRing k) c := rfl
      rw [map_mul, hsqC, (mu2RActAlgHom k).commutes, mu2RActAlgHom_T,
        Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
        TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul,
        ← Algebra.algebraMap_eq_smul_one, one_mul,
        show (algebraMap k (SqRing k) c * sqT k n) = c • sqT k n by
          rw [Algebra.smul_def],
        TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        shearBwd_tmul_single]
      have hC_slide : sqC k c ⊗ₜ[LaurentPolynomial k] (1 : SqRing k) =
          (1 : SqRing k) ⊗ₜ[LaurentPolynomial k] sqC k c := by
        have h1 : sqC k c =
            algebraMap (LaurentPolynomial k) (SqRing k) (LaurentPolynomial.C c) := by
          apply (sqToL k).injective
          rw [algebraMap_sqRing_eq]
          exact (sqAlgHom_C k c).symm
        rw [h1, tmul_slide, mul_one]
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hz : ((m + m : ℤ) : ZMod 2) = 0 := by
          have : (m + m : ℤ) = 2 * m := by omega
          rw [this]; push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul]
        rw [hz, if_pos rfl, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
          hC_slide]
        have hTm : sqT k (m + m) =
            algebraMap (LaurentPolynomial k) (SqRing k) (LaurentPolynomial.T m) := by
          apply (sqToL k).injective
          rw [algebraMap_sqRing_eq, sqAlgHom_T]
          change LaurentPolynomial.T (m + m) = LaurentPolynomial.T (2 * m)
          congr 1; omega
        have hT_slide : sqT k (m + m) ⊗ₜ[LaurentPolynomial k] (1 : SqRing k) =
            (1 : SqRing k) ⊗ₜ[LaurentPolynomial k] sqT k (m + m) := by
          rw [hTm, tmul_slide, mul_one]
        rw [hT_slide, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (sqT k (m + m)), hsqC]
        rw [Algebra.smul_def]
      · have ho : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        rw [ho, if_neg (by decide), Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have hmul_eq : sqT k (2 * m + 1) * (sqC k c * sqT k (-1)) =
            sqC k c * sqT k (2 * m) := by
          rw [mul_left_comm, ← sqT_add]
          congr 2; omega
        rw [hmul_eq]
        have hC_alg : sqC k c * sqT k (2 * m) =
            algebraMap (LaurentPolynomial k) (SqRing k)
              (LaurentPolynomial.C c * LaurentPolynomial.T m) := by
          apply (sqToL k).injective
          rw [algebraMap_sqRing_eq, map_mul (sqAlgHom k), sqAlgHom_C, sqAlgHom_T]
          rfl
        rw [hC_alg, tmul_slide, ← hC_alg, mul_assoc, ← sqT_add, hsqC, Algebra.smul_def]

private lemma shearFwd_comp_shearBwd (k : Type) [Field k] :
    (shearFwd k).comp (shearBwd k) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [RingHom.comp_apply, map_add, RingHom.id_apply] at hx hy ⊢
    rw [hx, hy]
  | tmul p q =>
    change shearFwd k (shearBwd k (p ⊗ₜ[k] q)) = p ⊗ₜ[k] q
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
    | single x c =>
      rw [shearBwd_tmul_single, map_mul, map_mul, shearFwd_tmul, shearFwd_tmul,
        map_one, mul_one, mul_one]
      have hsingle : AddMonoidAlgebra.single x c =
          algebraMap k (Mu2Ring k) c * AddMonoidAlgebra.single x (1 : k) := by
        rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      have hC : sqC k c ⊗ₜ[k] (1 : Mu2Ring k) =
          (1 : SqRing k) ⊗ₜ[k] algebraMap k (Mu2Ring k) c := by
        change algebraMap k (SqRing k) c ⊗ₜ[k] (1 : Mu2Ring k) = _
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      rw [hC, hsingle]
      fin_cases x
      · change p ⊗ₜ[k] 1 * ((1 : SqRing k) ⊗ₜ[k] algebraMap k (Mu2Ring k) c *
            shearFwd k (if (0 : ZMod 2) = 0 then _ else _)) =
          p ⊗ₜ[k] (algebraMap k (Mu2Ring k) c * AddMonoidAlgebra.single (0 : ZMod 2) 1)
        rw [if_pos rfl, shearFwd_tmul, map_one, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one, one_mul, mul_one, ← AddMonoidAlgebra.one_def, mul_one]
      · change p ⊗ₜ[k] 1 * ((1 : SqRing k) ⊗ₜ[k] algebraMap k (Mu2Ring k) c *
            shearFwd k (if (1 : ZMod 2) = 0 then _ else _)) = _
        rw [if_neg (by decide), shearFwd_tmul, mu2RActAlgHom_T,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← sqT_add,
          show (-1 + 1 : ℤ) = 0 by omega, sqT_zero,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one, one_mul]
        rfl

private lemma mu2_isIso_shear (k : Type) [Field k] :
    IsIso (pullback.lift (pullback.fst (mu2PHom k) (mu2Hom k)) (mu2RAct k)
      (mu2RAct_proj k).symm) := by
  set R := LaurentPolynomial k
  set S := SqRing k
  set e1 := pullbackSpecIso k S (Mu2Ring k)
  set e2 := pullbackSpecIso R S S
  set shear := pullback.lift (pullback.fst (mu2PHom k) (mu2Hom k)) (mu2RAct k)
    (mu2RAct_proj k).symm
  have hshear_eq : e1.inv ≫ shear ≫ e2.hom =
      Spec.map (CommRingCat.ofHom (shearFwd k)) := by
    have hcomp : (e1.inv ≫ shear) ≫ e2.hom = Spec.map (CommRingCat.ofHom (shearFwd k)) := by
      rw [← Iso.eq_comp_inv]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst, Category.assoc,
          pullbackSpecIso_inv_fst, ← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        refine RingHom.ext fun p => ?_
        change p ⊗ₜ[k] (1 : Mu2Ring k) = shearFwd k (p ⊗ₜ[R] (1 : S))
        rw [shearFwd_tmul, map_one, mul_one]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd,
          ← Spec.map_comp]
        unfold mu2RAct
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        refine RingHom.ext fun p => ?_
        change mu2RActAlgHom k p = shearFwd k ((1 : S) ⊗ₜ[R] p)
        rw [shearFwd_tmul, ← Algebra.TensorProduct.one_def, one_mul]
    simpa [Category.assoc] using hcomp
  have hiso_spec : IsIso (Spec.map (CommRingCat.ofHom (shearFwd k))) := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom (shearBwd k)), ?_, ?_⟩⟩
    · rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (shearFwd_comp_shearBwd k)
    · rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (shearBwd_comp_shearFwd k)
  rw [← hshear_eq] at hiso_spec
  have h_eq : shear = e1.hom ≫ (e1.inv ≫ shear ≫ e2.hom) ≫ e2.inv := by
    simp [Category.assoc]
  rw [h_eq]
  infer_instance

private def sqPrincipalBundle (k : Type) [Field k] :
    PrincipalGBundle k (mu2GroupScheme k) (Torus1 k) (torus1Hom k) where
  P := Spec (CommRingCat.of (SqRing k))
  pP := mu2PHom k
  proj := mu2Proj k
  proj_hom := mu2Proj_hom k
  proj_fppf := mu2Proj_fppf k
  rAct := mu2RAct k
  rAct_proj := mu2RAct_proj k
  rAct_one Z p h := by
    dsimp only [mu2GroupScheme] at h ⊢
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply sqRing_ringHom_ext
    · intro c
      exact toRingHom_mu2RAct_C p (p ≫ mu2PHom k ≫ mu2One k) h c
    · intro n
      rw [toRingHom_mu2RAct p (p ≫ mu2PHom k ≫ mu2One k) h n, ← Category.assoc,
        toRingHom_mu2One_single, mul_one]
  rAct_mul Z p g1 g2 hp hg h1 h2 := by
    dsimp only [mu2GroupScheme] at hp hg h1 h2 ⊢
    apply toRingHom_injective
    apply CommRingCat.hom_ext
    apply sqRing_ringHom_ext
    · intro c
      rw [toRingHom_mu2RAct_C _ _ h1 c, toRingHom_mu2RAct_C _ _ hp c,
        toRingHom_mu2RAct_C _ _ h2 c]
    · intro n
      rw [toRingHom_mu2RAct _ _ h1 n, toRingHom_mu2RAct _ _ hp n, toRingHom_mu2RAct _ _ h2 n,
        toRingHom_mu2Mul _ _ hg _, mul_assoc]
  isIso_shear := mu2_isIso_shear k

/-! ### Part 6: Parity obstruction in `LaurentPolynomial Ω` and main theorem -/

private lemma exists_shift_toLaurent {Ω : Type} [Field Ω] (w : LaurentPolynomial Ω) :
    ∃ (N : ℕ) (p : Polynomial Ω), LaurentPolynomial.T (N : ℤ) * w = Polynomial.toLaurent p := by
  induction w using LaurentPolynomial.induction_on' with
  | add u v hu hv =>
    rcases hu with ⟨N1, p1, hp1⟩
    rcases hv with ⟨N2, p2, hp2⟩
    refine ⟨N1 + N2, Polynomial.X ^ N2 * p1 + Polynomial.X ^ N1 * p2, ?_⟩
    rw [mul_add, map_add, map_mul, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow,
      ← hp1, ← hp2]
    have h1 : (LaurentPolynomial.T ((N1 + N2 : ℕ) : ℤ) : LaurentPolynomial Ω) =
        LaurentPolynomial.T (N2 : ℤ) * LaurentPolynomial.T (N1 : ℤ) := by
      rw [← LaurentPolynomial.T_add]
      congr 1; omega
    rw [h1]
    ring
  | C_mul_T n a =>
    refine ⟨n.natAbs, Polynomial.C a * Polynomial.X ^ (n.natAbs + n).toNat, ?_⟩
    have hnonneg : (0 : ℤ) ≤ (n.natAbs : ℤ) + n := by omega
    rw [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg hnonneg,
      ← mul_assoc, mul_comm (LaurentPolynomial.T (n.natAbs : ℤ)), mul_assoc,
      ← LaurentPolynomial.T_add]

private lemma no_sqrt_T1 {Ω : Type} [Field Ω] (w : LaurentPolynomial Ω) :
    w * w ≠ LaurentPolynomial.T 1 := by
  intro hw
  rcases exists_shift_toLaurent w with ⟨N, p, hp⟩
  have hpp : Polynomial.toLaurent (p * p) =
      Polynomial.toLaurent (Polynomial.X ^ (2 * N + 1) : Polynomial Ω) := by
    rw [map_mul, ← hp, Polynomial.toLaurent_X_pow]
    calc
      (LaurentPolynomial.T (N : ℤ) * w) * (LaurentPolynomial.T (N : ℤ) * w) =
          (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.T (N : ℤ)) * (w * w) := by ring
      _ = LaurentPolynomial.T ((N : ℤ) + (N : ℤ)) * LaurentPolynomial.T 1 := by
        rw [← LaurentPolynomial.T_add, hw]
      _ = LaurentPolynomial.T (((2 * N + 1 : ℕ) : ℤ)) := by
        rw [← LaurentPolynomial.T_add]
        congr 1; omega
  have hpoly : p * p = Polynomial.X ^ (2 * N + 1) := Polynomial.toLaurent_injective hpp
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hpoly
    exact (pow_ne_zero (2 * N + 1) Polynomial.X_ne_zero) hpoly.symm
  have hdeg : (p * p).natDegree = (Polynomial.X ^ (2 * N + 1) : Polynomial Ω).natDegree :=
    congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul hp0 hp0, Polynomial.natDegree_X_pow] at hdeg
  omega

private lemma spec_homEquiv_map {R S : CommRingCat} (φ : R ⟶ S) :
    Spec.homEquiv (Spec.map φ) = φ :=
  Spec.homEquiv.apply_symm_apply φ

private lemma fromSpecResidueField_comp_eq_one {k : Type} [Field k]
    {U : Scheme} (pU : U ⟶ SpecK k) (f : U ⟶ Torus1 k) (hf : f ≫ torus1Hom k = pU)
    (u0 : U) (hu0 : f u0 = (torus1One k) (⊥ : PrimeSpectrum k)) :
    U.fromSpecResidueField u0 ≫ f = (U.fromSpecResidueField u0 ≫ pU) ≫ torus1One k := by
  let ι : Spec (U.residueField u0) ⟶ U := U.fromSpecResidueField u0
  change ι ≫ f = (ι ≫ pU) ≫ torus1One k
  have h1 : ι ≫ f = Spec.map (Spec.homEquiv (ι ≫ f)) := by
    simp
  have h2 : (ι ≫ pU) ≫ torus1One k = Spec.map (Spec.homEquiv ((ι ≫ pU) ≫ torus1One k)) := by
    simp
  rw [h1, h2]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply laurent_ringHom_ext
  · intro c
    have hcomp : (ι ≫ f) ≫ torus1Hom k = ((ι ≫ pU) ≫ torus1One k) ≫ torus1Hom k := by
      rw [Category.assoc, hf, Category.assoc, torus1One_hom, Category.comp_id]
    have h := congrArg (fun m => (Spec.homEquiv m).hom c) hcomp
    have hL : (Spec.homEquiv ((ι ≫ f) ≫ torus1Hom k)).hom c =
        (Spec.homEquiv (ι ≫ f)).hom (LaurentPolynomial.C c) := by
      conv_lhs => rw [h1, ← Spec.map_comp, spec_homEquiv_map]
      rfl
    have hR : (Spec.homEquiv (((ι ≫ pU) ≫ torus1One k) ≫ torus1Hom k)).hom c =
        (Spec.homEquiv ((ι ≫ pU) ≫ torus1One k)).hom (LaurentPolynomial.C c) := by
      conv_lhs => rw [h2, ← Spec.map_comp, spec_homEquiv_map]
      rfl
    rw [← hL, ← hR, h]
  · intro n
    have hker : RingHom.ker (Spec.homEquiv (ι ≫ f)).hom =
        RingHom.ker (torus1OneAlgHom k).toRingHom := by
      let s0 : ↥(Spec (U.residueField u0)) := (⊥ : PrimeSpectrum (U.residueField u0))
      have hpt : (Spec.map (Spec.homEquiv (ι ≫ f))).base s0 =
          (torus1One k).base (⊥ : PrimeSpectrum k) := by
        have hpt0 : (Spec.map (Spec.homEquiv (ι ≫ f))) s0 =
            (torus1One k) (⊥ : PrimeSpectrum k) := by
          rw [← h1]
          change f (U.fromSpecResidueField u0 s0) = (torus1One k) (⊥ : PrimeSpectrum k)
          rw [Scheme.fromSpecResidueField_apply, hu0]
        exact hpt0
      unfold torus1One at hpt
      rw [Spec.map_base, Spec.map_base] at hpt
      have hideal := congrArg PrimeSpectrum.asIdeal hpt
      change Ideal.comap (Spec.homEquiv (ι ≫ f)).hom
          (⊥ : PrimeSpectrum (U.residueField u0)).asIdeal =
        Ideal.comap (torus1OneAlgHom k).toRingHom (⊥ : PrimeSpectrum k).asIdeal at hideal
      simpa [RingHom.ker_eq_comap_bot] using hideal
    have hT1 : (Spec.homEquiv (ι ≫ f)).hom (LaurentPolynomial.T 1) = 1 := by
      have hmem : LaurentPolynomial.T (1 : ℤ) - 1 ∈
          RingHom.ker (torus1OneAlgHom k).toRingHom := by
        rw [RingHom.mem_ker, map_sub, map_one]
        change (torus1OneAlgHom k) (LaurentPolynomial.T 1) - 1 = 0
        have : (torus1OneAlgHom k) (LaurentPolynomial.T 1) = 1 := by
          unfold torus1OneAlgHom
          rw [lift_T]
          rfl
        rw [this, sub_self]
      rw [← hker, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
      exact hmem
    have hTm1 : (Spec.homEquiv (ι ≫ f)).hom (LaurentPolynomial.T (-1)) = 1 := by
      have hmul : (Spec.homEquiv (ι ≫ f)).hom (LaurentPolynomial.T 1) *
          (Spec.homEquiv (ι ≫ f)).hom (LaurentPolynomial.T (-1)) = 1 := by
        rw [← map_mul, ← LaurentPolynomial.T_add]
        simp
      rw [hT1, one_mul] at hmul
      exact hmul
    have hTn : (Spec.homEquiv (ι ≫ f)).hom (LaurentPolynomial.T n) = 1 := by
      induction n using Int.induction_on with
      | zero => simp
      | succ m hm =>
        rw [LaurentPolynomial.T_add, map_mul, hm, hT1, mul_one]
      | pred m hm =>
        rw [show (-(m : ℤ) - 1) = -(m : ℤ) + (-1) by omega, LaurentPolynomial.T_add, map_mul,
          hm, hTm1, mul_one]
    have hTn2 : (Spec.homEquiv ((ι ≫ pU) ≫ torus1One k)).hom (LaurentPolynomial.T n) = 1 := by
      have h1' : (torus1OneAlgHom k) (LaurentPolynomial.T n) = 1 := by
        unfold torus1OneAlgHom
        rw [lift_T]
        rfl
      have hcomp : (ι ≫ pU) ≫ torus1One k =
          Spec.map (CommRingCat.ofHom (torus1OneAlgHom k).toRingHom ≫ Spec.homEquiv (ι ≫ pU)) := by
        rw [Spec.map_comp]
        simp [torus1One]
      rw [hcomp, spec_homEquiv_map]
      change (Spec.homEquiv (ι ≫ pU)).hom ((torus1OneAlgHom k) (LaurentPolynomial.T n)) = 1
      rw [h1', map_one]
    rw [hTn, hTn2]

private lemma no_equivariant_lift_from_point {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {U : Scheme} (pU : U ⟶ SpecK k) (actU : Torus1Action k U pU)
    (f : U ⟶ Torus1 k) (hf : f ≫ torus1Hom k = pU)
    (heq : IsTorus1Equivariant k actU (torus1LeftAction k) f hf)
    (g : U ⟶ Spec (CommRingCat.of (SqRing k))) (hg_proj : g ≫ mu2Proj k = f)
    (ι : Spec (CommRingCat.of Ω) ⟶ U)
    (hιpU : ι ≫ pU = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (hιf : ι ≫ f = (ι ≫ pU) ≫ torus1One k) : False := by
  set Z := pullback (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  have hZ_cond : pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≫
      torus1Hom k = (pullback.snd _ _ ≫ ι) ≫ pU := by
    rw [Category.assoc, hιpU, pullback.condition]
  have hZ_cond2 : pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≫
      torus1Hom k = ((pullback.snd _ _ ≫ ι) ≫ f) ≫ torus1Hom k := by
    rw [Category.assoc, hf, hZ_cond]
  let γ : Z ⟶ U := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ι) hZ_cond ≫ actU.act
  have hγf : γ ≫ f =
      pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) := by
    have h1 := heq Z (pullback.fst _ _) (pullback.snd _ _ ≫ ι) hZ_cond hZ_cond2
    change γ ≫ f = _
    rw [show γ ≫ f = pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ι) hZ_cond ≫
        actU.act ≫ f by simp [γ, Category.assoc], h1]
    change pullback.lift (pullback.fst _ _) ((pullback.snd _ _ ≫ ι) ≫ f) hZ_cond2 ≫
        torus1Mul k = _
    have h2 : (pullback.snd _ _ ≫ ι) ≫ f =
        pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≫
          torus1Hom k ≫ torus1One k := by
      rw [Category.assoc, hιf, ← Category.assoc, hιpU, ← pullback.condition, Category.assoc]
    have h3 := torus1Mul_right_one k
      (pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      (by rw [Category.assoc, Category.assoc, torus1One_hom, Category.comp_id])
    have hlift :
        pullback.lift (pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
          ((pullback.snd _ _ ≫ ι) ≫ f) hZ_cond2 =
        pullback.lift (pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
          (pullback.fst (torus1Hom k) (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≫
            torus1Hom k ≫ torus1One k)
          (by rw [Category.assoc, Category.assoc, torus1One_hom, Category.comp_id]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, h2]
    rw [hlift]
    exact h3
  let h : Spec (CommRingCat.of (TensorProduct k (LaurentPolynomial k) Ω)) ⟶
      Spec (CommRingCat.of (SqRing k)) :=
    (pullbackSpecIso k (LaurentPolynomial k) Ω).inv ≫ γ ≫ g
  have hh_proj : h ≫ mu2Proj k =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom :
          LaurentPolynomial k →+* TensorProduct k (LaurentPolynomial k) Ω)) := by
    calc
      h ≫ mu2Proj k = (pullbackSpecIso k (LaurentPolynomial k) Ω).inv ≫ γ ≫ (g ≫ mu2Proj k) := by
        simp [h, Category.assoc]
      _ = (pullbackSpecIso k (LaurentPolynomial k) Ω).inv ≫ (γ ≫ f) := by
        rw [hg_proj]
      _ = (pullbackSpecIso k (LaurentPolynomial k) Ω).inv ≫ pullback.fst _ _ := by
        rw [hγf]
      _ = _ := pullbackSpecIso_inv_fst k (LaurentPolynomial k) Ω
  let evL : LaurentPolynomial k →ₐ[k] LaurentPolynomial Ω :=
    AddMonoidAlgebra.lift k (LaurentPolynomial Ω) ℤ
      { toFun := fun n => LaurentPolynomial.T (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun a b => by rw [toAdd_mul, LaurentPolynomial.T_add] }
  let evR : Ω →ₐ[k] LaurentPolynomial Ω :=
    { toRingHom := LaurentPolynomial.C
      commutes' := fun _ => rfl }
  let ev : TensorProduct k (LaurentPolynomial k) Ω →ₐ[k] LaurentPolynomial Ω :=
    Algebra.TensorProduct.lift evL evR (fun _ _ => mul_comm _ _)
  let Φ : SqRing k →+* LaurentPolynomial Ω :=
    ev.toRingHom.comp (Spec.homEquiv h).hom
  have hΦ_sq : Φ (sqT k 2) = LaurentPolynomial.T 1 := by
    have hcomp : (Spec.homEquiv h).hom.comp (algebraMap (LaurentPolynomial k) (SqRing k)) =
        Algebra.TensorProduct.includeLeftRingHom := by
      have hspec : Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial k) (SqRing k)) ≫
          Spec.homEquiv h) =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeftRingHom :
              LaurentPolynomial k →+* TensorProduct k (LaurentPolynomial k) Ω)) := by
        rw [Spec.map_comp]
        simpa using hh_proj
      have h' := congrArg Spec.homEquiv hspec
      simpa using congrArg CommRingCat.Hom.hom h'
    have hT2 : sqT k 2 =
        algebraMap (LaurentPolynomial k) (SqRing k) (LaurentPolynomial.T 1) := by
      apply (sqToL k).injective
      rw [algebraMap_sqRing_eq, sqAlgHom_T]
      change LaurentPolynomial.T 2 = LaurentPolynomial.T (2 * 1)
      norm_num
    rw [hT2]
    change ev ((Spec.homEquiv h).hom (algebraMap (LaurentPolynomial k) (SqRing k)
      (LaurentPolynomial.T 1))) = _
    have h1 := congrArg (fun ψ => ψ (LaurentPolynomial.T 1)) hcomp
    change (Spec.homEquiv h).hom (algebraMap (LaurentPolynomial k) (SqRing k)
      (LaurentPolynomial.T 1)) = (LaurentPolynomial.T 1) ⊗ₜ[k] (1 : Ω) at h1
    rw [h1]
    change evL (LaurentPolynomial.T 1) * evR 1 = LaurentPolynomial.T 1
    rw [map_one, mul_one]
    exact lift_T _ 1
  have hww : Φ (sqT k 1) * Φ (sqT k 1) = LaurentPolynomial.T 1 := by
    rw [← map_mul, ← sqT_add]
    exact hΦ_sq
  exact no_sqrt_T1 (Φ (sqT k 1)) hww

theorem main_proof :
    ∀ (k : Type) [Field k],
      ∃ (G : AlgGroupScheme k) (X : Scheme) (pX : X ⟶ SpecK k)
        (actX : Torus1Action k X pX) (P : PrincipalGBundle k G X pX),
        ¬ ∃ (U : Scheme) (pU : U ⟶ SpecK k) (actU : Torus1Action k U pU)
            (f : U ⟶ X) (hf : f ≫ pX = pU),
            IsTorus1Equivariant k actU actX f hf ∧
            IsFppf f ∧
            IsTrivialPullback k G P pU f := by
  intro k _
  refine ⟨mu2GroupScheme k, Torus1 k, torus1Hom k, torus1LeftAction k, sqPrincipalBundle k, ?_⟩
  rintro ⟨U, pU, actU, f, hf, heq, hfppf, htriv⟩
  rcases htriv with ⟨e, he_fst, _⟩
  dsimp only [sqPrincipalBundle, mu2GroupScheme] at e he_fst
  let s0 : U ⟶ pullback pU (mu2Hom k) :=
    pullback.lift (𝟙 U) (pU ≫ mu2One k) (by
      rw [Category.id_comp, Category.assoc, mu2One_hom, Category.comp_id])
  let g : U ⟶ Spec (CommRingCat.of (SqRing k)) := s0 ≫ e.inv ≫ pullback.fst (mu2Proj k) f
  have hg_proj : g ≫ mu2Proj k = f := by
    calc
      g ≫ mu2Proj k = s0 ≫ e.inv ≫ (pullback.fst (mu2Proj k) f ≫ mu2Proj k) := by
        simp [g, Category.assoc]
      _ = s0 ≫ e.inv ≫ (pullback.snd (mu2Proj k) f ≫ f) := by
        rw [pullback.condition]
      _ = s0 ≫ (e.inv ≫ e.hom) ≫ pullback.fst pU (mu2Hom k) ≫ f := by
        rw [← he_fst]; simp [Category.assoc]
      _ = (s0 ≫ pullback.fst pU (mu2Hom k)) ≫ f := by
        simp [Category.assoc]
      _ = f := by
        rw [pullback.lift_fst, Category.id_comp]
  have hsurj : Function.Surjective f := (surjective_iff f).mp hfppf.2.1
  obtain ⟨u0, hu0⟩ := hsurj ((torus1One k) (⊥ : PrimeSpectrum k))
  let Ω := U.residueField u0
  let ι : Spec Ω ⟶ U := U.fromSpecResidueField u0
  have hιf : ι ≫ f = (ι ≫ pU) ≫ torus1One k :=
    fromSpecResidueField_comp_eq_one pU f hf u0 hu0
  have hιpU : ι ≫ pU = Spec.map (Spec.homEquiv (ι ≫ pU)) := by
    simp
  exact @no_equivariant_lift_from_point k Ω _ _ (Spec.homEquiv (ι ≫ pU)).hom.toAlgebra
    U pU actU f hf heq g hg_proj ι hιpU hιf

end

end OMA_mo_64852_Proof

theorem OMA.solution : type_of% @OMA.S_mo_64852.main :=
  OMA_mo_64852_Proof.main_proof
