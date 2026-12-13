import OMAStatements.S_mo_240385

/-!
# Proof of MathOverflow #240385

Source: https://mathoverflow.net/questions/240385
Credit: @Andyi955

We prove that for every commutative ring `k` and every small dg-category `A` over `k`
(specializing to cochain complexes of `k`-modules when `A = k`), Keller's bar resolution
`B(M)` of any right `A`-dg-module `M` is a right `A`-dg-module equipped with a right
`A`-linear quasi-isomorphism `η_M : B(M) → M` (via an explicit contracting homotopy of
underlying `k`-complexes), that `B(-)` defines a strict dg-functor on the dg-category of
right `A`-dg-modules, and that `η : B ⇒ Id` is a natural transformation of dg-functors.
-/

namespace OMA.P_mo_240385

open OMA.S_mo_240385
open scoped TensorProduct

section CochainHelpers

variable {k : Type} [CommRing k]

private lemma negOnePow_zsmul_zsmul {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) :
    (Int.negOnePow a : ℤ) • ((Int.negOnePow b : ℤ) • x) = (Int.negOnePow (a + b) : ℤ) • x := by
  rw [← mul_zsmul, ← Units.val_mul, Int.negOnePow_add]

private lemma negOnePow_sq_zsmul {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (Int.negOnePow a : ℤ) • ((Int.negOnePow a : ℤ) • x) = x := by
  rw [← mul_zsmul, ← Units.val_mul, ← Int.negOnePow_add,
    show a + a = 2 * a by omega, Int.negOnePow_even _ ⟨a, by omega⟩]
  simp

private lemma negOnePow_succ_zsmul {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (Int.negOnePow (a + 1) : ℤ) • x = -((Int.negOnePow a : ℤ) • x) := by
  rw [Int.negOnePow_succ, Units.val_neg, neg_zsmul]

private lemma negOnePow_sub_one_zsmul {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (Int.negOnePow (a - 1) : ℤ) • x = -((Int.negOnePow a : ℤ) • x) := by
  have h : a = (a - 1) + 1 := by omega
  conv_rhs => rw [h, negOnePow_succ_zsmul]
  rw [neg_neg]

private lemma smul_tmul_left {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (r : k) (u : U) (v : V) :
    (r • u) ⊗ₜ[k] v = r • (u ⊗ₜ[k] v) :=
  (TensorProduct.smul_tmul' r u v).symm

private lemma zsmul_tmul_left {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (z : ℤ) (u : U) (v : V) :
    (z • u) ⊗ₜ[k] v = z • (u ⊗ₜ[k] v) := by
  rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, smul_tmul_left]

private lemma zsmul_tmul_right {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (z : ℤ) (u : U) (v : V) :
    u ⊗ₜ[k] (z • v) = z • (u ⊗ₜ[k] v) := by
  rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul]

private lemma cochain_parity_of_mem (V : Cochain k) {n : ℤ} {x : V.carrier} (hx : x ∈ V.grade n) :
    V.parity x = (Int.negOnePow n : ℤ) • x := by
  change (DirectSum.toModule k ℤ V.carrier fun m =>
    (Int.negOnePow m : ℤ) • (V.grade m).subtype) (DirectSum.decompose V.grade x) = _
  rw [DirectSum.decompose_of_mem V.grade hx]
  have h1 : DirectSum.of (fun i => V.grade i) n ⟨x, hx⟩ =
      DirectSum.lof k ℤ (fun i => V.grade i) n ⟨x, hx⟩ := rfl
  rw [h1, DirectSum.toModule_lof]
  simp

private lemma cochain_parity_invol (V : Cochain k) (x : V.carrier) :
    V.parity (V.parity x) = x := by
  refine DirectSum.Decomposition.inductionOn V.grade ?_ ?_ ?_ x
  · simp
  · intro n ⟨y, hy⟩
    change V.parity (V.parity y) = y
    rw [cochain_parity_of_mem V hy, map_zsmul, cochain_parity_of_mem V hy, negOnePow_sq_zsmul]
  · intro u v hu hv
    simp [hu, hv]

private lemma cochain_parity_d (V : Cochain k) (x : V.carrier) :
    V.parity (V.d x) = -(V.d (V.parity x)) := by
  refine DirectSum.Decomposition.inductionOn V.grade ?_ ?_ ?_ x
  · simp
  · intro n ⟨y, hy⟩
    change V.parity (V.d y) = -(V.d (V.parity y))
    rw [cochain_parity_of_mem V hy, cochain_parity_of_mem V (V.d_grade n y hy),
      map_zsmul, negOnePow_succ_zsmul]
  · intro u v hu hv
    simp only [map_add, hu, hv]
    abel

private lemma cochain_d_parity (V : Cochain k) (x : V.carrier) :
    V.d (V.parity x) = -(V.parity (V.d x)) := by
  rw [cochain_parity_d, neg_neg]

private lemma cochain_parity_grade (V : Cochain k) {n : ℤ} {x : V.carrier} (hx : x ∈ V.grade n) :
    V.parity x ∈ V.grade n := by
  rw [cochain_parity_of_mem V hx]
  exact Submodule.smul_of_tower_mem _ _ hx

private lemma dgCat_parity_comp (A : DgCat k) {X Y Z : A.Obj}
    (g : (A.Hom Y Z).carrier) (f : (A.Hom X Y).carrier) :
    (A.Hom X Z).parity (A.comp g f) =
      A.comp ((A.Hom Y Z).parity g) ((A.Hom X Y).parity f) := by
  refine DirectSum.Decomposition.inductionOn (A.Hom Y Z).grade ?_ ?_ ?_ g
  · simp
  · intro p ⟨g', hg'⟩
    refine DirectSum.Decomposition.inductionOn (A.Hom X Y).grade ?_ ?_ ?_ f
    · simp
    · intro q ⟨f', hf'⟩
      change (A.Hom X Z).parity (A.comp g' f') =
        A.comp ((A.Hom Y Z).parity g') ((A.Hom X Y).parity f')
      rw [cochain_parity_of_mem _ (A.comp_grade hg' hf'),
        cochain_parity_of_mem _ hg', cochain_parity_of_mem _ hf',
        map_zsmul, map_zsmul, LinearMap.smul_apply, negOnePow_zsmul_zsmul, add_comm q p]
    · intro u v hu hv
      simp [hu, hv]
  · intro u v hu hv
    simp [hu, hv]

private lemma dgCat_d_comp_parity (A : DgCat k) {X Y Z : A.Obj}
    (g : (A.Hom Y Z).carrier) (f : (A.Hom X Y).carrier) :
    (A.Hom X Z).d (A.comp g f) =
      A.comp ((A.Hom Y Z).d g) f + A.comp ((A.Hom Y Z).parity g) ((A.Hom X Y).d f) := by
  refine DirectSum.Decomposition.inductionOn (A.Hom Y Z).grade ?_ ?_ ?_ g
  · simp
  · intro p ⟨g', hg'⟩
    change (A.Hom X Z).d (A.comp g' f) =
      A.comp ((A.Hom Y Z).d g') f + A.comp ((A.Hom Y Z).parity g') ((A.Hom X Y).d f)
    rw [A.d_comp hg', cochain_parity_of_mem _ hg', map_zsmul, LinearMap.smul_apply]
  · intro u v hu hv
    simp only [map_add, LinearMap.add_apply, hu, hv]
    abel

private lemma dgMod_parity_act {A : DgCat k} (M : RightDgMod k A) {X Y : A.Obj}
    (m : (M.obj Y).carrier) (a : (A.Hom X Y).carrier) :
    (M.obj X).parity (M.act m a) =
      M.act ((M.obj Y).parity m) ((A.Hom X Y).parity a) := by
  refine DirectSum.Decomposition.inductionOn (M.obj Y).grade ?_ ?_ ?_ m
  · simp
  · intro p ⟨m', hm'⟩
    refine DirectSum.Decomposition.inductionOn (A.Hom X Y).grade ?_ ?_ ?_ a
    · simp
    · intro q ⟨a', ha'⟩
      change (M.obj X).parity (M.act m' a') =
        M.act ((M.obj Y).parity m') ((A.Hom X Y).parity a')
      rw [cochain_parity_of_mem _ (M.act_grade hm' ha'),
        cochain_parity_of_mem _ hm', cochain_parity_of_mem _ ha',
        map_zsmul, map_zsmul, LinearMap.smul_apply, negOnePow_zsmul_zsmul, add_comm q p]
    · intro u v hu hv
      simp [hu, hv]
  · intro u v hu hv
    simp [hu, hv]

private lemma dgMod_d_act_parity {A : DgCat k} (M : RightDgMod k A) {X Y : A.Obj}
    (m : (M.obj Y).carrier) (a : (A.Hom X Y).carrier) :
    (M.obj X).d (M.act m a) =
      M.act ((M.obj Y).d m) a + M.act ((M.obj Y).parity m) ((A.Hom X Y).d a) := by
  refine DirectSum.Decomposition.inductionOn (M.obj Y).grade ?_ ?_ ?_ m
  · simp
  · intro p ⟨m', hm'⟩
    change (M.obj X).d (M.act m' a) =
      M.act ((M.obj Y).d m') a + M.act ((M.obj Y).parity m') ((A.Hom X Y).d a)
    rw [M.d_act hm', cochain_parity_of_mem _ hm', map_zsmul, LinearMap.smul_apply]
  · intro u v hu hv
    simp only [map_add, LinearMap.add_apply, hu, hv]
    abel

private lemma dgModHom_parity {A : DgCat k} {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f) (X : A.Obj) (x : (M.obj X).carrier) :
    (N.obj X).parity (f X x) = (Int.negOnePow n : ℤ) • f X ((M.obj X).parity x) := by
  refine DirectSum.Decomposition.inductionOn (M.obj X).grade ?_ ?_ ?_ x
  · simp
  · intro p ⟨y, hy⟩
    change (N.obj X).parity (f X y) = (Int.negOnePow n : ℤ) • f X ((M.obj X).parity y)
    rw [cochain_parity_of_mem _ (hf.1 X p y hy), cochain_parity_of_mem _ hy,
      map_zsmul, negOnePow_zsmul_zsmul]
  · intro u v hu hv
    simp [hu, hv, smul_add]

end CochainHelpers

section EvalHelpers

variable {k : Type} [CommRing k]

/-- Canonical linear inclusion into `BarLeftMod k A M (p + 1) Y` with its canonical `KMod` instances. -/
private noncomputable def blLof (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y Z : A.Obj) :
    (BarLeftMod k A M p Z).carrier ⊗[k] (A.Hom Y Z).carrier →ₗ[k]
      (BarLeftMod k A M (p + 1) Y).carrier :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.lof k A.Obj
    (fun Z => (BarLeftMod k A M p Z).carrier ⊗[k] (A.Hom Y Z).carrier) Z

/-- Canonical linear inclusion into `BarCol k A M p X` with its canonical instances. -/
private noncomputable def colLof (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) (Y : A.Obj) :
    (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier →ₗ[k] BarCol k A M p X :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.lof k A.Obj
    (fun Y => (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier) Y

/-- Canonical linear inclusion of column `p` into `BarResCarrier k A M X`. -/
private noncomputable def brColLof (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) :
    BarCol k A M p X →ₗ[k] BarResCarrier k A M X :=
  DirectSum.lof k ℕ (fun q => BarCol k A M q X) p

/-- Canonical linear inclusion into `BarResCarrier k A M X` with its canonical instances. -/
private noncomputable def brLof (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) (Y : A.Obj) :
    (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier →ₗ[k] BarResCarrier k A M X :=
  (brColLof A M X p).comp (colLof A M X p Y)

/-- Type-level view of `(M.obj Y).carrier` as `(BarLeftMod k A M 0 Y).carrier`. -/
private def toBlZero {A : DgCat k} {M : RightDgMod k A} {Y : A.Obj}
    (m : (M.obj Y).carrier) : (BarLeftMod k A M 0 Y).carrier := m

/-- Type-level view of `(BarLeftMod k A M 0 Y).carrier` as `(M.obj Y).carrier`. -/
private def ofBlZero {A : DgCat k} {M : RightDgMod k A} {Y : A.Obj}
    (m : (BarLeftMod k A M 0 Y).carrier) : (M.obj Y).carrier := m

private noncomputable def toCol {A : DgCat k} {M : RightDgMod k A} {X : A.Obj} {p : ℕ}
    {Z : Type} [AddCommGroup Z] [Module k Z]
    (φ : ∀ Y : A.Obj, (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier →ₗ[k] Z) :
    BarCol k A M p X →ₗ[k] Z :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k A.Obj Z φ

private noncomputable def toRes {A : DgCat k} {M : RightDgMod k A} {X : A.Obj}
    {Z : Type} [AddCommGroup Z] [Module k Z]
    (φ : ∀ p : ℕ, BarCol k A M p X →ₗ[k] Z) :
    BarResCarrier k A M X →ₗ[k] Z :=
  DirectSum.toModule k ℕ Z φ

private lemma toRes_brColLof {A : DgCat k} {M : RightDgMod k A} {X : A.Obj}
    {Z : Type} [AddCommGroup Z] [Module k Z]
    (φ : ∀ p : ℕ, BarCol k A M p X →ₗ[k] Z) (p : ℕ) (c : BarCol k A M p X) :
    toRes φ (brColLof A M X p c) = φ p c := by
  change DirectSum.toModule k ℕ Z φ (DirectSum.lof k ℕ (fun q => BarCol k A M q X) p c) = φ p c
  exact DirectSum.toModule_lof k (M := fun q => BarCol k A M q X) (φ := φ) p c

private lemma toCol_colLof {A : DgCat k} {M : RightDgMod k A} {X : A.Obj} {p : ℕ}
    {Z : Type} [AddCommGroup Z] [Module k Z]
    (φ : ∀ Y : A.Obj, (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier →ₗ[k] Z)
    (Y : A.Obj) (t : (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier) :
    toCol φ (colLof A M X p Y t) = φ Y t := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change DirectSum.toModule k A.Obj Z φ
    (DirectSum.lof k A.Obj (fun Y' => (BarLeftMod k A M p Y').carrier ⊗[k] (A.Hom X Y').carrier) Y t) =
    φ Y t
  exact DirectSum.toModule_lof k
    (M := fun Y' => (BarLeftMod k A M p Y').carrier ⊗[k] (A.Hom X Y').carrier) (φ := φ) Y t

private lemma contractPair_tmul
    {U V W R Z : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup R] [Module k R]
    [AddCommGroup Z] [Module k Z]
    (l : U →ₗ[k] U) (m : V →ₗ[k] W →ₗ[k] R) (j : U ⊗[k] R →ₗ[k] Z)
    (u : U) (v : V) (w : W) :
    contractPair l m j ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = j (l u ⊗ₜ[k] m v w) := by
  simp [contractPair]

private lemma directSumTensorLift_lof_tmul {ι : Type} [DecidableEq ι]
    (F : ι → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]
    {W Z : Type} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (g : ∀ i, F i ⊗[k] W →ₗ[k] Z) (i : ι) (x : F i) (w : W) :
    directSumTensorLift F g ((DirectSum.lof k ι F i x) ⊗ₜ[k] w) = g i (x ⊗ₜ[k] w) := by
  simp [directSumTensorLift]

private lemma barLeftParity_succ_blLof (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y Z : A.Obj) (x : (BarLeftMod k A M p Z).carrier) (a : (A.Hom Y Z).carrier) :
    barLeftParity k A M (p + 1) Y (blLof A M p Y Z (x ⊗ₜ[k] a)) =
      blLof A M p Y Z (barLeftParity k A M p Z x ⊗ₜ[k] (-((A.Hom Y Z).parity a))) := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change (DirectSum.toModule k A.Obj (BarLeftMod k A M (p + 1) Y).carrier fun Z' =>
    (blLof A M p Y Z').comp
      (TensorProduct.map (barLeftParity k A M p Z') (-(A.Hom Y Z').parity)))
    (DirectSum.lof k A.Obj _ Z (x ⊗ₜ[k] a)) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.neg_apply]

private lemma barLeftDInt_succ_blLof (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y Z : A.Obj) (x : (BarLeftMod k A M p Z).carrier) (a : (A.Hom Y Z).carrier) :
    barLeftDInt k A M (p + 1) Y (blLof A M p Y Z (x ⊗ₜ[k] a)) =
      blLof A M p Y Z (barLeftDInt k A M p Z x ⊗ₜ[k] a) -
      blLof A M p Y Z (barLeftParity k A M p Z x ⊗ₜ[k] (A.Hom Y Z).d a) := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change (DirectSum.toModule k A.Obj (BarLeftMod k A M (p + 1) Y).carrier fun Z' =>
    (blLof A M p Y Z').comp
      (TensorProduct.map (barLeftDInt k A M p Z') LinearMap.id -
       TensorProduct.map (barLeftParity k A M p Z') (A.Hom Y Z').d))
    (DirectSum.lof k A.Obj _ Z (x ⊗ₜ[k] a)) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.map_tmul, map_sub]

private lemma barLeftMu_zero_blLof (A : DgCat k) (M : RightDgMod k A)
    (Y Z : A.Obj) (m : (BarLeftMod k A M 0 Z).carrier) (a : (A.Hom Y Z).carrier) :
    barLeftMu k A M 0 Y (blLof A M 0 Y Z (m ⊗ₜ[k] a)) =
      M.act ((M.obj Z).parity (ofBlZero m)) a := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change (DirectSum.toModule k A.Obj (M.obj Y).carrier fun Z' =>
    TensorProduct.lift (M.act.comp (M.obj Z').parity))
    (DirectSum.lof k A.Obj (fun Z' => (M.obj Z').carrier ⊗[k] (A.Hom Y Z').carrier) Z
      (ofBlZero m ⊗ₜ[k] a)) = _
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.comp_apply]

private lemma barLeftMu_succ_blLof (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y Z W : A.Obj)
    (y : (BarLeftMod k A M p W).carrier)
    (b : (A.Hom Z W).carrier) (a : (A.Hom Y Z).carrier) :
    barLeftMu k A M (p + 1) Y
      (blLof A M (p + 1) Y Z (blLof A M p Z W (y ⊗ₜ[k] b) ⊗ₜ[k] a)) =
      blLof A M p Y Z (barLeftMu k A M p Z (blLof A M p Z W (y ⊗ₜ[k] b)) ⊗ₜ[k] a) -
      blLof A M p Y W (barLeftParity k A M p W y ⊗ₜ[k] A.comp ((A.Hom Z W).parity b) a) := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change (DirectSum.toModule k A.Obj (BarLeftMod k A M (p + 1) Y).carrier fun Z' =>
    let t1 :
        (DirectSum A.Obj fun W' =>
          (BarLeftMod k A M p W').carrier ⊗[k] (A.Hom Z' W').carrier) ⊗[k] (A.Hom Y Z').carrier →ₗ[k]
        (BarLeftMod k A M (p + 1) Y).carrier :=
      (blLof A M p Y Z').comp
        (TensorProduct.map (barLeftMu k A M p Z') LinearMap.id)
    let t2 :
        (DirectSum A.Obj fun W' =>
          (BarLeftMod k A M p W').carrier ⊗[k] (A.Hom Z' W').carrier) ⊗[k] (A.Hom Y Z').carrier →ₗ[k]
        (BarLeftMod k A M (p + 1) Y).carrier :=
      directSumTensorLift
        (fun W' => (BarLeftMod k A M p W').carrier ⊗[k] (A.Hom Z' W').carrier)
        (fun W' =>
          contractPair
            (barLeftParity k A M p W')
            (A.comp.comp (A.Hom Z' W').parity)
            (blLof A M p Y W'))
    t1 - t2)
    (DirectSum.lof k A.Obj _ Z ((DirectSum.lof k A.Obj _ W (y ⊗ₜ[k] b)) ⊗ₜ[k] a)) = _
  rw [DirectSum.toModule_lof, LinearMap.sub_apply]
  refine congrArg₂ (· - ·) ?_ ?_
  · change blLof A M p Y Z
      (TensorProduct.map (barLeftMu k A M p Z) LinearMap.id (blLof A M p Z W (y ⊗ₜ[k] b) ⊗ₜ[k] a)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
  · rw [directSumTensorLift_lof_tmul, contractPair_tmul, LinearMap.comp_apply]

private lemma barLeftMap_succ_blLof (A : DgCat k) {M N : RightDgMod k A}
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier)
    (p : ℕ) (Y Z : A.Obj) (x : (BarLeftMod k A M p Z).carrier) (a : (A.Hom Y Z).carrier) :
    barLeftMap k A f (p + 1) Y (blLof A M p Y Z (x ⊗ₜ[k] a)) =
      blLof A N p Y Z (barLeftMap k A f p Z x ⊗ₜ[k] a) := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change (DirectSum.toModule k A.Obj (BarLeftMod k A N (p + 1) Y).carrier fun Z' =>
    (blLof A N p Y Z').comp
      (TensorProduct.map (barLeftMap k A f p Z') LinearMap.id))
    (DirectSum.lof k A.Obj _ Z (x ⊗ₜ[k] a)) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]

private lemma barDInt_brLof (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) (Y : A.Obj)
    (x : (BarLeftMod k A M p Y).carrier) (a : (A.Hom X Y).carrier) :
    barDInt k A M X (brLof A M X p Y (x ⊗ₜ[k] a)) =
      brLof A M X p Y (barLeftDInt k A M p Y x ⊗ₜ[k] a) +
      brLof A M X p Y (barLeftParity k A M p Y x ⊗ₜ[k] (A.Hom X Y).d a) := by
  change toRes
    (fun p' =>
      (brColLof A M X p').comp
        (toCol fun Y' =>
          (colLof A M X p' Y').comp
            (TensorProduct.map (barLeftDInt k A M p' Y') LinearMap.id +
             TensorProduct.map (barLeftParity k A M p' Y') (A.Hom X Y').d)))
    (brColLof A M X p (colLof A M X p Y (x ⊗ₜ[k] a))) = _
  rw [toRes_brColLof, LinearMap.comp_apply, toCol_colLof, LinearMap.comp_apply,
    LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.map_tmul,
    map_add, map_add]
  rfl

private lemma barDBar_zero_brLof (A : DgCat k) (M : RightDgMod k A)
    (X Y : A.Obj) (m : (BarLeftMod k A M 0 Y).carrier) (a : (A.Hom X Y).carrier) :
    barDBar k A M X (brLof A M X 0 Y (m ⊗ₜ[k] a)) = 0 := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change toRes
    (fun p' =>
      match p' with
      | 0 => 0
      | p' + 1 =>
          (brColLof A M X p').comp
            (toCol fun Y' =>
              let t1 :
                  (DirectSum A.Obj fun W' =>
                    (BarLeftMod k A M p' W').carrier ⊗[k] (A.Hom Y' W').carrier) ⊗[k] (A.Hom X Y').carrier →ₗ[k]
                  BarCol k A M p' X :=
                (colLof A M X p' Y').comp
                  (TensorProduct.map (barLeftMu k A M p' Y') LinearMap.id)
              let t2 :
                  (DirectSum A.Obj fun W' =>
                    (BarLeftMod k A M p' W').carrier ⊗[k] (A.Hom Y' W').carrier) ⊗[k] (A.Hom X Y').carrier →ₗ[k]
                  BarCol k A M p' X :=
                directSumTensorLift
                  (fun W' => (BarLeftMod k A M p' W').carrier ⊗[k] (A.Hom Y' W').carrier)
                  (fun W' =>
                    contractPair (barLeftParity k A M p' W') A.comp (colLof A M X p' W'))
              t1 - t2))
    (brColLof A M X 0 (colLof A M X 0 Y (m ⊗ₜ[k] a))) = 0
  rw [toRes_brColLof]
  rfl

private lemma barDBar_succ_brLof (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) (Y W : A.Obj)
    (y : (BarLeftMod k A M p W).carrier)
    (a1 : (A.Hom Y W).carrier) (a0 : (A.Hom X Y).carrier) :
    barDBar k A M X (brLof A M X (p + 1) Y (blLof A M p Y W (y ⊗ₜ[k] a1) ⊗ₜ[k] a0)) =
      brLof A M X p Y (barLeftMu k A M p Y (blLof A M p Y W (y ⊗ₜ[k] a1)) ⊗ₜ[k] a0) -
      brLof A M X p W (barLeftParity k A M p W y ⊗ₜ[k] A.comp a1 a0) := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change toRes
    (fun p' =>
      match p' with
      | 0 => 0
      | p' + 1 =>
          (brColLof A M X p').comp
            (toCol fun Y' =>
              let t1 :
                  (BarLeftMod k A M (p' + 1) Y').carrier ⊗[k] (A.Hom X Y').carrier →ₗ[k]
                  BarCol k A M p' X :=
                (colLof A M X p' Y').comp
                  (TensorProduct.map (barLeftMu k A M p' Y') LinearMap.id)
              let t2 :
                  (BarLeftMod k A M (p' + 1) Y').carrier ⊗[k] (A.Hom X Y').carrier →ₗ[k]
                  BarCol k A M p' X :=
                directSumTensorLift
                  (fun W' => (BarLeftMod k A M p' W').carrier ⊗[k] (A.Hom Y' W').carrier)
                  (fun W' =>
                    contractPair (barLeftParity k A M p' W') A.comp (colLof A M X p' W'))
              t1 - t2))
    (brColLof A M X (p + 1) (colLof A M X (p + 1) Y (blLof A M p Y W (y ⊗ₜ[k] a1) ⊗ₜ[k] a0))) = _
  rw [toRes_brColLof]
  dsimp only
  rw [LinearMap.comp_apply, toCol_colLof]
  change brColLof A M X p
    ((colLof A M X p Y)
        (TensorProduct.map (barLeftMu k A M p Y) LinearMap.id (blLof A M p Y W (y ⊗ₜ[k] a1) ⊗ₜ[k] a0)) -
      directSumTensorLift
        (fun W' => (BarLeftMod k A M p W').carrier ⊗[k] (A.Hom Y W').carrier)
        (fun W' => contractPair (barLeftParity k A M p W') A.comp (colLof A M X p W'))
        (DirectSum.lof k A.Obj _ W (y ⊗ₜ[k] a1) ⊗ₜ[k] a0)) = _
  rw [map_sub, TensorProduct.map_tmul, LinearMap.id_apply, directSumTensorLift_lof_tmul,
    contractPair_tmul]
  rfl

private lemma barAct_brLof (A : DgCat k) (M : RightDgMod k A)
    {X Y : A.Obj} (p : ℕ) (Z : A.Obj)
    (x : (BarLeftMod k A M p Z).carrier) (a0 : (A.Hom Y Z).carrier) (b : (A.Hom X Y).carrier) :
    barAct k A M (brLof A M Y p Z (x ⊗ₜ[k] a0)) b =
      brLof A M X p Z (x ⊗ₜ[k] A.comp a0 b) := by
  change toRes
    (fun p' =>
      toCol fun Z' =>
        TensorProduct.curry (contractPair LinearMap.id A.comp (brLof A M X p' Z')))
    (brColLof A M Y p (colLof A M Y p Z (x ⊗ₜ[k] a0))) b = _
  rw [toRes_brColLof, toCol_colLof, TensorProduct.curry_apply, contractPair_tmul, LinearMap.id_apply]

private lemma barAug_zero_brLof (A : DgCat k) (M : RightDgMod k A)
    (X Y : A.Obj) (m : (BarLeftMod k A M 0 Y).carrier) (a : (A.Hom X Y).carrier) :
    barAug k A M X (brLof A M X 0 Y (m ⊗ₜ[k] a)) = M.act (ofBlZero m) a := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change toRes
    (fun p' =>
      match p' with
      | 0 => DirectSum.toModule k A.Obj (M.obj X).carrier fun _ => TensorProduct.lift M.act
      | _ + 1 => 0)
    (brColLof A M X 0 (colLof A M X 0 Y (m ⊗ₜ[k] a))) = _
  rw [toRes_brColLof]
  dsimp only
  change (DirectSum.toModule k A.Obj (M.obj X).carrier fun _ => TensorProduct.lift M.act)
    (DirectSum.lof k A.Obj (fun Y' => (M.obj Y').carrier ⊗[k] (A.Hom X Y').carrier) Y
      (ofBlZero m ⊗ₜ[k] a)) = _
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

private lemma barAug_succ_brLof (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) (Y : A.Obj)
    (x : (BarLeftMod k A M (p + 1) Y).carrier) (a : (A.Hom X Y).carrier) :
    barAug k A M X (brLof A M X (p + 1) Y (x ⊗ₜ[k] a)) = 0 := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change toRes
    (fun p' =>
      match p' with
      | 0 => DirectSum.toModule k A.Obj (M.obj X).carrier fun _ => TensorProduct.lift M.act
      | _ + 1 => 0)
    (brColLof A M X (p + 1) (colLof A M X (p + 1) Y (x ⊗ₜ[k] a))) = 0
  rw [toRes_brColLof]
  rfl

private lemma barMap_brLof (A : DgCat k) {M N : RightDgMod k A}
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier)
    (X : A.Obj) (p : ℕ) (Y : A.Obj)
    (x : (BarLeftMod k A M p Y).carrier) (a : (A.Hom X Y).carrier) :
    barMap k A f X (brLof A M X p Y (x ⊗ₜ[k] a)) =
      brLof A N X p Y (barLeftMap k A f p Y x ⊗ₜ[k] a) := by
  change toRes
    (fun p' =>
      (brColLof A N X p').comp
        (toCol fun Y' =>
          (colLof A N X p' Y').comp
            (TensorProduct.map (barLeftMap k A f p' Y') LinearMap.id)))
    (brColLof A M X p (colLof A M X p Y (x ⊗ₜ[k] a))) = _
  rw [toRes_brColLof, LinearMap.comp_apply, toCol_colLof, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

/-- Induction principle on `BarLeftMod k A M (p + 1) Y`. -/
private lemma barLeft_succ_induction {A : DgCat k} {M : RightDgMod k A}
    {p : ℕ} {Y : A.Obj} (z : (BarLeftMod k A M (p + 1) Y).carrier)
    {P : (BarLeftMod k A M (p + 1) Y).carrier → Prop}
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hgen : ∀ (Z : A.Obj) (x : (BarLeftMod k A M p Z).carrier) (a : (A.Hom Y Z).carrier),
      P (blLof A M p Y Z (x ⊗ₜ[k] a))) : P z := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  refine DirectSum.induction_on (β := fun Z => (BarLeftMod k A M p Z).carrier ⊗[k] (A.Hom Y Z).carrier)
    (motive := P) z h0 (fun Z t => ?_) hadd
  refine TensorProduct.induction_on t ?_ (fun x a => hgen Z x a) ?_
  · have hz0 : blLof A M p Y Z 0 = 0 := map_zero _
    exact hz0 ▸ h0
  · intro t1 t2 ht1 ht2
    change P (blLof A M p Y Z (t1 + t2))
    rw [map_add]
    exact hadd _ _ ht1 ht2

/-- Induction principle on `BarResCarrier k A M X`. -/
private lemma barRes_induction {A : DgCat k} {M : RightDgMod k A}
    {X : A.Obj} (z : BarResCarrier k A M X)
    {P : BarResCarrier k A M X → Prop}
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hgen : ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier) (a : (A.Hom X Y).carrier),
      P (brLof A M X p Y (x ⊗ₜ[k] a))) : P z := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  refine DirectSum.induction_on (β := fun p => BarCol k A M p X) (motive := P) z h0 (fun p col => ?_) hadd
  refine DirectSum.induction_on (β := fun Y => (BarLeftMod k A M p Y).carrier ⊗[k] (A.Hom X Y).carrier)
    (motive := fun c => P (brColLof A M X p c))
    col ?_ (fun Y t => ?_) (fun u v hu hv => ?_)
  · have hz0 : brColLof A M X p 0 = 0 := map_zero _
    exact hz0 ▸ h0
  · refine TensorProduct.induction_on t ?_ (fun x a => hgen p Y x a) ?_
    · have hz0 : brLof A M X p Y 0 = 0 := map_zero _
      exact hz0 ▸ h0
    · intro t1 t2 ht1 ht2
      change P (brLof A M X p Y (t1 + t2))
      rw [map_add]
      exact hadd _ _ ht1 ht2
  · have hsum : brColLof A M X p (u + v) = brColLof A M X p u + brColLof A M X p v :=
      map_add (brColLof A M X p) u v
    exact hsum ▸ hadd _ _ hu hv

end EvalHelpers

section GradingAndDecomp

variable {k : Type} [CommRing k]

private lemma submodule_iSup_ind {ι M : Type*} [AddCommGroup M] [Module k M]
    (S : ι → Submodule k M) {P : M → Prop}
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hmem : ∀ i y, y ∈ S i → P y) {x : M} (hx : x ∈ ⨆ i, S i) : P x := by
  let Q : AddSubmonoid M :=
    { carrier := {y | P y}
      zero_mem' := h0
      add_mem' := fun hu hv => hadd _ _ hu hv }
  have hle : (⨆ i, S i).toAddSubmonoid ≤ Q := by
    rw [iSup, Submodule.toAddSubmonoid_sSup]
    refine sSup_le ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ y hy
    exact hmem i y hy
  exact hle hx

private lemma lof_eq_of_eq {M : Type} [AddCommGroup M] [Module k M]
    (g : ℤ → Submodule k M) {m n : ℤ} (h : m = n) (x : g m) (y : g n) (hxy : (x : M) = y) :
    DirectSum.lof k ℤ (fun i => g i) m x = DirectSum.lof k ℤ (fun i => g i) n y := by
  cases h
  congr 1
  exact Subtype.ext hxy

private lemma barLeftGrade_blLof_mem (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y Z : A.Obj) {i q : ℤ}
    {x : (BarLeftMod k A M p Z).carrier} {a : (A.Hom Y Z).carrier}
    (hx : x ∈ barLeftGrade k A M p Z i) (ha : a ∈ (A.Hom Y Z).grade q) :
    blLof A M p Y Z (x ⊗ₜ[k] a) ∈ barLeftGrade k A M (p + 1) Y (i + q - 1) := by
  have hq : i + q - 1 - i + 1 = q := by omega
  change blLof A M p Y Z (x ⊗ₜ[k] a) ∈
    ⨆ (Z' : A.Obj) (i' : ℤ),
      Submodule.map
        ((blLof A M p Y Z').comp
          (TensorProduct.map
            (barLeftGrade k A M p Z' i').subtype
            ((A.Hom Y Z').grade ((i + q - 1) - i' + 1)).subtype))
        ⊤
  refine Submodule.mem_iSup_of_mem Z (Submodule.mem_iSup_of_mem i ?_)
  refine ⟨⟨x, hx⟩ ⊗ₜ[k] ⟨a, hq.symm ▸ ha⟩, Submodule.mem_top, ?_⟩
  simp

private lemma barGrade_brLof_mem (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) (Y : A.Obj) {i q : ℤ}
    {x : (BarLeftMod k A M p Y).carrier} {a : (A.Hom X Y).carrier}
    (hx : x ∈ barLeftGrade k A M p Y i) (ha : a ∈ (A.Hom X Y).grade q) :
    brLof A M X p Y (x ⊗ₜ[k] a) ∈ barGrade k A M X (i + q) := by
  have hq : i + q - i = q := by omega
  change brLof A M X p Y (x ⊗ₜ[k] a) ∈
    ⨆ (p' : ℕ) (Y' : A.Obj) (i' : ℤ),
      Submodule.map
        ((brLof A M X p' Y').comp
          (TensorProduct.map
            (barLeftGrade k A M p' Y' i').subtype
            ((A.Hom X Y').grade ((i + q) - i')).subtype))
        ⊤
  refine Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem Y (Submodule.mem_iSup_of_mem i ?_))
  refine ⟨⟨x, hx⟩ ⊗ₜ[k] ⟨a, hq.symm ▸ ha⟩, Submodule.mem_top, ?_⟩
  simp

private lemma barLeftGrade_induction {A : DgCat k} {M : RightDgMod k A}
    {p : ℕ} {Y : A.Obj} {n : ℤ} {z : (BarLeftMod k A M (p + 1) Y).carrier}
    (hz : z ∈ barLeftGrade k A M (p + 1) Y n)
    {P : (BarLeftMod k A M (p + 1) Y).carrier → Prop}
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hgen : ∀ (Z : A.Obj) (i : ℤ) (x : (BarLeftMod k A M p Z).carrier)
      (a : (A.Hom Y Z).carrier),
      x ∈ barLeftGrade k A M p Z i → a ∈ (A.Hom Y Z).grade (n - i + 1) →
      P (blLof A M p Y Z (x ⊗ₜ[k] a))) :
    P z := by
  change z ∈
    ⨆ (Z : A.Obj) (i : ℤ),
      Submodule.map
        ((blLof A M p Y Z).comp
          (TensorProduct.map
            (barLeftGrade k A M p Z i).subtype
            ((A.Hom Y Z).grade (n - i + 1)).subtype))
        ⊤ at hz
  refine submodule_iSup_ind _ h0 hadd (fun Z w hw => ?_) hz
  refine submodule_iSup_ind _ h0 hadd (fun i u hu => ?_) hw
  rcases hu with ⟨t, -, rfl⟩
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp [h0]
  · intro ⟨x, hx⟩ ⟨a, ha⟩
    simpa using hgen Z i x a hx ha
  · intro u1 u2 hu1 hu2
    rw [map_add]
    exact hadd _ _ hu1 hu2

private lemma barGrade_induction {A : DgCat k} {M : RightDgMod k A}
    {X : A.Obj} {n : ℤ} {z : BarResCarrier k A M X}
    (hz : z ∈ barGrade k A M X n)
    {P : BarResCarrier k A M X → Prop}
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hgen : ∀ (p : ℕ) (Y : A.Obj) (i : ℤ) (x : (BarLeftMod k A M p Y).carrier)
      (a : (A.Hom X Y).carrier),
      x ∈ barLeftGrade k A M p Y i → a ∈ (A.Hom X Y).grade (n - i) →
      P (brLof A M X p Y (x ⊗ₜ[k] a))) :
    P z := by
  change z ∈
    ⨆ (p : ℕ) (Y : A.Obj) (i : ℤ),
      Submodule.map
        ((brLof A M X p Y).comp
          (TensorProduct.map
            (barLeftGrade k A M p Y i).subtype
            ((A.Hom X Y).grade (n - i)).subtype))
        ⊤ at hz
  refine submodule_iSup_ind _ h0 hadd (fun p w hw => ?_) hz
  refine submodule_iSup_ind _ h0 hadd (fun Y u hu => ?_) hw
  refine submodule_iSup_ind _ h0 hadd (fun i v hv => ?_) hu
  rcases hv with ⟨t, -, rfl⟩
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp [h0]
  · intro ⟨x, hx⟩ ⟨a, ha⟩
    simpa using hgen p Y i x a hx ha
  · intro u1 u2 hu1 hu2
    rw [map_add]
    exact hadd _ _ hu1 hu2

/-- Generic bilinear map `(⨁ i, U i) ⊗_k (⨁ q, V q) → ⨁ n, W n` built from a linear map
`φ : U_tot ⊗_k V_tot → W_tot` shifting degrees by `shift`. -/
private noncomputable def gradedTensorJoin
    {U V W : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (gU : ℤ → Submodule k U) (gV : ℤ → Submodule k V) (gW : ℤ → Submodule k W)
    (shift : ℤ) (φ : U ⊗[k] V →ₗ[k] W)
    (hφ : ∀ i q (x : U) (y : V), x ∈ gU i → y ∈ gV q → φ (x ⊗ₜ[k] y) ∈ gW (i + q + shift)) :
    (DirectSum ℤ fun i => gU i) ⊗[k] (DirectSum ℤ fun q => gV q) →ₗ[k]
      DirectSum ℤ (fun n => gW n) :=
  TensorProduct.lift
    (DirectSum.toModule k ℤ _ fun i =>
      { toFun := fun x =>
          DirectSum.toModule k ℤ _ fun q =>
            { toFun := fun y =>
                DirectSum.lof k ℤ (fun n => gW n) (i + q + shift)
                  ⟨φ (x.1 ⊗ₜ[k] y.1), hφ i q x.1 y.1 x.2 y.2⟩
              map_add' := fun y1 y2 => by
                rw [← map_add]; congr 1; apply Subtype.ext
                simp [TensorProduct.tmul_add]
              map_smul' := fun r y => by
                rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
                simp [TensorProduct.tmul_smul] }
        map_add' := fun x1 x2 => by
          apply DirectSum.linearMap_ext
          intro q
          ext y
          simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.add_apply, ← map_add]
          congr 1; apply Subtype.ext
          simp [TensorProduct.add_tmul]
        map_smul' := fun r x => by
          apply DirectSum.linearMap_ext
          intro q
          refine LinearMap.ext fun y => ?_
          simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.coe_mk,
            AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, ← map_smul]
          congr 1; apply Subtype.ext
          change φ ((r • x.1) ⊗ₜ[k] y.1) = r • φ (x.1 ⊗ₜ[k] y.1)
          rw [smul_tmul_left, map_smul] })

private lemma gradedTensorJoin_lof_tmul
    {U V W : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (gU : ℤ → Submodule k U) (gV : ℤ → Submodule k V) (gW : ℤ → Submodule k W)
    (shift : ℤ) (φ : U ⊗[k] V →ₗ[k] W)
    (hφ : ∀ i q (x : U) (y : V), x ∈ gU i → y ∈ gV q → φ (x ⊗ₜ[k] y) ∈ gW (i + q + shift))
    (i q : ℤ) (x : gU i) (y : gV q) :
    gradedTensorJoin gU gV gW shift φ hφ
      (DirectSum.lof k ℤ (fun i => gU i) i x ⊗ₜ[k] DirectSum.lof k ℤ (fun q => gV q) q y) =
      DirectSum.lof k ℤ (fun n => gW n) (i + q + shift)
        ⟨φ (x.1 ⊗ₜ[k] y.1), hφ i q x.1 y.1 x.2 y.2⟩ := by
  simp [gradedTensorJoin]

private lemma coeLinearMap_gradedTensorJoin
    {U V W : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (gU : ℤ → Submodule k U) (gV : ℤ → Submodule k V) (gW : ℤ → Submodule k W)
    (shift : ℤ) (φ : U ⊗[k] V →ₗ[k] W)
    (hφ : ∀ i q (x : U) (y : V), x ∈ gU i → y ∈ gV q → φ (x ⊗ₜ[k] y) ∈ gW (i + q + shift))
    (t : DirectSum ℤ fun i => gU i) (s : DirectSum ℤ fun q => gV q) :
    DirectSum.coeLinearMap gW (gradedTensorJoin gU gV gW shift φ hφ (t ⊗ₜ[k] s)) =
      φ (DirectSum.coeLinearMap gU t ⊗ₜ[k] DirectSum.coeLinearMap gV s) := by
  refine DirectSum.induction_on t (by simp) (fun i x => ?_)
    (fun t1 t2 ht1 ht2 => by simp [TensorProduct.add_tmul, ht1, ht2])
  refine DirectSum.induction_on s (by simp) (fun q y => ?_)
    (fun s1 s2 hs1 hs2 => by simp [TensorProduct.tmul_add, hs1, hs2])
  have h1 : DirectSum.of (fun i => gU i) i x = DirectSum.lof k ℤ (fun i => gU i) i x := rfl
  have h2 : DirectSum.of (fun q => gV q) q y = DirectSum.lof k ℤ (fun q => gV q) q y := rfl
  rw [h1, h2, gradedTensorJoin_lof_tmul]
  simp

/-- Explicit grading decomposition map for `BarLeftMod k A M p Y`. -/
private noncomputable def barLeftDecomp (A : DgCat k) (M : RightDgMod k A) :
    (p : ℕ) → (Y : A.Obj) →
      (BarLeftMod k A M p Y).carrier →ₗ[k] DirectSum ℤ (fun n => barLeftGrade k A M p Y n)
  | 0, Y => (DirectSum.decomposeLinearEquiv (M.obj Y).grade).toLinearMap
  | p + 1, Y =>
      letI : DecidableEq A.Obj := Classical.decEq A.Obj
      DirectSum.toModule k A.Obj _ fun Z =>
        (gradedTensorJoin
          (barLeftGrade k A M p Z) (A.Hom Y Z).grade (barLeftGrade k A M (p + 1) Y)
          (-1) (blLof A M p Y Z)
          (fun _ _ _ _ hx ha => barLeftGrade_blLof_mem A M p Y Z hx ha)).comp
          (TensorProduct.map (barLeftDecomp A M p Z)
            (DirectSum.decomposeLinearEquiv (A.Hom Y Z).grade).toLinearMap)

private lemma barLeftDecomp_succ_blLof (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y Z : A.Obj) (x : (BarLeftMod k A M p Z).carrier) (a : (A.Hom Y Z).carrier) :
    barLeftDecomp A M (p + 1) Y (blLof A M p Y Z (x ⊗ₜ[k] a)) =
      gradedTensorJoin
        (barLeftGrade k A M p Z) (A.Hom Y Z).grade (barLeftGrade k A M (p + 1) Y)
        (-1) (blLof A M p Y Z)
        (fun _ _ _ _ hx ha => barLeftGrade_blLof_mem A M p Y Z hx ha)
        (barLeftDecomp A M p Z x ⊗ₜ[k] DirectSum.decompose (A.Hom Y Z).grade a) := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change (DirectSum.toModule k A.Obj _ fun Z' =>
    (gradedTensorJoin _ _ _ _ _ _).comp
      (TensorProduct.map (barLeftDecomp A M p Z')
        (DirectSum.decomposeLinearEquiv (A.Hom Y Z').grade).toLinearMap))
    (DirectSum.lof k A.Obj _ Z (x ⊗ₜ[k] a)) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

private lemma barLeftDecomp_left_inv (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (n : ℤ) (x : (BarLeftMod k A M p Y).carrier)
      (hx : x ∈ barLeftGrade k A M p Y n),
      barLeftDecomp A M p Y x =
        DirectSum.lof k ℤ (fun m => barLeftGrade k A M p Y m) n ⟨x, hx⟩
  | 0, Y, n, x, hx => by
      let x' : (M.obj Y).carrier := x
      have hx' : x' ∈ (M.obj Y).grade n := hx
      change DirectSum.decompose (M.obj Y).grade x' =
        DirectSum.of (fun m => (M.obj Y).grade m) n ⟨x', hx'⟩
      exact DirectSum.decompose_of_mem (M.obj Y).grade hx'
  | p + 1, Y, n, z, hz => by
      have hmain : ∃ h : z ∈ barLeftGrade k A M (p + 1) Y n,
          barLeftDecomp A M (p + 1) Y z =
            DirectSum.lof k ℤ (fun m => barLeftGrade k A M (p + 1) Y m) n ⟨z, h⟩ := by
        refine barLeftGrade_induction hz
          (P := fun w => ∃ hw : w ∈ barLeftGrade k A M (p + 1) Y n,
            barLeftDecomp A M (p + 1) Y w =
              DirectSum.lof k ℤ (fun m => barLeftGrade k A M (p + 1) Y m) n ⟨w, hw⟩)
          ?_ ?_ ?_
        · refine ⟨Submodule.zero_mem _, ?_⟩
          rw [map_zero]
          exact (map_zero _).symm
        · intro u v ⟨hu, heu⟩ ⟨hv, hev⟩
          refine ⟨Submodule.add_mem _ hu hv, ?_⟩
          rw [map_add, heu, hev, ← map_add]
          rfl
        · intro Z i x a hx ha
          have hmem := barLeftGrade_blLof_mem A M p Y Z hx ha
          have hdeg : i + (n - i + 1) + (-1) = n := by omega
          have hmem' : blLof A M p Y Z (x ⊗ₜ[k] a) ∈ barLeftGrade k A M (p + 1) Y n := by
            simpa [show i + (n - i + 1) - 1 = n by omega] using hmem
          refine ⟨hmem', ?_⟩
          rw [barLeftDecomp_succ_blLof, barLeftDecomp_left_inv A M p Z i x hx,
            DirectSum.decompose_of_mem _ ha]
          have hof : DirectSum.of (fun j => (A.Hom Y Z).grade j) (n - i + 1) ⟨a, ha⟩ =
              DirectSum.lof k ℤ (fun j => (A.Hom Y Z).grade j) (n - i + 1) ⟨a, ha⟩ := rfl
          rw [hof, gradedTensorJoin_lof_tmul]
          exact lof_eq_of_eq (barLeftGrade k A M (p + 1) Y) hdeg _ _ rfl
      rcases hmain with ⟨_, h⟩
      exact h

private lemma barLeftDecomp_right_inv (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      DirectSum.coeLinearMap (barLeftGrade k A M p Y) (barLeftDecomp A M p Y x) = x
  | 0, Y, x => by
      let x' : (M.obj Y).carrier := x
      change DirectSum.coeAddMonoidHom (M.obj Y).grade (DirectSum.decompose (M.obj Y).grade x') = x'
      exact DirectSum.Decomposition.left_inv x'
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv]
      · intro Z x a
        rw [barLeftDecomp_succ_blLof, coeLinearMap_gradedTensorJoin,
          barLeftDecomp_right_inv A M p Z x]
        have ha : DirectSum.coeLinearMap (A.Hom Y Z).grade
            (DirectSum.decompose (A.Hom Y Z).grade a) = a :=
          DirectSum.Decomposition.left_inv a
        rw [ha]

/-- Explicit grading decomposition map for `BarResCarrier k A M X`. -/
private noncomputable def barDecomp (A : DgCat k) (M : RightDgMod k A) (X : A.Obj) :
    BarResCarrier k A M X →ₗ[k] DirectSum ℤ (fun n => barGrade k A M X n) :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k ℕ _ fun p =>
    DirectSum.toModule k A.Obj _ fun Y =>
      (gradedTensorJoin
        (barLeftGrade k A M p Y) (A.Hom X Y).grade (barGrade k A M X)
        0 (brLof A M X p Y)
        (fun i q _ _ hx ha => by
          simpa using barGrade_brLof_mem A M X p Y hx ha)).comp
        (TensorProduct.map (barLeftDecomp A M p Y)
          (DirectSum.decomposeLinearEquiv (A.Hom X Y).grade).toLinearMap)

private lemma barDecomp_brLof (A : DgCat k) (M : RightDgMod k A) (X : A.Obj)
    (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier) (a : (A.Hom X Y).carrier) :
    barDecomp A M X (brLof A M X p Y (x ⊗ₜ[k] a)) =
      gradedTensorJoin
        (barLeftGrade k A M p Y) (A.Hom X Y).grade (barGrade k A M X)
        0 (brLof A M X p Y)
        (fun i q _ _ hx ha => by simpa using barGrade_brLof_mem A M X p Y hx ha)
        (barLeftDecomp A M p Y x ⊗ₜ[k] DirectSum.decompose (A.Hom X Y).grade a) := by
  let _ : DecidableEq A.Obj := Classical.decEq A.Obj
  change toRes
    (fun p' =>
      toCol fun Y' =>
        (gradedTensorJoin
          (barLeftGrade k A M p' Y') (A.Hom X Y').grade (barGrade k A M X)
          0 (brLof A M X p' Y')
          (fun i q _ _ hx ha => by simpa using barGrade_brLof_mem A M X p' Y' hx ha)).comp
          (TensorProduct.map (barLeftDecomp A M p' Y')
            (DirectSum.decomposeLinearEquiv (A.Hom X Y').grade).toLinearMap))
    (brColLof A M X p (colLof A M X p Y (x ⊗ₜ[k] a))) = _
  rw [toRes_brColLof, toCol_colLof, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

private lemma barGrade_isInternal (A : DgCat k) (M : RightDgMod k A) (X : A.Obj) :
    DirectSum.IsInternal (barGrade k A M X) := by
  have hleft : ∀ (n : ℤ) (z : BarResCarrier k A M X) (hz : z ∈ barGrade k A M X n),
      barDecomp A M X z = DirectSum.lof k ℤ (fun m => barGrade k A M X m) n ⟨z, hz⟩ := by
    intro n z hz
    have hmain : ∃ h : z ∈ barGrade k A M X n,
        barDecomp A M X z = DirectSum.lof k ℤ (fun m => barGrade k A M X m) n ⟨z, h⟩ := by
      refine barGrade_induction hz
        (P := fun w => ∃ hw : w ∈ barGrade k A M X n,
          barDecomp A M X w = DirectSum.lof k ℤ (fun m => barGrade k A M X m) n ⟨w, hw⟩)
        ?_ ?_ ?_
      · refine ⟨Submodule.zero_mem _, ?_⟩
        rw [map_zero]
        exact (map_zero _).symm
      · intro u v ⟨hu, heu⟩ ⟨hv, hev⟩
        refine ⟨Submodule.add_mem _ hu hv, ?_⟩
        rw [map_add, heu, hev, ← map_add]
        rfl
      · intro p Y i x a hx ha
        have hmem := barGrade_brLof_mem A M X p Y hx ha
        have hdeg : i + (n - i) + 0 = n := by omega
        have hmem' : brLof A M X p Y (x ⊗ₜ[k] a) ∈ barGrade k A M X n := by
          simpa [show i + (n - i) = n by omega] using hmem
        refine ⟨hmem', ?_⟩
        rw [barDecomp_brLof, barLeftDecomp_left_inv A M p Y i x hx,
          DirectSum.decompose_of_mem _ ha]
        have hof : DirectSum.of (fun j => (A.Hom X Y).grade j) (n - i) ⟨a, ha⟩ =
            DirectSum.lof k ℤ (fun j => (A.Hom X Y).grade j) (n - i) ⟨a, ha⟩ := rfl
        rw [hof, gradedTensorJoin_lof_tmul]
        exact lof_eq_of_eq (barGrade k A M X) hdeg _ _ rfl
    rcases hmain with ⟨_, h⟩
    exact h
  have hright : ∀ z : BarResCarrier k A M X,
      DirectSum.coeLinearMap (barGrade k A M X) (barDecomp A M X z) = z := by
    intro z
    apply barRes_induction z
    · simp
    · intro u v hu hv; simp [hu, hv]
    · intro p Y x a
      rw [barDecomp_brLof, coeLinearMap_gradedTensorJoin, barLeftDecomp_right_inv A M p Y x]
      have ha : DirectSum.coeLinearMap (A.Hom X Y).grade
          (DirectSum.decompose (A.Hom X Y).grade a) = a :=
        DirectSum.Decomposition.left_inv a
      rw [ha]
  rw [DirectSum.IsInternal, Function.bijective_iff_has_inverse]
  refine ⟨barDecomp A M X, ?_, ?_⟩
  · intro d
    refine DirectSum.induction_on d (by simp) (fun n ⟨z, hz⟩ => ?_) (fun u v hu hv => by
      simp [hu, hv])
    change barDecomp A M X ((DirectSum.coeAddMonoidHom (barGrade k A M X))
      (DirectSum.of (fun m => barGrade k A M X m) n ⟨z, hz⟩)) = _
    rw [DirectSum.coeAddMonoidHom_of]
    exact hleft n z hz
  · intro z
    exact hright z

end GradingAndDecomp

section BarLeftIdentities

variable {k : Type} [CommRing k]

private lemma barLeftParity_of_mem (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (n : ℤ) (x : (BarLeftMod k A M p Y).carrier),
      x ∈ barLeftGrade k A M p Y n →
      barLeftParity k A M p Y x = (Int.negOnePow n : ℤ) • x
  | 0, Y, n, x, hx => cochain_parity_of_mem (M.obj Y) hx
  | p + 1, Y, n, z, hz => by
      apply barLeftGrade_induction hz
      · simp
      · intro u v hu hv; simp [hu, hv, smul_add]
      · intro Z i x a hx ha
        rw [barLeftParity_succ_blLof, barLeftParity_of_mem A M p Z i x hx,
          cochain_parity_of_mem _ ha]
        have hdeg : i + (n - i + 1) - 1 = n := by omega
        rw [zsmul_tmul_left, TensorProduct.tmul_neg, zsmul_tmul_right,
          map_zsmul, map_neg, map_zsmul, smul_neg, negOnePow_zsmul_zsmul]
        rw [← negOnePow_sub_one_zsmul, hdeg]

private lemma barLeftParity_grade (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y : A.Obj) {n : ℤ} {x : (BarLeftMod k A M p Y).carrier}
    (hx : x ∈ barLeftGrade k A M p Y n) :
    barLeftParity k A M p Y x ∈ barLeftGrade k A M p Y n := by
  rw [barLeftParity_of_mem A M p Y n x hx]
  exact Submodule.smul_of_tower_mem _ _ hx

private lemma barLeftDInt_grade (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (n : ℤ) (x : (BarLeftMod k A M p Y).carrier),
      x ∈ barLeftGrade k A M p Y n →
      barLeftDInt k A M p Y x ∈ barLeftGrade k A M p Y (n + 1)
  | 0, Y, n, x, hx => (M.obj Y).d_grade n x hx
  | p + 1, Y, n, z, hz => by
      apply barLeftGrade_induction hz
      · simp
      · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro Z i x a hx ha
        rw [barLeftDInt_succ_blLof]
        refine Submodule.sub_mem _ ?_ ?_
        · have h1 := barLeftGrade_blLof_mem A M p Y Z (barLeftDInt_grade A M p Z i x hx) ha
          have hdeg : (i + 1) + (n - i + 1) - 1 = n + 1 := by omega
          exact hdeg ▸ h1
        · have h2 := barLeftGrade_blLof_mem A M p Y Z (barLeftParity_grade A M p Z hx)
            ((A.Hom Y Z).d_grade _ a ha)
          have hdeg : i + ((n - i + 1) + 1) - 1 = n + 1 := by omega
          exact hdeg ▸ h2

private lemma barLeftMu_grade (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (n : ℤ) (x : (BarLeftMod k A M (p + 1) Y).carrier),
      x ∈ barLeftGrade k A M (p + 1) Y n →
      barLeftMu k A M p Y x ∈ barLeftGrade k A M p Y (n + 1)
  | 0, Y, n, z, hz => by
      apply barLeftGrade_induction hz
      · simp
      · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro Z i m a hm ha
        rw [barLeftMu_zero_blLof]
        have h1 := M.act_grade (cochain_parity_grade (M.obj Z) hm) ha
        have hdeg : i + (n - i + 1) = n + 1 := by omega
        exact hdeg ▸ h1
  | p + 1, Y, n, z, hz => by
      apply barLeftGrade_induction hz
      · simp
      · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro Z i x a hx ha
        apply barLeftGrade_induction hx
          (P := fun x' => barLeftMu k A M (p + 1) Y (blLof A M (p + 1) Y Z (x' ⊗ₜ[k] a)) ∈
            barLeftGrade k A M (p + 1) Y (n + 1))
        · simp
        · intro u v hu hv
          rw [TensorProduct.add_tmul, map_add, map_add]
          exact Submodule.add_mem _ hu hv
        · intro W j y b hy hb
          rw [barLeftMu_succ_blLof]
          refine Submodule.sub_mem _ ?_ ?_
          · have hmu := barLeftMu_grade A M p Z i _ (by
              have h1 := barLeftGrade_blLof_mem A M p Z W hy hb
              have hd : j + (i - j + 1) - 1 = i := by omega
              exact hd ▸ h1)
            have h2 := barLeftGrade_blLof_mem A M p Y Z hmu ha
            have hd : (i + 1) + (n - i + 1) - 1 = n + 1 := by omega
            exact hd ▸ h2
          · have hcomp := A.comp_grade (cochain_parity_grade (A.Hom Z W) hb) ha
            have h2 := barLeftGrade_blLof_mem A M p Y W (barLeftParity_grade A M p W hy) hcomp
            have hd : j + ((i - j + 1) + (n - i + 1)) - 1 = n + 1 := by omega
            exact hd ▸ h2

/-- Identity 1: `barLeftParity` is an involution. -/
private lemma barLeftParity_invol (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftParity k A M p Y (barLeftParity k A M p Y x) = x
  | 0, Y, x => cochain_parity_invol (M.obj Y) x
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv]
      · intro Z x a
        rw [barLeftParity_succ_blLof, barLeftParity_succ_blLof,
          barLeftParity_invol A M p Z x, map_neg, neg_neg, cochain_parity_invol]

/-- Identity 2: `barLeftParity` anticommutes with `barLeftDInt`. -/
private lemma barLeftParity_dInt (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftParity k A M p Y (barLeftDInt k A M p Y x) =
        -(barLeftDInt k A M p Y (barLeftParity k A M p Y x))
  | 0, Y, x => cochain_parity_d (M.obj Y) x
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp only [map_add, hu, hv]; abel
      · intro Z x a
        rw [barLeftDInt_succ_blLof, map_sub, barLeftParity_succ_blLof,
          barLeftParity_succ_blLof, barLeftParity_succ_blLof, barLeftDInt_succ_blLof]
        rw [barLeftParity_dInt A M p Z x, barLeftParity_invol A M p Z x,
          cochain_parity_d (A.Hom Y Z) a]
        simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, neg_neg, neg_sub]
        abel

private lemma barLeftDInt_parity (A : DgCat k) (M : RightDgMod k A)
    (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier) :
    barLeftDInt k A M p Y (barLeftParity k A M p Y x) =
      -(barLeftParity k A M p Y (barLeftDInt k A M p Y x)) := by
  rw [barLeftParity_dInt, neg_neg]

/-- Identity 3: `barLeftDInt ∘ barLeftDInt = 0`. -/
private lemma barLeftDInt_dInt (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftDInt k A M p Y (barLeftDInt k A M p Y x) = 0
  | 0, Y, x => (M.obj Y).d_comp_d x
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv]
      · intro Z x a
        rw [barLeftDInt_succ_blLof, map_sub, barLeftDInt_succ_blLof, barLeftDInt_succ_blLof,
          barLeftDInt_dInt A M p Z x, barLeftDInt_parity A M p Z x,
          barLeftParity_invol A M p Z x, (A.Hom Y Z).d_comp_d a]
        simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero,
          TensorProduct.neg_tmul, map_neg]
        abel

/-- Identity 4: `barLeftParity` anticommutes with `barLeftMu`. -/
private lemma barLeftParity_mu (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M (p + 1) Y).carrier),
      barLeftParity k A M p Y (barLeftMu k A M p Y x) =
        -(barLeftMu k A M p Y (barLeftParity k A M (p + 1) Y x))
  | 0, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp only [map_add, hu, hv]; abel
      · intro Z m a
        rw [barLeftMu_zero_blLof, barLeftParity_succ_blLof, barLeftMu_zero_blLof]
        change (M.obj Y).parity (M.act ((M.obj Z).parity (ofBlZero m)) a) =
          -(M.act ((M.obj Z).parity ((M.obj Z).parity (ofBlZero m))) (-((A.Hom Y Z).parity a)))
        rw [dgMod_parity_act, cochain_parity_invol, map_neg, neg_neg]
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp only [map_add, hu, hv]; abel
      · intro Z x a
        apply barLeft_succ_induction x
          (P := fun x' =>
            barLeftParity k A M (p + 1) Y (barLeftMu k A M (p + 1) Y (blLof A M (p + 1) Y Z (x' ⊗ₜ[k] a))) =
            -(barLeftMu k A M (p + 1) Y (barLeftParity k A M (p + 2) Y (blLof A M (p + 1) Y Z (x' ⊗ₜ[k] a)))))
        · simp
        · intro u v hu hv; simp only [TensorProduct.add_tmul, map_add, hu, hv]; abel
        · intro W y b
          rw [barLeftMu_succ_blLof, map_sub, barLeftParity_succ_blLof,
            barLeftParity_succ_blLof, barLeftParity_succ_blLof, barLeftParity_succ_blLof,
            barLeftMu_succ_blLof]
          rw [barLeftParity_mu A M p Z, barLeftParity_invol A M p W y,
            dgCat_parity_comp, barLeftParity_succ_blLof]
          simp only [map_neg, LinearMap.neg_apply, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
            neg_neg, neg_sub, cochain_parity_invol]
          abel

/-- Identity 5: `barLeftDInt` and `barLeftMu` anticommute. -/
private lemma barLeftDInt_mu (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M (p + 1) Y).carrier),
      barLeftDInt k A M p Y (barLeftMu k A M p Y x) +
        barLeftMu k A M p Y (barLeftDInt k A M (p + 1) Y x) = 0
  | 0, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp only [map_add]; rw [add_add_add_comm, hu, hv, add_zero]
      · intro Z m a
        rw [barLeftMu_zero_blLof, barLeftDInt_succ_blLof, map_sub,
          barLeftMu_zero_blLof, barLeftMu_zero_blLof]
        change (M.obj Y).d (M.act ((M.obj Z).parity (ofBlZero m)) a) +
          (M.act ((M.obj Z).parity ((M.obj Z).d (ofBlZero m))) a -
           M.act ((M.obj Z).parity ((M.obj Z).parity (ofBlZero m))) ((A.Hom Y Z).d a)) = 0
        rw [dgMod_d_act_parity, cochain_d_parity, cochain_parity_invol, map_neg, LinearMap.neg_apply]
        abel
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp only [map_add]; rw [add_add_add_comm, hu, hv, add_zero]
      · intro Z x a
        apply barLeft_succ_induction x
          (P := fun x' =>
            barLeftDInt k A M (p + 1) Y (barLeftMu k A M (p + 1) Y (blLof A M (p + 1) Y Z (x' ⊗ₜ[k] a))) +
            barLeftMu k A M (p + 1) Y (barLeftDInt k A M (p + 2) Y (blLof A M (p + 1) Y Z (x' ⊗ₜ[k] a))) = 0)
        · simp
        · intro u v hu hv
          simp only [TensorProduct.add_tmul, map_add]
          rw [add_add_add_comm, hu, hv, add_zero]
        · intro W y b
          let lx : (BarLeftMod k A M (p + 1) Z).carrier := blLof A M p Z W (y ⊗ₜ[k] b)
          have hIH' : barLeftDInt k A M p Z (barLeftMu k A M p Z lx) =
              -(barLeftMu k A M p Z (barLeftDInt k A M (p + 1) Z lx)) :=
            eq_neg_of_add_eq_zero_left (barLeftDInt_mu A M p Z lx)
          have hP4 : barLeftParity k A M p Z (barLeftMu k A M p Z lx) =
              -(barLeftMu k A M p Z (barLeftParity k A M (p + 1) Z lx)) :=
            barLeftParity_mu A M p Z lx
          rw [barLeftMu_succ_blLof, map_sub, barLeftDInt_succ_blLof, barLeftDInt_succ_blLof]
          rw [barLeftDInt_succ_blLof, map_sub]
          rw [barLeftDInt_succ_blLof, TensorProduct.sub_tmul, map_sub, map_sub,
            barLeftMu_succ_blLof, barLeftMu_succ_blLof]
          rw [barLeftParity_succ_blLof, barLeftMu_succ_blLof]
          rw [barLeftDInt_parity A M p W y, barLeftParity_invol A M p W y,
            dgCat_d_comp_parity, cochain_d_parity (A.Hom Z W) b]
          change (blLof A M p Y Z (barLeftDInt k A M p Z (barLeftMu k A M p Z lx) ⊗ₜ[k] a) -
            blLof A M p Y Z (barLeftParity k A M p Z (barLeftMu k A M p Z lx) ⊗ₜ[k] (A.Hom Y Z).d a)) - _ + _ = 0
          rw [hIH', hP4, barLeftDInt_succ_blLof, barLeftParity_succ_blLof]
          simp only [map_sub, map_add, map_neg, LinearMap.neg_apply,
            TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.sub_tmul,
            TensorProduct.tmul_add, neg_neg, cochain_parity_invol]
          abel

/-- Identity 6: `barLeftMu ∘ barLeftMu = 0`. -/
private lemma barLeftMu_mu (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M (p + 2) Y).carrier),
      barLeftMu k A M p Y (barLeftMu k A M (p + 1) Y x) = 0
  | 0, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv]
      · intro Z x a
        apply barLeft_succ_induction x
          (P := fun x' => barLeftMu k A M 0 Y (barLeftMu k A M 1 Y (blLof A M 1 Y Z (x' ⊗ₜ[k] a))) = 0)
        · simp
        · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv]
        · intro W m b
          rw [barLeftMu_succ_blLof, map_sub, barLeftMu_zero_blLof,
            barLeftMu_zero_blLof, barLeftMu_zero_blLof]
          change M.act ((M.obj Z).parity (M.act ((M.obj W).parity (ofBlZero m)) b)) a -
            M.act ((M.obj W).parity ((M.obj W).parity (ofBlZero m))) (A.comp ((A.Hom Z W).parity b) a) = 0
          rw [dgMod_parity_act, cochain_parity_invol, M.act_assoc, sub_self]
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv]
      · intro Z x a
        apply barLeft_succ_induction x
          (P := fun x' => barLeftMu k A M (p + 1) Y (barLeftMu k A M (p + 2) Y (blLof A M (p + 2) Y Z (x' ⊗ₜ[k] a))) = 0)
        · simp
        · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv]
        · intro W y b
          apply barLeft_succ_induction y
            (P := fun y' => barLeftMu k A M (p + 1) Y (barLeftMu k A M (p + 2) Y
              (blLof A M (p + 2) Y Z (blLof A M (p + 1) Z W (y' ⊗ₜ[k] b) ⊗ₜ[k] a))) = 0)
          · simp
          · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv]
          · intro V z0 c
            let ly : (BarLeftMod k A M (p + 1) W).carrier := blLof A M p W V (z0 ⊗ₜ[k] c)
            let lx : (BarLeftMod k A M (p + 2) Z).carrier := blLof A M (p + 1) Z W (ly ⊗ₜ[k] b)
            have hIH : barLeftMu k A M p Z (barLeftMu k A M (p + 1) Z lx) = 0 :=
              barLeftMu_mu A M p Z lx
            have hP4 : barLeftParity k A M p W (barLeftMu k A M p W ly) =
                -(barLeftMu k A M p W (barLeftParity k A M (p + 1) W ly)) :=
              barLeftParity_mu A M p W ly
            rw [barLeftMu_succ_blLof, map_sub]
            change barLeftMu k A M (p + 1) Y (blLof A M (p + 1) Y Z (barLeftMu k A M (p + 1) Z lx ⊗ₜ[k] a)) -
              barLeftMu k A M (p + 1) Y
                (blLof A M (p + 1) Y W (barLeftParity k A M (p + 1) W ly ⊗ₜ[k] A.comp ((A.Hom Z W).parity b) a)) = 0
            have h1 : barLeftMu k A M (p + 1) Y (blLof A M (p + 1) Y Z (barLeftMu k A M (p + 1) Z lx ⊗ₜ[k] a)) =
                blLof A M p Y W (-(barLeftParity k A M p W (barLeftMu k A M p W ly)) ⊗ₜ[k] A.comp ((A.Hom Z W).parity b) a) +
                blLof A M p Y V (z0 ⊗ₜ[k] A.comp (A.comp c ((A.Hom Z W).parity b)) a) := by
              have hx_exp : barLeftMu k A M (p + 1) Z lx =
                  blLof A M p Z W (barLeftMu k A M p W ly ⊗ₜ[k] b) -
                  blLof A M p Z V (barLeftParity k A M p V z0 ⊗ₜ[k] A.comp ((A.Hom W V).parity c) b) :=
                barLeftMu_succ_blLof A M p Z W V z0 c b
              rw [hx_exp, TensorProduct.sub_tmul, map_sub, map_sub,
                barLeftMu_succ_blLof, barLeftMu_succ_blLof]
              have hcomb :
                  barLeftMu k A M p Z (blLof A M p Z W (barLeftMu k A M p W ly ⊗ₜ[k] b)) -
                  barLeftMu k A M p Z (blLof A M p Z V (barLeftParity k A M p V z0 ⊗ₜ[k] A.comp ((A.Hom W V).parity c) b)) = 0 := by
                rw [← map_sub, ← hx_exp, hIH]
              rw [sub_eq_zero.mp hcomb, barLeftParity_invol A M p V z0, dgCat_parity_comp,
                cochain_parity_invol (A.Hom W V) c]
              simp only [map_neg]
              abel
            have h2 : barLeftMu k A M (p + 1) Y
                (blLof A M (p + 1) Y W (barLeftParity k A M (p + 1) W ly ⊗ₜ[k] A.comp ((A.Hom Z W).parity b) a)) =
                blLof A M p Y W (barLeftMu k A M p W (barLeftParity k A M (p + 1) W ly) ⊗ₜ[k]
                  A.comp ((A.Hom Z W).parity b) a) +
                blLof A M p Y V (z0 ⊗ₜ[k] A.comp c (A.comp ((A.Hom Z W).parity b) a)) := by
              have hy_exp : barLeftParity k A M (p + 1) W ly =
                  blLof A M p W V (barLeftParity k A M p V z0 ⊗ₜ[k] (-((A.Hom W V).parity c))) :=
                barLeftParity_succ_blLof A M p W V z0 c
              rw [hy_exp, barLeftMu_succ_blLof, ← hy_exp, barLeftParity_invol A M p V z0,
                map_neg, cochain_parity_invol (A.Hom W V) c]
              simp only [map_neg, LinearMap.neg_apply, TensorProduct.tmul_neg, sub_neg_eq_add]
            rw [h1, h2, hP4]
            simp only [TensorProduct.neg_tmul, neg_neg, A.comp_assoc, sub_self]

end BarLeftIdentities

section BarDifferentialAndAction

variable {k : Type} [CommRing k]

private lemma barDInt_grade (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (n : ℤ) (z : BarResCarrier k A M X) (hz : z ∈ barGrade k A M X n) :
    barDInt k A M X z ∈ barGrade k A M X (n + 1) := by
  apply barGrade_induction hz
  · simp
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro p Y i x a hx ha
    rw [barDInt_brLof]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 := barGrade_brLof_mem A M X p Y (barLeftDInt_grade A M p Y i x hx) ha
      have hd : (i + 1) + (n - i) = n + 1 := by omega
      exact hd ▸ h1
    · have h2 := barGrade_brLof_mem A M X p Y (barLeftParity_grade A M p Y hx)
        ((A.Hom X Y).d_grade _ a ha)
      have hd : i + ((n - i) + 1) = n + 1 := by omega
      exact hd ▸ h2

private lemma barDBar_grade (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (n : ℤ) (z : BarResCarrier k A M X) (hz : z ∈ barGrade k A M X n) :
    barDBar k A M X z ∈ barGrade k A M X (n + 1) := by
  apply barGrade_induction hz
  · simp
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro p Y i x a hx ha
    cases p with
    | zero =>
        rw [barDBar_zero_brLof]
        exact Submodule.zero_mem _
    | succ p =>
        apply barLeftGrade_induction hx
          (P := fun x' => barDBar k A M X (brLof A M X (p + 1) Y (x' ⊗ₜ[k] a)) ∈
            barGrade k A M X (n + 1))
        · simp
        · intro u v hu hv
          rw [TensorProduct.add_tmul, map_add, map_add]
          exact Submodule.add_mem _ hu hv
        · intro W j y a1 hy ha1
          rw [barDBar_succ_brLof]
          refine Submodule.sub_mem _ ?_ ?_
          · have hmu := barLeftMu_grade A M p Y i _ (by
              have h1 := barLeftGrade_blLof_mem A M p Y W hy ha1
              have hd : j + (i - j + 1) - 1 = i := by omega
              exact hd ▸ h1)
            have h2 := barGrade_brLof_mem A M X p Y hmu ha
            have hd : (i + 1) + (n - i) = n + 1 := by omega
            exact hd ▸ h2
          · have hcomp := A.comp_grade ha1 ha
            have h2 := barGrade_brLof_mem A M X p W (barLeftParity_grade A M p W hy) hcomp
            have hd : j + ((i - j + 1) + (n - i)) = n + 1 := by omega
            exact hd ▸ h2

private lemma barD_grade (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (n : ℤ) (z : BarResCarrier k A M X) (hz : z ∈ barGrade k A M X n) :
    barD k A M X z ∈ barGrade k A M X (n + 1) :=
  Submodule.add_mem _ (barDInt_grade A M X n z hz) (barDBar_grade A M X n z hz)

private lemma barDInt_dInt (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (z : BarResCarrier k A M X) :
    barDInt k A M X (barDInt k A M X z) = 0 := by
  apply barRes_induction z
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Y x a
    rw [barDInt_brLof, map_add, barDInt_brLof, barDInt_brLof,
      barLeftDInt_dInt A M p Y x, barLeftDInt_parity A M p Y x,
      barLeftParity_invol A M p Y x, (A.Hom X Y).d_comp_d a]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero,
      TensorProduct.neg_tmul, map_neg]
    abel

private lemma barDInt_dBar_add (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (z : BarResCarrier k A M X) :
    barDInt k A M X (barDBar k A M X z) + barDBar k A M X (barDInt k A M X z) = 0 := by
  apply barRes_induction z
  · simp
  · intro u v hu hv; simp only [map_add]; rw [add_add_add_comm, hu, hv, add_zero]
  · intro p Y x a0
    cases p with
    | zero =>
        rw [barDBar_zero_brLof, map_zero, zero_add, barDInt_brLof, map_add,
          barDBar_zero_brLof, barDBar_zero_brLof, add_zero]
    | succ p =>
        apply barLeft_succ_induction x
          (P := fun x' =>
            barDInt k A M X (barDBar k A M X (brLof A M X (p + 1) Y (x' ⊗ₜ[k] a0))) +
            barDBar k A M X (barDInt k A M X (brLof A M X (p + 1) Y (x' ⊗ₜ[k] a0))) = 0)
        · simp
        · intro u v hu hv
          simp only [TensorProduct.add_tmul, map_add]
          rw [add_add_add_comm, hu, hv, add_zero]
        · intro W y a1
          let lx : (BarLeftMod k A M (p + 1) Y).carrier := blLof A M p Y W (y ⊗ₜ[k] a1)
          have hIH' : barLeftDInt k A M p Y (barLeftMu k A M p Y lx) =
              -(barLeftMu k A M p Y (barLeftDInt k A M (p + 1) Y lx)) :=
            eq_neg_of_add_eq_zero_left (barLeftDInt_mu A M p Y lx)
          have hP4 : barLeftParity k A M p Y (barLeftMu k A M p Y lx) =
              -(barLeftMu k A M p Y (barLeftParity k A M (p + 1) Y lx)) :=
            barLeftParity_mu A M p Y lx
          rw [barDBar_succ_brLof, map_sub, barDInt_brLof, barDInt_brLof]
          rw [barDInt_brLof, map_add]
          rw [barLeftDInt_succ_blLof, TensorProduct.sub_tmul, map_sub, map_sub,
            barDBar_succ_brLof, barDBar_succ_brLof]
          rw [barLeftParity_succ_blLof, barDBar_succ_brLof]
          rw [barLeftDInt_parity A M p W y, barLeftParity_invol A M p W y,
            dgCat_d_comp_parity A a1 a0]
          change (brLof A M X p Y (barLeftDInt k A M p Y (barLeftMu k A M p Y lx) ⊗ₜ[k] a0) +
            brLof A M X p Y (barLeftParity k A M p Y (barLeftMu k A M p Y lx) ⊗ₜ[k] (A.Hom X Y).d a0)) - _ + _ = 0
          rw [hIH', hP4, barLeftDInt_succ_blLof, barLeftParity_succ_blLof]
          simp only [map_sub, map_add, map_neg, LinearMap.neg_apply, TensorProduct.neg_tmul,
            TensorProduct.tmul_neg, TensorProduct.sub_tmul, TensorProduct.tmul_add, neg_neg]
          abel

private lemma barDBar_dBar (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (z : BarResCarrier k A M X) :
    barDBar k A M X (barDBar k A M X z) = 0 := by
  apply barRes_induction z
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Y x a0
    cases p with
    | zero =>
        rw [barDBar_zero_brLof, map_zero]
    | succ p =>
        cases p with
        | zero =>
            apply barLeft_succ_induction x
              (P := fun x' => barDBar k A M X (barDBar k A M X (brLof A M X 1 Y (x' ⊗ₜ[k] a0))) = 0)
            · simp
            · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv]
            · intro W m a1
              rw [barDBar_succ_brLof, map_sub, barDBar_zero_brLof, barDBar_zero_brLof, sub_self]
        | succ p =>
            apply barLeft_succ_induction x
              (P := fun x' => barDBar k A M X (barDBar k A M X (brLof A M X (p + 2) Y (x' ⊗ₜ[k] a0))) = 0)
            · simp
            · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv]
            · intro W y a1
              apply barLeft_succ_induction y
                (P := fun y' => barDBar k A M X (barDBar k A M X
                  (brLof A M X (p + 2) Y (blLof A M (p + 1) Y W (y' ⊗ₜ[k] a1) ⊗ₜ[k] a0))) = 0)
              · simp
              · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv]
              · intro V z0 a2
                let ly : (BarLeftMod k A M (p + 1) W).carrier := blLof A M p W V (z0 ⊗ₜ[k] a2)
                let lx : (BarLeftMod k A M (p + 2) Y).carrier := blLof A M (p + 1) Y W (ly ⊗ₜ[k] a1)
                have hIH : barLeftMu k A M p Y (barLeftMu k A M (p + 1) Y lx) = 0 :=
                  barLeftMu_mu A M p Y lx
                have hP4 : barLeftParity k A M p W (barLeftMu k A M p W ly) =
                    -(barLeftMu k A M p W (barLeftParity k A M (p + 1) W ly)) :=
                  barLeftParity_mu A M p W ly
                rw [barDBar_succ_brLof, map_sub]
                change barDBar k A M X (brLof A M X (p + 1) Y (barLeftMu k A M (p + 1) Y lx ⊗ₜ[k] a0)) -
                  barDBar k A M X (brLof A M X (p + 1) W (barLeftParity k A M (p + 1) W ly ⊗ₜ[k] A.comp a1 a0)) = 0
                have h1 : barDBar k A M X (brLof A M X (p + 1) Y (barLeftMu k A M (p + 1) Y lx ⊗ₜ[k] a0)) =
                    brLof A M X p W (-(barLeftParity k A M p W (barLeftMu k A M p W ly)) ⊗ₜ[k] A.comp a1 a0) +
                    brLof A M X p V (z0 ⊗ₜ[k] A.comp (A.comp ((A.Hom W V).parity a2) a1) a0) := by
                  have hx_exp : barLeftMu k A M (p + 1) Y lx =
                      blLof A M p Y W (barLeftMu k A M p W ly ⊗ₜ[k] a1) -
                      blLof A M p Y V (barLeftParity k A M p V z0 ⊗ₜ[k] A.comp ((A.Hom W V).parity a2) a1) :=
                    barLeftMu_succ_blLof A M p Y W V z0 a2 a1
                  rw [hx_exp, TensorProduct.sub_tmul, map_sub, map_sub,
                    barDBar_succ_brLof, barDBar_succ_brLof]
                  have hcomb :
                      barLeftMu k A M p Y (blLof A M p Y W (barLeftMu k A M p W ly ⊗ₜ[k] a1)) -
                      barLeftMu k A M p Y (blLof A M p Y V (barLeftParity k A M p V z0 ⊗ₜ[k] A.comp ((A.Hom W V).parity a2) a1)) = 0 := by
                    rw [← map_sub, ← hx_exp, hIH]
                  rw [sub_eq_zero.mp hcomb, barLeftParity_invol A M p V z0]
                  simp only [map_neg]
                  abel
                have h2 : barDBar k A M X (brLof A M X (p + 1) W (barLeftParity k A M (p + 1) W ly ⊗ₜ[k] A.comp a1 a0)) =
                    brLof A M X p W (barLeftMu k A M p W (barLeftParity k A M (p + 1) W ly) ⊗ₜ[k] A.comp a1 a0) +
                    brLof A M X p V (z0 ⊗ₜ[k] A.comp ((A.Hom W V).parity a2) (A.comp a1 a0)) := by
                  have hy_exp : barLeftParity k A M (p + 1) W ly =
                      blLof A M p W V (barLeftParity k A M p V z0 ⊗ₜ[k] (-((A.Hom W V).parity a2))) :=
                    barLeftParity_succ_blLof A M p W V z0 a2
                  rw [hy_exp, barDBar_succ_brLof, ← hy_exp, barLeftParity_invol A M p V z0]
                  simp only [map_neg, LinearMap.neg_apply, TensorProduct.tmul_neg, sub_neg_eq_add]
                rw [h1, h2, hP4]
                simp only [TensorProduct.neg_tmul, neg_neg, A.comp_assoc, sub_self]

private lemma barD_comp_barD (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (z : BarResCarrier k A M X) :
    barD k A M X (barD k A M X z) = 0 := by
  unfold barD
  simp only [LinearMap.add_apply, map_add]
  have h1 := barDInt_dInt A M X z
  have h2 := barDInt_dBar_add A M X z
  have h3 := barDBar_dBar A M X z
  calc
    barDInt k A M X (barDInt k A M X z) + barDBar k A M X (barDInt k A M X z) +
        (barDInt k A M X (barDBar k A M X z) + barDBar k A M X (barDBar k A M X z))
      = barDInt k A M X (barDInt k A M X z) +
          (barDInt k A M X (barDBar k A M X z) + barDBar k A M X (barDInt k A M X z)) +
          barDBar k A M X (barDBar k A M X z) := by abel
    _ = 0 := by rw [h1, h2, h3]; simp

private lemma barAct_grade (A : DgCat k) (M : RightDgMod k A)
    {X Y : A.Obj} {p q : ℤ} {x : BarResCarrier k A M Y} {a : (A.Hom X Y).carrier}
    (hx : x ∈ barGrade k A M Y p) (ha : a ∈ (A.Hom X Y).grade q) :
    barAct k A M x a ∈ barGrade k A M X (p + q) := by
  apply barGrade_induction hx (P := fun x' => barAct k A M x' a ∈ barGrade k A M X (p + q))
  · simp
  · intro u v hu hv; simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv
  · intro r Z i y a0 hy ha0
    rw [barAct_brLof]
    have h1 := barGrade_brLof_mem A M X r Z hy (A.comp_grade ha0 ha)
    have hd : i + (p - i + q) = p + q := by omega
    exact hd ▸ h1

private lemma barAct_id (A : DgCat k) (M : RightDgMod k A)
    {X : A.Obj} (z : BarResCarrier k A M X) :
    barAct k A M z (A.id X) = z := by
  apply barRes_induction z (P := fun z' => barAct k A M z' (A.id X) = z')
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Y x a
    rw [barAct_brLof, A.comp_id]

private lemma barAct_assoc (A : DgCat k) (M : RightDgMod k A)
    {X Y Z : A.Obj} (z : BarResCarrier k A M Z)
    (b : (A.Hom Y Z).carrier) (a : (A.Hom X Y).carrier) :
    barAct k A M (barAct k A M z b) a = barAct k A M z (A.comp b a) := by
  apply barRes_induction z
    (P := fun z' => barAct k A M (barAct k A M z' b) a = barAct k A M z' (A.comp b a))
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p W x a0
    rw [barAct_brLof, barAct_brLof, barAct_brLof, A.comp_assoc]

private lemma barD_barAct (A : DgCat k) (M : RightDgMod k A)
    {X Y : A.Obj} {p : ℤ} {z : BarResCarrier k A M Y} {a : (A.Hom X Y).carrier}
    (hz : z ∈ barGrade k A M Y p) :
    barD k A M X (barAct k A M z a) =
      barAct k A M (barD k A M Y z) a +
        (Int.negOnePow p : ℤ) • barAct k A M z ((A.Hom X Y).d a) := by
  apply barGrade_induction hz
    (P := fun z' => barD k A M X (barAct k A M z' a) =
      barAct k A M (barD k A M Y z') a +
        (Int.negOnePow p : ℤ) • barAct k A M z' ((A.Hom X Y).d a))
  · simp
  · intro u v hu hv
    simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]
    abel
  · intro r Z i y a0 hy ha0
    have hpar_y : barLeftParity k A M r Z y = (Int.negOnePow i : ℤ) • y :=
      barLeftParity_of_mem A M r Z i y hy
    have hInt : barDInt k A M X (barAct k A M (brLof A M Y r Z (y ⊗ₜ[k] a0)) a) =
        barAct k A M (barDInt k A M Y (brLof A M Y r Z (y ⊗ₜ[k] a0))) a +
        (Int.negOnePow p : ℤ) • barAct k A M (brLof A M Y r Z (y ⊗ₜ[k] a0)) ((A.Hom X Y).d a) := by
      rw [barAct_brLof, barDInt_brLof, barDInt_brLof, map_add, LinearMap.add_apply,
        barAct_brLof, barAct_brLof, barAct_brLof, A.d_comp ha0, TensorProduct.tmul_add, map_add,
        hpar_y]
      simp only [zsmul_tmul_left, zsmul_tmul_right, map_zsmul]
      rw [negOnePow_zsmul_zsmul]
      have hd : p - i + i = p := by omega
      rw [hd, add_assoc]
    have hBar : barDBar k A M X (barAct k A M (brLof A M Y r Z (y ⊗ₜ[k] a0)) a) =
        barAct k A M (barDBar k A M Y (brLof A M Y r Z (y ⊗ₜ[k] a0))) a := by
      cases r with
      | zero =>
          rw [barAct_brLof, barDBar_zero_brLof, barDBar_zero_brLof, map_zero, LinearMap.zero_apply]
      | succ r =>
          apply barLeft_succ_induction y
            (P := fun y' =>
              barDBar k A M X (barAct k A M (brLof A M Y (r + 1) Z (y' ⊗ₜ[k] a0)) a) =
              barAct k A M (barDBar k A M Y (brLof A M Y (r + 1) Z (y' ⊗ₜ[k] a0))) a)
          · simp
          · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv]
          · intro W y0 a1
            rw [barAct_brLof, barDBar_succ_brLof, barDBar_succ_brLof,
              map_sub, LinearMap.sub_apply, barAct_brLof, barAct_brLof, A.comp_assoc]
    unfold barD
    simp only [LinearMap.add_apply, map_add, hInt, hBar]
    abel

end BarDifferentialAndAction

section AugmentationAndQuasiIso

variable {k : Type} [CommRing k]

private lemma barAug_barAct (A : DgCat k) (M : RightDgMod k A)
    {X Y : A.Obj} (z : BarResCarrier k A M Y) (a : (A.Hom X Y).carrier) :
    barAug k A M X (barAct k A M z a) = M.act (barAug k A M Y z) a := by
  apply barRes_induction z
    (P := fun z' => barAug k A M X (barAct k A M z' a) = M.act (barAug k A M Y z') a)
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Z x a0
    cases p with
    | zero =>
        rw [barAct_brLof, barAug_zero_brLof, barAug_zero_brLof, ← M.act_assoc]
    | succ p =>
        rw [barAct_brLof, barAug_succ_brLof, barAug_succ_brLof, map_zero, LinearMap.zero_apply]

private lemma barAug_grade (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (n : ℤ) (z : BarResCarrier k A M X) (hz : z ∈ barGrade k A M X n) :
    barAug k A M X z ∈ (M.obj X).grade n := by
  apply barGrade_induction hz
  · simp
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro p Y i x a hx ha
    cases p with
    | zero =>
        rw [barAug_zero_brLof]
        have h1 := M.act_grade hx ha
        have hd : i + (n - i) = n := by omega
        exact hd ▸ h1
    | succ p =>
        rw [barAug_succ_brLof]
        exact Submodule.zero_mem _

private lemma barAug_d (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (z : BarResCarrier k A M X) :
    (M.obj X).d (barAug k A M X z) = barAug k A M X (barD k A M X z) := by
  apply barRes_induction z
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Y x a0
    unfold barD
    simp only [LinearMap.add_apply, map_add]
    cases p with
    | zero =>
        rw [barAug_zero_brLof, barDInt_brLof, barDBar_zero_brLof, map_zero, add_zero,
          map_add, barAug_zero_brLof, barAug_zero_brLof]
        exact dgMod_d_act_parity M x a0
    | succ p =>
        rw [barAug_succ_brLof, map_zero, barDInt_brLof, map_add, barAug_succ_brLof,
          barAug_succ_brLof, add_zero, zero_add]
        cases p with
        | zero =>
            apply barLeft_succ_induction x
              (P := fun x' => 0 = barAug k A M X (barDBar k A M X (brLof A M X 1 Y (x' ⊗ₜ[k] a0))))
            · simp
            · intro u v hu hv
              simp only [TensorProduct.add_tmul, map_add]
              rw [← hu, ← hv, add_zero]
            · intro W m a1
              rw [barDBar_succ_brLof, map_sub, barAug_zero_brLof, barAug_zero_brLof,
                barLeftMu_zero_blLof]
              change 0 = M.act (M.act ((M.obj W).parity m) a1) a0 -
                M.act ((M.obj W).parity m) (A.comp a1 a0)
              rw [M.act_assoc, sub_self]
        | succ p =>
            apply barLeft_succ_induction x
              (P := fun x' => 0 = barAug k A M X (barDBar k A M X (brLof A M X (p + 2) Y (x' ⊗ₜ[k] a0))))
            · simp
            · intro u v hu hv
              simp only [TensorProduct.add_tmul, map_add]
              rw [← hu, ← hv, add_zero]
            · intro W y a1
              rw [barDBar_succ_brLof, map_sub, barAug_succ_brLof, barAug_succ_brLof, sub_self]

/-- Section `σ_M : M(X) → B(M)(X)`, sending `m ↦ m ⊗ id_X` in bar degree `0`. -/
private noncomputable def barSection (A : DgCat k) (M : RightDgMod k A) (X : A.Obj) :
    (M.obj X).carrier →ₗ[k] BarResCarrier k A M X :=
  (brLof A M X 0 X).comp
    ((TensorProduct.mk k (BarLeftMod k A M 0 X).carrier (A.Hom X X).carrier).flip (A.id X))

private lemma barSection_apply (A : DgCat k) (M : RightDgMod k A) (X : A.Obj)
    (m : (M.obj X).carrier) :
    barSection A M X m = brLof A M X 0 X (toBlZero m ⊗ₜ[k] A.id X) := by
  rfl

private lemma barSection_grade (A : DgCat k) (M : RightDgMod k A) (X : A.Obj)
    {n : ℤ} {m : (M.obj X).carrier} (hm : m ∈ (M.obj X).grade n) :
    barSection A M X m ∈ barGrade k A M X n := by
  rw [barSection_apply]
  have h1 := barGrade_brLof_mem A M X 0 X (x := toBlZero m) hm (A.id_mem X)
  simpa using h1

private lemma barAug_comp_section (A : DgCat k) (M : RightDgMod k A) (X : A.Obj)
    (m : (M.obj X).carrier) :
    barAug k A M X (barSection A M X m) = m := by
  rw [barSection_apply, barAug_zero_brLof]
  exact M.act_id m

private lemma barD_comp_section (A : DgCat k) (M : RightDgMod k A) (X : A.Obj)
    (m : (M.obj X).carrier) :
    barD k A M X (barSection A M X m) = barSection A M X ((M.obj X).d m) := by
  rw [barSection_apply, barSection_apply]
  unfold barD
  simp only [LinearMap.add_apply, barDInt_brLof, barDBar_zero_brLof, add_zero, A.d_id,
    TensorProduct.tmul_zero, map_zero]
  rfl

/-- Explicit contracting homotopy `s : B_p(M)(X) → B_{p+1}(M)(X)` of degree `-1`:
`s(x ⊗ a_0) = - (barLeftParity(x) ⊗ a_0) ⊗ id_X`. -/
private noncomputable def barHomotopy (A : DgCat k) (M : RightDgMod k A) (X : A.Obj) :
    BarResCarrier k A M X →ₗ[k] BarResCarrier k A M X :=
  letI : DecidableEq A.Obj := Classical.decEq A.Obj
  DirectSum.toModule k ℕ _ fun p =>
    -((brLof A M X (p + 1) X).comp
      (((TensorProduct.mk k (BarLeftMod k A M (p + 1) X).carrier (A.Hom X X).carrier).flip
        (A.id X)).comp
        (DirectSum.toModule k A.Obj _ fun Y =>
          (blLof A M p X Y).comp
            (TensorProduct.map (barLeftParity k A M p Y) LinearMap.id))))

private lemma barHomotopy_brLof (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (p : ℕ) (Y : A.Obj)
    (x : (BarLeftMod k A M p Y).carrier) (a0 : (A.Hom X Y).carrier) :
    barHomotopy A M X (brLof A M X p Y (x ⊗ₜ[k] a0)) =
      -(brLof A M X (p + 1) X (blLof A M p X Y (barLeftParity k A M p Y x ⊗ₜ[k] a0) ⊗ₜ[k] A.id X)) := by
  change toRes
    (fun p' =>
      -((brLof A M X (p' + 1) X).comp
        (((TensorProduct.mk k (BarLeftMod k A M (p' + 1) X).carrier (A.Hom X X).carrier).flip
          (A.id X)).comp
          (toCol fun Y' =>
            (blLof A M p' X Y').comp
              (TensorProduct.map (barLeftParity k A M p' Y') LinearMap.id)))))
    (brColLof A M X p (colLof A M X p Y (x ⊗ₜ[k] a0))) = _
  rw [toRes_brColLof, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    toCol_colLof, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private lemma barHomotopy_grade (A : DgCat k) (M : RightDgMod k A) (X : A.Obj)
    {n : ℤ} {z : BarResCarrier k A M X} (hz : z ∈ barGrade k A M X n) :
    barHomotopy A M X z ∈ barGrade k A M X (n - 1) := by
  apply barGrade_induction hz
  · simp
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro p Y i x a0 hx ha0
    rw [barHomotopy_brLof]
    refine Submodule.neg_mem _ ?_
    have h1 := barLeftGrade_blLof_mem A M p X Y (barLeftParity_grade A M p Y hx) ha0
    have h2 := barGrade_brLof_mem A M X (p + 1) X h1 (A.id_mem X)
    have hd : i + (n - i) - 1 + 0 = n - 1 := by omega
    exact hd ▸ h2

/-- Contracting homotopy identity: `d_B ∘ s + s ∘ d_B = id - σ ∘ η`. -/
private lemma barD_homotopy_add_homotopy_d (A : DgCat k) (M : RightDgMod k A)
    (X : A.Obj) (z : BarResCarrier k A M X) :
    barD k A M X (barHomotopy A M X z) + barHomotopy A M X (barD k A M X z) =
      z - barSection A M X (barAug k A M X z) := by
  apply barRes_induction z
  · simp
  · intro u v hu hv
    simp only [map_add]
    rw [add_add_add_comm, hu, hv]
    abel
  · intro p Y x a0
    have hIntPart :
        barDInt k A M X (barHomotopy A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
        barHomotopy A M X (barDInt k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) = 0 := by
      rw [barHomotopy_brLof, map_neg, barDInt_brLof, barLeftDInt_succ_blLof,
        A.d_id, TensorProduct.tmul_zero, map_zero, add_zero,
        barDInt_brLof, map_add, barHomotopy_brLof, barHomotopy_brLof,
        barLeftDInt_parity A M p Y x, barLeftParity_invol A M p Y x]
      simp only [TensorProduct.sub_tmul, TensorProduct.neg_tmul, map_sub, map_neg]
      abel
    have hBarPart :
        barDBar k A M X (barHomotopy A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
        barHomotopy A M X (barDBar k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) =
        brLof A M X p Y (x ⊗ₜ[k] a0) -
        barSection A M X (barAug k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) := by
      cases p with
      | zero =>
          rw [barHomotopy_brLof, map_neg, barDBar_succ_brLof, barLeftMu_zero_blLof,
            barDBar_zero_brLof, map_zero, add_zero, barAug_zero_brLof, barSection_apply]
          have hpar : (M.obj Y).parity ((M.obj Y).parity (ofBlZero x)) = ofBlZero x :=
            cochain_parity_invol (M.obj Y) (ofBlZero x)
          change -(brLof A M X 0 X
              (toBlZero (M.act ((M.obj Y).parity ((M.obj Y).parity (ofBlZero x))) a0) ⊗ₜ[k] A.id X) -
            brLof A M X 0 Y
              (toBlZero ((M.obj Y).parity ((M.obj Y).parity (ofBlZero x))) ⊗ₜ[k] A.comp a0 (A.id X))) = _
          rw [hpar, A.comp_id, neg_sub]
          rfl
      | succ p =>
          rw [barAug_succ_brLof, map_zero, sub_zero]
          apply barLeft_succ_induction x
            (P := fun x' =>
              barDBar k A M X (barHomotopy A M X (brLof A M X (p + 1) Y (x' ⊗ₜ[k] a0))) +
              barHomotopy A M X (barDBar k A M X (brLof A M X (p + 1) Y (x' ⊗ₜ[k] a0))) =
              brLof A M X (p + 1) Y (x' ⊗ₜ[k] a0))
          · simp
          · intro u v hu hv
            simp only [TensorProduct.add_tmul, map_add]
            rw [add_add_add_comm, hu, hv]
          · intro W y a1
            let lx : (BarLeftMod k A M (p + 1) Y).carrier := blLof A M p Y W (y ⊗ₜ[k] a1)
            have hP4 : barLeftParity k A M p Y (barLeftMu k A M p Y lx) =
                -(barLeftMu k A M p Y (barLeftParity k A M (p + 1) Y lx)) :=
              barLeftParity_mu A M p Y lx
            rw [barHomotopy_brLof, map_neg, barDBar_succ_brLof,
              barDBar_succ_brLof, map_sub, barHomotopy_brLof, barHomotopy_brLof]
            rw [barLeftParity_invol A M (p + 1) Y lx, A.comp_id, barLeftParity_invol A M p W y]
            have hy_exp : barLeftParity k A M (p + 1) Y lx =
                blLof A M p Y W (barLeftParity k A M p W y ⊗ₜ[k] (-((A.Hom Y W).parity a1))) :=
              barLeftParity_succ_blLof A M p Y W y a1
            have hmu_exp : barLeftMu k A M (p + 1) X
                (blLof A M (p + 1) X Y (barLeftParity k A M (p + 1) Y lx ⊗ₜ[k] a0)) =
                blLof A M p X Y (barLeftMu k A M p Y (barLeftParity k A M (p + 1) Y lx) ⊗ₜ[k] a0) +
                blLof A M p X W (y ⊗ₜ[k] A.comp a1 a0) := by
              rw [hy_exp, barLeftMu_succ_blLof, ← hy_exp, barLeftParity_invol A M p W y,
                map_neg, cochain_parity_invol (A.Hom Y W) a1]
              simp only [map_neg, LinearMap.neg_apply, TensorProduct.tmul_neg, sub_neg_eq_add]
            change -(brLof A M X (p + 1) X (barLeftMu k A M (p + 1) X
                  (blLof A M (p + 1) X Y (barLeftParity k A M (p + 1) Y lx ⊗ₜ[k] a0)) ⊗ₜ[k] A.id X) -
                brLof A M X (p + 1) Y (lx ⊗ₜ[k] a0)) + _ = _
            rw [hmu_exp, hP4]
            simp only [TensorProduct.add_tmul, TensorProduct.neg_tmul, map_add, map_neg, neg_neg]
            abel
    unfold barD
    simp only [LinearMap.add_apply, map_add]
    calc
      barDInt k A M X (barHomotopy A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
          barDBar k A M X (barHomotopy A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
          (barHomotopy A M X (barDInt k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
           barHomotopy A M X (barDBar k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))))
        = (barDInt k A M X (barHomotopy A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
            barHomotopy A M X (barDInt k A M X (brLof A M X p Y (x ⊗ₜ[k] a0)))) +
          (barDBar k A M X (barHomotopy A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
            barHomotopy A M X (barDBar k A M X (brLof A M X p Y (x ⊗ₜ[k] a0)))) := by abel
      _ = _ := by rw [hIntPart, hBarPart, zero_add]

private lemma barAug_isQuasiIso (A : DgCat k) (M : RightDgMod k A) (X : A.Obj) :
    IsQuasiIso (barGrade k A M X) (barD k A M X)
      (M.obj X).grade (M.obj X).d (barAug k A M X) := by
  refine ⟨barAug_grade A M X, barAug_d A M X, fun n => ⟨?_, ?_⟩⟩
  · intro w hw hdw
    refine ⟨barSection A M X w, barSection_grade A M X hw, ?_, 0, Submodule.zero_mem _, ?_⟩
    · rw [barD_comp_section, hdw, map_zero]
    · rw [barAug_comp_section, sub_self, map_zero]
  · intro v hv hdv ⟨u, hu, hvu⟩
    refine ⟨barHomotopy A M X v + barSection A M X u,
      Submodule.add_mem _ (barHomotopy_grade A M X hv) (barSection_grade A M X hu), ?_⟩
    rw [map_add, barD_comp_section]
    have hht := barD_homotopy_add_homotopy_d A M X v
    rw [hdv, map_zero, add_zero, hvu] at hht
    rw [hht]
    abel

end AugmentationAndQuasiIso

section DgFunctorialityAndNaturality

variable {k : Type} [CommRing k]

private lemma barLeftMap_add (A : DgCat k) {M N : RightDgMod k A}
    (f g : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftMap k A (fun Z => f Z + g Z) p Y x =
        barLeftMap k A f p Y x + barLeftMap k A g p Y x
  | 0, _, _ => rfl
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp only [map_add, hu, hv]; abel
      · intro Z x a
        rw [barLeftMap_succ_blLof, barLeftMap_succ_blLof, barLeftMap_succ_blLof,
          barLeftMap_add A f g p Z x, TensorProduct.add_tmul, map_add]

private lemma barLeftMap_smul (A : DgCat k) {M N : RightDgMod k A} (c : k)
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftMap k A (fun Z => c • f Z) p Y x = c • barLeftMap k A f p Y x
  | 0, _, _ => rfl
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv, smul_add]
      · intro Z x a
        rw [barLeftMap_succ_blLof, barLeftMap_succ_blLof,
          barLeftMap_smul A c f p Z x, smul_tmul_left, map_smul]

private lemma barLeftMap_id (A : DgCat k) (M : RightDgMod k A) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftMap k A (M := M) (N := M) (fun _ => LinearMap.id) p Y x = x
  | 0, _, _ => rfl
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv]
      · intro Z x a
        rw [barLeftMap_succ_blLof, barLeftMap_id A M p Z x]

private lemma barLeftMap_comp (A : DgCat k) {M N P : RightDgMod k A}
    (g : ∀ X, (N.obj X).carrier →ₗ[k] (P.obj X).carrier)
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftMap k A (M := M) (N := P) (fun Z => (g Z).comp (f Z)) p Y x =
        barLeftMap k A g p Y (barLeftMap k A f p Y x)
  | 0, _, _ => rfl
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv]
      · intro Z x a
        rw [barLeftMap_succ_blLof, barLeftMap_succ_blLof, barLeftMap_succ_blLof,
          barLeftMap_comp A g f p Z x]

private lemma barLeftMap_grade (A : DgCat k) {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f) :
    ∀ (p : ℕ) (Y : A.Obj) (d : ℤ) (x : (BarLeftMod k A M p Y).carrier),
      x ∈ barLeftGrade k A M p Y d →
      barLeftMap k A f p Y x ∈ barLeftGrade k A N p Y (n + d)
  | 0, Y, d, x, hx => hf.1 Y d x hx
  | p + 1, Y, d, z, hz => by
      apply barLeftGrade_induction hz
      · simp
      · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro Z i x a hx ha
        rw [barLeftMap_succ_blLof]
        have h1 := barLeftGrade_blLof_mem A N p Y Z (barLeftMap_grade A hf p Z i x hx) ha
        have hd : (n + i) + (d - i + 1) - 1 = n + d := by omega
        exact hd ▸ h1

private lemma barLeftParity_map (A : DgCat k) {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftParity k A N p Y (barLeftMap k A f p Y x) =
        (Int.negOnePow n : ℤ) • barLeftMap k A f p Y (barLeftParity k A M p Y x)
  | 0, Y, x => dgModHom_parity hf Y x
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv, smul_add]
      · intro Z x a
        rw [barLeftMap_succ_blLof, barLeftParity_succ_blLof, barLeftParity_succ_blLof,
          barLeftMap_succ_blLof, barLeftParity_map A hf p Z x,
          zsmul_tmul_left, map_zsmul]

private lemma barLeftDInt_map (A : DgCat k) {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M p Y).carrier),
      barLeftDInt k A N p Y (barLeftMap k A f p Y x) -
        (Int.negOnePow n : ℤ) • barLeftMap k A f p Y (barLeftDInt k A M p Y x) =
      barLeftMap k A (dgHomD k A M N n f) p Y x
  | 0, _, _ => rfl
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv
        simp only [map_add, smul_add]
        rw [← hu, ← hv]
        abel
      · intro Z x a
        rw [barLeftMap_succ_blLof, barLeftDInt_succ_blLof, barLeftDInt_succ_blLof,
          map_sub, barLeftMap_succ_blLof, barLeftMap_succ_blLof, barLeftMap_succ_blLof,
          barLeftParity_map A hf p Z x, ← barLeftDInt_map A hf p Z x]
        simp only [TensorProduct.sub_tmul, zsmul_tmul_left, map_sub, map_zsmul, smul_sub]
        abel

private lemma barLeftMu_map (A : DgCat k) {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f) :
    ∀ (p : ℕ) (Y : A.Obj) (x : (BarLeftMod k A M (p + 1) Y).carrier),
      barLeftMu k A N p Y (barLeftMap k A f (p + 1) Y x) =
        (Int.negOnePow n : ℤ) • barLeftMap k A f p Y (barLeftMu k A M p Y x)
  | 0, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv, smul_add]
      · intro Z m a
        rw [barLeftMap_succ_blLof, barLeftMu_zero_blLof, barLeftMu_zero_blLof]
        change N.act ((N.obj Z).parity (f Z m)) a =
          (Int.negOnePow n : ℤ) • f Y (M.act ((M.obj Z).parity m) a)
        rw [dgModHom_parity hf Z m, map_zsmul, LinearMap.smul_apply, hf.2]
  | p + 1, Y, z => by
      apply barLeft_succ_induction z
      · simp
      · intro u v hu hv; simp [hu, hv, smul_add]
      · intro Z x a
        apply barLeft_succ_induction x
          (P := fun x' =>
            barLeftMu k A N (p + 1) Y (barLeftMap k A f (p + 2) Y (blLof A M (p + 1) Y Z (x' ⊗ₜ[k] a))) =
            (Int.negOnePow n : ℤ) • barLeftMap k A f (p + 1) Y (barLeftMu k A M (p + 1) Y (blLof A M (p + 1) Y Z (x' ⊗ₜ[k] a))))
        · simp
        · intro u v hu hv; simp [TensorProduct.add_tmul, hu, hv, smul_add]
        · intro W y b
          rw [barLeftMap_succ_blLof, barLeftMap_succ_blLof, barLeftMu_succ_blLof,
            barLeftMu_succ_blLof, map_sub, barLeftMap_succ_blLof, barLeftMap_succ_blLof,
            ← barLeftMap_succ_blLof A f p Z W y b, barLeftMu_map A hf p Z,
            barLeftParity_map A hf p W y]
          simp only [zsmul_tmul_left, map_zsmul, smul_sub]

private lemma barMap_add (A : DgCat k) (M N : RightDgMod k A)
    (f g : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) (X : A.Obj) :
    barMap k A (M := M) (N := N) (fun Y => f Y + g Y) X =
      barMap k A f X + barMap k A g X := by
  ext z
  apply barRes_induction z
    (P := fun z' => barMap k A (M := M) (N := N) (fun Y => f Y + g Y) X z' =
      (barMap k A f X + barMap k A g X) z')
  · simp
  · intro u v hu hv
    simp only [LinearMap.add_apply, map_add] at hu hv ⊢
    rw [hu, hv]
  · intro p Y x a
    simp only [LinearMap.add_apply, barMap_brLof, barLeftMap_add, TensorProduct.add_tmul, map_add]

private lemma barMap_smul (A : DgCat k) (M N : RightDgMod k A) (c : k)
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) (X : A.Obj) :
    barMap k A (M := M) (N := N) (fun Y => c • f Y) X =
      c • barMap k A f X := by
  ext z
  apply barRes_induction z
    (P := fun z' => barMap k A (M := M) (N := N) (fun Y => c • f Y) X z' =
      (c • barMap k A f X) z')
  · simp
  · intro u v hu hv
    simp only [LinearMap.smul_apply, map_add] at hu hv ⊢
    rw [hu, hv]
  · intro p Y x a
    simp only [LinearMap.smul_apply, barMap_brLof, barLeftMap_smul, smul_tmul_left, map_smul]

private lemma barMap_id (A : DgCat k) (M : RightDgMod k A) (X : A.Obj) :
    barMap k A (M := M) (N := M) (fun _ => LinearMap.id) X = LinearMap.id := by
  ext z
  apply barRes_induction z
    (P := fun z' => barMap k A (M := M) (N := M) (fun _ => LinearMap.id) X z' = LinearMap.id z')
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Y x a
    simp [barMap_brLof, barLeftMap_id]

private lemma barMap_comp (A : DgCat k) (M N P : RightDgMod k A)
    (g : ∀ X, (N.obj X).carrier →ₗ[k] (P.obj X).carrier)
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier) (X : A.Obj) :
    barMap k A (M := M) (N := P) (fun Y => (g Y).comp (f Y)) X =
      (barMap k A g X).comp (barMap k A f X) := by
  ext z
  apply barRes_induction z
    (P := fun z' => barMap k A (M := M) (N := P) (fun Y => (g Y).comp (f Y)) X z' =
      ((barMap k A g X).comp (barMap k A f X)) z')
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Y x a
    simp [barMap_brLof, barLeftMap_comp]

private lemma barMap_grade (A : DgCat k) {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f)
    (X : A.Obj) (d : ℤ) (z : BarResCarrier k A M X) (hz : z ∈ barGrade k A M X d) :
    barMap k A f X z ∈ barGrade k A N X (n + d) := by
  apply barGrade_induction hz
  · simp
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro p Y i x a hx ha
    rw [barMap_brLof]
    have h1 := barGrade_brLof_mem A N X p Y (barLeftMap_grade A hf p Y i x hx) ha
    have hd : (n + i) + (d - i) = n + d := by omega
    exact hd ▸ h1

private lemma barMap_barAct (A : DgCat k) {M N : RightDgMod k A}
    (f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier)
    {X Y : A.Obj} (z : BarResCarrier k A M Y) (a : (A.Hom X Y).carrier) :
    barMap k A f X (barAct k A M z a) = barAct k A N (barMap k A f Y z) a := by
  apply barRes_induction z
    (P := fun z' => barMap k A f X (barAct k A M z' a) = barAct k A N (barMap k A f Y z') a)
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Z x a0
    rw [barAct_brLof, barMap_brLof, barMap_brLof, barAct_brLof]

private lemma barMap_dHom (A : DgCat k) {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f) (X : A.Obj) :
    (barD k A N X).comp (barMap k A f X) -
      (Int.negOnePow n : ℤ) • (barMap k A f X).comp (barD k A M X) =
    barMap k A (dgHomD k A M N n f) X := by
  ext z
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  apply barRes_induction z
  · simp
  · intro u v hu hv
    simp only [map_add, smul_add]
    rw [← hu, ← hv]
    abel
  · intro p Y x a0
    have hInt :
        barDInt k A N X (barMap k A f X (brLof A M X p Y (x ⊗ₜ[k] a0))) -
        (Int.negOnePow n : ℤ) • barMap k A f X (barDInt k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) =
        barMap k A (dgHomD k A M N n f) X (brLof A M X p Y (x ⊗ₜ[k] a0)) := by
      rw [barMap_brLof, barDInt_brLof, barDInt_brLof, map_add,
        barMap_brLof, barMap_brLof, barMap_brLof,
        barLeftParity_map A hf p Y x, ← barLeftDInt_map A hf p Y x]
      simp only [TensorProduct.sub_tmul, zsmul_tmul_left, map_sub, map_zsmul, smul_add]
      abel
    have hBar :
        barDBar k A N X (barMap k A f X (brLof A M X p Y (x ⊗ₜ[k] a0))) -
        (Int.negOnePow n : ℤ) • barMap k A f X (barDBar k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) = 0 := by
      cases p with
      | zero =>
          rw [barMap_brLof, barDBar_zero_brLof, barDBar_zero_brLof, map_zero, smul_zero, sub_self]
      | succ p =>
          apply barLeft_succ_induction x
            (P := fun x' =>
              barDBar k A N X (barMap k A f X (brLof A M X (p + 1) Y (x' ⊗ₜ[k] a0))) -
              (Int.negOnePow n : ℤ) • barMap k A f X (barDBar k A M X (brLof A M X (p + 1) Y (x' ⊗ₜ[k] a0))) = 0)
          · simp
          · intro u v hu hv
            simp only [TensorProduct.add_tmul, map_add, smul_add]
            calc
              _ = (barDBar k A N X (barMap k A f X (brLof A M X (p + 1) Y (u ⊗ₜ[k] a0))) -
                    (Int.negOnePow n : ℤ) • barMap k A f X (barDBar k A M X (brLof A M X (p + 1) Y (u ⊗ₜ[k] a0)))) +
                  (barDBar k A N X (barMap k A f X (brLof A M X (p + 1) Y (v ⊗ₜ[k] a0))) -
                    (Int.negOnePow n : ℤ) • barMap k A f X (barDBar k A M X (brLof A M X (p + 1) Y (v ⊗ₜ[k] a0)))) := by abel
              _ = 0 := by rw [hu, hv, add_zero]
          · intro W y a1
            rw [barMap_brLof, barLeftMap_succ_blLof, barDBar_succ_brLof,
              barDBar_succ_brLof, map_sub, barMap_brLof, barMap_brLof,
              ← barLeftMap_succ_blLof A f p Y W y a1, barLeftMu_map A hf p Y,
              barLeftParity_map A hf p W y]
            simp only [zsmul_tmul_left, map_zsmul, smul_sub, sub_self]
    unfold barD
    simp only [LinearMap.add_apply, map_add, smul_add]
    calc
      barDInt k A N X (barMap k A f X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
          barDBar k A N X (barMap k A f X (brLof A M X p Y (x ⊗ₜ[k] a0))) -
          ((Int.negOnePow n : ℤ) • barMap k A f X (barDInt k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))) +
           (Int.negOnePow n : ℤ) • barMap k A f X (barDBar k A M X (brLof A M X p Y (x ⊗ₜ[k] a0))))
        = (barDInt k A N X (barMap k A f X (brLof A M X p Y (x ⊗ₜ[k] a0))) -
            (Int.negOnePow n : ℤ) • barMap k A f X (barDInt k A M X (brLof A M X p Y (x ⊗ₜ[k] a0)))) +
          (barDBar k A N X (barMap k A f X (brLof A M X p Y (x ⊗ₜ[k] a0))) -
            (Int.negOnePow n : ℤ) • barMap k A f X (barDBar k A M X (brLof A M X p Y (x ⊗ₜ[k] a0)))) := by abel
      _ = _ := by rw [hInt, hBar, add_zero]

private lemma barAug_natural (A : DgCat k) {M N : RightDgMod k A} {n : ℤ}
    {f : ∀ X, (M.obj X).carrier →ₗ[k] (N.obj X).carrier}
    (hf : IsDgModHomDeg k A M N n f) (X : A.Obj) :
    (f X).comp (barAug k A M X) = (barAug k A N X).comp (barMap k A f X) := by
  ext z
  simp only [LinearMap.comp_apply]
  apply barRes_induction z
  · simp
  · intro u v hu hv; simp [hu, hv]
  · intro p Y x a
    cases p with
    | zero =>
        rw [barAug_zero_brLof, barMap_brLof, barAug_zero_brLof]
        exact hf.2 x a
    | succ p =>
        rw [barAug_succ_brLof, map_zero, barMap_brLof, barAug_succ_brLof]

end DgFunctorialityAndNaturality

end OMA.P_mo_240385

theorem OMA.solution : type_of% @OMA.S_mo_240385.main := by
  intro k _ A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    exact ⟨OMA.P_mo_240385.barGrade_isInternal A M,
      OMA.P_mo_240385.barD_grade A M,
      OMA.P_mo_240385.barD_comp_barD A M,
      fun hx ha => OMA.P_mo_240385.barAct_grade A M hx ha,
      OMA.P_mo_240385.barAct_id A M,
      OMA.P_mo_240385.barAct_assoc A M,
      fun hz => OMA.P_mo_240385.barD_barAct A M hz⟩
  · intro M
    exact ⟨OMA.P_mo_240385.barAug_barAct A M, OMA.P_mo_240385.barAug_isQuasiIso A M⟩
  · refine ⟨OMA.P_mo_240385.barMap_add A,
      OMA.P_mo_240385.barMap_smul A,
      OMA.P_mo_240385.barMap_id A,
      OMA.P_mo_240385.barMap_comp A,
      fun M N n f hf => ⟨OMA.P_mo_240385.barMap_grade A hf,
        fun x a => OMA.P_mo_240385.barMap_barAct A f x a,
        OMA.P_mo_240385.barMap_dHom A hf⟩⟩
  · intro M N n f hf X
    exact OMA.P_mo_240385.barAug_natural A hf X
