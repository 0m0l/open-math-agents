import Mathlib

/-!
# DG functors along which contractions can be lifted

Source: https://mathoverflow.net/questions/314269

For an object `X` in a differential graded (DG) category, a contraction of `X` is a
degree `(-1)` endomorphism `r ∈ Hom^{-1}(X, X)` such that `d(r) = 1_X`. Contractions
are said to lift along a DG functor `F : C → D` if for every object `X` of `C` and every
contraction `r` of `F(X)`, there exists a contraction `r'` of `X` such that `F(r') = r`.

MathOverflow #314269 asks whether, assuming contractions lift along a DG functor
`F : C → D`, one can deduce that contractions lift along the induced DG functor
`F_* : Mod C → Mod D` on right DG modules or along the induced DG functor
`pre-tr(F) : pre-tr(C) → pre-tr(D)` on the Bondal-Kapranov pretriangulated hull
(motivated by checking whether DG functors are Dwyer-Kan fibrations).
-/

open scoped TensorProduct

namespace OMA.S_mo_314269

universe u u₁ u₂

/-- The Koszul sign `(-1)^n` in a commutative ring `k`. -/
def koszulSign (k : Type) [CommRing k] (n : ℤ) : k :=
  if n % 2 = 0 then 1 else -1

/-- The parity involution on a `ℤ`-graded `k`-module, acting as `(-1)^n` on degree `n`. -/
noncomputable def parityMap {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (G : ℤ → Submodule k V) [DirectSum.Decomposition G] : V →ₗ[k] V :=
  (DirectSum.toModule k ℤ V fun n => koszulSign k n • (G n).subtype).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap

/-- A `k`-linear differential graded (DG) category over a commutative ring `k`
with objects in `Type u` and small Hom-modules in `Type`. -/
structure DGCategory.{w} (k : Type) [CommRing k] where
  /-- The type of objects. -/
  Obj : Type w
  /-- The `k`-module of morphisms between two objects. -/
  Hom : Obj → Obj → Type
  /-- Additive group structure on each Hom-module. -/
  addCommGroup : ∀ X Y, AddCommGroup (Hom X Y)
  /-- `k`-module structure on each Hom-module. -/
  module : ∀ X Y, @Module k (Hom X Y) _ (addCommGroup X Y).toAddCommMonoid
  /-- The `ℤ`-grading on each Hom-module. -/
  grade : ∀ X Y, ℤ → @Submodule k (Hom X Y) _ (addCommGroup X Y).toAddCommMonoid (module X Y)
  /-- Direct sum decomposition into homogeneous components. -/
  decomp : ∀ X Y, @DirectSum.Decomposition ℤ (Hom X Y)
    (@Submodule k (Hom X Y) _ (addCommGroup X Y).toAddCommMonoid (module X Y))
    _ (addCommGroup X Y).toAddCommMonoid _ _ (grade X Y)
  /-- Composition of morphisms, `k`-bilinear. -/
  comp : ∀ {X Y Z : Obj},
    @LinearMap k k _ _ (RingHom.id k) (Hom Y Z)
      (@LinearMap k k _ _ (RingHom.id k) (Hom X Y) (Hom X Z)
        (addCommGroup X Y).toAddCommMonoid (addCommGroup X Z).toAddCommMonoid
        (module X Y) (module X Z))
      (addCommGroup Y Z).toAddCommMonoid _ (module Y Z) _
  /-- Identity morphism in degree `0`. -/
  id : ∀ X : Obj, Hom X X
  /-- Composition is associative. -/
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  /-- Left identity law. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  /-- Right identity law. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  /-- Identities lie in degree `0`. -/
  id_mem_grade : ∀ X : Obj, id X ∈ grade X X 0
  /-- Composition adds degrees. -/
  comp_mem_grade : ∀ {X Y Z : Obj} {p q : ℤ} {g : Hom Y Z} {f : Hom X Y},
    g ∈ grade Y Z p → f ∈ grade X Y q → comp g f ∈ grade X Z (p + q)
  /-- Differential of degree `+1` on each Hom-module. -/
  d : ∀ {X Y : Obj},
    @LinearMap k k _ _ (RingHom.id k) (Hom X Y) (Hom X Y)
      (addCommGroup X Y).toAddCommMonoid (addCommGroup X Y).toAddCommMonoid
      (module X Y) (module X Y)
  /-- The differential squares to zero. -/
  d_sq : ∀ {X Y : Obj} (f : Hom X Y), d (d f) = 0
  /-- The differential has degree `+1`. -/
  d_mem_grade : ∀ {X Y : Obj} {p : ℤ} {f : Hom X Y},
    f ∈ grade X Y p → d f ∈ grade X Y (p + 1)
  /-- Graded Leibniz rule for the differential with respect to composition. -/
  d_comp : ∀ {X Y Z : Obj} {p : ℤ} {g : Hom Y Z}, g ∈ grade Y Z p → ∀ (f : Hom X Y),
    d (comp g f) = comp (d g) f + koszulSign k p • comp g (d f)

instance {k : Type} [CommRing k] (C : DGCategory.{u} k) (X Y : C.Obj) :
    AddCommGroup (C.Hom X Y) :=
  C.addCommGroup X Y

instance {k : Type} [CommRing k] (C : DGCategory.{u} k) (X Y : C.Obj) :
    Module k (C.Hom X Y) :=
  C.module X Y

instance {k : Type} [CommRing k] (C : DGCategory.{u} k) (X Y : C.Obj) :
    DirectSum.Decomposition (C.grade X Y) :=
  C.decomp X Y

/-- A `k`-linear DG functor between two DG categories. -/
structure DGFunctor {k : Type} [CommRing k]
    (C : DGCategory.{u₁} k) (D : DGCategory.{u₂} k) where
  /-- Action on objects. -/
  obj : C.Obj → D.Obj
  /-- Action on Hom-modules as `k`-linear maps. -/
  map : ∀ X Y : C.Obj, C.Hom X Y →ₗ[k] D.Hom (obj X) (obj Y)
  /-- Preservation of identities. -/
  map_id : ∀ X : C.Obj, map X X (C.id X) = D.id (obj X)
  /-- Preservation of composition. -/
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map X Z (C.comp g f) = D.comp (map Y Z g) (map X Y f)
  /-- Preservation of degrees. -/
  map_mem_grade : ∀ {X Y : C.Obj} {p : ℤ} {f : C.Hom X Y},
    f ∈ C.grade X Y p → map X Y f ∈ D.grade (obj X) (obj Y) p
  /-- Compatibility with differentials. -/
  map_d : ∀ {X Y : C.Obj} (f : C.Hom X Y), map X Y (C.d f) = D.d (map X Y f)

/-- A contraction of an object `X` in a DG category `C` is a degree `(-1)` endomorphism
`r ∈ Hom^{-1}(X, X)` with `d(r) = id_X`. -/
def IsContraction {k : Type} [CommRing k] (C : DGCategory.{u} k) (X : C.Obj)
    (r : C.Hom X X) : Prop :=
  r ∈ C.grade X X (-1) ∧ C.d r = C.id X

/-- Contractions lift along a DG functor `F : C → D` if every contraction `r` of `F(X)`
admits a contraction `r'` of `X` with `F(r') = r`. -/
def LiftsContractions {k : Type} [CommRing k]
    {C : DGCategory.{u₁} k} {D : DGCategory.{u₂} k} (F : DGFunctor C D) : Prop :=
  ∀ (X : C.Obj) (r : D.Hom (F.obj X) (F.obj X)),
    IsContraction D (F.obj X) r →
    ∃ r' : C.Hom X X, IsContraction C X r' ∧ F.map X X r' = r

/-! ### Pretriangulated hull `pre-tr(C)` (Bondal-Kapranov one-sided twisted complexes) -/

/-- A one-sided twisted complex `(⨁_{i : Fin m} obj i [shift i], twist)` over `C`. -/
structure PreTrObj {k : Type} [CommRing k] (C : DGCategory.{0} k) where
  /-- Number of summands. -/
  m : ℕ
  /-- Underlying objects in `C`. -/
  obj : Fin m → C.Obj
  /-- Cohomological shifts of the summands. -/
  shift : Fin m → ℤ
  /-- Strictly lower-triangular degree-`1` twist matrix. -/
  twist : ∀ j i : Fin m, C.Hom (obj i) (obj j)
  /-- One-sidedness: `twist j i = 0` unless `i < j`. -/
  twist_strict : ∀ j i : Fin m, ¬ (i < j) → twist j i = 0
  /-- Degree condition: `twist j i ∈ Hom^{1 + shift j - shift i}(obj i, obj j)`. -/
  twist_grade : ∀ j i : Fin m,
    twist j i ∈ C.grade (obj i) (obj j) (1 + shift j - shift i)
  /-- Maurer-Cartan equation `d_0(q) + q ∘ q = 0`. -/
  maurer_cartan : ∀ j i : Fin m,
    koszulSign k (shift j) • C.d (twist j i) +
      ∑ l : Fin m, C.comp (twist j l) (twist l i) = 0

/-- Underlying `k`-module of morphisms between two twisted complexes: graded matrices. -/
abbrev PreTrHom {k : Type} [CommRing k] {C : DGCategory.{0} k} (X Y : PreTrObj C) : Type :=
  ∀ (j : Fin Y.m) (i : Fin X.m), C.Hom (X.obj i) (Y.obj j)

/-- Degree-`p` morphisms in `pre-tr(C)`. -/
def preTrGrade {k : Type} [CommRing k] {C : DGCategory.{0} k}
    (X Y : PreTrObj C) (p : ℤ) : Submodule k (PreTrHom X Y) where
  carrier := { f | ∀ j i, f j i ∈ C.grade (X.obj i) (Y.obj j) (p + Y.shift j - X.shift i) }
  add_mem' hf hg j i := Submodule.add_mem _ (hf j i) (hg j i)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ hf j i := Submodule.smul_mem _ c (hf j i)

/-- Matrix entry injection into `PreTrHom X Y`. -/
def preTrSingle {k : Type} [CommRing k] {C : DGCategory.{0} k} {X Y : PreTrObj C}
    (j : Fin Y.m) (i : Fin X.m) : C.Hom (X.obj i) (Y.obj j) →ₗ[k] PreTrHom X Y where
  toFun v j' i' :=
    if hj : j' = j then
      if hi : i' = i then hj ▸ hi ▸ v else 0
    else 0
  map_add' u v := by
    funext j' i'
    simp only [Pi.add_apply]
    by_cases hj : j' = j
    · subst hj
      by_cases hi : i' = i
      · subst hi; simp
      · simp [hi]
    · simp [hj]
  map_smul' c v := by
    funext j' i'
    simp only [Pi.smul_apply, RingHom.id_apply]
    by_cases hj : j' = j
    · subst hj
      by_cases hi : i' = i
      · subst hi; simp
      · simp [hi]
    · simp [hj]

/-- Inclusion of a single matrix entry of degree `n` into `DirectSum ℤ (preTrGrade X Y)`. -/
noncomputable def preTrEntryToSum {k : Type} [CommRing k] {C : DGCategory.{0} k}
    {X Y : PreTrObj C} (j : Fin Y.m) (i : Fin X.m) :
    C.Hom (X.obj i) (Y.obj j) →ₗ[k] DirectSum ℤ (fun p => preTrGrade X Y p) :=
  (DirectSum.toModule k ℤ (DirectSum ℤ (fun p => preTrGrade X Y p)) fun n =>
    (DirectSum.lof k ℤ (fun p => preTrGrade X Y p) (n - Y.shift j + X.shift i)).comp
      (show C.grade (X.obj i) (Y.obj j) n →ₗ[k] preTrGrade X Y (n - Y.shift j + X.shift i) from
        { toFun := fun v =>
            ⟨preTrSingle j i v.1, fun j' i' => by
              by_cases hj : j' = j
              · subst hj
                by_cases hi : i' = i
                · subst hi
                  have hdeg : n - Y.shift j' + X.shift i' + Y.shift j' - X.shift i' = n := by omega
                  rw [hdeg]
                  simp [preTrSingle, v.2]
                · simp [preTrSingle, hi]
              · simp [preTrSingle, hj]⟩
          map_add' := fun u v => Subtype.ext ((preTrSingle j i).map_add u.1 v.1)
          map_smul' := fun c v => Subtype.ext ((preTrSingle j i).map_smul c v.1) })).comp
    (DirectSum.decomposeLinearEquiv (C.grade (X.obj i) (Y.obj j))).toLinearMap

/-- Direct sum decomposition of `PreTrHom X Y` into homogeneous degrees. -/
noncomputable instance preTrDecomp {k : Type} [CommRing k] {C : DGCategory.{0} k}
    (X Y : PreTrObj C) : DirectSum.Decomposition (preTrGrade X Y) := by
  let evalEntry (j : Fin Y.m) (i : Fin X.m) : PreTrHom X Y →ₗ[k] C.Hom (X.obj i) (Y.obj j) :=
    { toFun := fun f => f j i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let decompMap : PreTrHom X Y →ₗ[k] DirectSum ℤ (fun p => preTrGrade X Y p) :=
    ∑ j : Fin Y.m, ∑ i : Fin X.m, (preTrEntryToSum j i).comp (evalEntry j i)
  have hcoe_entry : ∀ j i v,
      DirectSum.coeAddMonoidHom (preTrGrade X Y) (preTrEntryToSum j i v) = preTrSingle j i v := by
    intro j i v
    have hlin :
        (DirectSum.coeLinearMap (preTrGrade X Y)).comp (preTrEntryToSum j i) =
          preTrSingle j i := by
      apply LinearMap.ext
      intro w
      have hw := (DirectSum.decomposeLinearEquiv (C.grade (X.obj i) (Y.obj j))).symm_apply_apply w
      rw [← hw]
      set d := DirectSum.decomposeLinearEquiv (C.grade (X.obj i) (Y.obj j)) w
      simp only [LinearMap.comp_apply, preTrEntryToSum, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      induction d using DirectSum.induction_on with
      | zero => simp
      | of n x =>
        rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
        have hsymm : (DirectSum.decomposeLinearEquiv (C.grade (X.obj i) (Y.obj j))).symm
            (DirectSum.lof k ℤ (fun m => C.grade (X.obj i) (Y.obj j) m) n x) = x.1 := by
          rw [DirectSum.lof_eq_of]
          exact DirectSum.coeAddMonoidHom_of (C.grade (X.obj i) (Y.obj j)) n x
        rw [hsymm]
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of]
      | add x y hx hy =>
        simp only [map_add] at hx hy ⊢
        rw [hx, hy]
    exact congrFun (congrArg DFunLike.coe hlin) v
  refine ⟨decompMap, ?_, ?_⟩
  · intro f
    change (DirectSum.coeLinearMap (preTrGrade X Y)) (decompMap f) = f
    simp only [decompMap, evalEntry, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum]
    funext j' i'
    simp only [Finset.sum_apply]
    have hterm : ∀ j i,
        ((DirectSum.coeLinearMap (preTrGrade X Y)) (preTrEntryToSum j i (f j i))) j' i' =
          preTrSingle j i (f j i) j' i' := fun j i =>
      congrFun (congrFun (hcoe_entry j i (f j i)) j') i'
    simp_rw [hterm]
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single i']
      · simp [preTrSingle]
      · intro i _ hi
        dsimp [preTrSingle]
        rw [if_pos rfl, dif_neg (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ i') h
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro i _
      dsimp [preTrSingle]
      rw [dif_neg (Ne.symm hj)]
    · intro h; exact absurd (Finset.mem_univ j') h
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p f =>
      simp only [DirectSum.coeAddMonoidHom_of]
      change decompMap f.1 = DirectSum.of (fun q => preTrGrade X Y q) p f
      simp only [decompMap, evalEntry, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hentry : ∀ j i,
          preTrEntryToSum j i (f.1 j i) =
            DirectSum.of (fun q => preTrGrade X Y q) p
              ⟨preTrSingle j i (f.1 j i), fun j' i' => by
                by_cases hj : j' = j
                · subst hj
                  by_cases hi : i' = i
                  · subst hi; simp [preTrSingle, f.2 j' i']
                  · simp [preTrSingle, hi]
                · simp [preTrSingle, hj]⟩ := by
        intro j i
        have hmem := f.2 j i
        have hdec :
            DirectSum.decomposeLinearEquiv (C.grade (X.obj i) (Y.obj j)) (f.1 j i) =
              DirectSum.lof k ℤ (fun n => C.grade (X.obj i) (Y.obj j) n)
                (p + Y.shift j - X.shift i) ⟨f.1 j i, hmem⟩ := by
          rw [DirectSum.decomposeLinearEquiv_apply,
            DirectSum.decompose_of_mem (C.grade (X.obj i) (Y.obj j)) hmem,
            DirectSum.lof_eq_of]
        simp only [preTrEntryToSum, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdec,
          DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
        rw [DirectSum.lof_eq_of]
        have hdeg : p + Y.shift j - X.shift i - Y.shift j + X.shift i = p := by omega
        have hof : ∀ {q₁ q₂ : ℤ} (h : q₁ = q₂) (a : preTrGrade X Y q₁) (b : preTrGrade X Y q₂),
            a.1 = b.1 →
            DirectSum.of (fun q => preTrGrade X Y q) q₁ a =
              DirectSum.of (fun q => preTrGrade X Y q) q₂ b := by
          rintro q₁ _ rfl a b hab
          rw [Subtype.ext hab]
        exact hof hdeg _ _ rfl
      simp_rw [hentry]
      simp_rw [← map_sum]
      congr 1
      apply Subtype.ext
      funext j' i'
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single i']
        · simp [preTrSingle]
        · intro i _ hi
          dsimp [preTrSingle]
          rw [if_pos rfl, dif_neg (Ne.symm hi)]
        · intro h; exact absurd (Finset.mem_univ i') h
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro i _
        dsimp [preTrSingle]
        rw [dif_neg (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ j') h
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]

/-- Matrix composition in `pre-tr(C)`. -/
def preTrComp {k : Type} [CommRing k] {C : DGCategory.{0} k} {X Y Z : PreTrObj C} :
    PreTrHom Y Z →ₗ[k] PreTrHom X Y →ₗ[k] PreTrHom X Z where
  toFun g :=
    { toFun := fun f l i => ∑ j : Fin Y.m, C.comp (g l j) (f j i)
      map_add' := fun f₁ f₂ => by
        funext l i
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext l i
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  map_add' g₁ g₂ := by
    apply LinearMap.ext; intro f; funext l i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      map_add, Finset.sum_add_distrib]
  map_smul' c g := by
    apply LinearMap.ext; intro f; funext l i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Identity matrix in `pre-tr(C)`. -/
def preTrId {k : Type} [CommRing k] {C : DGCategory.{0} k} (X : PreTrObj C) : PreTrHom X X :=
  fun j i => if h : j = i then h ▸ C.id (X.obj j) else 0

/-- Un-twisted shifted differential `d_0` on `PreTrHom X Y`: `(d_0 f)_{j i} = (-1)^{Y.shift j} d_C(f_{j i})`. -/
def preTrD0 {k : Type} [CommRing k] {C : DGCategory.{0} k} {X Y : PreTrObj C} :
    PreTrHom X Y →ₗ[k] PreTrHom X Y where
  toFun f j i := koszulSign k (Y.shift j) • C.d (f j i)
  map_add' f g := by
    funext j i
    simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c f := by
    funext j i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [smul_comm]

/-- Twisted differential `d_{pre-tr}(f) = d_0(f) + q_Y ∘ f - parity(f) ∘ q_X`. -/
noncomputable def preTrD {k : Type} [CommRing k] {C : DGCategory.{0} k} {X Y : PreTrObj C} :
    PreTrHom X Y →ₗ[k] PreTrHom X Y :=
  preTrD0 + preTrComp Y.twist - (preTrComp.flip X.twist).comp (parityMap (preTrGrade X Y))

/-- The Bondal-Kapranov pretriangulated hull `pre-tr(C)` as a `k`-linear DG category. -/
noncomputable def PreTr {k : Type} [CommRing k] (C : DGCategory.{0} k) : DGCategory.{0} k where
  Obj := PreTrObj C
  Hom := PreTrHom
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  grade := preTrGrade
  decomp := preTrDecomp
  comp := preTrComp
  id := preTrId
  comp_assoc {W X Y Z} h g f := by
    funext l i
    change ∑ j : Fin X.m, C.comp (∑ r : Fin Y.m, C.comp (h l r) (g r j)) (f j i) =
      ∑ r : Fin Y.m, C.comp (h l r) (∑ j : Fin X.m, C.comp (g r j) (f j i))
    simp_rw [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
      C.comp_assoc (h l r) (g r j) (f j i)
  id_comp {X Y} f := by
    funext j i
    change ∑ l : Fin Y.m, C.comp (preTrId Y j l) (f l i) = f j i
    rw [Finset.sum_eq_single j]
    · simp [preTrId, C.id_comp]
    · intro l _ hl
      simp [preTrId, Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  comp_id {X Y} f := by
    funext j i
    change ∑ l : Fin X.m, C.comp (f j l) (preTrId X l i) = f j i
    rw [Finset.sum_eq_single i]
    · simp [preTrId, C.comp_id]
    · intro l _ hl
      simp [preTrId, hl]
    · intro h; exact absurd (Finset.mem_univ i) h
  id_mem_grade X j i := by
    by_cases h : j = i
    · subst h
      have hdeg : (0 : ℤ) + X.shift j - X.shift j = 0 := by omega
      rw [hdeg]
      simpa [preTrId] using C.id_mem_grade (X.obj j)
    · simp [preTrId, h]
  comp_mem_grade {X Y Z p q g f} hg hf l i := by
    change ∑ j : Fin Y.m, C.comp (g l j) (f j i) ∈
      C.grade (X.obj i) (Z.obj l) (p + q + Z.shift l - X.shift i)
    apply Submodule.sum_mem
    intro j _
    have hdeg : p + q + Z.shift l - X.shift i =
        (p + Z.shift l - Y.shift j) + (q + Y.shift j - X.shift i) := by omega
    rw [hdeg]
    exact C.comp_mem_grade (hg l j) (hf j i)
  d := preTrD
  d_mem_grade {X Y p f} hf := by
    have hpar : parityMap (preTrGrade X Y) f = koszulSign k p • f := by
      simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (preTrGrade X Y) hf,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]
    show preTrD0 f + preTrComp Y.twist f - preTrComp (parityMap (preTrGrade X Y) f) X.twist ∈
      preTrGrade X Y (p + 1)
    rw [hpar]
    apply Submodule.sub_mem
    · apply Submodule.add_mem
      · intro j i
        have hdeg : p + 1 + Y.shift j - X.shift i = (p + Y.shift j - X.shift i) + 1 := by omega
        rw [hdeg]
        exact Submodule.smul_mem _ _ (C.d_mem_grade (hf j i))
      · intro j i
        change ∑ l : Fin Y.m, C.comp (Y.twist j l) (f l i) ∈
          C.grade (X.obj i) (Y.obj j) (p + 1 + Y.shift j - X.shift i)
        apply Submodule.sum_mem
        intro l _
        have hdeg : p + 1 + Y.shift j - X.shift i =
            (1 + Y.shift j - Y.shift l) + (p + Y.shift l - X.shift i) := by omega
        rw [hdeg]
        exact C.comp_mem_grade (Y.twist_grade j l) (hf l i)
    · intro j i
      rw [map_smul, LinearMap.smul_apply, Pi.smul_apply]
      apply Submodule.smul_mem
      change ∑ l : Fin X.m, C.comp (f j l) (X.twist l i) ∈
        C.grade (X.obj i) (Y.obj j) (p + 1 + Y.shift j - X.shift i)
      apply Submodule.sum_mem
      intro l _
      have hdeg : p + 1 + Y.shift j - X.shift i =
          (p + Y.shift j - X.shift l) + (1 + X.shift l - X.shift i) := by omega
      rw [hdeg]
      exact C.comp_mem_grade (hf j l) (X.twist_grade l i)
  d_sq {X Y} f := by
    have hsign_sq : ∀ n : ℤ, koszulSign k n * koszulSign k n = 1 := by
      intro n; unfold koszulSign; split_ifs <;> ring
    have hsign_add : ∀ a b : ℤ, koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
      intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hsign_sub : ∀ a b : ℤ, koszulSign k (a - b) = koszulSign k a * koszulSign k b := by
      intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hsign_succ : ∀ n : ℤ, koszulSign k (n + 1) = - koszulSign k n := by
      intro n; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hd0_sq : ∀ (g : PreTrHom X Y), preTrD0 (preTrD0 g) = 0 := by
      intro g; funext j i
      simp [preTrD0, map_smul, C.d_sq]
    have hd0_comp : ∀ {A B C' : PreTrObj C} {q : ℤ} {u : PreTrHom B C'},
        u ∈ preTrGrade B C' q → ∀ (v : PreTrHom A B),
        preTrD0 (preTrComp u v) =
          preTrComp (preTrD0 u) v + koszulSign k q • preTrComp u (preTrD0 v) := by
      intro A B C' q u hu v
      funext l i
      simp only [preTrD0, preTrComp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
        map_sum, Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [C.d_comp (hu l j) (v j i), smul_add, map_smul, LinearMap.smul_apply,
        map_smul, smul_smul, smul_smul]
      congr 1
      have hsc : koszulSign k (C'.shift l) * koszulSign k (q + C'.shift l - B.shift j) =
          koszulSign k q * koszulSign k (B.shift j) := by
        rw [hsign_sub, hsign_add]
        calc
          koszulSign k (C'.shift l) * (koszulSign k q * koszulSign k (C'.shift l) * koszulSign k (B.shift j))
              = (koszulSign k (C'.shift l) * koszulSign k (C'.shift l)) *
                  (koszulSign k q * koszulSign k (B.shift j)) := by ring
          _ = koszulSign k q * koszulSign k (B.shift j) := by rw [hsign_sq, one_mul]
      rw [hsc]
    have hpar_hom : ∀ {p : ℤ} {g : PreTrHom X Y}, g ∈ preTrGrade X Y p →
        parityMap (preTrGrade X Y) g = koszulSign k p • g := by
      intro p g hg
      simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (preTrGrade X Y) hg,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]
    have hhom : ∀ (p : ℤ) (g : PreTrHom X Y), g ∈ preTrGrade X Y p →
        preTrD (preTrD g) = 0 := by
      intro p g hg
      have hdg_grade : preTrD g ∈ preTrGrade X Y (p + 1) := by
        show preTrD0 g + preTrComp Y.twist g -
          preTrComp (parityMap (preTrGrade X Y) g) X.twist ∈ preTrGrade X Y (p + 1)
        rw [hpar_hom hg]
        apply Submodule.sub_mem
        · apply Submodule.add_mem
          · intro j i
            have hdeg : p + 1 + Y.shift j - X.shift i = (p + Y.shift j - X.shift i) + 1 := by omega
            rw [hdeg]
            exact Submodule.smul_mem _ _ (C.d_mem_grade (hg j i))
          · intro j i
            change ∑ l : Fin Y.m, C.comp (Y.twist j l) (g l i) ∈
              C.grade (X.obj i) (Y.obj j) (p + 1 + Y.shift j - X.shift i)
            apply Submodule.sum_mem; intro l _
            have hdeg : p + 1 + Y.shift j - X.shift i =
                (1 + Y.shift j - Y.shift l) + (p + Y.shift l - X.shift i) := by omega
            rw [hdeg]
            exact C.comp_mem_grade (Y.twist_grade j l) (hg l i)
        · intro j i
          rw [map_smul, LinearMap.smul_apply, Pi.smul_apply]
          apply Submodule.smul_mem
          change ∑ l : Fin X.m, C.comp (g j l) (X.twist l i) ∈
            C.grade (X.obj i) (Y.obj j) (p + 1 + Y.shift j - X.shift i)
          apply Submodule.sum_mem; intro l _
          have hdeg : p + 1 + Y.shift j - X.shift i =
              (p + Y.shift j - X.shift l) + (1 + X.shift l - X.shift i) := by omega
          rw [hdeg]
          exact C.comp_mem_grade (hg j l) (X.twist_grade l i)
      have hdg_eq : preTrD g =
          preTrD0 g + preTrComp Y.twist g - koszulSign k p • preTrComp g X.twist := by
        show preTrD0 g + preTrComp Y.twist g -
          preTrComp (parityMap (preTrGrade X Y) g) X.twist = _
        rw [hpar_hom hg, map_smul, LinearMap.smul_apply]
      have hddg_eq : preTrD (preTrD g) =
          preTrD0 (preTrD g) + preTrComp Y.twist (preTrD g) -
            koszulSign k (p + 1) • preTrComp (preTrD g) X.twist := by
        show preTrD0 (preTrD g) + preTrComp Y.twist (preTrD g) -
          preTrComp (parityMap (preTrGrade X Y) (preTrD g)) X.twist = _
        rw [hpar_hom hdg_grade, map_smul, LinearMap.smul_apply]
      have hqY_grade : Y.twist ∈ preTrGrade Y Y 1 := Y.twist_grade
      have hmcY : preTrD0 Y.twist + preTrComp Y.twist Y.twist = 0 := by
        funext j i
        exact Y.maurer_cartan j i
      have hmcX : preTrD0 X.twist + preTrComp X.twist X.twist = 0 := by
        funext j i
        exact X.maurer_cartan j i
      have hassoc : ∀ {A B C' D' : PreTrObj C}
          (u : PreTrHom C' D') (v : PreTrHom B C') (w : PreTrHom A B),
          preTrComp (preTrComp u v) w = preTrComp u (preTrComp v w) := by
        intro A B C' D' u v w
        funext l i
        change ∑ j : Fin B.m, C.comp (∑ r : Fin C'.m, C.comp (u l r) (v r j)) (w j i) =
          ∑ r : Fin C'.m, C.comp (u l r) (∑ j : Fin B.m, C.comp (v r j) (w j i))
        simp_rw [map_sum, LinearMap.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
          C.comp_assoc (u l r) (v r j) (w j i)
      rw [hddg_eq, hdg_eq, hsign_succ p]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, hd0_sq, hd0_comp hqY_grade, hd0_comp hg, neg_smul, sub_neg_eq_add]
      have h1 : koszulSign k (1 : ℤ) = -1 := by unfold koszulSign; simp
      rw [h1, neg_one_smul]
      rw [smul_add, smul_smul, hsign_sq p, one_smul]
      rw [← hassoc Y.twist Y.twist g, ← hassoc Y.twist g X.twist, hassoc g X.twist X.twist]
      have hmcY' : preTrComp (preTrD0 Y.twist) g + preTrComp (preTrComp Y.twist Y.twist) g = 0 := by
        rw [← LinearMap.add_apply, ← map_add, hmcY, map_zero, LinearMap.zero_apply]
      have hmcX' : preTrComp g (preTrD0 X.twist) + preTrComp g (preTrComp X.twist X.twist) = 0 := by
        rw [← map_add, hmcX, map_zero]
      have hcomb :
          (0 + (preTrComp (preTrD0 Y.twist) g + -(preTrComp Y.twist (preTrD0 g))) -
            (koszulSign k p • preTrComp (preTrD0 g) X.twist + preTrComp g (preTrD0 X.twist))) +
          (preTrComp Y.twist (preTrD0 g) + preTrComp (preTrComp Y.twist Y.twist) g -
            koszulSign k p • preTrComp (preTrComp Y.twist g) X.twist) +
          koszulSign k p • (preTrComp (preTrD0 g) X.twist + preTrComp (preTrComp Y.twist g) X.twist -
            koszulSign k p • preTrComp g (preTrComp X.twist X.twist)) =
          (preTrComp (preTrD0 Y.twist) g + preTrComp (preTrComp Y.twist Y.twist) g) -
          (preTrComp g (preTrD0 X.twist) + preTrComp g (preTrComp X.twist X.twist)) := by
        rw [smul_sub, smul_add, smul_smul, hsign_sq p, one_smul]
        abel
      rw [hcomb, hmcY', hmcX', sub_self]
    have hf := (DirectSum.decomposeLinearEquiv (preTrGrade X Y)).symm_apply_apply f
    rw [← hf]
    set d := DirectSum.decomposeLinearEquiv (preTrGrade X Y) f
    induction d using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      have hx : (DirectSum.decomposeLinearEquiv (preTrGrade X Y)).symm
          (DirectSum.of (fun q => preTrGrade X Y q) p x) = x.1 :=
        DirectSum.coeAddMonoidHom_of (preTrGrade X Y) p x
      rw [hx]
      exact hhom p x.1 x.2
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy, add_zero]
  d_comp {X Y Z p g} hg f := by
    have hsign_sq : ∀ n : ℤ, koszulSign k n * koszulSign k n = 1 := by
      intro n; unfold koszulSign; split_ifs <;> ring
    have hsign_add : ∀ a b : ℤ, koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
      intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hsign_sub : ∀ a b : ℤ, koszulSign k (a - b) = koszulSign k a * koszulSign k b := by
      intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hpar_hom : ∀ {A B : PreTrObj C} {r : ℤ} {u : PreTrHom A B}, u ∈ preTrGrade A B r →
        parityMap (preTrGrade A B) u = koszulSign k r • u := by
      intro A B r u hu
      simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (preTrGrade A B) hu,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]
    have hd0_comp : ∀ (v : PreTrHom X Y),
        preTrD0 (preTrComp g v) =
          preTrComp (preTrD0 g) v + koszulSign k p • preTrComp g (preTrD0 v) := by
      intro v
      funext l i
      simp only [preTrD0, preTrComp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
        map_sum, Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [C.d_comp (hg l j) (v j i), smul_add, map_smul, LinearMap.smul_apply,
        map_smul, smul_smul, smul_smul]
      congr 1
      have hsc : koszulSign k (Z.shift l) * koszulSign k (p + Z.shift l - Y.shift j) =
          koszulSign k p * koszulSign k (Y.shift j) := by
        rw [hsign_sub, hsign_add]
        calc
          koszulSign k (Z.shift l) * (koszulSign k p * koszulSign k (Z.shift l) * koszulSign k (Y.shift j))
              = (koszulSign k (Z.shift l) * koszulSign k (Z.shift l)) *
                  (koszulSign k p * koszulSign k (Y.shift j)) := by ring
          _ = koszulSign k p * koszulSign k (Y.shift j) := by rw [hsign_sq, one_mul]
      rw [hsc]
    have hassoc : ∀ {A B C' D' : PreTrObj C}
        (u : PreTrHom C' D') (v : PreTrHom B C') (w : PreTrHom A B),
        preTrComp (preTrComp u v) w = preTrComp u (preTrComp v w) := by
      intro A B C' D' u v w
      funext l i
      change ∑ j : Fin B.m, C.comp (∑ r : Fin C'.m, C.comp (u l r) (v r j)) (w j i) =
        ∑ r : Fin C'.m, C.comp (u l r) (∑ j : Fin B.m, C.comp (v r j) (w j i))
      simp_rw [map_sum, LinearMap.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
        C.comp_assoc (u l r) (v r j) (w j i)
    have hhom : ∀ (q : ℤ) (v : PreTrHom X Y), v ∈ preTrGrade X Y q →
        preTrD (preTrComp g v) =
          preTrComp (preTrD g) v + koszulSign k p • preTrComp g (preTrD v) := by
      intro q v hv
      have hgv : preTrComp g v ∈ preTrGrade X Z (p + q) := by
        intro l i
        change ∑ j : Fin Y.m, C.comp (g l j) (v j i) ∈
          C.grade (X.obj i) (Z.obj l) (p + q + Z.shift l - X.shift i)
        apply Submodule.sum_mem; intro j _
        have hdeg : p + q + Z.shift l - X.shift i =
            (p + Z.shift l - Y.shift j) + (q + Y.shift j - X.shift i) := by omega
        rw [hdeg]
        exact C.comp_mem_grade (hg l j) (hv j i)
      show preTrD0 (preTrComp g v) + preTrComp Z.twist (preTrComp g v) -
          preTrComp (parityMap (preTrGrade X Z) (preTrComp g v)) X.twist =
        preTrComp (preTrD0 g + preTrComp Z.twist g -
          preTrComp (parityMap (preTrGrade Y Z) g) Y.twist) v +
        koszulSign k p • preTrComp g (preTrD0 v + preTrComp Y.twist v -
          preTrComp (parityMap (preTrGrade X Y) v) X.twist)
      rw [hpar_hom hgv, hpar_hom hg, hpar_hom hv, hd0_comp v]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_sub, smul_add, smul_smul, ← hsign_add,
        hassoc Z.twist g v, hassoc g Y.twist v, hassoc g v X.twist]
      abel
    have hf := (DirectSum.decomposeLinearEquiv (preTrGrade X Y)).symm_apply_apply f
    rw [← hf]
    set d := DirectSum.decomposeLinearEquiv (preTrGrade X Y) f
    induction d using DirectSum.induction_on with
    | zero => simp
    | of q x =>
      have hx : (DirectSum.decomposeLinearEquiv (preTrGrade X Y)).symm
          (DirectSum.of (fun r => preTrGrade X Y r) q x) = x.1 :=
        DirectSum.coeAddMonoidHom_of (preTrGrade X Y) q x
      rw [hx]
      exact hhom q x.1 x.2
    | add x y hx hy =>
      simp only [map_add, smul_add] at hx hy ⊢
      rw [hx, hy]
      abel

/-- Action of `pre-tr(F)` on objects of `pre-tr(C)`. -/
def preTrFunctorObj {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (X : PreTrObj C) : PreTrObj D where
  m := X.m
  obj i := F.obj (X.obj i)
  shift := X.shift
  twist j i := F.map (X.obj i) (X.obj j) (X.twist j i)
  twist_strict j i h := by rw [X.twist_strict j i h, map_zero]
  twist_grade j i := F.map_mem_grade (X.twist_grade j i)
  maurer_cartan j i := by
    have h := congrArg (F.map (X.obj i) (X.obj j)) (X.maurer_cartan j i)
    simpa [map_add, map_smul, map_sum, F.map_d, F.map_comp, map_zero] using h

/-- Action of `pre-tr(F)` on Hom-modules of `pre-tr(C)`. -/
def preTrFunctorMap {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (X Y : PreTrObj C) :
    PreTrHom X Y →ₗ[k] PreTrHom (preTrFunctorObj F X) (preTrFunctorObj F Y) where
  toFun f j i := F.map (X.obj i) (Y.obj j) (f j i)
  map_add' f g := by funext j i; exact map_add _ _ _
  map_smul' c f := by funext j i; exact map_smul _ _ _

/-- The induced DG functor `pre-tr(F) : pre-tr(C) → pre-tr(D)` applying `F` entrywise. -/
noncomputable def preTrFunctor {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) : DGFunctor (PreTr C) (PreTr D) where
  obj := preTrFunctorObj F
  map := preTrFunctorMap F
  map_id X := by
    dsimp only [PreTr] at X
    funext j i
    dsimp only [preTrFunctorObj] at j i
    by_cases h : j = i
    · subst h
      change F.map (X.obj j) (X.obj j) (preTrId X j j) = preTrId (preTrFunctorObj F X) j j
      dsimp [preTrId, preTrFunctorObj]
      rw [if_pos rfl, if_pos rfl, F.map_id]
    · change F.map (X.obj i) (X.obj j) (preTrId X j i) = preTrId (preTrFunctorObj F X) j i
      dsimp [preTrId, preTrFunctorObj]
      rw [dif_neg h, dif_neg h, map_zero]
  map_comp {X Y Z} g f := by
    funext l i
    change F.map (X.obj i) (Z.obj l) (∑ j : Fin Y.m, C.comp (g l j) (f j i)) =
      ∑ j : Fin Y.m, D.comp (F.map (Y.obj j) (Z.obj l) (g l j))
        (F.map (X.obj i) (Y.obj j) (f j i))
    simp [map_sum, F.map_comp]
  map_mem_grade {X Y p f} hf j i := F.map_mem_grade (hf j i)
  map_d {X Y} f := by
    dsimp only [PreTr] at X Y f
    let mapF : PreTrHom X Y →ₗ[k] PreTrHom (preTrFunctorObj F X) (preTrFunctorObj F Y) :=
      { toFun := fun g j i => F.map (X.obj i) (Y.obj j) (g j i)
        map_add' := fun g₁ g₂ => by funext j i; exact map_add _ _ _
        map_smul' := fun c g => by funext j i; exact map_smul _ _ _ }
    change mapF (preTrD f) = preTrD (mapF f)
    have hhom : ∀ (p : ℤ) (g : PreTrHom X Y), g ∈ preTrGrade X Y p →
        mapF (preTrD g) = preTrD (mapF g) := by
      intro p g hg
      have hparC : parityMap (preTrGrade X Y) g = koszulSign k p • g := by
        simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (preTrGrade X Y) hg,
          ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
          Submodule.coe_subtype]
      have hFg : mapF g ∈ preTrGrade (preTrFunctorObj F X) (preTrFunctorObj F Y) p :=
        fun j i => F.map_mem_grade (hg j i)
      have hparD : parityMap (preTrGrade (preTrFunctorObj F X) (preTrFunctorObj F Y)) (mapF g) =
          koszulSign k p • mapF g := by
        simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_of_mem (preTrGrade (preTrFunctorObj F X) (preTrFunctorObj F Y)) hFg,
          ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
          Submodule.coe_subtype]
      funext j i
      dsimp only [preTrFunctorObj] at j i
      change F.map (X.obj i) (Y.obj j)
          (preTrD0 g j i + preTrComp Y.twist g j i -
            preTrComp (parityMap (preTrGrade X Y) g) X.twist j i) =
        preTrD0 (mapF g) j i + preTrComp (preTrFunctorObj F Y).twist (mapF g) j i -
          preTrComp (parityMap (preTrGrade (preTrFunctorObj F X) (preTrFunctorObj F Y)) (mapF g))
            (preTrFunctorObj F X).twist j i
      rw [hparC, hparD]
      change F.map (X.obj i) (Y.obj j)
          (koszulSign k (Y.shift j) • C.d (g j i) +
            ∑ l : Fin Y.m, C.comp (Y.twist j l) (g l i) -
            ∑ l : Fin X.m, C.comp (koszulSign k p • g j l) (X.twist l i)) =
        koszulSign k (Y.shift j) • D.d (F.map (X.obj i) (Y.obj j) (g j i)) +
          ∑ l : Fin Y.m, D.comp (F.map (Y.obj l) (Y.obj j) (Y.twist j l))
            (F.map (X.obj i) (Y.obj l) (g l i)) -
          ∑ l : Fin X.m, D.comp (koszulSign k p • F.map (X.obj l) (Y.obj j) (g j l))
            (F.map (X.obj i) (X.obj l) (X.twist l i))
      simp only [map_sub, map_add, map_smul, map_sum, F.map_d, F.map_comp, LinearMap.smul_apply]
    have hf := (DirectSum.decomposeLinearEquiv (preTrGrade X Y)).symm_apply_apply f
    rw [← hf]
    set d := DirectSum.decomposeLinearEquiv (preTrGrade X Y) f
    induction d using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      have hx : (DirectSum.decomposeLinearEquiv (preTrGrade X Y)).symm
          (DirectSum.of (fun q => preTrGrade X Y q) p x) = x.1 :=
        DirectSum.coeAddMonoidHom_of (preTrGrade X Y) p x
      rw [hx]
      exact hhom p x.1 x.2
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]

/-! ### Right DG modules `Mod C` and extension of scalars `F_* : Mod C → Mod D` -/

/-- A right DG module over a small DG category `C` (a DG functor `C^op → Ch(k)`). -/
structure DGModObj {k : Type} [CommRing k] (C : DGCategory.{0} k) where
  /-- Underlying `k`-module at each object of `C`. -/
  val : C.Obj → Type
  /-- Additive group structure at each object. -/
  addCommGroup : ∀ X, AddCommGroup (val X)
  /-- `k`-module structure at each object. -/
  module : ∀ X, @Module k (val X) _ (addCommGroup X).toAddCommMonoid
  /-- `ℤ`-grading at each object. -/
  grade : ∀ X, ℤ → @Submodule k (val X) _ (addCommGroup X).toAddCommMonoid (module X)
  /-- Direct sum decomposition into homogeneous components. -/
  decomp : ∀ X, @DirectSum.Decomposition ℤ (val X)
    (@Submodule k (val X) _ (addCommGroup X).toAddCommMonoid (module X))
    _ (addCommGroup X).toAddCommMonoid _ _ (grade X)
  /-- Differential of degree `+1`. -/
  d : ∀ X, @LinearMap k k _ _ (RingHom.id k) (val X) (val X)
    (addCommGroup X).toAddCommMonoid (addCommGroup X).toAddCommMonoid (module X) (module X)
  /-- The differential squares to zero. -/
  d_sq : ∀ X (m : val X), d X (d X m) = 0
  /-- The differential has degree `+1`. -/
  d_mem_grade : ∀ {X : C.Obj} {q : ℤ} {m : val X}, m ∈ grade X q → d X m ∈ grade X (q + 1)
  /-- Right action of morphisms in `C`. -/
  act : ∀ {X Y : C.Obj},
    @LinearMap k k _ _ (RingHom.id k) (val Y)
      (@LinearMap k k _ _ (RingHom.id k) (C.Hom X Y) (val X)
        (C.addCommGroup X Y).toAddCommMonoid (addCommGroup X).toAddCommMonoid
        (C.module X Y) (module X))
      (addCommGroup Y).toAddCommMonoid _ (module Y) _
  /-- Unitality of the right action. -/
  act_id : ∀ {X : C.Obj} (m : val X), act m (C.id X) = m
  /-- Associativity of the right action. -/
  act_comp : ∀ {X Y Z : C.Obj} (m : val Z) (g : C.Hom Y Z) (f : C.Hom X Y),
    act (act m g) f = act m (C.comp g f)
  /-- Compatibility of the right action with degrees. -/
  act_mem_grade : ∀ {X Y : C.Obj} {q p : ℤ} {m : val Y} {f : C.Hom X Y},
    m ∈ grade Y q → f ∈ C.grade X Y p → act m f ∈ grade X (q + p)
  /-- Graded Leibniz rule for the right action. -/
  d_act : ∀ {X Y : C.Obj} {q : ℤ} {m : val Y}, m ∈ grade Y q → ∀ (f : C.Hom X Y),
    d X (act m f) = act (d Y m) f + koszulSign k q • act m (C.d f)

instance {k : Type} [CommRing k] {C : DGCategory.{0} k} (M : DGModObj C) (X : C.Obj) :
    AddCommGroup (M.val X) :=
  M.addCommGroup X

instance {k : Type} [CommRing k] {C : DGCategory.{0} k} (M : DGModObj C) (X : C.Obj) :
    Module k (M.val X) :=
  M.module X

instance {k : Type} [CommRing k] {C : DGCategory.{0} k} (M : DGModObj C) (X : C.Obj) :
    DirectSum.Decomposition (M.grade X) :=
  M.decomp X

/-- The `k`-submodule of homogeneous degree-`p` morphisms of right DG `C`-modules `M → N`. -/
def dgModHomDegSubmodule {k : Type} [CommRing k] {C : DGCategory.{0} k}
    (M N : DGModObj C) (p : ℤ) : Submodule k (∀ X : C.Obj, M.val X →ₗ[k] N.val X) where
  carrier :=
    { φ | (∀ {X : C.Obj} {q : ℤ} {m : M.val X}, m ∈ M.grade X q → φ X m ∈ N.grade X (q + p)) ∧
          (∀ {X Y : C.Obj} (m : M.val Y) (f : C.Hom X Y), φ X (M.act m f) = N.act (φ Y m) f) }
  add_mem' {φ ψ} hφ hψ :=
    ⟨fun hm => Submodule.add_mem _ (hφ.1 hm) (hψ.1 hm),
     fun m f => by simp [hφ.2 m f, hψ.2 m f]⟩
  zero_mem' :=
    ⟨fun _ => Submodule.zero_mem _, fun _ _ => by simp⟩
  smul_mem' c {φ} hφ :=
    ⟨fun hm => Submodule.smul_mem _ c (hφ.1 hm),
     fun m f => by simp [hφ.2 m f]⟩

/-- A homogeneous degree-`p` morphism of right DG `C`-modules. -/
abbrev DGModHomDeg {k : Type} [CommRing k] {C : DGCategory.{0} k}
    (M N : DGModObj C) (p : ℤ) : Type :=
  dgModHomDegSubmodule M N p

/-- Composition of homogeneous DG module morphisms. -/
def dgModCompDeg {k : Type} [CommRing k] {C : DGCategory.{0} k}
    {M N P : DGModObj C} {q p : ℤ} :
    DGModHomDeg N P q →ₗ[k] DGModHomDeg M N p →ₗ[k] DGModHomDeg M P (q + p) where
  toFun ψ :=
    { toFun := fun φ =>
        ⟨fun X => (ψ.1 X).comp (φ.1 X),
         ⟨fun {X r m} hm => by
            have hdeg : r + (q + p) = (r + p) + q := by omega
            rw [hdeg]
            exact ψ.2.1 (φ.2.1 hm),
          fun m f => by simp [φ.2.2, ψ.2.2]⟩⟩
      map_add' := fun φ₁ φ₂ => by
        apply Subtype.ext; funext X; apply LinearMap.ext; intro m; simp
      map_smul' := fun c φ => by
        apply Subtype.ext; funext X; apply LinearMap.ext; intro m; simp }
  map_add' ψ₁ ψ₂ := by
    apply LinearMap.ext; intro φ; apply Subtype.ext; funext X; apply LinearMap.ext; intro m; simp
  map_smul' c ψ := by
    apply LinearMap.ext; intro φ; apply Subtype.ext; funext X; apply LinearMap.ext; intro m; simp

/-- Differential on homogeneous DG module morphisms: `(d φ)(m) = d_N(φ m) - (-1)^p φ(d_M m)`. -/
def dgModDDeg {k : Type} [CommRing k] {C : DGCategory.{0} k}
    {M N : DGModObj C} {p : ℤ} :
    DGModHomDeg M N p →ₗ[k] DGModHomDeg M N (p + 1) where
  toFun φ :=
    ⟨fun X => (N.d X).comp (φ.1 X) - koszulSign k p • (φ.1 X).comp (M.d X),
     ⟨fun {X q m} hm => by
        apply Submodule.sub_mem
        · have hdeg : q + (p + 1) = (q + p) + 1 := by omega
          rw [hdeg]
          exact N.d_mem_grade (φ.2.1 hm)
        · apply Submodule.smul_mem
          have hdeg : q + (p + 1) = (q + 1) + p := by omega
          rw [hdeg]
          exact φ.2.1 (M.d_mem_grade hm),
      fun {X Y} m f => by
        have hsign_add : ∀ a b : ℤ, koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
          intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
        have hhom : ∀ (q : ℤ) (v : M.val Y), v ∈ M.grade Y q →
            ((N.d X).comp (φ.1 X) - koszulSign k p • (φ.1 X).comp (M.d X)) (M.act v f) =
              N.act (((N.d Y).comp (φ.1 Y) -
                koszulSign k p • (φ.1 Y).comp (M.d Y)) v) f := by
          intro q v hv
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            φ.2.2, M.d_act hv, N.d_act (φ.2.1 hv), map_add, map_smul, map_sub, smul_add]
          have hsc : koszulSign k (q + p) = koszulSign k p * koszulSign k q := by
            rw [hsign_add, mul_comm]
          rw [hsc, ← smul_smul]
          abel
        have hm := (DirectSum.decomposeLinearEquiv (M.grade Y)).symm_apply_apply m
        rw [← hm]
        set d := DirectSum.decomposeLinearEquiv (M.grade Y) m
        induction d using DirectSum.induction_on with
        | zero => simp
        | of q x =>
          have hx : (DirectSum.decomposeLinearEquiv (M.grade Y)).symm
              (DirectSum.of (fun r => M.grade Y r) q x) = x.1 :=
            DirectSum.coeAddMonoidHom_of (M.grade Y) q x
          rw [hx]
          exact hhom q x.1 x.2
        | add x y hx hy =>
          simp only [map_add, LinearMap.add_apply] at hx hy ⊢
          rw [hx, hy]⟩⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; funext X; apply LinearMap.ext; intro m; simp; abel
  map_smul' c φ := by
    apply Subtype.ext; funext X; apply LinearMap.ext; intro m
    simp only [SetLike.val_smul, Pi.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, RingHom.id_apply, map_smul, smul_sub]
    rw [smul_comm c (koszulSign k p)]

/-- Identity morphism of degree `0` in `Mod C`. -/
def dgModIdDeg {k : Type} [CommRing k] {C : DGCategory.{0} k} (M : DGModObj C) :
    DGModHomDeg M M 0 :=
  ⟨fun _ => LinearMap.id, ⟨fun hm => by simpa using hm, fun _ _ => rfl⟩⟩

/-- The Hom-module in `Mod C` is the direct sum of homogeneous degrees. -/
abbrev DGModHom {k : Type} [CommRing k] {C : DGCategory.{0} k} (M N : DGModObj C) : Type :=
  DirectSum ℤ (fun p => DGModHomDeg M N p)

/-- Degree-`p` submodule of `DGModHom M N`. -/
def dgModGrade {k : Type} [CommRing k] {C : DGCategory.{0} k}
    (M N : DGModObj C) (p : ℤ) : Submodule k (DGModHom M N) :=
  LinearMap.range (DirectSum.lof k ℤ (fun q => DGModHomDeg M N q) p)

/-- Direct sum decomposition of `DGModHom M N`. -/
noncomputable instance dgModDecomp {k : Type} [CommRing k] {C : DGCategory.{0} k}
    (M N : DGModObj C) : DirectSum.Decomposition (dgModGrade M N) := by
  let toSum : DGModHom M N →ₗ[k] DirectSum ℤ (fun p => dgModGrade M N p) :=
    DirectSum.toModule k ℤ (DirectSum ℤ (fun p => dgModGrade M N p)) fun p =>
      (DirectSum.lof k ℤ (fun q => dgModGrade M N q) p).comp
        (show DGModHomDeg M N p →ₗ[k] dgModGrade M N p from
          { toFun := fun φ => ⟨DirectSum.lof k ℤ (fun q => DGModHomDeg M N q) p φ, ⟨φ, rfl⟩⟩
            map_add' := fun φ₁ φ₂ =>
              Subtype.ext ((DirectSum.lof k ℤ (fun q => DGModHomDeg M N q) p).map_add φ₁ φ₂)
            map_smul' := fun c φ =>
              Subtype.ext ((DirectSum.lof k ℤ (fun q => DGModHomDeg M N q) p).map_smul c φ) })
  refine ⟨toSum, ?_, ?_⟩
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p φ =>
      rw [← DirectSum.lof_eq_of k]
      change DirectSum.coeAddMonoidHom (dgModGrade M N)
        (toSum (DirectSum.lof k ℤ (fun q => DGModHomDeg M N q) p φ)) = _
      simp only [toSum, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p y =>
      rcases y.2 with ⟨φ, hφ⟩
      simp only [DirectSum.coeAddMonoidHom_of]
      change toSum y.1 = DirectSum.of (fun q => dgModGrade M N q) p y
      rw [← hφ]
      simp only [toSum, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [DirectSum.lof_eq_of]
      congr 1
      exact Subtype.ext hφ
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]

/-- Composition of morphisms in `Mod C`. -/
noncomputable def dgModComp {k : Type} [CommRing k] {C : DGCategory.{0} k}
    {M N P : DGModObj C} :
    DGModHom N P →ₗ[k] DGModHom M N →ₗ[k] DGModHom M P :=
  DirectSum.toModule k ℤ (DGModHom M N →ₗ[k] DGModHom M P) fun q =>
    { toFun := fun ψ =>
        DirectSum.toModule k ℤ (DGModHom M P) fun p =>
          (DirectSum.lof k ℤ (fun r => DGModHomDeg M P r) (q + p)).comp (dgModCompDeg ψ)
      map_add' := fun ψ₁ ψ₂ => by
        apply DirectSum.linearMap_ext k; intro p; apply LinearMap.ext; intro φ
        simp [map_add]
      map_smul' := fun c ψ => by
        apply DirectSum.linearMap_ext k; intro p; apply LinearMap.ext; intro φ
        simp [map_smul] }

/-- Differential on morphisms in `Mod C`. -/
noncomputable def dgModD {k : Type} [CommRing k] {C : DGCategory.{0} k}
    {M N : DGModObj C} : DGModHom M N →ₗ[k] DGModHom M N :=
  DirectSum.toModule k ℤ (DGModHom M N) fun p =>
    (DirectSum.lof k ℤ (fun r => DGModHomDeg M N r) (p + 1)).comp dgModDDeg

set_option maxHeartbeats 800000 in
/-- The DG category `Mod C` of right DG modules over `C`. -/
noncomputable def DGMod {k : Type} [CommRing k] (C : DGCategory.{0} k) : DGCategory.{1} k where
  Obj := DGModObj C
  Hom := DGModHom
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  grade := dgModGrade
  decomp := dgModDecomp
  comp := dgModComp
  id M := DirectSum.lof k ℤ (fun p => DGModHomDeg M M p) 0 (dgModIdDeg M)
  comp_assoc {M N P Q} h g f := by
    have hof : ∀ {q₁ q₂ : ℤ} (hq : q₁ = q₂) (a : DGModHomDeg M Q q₁) (b : DGModHomDeg M Q q₂),
        a.1 = b.1 →
        DirectSum.lof k ℤ (fun s => DGModHomDeg M Q s) q₁ a =
          DirectSum.lof k ℤ (fun s => DGModHomDeg M Q s) q₂ b := by
      rintro q₁ _ rfl a b hab
      rw [Subtype.ext hab]
    induction h using DirectSum.induction_on with
    | zero => simp
    | add h₁ h₂ hh₁ hh₂ => simp [map_add, hh₁, hh₂]
    | of r χ =>
      induction g using DirectSum.induction_on with
      | zero => simp
      | add g₁ g₂ hg₁ hg₂ => simp [map_add, hg₁, hg₂]
      | of q ψ =>
        induction f using DirectSum.induction_on with
        | zero => simp
        | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
        | of p φ =>
          rw [← DirectSum.lof_eq_of k ℤ _ r χ, ← DirectSum.lof_eq_of k ℤ _ q ψ,
            ← DirectSum.lof_eq_of k ℤ _ p φ]
          simp only [dgModComp, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          exact hof (add_assoc r q p) _ _ rfl
  id_comp {M N} f := by
    have hof : ∀ {q₁ q₂ : ℤ} (hq : q₁ = q₂) (a : DGModHomDeg M N q₁) (b : DGModHomDeg M N q₂),
        a.1 = b.1 →
        DirectSum.lof k ℤ (fun s => DGModHomDeg M N s) q₁ a =
          DirectSum.lof k ℤ (fun s => DGModHomDeg M N s) q₂ b := by
      rintro q₁ _ rfl a b hab
      rw [Subtype.ext hab]
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
    | of p φ =>
      rw [← DirectSum.lof_eq_of k ℤ _ p φ]
      simp only [dgModComp, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      exact hof (zero_add p) _ _ rfl
  comp_id {M N} f := by
    have hof : ∀ {q₁ q₂ : ℤ} (hq : q₁ = q₂) (a : DGModHomDeg M N q₁) (b : DGModHomDeg M N q₂),
        a.1 = b.1 →
        DirectSum.lof k ℤ (fun s => DGModHomDeg M N s) q₁ a =
          DirectSum.lof k ℤ (fun s => DGModHomDeg M N s) q₂ b := by
      rintro q₁ _ rfl a b hab
      rw [Subtype.ext hab]
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
    | of p φ =>
      rw [← DirectSum.lof_eq_of k ℤ _ p φ]
      simp only [dgModComp, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      exact hof (add_zero p) _ _ rfl
  id_mem_grade M := ⟨dgModIdDeg M, rfl⟩
  comp_mem_grade {M N P p q g f} hg hf := by
    rcases hg with ⟨ψ, rfl⟩
    rcases hf with ⟨φ, rfl⟩
    exact ⟨dgModCompDeg ψ φ, by simp [dgModComp]⟩
  d := dgModD
  d_sq {M N} f := by
    have hsign_succ : ∀ n : ℤ, koszulSign k (n + 1) = - koszulSign k n := by
      intro n; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
    | of p φ =>
      rw [← DirectSum.lof_eq_of k ℤ _ p φ]
      dsimp only [dgModD]
      rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply]
      suffices h : dgModDDeg (dgModDDeg φ) = 0 by rw [h, map_zero]
      apply Subtype.ext; funext X; apply LinearMap.ext; intro m
      simp [dgModDDeg, hsign_succ, N.d_sq, M.d_sq]
  d_mem_grade {M N p f} hf := by
    rcases hf with ⟨φ, rfl⟩
    exact ⟨dgModDDeg φ, by simp [dgModD]⟩
  d_comp {M N P p g} hg f := by
    have hsign_add : ∀ a b : ℤ, koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
      intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hof : ∀ {q₁ q₂ : ℤ} (hq : q₁ = q₂) (a : DGModHomDeg M P q₁) (b : DGModHomDeg M P q₂),
        a.1 = b.1 →
        DirectSum.lof k ℤ (fun s => DGModHomDeg M P s) q₁ a =
          DirectSum.lof k ℤ (fun s => DGModHomDeg M P s) q₂ b := by
      rintro q₁ _ rfl a b hab
      rw [Subtype.ext hab]
    rcases hg with ⟨ψ, rfl⟩
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, smul_add, hf₁, hf₂]; abel
    | of q φ =>
      rw [← DirectSum.lof_eq_of k ℤ _ q φ]
      simp only [dgModD, dgModComp, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      have h1 : (p + 1) + q = (p + q) + 1 := by omega
      have h2 : p + (q + 1) = (p + q) + 1 := by omega
      let t1 : DGModHomDeg M P ((p + q) + 1) :=
        ⟨(dgModCompDeg (dgModDDeg ψ) φ).1,
          ⟨fun hm => h1 ▸ (dgModCompDeg (dgModDDeg ψ) φ).2.1 hm,
           (dgModCompDeg (dgModDDeg ψ) φ).2.2⟩⟩
      let t2 : DGModHomDeg M P ((p + q) + 1) :=
        ⟨(dgModCompDeg ψ (dgModDDeg φ)).1,
          ⟨fun hm => h2 ▸ (dgModCompDeg ψ (dgModDDeg φ)).2.1 hm,
           (dgModCompDeg ψ (dgModDDeg φ)).2.2⟩⟩
      rw [hof h1 _ t1 rfl, hof h2 _ t2 rfl, ← map_smul, ← map_add]
      congr 1
      apply Subtype.ext; funext X; apply LinearMap.ext; intro m
      change (dgModDDeg (dgModCompDeg ψ φ)).1 X m =
        t1.1 X m + koszulSign k p • t2.1 X m
      have ht1 : t1.1 X m = (dgModCompDeg (dgModDDeg ψ) φ).1 X m := rfl
      have ht2 : t2.1 X m = (dgModCompDeg ψ (dgModDDeg φ)).1 X m := rfl
      rw [ht1, ht2]
      simp only [dgModDDeg, dgModCompDeg, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.smul_apply, map_sub, map_smul, smul_sub, smul_smul,
        hsign_add]
      abel

/-! #### Extension of scalars `F_* : Mod C → Mod D` (`M ⊗_C D`) -/

/-- The raw direct sum `⨁_{X : C.Obj} M(X) ⊗_k D(Y, F(X))` before imposing `C`-bilinearity. -/
abbrev IndRaw {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) : Type :=
  DirectSum C.Obj (fun X => M.val X ⊗[k] D.Hom Y (F.obj X))

/-- Homogeneous degree-`n` submodule of `V ⊗[k] W`. -/
def tensorGrade {k V W : Type} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (GV : ℤ → Submodule k V) (GW : ℤ → Submodule k W) (n : ℤ) :
    Submodule k (V ⊗[k] W) :=
  Submodule.span k
    { z | ∃ p q : ℤ, p + q = n ∧ ∃ v ∈ GV p, ∃ w ∈ GW q, z = v ⊗ₜ[k] w }

/-- Auxiliary map for `tensorDecomp`: for fixed `p : ℤ` and `v : GV p`, sends `w : W` to
the graded decomposition of `v ⊗ w`. -/
noncomputable def tensorDecompAux {k V W : Type} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (GV : ℤ → Submodule k V) (GW : ℤ → Submodule k W) [DirectSum.Decomposition GW]
    (p : ℤ) (v : GV p) : W →ₗ[k] DirectSum ℤ (fun n => tensorGrade GV GW n) :=
  (DirectSum.toModule k ℤ (DirectSum ℤ (fun n => tensorGrade GV GW n)) fun q =>
    (DirectSum.lof k ℤ (fun n => tensorGrade GV GW n) (p + q)).comp
      (show GW q →ₗ[k] tensorGrade GV GW (p + q) from
        { toFun := fun w =>
            ⟨v.1 ⊗ₜ[k] w.1, Submodule.subset_span ⟨p, q, rfl, v.1, v.2, w.1, w.2, rfl⟩⟩
          map_add' := fun w₁ w₂ => Subtype.ext (TensorProduct.tmul_add v.1 w₁.1 w₂.1)
          map_smul' := fun c w => Subtype.ext (TensorProduct.tmul_smul c v.1 w.1) })).comp
    (DirectSum.decomposeLinearEquiv GW).toLinearMap

/-- Direct sum decomposition of `V ⊗[k] W` induced by `ℤ`-gradings on `V` and `W`. -/
noncomputable instance tensorDecomp {k V W : Type} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (GV : ℤ → Submodule k V) [DirectSum.Decomposition GV]
    (GW : ℤ → Submodule k W) [DirectSum.Decomposition GW] :
    DirectSum.Decomposition (tensorGrade GV GW) := by
  let bilDeg (p : ℤ) : GV p →ₗ[k] W →ₗ[k] DirectSum ℤ (fun n => tensorGrade GV GW n) :=
    { toFun := tensorDecompAux GV GW p
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext; intro w
        have hw := (DirectSum.decomposeLinearEquiv GW).symm_apply_apply w
        rw [← hw]
        set d := DirectSum.decomposeLinearEquiv GW w
        simp only [LinearMap.add_apply, tensorDecompAux, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        induction d using DirectSum.induction_on with
        | zero => simp
        | of q w' =>
          rw [← DirectSum.lof_eq_of k]
          simp only [DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← map_add]
          congr 1
          exact Subtype.ext (TensorProduct.add_tmul v₁.1 v₂.1 w'.1)
        | add x y hx hy =>
          simp only [map_add] at hx hy ⊢
          rw [hx, hy]; abel
      map_smul' := fun c v => by
        apply LinearMap.ext; intro w
        have hw := (DirectSum.decomposeLinearEquiv GW).symm_apply_apply w
        rw [← hw]
        set d := DirectSum.decomposeLinearEquiv GW w
        simp only [LinearMap.smul_apply, RingHom.id_apply, tensorDecompAux, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        induction d using DirectSum.induction_on with
        | zero => simp
        | of q w' =>
          rw [← DirectSum.lof_eq_of k]
          simp only [DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← map_smul]
          congr 1
        | add x y hx hy =>
          simp only [map_add, smul_add] at hx hy ⊢
          rw [hx, hy] }
  let bil : V →ₗ[k] W →ₗ[k] DirectSum ℤ (fun n => tensorGrade GV GW n) :=
    (DirectSum.toModule k ℤ (W →ₗ[k] DirectSum ℤ (fun n => tensorGrade GV GW n)) bilDeg).comp
      (DirectSum.decomposeLinearEquiv GV).toLinearMap
  let decompMap : V ⊗[k] W →ₗ[k] DirectSum ℤ (fun n => tensorGrade GV GW n) :=
    TensorProduct.lift bil
  have htmul : ∀ {p q : ℤ} {v : V} {w : W} (hv : v ∈ GV p) (hw : w ∈ GW q),
      decompMap (v ⊗ₜ[k] w) =
        DirectSum.lof k ℤ (fun n => tensorGrade GV GW n) (p + q)
          ⟨v ⊗ₜ[k] w, Submodule.subset_span ⟨p, q, rfl, v, hv, w, hw, rfl⟩⟩ := by
    intro p q v w hv hw
    simp only [decompMap, TensorProduct.lift.tmul, bil, bilDeg, tensorDecompAux,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem GV hv, DirectSum.decompose_of_mem GW hw,
      ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨decompMap, ?_, ?_⟩
  · intro z
    change DirectSum.coeLinearMap (tensorGrade GV GW) (decompMap z) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul v w =>
      have hv := (DirectSum.decomposeLinearEquiv GV).symm_apply_apply v
      rw [← hv]
      set dv := DirectSum.decomposeLinearEquiv GV v
      induction dv using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, TensorProduct.add_tmul] at hx hy ⊢
        rw [hx, hy]
      | of p v' =>
        have hw := (DirectSum.decomposeLinearEquiv GW).symm_apply_apply w
        rw [← hw]
        set dw := DirectSum.decomposeLinearEquiv GW w
        induction dw using DirectSum.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢
          rw [hx, hy]
        | of q w' =>
          have hv' : (DirectSum.decomposeLinearEquiv GV).symm
              (DirectSum.of (fun n => GV n) p v') = v'.1 :=
            DirectSum.coeAddMonoidHom_of GV p v'
          have hw' : (DirectSum.decomposeLinearEquiv GW).symm
              (DirectSum.of (fun n => GW n) q w') = w'.1 :=
            DirectSum.coeAddMonoidHom_of GW q w'
          rw [hv', hw', htmul v'.2 w'.2]
          rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of n z =>
      simp only [DirectSum.coeAddMonoidHom_of]
      change decompMap z.1 = DirectSum.of (fun m => tensorGrade GV GW m) n z
      rw [← DirectSum.lof_eq_of k]
      rcases z with ⟨z, hz⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨p, q, rfl, v, hv, w, hw, rfl⟩
        exact htmul hv hw
      · change decompMap 0 = DirectSum.lof k ℤ (fun m => tensorGrade GV GW m) n 0
        simp
      · intro a b ha hb hia hib
        rw [map_add, hia, hib, ← map_add]
        rfl
      · intro c a ha hia
        rw [map_smul, hia, ← map_smul]
        rfl

/-- Homogeneous degree-`n` submodule of `IndRaw F M Y`. -/
noncomputable def indRawGrade {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) (n : ℤ) :
    Submodule k (IndRaw F M Y) :=
  letI := Classical.decEq C.Obj
  Submodule.span k
    { z | ∃ (X : C.Obj) (u : M.val X ⊗[k] D.Hom Y (F.obj X)),
        u ∈ tensorGrade (M.grade X) (D.grade Y (F.obj X)) n ∧
        z = DirectSum.lof k C.Obj (fun X => M.val X ⊗[k] D.Hom Y (F.obj X)) X u }

/-- Direct sum decomposition of `IndRaw F M Y` into homogeneous degrees. -/
noncomputable instance indRawDecomp {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) :
    DirectSum.Decomposition (indRawGrade F M Y) := by
  letI := Classical.decEq C.Obj
  let decompMap : IndRaw F M Y →ₗ[k] DirectSum ℤ (fun n => indRawGrade F M Y n) :=
    DirectSum.toModule k C.Obj (DirectSum ℤ (fun n => indRawGrade F M Y n)) fun X =>
      (DirectSum.toModule k ℤ (DirectSum ℤ (fun n => indRawGrade F M Y n)) fun n =>
        (DirectSum.lof k ℤ (fun m => indRawGrade F M Y m) n).comp
          (show tensorGrade (M.grade X) (D.grade Y (F.obj X)) n →ₗ[k] indRawGrade F M Y n from
            { toFun := fun u =>
                ⟨DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X u.1,
                  Submodule.subset_span ⟨X, u.1, u.2, rfl⟩⟩
              map_add' := fun u₁ u₂ =>
                Subtype.ext
                  ((DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X).map_add
                    u₁.1 u₂.1)
              map_smul' := fun c u =>
                Subtype.ext
                  ((DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X).map_smul
                    c u.1) })).comp
        (DirectSum.decomposeLinearEquiv (tensorGrade (M.grade X) (D.grade Y (F.obj X)))).toLinearMap
  refine ⟨decompMap, ?_, ?_⟩
  · intro z
    change DirectSum.coeLinearMap (indRawGrade F M Y) (decompMap z) = z
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of X u =>
      rw [← DirectSum.lof_eq_of k]
      have hu := (DirectSum.decomposeLinearEquiv
        (tensorGrade (M.grade X) (D.grade Y (F.obj X)))).symm_apply_apply u
      rw [← hu]
      set du := DirectSum.decomposeLinearEquiv (tensorGrade (M.grade X) (D.grade Y (F.obj X))) u
      simp only [decompMap, DirectSum.toModule_lof, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      induction du using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | of n v =>
        rw [← DirectSum.lof_eq_of k]
        have hv : (DirectSum.decomposeLinearEquiv
              (tensorGrade (M.grade X) (D.grade Y (F.obj X)))).symm
            (DirectSum.lof k ℤ (fun m => tensorGrade (M.grade X) (D.grade Y (F.obj X)) m) n v) =
            v.1 := by
          rw [DirectSum.lof_eq_of]
          exact DirectSum.coeAddMonoidHom_of (tensorGrade (M.grade X) (D.grade Y (F.obj X))) n v
        rw [hv, DirectSum.toModule_lof]
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of n z =>
      simp only [DirectSum.coeAddMonoidHom_of]
      change decompMap z.1 = DirectSum.of (fun m => indRawGrade F M Y m) n z
      rw [← DirectSum.lof_eq_of k]
      rcases z with ⟨z, hz⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨X, u, hu, rfl⟩
        simp only [decompMap, DirectSum.toModule_lof, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_of_mem (tensorGrade (M.grade X) (D.grade Y (F.obj X))) hu,
          ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
      · change decompMap 0 = DirectSum.lof k ℤ (fun m => indRawGrade F M Y m) n 0
        simp
      · intro a b ha hb hia hib
        rw [map_add, hia, hib, ← map_add]; rfl
      · intro c a ha hia
        rw [map_smul, hia, ← map_smul]; rfl

/-- Generating set of homogeneous `C`-balancing relations in `IndRaw F M Y`. -/
noncomputable def balGenSet {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) : Set (IndRaw F M Y) :=
  letI := Classical.decEq C.Obj
  { z | ∃ (X X' : C.Obj) (q p r : ℤ) (m : M.val X') (f : C.Hom X X') (g : D.Hom Y (F.obj X)),
      m ∈ M.grade X' q ∧ f ∈ C.grade X X' p ∧ g ∈ D.grade Y (F.obj X) r ∧
      z = DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X (M.act m f ⊗ₜ[k] g) -
          DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
            (m ⊗ₜ[k] D.comp (F.map X X' f) g) }

/-- The `C`-balancing submodule of `IndRaw F M Y`, spanned by homogeneous balancing relations
`ι_X((m · f) ⊗ g) - ι_{X'}(m ⊗ (F(f) ∘ g))`. -/
noncomputable def balSubmodule {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) : Submodule k (IndRaw F M Y) :=
  Submodule.span k (balGenSet F M Y)

/-- Underlying `k`-module of `(F_* M)(Y) = (M ⊗_C D)(Y)`. -/
abbrev IndVal {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) : Type :=
  IndRaw F M Y ⧸ balSubmodule F M Y

/-- Canonical map sending `(m, g) ∈ M(X) × D(Y, F(X))` to `[ι_X(m ⊗ g)] ∈ (F_* M)(Y)`. -/
noncomputable def indMk {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) (X : C.Obj)
    (m : M.val X) (g : D.Hom Y (F.obj X)) : IndVal F M Y :=
  letI := Classical.decEq C.Obj
  (balSubmodule F M Y).mkQ
    (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X (m ⊗ₜ[k] g))

/-- Homogeneous degree-`n` submodule of `(F_* M)(Y)`. -/
noncomputable def indGrade {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) (n : ℤ) : Submodule k (IndVal F M Y) :=
  (indRawGrade F M Y n).map (balSubmodule F M Y).mkQ

/-- Auxiliary map for `indDecomp`, projecting `IndRaw F M Y` into the graded sum of `(F_* M)(Y)`. -/
noncomputable def indDecompRaw {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) :
    IndRaw F M Y →ₗ[k] DirectSum ℤ (fun n => indGrade F M Y n) :=
  (DirectSum.toModule k ℤ (DirectSum ℤ (fun n => indGrade F M Y n)) fun n =>
    (DirectSum.lof k ℤ (fun m => indGrade F M Y m) n).comp
      (show indRawGrade F M Y n →ₗ[k] indGrade F M Y n from
        { toFun := fun z => ⟨(balSubmodule F M Y).mkQ z.1, ⟨z.1, z.2, rfl⟩⟩
          map_add' := fun z₁ z₂ => Subtype.ext ((balSubmodule F M Y).mkQ.map_add z₁.1 z₂.1)
          map_smul' := fun c z => Subtype.ext ((balSubmodule F M Y).mkQ.map_smul c z.1) })).comp
    (DirectSum.decomposeLinearEquiv (indRawGrade F M Y)).toLinearMap

/-- Descended decomposition map `(F_* M)(Y) → ⨁_n indGrade F M Y n`. -/
noncomputable def indDecompMap {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) :
    IndVal F M Y →ₗ[k] DirectSum ℤ (fun n => indGrade F M Y n) where
  toFun := Quotient.lift (indDecompRaw F M Y) fun a b hab => by
    let _ := Classical.decEq C.Obj
    have hbal : balSubmodule F M Y ≤ LinearMap.ker (indDecompRaw F M Y) := by
      unfold balSubmodule
      rw [Submodule.span_le]
      intro z hz
      have hzero : (balSubmodule F M Y).mkQ z = 0 :=
        (Submodule.Quotient.mk_eq_zero (balSubmodule F M Y)).mpr (Submodule.subset_span hz)
      rcases hz with ⟨X, X', q, p, r, m, f, g, hm, hf, hg, rfl⟩
      set z0 : IndRaw F M Y :=
        DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X (M.act m f ⊗ₜ[k] g) -
        DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
          (m ⊗ₜ[k] D.comp (F.map X X' f) g)
      have hmem : z0 ∈ indRawGrade F M Y (q + p + r) := by
        apply Submodule.sub_mem
        · exact Submodule.subset_span
            ⟨X, M.act m f ⊗ₜ[k] g,
              Submodule.subset_span ⟨q + p, r, rfl, M.act m f, M.act_mem_grade hm hf, g, hg, rfl⟩,
              rfl⟩
        · exact Submodule.subset_span
            ⟨X', m ⊗ₜ[k] D.comp (F.map X X' f) g,
              Submodule.subset_span
                ⟨q, p + r, by omega, m, hm, D.comp (F.map X X' f) g,
                  D.comp_mem_grade (F.map_mem_grade hf) hg, rfl⟩,
              rfl⟩
      have hsub : (⟨(balSubmodule F M Y).mkQ z0, ⟨z0, hmem, rfl⟩⟩ : indGrade F M Y (q + p + r)) = 0 :=
        Subtype.ext hzero
      change indDecompRaw F M Y z0 = 0
      rw [indDecompRaw, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (indRawGrade F M Y) hmem,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply]
      change DirectSum.lof k ℤ (fun m => indGrade F M Y m) (q + p + r)
        ⟨(balSubmodule F M Y).mkQ z0, ⟨z0, hmem, rfl⟩⟩ = 0
      rw [hsub, map_zero]
    have hmem : a - b ∈ balSubmodule F M Y := (Submodule.quotientRel_def (balSubmodule F M Y)).mp hab
    have hsub : indDecompRaw F M Y (a - b) = 0 := hbal hmem
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  map_add' x y := Quotient.inductionOn₂ x y fun a b => (indDecompRaw F M Y).map_add a b
  map_smul' c x := Quotient.inductionOn x fun a => (indDecompRaw F M Y).map_smul c a

/-- Direct sum decomposition of `(F_* M)(Y)` into homogeneous degrees. -/
noncomputable instance indDecomp {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) :
    DirectSum.Decomposition (indGrade F M Y) where
  decompose' := indDecompMap F M Y
  left_inv w := by
    refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
    change DirectSum.coeLinearMap (indGrade F M Y) (indDecompRaw F M Y z) =
      (balSubmodule F M Y).mkQ z
    have hz := (DirectSum.decomposeLinearEquiv (indRawGrade F M Y)).symm_apply_apply z
    rw [← hz]
    set dz := DirectSum.decomposeLinearEquiv (indRawGrade F M Y) z
    simp only [indDecompRaw, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    induction dz using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | of n u =>
      rw [← DirectSum.lof_eq_of k]
      have hu : (DirectSum.decomposeLinearEquiv (indRawGrade F M Y)).symm
          (DirectSum.lof k ℤ (fun m => indRawGrade F M Y m) n u) = u.1 := by
        rw [DirectSum.lof_eq_of]
        exact DirectSum.coeAddMonoidHom_of (indRawGrade F M Y) n u
      rw [hu, DirectSum.toModule_lof]
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => exact (indDecompMap F M Y).map_zero
    | add x y hx hy =>
      rw [AddMonoidHom.map_add, LinearMap.map_add, hx, hy]
    | of n w =>
      rcases w with ⟨w, z, hz, rfl⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change indDecompRaw F M Y z =
        DirectSum.of (fun m => indGrade F M Y m) n ⟨(balSubmodule F M Y).mkQ z, _⟩
      simp only [indDecompRaw, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (indRawGrade F M Y) hz,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]

/-- Raw tensor-product differential on `M(X) ⊗_k D(Y, F(X))`:
`d(m ⊗ g) = d_M(m) ⊗ g + parity(m) ⊗ d_D(g)`. -/
noncomputable def indRawDComp {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) (X : C.Obj) :
    (M.val X ⊗[k] D.Hom Y (F.obj X)) →ₗ[k] (M.val X ⊗[k] D.Hom Y (F.obj X)) :=
  TensorProduct.lift
    (show M.val X →ₗ[k] D.Hom Y (F.obj X) →ₗ[k] (M.val X ⊗[k] D.Hom Y (F.obj X)) from
      { toFun := fun m =>
          { toFun := fun g =>
              M.d X m ⊗ₜ[k] g + parityMap (M.grade X) m ⊗ₜ[k] D.d g
            map_add' := fun g₁ g₂ => by
              simp [map_add, TensorProduct.tmul_add]; abel
            map_smul' := fun c g => by
              simp [map_smul, TensorProduct.tmul_smul, smul_add] }
        map_add' := fun m₁ m₂ => by
          apply LinearMap.ext; intro g; simp [map_add, TensorProduct.add_tmul]; abel
        map_smul' := fun c m => by
          apply LinearMap.ext; intro g; simp [map_smul, TensorProduct.smul_tmul', smul_add] })

/-- Raw differential on `IndRaw F M Y`. -/
noncomputable def indRawD {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) (Y : D.Obj) :
    IndRaw F M Y →ₗ[k] IndRaw F M Y :=
  letI := Classical.decEq C.Obj
  DirectSum.toModule k C.Obj (IndRaw F M Y) fun X =>
    (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X).comp
      (indRawDComp F M Y X)

/-- Raw right action of `h : D.Hom Y' Y` on `IndRaw F M Y`. -/
noncomputable def indRawAct {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) {Y' Y : D.Obj} (h : D.Hom Y' Y) :
    IndRaw F M Y →ₗ[k] IndRaw F M Y' :=
  letI := Classical.decEq C.Obj
  DirectSum.toModule k C.Obj (IndRaw F M Y') fun X =>
    (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y' (F.obj W)) X).comp
      (TensorProduct.lift
        (show M.val X →ₗ[k] D.Hom Y (F.obj X) →ₗ[k] (M.val X ⊗[k] D.Hom Y' (F.obj X)) from
          { toFun := fun m =>
              { toFun := fun g => m ⊗ₜ[k] D.comp g h
                map_add' := fun g₁ g₂ => by simp [map_add, TensorProduct.tmul_add]
                map_smul' := fun c g => by simp [map_smul, TensorProduct.tmul_smul] }
            map_add' := fun m₁ m₂ => by apply LinearMap.ext; intro g; simp [TensorProduct.add_tmul]
            map_smul' := fun c m => by apply LinearMap.ext; intro g; simp [TensorProduct.smul_tmul'] }))

/-- Descended right action of `h : D.Hom Y' Y` on `IndVal F M Y`. -/
noncomputable def indActMap {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) {Y' Y : D.Obj} (h : D.Hom Y' Y) :
    IndVal F M Y →ₗ[k] IndVal F M Y' :=
  Submodule.mapQ (balSubmodule F M Y) (balSubmodule F M Y') (indRawAct F M h) (by
    let _ := Classical.decEq C.Obj
    change Submodule.span k _ ≤ _
    rw [Submodule.span_le]
    rintro z ⟨X, X', q, p, r, m, f, g, hm, hf, hg, rfl⟩
    change indRawAct F M h _ ∈ balSubmodule F M Y'
    simp only [indRawAct, map_sub, DirectSum.toModule_lof, LinearMap.comp_apply,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    have hh := (DirectSum.decomposeLinearEquiv (D.grade Y' Y)).symm_apply_apply h
    rw [← hh]
    set dh := DirectSum.decomposeLinearEquiv (D.grade Y' Y) h
    induction dh using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢
      rw [← sub_add_sub_comm]
      exact Submodule.add_mem _ hx hy
    | of s u =>
      have hu : (DirectSum.decomposeLinearEquiv (D.grade Y' Y)).symm
          (DirectSum.of (fun n => D.grade Y' Y n) s u) = u.1 :=
        DirectSum.coeAddMonoidHom_of (D.grade Y' Y) s u
      rw [hu, D.comp_assoc]
      exact Submodule.subset_span
        ⟨X, X', q, p, r + s, m, f, D.comp g u.1, hm, hf,
          D.comp_mem_grade hg u.2, rfl⟩)

set_option maxHeartbeats 800000 in
/-- Extension of scalars `F_* M = M ⊗_C D` as a right DG `D`-module. -/
noncomputable def indDGModObj {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M : DGModObj C) : DGModObj D where
  val := IndVal F M
  addCommGroup _ := inferInstance
  module _ := inferInstance
  grade := indGrade F M
  decomp := indDecomp F M
  d Y :=
    Submodule.mapQ (balSubmodule F M Y) (balSubmodule F M Y) (indRawD F M Y) (by
      let _ := Classical.decEq C.Obj
      have hsign_add : ∀ a b : ℤ, koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
        intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
      have hpar : ∀ {X : C.Obj} {q : ℤ} {m : M.val X}, m ∈ M.grade X q →
          parityMap (M.grade X) m = koszulSign k q • m := by
        intro X q m hm
        simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (M.grade X) hm,
          ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
          Submodule.coe_subtype]
      change Submodule.span k _ ≤ _
      rw [Submodule.span_le]
      rintro z ⟨X, X', q, p, r, m, f, g, hm, hf, hg, rfl⟩
      change indRawD F M Y _ ∈ balSubmodule F M Y
      simp only [indRawD, map_sub, DirectSum.toModule_lof, LinearMap.comp_apply, indRawDComp,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hpar (M.act_mem_grade hm hf), hpar hm, M.d_act hm f, D.d_comp (F.map_mem_grade hf) g,
        ← F.map_d f]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, hsign_add]
      have h1 :
          DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
            (M.act (M.d X' m) f ⊗ₜ[k] g) -
          DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
            (M.d X' m ⊗ₜ[k] D.comp (F.map X X' f) g) ∈ balSubmodule F M Y :=
        Submodule.subset_span
          ⟨X, X', q + 1, p, r, M.d X' m, f, g, M.d_mem_grade hm, hf, hg, rfl⟩
      have h2 :
          DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
            (M.act m (C.d f) ⊗ₜ[k] g) -
          DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
            (m ⊗ₜ[k] D.comp (F.map X X' (C.d f)) g) ∈ balSubmodule F M Y :=
        Submodule.subset_span
          ⟨X, X', q, p + 1, r, m, C.d f, g, hm, C.d_mem_grade hf, hg, rfl⟩
      have h3 :
          DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
            (M.act m f ⊗ₜ[k] D.d g) -
          DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
            (m ⊗ₜ[k] D.comp (F.map X X' f) (D.d g)) ∈ balSubmodule F M Y :=
        Submodule.subset_span
          ⟨X, X', q, p, r + 1, m, f, D.d g, hm, hf, D.d_mem_grade hg, rfl⟩
      have hsum :
          (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
              (M.act (M.d X' m) f ⊗ₜ[k] g) -
            DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
              (M.d X' m ⊗ₜ[k] D.comp (F.map X X' f) g)) +
          koszulSign k q •
            (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
              (M.act m (C.d f) ⊗ₜ[k] g) -
            DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
              (m ⊗ₜ[k] D.comp (F.map X X' (C.d f)) g)) +
          (koszulSign k q * koszulSign k p) •
            (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
              (M.act m f ⊗ₜ[k] D.d g) -
            DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
              (m ⊗ₜ[k] D.comp (F.map X X' f) (D.d g))) =
          (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
              (M.act (M.d X' m) f ⊗ₜ[k] g) +
            koszulSign k q • DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
              (M.act m (C.d f) ⊗ₜ[k] g) +
            (koszulSign k q * koszulSign k p) •
              DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X
              (M.act m f ⊗ₜ[k] D.d g)) -
          (DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
              (M.d X' m ⊗ₜ[k] D.comp (F.map X X' f) g) +
            (koszulSign k q • DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
                (m ⊗ₜ[k] D.comp (F.map X X' (C.d f)) g) +
              koszulSign k q • koszulSign k p •
                DirectSum.lof k C.Obj (fun W => M.val W ⊗[k] D.Hom Y (F.obj W)) X'
                (m ⊗ₜ[k] D.comp (F.map X X' f) (D.d g)))) := by
        simp only [smul_sub, smul_smul]
        abel
      rw [smul_comm (koszulSign k p) (koszulSign k q), ← hsum]
      exact Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
        (Submodule.smul_mem _ _ h3))
  d_sq Y w := by
    let _ := Classical.decEq C.Obj
    have hsign_succ : ∀ n : ℤ, koszulSign k (n + 1) = - koszulSign k n := by
      intro n; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hpar : ∀ {X : C.Obj} {q : ℤ} {m : M.val X}, m ∈ M.grade X q →
        parityMap (M.grade X) m = koszulSign k q • m := by
      intro X q m hm
      simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (M.grade X) hm,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
        Submodule.coe_subtype]
    refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
    change (balSubmodule F M Y).mkQ (indRawD F M Y (indRawD F M Y z)) = 0
    suffices h : indRawD F M Y (indRawD F M Y z) = 0 by rw [h, map_zero]
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of X u =>
      rw [← DirectSum.lof_eq_of k]
      simp only [indRawD, DirectSum.toModule_lof, LinearMap.comp_apply]
      suffices h : indRawDComp F M Y X (indRawDComp F M Y X u) = 0 by rw [h, map_zero]
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul m g =>
        have hm := (DirectSum.decomposeLinearEquiv (M.grade X)).symm_apply_apply m
        rw [← hm]
        set dm := DirectSum.decomposeLinearEquiv (M.grade X) m
        induction dm using DirectSum.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, TensorProduct.add_tmul] at hx hy ⊢
          rw [hx, hy, add_zero]
        | of q v =>
          have hv : (DirectSum.decomposeLinearEquiv (M.grade X)).symm
              (DirectSum.of (fun n => M.grade X n) q v) = v.1 :=
            DirectSum.coeAddMonoidHom_of (M.grade X) q v
          rw [hv]
          simp only [indRawDComp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            map_add, hpar v.2, hpar (M.d_mem_grade v.2), M.d_sq, D.d_sq, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero, hsign_succ, map_smul, ← TensorProduct.smul_tmul',
            TensorProduct.neg_tmul, smul_zero, zero_add, add_zero, neg_smul, neg_add_cancel]
  d_mem_grade {Y q w} hw := by
    let _ := Classical.decEq C.Obj
    have hpar : ∀ {X : C.Obj} {r : ℤ} {m : M.val X}, m ∈ M.grade X r →
        parityMap (M.grade X) m = koszulSign k r • m := by
      intro X r m hm
      simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (M.grade X) hm,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
        Submodule.coe_subtype]
    rcases hw with ⟨z, hz, rfl⟩
    refine ⟨indRawD F M Y z, ?_, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨X, u, hu, rfl⟩
      simp only [indRawD, DirectSum.toModule_lof, LinearMap.comp_apply]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, b, rfl, m, hm, g, hg, rfl⟩
        simp only [indRawDComp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          hpar hm, map_add]
        rw [← TensorProduct.smul_tmul', map_smul]
        apply Submodule.add_mem
        · exact Submodule.subset_span
            ⟨X, M.d X m ⊗ₜ[k] g,
              Submodule.subset_span ⟨a + 1, b, by omega, M.d X m, M.d_mem_grade hm, g, hg, rfl⟩,
              rfl⟩
        · exact Submodule.smul_mem _ (koszulSign k a) (Submodule.subset_span
            ⟨X, m ⊗ₜ[k] D.d g,
              Submodule.subset_span ⟨a, b + 1, by omega, m, hm, D.d g, D.d_mem_grade hg, rfl⟩,
              rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  act {Y' Y} :=
    { toFun := fun w =>
        { toFun := fun h => indActMap F M h w
          map_add' := fun h₁ h₂ => by
            let _ := Classical.decEq C.Obj
            refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
            change (balSubmodule F M Y').mkQ (indRawAct F M (h₁ + h₂) z) =
              (balSubmodule F M Y').mkQ (indRawAct F M h₁ z) +
              (balSubmodule F M Y').mkQ (indRawAct F M h₂ z)
            rw [← map_add]; congr 1
            induction z using DirectSum.induction_on with
            | zero => simp
            | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
            | of X u =>
              rw [← DirectSum.lof_eq_of k]
              simp only [indRawAct, DirectSum.toModule_lof, LinearMap.comp_apply]
              rw [← map_add]; congr 1
              induction u using TensorProduct.induction_on with
              | zero => simp
              | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
              | tmul m g => simp [map_add, TensorProduct.tmul_add]
          map_smul' := fun c h => by
            let _ := Classical.decEq C.Obj
            refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
            change (balSubmodule F M Y').mkQ (indRawAct F M (c • h) z) =
              c • (balSubmodule F M Y').mkQ (indRawAct F M h z)
            rw [← map_smul]; congr 1
            induction z using DirectSum.induction_on with
            | zero => simp
            | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
            | of X u =>
              rw [← DirectSum.lof_eq_of k]
              simp only [indRawAct, DirectSum.toModule_lof, LinearMap.comp_apply]
              rw [← map_smul]; congr 1
              induction u using TensorProduct.induction_on with
              | zero => simp
              | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
              | tmul m g => simp [map_smul, TensorProduct.tmul_smul] }
      map_add' := fun w₁ w₂ => by
        apply LinearMap.ext; intro h
        exact (indActMap F M h).map_add w₁ w₂
      map_smul' := fun c w => by
        apply LinearMap.ext; intro h
        exact (indActMap F M h).map_smul c w }
  act_id {Y} w := by
    let _ := Classical.decEq C.Obj
    refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
    change (balSubmodule F M Y).mkQ (indRawAct F M (D.id Y) z) = (balSubmodule F M Y).mkQ z
    congr 1
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of X u =>
      rw [← DirectSum.lof_eq_of k]
      simp only [indRawAct, DirectSum.toModule_lof, LinearMap.comp_apply]
      congr 1
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul m g => simp [D.comp_id]
  act_comp {Y₁ Y₂ Y₃} w g f := by
    let _ := Classical.decEq C.Obj
    refine Submodule.Quotient.induction_on (balSubmodule F M Y₃) w fun z => ?_
    change (balSubmodule F M Y₁).mkQ (indRawAct F M f (indRawAct F M g z)) =
      (balSubmodule F M Y₁).mkQ (indRawAct F M (D.comp g f) z)
    congr 1
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of X u =>
      rw [← DirectSum.lof_eq_of k]
      simp only [indRawAct, DirectSum.toModule_lof, LinearMap.comp_apply]
      congr 1
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul m h => simp [D.comp_assoc]
  act_mem_grade {Y' Y q p w h} hw hh := by
    let _ := Classical.decEq C.Obj
    rcases hw with ⟨z, hz, rfl⟩
    refine ⟨indRawAct F M h z, ?_, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨X, u, hu, rfl⟩
      simp only [indRawAct, DirectSum.toModule_lof, LinearMap.comp_apply]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, b, rfl, m, hm, g, hg, rfl⟩
        exact Submodule.subset_span
          ⟨X, m ⊗ₜ[k] D.comp g h,
            Submodule.subset_span
              ⟨a, b + p, by omega, m, hm, D.comp g h, D.comp_mem_grade hg hh, rfl⟩,
            rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  d_act {Y' Y q w} hw h := by
    let _ := Classical.decEq C.Obj
    have hsign_add : ∀ a b : ℤ, koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
      intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hpar : ∀ {X : C.Obj} {r : ℤ} {m : M.val X}, m ∈ M.grade X r →
        parityMap (M.grade X) m = koszulSign k r • m := by
      intro X r m hm
      simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (M.grade X) hm,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
        Submodule.coe_subtype]
    rcases hw with ⟨z, hz, rfl⟩
    change (balSubmodule F M Y').mkQ (indRawD F M Y' (indRawAct F M h z)) =
      (balSubmodule F M Y').mkQ (indRawAct F M h (indRawD F M Y z)) +
      koszulSign k q • (balSubmodule F M Y').mkQ (indRawAct F M (D.d h) z)
    rw [← map_smul, ← map_add]
    congr 1
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨X, u, hu, rfl⟩
      simp only [indRawAct, indRawD, DirectSum.toModule_lof, LinearMap.comp_apply]
      rw [← map_smul, ← map_add]
      congr 1
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, b, rfl, m, hm, g, hg, rfl⟩
        simp only [indRawDComp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          hpar hm, D.d_comp hg h, TensorProduct.tmul_add, map_add, hsign_add]
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
          smul_smul, mul_comm (koszulSign k b) (koszulSign k a)]
        abel
      · simp
      · intro x y _ _ hx hy
        simp only [map_add, smul_add] at hx hy ⊢
        rw [hx, hy]; abel
      · intro c x _ hx
        simp only [map_smul] at hx ⊢
        rw [hx, smul_add, smul_comm c (koszulSign k q)]
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, smul_add] at hx hy ⊢
      rw [hx, hy]; abel
    · intro c x _ hx
      simp only [map_smul] at hx ⊢
      rw [hx, smul_add, smul_comm c (koszulSign k q)]

/-- Raw induced map on `IndRaw` for a homogeneous DG module morphism `φ : M → N`. -/
noncomputable def indRawMapDeg {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) {M N : DGModObj C} {p : ℤ}
    (φ : DGModHomDeg M N p) (Y : D.Obj) :
    IndRaw F M Y →ₗ[k] IndRaw F N Y :=
  letI := Classical.decEq C.Obj
  DirectSum.toModule k C.Obj (IndRaw F N Y) fun X =>
    (DirectSum.lof k C.Obj (fun W => N.val W ⊗[k] D.Hom Y (F.obj W)) X).comp
      (TensorProduct.lift
        (show M.val X →ₗ[k] D.Hom Y (F.obj X) →ₗ[k] (N.val X ⊗[k] D.Hom Y (F.obj X)) from
          { toFun := fun m =>
              { toFun := fun g => φ.1 X m ⊗ₜ[k] g
                map_add' := fun g₁ g₂ => TensorProduct.tmul_add _ g₁ g₂
                map_smul' := fun c g => TensorProduct.tmul_smul c _ g }
            map_add' := fun m₁ m₂ => by
              apply LinearMap.ext; intro g; simp [map_add, TensorProduct.add_tmul]
            map_smul' := fun c m => by
              apply LinearMap.ext; intro g; simp [map_smul, TensorProduct.smul_tmul'] }))

/-- Induced homogeneous degree-`p` morphism `F_* φ : F_* M → F_* N`. -/
noncomputable def indMapDeg {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) {M N : DGModObj C} {p : ℤ} :
    DGModHomDeg M N p →ₗ[k] DGModHomDeg (indDGModObj F M) (indDGModObj F N) p where
  toFun φ :=
    ⟨fun Y =>
      Submodule.mapQ (balSubmodule F M Y) (balSubmodule F N Y) (indRawMapDeg F φ Y) (by
        let _ := Classical.decEq C.Obj
        change Submodule.span k _ ≤ _
        rw [Submodule.span_le]
        rintro z ⟨X, X', q, r, s, m, f, g, hm, hf, hg, rfl⟩
        change indRawMapDeg F φ Y _ ∈ balSubmodule F N Y
        simp only [indRawMapDeg, map_sub, DirectSum.toModule_lof, LinearMap.comp_apply,
          TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, φ.2.2]
        exact Submodule.subset_span
          ⟨X, X', q + p, r, s, φ.1 X' m, f, g, φ.2.1 hm, hf, hg, rfl⟩),
     ⟨fun {Y q w} hw => by
        let _ := Classical.decEq C.Obj
        rcases hw with ⟨z, hz, rfl⟩
        refine ⟨indRawMapDeg F φ Y z, ?_, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨X, u, hu, rfl⟩
          simp only [indRawMapDeg, DirectSum.toModule_lof, LinearMap.comp_apply]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨a, b, rfl, m, hm, g, hg, rfl⟩
            exact Submodule.subset_span
              ⟨X, φ.1 X m ⊗ₜ[k] g,
                Submodule.subset_span ⟨a + p, b, by omega, φ.1 X m, φ.2.1 hm, g, hg, rfl⟩,
                rfl⟩
          · simp
          · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx
        · simp
        · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx,
      fun {Y' Y} w h => by
        let _ := Classical.decEq C.Obj
        refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
        change (balSubmodule F N Y').mkQ (indRawMapDeg F φ Y' (indRawAct F M h z)) =
          (balSubmodule F N Y').mkQ (indRawAct F N h (indRawMapDeg F φ Y z))
        congr 1
        induction z using DirectSum.induction_on with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | of X u =>
          rw [← DirectSum.lof_eq_of k]
          simp only [indRawAct, indRawMapDeg, DirectSum.toModule_lof, LinearMap.comp_apply]
          congr 1
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp [map_add, hx, hy]
          | tmul m g => simp⟩⟩
  map_add' φ₁ φ₂ := by
    let _ := Classical.decEq C.Obj
    apply Subtype.ext; funext Y; apply LinearMap.ext; intro w
    refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
    change (balSubmodule F N Y).mkQ (indRawMapDeg F (φ₁ + φ₂) Y z) =
      (balSubmodule F N Y).mkQ (indRawMapDeg F φ₁ Y z) +
      (balSubmodule F N Y).mkQ (indRawMapDeg F φ₂ Y z)
    rw [← map_add]; congr 1
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]; abel
    | of X u =>
      rw [← DirectSum.lof_eq_of k]
      simp only [indRawMapDeg, DirectSum.toModule_lof, LinearMap.comp_apply]
      rw [← map_add]; congr 1
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
      | tmul m g => exact TensorProduct.add_tmul (φ₁.1 X m) (φ₂.1 X m) g
  map_smul' c φ := by
    let _ := Classical.decEq C.Obj
    apply Subtype.ext; funext Y; apply LinearMap.ext; intro w
    refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
    change (balSubmodule F N Y).mkQ (indRawMapDeg F (c • φ) Y z) =
      c • (balSubmodule F N Y).mkQ (indRawMapDeg F φ Y z)
    rw [← map_smul]; congr 1
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, smul_add, hx, hy]
    | of X u =>
      rw [← DirectSum.lof_eq_of k]
      simp only [indRawMapDeg, DirectSum.toModule_lof, LinearMap.comp_apply]
      rw [← map_smul]; congr 1
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
      | tmul m g => exact TensorProduct.smul_tmul' c (φ.1 X m) g

/-- Action of `F_* : Mod C → Mod D` on Hom-modules. -/
noncomputable def indDGModMap {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) (M N : DGModObj C) :
    DGModHom M N →ₗ[k] DGModHom (indDGModObj F M) (indDGModObj F N) :=
  DirectSum.toModule k ℤ (DGModHom (indDGModObj F M) (indDGModObj F N)) fun p =>
    (DirectSum.lof k ℤ (fun q => DGModHomDeg (indDGModObj F M) (indDGModObj F N) q) p).comp
      (indMapDeg F)

set_option maxHeartbeats 800000 in
/-- The induced extension-of-scalars DG functor `F_* : Mod C → Mod D`. -/
noncomputable def indDGMod {k : Type} [CommRing k] {C D : DGCategory.{0} k}
    (F : DGFunctor C D) : DGFunctor (DGMod C) (DGMod D) where
  obj := indDGModObj F
  map := indDGModMap F
  map_id M := by
    let _ := Classical.decEq C.Obj
    change indDGModMap F M M (DirectSum.lof k ℤ (fun p => DGModHomDeg M M p) 0 (dgModIdDeg M)) =
      DirectSum.lof k ℤ (fun q => DGModHomDeg (indDGModObj F M) (indDGModObj F M) q) 0
        (dgModIdDeg (indDGModObj F M))
    simp only [indDGModMap, DirectSum.toModule_lof, LinearMap.comp_apply]
    congr 1
    apply Subtype.ext; funext Y; apply LinearMap.ext; intro w
    refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
    change (balSubmodule F M Y).mkQ (indRawMapDeg F (dgModIdDeg M) Y z) =
      (balSubmodule F M Y).mkQ z
    congr 1
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of X u =>
      rw [← DirectSum.lof_eq_of k]
      simp only [indRawMapDeg, DirectSum.toModule_lof, LinearMap.comp_apply]
      congr 1
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul m g => rfl
  map_comp {M N P} g f := by
    dsimp only [DGMod] at M N P g f
    let _ := Classical.decEq C.Obj
    change indDGModMap F M P (dgModComp g f) = dgModComp (indDGModMap F N P g) (indDGModMap F M N f)
    induction g using DirectSum.induction_on with
    | zero =>
      rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero, LinearMap.zero_apply]
    | add g₁ g₂ hg₁ hg₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, hg₁, hg₂]
    | of q ψ =>
      induction f using DirectSum.induction_on with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
      | of p φ =>
        rw [← DirectSum.lof_eq_of k ℤ _ q ψ, ← DirectSum.lof_eq_of k ℤ _ p φ]
        simp only [indDGModMap, dgModComp, DirectSum.toModule_lof, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        apply Subtype.ext; funext Y; apply LinearMap.ext; intro w
        refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
        change (balSubmodule F P Y).mkQ (indRawMapDeg F (dgModCompDeg ψ φ) Y z) =
          (balSubmodule F P Y).mkQ (indRawMapDeg F ψ Y (indRawMapDeg F φ Y z))
        congr 1
        induction z using DirectSum.induction_on with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | of X u =>
          rw [← DirectSum.lof_eq_of k]
          simp only [indRawMapDeg, DirectSum.toModule_lof, LinearMap.comp_apply]
          congr 1
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp [map_add, hx, hy]
          | tmul m g => rfl
  map_mem_grade {M N p f} hf := by
    dsimp only [DGMod] at M N f hf
    rcases hf with ⟨φ, rfl⟩
    refine ⟨indMapDeg F φ, ?_⟩
    change DirectSum.lof k ℤ (fun q => DGModHomDeg (indDGModObj F M) (indDGModObj F N) q) p
        (indMapDeg F φ) =
      indDGModMap F M N (DirectSum.lof k ℤ (fun q => DGModHomDeg M N q) p φ)
    rw [indDGModMap, DirectSum.toModule_lof, LinearMap.comp_apply]
  map_d {M N} f := by
    dsimp only [DGMod] at M N f
    let _ := Classical.decEq C.Obj
    have hsign_add : ∀ a b : ℤ, koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
      intro a b; unfold koszulSign; split_ifs <;> first | (exfalso; omega) | ring
    have hpar : ∀ {P : DGModObj C} {X : C.Obj} {r : ℤ} {m : P.val X}, m ∈ P.grade X r →
        parityMap (P.grade X) m = koszulSign k r • m := by
      intro P X r m hm
      simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (P.grade X) hm,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply,
        Submodule.coe_subtype]
    change indDGModMap F M N (dgModD f) = dgModD (indDGModMap F M N f)
    induction f using DirectSum.induction_on with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
    | of p φ =>
      rw [← DirectSum.lof_eq_of k ℤ _ p φ]
      simp only [indDGModMap, dgModD, DirectSum.toModule_lof, LinearMap.comp_apply]
      congr 1
      apply Subtype.ext; funext Y; apply LinearMap.ext; intro w
      refine Submodule.Quotient.induction_on (balSubmodule F M Y) w fun z => ?_
      change (balSubmodule F N Y).mkQ (indRawMapDeg F (dgModDDeg φ) Y z) =
        (balSubmodule F N Y).mkQ (indRawD F N Y (indRawMapDeg F φ Y z)) -
        koszulSign k p • (balSubmodule F N Y).mkQ (indRawMapDeg F φ Y (indRawD F M Y z))
      rw [← map_smul, ← map_sub]
      congr 1
      induction z using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, smul_add] at hx hy ⊢
        rw [hx, hy]; abel
      | of X u =>
        rw [← DirectSum.lof_eq_of k]
        simp only [indRawMapDeg, indRawD, DirectSum.toModule_lof, LinearMap.comp_apply]
        rw [← map_smul, ← map_sub]
        congr 1
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, smul_add] at hx hy ⊢
          rw [hx, hy]; abel
        | tmul m g =>
          have hm := (DirectSum.decomposeLinearEquiv (M.grade X)).symm_apply_apply m
          rw [← hm]
          set dm := DirectSum.decomposeLinearEquiv (M.grade X) m
          induction dm using DirectSum.induction_on with
          | zero => simp
          | add x y hx hy =>
            simp only [map_add, TensorProduct.add_tmul, smul_add] at hx hy ⊢
            rw [hx, hy]; abel
          | of q v =>
            have hv : (DirectSum.decomposeLinearEquiv (M.grade X)).symm
                (DirectSum.of (fun n => M.grade X n) q v) = v.1 :=
              DirectSum.coeAddMonoidHom_of (M.grade X) q v
            rw [hv]
            simp only [indRawDComp, dgModDDeg, TensorProduct.lift.tmul, LinearMap.coe_mk,
              AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
              hpar v.2, hpar (φ.2.1 v.2), map_add, map_smul, TensorProduct.sub_tmul, smul_add,
              hsign_add]
            rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
              smul_smul, mul_comm (koszulSign k p) (koszulSign k q)]
            abel

/-- **MathOverflow #314269**: Suppose `F : C → D` is a `k`-linear DG functor over a field `k`
which is surjective on objects, surjective on every Hom-module, and along which contractions
lift. Then contractions lift along `pre-tr(F) : pre-tr(C) → pre-tr(D)` or along
`F_* : Mod C → Mod D`. -/
theorem main :
    ∀ (k : Type) [Field k] (C D : DGCategory.{0} k) (F : DGFunctor C D),
      Function.Surjective F.obj →
      (∀ X Y, Function.Surjective (F.map X Y)) →
      LiftsContractions F →
      LiftsContractions (preTrFunctor F) ∨ LiftsContractions (indDGMod F) := by
  sorry

end OMA.S_mo_314269
