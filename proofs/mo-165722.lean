import OMAStatements.S_mo_165722

open AlgebraicGeometry CategoryTheory OMA.S_mo_165722
open scoped TensorProduct

namespace OMA.P_mo_165722

noncomputable section

/-- Two affine lines and the overlap on which the coordinate is invertible. -/
inductive Chart
  | left | right | overlap
  deriving DecidableEq

def chartNumber : Chart → Fin 3
  | .left => 0
  | .right => 1
  | .overlap => 2

instance : Finite Chart := Finite.of_injective chartNumber (by
  intro a b h
  cases a <;> cases b <;> simp [chartNumber] at h <;> rfl)

def chartLE (i j : Chart) : Prop := i = j ∨ j = .overlap

def chartSup : Chart → Chart → Chart
  | .left, .left => .left
  | .right, .right => .right
  | _, _ => .overlap

instance : SemilatticeSup Chart where
  le := chartLE
  le_refl i := Or.inl rfl
  le_trans i j k hij hjk := by
    rcases hjk with rfl | hk
    · exact hij
    · exact Or.inr hk
  le_antisymm i j hij hji := by
    rcases hij with hij | hj
    · exact hij
    · rcases hji with hji | hi
      · exact hji.symm
      · exact hi.trans hj.symm
  sup := chartSup
  le_sup_left i j := by
    cases i <;> cases j <;> simp [chartLE, chartSup]
  le_sup_right i j := by
    cases i <;> cases j <;> simp [chartLE, chartSup]
  sup_le i j k hi hj := by
    change chartLE i k at hi
    change chartLE j k at hj
    cases i <;> cases j <;> cases k <;> simp [chartLE, chartSup] at *

abbrev R := Polynomial ℚ
abbrev t : R := Polynomial.X
abbrev S := Localization.Away t

abbrev chartRing : Chart → CommRingCat
  | .left => .of R
  | .right => .of R
  | .overlap => .of S

abbrev chartRes {i j : Chart} (h : i ≤ j) : chartRing i →+* chartRing j := by
  cases i <;> cases j
  all_goals first | exact RingHom.id _ | exact algebraMap R S |
    exact False.elim (by simpa [chartLE] using (show chartLE _ _ from h))

set_option maxHeartbeats 2000000 in
abbrev doubled : Cover Chart where
  ring := chartRing
  res := chartRes
  res_id i x := by cases i <;> rfl
  res_comp h g x := by
    rename_i i j k
    have hh : chartLE i j := h
    have hg : chartLE j k := g
    cases i <;> cases j <;> cases k <;> simp [chartLE] at hh hg <;> rfl
  open_res h := by
    rename_i i j
    have hh : chartLE i j := h
    cases i <;> cases j <;> simp [chartLE] at hh
    all_goals first
    | change IsOpenImmersion (Spec.map (𝟙 _))
      rw [Spec.map_id]
      infer_instance
    | exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of R) t
  inter hi hj := by
    rename_i k i j
    have h₁ : chartLE k i := hi
    have h₂ : chartLE k j := hj
    let z := Spec (CommRingCat.of R)
    let sz := Spec (CommRingCat.of S)
    let rz := Set.range (𝟙 z : z ⟶ z).base
    let rs := Set.range (𝟙 sz : sz ⟶ sz).base
    let d := Set.range (Spec.map (CommRingCat.ofHom (algebraMap R S))).base
    have hz : rz = Set.univ := by simp [rz]
    cases k <;> cases i <;> cases j <;> simp [chartLE] at h₁ h₂
    all_goals first
    | change rz = rz ∩ rz
      exact (Set.inter_self _).symm
    | change rs = rs ∩ rs
      exact (Set.inter_self _).symm
    | change d = d ∩ d
      exact (Set.inter_self _).symm
    | change d = rz ∩ d
      simp [hz]
    | change d = d ∩ rz
      simp [hz]

section General

variable {I : Type} [SemilatticeSup I] {X : Cover I}

theorem hom_ext {F G : QCoh X} {p q : Hom F G}
    (h : ∀ i x, p.app i x = q.app i x) : p = q := by
  cases p with
  | mk p hp =>
    cases q with
    | mk q hq =>
      have e : p = q := funext fun i => LinearMap.ext (h i)
      subst q
      rfl

def identity (F : QCoh X) : Hom F F where
  app _ := LinearMap.id
  comm _ _ := rfl

def compose {F G H : QCoh X} (g : Hom G H) (f : Hom F G) : Hom F H where
  app i := (g.app i).comp (f.app i)
  comm h x := by
    simp only [LinearMap.comp_apply, f.comm, g.comm]

abbrev unitSheaf (X : Cover I) : QCoh X where
  obj i := ModuleCat.of (X.ring i) (X.ring i)
  res h :=
    { toFun := X.res h
      map_add' := map_add _
      map_smul' := map_mul _ }
  res_id := X.res_id
  res_comp := X.res_comp
  extend h N f := by
    refine ⟨LinearMap.id.smulRight (f 1), ?_, ?_⟩
    · intro x
      change X.res h x • f 1 = f x
      simpa only [smul_eq_mul, mul_one] using (f.map_smulₛₗ x 1).symm
    · intro g hg
      apply LinearMap.ext
      intro x
      have he : g 1 = f 1 := by simpa using hg 1
      change g x = x • f 1
      simpa only [smul_eq_mul, mul_one, he] using g.map_smul x 1

theorem unit_internal (E : QCoh X) : IsInternalHom (unitSheaf X) E E := by
  let ev : Pairing (unitSheaf X) E E :=
    { app := fun _ => LinearMap.id.smulRight LinearMap.id
      comm := by
        intro i j h x y
        exact (E.res h).map_smulₛₗ x y |>.symm }
  refine ⟨ev, ?_⟩
  intro G p
  let g : Hom G E :=
    { app := fun i => p.app i 1
      comm := by
        intro i j h y
        have he := p.comm h 1 y
        change p.app j (X.res h 1) (G.res h y) = _ at he
        simpa only [map_one] using he }
  refine ⟨g, ?_, ?_⟩
  · intro i x y
    change x • p.app i 1 y = p.app i x y
    have he := LinearMap.congr_fun ((p.app i).map_smul x 1) y
    simpa only [smul_eq_mul, mul_one, LinearMap.smul_apply] using he.symm
  · intro a ha
    apply hom_ext
    intro i y
    have he := ha i 1 y
    change (1 : X.ring i) • a.app i y = g.app i y at he
    simpa only [one_smul] using he

theorem injective_fp {E : QCoh X} (he : InjectiveSheaf E) : FPInjective E := by
  intro B C f g h
  obtain ⟨r, hr⟩ := he E B f (fun i => (h i).1) (identity E)
  have hrf (i : I) (x : E.obj i) : r.app i (f.app i x) = x := hr i x
  have lift (i : I) (z : C.obj i) :
      ∃! w : B.obj i, g.app i w = z ∧ r.app i w = 0 := by
    obtain ⟨y, hy⟩ := (h i).2.2 z
    refine ⟨y - f.app i (r.app i y), ⟨?_, ?_⟩, ?_⟩
    · have hz : g.app i (f.app i (r.app i y)) = 0 :=
        ((h i).2.1 _).mpr ⟨_, rfl⟩
      rw [map_sub, hz, sub_zero, hy]
    · rw [map_sub, hrf, sub_self]
    · intro w hw
      obtain ⟨a, ha⟩ := ((h i).2.1 (w - y)).mp
        (by rw [map_sub, hw.1, hy, sub_self])
      have ha' : a = -r.app i y := by
        rw [← hrf i a, ha, map_sub, hw.2, zero_sub]
      rw [ha', map_neg] at ha
      calc
        w = (w - y) + y := by abel
        _ = -f.app i (r.app i y) + y := by rw [← ha]
        _ = y - f.app i (r.app i y) := by abel
  classical
  let sectionAt (i : I) (z : C.obj i) : B.obj i := (lift i z).exists.choose
  have hs (i : I) (z : C.obj i) :
      g.app i (sectionAt i z) = z ∧ r.app i (sectionAt i z) = 0 :=
    (lift i z).exists.choose_spec
  have hu (i : I) (z : C.obj i) (w : B.obj i)
      (hw : g.app i w = z ∧ r.app i w = 0) : sectionAt i z = w :=
    (lift i z).unique (hs i z) hw
  let s : Hom C B :=
    { app := fun i =>
        { toFun := sectionAt i
          map_add' := fun x y => hu i (x + y) _ (by simp [hs])
          map_smul' := fun a x => hu i (a • x) _ (by simp [hs]) }
      comm := by
        intro i j e x
        change sectionAt j (C.res e x) = B.res e (sectionAt i x)
        apply hu
        rw [g.comm, r.comm, (hs i x).1, (hs i x).2, map_zero]
        exact ⟨rfl, rfl⟩ }
  intro P _ p
  exact ⟨compose s p, fun i x => (hs i (p.app i x)).1⟩

end General

local instance (priority := 100) restrictedModule {N : Type} [AddCommGroup N] [Module S N] :
    Module R N := Module.compHom N (algebraMap R S)

local instance restrictedTower {N : Type} [AddCommGroup N] [Module S N] :
    letI : Module R N := restrictedModule
    IsScalarTower R S N :=
  IsScalarTower.of_algebraMap_smul (A := S) (M := N) (fun _ _ => rfl)

def asSemi {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] (f : M →ₗ[R] N) : M →ₛₗ[algebraMap R S] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := (f.map_smul r x).trans (algebraMap_smul S r (f x)).symm

def asRestricted {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] (f : M →ₛₗ[algebraMap R S] N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := (f.map_smulₛₗ r x).trans (algebraMap_smul S r (f x))

theorem extendAway {M N P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup P] [Module S P] [Module R P] [IsScalarTower R S P]
    (r : M →ₗ[R] N) (hr : IsBaseChange S r)
    (f : M →ₛₗ[algebraMap R S] P) :
    ∃! g : N →ₗ[S] P, ∀ x, g (asSemi r x) = f x :=
  ⟨hr.lift (asRestricted f), hr.lift_eq (asRestricted f),
    fun g hg => hr.algHom_ext g _ (fun x => (hg x).trans (hr.lift_eq (asRestricted f) x).symm)⟩

abbrev leftOverlap : Chart.left ≤ Chart.overlap := Or.inr rfl
abbrev rightOverlap : Chart.right ≤ Chart.overlap := Or.inr rfl

abbrev chartObj (L B : ModuleCat.{0} R) (N : ModuleCat.{0} S) :
    (i : Chart) → ModuleCat.{0} (doubled.ring i)
  | .left => L
  | .right => B
  | .overlap => N

abbrev chartMap {L B : ModuleCat.{0} R} {N : ModuleCat.{0} S}
    (l : L →ₛₗ[algebraMap R S] N) (r : B →ₛₗ[algebraMap R S] N)
    {i j : Chart} (h : i ≤ j) : chartObj L B N i →ₛₗ[doubled.res h] chartObj L B N j := by
  cases i <;> cases j
  all_goals first | exact LinearMap.id | exact l | exact r |
    exact False.elim (by simpa [chartLE] using (show chartLE _ _ from h))

abbrev threeCharts (L B : ModuleCat.{0} R) (N : ModuleCat.{0} S)
    [moduleOverR : Module R N] [towerOverR : IsScalarTower R S N]
    (l : L →ₗ[R] N) (r : B →ₗ[R] N) (hl : IsBaseChange S l) (hr : IsBaseChange S r) :
    QCoh doubled where
  obj := chartObj L B N
  res := chartMap (asSemi l) (asSemi r)
  res_id i x := by cases i <;> rfl
  res_comp h g x := by
    rename_i i j k
    cases i <;> cases j <;> cases k <;> first
    | rfl
    | exfalso
      first | exact (show False by simpa [chartLE] using (show chartLE _ _ from h)) |
        exact (show False by simpa [chartLE] using (show chartLE _ _ from g))
  extend h N f := by
    rename_i i j
    cases i <;> cases j
    all_goals first
    | exact extendAway l hl f
    | exact extendAway r hr f
    | refine ⟨f, fun _ => rfl, ?_⟩
      intro g hg
      exact LinearMap.ext hg
    | exact False.elim (by simpa [chartLE] using (show chartLE _ _ from h))

abbrev tripleHom {F G : QCoh doubled}
    (l : F.obj Chart.left →ₗ[R] G.obj Chart.left)
    (r : F.obj Chart.right →ₗ[R] G.obj Chart.right)
    (n : F.obj Chart.overlap →ₗ[S] G.obj Chart.overlap)
    (hl : ∀ x, n (F.res leftOverlap x) = G.res leftOverlap (l x))
    (hr : ∀ x, n (F.res rightOverlap x) = G.res rightOverlap (r x)) : Hom F G where
  app
    | .left => l
    | .right => r
    | .overlap => n
  comm h x := by
    rename_i i j
    cases i <;> cases j
    all_goals first
    | exact hl x
    | exact hr x
    | rw [F.res_id, G.res_id]
    | exact False.elim (by simpa [chartLE] using (show chartLE _ _ from h))

theorem extension_ext {F : QCoh doubled} {i : Chart} (h : i ≤ .overlap)
    {N : ModuleCat.{0} S} (p q : F.obj Chart.overlap →ₗ[S] N)
    (e : ∀ x, p (F.res h x) = q (F.res h x)) : p = q :=
  (F.extend h N (p.comp (F.res h))).unique (fun _ => rfl) (fun x => (e x).symm)

noncomputable def parameterUnit : Sˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := S) t).unit

theorem parameterUnit_val : (parameterUnit : S) = algebraMap R S t :=
  IsUnit.unit_spec _

noncomputable def scaleFirst : (S × S) ≃ₗ[S] (S × S) :=
  (LinearEquiv.smulOfUnit (M := S) parameterUnit).prodCongr (LinearEquiv.refl S S)

def shear : (S × S) ≃ₗ[S] (S × S) where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by ext <;> simp <;> abel
  map_smul' a x := by simp [mul_add]

theorem baseChangeEquiv {M N P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup P] [Module S P] [Module R P] [IsScalarTower R S P]
    (f : M →ₗ[R] N) (hf : IsBaseChange S f) (e : N ≃ₗ[S] P) :
    IsBaseChange S ((e.restrictScalars R).toLinearMap.comp f) :=
  IsBaseChange.of_equiv (hf.equiv.trans e) (fun x => by rw [LinearEquiv.trans_apply, hf.equiv_tmul, one_smul]; rfl)

noncomputable def scaleRes : R × R →ₗ[R] S × S :=
  (scaleFirst.restrictScalars R).toLinearMap.comp
    ((Algebra.linearMap R S).prodMap (Algebra.linearMap R S))

theorem scaleRes_apply (a b : R) :
    scaleRes (a,b) = (algebraMap R S (t * a), algebraMap R S b) := by
  change ((parameterUnit : S) * algebraMap R S a, algebraMap R S b) = _
  rw [parameterUnit_val, map_mul]

set_option maxHeartbeats 1000000 in
theorem scaleRes_baseChange : IsBaseChange S scaleRes := by
  have h : IsBaseChange S (Algebra.linearMap R S) := IsBaseChange.linearMap R S
  exact baseChangeEquiv ((Algebra.linearMap R S).prodMap (Algebra.linearMap R S))
    (IsBaseChange.prodMap (Algebra.linearMap R S) (Algebra.linearMap R S) h h) scaleFirst

/-- The two restriction maps differ by a shear on the overlap. -/
noncomputable abbrev middle : QCoh doubled :=
  threeCharts (ModuleCat.of R (R × R)) (ModuleCat.of R (R × R))
    (ModuleCat.of S (S × S))
    (moduleOverR := inferInstanceAs (Module R (S × S)))
    (towerOverR := inferInstanceAs (IsScalarTower R S (S × S)))
    ((shear.restrictScalars R).toLinearMap.comp scaleRes) scaleRes
    (baseChangeEquiv scaleRes scaleRes_baseChange shear) scaleRes_baseChange

abbrev O : QCoh doubled := unitSheaf doubled

noncomputable abbrev inclusion : Hom O middle :=
  tripleHom
    (LinearMap.id.prod 0)
    (LinearMap.id.prod 0)
    (((parameterUnit : S) • (LinearMap.id : S →ₗ[S] S)).prod 0)
    (fun x => by
      change ((parameterUnit : S) * algebraMap R S x, 0) =
        shear (scaleRes (x, 0))
      rw [parameterUnit_val, scaleRes_apply]
      simp [shear, map_mul])
    (fun x => by
      change ((parameterUnit : S) * algebraMap R S x, 0) = scaleRes (x, 0)
      rw [parameterUnit_val, scaleRes_apply]
      simp [map_mul])

noncomputable abbrev projection : Hom middle O :=
  tripleHom (LinearMap.snd R R R) (LinearMap.snd R R R) (LinearMap.snd S S S)
    (fun x => by
      obtain ⟨a,b⟩ := x
      change (shear (scaleRes (a,b))).2 = algebraMap R S b
      rw [scaleRes_apply] <;> rfl)
    (fun x => by
      obtain ⟨a,b⟩ := x
      change (scaleRes (a,b)).2 = algebraMap R S b
      rw [scaleRes_apply])

theorem pair_exact {R : Type} [CommRing R] (u : Rˣ) :
    let f : R → R × R := fun x => ((u : R) * x, 0)
    Function.Injective f ∧ Function.Exact f Prod.snd ∧ Function.Surjective (Prod.snd : R × R → R) := by
  dsimp
  constructor
  · intro a b h
    exact (Units.mulLeft u).injective (congrArg Prod.fst h)
  constructor
  · rintro ⟨a, b⟩
    constructor
    · intro hb
      change b = 0 at hb
      subst b
      refine ⟨(↑u⁻¹ : R) * a, ?_⟩
      simp [← mul_assoc]
    · rintro ⟨x, hx⟩
      exact (congrArg Prod.snd hx).symm
  · exact fun y => ⟨(0,y), rfl⟩

theorem seq_exact : ShortExact inclusion projection := by
  intro i
  have h := pair_exact (1 : Rˣ)
  simp only [Units.val_one, one_mul] at h
  cases i
  · exact h
  · exact h
  · exact pair_exact parameterUnit

theorem unit_not_flat : ¬ CategoricalFlat O := by
  intro hf
  have hp : FinitelyPresented O := by
    intro i
    change Module.FinitePresentation (doubled.ring i) (doubled.ring i)
    infer_instance
  obtain ⟨q, hq⟩ := hf O middle inclusion projection seq_exact O hp (identity O)
  rcases hab : (q.app Chart.left (1 : R) : R × R) with ⟨a, b⟩
  rcases hcd : (q.app Chart.right (1 : R) : R × R) with ⟨c, d⟩
  have hb : b = 1 := by
    have h := hq Chart.left (1 : R)
    change (q.app Chart.left (1 : R)).2 = 1 at h
    rwa [hab] at h
  have hd : d = 1 := by
    have h := hq Chart.right (1 : R)
    change (q.app Chart.right (1 : R)).2 = 1 at h
    rwa [hcd] at h
  have e₁ := q.comm leftOverlap (1 : R)
  have e₂ := q.comm rightOverlap (1 : R)
  change q.app Chart.overlap (algebraMap R S 1) =
    shear (scaleRes (q.app Chart.left (1 : R))) at e₁
  change q.app Chart.overlap (algebraMap R S 1) =
    scaleRes (q.app Chart.right (1 : R)) at e₂
  rw [hab, hb, scaleRes_apply] at e₁
  rw [hcd, hd, scaleRes_apply] at e₂
  have h := congrArg Prod.fst (e₁.symm.trans e₂)
  change algebraMap R S (t * a) + algebraMap R S 1 = algebraMap R S (t * c) at h
  rw [← map_add] at h
  have hi : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  have hz := congrArg (Polynomial.eval (0 : ℚ)) (hi h)
  simp [t, Polynomial.eval_mul] at hz

theorem localized_id (N : Type) [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower R S N] :
    IsBaseChange S (LinearMap.id : N →ₗ[R] N) := by
  refine IsBaseChange.of_equiv (IsLocalization.moduleLid (Submonoid.powers t) S N) ?_
  intro x
  change (1 : S) • x = x
  exact one_smul S x

abbrev Localized (J : ModuleCat.{0} R) := S ⊗[R] J

noncomputable abbrev eta (J : ModuleCat.{0} R) :
    J →ₗ[R] Localized J := TensorProduct.mk R S J 1

/- The product of the right adjoints to restriction to each affine chart, applied to J. -/
set_option maxHeartbeats 1000000 in
noncomputable abbrev coinduced (J : ModuleCat.{0} R) : QCoh doubled :=
  threeCharts (ModuleCat.of R (J × Localized J)) (ModuleCat.of R (Localized J × J))
    (ModuleCat.of S (Localized J × Localized J))
    (moduleOverR := inferInstanceAs (Module R (Localized J × Localized J)))
    (towerOverR := inferInstanceAs (IsScalarTower R S (Localized J × Localized J)))
    ((eta J).prodMap LinearMap.id) (LinearMap.id.prodMap (eta J))
    (IsBaseChange.prodMap (eta J) LinearMap.id (TensorProduct.isBaseChange R J S) (localized_id _))
    (IsBaseChange.prodMap LinearMap.id (eta J) (localized_id _) (TensorProduct.isBaseChange R J S))

noncomputable def toCoinduced {F : QCoh doubled} (J : ModuleCat.{0} R)
    (l : F.obj Chart.left →ₗ[R] J) (r : F.obj Chart.right →ₗ[R] J) : Hom F (coinduced J) := by
  classical
  let lf := F.extend leftOverlap (ModuleCat.of S (Localized J)) (asSemi ((eta J).comp l))
  let rf := F.extend rightOverlap (ModuleCat.of S (Localized J)) (asSemi ((eta J).comp r))
  let l' := lf.exists.choose
  let r' := rf.exists.choose
  have hL (x : F.obj Chart.left) : l' (F.res leftOverlap x) = eta J (l x) :=
    lf.exists.choose_spec x
  have hR (x : F.obj Chart.right) : r' (F.res rightOverlap x) = eta J (r x) :=
    rf.exists.choose_spec x
  exact tripleHom
    (l.prod ((r'.restrictScalars R).comp (asRestricted (F.res leftOverlap))))
    (((l'.restrictScalars R).comp (asRestricted (F.res rightOverlap))).prod r)
    (l'.prod r')
    (fun x => Prod.ext (hL x) rfl)
    (fun x => Prod.ext rfl (hR x))

theorem coinduced_ext {J : ModuleCat.{0} R} {F : QCoh doubled} (p q : Hom F (coinduced J))
    (hl : ∀ x, (p.app Chart.left x).1 = (q.app Chart.left x).1)
    (hr : ∀ x, (p.app Chart.right x).2 = (q.app Chart.right x).2) : p = q := by
  have hm₁ := extension_ext (F := F) (N := ModuleCat.of S (Localized J)) leftOverlap
    ((LinearMap.fst S (Localized J) (Localized J)).comp (p.app Chart.overlap))
    ((LinearMap.fst S (Localized J) (Localized J)).comp (q.app Chart.overlap))
    (fun x => by
      change (p.app Chart.overlap (F.res leftOverlap x)).1 =
        (q.app Chart.overlap (F.res leftOverlap x)).1
      rw [p.comm, q.comm]
      exact congrArg (eta J) (hl x))
  have hm₂ := extension_ext (F := F) (N := ModuleCat.of S (Localized J)) rightOverlap
    ((LinearMap.snd S (Localized J) (Localized J)).comp (p.app Chart.overlap))
    ((LinearMap.snd S (Localized J) (Localized J)).comp (q.app Chart.overlap))
    (fun x => by
      change (p.app Chart.overlap (F.res rightOverlap x)).2 =
        (q.app Chart.overlap (F.res rightOverlap x)).2
      rw [p.comm, q.comm]
      exact congrArg (eta J) (hr x))
  have hm (x : F.obj Chart.overlap) : p.app Chart.overlap x = q.app Chart.overlap x :=
    Prod.ext (LinearMap.congr_fun hm₁ x) (LinearMap.congr_fun hm₂ x)
  apply hom_ext
  intro i x
  cases i
  · refine Prod.ext (hl x) ?_
    have e := congrArg Prod.snd (hm (F.res leftOverlap x))
    rw [p.comm, q.comm] at e
    exact e
  · refine Prod.ext ?_ (hr x)
    have e := congrArg Prod.fst (hm (F.res rightOverlap x))
    rw [p.comm, q.comm] at e
    exact e
  · exact hm x

theorem coinduced_injective {J : ModuleCat.{0} R} (hJ : CategoryTheory.Injective J) :
    InjectiveSheaf (coinduced J) := by
  intro A B f hf a
  let f₁ : A.obj Chart.left ⟶ B.obj Chart.left := ModuleCat.ofHom (f.app Chart.left)
  let f₂ : A.obj Chart.right ⟶ B.obj Chart.right := ModuleCat.ofHom (f.app Chart.right)
  haveI : Mono f₁ := (ModuleCat.mono_iff_injective f₁).2 (hf Chart.left)
  haveI : Mono f₂ := (ModuleCat.mono_iff_injective f₂).2 (hf Chart.right)
  let a₁ : A.obj Chart.left ⟶ J :=
    ModuleCat.ofHom ((LinearMap.fst R J (Localized J)).comp (a.app Chart.left))
  let a₂ : A.obj Chart.right ⟶ J :=
    ModuleCat.ofHom ((LinearMap.snd R (Localized J) J).comp (a.app Chart.right))
  obtain ⟨b₁, hb₁⟩ := hJ.factors a₁ f₁
  obtain ⟨b₂, hb₂⟩ := hJ.factors a₂ f₂
  let b := toCoinduced J b₁.hom b₂.hom
  refine ⟨b, ?_⟩
  have eq : compose b f = a := coinduced_ext _ _
    (fun x => ConcreteCategory.congr_hom hb₁ x)
    (fun x => ConcreteCategory.congr_hom hb₂ x)
  intro i x
  exact congrArg (fun m : Hom A (coinduced J) => m.app i x) eq

theorem coinduced_cogenerator {J : ModuleCat.{0} R} (hJ : IsCoseparator J) :
    Cogenerator (coinduced J) := by
  intro A B p q h
  have hl : ModuleCat.ofHom (p.app Chart.left) = ModuleCat.ofHom (q.app Chart.left) := by
    refine hJ.def _ _ ?_
    intro l
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg Prod.fst (h (toCoinduced J l.hom 0) Chart.left x)
  have hr : ModuleCat.ofHom (p.app Chart.right) = ModuleCat.ofHom (q.app Chart.right) := by
    refine hJ.def _ _ ?_
    intro r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg Prod.snd (h (toCoinduced J 0 r.hom) Chart.right x)
  have em : p.app Chart.overlap = q.app Chart.overlap :=
    extension_ext (F := A) (N := B.obj Chart.overlap) leftOverlap
      (p.app Chart.overlap) (q.app Chart.overlap) (fun x => by
        rw [p.comm, q.comm]
        exact congrArg (B.res leftOverlap) (ConcreteCategory.congr_hom hl x))
  apply hom_ext
  intro i x
  cases i
  · exact ConcreteCategory.congr_hom hl x
  · exact ConcreteCategory.congr_hom hr x
  · exact LinearMap.congr_fun em x

end

end OMA.P_mo_165722

open OMA.P_mo_165722 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165722.main) := by
  intro claim
  have h : ∃ J : ModuleCat.{0} R, CategoryTheory.Injective J ∧ IsCoseparator J :=
    Abelian.has_injective_coseparator (separator (ModuleCat.{0} R)) (isSeparator_separator _)
  obtain ⟨J, hi, hc⟩ := h
  exact unit_not_flat ((claim Chart doubled (coinduced J) O (coinduced J)
    (coinduced_injective hi) (coinduced_cogenerator hc) (unit_internal _)).2
      (injective_fp (coinduced_injective hi)))
