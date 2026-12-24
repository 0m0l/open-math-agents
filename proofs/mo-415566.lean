import OMAStatements.S_mo_415566
import Mathlib

namespace OMA.X_mo_415566
open OMA.S_mo_415566 CategoryTheory Opposite
open CategoryTheory.Limits hiding pullback

/-! Part A: the translation is an equivalence -/

instance shiftSite_equiv (k : ℤ) : (shiftSite k).IsEquivalence :=
  (OrderIso.equivalence (shiftOrder k)).isEquivalence_functor

instance pullback_equiv (k : ℤ) : (pullback k).IsEquivalence := by
  unfold pullback; infer_instance

lemma move_le {d c : Cell} (h : move 3 d ≤ c) : d ≤ move (-3) c := by
  have := (shiftOrder 3).symm.monotone h
  rwa [show (shiftOrder 3).symm (move 3 d) = d from (shiftOrder 3).symm_apply_apply d] at this

lemma no_common (c d : Cell) (h1 : d ≤ c) (h2 : d ≤ move (-3) c) : False := by
  change incidence d c at h1
  change incidence d (move (-3) c) at h2
  cases c <;> cases d <;> simp only [move, incidence] at h1 h2 <;> omega

/-! Part B: no geometric point is fixed -/

section
variable (P : Presheaves ⥤ Type) [P.IsLeftAdjoint] [PreservesFiniteLimits P]

lemma exists_nonempty : ∃ c : Cell, Nonempty (P.obj (yoneda.obj c)) := by
  by_contra hcon
  have hemp : ∀ c : Cell, IsEmpty (P.obj (yoneda.obj c)) := fun c =>
    not_nonempty_iff.1 (fun h => hcon ⟨c, h⟩)
  let G := P.rightAdjoint
  let adj : P ⊣ G := Adjunction.ofIsLeftAdjoint P
  have hsub : ∀ c : Cell, Subsingleton ((G.obj PEmpty).obj (op c)) := by
    intro c
    have h1 : Subsingleton (P.obj (yoneda.obj c) ⟶ PEmpty) :=
      ⟨fun f g => ConcreteCategory.hom_ext _ _ (fun x => (f x).elim)⟩
    have h2 : Subsingleton (yoneda.obj c ⟶ G.obj PEmpty) :=
      (adj.homEquiv (yoneda.obj c) PEmpty).symm.subsingleton
    exact (yonedaEquiv (F := G.obj PEmpty) (X := c)).symm.subsingleton
  have s : ∀ c : Cell, (G.obj PEmpty).obj (op c) := fun c =>
    yonedaEquiv (adj.homEquiv (yoneda.obj c) PEmpty
      (TypeCat.ofHom (fun x => (hemp c).elim x)))
  let τ : (⊤_ Presheaves) ⟶ G.obj PEmpty :=
    { app := fun x => TypeCat.ofHom (fun _ => s x.unop)
      naturality := by
        intro x y u
        apply ConcreteCategory.hom_ext
        intro w
        exact @Subsingleton.elim _ (hsub y.unop) _ _ }
  have f : P.obj (⊤_ Presheaves) ⟶ PEmpty := (adj.homEquiv _ _).symm τ
  exact (f ((PreservesTerminal.iso P).inv (Types.terminalIso.inv PUnit.unit))).elim

lemma no_fixed : IsEmpty (P ≅ pullback 3 ⋙ P) := by
  constructor
  intro e
  obtain ⟨c, ⟨x⟩⟩ := exists_nonempty P
  let α : (pullback 3).obj (yoneda.obj c) ⟶ yoneda.obj (move (-3) c) :=
    { app := fun d => TypeCat.ofHom (X := (move 3 d.unop ⟶ c)) (Y := (d.unop ⟶ move (-3) c))
        (fun f => homOfLE (move_le (leOfHom f)))
      naturality := by
        intro d d' u
        apply ConcreteCategory.hom_ext
        intro f
        exact @Subsingleton.elim (d'.unop ⟶ move (-3) c) _ _ _ }
  let x' : P.obj (yoneda.obj (move (-3) c)) := P.map α (e.hom.app _ x)
  let Z : Presheaves := (Functor.const _).obj PEmpty
  have hno : ∀ (d : Cellᵒᵖ) (w : (yoneda.obj c ⨯ yoneda.obj (move (-3) c)).obj d), False := by
    intro d w
    have f1 : d.unop ⟶ c :=
      (prod.fst : yoneda.obj c ⨯ yoneda.obj (move (-3) c) ⟶ yoneda.obj c).app d w
    have f2 : d.unop ⟶ move (-3) c :=
      (prod.snd : yoneda.obj c ⨯ yoneda.obj (move (-3) c) ⟶ yoneda.obj (move (-3) c)).app d w
    exact no_common c d.unop (leOfHom f1) (leOfHom f2)
  let β : (yoneda.obj c ⨯ yoneda.obj (move (-3) c)) ⟶ Z :=
    { app := fun d => TypeCat.ofHom (Y := PEmpty) (fun w => (hno d w).elim)
      naturality := by
        intro d d' u
        apply ConcreteCategory.hom_ext
        intro w
        exact (hno d w).elim }
  let G := P.rightAdjoint
  let adj : P ⊣ G := Adjunction.ofIsLeftAdjoint P
  let γ : Z ⟶ G.obj PEmpty :=
    { app := fun d => TypeCat.ofHom (X := PEmpty) (fun w => w.elim)
      naturality := by
        intro d d' u
        apply ConcreteCategory.hom_ext
        intro w
        exact PEmpty.elim (show PEmpty from w) }
  have f : P.obj Z ⟶ PEmpty := (adj.homEquiv _ _).symm γ
  let pr : P.obj (yoneda.obj c ⨯ yoneda.obj (move (-3) c)) :=
    (PreservesLimitPair.iso P _ _).inv ((Types.binaryProductIso _ _).inv (x, x'))
  exact (f (P.map β pr)).elim

end

end OMA.X_mo_415566

namespace OMA.X_mo_415566
open OMA.S_mo_415566 CategoryTheory Opposite
open CategoryTheory.Limits hiding pullback

/-! Part C: global sections and endomorphisms of the unit -/

lemma evalOne_bijective (F : QPresheaves) : Function.Bijective (evalOne F) := by
  constructor
  · intro f g h
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact congrFun (congrArg Subtype.val h) x
  · intro s
    refine ⟨{ app := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (F.obj x) (s.1 x))
              naturality := ?_ }, ?_⟩
    · intro x y u
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      have := s.2 u
      simpa using this.symm
    · apply Subtype.ext
      funext x
      simp [evalOne]

lemma unit_const (f : rationalUnit ⟶ rationalUnit) {c c' : Cell} (h : c' ≤ c) :
    f.app (op c') (1 : ℚ) = f.app (op c) (1 : ℚ) :=
  ((evalOne rationalUnit f).2 (homOfLE h).op).symm

lemma unit_const' (f : rationalUnit ⟶ rationalUnit) (x : Cellᵒᵖ) :
    f.app x (1 : ℚ) = f.app (op (Cell.vertex 0)) (1 : ℚ) := by
  have hv : ∀ i : ℤ, f.app (op (Cell.vertex i)) (1 : ℚ) = f.app (op (Cell.edge i)) (1 : ℚ) :=
    fun i => unit_const f (show incidence (Cell.vertex i) (Cell.edge i) from Or.inl rfl)
  have hv' : ∀ i : ℤ, f.app (op (Cell.vertex (i + 1))) (1 : ℚ) =
      f.app (op (Cell.edge i)) (1 : ℚ) :=
    fun i => unit_const f (show incidence (Cell.vertex (i + 1)) (Cell.edge i) from Or.inr rfl)
  have hstep : ∀ i : ℤ, f.app (op (Cell.vertex (i + 1))) (1 : ℚ) =
      f.app (op (Cell.vertex i)) (1 : ℚ) := fun i => (hv' i).trans (hv i).symm
  have hall : ∀ i : ℤ, f.app (op (Cell.vertex i)) (1 : ℚ) =
      f.app (op (Cell.vertex 0)) (1 : ℚ) := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih =>
      have := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  obtain ⟨c⟩ := x
  cases c with
  | vertex i => exact hall i
  | edge i => exact (hv i).symm.trans (hall i)

lemma scalarMap_app (a : ℚ) (x : Cellᵒᵖ) : (scalarMap a).app x (1 : ℚ) = a := by
  simp [scalarMap]

lemma unit_hom_ext {f g : rationalUnit ⟶ rationalUnit}
    (h : f.app (op (Cell.vertex 0)) (1 : ℚ) = g.app (op (Cell.vertex 0)) (1 : ℚ)) : f = g := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact (unit_const' f x).trans (h.trans (unit_const' g x).symm)

lemma trace_part : ∃ e : ℚ ≃ₗ[ℚ] (rationalUnit ⟶ rationalUnit),
      (∀ a : ℚ, e a = scalarMap a) ∧
      ∃ t : ℚ →ₗ[ℚ] ℚ,
        (∀ a : ℚ, t a = e.symm ((shiftRational 3).map (e a))) ∧
        t = LinearMap.id ∧ LinearMap.trace ℚ ℚ t = 1 := by
  let φ : ℚ →ₗ[ℚ] (rationalUnit ⟶ rationalUnit) :=
    { toFun := scalarMap
      map_add' := fun a b => by
        apply unit_hom_ext
        have h : ((scalarMap a + scalarMap b : rationalUnit ⟶ rationalUnit).app
            (op (Cell.vertex 0))) (1 : ℚ) = (scalarMap a).app (op (Cell.vertex 0)) (1 : ℚ) +
            (scalarMap b).app (op (Cell.vertex 0)) (1 : ℚ) := rfl
        rw [h, scalarMap_app, scalarMap_app, scalarMap_app]
      map_smul' := fun r a => by
        apply unit_hom_ext
        have h : ((r • scalarMap a : rationalUnit ⟶ rationalUnit).app
            (op (Cell.vertex 0))) (1 : ℚ) = r • (scalarMap a).app (op (Cell.vertex 0)) (1 : ℚ) :=
          rfl
        change (scalarMap (r • a)).app (op (Cell.vertex 0)) (1 : ℚ) =
          ((r • scalarMap a : rationalUnit ⟶ rationalUnit).app (op (Cell.vertex 0))) (1 : ℚ)
        rw [h, scalarMap_app, scalarMap_app] }
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b h
      have := congrArg (fun f : rationalUnit ⟶ rationalUnit =>
        f.app (op (Cell.vertex 0)) (1 : ℚ)) h
      exact (scalarMap_app a _).symm.trans (this.trans (scalarMap_app b _))
    · intro f
      refine ⟨f.app (op (Cell.vertex 0)) (1 : ℚ), ?_⟩
      apply unit_hom_ext
      exact scalarMap_app _ _
  refine ⟨LinearEquiv.ofBijective φ hφ, fun a => rfl, LinearMap.id, fun a => ?_, rfl, ?_⟩
  · have h : (shiftRational 3).map (LinearEquiv.ofBijective φ hφ a) =
        LinearEquiv.ofBijective φ hφ a := rfl
    rw [h, LinearEquiv.symm_apply_apply]; rfl
  · simp

end OMA.X_mo_415566

namespace OMA.X_mo_415566
open OMA.S_mo_415566 CategoryTheory Opposite
open CategoryTheory.Limits hiding pullback

/-! Part D: cofree presheaves, injectives, and the vanishing of Ext -/

def down {c : Cellᵒᵖ} {t : Cell} (h : t ≤ c.unop) : c ⟶ op t := (homOfLE h).op

lemma down_comp {c c' : Cellᵒᵖ} (u : c ⟶ c') {t : Cell} (h : t ≤ c'.unop) :
    u ≫ down h = down (h.trans (leOfHom u.unop)) :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The cofree presheaf on a family of rational vector spaces. -/
def cofree (M : Cell → ModuleCat.{0} ℚ) : QPresheaves where
  obj c := ModuleCat.of ℚ (∀ t : {t : Cell // t ≤ c.unop}, M t.1)
  map {c c'} u := ModuleCat.ofHom
    (LinearMap.pi (fun t : {t : Cell // t ≤ c'.unop} =>
      (LinearMap.proj (⟨t.1, t.2.trans (leOfHom u.unop)⟩ : {t : Cell // t ≤ c.unop}) :
        (∀ s : {t : Cell // t ≤ c.unop}, M s.1) →ₗ[ℚ] M t.1)))
  map_id c := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  map_comp u v := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

lemma cofree_map_apply (M : Cell → ModuleCat.{0} ℚ) {c c' : Cellᵒᵖ} (u : c ⟶ c')
    (x : (cofree M).obj c) (t : {t : Cell // t ≤ c'.unop}) :
    ((cofree M).map u x) t = x ⟨t.1, t.2.trans (leOfHom u.unop)⟩ := rfl

/-- The map into a cofree presheaf determined by a family of linear maps. -/
def toCofree (M : Cell → ModuleCat.{0} ℚ) (X : QPresheaves)
    (l : ∀ t : Cell, X.obj (op t) →ₗ[ℚ] M t) : X ⟶ cofree M where
  app c := ModuleCat.ofHom (LinearMap.pi (fun t : {t : Cell // t ≤ c.unop} =>
    (l t.1).comp (X.map (down t.2)).hom))
  naturality c c' u := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext t
    show l t.1 (X.map (down t.2) (X.map u x)) =
      l t.1 (X.map (down (t.2.trans (leOfHom u.unop))) x)
    rw [← down_comp u t.2, X.map_comp]; rfl

lemma toCofree_apply (M : Cell → ModuleCat.{0} ℚ) (X : QPresheaves)
    (l : ∀ t : Cell, X.obj (op t) →ₗ[ℚ] M t) (c : Cellᵒᵖ) (x : X.obj c)
    (t : {t : Cell // t ≤ c.unop}) :
    ((toCofree M X l).app c x) t = l t.1 (X.map (down t.2) x) := rfl

/-- The components of a map into a cofree presheaf. -/
def comps (M : Cell → ModuleCat.{0} ℚ) {X : QPresheaves} (η : X ⟶ cofree M) (t : Cell) :
    X.obj (op t) →ₗ[ℚ] M t :=
  (LinearMap.proj (⟨t, le_refl t⟩ : {s : Cell // s ≤ t}) :
    (∀ s : {s : Cell // s ≤ t}, M s.1) →ₗ[ℚ] M t).comp (η.app (op t)).hom

lemma comps_apply (M : Cell → ModuleCat.{0} ℚ) {X : QPresheaves} (η : X ⟶ cofree M) (t : Cell)
    (x : X.obj (op t)) : comps M η t x = (η.app (op t) x) ⟨t, le_refl t⟩ := rfl

lemma eq_toCofree (M : Cell → ModuleCat.{0} ℚ) {X : QPresheaves} (η : X ⟶ cofree M) :
    η = toCofree M X (comps M η) := by
  apply NatTrans.ext; funext c
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext t
  have h := congrArg (fun m : X.obj c ⟶ (cofree M).obj (op t.1) =>
    (m.hom x) ⟨t.1, le_refl _⟩) (η.naturality (down t.2))
  exact h.symm

lemma cofree_hom_ext (M : Cell → ModuleCat.{0} ℚ) {X : QPresheaves} {η η' : X ⟶ cofree M}
    (h : ∀ (t : Cell) (x : X.obj (op t)),
      (η.app (op t) x) ⟨t, le_refl t⟩ = (η'.app (op t) x) ⟨t, le_refl t⟩) : η = η' := by
  rw [eq_toCofree M η, eq_toCofree M η']
  congr 1
  funext t
  apply LinearMap.ext
  intro x
  exact h t x

instance cofree_injective (M : Cell → ModuleCat.{0} ℚ) : Injective (cofree M) where
  factors {X Y} g f _ := by
    have hinj : ∀ t : Cell, Function.Injective (f.app (op t)).hom := fun t =>
      (ModuleCat.mono_iff_injective _).1 inferInstance
    choose r hr using fun t => LinearMap.exists_leftInverse_of_injective (f.app (op t)).hom
      (LinearMap.ker_eq_bot.2 (hinj t))
    refine ⟨toCofree M Y (fun t => (comps M g t).comp (r t)), ?_⟩
    apply cofree_hom_ext
    intro t x
    show comps M g t (r t (Y.map (down (le_refl t)) (f.app (op t) x))) = _
    have h1 : Y.map (down (le_refl t)) (f.app (op t) x) = f.app (op t) x := by
      have : down (c := op t) (le_refl t) = 𝟙 (op t) := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      rw [this, Y.map_id]; rfl
    have h2 : r t (f.app (op t) x) = x := LinearMap.congr_fun (hr t) x
    rw [h1, h2]; rfl

lemma enoughInj : EnoughInjectives QPresheaves where
  presentation X := by
    let M : Cell → ModuleCat.{0} ℚ := fun t => X.obj (op t)
    let emb : X ⟶ cofree M := toCofree M X (fun t => LinearMap.id)
    have hm : Mono emb := by
      have : ∀ c, Mono (emb.app c) := by
        intro c
        rw [ModuleCat.mono_iff_injective]
        intro x y hxy
        have h := congrFun hxy ⟨c.unop, le_refl _⟩
        have hd : down (c := c) (le_refl c.unop) = 𝟙 c :=
          Quiver.Hom.unop_inj (Subsingleton.elim _ _)
        have hx : ∀ z : X.obj c, (emb.app c z) ⟨c.unop, le_refl _⟩ = z := by
          intro z
          show X.map (down (c := c) (le_refl c.unop)) z = z
          rw [hd, X.map_id]; rfl
        rw [hx, hx] at h
        exact h
      exact NatTrans.mono_of_mono_app emb
    exact ⟨⟨cofree M, inferInstance, emb, hm⟩⟩

lemma hasExt : HasExt.{0} QPresheaves := by
  have := enoughInj
  exact hasExt_of_enoughInjectives.{0} QPresheaves

/-! The resolution `0 → ℚ → I0 → I1 → 0` -/

def M0 : Cell → ModuleCat.{0} ℚ
  | .vertex _ => ModuleCat.of ℚ ℚ
  | .edge _ => ModuleCat.of ℚ PUnit

def M1 : Cell → ModuleCat.{0} ℚ
  | .vertex _ => ModuleCat.of ℚ PUnit
  | .edge _ => ModuleCat.of ℚ ℚ

def l0 : ∀ t : Cell, rationalUnit.obj (op t) →ₗ[ℚ] M0 t
  | .vertex _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  | .edge _ => (0 : ℚ →ₗ[ℚ] PUnit)

lemma vle (i : ℤ) : Cell.vertex i ≤ Cell.edge i := show incidence _ _ from Or.inl rfl
lemma vle' (i : ℤ) : Cell.vertex (i + 1) ≤ Cell.edge i := show incidence _ _ from Or.inr rfl

def q0 {i : ℤ} (y : M0 (Cell.vertex i)) : ℚ := y
def q1 {i : ℤ} (y : M1 (Cell.edge i)) : ℚ := y

def projQ (i j : ℤ) (h : Cell.vertex j ≤ Cell.edge i) :
    (∀ s : {s : Cell // s ≤ Cell.edge i}, M0 s.1) →ₗ[ℚ] ℚ :=
  LinearMap.proj (⟨Cell.vertex j, h⟩ : {s : Cell // s ≤ Cell.edge i})

def l1edge (i : ℤ) : (cofree M0).obj (op (Cell.edge i)) →ₗ[ℚ] M1 (Cell.edge i) :=
  @id ((∀ s : {s : Cell // s ≤ Cell.edge i}, M0 s.1) →ₗ[ℚ] ℚ)
    (projQ i i (vle i) - projQ i (i + 1) (vle' i))

def l1 : ∀ t : Cell, (cofree M0).obj (op t) →ₗ[ℚ] M1 t
  | .vertex _ => (0 : _ →ₗ[ℚ] PUnit)
  | .edge i => l1edge i

def iota : rationalUnit ⟶ cofree M0 := toCofree M0 rationalUnit l0

def dd : cofree M0 ⟶ cofree M1 := toCofree M1 (cofree M0) l1

lemma iota_apply (c : Cellᵒᵖ) (a : ℚ) (t : {t : Cell // t ≤ c.unop}) :
    (iota.app c a) t = l0 t.1 a := rfl

lemma dd_apply_edge (c : Cellᵒᵖ) (x : (cofree M0).obj c) (i : ℤ) (h : Cell.edge i ≤ c.unop) :
    q1 ((dd.app c x) ⟨Cell.edge i, h⟩) =
      q0 (x ⟨Cell.vertex i, (vle i).trans h⟩) - q0 (x ⟨Cell.vertex (i + 1), (vle' i).trans h⟩) :=
  rfl

lemma iota_dd : iota ≫ dd = 0 := by
  apply NatTrans.ext; funext c
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  show dd.app c (iota.app c x) = 0
  funext ⟨t, ht⟩
  cases t with
  | vertex j => exact Subsingleton.elim (α := PUnit) _ _
  | edge j =>
    show q1 ((dd.app c (iota.app c x)) ⟨Cell.edge j, ht⟩) = 0
    rw [dd_apply_edge]
    exact sub_self _

def SC : ShortComplex QPresheaves := ShortComplex.mk iota dd iota_dd

lemma exact_of_eval (S : ShortComplex QPresheaves)
    (h : ∀ c : Cellᵒᵖ, (S.map ((evaluation Cellᵒᵖ (ModuleCat.{0} ℚ)).obj c)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply Functor.isZero
  intro c
  exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (h c))
    (S.mapHomologyIso ((evaluation Cellᵒᵖ (ModuleCat.{0} ℚ)).obj c)).symm

lemma iota_mono : Mono iota := by
  have : ∀ c, Mono (iota.app c) := by
    intro c
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    obtain ⟨c⟩ := c
    cases c with
    | vertex i => exact congrFun hab ⟨Cell.vertex i, le_refl _⟩
    | edge i => exact congrFun hab ⟨Cell.vertex i, vle i⟩
  exact NatTrans.mono_of_mono_app iota

def bump (a : ℚ) (i : ℤ) : ∀ t : Cell, M0 t
  | .vertex j => @id ℚ (if j = i then a else 0)
  | .edge _ => PUnit.unit

lemma dd_epi : Epi dd := by
  have : ∀ c, Epi (dd.app c) := by
    intro c
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨c⟩ := c
    cases c with
    | vertex i =>
      refine ⟨0, ?_⟩
      funext ⟨t, ht⟩
      cases t with
      | vertex j => exact Subsingleton.elim (α := PUnit) _ _
      | edge j => exact (ht : False).elim
    | edge i =>
      refine ⟨fun t => bump (q1 (y ⟨Cell.edge i, le_refl _⟩)) i t.1, ?_⟩
      funext ⟨t, ht⟩
      cases t with
      | vertex j => exact Subsingleton.elim (α := PUnit) _ _
      | edge j =>
        have hj : j = i := ht
        subst hj
        show q1 ((dd.app (op (Cell.edge j)) _) ⟨Cell.edge j, ht⟩) = q1 (y ⟨Cell.edge j, ht⟩)
        refine (dd_apply_edge _ _ _ _).trans ?_
        show ((if j = j then q1 (y ⟨Cell.edge j, le_refl _⟩) else 0 : ℚ)) -
          (if j + 1 = j then q1 (y ⟨Cell.edge j, le_refl _⟩) else 0 : ℚ) = _
        rw [if_pos rfl, if_neg (by omega), sub_zero]
  exact NatTrans.epi_of_epi_app dd

lemma SC_exact : SC.Exact := by
  apply exact_of_eval
  intro c
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (dd.app c) x = 0 at hx
  change ∃ a : ℚ, iota.app c a = x
  obtain ⟨c⟩ := c
  cases c with
  | vertex i =>
    refine ⟨q0 (x ⟨Cell.vertex i, le_refl _⟩), ?_⟩
    funext ⟨t, ht⟩
    cases t with
    | vertex j =>
      have hj : j = i := ht
      subst hj
      rfl
    | edge j => exact (ht : False).elim
  | edge i =>
    refine ⟨q0 (x ⟨Cell.vertex i, vle i⟩), ?_⟩
    have h0 := congrFun hx ⟨Cell.edge i, le_refl _⟩
    have h1 : q0 (x ⟨Cell.vertex i, vle i⟩) - q0 (x ⟨Cell.vertex (i + 1), vle' i⟩) = 0 := h0
    funext ⟨t, ht⟩
    cases t with
    | vertex j =>
      have hj : j = i ∨ j = i + 1 := ht
      rcases hj with hj | hj
      · subst hj; rfl
      · subst hj
        show q0 (x ⟨Cell.vertex i, vle i⟩) = q0 (x ⟨Cell.vertex (i + 1), ht⟩)
        linarith
    | edge j => exact Subsingleton.elim (α := PUnit) _ _

lemma SC_shortExact : SC.ShortExact :=
  have := iota_mono
  have := dd_epi
  ShortComplex.ShortExact.mk' SC_exact (show Mono iota from iota_mono) (show Epi dd from dd_epi)

lemma antiderivative (b : ℤ → ℚ) : ∃ m : ℤ → ℚ, ∀ i, m i - m (i + 1) = b i := by
  refine ⟨fun i => (∑ j ∈ Finset.Ico i 0, b j) - (∑ j ∈ Finset.Ico 0 i, b j), fun i => ?_⟩
  rcases le_or_gt 0 i with hi | hi
  · have e1 : Finset.Ico i 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have e2 : Finset.Ico (i + 1) 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico 0 (i + 1) = insert i (Finset.Ico 0 i) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    simp only [e1, e2, e3, Finset.sum_empty]
    rw [Finset.sum_insert (by simp)]
    ring
  · have e1 : Finset.Ico 0 i = ∅ := Finset.Ico_eq_empty (by omega)
    have e2 : Finset.Ico 0 (i + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have e3 : Finset.Ico i 0 = insert i (Finset.Ico (i + 1) 0) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    simp only [e1, e2, e3, Finset.sum_empty]
    rw [Finset.sum_insert (by simp)]
    ring

def lm (m : ℤ → ℚ) : ∀ t : Cell, rationalUnit.obj (op t) →ₗ[ℚ] M0 t
  | .vertex i => (m i • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
  | .edge _ => (0 : ℚ →ₗ[ℚ] PUnit)

lemma sections_surj (φ : rationalUnit ⟶ cofree M1) :
    ∃ ψ : rationalUnit ⟶ cofree M0, ψ ≫ dd = φ := by
  obtain ⟨m, hm⟩ := antiderivative
    (fun i => q1 ((φ.app (op (Cell.edge i)) (1 : ℚ)) ⟨Cell.edge i, le_refl _⟩))
  refine ⟨toCofree M0 rationalUnit (lm m), ?_⟩
  apply cofree_hom_ext
  intro t
  cases t with
  | vertex i => intro x; exact Subsingleton.elim (α := PUnit) _ _
  | edge i =>
    change ∀ x : ℚ, _
    intro x
    have hx : φ.app (op (Cell.edge i)) x = x • φ.app (op (Cell.edge i)) (1 : ℚ) := by
      have := map_smul (φ.app (op (Cell.edge i))).hom x (1 : ℚ)
      rw [smul_eq_mul, mul_one] at this; exact this
    rw [hx]
    show q1 ((dd.app (op (Cell.edge i)) ((toCofree M0 rationalUnit (lm m)).app
        (op (Cell.edge i)) x)) ⟨Cell.edge i, le_refl _⟩) =
      x * q1 ((φ.app (op (Cell.edge i)) (1 : ℚ)) ⟨Cell.edge i, le_refl _⟩)
    rw [dd_apply_edge, ← hm i]
    show m i * x - m (i + 1) * x = _
    ring

lemma ext_vanish [HasExt.{0} QPresheaves] (n : ℕ) :
    Subsingleton (Abelian.Ext.{0} rationalUnit rationalUnit (n + 1)) := by
  have hS := SC_shortExact
  have inj0 : Injective SC.X₂ := cofree_injective M0
  have inj1 : Injective SC.X₃ := cofree_injective M1
  have key : ∀ x : Abelian.Ext.{0} rationalUnit rationalUnit (n + 1), x = 0 := by
    intro x
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ rationalUnit hS
      (n₁ := n + 1) x (Abelian.Ext.eq_zero_of_injective _) (n₀ := n) rfl
    cases n with
    | zero =>
      obtain ⟨φ, hφ⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₃
      obtain ⟨ψ, hψ⟩ := sections_surj φ
      have h1 : Abelian.Ext.mk₀ φ =
          (Abelian.Ext.mk₀ (show rationalUnit ⟶ SC.X₂ from ψ)).comp
            (Abelian.Ext.mk₀ SC.g) (add_zero 0) := by
        rw [Abelian.Ext.mk₀_comp_mk₀]; congr 1; exact hψ.symm
      rw [← hx₃, ← hφ, h1, Abelian.Ext.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (by rfl),
        hS.comp_extClass, Abelian.Ext.comp_zero]
      rfl
    | succ n =>
      have h0 : x₃ = 0 := Abelian.Ext.eq_zero_of_injective x₃
      rw [← hx₃, h0, Abelian.Ext.zero_comp]
      rfl
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end OMA.X_mo_415566

open OMA.S_mo_415566 OMA.X_mo_415566 CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_415566.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, rfl, ?_, ?_, evalOne_bijective, ?_,
    trace_part, ⟨hasExt, fun n => ?_⟩⟩
  · exact ⟨(evaluation Cellᵒᵖ Type).obj (op (Cell.vertex 0)), inferInstance, inferInstance⟩
  · intro P h1 h2
    exact no_fixed P
  · intro F G m f x
    rfl
  · exact @ext_vanish hasExt n
