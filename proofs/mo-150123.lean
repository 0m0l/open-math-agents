import OMAStatements.S_mo_150123

open CategoryTheory CategoryTheory.Limits Opposite Topology Set Metric
open scoped Manifold ContDiff

namespace OMA.P_mo_150123

open OMA.S_mo_150123

def constantTheory {C : Type*} [Category C] (D : Geometry C) (P : ObjectProperty C) :
    AbsoluteTheory D P where
  H _ := (Functor.const _).obj (AddCommGrpCat.of ℤ)
  homotopy := by intros; rfl
  boundary _ _ _ := 0
  naturality _ _ _ _ := by simp
  exact_pair _ _ _ := by
    change ∀ p : ℤ × ℤ, p.1 - p.2 = 0 ↔ ∃ x : ℤ, (x, x) = p
    rintro ⟨a, b⟩
    constructor
    · intro h
      exact ⟨a, Prod.ext rfl (sub_eq_zero.mp h)⟩
    · rintro ⟨x, h⟩
      exact sub_eq_zero.mpr ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
  exact_intersection _ _ _ := by
    intro y
    change (0 : ℤ) = 0 ↔ ∃ p : ℤ × ℤ, p.1 - p.2 = y
    exact ⟨fun _ => ⟨(y, 0), sub_zero y⟩, fun _ => rfl⟩
  exact_union _ _ _ := by
    intro x
    change (x, x) = ((0, 0) : ℤ × ℤ) ↔ ∃ _ : ℤ, 0 = x
    constructor
    · intro h
      exact ⟨0, (congrArg Prod.fst h).symm⟩
    · rintro ⟨_, rfl⟩
      rfl

lemma obstruction {C : Type*} [Category C] (D : Geometry C)
    {P Q : ObjectProperty C} (h : P ≤ Q) (X : Bool → P.FullSubcategory)
    (Y : P.FullSubcategory) (j : ∀ b, X b ⟶ Y)
    (hj : Nonempty (IsColimit (Cofan.mk ((P.ι ⋙ D.space).obj Y)
      (fun b => (P.ι ⋙ D.space).map (j b))))) :
    ¬ ExtensionProperty D h := by
  intro ext
  obtain ⟨E, hadd, ⟨e⟩, _⟩ := ext (constantTheory D P)
  let I := includeFull h
  let a := (e.iso 0).hom
  let v : Bool → ℤ := fun b => if b then 1 else 0
  let y : ∀ b, (E.H 0).obj (op (I.obj (X b))) := fun b => a.app (op (X b)) (v b)
  have hcol : Nonempty (IsColimit (Cofan.mk ((Q.ι ⋙ D.space).obj (I.obj Y))
      (fun b => (Q.ι ⋙ D.space).map (I.map (j b))))) := hj
  obtain ⟨z, hz⟩ := (hadd Bool (fun b => I.obj (X b)) (I.obj Y) (fun b => I.map (j b))
    hcol 0).2 y
  let x : ℤ := (e.iso 0).inv.app (op Y) z
  have hx : a.app (op Y) x = z := Iso.inv_hom_id_apply ((e.iso 0).app (op Y)) z
  have hv (b : Bool) : x = v b := by
    apply (ConcreteCategory.bijective_of_isIso (a.app (op (X b)))).1
    have hnat := a.naturality (j b).op
    have hnat' := ConcreteCategory.congr_hom hnat
      (show ((constantTheory D P).H 0).obj (op Y) from x)
    change a.app (op (X b)) x =
      (E.H 0).map (I.map (j b)).op (a.app (op Y) x) at hnat'
    rw [hnat', hx]
    exact congrFun hz b
  have h01 : (0 : ℤ) = 1 := (hv false).symm.trans (hv true)
  exact zero_ne_one h01

lemma smallOfDiscrete (X : TopCat.{0}) [DiscreteTopology X] [Countable X] :
    smallCW X := by
  let c := CWComplex.OfDiscreteClosed (D := (univ : Set X)) IsDiscrete.univ isClosed_univ
  refine ⟨inferInstance, c, ?_, ⟨1, ?_⟩⟩
  · letI (n : ℕ) : Countable (c.cell n) := by
      cases n with
      | zero => exact inferInstanceAs (Countable (univ : Set X))
      | succ n => exact inferInstanceAs (Countable PEmpty)
    infer_instance
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact inferInstanceAs (IsEmpty PEmpty)

abbrev pointFamily (_ : Bool) : TopCat.{0} := TopCat.discrete.obj PUnit

abbrev pointPair : TopCat.{0} := TopCat.of (Σ b, pointFamily b)

local instance (b : Bool) : Countable (pointFamily b) := inferInstanceAs (Countable PUnit)

local instance : Countable pointPair := inferInstanceAs (Countable (Σ b, pointFamily b))

lemma ordinaryFails : ¬ ExtensionProperty ordinary smallCW_le_cw := by
  let X : Bool → smallCW.FullSubcategory := fun b => ⟨pointFamily b, smallOfDiscrete (pointFamily b)⟩
  let Y : smallCW.FullSubcategory :=
    ⟨pointPair, smallOfDiscrete pointPair⟩
  let j : ∀ b, X b ⟶ Y := fun b => ⟨TopCat.sigmaι pointFamily b⟩
  exact obstruction ordinary smallCW_le_cw X Y j ⟨TopCat.sigmaCofanIsColimit pointFamily⟩

def trivialDiscreteCells (X : Type) : ℕ → Type
  | 0 => X
  | _ + 1 => PEmpty

def trivialDiscreteChar {G : Type} [Group G] (X : Type) :
    ∀ n, trivialDiscreteCells X n → (G ⧸ (⊤ : Subgroup G)) × (Fin n → ℝ) → X
  | 0, x, _ => x
  | _ + 1, x, _ => x.elim

noncomputable def trivialDiscreteCW {G : Type} [Group G] [TopologicalSpace G]
    (X : TopCat.{0}) [DiscreteTopology X] :
    EquivariantCW (Action.trivial G X) where
  cell := trivialDiscreteCells X
  stab _ _ := ⊤
  stab_closed _ _ := by simp
  char := trivialDiscreteChar X
  equivariant n i _ _ _ _ := by
    cases n with
    | zero => rfl
    | succ n => exact i.elim
  continuousOn_char n i := by
    cases n with
    | zero => exact continuousOn_const
    | succ n => exact i.elim
  embedding_char n i := by
    cases n with
    | zero =>
        letI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
        exact IsEmbedding.of_subsingleton _
    | succ n => exact i.elim
  disjoint_cells := by
    rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hij
    cases n with
    | succ n => exact i.elim
    | zero =>
      cases m with
      | succ m => exact j.elim
      | zero =>
        have hne : (i : X) ≠ j := fun h => hij (congrArg (Sigma.mk 0) h)
        apply Disjoint.mono _ _ (Set.disjoint_singleton.mpr hne)
        · rintro x ⟨_, _, rfl⟩
          rfl
        · rintro x ⟨_, _, rfl⟩
          rfl
  boundary n i := by
    cases n with
    | zero =>
        rintro y ⟨p, hp, _⟩
        have hempty : sphere (0 : Fin 0 → ℝ) 1 = ∅ :=
          sphere_eq_empty_of_subsingleton one_ne_zero
        have hm : p.2 ∈ sphere (0 : Fin 0 → ℝ) 1 := hp.2
        rw [hempty] at hm
        exact hm.elim
    | succ n => exact i.elim
  covers := by
    apply Set.eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨x, ?_⟩⟩
    exact ⟨(QuotientGroup.mk (1 : G), 0), ⟨mem_univ _, by simp⟩, rfl⟩
  weak_topology S _ := by
    change IsClosed (S : Set X)
    exact @isClosed_discrete X _ ‹DiscreteTopology X› S

lemma smallTrivialOfDiscrete {G : Type} [Group G] [TopologicalSpace G]
    (X : TopCat.{0}) [DiscreteTopology X] [Countable X] :
    smallGCW (Action.trivial G X) := by
  refine ⟨inferInstanceAs (T2Space X), ?_, trivialDiscreteCW X, ?_, ⟨1, ?_⟩⟩
  · exact continuous_snd
  · letI (n : ℕ) : Countable (trivialDiscreteCells X n) := by
      cases n with
      | zero => exact inferInstanceAs (Countable X)
      | succ n => exact inferInstanceAs (Countable PEmpty)
    exact inferInstanceAs (Countable (Σ n, trivialDiscreteCells X n))
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact inferInstanceAs (IsEmpty PEmpty)

lemma equivariantFails {G : Type} [Group G] [TopologicalSpace G] :
    ¬ ExtensionProperty (equivariant (G := G)) smallGCW_le_gcw := by
  let X : Bool → (smallGCW (G := G)).FullSubcategory :=
    fun b => ⟨Action.trivial G (pointFamily b), smallTrivialOfDiscrete (pointFamily b)⟩
  let Y : (smallGCW (G := G)).FullSubcategory :=
    ⟨Action.trivial G pointPair, smallTrivialOfDiscrete pointPair⟩
  let j : ∀ b, X b ⟶ Y := fun b => ⟨⟨TopCat.sigmaι pointFamily b, by
    intro g
    change (𝟙 (pointFamily b)) ≫ TopCat.sigmaι pointFamily b =
      TopCat.sigmaι pointFamily b ≫ (𝟙 pointPair)
    simp⟩⟩
  exact obstruction equivariant smallGCW_le_gcw X Y j ⟨TopCat.sigmaCofanIsColimit pointFamily⟩

lemma noEquivariantExtension : ¬ EquivariantExtension :=
  fun h => equivariantFails (h 1 Circle)

end OMA.P_mo_150123

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150123.main) :=
  fun h => OMA.P_mo_150123.ordinaryFails h.1
